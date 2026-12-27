import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 5436465167) (lf 62129856946257)) (node (node (lf 15944059559941) (lf 17046683683) (lf 15944059559941) (lf 15944059559941)) (lf 91882494582086001678942224) (lf 6510288921) (lf 70927023808609)) (node (node (lf 2080563219) (lf 1925187) (lf 2080563219) (lf 2080563219)) (lf 12953493677) (lf 106390194929471084095537184) (lf 3350935)) (node (lf 53328528793629) (lf 5302198343) (lf 132506789404901) (lf 3244399))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 1712209) (lf 811059)) (node (node (lf 113810124955783) (lf 139649252048936) (lf 113810124955783) (lf 113810124955783)) (lf 1466419) (lf 12765696389844770185242) (lf 3326211)) (node (node (lf 119307280507029) (lf 136352864600136) (lf 119307280507029) (lf 119307280507029)) (lf 69823350956079) (lf 106993846205060452603936802) (lf 3195211)) (node (lf 123705863954589) (lf 57729796874309) (lf 136904835670185) (lf 3473785))) (node (node (node (lf 2617434119) (lf 10604077086) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 132506252353743) (lf 16712122600)) (node (node (lf 10109040946669330530323) (lf 548918) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 4228309031) (lf 139103053652125) (lf 3227927)) (node (node (lf 87421711769747) (lf 16913301604) (lf 87421711769747) (lf 87421711769747)) (lf 1144019871287591070) (lf 13208364209916567371846) (lf 3424599)) (node (lf 319523) (lf 8560262138234951729288) (lf 139104396091621) (lf 85771570872336))) (node (node (node (lf 79791760605869319544422404) (lf 13422362659) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12819243183) (lf 1531274456746983444) (lf 70927023726655)) (node (node (lf 3556941829) (lf 125357211287616) (lf 3556941829) (lf 3556941829)) (lf 4362510361) (lf 140202833862875) (lf 3227943)) (node (node (lf 86441664369572614550798358) (lf 136355548954736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1614019) (lf 66528037642343) (lf 3342691)) (node (lf 99517145063557) (lf 7315529805) (lf 69826438291503) (lf 85772107743256)))) (node (node (node (node (lf 1335429) (lf 86871887822876) (lf 1335429) (lf 1335429)) (lf 2751782949) (lf 7449862223) (lf 111225344864161882050265136)) (node (node (lf 9887797121270329483268) (lf 105564391079976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751783057) (lf 5973286937) (lf 70927023611969)) (node (node (lf 3691175943) (lf 16643981379) (lf 3691175943) (lf 3691175943)) (lf 16980123821) (lf 123710025212121) (lf 3522881)) (node (lf 53330676293663) (lf 6912860231) (lf 132506789404841) (lf 3441009))) (node (node (node (lf 11074084997) (lf 136349911810076) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 53331750412305) (lf 2023635)) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 9224371956933029675162) (lf 3383707)) (node (node (lf 119307817394325) (lf 126458870415456) (lf 119307817394325) (lf 119307817394325)) (lf 69823216607263) (lf 13134568226422340206628) (lf 3440973)) (node (lf 106113677910161) (lf 99135754527523827993837576) (lf 909419) (lf 3219847))) (node (node (node (lf 11208302727) (lf 16912728094) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 132506252353741) (lf 2056315)) (node (node (lf 1220629) (lf 15301640246) (lf 1220629) (lf 1220629)) (lf 11437260579116744491030) (lf 6510338139) (lf 3293467)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 8657575999) (lf 128108608413863) (lf 3359067)) (node (lf 1368227) (lf 1695949) (lf 139104127590605) (lf 98965710602256))) (node (node (node (lf 110512261111943) (lf 15301640227) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 188022797303878) (lf 14093889002893577404510)) (node (node (lf 99516339626131) (lf 131954281152576) (lf 99516339626131) (lf 99516339626131)) (lf 8120606745) (lf 140202833862815) (lf 3244331)) (node (node (lf 122608365592727) (lf 139654620758136) (lf 122608365592727) (lf 122608365592727)) (lf 5167980613) (lf 66527500754985) (lf 3457381)) (node (lf 125906229436549) (lf 100344827939109294114897932) (lf 140203907735759) (lf 92369177608216)))) (node (node (node (node (lf 1597575) (lf 98966515908636) (lf 1597575) (lf 1597575)) (lf 3288670217) (lf 14966989007) (lf 132507057856721)) (node (node (lf 1171471) (lf 123156577386536) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 136904298930329) (lf 70926084087873)) (node (node (lf 86871553228934) (lf 17046683715) (lf 86871553228934) (lf 86871553228934)) (lf 16980025501) (lf 123709890896033) (lf 3227975)) (node (lf 53328528777233) (lf 127007083520135) (lf 136905372803301) (lf 3539313))) (node (node (node (lf 11074183301) (lf 98966650126366) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 62128917192777) (lf 1859763)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187605) (lf 6510321741) (lf 3178765)) (node (node (lf 972865490711134356) (lf 136354475212896) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115691307167) (lf 1062977070778040516) (lf 3375445)) (node (lf 123705863938201) (lf 114912455614601) (lf 1958123) (lf 3383707))) (node (node (node (lf 11208417415) (lf 12080021539) (lf 11208417415) (lf 11208417415)) (lf 1941677) (lf 132506252353681) (lf 17114833147)) (node (node (lf 3556941843) (lf 16107044918) (lf 3556941843) (lf 3556941843)) (lf 8120623157) (lf 6510338079) (lf 3440925)) (node (node (lf 10478164980977407000588) (lf 16107044971) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12953575601) (lf 8781695141208057757862) (lf 3375457)) (node (lf 55528357437477) (lf 1695939) (lf 9298226494919463764140) (lf 13087408144))) (node (node (node (lf 110511187370117) (lf 1335403) (lf 110511187370117) (lf 110511187370117)) (lf 8781505959783715618958) (lf 188022797156374) (lf 14093884496544365527102)) (node (node (lf 99516339626117) (lf 13422362691) (lf 99516339626117) (lf 99516339626117)) (lf 1564859) (lf 1008928926708908190) (lf 3375413)) (node (lf 8191210140627843104918) (lf 6778560517) (lf 62129454227497) (lf 3408231)) (node (lf 1368103) (lf 14832738501) (lf 140203773452463) (lf 10201096216)))) (node (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 128104447385737) (lf 16040845519) (lf 1085498367650955440)) (node (node (lf 9961593105863934074886) (lf 15771959336) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030800529) (lf 1794139) (lf 3195139)) (node (node (lf 1677893641) (lf 126457259802696) (lf 1677893641) (lf 1677893641)) (lf 35738356244535) (lf 1013431976446263456) (lf 3424585)) (node (lf 53330676293649) (lf 1646665) (lf 128108474212521) (lf 3252619))) (node (node (node (lf 1105927) (lf 109961766567966) (lf 1105927) (lf 1105927)) (lf 1925307) (lf 101553901283135817486237712) (lf 2039929)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 12148056213) (lf 139103322218715) (lf 3522835)) (node (node (lf 17044376608787) (lf 15301697636) (lf 17044376608787) (lf 17044376608787)) (lf 140200551768223) (lf 1062977070777794724) (lf 3490133)) (node (lf 123708011454617) (lf 128107668971721) (lf 62129722662989) (lf 3506559))) (node (node (node (lf 1122313) (lf 12885426211) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 6241853509) (lf 16980484317)) (node (node (lf 3556974613) (lf 12885450816) (lf 3556974613) (lf 3556974613)) (lf 3691323417) (lf 8523604047) (lf 3522847)) (node (node (lf 14832345237) (lf 2064491) (lf 14832345237) (lf 14832345237)) (lf 1597507) (lf 62129454243941) (lf 3490145)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 62129856897071) (lf 126453501706256))) (node (node (node (lf 110512261177481) (lf 16643981347) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 991321) (lf 1148555359906676926)) (node (node (lf 1677910035) (lf 15301640259) (lf 1677910035) (lf 1677910035)) (lf 16980123835) (lf 70925010329681) (lf 3473719)) (node (lf 1318945) (lf 125907571875973) (lf 66528037642313) (lf 3539303)) (node (lf 56628540137479) (lf 1695823) (lf 9372026984762365821102) (lf 125354526933016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136349643374616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583082487970) (lf 6375989319) (lf 70926084202577)) (node (node (lf 24740957921293) (lf 17046986878) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783081) (lf 8120901705) (lf 70927023808577)) (node (node (lf 3691175955) (lf 1925315) (lf 3691175955) (lf 3691175955)) (lf 12953493661) (lf 106390194929471084095471648) (lf 3375425)) (node (lf 53328528793625) (lf 56630151028807) (lf 136904835916005) (lf 3342703))) (node (node (node (lf 4630814725) (lf 10469859356) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 53331750412361) (lf 203417839222834)) (node (node (lf 113811198697607) (lf 12080037940) (lf 113811198697607) (lf 113811198697607)) (lf 3691421747) (lf 14967087323) (lf 3350935)) (node (node (lf 88520954929289) (lf 16913072200) (lf 88520954929289) (lf 88520954929289)) (lf 69823350956063) (lf 15504023779) (lf 3244363)) (node (lf 88521357598865) (lf 57729796874249) (lf 9150666052579048063176) (lf 3506553))) (node (node (node (lf 4764917767) (lf 15771877406) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 123709085556937) (lf 16712122584)) (node (node (lf 10134659219) (lf 1597494) (lf 10134659219) (lf 10134659219)) (lf 4228309015) (lf 1008927827197264028) (lf 3326231)) (node (node (lf 120407194820755) (lf 139653278580836) (lf 120407194820755) (lf 120407194820755)) (lf 1144019321196232862) (lf 13208364209916567371814) (lf 3473751)) (node (lf 417827) (lf 8560262142083443769480) (lf 132507057823917) (lf 86871082516496))) (node (node (node (lf 84122371432583) (lf 13423108168) (lf 84122371432583) (lf 84122371432583)) (lf 11879702671) (lf 186923151458324) (lf 70927023595583)) (node (node (lf 83417800140907063963435012) (lf 126456722931776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120705077) (lf 123710025195679) (lf 3309863)) (node (node (lf 86441664369572614550798350) (lf 16913399920) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1630403) (lf 62129454243913) (lf 3375461)) (node (lf 125906229469349) (lf 6241755205) (lf 110620845065368920025317422) (lf 86871619387416)))) (node (node (node (node (lf 1597573) (lf 10469269532) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 7449731087) (lf 111225898279995991998988336)) (node (node (lf 86321394720901) (lf 11274838056) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607919) (lf 53332287234073) (lf 70926621089889)) (node (node (lf 84022336846697872777953286) (lf 16644595832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16980123805) (lf 123710025212065) (lf 3547567)) (node (lf 35736342732825) (lf 6912794631) (lf 136904835915977) (lf 3457393))) (node (node (node (lf 13221568645) (lf 16912711708) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 53331750395977) (lf 2023603)) (node (node (lf 44533509398543) (lf 109963242962996) (lf 44533509398543) (lf 44533509398543)) (lf 12550840499) (lf 1810525) (lf 3457287)) (node (node (lf 119307280490633) (lf 15033262176) (lf 119307280490633) (lf 119307280490633)) (lf 96111964126363120197550110) (lf 13134550210374361710628) (lf 3359055)) (node (lf 123708011454623) (lf 99135754527527676485877768) (lf 876643) (lf 3309947))) (node (node (node (lf 13355786375) (lf 139648580960286) (lf 13355786375) (lf 13355786375)) (lf 1417381) (lf 123709085556881) (lf 8523833435)) (node (node (lf 1677893651) (lf 15435874358) (lf 1677893651) (lf 1677893651)) (lf 4362526773) (lf 69825498701915) (lf 3326235)) (node (node (lf 51129237069845) (lf 136354877866086) (lf 51129237069845) (lf 51129237069845)) (lf 35738356162593) (lf 131407143297191) (lf 3178845)) (node (lf 1466531) (lf 1679555) (lf 139104127590573) (lf 9664118800))) (node (node (node (lf 84122371432581) (lf 15302156388) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 1540282755513368598) (lf 14093889002893577404478)) (node (node (lf 86321931657349) (lf 136352327729216) (lf 86321931657349) (lf 86321931657349)) (lf 4362412057) (lf 140202699612319) (lf 3309867)) (node (node (lf 122608365592719) (lf 17047715966) (lf 122608365592719) (lf 122608365592719)) (lf 6778593349) (lf 57731273269289) (lf 3506533)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 140203907735727) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 10469425180) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 16040730831) (lf 1085498367919587536)) (node (node (lf 17043571204103) (lf 125355600674856) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607917) (lf 136903761928345) (lf 14167680478939081080896)) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (lf 16979959965) (lf 1013431976714764496) (lf 3342663)) (node (lf 53330676293661) (lf 1035941177416278210) (lf 132506789388457) (lf 3359091))) (node (node (node (lf 13221666949) (lf 10603642910) (lf 13221666949) (lf 13221666949)) (lf 1925293) (lf 53331750363153) (lf 17114800375)) (node (node (lf 7674638256168252850316) (lf 12080472116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 29140480991253) (lf 6510321693) (lf 3244303)) (node (node (lf 972861642219094152) (lf 16913268832) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200686117039) (lf 1062977070778040484) (lf 3391829)) (node (lf 123708011454621) (lf 119311039013061) (lf 1925347) (lf 3408255))) (node (node (node (lf 13355901063) (lf 12080930868) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 8855446076609906966728) (lf 16980599003)) (node (node (lf 29139004497941) (lf 16643981366) (lf 29139004497941) (lf 29139004497941)) (lf 4362526761) (lf 69825498701855) (lf 3522845)) (node (node (lf 10478164982626875768844) (lf 16108052592) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12953575585) (lf 9076843046387410583718) (lf 3408225)) (node (lf 55528894308389) (lf 1794255) (lf 1957999) (lf 109960827043856))) (node (node (node (lf 110512261111941) (lf 1925283) (lf 110512261111941) (lf 110512261111941)) (lf 1450033) (lf 1777753) (lf 1148555360443678942)) (node (node (lf 702645114753925252) (lf 13423370312) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819325083) (lf 1144036915530023070) (lf 3391797)) (node (lf 8191210140627843104910) (lf 97926681079912863791333380) (lf 66527500738633) (lf 3424615)) (node (lf 56628003282983) (lf 15906480325) (lf 131407143362735) (lf 13087473688)))) (node (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 128104984289417) (lf 14966972559) (lf 1085497268139327664)) (node (node (lf 9961593105864873598982) (lf 131952670539816) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8855301943827497320616) (lf 6376104027) (lf 3227907)) (node (node (lf 84628054144109948558278664) (lf 13422649416) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 69823350956091) (lf 1013430876934635680) (lf 3457353)) (node (lf 87045020344130017658339344) (lf 44535120453701) (lf 136905372803273) (lf 3375481))) (node (node (node (lf 1543577607) (lf 123155906297886) (lf 1543577607) (lf 1543577607)) (lf 1053944579064430754) (lf 123709085573321) (lf 1693423836756508760)) (node (node (lf 1543675923) (lf 16912908340) (lf 1543675923) (lf 1543675923)) (lf 99517749035156) (lf 139103053766813) (lf 3178773)) (node (node (lf 32437673631771) (lf 15772450916) (lf 32437673631771) (lf 32437673631771)) (lf 864796144299262110) (lf 1892455) (lf 3539285)) (node (lf 123708011454609) (lf 128107132035209) (lf 62129722662957) (lf 3539327))) (node (node (node (lf 40133315338245) (lf 12886237248) (lf 40133315338245) (lf 40133315338245)) (lf 7449468967) (lf 5973254165) (lf 139105000063196)) (node (node (lf 29139004465157) (lf 13087801408) (lf 29139004465157) (lf 29139004465157)) (lf 8120623145) (lf 6375989279) (lf 3326241)) (node (node (lf 8117288054694580748428) (lf 2064619) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 565315) (lf 66527500755045) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 69826572574799) (lf 131951059927056))) (node (node (node (lf 110512261243017) (lf 16644333688) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 729113) (lf 1148553160883421374)) (node (node (lf 2080579607) (lf 15302418532) (lf 2080579607) (lf 2080579607)) (lf 12550840477) (lf 70925010313249) (lf 3506487)) (node (lf 18144022470681) (lf 918844288368394372) (lf 66528037642281) (lf 3178861)) (node (lf 88858040197222780681601030) (lf 5436465223) (lf 9372022478413690945710) (lf 126454038577176))))) (node (node (node (node (node (lf 1106053) (lf 16912678936) (lf 1106053) (lf 1106053)) (lf 1035923583015338118) (lf 7449731143) (lf 62129856716849)) (node (node (lf 42333143965709) (lf 98967321215016) (lf 42333143965709) (lf 42333143965709)) (lf 97318524493969) (lf 5973286937) (lf 70927023743073)) (node (node (lf 2080563207) (lf 16107044931) (lf 2080563207) (lf 2080563207)) (lf 16980123829) (lf 106390194929471083827036192) (lf 3408193)) (node (lf 35736342749201) (lf 6912811079) (lf 128108608659625) (lf 3375473))) (node (node (node (lf 9463472261) (lf 15771861020) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957384) (lf 62127843434569) (lf 2056439)) (node (node (lf 927837190414786694) (lf 105565196386356) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 14832853147) (lf 3416479)) (node (node (lf 119307817394327) (lf 139651399532616) (lf 119307817394327) (lf 119307817394327)) (lf 69823216705567) (lf 1876069) (lf 3293515)) (node (lf 106113677910169) (lf 99135754527527676485877828) (lf 8855486620552901755048) (lf 3539321))) (node (node (node (lf 79187223900077411688054791) (lf 131951999451166) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1450157) (lf 132505178579145) (lf 136905708339416)) (node (node (lf 10403094675) (lf 13422362678) (lf 10403094675) (lf 10403094675)) (lf 3691307031) (lf 1135028616763637916) (lf 3522841)) (node (node (lf 837756402579759250) (lf 15435915366) (lf 837756402579759250) (lf 837756402579759250)) (lf 1581121) (lf 13208337187768711561254) (lf 3490135)) (node (lf 811043) (lf 8560262142083443753096) (lf 139104396091597) (lf 10939924496))) (node (node (node (lf 92919001325703) (lf 15033172003) (lf 92919001325703) (lf 92919001325703)) (lf 16040468655) (lf 186922882859028) (lf 69827243663455)) (node (node (lf 86321931657363) (lf 12885778496) (lf 86321931657363) (lf 86321931657363)) (lf 3557105689) (lf 140202833862863) (lf 3162411)) (node (node (lf 86441664369572614550765582) (lf 139654083887216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1859779) (lf 62129454243881) (lf 3391845)) (node (lf 125905424130181) (lf 7315497029) (lf 140203907735783) (lf 10200834072)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 100949364644900102929432590) (lf 111225898279995991730552880)) (node (node (lf 918828892453732493) (lf 13087604776) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751766697) (lf 136904298930377) (lf 70926621089857)) (node (node (lf 87421443301523) (lf 2064451) (lf 87421443301523) (lf 87421443301523)) (lf 12148121757) (lf 123710025179297) (lf 3178821)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 136904835915945) (lf 3482023))) (node (node (node (lf 10000375941) (lf 139648446742556) (lf 10000375941) (lf 10000375941)) (lf 10994736881380318609442) (lf 62127843418185) (lf 2056419)) (node (node (lf 82209907429036952849072136) (lf 123157382692916) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12148170899) (lf 6510321755) (lf 3178761)) (node (node (lf 720660063086346376) (lf 15772418144) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115691405471) (lf 13134568226422339960868) (lf 3178833)) (node (lf 88521223381137) (lf 99135754527527676485861384) (lf 1007723) (lf 3416479))) (node (node (node (lf 10134610055) (lf 11274616867) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 132506252353737) (lf 8523833403)) (node (node (lf 29139004465171) (lf 876598) (lf 29139004465171) (lf 29139004465171)) (lf 3691421737) (lf 6510338127) (lf 3375389)) (node (node (lf 51129505521685) (lf 16913317990) (lf 51129505521685) (lf 51129505521685)) (lf 8657575969) (lf 9076870068535266394310) (lf 3211615)) (node (lf 1859747) (lf 1794253) (lf 8855504637150434525356) (lf 105562780467216))) (node (node (node (lf 92918464454789) (lf 15435874339) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 188022797303830) (lf 14093889002893577273406)) (node (node (lf 99516339658901) (lf 16913006656) (lf 99516339658901) (lf 99516339658901)) (lf 8120705065) (lf 140202699514015) (lf 3326251)) (node (lf 7010483411371519295630) (lf 4899512325) (lf 66528037642341) (lf 3539301)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 132507191861423) (lf 10200989720)))) (node (node (node (node (lf 1597587) (lf 105563585773596) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 14966972615) (lf 1085498367919587504)) (node (node (lf 25840603766799) (lf 126455112319016) (lf 25840603766799) (lf 25840603766799)) (lf 106114751733905) (lf 136354476007624) (lf 3162371)) (node (node (lf 18143619768341) (lf 123158724870216) (lf 18143619768341) (lf 18143619768341)) (lf 1135009372759752860) (lf 1013431976714764448) (lf 3375433)) (node (lf 53328528744465) (lf 927851487757353094) (lf 136904835899593) (lf 3391859))) (node (node (node (lf 13221798021) (lf 105563719991326) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 62127843385361) (lf 16712130791)) (node (node (lf 7674638256168252850312) (lf 15772057652) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557072917) (lf 6241755165) (lf 3522833)) (node (node (lf 972865490711134344) (lf 139653010145376) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200686117023) (lf 1044961022799544484) (lf 3424597)) (node (lf 106113677861009) (lf 114912455598217) (lf 2056427) (lf 3441023))) (node (node (node (lf 13356032135) (lf 442403) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 8265082710607389065360) (lf 17114816731)) (node (node (lf 1946361877) (lf 2064438) (lf 1946361877) (lf 1946361877)) (lf 4362526745) (lf 8523604059) (lf 3359007)) (node (node (lf 88521223397525) (lf 16643981419) (lf 88521223397525) (lf 88521223397525)) (lf 12953460897) (lf 9076870068535266164902) (lf 3440993)) (node (lf 55528088969221) (lf 1925327) (lf 69826572574823) (lf 123154966773776))) (node (node (node (lf 92919001391241) (lf 16107044899) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 794713) (lf 1148555360443678910)) (node (node (lf 810733704834072708) (lf 15033172035) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953542837) (lf 1843297) (lf 3506485)) (node (lf 8191210140627843072142) (lf 125907840344261) (lf 66527500738601) (lf 3457383)) (node (lf 56628540153895) (lf 15906611405) (lf 140203773255855) (lf 109961363914776)))) (node (node (node (node (lf 4630618117) (lf 123155772080156) (lf 4630618117) (lf 4630618117)) (lf 792726454291169416) (lf 16040714383) (lf 1007715)) (node (node (lf 96217938927759) (lf 136350717116456) (lf 96217938927759) (lf 96217938927759)) (lf 8855234388183685070992) (lf 8255152219) (lf 3252619)) (node (node (lf 88520954929301) (lf 15772221512) (lf 88520954929301) (lf 88520954929301)) (lf 35738356211743) (lf 1859683) (lf 3490121)) (node (lf 88521357631641) (lf 57729259987013) (lf 136905372803241) (lf 3408249))) (node (node (node (lf 4764803079) (lf 125354929586206) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 132505178595529) (lf 136905775456473)) (node (node (lf 3422724115) (lf 139650057355316) (lf 3422724115) (lf 3422724115)) (lf 4228309043) (lf 139103322218701) (lf 3326229)) (node (node (lf 50029859676187) (lf 131956697071716) (lf 50029859676187) (lf 50029859676187)) (lf 1144019871287689390) (lf 61029942616135) (lf 3359063)) (node (lf 8265006124671624773776) (lf 7969930299079227113608) (lf 13429734148749316948012) (lf 3342721))) (node (node (node (lf 40133852274697) (lf 1335363) (lf 40133852274697) (lf 40133852274697)) (lf 7449600047) (lf 6241689621) (lf 2089087)) (node (node (lf 1946329093) (lf 109964048269376) (lf 1946329093) (lf 1946329093)) (lf 8120623129) (lf 8523603999) (lf 3178789)) (node (node (lf 1302559) (lf 17046683755) (lf 1302559) (lf 1302559)) (lf 581699) (lf 57731273498697) (lf 3539297)) (node (lf 99517413531813) (lf 5436448837) (lf 69826572574767) (lf 136349106503696))) (node (node (node (lf 7379454313395251101828) (lf 2064419) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695639569) (lf 6510288969) (lf 9408965512754617893054)) (node (node (lf 1677910023) (lf 15435874371) (lf 1677910023) (lf 1677910023)) (lf 16980074677) (lf 106390194929471084095537232) (lf 3522871)) (node (lf 18144022470673) (lf 1026932878448541828) (lf 62129453998121) (lf 3309933)) (node (lf 96218610196615) (lf 6376005711) (lf 1974385) (lf 10201423896))))) (node (node (node (node (node (lf 1204357) (lf 139648178307096) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 5302181903) (lf 111225898279995991999184976)) (node (node (lf 42334217805837) (lf 11274731560) (lf 42334217805837) (lf 42334217805837)) (lf 132503030849705) (lf 6510288969) (lf 70927023743041)) (node (node (lf 3691241495) (lf 16107724912) (lf 3691241495) (lf 3691241495)) (lf 12953428125) (lf 106390194929469984315408416) (lf 3506497)) (node (lf 53328528793617) (lf 4899528711) (lf 136905372803303) (lf 3408241))) (node (node (node (lf 10000343173) (lf 131951865233436) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 62128917192783) (lf 2023651)) (node (node (lf 927837191354310790) (lf 12080144436) (lf 927837191354310790) (lf 927837191354310790)) (lf 3557187603) (lf 14967070875) (lf 3547567)) (node (node (lf 88520954912905) (lf 125359358771296) (lf 88520954912905) (lf 88520954912905)) (lf 69823216672799) (lf 13134568226422340206660) (lf 3342667)) (node (lf 123705863954585) (lf 99135164195684672269221896) (lf 893035) (lf 3187075))) (node (node (node (lf 9597689991) (lf 136350046027806) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 114912724066449) (lf 16712007896)) (node (node (lf 10403111059) (lf 15033172022) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 1826911) (lf 3244315)) (node (node (lf 981886983818403986) (lf 15772467302) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362592289) (lf 13208364209916567142438) (lf 3539287)) (node (lf 1351843) (lf 12175328519692063703106) (lf 139104396091565) (lf 92368640737296))) (node (node (node (lf 110511187370119) (lf 15033720928) (lf 110511187370119) (lf 110511187370119)) (lf 12819226791) (lf 186923151294484) (lf 69827243663423)) (node (node (lf 99516071190675) (lf 15772155968) (lf 99516071190675) (lf 99516071190675)) (lf 8120606761) (lf 123710025097375) (lf 3195179)) (node (node (lf 122608365609119) (lf 16913465464) (lf 122608365609119) (lf 122608365609119)) (lf 1613893) (lf 66527500755017) (lf 3424613)) (node (lf 125906229502117) (lf 7315628109) (lf 132507192058031) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 92369446043676) (lf 1335431) (lf 1335431)) (lf 2751782921) (lf 14027448519) (lf 111225898279994892218925104)) (node (node (lf 918828892453707908) (lf 109962437656616) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833321) (lf 123709622395033) (lf 70926620958785)) (node (node (lf 87421443301511) (lf 2064579) (lf 87421443301511) (lf 87421443301511)) (lf 16980025517) (lf 123710025113761) (lf 3227973)) (node (lf 35736342732817) (lf 113812943986823) (lf 128108608430249) (lf 3506545))) (node (node (node (lf 11074117765) (lf 92369580261406) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 62128917192781) (lf 2056371)) (node (node (lf 6493974569610265067656) (lf 125356405981236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 6241869853) (lf 3211529)) (node (node (lf 7969714099905612644488) (lf 131956428636256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 140200686117051) (lf 130307497435301) (lf 3211601)) (node (lf 106113677893785) (lf 114912455614661) (lf 1941739) (lf 3359103))) (node (node (node (lf 11208351879) (lf 11275624488) (lf 11208351879) (lf 11208351879)) (lf 1417357) (lf 123709085524113) (lf 13946306040904549089338)) (node (node (lf 1946329107) (lf 1925174) (lf 1946329107) (lf 1946329107)) (lf 3691421721) (lf 8523620447) (lf 3391773)) (node (node (lf 10478164982626875818004) (lf 139653412798566) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11806492703664705503264) (lf 9076870068535266394278) (lf 3318163)) (node (lf 1351717) (lf 1925325) (lf 9298240007368015970476) (lf 9664225296))) (node (node (node (lf 92919001325701) (lf 15436374118) (lf 92919001325701) (lf 92919001325701)) (lf 16040452239) (lf 188022394503190) (lf 14093889002892771967038)) (node (node (lf 99516071190661) (lf 139650862661696) (lf 99516071190661) (lf 99516071190661)) (lf 8120705049) (lf 1144037465621479630) (lf 3211569)) (node (lf 8191075032088930599054) (lf 6778626117) (lf 62129454227529) (lf 3359079)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 140203773452495) (lf 105563317338136)))) (node (node (node (node (lf 873787397950718084) (lf 10469531676) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289447) (lf 16040714439) (lf 1085498367919390896)) (node (node (lf 43432789811215) (lf 11275165736) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607913) (lf 123159866572952) (lf 3187075)) (node (node (lf 1677910025) (lf 125357748158536) (lf 1677910025) (lf 1677910025)) (lf 1564735) (lf 1013431976714698912) (lf 3408201)) (node (lf 53330676293657) (lf 1035941177349128326) (lf 136904835899561) (lf 3539315))) (node (node (node (lf 7231862348606289805445) (lf 10603749406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 62128917192721) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 131953475846196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387137825643986964) (lf 12839366271999406604316) (lf 3424531)) (node (node (lf 972865490711117960) (lf 126459138850916) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200551866527) (lf 1062975421309026468) (lf 3473749)) (node (lf 123705863905425) (lf 119310502109321) (lf 1941613) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 1335350) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 8855378520966094717072) (lf 17114816699)) (node (node (lf 1677893637) (lf 17046683702) (lf 1677893637) (lf 1677893637)) (lf 8120705079) (lf 6376087583) (lf 3440927)) (node (node (lf 121506572181645) (lf 16644923512) (lf 121506572181645) (lf 121506572181645)) (lf 106115624206496) (lf 1908841) (lf 3473761)) (node (lf 55528894341157) (lf 1925339) (lf 62129856897103) (lf 125353990062096))) (node (node (node (lf 110511187435657) (lf 16107462768) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 729161) (lf 1148555360443547838)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 12953542813) (lf 53332690051153) (lf 3522869)) (node (lf 8191210140077751713934) (lf 112713432342661) (lf 57731139051561) (lf 3506535)) (node (lf 56628540203047) (lf 14832738445) (lf 8855513644349823500462) (lf 123155503644696)))) (node (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957412) (lf 8781650092566125265038) (lf 1007667)) (node (node (lf 96217938911367) (lf 16912810024) (lf 96217938911367) (lf 96217938911367)) (lf 8855301943827497320592) (lf 6376087579) (lf 3293443)) (node (node (lf 84122774184073) (lf 131954818023496) (lf 84122774184073) (lf 84122774184073)) (lf 69823350956087) (lf 6913040483) (lf 3162443)) (node (lf 106113677910173) (lf 57729796874311) (lf 132506789159081) (lf 3449251))) (node (node (node (lf 1543626759) (lf 126454441230366) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 114912858284177) (lf 136905708339416)) (node (node (lf 3422740499) (lf 12885426230) (lf 3422740499) (lf 3422740499)) (lf 3691405351) (lf 139103322218653) (lf 3211543)) (node (node (lf 10404369013426366930962) (lf 136354743648356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1144019871287689374) (lf 61029808365607) (lf 3408215)) (node (lf 303139) (lf 8560226109437932765320) (lf 13429720636300764741676) (lf 83572547584016))) (node (node (node (lf 40134926016521) (lf 1597603) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 186923151458372) (lf 70927023825007)) (node (node (lf 3557007381) (lf 123158187999296) (lf 3557007381) (lf 3557007381)) (lf 4362510377) (lf 105785658228184424664121374) (lf 3211559)) (node (node (lf 34636696870935) (lf 17047576702) (lf 34636696870935) (lf 34636696870935)) (lf 811075) (lf 57731273498665) (lf 3309923)) (node (lf 125905692598437) (lf 6241787981) (lf 69826438291535) (lf 16912613392))) (node (node (node (lf 1155085) (lf 2064547) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 8120967257) (lf 70927023808625)) (node (node (lf 3691192343) (lf 15436636262) (lf 3691192343) (lf 3691192343)) (lf 16980074653) (lf 106389051217826615441096736) (lf 3244351)) (node (lf 35736342749213) (lf 1630279) (lf 66527500509225) (lf 3211631)) (node (lf 127005338443943) (lf 7449747535) (lf 70926084202605) (lf 15771828248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193a1dcc3b908a5 0xb5c443464f8b5a 0x11f4234496d85da 0x1334234496f870a) (w 0x158446849718712 0x1ac00b49739196 0xccc11d497580c6 0x163c1df432f865e)) (q (w 0x19c038801692ef 0x25ee3d6876492f3 0x1c544bec7b10e79 0x1a1c2ea866a92ff) (w 0x55406281449303 0x139c27183d882ab 0x261623b84629307 0x261e07380ef002d))) (q (q (w 0x5a4c4c7b10f5d 0x11ba4c5c10d021e 0x263e23b898d820e 0x22dc45d85c1115d) (w 0x264e32d88ba9323 0x190c4cac6250cb5 0x26660d38134932f 0x8ea4cdc30511dd)) (q (w 0x4d2196c32d0662 0x147c2a04331834a 0x124c2488914933b 0x24c42478920933f) (w 0x12343fb49a1933e 0x268e4d088030fea 0x191a367c7ad0d9d 0x22ac44289a58b42)))) (q (q (q (w 0x1ec439849a79172 0x166c4b249a98e7a 0x190c3238633124a 0x6e40d2883a9357) (w 0x1d424d7c135135b 0x26ce3d789b18f62 0x26a423249b58a0a 0x11e44dcc469136f)) (q (w 0x1aa43c986229377 0x1a3c23f85048f27 0x26fe341866c937b 0x237a4e0c3390475) (w 0x69c41a49af935e 0x4d44d781b91387 0x27163c68742935f 0x1eb439949c78eea))) (q (q (w 0x23824e5c7531393 0x273644488eb0b2e 0x1cf24e7c5c10a61 0x274627f89b19362) (w 0x1bc24e9c9b108d1 0x1d6c3ac49d58d52 0xd3c28287070eb3 0x1b443cf873493af)) (q (w 0x13fa39ac15308ce 0x123c46f49d99396 0x24ec11d49db91ba 0x27760e381dd03c6) (w 0x20224efc7b10e05 0x1afc08549e1835e 0x278e2cd86468d7f 0x22e24f2c28d0475))))) (q (q (q (q (w 0x5ba4f3c8ab0926 0x113428d49e9833a 0x27b63d8878493d7 0x14124f7c61d0a55) (w 0x1d3c39249f18ea2 0x27ce11683c70dd6 0x19124fac40708d1 0x17ac30a49f78b42)) (q (w 0xcd41ab49f98b82 0x1a8c37649fb834a 0x15411146ed845a 0x1b063cc86c093fb) (w 0xfae1e083eb0785 0x8ea361c6a30d85 0x1eb437942438486 0x21ec48580168de7))) (q (q (w 0x1da43c687369217 0x2806295846513ff 0x1eba501c9cb0a0d 0x1d6c39c49df93be) (w 0x22b40dc88a48e73 0x6c40d788de940b 0x6c40ce883a940f 0x71c0e482229413)) (q (w 0x28364e4879c9417 0x19b2507c7b10edd 0x170430a4a118c96 0x2856375822c9427) (w 0x1eba50bc6330c85 0x80411249ed93da 0x105c2fd4a198b1e 0x128c1f883d89437)))) (q (q (q (w 0x287628c851b082a 0xa3614681dd044d 0x186a50fc29706ad 0x11b22e3c5c7051e) (w 0x28863a886a90e7a 0xa5c1124a238a0a 0x1dc09a4a258b3e 0x28a624388c4944f)) (q (w 0x13ba075c0eb026d 0x5d40b68415094e 0x28b63cf87409457 0x28c62348a2f8f6a) (w 0x1d54519c79f0e31 0x28de3288672946b 0xc9619283290459 0xc37487990d35))) (q (q (w 0x92412682268653 0xc3c11d42498b9e 0x1aa439e8468849b 0x93617e824c8d53) (w 0x1c8a51cc7590a09 0x133c2344a3b8f32 0x1ccc3d68716947b 0x89a520c3a5147f)) (q (w 0x1724299406d80da 0xbfc189823a9487 0x29160f185328627 0xcf2523c1d30a55) (w 0x29260ba816f05e6 0x117a350c6a30d41 0x1d12351c6a50e66 0x1bee37d8a4b8eb6)))))) (q (q (q (q (q (w 0x293625980df08c5 0x1524527c6350c81 0x74c2bb852a8a93 0x274e4e9850094a3) (w 0x294e470836b11b9 0x140252ac9cb0a01 0x195c11d4a579362 0x296e3ad871c94b3)) (q (w 0xcb2362c6a70d89 0x67e0cf8357060e 0x117a52ec4370a09 0x3544084a5f86d6) (w 0x1a7434d800294c3 0x118c4d48a3c8d3b 0x115622a861294c7 0x184a532c73308c5))) (q (q (w 0xfbc2e84a678842 0x22ba2e8c6150c32 0x2312534c8ab06d6 0x1bf2535c8c906d6) (w 0x7fc11d46fd8d4e 0x10c42be83aa94db 0x1a9e35386f694df 0xe92194c3290459)) (q (w 0x1ba411646f78862 0x29c616a88d68dd3 0x8ea539c723078d 0xbec11d4a7585ea) (w 0x1e343c542fb861a 0x183c53bc757061b 0x15bc1d2460f8a0e 0x25ec38b4a7986d6)))) (q (q (q (w 0xb8416a88a294f7 0x29fe16788a494fb 0x1c6a53eca7d117e 0x3645304a818f1a) (w 0x2a0e51f846494c3 0x19b2542c5cb0a65 0x12c422f4a878c3e 0x1a5c34a80029513)) (q (w 0x1a5e16788d48d2b 0x118a352c6a514c9 0x2a2e4158a658966 0x2962546c2d511a9) (w 0xd9c22f4a598b6a 0x22fc1758886951f 0xb5416c88889523 0x295c51e4a919522))) (q (q (w 0x194433a4a57899e 0x11d41bf8a3c9527 0x2a5e2598812952b 0x19f254cc4cf1141) (w 0xb4c4174a9b866e 0xb4c4504a9d9066 0x12cc5314a9f91ae 0x1ac0584aa181be)) (q (w 0x2a9624986449547 0x2d2553c2cb110d 0xb7c5534aa980ea 0x2ab608388349557) (w 0x2932557c2cd117d 0x2352558c4b31406 0x124c3234ab38596 0x2ade02c83aa956b))))) (q (q (q (q (w 0x2a8a4d8c9b109f9 0x195c54d408b8116 0x2a6e03d81368caf 0x9fc1a74aa38926) (w 0xb2437d846e9573 0x5cc08681468df7 0xc0453a4abb82ea 0x2aa614c8aa894eb)) (q (w 0x1d8a55ec47b0fd5 0xc8c3364abf8f62 0x41c37d4ac189ba 0xc1446a4ac3864e) (w 0x81c4518a91158b 0x1512563c2d905ca 0x1dac3bb852b0412 0xea428f871d0eb6))) (q (q (w 0x22ac2b58a69115e 0x150430e86708413 0xd5c1448a748e3b 0x2b2e06a88129593) (w 0x19a2566c09d0169 0x4f44f94acf8baa 0x27b43064ad18276 0x2b563cf87b495a7)) (q (w 0x18d456bc5870c81 0x160c291855295b3 0x28fc1d64adb8c6a 0x2b7e180832c95bb) (w 0x25a2570c36b08c9 0x26a42314ae389ba 0x29d2573c46d15cb 0x8ea574c30512b6)))) (q (q (q (w 0x1192575c2f7060e 0x16544704aed94a6 0x271c2374aef91ba 0x2b144514af18a8e) (w 0x1c6c4e2846e95e7 0x27163d687708e37 0x2bd62ef85e113e5 0xea238dc71b0751)) (q (w 0x294c38d4af792fe 0x162c322471b8732 0x1e7c3c44af9891a 0x129625281468f13) (w 0x11ba024c0490269 0xe1423b89851352 0x1c6e23b871a95f7 0x1fbc57ec4910c85))) (q (q (w 0xc444764aff958e 0x4dc01482ba9603 0x69c4c58b0381de 0x2c163a184709317) (w 0x147c2a287750f1a 0x164446e88e1070a 0xb22583c5570b36 0x1ed437c86710c3e)) (q (w 0x1dcc3ba879f0f1a 0xe1428f8aee8df3 0x175437c85470a86 0x2bbe26e8b0711d2) (w 0x3dc4c58835064e 0x155c248885b11b6 0xc9c0838aee960f 0x16444744aef8aae))))))) (q (q (q (q (q (q (w 0x1cc41d58aed086a 0x2c2646e85570e2a 0x5d40b782f30949 0x1cf423484c70a2a) (w 0x11dc1c28b090f62 0x18c02388dd0f9a 0x3244c380e700ce 0x69c4cc813100b2)) (q (w 0x2c045838aef106a 0x22fc0fa82cd114a 0x2bfc315863311de 0x1244471885b11b6) (w 0x261a252cac70fde 0x12943234047808e 0x129656387ef0922 0xd5a57fc3051009))) (q (q (w 0x29d41968b018516 0x1512585c1ab0602 0x1d14310875b0eee 0x1d6e57f87ea8e8b) (w 0x1244586c7ed059a 0xea41078544961f 0x1d943d687170ee2 0x2c3c323420f94a2)) (q (w 0xdac23b820e961f 0x3dc57d420f8a3e 0x2c4e30e85409623 0x1bee23787450df5) (w 0x1d1608384dd1609 0xc9c582c4dd0df1 0x4d407b898b1092 0x147c4c3854300ce)))) (q (q (q (w 0x16540f689410576 0x2c0c2ab8923121e 0x6e44c3c4910c56 0xc14180887f0baa) (w 0x12f4221851a962b 0x98c4c18aba962f 0x8ec0dc832d06ae 0xc9c0838b049577)) (q (w 0x264c25c8abb1062 0xc2c17c8b170b9a 0x147c2a188bb0612 0x22d44558595115e) (w 0x155c58a88531152 0x17f431281b90922 0x1be42a149938baa 0x2c5609e84a0960b))) (q (q (w 0x22258cc79f0ecd 0x53c233801d02fa 0x76366873102a2 0xc14491859b12c5) (w 0x22ac2cd88b68113 0xe144c980898112 0x149a0a8c1f5040e 0xc144b549ff93fe)) (q (w 0x54458ec8bd1637 0x2b1c5868b0f059a 0x4f40a741518c66 0x1a6c3cc8723078e) (w 0x2e43e5800302fa 0xdc41de897900ee 0x37c233836706de 0x12ac25f88331026))))) (q (q (q (q (w 0x108428c851b1306 0x2b1439b86091146 0x1e7c3c687870da2 0x1d943b387690f5a) (w 0x215446788571186 0x23442ea88c9119a 0x14a40dc8b1711ae 0xc1445181d30a3e)) (q (w 0x27543d7469b9192 0x19341528671056e 0x72152c22d064a 0x4f458a87490f62) (w 0x1ac439283c70c96 0x1b9437587a70e9e 0x37c41984dd054a 0x94c25584b91576))) (q (q (w 0x1734409823b132e 0x1244184830b05f2 0x215c461863311ae 0x764668855119e) (w 0x175434d85b90b76 0x6e458b88d711a2 0xc1445181d30922 0x166c46a88c90c66)) (q (w 0xe141c588c50b2a 0xd741bf81510712 0x2b1c5868b0f0aae 0xa9618288a282a3) (w 0x2312192cad50ee5 0x1a6e2ab859b041e 0x7425c83f907b1 0x16dc2dc85bb132e)))) (q (q (q (w 0x1dbc3d887630a52 0x16942ea8b170a82 0x74c46a869b11a2 0x81c292851f15e6) (w 0x6e42488b0f0aae 0x12940a88ac7161a 0x233c461863311ae 0x131c28c401d9182)) (q (w 0x1cfc1d584690842 0x4d43d680590e2e 0x2bec4c280f70e66 0x204c152847701be) (w 0x12ac0dc8491097e 0x1654462855711aa 0x1ac63a184688d37 0x18243c5878d08ee))) (q (q (w 0x108446a89970b6e 0x1a6c28a851b098e 0x164446288d10baa 0x235c00e88c90b2a) (w 0x6e42488b0f0aae 0x5443198ac7161a 0x11dc234401d894a 0x1dd43c687431326)) (q (w 0x18262ab85d50a8e 0xcc4098804702e9 0x1d14424898b15be 0x22ec43f895b121e) (w 0x1d1441840478372 0x214c45488b51576 0x12e4182830905f2 0x145402383ed097e)))))) (q (q (q (q (q (w 0x6e42488609098e 0x151c3ba878d0c56 0x20c2023c5570baa 0xc1445488b51306) (w 0x151c3ba878d0e8a 0x182625e85570baa 0xfd41f882b90a6d 0x16944c589830262)) (q (w 0x264c3a283991092 0x22ec43f895b121e 0x11c28c851b0c12 0x17542a387750f1a) (w 0x189c0dc84910aae 0x8ea023c5fd0c56 0xc2417c832d1602 0x1dd43c687451062))) (q (q (w 0x1644457851f0a8a 0xc1442988b5116e 0x1e343ba43f58aae 0x147c3a285450c13) (w 0x164458589411092 0x22ec4b1887f12b6 0x155c58e804707ea 0x222023c6330372)) (q (w 0x15143108ac308ee 0x155c3a2878d0eea 0x271439943f583ea 0x29a423b84648d37) (w 0xb3402346eb8732 0x81c0a8801d03ea 0x12945638b0d161e 0x11e1c2820e803b)))) (q (q (q (w 0xddc00283970779 0x131407a83c90796 0x4dc25180c302b2 0x1dc28c851b026a) (w 0x1c40754151889e 0x235c16688bc841f 0x232416688ae86ef 0x131604a8ad08797)) (q (w 0x4e404980950651 0x5f40b081650276 0x124400e8642812b 0x762528ac7161a) (w 0x232a194c9a908bd 0x253418288b1059a 0x212200ec4a5003a 0x190a252c96b09ba))) (q (q (w 0x1cce24887238c6a 0x4c23b2c78d0ed1 0x72013c135004e 0x160c322401d8e66) (w 0x161c32347678c6a 0x4c407389748ed3 0x1c623c3c1b7026a 0x97c1ab47198f12)) (q (w 0xc0453a832d0f13 0xa2404e82708f17 0xc0453a878b065a 0x1e2e16687ec84e3) (w 0x2b1c00e8b0d0fdd 0x11b44be879a8f5f 0x11b2454c4790c76 0x28342314975945e))))) (q (q (q (q (w 0xb6c46a49838c76 0x15a448c499392ce 0xe1448f49c58afe 0x14ac55f873c93ab) (w 0x147c1c2836b08de 0x255c16d88ce941b 0x90e1308242945f 0xcba55dc2db1589)) (q (w 0xc144c94abf8602 0x1ebe1a287af1327 0xeb256ac4dd1151 0x18c415d4adf886a) (w 0x1a8635080028c63 0x53c0a9808315a1 0xe1437d408382fa 0x2344083884495e7))) (q (q (w 0x2241c283f49617 0x151a044c2af0bfa 0x17544c386f9070a 0x2534083808912c6) (w 0x18d44b58849094a 0x191c321832f065a 0xc5c46a896712b6 0x81c1ab83050602)) (q (w 0x83410982730372 0x12444c940898f5e 0x582044cabb0112 0x119422f83f58296) (w 0x1ec43cf87310dae 0xdac236873d0e82 0x277c33746d788ee 0x1be634385d5069e)))) (q (q (q (w 0x1c6630687190755 0x234a39ec4350baa 0x224475874185a6 0x261e28f85428f5f) (w 0x22fa4c9c24b0575 0x1ebc17689df85b6 0x83458347af8112 0x7447788e3117e)) (q (w 0x1c00281109577 0x1ee45258470960f 0x1a1c2ea83850cde 0x16442ca88d1118a) (w 0x2c3615d899303da 0x2312587c27b0df1 0x16442cd88c90dae 0x2c5458788d0962b))) (q (q (w 0x2c34076881302fe 0x2a7426e8323160e 0x230c46b88cb1316 0x81c07b8abb05a6) (w 0x18cc31586470112 0x262e3d786430c6a 0x11dc2a28a0f1611 0x238446e851f070a)) (q (w 0x4c42c8859b0192 0x20d413e81a711d2 0x8441068aef0f9a 0x23bc47188bf0f0e) (w 0x155c04488db003a 0x190c31a86330c8e 0x234255dc98b0f5e 0x164426e83230df2)))))))) (q (q (q (q (q (q (q (w 0x69c01481ed153a 0x4cc15d899302f2 0x2a0c1d44b098262 0xe1423b805f1507) (w 0x16442cd88c514d6 0xc8c37c4b0d8aae 0x10d438c4b0f89ba 0x25e4462838508ee)) (q (w 0x2c3c54e899900b2 0x2c3446886870baa 0x3b40738813031e 0x1f2c13c8b090192) (w 0x230c46b88cb0f0e 0x18d44c58abb05a6 0x190c2ab862b0c66 0x9e610387af0c8e))) (q (q (w 0x1d0238cc9df11d5 0x1c6638c82ed85da 0x1c223a0c38511c5 0x1e1e1a787098e16) (w 0xe143d7c51f0a89 0x9e4248871892f3 0xe1457840898112 0x1fba4c5c5d504f3)) (q (w 0xcb41ab49df9522 0xb645624a9d8356 0x22410389df15fe 0x22416987ec9577) (w 0x19ba044cabb05d6 0x17542a38325864a 0x11dc2364abb870a 0x1dce3cf877295ff)))) (q (q (q (w 0x216c584c30510fd 0xb4c42b4b0d8112 0x2b52044c089161a 0x99452c4ad58cfe) (w 0x2c562638514961b 0x2c7618482f90475 0xc5611782350629 0x2c7e58e82651525)) (q (w 0x22ac23b83850411 0x1b6638586d88413 0x2c8645c82db1145 0xb9c591c2cd11a5) (w 0x8244584b219642 0x191c3b4859b0b22 0x2c72104c0891642 0x113c0a880b504d6))) (q (q (w 0x191c1ab858b00ee 0x41c4c541518922 0x18d441888bd1162 0xc243218a9d065e) (w 0x22ac23b88bb116a 0x9cc1ab88b502a2 0x22dc13e87c9114a 0x844109820d0412)) (q (w 0x7424884f5140a 0x22459088a305a6 0x166c02388c48413 0x16441e587691196) (w 0x22459082cd0c8e 0x124416f801d0426 0x2c52023c0891642 0x1d0c4c284690956))))) (q (q (q (q (w 0x1ec43c680c90e62 0x3dc3b787750262 0x17541c2898b0a8e 0x18cc31a88d71196) (w 0x54446284770c86 0x83410988cf0922 0x1f2c45f81b904e6 0x7402388d104fa)) (q (w 0xb340448b2105be 0x12344f1401d8412 0x7456387ea808f 0xb943c541518112) (w 0x215a00ec151003a 0x22400e8853059a 0x19dc2f58a58803b 0x28ec38740898cf6))) (q (q (w 0x2220a8c373078e 0x18dc2f286571382 0x212408388d48113 0x8ec19b86768413) (w 0x19fc4b5420d94b2 0x19e4312867a8423 0x20fc08388ca8427 0x248c1b5894084fb)) (q (w 0x44615681108797 0x17ea101c1c90405 0xd8c1cb45fb8b62 0x17de2d885f6872f) (w 0xe521c9c3630725 0xd841be439586c6 0xdee1b0837a86fb 0x17e2102c1c90409)))) (q (q (q (w 0x16bc2e645f98b62 0x173e2d785ce8b9b 0x7aa0f6c1c703d9 0x71c0f741eb838e) (w 0x195e2d88a1a83df 0x16fa121c1c70485 0x169c2de45bf8b4e 0x7ee0e081fa8b7b)) (q (w 0xe321b9c35b06e5 0x16a42f1438d86ba 0x14862d585208bc7 0x28620edc1bf03b5) (w 0x11d451e467980d2 0x22e0d6808a8cf7 0x25e23b7c63515f1 0x26844d347758aba))) (q (q (w 0x269e1b08a1c92f3 0x9224e0c47514c5 0x11d455842498b5e 0x27d626c89f49433) (w 0x262a50dc5631575 0x16a457a498b8ac6 0x9c60d48270943b 0xa39ec5630e79)) (q (w 0x1a64001469f8d3e 0x11635580448007 0x30234cc6b70181 0x1b9411640c18d72) (w 0x8b6373822c8d57 0xf1a35bc71f078d 0x1c941e346b98e42 0xf1e39383c68dcb)))))) (q (q (q (q (q (w 0x10321f4c72907d1 0x1d24250440d8e56 0x1b9e3b085208943 0x188a290c75f0a41) (w 0x1e5c311471f8f2a 0x193e3d5864e8c47 0x103236ac7b10da9 0x1ec4250440d8f62)) (q (w 0x1c7e3d6871e8943 0x1a62022c78d0089 0x1c2c36946998f3e 0x1ad638586b48da7) (w 0x1aaa060c70b0181 0x1e9c35b46ab8f4e 0xe3d480028d6f 0x1ae2116c7a90459))) (q (q (w 0x1e6437046b98f52 0x1c2e3cc870e8dc3 0x1b22387c7990e21 0x1d3c34f46c98e9e) (w 0x1b963a786e48d3f 0x1af2365c7010d95 0x1c0436d46bd8e02 0x1c0648180168db7)) (q (w 0x5a1e8c3d1002d 0xd6400b436186c2 0xd8e1b1801686b3 0x5a1b2c365002d) (w 0x23ec00b4711911a 0x1c9647980168e43 0x5a393c8db002d 0x244c00b4729921e)))) (q (q (q (w 0x1d2648380168e57 0x5a3a7c8c3002d 0x1fcc00b475f91fe 0x1e3647b80168ec3) (w 0x5a3cac7d1002d 0x541ec40179032 0x1e5e42f83d8802b 0xf62005c00b07b1)) (q (w 0x21cc3cb40118022 0x1c06439870087b3 0xd921acc85d06b1 0x7143734365839a) (w 0x14860e285208dcf 0x1c82388c84f0e21 0x218c392472190d6 0x1c9e42d87268e4b))) (q (q (w 0x1caa394c87f0e51 0x21dc3a4472b9106 0x1d3e42b874e8e93 0x1d823afc86f0ebd) (w 0x219c3c647618fce 0x1e563e287948f1b 0x2a8200bc80d002d 0xd4458f479788ea)) (q (w 0x1e7e2ae8a0c8f33 0x22fc47781f515dd 0x1e9e31a863311c6 0xaec4c9802903d9) (w 0x4400a890a83db 0x423d4c9570016 0x17323d5c4e109ca 0x98414f47ad84a2))))) (q (q (q (q (w 0x78c15682ba8f63 0x11342cf83c28f8b 0xb5c17188a28fa3 0x22ac1c288b08fe7) (w 0x19dc136833a9033 0x22c242fc651146e 0x2492439c8b70baa 0x22ba446c94306d6)) (q (w 0x2342461c8b70ada 0x245a46dc8c90ada 0x2312479c56d0af2 0x258a47bc8c90ae6) (w 0x11b247dc9410ada 0x15b44a448ff88f2 0x1eb432d49038ab6 0x22ac2b988ae8f5b))) (q (q (w 0x25042b98922920f 0xdc40408734921f 0x58426281649227 0x2c32262c165012e) (w 0x264e33b8213048a 0x2c743cc833306ad 0x283621883ac8f33 0x19da51dc9c908c9)) (q (w 0xa2411d4a598ca2 0x7d42a142918522 0x2842531c51f0baa 0x10bc1e34a118996) (w 0x7d44c34aa1884e 0x174c26386729563 0x1b943be85be9577 0x28444d98500958f)))) (q (q (q (w 0x117a265c4ad0996 0xcd441949b3895a 0x1a943a94af591ae 0x151257cc5010d4b) (w 0x134c3374b0d83ea 0x543934b15864e 0x181a58fc00b0022 0x17542a04b258b6e)) (q (w 0x141a594c51f164f 0xd6c22f442f885e 0x95412b866e9657 0x1adc3bd85bc84ab) (w 0x2cbe11f8b2d8b4e 0x1cb621c86b70e59 0x7242d882690499 0x2cce02185449663))) (q (q (w 0xc1459ac3031055 0x1060208b32966f 0x2cce53980cb0d39 0x19a2597c3e7165d) (w 0x26fa59cc5ad0b52 0x239218dc31b0c9a 0xf9c2934b3b860a 0x2cf628f804087cf)) (q (w 0x1c8259fc5b70cb5 0x2d0600580150022 0x2d0e182887f15d1 0x23b258fc8e7163d) (w 0x16ac2934b458d1e 0x17a451b4b478b4e 0x141451a83ac9693 0x130425d87a8946b))))))) (q (q (q (q (q (q (w 0x2d362f385549697 0x2d1a5a7c62d0a9d 0x9b453a4b5192f6 0x9c60d482711592) (w 0xa2e149828b0475 0x16c42da867312bd 0x24ec13887d68527 0x54008874896a7)) (q (w 0xdf41e0474992a6 0x1a444b143eb87d6 0x2d5e13685f696ab 0x204a5acc5d3130d) (w 0x2d762598b5b8622 0x2d7e2f583390ce9 0x117a5b0c4130bf1 0xaea5b1c76b0e72))) (q (q (w 0xe944784b65839e 0x15125b3c35d06b6 0x15242a74b6983f2 0x2dae31985498a9a) (w 0x4340878b030e21 0x1d643d14b6d834e 0x2dc6083846c96df 0x1c7425783ff165d)) (q (w 0xd3c22f8527074a 0x25ec54086090f72 0x1d0c52587091392 0xdac23487470e7e) (w 0x224c23b83850a3e 0x226c0238591111e 0xc7c31a88951116 0x155c188880f110e)))) (q (q (q (w 0x3dc513888e965f 0x289e234846d070a 0x2c5c03b808f016d 0x289c23b888f089e) (w 0x9fc3e381b71606 0x1ed437c8a2d04e6 0x2cbc2ea866f061e 0x225431584910c8e)) (q (w 0xc44443831f0c6a 0x10ec28c4a27913a 0x227a5b9c4e7165f 0x2c27185150972) (w 0x2dcc1cb83bd0886 0x4dc01986470b16 0x434087871100e2 0x2925bac4911132))) (q (q (w 0x138c0b8816f04d6 0x2dcc00a40a587a6 0x2de6553888896ef 0x2945bb8b17113d) (w 0x19c03b8711018a 0x2dd40138131026a 0x54a062c48f1132 0x1b4c04a8083010e)) (q (w 0x1a62043c17d0db2 0x20c35086d10272 0x119c325836f078e 0x7e4043873b0c46) (w 0xc9c06f8b051226 0x41c2ea83f90546 0x12e445084f3110e 0x190c4cb86330956))))) (q (q (q (q (w 0xc540be8b170b9a 0x225c445884d101e 0xabc41780471136 0x162c44a851f0aae) (w 0x131c32385951126 0xc2c44f408784a6 0x11c3e3829d010e 0x227a04ac357048a)) (q (w 0x226404a8289163a 0x3d204ac357109e 0x30c18a84b90016 0xa7409b813502b2) (w 0x113c21d84430776 0x91404a85190a2a 0x123c44c864706ae 0x3145bc82af008e))) (q (q (w 0x5fc3438a26812b 0xc44182880f1112 0x18cc45084dd113e 0x226c31c848f0c86) (w 0x2214062882f008e 0x2a9c4424095812a 0xcfc11a834082b3 0x31404a8345142e)) (q (w 0xc1444f4315891e 0x9ac02680a6867f 0x55c047404d8836 0x2d4123802d07ee) (w 0x4dc09a804d0162 0x113c03b85190a36 0x285c1a1402d891e 0x3d2026c2f1091e)))) (q (q (q (w 0x5409b8135160e 0x12e428c83bb0876 0x17344428997010e 0x227c58b83050616) (w 0xb43e3804d045e 0xc5444486470b2a 0x226402380c5012a 0x11e44c1402d891e)) (q (w 0x22141688886809b 0xb444e8305010f 0xb444e896d1112 0x1c40778136805b) (w 0xb6016889e80e3 0x225450b8b0f1141 0x11c44d876f04fe 0x196a04ac96d113a))) (q (q (w 0x25444440a78b82 0x6dc0dc882f0f8e 0x123c0168179034e 0x25f42638468805b) (w 0x3d4006807c812b 0x2c62c8889a80fb 0x1dd42a388930baa 0x2bec39882c5141e)) (q (w 0x155c44a8985070a 0x285c32386351142 0x37c44e84910c86 0x203c182888505a2) (w 0xb444784ab097e 0xc5c38e40c5910e 0xa4430487b906ae 0xbe42ea87431496)))))) (q (q (q (q (q (w 0xe1444d846908ae 0x1844263841108ee 0x22842ab83ef112a 0x265c31a851b0a2a) (w 0x12443218a170c8e 0x55e447884f1132 0x227416883051109 0x221c01680c502ae)) (q (w 0x55e1868606818b 0x11a434385d50e86 0x184426385b71136 0x146c28a865b0842) (w 0x1ee433742478aae 0x20bc52584dd062b 0x4c407b8b6d08de 0x175432c85370572))) (q (q (w 0x191c44d85a50d0e 0x11dc50b88a10c4e 0x223c31a8895070a 0x18ac58184bd06f6) (w 0x1dd21a0c4910c86 0x25f4507846f058a 0x224c1b5845f0e62 0x91c25583410b22)) (q (w 0x225418f8477070a 0x191c31a86251142 0x22142488643142e 0x22244b682cb113a) (w 0x221c016888f018a 0x1a1c0588892818b 0x41c26e8a270dae 0x190c50b86471142)))) (q (q (q (w 0xb2c44e88850922 0x203c444831d12da 0x69c0d881b9105e 0x223c44380c502f2) (w 0xe52016c89f005a 0xe1439e40b1881e 0x73c35382b6818b 0xd065108500848f)) (q (w 0x16543b989871125 0x286c337888f0f6a 0x2c721a1c5d50aae 0x18ea1ddca930bd6) (w 0x1ac09b43f796de 0x2a6423a83408837 0x115e4be896e889f 0xd0a311ca171531))) (q (q (w 0x223c2cd889b0d0a 0x2b9c1c282c50586 0x203c06f84b30f2e 0x191c31a88950616) (w 0x285c450889f0c86 0x227416588890c46 0xb4448847505a2 0x18ac3214343910e)) (q (w 0x2214188889e8c47 0x9fc21b860e8d33 0x190c31988a08da3 0x25b444e473d8d12) (w 0x1a661a186988edf 0x1c42227c633089d 0x4dc086810f00d6 0x4d2035c1a30262))))) (q (q (q (q (w 0x18c0d18773821e 0xd04083888680c7 0x19ba4c1c47509a2 0xc8c26989858baa) (w 0x64c2598982932f 0xb44488699101e 0x3bc07387109307 0x260c417806300d6)) (q (w 0x18e1a188850f8e 0x10cc21b84cf1355 0x27243a985070a02 0x12cc064847508c6) (w 0x3dc099406b8326 0x1644315844f03da 0x64c25986470c86 0x22842ea88948e23))) (q (q (w 0x183432186350c66 0x1d5c186827f0aae 0x26124c1c4370a0e 0x22544508a990586) (w 0x18d4319844f110e 0x1d444c489830c8a 0x226c21b84750a0e 0x64c259806b0e22)) (q (w 0x1a64407802d1122 0x1dbc0318343110a 0x1a3c39e889c80c7 0x18e016889100c6) (w 0x2252035c10711fd 0x2222227c88f0ace 0x22140318699867e 0x2aec2a040638686)))) (q (q (q (w 0x1a621a1c38512de 0x18c249889d12da 0x1cf631885348e23 0x1c3634a870d06e5) (w 0x21a3b7c30b101d 0x18c249889d0e22 0x18c3198494810f 0x27ea388c02d010e)) (q (w 0x20bc19a87111326 0xb4448884f09a2 0x79c2994711898e 0x1c4454c41e78b86) (w 0x2ca388c02d1122 0xf242088007011e 0x5b425384ef028e 0xa24196809d02ea))) (q (q (w 0x2ce0838ae6800f 0x22643198799113d 0x64427f4289909e 0x20bc00387c70866) (w 0x272407b81070ea6 0x12cc06f8a4d15ce 0x2c7417c830b101e 0x2274144889f0612)) (q (w 0x226419f888505a2 0x11cc0168891109e 0x221c043888f00c6 0x37c57340078e22) (w 0x224408382898966 0x221c0318473005a 0x20bc0d7880f0e22 0xcfc44244a7834a))))))))) (q (q (q (q (q (q (q (q (w 0x41c57f44a7894e 0x1e253800689df 0x2862253c36b0d45 0xad429546a38326) (w 0x292c18a42b588ca 0x27c218ac96f0baa 0x25bc18a897d068e 0x25ec15a47118862)) (q (w 0x134428242b59392 0x1c5bc47998312 0x151416288868f8f 0x22541c2856308de) (w 0x283c52f88930a46 0x1d4c3a889c912fa 0x203c25981930a0e 0x14743e388850622))) (q (q (w 0x2224348806308e6 0x21c4478431000e 0x19da47fc02d1122 0x1944319882f0672) (w 0x20be2638a9909a2 0x9a42a98a951141 0x18d42c185490be2 0x25f4417896f112a)) (q (w 0x2214283824d0ea2 0x22642598a4d0326 0xc440ac4983909e 0x11cc4c18993901e) (w 0x22243488063092a 0x21c4478431000e 0x23fe47f802d1122 0x297c4c1c4b31325)))) (q (q (q (w 0x11cc4e488ff1126 0x223c003888900c6 0x23fe0168891010e 0x23fc3a9898309f9) (w 0x1a44043888f0862 0x18c23980071112 0x203a47fc02d1122 0x93418988850d46)) (q (w 0x1a4421888ff105e 0x223c448884f1132 0x21c24a80071112 0x562351c063005a) (w 0x213c44c882f049a 0x1c444802d1122 0x25bc4d48a5e82b3 0x161c2c888951126))) (q (q (w 0xe143448a56905f 0x18d431988951142 0x12cc0c9882f0c82 0x1f1c4428311101e) (w 0x1254351889b02b2 0x18c239802d1122 0x1c4448087111e 0xb63cd863a800f)) (q (w 0x14c2031c5910c81 0x227a043c5830a46 0x125c3214007800e 0xbdc148819e82b3) (w 0x221416788868d47 0x1fa416e88868f8f 0x160c2918548905f 0x160c32048ff8c6a))))) (q (q (q (q (w 0x90459649838c6a 0xe044fa840c9327 0x191a206c97d0bb6 0x271c2a049ab892e) (w 0x17044ca806293e3 0x27d61678884932b 0x2baa4f6c9ed0c0d 0x67c19a821304ca)) (q (w 0x286e3198a589433 0x1574510c36b1401 0x25f42374a278a3e 0x2a9e13282129533) (w 0x119255dc4dd15cd 0x45c2374b0393fe 0x1cdc4be8a810752 0x1f1a5b6c4650e62))) (q (q (w 0x2a4400387e9067e 0x1832003c0070fd2 0x1564294433f84fe 0x113428c47c78a3e) (w 0x2dde07f846e96eb 0x1192075c06f01d5 0x2c344454b7981b2 0x24142c3859d11fa)) (q (w 0xd742ab83a50862 0x1824540835f06b6 0x2df62e988fe96f7 0x2dfe259819314ad) (w 0x2e061ae847b16ed 0x1a2425981930a01 0x1fc25c1c475099e 0xc144534b8585aa)))) (q (q (q (w 0x2e262f58212970f 0x2e2e109826f02e9 0x2e1a5c6c97d1479 0x2e464868b8f85a2) (w 0x2e4e26881810681 0x25f45c04b95820e 0x2e5e06c84650e62 0x2e6646082d711b1)) (q (w 0x19ca4c6c35d1319 0x1d1a5cdc6370bca 0x2c1ac4b9d8db2 0x2e7e2208359802a) (w 0x27ea5d0c4bd1219 0xd745864ba3852e 0x11245cf4b0d86be 0x2e645c888c0973f))) (q (q (w 0x1cc44be867a9723 0xd6c1ae847308be 0xd7c1ad8a469733 0x2d7e3288b5e974b) (w 0x4c23b6c6a70ed9 0x11ba5d3c4910372 0x1d40964ba986ba 0x18d431f4bab8346)) (q (w 0x2de14c80b6975b 0x2e7a5d7c56b1619 0x12443234b9f9202 0x17544f88ba89763) (w 0x18d447e80ff090a 0x2ea61af835d0c86 0x2e5e1ad8473172d 0xd6c1ae84870ded)))))) (q (q (q (q (q (w 0x2ece24487f08def 0x14d25dac5c10a65 0x5825dbca4306f6 0x1ac25dcc31d030a) (w 0x162c478847d16f6 0x68428a46b186ba 0x35418888168343 0xd6c5cb88a708ca)) (q (w 0x1cfc4e4890d08e6 0x23d424887f11702 0x2de61ad8b78902f 0x23e437b8a7b14a1) (w 0x16342c189051116 0xd7c1ad85570b0e 0x19cc5ab867694a3 0x12045bb4b578c66))) (q (q (w 0x155c3204b8186ba 0xd0c328890c972f 0xa6430c4343941e 0x10c42e987cf120a) (w 0xe942a084210866 0x2eee1af835b06ba 0x8924fbc49313ed 0x2e3c46c4bbd80ca)) (q (w 0xa8c38f4b8f85ae 0x2e7e0088b9e977f 0x26343f881a7106d 0xd624c6c35d16ee) (w 0x99c1ab43598022 0x24045cf4bc1843e 0x11c25cfc3ed0882 0xd742738837020e)))) (q (q (q (w 0x24041ac4bc3898e 0xd645e1851886b3 0x148c29a4b9f973e 0x138432a84a89787) (w 0x104420982128953 0x2f165d085128827 0x146c5e3c1a709e5 0x2f1450b83cd0792)) (q (w 0x285c4884ba19742 0x23c45d48904978b 0x155c48889a50b3a 0xb643238a171116) (w 0x23f25d0cba10fe2 0x166c2c388f1175e 0x24245d088c09793 0x190c4844ba19722))) (q (q (w 0x2c9c47e4bcb9722 0x2f2c31986351222 0x24241af835d0aae 0x24243238a0f1722) (w 0x191c4844bcd9722 0x2f144844bcf9722 0x1a1c3064bc59722 0x1f3c46c827f086a)) (q (w 0x20da3e7c1b70372 0x11c41ac810709ce 0x146428d84c70946 0x23c45d487f10f9e) (w 0x292c00e888b134a 0x2f142ea85410eee 0x2424460835f06ba 0x2f343c28ba11722))))) (q (q (q (q (w 0x23f21accbcf0aae 0x2e4448483590e46 0x26340d38bb286b3 0x146c2718b9e8947) (w 0x1d1441b84a30a32 0x18245258a171222 0x23c44458baf0eee 0x23f432380470b3a)) (q (w 0xd741ac89050ed2 0x2e845c889091182 0x128e12885ce86b3 0x19122e7c47714bd) (w 0x11dc5b347238b1a 0x158c2a0877714b6 0x17541af835d0732 0x18d447e86331222))) (q (q (w 0x26942ce88f1120a 0x744458bcb0c8e 0xd642108b911212 0x23f42b18b2686b3) (w 0xd7431986351222 0x205c1ac474586be 0x230427a8b911212 0xd6437b88f486b3)) (q (w 0x23f23b4ca810aae 0x16842c5888b161a 0x2304304876911e2 0xb4c46c47698aae) (w 0x25ec5d288a7060a 0x23e4586890d0ee2 0x162c2ca888b11fa 0x1f3e2ab88c10b42)))) (q (q (q (w 0x243451b85f10499 0x1ac451e84c71222 0x169431a864308e6 0x2304480885d06ba) (w 0x1f3c3b487430bfa 0x1ac6103835911ea 0x2ebc3bb8a5b0ded 0x1ac42c188fd0def)) (q (w 0x1f3c47885571182 0x1bda358c35911ea 0x23d43e788f10aae 0x23f237bc8c106b2) (w 0x1ac445386f714a2 0xd6447a87cf11e2 0x1c5431983428d63 0x11f451e8b671222))) (q (q (w 0x1ac4445858d11fa 0x1d0c3e788f10862 0xd7c1ae85570ed2 0x19021a1c35911ea) (w 0x1ac61a18a0f0e8a 0x2d9c2b18a4f11f9 0x10c423e86b10e2a 0xd0c1ac88f511e2)) (q (w 0x24345bc8b868d63 0x19bc18f88d90def 0x1cfc52589c90f72 0x133c4608b810902) (w 0x17541ac88f50d0a 0x18d447e86331222 0x1fc23a2c3430c82 0x1ac43a28769956a))))))) (q (q (q (q (q (q (w 0x278c48243438686 0x124c5c246b18686 0x1902358c8c10d62 0x272437b47458b36) (w 0x23045c084810e7e 0x1ac446c835911ea 0xd0c482859b0ed2 0x2444267896e8903)) (q (w 0x2f243bb8a4b142e 0x16742c3888b11fa 0xd6447a88c10c8e 0x12044788343120a) (w 0x296c27b8b668d63 0x1d0c3bb896f14be 0x2f2447e88f90e6e 0x155c2c3859116f6))) (q (q (w 0x24141ac88f50c82 0x11cc24088f10686 0x190227bc8c10d62 0x13dc44586f78b3a) (w 0x2e6227bc343120a 0x157447c89950956 0x2ebc486888b1776 0x28f43a18a810c12)) (q (w 0x18d431e891111fa 0x1ac423984f70c66 0xd6447a88c106ba 0x12044788343120a) (w 0xd6621e86188687 0x2302240c5ed0c29 0x24341a18909171e 0x13de10082228687)))) (q (q (q (w 0xf12358c0e70f89 0x19440534769889a 0x149c2558b3e8f9f 0x205e159871e8fe3) (w 0x20de01580330265 0x154c2a784170729 0x154e03d8134882f 0x13945a4485d891e)) (q (w 0x230623b89229117 0x279247ac2650bf1 0xa1c11248f98506 0x18d455248fd83fe) (w 0x2446019837c9203 0x1dd41c2820b0751 0x205418888a48417 0x29724c6c0d501b2))) (q (q (w 0xd40f549e38d0a 0x2796188881483d7 0x299440a4a5181aa 0x123446f84730622) (w 0x133c236873f1392 0x18cc53e88ef14a2 0x294624688df08e6 0x15042a2825b03f5)) (q (w 0x297616587ec84b7 0x3843504aa585c2 0x543b04b0d81a2 0x2c9e3ff800b0022) (w 0x2522179c2f3028d 0x8ea5a4c5670af2 0x2c3a44b6785e2 0x11fc280474992a6))))) (q (q (q (q (w 0x9410e447f8d1e 0xbcc0b74025805e 0x10cc0c38504805f 0x9bc20e85f682df) (w 0x17de372864e85e7 0xe143ba89c708d5 0x193e2558ae688d7 0x1634430846b10d9)) (q (w 0x15125bcc1c10b42 0x2dee0e281c1070a 0x14aa5c0c491142d 0x6fe0e281bf06d6) (w 0x11b25c2c86910c2 0x60457c4b8789ba 0x21d25c7c4b309a6 0x2dec2ea88610b36))) (q (q (w 0x155c0e281c10a86 0x16842cb8b84838b 0xc1442c82d3109a 0x21b40e2877112f6) (w 0x191c31a88810aae 0x71642a8643142e 0xb5c5c2c30510b1 0x2e6643c88551723)) (q (w 0x12445cc41c5838a 0xb5442c41c5838a 0x7143f28855060a 0x21b4267846a838b) (w 0x70431986351102 0x1bf418b82c888d7 0x1dd444087791436 0x2de443684c7099e)))) (q (q (q (w 0x70423586410b1a 0x165c4d541c38386 0x215407f81c310d2 0x219424583990226) (w 0xc1452841c3838a 0x269432080ff05aa 0x21540e188610b42 0x1ddc52d8a788387)) (q (w 0x11f43ba83850862 0x2184434886d10ea 0x16842cb858d0b3a 0x11ae0e288650382) (w 0x158c0f18bb510e9 0x18243ba8b7b10d2 0x133c1c284690e86 0x124c440886d10c2))) (q (q (w 0x189c319863508e6 0x1f9423586410c8e 0x71443281c10386 0x21541698b848383) (w 0x2a4a0e0c1c1109a 0x7162f281c38c6e 0x21540e08b9110f1 0xc9619285428383)) (q (w 0x1902235c3f306f5 0x7fc5a6448b8c66 0x29d41978b008ef3 0x70443e48758602) (w 0xd662f483588383 0x17a60e082cf10a1 0x21524d5c48d0c8d 0x29460e0885105a2)))))) (q (q (q (q (q (w 0x2a6a4f5c48f13d5 0x1ec24a4a75891e 0x21e254dc131025a 0x12c4217487994a2) (w 0x165c166884c885f 0x202e185880a94a3 0x1dac39c846501be 0x70442881bf06d6)) (q (w 0x6fc5288868837f 0x21e40e088510aae 0xb3442841bf90fa 0x1684426c84d0382) (w 0x6fe43c81bf10c2 0x21841c287971015 0x21b4248849310ca 0x191c31986351102))) (q (q (w 0x70442881bf0c82 0x17a43f2887d10f2 0xb2c42841bf90aa 0x21540df88590382) (w 0x21544d2884c837f 0x21e4239847710c2 0x13a428a41bf837e 0xa1456641c1834e)) (q (w 0x4be03d812e8bd3 0x1c7a208c4110a35 0xd41bd47e58c96 0x1714224861a9017) (w 0x14861af8520909b 0x24421afc35f0dcd 0x18dc56b46e787e2 0x1ebe2ad87ae90a3)))) (q (q (q (w 0x152242ac55b1679 0x18cc33b45498c6a 0x21662c488fc8cef 0x1de2430c58b1201) (w 0x159453147798b12 0x21a62ac8b2890cb 0x1e7a436c687132d 0x169c563479f88ee)) (q (w 0x21f64358b5290f3 0x262a440c2831781 0x37448948fd88ee 0xc5634283149203) (w 0x288a206c4d90819 0x11f43884911899e 0x244e2428b6c8e23 0x15462a886270aa9))) (q (q (w 0x2ac22aac63300c5 0x11e457349978abe 0xc5626783149447 0x2442206c4250819) (w 0x133c38844258d12 0xf0401983ea8e23 0x12b425883c69223 0x291e28f8a4694a3)) (q (w 0x1192227c9c5089d 0x2b7422f4817902e 0x1c324e2c47706d6 0x2d7c106470d837e) (w 0x23bc41a8633061e 0x216c26384cf09a2 0x3fc5734a6391ce 0x2792558c8bf0fde))))) (q (q (q (q (w 0x298c5588ac78966 0x11cc249848d11be 0x1e9c4e1813694c7 0x1644315888903da) (w 0x124432386430b3a 0x12fc40a41ed91be 0x7b44c687ee8f4f 0x1a6c3ba41ed8192)) (q (w 0x82e105852a931b 0x1cdc5078a810eca 0x147c23b8a5f0e62 0x22242ab84ab1387) (w 0x161c47188dd0b3a 0x1644470859b14a6 0x23bc2ef85409563 0x2cb432d83830ca2))) (q (q (w 0x14ac29381d10b6e 0x147c46c87650c12 0x1cdc23b8aec83a3 0x12cc25a81ed03a2) (w 0x294c55889c3095e 0x155c18888150bfa 0x161c471859d1112 0x166c46e859111c2)) (q (w 0x2bb42e08a4483a3 0xe145bb873f1392 0x11cc53188e311ba 0x190432386270c6a) (w 0x205406a81d1117e 0x7b64ef87ef0622 0x14c429983f11015 0x23841c1c5c1132a)))) (q (q (q (w 0x28f439f89c914be 0x237c46e83850966 0x124424988e311de 0x189c31a863308e6) (w 0x7440f686410c8e 0x29420e8c311102a 0x6fc52f8465161a 0x121407c846e83db)) (q (w 0xe142a04485870a 0x258a4efc51f1017 0x24ec5a042118422 0x298e1f785cc948b) (w 0x2ac631d8b6f0a0d 0x137e35c874d09bd 0x51a3a6c38508dd 0x5de0ba8177033a))) (q (q (w 0x6fc34a86bb01c5 0x106e077841a959b 0x23cc49e8573123d 0x2b5e2f8855091e7) (w 0x2e1a33ec5f10cf9 0x7f410e4add820e 0x2ca634589629603 0x2cb63e181911011)) (q (w 0x2cb40c081870f81 0x10dc219891e965b 0x10462088514967b 0x3fc08181091599) (w 0x183411f88789683 0x26d456748798c0e 0x9ac1278b66936b 0x56e0b889e902b6)))))))) (q (q (q (q (q (q (q (w 0x27ca0b8cad30cdd 0x14ac29483e50b76 0x1354334424f837e 0x1c4c1c643e58c96) (w 0x742a980068e27 0xf7c28049e9891e 0x6fc5684ad38a0a 0x20e0df808295a3)) (q (w 0x1a5250ec1bf1439 0x6fc0014695837e 0x1a860df86a08007 0x1a7a34ec1bf0d39) (w 0x6fc50a469f837e 0x13160df84c4942b 0x1ba2376c1bf0dd9 0x6fc35546e9837e))) (q (q (w 0x8b60df822c8d57 0x2cca4f9c1bf13e5 0x6fc5864b33837e 0x10e44b785e2837f) (w 0x27cc397877f04ea 0x2b4c30283ff0d72 0x95c1a185a90a0a 0x1bb45288502961b)) (q (w 0x1a2413b86050bb6 0x24da281c2570b52 0x232a302c58d0b2e 0x2c325a6c6450c6a) (w 0x1d64382834f08ea 0x1bc437a86f312fa 0x1934508866f0312 0xc8c34484d30cda)))) (q (q (q (w 0x2a9403a87ca8de3 0xb7c00382cb04fe 0x1bd65c687508de7 0x178c21484050a0a) (w 0x2be2214c4d30cde 0x10a42ef8b0d94a2 0x62411386f30502 0x9cc16f80070686)) (q (w 0x8b43bf86ef0dda 0x193433785a904ae 0xc8c34484d30cda 0x176c2ef8948845b) (w 0x8b42ce858d161a 0x95c11e86ed08ea 0xd0c326866f0b52 0x1c37882b7039e))) (q (q (w 0x19b4543818905be 0x8b6191868909a6 0x2654552849314d5 0xe6c33d423d8596) (w 0x201424989230503 0x247a214c47308ca 0x8f440084930502 0x140423284ab0852)) (q (w 0x25f4170847313ae 0x1d6438289c90e06 0x191c344834f0e0e 0x1c2c0eb8372847b) (w 0x10c453989f30046 0x11cc4eb8ad308ca 0x1be42ee85db169a 0x284433785a9047a))))) (q (q (q (q (w 0x19b41a182cb0c9a 0x1c1c3ac87051392 0x246211ec689069e 0x2872140c6f90862) (w 0xa044a4893d03ae 0x1c1c3ac89d715a6 0x2462140c689069e 0xa04243891f0df2)) (q (w 0x16742c685970b42 0x2844337822d047a 0x1bc415b83430c9a 0x2a1c0c482df000e) (w 0xc8c34484d30cda 0x8b617182cb11a6 0x8f6464855b1195 0x5840b1803f0d41))) (q (q (w 0x36e06d814b019a 0x4fc0b0803f02c5 0x344140c1bf007f 0xffc1e386cb01b6) (w 0x16a4280850515a6 0x1c1c3ac87030daa 0xdce34f8a1481b7 0x10434f86e303f5)) (q (w 0x1b2c14044298176 0x141456983ff078e 0x1d1c4be86d90ea2 0xa0606880df0b52) (w 0xe1c2f1869d0f01 0x95c4b78a3d080a 0xd0c14080e101a2 0x27ca2eec4d30cde)))) (q (q (q (w 0x1414569872d04ea 0x9d404c81628ddb 0x1b1c37486d9027e 0x1bb434e875d0d66) (w 0x28f423684050086 0x37c12b85a90bba 0xd0c14080e101a2 0x19bc508866d0c9a)) (q (w 0xc8c34484d30312 0x1b2401f869e8133 0x9dc3ae8a150db2 0x34407080990a06) (w 0x28442d4818901be 0x95c1a1866d0c9a 0x1a2426983230cde 0x16844ea8948807f))) (q (q (w 0xd3a04cc59d0b1a 0x6241a180db007e 0x19b43268a110cde 0x8b4191868909a6) (w 0x1ec113403f88ea 0x9cc51480db8b42 0x23442ce8226845b 0x14143e5843100ea)) (q (w 0x36c462822d02de 0x9cc0c484d30d12 0x18641348312845b 0x89425988d51026) (w 0x1f2c46880750b3a 0x233c269816f0862 0x2a541e1416f8842 0x231424985a100f6)))))) (q (q (q (q (q (w 0x1404282842102de 0x8b423a81c709a6 0x1d643da8a2d154a 0xb2c1a782730f72) (w 0xfc3dd87091556 0xfe34481890646 0x1f7a0b7c38510d1 0xf1a116c9230866)) (q (w 0x234a12bc465037e 0xb8c01f82818596 0x24842188960807f 0xc92269c5990b26) (w 0xc9628f85d50ab2 0x140e320863311ad 0x5c22eec4d90cdd 0x10c430641718862))) (q (q (w 0xdac15a87708d8f 0x17da15ac51f13be 0x272438f8463093a 0x17de28f8a20893b) (w 0x1b263198635129d 0x1ba649a869112c9 0x1ba43438689125d 0x2c008878c8dd3)) (q (w 0x184a377c92d002a 0xf1a378c5c5088a 0x10c1fd86f38d42 0x13f4010836f0176) (w 0x118c22f846908da 0x1ee44e48a2d0eb2 0x1c1e26787b30f6a 0x1c2e21183810749)))) (q (q (q (w 0x186a3bfc43102a1 0x87a3c0c44d0b82 0x11a2014c2250052 0x18bc32d44838906) (w 0x28460e48a6c8f1b 0x11ec2364a218aa2 0x13641c084829453 0xe1c0df835e94db)) (q (w 0xc35f4a87870a 0x2a5605d8acc8d7f 0x2a9626684c914e5 0x1bca555c68d11d9) (w 0xb444674b0d86d2 0x254c14b889896a7 0xe525afc56d0aea 0xecc298404b8096))) (q (q (w 0x153c02a854c8767 0x1ffa5b3c5b30b62 0x1c3c1c64b6d81da 0x7444c438d94e6) (w 0xa4c19a84f08e1f 0xa4e1eb83d512be 0x30e09a80c3026d 0x255a278c4ab15f5)) (q (w 0xb444ab4b6f85ce 0x257c319829296f3 0x124448e86ef062a 0xf5c1ea83cf0926) (w 0x10dc5584293862e 0xc2c261865a8ddf 0xf3c2da84f512b6 0x26aa5bdc5af07ae))))) (q (q (q (q (w 0xf3c26149ab8b2a 0x16bc32d801d07ae 0x22644ad830b0b6a 0x2e1e3198674970b) (w 0x2d0a5c6c9c712dd 0x28bc44c4b91846e 0x2e6618584c2945f 0x22d25cfcb5312ad)) (q (w 0x2d4c45a4ba19722 0x2e9611b8b4316a7 0x168409a8b111239 0x37c5d884910436) (w 0xd541eb83cf0986 0x16d42d7865b0956 0xc2c4128b91116a 0x2e144ad8ba512ae))) (q (q (w 0x2c4616788ce86ab 0x2e4445a8355164e 0xd561e783d707aa 0x2e825d2c3850749) (w 0x251c2c6889905ca 0x2d9c1ca4ba986aa 0xf542d88ba90a9a 0xd544a386350b66)) (q (w 0x2d9c2c5854896cf 0xd544a385b30b62 0x2ea631b867496cf 0x2d9c4ab82dd119d) (w 0xf3c1ea83d7164e 0x1c4e350871296cf 0x1c3a5afcb5f0c75 0x1a044a9892d052e)))) (q (q (q (w 0x16d45d4895f0cfe 0xd544a383510b62 0x16bc2da865a86a3 0x2ea6255895b0e1f) (w 0x2ebe48e836b08be 0x8e411b89dd16a5 0x24ec2d985af0a66 0x2d7c31d8557145e)) (q (w 0x1c3a1a8c3510c72 0x18d457e895b1732 0xf5c1e7835112ae 0xd465b38355128e) (w 0x28be29981eb0a61 0x16c42d98549173d 0x29125afc355128e 0xf3c2c1858b175e))) (q (q (w 0xd544a383d707aa 0x2dbc1a8879d1392 0x11b21a8cb5f1132 0x16345bc4a458206) (w 0xd544a38b5f06a2 0x13c0bb4351919e 0x1a027c00d00a2 0x11e44ab4177803a)) (q (w 0xd461a88ba096bf 0x2d7a024c0510091 0x11cc3214b678c6a 0x251c1a88b6716df) (w 0xd461a88b5f06aa 0xd562d985b10a91 0x239c1aa896d12ad 0xc444ad435586a2))))))) (q (q (q (q (q (q (w 0x25b44734b5f904a 0xa6c1aa858712ae 0xa6e11b83510466 0x2b3425784b514e5) (w 0xb5c46743558d3a 0x15245bcc95716cf 0x2d9e5b388e69733 0x16344ab8b9f86a2)) (q (w 0x2774299429b8536 0x16bc11c82371276 0x1aa43cd49dd8b66 0x2db65b688249743) (w 0x16cc2d8829b1731 0x18ea14dc35111ce 0x14c1cb4b999742 0x2e7c24589569743))) (q (q (w 0x1ffc16a88ce975f 0x254c14c84549767 0x1ffc249891d0e22 0x13d434488cf05aa) (w 0x16bc1ea83cf0b62 0xa6c4a3835111ce 0x2ebc4af8b9f12ae 0x24b42488bb288ab)) (q (w 0x255c1a888e708aa 0x28ec3b84455973e 0x1bc0f082228e23 0x255c22a8646975f) (w 0xb4c4734455973e 0x2ece46783511132 0xb4c467445588aa 0x2eee1a88bb591ce)))) (q (q (q (w 0x1c025b6c19316d9 0x2094096808b01ca 0x15c0cb81930ffe 0x210c0b4816b0726) (w 0xa6c47381790312 0x18cc33986750436 0xd4414f85b10b6a 0x16742298233046e)) (q (w 0x255c2d084f5079e 0x11545dd8899173e 0x121c4eb408b87aa 0x131c34884310116) (w 0x19d43398953062e 0x1684319859d123a 0x2eec44c8b9f12ae 0x239c13985b10b6a))) (q (q (w 0x277a045c45506a2 0x149c072ca790c02 0x25ec540860902d3 0xcea0b5c73f0e86) (w 0x18cc33a867309d2 0x22c4968b9f12ae 0x8e411b85b10b6a 0x12ac2e7408b86a2)) (q (w 0x1dc44e4895b0e1e 0x168448e85571016 0x17542cb893b0a3e 0x11545d9859d12a6) (w 0xa6c4a3808b12be 0x22e1a888e716f2 0x22c14d82370409 0x210c263804e8437))))) (q (q (q (q (w 0x20940798b8f15f2 0x122c188895f067a 0xd441eb8239046e 0x140068b9f12ae) (w 0x22c10b80c90436 0x12cc5af400592b6 0x65c5b64005800a 0x1904319895e801b)) (q (w 0x11d40028689009f 0x85c1a888e7001a 0x165cf89570116 0x247407f855d15e5) (w 0x11cc248848d0ffe 0x7c414d89470c8e 0x122c4af831f13ba 0x233c10b8b9f12ae))) (q (q (w 0x361a888e70116 0x1600680051259 0x3615d862b0c81 0x85c5cf8957000a) (w 0x22d2002c08b042a 0xd4447380050596 0x15ac4e14005919e 0x8dc0028202842b)) (q (w 0x295a002c29b0116 0x2e1c1ab895f02f2 0x24741498ba9070a 0x2ec42498947125a) (w 0x254c2d985b50a92 0x16bc2d880050c2a 0x257a045c64708e6 0x24b41498685170e)))) (q (q (q (w 0x16d42a48bb1128e 0x1430a89530b66 0x80e32385af0b62 0x19cc26389b108d1) (w 0xe1418a895f0c66 0x15245d48431128e 0x1244249892d123a 0x18544a985b30b6a)) (q (w 0x11cc2d785b1000a 0x1a1c02742178c8e 0x2e4458888b4809f 0xdac1c289128437) (w 0x86e10d87fe8467 0x85c3ff408b8116 0x257c467831f05aa 0x190404588e70c66))) (q (q (w 0x22c101821a8117 0x80c02788e68407 0x16c430a89530116 0x29e2002c0050b5e) (w 0x283c405404f92fe 0x14144da87510c3a 0x133c2ea84310ac6 0x80e0e782268117)) (q (w 0x85e12d869f0dc5 0xf5c1e784910985 0x86c17287fe8437 0x196c1858643116a) (w 0x16bc2da895b1722 0x142c688990c6a 0x142ce8b848437 0x11dc15a423792a6)))))) (q (q (q (w 0x285c45a895f0baa 0x86c4a385571722 0x24742cb893b046e 0x24b424880050b42) (w 0x34c119423796f6 0x2e4418588b5104a 0x86c4a3855712b6 0x168448e85971276)) (q (w 0x2e1411b87ff000a 0x251c1c28a7881a7 0x24742cb893b0b1a 0x142ce89530b42) (w 0x10c427e87551466 0x11cc284892d0d22 0xf545ab8a17098e 0x24742c680d311ce))) (w 0x142ce89530b42 0x16d42d7865b0956 0x437 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(2,16712032488),(3,1376296),(5,1053962173398220933),(6,1121523862712123540),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(14,1843241),(18,792726454290980997),(19,972865490711134341),(20,1044931881915957381),(22,1855553423341846616),(23,4503234731599910820776388678795406),(31,572010483352510495),(32,13208337187768711176199),(34,128450951049373550557331463),(35,136905372737737),(36,972869339471618183),(37,113263121064073),(38,576527279736979476),(39,103669558451027056335069254),(49,136905708413157),(53,1540297599322873887),(54,8560081976655388745861),(56,7969898762884168753285),(62,495230423574843420504071676036),(65,386578382959305069783817477890380000296977),(67,1121526065091354820),(68,631422266450292401673656877215),(69,316951037621258199602670673952),(74,227064117133382),(76,1121524411662204999),(82,557139212270719285252192338054),(83,1139548160853319900),(88,114912388505734),(89,3468402265405316653076),(91,72845455238512378637287560),(96,15975105562108967944211),(97,972865490711109768),(98,2596462900193347130604433499627528),(105,16712032449),(109,9187383869000824160409),(114,59489605721532379004811555042629328966),(117,7969754636151019479173),(136,815249949449183366),(151,65289410611503914898604180),(168,2150183033198643116711202311913476),(170,837758051981418645),(171,128453091209504457738747984),(172,1121531562179494040),(173,318541185977412686956187226029941211709588),(180,3992318007128116955696290581956912974882455620),(181,56992942489086142427406511665404493892),(183,13208440776058035019849),(184,21270224078386015904499766872292966448),(187,1843368),(207,8633945517992048844957),(208,8302034753247350349981),(223,1842008535035191302),(224,9408852908468805558425),(225,1148557009174192318),(226,1148557009375518910),(232,9335174030108285902912),(237,10773348923201055662084),(243,8892375604550803300525),(245,887308094182588581),(246,462801633332184017381191570540257448730630),(247,1026919682631049348),(253,10846928735012546469894),(257,1044931881915711525),(258,126455515504774),(260,16912728087),(261,487343506729484181095382454189089465335849),(262,631423777607526361175199858847),(263,7969898751339095335045),(264,1144052859924390009),(265,140203706269886),(266,3800484193328966434857),(267,487301631484059930168359232224634370834436),(269,1148557009912422569),(278,1135017066924613713),(286,1035953266741813302),(289,1053947328648847525),(291,1950149351917895700),(292,76171182140357687318487176),(294,1139539360733315234),(295,3969686470582679748221268326546125840978395172),(298,14093889002891697856559),(299,56494339979132717992911096252432031750),(301,7261830578286269596025549368918022),(312,8633945520740827914385),(316,33249297426088778921197590),(318,126454441230359),(320,136347495440437),(324,3579091737046694469654),(325,8892384591956164354210),(326,8560158544446727987336),(328,8633945523490613641361),(338,139101173366836),(374,16643530793),(377,131957436235919),(381,1053941830285279389),(390,3481969),(393,1139539360263454877),(394,4685981958111477964862),(397,14093884495993535733819),(402,316951037621258201802096492582),(404,188572418900036),(406,8633945526239057166495),(407,9408893426020367302818),(408,7969862721992052097160),(415,911162558709727164256689332241),(416,38689205319407381657157654),(417,67),(426,17614157401381870244437316511660556292),(428,9408924972659309617328),(431,224307217989731),(432,887298196832829572),(433,896305396087570564),(434,124804368744580),(441,262463237744553761983627837444),(443,139650057355305),(445,112163609419908),(446,125358017388676),(449,76473745654669071571763400),(454,2150187984958800258232302042628102),(457,126457663258823),(458,113263121064070),(459,126457663250566),(473,71335183677961896585732297),(476,72544146368541726703468748),(477,631425893670518145924963221666),(483,15053020595190753755202),(485,138553767559237),(488,932334193106534532),(492,119860593524899),(498,1720445434923434075),(499,107598235323386772811522116),(500,126941195970631135958433804),(501,70126110225834137407783044),(506,5801001907481576239178095651897365),(507,1589841045326987352),(518,15237582624165078884425),(520,1013430876934627488),(521,140201759989950),(523,74357498236005667636035718),(525,7969808679346279424133),(530,38386973837475527985987606),(532,3991974965117418938032051443494425045818843140),(535,106390195001530327132381216),(551,1035937876733272169),(555,1860043277463175241),(565,130305551278212),(575,106389936675054052161626144),(576,8892393620597305114799),(577,1540297599323021382),(578,1540287702308691987),(581,17114800360),(590,567611925515237050315930145536877646987284),(592,15237560095721850101786),(593,138554573168844),(594,139654889455711),(595,1878056576125435977),(596,9408852908469007302810),(610,3189150858733424164177580376726053472253952017),(613,38690312137562053356797984),(617,74961998030262588937085009),(623,2555846082366163931527589801771038),(631,1540282754506612767),(632,995352147396837396),(635,8560329674634894049415),(641,136904767946806),(656,222108194734179),(676,1121527164670107874),(680,1071984270166769830),(681,7969898756287098986646),(682,140204444623077),(734,1639371844329504812),(735,1639370194458083372),(739,9335137996364538290345),(742,1080994217999302828),(743,186923755470921),(744,623994626362167588914137006252),(750,14093889002892771844158),(753,13503521126143398363182),(756,62870599741582824055120008),(763,31435871794171488485277716),(764,1144046262788145326),(765,1144045712428351662),(770,1121524411662123108),(772,3481959),(775,21269940112270350741253668589885849632),(785,16711876787),(792,124806717800596),(807,995347200601145364),(811,1144045712428294318),(827,1148555360644874430),(828,1040442026653720711),(829,188025011970118),(830,77078245480481981489201327),(842,1751936540138848260),(843,16911867929),(844,99517077127208),(845,2941269),(846,1787965337157812228),(847,1823994134176776196),(848,1842008532686258180),(849,8633945510295266107537),(850,194069977038868),(851,3547445),(852,227055460089926),(853,1751958533056086060),(856,1031423831812808851),(858,3547409),(859,14352044320389790793794),(860,14499618272979467206722),(862,3350805),(863,163424406791147737239764647940),(864,3252503),(865,3350807),(866,3547417),(867,911162558709727164257830248496),(868,136905774579814),(869,3350811),(871,3416349),(872,21269940112270350741253668588879085585),(873,3547421),(874,3383583),(875,250092300385911634847986851862),(876,3547423),(877,3350817),(880,3252519),(882,14942340130748496445506),(883,125359158239381),(884,1144046261780881473),(885,12544812889798481444884),(886,17677103208383849787221779917033385037924235356542763618648096),(887,2596448044912912640072126820515857),(888,9335137999664684048585),(889,262470492037476332790507159556),(890,1589840493960429638),(891,136905708413097),(892,314470925933343356385992507424),(893,257522661258156416915615301654),(894,3547447),(899,63639386761100925068469608393353134146),(900,3547457),(901,99135754568064471581401156),(902,247610980104290664207699984388),(904,197368243322900),(905,252563344724350999821138575364),(908,16644571177),(909,564558690190726476145973444616),(910,7748766872050519959116362566647870),(911,229256362475570),(912,1026900988382969956),(913,1121531562649387177),(914,900800198816596040),(915,864771401797632064),(916,138548264091780),(917,1143994578694602878),(918,2271892346101135253292025345753104),(921,136904701649049),(922,3394507171931351056396),(924,3514709),(926,8560320682280187363476),(928,1035933472311009344),(930,136905708413129),(932,1080983771162443888),(934,1540287703315718166),(935,80273342496822),(940,3514721),(941,106113073053720),(943,1035908187637710950),(944,684627416702812184),(946,3481957),(947,136904701681880),(948,72846340934460285912645768),(950,2924853),(951,1139516819871432732),(953,7969714103204348756103),(954,1612345298226061350),(956,9076883578782177681577),(959,153825244147689483557369369362417890902020),(960,76473450466229846036521136),(963,15975456864323064168480),(964,869299193432563872),(965,83566440816664),(966,139104060407987),(969,227057339220018),(970,657604719426961424),(971,572010483688054813),(972,106390194929467784755159071),(975,463926291855605782),(979,9335065932722111774748),(980,1117012568181407864),(981,9408893443614701092999),(982,9335178533160573698252),(983,13208413748962578186278),(984,8855301951524280041616),(994,1031423831812767891),(995,13134590746619634556964),(999,1148557009375502556),(1000,72846082639502610793832584),(1010,1878070870179274802),(1016,881489781753121847771413585988),(1017,12080586817),(1029,13208364209916567371849),(1035,1032544755960121347877407989797),(1036,1035937877538168884),(1047,92369178271784),(1051,972885831676248197),(1062,9335137996365679403184),(1064,140204444623079),(1066,13208413748962577801223),(1068,1085494515534733448),(1070,8301940149613870915734),(1071,77078356160941473930887326),(1072,136904701452441),(1074,108203546837467422882455593),(1076,13208440776058035019846),(1078,115457101755155197662339103),(1081,8855473082259450224692),(1082,77077913385024565716205728),(1084,500916914047738640329096488782097111679042),(1086,8412584591856111484944),(1088,8560158541147924627616),(1093,9408979023553701355727),(1094,1144039663100477509),(1108,576527279736995862),(1120,16913072217),(1121,8855464075059792781364),(1133,1080989263015518262),(1145,1080989268317249641),(1146,1144046262788145329),(1147,1026930674324283446),(1148,8633945523490613698722),(1149,1135039062794510441),(1150,4685981958109867065366),(1151,136905171460325),(1152,3726656651649179852805),(1153,1080990362527146085),(1155,8412616116501197168692),(1157,1116972980930379896),(1159,1135032463845695593),(1160,70126110225834137407889544),(1161,3837251568591855362068),(1206,11275280449),(1207,1540287703919870025),(1208,1540287703919820879),(1209,1080990362527146038),(1210,210562785673238),(1211,69823140833611887920095368),(1212,54407307126829604659429416),(1213,3416421),(1214,3383639),(1216,115457101795693092269465662),(1217,16711999717),(1218,115457138711699237825658942),(1219,13208364209916567396390),(1220,3383679),(1221,38387564200844279685627926),(1222,1535784104560762918),(1223,1540271209433194527),(1224,1067452075250319412),(1225,33853944744784538091667493),(1226,1139547611097506012),(1227,13208364209366676987945),(1228,8302007698110253547656),(1229,1144053405720756288),(1230,13208364209916567396422),(1231,1121515614495309896),(1232,977365239832772680),(1233,977347096280104984),(1234,136903694819497),(1235,70730462455180858096132256),(1236,2810197),(1237,136904567431369),(1238,869283249036984350),(1239,65287639638491247896166430),(1240,103670111835338168452448336),(1241,1531277205727543364),(1243,188572150300692),(1244,423386748182626324),(1245,544987236656513044),(1246,106389936675054051356319776),(1247,115457101795697489711996990),(1248,572010485164589076),(1250,3837377681476855341064),(1251,2941271),(1252,3416405),(1253,2892117),(1254,8597047495454515265576),(1255,9335137996365948010692),(1256,103668968123693699798007840),(1257,38689205319407381657468960),(1258,1080973869248733255),(1259,2596388618048038926263045560074272),(1260,103064505213886385210654752),(1261,8006751703237483102272),(1263,13208364209916567396425),(1264,7121168378863580069916),(1265,871548175221081539510446325777),(1266,1139516270988230684),(1267,8006697660043565269044),(1268,1013420427815624854),(1269,8892344074403931488409),(1270,115759370103550851404333136),(1271,13134635780416750518308),(1272,12654961887705280823366),(1273,262470492037476332793191841836),(1274,810740295594737689),(1275,1121531560635736217),(1276,77078356138428975835119791),(1277,1148524019664019609),(1278,8560185559446818193543),(1279,12581165904211053658180),(1280,31435797993684394429415444),(1281,103065648925529754084966432),(1282,6641553030194527731764),(1283,725165861937872960),(1284,725165861937872926),(1285,127554691555464),(1286,812122821762973238486863740936),(1287,3383655),(1288,8634116660276118233255),(1289,9335137999664684245168),(1290,1819512527466643500),(1291,17114800344),(1292,77077655076564336978944157),(1293,1148557009912316094),(1294,314470321470415540720478142508),(1295,1085473625820438688),(1296,589330189420618157237992784041),(1297,544987238132531220),(1298,8892235973167320187016),(1299,3800484191129942917140),(1300,188022796787734),(1301,628941247145531512119742349454),(1302,3449175),(1303,71335183677961894102401192),(1304,210562785673286),(1305,3449161),(1306,21269757543346214365297005674463756296),(1307,1148557009711120606),(1308,129662016957052695440130080),(1309,229254080528404),(1310,1540300898059354182),(1311,2793801),(1312,103064763441275221303672900),(1313,9335097462319832735908),(1314,1540282755513245715),(1315,107598235332395619655786537),(1316,628940642424295230179183345806),(1317,3514711),(1318,1531277205525930013),(1319,16712007911),(1320,15053020599040051101762),(1321,1026930679088717888),(1322,103065648925530853865095200),(1323,38690312137562603112677408),(1324,1148557009710989502),(1325,3514697),(1326,83567246221336),(1327,1531279404817907785),(1328,98966515687445),(1329,1080994217999343788),(1330,1531277205525733396),(1331,1085498367919587409),(1332,1026930678283411508),(1333,125357747904566),(1334,1540300899669893193),(1335,812122821504678280811744927752),(1336,139646432976921),(1337,14610298737421724516418),(1338,8301940149613870915732),(1339,3023201),(1340,99136086627472196929921094),(1341,2924873),(1342,12886376473),(1343,864790088797052953),(1344,3481929),(1345,31435318265738591692029960),(1346,9335097462319832473764),(1347,30226798274494133749325845),(1348,1531277205526126660),(1349,12544920962997009711124),(1350,16911966233),(1351,186930197921880),(1352,12886278169),(1353,1148557009711120574),(1354,163423802254450953630540414980),(1355,85768417288246),(1356,227055057289238),(1357,74961665718648338935627924),(1358,70730462351580472668340383),(1359,139649252048961),(1360,123314603042287727034376258),(1361,9187383865151929393300),(1362,14610298741271156064322),(1363,1148539963522293935),(1364,72845455238512379174199438),(1365,1135012667871666289),(1366,864777994169147415),(1367,105557411668009),(1368,316949223900460359985593450528),(1369,16911966261),(1370,136904768561305),(1371,99136972084698533870510150),(1372,96718788444595699803488273),(1373,4685887374268536373268),(1374,98966247776308),(1375,9408893426020367376546),(1376,14093889002893577035807),(1377,38386641715003663019458591),(1378,12953493558),(1379,9334917291937800888384),(1380,70729281746451704482889873),(1381,85765531050005),(1382,163423802254450952530827460612),(1383,115457138711704186299146334),(1384,2150128559605231334346751075393563),(1385,106390194929471083827011616),(1386,4686017992406524485654),(1387,9408884439712303276198),(1388,16712081639),(1389,1121523316177813670),(1390,1540300897455104031),(1391,812122821762932697843544236040),(1392,1531279404549349396),(1393,1144050652847792159),(1394,188572418899988),(1395,423388948413464596),(1396,106115020210338),(1397,1053948427355046045),(1398,102767107283366575902031892),(1399,5050896929400698201173840856662047),(1400,33249297426088778719870998),(1401,257522661258169927714497413142),(1402,869299739899117598),(1403,103669226351078687398985736),(1404,38689205319407381657157652),(1405,463921344053166100),(1406,136905708282009),(1407,188022797180950),(1408,6494042136800291520647),(1409,32644834507279763644121108),(1410,21103725755664602793293956060455157782),(1411,10604437637),(1412,12953493667),(1413,131951999451159),(1414,2150158270770895451292580360273924),(1415,38387564200831633624137759),(1417,13208422760010325221446),(1418,115457138711697588155244575),(1419,9335065929974206242976),(1420,3449189),(1421,139650930221182),(1422,1139539361538621602),(1423,981897982156210240),(1424,16644472873),(1425,136347495342121),(1426,111229919737759704493654096),(1427,981897982155882520),(1428,1135039056150732897),(1429,186923151458371),(1430,711654512695975969),(1431,8302034751047723458720),(1432,139104261415079),(1433,2150158270771006118223683948429316),(1434,138551418593308),(1435,12953493532),(1436,1720445434923409502),(1437,139100368494656),(1438,1080973868241920017),(1439,139104999932013),(1440,19949305399692064763060228),(1441,12953493678),(1442,1135012667871666273),(1443,1603340298196131908),(1444,1080990362527146057),(1445,9335169515514481582200),(1446,1121523865060425782),(1447,9261373541367982907558),(1448,1878059875465732164),(1449,15772057721),(1450,1135039056150536257),(1451,77078245493997728710770894),(1452,13208945174268498190374),(1453,139100368060444),(1454,1139510218037370934),(1456,1144046262788169902),(1457,196269000294468),(1458,99517748903973),(1459,15772156025),(1460,108202698242201285109932039),(1461,9408961004756541432034),(1463,16712122457),(1464,1540282755513245727),(1465,8302007724501753921695),(1466,8892344075504450085024),(1467,1540279455770402841),(1470,136904701681775),(1471,38690312137560402881421341),(1472,140204444491929),(1473,1585336894332870685),(1476,1148550411030347951),(1477,77077212210581484134981782),(1478,1616848897585168457),(1480,15772164277),(1481,38689205310397979553931286),(1482,38689205310397981164560413),(1483,16712122473),(1484,4722911475605470642246),(1485,1148555360108077278),(1486,2810143),(1488,126457663250583),(1489,9408924951216282394777),(1490,99135754595086069412732996),(1491,9187491964736656031892),(1493,6235715653377287422097),(1494,136904768807128),(1495,8560104494653659881605),(1496,136904768757913),(1498,15772155945),(1499,76473118411324069437014148),(1500,708130114626322905633826979857),(1502,8560081976655523029127),(1503,1878068121399910453),(1505,1044962122512498852),(1507,76775091584784699388862617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c423e84cf09f9 0x1dc44e485ce8467 0x257c2ea84ab13be 0x16bc2da865b0436) (w 0x24ec2c689470aae 0x254c2d0891d0b2e 0x164ad80050b3a 0x149c10dca7b0749)) (q (w 0x160028898846f 0x2ed2045c47d0115 0x27ca002c00501a6 0x2b3a069c5bb0b72) (w 0xa4e1c282399462 0xa6e0f880590449 0xa7e06c836b1475 0x14aa15ac6ab0ef5))) (q (q (w 0x1320eac1d506e2 0x1a8208ac8a9022a 0x260219dc0f901fa 0x255a19ec5d51626) (w 0xd465c8800516ce 0xd440028b5312ad 0xd460768a9a800b 0x1754567861d0a85)) (q (w 0xf562688b70879f 0x96612c825d0a85 0x8721ebc02b06f5 0x12da229c1f1039e) (w 0x1ae222ac6b70e96 0x10c54a44b7895e 0xdbc1f3845e8987 0x16be34688d087cf)))) (q (q (q (w 0x11fc1fd84ad14e5 0x11e44de846915a6 0x139c58f45b18d1e 0x16d618289e48b67) (w 0x20d22e7c67f10f1 0x7064ed88ef0382 0x19e07380670e51 0x19ce1b683810de5)) (q (w 0xc144b589fb1091 0xe240f989f28d57 0x1b0c000810a83e7 0xf8c1a18a5102a2) (w 0xc2c4084001895a 0x2c8456287188e03 0x2cda387c2db0c72 0x2b1445f474b8966))) (q (q (w 0x12bc25a86f28ef7 0xeb44ed47ff81ba 0x237c28b85150842 0x16b42d58792904b) (w 0x22661b483c69087 0x24ca45ac3851245 0x192c1e348cf860a 0x19bc336840511cf)) (q (w 0x192c2028454923b 0x24b634189bf0cde 0x19cc543864b0f25 0x24ee068836b06d2) (w 0x235c53587cf11a1 0x254e2908792928f 0x255e409830b117d 0x256e48a84bf1035))))) (q (q (q (q (w 0x231a3d3c7a711bd 0x7043f7495f803a 0x226422f41c191be 0x297c5a387fe9133) (w 0x233c456497f86d6 0x25fe1c0897e936b 0x22fc46a83050e01 0x11a401084c2937f)) (q (w 0x1e6c4e4897d08be 0x11e431d88a90f3a 0x62435f44c38686 0x24ac25f88229387) (w 0xda41c3867293bb 0x28c62478b7493cb 0x11ba543c1a71011 0x7d42a34ad38206))) (q (q (w 0x19942ea89529623 0x2c4e0d2883292a7 0x1ffa5a9c62d0a61 0x17c451b4b5f819e) (w 0x238c1268b678c6e 0x2db6002830510b6 0xcba1d6c0190759 0x1411d432f800a)) (q (w 0x269e00289a68477 0x67a196c0050659 0x142e8419f800a 0xc4e00283128ba3) (w 0x2baa17dc00505f5 0x140444aeb800a 0x90e00282428113 0x2c7254ec0051539)))) (q (q (q (w 0x141264b1d800a 0x836002820c849b 0x2a564c0051591 0x14148400b800a) (w 0x4600280108523 0x1eaa00ac0050029 0x1455f47ab800a 0xeee00283ba957f)) (q (w 0xa2a138c00504e1 0x1443a428b800a 0x1a8e00286a290eb 0x23e250cc0051431) (w 0x140ad48f9800a 0x28860028a2082b7 0xeb2002c0051421 0xf7428343ad87be))) (q (q (w 0x2b343508193078e 0x1afa1eec0210686 0x1ca21efc3430176 0x2b360988a11821a) (w 0x6e41ab826515d1 0x1d3405d80e296eb 0xd0c1e381510d7a 0x6ac3f141518042)) (q (w 0x84a35ec9ad0fee 0x1d325bacabf16ea 0x4b44ed8b7981ee 0x2dcc58f4b7b826e) (w 0x2e1625c84bd034e 0x11924dac9b511bd 0x110c2e64b8796be 0xc3c289865b089a)))))) (q (q (q (q (q (w 0x543a745cd8ca2 0x123c2e64b8f8016 0x20be387882e9723 0x20125cfc5eb15d1) (w 0x2d0a5d4c8d505ba 0xbd447c4bb38506 0x1af419a8357176b 0x1f9c3f788070fc6)) (q (w 0x2eee59a88ec8d7b 0x2352060c1390181 0x2ecc3554bc185ba 0x1aae5d4870f000e) (w 0x2ece45d82d111a9 0x29d449146ab8d56 0x2e8c45b4bc59266 0xa5c4684bc99062))) (q (q (w 0x2f241688af506ae 0xe9257ac70f000e 0x23b25e5c40307fa 0xc0454e46ab8d56) (w 0x1c3c0034bcd852e 0xa345cf85d0979f 0x2e7e14b807b0b3e 0x2f46004800f0e51)) (q (w 0x2afe5da8abf06ad 0x24cc0dc8bb590fe 0x1d325eacbcf17a7 0x2f545d94bd79352) (w 0x25ac5d486ab09a2 0x1ec2cf87688d57 0x23744ed836717ab 0x2f6646f8a5f08be)))) (q (q (q (w 0x11343b486e70a25 0x1aac47646e78b3e 0x2ac4217877e8d57 0x18ec3d1875906b6) (w 0x78c2c9873c885f 0x72c0e382ba8ed3 0x77c2e185388397 0x220457445c38b26)) (q (w 0x2f4455f477f83c6 0x250449986b10372 0x3c3a74bd19176 0x89a5edc0130012) (w 0x1fb25eec37b00de 0xb741524bdf85a2 0x2f7a5f1c75b17c3 0x1aac5f18be585d2))) (q (q (w 0x2f9e18587e097c7 0x23e25f0c2e917c1 0x20c45f4c9fb05f2 0xb444ab4beb90a6) (w 0x2f3c1828beb01be 0x2fb626886ab17c6 0x2f2457a82d11625 0x1343458007060a)) (q (w 0x2f8c38784d117da 0x23e41ab4af58d56 0xbe45f6c32f1627 0x214c5028bef8612) (w 0x2fce0dc8bee97e3 0x2fc41688bdb118e 0x27860d289e097eb 0x24007830b002d))))) (q (q (q (q (w 0x5e4f08bef0026 0x2bd45e7830517e9 0x235a57acbe30d56 0xc1445e8be385a2) (w 0x22fa57ac6ab15ea 0x2fde3f78bf585ba 0xce45c44bf995ea 0x1a2c3774b89849a)) (q (w 0x68c3e68b8911d2 0x1bbe477885b02f2 0x19d41328b310439 0xaec126862b0672) (w 0x43c393806f03c2 0x18e43778a9b021a 0x13d4477865110b6 0x229416888be8ddf))) (q (q (w 0x11e406486ef17f7 0x2292377c70f1112 0x22fc47482d11712 0x216c377804d0d16) (w 0x1344377c83511de 0x2fe457a86ab098e 0x18ac155885e97fb 0x7e41f386f28557)) (q (w 0x1cfc37d89c912f6 0xdfc109846f062e 0x2c7c1be83bd0bea 0x173425c84bd0a22) (w 0x1e7c46e89db00f6 0x217c31b88e30a3e 0x78417e824d11c2 0xaac15d81cf03c6)))) (q (q (q (w 0x20d426d84d7020e 0x23642638479034e 0x222442d88bf11be 0x1e7c4704bff8e1e) (w 0x73c0f180f71803 0x9bc15d88e302ea 0x2964109862b0c6e 0x30044714c038672)) (q (w 0xaec31b81cf03c6 0x20d4155885f020e 0x237417e824d1806 0x33c45f8bff14ea) (w 0x131c188881501ba 0x237c42d870f1112 0x5d25ffcbfb0192 0xbe08780a1005e))) (q (q (w 0x20d404284db0105 0x6dc0d381530f9a 0x702050c8d902f2 0x43457d81470972) (w 0x238c0ba817301ee 0x2964109863704de 0x44c477815d0672 0x12e400841c191be)) (q (w 0x146428a87270876 0x1ec58b80710186 0x238c1c288dd13b6 0x217c083863708de) (w 0x94c05081c1106a 0x205417e824d117e 0x1c3c44484c70622 0x1cec36988df10b6))))))) (q (q (q (q (q (q (w 0x2ffc231873112fa 0x2bd44778bf917fa 0x2bd45fd84790d56 0x228c06c87ec8143) (w 0x106020825a8383 0x2352355c2d11175 0x2bd605088d985ae 0x1cf60f185990e79)) (q (w 0x4ba5e1c5851785 0x6c453a412f891e 0x1fdc06c88ac97f3 0x123c03d87d097f7) (w 0x2ff616b87ec8fa3 0x2ffe05082ef0142 0x30062c985c10a71 0xdfc1c589771195))) (q (q (w 0x282c5c488d09807 0x232c3e5858f086e 0x11bc07b88551756 0x2ac41ee84211806) (w 0x1ec5ad8193019e 0x44c1578833118a 0x1e6c507897d0192 0x117c1b387a30eb2)) (q (w 0x1e744e48a5f009a 0xf7623c868f0c76 0x235a42ac2d70141 0x131c5e7885507ba) (w 0x13342688bff15ea 0x11ba1eec0a10992 0x64c2174855870e 0x1da418888d11026)))) (q (q (q (w 0xb5c1b3868f1192 0x117c01083dd179e 0x1343ce80c91392 0x1334264868f0c76) (w 0xf7657a80a108f2 0x23444be868d0059 0xf141bf859f08de 0x4cc28880f7077a)) (q (w 0x123c03d8a750b9a 0x11e446388d714d6 0x32416b802d86ce 0xf7457a80a1098e) (w 0x10be5ff8525179e 0x2344558c48f17a9 0x1a3416b88c714d6 0xd9c5e7842f009a))) (q (q (w 0x14941ee8bff0142 0x232c28f852a885f 0x217c15d8637039e 0x72c5c482fd0556) (w 0x1b9e24786e697ab 0x29cc26f81390d39 0x114405b4139893e 0x21409c40b7836e)) (q (w 0x2f2c05b87cb1202 0xe403286e7118a 0x53c0a9874f00fe 0x2f5406480e701de) (w 0x235c46388d116b6 0x25b416b834d0d1a 0x2a043b2879d0c76 0x1cec39b89c90da6))))) (q (q (q (q (w 0x11e4292842f08be 0x2bd40508345098e 0x1fe1ee8bff0686 0xaac05bc33914b1) (w 0x72c15d824d0c56 0x7f4111413983c6 0x23442c9814f849a 0x1d3c346800f00ca)) (q (w 0x4e406480ef009a 0x221c46481e30d62 0xf761a2870f11ae 0xcdc10982f302e9) (w 0xbce106823b0c6e 0x2ada19bc3391715 0xb5c1ee442f8842 0x2bd405084c700fe))) (q (q (w 0x37c3f5407f97fe 0x19f21eeca610fc2 0xbca24fc6370672 0x42442a42f3866e) (w 0x2824543881c8cfb 0x1fc3f980a08dcf 0x6740d187c080ff 0x20240d687c28143)) (q (w 0xbbc5fe40a18142 0x2ea41828bf70f87 0xc0c16b88ec90ab 0x204a504c82b11aa) (w 0x28242da831105ae 0x1e82504c07f0966 0x2d6c46a415782ae 0x16dc0ab863a950f)))) (q (q (q (w 0x102432d85af11a2 0x194445f8b8907fa 0x12d446a8ac509be 0x11e44198857150e) (w 0x1fc24d84ab098e 0x2eea0abc3431412 0x2f1444f45af8b6a 0x2bd616b85ae956f)) (q (w 0xb5c4da4b8b82ae 0x69c16b8834936b 0xdac5e84ba98372 0x1c3c55b88ed074a) (w 0x2f1623c87431502 0x2db409c899d11c1 0x1d0c3048bc5060a 0x2dd25e2c70f0d32))) (q (q (w 0x2dd647687290026 0x72c41a83370499 0x1bc0328b75060a 0x2f1423780f7025a) (w 0x2dd6387869908f2 0x23b4394800f157d 0x9340878336978b 0xc1441a885b0e4e)) (q (w 0x2dd407380ef178a 0x2ea416b870f0d32 0x100c1fe8409136a 0x55c5c584b509be) (w 0x282403f849b098e 0x8920abc8550686 0x231a1fec2990b3e 0x2f0a201ca09136a)))))) (q (q (q (q (q (w 0xd9c529840983c6 0x1e7c5c888c48937 0x4e415d88c9039e 0x104e130841289bf) (w 0x7f41f7821d0022 0x1d3c28986998952 0x49c09482b902aa 0x28024dac0e701de)) (q (w 0x73c082851f16be 0xaec26f88c9005a 0x136c1a184790272 0x22fc5ad870f110e) (w 0x217c31b88cb0556 0x57403f84ab05fa 0x19434c44df898e 0x26d43a781450a2e))) (q (q (w 0x137c07380ef0572 0xbf4126885f0c52 0x19445ad81490cb6 0x221c42b88d5158a) (w 0x1fc25584c70e1e 0x55c0ae88551412 0x276c2e644df8806 0x23840e7879f11ba)) (q (w 0x1a665b681390576 0x104e58f84130439 0x144c25481fd07de 0x49c09481550e4e) (w 0x1a6407380ef0572 0xbf4126885f0c52 0x216c32882ab0cb6 0xb5c0aac1b911da)))) (q (q (q (w 0x57403f84ab098e 0x2ed24dacbcf020e 0x7f42094b75860a 0x18a40a287270952) (w 0x39c07782b90256 0xbf4126869910be 0xaac28b851507de 0x23b442d86510cb6)) (q (w 0x2bd40a482d716ea 0x137c0838bcf136a 0x21540ab815d0806 0x282403f84ab098e) (w 0x1ec2478132828b 0x51416e87ea82af 0xbdc1838bec82bb 0x2fac16b88a485ef))) (q (q (w 0x22ec387888509a2 0xc1e0a288ad02ba 0x13d416b8bf11149 0x22140ae88bb060e) (w 0x51445181450e1e 0xa1c147823a828b 0x8862cf822102bb 0x512183c2e90fd9)) (q (w 0x215c189440397ca 0x5c17188be8827 0x5e38788d5110e 0x12a64f0819d1069) (w 0x12cc20182d1002d 0x231c0a2807f09a2 0x1fe0df8464802f 0x5e0a282d1002d))))) (q (q (q (q (w 0x5120d9c1b305ed 0x6c440a4403860e 0x154c46e44df8372 0x6e445f462993b6) (w 0xb8c20180170d33 0x2fbc46a4017828a 0x215642b88bf0807 0xb8c00b870f110e)) (q (w 0x5e0a282d1028a 0x2904232414591ae 0x25ac16b899a936b 0x22f24edc145002e) (w 0x5c0a289db05a2 0x5163ad87ee802f 0x228a4edc305117d 0x1a3c1fb4a098ef6))) (q (q (w 0x11e40bc8a0908fe 0xfdc42a882e87ef 0x10c08a89c287ef 0x2cac234847f0042) (w 0x27244be875908be 0x1e743cd87a30176 0x1a3c31d88a9009a 0x26fa08ac47907ee)) (q (w 0x1fb208ac1150966 0x5c08a83f785de 0x3841ef4115860e 0xb741688144905f) (w 0x11fc0c984c2937f 0x11fe347847908c6 0x45608a82d7137d 0x22fc261c1af1025)))) (q (q (q (w 0x22fc201cbdb0806 0x1ec2cf83be937f 0xd9c1bf839b11ba 0x37c4df49c38842) (w 0x26fe3878a23000e 0x1404520c1791535 0x1343d180c90eb2 0x13d423c86390c76)) (q (w 0xd4297837c95eb 0xefc113861b07e6 0x10cc462807b0b3e 0x108446887cb052e) (w 0x1a2c0bc81b509fe 0x1d4c234837f10aa 0x293439889c912fa 0x2c7a01ac4790806))) (q (q (w 0xd445f44038976 0x26fc07b8bcf15ea 0x23542618bee806b 0x22fc387888717b6) (w 0xd650480350966 0x12ee45480f715e9 0x2ca43b48b9f0795 0x130e1b388bb10fe)) (q (w 0x186402a854b072d 0xd6451283bf0a5f 0x10cc455807b0b3e 0x6d427f87c90842) (w 0x22dc5f7829702f2 0xd9c261830510a6 0x3244e4875108be 0x288c168873f12fa)))))))) (q (q (q (q (q (q (q (w 0x12ec345847908da 0x2ca45d182088987 0xc141688bc88a97 0x1a2c26181070a96) (w 0x6bc55f44c38976 0x152e43f882b1176 0x214c40881af17dd 0x12cc168854b060a)) (q (w 0x5c08a80350986 0x174c4ce44c3979e 0x71458f88e30de2 0x2e240b384ed09d6) (w 0xd64297416790b6 0x59c0de829907fa 0x13fc21089c3077e 0x1da447084f502f2))) (q (q (w 0x5242cf807b06ce 0x2cc437841678b6a 0x13ac3938b1f175e 0x2e24276810d021e) (w 0x18620dec59f10b6 0xbf4126815d0bd6 0x20d40c084ff0842 0x16d40b3812d037a)) (q (w 0x1da4529807b0b3e 0x18243a8845f06ce 0x25f406488a51392 0x288c168873f0e86) (w 0x2d1442d847908da 0x59e25d868b11d2 0x6f640a84a906a1 0x1bc430d82650499)))) (q (q (q (w 0x2c7a0e2c5c5088a 0x20d437784eb09da 0x59c08384bb168a 0x2f3c2618017006a) (w 0x17ac30b4167822a 0xfb417e824d02ba 0xd4632885c50cb6 0x1a2c474885b02ce)) (q (w 0x4545e784bb168a 0x22920b3c4c3002e 0x130c0b383ed85a2 0x59e00b8115006a) (w 0x12cc47685b507d9 0x5c01a84c302ce 0xb8c23f4035822a 0x1e8c3ac879d1392))) (q (q (w 0x59e34784790c76 0x235440983111145 0x7f404f805687fb 0x12cc16b83fc888b) (w 0x454089803502ce 0x6242d84115802e 0x2ec070882f0d3a 0x11e423480430686)) (q (w 0xd4171811487fb 0x45656587ec806b 0x11fe50482dd0289 0x22fc45181b9157d) (w 0x22a2254c8c710ae 0x2fc445d44c381ee 0x12a45e7452f914a 0x6e40e58abe8953))))) (q (q (q (q (w 0x2f64470468b919e 0x1a3e22f83670ed2 0xf14029858f072d 0x1bbe272850f077a) (w 0x15062a085ff0f8d 0xef428f81cf06fe 0xaac28888e30576 0x123c377815516ce)) (q (w 0x2384529807b02ae 0x237c0d388ed06ce 0x172458f45118d16 0x18c427284e10a6e) (w 0x932378c1e30272 0x1bc45298a750a22 0x216c476868f11d2 0x117c1b3868b11be))) (q (q (w 0x3244e4897b0c12 0x11b4511873f0e86 0x2dd2288c4791152 0x126c3a0468b935a) (w 0x25f422f84690e83 0x11e43ce879b1392 0x2e2447449bf8732 0x23844e2843511da)) (q (w 0x1943e687270d62 0x4b45d5805900de 0x270e0d384e910b6 0xa3c1878aab11d1) (w 0x80410681dd043a 0x11a41c288e30c6e 0x1c9c398806512fa 0x32407380ef08c6)))) (q (q (q (w 0x26fc31d83371386 0x20d427481a70c52 0x41c34588df10b6 0x83623c851101ee) (w 0x2a4a147c30517a5 0x238c18b86370be2 0x149c0a5851f02c2 0x1312288c8ed08ca)) (q (w 0xafc160849d0456 0x267428f87af0bae 0xef42c7837f11c6 0x1174529807b078a) (w 0x172447488e10a22 0x9342db83f30b8a 0x143c286865b163e 0x55432884e509c2))) (q (q (w 0x1f3441a84b511da 0x5e40db81a709be 0x216c46f84ab0686 0x1b6401a820d051e) (w 0x1cfc4bd89c90e8e 0x5c23687430c12 0x1bc4529415588f2 0x13a45b644c586ce)) (q (w 0x149c288851f106a 0x1944126865b0b6e 0x11940a6885b0956 0x13942708b1e89bf) (w 0x137c47081390b92 0x16bc328865b098a 0x237c2558a7511da 0x27243a386d9051e)))))) (q (q (q (q (q (w 0x11e4236873f12f6 0x146c2478a52898b 0x84c3d583ef0b92 0xa1c14287b104ca) (w 0x93415c81fd043a 0x23b4328830f0cb6 0x3bc232872700ca 0x55426280c901ce)) (q (w 0x11e4236873f1392 0xa3c42d88df0956 0x55600b8035041a 0x25fc40a814102b5) (w 0x25ec4be8aed08d2 0x209438b87151392 0x1c9c35888e114a6 0x4b402c806f00ca))) (q (q (w 0xe6442d834308f2 0x50646f81a70c52 0x69c19b824d11d9 0x3dc083883509d2) (w 0xa3c46f885b02aa 0xd423f84a9179e 0xd423f8bcf0a5e 0x1d820adc7c302ab)) (q (w 0x3c63f080e901e2 0x1bc3eb86b10f29 0x2662106c06500ea 0xb5c463428f891e) (w 0x29ac377802c866f 0xd9c46a88d10ed2 0x29aa016c123024a 0x48e1b388d10ed2)))) (q (q (q (w 0x48c53a802d02ad 0x1cfc06489c908be 0x288c4b682d70d1a 0xb623c88a908da) (w 0x14d2254c70f110d 0x232c31884c58b0a 0x2314535838503c6 0x117c23484df86ce)) (q (w 0x1e743cd89c912fa 0x2e3a288c4790c76 0x222c297c4e10f56 0xd4446586371736) (w 0x23144688651070a 0x25f423485af91aa 0x1a34091845f0e62 0x215c0ab851108f2))) (q (q (w 0x1f442d7451181ee 0x11a42d7c37f11a2 0x134398868d12fa 0x12a428880c908c6) (w 0xb6016847910ae 0xe1431884c51299 0xd9c1e5892303c6 0x69c18782f28953)) (q (w 0xb2179c1cb09d2 0x5540ad833705ae 0x228a016c017006a 0xb60aa802d05ae) (w 0x1316226859f0c31 0x14465ea84e91065 0x131446281230dae 0x5742f580a71192))))) (q (q (q (q (w 0xbf41268b5b11a2 0x2f3c46a86510396 0x11e4236873f12f6 0x57430882268b8b) (w 0xbf415c83d90e92 0x2354328865b07de 0x104428a851b09c2 0x171408e8121023e)) (q (w 0x1444464411f979e 0x23440a580a702c2 0x119446a865116b6 0x1b645e781570246) (w 0x1cfc4bd89c90e8e 0x12ac08f847908da 0x5742f584c4823f 0xbf412688d1128e))) (q (q (w 0x47c064846511aa 0x1a3439f89c910ae 0x22a42368349069a 0x12ac5e7834508f2) (w 0x2f54272852e823f 0x29c39f88c912f6 0x16bc468848306a2 0x2f3c46286510246)) (q (w 0xe0426f8b868243 0x4144e4897d08d2 0x18ec419879d0f36 0x4842fe868d05e6) (w 0x55c46a8b5b118a 0x2f3c1a1834508f2 0x47c07b88570956 0xd40aa802d066e)))) (q (q (q (w 0x2e62090c15b002e 0x234402b868d06fe 0x7f410e828704c6 0xae4126874f00ca) (w 0x48407380ef11aa 0x2f3c08f80f710ae 0x56c016833708f2 0x5e00b803502aa)) (q (w 0xf041de859914c5 0x5a016c07b091e 0x2e1a00bc15505ae 0x12bc23c838113ca) (w 0x55400b87f280af 0x30615380c0802f 0xcfa08fc2d1118d 0xd408f4121886a))) (q (q (w 0xc1c00b4035802e 0x23208fc01705a2 0xde01b85c90b96 0x1c3c443869910a9) (w 0x47c01a801705a2 0x23642e8922806b 0x5e00b82e30069 0xd600b8b1b11dd)) (q (w 0x22f208fc4b31059 0x2f8a01ac017006a 0x235c16b8035002e 0xb1c1e74017802e) (w 0x2d7c3508898806b 0x27244be867d0297 0x84431d879d0f36 0x129406e80cf179a))))))) (q (q (q (q (q (q (w 0x2cdc499887f156e 0x11e40648ac5060a 0x13541a1865d0e1e 0x133c26e89ad09b2) (w 0x2b4c3504155802e 0x119433e836d0952 0x12d44e4897d078e 0x18ec026879d0f36)) (q (w 0x129453a8bcd0422 0x2cdc499887f156e 0x1c3c23c8ac5060a 0x136426a83430cba) (w 0x5c26784dd135a 0x23e4113415b82aa 0xa9e0f182f50b32 0x11bc4a9839b0b9d))) (q (q (w 0xdac35081030552 0x1b941e3846506da 0x248c4e4897d061a 0x1e743cd87a1096a) (w 0x26bc31d804d091e 0x19408789630422 0x20ac3948bcd0072 0x197423c8305094a)) (q (w 0x137426c84d50686 0x3b40aa8017099e 0x233c0ad80ef01ce 0x2b145848017099e) (w 0x4b20aac47f179e 0x52a0adc065021e 0x2dea0a5c0dd019e 0x1ac4471872700de)))) (q (q (q (w 0x52c2328aed0936 0x1e6c4e4897d0cfa 0x23741a184790f3a 0x14b2154c8df14ea) (w 0x10843b2861b0b6e 0x11e434789c50e6e 0x4241c3871a8693 0x8640e7834916be)) (q (w 0x238452982bb00b2 0x43435882ad025a 0xa1c53a88dd0686 0xaa431d867f11d2) (w 0x135426c88bf0b6a 0x69c0ad824d08f2 0x137441a84cf11be 0xd3642d88ed002e))) (q (q (w 0x3dc47181f115e5 0x7840968859043a 0x20921ecc28700de 0x1cdc1a48a810956) (w 0x2bb402c8219039e 0x4b44708a530576 0x43435882ad069a 0x23a414383d90e4e)) (q (w 0xaa431d86630cfe 0x237445f824d0b6a 0x131c23c8a7502b6 0x69c42d84d909aa) (w 0x133c46f84dd106a 0x1d321a6c8ed002e 0x126c35088e30206 0x25f41e3846506da))))) (q (q (q (q (w 0x1e743cd84b51392 0x135423c863b009a 0x120e1cc801709b2 0xd9c52981e31801) (w 0x7f4143821c8937 0x19fc474824d0572 0x43c31488bf0906 0x2054393803900ca)) (q (w 0x32407680e701de 0x20d40d388ed069a 0x2f3c0aa88df10b6 0x1374267847f0686) (w 0x23e454e4155802e 0x22ec1a6c30905f2 0x214c45688a51062 0x5c26784dd02aa))) (q (q (w 0x25f40354155979e 0x12cc3cd89e11026 0x11e434084bb0c76 0x5c0dc88cf035e) (w 0x120e0aa847f179e 0x5c340874b0975 0x1f7c2548ade894b 0x2eac234805912c6)) (q (w 0x25f452d812d179a 0x1e6c3d180f70412 0x21fc23c863b1152 0x1e7c4a044a994ea) (w 0x21640e781e3129a 0x1ac439444df843a 0x5f436b894100de 0x137c03a80650fbe)))) (q (q (q (w 0xc5c13388490412 0x12a41088357153a 0x24cc43f8ab711f2 0x2cdc18082f51686) (w 0x129400b865d060a 0x11fc38781550906 0x19410e417d979e 0x1ca447c821183fa)) (q (w 0xbd45a182b910fe 0x5f407380ef060a 0x6f20bec47f179e 0x22a425980f7020e) (w 0x18e446f86810976 0x1a0425984ba837b 0x129608388be8907 0x2ac424d44a99152))) (q (q (w 0xfd4232449b86ce 0x1b644e483270d1e 0x11b43a3873f117e 0xfd646f849b08f2) (w 0x12a433f88e9094a 0x120c46f81a7106a 0x137e0bc80170b6a 0xa1c47484a515a9)) (q (w 0xae412681fd043a 0x20543938483135e 0x3bc0948127023a 0x23b426f80ed01ce) (w 0x55423f8bcf002e 0x22fa08ec17d10b6 0xaa445f4127837a 0x25f4257815b14da)))))) (q (q (q (q (q (w 0x12a43cd89bf106a 0x6f600b84790c76 0x1984160827911c5 0x9e603783d910b2) (w 0x16438d838712fd 0x434358812d11c2 0x20d40ad82790e4e 0x1194067814d07ea)) (q (w 0x1cfc4e4897b0d1e 0x23a41a1847908da 0x138c2d942798cfe 0xd2442684ab0282) (w 0x238415d81cf0432 0x19439386b1055a 0x4b441a805900de 0x3dc08381090206))) (q (q (w 0x126c0ae88bf04f2 0x9340de867f11d2 0x237447682fd0b6a 0x13d408e885b14ea) (w 0x11fc0aa817d024e 0x1d020a0c017179e 0x18a423284690732 0x1e6c07b89c912fa)) (q (w 0x11e431d88a90f3a 0x238c42c824c837b 0xdfc3e888dd070a 0x19fc474849b1376) (w 0x1c9c4768065037a 0x50406480e701de 0x216c08e812709ea 0x11fc5e7801702fa)))) (q (q (q (w 0x120c408411d82aa 0x49e4528a05035e 0x22b454d86810985 0x41c45141418c72) (w 0x22ec1a6883102fb 0x50445288531152 0x2f3c23f8155024e 0x18520dec11d002e)) (q (w 0x22dc45789910b26 0x1b5c0a686ea84f3 0x272413c852514be 0x9b4083806b0e7e) (w 0x228c4088b1d062e 0xa5c418830b06ae 0x19fc45d88b7069a 0x50453a88ab037a))) (q (q (w 0x49c452885308f2 0x2f3c23f8155023a 0x120c380406b802e 0x2f3c23f88a5115a) (w 0x4740aa88bb002e 0x9b41b582788283 0x11941ab88ab163a 0x12ac4e4829713d6)) (q (w 0x2b54511873f116e 0xd34418817d08da 0x1ac06488bb0282 0x47442988a5024e) (w 0x11e45e7847f02aa 0xdb4586406b802e 0x32c06b86a0823b 0x49e3e1806a8197))))) (q (q (q (q (w 0x5064638a751189 0xe1c237803b0751 0x1e8c52d879b12fa 0x20cc0d3814082ab) (w 0x2d7c0aa817d918e 0x1a0c31d845d150e 0x1374267847900d6 0xd0c5e7801709b2)) (q (w 0x173c0914155824e 0x11bc3c9839b0cca 0x1aec07180bb017a 0x1b9435b81510a42) (w 0x25f41cc836906d6 0x13543d0830d0f36 0x44c1a18bcf09b2 0x55422f8021024e))) (q (q (w 0x1a0c31d879d1392 0x50423c801700d6 0x5c26e84cf0dce 0x1f2a010cbcf024e) (w 0x20cc0918bab086a 0x11bc07b803b0756 0x25f41cc814b13ca 0x13743d18a5b0f36)) (q (w 0xd0c5e784d909aa 0x27240aa845f024e 0x1ac341863b0f3a 0x840678479002e) (w 0x5c26e84cf02fa 0x232a010cbcf024e 0x1bc2c2812d16f2 0x1ac4318874f0a6a)))) (q (q (q (w 0x29ac0d3815b03c6 0xd9c1cc88c71066 0x2724010846502fa 0x18ec3cd897d0f3a) (w 0x133c23c806b0d06 0x2f3c093801709ba 0x934130821c8043 0x8042c28222817b)) (q (w 0x260419081fa81c7 0x96c2ea861d0a8e 0x234407188cb070a 0x78c01c80651802) (w 0xe6453588d50e9e 0x1e6c4c48a0f0e1e 0x11941b380ef01ce 0x18ec3ce89c90192))) (q (q (w 0xa3a01cc4790d06 0x123c3b9412380f6 0x23143a781a700f6 0x1b8c01c88c71066) (w 0x13423283e30dca 0x8406480e701de 0x1a0c31d879d1392 0x1374267847900d6)) (q (w 0x2f3c00b84d909aa 0x1ac16b81270686 0x1afc06e8a868043 0x2ec234804306ba) (w 0x18ec3cd897d1152 0x44c00b84790d06 0x24b2093c06b0042 0x52c22f8a95075a))))))))) (q (q (q (q (q (q (q (q (w 0x2b04191864b023a 0x26243ce89c9024e 0x10c1ae87a314b6 0x29b445480bb08d2) (w 0x1a0c31d879b12fa 0x84089801708f2 0x27bc106412780d6 0x28d408584331582)) (q (w 0x4cc0bc8019003e 0x2a6c54a845d0d86 0x2e0c0b38a51092a 0x18e405d812709ea) (w 0x1d644c4879d12f6 0x10c1ae80f70f46 0x44c01088a908d2 0x25f45368399179e))) (q (q (w 0x1ac341863b0f36 0x1d3a093c01708f2 0x69c096815b00de 0x3dc35f80b91066) (w 0x15c49641418226 0x231c0a083230202 0x26f20a0c04306ba 0xe6c0a084f51482)) (q (w 0x13423283e306da 0x1e744e48639024e 0x11a43d187591312 0x11e431d879b12fa) (w 0x1a0c01088a901ee 0x49e5e7801700d6 0xe440984b70dbd 0x3b43cd897d14da)))) (q (q (q (w 0x324232804d07c6 0x1a0c31d879d1392 0x11a41ae8479002e 0x11e431d879b12fa) (w 0x204a01cc0170d06 0xe409341419706 0xe65e7806b0042 0x49e46381571189)) (q (w 0x22a401c80f7179e 0x5c03586830042 0x58c055834e82a3 0x21b4191813f0872) (w 0xe3408586cb0e5e 0xfec3608a510d72 0x2a6c0bc89bd0b62 0x2e0c0b384b1095a))) (q (q (w 0x18e405d815109ea 0x1d643d286d90e12 0x3dc4c4831b0f46 0x25f4234804306ba) (w 0x22a423c863b0f36 0x5c03586830042 0x2ae01c8bcf0226 0xd3a05dc0f7024d)) (q (w 0x49e33785e10dda 0xc8433381fb130d 0x4fc4c28126827f 0x405f851f0e3e) (w 0x49a000c4ad0216 0xe34000886d0646 0x16c41fd86c10dc2 0x12b454d8179137a))))) (q (q (q (q (w 0x11941f180bb09ea 0x1c3c31c80ab009a 0x1e744e487a50e12 0xc6c3d18759141e) (w 0x10c1ae80f71312 0x18ec3cd897d08d2 0x1a0c01088a908f2 0x2f3c089801700d6)) (q (w 0x217446240018072 0x2ae4638833034e 0x2344ea80a7122d 0x1f6a046c135091e) (w 0x2340db87d30fa2 0x9d4463820d06fe 0xdc44c28a1d069e 0x10140bf86a1071a))) (q (q (w 0x192c337892d123a 0x2b0419181010c92 0xc6c3d287090156 0x10c1ae80f71312) (w 0x18ec3cd897d08d2 0x5c34188a908f2 0x11940a083e30956 0x406480ed009a)) (q (w 0x1d643ce89c90072 0x18ec0108bcf0f46 0x11e400b806b0d06 0x861af87e48003) (w 0x600083f700d5 0x25ec4e4851f07cd 0x2b3c32584548073 0xb5c000408d8712)))) (q (q (q (w 0x1ac16b88a300d6 0x1ae1a688be8003 0x32406f86e70259 0x2ee22085168157) (w 0x1aa05fc2e30001 0x235405f806b90ae 0x13742678833118e 0x42e3878007002e)) (q (w 0x49e1c28af708d1 0x4fe40e82e3140d 0x119406f82e312ad 0x11e431d879d1392) (w 0x15420a0c8d50002 0xdfc1c288cb0b12 0x99c06f826d1376 0xd5c4628813163a))) (q (q (w 0x6e414b89eb0616 0x1a0c33f88bf11a2 0x42c00080170282 0x50646a88570956) (w 0x32445f81af1535 0x25f43ac846507fa 0x1e6c3d180f71392 0x18ec45488130f3a)) (q (w 0x50446386810966 0x5c23c86390226 0x4183810b0002 0x164c2e08b528283) (w 0x7bc10f4151814e 0x58e185881a82ab 0x255a0b3c8dd1246 0x11a4080810500ae)))))) (q (q (q (q (q (w 0x1ac4e4897d1066 0x22a405f879d0f36 0xd6c08584790c76 0x234202bc8d50282) (w 0x255a035c67f02a2 0x2fc02b88c70966 0x5c1cc8a6b00d6 0x23540a083670956)) (q (w 0x7ec3708a7280af 0xf3c28f84af04b2 0x23241c4808d130a 0xf042c785991196) (w 0x2624234837f0086 0x22a43cd897d141e 0x2ac4468867f0c76 0x1c3c23c84f5091e))) (q (q (w 0xd6c1b3810b002e 0x231403d814107c6 0xc2c46a405780ae 0x204c171806b917e) (w 0x402b88c70966 0x128202bc001060e 0x47448e861f02be 0x117c1b48a6d1276)) (q (w 0x10c0df898901a2 0x11e4231897d08d2 0x37c09f8a9a811b 0x13425d80f70192) (w 0x2fe00086391152 0x231405f81b1025d 0x11a4021882f011a 0x37c4e4897d1026)))) (q (q (q (w 0x1e743cd80f70192 0x5c31d88a9009a 0xba43f683430216 0x13623c800100ae) (w 0xdfc46585891441 0x25f44628469070a 0x118c1368731098a 0x37c18482f9163a)) (q (w 0x6e414b881306ae 0x22fc468806b118e 0x134341867f0d02 0xba442b88d50fda) (w 0x400b847900ae 0x5e38780070216 0xdac08e86a10041 0xb4400b402186da))) (q (q (w 0x5e46680018002 0x5a026c0ed17f1 0x22cc4ac8b3b05ae 0xa0c57540178002) (w 0x5c16888cc80af 0x271c3ba40018002 0x163420b40178e9a 0x16842468644811b)) (q (w 0x20a406a8802817f 0x26744e3874c8203 0x42e1cc88b11032 0x122a097c48d1349) (w 0x29dc306413f8b2e 0x20b406a88068283 0x25041e5852a82bf 0x207406a87f682fb))))) (q (q (q (q (w 0x2e0c25986a4837b 0x2f615c80bc83df 0x12d41b780850e69 0x96608e846483f7) (w 0xa62ce82870051 0x292c30487b9079d 0x272412c42758e86 0x22bc4c686ea84b3)) (q (w 0xa3e249855284f3 0x2af2154c69b10d1 0x163452742e392f2 0x19a45be88b085d3) (w 0x77c5424307959e 0x434087890a8637 0xc8602c83a8821b 0x163c24f85f1169d))) (q (q (w 0x89a1a4c1ff0c6e 0xe362cf835f850e 0xe6e26881890681 0xeb614381fd0449) (w 0x4321cdc1070735 0x200c4d181a700e2 0x200a1e0c92109ea 0xc444b343d985aa)) (q (w 0x9321fbc00107eb 0x21ec2288aa9013a 0x94225808e87f7 0xa140ff80b5015e) (w 0x96126830f013a 0x1cc44be874d1296 0x24c443d836b08ca 0xf04091408f8002)))) (q (q (q (w 0x23c1fec921015f 0x62c3ee880300ea 0xfdc414814d031e 0x4498896702f2) (w 0x1e7c2298016811f 0x62e14388591296 0x179c51080b10c31 0x73c10c879f1296)) (q (w 0x242c15680e70576 0xa1c0c5806f00ca 0x248443d824d05fa 0x2ee27380ba8163) (w 0x69c4f5830f0161 0x19f40a584648317 0x1c144be840d1392 0x80c3cf43f78e06))) (q (q (w 0x21ec012894b0b46 0x1d4101c9210a4a 0x69c139827f0fba 0xfdc1a7440592c2) (w 0xfbc28b43f7863e 0x194427487ad0cb6 0x20a420283f6882f 0x1016490836b12c2)) (q (w 0xfde257827f07ed 0x25a441484af0809 0x12ac0d3818b082e 0x101600085251262) (w 0x44c2028399015d 0xfd41ec80011262 0x23e0008967011e 0xae414285a3044d))))))) (q (q (q (q (q (q (w 0xfec5d5824d004a 0x69c188887b00ea 0x2c0448540af8246 0x4b407380ef0572) (w 0x2960a180a487eb 0xaec3d482191099 0x242c15680e7014a 0xa1c1fa806f00ca)) (q (w 0x259c0d3887b049a 0x25a2052c1a70176 0x2944b0841707ee 0xdac05787dd031e) (w 0xc4409188291242 0x3dc07f8803034e 0x234c1a184ab011e 0x449889670a4a))) (q (q (w 0x16242e380b0811f 0x1cc44be874d1296 0x1104518892114be 0x12e425e87a909ce) (w 0x80a05dc1a70316 0xf041cc824d050a 0x149443d8075015e 0x50e0d383110226)) (q (w 0x63c52f87870e75 0x44c1fe418b84fe 0x62e18f818a8407 0x50c41489690fba) (w 0x14944698311082e 0x2ec4b08203034e 0xc7c4b441438002 0x21ec126834f16ce)))) (q (q (q (w 0x1cec384818f04fe 0x1d344a5846d098e 0x452f873112fa 0x1f7403a80248783) (w 0x50c25f88290782 0x2ec4b0874d1296 0x25f40d3887b11a6 0x41018a5f0e62)) (q (w 0x259c1fd80a48177 0x17b430b40a5834e 0x50e1268659050e 0x39c077802f1215) (w 0x50e22081428783 0x29425c84bd0f52 0xff64b3887b07f7 0x1f7418f818f1571))) (q (q (w 0x234c20b80af12d2 0x25840d383111052 0x1f7402c8ade815f 0x139c1e08bab025a) (w 0x2bc25c84bd0f52 0x3dc18883fd12c2 0x1cdc3848a810176 0x80c1b58a5f0e76)) (q (w 0x24c44b38525034e 0x234c1ec808f0002 0x21ec5c4408f8002 0xd042678969098e) (w 0x2be18888290966 0x2ee52f84311405 0x1c244f98319069d 0x183c3ae85bb0b72))))) (q (q (q (q (w 0x101621b827f0a0e 0x78420d83b9044d 0x2d40868447087e 0x1f7404e828502ea) (w 0x9341298339080a 0x1ec4b084f510f6 0x2764b080bb1242 0x1f7412682530809)) (q (w 0x258443d809d0346 0x13242668969015e 0x12cc1a084c7099e 0x418888290326) (w 0x3bc032890a813b 0x2be54d83f501ce 0x2d652f84331405 0x295c3a980391239))) (q (q (w 0x2e0c26584cf0e0e 0xee60c984b3063e 0xd64202c4eb0f51 0xee44b48b8906a2) (w 0x1ec2cf88591296 0x240435080b51242 0xa1c05781a30fba 0x64c259887b049a)) (q (w 0x427a83111052 0x25ec1f3891c815f 0x1d4c30e86a11392 0x1c1c52b866d01ba) (w 0x7bc5c184cb099e 0x2d60c984b3063e 0x40c08480f7015d 0x13ac0a340af813a)))) (q (q (q (w 0x39c131817502da 0x5b619c8a9b07ea 0x2854552831913ad 0x16ec2dc869f0d3a) (w 0x10dc13f86d11202 0x94c0b681a30fba 0x1ec43d824d05fa 0x12cc0c980bb1242)) (q (w 0x427a83111052 0x2d44b480af12c2 0x27407b81030212 0x27600083111052) (w 0x12cc057c3111051 0x23c04e83d882db 0x44b388d30686 0x13145988224811f))) (q (q (w 0x2c4143807b0b3e 0x276187887b049a 0x41c00083d90002 0x9dc2058ad08163) (w 0xd3c0b281610cde 0x292c38486d90f72 0x5fc26e846d0e8e 0x4a45b2879e8347)) (q (w 0xaac28b89a11296 0x211c083851316ce 0x1f7213bc93111a6 0x2c5c1a781b704fe) (w 0x1d1c49089a10e12 0x9dc263846d0dae 0x194432d87ad07de 0x12ac25a81a312d2)))))) (q (q (q (q (q (w 0x41c1a285250686 0x258449888d3063a 0x5fc43d824d04a6 0xaae42383111052) (w 0x68c236836f0651 0x1ec377431989ba 0x24844d0815714ea 0x131c57386d70192)) (q (w 0x1eb41f983ef04ee 0x211c08385250cb6 0xca6498865111a6 0x1e1a1accbd714bd) (w 0x11bc3ee874704fe 0x107c28c837f036e 0xd6449089a10876 0x2d9c109894b04d6))) (q (q (w 0x12f43d485f509ca 0xc644b483290972 0x94c414817f0556 0x21ec1a1824d0622) (w 0x258418e8107068a 0x234c42389310162 0x23c4b383d90002 0xd02058c00111a6)) (q (w 0x2c4268818902da 0x234c0478847020e 0x23aa047c00112ce 0x259c04780b1860a) (w 0xa1410e408f8002 0x24fc0f187dd041a 0x8340c28ab8841b 0x1bf418e82c903e2)))) (q (q (q (w 0x52a0c2c7470e12 0x1bc485414b89aa 0x252a155c15b025a 0x83401281f111fa) (w 0x69c43d824d0fba 0xdc29b40258406 0x2a40c783f706ce 0xaac086806f004a)) (q (w 0xc4441481a70406 0x29c4b086310d62 0x12ac0f182bb0c5e 0x211a01bc001127e) (w 0x29c4b080370346 0xaec126862f04a6 0x12d4255831f10f6 0x24fc0f183111052))) (q (q (w 0x1ee419e40378002 0x1d0c52589610c12 0x4343a68385014a 0x30044b040a58406) (w 0x1ee4232898506ce 0x11b439f8a4b1392 0x252c052884709ba 0x3bc485806501c6)) (q (w 0x78c25580370192 0x449f86b112ce 0x164c2994037863e 0x52c23140a58b82) (w 0x10344e4846d0cfa 0xd3c381870512fa 0x1bc012818f04fe 0x69c10182ab021a))))) (q (q (q (q (w 0xc7c35883111052 0x78c31880a512c2 0x6142364025927e 0x2584012884709ba) (w 0x18c412682a1014a 0x24fc0f1887b0576 0x80c3a6894a804b 0x194423897d01c6)) (q (w 0x118c48584dd0e62 0x9406480ef15ce 0x1ac44b381e3006e 0x1e32012c001127e) (w 0x13843d484bd0b92 0x78c15d813909ca 0x87405e8aa6806f 0x9342e481fd0f56))) (q (q (w 0x2a632881e30cb6 0x10ec1c785990785 0x2bec3d489211342 0x2a425584b9097a) (w 0x242c03280e31296 0x25a401b80c901de 0x234c1a18345004a 0x13d44b381e310f6)) (q (w 0x2c4000893f0d62 0x2c2012c00112ce 0x259c469802507b2 0x111412640258002) (w 0x1944be846f06fe 0x118c485810d0e62 0x1ac443d80c901de 0x133c09c89688297)))) (q (q (q (w 0x23ac0c98341098e 0x2e4c423814b060a 0x4e618888290966 0x4e4058800107b1) (w 0x24fc46980251262 0x5d2012c00112ce 0x111405e8393082a 0x27e12681fd013e)) (q (w 0x27a09cc3c10f51 0x3bc485806501c6 0x21ec09181a70556 0x2a3a04fc1e30d62) (w 0x16dc3a985371392 0x258421b86d10a0e 0x18c45d580a50fba 0xc4441481930966))) (q (q (w 0x134c0a7412383c6 0x272403287530a0e 0x32407784631216 0x1ac443d81930246) (w 0x3dc04f89310966 0x40f183111052 0x52e1f8837a8247 0x211c40181230161)) (q (w 0x259c012810701fe 0x4469808f127e 0x1f442cf89fc804b 0x2a4c4b4408f80f6) (w 0x984132894b161e 0x9fc111821d0b1e 0xe343ee805112c2 0x9340db862b0222)))))))) (q (q (q (q (q (w 0x21ec0ab8a750576 0x134414817f00f6 0x1be44a54111908e 0x88c10e858f04e6) (w 0x48e43d824d03fa 0x48a0a7c58f09ed 0x25f4238412389ba 0xb4293837f0ec6)) (q (w 0x196c26383f30b6e 0x194418785cd0f5a 0x12ac22c812312d2 0x20a40bf852508e6) (w 0x23c4b08847009a 0x242c0a7894b0a3e 0x80c08880e701de 0x200c03d84751262))) (q (q (w 0x423b892108f6 0x48e0bf8122805b 0x1b3c0b280970105 0x1c1426381fb0daa) (w 0xd3c10987dd0e06 0x2f41398265050a 0x93412981fd043a 0x25a4064817f10f6)) (q (w 0x23c4b0802d0246 0x44407380ef1216 0x20a403d8343063a 0x211c0838921009a) (w 0x11dc23a89310406 0x259c469847b1006 0xf34279402d8002 0x1134289837d082a)))) (q (q (q (w 0x11c2047cab10fa2 0x163c4be83eb06fe 0x1be41a7894b0e06 0x23c25e837c8247) (w 0x9fc091408f9562 0x1ec53a81b70fba 0x784026882902fe 0x53e4b0884709ba)) (q (w 0x6162c783911221 0x197404782b9029d 0x23ac469831d020e 0x7842928847060a) (w 0x2ac41a8837c8347 0x16e422d808283f7 0x252c28f87c70a56 0x136c2e68b670956))) (q (q (w 0x11d44988473098e 0x149400084771242 0x163c4a5420d84a6 0xdfc12783eb0a3e) (w 0x11c404b813d0276 0x25ec106816502c2 0x1c1436a897d0d9e 0x9fc129834f0e06)) (q (w 0x29d40db87dd049a 0x23ac0bf807b08e6 0x211c0268829060a 0x14940fd89610406) (w 0x11d449884771242 0x443d847b1006 0x7840d189690572 0x11cc1a1802d039e))))) (q (q (w 0x23ac18e81071242 0x211c4698967060a 0x11dc23a89310406 0xb6000847b1006) (w 0x88c113825f0499 0x78c0d1c599009b 0x1ec4b3802d127e 0x11ec23b88031242)) (q (w 0x96000887b004a 0x68a016c10d013d 0x47204fc1e300f6 0x18ac05b410d8206) (w 0x234205bc2bb049a 0x1a38b3a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,1769950938648330244),(2,1040433780048076967),(3,1376296),(5,119860593524869),(6,1121523862712123540),(8,119860593524871),(10,119860593524883),(11,3800484191129942933526),(14,1843241),(16,567612091668746423928229493552451414016006),(18,9150400305009815011432),(19,972865490711134341),(20,9187564012436163182725),(22,42041865971324216843388076435887390840),(23,4503234736435614099234905578946695),(26,520010942204468247350732937179810580848663),(27,42374274429361396112047286386127175800),(28,15385052988466640126029),(31,572010483352510495),(32,7261830578286269596025549368918039),(34,128450951049373550557331463),(35,136905372737737),(36,972869339471618183),(37,113263121064073),(38,76473118195119948825903240),(39,103669558451027056335069254),(43,869292046204289181),(49,136905708413157),(51,76169743042074924440166532),(53,10536615990),(54,8560081976655388745861),(56,7969898762884168753285),(62,495230423574843420504071676036),(63,123625209237920110642372614),(65,386578382959305069783817477890380000296977),(67,1121526065091354820),(68,77077913371529709148717215),(69,38690312209626245068562464),(70,616568497025439362126112407686),(71,345768926515665459991283141704777471303812),(74,227064117133382),(76,1121524411662204999),(78,344406966280476899624855140210414734475286),(79,76473007604734096521314457),(80,725163654659670032),(82,9335137994716478775460),(83,1139548160853319900),(84,347130055739952869448632192043005026304135),(85,46246947236024008235532309),(87,1139547057314267164),(88,1139547057314267200),(89,3468402265405316653076),(90,11693429340264335627385635529902531466845065723910),(91,631425892784804175924274913428),(93,316946805938140666284986671136),(94,626455392764771571932270338184),(95,1121531562246611113),(96,130868175467782954218061843),(97,972865490711109768),(98,2596462900193347130604433499627528),(101,1842008533156143110),(105,2292182188181463838263381710028846),(109,9187383869000824160409),(113,8523427179288220205191),(114,59489605721532379004811555042629328966),(117,7969754636151019479173),(120,6678405983748827086872),(128,1116978479696379925),(133,4665399900503324351488411147075606),(134,2150158270770895451292582843441158),(136,2821381865110723992326494328705463649009860673),(138,85772107956245),(142,262470492037462823644113813510),(143,1144000075715584093),(144,911162558709727164256219570193),(145,102032733311706688722577971972715785415116492980175081931500945430),(147,31435871762646291093946376),(151,136904298799273),(156,337596998484524415013030290614566608085112),(159,140204444524713),(160,106692426456441132325404720),(161,626470505961064443005281575074),(162,83567179104280),(165,121509458256004),(167,835857088405922078978042987523248175652477418894406040757968038248470),(168,9335137994716076343465),(170,574473093641755076055350427780),(171,8301940149613401129108),(172,1121531562179494040),(173,6235720160275651002503),(174,1085469776657326242),(175,1144000077460652053),(177,1139520669840113692),(179,109955995140124),(180,3992318007128116955696290581956912974882455620),(181,56992942489086142427406511665404493892),(182,9335169493518477172829),(183,13208440776058035019849),(184,21270224078386015904499766872292966448),(187,1843368),(190,107603696131645819346239524),(194,571997214891462477152714293383),(197,174245675650115955741845358555670809649169),(207,869291495978688669),(208,8302034753247350349981),(209,1121524411662204982),(217,9408852893622244491421),(222,1008892088639291413),(223,1842008535035191302),(224,98966247489557),(225,1148557009174192318),(226,76473450466216650286211234),(229,12148039828),(232,9335174030108285902912),(234,13134550210374361489413),(237,10773348923201055662084),(243,8892375604550803300525),(245,887308094182588581),(246,462801633332184017381191570540257448730630),(247,4685909892268954984468),(249,17614360255191490719705165482711916583),(253,347130055983349213844583147740300978626692),(257,614086268241384489682369183816),(258,126455515504774),(260,16912728087),(261,487343506729484181095382454189089465335849),(263,7969898751339095335045),(264,6494042136800291659911),(265,140203706269886),(266,3800484193328966434857),(267,487301631484059930168359232224634370834436),(269,107900466719733738002497604),(272,596747854320938922644857962632),(278,1135017066924613713),(281,106390195064589518612693065),(283,2190757759251544668352068463411268),(284,316951037953344632224653967430),(285,102266259734690),(286,1035953266741813302),(289,105015844151461),(291,1950149351917895700),(292,76171182140357687318487176),(294,139100369043618),(298,14093889002891697856559),(299,56494339979132717992911096252432031750),(300,69288159438562533269596727306149314566),(301,7261830578286269596025549368918022),(312,869294244757758097),(314,849265557261980495376026419238),(315,190836766530157591820679351138271268029864476714770528),(316,68915413009811295680380948),(318,126454441230359),(320,136347495440437),(324,3579091737046694469654),(325,1085473625552068770),(326,8560158544446727987336),(327,9187383865151929393302),(328,869296994543485073),(329,316951037953344632224653967433),(333,1044931881914916873),(335,15385039469419541471257),(338,139101173366836),(339,69218419633349396719222920),(340,12581251477551910264902),(346,1643872141999194156),(369,54406089533630500481433640),(372,16711999657),(374,16643530793),(377,5172640919134905387475521812742292),(379,9408708765239559323805),(381,99517480583325),(387,63475687685751986574617681310731976756),(390,3481969),(393,139099899183261),(394,4685981958111477964862),(396,95792573233500767913234262716026000406938305683496982),(397,9335097462319832473769),(400,99136972084698533400723524),(402,316951037621258201802096492582),(404,7040633984073059640153438318676536995231040561850052630154342195983024157),(406,869299742987010207),(407,1148524020670759074),(408,7969862721992052097160),(411,123153423269953),(413,1842008533156159492),(415,911162558709727164256689332241),(416,38689205319407381657157654),(417,67),(420,77077544396104293640642719),(422,9335065917327406284959),(424,77078356138414129206861986),(426,17614157401381870244437316511660556292),(428,3800484193329973108758),(431,8892375574860164006024),(432,887298196832829572),(433,896305396087570564),(434,124804368744580),(441,262463237744553761983627837444),(443,139650057355305),(445,112163609419908),(446,125358017388676),(449,76473745654669071571763400),(458,113263121064070),(459,126457663250566),(461,38689205310397981835845663),(470,8892375574860163776647),(473,71335183677961896585732297),(476,37269719172511787150481556051767464915134751105053),(477,77078356160951919358492834),(483,15053020595190753755202),(485,138553767559237),(487,7748766872353378643851472991404070),(488,932334193106534532),(490,1540284404780687391),(491,112163609419913),(492,1116976278525190199),(494,98966516727829),(495,16321605477540953281576964),(498,1720445434923434075),(500,126941195970631135958433804),(501,70126110225834137407783044),(502,864790092622331959),(509,344406966280476899624855180764255347720312),(510,5030634336813305654304752100622456),(513,76472712479359561232523328),(514,77078171589909150117912696),(516,1040457421158785193),(518,15237582624165078884425),(520,1013430876934627488),(521,139099899142198),(523,631425893449098665299302154399),(530,38386973837475527985987606),(532,3991974965117418938032051443494425045818843140),(535,99139628564472732379062342),(551,1035937876733272169),(554,262472305979671133941301526556),(555,1860043277463175241),(565,130305551278212),(576,8892393620597305114799),(578,1540287702308691987),(581,17114800360),(590,567611925515237050315930145536877646987284),(591,9408965504507206557855),(593,138554573168844),(595,1878056576125435977),(610,8892402623947866505385),(613,38690312137562053356797984),(631,1540282754506612767),(632,995352147396837396),(635,8560329674634894049415),(641,136904767946806),(672,59490173668616571434535208992283082788),(676,1121527164670107874),(677,77078319028733406584668188),(680,1071984270166769830),(682,140204444623077),(730,139100368142364),(734,1639371844329504812),(735,1639370194458083372),(737,1085493417432424617),(739,9335137996364538290345),(744,76171219038349435975631020),(750,14093889002892771844158),(753,13503521126143398363182),(756,62870599741582824055120008),(763,31435871794171488485277716),(764,1144046262788145326),(765,1144045712428351662),(770,1121524411662123108),(772,3481959),(785,16711876787),(792,124806717800596),(807,995347200601145364),(811,1144045712428294318),(825,2150158270166432550494117516427270),(827,1148555360644874430),(828,1040442026653720711),(829,188025011970118),(830,1540279455971729415),(842,1751936540138848260),(843,16911867929),(845,2941269),(846,1787965337157812228),(847,1823994134176776196),(848,1842008532686258180),(849,869283799195951249),(851,3547445),(852,227055460089926),(853,138550545686583),(856,1031423831812808851),(858,3547409),(862,448185376945564082337720025112),(866,3547417),(867,911162558709727164257830248496),(868,136905774579814),(873,3547421),(875,250092300385911634847986851862),(876,3547423),(877,3350817),(880,3252519),(883,725163659088871452),(884,1144046261780881473),(887,42373706459991562006666946836161552520),(889,262470492037476332790507159556),(890,1589840493960429638),(891,136905708413097),(892,314470925933343356385992507424),(893,257522661258156416915615301654),(896,1139516820676837404),(899,63639386761100925068469608393353134146),(900,3547457),(901,99135754568064471581401156),(902,247610980104290664207699984388),(904,197368243322900),(905,252563344724350999821138575364),(908,16644571177),(910,7748766872050519959116362566647870),(911,229256362475570),(912,1026900988382969956),(913,1121531562649387177),(914,900800198816596040),(916,138548264091780),(917,1143994578694602878),(918,2271892346101135253292025345753104),(921,136904701649049),(924,3514709),(926,8449514117048363720852),(930,136905708413129),(933,106115019579485),(934,1540287703315718166),(935,80273342496822),(940,3514721),(941,106113073053720),(943,1035908187637710950),(944,684627416702812184),(946,3481957),(947,136904701681880),(950,2924853),(951,1139516819871432732),(954,1612345298226061350),(956,9076883578782177681577),(957,12147228726),(959,70126147015728496335143072),(960,76473450466229846036521136),(964,869299193432563872),(965,83566440816664),(966,139104060407987),(969,227057339220018),(971,572010483688054813),(972,106390194929467784755159071),(975,463926291855605782),(979,9335047902374241239068),(980,1117012568181407864),(982,9335178533160573698252),(984,8855301951524280041616),(993,10201538625),(994,1031423831812767891),(995,13134590746619634556964),(999,1148557009375502556),(1000,8892344063958369771673),(1016,881489781753121847771413585988),(1017,12080586817),(1023,262471398731795987425350795270),(1029,13208364209916567371849),(1035,1032544755960121347877407989797),(1036,1035937877538168884),(1051,972885831676248197),(1057,27716837426),(1064,140204444623079),(1068,1085494515534733448),(1070,8301940149613870915734),(1071,77078356160941473930887326),(1072,136904701452441),(1074,108203546837467422882455593),(1076,13208440776058035019846),(1081,8855473082259450224692),(1082,9408924951217087725728),(1084,500916914047738640329096488782097111679042),(1086,8412584591856111484944),(1088,8560158541147924627616),(1094,1144039663100477509),(1114,138551887716423),(1120,16913072217),(1121,8855464075059792781364),(1132,16912425025),(1133,1080989263015518262),(1139,123315119627687931564097602),(1145,1080989268317249641),(1146,1144046262788145329),(1147,1026930674324283446),(1148,869296994543542434),(1149,1135039062794510441),(1150,4685981958109867065366),(1151,136905171460325),(1152,3726656651649179852805),(1153,1080990362527146085),(1155,8412616116501197168692),(1157,1116972980930379896),(1159,1135032463845695593),(1160,70126110225834137407889544),(1161,3837251568591855362068),(1166,67798375982450341819159346552366448702),(1195,139092516323356),(1197,9335047906772287815708),(1199,6442893353),(1206,11275280449),(1207,1540287703919870025),(1208,1540287703919820879),(1209,1080990362527146038),(1210,210562785673238),(1211,69823140833611887920095368),(1212,54407307126829604659429416),(1213,3416421),(1214,3383639),(1217,16711999717),(1218,115457138711699237825658942),(1220,3383679),(1221,38387564200844279685627926),(1223,1540271209433194527),(1224,1067452075250319412),(1225,33853944744784538091667493),(1226,1139547611097506012),(1227,13208364209366676987945),(1228,8302007698110253547656),(1229,1144053405720756288),(1230,13208364209916567396422),(1231,1121515614495309896),(1232,977365239832772680),(1233,977347096280104984),(1234,136903694819497),(1235,8302007725051375820960),(1236,2810197),(1237,136904567431369),(1240,103670111835338168452448336),(1241,1531277205727543364),(1242,31435318297265438485676052),(1243,188572150300692),(1244,423386748182626324),(1248,572010485164589076),(1250,3837377681476855341064),(1252,3416405),(1253,2892117),(1254,8597047495454515265576),(1255,9335137996365948010692),(1256,103668968123693699798007840),(1257,38689205319407381657468960),(1258,1080973869248733255),(1260,103064505213886385210654752),(1261,139100368142390),(1262,1139532208941039644),(1263,13208364209916567396425),(1265,871548175221081539510446325777),(1267,8006697660043565269044),(1268,1013420427815624854),(1270,115759370103550851404333136),(1272,12654961887705280823366),(1274,810740295594737689),(1275,1121531560635736217),(1276,77078356138428975835119791),(1277,1148524019664019609),(1279,12581165904211053658180),(1280,31435797993684394429415444),(1285,127554691555464),(1286,812122821762973238486863740936),(1287,3383655),(1288,9297875169613139984516),(1289,9335137999664684245168),(1290,1819512527466643500),(1291,17114800344),(1292,9408839382822892593309),(1293,1148557009912316094),(1295,1085473625820438688),(1296,71939646596761015184359593),(1297,544987238132531220),(1298,8892235973167320187016),(1299,3800484191129942917140),(1300,188022796787734),(1301,628941247145531512119742349454),(1302,3449175),(1303,71335183677961894102401192),(1305,3449161),(1307,1148557009711120606),(1308,129662016957052695440130080),(1309,229254080528404),(1310,1540300898059354182),(1311,2793801),(1313,9335097462319832735908),(1314,1540282755513245715),(1315,107598235332395619655786537),(1316,628940642424295230179183345806),(1317,3514711),(1318,1531277205525930013),(1319,16712007911),(1320,15053020599040051101762),(1321,1026930679088717888),(1322,103065648925530853865095200),(1323,38690312137562603112677408),(1324,1148557009710989502),(1325,3514697),(1326,83567246221336),(1327,1531279404817907785),(1328,98966515687445),(1330,1531277205525733396),(1331,1085498367919587409),(1332,1026930678283411508),(1333,125357747904566),(1335,812122821504678280811744927752),(1336,139646432976921),(1338,8301940149613870915732),(1340,99136086627472196929921094),(1341,2924873),(1342,12886376473),(1343,864790088797052953),(1344,3481929),(1345,31435318265738591692029960),(1348,1531277205526126660),(1349,12544920962997009711124),(1350,16911966233),(1352,12886278169),(1353,1148557009711120574),(1355,85768417288246),(1356,227055057289238),(1358,8301904124665948029087),(1359,139649252048961),(1360,123314603042287727034376258),(1361,9187383865151929393300),(1362,14610298741271156064322),(1364,72845455238512379174199438),(1366,864777994169147415),(1367,105557411668009),(1368,8892344063958235553945),(1369,16911966261),(1370,136904768561305),(1373,4685887374268536373268),(1375,9408708771837098868896),(1377,38386641715003663019458591),(1379,9334917291937800888384),(1380,7121298995897762578577),(1382,623987067697765108574973902980),(1387,9408884439712303276198),(1388,16712081639),(1389,1121523316177813670),(1390,1540300897455104031),(1392,1531279404549349396),(1393,1144050652847792159),(1394,188572418899988),(1395,423388948413464596),(1396,106115020210338),(1397,106114550349981),(1399,5050896929400698201173840856662047),(1400,33249297426088778719870998),(1401,257522661258169927714497413142),(1403,103669226351078687398985736),(1404,38689205319407381657157652),(1405,463921344053166100),(1406,136905708282009),(1407,188022797180950),(1409,32644834507279763644121108),(1410,21103725755664602793293956060455157782),(1411,10604437637),(1413,131951999451159),(1415,38387564200831633624137759),(1416,108202919607636518030991401),(1417,7121298998647011426464),(1418,115457138711697588155244575),(1419,9335065929974206242976),(1420,3449189),(1422,139101174349986),(1424,16644472873),(1425,136347495342121),(1426,111229919737759704493654096),(1427,981897982155882520),(1430,711654512695975969),(1431,8302034751047723458720),(1432,139104261415079),(1433,2150158270771006118223683948429316),(1434,138551418593308),(1435,12953493532),(1436,1720445434923409502),(1438,1080973868241920017),(1439,139104999932013),(1440,19949305399692064763060228),(1441,12953493678),(1443,1603340298196131908),(1444,1080990362527146057),(1445,9335169515514481582200),(1446,1121523865060425782),(1448,1878059875465732164),(1450,1135039056150536257),(1451,77078245493997728710770894),(1452,13208945174268498190374),(1453,139100368060444),(1454,1139510218037370934),(1455,32039965665502439871258630),(1456,1144046262788169902),(1457,196269000294468),(1459,1148557008704356527),(1460,108202698242201285109932039),(1461,9408961004756541432034),(1463,16712122457),(1464,1540282755513245727),(1465,8302007724501753921695),(1467,1540279455770402841),(1471,38690312137560402881421341),(1472,140204444491929),(1473,1585336894332870685),(1474,5132006769542672470859552499376192),(1476,77078356138423475055640735),(1478,1616848897585168457),(1482,38689205310397981164560413),(1483,16712122473),(1485,1148555360108077278),(1486,2810143),(1488,126457663250583),(1490,99135754595086069412732996),(1491,9187491964736656031892),(1493,6235715653377287422097),(1494,136904768807128),(1496,136904768757913),(1497,16912908409),(1499,76473118411324069437014148),(1500,708130114626322905633826979857),(1501,138550612328476),(1502,8560081976655523029127),(1503,1878068121399910453),(1504,16912424985),(1505,1040457421158686884),(1507,76775091584784699388862617),(1509,99135754559057272326660164),(1517,1335350),(1518,574465840824801729019882274969),(1519,83571004317720),(1520,139101173915673),(1523,1139516818797592600),(1524,77078355922221554608627865),(1527,9408978994411810865312),(1529,77078356066349937293803673),(1530,105561236963353),(1533,1008905282778824725),(1536,9335137994714465509540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194106c10f1331 0xa862ce8646849f 0x25f456e820d1091 0x1194394873100ca) (w 0x83606480e701de 0x119433e85dd16bd 0x272452587b714be 0x21a43b887770c12)) (q (w 0xaae18f83850baa 0x25ac10686230575 0x12445c085250796 0x69c0ad8acc8593) (w 0xcf6174894c82b7 0x56c104838d8f3e 0x248c1e5896b041a 0x235416481cf03c2))) (q (q (w 0x149401284911702 0x8362ce835e82b7 0xb262c685f116d5 0xd7e03780650e51) (w 0x190418a858d1299 0xc7c1af820d12c6 0xbec31582ad11da 0x24cc43f82bb0606)) (q (w 0x645a042ad81da 0xcf43cf85f7024e 0xd0c26782ad039e 0x24cc29283cb1246) (w 0x7c5a042ad8292 0x25f4232852b0e9a 0x1c5c38a89c912f6 0x7e28f8385074a)))) (q (q (q (w 0xc0e31882c905f5 0x2b5c0be837f0435 0xbec16481ff0a3a 0x25342c68303039e) (w 0x1bdc4b18431003e 0x3b4156896b0c66 0x248c43f83430292 0x5f649985250796)) (q (w 0x25bc04c8a4f1299 0x12cc2678a3d0466 0x1f7c13888488437 0x64c0c8818111da) (w 0x18cc37b89630176 0x25f43a9821b12d6 0x12cc52f87311392 0x248c499817d1056))) (q (q (w 0x940ad88d510fe 0x78c2cb800c82b7 0x238443e883c801b 0x5f60c981910302) (w 0x2ec210dc46b0a65 0x122c4b542ad8b2e 0x24cc25989c10593 0x38c4a68385055a)) (q (w 0x3406480ef0e52 0x88c12f82fb1056 0x78c358835f044e 0x21fc49189410b2e) (w 0xf12006c02502b6 0x154102415b86fa 0x88c15d825f1222 0x124c03d85a101b6))))) (q (q (q (q (w 0x1564fb86350c56 0xfac1e4840f02b5 0x56e2d08ab481b7 0x22a006c025001a) (w 0x231c45f88d10326 0x81646288131196 0x237c497836b0555 0xaae48a881d1252)) (q (w 0x2ee25981930175 0xc0e4a4882111c6 0x149c38588691325 0x2a0430489b30a56) (w 0x1d0c4e4897b0072 0x147c1c2896f0e7e 0xe4e267836b0606 0xc7c26587071309))) (q (q (w 0x247c48c84b30326 0x133c1c9881b11ba 0x8161a182050556 0x231c45f80bb11a1) (w 0x1d8a155c8c51026 0x2d5c29384c70d52 0x1eb432d83c90b6e 0x11a426380b68727)) (q (w 0x1cc4083897d1076 0xe4c2558a5f06b2 0x24d41b5851f070a 0x18bc0e589151252) (w 0xe4c41643c18576 0x264a1f3c4ab0966 0x149c26486010856 0x25c44ef83a50a56)))) (q (q (q (w 0x283c540876508d2 0x297c398873712fa 0xc0c28f838507ce 0x2dc42f43f186d6) (w 0x18ac17e83050396 0x2cf419f40b78576 0x2eac54987d30ba6 0x1d5c41c830d0672)) (q (w 0xd0428080f7020e 0x12cc0c980b7098e 0x206c46e891f124a 0x81415583c107e2) (w 0xc441a1859d0b1a 0x18bc18281cb049a 0xcfe15d862b15fa 0x7fc11180650119))) (q (q (w 0x18ac19f8640811b 0xaa4232433f8576 0x232c53588d1070a 0x2f1c28942a9918a) (w 0xf241e683ef0a36 0x20fa1e0c7ad0cb6 0x26621e6c75f049e 0xea407b884500b2)) (q (w 0xdac1c2874d10d2 0x1c94127883887eb 0xaa456e83cd07ea 0x147c1c28168849f) (w 0x1b244928965111a 0x283c5408765049e 0x118c398873712fa 0x189431a83c10956)))))) (q (q (q (q (q (w 0x12445c082a115fa 0xd9447a854c82d3 0x88c100836307a2 0x19140958a0b044e) (w 0x1bdc18282050b1a 0x197407780e70622 0x282c106824c849f 0x8142ce86470256)) (q (w 0xc441278635060a 0xc0e1818928849f 0x131c3008a3712c9 0x149c23483a50ba6) (w 0xc0c28f838513be 0x25f45078a810eca 0xdac23287310e6e 0x20e41e9802e879b))) (q (q (w 0x140426384d116ae 0x118c09489c90ea6 0x12cc0c98a170ca2 0x237448a89250e4a) (w 0xbe06483cd1036 0xbc094c58d0c81 0x39c18886f7060a 0x574108402f81de)) (q (w 0xc1417e824d07e2 0x249449a872b1106 0xbc31286330c6a 0x39c0778169049e) (w 0xc441a1833f0192 0xe94264810c805f 0xe144b789710e9a 0x23449b410d8cfa)))) (q (q (q (w 0x25f4519810d0c0a 0x10c428387510eaa 0x249c49e84b30326 0x18ac4708afd0dee) (w 0x18c415d8305049a 0xc4440f886b122e 0xd3c3848790811b 0xa143eb818f0242)) (q (w 0xc7c2ea821104e6 0x24f4470824d0c0a 0xa8418286471286 0x207c43584911702) (w 0x13dc49b41698622 0x28cc086424f8c0a 0x141c3a8875512fa 0x24f447084310326))) (q (q (w 0x249c25986f7060a 0x93c188881f02d2 0x39c077872100ca 0x295c0c988e0867f) (w 0xcfc3198943060a 0x249c259824f070a 0x3bc390806502d2 0x232440f808d01ce)) (q (w 0xd0c188802f122e 0x14ac53d8a78805f 0x232a046c51f070a 0x2344218808d0252) (w 0x2bf44628a6b118e 0xc44181408d8dee 0x2f2c00c835482d3 0x1ce423483a914be))))) (q (q (q (q (w 0x1d8c3b5897d14b6 0x1e7c29581030212 0xdac28f83850bee 0x6418281688033) (w 0x73c00681130686 0x816188820482d3 0x2b2181cb630a55 0x26c0308b3d04fe)) (q (w 0x2eac35986af0fa6 0x40c34e80030d6a 0xe2c1c4875d01ee 0x131c4e983410a02) (w 0x2e5441c83391436 0x12cc0c9830306e2 0xc44126881b04a6 0x81c46e8205124a))) (q (q (w 0x73c04681130686 0x2bf448a802f038e 0x246428f86f7123e 0x1bdc57e8169060a) (w 0x3401781cf011a 0x272c52f408d804a 0x23a404dc4b31706 0x272c1194169904e)) (q (w 0x232181ca5f040b 0x1dd2046c0250252 0x3743b18a0f0852 0x147c2fb879f0a56) (w 0xdac1a188cb1026 0x6dc0c587d88253 0x252410c84ab026e 0x124415086470782)))) (q (q (q (w 0x62c04d89288317 0x6436488e31042 0x44c1a182070252 0x18d43198625039e) (w 0x94c1888305004a 0x4a60e3800d049a 0x3dc0d383191071 0x8642558133026e)) (q (w 0xa8432383c1123e 0x62e4928915133e 0x374067838b0d41 0x64c0f783b913a6) (w 0xc7c0c584cf0966 0x246446e89251036 0x9341298129118a 0x18cc31a83050622))) (q (q (w 0x71c1a1808d0c4a 0xae4012800d005e 0x236012800d005e 0x286a094c6f50465) (w 0x274c12684c70672 0x24f4094894302fa 0xe14302864082fb 0x12cc5ca883d02fa)) (q (w 0xc4440f417d8dee 0x2bf4493817d0317 0x4820bec917038e 0x6dc54c87d70f0a) (w 0x1754099813701ee 0xa84323893d0432 0x249a090c3850922 0x238440f812116fe))))))) (q (q (q (q (q (q (w 0x18cc4a183050622 0xae431a8937070a 0x23448b88c902fa 0xbe0068025005e) (w 0x1360f18a0b0099 0x2eda046ca4306f5 0x134037806506ca 0xbc2cb81e30d62)) (q (w 0x940ad800d004a 0x11cc4d288c0801b 0x20e40d38172805f 0x63c37c8b0f098e) (w 0x2f413982850fa6 0x93405181fd0422 0x51c00780650022 0xaec07380ef0e4a))) (q (q (w 0xc1446e82fd1036 0x20e413f8b0e801f 0x5e40db81a70fa6 0x3c10c82b9026e) (w 0x12e425e88dd063e 0xc4448c83c1060a 0x189431586350b2e 0xa8457e8647123e)) (q (w 0x285c48a88c5124a 0x11dc01789a5001f 0x94006847308ea 0x292c5bb8804801b) (w 0x28e4b188690eee 0x200205ec94d116a 0x25f45078b7710d2 0xdac1c284650e62)))) (q (q (q (w 0x167405e88d48243 0x250400680250c82 0x63e0f88222817b 0x2f601282e90179) (w 0x18bc28683530ced 0x285c0e582bb157e 0x46c02e87d883fb 0x2afc07f81790376)) (q (w 0x1af202ec86f0ff6 0x1741c28b77131e 0x1cec39886c512fa 0xd140fe80c908ca) (w 0x5ac3a6405d89ea 0x258c07f851f070a 0x1bdc1b58805129a 0xb220b5c8d51246))) (q (q (w 0x2f44a0816b0b1a 0x299a05ec00d004a 0xe144ef83a50ba6 0x25341c28b7682d7) (w 0x1cc44be88d5100a 0x248c31a836b08ca 0x3431582bb0192 0x2f64a08025017a)) (q (w 0xe320ddc0190ff5 0x9446a880501fe 0x248c05e81cf001a 0x45448940bd9282) (w 0xe143f6836b0622 0x4520fec2e91196 0x16345a642118622 0xc1447142199196))))) (q (q (q (q (w 0xba43fd82d504e7 0x19f42ee87fe850b 0x272452587b714be 0x21a43b887770c12) (w 0x33c1c2831f0baa 0xe4c28480b68573 0x1bdc40082b9100e 0x18bc3f787e10c86)) (q (w 0xaec18283110c56 0x147c174836b0192 0x2de1a18285070a 0x180434f877d0b79) (w 0xe94081801b07c2 0x19f43a689df0752 0x9044be8a0f1502 0x119458187310e6e))) (q (q (w 0xdac00c81cf016e 0x3414283850a3e 0xaea05bc343004a 0x149c06485b70f1a) (w 0x12ac4e4897b08ca 0x1e7c1ac873f039e 0xe1405b80ff16ee 0x3401282850a3e)) (q (w 0x18d439140b786d6 0x35c1c38b328483 0x11941d2870b0962 0x27245408a5f1366) (w 0x10c4236873f0e86 0x253c4a480ff099e 0x35e1b589290ff6 0x4a4218814d003d)))) (q (q (q (w 0x201c40081210116 0x22e1c2836b0fee 0xffc3008a51125d 0x149c1d289df0196) (w 0x25ec540860908ca 0x1cfc3a181f91392 0x3fc5bb8359002e 0x35c28f83850116)) (q (w 0x125c50b82a10482 0xd0c1b581fd016e 0x22e05e800d004a 0x35405bc3111035) (w 0x48618288dc81af 0x1fd4462812985aa 0x22e05e800d0116 0x23820a6c0d50315))) (q (q (w 0x19aa0c5c30505aa 0x62c3fc42858582 0x3405e808b1192 0x14cc019846a8117) (w 0x189c31582bb0a6a 0x165c0f186410067 0x22e012808b017b 0x62e1c581f90df5)) (q (w 0xae6012812f0115 0x87a160c00d1009 0x15241268b3104ca 0x4241a043198c62) (w 0x12cc0678193016a 0xdf44bb40b5899e 0x99447a8b610792 0x80433c83910aa2)))))) (q (q (q (q (q (w 0xc443f0420180d2 0xcfa05ac0b5067f 0xd4e3fc80b503de 0xd4e1a983050fdd) (w 0xb041a9848b100d 0x341a187ed0fee 0xae4012808b0b42 0xd4e06a8b368583)) (q (w 0x17440f88b591299 0x168414b8a2505d2 0x1d2c57343559282 0x24cc26788ed06a6) (w 0xae446a80ff05aa 0x60c1a0437d8582 0x16841be82c88307 0x231a1bec0250116))) (q (q (w 0xb54108438d85aa 0x18d437b82008723 0x7bc5ad43b98b42 0x29c41c8838d05aa) (w 0x237a1c6c5a10916 0x3542da4391860a 0xf3625985b48793 0x3fc1e68ae51451)) (q (w 0x266c26783c913b6 0xdf4245838d0722 0x168400682b90582 0x128a15cc0250116) (w 0x189c29a853306ea 0x78c2d080bf008e 0x17640fb8542817f 0xdd603c87de8583)))) (q (q (q (w 0x2eea1beca8d1009 0x6541ba438d8966 0x21fc4768341054e 0x235416480ff099e) (w 0xdf44028933071a 0x22c2d0800d017e 0x1fda05fc2b9004a 0x32407887ef03de)) (q (w 0x201c3b087c5060a 0xc1416a88de81e3 0x1f141b04375918e 0x204a1bec1cb0e7a) (w 0x3a616a874f01d2 0x118404280810e19 0x3f436989c902a6 0x2e0c1a0875d0ea6))) (q (q (w 0xd0c46b87cb099e 0x2e416a84b3032e 0x324074814901e6 0x3a60c685b48103) (w 0x3a41a084cf1335 0x2041e689db01fe 0x4bc078837506fa 0x122c034807300f2)) (q (w 0xae429280bf009a 0x9404583990b42 0x4bc3fa4081801a 0x11dc05fc7f70117) (w 0x204079c47b08ea 0x1d32006c025001a 0x22ac458881915ee 0x5c0e7818e804b))))) (q (q (q (q (w 0x27fc22f40818f3e 0x20c419a8676831f 0x60e268818286eb 0x117a1bec00d1175) (w 0x29a443484ab0d36 0x165c45b83c1115e 0x191c1508625117a 0x22c42488afd1702)) (q (w 0xe3609782e91032 0x1804111859d116d 0x149c0e781f100b2 0x42c00b8025074a) (w 0x22bc534851f0f3e 0x22c445580011172 0x46423242239032 0x1cfc4e480ff004a))) (q (q (w 0x46640c87eb16ee 0x1754405861d0509 0xd9c298899111fa 0x189c08c852501fe) (w 0x165c09f8641117a 0x2a0430487b90446 0x1cfc3a18a4b12f6 0xe343f580ff16ee)) (q (w 0x22ac17488b11032 0x22e41be88a3025e 0x88a08cc001001a 0x1d0c4bd8a8105d2) (w 0x445c846d0e7e 0x3408c88ad099e 0x297c3858a508447 0x1d0c35089c91502)))) (q (q (q (w 0x25bc093801b0e7e 0x1c54385401b8032 0xba44584285881a 0x88c08181090036) (w 0x22e44518343099e 0x22bc08c88ad0002 0xf260068a691156 0x7c38b84b3094d)) (q (w 0x22c440c843114f2 0x18cc37b82e9116e 0x22ac53483c9117a 0x445c88a30686) (w 0x344578119115a 0x1fac00088b902b6 0x7940a5401f801a 0x18c31380a50a62))) (q (q (w 0x149445b8991132a 0x174c43c414b8b2e 0x206425884ad11fe 0xc343a883a50466) (w 0x22e43a1897d1502 0xa1421885250002 0xba440c43c99156 0x22f400088b90cf6)) (q (w 0x22c4439880a879b 0x21c2e98b2487a7 0xc1c30e83d311fe 0x182418687b906ce) (w 0xf343a18a4b0792 0x17f41a188bd099e 0x445c814b0862 0x165c2458ab51156)))))))) (q (q (q (q (q (q (q (w 0x445c87eb003e 0x3408c88ad06fa 0x88c50b88bc803f 0x46400088b9092e) (w 0x228c00f80ff0226 0x1fc422f4223801a 0x204418588a4860f 0x1f221e4c4b305aa)) (q (w 0x65c0ca88a50d46 0x2b9c1a0883107ba 0x44c42983c90306 0x122c45e80ff099e) (w 0x22e41be82230b42 0x7c08c88ad0002 0xd020c1c00d1146 0x265438084ab031a))) (q (q (w 0x2b9c0658aa08447 0xf940fc83c909fa 0x88c45b8873079e 0x18243a887b91162) (w 0x1d0c4be8a4b05d2 0x22f42678a7d1452 0x3fc0c185970916 0xdf408c88ad003e)) (q (w 0x228c00088b90686 0x11dc171401f801a 0x4006801f08ea 0x26a433e400d840e) (w 0x18cc31f401f94be 0x46625f81a08197 0x292c30487b90e39 0x13642ef84690e86)))) (q (q (q (w 0x124415041838712 0x231c111c8d10343 0xdf634388d685c7 0x1dea1e6cb81118d) (w 0x1fb417183cd06fa 0xb8e006800111a6 0x277a1bec00111a5 0x1c421e6ca0f0bfe)) (q (w 0x20541c2886901aa 0xf4e46e8a5311c6 0x23140fe80bd1191 0xdf446388d5025e) (w 0x140a0fec2e30226 0x68e34886890346 0x7f41be88d513b6 0x16dc0c741fd801a))) (q (q (w 0x283c1b5851f02d6 0x297c39b8a810e62 0x6e422689a682d7 0x211a171cab10fa2) (w 0x27407b810707fa 0xd921f0c00112ce 0x134052806f00ca 0xfc60f186b10b26)) (q (w 0xfde2638b9b1295 0xff61f8809d127d 0x259c1f883e1127d 0x24c400083d90002) (w 0x2c1c41b43e18002 0xffc0fd808e87ff 0x248455883f10406 0x11cc23d84771006))))) (q (q (q (q (w 0x259c498887b07c2 0x18dc51b43e18002 0x102e3d4894b0bde 0x12ac25c84bd06b2) (w 0x69c2748417081b 0xfbc13b441b927e 0x21ec32d87ad049a 0x103413bc93f0ca2)) (q (w 0xc740bf86d7098e 0x20a41a2841b108e 0xfbe49f89310622 0x105c25c84bd0271) (w 0x211c0d384e905e6 0xc441f780f7020e 0x13c44a541399262 0x19407181070152))) (q (q (w 0x3bc016890b108e 0x78c35880370192 0x4498887b0272 0x25c24e402d868a) (w 0x5840b282bf0276 0x252c36c851f0df6 0xdfc3a3873f0192 0x11b40ab87dd0b1e)) (q (w 0x1bbc0db83c5077a 0x110c58b83f3098e 0x12d432d87ad04ee 0x26841a283430956) (w 0x5fc18e810700f6 0xc444148203108e 0x27c49f89310ca2 0x21ec4b4802d1242)))) (q (q (q (w 0x93201bc00112ce 0x1502054c87b0652 0x1cfc3a1897b0c12 0x107c0e7837f08de) (w 0x1ec4133826b043a 0x17d44a582130a3e 0x21ec187824d16ce 0x14640db84e512c2)) (q (w 0x12f43d484e50876 0x5fc01b80a90972 0x211c49f8107063a 0x2684101807b013e) (w 0xd1443d802d1242 0x1a1c4b483111052 0x259c49883e112c2 0xb600083d90002))) (q (q (w 0x149c04b84590105 0x1b64369897b02ca 0x11c428f87470e7e 0x163c1bf80c91296) (w 0xf141de81570fba 0x131c3778253036e 0xf6c2218b1707e6 0x1eb413b824d0b6e)) (q (w 0xc4441483430cb6 0x211c03d84730ca2 0x27c49f89310406 0x200c43d84771242) (w 0xfa201bc00108f6 0x7e435083c7010a 0x26742a286030bfe 0x14ac3b18b19141e)))))) (q (q (q (q (q (w 0x2da204bc51f0686 0xf1c36686a1141e 0x25c22d836f0106 0x2ee204bc51f0686) (w 0x135c09e8471173a 0xe3c1e880b9012e 0x107c0e781e106fe 0x1ec4133826b043a)) (q (w 0x2d9c2fa894b0426 0xc3c126890104a6 0x27c49f807b068a 0x211c0bf810710f6) (w 0xfe418888290406 0x10ec28c81b70fba 0x139423984771242 0x200c4b0868712d2))) (q (q (w 0x12f43d4800108f6 0x5fc01b84ab0972 0x80c4238107063a 0xb423d84771006) (w 0x1a1c4b483111052 0x24c41a283e112c2 0x259c058800112ce 0xb600081fd001a)) (q (w 0x25f41ac83f708d9 0x101201bca5f0e62 0x13e4086409789da 0x2244a5801b0153) (w 0x41c0818847012e 0x1cdc4be8a81006e 0xdac52f801f0e62 0x11d4000887b0686)))) (q (q (q (w 0x89413382128113 0xbf4126815d0bd6 0xf1c04986a081c7 0x4f4200836f0e5a) (w 0x5840b2845f09fe 0xc7436c89c90ea2 0x211c3a3873f12fa 0x38c263809708da)) (q (w 0x11d41a180cf01ba 0x1ec0b6887b06a2 0x64c4b089210b3e 0x2b9c26380e28127) (w 0x5b443d84750126 0x24842cf807b127e 0x2e22049c82912c2 0x24c0838847012e))) (q (q (w 0xfc449f80890622 0xc3c43d83510226 0x19440b6869112c2 0xb44b3868912d2) (w 0xf64000800d03fa 0x259c058800103fa 0x6844b1402d8002 0x24d2044c6871266)) (q (w 0x190432386330922 0x24bc5c089648163 0x24cc5c0896a8273 0x202044c0890277) (w 0xe144a083cb0642 0x248c3a687431502 0x586319896a827b 0x22604482d51009))))) (q (q (q (q (w 0x93415d812b0419 0x24a44938019039e 0x267c248862b10ce 0xa8437b83f108e6) (w 0xb417481fd0686 0x2a041fa41658226 0x1cc439b897d141e 0x12ac1ac8a5f020e)) (q (w 0x11dc2cb83c1127a 0x2bf448f86470c4a 0x1ba44a4812f0922 0xb404482e902ca) (w 0x34343865d03fa 0x1cfc5af8a3a82ff 0x60c0b5874d0316 0xdac1a187fb0fc2))) (q (q (w 0x2c0a109c31f05aa 0x5ac3ff84ab167e 0x1fec3f081830a3e 0x84c07f81030212) (w 0x84e18f834306d6 0xba410981290fe9 0xa8418884730b3a 0x1fe2094c6f70c4a)) (q (w 0x4a6094821385aa 0x4a41cc82d51345 0x292094c2a10002 0x1bdc313812903c6) (w 0x9ae16a88008253 0x224343817f0252 0x4a600681fd005a 0x59424582d5100d)))) (q (q (q (w 0x7f401680890b3a 0x1cc20b2c129001a 0x12ac52f818f079a 0x147c23b83c102ff) (w 0x250c44689250c4a 0x2e042488afd129e 0x5fe0bf8392831f 0x147c1b58477070a)) (q (w 0x1ba449389150ca2 0x165c2d0818f1252 0x2c617481390162 0x5fa15fc2d50ff5) (w 0x149440088070ca2 0xb5428f838506d6 0x2c41748213057e 0x5fe09780bd0112))) (q (q (w 0x5fc179c2d50fe9 0x22409481650162 0x34016812f03fa 0x11ec50b880682ff) (w 0x168424b432988e6 0x5fc3748a170916 0x4a40b280b10652 0xb40fe800d0112)) (q (w 0x191c24889328113 0x3fc09e40b18b3a 0x4bc05e894d100a 0x1674323847305d2) (w 0xfd2058c0b11266 0x25f45078a81131e 0x32423287310e6e 0xdac00c81cf0576))))))) (q (q (q (q (q (q (w 0x660898343070a 0x190c31589231282 0x7f40978491017a 0x230401682e9129a) (w 0xb40588933025e 0x4a6016813b03fa 0x25041c284770145 0x24cc09780bd1246)) (q (w 0xb405882e9129a 0x172051c12903fa 0xd0c3f781bb039e 0xdac01682e903fa) (w 0x73c02e88ec8163 0xdac05880ff0f3e 0x248c01682e903fa 0xb4174896b129a))) (q (q (w 0x125c50b405d9282 0xca402e40b1926a 0xb242cb85a10162 0x22401681290146) (w 0x28e18281d080bb 0xc1447180191399 0x2bf4323800f0c56 0x81c000812f0922)) (q (w 0x17405182e903fa 0x1741c8802d0112 0x11dc00740198112 0xb40ad801908e6) (w 0xf4c474401980ba 0x2c618283110fde 0x2f4058830511c1 0x28c1c882e9025e)))) (q (q (q (w 0x224016801901e6 0x63c1c8401980ba 0xba40ad8139017a 0x12ac1c940b18146) (w 0x19441c2851f06b2 0x23bc52988e311c2 0x48405e82e9060a 0x24d2090c3290146)) (q (w 0x4842d0812f0916 0x64058814501fe 0x7f4006808900ba 0x42400d4019805a) (w 0x25041e5805d8206 0x56c05e8923027a 0x11d40fe83430226 0x1674174894d099e))) (q (q (w 0x64006868512c6 0xa341aa40b1805a 0x2b9c27d811b00b2 0x258c2ce835308ea) (w 0x1b1434488ed0d0a 0x28a43a186090e8e 0xedc1534121899e 0x3fc09081e30a6a)) (q (w 0x189c0588805092e 0x23b42ce86410c8e 0x1a24342896310fe 0x13d401681fd001a) (w 0x18cc37b40b18032 0x4a65aa896b0243 0x694259820906b1 0x25ac4a08abf0a96))))) (q (q (q (q (w 0x248c23a887f129a 0xba40ad80bd11da 0x584321413b8252 0x1684164413d892e) (w 0x34058813b027a 0x2c600c84f5005a 0x4ee051830511d1 0x5aa09ec6890d0a)) (q (w 0x24944a18311023e 0x167437b848b0d92 0x47e0ad80bd08ea 0x6c4be8a810151) (w 0x7c08187310e6e 0xc441f3835914be 0x24f4328836b0a3e 0x1ba44a4891f13aa))) (q (q (w 0x11d427a83430d22 0x28fc52f401b8226 0x10c428f83e714f2 0x23841c286510622) (w 0x23bc52988e311d2 0x6c182847511ba 0xba40ad80bd023e 0xb400c80b1027a)) (q (w 0x266a00dc00d03fa 0xa8450b801f8dd2 0xb5405140a9892e 0x1684245801f100e) (w 0x2c409e801b0152 0x7f4016801909ea 0x1640404019801a 0x22bc45588b1004a)))) (q (q (q (w 0x10bc30c401b94d2 0x131c2688374803f 0x20600c88ba804b 0x52c054c0ff0035) (w 0x22b41c6812f0fd6 0x122c23988bd0d12 0x16742fe82e90542 0x3400088b91146)) (q (w 0x1faa058c0190102 0x22e41c6812f0152 0x44c02e40a98002 0x22ac24b801b14d2) (w 0x133c45788b1114e 0xa8423980a9115a 0x122c45e88a305d2 0x445c859d0102))) (q (q (w 0xc2c1ee401b8032 0x1fac07f83c915ce 0x22b4267801b0926 0x11cc17488a30152) (w 0x229424588bd0542 0x22e42ce80810162 0x186a00dc0190002 0x52c2e0805d8766)) (q (w 0x190415086270036 0x167405888a5052e 0x6445c80810bfa 0x3fc451401b8002) (w 0xe4c25583590153 0x22c440c87eb0a3e 0x445c82e9071a 0x22f432888ad115e)))))) (q (q (q (q (q (w 0x2c6455847714d2 0x2c42d0848d0195 0x1a1c34888bd115a 0x32e45b80011172) (w 0xe3408580a90fd5 0x22ac058847710e6 0xba445784f5025e 0x25ba054c0011172)) (q (w 0x22ac40c8431009e 0x194424580250b42 0x22b423a8685117a 0x229417488b10152) (w 0x445c88af0196 0x4fc45e404f916e 0x2a600088b90d0e 0x20c426e83270e39))) (q (q (w 0x292c30487b9069a 0x20643f58b770e86 0x1a1445689ab1762 0x22c445e847310e6) (w 0x2294174848b0c8e 0x13c2cb88a30152 0x214c040801b116e 0x400680191172)) (q (w 0x1cfc4e488168037 0xdac23b874d0f3e 0xacc295404f8a3e 0x27244bd871f08ca) (w 0x2a600089668103 0x2842058cab30035 0xde429c40cb821e 0x1ca2085c59903ca)))) (q (q (q (w 0x168448c40eb81d6 0x37c0f7410f8b1a 0x4f6165801a823f 0x5861b589b712dd) (w 0xdac21883851369 0x25f4540810c82cb 0xea2086c7310e6e 0x25ba0bfc059023a)) (q (w 0x23b20c7c4311362 0xf40f640b18162 0x25041428a0d074a 0x2a0439f89c90796) (w 0xf621883990e86 0x25bc0ddc61d13e1 0x17542678293070a 0x16fc32682b483db))) (q (q (w 0x181c334823f04aa 0x8cc2e984b10d8e 0x1d443dc852511fe 0x25f4525803d061a) (w 0x253421884cf0e86 0x16c0cd403d83da 0x2a043a98a0d0a0a 0x1a8423287371392)) (q (w 0x294433986db037e 0xd0c25984b1095a 0x117a02dc3810862 0x13f43a989c90042) (w 0x40c083838100b6 0xf423684690cfa 0x133c1a1843103da 0x63452a403d8546))))) (q (q (q (q (w 0x2ac202dca4d0966 0x66e22687d1134e 0x27620fec4410095 0x20a43ee8a4d0866) (w 0x8fe0bc81af036a 0x200c49889a305c5 0x13843d442559242 0xa362ea89de850b)) (q (w 0x67a149c5970c81 0x164541405780ae 0x6e45d381350192 0x1b8455242b38922) (w 0x71c0e4821e856b 0x249c0d087f88593 0xca60e782b685c7 0xd563fc815b122d))) (q (q (w 0xd664938bb10ff1 0x268c1aa85970c8d 0xe3e09788c486eb 0x292c3a64393918e) (w 0xa34159877701ee 0x25344a083cb070a 0x2ec44b1858d0b2e 0xf21d9c9230342)) (q (w 0x7c112403d8d0a 0x2bac1ab826704da 0x1d0c4158a81035e 0x25341c2896f0f2e) (w 0x258c2ce829705d2 0x24cc26788d5007a 0x20140ad89230766 0x2a405883450036)))) (q (q (q (w 0x7e00d869710fe 0x253201ec1af05ed 0x5ae2ce885102d6 0x5ac4b181650679) (w 0x12cc06f815b1246 0x24cc43f803d1056 0x1a5c40241659702 0x18cc149894102ca)) (q (w 0x2a4058801f12d6 0xe24379401f8036 0x2e439240b18716 0x285403780650d3e) (w 0x7c40fb81f9043a 0x2a4017801e80cb 0x4140801a803f 0x2a614088ea805f))) (q (q (w 0x5961bf83671371 0x2c0c1b783710161 0xdca0b5c51f01a6 0xb3c46941f783b2) (w 0x280431082b6843b 0x12e425e87a885ef 0x2fbc571884686e3 0x21ec47581b9069a)) (q (w 0x12e43d443739006 0x268c58b851516e6 0xbc1b943b39242 0xede000801f1262) (w 0x200c43d8be911d5 0x133c4238969005e 0x400f83b709a2 0x24844d18b16876f))))))))) (q (q (q (q (q (q (q (q (w 0xc2c41443bd9262 0xf021e8c0df079b 0xef420887a90ca6 0x12ac1b582551346) (w 0x27241e88ae708ca 0x6e45f7846d0e7e 0x7c00d802f11d6 0xedc292880310f6)) (q (w 0x1ea21e8c0011262 0x234a1e9cb7309c6 0xd341edc847020e 0x24c41e8802f11d6) (w 0xf46000887b003e 0x1cfc4e48a4d0799 0xbc47583e188da 0xedc000801f0036))) (q (q (w 0xce454943b787a2 0x2c4a1e8c6370be2 0x69418482f9065a 0xdf4083884707cf) (w 0x7c1db802f11d6 0xdf6000880310f6 0x24c440181a70765 0x29c31680a48767)) (q (w 0xfa606f864e876f 0xf4a1f7c0df1051 0x24844d183b3077a 0xece4988803034e) (w 0x252c2ea80b10e39 0xadc0e780231786 0x12bc1b3815112c2 0x304573846507c6)))) (q (q (q (w 0x2424185882901be 0x6c151837d127e 0x1d1c3538969064e 0x1d0c304873f1392) (w 0x41c2368a4b0f72 0x2fbc1a6884711a6 0x23ac43d88030372 0x7c498802f06e6)) (q (w 0xfbc57340238002 0x41c01184ab097e 0xdcc1a6884711a6 0x6c498802f11d6) (w 0x8e000887b003e 0xbfc189815d0901 0xf820a8c5930b82 0x2ca17fc847020e))) (q (q (w 0xf9c42380b389a2 0xc2c41480df0966 0x8c01788eb11a6 0x21ec00f801b1006) (w 0x6c17080238002 0x6c10e8022805f 0x192c08e40238002 0x6660cc89e28627)) (q (w 0x125c0f682410ff5 0x5040cc437d8fea 0x1fb20a0c43704fe 0x24a2111c8c70446) (w 0xf4e17486470922 0x3641f1c2cb0445 0xfbe011801b099e 0x2fec3f081190fc5))))) (q (q (q (q (w 0xfd6150891e8233 0xe9422f842d08a9 0x14621fbc7310e2a 0x21e421088c70922) (w 0x182414683f706d2 0x1d3454c87430f0a 0x135426c84c70686 0x37c26e86e70d0e)) (q (w 0xe141f785d50036 0x8c26782e91196 0x1f5413f80c4851b 0x2ac01d849100ea) (w 0xa3407b83df0262 0x8c37382e91196 0x38406f80d90192 0x1a1c26e84cf0036))) (q (q (w 0x6c15781c107de 0x145201dc01b0596 0x56c373891512b6 0x137401d89a30232) (w 0xabc00084c7099e 0x37c06c8023003e 0xf8c011403b8036 0x11a2055c01b01b2)) (q (w 0x17541c282390376 0x46617488ca818b 0xec011813d018a 0xf020ddc0ab0d0e) (w 0x24544ad85250c4a 0x268c0ad83750c86 0x8e40458bfa8473 0x405585fd0376)))) (q (q (q (w 0x197400f8023055e 0x22e00d80d901be 0x10cc20985e90f95 0x49c1d280590842) (w 0x25bc3a18a81070a 0xd9c4e78a6a8157 0x20cc313819d0156 0x23442ce86f71026)) (q (w 0xba4465803f0732 0x37c00f80230596 0xee045803b0036 0xec40084970541) (w 0x6c06c80230732 0x231201dc08b09ea 0x8c0ad803f8596 0x36452e803b0036))) (q (q (w 0x464011403b8036 0x22c34480ab83da 0xfc00d82cb0076 0x297400d802302b6) (w 0xfd201dc01b01b2 0x4f4111403f9346 0x22e00d82e10046 0x270446484ab014d)) (q (w 0x232c312838502c2 0x167426782e90c82 0x7c011803b11a2 0x22e00d82cb0116) (w 0x29e462815b0fd9 0x8c045812785c2 0x56c48c408b8036 0x4f404541618ff6)))))) (q (q (q (q (q (w 0x165c15488c88117 0x17f446384910c8e 0x4643f6853b0732 0x8c01d808b05c2) (w 0x22c34380ab0036 0x8c093801a8077 0x29c011403b8076 0x43c5d681608117)) (q (w 0x6c165803a8157 0x27244bd83068077 0x1d34027873f0c92 0xc1a027c51f06d6) (w 0x27244bd80810c92 0x26742ec84288103 0x13c04087710eea 0x3841c2836b0a3e))) (q (q (w 0x1c5c3b880e481c3 0xdac28f8b030102 0x1dc4371804081cb 0x20407c80fd0d3e) (w 0xdac28f804f03b2 0x43e1c280d90bee 0x234446480e101c9 0x235c31986f70526)) (q (w 0x4641c282070686 0x7c011801b024f 0x6c170808b0076 0x24d457e8806803f) (w 0x2e0417489288077 0x12fc06f882c8117 0xe144a183c101ca 0x189432389250b2e)))) (q (q (q (w 0x684248815b0272 0xee49a88070076 0x277c26385d3146d 0x20439f877108d2) (w 0xe14319851f06d6 0x2e0414989268273 0x268c321413d8c66 0xa36174894e8377)) (q (w 0x3dc38b83210259 0x147c1b5804f0102 0xb2c00f42a9870a 0xab446343078036) (w 0x81c07083219192 0xa4c57e892687bf 0xf7c072832087c7 0x4641c282230686))) (q (q (w 0x202111c7ed014e 0x7b2040c51f06d6 0x1ac40941ed8d0a 0xba446583850f2e) (w 0x10421582b480d7 0x1cfc3b883a512de 0x13c1b580810e2e 0xe1400d82070a3e)) (q (w 0x140c2cb88cb1192 0x88c174834300d6 0x207a020c0a70036 0x117a035c8e10616) (w 0x14fc528871f0626 0x7e438e8183037e 0x133c1518ac3064e 0x1d0c304873f1392))))) (q (q (q (q (w 0xe1451e8a4b0f72 0xc2c41a40d181a2 0x544260840283f3 0x88e1f388e9132a) (w 0xad60e380a510ed 0x12ac4ca830b11d1 0x7e408380d115ce 0xad426783430446)) (q (w 0x1ac149862703da 0x1e5c51e873f0102 0x7e602083850036 0x20240e780d1056d) (w 0x205441383e7014a 0x189c0f682b503f2 0x1a9c040806b0526 0x1e5c51e87470e7e))) (q (q (w 0x6c02082a30686 0xc2c41640d1870a 0x1cfc4e48a4d03f3 0x220c1f3884b131e) (w 0x88e149863311de 0x250c435803d11c1 0x220c1f3884a8627 0x13c09c810711de)) (q (w 0x12cc06f80b28643 0xc4c1f3881f107a 0x88c190886b11c2 0x10400d838501a2) (w 0x88e185882081a3 0x11b439f89c9149a 0xf9c13e883f09a2 0x6c06888e310de)))) (q (q (q (w 0x7b440040d185d2 0x125c50b82a1100e 0xba41cc80d10ff6 0x29340b340d189ea) (w 0x1344236873f1392 0x218c1f38839020e 0x2c52189c15b11ba 0xe96267810712ea)) (q (w 0xca631383290149 0x175434280350cdd 0x283c4c483291002 0x2b9c39d87310d4e) (w 0x1f841ee84b3149a 0x133c15182af0616 0x18641368b1c806b 0x13f40bc842106ae))) (q (q (w 0xb142a1432995f2 0xb1614b83290cbe 0xb1440082c102d5 0x1e4c3a9864b0c9a) (w 0x27241c48103141e 0x29343cb8ae70e62 0xabc3f083dd0966 0x1f9c00d82a30686)) (q (w 0xd54185851f099e 0x122c3208807006a 0xc4c3f787f50b42 0xba400d80d102c2) (w 0x41c55d40358082 0xf9c06f84ab1072 0x218c49282390782 0x18943fa891511ba))))))) (q (q (q (q (q (q (w 0x269450b82a10a4a 0x18e44d183750376 0x12bc060825881a3 0x62c0c187470e7e) (w 0x41c193898f15f6 0xf741a687e302d7 0xd0c00d82af0fc2 0xba43fd83850fce)) (q (w 0x4fc09c87f88377 0x1fec18581bb100e 0x34417487ef0fee 0x4fe00d8041006a) (w 0xb8c41d8107009d 0xacc41d41bb8342 0x13c1b580f7020e 0x13c41e0404f870a))) (q (q (w 0x124431280df020e 0x249c1f1881f107a 0xaa2027c1bb009e 0x4c004886b01ea) (w 0xabc02781a507ce 0x37c0b5883a8013 0x2ec4433881d07ce 0xd0c00d80090b2e)) (q (w 0x2732004c3850cba 0x37c474864701ca 0x237c40a81a10922 0x4fc31c82070012) (w 0x10401a80d1070a 0x165c1e040098036 0x68424886250c8e 0xc2c46f87a715fa)))) (q (q (q (w 0x4fc01a80090292 0x13741f440098cba 0x9f441f88210782 0xd3418585970c4a) (w 0xf4c57e81a10922 0x24471892910de 0xd4174801b0cba 0x4f401d4009827e)) (q (w 0x253a009c0d10642 0x4fc00480130116 0x6c1748041006a 0x9a401481548013) (w 0x186430d85c1163a 0x215c46885c7052e 0x1d4c04c84ff0842 0x16c0c689c90d0a))) (q (q (w 0xabc2598a4d0f2e 0xc2c4094013899e 0x4e16788bf0026 0x168424b8a1711ad) (w 0x44c16780130a06 0xb3c004402989ea 0x180c34940358036 0xeac195871d0cda)) (q (w 0x76c08b822b0452 0x96c310861d056e 0x1ef437f86dd0dbe 0xcec34e86950006) (w 0xe1407e80f901f6 0x46c14d898a8007 0x165c4ca817b11a2 0x23e441988c912ae))))) (q (q (q (q (w 0x12ac3a386c5069a 0x11a439f89c908c6 0xc17c80d9070a 0xa446382070c72) (w 0x182454087470d4e 0xd0c52587b90e86 0x3644e4846506da 0x11a439f808110ae)) (q (w 0x215c1a64003870a 0xe4c00184dd1066 0x6c0148035118e 0xe01a88bf0012) (w 0xee28185971191 0xec08780e51209 0x3641038393070a 0x140c2ce80290232))) (q (q (w 0x2401a81190006 0xb3400340038036 0x1f201ac0030013 0xbe41858a9d0522) (w 0x1ccc448403b8612 0x249a020c8950fd2 0x2922027c9291306 0x16e2f98419083a)) (q (w 0x9b41378a2b15b5 0x232a03ec5f904d2 0x21844624081949e 0x37c4ab408b9196) (w 0x232c2c188c88133 0x26601a809881a3 0x1cec35381d305ed 0x1dba072c36b08ca)))) (q (q (q (w 0x226c34282330966 0x1d4c07288950b0e 0x2041b584651392 0x81423140f98116) (w 0x34404040fb8d0a 0x161c2c8893681a3 0x34607c80d0821f 0x232c31a8afd118d)) (q (w 0xd43f6809901a2 0x124c46240998006 0x164446840d18c8e 0x19340f940f99192) (w 0x1a141e783e50cd2 0xdbc46885bb0baa 0x74c523859b0a52 0x147c2678887118a))) (q (q (w 0x1cdc50789890eca 0x255c52687970e62 0x232208bc0d10006 0x45c08cc8c50b2a) (w 0x1e5c4ab411781a2 0x1fb41a18117070a 0x221a04cc099006a 0xd4001809912be)) (q (w 0x1fa201ac035117e 0x58a04cc0030f16 0x7e208bc6430926 0x29ba08bc1170c66) (w 0x235a09ec05f1502 0x19d209fc8a1059a 0x52658e832f0be2 0xc241858821101a)))))) (q (q (q (q (q (w 0x17c53741558ca2 0x1f04540880f02c7 0xd5c23481b50e86 0x29644138265098e) (w 0x2c7419780630cea 0xc2c40e880d103e 0x5541c281390612 0x45c57e813f0ca2)) (q (w 0x228208bc00301be 0x45c09cc63306ee 0x22a08bc2af0006 0xb3408c408b859a) (w 0xcbc1dd85a50a4a 0x2494045853b0612 0x1904249888f10c6 0x22e15781390c86))) (q (q (w 0x194449b886b0291 0x5e427f416b8612 0x994263817b86ae 0xcbc218867514b2) (w 0x160c4378949163a 0x12cc4e4816b0ea6 0x1904087804f149a 0x522027c3090ca2)) (q (w 0x13c0728895109e 0x194457e81550612 0x1d0c09e87c0809f 0x131c1ab896f036a) (w 0x19d452c882704ca 0x207c58e832f00c6 0x194457e880d103a 0x43e1858309070a)))) (q (q (q (w 0x1694435832f0775 0x293458888c6827b 0x1cfc3a189c90c12 0x29642e984c708d2) (w 0xc24328832f0cea 0x2934218810c8293 0x5244338bdb10ee 0x394087813d00c6)) (q (w 0xc241c28afd0c82 0x1cc2072c3990a76 0xcbc5268a59012a 0x3944278891101e) (w 0x13c1c283090616 0x45c0458afd027e 0xc04c81390006 0xd601a82af0686))) (q (q (w 0x122a045caaf1111 0xd404540958b06 0xc143f540358006 0x26618289e68117) (w 0x2c2072c6390c86 0x4363428a3d07ca 0x1edc086801d1159 0x1ddc30480391496)) (q (w 0x22bc45b88650ee2 0x166c44288bd10e6 0x33c06e86470b2a 0x228c45888ab13ce) (w 0x18d418583051022 0xc31c808b01ca 0x191a087c0350686 0x22b208bc4930b2a))))) (q (q (q (q (w 0x118c25584b30782 0x21cc2a187711392 0x191c457859b0a3e 0x22f44f381f5022e) (w 0x221445188b11156 0x18d418583051022 0x43c3ad80e50c4a 0x43e01a80030c72)) (q (w 0x82a09cc6850605 0x1d0c4bd8a810c12 0x29a451e851f0e7e 0xe6444288ad115e) (w 0x7b445b413d870a 0x22da09fc8b1115a 0x4f409c88b10b0e 0x22c20a4c8ad115e))) (q (q (w 0x18c2c188b703da 0x22f445684b30292 0x2bf418583051022 0x3dc5d341498c82) (w 0x7b44c588ad02ab 0x4f40aa801682d7 0x26445174017915e 0x14945d888ad03da)) (q (w 0x16440b588b6827b 0x228c0fa8017027a 0xc1444288bd1162 0x52431386350612) (w 0xec41840178116 0x3dc0838027026a 0x22dc09f898b0372 0x9e409e863d0b22)))) (q (q (q (w 0x214c45888a303ea 0xc241828885117a 0x1d6c0a486270c6a 0x43c1cc80170192) (w 0x39200bc0350006 0x5e44e840278c66 0x22c41ab843112de 0xeec2f88265116e)) (q (w 0xcbc01284b30cea 0x214c4568811163a 0x9c184830b060a 0x18cc0a286430922) (w 0x5e01a80170ca2 0x17542678a450219 0x237c5c283c0804b 0x1edc41a81d5004a))) (q (q (w 0x2bbc4bd80391496 0x7d43b887770c12 0x147c2ea88bf132e 0x238c47088ef0c4a) (w 0x45c50b86430c8e 0xc444849310c2 0x2b1c09c402591d2 0x7b4471858311c2)) (q (w 0x190446e81d111d2 0x2dc2013cafd11be 0xf4451b8835098e 0x1cc44be824d0be2) (w 0x22fc40a84b308be 0x216c52985a50622 0x74457e88df0c82 0x2c4201cc02711de)))))))) (q (q (q (q (w 0x29642e984c7171a 0xee1c286510cea 0xc5c19c8aad0df5 0x93445f81f50076) (w 0xe42c188e3070a 0x2bf446f802711de 0x237442d88890c82 0x136426a817e804f)) (q (w 0x292c41a84691332 0x41c084810314b6 0x2bc4248877701ee 0x17540fa88df1622) (w 0x238c45f838503da 0x9c319863511de 0x744474802511ba 0x5c3f78889114a))) (q (q (w 0x5e1a18003006a 0x3ea012c05b00f9 0x1a013c0df0966 0x5c001803585ca) (w 0xee16c82a48073 0x5c0018039000e 0x16e1ad811c8073 0x1f652c83390499)) (q (w 0xe40018a91002d 0x25140f689508007 0x2c0a00bc58300c6 0x39649c803986d6) (w 0x24e4149880b009d 0x29343988a0f0072 0xc2c48d882301be 0x16a42d386430926)))) (w 0x13e00188e50b56 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,9335173955885344686144),(2,1040433780048076967),(3,1376296),(4,11274739765),(5,119860593524869),(6,761178712884183092),(7,5132066189152810508699465149055048),(8,119860593524871),(9,5132066174945238525245905858633753),(10,119860593524883),(11,41377211418517278851170368461755580489),(12,815244448400998452),(13,92915846938676),(14,1843241),(15,6235476935654840475702),(16,567612091668746423928229493552451414016006),(17,1116985623434821720),(18,345768261881412394424427746106644018487446),(19,38387564173822681921527837),(20,626472921746109824225572724761),(22,9150400305008338599988),(23,9150346227178059530305),(25,9113736533433573089444),(26,11274723353),(27,42374213582136208060268726453097013270),(28,32644834507279763644162068),(29,1139516812086812697),(30,9408708765239559299225),(31,616554592090640098806706274328),(32,9187235209526290743320),(34,128450951049373550557331463),(35,136905372737737),(36,972869339471618183),(37,113263121064073),(38,9335097462316812542088),(39,42374274431842411468623899543609016373),(42,75264044891631319927521433),(43,869287647687991453),(45,32039854985041848588976134),(46,596758434119231254397963542704),(49,136905708413157),(50,149673846065331318688330968337021767230350633294159876),(51,76169743042074924440166532),(53,1139536056761712668),(54,8560081976655388745861),(56,7969898762884168753285),(62,77078356160941473192493215),(63,123625209237920110642372614),(64,136904767750198),(65,386578382959305069783817477890380000296977),(67,1121526065091354820),(68,54710128814497625532801076),(69,1139516818797789208),(70,626467786025566776830234755204),(71,345768926515665459991283141704777471303812),(73,12806838611272645356257860649059975754556821703070234085613590),(74,140204444541157),(75,9408956492908697215096),(76,76472564846832134021251124),(77,38387121451964912892387357),(78,344406966280476899624855140210414734475286),(79,76473007604734096521314457),(80,725163654659670032),(81,1139547611097112640),(82,9335137994716478775460),(83,1121489220780081176),(84,136352327729205),(85,9187451419142446972952),(87,1139547057314267164),(88,262474421489111940856354586628),(89,3579082729847573962772),(90,1551020941521707229311223422574576136093996538072486051861),(91,1139520669034807324),(93,316946805938140664084956717085),(94,1121522214719889577),(95,9187239740613709070360),(96,130868175467782954218061843),(97,972865490711109768),(98,316951037621262706501235703881),(101,1134994527540666500),(104,1121523860832321590),(105,2292182188181463838263381710028846),(107,9334953320733141573653),(109,70126110225837436143992964),(112,2821198092526025375073323273815974639103705109),(113,5172640919437395281455891464077448),(114,564533302859334660358784229396),(116,9334867706160196362265),(117,623987068029811007700732100742),(120,345768926272266627927230583175736703254552),(121,136900540301401),(124,1121524407836901430),(128,1116978479696379925),(133,1062975419631083653),(136,2821381865110723992326494328705463649009860673),(138,85772107956245),(139,136904567234713),(140,1121524407031365686),(143,4685909892268955181085),(144,140204444623017),(145,102032733311706688722577971972715785415116492980175081931500945430),(147,5132066174945201663282956435111989),(148,76171513875449609345310785),(151,136904298799273),(157,1139547607070015552),(160,21270224078386015904499766873299623953),(161,626470505961064443005281575074),(165,626472923960183034416919871540),(166,9335079421524586995733),(167,835857088405922078978042987523248175652477418894406040757968038248470),(168,76473450452706948768088221),(171,8301940149613401129108),(172,1121531562179494040),(173,136902687924377),(174,1085469776657326242),(175,1144000077460652053),(176,9187514469537230159896),(177,812122821504678280811744927761),(178,896324634051018772),(179,109955995140124),(180,4868253721004279430196851724976201),(182,9335169493518477172829),(183,13208440776058035019849),(184,21270224078386015904499766872292966448),(187,1843368),(189,7139886082771022268525222151520336),(190,23112771417947855561690311872348928015883804803127),(193,4685941425714227699774),(194,571997214891462477152714293383),(197,31435871735610398470225927),(199,316946806011927643679605063753),(204,871548175221081539510446596113),(205,72846082639502608847601817),(207,869291495978688669),(208,1121528813467279513),(209,9187239727969392402486),(217,9408852893622244491421),(222,1008892088639291413),(223,1842008535035191302),(224,98966247489557),(225,1148557009174192318),(226,76473450466216650286211234),(229,12148039828),(232,9335174030108285902912),(243,8892375604550803300525),(245,887308094182588581),(246,38387564205356127261229129),(247,4685909892268954984468),(251,17614319630945720700304932218622590982),(253,347130055983349213844583147740300978626692),(254,8892344068356550746249),(256,5152326320672602230556326653649028),(257,614086268241384489682369183816),(260,16912728087),(262,9187564012436163166344),(263,7969898751339095335045),(264,1139510221728038933),(265,1026904284635602999),(266,3800484193328966434857),(267,487301631484059930168359232224634370834436),(268,1121515065813286966),(269,70126147164357731277897860),(270,136347495342105),(272,596747854320938922644857962632),(273,1139537162514776092),(278,1135017066924613713),(281,106390195064589518612693065),(283,2190757759251544668352068463411268),(284,345768926677954430454153225033149447372824),(285,102266259734690),(286,1035953266741813302),(287,337592178876816058962395359715393226219573),(288,136904701575337),(289,105015844151461),(291,1950149351917895700),(292,76171182140357687318487176),(294,139100369043618),(295,616563054571575572791290544228),(298,614091104387384784523794907160),(299,56494339979132717992911096252432031750),(309,1080947480969355319),(312,869294244757758097),(313,1139537161709469760),(314,849265557261980495376026419238),(315,23295503726828868833082236029659984696961229848672),(318,126454441230359),(320,136347495440437),(322,77078171598925695356076152),(324,3579091737046694469654),(325,1085473625552068770),(326,1144051205892194406),(327,9187383865151929393302),(329,136905708314793),(335,15385039469419541471257),(336,136905372663977),(338,139101173366836),(339,69218419633349396719222920),(341,4868332962467375985198175712116790),(342,1121522216397512857),(346,9335083949867857633392),(348,564555368043046983271384285236),(351,1035911484024561719),(356,127555161366691),(372,16711999657),(374,16643530793),(377,900803493190180919),(381,99517480583325),(383,42041865882172282256535079700247535669),(387,761166618121928769),(390,3481969),(393,42041886105159252016641960282348249141),(394,4685981958111477964862),(396,5132066193989657485290552578818196),(397,9335097462319832473769),(402,316951037621258201802096492582),(404,32155857393618231562911769291946391873915995226132),(406,869299742987010207),(407,1148524020670759074),(408,7969862721992052097160),(411,123153423269953),(414,138555176591462),(415,1139510221727825944),(416,38689205319407381657157654),(417,67),(420,77077544396104293640642719),(422,9335065917327406284959),(424,77078356138414129206861986),(425,106115018989589),(426,9187505462337841201176),(428,9187523509171943899160),(431,1135000025098764425),(432,887298196832829572),(433,896305396087570564),(434,124804368744580),(440,9335169517714511872120),(441,626472621581014533591186014232),(442,75261867810994517262794776),(445,112163609419908),(446,2776747703451951740202836318455033828446240792),(449,76473745654669071571763400),(454,626472923812519003786308157492),(455,1121520013615366198),(456,1139533863174537280),(458,113263121064070),(459,126457663250566),(461,38689205310397981835845663),(466,38690312196112147047440415),(470,8892375574860163776647),(473,76473708391824173130383384),(475,9335137994716076122276),(476,628948804112666883595994980484),(478,626472620843104238246224789528),(480,5152358512554121880115829651734681),(483,15053020595190753755202),(484,76471199355392125575790617),(485,138553767559237),(486,1139547058119573532),(488,1148557008703971487),(489,9187523476739907698784),(490,1540284404780687391),(491,112163609419913),(492,1116976278525190199),(493,136350046027799),(494,98966516727829),(496,5132063706318456617759399320395798),(499,9334921788944721109145),(501,70126110225834137407783044),(502,864790092622331959),(504,9335137994713458876569),(509,344406966280476899624855180764255347720312),(510,42041866001034777786237199732716535830),(511,972885832011817093),(516,1040457421158785193),(517,631425893744219545031525990502),(520,1013430876934627488),(530,38386973837475527985987606),(551,1035937876733272169),(555,1860043277463175241),(578,1540287702308691987),(581,17114800360),(591,9408965504507206557855),(595,1878056576125435977),(610,8892402623947866505385),(631,1540282754506612767),(641,136904767946806),(680,1071984270166769830),(682,140204444623077),(737,1085493417432424617),(744,76171219038349435975631020),(753,13503521126143398363182),(764,1144046262788145326),(765,1144045712428351662),(772,3481959),(811,1144045712428294318),(827,1148555360644874430),(829,188025011970118),(830,1540279455971729415),(842,1751936540138848260),(843,16911867929),(845,2941269),(848,1842008532686258180),(851,3547445),(853,138550545686583),(856,1031423831812808851),(858,3547409),(866,3547417),(867,911162558709727164257830248496),(868,136905774579814),(873,3547421),(875,250092300385911634847986851862),(884,1144046261780881473),(891,136905708413097),(899,63639386761100925068469608393353134146),(900,3547457),(905,252563344724350999821138575364),(908,16644571177),(912,1026900988382969956),(914,900800198816596040),(916,138548264091780),(926,8449514117048363720852),(930,136905708413129),(934,1540287703315718166),(940,3514721),(944,684627416702812184),(946,3481957),(947,136904701681880),(950,2924853),(956,9076883578782177681577),(959,70126147015728496335143072),(960,76473450466229846036521136),(964,869299193432563872),(969,227057339220018),(971,572010483688054813),(972,106390194929467784755159071),(975,463926291855605782),(980,1117012568181407864),(993,10201538625),(994,1031423831812767891),(995,13134590746619634556964),(999,1148557009375502556),(1000,8892344063958369771673),(1017,12080586817),(1029,13208364209916567371849),(1057,27716837426),(1064,140204444623079),(1068,1085494515534733448),(1070,8301940149613870915734),(1071,77078356160941473930887326),(1072,136904701452441),(1081,8855473082259450224692),(1082,9408924951217087725728),(1088,8560158541147924627616),(1120,16913072217),(1121,8855464075059792781364),(1132,16912425025),(1133,1080989263015518262),(1139,123315119627687931564097602),(1145,1080989268317249641),(1147,1026930674324283446),(1148,869296994543542434),(1149,1135039062794510441),(1151,136905171460325),(1153,1080990362527146085),(1155,8412616116501197168692),(1157,1116972980930379896),(1159,1135032463845695593),(1160,70126110225834137407889544),(1166,67798375982450341819159346552366448702),(1199,6442893353),(1206,11275280449),(1207,1540287703919870025),(1208,1540287703919820879),(1209,1080990362527146038),(1212,54407307126829604659429416),(1214,3383639),(1217,16711999717),(1218,115457138711699237825658942),(1220,3383679),(1224,1067452075250319412),(1232,977365239832772680),(1233,977347096280104984),(1234,136903694819497),(1250,3837377681476855341064),(1252,3416405),(1253,2892117),(1256,103668968123693699798007840),(1257,38689205319407381657468960),(1262,1139532208941039644),(1263,13208364209916567396425),(1265,871548175221081539510446325777),(1267,8006697660043565269044),(1268,1013420427815624854),(1270,115759370103550851404333136),(1274,810740295594737689),(1276,77078356138428975835119791),(1277,1148524019664019609),(1285,127554691555464),(1289,9335137999664684245168),(1291,17114800344),(1292,9408839382822892593309),(1295,1085473625820438688),(1296,71939646596761015184359593),(1297,544987238132531220),(1298,8892235973167320187016),(1299,3800484191129942917140),(1300,188022796787734),(1302,3449175),(1308,129662016957052695440130080),(1310,1540300898059354182),(1311,2793801),(1313,9335097462319832735908),(1314,1540282755513245715),(1317,3514711),(1318,1531277205525930013),(1319,16712007911),(1323,38690312137562603112677408),(1327,1531279404817907785),(1328,98966515687445),(1330,1531277205525733396),(1335,812122821504678280811744927752),(1338,8301940149613870915732),(1343,864790088797052953),(1344,3481929),(1348,1531277205526126660),(1349,12544920962997009711124),(1350,16911966233),(1355,85768417288246),(1359,139649252048961),(1361,9187383865151929393300),(1364,72845455238512379174199438),(1368,8892344063958235553945),(1369,16911966261),(1370,136904768561305),(1377,38386641715003663019458591),(1380,7121298995897762578577),(1388,16712081639),(1392,1531279404549349396),(1395,423388948413464596),(1396,106115020210338),(1397,106114550349981),(1401,257522661258169927714497413142),(1404,38689205319407381657157652),(1406,136905708282009),(1407,188022797180950),(1410,21103725755664602793293956060455157782),(1411,10604437637),(1413,131951999451159),(1422,139101174349986),(1424,16644472873),(1425,136347495342121),(1427,981897982155882520),(1430,711654512695975969),(1431,8302034751047723458720),(1432,139104261415079),(1434,138551418593308),(1435,12953493532),(1436,1720445434923409502),(1441,12953493678),(1443,1603340298196131908),(1444,1080990362527146057),(1445,9335169515514481582200),(1446,1121523865060425782),(1448,1878059875465732164),(1453,139100368060444),(1454,1139510218037370934),(1463,16712122457),(1471,38690312137560402881421341),(1472,140204444491929),(1473,1585336894332870685),(1482,38689205310397981164560413),(1483,16712122473),(1485,1148555360108077278),(1488,126457663250583),(1490,99135754595086069412732996),(1491,9187491964736656031892),(1493,6235715653377287422097),(1496,136904768757913),(1497,16912908409),(1502,8560081976655523029127),(1503,1878068121399910453),(1504,16912424985),(1505,1040457421158686884),(1518,574465840824801729019882274969),(1519,83571004317720),(1520,139101173915673),(1523,1139516818797592600),(1527,9408978994411810865312),(1529,77078356066349937293803673),(1530,105561236963353),(1536,9335137994714465509540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8a014c0290069 0xe45a382b11086 0x257400b893906d6 0x1ff4249804f1236) (w 0x190c2d585a70052 0x22ca00bc0030c82 0x239400b8029860a 0x35401c40178006)) (q (w 0x1ff448d88231272 0x2bf4246830b0526 0x190c00b892b02ee 0xc47285ab0b4e) (w 0x150c1638670802f 0x1cfc3b887b308da 0xe45df80288073 0x16ac2d485ad099e))) (q (q (w 0x18d44a2863312ba 0x6ac28a404f919a 0x246c42084ab091a 0x202c26384dd08c6) (w 0x210c3b880390e62 0x16b41518bbf01be 0x208c01485ab0b52 0x2334027892b0616)) (q (w 0x18cc31a895d128a 0xe00188e5002e 0x12344624017972e 0x60436b4039918e) (w 0x9f418583271042 0x15dc44a83e7107e 0x133c32384931232 0x1b2446587fb10de)))) (q (q (q (w 0x223a027c6350aae 0x2f9a07dc7e90926 0x75c0fb410d949a 0xf7458e82b704a6) (w 0x41c08187e3033e 0x28f4236864d0716 0x1cc4353897d0f26 0x133c14b810d0e76)) (q (w 0xa8c3f388071002 0xd0c31982af0626 0x3ec05385590a3e 0x15742af85570c8e) (w 0x40e00b8003009e 0x26440080a30fd5 0x15742ac86470206 0xc2ab8639009e))) (q (q (w 0x2ec43fd404f802e 0x268c32340999252 0x13c04c855d0147 0x18d400185570c72) (w 0x9c111404f802e 0x15f444a80bd1162 0x45c48c83831292 0x155c36487fb126e)) (q (w 0x7aa081c6350c4e 0x14c42998309060a 0x189c3fc88010b82 0x247c1c18916821b) (w 0x15942b5810d0926 0x155c3238627040e 0x158c1c1889a821b 0x1fa407d88930926))))) (q (q (q (q (w 0xa5c02e410f8aae 0xa543df405d8b82 0x4760bc819106ae 0x1d4c4e48a4d0115) (w 0x1f8c196811d0a02 0x1744008685172a 0xc6c18587e10966 0x201c24b87f9099e)) (q (w 0x18cc31387e70fda 0x22ba045c64709ea 0x158c1c2813b0f2e 0x18cc48b894300d6) (w 0x1ae2ab86470926 0x18e4053831313cd 0x47600185570c8e 0x25943cb830b104d))) (q (q (w 0x4742b183850296 0x124c03580bd0706 0x191c086810f0116 0x189c00185570206) (w 0x1ae02780170c66 0xe0c4008491125d 0x191c4d183990ac6 0x13c035809906b2)) (q (w 0x189c00185570c72 0x22c2027c0170c6a 0x232c167806b860a 0xb3c458408b8c6a) (w 0x5c31a88cb04e6 0xc144fa4099809e 0xb3c46b4103910e 0x2982009c6330026)))) (q (q (q (w 0xf24573410d8616 0x228c07f84cf021a 0x40c0098305117a 0x13c04c855f0c66) (w 0x22aa081c003002e 0xc1445688b7008e 0x191c0818039059e 0x155c04c855d0ab2)) (q (w 0xd2023c04f0006 0xe0a01ac03b040e 0xe201dc64700ba 0xec46885630026) (w 0x189c16788871192 0xd42ab86470116 0xc00b804f008e 0xe618288ae8027))) (q (q (w 0xc2c40883dd14c9 0x133c236873f1392 0x158c455848d115a 0x44c31988b7117a) (w 0xc1407f85570c8e 0x155c00380390076 0x4c15286270006 0x13c023808b006a)) (q (w 0x124c1504013802e 0x156446e888911d2 0xd63f7855d0abe 0x23741c1856311d1) (w 0x238408b80398aae 0x189c00187ef006a 0x5c009863511c6 0x4c16c88be806b)))))) (q (q (q (q (q (w 0x74453f403b806a 0x238c001855911d2 0xd400b88bf0c6a 0x3a408d40478026) (w 0x13415d80590192 0x1b1416788a503c6 0x237c267846d0e8e 0x11c4708039025e)) (q (w 0xd407f803b1112 0x4c47788e3117e 0x189c31586330c6a 0x4e0018557002e) (w 0x158c49c838312a1 0x2514249891b0aba 0x190452786470c4e 0xb3c01440178aae))) (q (q (w 0x239400b87fd119a 0x2c72001c0030026 0xc2419781c30be2 0xc240f5401390f6) (w 0x17042c085310a66 0x2c8c44e40178a46 0xc00080298046 0xe618288b8806b)) (q (w 0xd60018001006a 0x8fc0d784b31051 0x258401383cc8077 0x4c4b482af002e) (w 0x11e12f8550804f 0xb3444e83e705fd 0x133c001887b1006 0xf82027c00311a6)))) (q (q (q (w 0x5da02ec3e707b6 0x24c2045c93104aa 0xc2c07a409982ee 0x29d442e80c3160e) (w 0xecc04c807b01d3 0x13c49889a30372 0xc49082af1006 0x25a40018012809f)) (q (w 0x13e001894b009e 0x9c081c577127d 0x21ec267805d113a 0x227400b8102804f) (w 0x2204123874680bb 0x20a458e846d01be 0xdcc423830b020e 0x234c151805d07ce))) (q (q (w 0x6e4157887b0aae 0x2f0a02ec0031006 0x11941b382b7039e 0x2724185882901be) (w 0x11b43a3873f0d4e 0x211c46981070546 0x227449f83e706e6 0x1744b0857d0ade)) (q (w 0x21ec40180271262 0x4c4b440278006 0x252c01a804f004e 0x7a429a40138006) (w 0x804485402786f2 0xe2027c0ef01ce 0x2f7c009c0030026 0x4c17380068073))))) (q (q (q (q (w 0x40e16888c480bb 0x43650588f90449 0x14086807b0205 0x155c02e830905f2) (w 0xe601c8013006a 0xe402ec2d11195 0x2c2c51140398026 0x24ba087c4b309a2)) (q (w 0x282a08ec96517e6 0x221209ac86300f6 0x221209cc8af0aea 0x185209dc8b70af6) (w 0x4f62e0828b0bce 0x214c09c813b163a 0xd42ab82f9060a 0x43209cc0390026))) (q (q (w 0x143f588ab00f6 0x4e418482f9060a 0x1ac01c80350aae 0xc1400b40398072) (w 0x5e227889b1126 0xe52035c2d111a1 0x170420787f9177a 0x179c30c86151442)) (q (w 0x1414b82c9163a 0x22da09cc2f90612 0x1ae182813900d6 0xc14035805d1161) (w 0x15fc2bc8573002e 0xd42ab80390732 0xb4446d40138026 0x1ec002810c802f)))) (q (q (q (w 0x24e409e8950806b 0xd444b85750af6 0x246c18482f9163a 0x155c4a287fd10e2) (w 0xc00989550002 0x15cc0358896806b 0xd41cc857f0af2 0x25544a280010aae)) (q (w 0xa2009c0030026 0xecc423402992aa 0xc1401488b8806b 0x1d4c0bd40298006) (w 0x186c4e4826d0842 0x133c2598a4d0c2a 0x24fc145808b0b82 0x21ec2b2855f12c2))) (q (q (w 0xf8449840398aae 0xd5c46981b9020e 0x211c08684dd04ce 0x22741f388f900f6) (w 0x248443d88030072 0xa2c4fc40398aae 0x15942af8961127e 0x2ca02ec55710f6)) (q (w 0x6e449888d30966 0x22741f38bef108e 0xa401c896900ba 0x2c7440182f90026) (w 0xc2c41480df10f6 0xa600183051172 0xe608682690c29 0x23e403d8b1d0b82))))))) (q (q (q (q (q (q (w 0x209c4068167103e 0x17618582f9101e 0x12cc52689cb0651 0x42ab8681099e) (w 0x1e04448406b81be 0x249a045c88f1126 0x9a426286150b82 0x40c059c07b021a)) (q (w 0x155c145806b0116 0xb444b9406b8002 0x417c8b1d00d6 0x22e09a884e80d7) (w 0x14ec5ef805d00d6 0x156c2b085690aae 0x1ae00980290002 0x1fe458e88f913f1))) (q (q (w 0x1f9c3f48801100e 0x27e4450410385f2 0x170446441399126 0x434134861505a2) (w 0x54c04280828277 0x2cb43e9891b1072 0x25c409d807500f6 0x1cec39886d312fa)) (q (w 0x156c2ab84b3149a 0x20e12980df0002 0x2cc48a8bf31249 0xa2c09c83e70106) (w 0x42ad85690aae 0x47408788448107 0x2c74041889b07ce 0x15842b4830b05f2)))) (q (q (q (w 0x17404580df0002 0x155c1a1806b0206 0x42ad85610ad2 0xe202ec0130052) (w 0x264403d8b1d11f2 0x1fac4298885116e 0xc1417c805d1156 0x156c2b085690aae)) (q (w 0xa600980290002 0x24c442384d10075 0x284a01cc1b9034a 0xd5c49f896104da) (w 0x23e42ab855d0ac6 0xe4590889d0046 0xbe41828b1d1172 0x200c4aa80290026))) (q (q (w 0x7b201cc00310f6 0x159c000403b8ac6 0x4e00980290072 0xc18288b9043a) (w 0x2c00887248053 0x2f840144039802a 0x158449b40138026 0xfb44754029927a)) (q (w 0x4c45f80030026 0x18641d8885880bb 0xc3c2f382871442 0x155c42d824d05fa) (w 0x23742ba888900ba 0x42ad88e30ae6 0x1ae009800311d6 0x184c30a83af008d))))) (q (q (q (q (w 0x148c298824d0bce 0x15fc2b488dd11c6 0x11e2e0855710b6 0x186c59883b50441) (w 0x159c14388dd0c2a 0x148c471824d05fa 0x22240f18c010a66 0x1ac47085c1008e)) (q (w 0x23ac000855710b6 0x11e02e80030026 0x222442d809f0fdd 0x15e447088dd17ea) (w 0x11c474857b0ada 0x4c475800100ba 0x1a40c240038006 0x11e16980028027))) (q (q (w 0x228a02ec2df0005 0x1c001805d05a6 0x9601288fe80bb 0x174c2ea88ff1195) (w 0x1e3c1a38a3880d7 0x10c434386c702e2 0x21614285148107 0x8ca045c1cd0569)) (q (w 0xd7438940b38d0a 0x30606680c08207 0x66a066c1cb05f5 0x624212410f891e) (w 0x4e6244829e823b 0x4a209dc47503dd 0x169c06941298d12 0x2c61ae80b081a7)))) (q (q (q (w 0x62a09ec63906e9 0x16441c1413f8212 0x52623e818e828b 0x502062c5630189) (w 0xd7448e41418d12 0x23e247808e8297 0x192010c35b0041 0x15744ef40659236)) (q (w 0x5561b5821482a7 0xc620a5cb390295 0x23c403241678b1a 0xc16988d680cb) (w 0x5c616988c482d7 0x1c0018a4f0b16 0x7431a815882f7 0xf4412641598732))) (q (q (w 0x25f41ea884502ff 0x24bc1b584650e62 0x2e0449e88d110ee 0xaaa0c2c15915b2) (w 0xd1446488c70d22 0xc44023818b8bfa 0xc0c281591702 0x5ec0b580950732)) (q (w 0x5ae16a800282b3 0x10440786910175 0x214444d816b0622 0x224a020c53b0006) (w 0x221c4508041012a 0x10602e817b02b2 0x51204ac2eb0005 0xa0a2c0630c4e)))))) (q (q (q (q (q (w 0x1f442f4159953e 0xcfa0bdc4c700fb 0xbac3f641858966 0x1c023818f8006) (w 0x2de25980b68337 0x285c249817101f5 0x564001819b0226 0xbf40bd814881f7)) (q (w 0x2d740aa80f90d22 0x1fb45c0848b118e 0xd144658857012a 0xc16986330006) (w 0x3e63488148812b 0x3ec003809502b1 0x206a020c05d0082 0x4ec5ad40958276))) (q (q (w 0x208207dc95f0006 0x209a0a4c9290276 0xb4c07d41718276 0x106020805d0006) (w 0x1a07dc59b1569 0x1a245bf40418082 0x24ba0bdc927103e 0x5a6188893d02d2)) (q (w 0x140a0d5c3110555 0x168446241bb8b3a 0x246c18341d18a06 0x75608980a683a7) (w 0x74a0e8c1d10081 0x22f20e9c5570b42 0x7440edc48b0596 0x746001804103a6)))) (q (q (q (w 0x7ae21e85ed0c31 0x7b645182e10005 0xdfc3da8a2d0cf5 0x1040f680a683df) (w 0x7b4165800283db 0x3dc050828e83e7 0x1d642368b830332 0xe943da87b9145a)) (q (w 0x133c45b88730cde 0x279c43082a10dd2 0x1fac455838d12f2 0x7b418f816b03e6) (w 0x81c00181d10cba 0x74c28141d18082 0x2d7457c41ed8006 0x65c0018689099e))) (q (q (w 0xe3c0f688c70006 0x23442ac801a832f 0x27c10c88c9119a 0x1fb407d81350926) (w 0x74c0cb88c5055e 0x65e02081d10006 0x201a0f6c00305aa 0x122c49281ed156a)) (q (w 0x7b6020800303a6 0x3ec0f9c13b067d 0x7dc188817083ef 0x1a403980f082e3) (w 0x5c60b8800281e3 0x5241f581ef1309 0x1ec02a831103c2 0x13d40f988610926))))) (q (q (q (q (w 0x3c20f7c689099e 0x5c40f7804d00f6 0xc27a81d30916 0x3c4188809481e3) (w 0x156449340958006 0x5ac04a80a281e3 0x7440cb81ed063e 0x256020800303a6)) (q (w 0xc1c2d385ab01c9 0x3965a383068147 0x25744b2856f060d 0x5c62ab80e482d7) (w 0x1cdc3b2816b0916 0x5ae001836b15c2 0x155c0cbc939060d 0x235c319848b0526))) (q (q (w 0x5ae00181bb02d6 0x6ee00182cb0fd5 0x2574146855d060d 0x254001848b03a3) (w 0x1cdc3b281710082 0x104001836b15c2 0x76c0014171812a 0x5ae020809502d6)) (q (w 0x5ac2ab8597032d 0x5ae020800302e2 0xc1c0b8c55d0101 0x158c46841978006) (w 0x23420edc2a1169a 0x2044648563028a 0xe640018307032e 0x165c0514197919a)))) (q (q (q (w 0xb540cb40a38aae 0x5c20cbc0030146 0x20ca0b8c0030146 0x1e6407b80a1004a) (w 0x25f43a98aff0332 0x1ba41a287311392 0x231c21884cf0cba 0xd2c33741ed91a2)) (q (w 0x1d443dc860b0a0a 0x1d0c4be8a4b061a 0xe74043867b0b6e 0x232c0f6846506ce) (w 0x158c03584cf0862 0x228c46888c7023e 0x125c46481450dd2 0x28c0ed865d0732))) (q (q (w 0x1fb2043c1710006 0x28c0ed80870922 0xc1a043c1970006 0x21e0018087119a) (w 0x47e4588ad9116d 0x21c2ae856f0596 0x1cdc3b280e50006 0x7b6001836b15c2)) (q (w 0xa843fd85631001 0x7be1cc84970482 0x5140f9c2cb115d 0xb2c45b41f78006) (w 0xc043839903ee 0x93c39041f783da 0x3dc050802483f3 0x1d6457f81991706)))))))) (q (q (q (q (q (q (q (w 0x20c43da87b9145a 0x23fc2e983a50cde 0x7cc16588b1004b 0xc7c32e8345099e) (w 0x22b2050c6870bfa 0x7dc2b180a10596 0xc043819703de 0x10404a816b03da)) (q (w 0x1a243d98b388143 0x22cc4958bbf099e 0x28418385ad0b56 0x2540b580870006) (w 0x2ec40dd40a18082 0x5ac0cb80870142 0xc02080950146 0x250c0e88002810f))) (q (q (w 0x209c56c81488143 0x15bc2ae813b0622 0x2b6449741498006 0x15742b781491252) (w 0x122c1cc80bd0142 0x1d9407280030146 0xc1b58ae10e6e 0x39c09581f88293)) (q (w 0x9040be816701de 0x39e43589370c6a 0x39c1c2831102f5 0xc1c46482d503de) (w 0x52449389390d12 0x122c1cc80bd0142 0xafa077c0030146 0x39400181710aba)))) (q (q (q (w 0xdac57087370eca 0x84c46440e58006 0x3bc5d882e901ca 0xe640518087017a) (w 0x1060018041012a 0x21e32984b90781 0x224445682cd118d 0x10423a8177012b)) (q (w 0x39616988c68147 0x11d4448839108ea 0x104051817701df 0x28c07980408147) (w 0x11cc4d289148257 0x10423a84770146 0x7641b780b08293 0xadc233864b08e2))) (q (q (w 0x3044e48bbf145a 0x1eec3d987b50d4e 0x1374083851f0546 0x7640eb80648163) (w 0x1db415b4065839e 0x193406980650f8e 0x2c1405886710c96 0x137419382530506)) (q (w 0xf9c41c8b1d020e 0xe41fc82cb11ba 0xf042ea84ab097a 0xfc151851f010e) (w 0x165c48d8863124a 0x4f411c86250aae 0x2ec409780a70156 0x285c15081490c86))))) (q (q (q (q (w 0x11dc239812b12f2 0x10423d834308ea 0x6201cc0a3040e 0x24a4497804d01e2) (w 0x4bc2d0807b1256 0xa8405f800f055e 0x28c01c800f8482 0x11cc23b847b08ea)) (q (w 0x5445a540198082 0x22e201cc87b0f9e 0x106001803f8502 0x59455840658032) (w 0xa0400140878fa2 0x176c2ea81028147 0x2ae027894a814f 0xa058c01911a5))) (q (q (w 0x30600c80b107b2 0xd14069c7191139 0x211a078c0190006 0x25a4043820309ba) (w 0x4ec05740878732 0x3c40438931015f 0x25a4032800312c2 0x53a043c0c10032)) (q (w 0x80c0ab811101ee 0x20a409d89311342 0x15644a5804f0622 0x1a1c078802f0aae) (w 0x255429280870bfa 0xc058831f00ca 0x3041cc801912d2 0x24fc04f80d2809f)))) (q (q (q (w 0xd1443d80c1009e 0x13e00c800300ca 0x24c400180af00c9 0xf5a043c01912d2) (w 0x78c204804d1486 0xfec42340af8a46 0x24fc04e80f7020e 0x23204ec87b07e2)) (q (w 0x134291840900de 0x158c49f894b03c6 0x155c04e89610ade 0xb540bb8803005e) (w 0x2c40278921010e 0x194001801912aa 0x41c07f8034809f 0x25c03d80e2806b))) (q (q (w 0x41c07f88471006 0x21ec44e835111a6 0x252c2ae893e80df 0x211c401817f07e2) (w 0x234c43d810701fe 0x131c1a4824c810f 0x64c259894b15f2 0xc4449f88290ab2)) (q (w 0x211c4018691013e 0x21ec08380ff006a 0xc01788d31242 0x64032804f12aa) (w 0x23624f824c806b 0x156425c84bd0815 0x21ec04f893f04ee 0x258204bc9310bfa)))))) (q (q (q (q (q (w 0xbc01a855700de 0xc4aa80f1040e 0x64490804f00ca 0x7ec1ff8ab0806b) (w 0x24c41d989a30163 0x200c18883f10126 0x25544b088d305aa 0x232060c92110f6)) (q (w 0xd04423808d898e 0x1a440c984b30736 0x252c18888290ca2 0x248404f893f0ab2) (w 0x30446982d51006 0x2554001802f006a 0x21ec032804f01e2 0xfcc1e240d38032))) (q (q (w 0x12ac22180e38cb6 0x13942708ae70f52 0x268c1018097098e 0x200c03d80d31262) (w 0xd406088d305aa 0x194403283451242 0x3c40178557009e 0xd600c89550006)) (q (w 0x158c49f80af1295 0x2be1cc85570ade 0x24fc498816d006d 0xb5440183f107fa) (w 0x2bc4b0808711a6 0x1944078802f006a 0x25540018065009e 0x1044042402f8032)))) (q (q (q (w 0xdc42728b2e806b 0x24c449083bd006a 0xbc23a8098806b 0x6e4054404f8032) (w 0xfe00c803e80cb 0xfc475834d01d1 0x11d4498847310f6 0x11dc490804f00f6)) (q (w 0x64017847b1006 0x11d449888b900ca 0x64017847b1006 0x2ac41ff808e807f) (w 0xc8c0a7811080cb 0x1a1c42388d3020e 0x27c101806512c2 0x23ac23984771242))) (q (q (w 0x11ec401803f060a 0x21ec01784751262 0x21600c8969009e 0x258404285590155) (w 0x24c4101847300ca 0x200c04f893f08ea 0x11dc490887b08f6 0xabc0168557005e)) (q (w 0xfc00c8955009e 0x23e04f80b0810b 0x142c28780e30f51 0x258404b84e509c2) (w 0xabc0448557011e 0xecc0dc88eb007e 0x1ec0428651006a 0x200c4988921009e))))) (q (q (q (q (w 0x11cc23d847508ee 0x644aa887b005e 0x11ec23a87f68033 0x2a5c1a0402f8336) (w 0x4dc07b8179035a 0x5043e580770266 0x232c46885650baa 0x1a01ac4cf110e)) (q (w 0x3240ac803505a6 0x3ec37488610926 0x39444840358006 0x640018035007f) (w 0x3bc04a402f805e 0x2452017c02f08ea 0x56401ac47508ee 0x23245ae8154809f))) (q (q (w 0x1de16988c51196 0x2b640a280070006 0x6ac4644085806a 0xd40018689068a) (w 0x1c0428035008e 0x15f413d8082808f 0x133c46288d100d6 0xc16980350006)) (q (w 0x2140238007006a 0xc02e803f009e 0xa017c02f006a 0x24c401ac47505da) (w 0x63a017c02f113a 0x11d400182d308ea 0x1d4c2538936808f 0x11d44e98501070a)))) (q (q (q (w 0xc56c8076809f 0x1ae50b849308ea 0xc44169818b11a1 0x124c23a800300d6) (w 0x18cc03e406b942e 0x46407c88ca80ef 0x11d40018b5d11a2 0xbf403b84c705a6)) (q (w 0x1ac29285550b06 0x32402386410396 0x17400183450032 0x1c017863308ea) (w 0x1c01a889c800f 0x2dbc001803f000f 0xbc00389310c66 0xbe0a687f8800f))) (q (q (w 0xd60fa856b15e5 0x1faa003c177000d 0x640e082cb05aa 0xfe00380f30006) (w 0x49a023c00702b6 0x17628181d50aae 0xc0e9848b1249 0xfc165805c80d7)) (q (w 0x34202ec003000e 0x514464407783a6 0xc1c062855d11a2 0x231c46684cf0346) (w 0x251203ec0030102 0x7c464895101c2 0x1f42ab85970b3a 0xd0c103801900ee))))))) (q (q (q (q (q (q (w 0xb2c00382e90006 0x1740238003007e 0x10c44f68b3880bb 0x16a44958951099e) (w 0x22ba00fc01f0b4e 0x17f40a2811f0aba 0x9445740779156 0x22dc2b1856f1162)) (q (w 0x1a24451831f00ee 0x155c24588bd099e 0x22b4459801b1156 0x1c01f804700ba) (w 0xf02012c003068a 0x189406f830713ba 0x2e041c685570b2e 0x6842488bb10c86))) (q (q (w 0x64001802509ea 0x8e2012c007007e 0x285c150897901be 0x94239847508ee) (w 0x81c00c803f0226 0x84400c4025800e 0x1c1c337403f804a 0x64c52b84990a7a)) (q (w 0x6140b080b5164e 0x1a2418f87fd067e 0xb541aa81eb099e 0x78c0ae81bd02be) (w 0xaec17e8311049a 0x1d1456c862b038a 0x122c00c80c90396 0x1c012800303a6)))) (q (q (q (w 0x57a023c03f0686 0x9424580190622 0x424053866e80bb 0x1d441a08a571312) (w 0x1de5c181930966 0x2e418887e101ba 0xc16a84cf063e 0x78c1dc87608103)) (q (w 0x1fec0b381e10102 0x6406481cb05aa 0x9400181d30916 0xc440de4081800e) (w 0x17413580190102 0x74c012848b0dd2 0xc01f8047000e 0xde4034836080bb))) (q (q (w 0x1a639e87c5009a 0x156415c82d50ff9 0x9ac02e80690426 0x72c15780470dd2) (w 0x74c24580190192 0xfc00380250006 0xfe001803f05e6 0x235c00f855703b5)) (q (w 0x285c00182a10dd2 0x1c01f8399092e 0x6f416a837c803f 0x84c13583110ade) (w 0x1ba400c80bd0142 0x125c50b80030542 0x1c012803f0732 0x2e841f5401f803e))))) (q (q (q (q (w 0x4cc02a81e101b6 0x124c430807b013e 0x14f4337403f8396 0x64c3a88a571312) (w 0xc4405b881b1706 0xc3448ad91232 0x33c03b4047899e 0x247c188881b01ba)) (q (w 0x133c462831f008e 0x246c0358689001a 0xabc0e9803f122a 0x9400c80c9000e) (w 0x28201fc01f0006 0xfc1cc80bd00fa 0x11e00380250916 0x13e0c984b3009d))) (q (q (w 0x207c02ac55d0019 0x133c02788231042 0x1574044404f8d12 0x13c49583d3124e) (w 0x2f41578ad90622 0xd140b4404f8732 0xe6405e80a1009e 0x208a02ec0030916)) (q (w 0x15bc05d82b90622 0x11c15780e700ba 0x2f4050804f0dd2 0xc00f803f0732) (w 0x17600380250916 0xc544a880551279 0x11c18f82af00ba 0x2f4050804f0dd2)))) (q (q (q (w 0xc00f803f0732 0x11e00380250916 0x24bc493856f0019 0x13c37480471256) (w 0xabc24580bd0142 0x7c0018007004a 0x8da006c03f0732 0x24e4218838506d6)) (q (w 0x16ac4958951128a 0x165c2ce83070b4e 0xfc00685570b1a 0x2fa006c003000e) (w 0x640e980d71762 0x9409784f50006 0x208200fc007001a 0x1ff201fc7fb01aa))) (q (q (w 0x15743cf830701fe 0x4540e7803f005e 0x190431583110576 0xc00c80c91762) (w 0x34174812f017a 0xbe00f8007004a 0x54c1b58b510ee1 0xc1c2d489451272)) (q (w 0xba400f802f0aae 0xc006812f017a 0x3a006c007004a 0x11cc23d847508ee) (w 0x360038025001a 0x34020400f8146 0x961888100803f 0x234c01283110125)))))) (q (q (q (q (q (w 0x24c4001820700de 0x8c2ab80690bfa 0x34490887b12aa 0x640648007003e) (w 0x200c16a88d2804b 0xdbc0a5402f801a 0x2624084845f0d42 0x1d4452b83411392)) (q (w 0x2e0c0c984b30ea6 0xc4441480dd019e 0x1a2426788d3063e 0x1a449f802512d2) (w 0x21ec48480190192 0x1c01185570006 0x34490893112aa 0xc7c3374025803e))) (q (q (w 0x10c4c480a711a6 0x2e0c52b83410ea2 0x64c3488969099e 0x184056403f8966) (w 0x1ab4213840704fe 0x1a5408186b50fba 0x3dc021875d1756 0x81c1a0850113a6)) (q (w 0x211c04686911212 0xfc32888d3172a 0x37406781930966 0xc44414810101aa) (w 0x1a449f85591296 0x7c01289610d22 0x21ec00c80c91242 0x1c01185570006)))) (q (q (q (w 0x96006893112aa 0x24fc188809b1051 0x1c001802f07e2 0x3c45c80251262) (w 0xe4080402f801a 0x5b401b893f07e2 0xbc4b48651010e 0x8c00c800f1172)) (q (w 0x344988955000e 0x2bc00f400f804a 0x8c012800f12c2 0x3e0068955000e) (w 0x192012c311003d 0x80c4d1802f811e 0xfc427a887b1242 0x3c04e88d2806f))) (q (q (w 0x640128101000e 0x70a01cc00d003e 0x8944b4824304ca 0x9341a780050d0e) (w 0x11bc3a3870905fa 0x252c469837f063a 0x1f742ac83eb04fe 0x3dc49f81e103ba)) (q (w 0x211c0888179036e 0x29d40ab807b013e 0x2bc49082031346 0x40406a803912c2) (w 0x13d400f80251052 0xc0118557001e 0x255400380190192 0x48a007c00d10f6))))) (q (q (q (q (w 0x25a200fc68709ba 0x90c132801f0386 0xbf41268005044a 0x14c1cb827f063a) (w 0x36c1f5896111a6 0x155c0f081dd006e 0x22e4016809f0222 0x1f74475884701be)) (q (w 0x6e40d380f71052 0x55c0bc81b1036e 0x24c4490807b14ea 0x11ec23a84771006) (w 0x255443d800f08e6 0x640648007001a 0x11e44b68002800f 0x69c087400d800e))) (q (q (w 0x11e43f98002801f 0x3b40664019800e 0xb5c46b401f90b2 0x11e43e180028047) (w 0x7342a74025800e 0x8c001402d8392 0x12a011c00708f2 0x21643bc807b082a)) (q (w 0x640068025049a 0xb431b86511736 0x155c01185e50c6e 0x8f2011c0070002) (w 0x4011802d85ae 0x8e00384790006 0x23dc409807b003d 0x409d87c305ae)))) (q (q (q (w 0x8c00c800d066e 0x7e00384790006 0x216403d82d711ed 0x43e181cb049a) (w 0x11e40018019001a 0xb400f80c9000e 0x1c23c80030002 0x7c1f887c2803f)) (q (w 0x3400384790006 0x156c48c401f8032 0x159c49b40238ae6 0x2882011c023122e) (w 0x8d42f388590096 0x21ac2b98134805b 0x13140fe40378aae 0x179c42c8a210c32))) (q (q (w 0xc3c1268235050e 0x6401b801f0aae 0x1c000800d004a 0x123c007802e8073) (w 0x3c01c8022801f 0x1c0008025006e 0x3e00f8019001a 0x4400a800b06c9)) (q (w 0x29425c84bd0286 0x3c0f1808b076e 0x342fe8019003e 0x3e48180288017) (w 0x11e400182d711b5 0x46003800b0002 0xac1bd807b0f85 0x148c2048a43009a))))))))) (q (q (q (q (q (q (q (w 0x42ab84790006 0x4400c81e3000e 0x1ec48f4015801a 0x1ec3fd401f9002) (w 0xbbc00f85611232 0x155c23c8003009a 0x2d2400c8011001a 0x54003800b0002)) (q (w 0x1e130823a8007 0x5d40b980c7028d 0x3614c82248017 0x178a008c1b9021d) (w 0x231200ac66904ba 0x22aa00cc8d10af2 0x85a00fc8b10ace 0x13ba012c385090a))) (q (q (w 0x99c3c4402989ba 0xde2b18ba4805f 0xe611882350539 0x92201dc47d0075) (w 0xc43f402b8056 0x1060018728807f 0x11dc22f8a3f006d 0xd5c125832c8087)) (q (w 0x87a023c1a9052a 0x110c124404b852e 0x1361bc810b078a 0x8ea027c0031175) (w 0x186c30c825104da 0xa54036405585e2 0x14d41f9802a80bb 0x22da015c1e50a66)))) (q (q (q (w 0x278a030c8ab0af2 0xda45444065832a 0x5600a866c80d3 0x1a035c5f90aa1) (w 0x32003c2f1048a 0x98c005400d80ea 0x32005c039053a 0x71c023400d8b3a)) (q (w 0x1e00380548073 0xb2023c48700d1 0x1cc026402d845e 0x1ec24783c2809b) (w 0x248c2b3894c80ab 0x1b6001880480d3 0x2502037c00311b1 0x23b2039c94d0ab6))) (q (q (w 0xc46a40778006 0x1da036c06d05ba 0x5c461406f80de 0x4c488836300e2) (w 0x123c53a800f0186 0xfc0dc801100f6 0x23da007c1770aae 0xb4574890705a2)) (q (w 0xa5c1ab80070882 0x6e4007802311e6 0x3e0bb8557007e 0x4e0ef8bdd0b85) (w 0xb4446285671195 0x4c11d802d003e 0x1c17884410892 0xfc0dc829706ae))))) (q (q (q (q (w 0x4e00781770aae 0x4c03082d10031 0x155c01f81b90efe 0x1aa009c00f02ee) (w 0x1544b982350876 0x12402982d1021a 0x3d402081b3009e 0x27a402682a70186)) (q (w 0x4403d848f14ea 0x6e401f800f0026 0xc0bb806d00de 0x258a007c0010aae) (w 0x12a008c89f0af6 0x79c0f182f5000a 0x15e44b140058a46 0x78c10d40139246))) (q (q (w 0x5200bc5230812 0x239c3c183c709aa 0x122406c8a26802b 0x7e23b8ae08033) (w 0x2352011c0db072d 0xb65d8880501fe 0x76439f87710049 0x3fc07e80190272)) (q (w 0x6c28f890d100a 0x7a00cc89f12b2 0x25ac064816f0d36 0x23b400c8b81174e) (w 0x248c44f8959060e 0x25344b188c11282 0x16842c685970b3a 0x6644f802d0aae)))) (q (q (q (w 0xab430481531281 0x248a00fc74d0e86 0x25342ea801f025e 0x2e04120896312d6) (w 0x6444f84910342 0x96097889e8033 0x25642b186970035 0x201444f833d1246)) (q (w 0x22ea016c019004a 0x15744a080bd059e 0x6a01fc923100a 0x253401fc03f059e) (w 0xb44b18ad911aa 0x256400c8805004a 0x4bc4604019913e 0x7a00cc89f0032))) (q (q (w 0x258c4b588c10baa 0x6407b81a11702 0xba44a6812f1246 0xfc46a4019913e) (w 0x2014174894d12b2 0x6644f812f0032 0x7e540805b0751 0x259a00cc01d0031)) (q (w 0x259a007c019001e 0xa9c5d940199782 0x4c03d88fb10fe 0x20144b380010022) (w 0x236447640118032 0x259a008c9670022 0xa9c355401391b2 0x1cc2b4889f00f6)))))) (q (q (q (q (q (w 0x443f894d00d2 0x764b38019100a 0x243c03d88591685 0xb6c45d889f000a) (w 0x155c46a801d05a2 0x259c00c88050002 0x6008801311da 0x2e5a002c2d311d9)) (q (w 0x227c2af894d0c6a 0x2445d40118002 0x4e16c88048013 0x25342b5892301f6) (w 0x258c00889411306 0x4646a889f0002 0x43b384930025 0x15944918941129a))) (q (q (w 0x2354008857d0ae2 0x2b640004011913e 0xb4c44f4013929a 0x762598b348033) (w 0x25ac56483331685 0x1d4c3ef80b3036a 0x297c4e289c900be 0x25044918431003a)) (q (w 0x190c4c1858b092e 0x21fc00c88ed0c82 0x227c007893308ea 0x253431a80090022) (w 0x9600989630002 0x248a016c2d9113d 0x3b4545403f8926 0xb0c23640418192)))) (q (q (q (w 0x25ac3428275064a 0x124c07d8a1712c6 0x23b400e81551246 0x24cc23a894105a6) (w 0x940fa8011001e 0x40168805113e 0x19c098401d8012 0x20aa024c1a50662)) (q (w 0x24cc06480ed0276 0x124002404b801e 0x16543228627004e 0xb4402889f0926) (w 0x3dc00e80090002 0x9c411640058412 0x69409680590756 0x10416988ed004f))) (q (q (w 0xe1422b87150e62 0x3dc10480051246 0x3c499847510fe 0x201444f80250022) (w 0x9a002c009005a 0x4b2013c92310fe 0x58c02c87df036a 0x25ac2aa896314de)) (q (w 0x248c0138849064e 0x58c56487de804f 0x155450b8963024a 0x126476887f12d6) (w 0x18c06581e90065 0x2b0c4b188490b22 0xaf401380490076 0x248c1c28035062e))))) (q (q (q (q (w 0x201444f81f50022 0x740048001005a 0x1423687431502 0x3c4998475004a) (w 0x201408b804111da 0x740048001005a 0x14236873f1392 0xb4c007893308ea)) (q (w 0x9140054005913e 0x27ec50c88750caa 0x69419a867704e2 0x21244b5801911da) (w 0x1426384d1099e 0x21fc004802d100a 0x16000800f1266 0x2352004cad91299))) (q (q (w 0xba40004005800a 0x12cc021400b800a 0xf4149882b0796 0x21fc01d896b0c66) (w 0x248c218830711da 0x20144ac847502b6 0x3c49980050002 0x44005894c8023)) (q (w 0x25344c189408017 0x56c49185630ade 0x30c0754019900a 0x1400c800a803b) (w 0x1fc00a400b8002 0x19ec4b78381073a 0x27244be8989008e 0x10cc28287530ea2)))) (q (q (q (w 0x7a00ac4cf08ea 0x2e41c28183027e 0x1641af894d0e86 0x21240868ad90052) (w 0x20ac575819f005e 0x167443f84ad0966 0xbc418b80fb1246 0x23b450f8001052e)) (q (w 0x24cc23a8959060e 0x7e4028005001e 0x25bc52283810041 0x25f422f867b0cfa) (w 0x13fc3a987511392 0x287c0038421003e 0x21fc4ac830711da 0x3ec491859d08ea))) (q (q (w 0x133c4028001000a 0x13fa003c00f1266 0x25f43a9867b073e 0x133c23a87311392) (w 0xe844e8867a803f 0x11d400f845f073a 0x11741d3401f899e 0x73c08682b700b2)) (q (w 0x2bac1788881005e 0x141434488ed143e 0x1a9c259882b10fe 0x1d443a18a810e8e) (w 0x424022402192fa 0x3404881bf03e2 0x8b455483c708ca 0x108421183a30742))))))) (q (q (q (q (q (w 0x11d448689590042 0x7c25884ad0b3a 0x133c46a82a3000e 0x400280fb1246) (w 0x24cc402800b12c6 0x1cfc4e48743001e 0xe041ce82568043 0x1cfc4e48021070e)) (q (w 0x12b423a890d12b2 0xa8c003801f0962 0x407d892311aa 0x24cc402800b12c6) (w 0x25bc0044007801e 0x3c49984cf000e 0x258c00080fb1246 0x1b5a003c8050016))) (q (q (w 0x20ac424820909a2 0x287c01e89fb062e 0x157418388ed052e 0x15544288941129a) (w 0x3ec491800712d6 0x24cc23a887f12b2 0x40028805001e 0x12003c00b12c6)) (q (w 0x2c4b180010242 0x20ac10482888013 0xc1c47681af034a 0x14402847512b2) (w 0x244b584cf000e 0x52010c00f1266 0x2124344811d020a 0x67447687df045a)))) (q (q (q (w 0x12cc41581af035a 0x24344ac8923003e 0x3ec007893308ea 0x1c004896b0042) (w 0x2014000800b12c6 0x23b414a87de800f 0x21241128189030e 0x83c00e80cb00a2)) (q (w 0x1f7a004c07b02f2 0x64401888ed00ba 0x2441580f50326 0x124c551828f0186) (w 0x260bc807b0b42 0x25341e58431006d 0x16742c6859712c6 0x4007893308ea))) (q (q (w 0x89a005c923000a 0x1d414a800b0072 0x1cdc42487df1502 0x29340c0819111da) (w 0x1c00484750326 0x400282af100a 0x2baa004c00f1266 0x21fc14a8225005e)) (q (w 0x21fc02b400b800a 0x1d40054015800a 0x5442481870fbe 0x3c499800502f2) (w 0x23b400c83068017 0x11d44ac89630016 0x24cc0008005100a 0x343ef400b801e))))) (q (q (q (q (w 0x2bac424802f030e 0x2c55988ed00ae 0x2014007893310fe 0x1c0bc8001000a) (w 0x2532003c0091056 0x16742c689630022 0x1400080070aae 0x63459b40078d2e)) (q (w 0xd9c21e83be8013 0x9a423285fb0cae 0x16451282a70ba2 0xd4c14b887f0236) (w 0x1cfc36289c90012 0x3fc24b8a290e8e 0x133c46a84750226 0x3c499848b12d6))) (q (q (w 0x6c2ab86470c6a 0x1437b830112b2 0x260008007009e 0x248c05e855d1281) (w 0x25340048805156a 0x402786f70c6a 0x14003801b0aae 0xac00b400992b2)) (q (w 0x15bc4a689410a46 0x258c2ab89230ac6 0x25342ac89408017 0x21fc03d8861054e) (w 0x25340ff8ae8801b 0xa9c11289410ab2 0x1943ef8079052a 0x3fc514897d0ea2)))) (q (q (q (w 0x258c005800d100a 0x25ac46a84cf0012 0x24cc23a887f0916 0x155c000804f001e) (w 0x256400280070036 0x454680188013 0x256400280070036 0x2e4b1800911da)) (q (w 0x1ac44a0855d0025 0x201403d835f1246 0x23b44ac801b05aa 0x14027800b0012) (w 0x2012006c8d5000e 0x25ac46a82d50096 0x14027800b0242 0x244768001000e))) (q (q (w 0x124c01183ea8023 0x25344a0855d1246 0x83442c81e303c2 0x4ca009c557075a) (w 0xd0407b801f007e 0x33441584b30326 0xb5440280110026 0x25ac267800d11aa)) (q (w 0x23b4094800b0242 0x1c027801b0012 0x24cc23a8001000a 0x18959001e) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h58 h59 h62 h91 h94 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3936,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,(R u37 Z1962 37),Z2862⟩,⟨⟨Z258,Z4015,Z258,Z258⟩,Z1205,(R u43 Z2230 43),Z3270⟩,⟨⟨(R u43 Z525 43),Z4092,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u94 Z1537 94),Z2458,Z3613⟩,⟨Z781,(R u43 Z1770 43),Z2674,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,Z2011,(R u57 Z2927 57)⟩,⟨⟨Z344,Z4033,Z344,Z344⟩,Z1235,(R Z2299 u41 41),Z3327⟩,⟨⟨Z595,Z4111,Z595,Z595⟩,Z1562,Z2511,Z3663⟩,⟨Z807,Z1830,Z2693,Z3862⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3975,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),Z2045,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z429 u41 41),(R Z4051 u91 91),(R Z429 u41 41),(R Z429 u41 41)⟩,(R u28 Z1346 28),Z2375,Z3425⟩,⟨⟨Z645,(R Z4146 u62 62),Z645,Z645⟩,(R Z1604 u91 91),(R Z2615 u59 59),Z3719⟩,⟨(R u21 (R u1 Z842 1) 21),Z1868,Z2790,Z3896⟩⟩,⟨⟨⟨Z165,Z3993,Z165,Z165⟩,(R u85 Z1157 85),(R u42 (R Z2139 u41 41) 42),Z3220⟩,⟨⟨(R u42 Z479 42),Z4071,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u28 Z1406 28),Z2411,Z3501⟩,⟨⟨Z747,Z4162,Z747,Z747⟩,(R u101 (R u65 Z1692 65) 101),Z2652,Z3774⟩,⟨Z923,(R u37 Z1908 37),Z2824,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3940,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u28 Z991 28),(R u37 Z1972 37),Z2882⟩,⟨⟨(R Z270 u5 5),Z4019,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1216,(R u42 Z2238 42),Z3274⟩,⟨⟨(R u43 Z532 43),Z4097,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u94 Z1541 94),Z2462,Z3619⟩,⟨Z787,(R u43 Z1782 43),Z2680,Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3958,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),Z2020,(R u121 Z2937 121)⟩,⟨⟨Z353,Z4037,Z353,Z353⟩,(R u57 Z1251 57),Z2325,Z3341⟩,⟨⟨Z604,Z4134,Z604,Z604⟩,Z1573,(R Z2563 u58 58),Z3674⟩,⟨Z811,Z1842,(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3979 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),Z2051,Z3105⟩,⟨⟨Z459,(R Z4057 u91 91),Z459,Z459⟩,(R Z1367 u59 59),(R u43 Z2383 43),Z3447⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,(R u28 Z1613 28),Z2630,Z3733⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),Z2796,Z3901⟩⟩,⟨⟨⟨Z177,Z4001,Z177,Z177⟩,(R u85 Z1168 85),(R (R u43 (R Z2191 u41 41) 43) u59 59),(R Z3232 u59 59)⟩,⟨⟨Z491,Z4075,Z491,Z491⟩,(R u28 Z1410 28),Z2418,Z3521⟩,⟨⟨Z769,Z4166,Z769,Z769⟩,(R u42 Z1723 42),Z2656,Z3780⟩,⟨Z929,Z1931,Z2840,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z1006 28),(R u101 Z1986 101),Z2897⟩,⟨⟨Z300,Z4025,Z300,Z300⟩,Z1222,Z2268,Z3284⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z4101,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R u94 Z1545 94),Z2476,Z3645⟩,⟨Z792,Z1801,Z2684,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3964,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),Z2028,(R u121 Z2943 121)⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,(R u28 Z1291 28),(R u42 Z2340 42),Z3372⟩,⟨⟨(R Z614 u92 92),Z4138,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1587,(R Z2588 u122 122),Z3707⟩,⟨Z816,Z1851,(R u101 (R u85 Z2742 85) 101),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 (R u85 Z1111 85) 94),Z2057,(R u121 Z3132 121)⟩,⟨⟨(R u42 Z469 42),(R Z4061 u91 91),(R u42 Z469 42),(R u42 Z469 42)⟩,(R u28 Z1398 28),(R u43 Z2389 43),Z3454⟩,⟨⟨(R Z696 u30 30),Z4154,(R Z696 u30 30),(R Z696 u30 30)⟩,(R u94 Z1634 94),Z2643,Z3758⟩,⟨Z896,(R u101 Z1894 101),Z2804,Z3905⟩⟩,⟨⟨⟨Z182,Z4007,Z182,Z182⟩,Z1180,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z502,Z4079,Z502,Z502⟩,(R u94 (R u85 Z1475 85) 94),(R Z2430 u107 107),Z3563⟩,⟨Z773,(R u42 Z1732 42),Z2660,Z3786⟩,⟨Z936,(R u101 Z1936 101),Z2850,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1031,(R u101 Z1998 101),(R Z2910 u128 128)⟩,⟨⟨(R Z323 u5 5),Z4029,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1227,Z2276,Z3319⟩,⟨⟨(R u28 Z579 28),Z4107,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1554,(R Z2486 u128 128),Z3654⟩,⟨Z797,Z1818,Z2689,Z3854⟩⟩,⟨⟨⟨Z88,Z3969,Z88,Z88⟩,(R u85 Z1073 85),Z2034,Z3052⟩,⟨⟨Z406,Z4047,Z406,Z406⟩,(R u94 Z1331 94),Z2358,Z3410⟩,⟨⟨Z619,Z4142,Z619,Z619⟩,Z1599,(R Z2593 u122 122),Z3713⟩,⟨Z822,Z1861,Z2765,Z3885⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,(R u21 Z1140 21),(R u42 Z2128 42),(R u94 Z3204 94)⟩,⟨⟨(R u42 Z475 42),Z4065,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u28 Z1402 28),(R u43 Z2399 43),Z3467⟩,⟨⟨(R u94 Z716 94),(R Z4158 u62 62),(R u94 Z716 94),(R u94 Z716 94)⟩,Z1659,Z2648,Z3762⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2813,Z3911⟩⟩,⟨⟨⟨Z186,Z4011,Z186,Z186⟩,Z1199,(R u43 (R u42 Z2226 42) 43),(R Z3261 u128 128)⟩,⟨⟨(R u43 Z516 43),Z4087,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u94 Z1530 94),Z2443,Z3577⟩,⟨Z777,Z1754,Z2664,Z3792⟩,⟨Z956,Z1958,Z2856,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3937,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z984 u91 91),(R u37 Z1969 37),Z2867⟩,⟨⟨Z261,Z4016,Z261,Z261⟩,Z1213,(R u43 Z2231 43),Z3271⟩,⟨⟨(R u43 Z528 43),Z4094,(R u43 Z528 43),(R u43 Z528 43)⟩,(R u94 Z1538 94),Z2459,Z3614⟩,⟨Z784,Z1771,Z2675,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),Z2016,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z345,(R Z4034 u91 91),Z345,Z345⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3328⟩,⟨⟨Z596,(R Z4112 u62 62),Z596,Z596⟩,Z1563,(R u121 Z2516 121),Z3665⟩,⟨Z808,Z1837,Z2694,Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3976,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),Z2048,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4052 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u28 Z1347 28),(R Z2377 u106 106),Z3430⟩,⟨⟨Z657,Z4147,Z657,Z657⟩,(R Z1605 u91 91),(R Z2616 u59 59),Z3721⟩,⟨(R u21 (R u1 Z847 1) 21),Z1869,Z2792,Z3897⟩⟩,⟨⟨⟨Z172,Z3994,Z172,Z172⟩,(R u85 Z1158 85),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3221⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,(R u28 Z1407 28),Z2412,Z3505⟩,⟨⟨Z748,(R Z4163 u62 62),Z748,Z748⟩,(R u101 (R u65 Z1698 65) 101),Z2653,Z3775⟩,⟨Z924,(R u37 Z1910 37),Z2829,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3941,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,(R u37 Z1974 37),Z2883⟩,⟨⟨Z284,Z4020,Z284,Z284⟩,Z1217,Z2241,Z3281⟩,⟨⟨Z533,Z4098,Z533,Z533⟩,(R u94 Z1542 94),Z2465,Z3620⟩,⟨Z789,(R u43 Z1785 43),Z2681,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3959 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),Z2022,(R u121 Z2938 121)⟩,⟨⟨Z363,Z4038,Z363,Z363⟩,(R u121 Z1268 121),Z2329,Z3345⟩,⟨⟨Z606,Z4135,Z606,Z606⟩,Z1574,(R Z2565 u58 58),Z3680⟩,⟨Z813,Z1843,(R u37 (R u21 Z2719 21) 37),Z3871⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u94 (R u85 Z1107 85) 94),Z2052,(R u57 Z3117 57)⟩,⟨⟨(R u42 Z463 42),(R Z4058 u91 91),(R u42 Z463 42),(R u42 Z463 42)⟩,(R u28 Z1395 28),Z2385,Z3449⟩,⟨⟨Z678,Z4151,Z678,Z678⟩,Z1614,Z2639,Z3742⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),Z2797,(R Z3902 u91 91)⟩⟩,⟨⟨⟨Z178,Z4002,Z178,Z178⟩,(R u85 Z1169 85),(R u43 (R Z2192 u41 41) 43),(R Z3233 u59 59)⟩,⟨⟨Z496,Z4076,Z496,Z496⟩,(R u28 Z1411 28),Z2424,Z3524⟩,⟨⟨Z770,(R Z4167 u62 62),Z770,Z770⟩,(R u42 Z1726 42),Z2657,Z3782⟩,⟨Z930,(R u101 Z1932 101),Z2841,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3945 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z1007 28),(R u101 Z1987 101),(R Z2906 u128 128)⟩,⟨⟨Z305,Z4026,Z305,Z305⟩,Z1223,Z2269,(R Z3290 u62 62)⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,(R u94 Z1546 94),(R Z2482 u128 128),Z3651⟩,⟨Z793,(R Z1812 u107 107),Z2686,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3965 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1064 85),Z2029,(R u121 Z3026 121)⟩,⟨⟨Z403,Z4044,Z403,Z403⟩,Z1296,(R u42 Z2342 42),Z3385⟩,⟨⟨(R Z615 u92 92),(R Z4139 u62 62),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1588,(R Z2589 u122 122),Z3708⟩,⟨Z819,Z1855,(R u101 (R u85 Z2745 85) 101),Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,Z2058,(R u121 Z3137 121)⟩,⟨⟨Z471,(R Z4062 u91 91),Z471,Z471⟩,(R u28 Z1399 28),Z2392,Z3458⟩,⟨⟨(R Z697 u30 30),Z4155,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u94 Z1635 94),Z2644,Z3759⟩,⟨Z898,(R u101 Z1895 101),Z2806,Z3906⟩⟩,⟨⟨⟨Z183,Z4008,Z183,Z183⟩,Z1182,Z2223,(R Z3258 u128 128)⟩,⟨⟨(R Z507 u106 106),Z4080,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u85 Z1487 85),(R Z2434 u107 107),Z3564⟩,⟨Z774,Z1735,Z2661,Z3787⟩,⟨Z943,(R u101 Z1937 101),Z2851,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3949,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1034,(R u101 Z1999 101),(R Z2911 u128 128)⟩,⟨⟨(R Z326 u5 5),Z4030,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1230,(R u37 Z2278 37),Z3321⟩,⟨⟨Z587,Z4108,Z587,Z587⟩,Z1557,(R Z2487 u128 128),Z3656⟩,⟨Z798,Z1819,Z2690,Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3972,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2042,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨(R u1 Z408 1),(R Z4048 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1338 u92 92) u122 122),Z2365,Z3412⟩,⟨⟨Z621,Z4143,Z621,Z621⟩,(R Z1600 u91 91),Z2594,Z3715⟩,⟨Z823,Z1863,Z2766,Z3886⟩⟩,⟨⟨⟨Z154,Z3988,Z154,Z154⟩,(R u21 Z1142 21),(R u42 Z2132 42),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z476,Z4066,Z476,Z476⟩,(R u28 Z1403 28),(R u43 Z2400 43),Z3475⟩,⟨⟨Z719,(R Z4159 u62 62),Z719,Z719⟩,(R u37 (R u1 Z1666 1) 37),Z2649,Z3763⟩,⟨Z906,Z1905,Z2814,Z3914⟩⟩,⟨⟨⟨Z187,Z4012,Z187,Z187⟩,Z1200,(R u43 (R u42 Z2227 42) 43),(R Z3262 u128 128)⟩,⟨⟨(R u43 Z519 43),Z4088,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u94 Z1532 94),Z2451,Z3578⟩,⟨Z778,(R Z1760 u106 106),Z2665,Z3810⟩,⟨Z957,(R u37 Z1959 37),Z2858,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3938 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z988 u91 91),(R u37 Z1970 37),Z2869⟩,⟨⟨Z262,Z4017,Z262,Z262⟩,Z1214,(R u43 Z2232 43),Z3272⟩,⟨⟨(R u43 Z530 43),Z4095,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u94 Z1539 94),Z2460,Z3615⟩,⟨Z785,(R u43 Z1773 43),Z2677,Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3956,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u92 92),Z2017,(R u121 Z2935 121)⟩,⟨⟨(R Z349 u69 69),Z4035,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3331⟩,⟨⟨Z598,Z4113,Z598,Z598⟩,Z1569,Z2541,Z3668⟩,⟨Z809,Z1839,Z2696,Z3864⟩⟩,⟨⟨⟨Z113,Z3977,Z113,Z113⟩,(R u94 (R u85 Z1104 85) 94),Z2049,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u65 Z437 65),(R Z4053 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 Z1349 28),(R Z2380 u106 106),Z3439⟩,⟨⟨(R Z665 u69 69),Z4148,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1606,(R Z2618 u59 59),Z3722⟩,⟨(R u21 (R u1 Z849 1) 21),Z1870,Z2793,Z3899⟩⟩,⟨⟨⟨Z175,Z3999,Z175,Z175⟩,(R u85 Z1159 85),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3225⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,(R u28 Z1408 28),Z2416,Z3517⟩,⟨⟨Z749,Z4164,Z749,Z749⟩,(R u101 (R u65 Z1704 65) 101),Z2654,Z3776⟩,⟨Z925,(R u37 Z1911 37),Z2837,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z994 28),Z1983,Z2884⟩,⟨⟨(R Z297 u69 69),Z4021,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1219,Z2266,Z3282⟩,⟨⟨Z539,(R Z4099 u62 62),Z539,Z539⟩,(R u94 Z1543 94),Z2468,Z3632⟩,⟨Z790,Z1788,Z2682,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3960,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2023,(R u121 Z2939 121)⟩,⟨⟨Z378,Z4041,Z378,Z378⟩,(R u121 Z1271 121),(R u42 Z2330 42),Z3351⟩,⟨⟨(R Z612 u92 92),Z4136,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1582,(R Z2567 u58 58),Z3689⟩,⟨Z814,Z1844,(R u37 (R u21 Z2720 21) 37),Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3981,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),Z2054,(R u57 Z3118 57)⟩,⟨⟨Z465,(R Z4059 u91 91),Z465,Z465⟩,(R u28 Z1396 28),(R u43 Z2387 43),Z3451⟩,⟨⟨Z684,(R Z4152 u62 62),Z684,Z684⟩,(R u28 Z1625 28),Z2641,Z3752⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),Z2802,Z3903⟩⟩,⟨⟨⟨Z179,Z4003,Z179,Z179⟩,(R u85 Z1170 85),(R (R u43 (R Z2193 u41 41) 43) u59 59),(R Z3234 u59 59)⟩,⟨⟨Z497,(R Z4077 u62 62),Z497,Z497⟩,(R u28 Z1412 28),Z2428,Z3525⟩,⟨Z771,(R u42 Z1727 42),Z2658,Z3783⟩,⟨Z932,(R u101 Z1933 101),Z2842,(R Z3924 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1016,(R u101 Z1995 101),(R Z2907 u128 128)⟩,⟨⟨Z308,Z4027,Z308,Z308⟩,Z1225,(R (R Z2270 u106 106) u107 107),Z3317⟩,⟨⟨Z566,Z4105,Z566,Z566⟩,(R u94 Z1551 94),(R Z2484 u128 128),Z3652⟩,⟨Z795,(R Z1813 u107 107),Z2687,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3966,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),Z2030,(R u121 Z3027 121)⟩,⟨⟨Z404,Z4045,Z404,Z404⟩,(R u28 Z1302 28),(R u42 Z2347 42),Z3399⟩,⟨⟨(R Z616 u92 92),Z4140,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1589,(R Z2591 u122 122),Z3710⟩,⟨Z820,Z1857,(R u101 (R u85 Z2746 85) 101),Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3985 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),Z2059,(R u121 Z3143 121)⟩,⟨⟨(R u42 Z472 42),(R (R Z4063 u62 62) u91 91),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u28 Z1400 28),(R u43 Z2394 43),Z3460⟩,⟨⟨Z698,Z4156,Z698,Z698⟩,(R u94 Z1646 94),Z2645,Z3760⟩,⟨Z899,(R u101 Z1896 101),Z2811,Z3909⟩⟩,⟨⟨⟨Z184,Z4009,Z184,Z184⟩,Z1196,(R u43 (R u42 Z2224 42) 43),(R Z3259 u128 128)⟩,⟨⟨(R Z510 u106 106),Z4085,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u94 Z1527 94),Z2435,Z3569⟩,⟨Z775,Z1750,Z2662,Z3789⟩,⟨Z945,(R u101 Z1939 101),Z2852,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3952,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1036 u92 92),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨Z334,Z4031,Z334,Z334⟩,Z1231,(R u37 Z2284 37),Z3322⟩,⟨⟨Z592,Z4109,Z592,Z592⟩,Z1559,Z2488,Z3658⟩,⟨Z804,Z1821,Z2691,Z3859⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3973,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),Z2043,Z3086⟩,⟨⟨(R u1 Z414 1),Z4049,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u28 Z1342 28),Z2369,Z3420⟩,⟨⟨Z622,Z4144,Z622,Z622⟩,(R Z1601 u91 91),Z2600,Z3716⟩,⟨Z827,Z1866,(R Z2777 u62 62),Z3892⟩⟩,⟨⟨⟨Z159,Z3991,Z159,Z159⟩,(R u21 Z1144 21),(R u42 Z2135 42),Z3211⟩,⟨⟨(R u42 Z477 42),Z4067,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u28 Z1404 28),(R u43 Z2401 43),Z3488⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,(R u37 (R u1 Z1672 1) 37),Z2650,Z3764⟩,⟨Z920,(R u37 Z1906 37),Z2815,Z3915⟩⟩,⟨⟨⟨Z190,(R Z4013 u62 62),Z190,Z190⟩,Z1201,(R u43 Z2228 43),Z3263⟩,⟨⟨(R u43 Z521 43),Z4089,(R u43 Z521 43),(R u43 Z521 43)⟩,(R u94 Z1533 94),Z2456,Z3579⟩,⟨Z779,(R Z1763 u106 106),Z2666,Z3816⟩,⟨Z968,(R u37 Z1960 37),Z2859,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3939,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R u37 Z1971 37),Z2880⟩,⟨⟨Z267,(R Z4018 u91 91),Z267,Z267⟩,Z1215,(R u42 Z2234 42),Z3273⟩,⟨⟨(R u43 Z531 43),Z4096,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u94 Z1540 94),Z2461,Z3618⟩,⟨Z786,(R u43 Z1774 43),Z2678,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3957,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u92 92),Z2019,(R u121 Z2936 121)⟩,⟨⟨(R Z352 u69 69),Z4036,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3339⟩,⟨⟨Z602,Z4133,Z602,Z602⟩,Z1572,(R Z2562 u58 58),Z3670⟩,⟨Z810,Z1840,(R u37 (R u21 Z2710 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3978,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),Z2050,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4056 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1358,Z2382,Z3445⟩,⟨⟨(R Z669 u69 69),Z4149,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u28 Z1612 28),(R Z2619 u59 59),Z3724⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),Z2794,Z3900⟩⟩,⟨⟨⟨Z176,Z4000,Z176,Z176⟩,(R u85 Z1166 85),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3226⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,(R u28 Z1409 28),Z2417,Z3519⟩,⟨⟨Z760,(R Z4165 u62 62),Z760,Z760⟩,Z1712,Z2655,Z3778⟩,⟨Z927,(R u37 Z1913 37),Z2839,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z997 28),(R u101 Z1985 101),Z2885⟩,⟨⟨(R Z298 u69 69),Z4022,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1221,Z2267,Z3283⟩,⟨⟨Z543,(R Z4100 u62 62),Z543,Z543⟩,(R u94 Z1544 94),Z2470,Z3635⟩,⟨Z791,Z1798,Z2683,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3963,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),Z2025,(R u121 Z2941 121)⟩,⟨⟨Z400,Z4042,Z400,Z400⟩,Z1288,(R u42 Z2336 42),Z3352⟩,⟨⟨Z613,Z4137,Z613,Z613⟩,Z1583,Z2586,Z3690⟩,⟨Z815,Z1845,(R u101 (R u85 Z2736 85) 101),Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u85 Z1110 85) 94),Z2055,(R Z3129 u62 62)⟩,⟨⟨(R u42 Z466 42),(R Z4060 u91 91),(R u42 Z466 42),(R u42 Z466 42)⟩,(R u28 Z1397 28),(R u43 Z2388 43),Z3452⟩,⟨⟨(R Z694 u30 30),Z4153,(R Z694 u30 30),(R Z694 u30 30)⟩,(R Z1630 u30 30),Z2642,Z3756⟩,⟨Z883,(R u101 Z1892 101),Z2803,Z3904⟩⟩,⟨⟨⟨Z181,Z4004,Z181,Z181⟩,(R u85 Z1171 85),(R (R u43 (R Z2194 u41 41) 43) u59 59),(R Z3236 u59 59)⟩,⟨⟨Z499,Z4078,Z499,Z499⟩,(R u28 Z1413 28),(R Z2429 u107 107),Z3546⟩,⟨Z772,(R u42 Z1729 42),Z2659,Z3784⟩,⟨Z934,(R u101 Z1934 101),Z2849,Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1022,(R u101 Z1996 101),(R Z2909 u128 128)⟩,⟨⟨Z309,Z4028,Z309,Z309⟩,Z1226,(R (R Z2271 u106 106) u107 107),Z3318⟩,⟨⟨(R u28 Z573 28),Z4106,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1553,(R Z2485 u128 128),Z3653⟩,⟨Z796,(R Z1817 u107 107),Z2688,Z3841⟩⟩,⟨⟨⟨Z87,Z3967,Z87,Z87⟩,(R u85 Z1068 85),Z2031,(R u121 Z3036 121)⟩,⟨⟨Z405,Z4046,Z405,Z405⟩,(R (R Z1313 u30 30) u58 58),(R Z2353 u62 62),Z3405⟩,⟨⟨(R Z617 u92 92),Z4141,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1595,(R Z2592 u122 122),Z3712⟩,⟨Z821,Z1859,Z2753,Z3884⟩⟩,⟨⟨⟨Z139,(R Z3986 u91 91),Z139,Z139⟩,(R u21 Z1133 21),Z2060,(R u121 Z3144 121)⟩,⟨⟨(R u42 Z474 42),(R Z4064 u91 91),(R u42 Z474 42),(R u42 Z474 42)⟩,(R u28 Z1401 28),(R u43 Z2395 43),Z3463⟩,⟨⟨Z715,Z4157,Z715,Z715⟩,(R (R Z1657 u92 92) u128 128),Z2647,Z3761⟩,⟨Z901,(R u101 Z1901 101),Z2812,Z3910⟩⟩,⟨⟨⟨Z185,Z4010,Z185,Z185⟩,Z1197,(R u43 (R u42 Z2225 42) 43),(R Z3260 u128 128)⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,(R u94 Z1529 94),Z2437,Z3570⟩,⟨Z776,Z1751,Z2663,Z3791⟩,⟨Z954,(R u101 Z1940 101),Z2855,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3953,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1037 u92 92),Z2009,(R u57 Z2925 57)⟩,⟨⟨Z343,(R Z4032 u62 62),Z343,Z343⟩,Z1232,(R u37 Z2291 37),Z3325⟩,⟨⟨Z593,Z4110,Z593,Z593⟩,Z1560,(R u57 Z2490 57),Z3661⟩,⟨Z806,Z1824,Z2692,Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3974,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1080 21),Z2044,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4050 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u28 Z1343 28),Z2371,Z3424⟩,⟨⟨(R Z643 u5 5),Z4145,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1602 u91 91),Z2607,Z3718⟩,⟨(R u21 (R u1 Z836 1) 21),Z1867,(R Z2778 u62 62),Z3895⟩⟩,⟨⟨⟨Z160,Z3992,Z160,Z160⟩,(R u85 Z1156 85),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3213⟩,⟨⟨(R u42 Z478 42),Z4070,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u28 Z1405 28),Z2406,Z3500⟩,⟨⟨Z736,Z4161,Z736,Z736⟩,(R u37 (R u1 Z1678 1) 37),Z2651,Z3773⟩,⟨Z922,(R u37 Z1907 37),Z2823,(R Z3916 u62 62)⟩⟩,⟨⟨⟨Z247,(R Z4014 u62 62),Z247,Z247⟩,Z1202,(R u43 Z2229 43),Z3269⟩,⟨⟨(R u43 Z522 43),Z4090,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u94 Z1536 94),Z2457,Z3609⟩,⟨Z780,Z1765,Z2667,Z3820⟩,⟨Z969,(R u37 Z1961 37),Z2861,Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
