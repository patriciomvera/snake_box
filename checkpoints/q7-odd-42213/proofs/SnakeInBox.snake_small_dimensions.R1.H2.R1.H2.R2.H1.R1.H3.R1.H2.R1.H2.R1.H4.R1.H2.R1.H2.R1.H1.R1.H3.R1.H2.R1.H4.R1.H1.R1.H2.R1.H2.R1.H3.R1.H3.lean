import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107962480) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430754) (lf 132506252353737) (lf 3359031)) (node (lf 147335631970308) (lf 1387141674136125476) (lf 15101313232) (lf 3375473)) (node (lf 7895918115861830975622) (lf 140200686117039) (lf 1957999) (lf 139648178307096)) (node (lf 123708011454621) (lf 57729259986953) (lf 14093884494345342271550) (lf 131952670539816))) (node (node (lf 4630814725) (lf 4228243495) (lf 1761367) (lf 3227975)) (node (lf 7674638247921714299016) (lf 1581239) (lf 1603340847951921188) (lf 3375485)) (node (lf 720660063086346376) (lf 1441187619047702560) (lf 140203773452495) (lf 10603487262)) (node (lf 29140078338053) (lf 1794253) (lf 3449251) (lf 13087719478))) (node (node (lf 11208351879) (lf 62126769446959) (lf 14430027926) (lf 3293521)) (node (lf 1237015) (lf 35738222026805) (lf 15973802182) (lf 86871082516496)) (node (lf 846763051944411276) (lf 1613893) (lf 132507124760752) (lf 11275624488)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 3293467) (lf 15772155968))) (node (node (lf 79791760605864921497911300) (lf 106114751766673) (lf 123710025195735) (lf 3375461)) (node (lf 87421443301523) (lf 35738356146207) (lf 13282160193960348811304) (lf 86871619387416)) (node (lf 1318945) (lf 47834057990151) (lf 7986798679) (lf 1335403)) (node (lf 97318121824393) (lf 44535523123217) (lf 3195179) (lf 17047249022)))) (node (node (node (node (lf 1597573) (lf 131956831289446) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 8855378520966094717072) (lf 3506487)) (node (lf 112710479093893) (lf 1499191) (lf 123709957996704) (lf 3482023)) (node (lf 1253401) (lf 140200551866527) (lf 69826572574799) (lf 1278004)) (node (lf 303139) (lf 99135754527523827993837576) (lf 17114710206) (lf 548916))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 65427317907527) (lf 3424585)) (node (lf 1543675923) (lf 1581209) (lf 1892455) (lf 3473789)) (node (lf 87421711769747) (lf 12953575613) (lf 9372022478413690945710) (lf 100066161770526)) (node (lf 94569074278532) (lf 1794243) (lf 3211529) (lf 126456051843126))) (node (node (lf 13356032135) (lf 62126769446957) (lf 5973401625) (lf 3473749)) (node (lf 17044108140551) (lf 4362575925) (lf 130857387475110) (lf 100065222246416)) (node (lf 86441664369572614550798358) (lf 565253) (lf 974931) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 7449731087) (lf 3309861) (lf 13423370312))) (node (node (lf 110512261111943) (lf 7084346957107568115856) (lf 140202833862871) (lf 3506533)) (node (lf 118208171548823) (lf 69823216705591) (lf 876643) (lf 10200973336)) (node (lf 35736342700049) (lf 118211393167559) (lf 1007675) (lf 17046986878)) (node (lf 385069) (lf 1513271052884099088) (lf 3326251) (lf 13422649416)))) (node (node (node (node (lf 1335443) (lf 17046683755) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 729171) (lf 3350935)) (node (lf 96217938927759) (lf 11437512784544503578646) (lf 7047241765) (lf 3391859)) (node (lf 48930482233365) (lf 140200551768223) (lf 61029808201775) (lf 1597596)) (node (lf 1351843) (lf 114362699792580) (lf 3162371) (lf 1835060))) (node (node (lf 4764803079) (lf 16040452263) (lf 103367511432038939215151126) (lf 3162443)) (node (lf 1220629) (lf 4228358203) (lf 57731273252903) (lf 3383707)) (node (lf 837756402579759250) (lf 869299194305052832) (lf 13577312605488510992464) (lf 109961766567966)) (node (lf 56628003282983) (lf 14027432077) (lf 3211543) (lf 139650191573046))) (node (node (lf 40134925950983) (lf 62126769446929) (lf 14899962010) (lf 3408215)) (node (lf 47830433718279) (lf 106115557073053) (lf 7047274537) (lf 109960827043856)) (node (lf 122606352326807) (lf 112163408068740) (lf 1007667) (lf 13422362659)) (node (lf 26940786663461) (lf 16040730831) (lf 3326247) (lf 1835203))) (node (node (lf 110511187370117) (lf 3959857203) (lf 140202833862815) (lf 3424615)) (node (lf 100615985488019) (lf 69823216672799) (lf 1941613) (lf 13087473688)) (node (lf 106113677910173) (lf 127007083520135) (lf 1007677) (lf 11274838056)) (node (lf 1433773) (lf 123709085573265) (lf 3211569) (lf 126458199326806)))) (node (node (node (lf 2483101701) (lf 1433647) (lf 729157) (lf 3506497)) (node (lf 82209907429036952849072136) (lf 12819292327) (lf 7315726373) (lf 3252619)) (node (lf 10330573011789929414664) (lf 35738356162593) (lf 132507192058063) (lf 15436316774)) (node (lf 3020234789) (lf 114362699776136) (lf 3252619) (lf 16107044916))) (node (node (lf 9597689991) (lf 1450033) (lf 122609976533143) (lf 3293515)) (node (lf 29138736029701) (lf 12685107355) (lf 108203214755541699262988326) (lf 3506559)) (node (lf 88521223397517) (lf 680003) (lf 13577312604388730732592) (lf 10604077086)) (node (lf 30239724199943) (lf 1062963875027648652) (lf 3473689) (lf 117660629778496))) (node (node (lf 40133852274697) (lf 106114751783057) (lf 69825364418591) (lf 3539287)) (node (lf 47830836371463) (lf 69823350956091) (lf 7584161865) (lf 9664552976)) (node (lf 122608365592719) (lf 56630687899719) (lf 13651140118577370775602) (lf 1835043)) (node (lf 10920940888539839889416) (lf 16040845519) (lf 3457321) (lf 1597547))) (node (node (lf 110512261243017) (lf 92484965266054652776169490) (lf 140202699579599) (lf 3309929)) (node (lf 118208171532423) (lf 140200686117051) (lf 892973) (lf 126454038577176)) (node (lf 123708011454623) (lf 8486430125394151096454) (lf 14093884496544902529118) (lf 15033761832)) (node (lf 1433763) (lf 114912724066449) (lf 3424565) (lf 139652339056726))))) (node (node (node (node (node (lf 1106053) (lf 17047486590) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 123709085524113) (lf 3408183)) (node (lf 86321394720901) (lf 1387141674136125460) (lf 123709957996704) (lf 3408241)) (node (lf 7896026205551489900690) (lf 140200686117023) (lf 69826572574823) (lf 10604478494)) (node (lf 123705863905425) (lf 99135754527527676485877828) (lf 115457101795695841518534718) (lf 139649252048936))) (node (node (lf 13221568645) (lf 7449468967) (lf 52232775721031) (lf 3342663)) (node (lf 7674638256168252850316) (lf 1499305) (lf 1603338648525766692) (lf 3391869)) (node (lf 1269787) (lf 11806208975238779502624) (lf 140203773452463) (lf 10940039198)) (node (lf 3557138469) (lf 1695939) (lf 3514795) (lf 109963377180726))) (node (node (lf 13355835527) (lf 35737416605737) (lf 122060220711062) (lf 3375445)) (node (lf 17044108140563) (lf 4362575931) (lf 15973802150) (lf 10939924496)) (node (lf 846764701413179532) (lf 598085) (lf 132506990543024) (lf 426019)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 3522847) (lf 131954281152576))) (node (node (lf 92918464454791) (lf 132504104607917) (lf 140202833862875) (lf 3391845)) (node (lf 100615582834835) (lf 69823350956079) (lf 1925227) (lf 10200834072)) (node (lf 18144022437905) (lf 56630687883271) (lf 7986798647) (lf 16107044899)) (node (lf 11342766217) (lf 62127843434513) (lf 3244331) (lf 117661166649416)))) (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 712787) (lf 3522871)) (node (lf 1171471) (lf 34638307680295) (lf 15101198496) (lf 3506545)) (node (lf 48929945346069) (lf 105015642808479) (lf 69826572574767) (lf 12215091254)) (node (lf 319523) (lf 99135754527527676485877768) (lf 17114579134) (lf 1597492))) (node (node (lf 1105927) (lf 16040468655) (lf 52232641372183) (lf 3457353)) (node (lf 10134659219) (lf 1384601) (lf 57731273482279) (lf 3506557)) (node (lf 102815008792731) (lf 12953575601) (lf 1974385) (lf 105563719991326)) (node (lf 1368103) (lf 1053962173398220994) (lf 3227913) (lf 12214689846))) (node (node (lf 1122313) (lf 35737416572945) (lf 48934106505241) (lf 3490133)) (node (lf 30238650343447) (lf 4362575917) (lf 130857387475110) (lf 105562780467216)) (node (lf 88521357615255) (lf 112713432342661) (lf 974899) (lf 12885426211)) (node (lf 8486285992611741450374) (lf 100949364644900102929432590) (lf 3211559) (lf 14362001475))) (node (node (lf 84122371432581) (lf 8855301943827497320616) (lf 123710025162911) (lf 3539301)) (node (lf 100615582834823) (lf 69823216705567) (lf 1007723) (lf 100065759117336)) (node (lf 1297071879269629968) (lf 127007486189767) (lf 8523833403) (lf 11274715176)) (node (lf 483375) (lf 123709085573321) (lf 3457325) (lf 131954818023496)))) (node (node (node (node (lf 1597587) (lf 17047576702) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 5973368901) (lf 3375425)) (node (lf 113810124972175) (lf 11437512780695877238806) (lf 7315677221) (lf 3473779)) (node (lf 10330320810210796666888) (lf 7084410014100092207262) (lf 110620845065368920025317422) (lf 13423050824)) (node (lf 1368227) (lf 936859236700815496) (lf 3187075) (lf 15435874356))) (node (node (lf 2617434119) (lf 12819226767) (lf 103367511405016791359471638) (lf 3195211)) (node (lf 29138736029715) (lf 4094124083) (lf 61029808365639) (lf 3408255)) (node (lf 981871590655615122) (lf 1597507) (lf 13577312605488510992432) (lf 117658348077086)) (node (lf 30239321546759) (lf 15906480325) (lf 3375385) (lf 12885450816))) (node (node (lf 22541666164741) (lf 91882494582086001678942224) (lf 1826911) (lf 3424599)) (node (lf 47832447000599) (lf 1564735) (lf 62129454243913) (lf 117657408552976)) (node (lf 105014032031895) (lf 1630279) (lf 811091) (lf 13423108168)) (node (lf 22542605918217) (lf 14966972615) (lf 3375401) (lf 15435874371))) (node (node (lf 110512261111941) (lf 3557187603) (lf 140202699612375) (lf 3457383)) (node (lf 118208171532435) (lf 96111964126363120197550110) (lf 925805) (lf 109961363914776)) (node (lf 123705863954589) (lf 127008023109831) (lf 892989) (lf 13087604776)) (node (lf 1417379) (lf 132505178595473) (lf 3309875) (lf 14362173526)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 729109) (lf 3522881)) (node (lf 97317584773257) (lf 12819292311) (lf 7046996005) (lf 3449251)) (node (lf 10330573015638421454856) (lf 35738221944865) (lf 132507192058031) (lf 1278059)) (node (lf 29139809902597) (lf 181426532761666) (lf 3293443) (lf 17046683700))) (node (node (lf 10134560903) (lf 35737416622121) (lf 14899929286) (lf 3342667)) (node (lf 1677893637) (lf 12819325083) (lf 108203214782563847118569510) (lf 3539327)) (node (lf 6936696433977169445004) (lf 811075) (lf 132507124990160) (lf 131951999451166)) (node (lf 56628540203047) (lf 5436465223) (lf 3490073) (lf 15033958464))) (node (node (lf 40134926016521) (lf 132504104607919) (lf 69825364353055) (lf 3211615)) (node (lf 47832447049751) (lf 35738356211759) (lf 7584161833) (lf 131951059927056)) (node (lf 8191075032088930599054) (lf 47833655336967) (lf 8523800679) (lf 1835171)) (node (lf 10920940892388331929608) (lf 16040714383) (lf 3506473) (lf 16107044931))) (node (node (lf 6198790635083801870468) (lf 33538661834789) (lf 122609976598687) (lf 3211631)) (node (lf 118209782210711) (lf 106115691372703) (lf 132507057627309) (lf 10201423896)) (node (lf 106113677893785) (lf 8486466157489704943750) (lf 14093884496544902529086) (lf 126455112319016)) (node (lf 1532079) (lf 132506252353741) (lf 3473717) (lf 15436873830))))) (node (node (node (node (node (lf 1204357) (lf 15435915366) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 132505178546321) (lf 3424567)) (node (lf 95118293082253) (lf 1387137825643986964) (lf 15101313184) (lf 3441009)) (node (lf 7896026202252887867526) (lf 105015911309471) (lf 62129856897103) (lf 1335452)) (node (lf 123708011454617) (lf 99135164195684672269221896) (lf 140203773386943) (lf 12214255668))) (node (node (lf 13221601413) (lf 7449600047) (lf 52232775720983) (lf 3375433)) (node (lf 7674638256168252833928) (lf 1499289) (lf 1603340847549022244) (lf 3416479)) (node (lf 155033153003538) (lf 1441187619047604256) (lf 8855513644349823500462) (lf 92369580261406)) (node (lf 3557072901) (lf 1794255) (lf 3547567) (lf 117659958689846))) (node (node (lf 11208417415) (lf 62125695672361) (lf 122060220711062) (lf 3391829)) (node (lf 30238247673875) (lf 4094124085) (lf 130857387475110) (lf 92368640737296)) (node (lf 1302559) (lf 4899512325) (lf 1007735) (lf 1335348)) (node (lf 127005338443943) (lf 5302181903) (lf 3277089) (lf 139650862661696))) (node (node (lf 110510650499207) (lf 132503030833297) (lf 123710025195679) (lf 3424613)) (node (lf 118207768879251) (lf 69823350956063) (lf 893035) (lf 10939990040)) (node (lf 35736342749209) (lf 98530627489893313900199942) (lf 7986667575) (lf 16107462768)) (node (lf 11879653513) (lf 62127843385361) (lf 3260715) (lf 15034024008)))) (node (node (node (node (lf 1335431) (lf 16107044971) (lf 1335431) (lf 1335431)) (lf 90673421238059478307602444) (lf 679955) (lf 3391803)) (node (lf 43433863667727) (lf 11437260579116744491030) (lf 843875) (lf 3539313)) (node (lf 48930482233367) (lf 140200551833775) (lf 69826438291535) (lf 12886179904)) (node (lf 417827) (lf 99135754527527676485861384) (lf 140203706269886) (lf 13422362676))) (node (node (lf 1543577607) (lf 12819226791) (lf 103367511432038939215151174) (lf 3490121)) (node (lf 10403111059) (lf 105565331456152) (lf 61029942616135) (lf 3539325)) (node (lf 120407194837147) (lf 12953559217) (lf 62129856946225) (lf 10603749406)) (node (lf 30239724216359) (lf 14027432133) (lf 3178765) (lf 15772074038))) (node (node (lf 22541666164743) (lf 62126769446953) (lf 5973286937) (lf 3539285)) (node (lf 47830836387863) (lf 4094074925) (lf 7584161895) (lf 9664225296)) (node (lf 105014166282395) (lf 112163609419970) (lf 1007715) (lf 12886237248)) (node (lf 8486322024707295297670) (lf 14027448519) (lf 3227943) (lf 14362894422))) (node (node (lf 110510650499205) (lf 8855234388183685070992) (lf 140202833862863) (lf 3359079)) (node (lf 118207768879239) (lf 34638307647519) (lf 1941739) (lf 105563317338136)) (node (lf 88521357631641) (lf 127008023060679) (lf 1007725) (lf 100066832859176)) (node (lf 876603) (lf 132505178595529) (lf 3440943) (lf 139651399532616)))) (node (node (node (node (lf 873787397950718084) (lf 139654083887216) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992653) (lf 680005) (lf 3408193)) (node (lf 927837190414786694) (lf 11437512784544503480342) (lf 6644342821) (lf 3506547)) (node (lf 84628054144109948558278664) (lf 1581121) (lf 110621361574202983892762670) (lf 14362574934)) (node (lf 1351717) (lf 110514207752328) (lf 3195139) (lf 876596))) (node (node (lf 4764917767) (lf 16040583343) (lf 103367511432038939215052822) (lf 3244363)) (node (lf 1677893651) (lf 94905178124558541550665754) (lf 108203214782563847118798918) (lf 3441023)) (node (lf 981886983952621714) (lf 565315) (lf 111225344864161882050265136) (lf 15033679902)) (node (lf 56628540153895) (lf 13758931085) (lf 3408153) (lf 13087801408))) (node (node (lf 40133852209157) (lf 91882494649641645491191824) (lf 69825364418639) (lf 3473751)) (node (lf 47830836371475) (lf 35738356244535) (lf 62129454243881) (lf 15033565200)) (node (lf 122606218076311) (lf 47834058006599) (lf 811059) (lf 14362001443)) (node (lf 10920688686960707141640) (lf 16040714439) (lf 3408169) (lf 15436636262))) (node (node (lf 110511187435657) (lf 3959873587) (lf 122610245099679) (lf 3506535)) (node (lf 118209782145171) (lf 96114251527134608856825886) (lf 7584194605) (lf 117657945423896)) (node (lf 123705863954585) (lf 127008023044231) (lf 208915397443644) (lf 109962437656616)) (node (lf 1532077) (lf 123709085556937) (lf 3375413) (lf 15772336214)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 565269) (lf 3547567)) (node (lf 6493974569610265067656) (lf 12282290327) (lf 7315431461) (lf 3187075)) (node (lf 10330573015638421438472) (lf 11806208975238779502624) (lf 140203907735759) (lf 16107405424)) (node (lf 3557105701) (lf 1695949) (lf 3326211) (lf 105565330604086))) (node (node (lf 11208302727) (lf 62125695688745) (lf 122060220711062) (lf 3359055)) (node (lf 3556974613) (lf 104466222637210) (lf 108203214782563297027211302) (lf 83572547584016)) (node (lf 720662262378037388) (lf 1614019) (lf 132507124990128) (lf 139648580960286)) (node (lf 56628540137479) (lf 6376005711) (lf 3522841) (lf 126456722931776))) (node (node (lf 40134926082057) (lf 132503030849681) (lf 1576312102153994270) (lf 3318163)) (node (lf 47832446984199) (lf 35738356211743) (lf 7047028777) (lf 139647641436176)) (node (lf 8191210140627843104918) (lf 56629748359175) (lf 8523800663) (lf 15435874339)) (node (lf 10920940892388331913224) (lf 1712209) (lf 3522857) (lf 16107724912))) (node (node (lf 7379454317793767399558) (lf 29140480991253) (lf 140202699579551) (lf 3285391)) (node (lf 118209782145159) (lf 140200686117047) (lf 131957302050988) (lf 15771828248)) (node (lf 123705863938201) (lf 1646665) (lf 14093884496544902398014) (lf 11275165736)) (node (lf 1925295) (lf 123709085556881) (lf 3506485) (lf 1835115))))) (node (node (node (node (node (lf 1335429) (lf 15772467302) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 132506252353681) (lf 3473719)) (node (lf 112710479126669) (lf 1387141674136010772) (lf 123709957996704) (lf 3457393)) (node (lf 7896026205551489900678) (lf 140200551866551) (lf 62129856897071) (lf 11275567144)) (node (lf 123708011454609) (lf 99135754491495030974873608) (lf 17114710238) (lf 12885426228))) (node (node (lf 13221666949) (lf 91277957943850287122137102) (lf 48934106488855) (lf 3408201)) (node (lf 1204243) (lf 1581225) (lf 1603340847951675428) (lf 3441021)) (node (lf 155035032051730) (lf 1441187618913386528) (lf 9372026984762365821102) (lf 10603626526)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 3383707) (lf 15033876534))) (node (node (lf 13355901063) (lf 35737416605713) (lf 5973401673) (lf 3424597)) (node (lf 47830433718291) (lf 35738221977645) (lf 15503769766) (lf 9664102416)) (node (lf 52231030448159) (lf 4899512325) (lf 974947) (lf 12214255651)) (node (lf 127005875314855) (lf 7449862223) (lf 3227941) (lf 13422362691))) (node (node (lf 110511187370119) (lf 132503030800529) (lf 123710025162959) (lf 3457381)) (node (lf 87421443301511) (lf 34638576148511) (lf 909419) (lf 92369177608216)) (node (lf 35736342749201) (lf 98531217785703672605851654) (lf 1040507) (lf 17046683683)) (node (lf 792726454291169416) (lf 1513254010252492816) (lf 3309867) (lf 126457259802696)))) (node (node (node (node (lf 1597575) (lf 16108052592) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 5839151123) (lf 3277119)) (node (lf 87420906365063) (lf 11437512784544503578662) (lf 7315726435) (lf 3359091)) (node (lf 18143619751945) (lf 140200551833759) (lf 69826438291503) (lf 1278019)) (node (lf 811043) (lf 114912455614601) (lf 140203706269886) (lf 14362001460))) (node (node (lf 2617319431) (lf 11745419407) (lf 103366625961301253300994070) (lf 3539273)) (node (lf 84672462880915) (lf 1531963) (lf 61029942616103) (lf 3359103)) (node (lf 102814874558611) (lf 12953460897) (lf 62129856913457) (lf 13087522846)) (node (lf 25841275035655) (lf 15906513101) (lf 3522833) (lf 131953610063926))) (node (node (lf 40133852209159) (lf 62125695639569) (lf 14967070875) (lf 3359063)) (node (lf 30238247673863) (lf 106115557187741) (lf 7047274569) (lf 13087408144)) (node (lf 105014166282391) (lf 109964384813188) (lf 1007699) (lf 1335363)) (node (lf 1384489) (lf 14966989007) (lf 3309863) (lf 1835075))) (node (node (lf 92919001325701) (lf 3691421747) (lf 123710025097375) (lf 3408231)) (node (lf 118209782161559) (lf 69823216672815) (lf 1958123) (lf 10201096216)) (node (lf 88521357631633) (lf 118210990497927) (lf 8255283261) (lf 105564391079976)) (node (lf 10994736881380318609442) (lf 132506252353743) (lf 3178801) (lf 15034138710)))) (node (node (node (lf 1409359877) (lf 15906218125) (lf 679957) (lf 3440961)) (node (lf 927837191354310790) (lf 93696104730988573316399126) (lf 7315726405) (lf 3539315)) (node (lf 10330573015638421454868) (lf 35738356260913) (lf 140203907735783) (lf 1835164)) (node (lf 29140078370853) (lf 114362699792520) (lf 3227907) (lf 1925172))) (node (node (lf 4765048839) (lf 16040452239) (lf 103367511432038389123694614) (lf 3260747)) (node (lf 3556941843) (lf 12819341499) (lf 108203214782563847118798886) (lf 3473791)) (node (lf 88521223397525) (lf 581699) (lf 13577312605488242360368) (lf 126454441230366)) (node (lf 56627600613383) (lf 15906480269) (lf 3424537) (lf 109964048269376))) (node (node (lf 22541666230281) (lf 132503030849705) (lf 52232641437727) (lf 3490135)) (node (lf 47832446984211) (lf 35738356244511) (lf 57731273269289) (lf 126453501706256)) (node (lf 122606218043535) (lf 56630151028807) (lf 679987) (lf 14362632278)) (node (lf 10920940892388331929636) (lf 13893165199) (lf 3424553) (lf 1925187))) (node (node (lf 110512261177481) (lf 3691405331) (lf 140202699612319) (lf 3539303)) (node (lf 100615985488007) (lf 96114251522628260181950494) (lf 7584194605) (lf 15033630744)) (node (lf 123705863954577) (lf 7896134315035445444742) (lf 2089087) (lf 117659019165736)) (node (lf 1925293) (lf 132505178579145) (lf 3391797) (lf 131955757547606)))) (node (node (node (lf 4630683653) (lf 7449485359) (lf 1531272257321074708) (lf 3162439)) (node (lf 7674566190327676371080) (lf 104465886920854) (lf 1603340847951921220) (lf 3219847)) (node (lf 10805780631) (lf 1441187619047702576) (lf 140203907735727) (lf 17046929534)) (node (lf 2751766533) (lf 1679555) (lf 3350935) (lf 12214362166))) (node (node (lf 13355786375) (lf 35737416622097) (lf 14899929238) (lf 3178833)) (node (lf 3556941829) (lf 1548349) (lf 131407143297191) (lf 10470162448)) (node (lf 846764701413228692) (lf 1630403) (lf 1085498367919390896) (lf 11274616867)) (node (lf 88858040197222780681601030) (lf 7449747535) (lf 3195163) (lf 12885778496))) (node (node (lf 79790579942186610048679940) (lf 132503030833321) (lf 1576329145188204574) (lf 3514795)) (node (lf 84022336846697872777953286) (lf 69823350956087) (lf 62129453998121) (lf 10470227992)) (node (lf 8191210140627843072142) (lf 56630687948871) (lf 8523800631) (lf 15436374118)) (node (lf 11879653543) (lf 62127843434569) (lf 3162411) (lf 17046683715))) (node (node (lf 7379454317793767399556) (lf 33538661720085) (lf 9371950412022486253726) (lf 3309935)) (node (lf 6715326495144419672198) (lf 106115691307167) (lf 130307833036972) (lf 131951596797976)) (node (lf 123705863938193) (lf 44535120453701) (lf 14093884496544365527102) (lf 15771959336)) (node (lf 1925307) (lf 132505178579089) (lf 3522869) (lf 1925344))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbc440bc5670af9 0x102c21848198abe 0x844109813a9037 0xbe418082008277) (w 0x84e35286628423 0x152421742f98d06 0x169c3278301886a 0xa0a217c11b0b66)) (q (w 0x198e1378435817a 0x193a40ec4790875 0x2086312881f8d62 0x16cc411c6b10c01) (w 0x9bc08b8291104b 0x1a8a414c0bd104f 0x112408b482b8d4a 0x140c2bd482d81a6))) (q (q (w 0x20c640f85b2905f 0x18242be85510521 0x195c2d085a30d6a 0x11941d545a18ca6) (w 0x155c218483388de 0x118c1d548358a96 0x9bc148483788da 0x10fa41dc0db1073)) (q (w 0x1ac4357483d81d2 0x52420c6a1107f 0x10ca421c0e101ce 0x102c2b2844701b6) (w 0x211e4158682908b 0x12d2424c2ab0edd 0x1ac4321484b891a 0x1a9430a484d8c9e)))) (q (q (q (w 0x21261548848909f 0x107a428c69f0c65 0x1a3c2ac484d909a 0xc44100468f8b4e) (w 0x17e634d85f890a7 0x195242ac3030b15 0x17d242bc6730d12 0x1a9432248599046)) (q (w 0x21762d385f490b7 0x17da42fc1c7098d 0xdb42204861909e 0x1b9c15386ec90c7) (w 0x1a6c32348659092 0x219e235843e8c8f 0x21a6216854f0af1 0x110a435c2ab0ed5))) (q (q (w 0x15f2221c47d06de 0x1ac4309486d85be 0x21c6200839690df 0x37a2dfc69f0b7d) (w 0x208c30940df8b62 0x185c2fc82868b63 0x21d6155870690e7 0x122a43bc601051d)) (q (w 0x1ac434048798802 0x18e243ec66d10f7 0x7bc1cd85e70cba 0xf141e4886890ff) (w 0x7bc2cf85e8878b 0x17a6181815e8793 0x20f2434c5550945 0xeb41cb488188fa))))) (q (q (q (q (w 0x1a942fb43ad872a 0x221632f85fc9107 0x107c14288878c96 0x1922445c26f1113) (w 0x107c446c6670d12 0xc1c100488f8946 0x21be43786ae860f 0x197c3254891864a)) (q (w 0x1e440c287869127 0x5f40bd87ba912b 0x5f40b6873482f7 0x2266235843c912f) (w 0x198444dc6b10cd9 0x107a44fc4b9113b 0x179c0f748a18aae 0x5d423884888bcf))) (q (q (w 0x229615587789147 0x15ec43dc87b0d5d 0x22a6096815a914f 0x14ea455c3d50a51) (w 0x11c42f448ad8766 0x21bc41745e982f2 0x1cbc00a48af8ab6 0x3b4072872f8e46)) (q (w 0x210c39940ed81d2 0x3b607687570f9a 0x1ec407580e30029 0x16c419040e38fc2) (w 0x17e62fc86a681d7 0xc9a421c69b0d4d 0xe62458c23902c2 0x21042ba48b38096)))) (q (q (q (w 0x22de1528784916b 0xb7c14748b98dd2 0xb7c075828e9177 0x213c35148bd8abe) (w 0x17dc35285d48d47 0x136c14081d7117f 0x185a460c19d049a 0x19622ebc5d70d36)) (q (w 0x230e30584370b4a 0x144c1cd88510cf5 0x194e34d86528cf7 0x231e21688c58d6a) (w 0x18a2464c2e50649 0x1a6c30248cb8d36 0xa3c466c6b50c0b 0x16c35e48cf8afa))) (q (q (w 0x234e34c859691a3 0x18d246ac0010bc6 0x234e1cd800111a6 0x128246bc26f0501) (w 0x1a9431348d98a9a 0x9bc14748db8c8a 0x128a46fc55f11bb 0x167c2ce48e1833a)) (q (w 0x167e2a9849e8b3b 0x1824471c65f0cad 0x239e0ce81d691cb 0xb7c46f48e989b6) (w 0x168c30488dc91bf 0xb4c2b2842d0cae 0x23b61a187b691d7 0x32c3dc83030e65)))))) (q (q (q (q (q (w 0x198c14685650592 0x1804169826f051e 0x168c2fe86430b4e 0x159421645a38c96) (w 0x23c627987ae91df 0xc82477c40b11dd 0x23d614188f390c2 0x14ea14cc2990b11)) (q (w 0x20ea107c541041e 0x83c27f483b8aca 0x77c0e4420f8a76 0x1a8c2ba41df8452) (w 0x23e6164832711ef 0xc0447dc8e50525 0x15d247ec0d304de 0x5bc38748ff89ee))) (q (q (w 0x197c31649018d9a 0x15d2482c5db1207 0x16942de49078a5a 0x242623a843e8b7b) (w 0x165e2cc85970001 0xa1a2ccc5a710ed 0xd0c3f64877833a 0x24360ce82849217)) (q (w 0x243e11682290661 0x13fa488c3dd0a75 0x244e29e8541075e 0x57248ac4dd0711) (w 0x13cc3f549178256 0x245602e89149233 0x1e8a48dc3430f19 0xd0c3ba491d8686)))) (q (q (q (w 0x17762d285dc923f 0x1694305492183b6 0x248e26e876a8c17 0x249605e826f0509) (w 0x7ba2d2c5a50bfd 0x178c0f748d591aa 0x249e2aa828e8bc7 0xe22494c54d093d)) (q (w 0x18d41cd492b80ba 0x1a1e34486868c6b 0x11dc496c12d08a1 0x24c6025811c925f) (w 0x24ce2fb86a50b69 0x23a249ac2130c4d 0x216445d48e9849a 0x2f414249378abe))) (q (q (w 0x32c17888289273 0x1a24315493b8abe 0x1c2249ec5b90c57 0x236c20f493f817a) (w 0x250630b832491b7 0x250e02e80590d89 0x16d24a2c5510af9 0x1644000494790b6)) (q (w 0x207c2fa45918b26 0x24944a4c4330b27 0x252e205856501a6 0x16e44a6c6890bb1) (w 0x25464188432929f 0x102c2b280d3105a 0x255647d843292a7 0x255e2b280d304de))))) (q (q (q (q (w 0x24e24acc5a51271 0x16da4adc189031a 0x257630b85b78d36 0xb7414a495f822e) (w 0x64c0ef49618aca 0x1916427864483bf 0xa3614a854b0519 0xa563dc82a10f49)) (q (w 0xa12427c0cd0e51 0x9bc14949639266 0x23f62b288fc92cb 0x46a4b3c5570865) (w 0x13cc2ba496992ba 0x67426e81d892d7 0x169c300829292db 0x180604280a28b4f))) (q (q (w 0x22162dd88850505 0x28a4b7c93d0235 0x1744b6497184ca 0x2454482896c92e7) (w 0x4a4057490580ba 0x163e184858e8253 0x23724aac56512a9 0x23cc140497585ba)) (q (w 0x13dc166857491e7 0xe6c428865a92ef 0x25e6117809490a3 0x1b224bdc24b064d) (w 0x2394219497d84a2 0xa5e2b2829712ff 0x17642ba86890d51 0xb2446088e90aa2)))) (q (q (q (w 0x6743bb45d989e6 0x15e443d85329303 0x2616285823d1307 0x7c446089131029) (w 0x1e0c3e282c904de 0x77c3cd87b10392 0x204c15282ab0552 0x722460c1930356)) (q (w 0x162411682a50556 0x230602481931182 0x64c0e4822d0b11 0x102c4ab422d8092) (w 0x1bb43dc87870f3a 0x107c3228324930f 0x1ebc364840b04a2 0x191420588ea8c8b))) (q (q (w 0x153c47c464585a6 0x168c2798251083e 0x1bd43fb87a50da6 0x254c3c745a38c8a) (w 0x261c2d186e90f0a 0x1ba4224878e8b47 0x23ae42c82828c8b 0x9bc16480db12c2)) (q (w 0x112437588650dc2 0xc942d8828c930f 0x1b4c06582511313 0x1fdc3dc87330f4a) (w 0x168c32289870dea 0x5405080af0162 0xd041a583b502c2 0x20dc1fa83990916))))))) (q (q (q (q (q (q (w 0x7d40ff82bb1226 0x11c40838313012e 0x73c1a981930356 0xddc229858905a6) (w 0xa9c0f1858707a6 0x12fc0ef822d038a 0x23f2050c049067e 0x1e9c3f787910892)) (q (w 0x161c22980a10dee 0x28625f83530356 0x1bdc057c44d0fc9 0x45a0e2c58708d2) (w 0x59405e828d104a 0x1e9c3c887bb0196 0x161c23e84690e6a 0xed62c482d30356))) (q (q (w 0x1bdc2d1c4690b0d 0x2841b681c5076a 0xa6425f822d054e 0x255c3cd40a1897e) (w 0xdb43fc840b0892 0x219c39e41c586a6 0xa4c4ba87f90182 0x192c20f85490816)) (q (w 0x17f4352865f0c06 0x1f1416486630bee 0x2f44828783054e 0x1fb41a98343089a) (w 0x1ec43cd826f038a 0x2840d587011006 0x7520e2c4bf1182 0x83c11c83b31166)))) (q (q (q (w 0x8b620085410a76 0x205411689730fd9 0x17dc35285d511d2 0xb240ce80bd050e) (w 0x1e6c15087c51026 0x200c0e281c70f06 0x6ac46080a10e02 0xf3424140a1897e)) (q (w 0x71e4af8326838b 0x15f2116c6b10cc1 0x128214cc45905ca 0x17de14283b58aaa) (w 0x187434d85ff0cca 0xa122ffc6ad0d4e 0x12842538555083a 0x136c0ce85f50cc2))) (q (q (w 0xebc29e464b89e6 0x11244a943af8a82 0x22ce02e81da906f 0x15e2453c8a70a65) (w 0x21ec29b48c18a06 0x1a6c35a48fd8af2 0x254e313838c920b 0x129c2ba88430cc9)) (q (w 0x255e233843a9087 0x11024afc4610875 0x15c368497381ea 0x197c33a498780ba) (w 0xb3c16882009317 0x2636238858a859f 0x18b24c7c8ed083d 0x24f408a462d9316))))) (q (q (q (q (w 0xf5429341158716 0x24d649a8388927b 0x262e286850f10fd 0xe224c8c5530971) (w 0x1a6c34249939042 0xba4177887e932b 0x15e41de84f7132f 0x1ad429b85330af6)) (q (w 0x19c4358869b0d02 0x159c0da84bb0cda 0x1102336c5030ab6 0x116440c499981de) (w 0x267617c85329337 0x155432f86750971 0x158421982970cae 0x195e34d8664852f))) (q (q (w 0x1aba332c88d093d 0x241433846af90ba 0x22362b388fc90bb 0x1e2c3cb88330e4d) (w 0x19ce34486729067 0x102c48d8447083d 0x11ac24448fd86fa 0x267e1fd848a920b)) (q (w 0x26861f784670911 0x122a4d1c4610909 0xd4c26549a58806 0x210a4d3c1ab0a02) (w 0x1212421c34309e6 0x5f438649a988a6 0x199e34486669357 0x14e4314c9950c51)))) (q (q (q (w 0x265602d83e5071a 0x26b60d58353098d 0xaf24c8c9910865 0x231440d412b8256) (w 0x12341a084a2857b 0x1fdc1ac87ea935f 0x128c116864e9363 0x12341ac83430866)) (q (w 0x116415e899a845b 0x131a15ec56501b6 0x1944216464f807e 0x140c446499b88a6) (w 0x26ce1f2838c911b 0x1cea2cec59d0001 0x12ea4dac7af01b6 0x2440af49b786b2))) (q (q (w 0xc1e18683069373 0x12da186c5010b11 0x11a421f49bb891a 0x1ae44718436937b) (w 0x93412586da937f 0x186e30e861a9383 0x12e24e1c3e50a71 0x271e1ac89c5891a)) (q (w 0x116414c88c50861 0x272e2ae85671393 0x1bfa4e3c561138d 0x40a4e6c6bd049e) (w 0x206a081c1070016 0x1a6c3384107888e 0x1a6e1f286bc8ce3 0x1f0a4e7c3590859)))))) (q (q (q (q (q (w 0x170a4e8c6cb049e 0x22d440b45c38c3a 0xa662b38298916b 0x154414882d30b15) (w 0xa64172889093a7 0x163c429858a9123 0xc242c5458f8a2e 0x1044bc48538402)) (q (w 0x14a6277852892f3 0x14921bdc33f06f5 0xcfc1bc452589de 0xdde19f837686f3) (w 0xd421a6c33d0699 0xcf41a74351867a 0x7260c981c8869f 0x72a0e6c1930399))) (q (q (w 0x13bc29341cb8326 0x13f627684fc8a4f 0x6a227fc4ed09fd 0x13bc45541918322) (w 0x22ae277893c8353 0x70a0dfc18b037d 0x62c0e041c38316 0x9e60c682788383)) (q (w 0xd9a1b2c33706c9 0x6240d34367866e 0x14562738514834f 0x110a289c4e70a25) (w 0x1da407140f981f2 0x110e26789c681c7 0x21b249ec55b105d 0x157c45d486d8abe)))) (q (q (q (w 0x258606d89609177 0x168214cc55d0531 0x11541e245a18abe 0x233e2af88ce878b) (w 0x210a4cac24f1329 0x1574448484389b2 0x262e273898a9123 0x8b24e3c54513a5)) (q (w 0x1354336422d8ac2 0x166e2cd80008cdb 0x7ba000c5950001 0x17840f745958bbe) (w 0x7be2f281ee8bbf 0x89a106c5eb0419 0x17cc13c42278bda 0xad630682b484f3))) (q (q (w 0xe6a2f0c6310735 0x18dc1cd45e58c66 0x17b631c839a8bd7 0xf2a1cdc63b0735) (w 0x1a442ac43cb8c7a 0x183634b85588be7 0x1562318c6950ab1 0x1ac41e545598d26)) (q (w 0xad635282b48797 0x8322f9c6a50be5 0x197c2dd420d8d12 0x16be30e85ae8b77) (w 0x165230ec69d0c3d 0x1a742f045958d3a 0x634f80008bc3 0x17922efc69f0bbd))))) (q (q (q (q (w 0x1a642d545e58d3e 0x171e34c85c68b57 0x18822e6c6990b99 0x19f40f7461f8d32) (w 0x17ae33e85ea83df 0x19022e0c65d0b81 0x19742cd46218cba 0x17b632e85ec8b37)) (q (w 0x522e8c6110ba1 0xcf400a43a38746 0x18463ec8014867b 0x52199c3330029) (w 0xe7c00a433f867e 0xea61d48014873f 0x52319c7730029 0x1ed400a46378f92))) (q (q (w 0x18ee3f080148c73 0x5231ec7dd0029 0x1e8400a46418f9a 0x197e3ea80148cbb) (w 0x5233ec6f10029 0x1e2c00a46898fa2 0x1a4e36780148d23 0xeaa00ac7110029)) (q (w 0x241d540138026 0x3e00783aa8013 0xcca1d5c7610c21 0x1d0431943338e9e) (w 0x18ce3a986368c23 0x18ea31bc74d0c71 0x1d9431e46398ed2 0x18f63ab86408c77)))) (q (q (q (w 0x197a320c7490cb9 0x1b9433e465d8ebe 0x19f63ad86888cbf 0x1a4a344c7450d21) (w 0x1c1400a46918d86 0xf162ae83c4802b 0x8b2349c4df1329 0x6742fb422d899e)) (q (w 0x1a560ce84a68bef 0x1a5e0ce88690501 0x1a66139827111a9 0x1a7614382830336) (w 0x1a5e44182130d2d 0xa0234fc2130941 0x1a9c2d28657076a 0x136c27985750d5a))) (q (q (w 0x36c14846a5833a 0x182c14846b185ba 0x3a367c6bb0d87 0x270a378c46308da) (w 0x21fa388c25109e6 0x1d3625084e5040e 0x1d3e3c683590f25 0x1ec23b0c4570bd9)) (q (w 0x1c223b9c2e505ba 0x23ac41d478b8592 0x206a3d0c2dd04de 0x199c25047b58b42) (w 0x1a94140854d0bf6 0x1f26279819d09b6 0x1102352c6a50aa2 0x103446947cd8182)))))))) (q (q (q (q (q (q (q (w 0x216c45082828fa3 0x6dc46a47d59106 0x3142cb47d98362 0x1f860da89ba8fbb) (w 0x1a32434c27511a9 0x9dc14848a18b7a 0x17ca4e1c0c5132b 0xc0c39449d3892a)) (q (w 0xbf439e49d58f62 0x45a17dc9d505f6 0x12e217ec0b50186 0xda440e49d5836a) (w 0x2766314838c93af 0x2400780130c6d 0x1741a1838c93b7 0x277e0d9829293bb))) (q (q (w 0x204c004800f0c71 0x20c03680a493c3 0x123428184b493c7 0x134064811a93cb) (w 0x105620a85f293cf 0x27a60c4818f0941 0x1caa3eec0cf0fb9 0x3f431c49eb81f6)) (q (w 0x27be065829093db 0x127a4f8c5c30291 0x27ce19a833b09e6 0x27d627284eb0ae9) (w 0x183a4fbc56712d5 0xbd615882f503de 0x27e610e821f0af5 0x95612a85950bdd)))) (q (q (q (w 0x18fa2cac01f094d 0x13a425045ef8bc2 0x87410d828c93f7 0x27fe10e828e93fb) (w 0x26ea500c0350971 0x472501c21f0436 0x2802502c0530176 0x11f42c54a018066)) (q (w 0x282628b8540940f 0x1652505c48d093d 0x139c2bc4595833e 0xdb42604a0d89d6) (w 0x284602e838a941f 0xc824fdc4e513f5 0x24a42ba4a1385b2 0x285600e81d89253))) (q (q (w 0x285e0cf805303b9 0x77250cc5bb022d 0xa7a50dc11d129e 0x1f044ed4a1d81f6) (w 0x1394274849e93b7 0x15ae2b5857a943f 0xcfa510c0cb0525 0xb0c5094a238026)) (q (w 0x8ec12185e69427 0x24007863c944b 0xbda3fac7f50026 0x175c0ed42f78c1e) (w 0x185c1904a27864a 0x257408e4a298b6e 0x16042a2857e9457 0x1606192886f0aff))))) (q (q (q (q (w 0x20fc148855110d9 0x158c3f04a2d9046 0x16e4315838c945f 0x28ce1a383889463) (w 0x76251ac83f0af9 0xf0c25c4a37836a 0x158c24684d10fc2 0x145c2c347e1836a)) (q (w 0x28ee51583249473 0x279c17e8a050b2d 0x279e305867685fb 0xc82502c3110b15) (w 0x209414648f791ee 0x16642e948258236 0x175e2eb831c8b33 0x2786409801313c1))) (q (q (w 0x1f3251ec55f0af5 0x20fc40b47cd86a6 0x29062dd8112947f 0x253c08d4a438c12) (w 0x802522c1db129f 0x288a12dc26304b6 0x2752131c36906de 0x3c31d436f8ac6)) (q (w 0xa424eac80f0026 0x28b2511c6131046 0xd2c1cc4a2d8abe 0xe5a523c3f90697) (w 0xd441ca4a4980ca 0xb7c5164a4b875a 0x130411881c8945b 0x16dc4a04a4d898e)))) (q (q (q (w 0x291e0368a469283 0x293e0328405072d 0x29461cb80230721 0xa32529c3510721) (w 0x6d45134a559046 0x295e41f857a944f 0xc9252cc2350a49 0x15e2457c567115e)) (q (w 0xc242c44a5b8ace 0x2976132825d0402 0x28a52fc51d041d 0x1622048c25d0122) (w 0x272530c51f0622 0x29742a04a63811e 0x29961a9839694bb 0xa42533c0cb0e65))) (q (q (w 0xa3a534c0cb05ba 0x29ae2b182db0376 0x166c3ee81bd0525 0x12d23eec5e70bc6) (w 0xc9a536c3bf0776 0xb741464a6f848e 0x158c3ee4a718196 0x130405084c28fbb)) (q (w 0xb242ba4a738aee 0x29de1ea837894eb 0x11c1e9843906ed 0x29ee1f5848894f3) (w 0x8cc04a446f88de 0xe94232815d02b6 0xc8c51f8612812b 0x8ce2f986b282bb)))))) (q (q (q (q (q (w 0x156c28185671305 0x260e29285888647 0x229a51fc3d306f5 0x140c453c4f30ace) (w 0x29fe0be870694fb 0x2a0632a86870a61 0x27661f289d90e21 0x15ea541c4f31251)) (q (w 0x219a542c8e30d72 0xf43274a8781d2 0x2a0e1648a828c9f 0x12411884bf0395) (w 0x10fc1e98378897f 0x15fa545c4411513 0x114c2c54a8d8a06 0x2a462b0881a951f))) (q (q (w 0x14241aa83c50795 0x12d21e2c83f103e 0x23021e5c30110ae 0x215c25c48c18ab6) (w 0x2a4e1b6839090af 0x140c460887b0a61 0x2a5602c89b290f7 0x1c1a52bca570d41)) (q (w 0x150a54bc7790302 0x21742bd4a998802 0x1de454b84849537 0x1996332841e953b) (w 0x14da54fc4531035 0x1334250453784a2 0x55409e4aa1891a 0x6ec434415582a2)))) (q (q (q (w 0x21a614682911386 0x10ca551c4010911 0x1643664aa581a6 0xcdc1ee8407070a) (w 0x4b43874aa7866a 0x2aa6227843f01fe 0x1f3a555c2c90d49 0x2aa421f811f090a)) (q (w 0x113c21f80ad089e 0x2ab62de81169553 0x1212557c0bd083d 0x113c2424ab182c2) (w 0xb7441487889567 0x1124387812d0e5a 0x113c55880d30aca 0x1ecc0c0870e956b))) (q (q (w 0x1f2c3e78ab3156a 0xc7c483857a9567 0x1a3c30a86b30d42 0xce413782c90be6) (w 0x241e16f85670676 0x1c3c55ac17d0909 0x1e7c55986ef0f9e 0x26fa554caa9089e)) (q (w 0xcdc06d829908b2 0x12124dfc5650672 0x11245524ab382ea 0x2ade2b28339066e) (w 0x163255cc8870505 0x2b407f451f8a3e 0x2af620084809577 0x1f1a55fc407090d))))) (q (q (q (q (w 0x27c432c4ac18802 0x2b0e23381c493e3 0x2b160be81750265 0xce419b89f1086d) (w 0x2b1e236858c93e3 0x241994ac98a3a 0xfec1f783338026 0x2b36238858c9597)) (q (w 0x2b02529ca5114a5 0x1b0c32c4aa7954e 0xcec19a88e08d87 0x2b3e1f884889583) (w 0xa14568c5a50cd5 0x10cc418811695a7 0x1a3c2fa828295ab 0x2b6613789ee95af))) (q (q (w 0x1a3a56dc5d503b9 0x288c1904add84de 0x2b86125832495bf 0x2b2a1d6c36d0759) (w 0xaec2c54acb8fae 0x2b962b3886c95c7 0x1202573c2a90f65 0x241c3ed8ae99596)) (q (w 0x2bb63c48aeb8abe 0x36c41d85651185 0x11a439687cb05ba 0x114c19c833708e2) (w 0x159c1198ae495df 0x114c57787df0abe 0x2bbe137833b0672 0x162c11a8ab30625)))) (q (q (q (w 0x1f3c18a8ae30b0e 0x2bc642e84b49567 0x1f3c5598aed0fbd 0x25aa559c79f1552) (w 0x2bbc3c44aed8592 0x2ace3e7879f1566 0x27cc3c48add0cc1 0x2b763ed833b0672)) (q (w 0xcdc2818af11181 0x2b9a578c5670676 0x9bc2f94ab39566 0x2bce57787b295cf) (w 0x19841538ac10ee1 0x9bc577868f0f66 0x157c19d83390f12 0x2bd656584810ace))) (q (q (w 0x2bde178845913e1 0x27ca57cc0d3086d 0x2bd456e49f38426 0x1e7c2af87cf1552) (w 0xcdc57c4add8ace 0xbc456c4af58672 0x1f2c235872d15b3 0x1834471860b15ea)) (q (w 0xcec19c826f0c62 0x2be622985670abe 0x9bc3184afb8f12 0x159c2af833b0672) (w 0x1dc426d87da8c63 0x2bac3d982a715d2 0x1e7c56e8afb0f12 0x2acc37787cf1552))))))) (q (q (q (q (q (q (w 0x162c0a980fe9553 0x2b64de8469015a 0x1f2c55b84491099 0xcd419c80bd015a) (w 0x1f7c55986ef0f3e 0x2b4a056c7cf1552 0x1e220a9cac1033a 0x5dc24440ad815a)) (q (w 0x10ec023843e9553 0x2ade22686ee9567 0x198a560c4d30fb5 0x2bbc3e74ad38592) (w 0x54a56ecab30f12 0x1e2413780bd09a2 0xaa437782a70ee2 0x2b43cf8add0f66))) (q (q (w 0xdd4022844082a7 0xdd61ba8add898e 0x54e05681530fa6 0x12124f9c9f30c4d) (w 0x5342424ae982e6 0x6041894aeb8b16 0x161c2c584850a46 0x2c5718aeb0262)) (q (w 0xb743d94ae3815a 0x15940b0818113e2 0x59c0a449f181b6 0xa9c1364aeb85ba) (w 0x1b3457587b30662 0x170c4f8848b07fa 0x10dc2c486590a2e 0x7d40fd82b90576)))) (q (q (q (w 0x1cb409a813301b6 0x114c22784710de2 0x48c19c87d7066e 0x1e7c57185650016) (w 0x7d60a987cb015a 0xae624f82f90a61 0x292a0fac1f50f9d 0xbe600183710c9e)) (q (w 0x1c3c2298ae90e59 0x1f3c47188ef108a 0x1f1c3c484470c62 0xcdc0fa87df05f2) (w 0x54c3e580ad0f3e 0xcd419c8aae83eb 0x13644f983828c63 0x1e22378c335066e))) (q (q (w 0x114c2404aaf8c62 0xf3c1fd800e95c7 0x2bae242848b089e 0x5dc36680590235) (w 0x2b041c14afb82c2 0x122c57583dd1583 0x19542de862b15f6 0x34c2258aa50cb2)) (q (w 0xcd419c87d7066e 0x134c5784afb8aca 0x114c23887db0fbe 0x1bbc0ba848515d6) (w 0x2bc62b287d715f6 0x11fc0fd82bb1305 0x2bac22783cf026a 0x4d600584850916))))) (q (q (q (q (w 0xaec4df858b0fbd 0x61422781310f66 0x4c63968ac502fa 0x114c22789f10265) (w 0x2b02099c72d0246 0x4cc24083dd154e 0x112c55286550c56 0x2bc409a81310dde)) (q (w 0xcd419c87d7066e 0x1f4c3e785650016 0x29642c541318f96 0x2bdc3ef42bb8b0e) (w 0x12041f584010576 0x1f5c09a81610266 0x1f3c2b2800b0246 0x1cb406d81310f8e))) (q (q (w 0x2af43ed41238f96 0x15943c48aef120e 0x122457c86ee8267 0x1dc209ac4010552) (w 0x140c25e81b5054e 0x156433981350fb6 0xcec19c833704de 0x1ecc0bc87890ace)) (q (w 0x1f1c09185650266 0x7d43e987cf0262 0x1e7c05681530f96 0x4d623782ba8267) (w 0x11bc24484010575 0x1f7c238898d029a 0x4c43e381230266 0x1e7c0a980ad0f9e)))) (q (q (q (w 0x159c46040ad83ea 0x4c613782828247 0xc82099c3f50905 0x54e16e814d82ca) (w 0xcca0fac00f1595 0x1f5c0fa4333801e 0x1f5c19941f587de 0x113e55c841e8667)) (q (w 0x156623084670665 0x2bca3ebc079072d 0x12043c4848b030a 0x216c2248aae920f) (w 0x1f2c2b28af50ca2 0x114c57c87df08d2 0x241c37784810f3e 0xb2c47f49078f3e))) (q (q (w 0x241e483878891ff 0xa424c1c17d0915 0x11c455449bf85be 0x36c461883a93e3) (w 0x11943ef872d05e2 0x114c19c833708c6 0x230e0658a428673 0x27ce02d89f3070d)) (q (w 0x1f6c3e386cd09be 0xccc0fa83eb07e2 0x11441ee8335066e 0x1e2252cc907015a) (w 0xccc19cc5650672 0x29642ac83cf0f96 0x1f2a52cc9070f3e 0x114219cc5590672)))))) (q (q (q (q (q (w 0x2b63cf8339015a 0xce61558ab70de1 0x7d41f587db0f8e 0x241c1ee80ad0666) (w 0x27ca056ca590ee2 0x1f6a0fac335066e 0x137c0fa43338672 0x1f1c1ee83330ee2)) (q (w 0x1b341fd87db07ea 0x2b648380ad07fa 0x29320fac2c90501 0x292199c36d15ba) (w 0x46219cc3ff010e 0x2b43e743ff928e 0x15662008398815b 0x2b213ec27d0be5))) (q (q (w 0xc3c14f46f1854a 0x1e7406988648f3f 0x29441d98350920f 0x2f441649f38722) (w 0xe741f78a5e94b3 0x2a9e41a829294bf 0xdea557c22b0a4d 0xe441cc83d5007e)) (q (w 0xd640e98388956f 0x145c2644ab98886 0x12e411181be8993 0x2fc2ce4ac1896a) (w 0x4c32f4ac5816e 0x2b2e37e8009001e 0x2b761f583f5001d 0x34c2b288350521)))) (q (q (q (w 0x2752575c81f1046 0x234a4eac80f0012 0x234e1408283003a 0x149234cc6990505) (w 0x7d2292c23707b6 0x41a0fac189031a 0x20ec06d860911c6 0x1ab44b54aef8aca)) (q (w 0x8b6205822c95e3 0x28ea514ca29022d 0x128251dc0570496 0xd0c2514af389e6) (w 0x2bde0c7818915eb 0xa4a57cc0570239 0x23342bd4afb81a6 0x1a7e34f85d495fb))) (q (q (w 0xdda57fc4f313d1 0x62c57d4b0187aa 0x26343ac4afb831a 0x2374390876705a6) (w 0x1d0c0c5897511be 0x2c0e154874a8e43 0x145c53947218e42 0x1d0c0fa8b02960b)) (q (w 0x1c8639086031106 0x1c8639082a50e8d 0x624492885915f5 0x2bee39086e30e86) (w 0x1d8c2688b050eb9 0x15c42b687c913d2 0x1a3c33385670ece 0x6344ad85f50bf6))))) (q (q (q (q (w 0x1cfa0c6c743031e 0x1b8c205818d0546 0x63657d87470e42 0xd041a983dd0721) (w 0x1f262d286768e43 0x1d1a1e7c3cf0915 0x27a60c685650542 0x29cc28b85d90ec5)) (q (w 0x27a43a582a30e7e 0x15743a3875d0ece 0x62c0c685650ac2 0xa343a3418d8e86) (w 0x162c060829b05a6 0x1d540c58469137a 0x208c3ac85d9831a 0x27a63a181f50bea))) (q (q (w 0x122a57bc4dd15ed 0x1004458ca991162 0xa8c39f8af70ea2 0x15d43a384f10eb2) (w 0x199c30a86ad11be 0x17ec44185a51046 0xb240c581f50bea 0x27a43b385670e86)) (q (w 0x2bee153874a93d3 0xd4c1ca4b0393d2 0x76425c83410096 0x1d7426885630946) (w 0x199c57b87510666 0x17d42fd889b129a 0xaa43a386e3124a 0x63c0c4818b0542)))) (q (q (q (w 0x27a43a5818d0eaa 0x6263a18b030e7e 0x159c3ac85d90ecd 0x1d8c27982c90aea) (w 0x17d441187430312 0x62e57d85a50d5a 0x6243b184db15fd 0x62c39f85fb0cce)) (q (w 0x6244ad87428313 0x62c15486e28317 0x62c0fa874a8317 0x12120c4c7430312) (w 0x394431418b88d2 0x63e2038904831b 0x1bba0fac85d1181 0x18c631885d98de2))) (q (q (w 0x2792371c4e50735 0x159435846ef899a 0x1bc626c87108d63 0x2a92005c00b1515) (w 0xe9c52f47118aca 0x8b6223822c874f 0x28ea39fc4dd13b9 0x13644ec474382d2)) (q (w 0xf1622a83c48e8f 0x1fa3a5c565154d 0x28ba03ec07d0006 0x156c377407f89a2) (w 0x1cfe226873e8ddf 0x23821e2c3df0789 0x23443794751891a 0x27ac3ce4755930e))))))))) (q (q (q (q (q (q (q (q (w 0x1d7613e841e8eb3 0x1d8e290846d0b0d 0xac40548a0111a9 0x75c1428281043a) (w 0x17742d288dd0526 0x6d42b1826f0c16 0x814140421d8312 0x17742d2821d03ae)) (q (w 0x75a102c1b504de 0x134450182250b32 0x87603f81b50ac6 0x7c50080a90b35) (w 0x208c14284a30526 0x17542e988830426 0x123414480ad04de 0x6d4268819d0ac6))) (q (q (w 0x5c142401f8312 0x2b413785a5040a 0x19ac3a642058512 0x7c0ec81d7040a) (w 0x1f8414480ad0bce 0x87424681b509a2 0x1fc273819d04de 0x1f4430645998312)) (q (w 0x81c2cc81890ad2 0x2b4102866b0942 0x1fc27387e10512 0x12e40ec803103ae) (w 0x12342b181b509a2 0x1d364438286840b 0x1d2e411881f0e95 0x1d9e20780c70865)))) (q (q (q (w 0x1f462b083590896 0xa161428ad10945 0x206a3f0c30f0b15 0xa3a468c1171062) (w 0x12da147c2b10566 0xd6425a42b1924e 0x46246ac48d0567 0xbc0df48e181a6)) (q (w 0x179432d845e924f 0x17963ef881108bf 0x196e2b083590865 0xa4a4adc8210e21) (w 0x14524c3c0d704ee 0xf3c24245158446 0x27661fd8486879f 0x17da4eec3031319))) (q (q (w 0x5a453749e58426 0x9bc511831e93d3 0x10fa4f5c2df0abe 0x28be2358a2381e6) (w 0xa3251dc36d12bd 0xd9a52fc2f101b6 0x115443f46238c46 0x186c18f4a6f8312)) (q (w 0x10d2552c6ad1517 0x59408d443584e2 0x6243364aa7819a 0x262e0c4898a8cdb) (w 0x1f6234ec1890d39 0x6242c847d98312 0x60c480008b23 0x165a2cec1890b39))))) (q (q (q (q (w 0x6242cd45978312 0x179e0c485e68b37 0x178a1e4c1890791 0x6242ef45e38312) (w 0x7be0c481ee8bbf 0x289243fc18910fd 0x62412a4a258312 0xbf60c482fc84ab)) (q (w 0x1f7217ac18905e9 0x62443447dd8312 0x265e0c4899690d3 0x234a34cc1890d31) (w 0x62456248d38312 0x536172814c8313 0x2512562c0fb10cd 0x173c0e049458a96))) (q (q (w 0x166c2f34af78b36 0xd761ae84b895f7 0xe6a57fc0bd11e9 0x17340df4b038312) (w 0x34c46841bf8bc6 0x3c33e4b078aca 0x2c263ff80130012 0x2372585c59d0735)) (q (w 0x6ec28782ef15fa 0x2c3607a843e95fb 0x1a6e37f869b0de5 0x127a587c44d0ee9) (w 0x112440d4935926a 0xde428b84089623 0x406f4409879a 0x59406688d081bf)))) (q (q (q (w 0x2c5610f85129627 0x9bc2b280d30521 0x11640668430962f 0xd0c20f4b198aba) (w 0x2c760ce81dc9637 0x13bc26180490981 0x18d430f8366963f 0x2c8e0da88dc9643)) (q (w 0x2c960da80cb0519 0x15ea417c567105d 0x58c08d4b279316 0x2cae05e81189653) (w 0x87410582c50bcd 0x226c14084a1003e 0x17542e988830426 0x6d4137819d03ae))) (q (q (w 0x8e415087ad0f2e 0x1dfc268848d09c6 0xba41058598803f 0x156c1378b230502) (w 0x174c44d88231106 0x6742ea82130942 0x75c105c4d1091a 0x7e153801e843b)) (q (w 0x77a010c021050d 0x13bc2618b1f0542 0x1d2a00fc01f100e 0x167431144e381a6) (w 0xa4c2ab87108c47 0x2cb6203853a8e97 0x9a427684ef0ffe 0xa8c189426b84d6)))))) (q (q (q (q (q (w 0x2cbe2c4858708e2 0x7fc0fe84ef0ffe 0x13bc5974b31803e 0xc7a0ffc1ff03fa) (w 0xb24331886190c2 0x7c3e082390f2e 0x29f62668a7c965f 0xa8c3d682df165d)) (q (w 0x7c59888130f82 0x14340c486e2965f 0x15ec1418575037a 0x20fc441882b11ba) (w 0xc7c30986151046 0x159c2ad82df04de 0xaac37e4b318592 0x67410e4b2f965e))) (q (q (w 0x1f6210ec4d1036a 0x9aa599c27104e6 0x7f400f81f7165e 0x7de1a18750803f) (w 0x9ae1b180dd1321 0x72a4c8c30f1319 0x21fa01ec03d03c2 0x2aac40741e18a0e)) (q (w 0x13b4277801f0a7a 0x1dfc3cb82a10f82 0x2c7c0e44b2f8546 0x22742cc4b1f8986) (w 0x2c7a59ac19d1542 0x2cd20fec1fd09de 0x13cc35282cd058a 0x1dfc0fe8807163f)))) (q (q (q (w 0x7f63d682a70f2e 0x15d2075c0eb162d 0x169440986ad0ace 0x1bf43ff866303fe) (w 0x13cc352877f0556 0x7f43e087970592 0x14f44078b2f0f5a 0x7e27684ef003e)) (q (w 0x2bb20fec24910fd 0x1acc41581ff8ace 0x173a276c2df105e 0x24f2277cac10b36) (w 0x1adc4b58533062e 0x226c339882b0d02 0x159c28184f30cde 0x113405e87d48dfb))) (q (q (w 0x13d627a887e8eff 0x2b942d088350d9d 0x16862ae82df01a6 0x1b3e2ad88c71181) (w 0x289a3cbc19d0501 0x156c27647ad85be 0x1ffe552896a8f83 0x156c417886f063d)) (q (w 0x10e0218378900f 0x203e246819d15e5 0xa02409c2d3162d 0xd0c3ea493d84e2) (w 0x2a457d4a27817a 0x90c0ee4af3803a 0x17bc1f442438332 0x67c1a484a28bdf))))) (q (q (q (q (w 0x2cd611183c8965f 0x120a59bc05d0719 0x6cc2cb4b398806 0x3442ce4b3b8bc6) (w 0xb142ba4b3d818e 0x2d0643f8b3f8ad2 0x2d0e1658249063d 0x1d2a5a2c24110fd)) (q (w 0x1d2e0698031005e 0x129a5a3c0370b39 0x177c2e54b49834e 0xb642f34b4b8382) (w 0x153425b4b4d85c6 0x2d4616a887e969f 0x9aa5a9c0dd0b2d 0x744140426b837a))) (q (q (w 0x182c2d2831f11ba 0x2fc2cb4b558c36 0x134068811896af 0x16741b18432809b) (w 0x8bc0e54b59967a 0x1e7c187815f0082 0x296a020c47102e6 0x8be22a842d0786)) (q (w 0x2afa3cfc16900c1 0xc3c2c64abf88e2 0x15d25adc51708e2 0x86c0e14b5d89f2) (w 0x7720e1c1d903ba 0xdc0ec4b5f80ae 0x2d8e0d584c696c3 0x1cd25b2c5690ae9)))) (q (q (q (w 0x14e25b3c1710302 0x166c13c4b6984a2 0xb1c0d1828684f3 0x1e7e018879e96d7) (w 0x26ea5aec2cb16b9 0xfd44ea4b6d83a2 0x2dc61618b6496df 0x2dce1a283551615)) (q (w 0x1a3a50ac0171429 0x14c25bac4eb09d2 0xa1a1e1c3bb0786 0x21e25bbc197058e) (w 0x8f42f14b7982fa 0xb1449e4b7b848a 0xb5c17085e2927b 0xfa631083e885af))) (q (q (w 0x622310c35b16e5 0x18841cd843301b2 0x1c0a5b9c0b70816 0xc45b04b7d82ea) (w 0xcc01681d896c3 0x12da5b0cb610866 0x155413982710fb2 0x2e0606b843296ff)) (q (w 0x2e0e1ad80510711 0x1af25c2c1b50975 0x35c4ca4b878496 0x84600f8210932b) (w 0x244a100c01f0401 0x7c1674913803e 0x83e00f820e859f 0xc1a2c7c01f0b1d))))))) (q (q (q (q (q (q (w 0x7c4294307803e 0x2600f800890a7 0x4a007c01f001d 0x7c12d4013803e) (w 0x297600f8a5c84b7 0x2b72131c01f04c5 0x2a406f401f803e 0x2434440df8bb2)) (q (w 0x2e26126853895bb 0x179a5c5c3c108bd 0xb9c22f4b8d85b6 0x29ba173c99710fe) (w 0x4c3204b8f85de 0xfac4f04b918012 0xef41c14b9387ea 0x5e43814b958782))) (q (q (w 0x2b725b3cb670e2e 0x184256ec013001e 0x214a5cbc0090026 0xc4428f4a6194c2) (w 0x147e24684a08623 0x2e663c280bd0dd5 0x2e6e37080bd0e4d 0x10ca560ca011581)) (q (w 0x36c4b08995168e 0x258622f839b05ba 0x2d1e37b80bd0f21 0x25825cec35b0865) (w 0x12342514b9f88ae 0x1634292815e8947 0x1bfc05e87989743 0x2e9649f86de9747)))) (q (q (q (w 0x1c5a5d3c0dd1739 0x1b1a44bc89716fa 0x13cc2534b7d82fe 0xd2401880609753) (w 0x10cc08c81630686 0x117c2d580cd022e 0x2eae205841f0c6a 0x8025d6c2cd05cd)) (q (w 0x2ebe0f3825704be 0x2ec60b981810e55 0x26aa5d9c1790e51 0x3645ce4185830a) (w 0xc2c18282009357 0x37e05f80de860b 0xf4c185c3d50b0d 0x3c00a43d586f6))) (q (q (w 0xa0200ac0090026 0x14da163c2c70346 0x97c29e453787ca 0x3c5cb45178a2e) (w 0x2e460078b908a7b 0x1e9a5cbc2210381 0xd145854b9d9766 0x3c407b867c9767)) (q (w 0x2d405d859c976b 0x2ee6285857a976f 0xa02016c02d0711 0x2c5418f4bbb8412) (w 0x245c1004b158af6 0x27e418f4bbd860a 0x142e2858532977f 0x2bea5e0cb03083d))))) (q (q (q (q (w 0x188a5e1c0b7017e 0x22ac2614bc58786 0x2f263138388978f 0x1e4c5e5cb050f31) (w 0x2f3e06689ca979b 0x1d1e1a180590e8d 0x25aa25dc85d0975 0x4bc1004847908e)) (q (w 0x107c4a3882c97a3 0x2a04388482d8816 0x117c1e083bd078e 0x207c5cf8aea877b) (w 0x28a430980bb1046 0xb74069840b02a6 0x215c388494782ca 0x2e7e203848a9503))) (q (q (w 0x29ca5e9c353086d 0xd441cc4bd58a46 0x2f5e525839d079a 0x23541c185011221) (w 0x27e428548d586b2 0x1c4401b86229223 0x1984305881f051a 0x2ea2311c0d30cd6)) (q (w 0x2d405d8623083a 0x1e7c38849f98816 0x16ec47181170232 0x6f414b479f81a6) (w 0x18244e1429786c6 0x215a5ecc59d0f3e 0x2f6e5ac8363037a 0x2f7628381bb096d)))) (q (q (q (w 0x2f6e2b2848d17b5 0x223c20f801907fd 0x16ac5db8bd90692 0xa5c24686350736) (w 0x66205844901a6 0xffe16585731691 0x144c30981b914a9 0x6e616f857b162a)) (q (w 0x194c14680370e21 0x6e435d86b50c16 0x2ec5db862307fe 0x1ed422a840b016a) (w 0x159c22480d305be 0x1c443a583668373 0x182c2de881f0232 0x6e420f864d0c86))) (q (q (w 0xb7c3da84550816 0x144a0dcc44901a6 0x1ae4146857b0446 0xd2420e879f0c12) (w 0x171c30f867f0372 0x18d41cd85ed0b56 0x1ed422a840b0ace 0x6e622480d305be)) (q (w 0x127c05d84f910d1 0x182c42d8213083e 0xd7c38886590ca2 0x112420582970032) (w 0x27e214bc48d01a6 0x1d8422b85c9034e 0x2eda1b3c0bb0892 0xb2c1cd836717b6)))))) (q (q (q (q (q (w 0x2d41de894708ae 0xd9e27984490816 0xef61aa895b1729 0x144e08c801b083d) (w 0x264a2e3c9410235 0x187e2b28ba706b6 0xe6c1aa89930e21 0x187e205861f176e)) (q (w 0x184c33083ff0641 0xe6c2e483bd15d6 0x43c0278bb70b36 0x2ec05a840b0c3e) (w 0x16843cd410f883a 0x100c241845308e2 0x5a40b286c70e4e 0xaf41b343ff82c2))) (q (q (w 0x5cc20087270f32 0x1c242b284850902 0x1e44087878d0176 0x1914153878708a6) (w 0x1e1443586e90842 0xd9e0e782a3015a 0xa344fe802f15ed 0x16cc30583250236)) (q (w 0x2c4457586590c26 0x1e3414b83ff06ce 0x2d405d841d021e 0x15942108645015a) (w 0x73c43586e901a6 0xa9c3c382a30f0a 0x154585410f8f22 0x270c08c8ba7077a)))) (q (q (q (w 0x182c2de881f15d6 0xd0c47e864d0c86 0xa5e06985650816 0x21fc19282410371) (w 0x207c30c801912c2 0xb0c16583491046 0x20b42d985bb0782 0x45c41b8b071452)) (q (w 0x43c14b878d07fe 0x108432280ad0816 0x21ac37480d30aca 0x1e1c1518785039e) (w 0x46a00cc791054e 0x2634393410f9462 0xb7c16e879b0373 0x1e1400c82d3052f))) (q (q (w 0x1e4415387870546 0xd9e50288528033 0x8b4328885b0eb9 0xd0c223840b0cb6) (w 0x694445422d891a 0x18d41cd85970312 0x2b9446288ee877b 0x2c821ffc45506aa)) (q (w 0x2c4421984550062 0x102c2da86510232 0xd544638ae48c3f 0x35c06e83bd08aa) (w 0xef61a184470816 0x1a64311c2e3177d 0x16941438b6b034a 0x1f5430a86b30c9a))))) (q (q (q (q (w 0x106c141475d883e 0x2b923cfc8830ec3 0x180c3598291084a 0x109613782df0f3e) (w 0xf0c1ad80b71615 0x191c3438433083e 0x1a8435386a9103e 0xd0c421896b034a)) (q (w 0x2c2a3cfc40b09e6 0x1a0c21983c306b6 0x2fc3308213103e 0x1534332849f016e) (w 0x13cc20583430f3e 0x206c1e18baa8f3f 0x1a1c2dd88930866 0x17d42fd85fd103e))) (q (q (w 0x2fc5e248378506 0x10cc2468037016e 0x1a3c34382930506 0x1aa430585a5103e) (w 0x102c4b586ad0d42 0xb9a421c26f09e6 0x10cc40d82db0786 0x207c3418291058e)) (q (w 0x1984109860b0b4a 0x13cc205849f0cd6 0x1e7c421854d04de 0xf0c22f48698592) (w 0x1a1c219881b1117 0xa0c2fa85fb103e 0x102c434841d0f42 0x21a613784f30592)))) (q (q (q (w 0x10cc40d81651115 0x16f440f8687022e 0x102c35686a10d52 0x29d42a888369117) (w 0xb240e7840b1116 0x2a0a41bc019017a 0x904285488b8832 0x21fc1b0842c8a17)) (q (w 0x9c4285869914de 0x13c08c43618506 0x1d742da894181a2 0x1d762058343144e) (w 0xef406f835b0059 0x18c446583430f3e 0xa6405e86a70c8e 0xb244b586a1107e))) (q (q (w 0x13b406e8af6805b 0x216458b44ed9176 0x1ebc16f86318cc6 0x210a323c8150dfe) (w 0x2e64016826f09da 0x2b40e780b7017e 0x142c356860b0aba 0x159c4b586a90d0e)) (q (w 0xb627980190592 0x17fc5b581a506c1 0x169440f8687005a 0x25ac35686a10d52) (w 0xb24205855d0ace 0xb627980ad0032 0x157422a835f0795 0xf2e2968a7486c3)))))))) (q (q (q (q (q (q (q (w 0x10962ae82c90849 0x13b62198b8b1035 0x38607380e10c71 0x17cc14084930ae9) (w 0x26ea073c8831056 0xf045d5450b9536 0x22ee55686768a5b 0x2c5a4a3c50910fd)) (q (w 0x190c30583c5132e 0x1e7c4c782cd0c9a 0x157405e87b30816 0xd8443f43c586fa) (w 0x159c57e8503091a 0x249424a841e86c3 0x187c441885b0be6 0x9bc05e840b06c2))) (q (q (w 0x34c42182cd058a 0x39c30143618ace 0x1574164840b0522 0x39e16f826f0ace) (w 0x127a1dec55d0779 0x12341a1822d0ada 0x102c32d86510426 0x2dcc4d58bc0845b)) (q (w 0x182422b885b11c6 0xb7441d8aef0c06 0x1256164840b0f42 0x1212184c309122d) (w 0xfdc2a1461f88e2 0x1d76164875c8f3f 0x1bac37683bd01cd 0x1bca1dec0ad0032)))) (q (q (q (w 0xef61de884390f2 0x159c2ae80ad0eb9 0x2e3c588475d817a 0x207c16282cd162e) (w 0x1934321844f0c16 0x1574205898f11da 0xdf4069826f017a 0x2b43ae879d0032)) (q (w 0xa8c15583bd0032 0x245e06980e68ebb 0x245c4adc8790f45 0x264e43c87b692c3) (w 0x641de875d12c2 0x17921dec2a30556 0x207c3888b110782 0x159406986630bea))) (q (q (w 0x1c043e287b10592 0x102c0a282a3077a 0x39a1dec2ab0032 0x1bac37686e101b6) (w 0x245c5e7872881cf 0x238c58845e58816 0xbc441d84590c12 0x17943ce872b01a6)) (q (w 0x1e82073c55d01ce 0x1cf405e85e58592 0x39c38087c50f62 0xaac00c83bd0546) (w 0x4fc10a813c877b 0x4b42278a610162 0x1b941d38acb0686 0xb24137847113b2))))) (q (q (q (q (w 0x644c886eb0dbe 0x1bca09ec2ab0816 0xaac376813d1546 0x163a09ec3bd08e2) (w 0x13c446a87a90a2e 0x19bc2a585550cca 0x2474513844f0c4e 0x1d241be80bd0816)) (q (w 0x113a10ac99108e2 0x145e137844f8686 0x6405e840b042a 0x1c442968b10842b) (w 0x17f440f85bb1126 0x34c331852d8bea 0xb2410a87a30aca 0x2b42bb81cf0816))) (q (q (w 0x2a8c00c80bd1322 0x102c227421588e2 0x1ef2227c26f017a 0x1594069822d1472) (w 0x2a8c10a87b70f3a 0x642388991027a 0x2a7c551413d877a 0x125430486f311c6)) (q (w 0x159413786b101b6 0x1bb437082a30dd6 0x4f415580190bb2 0x163e0b28116842b) (w 0x45c2da891d0efd 0x113c39480cd02ca 0x2a8a227c0bd06fa 0x1ca43d18b1308a6)))) (q (q (q (w 0x114c0698b108ccb 0x1cc42fa8aa3103e 0x2f433287a10cc6 0x3340b28a188ccb) (w 0x159414187290bfa 0xb2422786650a96 0x2c143de4665817a 0x642b280d3045a)) (q (w 0x19943ce89930ebb 0xef409e82150546 0xa8c073413d8032 0x6438086df02e6) (w 0x1c7a10ac13d0556 0x854151870b122e 0x1c3409e81730032 0x1cf21dec13d02e6))) (q (q (w 0x39c3e287b10bca 0x85405e83bd0546 0x2a62073c2ab0032 0xd4c11c821593e6) (w 0x238c3098433063a 0x1bcc30488230802 0x125435882dd01b6 0x9bc36f81730dc2)) (q (w 0xa8c16486eb0aca 0x6420585d90dda 0xef609e81610556 0x125652c89330cc5) (w 0x5cc38682c90e16 0x20d22f2c1611322 0x207c240828308a6 0x45c2da85b31106)))))) (q (q (q (q (q (w 0x1e8c06684010ccb 0x125624a80bd0e52 0x6416482a3089e 0x115c5d68494889f) (w 0x20a4583875d05da 0x334151879d0aca 0x179422787b30e56 0x58407383bd017a)) (q (w 0x1c02073c019027a 0x4f615586ff005a 0xef62b085650f51 0x1b84227c47115d1) (w 0x15dc2ec886901b6 0x6437f86df0aca 0x219409e82ab0dd6 0x4f607381cf0546))) (q (q (w 0x125642288e50d61 0x1cec41188131319 0x1ebc33187a10bea 0x179605e81090c8e) (w 0x1c2c323c44f0e51 0x20dc06980cd0f62 0x4242f2802d09e6 0xb600c82c9015a)) (q (w 0xa0c3d785a515e1 0xb42a585450aca 0xb600c80bd0592 0x34c2b283c506c1) (w 0xa4c4d6871086c3 0x1934321860b103e 0xdf4116898f0f7a 0x9bc2b280bd0816)))) (q (q (q (w 0x102c296422d81a6 0x4d21e2c0d30aca 0x206a09ac17308e2 0x194452c8b17028e) (w 0x18342f985b30c16 0x4d439585710d1e 0x159420587bd091a 0x51e38680d304de)) (q (w 0x118c296c3f513b5 0x16d22f2c4850916 0x58452c882d13a6 0x51c3b185710bca) (w 0x1edc1e28663124a 0x102c1b087c5045a 0x1f0c05680bd039e 0xb43ce826f0aca))) (q (q (w 0x6415180e7027a 0x59416e8828805b 0x4f615586f681cf 0x1e9c48b83c50cc5) (w 0x73c164813d017a 0xa8c056802d0032 0xb6153802d0f76 0x1ea40a3cb050f61)) (q (w 0xd865b18292845b 0xf161b1835f1615 0x17960b984711545 0x1be4582888b0dfd) (w 0x140414884271096 0x199c356858705a6 0x11c44c688231136 0x1b842fa85fb0b4a))))) (q (q (q (q (w 0xb2420d87a10506 0x1094380826f0aca 0xa8c37584490dee 0x11240e782ab10ca) (w 0x206a016c02d0032 0xd8c4aa44258d86 0x9bc4df468f837a 0x1b0e16a8b8c8d63)) (q (w 0xa7a3aec2e51519 0x3342c74763860a 0x204e44d82048b1f 0x1a3a414c8fb0861) (w 0x8e40ee468f81ba 0x6cc1ad8954905b 0x6ac1a98954906f 0x712422c4c30982))) (q (q (w 0x16c4d941c587a6 0x19842ee881290d3 0x12340ce84a10cd6 0x2c04526481384de) (w 0x235602d86ca9117 0x70c0ee85cd16f5 0x258619a8bb291f7 0x263e22c82f10849)) (q (w 0x19242d286670bed 0xa843c245f78c9a 0xace2b082b29327 0x4ae198812b04b5) (w 0x96e13780db131d 0x812022c045098d 0x84c4a68673165e 0x67424686030c0e)))) (q (q (q (w 0x2f1c263498f84de 0x240078632932f 0x3345ce49b38026 0x2b9c3ca49bf81a6) (w 0x27e6499828693a7 0x16943ea849b050d 0x2c8a24dc6590ca2 0xb7c2688a05931e)) (q (w 0x147e268851e9433 0x262a4a2c86f1289 0x28c62be857905b2 0x1b8a52ac7550711) (w 0x2a0e0688455176e 0x14ca546c30502bd 0x5cc2454a9b8d06 0x26764ce8aa0953f))) (q (q (w 0x286e02b81691435 0x2ab62ea865116c1 0x1c403381290c71 0x1ca2033c16d0242) (w 0xb740dc41218ee6 0x2394218412985a6 0x6e62b089ce82db 0xa020f0c50503c1)) (q (w 0x218414349cf832e 0x25164a288f495df 0x9bc16f88610505 0x20de06e883695e3) (w 0x1d4201ec2290079 0x15944c3422989a2 0x261e0bb8abe8ea3 0x2ce24cac5651329))))))) (q (q (q (q (q (q (w 0x157c3584abf8306 0x29f62ad8a7c8d63 0x20ba37ec4cd0df9 0x13740fb482f8ab6) (w 0x2c062b18b2283ef 0x203a589c5631709 0x15945d3480f899a 0x37e05e80de962b)) (q (w 0x21a2591c56317b9 0x1124583486989be 0x2bf62af8afc960f 0x2c82135c56504d5) (w 0x11345134b49866e 0x188619b8620944f 0x13d23a3c44d0e8d 0xcdc1e244f589ca))) (q (q (w 0x39e06580e6866f 0x78212dc55d04b5 0x112446841e189ce 0x1d2e2b2874a878b) (w 0x20a2409c4d11025 0x159421248298aca 0x4d62f28134884b 0x2ae2468c4cd1339)) (q (w 0x674102499d899e 0x2ae62b08b58840b 0x28c23dac55d0f69 0x13444c74a318ab6) (w 0x238602e88e0931f 0x12040b08453160d 0x5d42374b598916 0x137c26b880896c3)))) (q (q (q (w 0x2d8e266802c89bf 0x2dce15582a30dd5 0x2e160b480590239 0xd042788ab70a75) (w 0x25341024b8b8a3e 0xcdc25c4b8d9136 0x1acc1a487d4971f 0xb7406d8424973b)) (q (w 0x12c532442584de 0x2e9e5a6832494cb 0x26e618289b91779 0x2eae1fa83eb0011) (w 0x16ca5d6c9e70971 0x251419045a78b4e 0x2a042aa8954928b 0x1bda540c0d30aca))) (q (q (w 0x5a42e34bb38892 0x1a5c2ea45c780ae 0x36c0b68a5e977b 0x27220b6c56508b2) (w 0x8cc2bd49c9819a 0x8ce27584e709d2 0x2efe12482410791 0x18e25e0c4ad0859)) (q (w 0x69434c40f781ee 0x27925e2cb6b050e 0x136c54d89e59106 0x2f1e11d887e9537) (w 0x217a0f7c1ef05ed 0xb944a242f7867e 0x2f3e138828290bf 0x3ae16e816501d5))))) (q (q (q (q (w 0x1c325ecc26f1219 0x136c3f54bdb9762 0x9bc5344bdd89ba 0x213e069884e97bf) (w 0x8e0128023013d 0x9617781ad11b9 0x2f8612682510d89 0x277a047c08f013d)) (q (w 0x22fc14349df81ba 0x21843cb48bf83ba 0x2f8e137879690c3 0x2f9638082a90f89) (w 0x45a5f3c2a90f0d 0x20d41414885910a 0x16d42d98883103e 0x34c3704835822e))) (q (q (w 0x28544864be981b6 0x147c33585dd0b4a 0x9bc268819d1026 0x25bc1c54813836a) (w 0xa4c2a98bac92df 0x2c143af4a1592aa 0x2a042ab8a14975b 0x1fe4f3807e9503)) (q (w 0x110a5f5cad1050d 0xfb41cb4bed836a 0x20d6066883497df 0x2a0257dc27515f5) (w 0x2a060da835901a6 0x2382475c8eb162d 0x13543f348e192c6 0x1ef226fc4df0fd6)))) (q (q (q (w 0x258e3e187b709a6 0x2b6e127805715b5 0x135c22585651501 0xb8c11d83249503) (w 0x97612e820097e3 0x2cf2416c04b1059 0xd7c4254bf380a6 0x28344084bf58a0a)) (q (w 0x10c401a8b48941b 0x35c5a94035885a 0x42078b8081af 0xd82000c05f0b52) (w 0x202fc3530856 0x9ac1c1838b0036 0x1672000c5d906b2 0x2a82135c0b90166))) (q (q (w 0x3c407b436184f6 0x103e1ac892a81ef 0xe42215c0d30d61 0x2b2a2d4c399007e) (w 0xfdc004492b87f6 0x15451943ed87da 0xd643e884ee9467 0x2d4e0bf8b3889df)) (q (w 0x2d7a5c0c4530371 0x226c2774b5f849e 0xb7c3b644ef903e 0xb041404bf78f06) (w 0x2bdc2e581a50bbe 0xa4406e82c70382 0x182c2d288dd132a 0x5fc24345cb84de)))))) (q (q (q (q (q (w 0x2fee1b684c697f3 0x162a5fec2c911ed 0x155c4474bff8536 0x67426e8343050a) (w 0x11a45ff89bc9803 0x1fcc3fe87ab137b 0x29d43df4bff9022 0xa943d54c038f2a)) (q (w 0x287e1a18a1e980b 0x1344603c2a30ef9 0xdb4402855b096a 0x30261a984e909ce) (w 0x11344658915180d 0x6042424c078686 0x303616487949817 0x226c6038c090fd1))) (q (q (w 0x30344fa86a10d4e 0xd4c38d8c0b0f7e 0x2ffc60286fb0876 0x2ff2603c7ab0fe6) (w 0x1efa5fec16505ca 0x13943ca8bfd0542 0x11ac39c86fb09d6 0x1fcc5ff8c05180e)) (q (w 0x22744fd4bff8f56 0x139c268819d1096 0x2ffe5ff87fc93f7 0x2c2a59dc1ad1675) (w 0xf2c2bd4c058bb2 0x17d42d2883f0d5a 0x159c137828315e2 0xcc57b43cb8abe)))) (q (q (q (w 0x110423d837895e3 0x21044fb4c07887e 0x13cc26d85329083 0xbbc0dd850a9813) (w 0x1240e442ef8abe 0x2b620e4c4c30982 0x224c58d450b8abe 0x3036223840b15b3)) (q (w 0xde2607c4db094d 0x21643314c119566 0x30561098a0a9827 0x29ea60bc3431415) (w 0x15c5944a7b88ce 0x2b3e2338ace9653 0x306608d8017022d 0x306e16582c314dd))) (q (q (w 0x16dc4e18c190b39 0x307630986171046 0x307e20282650149 0x84c3388b6d0941) (w 0x140c19186b30d6a 0x1286279848d0246 0x12e24e7c2cd139d 0xcfc21d4b6d8062)) (q (w 0x24942d2862e9843 0x19042268915033a 0xa9c150865f0c22 0x63a611c3430552) (w 0x2e14397869102ee 0x289c30a85b5029a 0x15ea0c7c0bd089a 0x67414086af8d5e))))) (q (q (q (q (w 0x18442af826f05be 0x197c15282ab0c82 0x308c31b82c9031e 0x14042b386890c66) (w 0x131c261835306da 0xb7c2b387fe831f 0x28d651a86128fff 0x92c02d85d703b9)) (q (w 0x308e26a84a08baf 0x25ea612c24d100d 0x114c52d497b82d2 0x240c5194c278a02) (w 0x23aa33acac10cea 0x248c59b48eb84de 0x28ce48d878d0ed6 0x2b0660085531635))) (q (q (w 0x1d5c1b68193098d 0x1d965558764966f 0x1d92614cad115e9 0xaac3088637175a) (w 0x44003800d0d12 0x180c44187969857 0xb24440872f12ea 0x9bc61581b50ac6)) (q (w 0xa9430886890c82 0x1c00886370556 0x28643084c2b801a 0x34344855f0556) (w 0x265a616c011000e 0x1904616875f031e 0x7e40c982a50eb6 0x4431b8c2b0ed2)))) (q (q (q (w 0x2bda0c7c00d000e 0x265e01980a9003a 0x1c00882a50c81 0x279c5f64c2b801a) (w 0xaac3a049e79602 0x235c3e48598985b 0x281416a82c909f2 0x204c268819d0ac2)) (q (w 0x44003800d0d12 0xaac15286110c82 0x340c787570c6e 0x235a3e4c011000e) (w 0x67416485670d5e 0xb7c28082ab0c22 0x1da461584c30aba 0x64c3e4875f175a))) (q (q (w 0x1a240c787570c6e 0x63e0088007001a 0x1d92357c2c9063d 0x18dc3728689031e) (w 0x63e00680070022 0x30b23afc1e10a65 0x11720c7c6e5031e 0xd5c1c1445d90a2)) (q (w 0x2dc5ab476594da 0x21461e683788f93 0x29b60c782a90dc9 0x2b02174c2e90ad5) (w 0x2e342fd456b817a 0x1c42560c26f0bea 0x11244a545938b26 0x190459b8a4d06a6)))))))))) (q (q (q (q (q (w 0x252e008800d000e 0x29b44a58b1f0cb9 0x1a240ce82a10c82 0x3400382a70c22) (w 0x11342b5494b8022 0x29b61e18b408ad7 0x6742b588871249 0x197c308864116af)) (q (w 0xaa415382a10d12 0x1c008894b0c66 0x5e4482494b801a 0x3fc0a78484920b) (w 0x11a42c5843f0536 0x14ac26184c71156 0x3400881f90326 0x1d6c4a5818f0212))) (q (q (w 0x18dc5558688829f 0x3400380111296 0x3400380110c22 0x1c142278722971b) (w 0x190405e82c90f42 0x131c15186891156 0x252c0c78637171a 0x7e43ad814f0eae)) (q (w 0x1c008852b0326 0x53e0c984c3001a 0x140c2b388470a65 0x19020c9c4f3099a) (w 0x19743e087578546 0x18dc5558741029e 0x3400380111296 0x1d4c09a8704908f)))) (q (q (q (w 0x199c5348c170e46 0x198c2fa85fb1046 0x4432e85630592 0x1d5c137800d000e) (w 0x2aac3a088470ed2 0x1d6c26684f30d12 0x18dc0a7865d031e 0x3400380111296)) (q (w 0x9440b48326826b 0x63e0b48af8829f 0x22620e2c1c506ed 0x4d4610470581d2) (w 0x182c35886888e47 0x3bc3208ae50d76 0x59456584410182 0x11a423586390e5e))) (q (q (w 0xcfc1d4872308a6 0x2c2409a839f0746 0x4d41cf83a30752 0xcfc234843a8e83) (w 0xb2456f4753826a 0x1d4c584475784de 0x4d41d4839f0746 0x197428084c08ea7)) (q (w 0xcfc12688af0b02 0xdfc24f4581826a 0x20ac576868886ff 0xbdc32e875d0d66) (w 0x114c2b385810c22 0xcfc39782e50876 0x1d4c31c8741026a 0x3ec4338b0885ef))))) (q (q (q (w 0xe7c1d183a905ee 0x13c57d42f7826a 0x46c60c89c30522 0x2c222c0c5b70c0a) (w 0x42407f843b08d6 0xcfc1d482f70882 0xbde09a839f0746 0x184c19082c90d11)) (q (w 0x3040778641145a 0x18e43a0833f0882 0xe7c17b8acb0ea6 0x114c09a83a90746) (w 0x3b422046058e46 0xbdc565860505ca 0xcfc1d487530c72 0x108409a839f0746))) (q (q (w 0x2d405d859a81db 0x1304118852685ef 0x1745954605898e 0x3b415089da8e47) (w 0x4d41cf83a90746 0x110415480fe8e83 0x276c19f843b08d6 0xe7c1d483a301da)) (w 0xe8c5848741026a 0x3b609a839f0752 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,267918647371185972463201348324302104863987761435312144),(4,119860593524869),(5,1035946125218201747),(7,119860593524871),(9,119860593524883),(10,119860593524892),(12,761166618121920564),(15,1013429776953188487),(16,11363505130768278126597),(17,7674732831760427630725),(18,93696437024583479422476329),(22,92915846938711),(26,56826890406612503869032819384069505096),(30,126455716831369),(32,631418941572030865646854316182),(33,1035941177416278159),(34,127006881800327),(38,84628054391816724358004743),(47,767592644176878006465871667250),(51,628934294346180579468625739902),(62,900812294652559497),(63,1400679964164415529),(71,62870046294216368882516103),(72,72845455265533977341075596),(74,557139212270719285252192338054),(80,127006949040254),(86,1491011),(87,123158724812825),(107,14647106643980540108804),(111,1992487067235100303366),(112,9371662145907978174590),(113,9371635123209427206198),(115,35666558598352749440786457),(117,26296534923593984560586777),(118,968354193227153521),(123,9371770235597569949822),(124,1148536115969646727),(129,963870386419859607),(131,12618104422856248598550),(135,2109588500407897874208609993408520),(138,17281748995341499459303909360840900616),(144,9371765731442414837814),(145,1720444884228038750),(148,9408852823246385897524),(149,596745436616959212169813287069),(152,1387141674270367764),(153,1013431975708008608),(154,1335409),(157,6383316631413488566420),(158,15033770008),(163,1085494516004143158),(166,11806488200064943775769),(167,11806425149670160539665),(169,11806208974138932191257),(170,8227964015537009361036),(174,314472436758445875307093557280),(182,38386641791579700427276319),(189,88521223381056),(194,123705863905344),(196,1842008535035191302),(197,140202833797280),(198,1040449724912705683),(199,84628054292737532555853841),(200,11544076420),(201,572019281995726896),(211,10773132750418941878276),(212,1144045712428294318),(220,103366958029716727928602697),(223,262460819745340580137078677510),(224,10847144907794660253702),(225,6004321182859828938078344638955526),(226,8301998713454074265734),(227,217897094172621145327458762772),(228,1071983717122425000),(229,1035923583082487942),(230,1035927981531652230),(239,100067437764742),(240,4169464116846275280940),(247,311992928758686608703401328670),(250,13245334269153927553118),(251,1603338097092108329),(254,279806488290705078612448911406),(255,1711437684972986421),(256,102266259734690),(258,886454532439260765690788126724),(261,10957937993564689965097),(262,128452353101016640017170444),(263,132507124760780),(264,1148524020670759074),(265,3416421),(266,8892344067806862033072),(270,4685936895723972198441),(275,126941269622481847775969294),(276,1603338096756564009),(278,1085467574210969654),(279,945889557857612048679974879311),(281,4686004478307631349810),(289,10920940901734449225736),(298,277330607695589446404865884176),(301,4685869359321881944095),(302,8892168410377017901201),(305,65894390187793823386845316),(309,15089733919008555704326),(316,163425616602537183589726994436),(318,1032478869355378394698168442901),(322,31435687178092720689545236),(326,1396149973036613654),(327,11437512783995016241190),(330,117653516058678),(331,8301890552836854833204),(332,1720444882482896927),(344,7261870196599025378302320429162534),(345,108202919607636519910301769),(346,126035017979635242799349786),(348,34156213174255431224787012),(349,1148549861811667150),(350,572005537026596895),(355,1387144422915194925),(359,869298643609600157),(363,14610298723676822274079),(371,262472003194705813433917751340),(372,14093884494345341984823),(375,38387896273771601955577903),(378,311992928795602618697247981598),(379,1823994134646661126),(380,15503794311),(381,869299739899117598),(382,983009019246889179402557710361),(384,12617996333166656798742),(386,860288145685758111),(387,1148522920622260386),(388,77077212197062438848536726),(389,140202632405191),(390,17114316911),(392,1148550411030225055),(401,38387564223371075929227312),(409,1040449724912943272),(411,3911173662221564788740),(412,72845344589573134576918664),(414,887298196832829572),(415,896305396087570564),(421,936861435924906117),(422,13691846853),(423,13423386756),(424,13691822212),(430,886400735277397600362601693191),(432,107598567396308043606433843),(434,12027664488512367419398),(435,1148539962314211487),(439,108202698242201285109932073),(442,15503908999),(443,963883583378350214),(444,1035941177416278150),(445,1035945575865442438),(447,107598382910850160564707399),(461,224307486244930),(463,923326993851793540),(465,932334193106534532),(467,140203907621071),(468,986377388634980484),(469,80273342496875),(470,1040449725181534344),(471,132507124736176),(474,1603340847951536164),(478,126456051982423),(481,13577312604388730724423),(482,35666780058348179494715412),(484,1842030525603495980),(485,314470924531246688846741938196),(487,15101190304),(490,1148544363179597958),(500,1824019427172663312),(502,1085487370991116421),(511,38386641791578052368015415),(516,631421661064923781390836826246),(519,6652887872659006132038855888805913),(522,15385134061506068521010),(530,28413003779749663887237151),(533,93696436884977388666396697),(535,232759326963731751916120752136),(538,1387141674538803225),(545,1612345297286537254),(551,140202833338525),(558,3911137632875260166174),(559,4649056940367345631262),(567,1013423729102028959),(586,26296830116540657879629855),(589,12654939360908164898836),(592,38387748713329811161595945),(593,1603338648861311012),(605,115759001155155279460483110),(607,131404995559591),(612,1148550411634393254),(623,1080990367828746281),(625,124825059259460919339827225),(630,56827052695601102729699516954838286358),(631,37726326899145225320345661734525394021461258190852),(634,4169455095903125192750),(638,16108069036),(639,15906472108),(645,11437553313092724842521),(649,841883854768427876861331275781),(650,13503584176538181550119),(651,26599393626345692048302100),(655,1603340847884345380),(658,131957436235919),(659,1144046262788145326),(660,1144045712428351662),(662,68010121075104613750276160),(667,111225344864159680946511889),(670,981897982156013608),(684,1085491218744901768),(693,1531264009037488153),(703,1720444884026638398),(704,38457077720530442905210678243435222845828932771862),(711,84628054391829918900232212),(712,1751936540138848260),(713,93392766584045328883179545),(714,13134568226418313043973),(715,1787965337157812228),(716,108202661146027513818218537),(717,1823994134176776196),(718,1842008532686258180),(719,1603340847951798340),(720,38386863157014934019563545),(721,140203706294487),(722,3547445),(723,10367601624420723245078),(724,114362699776135),(725,3252489),(727,3547409),(728,2629943),(731,3449113),(733,3514649),(734,3547417),(735,3219739),(736,3318043),(737,3547423),(739,217897094246408126570099294225),(741,4828271966373406558448462015237556442082164776),(742,3252519),(744,3350823),(747,2109551357672841624852033526038545),(748,548888),(750,3547433),(751,1769972931565568044),(752,213862125781058),(753,1783483730447679532),(754,9408924968810615922845),(755,1819512527466643500),(756,9408852893621573304462),(757,220459195547714),(758,222658218803266),(759,4132548098606896791568),(761,15385134061506068627506),(763,12581165904207831965716),(764,3121461),(767,14056905430104596054036),(768,62870636653085369849487502),(770,1144046262251274438),(773,3547447),(774,15938536383717355175986),(776,756685010740740136),(781,3547457),(782,3187015),(783,140202833346719),(784,3911101596930945884178),(785,945882908765622199109221318703),(788,3023177),(789,3481929),(790,2941257),(792,3210012724991399206937),(793,900800198816596040),(794,217710416478274),(795,864771401797632064),(796,1143994578694602878),(797,1080944183911415920),(798,963850593599782998),(800,819735405523927094),(802,117657945448500),(803,9408852887574124347422),(805,226506979057705),(807,15503270023),(809,3449175),(811,3449189),(813,103366958002694580072947734),(814,1035908187637710950),(815,684627416702812184),(817,1387141674270367769),(818,37388756340552061737519298384708681748),(819,3481957),(822,2576145826152975204138546903777321),(824,3449191),(825,3481959),(826,26856408471496634866208231671424183775909734703109),(829,33854018603831621241552942),(830,123155101302916),(835,3481969),(836,80273342496820),(839,31133086873891925379137543),(840,657604719426961424),(841,34156139297190099395354641),(842,13134568226420125245481),(843,15385052969222434889769),(844,51177427936563469212387987540404125700),(845,8855337958878606925848),(846,51177427936563469212387987541813526534),(847,1337628469937061924),(849,3121473),(850,62126433935401),(855,1441187619047645232),(856,11437553318590417379350),(865,14905446628856175190060),(871,2576168111189302633407583976308806),(881,224307687571522),(887,1612358493171146822),(888,1657386790178791441),(894,1616862092798517313),(898,1013428126947205273),(904,103366404595866019574505497),(912,110506354991173),(913,84628054328772927718367254),(919,711649014467035166),(927,1477224663141916697),(929,26598766387497142648471569),(931,508946894429560849),(933,846844681869239042170750574599),(934,1535760461839237140),(935,1035937871297044532),(936,1396163716931960851),(938,900803498021822473),(939,35665710034614559919308822),(940,7932964725840985636894),(943,7464206541237527728224084374716460),(944,1387157617524514866),(945,6752283041383941660822),(946,59489605733910268203474826212166672452),(947,103367511405016790553796627),(953,1144014365272825887),(959,15384913357633986404377),(965,10469515325),(971,1387141674136125481),(975,1085497266327330992),(976,26296534923593984560586772),(982,2576123542324171682469133957726216),(986,38386863157014933818236950),(992,4685981958109330333749),(996,1787965339506745350),(998,14428987415),(1000,12618036865012607426579),(1002,15384980911628396961812),(1003,936859236700594329),(1004,2150190453584585897409895756611588),(1006,3456759802610970293228846808983953707041439748),(1008,140202632208543),(1018,981902380337037398),(1023,4685981937218273861680),(1027,38387564200831634563891248),(1031,1603343596663513129),(1033,486445388296265769),(1035,1720444884563509310),(1036,1720444882952577055),(1037,12618104422856315822102),(1038,140202162643142),(1039,3383639),(1040,2810185),(1041,3383607),(1042,217896187293743957622208512008),(1043,2393542229418190921537392270819348),(1044,232759326963785807757710770198),(1045,3416445),(1046,10921269704093625294884),(1047,1720444884228038718),(1048,2810137),(1049,1013432525395492894),(1050,1906764406486521671394828080062484),(1051,217903744076398367667885776903),(1052,11437512784544503603222),(1053,11437373172956055117855),(1054,122060220391577),(1055,3383679),(1056,210565000470588),(1057,8892344041415293599768),(1058,589329277412942570910952865814),(1060,10268180520),(1061,13208400242012188368966),(1062,1544783056203186196),(1063,819741999438700567),(1064,1035942826683719814),(1065,9408839372378203242655),(1066,140202632290463),(1067,103669742931986839857840166),(1068,2548021),(1069,3416405),(1070,3137895),(1071,314465182133594508309072961556),(1072,19647332235247982129578025),(1073,127008023060630),(1074,4295295000),(1075,123709487833238),(1076,99136086568917154631327761),(1077,10268082216),(1078,14093884496543291547703),(1079,3137857),(1080,1085491218744918152),(1081,1445688469291827220),(1082,10470236200),(1083,1387141674136051732),(1084,132506252288160),(1085,314473646385435442613838397520),(1086,3023207),(1087,3911061060685136248876),(1088,140202162249881),(1089,3416373),(1090,217895582757101217208311398420),(1091,2793781),(1092,26599393603823845285068820),(1093,72241841081616430636793990),(1094,314472437459597813035794300976),(1095,31435687268180657363517460),(1096,4685864843627156733983),(1097,3514709),(1098,88520954216500),(1099,10805780510),(1101,3383655),(1102,2941285),(1103,107900983300638041969311782),(1104,3023129),(1105,1148541613997547673),(1106,15033638952),(1107,38387748713333109763326000),(1108,67103463383179566070808718),(1109,1144046262788087982),(1110,1085498366040318149),(1111,38387564200831634563792928),(1112,792354471631151784412980977724),(1113,89464347903039054343880729),(1114,38387896309802597393875004),(1115,10268098612),(1116,3624304664),(1117,13245158579284530610196),(1118,38385793119740276106379296),(1119,257509664014224383754369138696),(1120,14093884496544566927454),(1121,93996011761017758568054792),(1122,3137879),(1123,115759001083088888255889478),(1124,11806488200064138477599),(1125,3449161),(1126,3137847),(1127,38387896201690914952200230),(1128,4169459615997909925924),(1129,6247244624789531714142148633968646),(1130,7084198282787278888969),(1131,1387141674270367780),(1132,1603349094557614116),(1133,1481732661419999252),(1134,11437512784544503603238),(1135,11437553318590417379366),(1136,14623272704025462718534056697355509780),(1137,3514711),(1138,2810167),(1139,10920940895137580785702),(1140,10920981434131632431142),(1141,26296424243129542303227924),(1142,109964048244800),(1143,12617996333166656798775),(1144,131953610039350),(1145,19647332235247982129479712),(1146,19647332235247982129446932),(1147,4501491978483175751712),(1148,4501491978482571673632),(1149,402913099930024543022337191212044221743110),(1150,1531271706961149972),(1151,1711434936193916973),(1152,88521356894224),(1153,3514697),(1154,1013428127618572447),(1155,7084369427269700354071),(1156,120410952949910),(1157,139651399532613),(1158,1387137825644027924),(1159,869298093920936096),(1160,7748791630851748451635522859499567),(1161,132507124498604),(1162,99135164164157825475747865),(1163,4685864843627626668057),(1164,131954817998920),(1165,13422338100),(1166,109963377156150),(1167,109962437632040),(1168,15975348768584749072392),(1169,92366023761972),(1170,1387138925356941337),(1171,10846928735012546469897),(1172,14021128836867210903612),(1173,72846082648514208631816216),(1174,122060488827037),(1175,140202430685341),(1176,10330793722806957973524),(1177,2531609),(1178,267426484172910315087906504712),(1179,11400659830442998251558),(1180,1387137825643986969),(1181,38386641647448567889256473),(1182,169328750534692),(1183,10469187605),(1184,84628054391834316544049159),(1185,756683907134595081),(1186,314465182133603519358027694100),(1187,314470926228545305310361141292),(1188,93393873393196100668145686),(1190,3481897),(1191,10957762314144546209800),(1192,84931392655893696445202454),(1193,125732122559049518329397256),(1194,217903744076384856869003640854),(1195,123709488226502),(1196,1950087779065298969),(1197,8892344053510458376246),(1198,2629913),(1199,123709756727494),(1200,3911061064534164914182),(1201,8855473093258928529472),(1202,11437512780696078565398),(1203,103367511405016790554009622),(1204,11843206029682604687368),(1205,208915397484604),(1206,10920801283548662513672),(1207,2109588500407897883215809248149512),(1208,72845455256526777146785932),(1209,118210789040275),(1210,93696104744499372399837215),(1211,1711434936193818669),(1212,113260906021007),(1213,11806208974137992618001),(1214,6715263423303387627569),(1215,93998336303003415255498774),(1216,963862685005815845),(1217,123709018054809),(1218,2576168112700828905866535981408297),(1219,1148550411231420561),(1220,19647332212727234408218646),(1221,4685972950910142726188),(1222,140202833592479),(1223,1400676112652476457),(1224,140202833535135),(1225,12952453172),(1226,1396163717401862163),(1227,252559716987521837670137520149),(1228,118210789040281),(1229,125736513019251449009946694),(1230,7261914757906156095120428235038757),(1231,132506252320928),(1232,1085491219684516000),(1233,123709756727456),(1234,123708548317329),(1235,127001042673703),(1236,15100805215),(1237,846786653429897554816993058823),(1238,15502729255),(1239,1603389776219398180),(1240,8855401035659521876039),(1241,981897982156275784),(1242,8855256897381701705751),(1243,886400735498763035596462563366),(1244,4503148070054836992469201363058833),(1245,13208400242012188368934),(1246,140202833797303),(1247,7121262956100593066007),(1248,1080943079768596521),(1249,11437512784544503373843),(1250,13208400238713586106406),(1251,11438129865658947002390),(1252,2576168112699906474075161754853401),(1253,38386641791579701098307606),(1254,8855121781692070961176),(1255,1387137825644060713),(1256,8855301925678172479529),(1257,126035018231862663072858167),(1258,1080983771162443888),(1259,140202162643145),(1260,1085491220154261664),(1261,981897982156210240),(1262,140202833617055),(1263,93696104843578564000686087),(1264,1144034165945630846),(1265,62871559003799854209179781),(1266,15385071003411683811348),(1267,31133049917342388060594217),(1268,11806208974138261053457),(1269,38385793119740276307787798),(1270,76774722469722402436710526),(1271,93696104730988573316341785),(1272,1148541613997547665),(1273,130306088181958),(1274,25502244924),(1275,208915733028924),(1276,1265544484197007380),(1277,4353913543185129709609),(1278,1396146124343336982),(1279,93696104699460627078701094),(1280,108203214755541699262603271),(1281,13208400238713585934383),(1282,35667149065303742411612201),(1283,140202162503839),(1284,1148550411634475184),(1285,1603340847951962180),(1286,1720514703551979614),(1287,130857387614409),(1288,812120101089506725772310945817),(1289,1441221704109482016),(1290,19608222563468536569923854163635388438),(1291,10920940892388331823109),(1292,38387748668272371189588009),(1293,2109588495873503591855074194915345),(1294,968378385771577503),(1295,195720251244617),(1296,93696104699460626340372505),(1297,122060220391571),(1298,14905446628855839596585),(1299,1878041180814876697),(1300,217897094246462164817825415188),(1301,11843206029682604670984),(1303,123709487833235),(1304,945824577910272770927453806636),(1305,99139296662682197425553433),(1306,11843381719552337100862),(1307,89464348038150891455676424),(1308,140203907670238),(1309,1040455223679312073),(1310,14093884496544365264951),(1311,1035950524204638342),(1312,15827450544176243048456),(1313,11474018942780788867080),(1314,2109588490735310590562870363340808),(1315,112713431916677),(1316,936859236700397703),(1317,110514207260804),(1318,1040440377788924038),(1319,1085478024403624071),(1320,114362699792517),(1321,114362901143750),(1322,54502404685479578232721733377042448425),(1323,14056991008397483425854),(1324,10330568524685056933913),(1325,1720444884563640414),(1326,77077913403047209287803025),(1327,11437553330685045162015),(1328,9408924967159402348703),(1329,53198639737299335484866695),(1330,114362698752009),(1331,7895918079571503816727),(1332,93696104744499372198453273),(1333,11437445232199360462895),(1334,517290344499812282895978840813343884034092),(1335,314468810017979600957679714348),(1336,11437274089914821238809),(1337,17114710247),(1338,1711434935858372661),(1339,1076486768202145926),(1340,122608969900183),(1341,1013428127551529120),(1342,572019281995743280),(1343,1013402285940875304),(1344,3800421132487614603289),(1345,314469716712344311927345963029),(1346,12655038458795557503038),(1347,123709487833241),(1348,8486470657790797070470),(1349,1950094376940568624),(1350,549700692145365843807275499662),(1351,17114316895),(1352,12618036868861905264662),(1353,1040449725382860996),(1354,812122821762932697843544301585),(1355,106114147688488),(1356,1085497267669508272),(1357,34156213174227390322515988),(1358,122058744070184),(1359,123709018071197),(1360,1603343596999467044),(1361,1085491220154228896),(1362,1715907196317302832),(1363,84628054391829918900232200),(1364,1013431975908991121),(1365,62126769479721),(1366,8437774580403684574902514461474823),(1367,1144046262788145329),(1368,15101313057),(1369,14899929223),(1370,123709957578905),(1371,8818579612809165349060),(1372,67963718123630520544414784668303507460),(1373,6715326496793754263686),(1374,132506252460233),(1375,1013431975439179921),(1376,11400551738554248929284),(1377,1013428127551512736),(1378,123709488029855),(1379,1148548761964372158),(1380,1148550411231813822),(1381,981897982155882520),(1382,1148548761964232863),(1383,1013428127551193233),(1384,2924853),(1385,1387144423049437209),(1386,2393542236974973494869998593818644),(1387,302093036513242585241462652948),(1388,1932092624157089812),(1389,125732454672478996179132433),(1390,119860593524788),(1391,292173496603584993957834391574),(1392,11806208975237504303121),(1393,15101198431),(1394,1720444882952658999),(1395,126035018231857714196570165),(1396,123709957595293),(1397,124825059259460919809728537),(1399,19647332235247981995261972),(1400,252559716987521837669197955076),(1401,2150098843603384418180325745795078),(1402,1603338648525807652),(1403,252559716987521837668862312452),(1406,4686022490505305563183),(1407,19647332235247982129446937),(1408,11437445230550093045801),(1409,3911061060684800499718),(1410,17114734823),(1411,3468379729263694389268),(1412,123159933731020),(1413,3911061060682451566596),(1414,122060220588179),(1415,900812290423848985),(1416,12618104422856248205334),(1417,108202919607636518030991401),(1418,103366404595866019775832071),(1419,11437373172956055117849),(1420,103367843446410118131081241),(1421,1531272257321115668),(1422,10920940895137580785672),(1423,508963386433118249),(1424,32040297706899067997011974),(1425,108203030288100962167349295),(1426,93695551328666361425813529),(1427,7748194942241507982292309315633196),(1428,84628054184645643940839441),(1430,1085498367919530129),(1431,1603338648525545477),(1432,38387195099316973690331184),(1433,2150190453584401461496005454520324),(1434,15089936610131060293671),(1435,127007083225174),(1436,1013431975439237265),(1437,2150098843603716459575852614696964),(1438,15089828501747556081668),(1439,208914457518133),(1440,940867074765079664595852181548),(1441,1441214007528112173),(1442,279806488290705078612448911404),(1443,15033630741),(1444,3911169153674202636294),(1445,262474118076930293647676858374),(1446,14905541226988472623148),(1447,108203399286036679835312166),(1448,262466864817246089891268640812),(1449,1013431975439212689),(1450,8782575531877776878563117842710569),(1451,328793012924915737),(1452,8301971629724238290964),(1453,9408924972110761615519),(1454,208915397091373),(1455,89464680084040120937947153),(1456,1013423729102020761),(1457,761170466546966615),(1458,208914457526331),(1459,12953329694),(1460,111225344855152482161532945),(1461,1387144422915153940),(1462,886400735277397600360252645383),(1463,72543851193610551338541168),(1464,208914457567291),(1465,11341840408),(1466,1860051524471373874),(1467,11363487112520941248532),(1468,1085491218744582297),(1469,14610330271413866733609),(1470,1013398437380915216),(1471,3991994022093203360272889059534160422334963716),(1472,103371385288826814867325001),(1473,812120101089538250969568321543),(1474,84628054328779523714351121),(1475,5608458752491461615640),(1476,111225344855152482161532969),(1477,59155534442660339674166709402233806884),(1479,59485346398182940409836670139309899780),(1480,981897982156128310),(1481,9371959419221405409406),(1482,99135754559057272326660164),(1483,10847144917140509089798),(1484,100065759117333),(1485,86871619387413),(1486,14130602310217630908421),(1487,132506251952273),(1488,631421964071222995437049077910),(1489,131951596797973),(1490,10470227989),(1491,1000352270494106844472545738784),(1492,1603343596730744868),(1493,1013429776953188485),(1495,72844643581776435227148424),(1496,1013398437381013534),(1497,123155503587415),(1498,1008906932516479108),(1499,1842008533156143110),(1500,115457101795695841719599151),(1501,11363685274753373192237),(1502,10957834391532142501929),(1503,15089945617330784911409),(1504,6936876271849708409218719309029458),(1505,262463237744585288282276012038),(1506,6247244621162717361810113422327814),(1507,262466864817246087142086901801),(1508,125732122559045669837373448),(1509,140203235606580),(1510,140195249569844),(1511,1387141674538803220),(1512,6420241645857810899091),(1513,103370499912668569754288150),(1514,17114652847),(1515,113812943470724),(1516,1387138925356982292),(1517,1013415480079679518),(1518,131954817966121),(1519,93696104744499372399779865),(1520,756683909819277361),(1521,1387141674270367785),(1522,139646432968728),(1523,10268180532),(1524,711652309847171095),(1525,1607818055877165076),(1526,13208332675371313324073),(1527,1085481323140268168),(1528,11806488200064071442464),(1529,123615875086324775648419849),(1530,108203214796074646000820303),(1531,9371765736939972976680),(1532,1013431975908974737),(1533,127008023060646),(1534,38387896264742958868455449),(1535,7181353014),(1536,3615958195350012239892),(1537,1711473419705221227),(1538,3911061037592707383300),(1539,8486470657788112715910),(1540,1657386792661680169),(1541,123709957873821),(1542,235851083227156),(1543,13134590746617285255204),(1544,8486502191234996043975),(1545,1400652473152479257),(1546,1878060425221562436),(1547,1603340847951962185),(1548,10330573015638421454853),(1549,314468810017979600958149599278),(1550,556755289949528426602856127592919176757254),(1551,72845197002109745213046920),(1553,4686004481607575781417),(1554,38387564200831634563891241),(1555,1720506464261365878),(1556,1391669466039394340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d061548aab0c6d 0x2d7c24584030d21 0x60405e89e50baa 0x67455589db002a) (w 0x1d0432f84f309b6 0x4d41d4839f0746 0xea41cf83a31612 0xe8c1d489b3026a)) (q (w 0x28aa00ac135073e 0x2f4164814f02d2 0x197c34886370892 0x12c03c8077054e) (w 0xcf400a8611072a 0x26cc07687f5067e 0x4d41cf83a30752 0x2e5447740158d12))) (q (q (w 0xb4308474186aa 0x129c13f89288ea7 0x216c109882b1636 0xaa4565427f8686) (w 0x2aac3a944a7817a 0xe8c07687f50756 0x136409a83a9073e 0x129c56c475d802a)) (q (w 0xd0c26c86950cd2 0x13643ae89db0ea6 0x111c20586890756 0x3b43fa84f3002a) (w 0x4d41d483a3073e 0x3b61698a8e802b 0x2aca09ac5030565 0x59c448439f88c2)))) (q (q (q (w 0xea60b288908747 0xeae4ea80090029 0x7e1fa801f0026 0x12141e7848b08c6) (w 0x23e032808e894f 0x112420585930cc5 0x112405e88348ea7 0x1da655588148ebb)) (q (w 0xc9a3fac36b14a5 0x278241ac24b02ce 0x13ba423c3f107fa 0x13be02a804f0ac2) (w 0x2592448c94f03b9 0x9bc4704899836a 0x6d41ac8a1491c3 0x934357494b8aca))) (q (q (w 0x6f42d3811a929f 0x15444b545a7809e 0x1694354828112cb 0x13cc550866b0cce) (w 0x13041ec843a9367 0x28ae02e8a3687b3 0x28b602780330235 0x29324f6c0f513d9)) (q (w 0xdcc4ab4045808a 0x28de246828492af 0x1961b880650725 0x28da547c3c11691) (w 0x118421f4a37833a 0x2bb61f7848095b3 0x123411481b5113d 0xfb4528489f89a2))))) (q (q (q (q (w 0x227c1a38ac087db 0xd1e2b1826f0f2e 0x2b8241dc2dd1075 0x26f43c8489f82ce) (w 0x13ee27d879e95c3 0x22207c44b081d 0x1fd2131c26306d2 0x1304302839d07a2)) (q (w 0x138c4d683008c0b 0x201a271c0d3103e 0xfec419479f85be 0x5144d6c4850916) (w 0xfc456e4af982ea 0x14045664afb87fa 0x101c0c1848a9657 0x25e11b8096971b))) (q (q (w 0x1c2211bc17d0e11 0x1b1a5cac3fb1306 0x246c57d84470d26 0x8dc253848b0f1a) (w 0x2eb63cc886b09e6 0x1e2c47b855115bd 0x2e545d64c2189e6 0x11b456e878f0f36)) (q (w 0x2e563cd846308d2 0x142416182cb10fd 0x261416f88a70ffe 0x21ac5f384db049a) (w 0x22dc2af84f30ace 0x2e5422987950f12 0xe8e12583a290d7 0x2b74230878f17ce)))) (q (q (q (w 0x2e5424583cf07f6 0x2be439382ab0ed6 0x21ac3cc8b8d0d8e 0x2b94437889e916f) (w 0x114c17888b7112a 0x1c9c155876b172a 0x1e645c686c715f2 0x21ae08488b910d6)) (q (w 0x8de43582370909 0x28e455983a706f1 0x1bf4377486b8876 0x182c33882b0912b) (w 0x18b631689148563 0x22de24684d70972 0x2be61f783fb15b9 0x1214245846115f5))) (q (q (w 0x1c245cac17f171b 0x1ba45d6c7470d8e 0x2ba25f3c787046e 0x11a44354c2b88d6) (w 0x46c3e68388985b 0x232c2db844d1236 0x5a41be83250c2e 0x1ba45ca86c700b2)) (q (w 0x30ac39382e5046e 0xf84509887e8b6f 0x246c2c0810f0c2e 0x1e142af80cb089a) (w 0x91c11f876b0546 0xdf43ca87890496 0x8dc374805902d2 0x30ac39385b705ca)))))) (q (q (q (q (q (w 0x30b43cd8b950d8e 0x1e1c1be8be70f32 0x122c2308af8848f 0x91c38443e1890a) (w 0x1606226811a848f 0x16de384818107c1 0x16f42c04617848e 0x20640b180cb0d76)) (q (w 0x11a4235879b0e4e 0x2e5460586c708a6 0x8dc374805d0e12 0x1f360c384848b03) (w 0x1f342318afb0915 0x58c08747cd830e 0x1f343634a1387ca 0x277439380cd1426))) (q (q (w 0x1134582879909b2 0x8dc374805d0686 0x1c240bf848a8f9b 0x2e225f3c7470d8e) (w 0x2f9c1ee8a330c52 0xdf427987cd0f0e 0x1134582879909b2 0x1f360e782370dd2)) (q (w 0x2eb43c285810f0d 0x1e643e6878f137a 0x160611b86e9160a 0x643c782a7048d) (w 0x1e5426c85810ed6 0xaea123cb050f32 0x11a421d836906da 0xdb4295860486d3)))) (q (q (q (w 0x59446445818f1a 0x232660587088f9b 0x1a4c36381871719 0x1ba41be891b089a) (w 0x160427982a70ed6 0x2322519c2370aee 0x156c26a84a108a6 0x29da464c76b0f26)) (q (w 0x1e34123843b1566 0x2c92123c5a308d2 0xb4c393879300fe 0x1ba42c589dd0666) (w 0x26f43c28469046e 0xa9c3b585a30a02 0x16dc3cc407f848e 0x26b2123c2a71192))) (q (q (w 0x6d40b6872702f2 0x5b63b5840b1326 0x1c9c2d1c1790909 0x12842dbc45308b2) (w 0x1dac268855b0f32 0x1e4c123878f054e 0x1e4c32282a702da 0x5b6123878f046e)) (q (w 0x226c32b837f1095 0x91e24686a10d4e 0x13cc1bfc4cd1415 0x232611b87908943) (w 0x129c0a18027069d 0x2b7457d80870772 0x9b427e858b08c6 0x2a543148534804f))))) (q (q (q (q (w 0x129c3c6891b07ca 0x148401382610d8e 0x14ac15486e90a02 0x13cc153876b09b6) (w 0x16240c083310472 0x58c21740278f22 0x114c23883530e4e 0x1b1c2c684cb00ae)) (q (w 0x9c12c8523121e 0x34c153876b0662 0x264c3c782a90dd2 0x1622013c7910302) (w 0x1d1401382cf0a46 0x96613a8b3a804f 0x67c41189ef132a 0x2ca444888250b66))) (q (q (w 0x1594127805702c6 0x9644f7424f81a6 0x1a7c50b4259851a 0x265412c8555033e) (w 0x966069856513de 0x17405284030f19 0x7441da42618096 0x208c14689ef04b2)) (q (w 0x4642da85b30426 0x21413081430162 0x1c9c101824f0d8e 0xca419583030422) (w 0x1d143ca878905a6 0xaa437480d30aca 0x136c0c089930f1e 0x1e4427982a70ed6)))) (q (q (q (w 0x2a04253878c83a3 0x6040e880270f26 0x1dac4c9878f0f22 0x14ac15486e9054e) (w 0x1e4a013c2a90c8a 0x1e3454081d1960a 0x264c3c7818110f2 0xaa437482a70ed6)) (q (w 0x9e3c880270f32 0x9e013807f0f21 0x6426c84cf1799 0x9c384407f8f2a) (w 0x1aec15886b4804f 0x244a108c55f0af6 0x93e16782d10a36 0x159c3a2896b0f32))) (q (q (w 0x9c3cd879102da 0x77a12cc32d057e 0x12626084c30092 0x296c28082590662) (w 0x238c169882b0d72 0x34c40d87b50ca2 0x1c240c082a11326 0x5b411b86e90892)) (q (w 0x9c3cd855d0f22 0x1e34491861683bf 0xa9c150833304b3 0x9c3cd879102da) (w 0x984519879884c3 0x9c3cd879102da 0x1e3c2db81de82db 0x1e44013879b02da))))))) (q (q (q (q (q (q (w 0x5b61ad8bb6804f 0x165a04bc3db012d 0x2072027c055009e 0xb7c51e4055879a) (w 0x98620189f083bf 0x1a0a136ca0f0f25 0x1bc427982b1982a 0x133442542cf899e)) (q (w 0x2b72168c55b0dfa 0x18d2194c46108ce 0x5fc204432b809e 0xed62c28481090a) (w 0xee6109882b1251 0x13cc26c85310d06 0x102611a852687b7 0x140c26682b10a65))) (q (q (w 0x13cc2cf8b1a8563 0x132e109885b0686 0xf9c1b2861d0c7d 0xc8c01b83bb04a2) (w 0x1bf425b82d110f6 0x12342ad8503099a 0x2d32168c4f30ace 0x296c2bd84550bda)) (q (w 0x159c2ae85f5107e 0x23e1fc808e86cb 0xeee06180c90b2d 0x107c2ab85530509) (w 0x13f600a863a87f3 0x146e3e6816512d1 0x1cd2291c9c113a1 0x21b20b3c6d502ce)))) (q (q (q (w 0x306a293c8ef118a 0x186c35c831f1772 0x14ce2b3865911c6 0x1ac40ef852f0031) (w 0x1ab4350860b107e 0x14be2b387ff12d6 0xa4a29ac40717f1 0x15d22c2c291172e)) (q (w 0x1626165831f040e 0xa322cfc74d083d 0x102c069844912fe 0x187623a883c8b6f) (w 0x277a174c55f05d1 0x15845fa46298aca 0xdce1b983d88c77 0x1c8a1ecc4d7081d))) (q (q (w 0x134c09a440f889a 0x8161378204826b 0x1fd234fc16f1371 0x135c5154723873a) (w 0x1ed62688a368e9b 0x27223fac24b1435 0x158c502481d8aba 0x20f62b18a18904b)) (q (w 0x252a2e3c24b0b8d 0x133c123487b89ae 0x22462b08a14848f 0x169a477c0591425) (w 0x17427740cf819e 0x17e214805e89df 0x2214c5650b95 0x274c3d540018ac2))))) (q (q (q (q (w 0x2e6a2d3c4eb09d2 0x300a2e5cba502e6 0x283401a490f89ca 0x252e5e08a5a9247) (w 0xe6a4b4c2cb13d1 0x34c59e827916ea 0x7b453a80d1018e 0x2cf41cd84e509d6)) (q (w 0x9e6456820e83db 0x532456c2290ff5 0x75a4bfc29910de 0x21c047499393fe) (w 0x6c00b8284811f 0x82c46b81d91582 0x674246826f036a 0xf0411082e6802f))) (q (q (w 0x1c4458b82930862 0x15941378823103e 0x6d454749ad81a6 0x18a414987110862) (w 0x102c2d98823103e 0x9bc06985650892 0x6d41e08b209373 0x207c14987110862)) (q (w 0x159420587c71046 0x1fa44dc804d04de 0x272622480bd01a6 0x2f44e485f51219) (w 0x2a3c21849c984de 0x274606985650e22 0xb24e9c9c90f19 0x2a1438849df8962)))) (q (q (q (w 0x12be2b284b1095e 0x12124f4c9d30ee9 0x6d447449ef88d6 0x213432d48e98416) (w 0x304421d484d8816 0x102c2238b1a93e3 0x281626e8b1c93ff 0x220c48680b90409)) (q (w 0x181c339894d0c06 0x2382102c2930173 0x20c420748e18896 0xf62418c40b0cb6) (w 0x256246dc40b11b6 0x15ac600864d0aaa 0x11342b5c0bd033a 0x8e049802292b3))) (q (q (w 0x282e20081770915 0x223a506c4490b1d 0x98a444c8890aaa 0x74c4924a138266) (w 0x19642de85a50232 0x34c05e881b1052 0x206e13785650816 0x2b02414c3771499)) (q (w 0x11dc2c54a158692 0x2f406683c488ef 0x286e42d89fe9433 0x14341ab862d1095) (w 0x1e3a316c55b09ba 0x2fcc08e4a2b92b2 0x10044514a33822e 0x85c1db84fe9147)))))) (q (q (q (q (q (w 0x2d745378a5a842f 0xb8c16c882b107e 0x302445386830d02 0xede2ae856709b6) (w 0xb0c16c8aa516c9 0x130c0d581d6914f 0x1a1c3c98c090a02 0x1ab435481930bba)) (q (w 0x136c47f81990596 0xdc452441d78ace 0x1cfc11b86e88d53 0x14e434288cb0f22) (w 0x1a22342c4f309b6 0x20c042821917a2 0x4fc0a183c90056 0xafc16182cb0b2e))) (q (q (w 0x165405a86350736 0x20ac26589290162 0x1e243ca87450426 0x4fe22684f309b6) (w 0x22cc48a89a71811 0x136c2ea86270d06 0x4fa0a1c44d049a 0x50c265893f02fe)) (q (w 0x1b1c11b86e9089a 0x1a141ef83e50f22 0x93426d878d1236 0x26144a383b6827f) (w 0x1e6c2c084530f1e 0x1e243ca84a70906 0x93427984db0a56 0x29120a1c13f06fa)))) (q (q (q (w 0x21fc5db83bb035e 0xf8c02b839b0c6a 0x5840bf85cb0d8e 0x67c3c8841f0286) (w 0x15342a982c30596 0x127c4948ba90a8e 0xf7412687890f2a 0x20ac279885b0dd2)) (q (w 0x30220cfc4db0426 0x146c52286870a2a 0x15c17e83bb0b72 0x1e240b983e70e4e) (w 0x4fc1be824d09b6 0x171a0d7c1610f26 0x3343cd842f01da 0x5fc39386c70752))) (q (q (w 0x1e3c374816102e6 0x50a1d4c04b06a6 0x75c45381438aba 0xea4253879b0ace) (w 0x1e3c3c883910732 0x14ac0cf83411526 0x13cc1ee813f049a 0x1e441b48580833f)) (q (w 0xea61be852b0c8a 0x5a44b48ba70f35 0x18fc0d783e7094e 0x1e442f685e10cfe) (w 0x14ac3c487950c6a 0x175450b861506fa 0x1a0c60483bf09b6 0xea43748709033e))))) (q (q (q (q (w 0x23241268793027e 0x6be17e82d6833f 0x102c17ec55d045d 0x16045f8878f10fe) (w 0x6bc393844f0f36 0xc9419382c30596 0x6be12687890f2a 0x75c45381430f1d)) (q (w 0x1e6c2c084030ace 0x5840b484a70d8e 0xea43848791035e 0x207c41f88c90dd2) (w 0x1a34340861b0b7a 0x4fc1be819f0a72 0x13cc26d852b049a 0x9c3c3413f8f26))) (q (q (w 0x11c4393413f827e 0x50e0b08165090a 0xc9c0cfc2c310fd 0xea65b8887e835f) (w 0x6be0d786151056 0xede28381b1096d 0x13cc3c48795035d 0x15841db863b049a)) (q (w 0x136c09f848d0f1e 0x2d341e085ec835f 0x1bbc53e855b1846 0x4fc3c4879503ae) (w 0x141c1d441d7849a 0x2a8460481990a0a 0x226c109882b0d02 0xea612684f30cde)))) (q (q (q (w 0x664183830d11a1 0x1e440a181af0406 0x73c156874515c2 0x9341d481d70f36) (w 0x4fc27988c90dd2 0x9c3c387950f12 0xd6448d8934827f 0xdf424689bd0f1e)) (q (w 0x2d405d87d88287 0x236c0ccc4f9116e 0x1e4c3a781430ac2 0x1e544de878f160a) (w 0x246c02e84dd0f12 0x4fc3cc844d06fa 0x9c08481cf055a 0x236c0cc89348287))) (q (q (w 0xdf43c487951236 0x1584246805d09ba 0x12a41be844b0e9e 0x13e40d8887e8333) (w 0x17426e8935116e 0x43a0d7c44d091a 0x5941258a2507d2 0x11ac06087270a36)) (q (w 0x6bc1a9843b0882 0x1e3c48d844d0c5a 0x1e243ca855b0332 0x4fc02e84dd06fa) (w 0x50c3cd80270f0e 0x22cc1218bc68333 0x17426e86bb0bba 0x30342ed8242835f)))))))) (q (q (q (q (q (q (q (w 0x15ec5db82e310fe 0x14040d581af0736 0x17426e84c1098e 0x1e541ad83530ace) (w 0x7b20d7c7930f12 0x207c47e84330176 0x189c312885b1056 0x246c3c481af122a)) (q (w 0x1574226840b06fa 0x2454410842c835f 0x15740d7835508aa 0x113430b878f0816) (w 0x50c3cd81991236 0x4fc3cc80270f0e 0x1e6a0a1c4dd06fa 0x10cc229855d1472))) (q (q (w 0x159c0ef41998602 0x13140d7c79b0a02 0x1acc21983530992 0x75e01387870ca2) (w 0x129432c85731515 0xd540d385550866 0x7a416d89fd0b0a 0x2bdc2e485cf0736)) (q (w 0x2d405d82f7176e 0x1e243ca891b11fa 0x9c3c3844b06fa 0x1e142b280bb81a6) (w 0x69e32c860b0952 0x99c2a08a09035d 0x5a43638791080e 0x16f435c81a7145a)))) (q (q (q (w 0x9c3c3865911c6 0x6ac0eb821310b6 0x112c3c2856501a6 0x1aec30580ba834f) (w 0x1e6c280856703be 0x2c541a984c9098a 0x9c3c381a70866 0x75c109885b0952)) (q (w 0x1e142b280d30356 0x73c15640bb8896 0x6be0138109034f 0x75e161827515bd) (w 0x46c01780310b6d 0x259a018c56501a6 0x207c1468291006e 0x159401885b31046))) (q (q (w 0x12c400c403181a6 0x10cc2f185cd0382 0x2d0c19285570482 0x207c30c828d0522) (w 0x1e542d985bb1046 0x1e1c2b281d70ed6 0xd640e041ed804e 0x178c2d585cd00c2)) (q (w 0x2c2a101c2510482 0x208c57589950782 0x1e2410183250c26 0x306408d856503ae) (w 0x6bc3ca803103da 0x1e1c165878501a6 0x259c1484203804e 0xb6e2b28823103e))))) (q (q (q (q (w 0x7043e888e51329 0x16ac2e6859700c2 0xc9412882410bc6 0x1e2410182db0c26) (w 0x306408d856503ae 0x6bc3ca803103da 0x1e1c165878501a6 0xbdc2f34061804e)) (q (w 0xb2c03089890482 0x45c2b281d70f12 0x6bc3ca803103da 0x9c3c3878501a6) (w 0xb6c1e0839a80c3 0xc843098c1d15d6 0x1e243ca803100c2 0x159406980270f0e))) (q (q (w 0x20bc5a540318f0a 0x208c41f828d1772 0x191401840618ace 0x10ca018c1090842) (w 0x102c22485a10a66 0xd4c0e0c56501a6 0x1e5403b8403072e 0x6bc3b587850f12)) (q (w 0xc40b486c70f22 0x4620f6c0270f0e 0x7041c0839b02da 0x112c2d084550032) (w 0x1e243ca81ed0f1a 0x6bc3b5878501a6 0xc401387870636 0x1fc3c6416d8b66)))) (q (q (q (w 0x102c58a407f84c2 0x1e3440f80610c8a 0x1fc3cd81ed02da 0x1e5416182cb0636) (w 0x159406981090842 0x1e440d7876b0f0a 0x59439381690d8e 0x14bc01387870062)) (q (w 0x6bc3b5879501a6 0x1863c280270f0e 0x1dac030807f0f35 0x5a43638791035e) (w 0x1e1c01881650e4e 0xa8c3b54031804e 0x8dc3748031027e 0xa8c14b87848063))) (q (q (w 0xc416980270f0e 0x18609f876a8063 0x8dc32240318062 0x1aec0ef407f8842) (w 0xa342db860b095a 0x1594069840b095e 0x2edc606413f85be 0x17b433c84e106b6)) (q (w 0x2d220b6c6090736 0x5b414680370176 0x102c3cc81cf0f12 0x168422a82df01a6) (w 0x1e142b3813f0f26 0x9c3c387950032 0x77c13a8b348177 0x1ae42c482910736)))))) (q (q (q (q (q (w 0x238c30986a10c16 0x66416d85b70cb2 0x115409f87930176 0x1e242b385a105be) (w 0x102c018879900fe 0x9c3c387950032 0x159411b86e901a6 0xc45e540bb8f0a)) (q (w 0x144a09fc0bb0f36 0x178c2f3859705ee 0x9dc13a828b0b12 0x6f40dd84ab0be6) (w 0x12f20b6c82b10b6 0xb4c2aa87271656 0x666146829314e2 0x5b42a881290521))) (q (q (w 0x19cc09f87930332 0x195430d860b0b7a 0x1e2438886590ca2 0x1e5400c840b00fe) (w 0x1ba406980270f0e 0x1e6c3c28565046e 0x79454c41298176 0x1d3c200887113e6)) (q (w 0xd4c01887990952 0x4a4018879903a2 0x2ee15180bb0f36 0x1d0c0ae8a8311ed) (w 0x159c0b4824b0b8e 0x4a616c82c30aba 0x2d9209fc26504b9 0x1504278850114ae)))) (q (q (q (w 0x1b1c203813f0a86 0xabc16182d90252 0x8dc37487890e8a 0x1dac03f80310f32) (w 0x9c3c385670176 0x2c143cd81430aba 0xc43cc82370dd2 0x22a2094c0bb0ed6)) (q (w 0x172c39388330116 0x2a9c04c80c1127e 0x16f42d7896f031e 0x1b1c31781690496) (w 0x101c1fd8af91422 0x1d3c374805d07ba 0x22e3c984d706fa 0x2660668951154d))) (q (q (w 0x172c40f8b81090d 0x2641ec88db0c4a 0x1e1c205808b1236 0x1ba402e807f004e) (w 0x1d3c05d876b046e 0x4a43c9856106fa 0x2df202ec0310f32 0x19642de848b1652)) (q (w 0x120422987090862 0x1e4c3938561019a 0x100403f8b051322 0xab4205876b0dd2) (w 0x1e6401382370176 0x22e02e878d0062 0x20743938a9f0e11 0x102c045879b0ace))))) (q (q (q (q (w 0x1fc02e878d0802 0x9c3c380310f32 0x1e3a018c2370dd2 0x49a02ec03104b2) (w 0x2d744fe85e70b82 0x20ac19289c30292 0x1acc30d860b0b86 0x2b9406581d70d76)) (q (w 0x1c9c2b382e50abe 0x114c234846b0f36 0x1e541f0848102c2 0x8dc37480270f0e) (w 0xc43c782a30f0a 0x1e2a045c05d00ff 0x227c19086c7172a 0x1e1c0b280310f1e))) (q (q (w 0x26611b86e9004e 0x15f4280855b04d9 0x264309883f0afe 0x114c235872705ca) (w 0x1e1c2b380310f1e 0x26f43cd8481004e 0x1fc3b5808b055a 0xc43c78237004e)) (q (w 0x11440a58aba80ff 0xf8456c839f0546 0xfec57c805d0652 0x1e3c11b807f0802) (w 0x2eb43c3405d8062 0x1e3c11b86e9004e 0x1fe02e87990062 0x30841288b950d8d)))) (q (q (q (w 0x16042af8793115e 0xda416e80cb0f36 0x1fc3c682a30f0a 0x1ba4013878702ca) (w 0x1e64018878f046e 0x1ffc3cd408b80ba 0x1e2c151878506d2 0x5dc363825102e6)) (q (w 0xc43c7846b090a 0x9c3c3808b0e4e 0x1e32013c05d0f32 0x1e64030802700fe) (w 0x1cc1a5402780ba 0x9e01387908063 0xaea02ec08512e1 0xf5c0214061874a))) (q (q (w 0x182c2ee89928087 0x3143ee4073835a 0xd6117803480ff 0x1124045c9a91035) (w 0x1bfc01382a10f5e 0x26615387810552 0xbe41b682a11499 0x11845b740bb854e)) (q (w 0x1fdc53d84850916 0x1ed204cc7eb0132 0x316137890d142a 0x952093c47d10a9) (w 0x264400412980ae 0x4fe2b388b48133 0x4a20a1c1b50409 0x13941038025051e))))))) (q (q (q (q (q (q (w 0x82c05c801703b2 0x6742688813043a 0x4a60da826f0ab6 0x1ec40a4c0bd0189) (w 0x9bc05c8b008297 0x5b6196824e82bb 0xbd42b780730c19 0xa4c56080db0f2e)) (q (w 0x263c41284f9017e 0x12342688813018a 0x9bc205819d036a 0x210c37b41998aca) (w 0x2f406287fa835b 0x21e44018779160a 0xa9c3ba41af854e 0x2f458287e7018a))) (q (q (w 0x2640d681af0fda 0x1e8a0d7c2a9004e 0x21e43d341bd8542 0x6bc0de81c18542) (w 0x70404c41af8132 0x4a419987fa8383 0x50a0e8c779062a 0x75e069877904de)) (q (w 0x11241a985931219 0xbe452680bd0816 0x7443f781d70ff6 0x21e43bc855f04de) (w 0x6b415382a10382 0x6bc15480270132 0x70415389e88383 0x74604c82a9035a)))) (q (q (q (w 0x208c28589ef0e61 0x1f8c05e890d0bea 0x9bc153877503a2 0xaa40138099035a) (w 0x6f40e087e5035e 0x6043f240998382 0x1ec20d6c0990e26 0x169c5b389b908b2)) (q (w 0x11241e281170b6a 0x26fc0b080bd0816 0x1ccc0b88714835f 0x2c143fc41718a16) (w 0x31441187f102e2 0x9bc49c80bd0bea 0x26e20b8c7a51302 0x9bc2058a5916ea))) (q (q (w 0x6f652c85b30aca 0x5c604c817102c2 0x7063d381810e15 0x29020b8c09902e2) (w 0x1b5c2fe80cb00ae 0x5e40c3890d0e6e 0x9bc0b087fb017a 0x2a640938734830f)) (q (w 0x2e4278814b1442 0x9bc18a88130252 0xcbc0c38563036a 0x6b40b881c10666) (w 0xa8404c8a970132 0x60437b40b9854e 0xaa404c80b90dbe 0x60438e40b9804e))))) (q (q (q (q (w 0x26605c80991002 0x49e13785630285 0x17ca0a1c4651259 0x20620a5c7dd081a) (w 0x10fa0b8c50b119a 0xdb4528418788e6 0x70605e8026835b 0xa1a0e8c4611579)) (q (w 0x1a8c53a41d78412 0x1242a041ed8d5e 0x57e023815e8407 0x15d2102c2c10869) (w 0x2f42b382870bf2 0x81e3db87ed0592 0x162a104c55114e9 0x17e453a420b88c6))) (q (q (w 0x8de1d186bc843b 0x107a127c2a30f4d 0x1e8c5cc891d089a 0x112c4a08bc484ab) (w 0x1b240bb89a484b3 0x1ab4394861b029e 0x13cc2b389f717fa 0x1e7401382c90f5e)) (q (w 0x976151824f054e 0x5840bf897d038d 0x1c2c22784a7109e 0xda43d28b990892) (w 0x9c164825d0f62 0xa9c3ce87af049e 0x9765b981090546 0x122c4d183fd1721)))) (q (q (q (w 0x1c2c3d2817f12ae 0x1eac3a386c9005a 0x9743d18b7309b2 0x1ebc153879d049e) (w 0xff4245424f8546 0x22e4555879c84bb 0x1b22136c1090552 0x17540c08b5f134a)) (q (w 0x279415687a30e16 0x136c0ce8959017a 0x1db413686eb09e6 0x93c3d780270f4e) (w 0x9de555802684db 0xa2e15282a10dd9 0x224c33386ab1251 0xa94373428d8c92))) (q (q (w 0x9c136824f1556 0xa0a147c26d0516 0xb242ab854f043a 0x11341468b1a852f) (w 0xa3627984d90686 0x1aac104c2090505 0xb2432688930b4a 0x1ddc2dd8a0c855f)) (q (w 0x26441b485fd0e4a 0x27dc2a887830506 0xa5c146877514ea 0x2aac16480bd09e6) (w 0x114c117892285b3 0x113c241878305b7 0x2f42248a0d0e4a 0xdb41b4860485c7)))))) (q (q (q (q (q (w 0x100c171877705eb 0xa0c362854b02fe 0x169440f883f029e 0x1ab4350861b0b7a) (w 0xa5c146877505b2 0x13cc16484a9017a 0x25cc00a42d99556 0x100c1b686a914a2)) (q (w 0xbde15087b685c7 0xe64025804d11f5 0x136c05e83f90682 0xb8c3dc8449033a) (w 0xa843df86cb0806 0x16d42ea8b5f05ee 0x6744ac85f713ca 0x2f413684a909b6))) (q (q (w 0xc06150876e85c7 0x13cc16c82c505c6 0xb8e147824f04da 0xb6417186a50601) (w 0x9c147824f04da 0xb66555870c851f 0xa3c01387070542 0x14f2147c26d049e)) (q (w 0x25643db42e387fa 0x256415286fe8603 0xc1e3c080270fd6 0x114c1a9855d0859) (w 0x9842418391102a 0x1b6c39d817f0806 0x16ec0c78a0d0e3a 0x17d42fe8341103e)))) (q (q (q (w 0x2e8c22482870b3e 0x67420582a50dfe 0x9c15087c30592 0xc3417a87f6861b) (w 0x93c1478781060e 0x256404c428f84da 0xa3c40042f58f86 0xc364ac8712860f)) (q (w 0x222218dc9590e61 0x1812192cc010aa6 0x2aac3dd43299156 0x1de41508027065b) (w 0x93c136828f060e 0x1014528867c849f 0x18544bd86d5149e 0x25cc16482871106))) (q (q (w 0x256405e87e506da 0xa9437b426d833a 0x1e9c127826d051f 0x2f4439897a84db) (w 0x1b54164828f060f 0x1e9a197c7e5080a 0x12fc3b1434b851e 0x2ed410b80850a7e)) (q (w 0x5bc3ad89e3014a 0x28417e8634814b 0x2ed405387630b2e 0x1ff43e7875b067e) (w 0x157401a40a78816 0x1d8c34f80a108a6 0x298440140358952 0x3040ab84330aba))))) (q (q (q (q (w 0x29c041809f006a 0xe4c1a980a504ca 0x102c3fe87a70eb6 0x5bc3f2824f00ca) (w 0x83411081ee806b 0x28942b38aef03aa 0x20424b8b3f14ea 0x16442e785ad0386)) (q (w 0x12c08c80c70b36 0x28340268735006a 0x20fc4a685bb0d5a 0x1c5c1a08349103e) (w 0x17d42fd85fd0b4a 0xc1c143859f0daa 0xb241a580bd0892 0x1ff43e784a90816))) (q (q (w 0x9b43f7832f039e 0xd612787a7033a 0x6242ae822f0735 0x1acc5828b831006) (w 0x167c34b86270ca2 0x102c22383430592 0x13740ce87fd0f9e 0x93c13687ef006a)) (q (w 0x2e44ac828e806b 0x93c29580350f76 0xa8c3bc40358f4e 0xd601387a7006a) (w 0x1bb2032c30d0dbd 0x2240aa40818602 0x50c0b9800913b2 0x22603280268107)))) (q (q (q (w 0x27e3f189590de9 0x4040b981c5098d 0xa9414e8003000a 0x268c4ec80088143) (w 0xc9c08d8b86814b 0xe1a053c61b0b7a 0x46e37984dd0686 0x28a418382e50d81)) (q (w 0x29c317811b017a 0x4dc01481950eaa 0xd3400484510272 0x1f424083dd07f6) (w 0x29e4052816102fe 0x3ec263837306a6 0x30404082c90142 0xa941278027039e))) (q (q (w 0x402050c29d0542 0x1420081ad153e 0xb942eb40a78006 0x113435e86e109ba) (w 0x1bcc18386d08237 0x4dc01481950236 0xd3400484510272 0x5fc03e848107f6)) (q (w 0xddc05280fb02c2 0x130c263851914f2 0x29c04080a10592 0x93c01381cf0006) (w 0xa614e82a1054a 0xc1c0e384491301 0x1afc0e7824b02d2 0x2e9438682c90dbe))))))))) (q (q (q (q (q (q (q (q (w 0x282c15082a5004e 0x22420081ad0202 0x30412782a50052 0x2e2014c003000a) (w 0x14ac37582ad12b2 0x121203ec027039e 0x1f408f887914f2 0xc1278029149a)) (q (w 0x29c3834029839e 0x28a2044c00306ee 0x1c9458782e502ca 0x146404480fb06da) (w 0x2f416484c3098e 0xa8c14e86e70ede 0x9c06082a50542 0x1c2a044c24f0052))) (q (q (w 0x41407f846b15d2 0xa4044876d0556 0x93a014c003000a 0x1e0a044c029028e) (w 0x93c050cb050546 0x1c02052c0890052 0x1c7a082c7ed12b2 0x1c044ac87ed014e)) (q (w 0x2940138b05054a 0xa612780290112 0xb24044c9f90b1d 0x2f44ac80990f8a) (w 0x1fe4380873d0892 0x27b407180f7033a 0xa429580a1160a 0x1e0a052c24f004e)))) (q (q (q (w 0x29411640a7820a 0x1db2052c24f0952 0x167a03ec2a700fa 0xb24157802d0932) (w 0x9c5cc8255055a 0x1bac224840b0f56 0x1c2a071c79d123a 0x38c20080f7953e)) (q (w 0x1e94081807d049e 0x952081c035049e 0x216c2088453157a 0x59430a8a29128a) (w 0xb243948773029a 0x1f4320879d01e6 0x40c1ba80271732 0x15dc01480c10dd6))) (q (q (w 0x40e01a824f014a 0x20a453c83ef0911 0x11c19f887901ca 0x40c155811f008a) (w 0xd4014824f0e92 0x11c55e8376808b 0x4040a8848a8207 0x16f408986e08203)) (q (w 0x23dc5d286ad05ca 0x1c343c584f114ea 0x1ec04d817f1532 0xd440b083990096) (w 0x3c423f83a10916 0xddc20081030202 0xa9401385770182 0x159c02382a30542))))) (q (q (q (q (w 0x197c4ac863281e3 0x3c407a836d0c22 0x131c26180470a32 0x93c01380a50052) (w 0xa614e82a3054a 0x112023c0810edd 0x29a014c0350052 0x152c2a8862316b6)) (q (w 0x163c12c82830e4a 0x18542da86b30b4a 0x2c3c4ff8a270c9a 0x1ddc3be87710eea) (w 0x29a022c2c9017a 0x2961278027160a 0xd9436885011659 0xa1c18384f109f2))) (q (q (w 0x6743f487c7040e 0x27c052857712b2 0x11c05e82c9008a 0x93c01a8027054a) (w 0x22c2022c2a30542 0x18543568a7509e2 0x159c20088830b4a 0x2a7c383409f8592)) (q (w 0x26044bf8725014b 0x27c0e08287033a 0x3c620080270592 0x5845ed84531431) (w 0xa542ae848b0902 0x93c200802701e2 0x1b740b08b9e81e3 0x16ec025818f023a)))) (q (q (q (w 0xa1c1a085fd0732 0x102c22482c90b3e 0x1fe43e2819d017a 0x100458280f10142) (w 0x93c01a8027008a 0x1c92022c2a30542 0x59442f40a18636 0x2f405380a101e3)) (q (w 0x219c02384530592 0x1144de8863087e 0xd40138029054a 0x28a022c2a30542) (w 0x150c1ba8097042e 0x8e437a84070a82 0xc7c14c81610d7a 0x18543598321106a))) (q (q (w 0xd0c01382c90d2e 0xb9415186e709ba 0x93c01a82a50dc2 0x8bc58140478516) (w 0x111c5c1859f012f 0x219c37a840b0aba 0x67437d85d9008e 0x1a5c35986510c4e)) (q (w 0xd0c26e828b0592 0xa415286e7004e 0x8da023c2a3006a 0x1bd424585cb02fe) (w 0x27c1438863174a 0x1c0402386f30802 0xa2c0ce82c9160a 0xa415280450dce)))))) (q (q (q (q (q (w 0xa8c1278035004e 0x25fc07b8728808b 0x218c01387a50592 0x264582879d0f62) (w 0xa4295837d0802 0x11e01a824f008a 0x3c2051c0e30f49 0x1ca421f82c908a6)) (q (w 0x9c5cc80a310ce 0x51c084807d0f3a 0x11c01a824f0052 0x2ab404b4047808a) (w 0x222434b86510d66 0x6741a184dd088e 0x1c2a03ec55d0816 0x1bac04bc4011306))) (q (q (w 0xd41278045008e 0x38e1fd89828147 0x1e944ab8ad91722 0x28c3d1807d0e16) (w 0x9c3ce87b10592 0xaac154876d160a 0x2b43d580470dd6 0x93c01a8029008a)) (q (w 0xd616480268053 0xd0c26e819d0649 0x16d41c08118808b 0x289c06980bd0ea6) (w 0xb401482ab0e02 0xb2440887ed088e 0x462023c2a70f8a 0x207c2dd89d10e96)))) (q (q (q (w 0x198c2fa85fd1046 0xb2420580d3017a 0xaac380807d8892 0xa425482a70f8a) (w 0x9c023837d1022 0x65c4d640478ff2 0x2b420788e10b66 0x34c224840b0512)) (q (w 0x2ce436e40a3817a 0x6f408c816100ae 0x114c05187ed1372 0x34c05e881b1006) (w 0x1fe440887010892 0xa40238783004e 0x4065ec802881ef 0x1da4081c17510f1))) (q (q (w 0xaa43e2883b0e7a 0x4042fa88231006 0x11c3c180270ff2 0x112080c0f70052) (w 0x1fe408087ed088e 0x40601380470f06 0xa413787970f05 0x1c8c0418814820b)) (q (w 0x19c5c980e11556 0x1cf415487c50286 0x4142fa88231076 0x1fe415487c50592) (w 0x19e0148783004e 0x20e3cb82c917c9 0x18d2070c02904de 0x17ec40f862b0e82))))) (q (q (q (q (w 0x1f2426e80e10bea 0x1fb422388371216 0x2c438f880300ce 0x9bc07b81090202) (w 0x102c0238783004e 0xa414480ad0ff2 0x38c4f040479022 0x5f440a89571346)) (q (w 0x17ec33388031752 0x1c7c04180470686 0x13740ce8959014e 0xa40e7826f0fda) (w 0xb2414b828c80cf 0x1c04041c0bd09e6 0x19c3c187ed0556 0x29c15387c4814f))) (q (q (w 0x1c7a053c0670f06 0x2e1436e8b9f02fe 0x11341648a270b6a 0xa9c38087c5017a) (w 0x29c40a88030556 0x19e3f680670f06 0x9a053c0cb11dd 0x32c089406780ce)) (q (w 0x28bc0b485bb0e7a 0x2f431c86dd0bfa 0x12c03480770cc6 0x29441cb82c90e02) (w 0xa9c5c987c50fae 0xa401388031476 0xccc023806706da 0x11c03380290512)))) (q (q (q (w 0x24345688ba8808f 0x742cd4067833a 0xa0c16386c301ba 0x237414987510502) (w 0xa24056860b0b4a 0x2d0200ec56504de 0xaa437a406992ee 0x38615586f481bb)) (q (w 0x185435986230851 0xa240568ae70c1a 0xb24205856504de 0x235a071c2df0ace) (w 0x38c248848f043a 0x1b82071c2c90ace 0x28e42298471084a 0x3dc071804681ef))) (q (q (w 0x1bec37686ff005a 0x9c0e784a90556 0x27c3b040f78052 0x1bcc1648b05008e) (w 0x9c13786ed0dfe 0x3dc22382ab0052 0xb207bc2a701c2 0x73c25480e381c6)) (q (w 0x2c1402380290ffa 0x1fbc3dd80271002 0x2b7a07bc2a701ee 0x40606d82dd02c2) (w 0x1e8422b835b1605 0xa240568425092a 0x404370410584de 0x1bcc2b2844f094e))))))) (q (q (q (q (q (q (w 0xaac37d802d09b2 0x38a080c52b0052 0x40402382df0466 0x73c25485650816) (w 0x9c164802904de 0x38c15586de81c7 0x38607b813d01c2 0x2192071c2df0795)) (q (w 0x2bc2070c1cf01c2 0x237c05b80bf0436 0x182c3ea831f0d62 0xd0c35d86b30c36) (w 0x2fec28086f303be 0xa2405684a90986 0x26a207bc2df039e 0x6ac45e88cf02c2))) (q (q (w 0xb242b382df01ee 0x9c13786f701c2 0xadc0a040f78052 0xc4c09780ab0762) (w 0x3fc1b48bd5076a 0x12042c58ab3087e 0x113c582843b0b0e 0x1b7c07b804708d2)) (q (w 0xc5407082890dee 0xf1c33d40ab8052 0x2ae15580aa81ef 0x2b2c47a81611345) (w 0x80c1b983fb0836 0xb7c13782890dee 0xaac01382c90052 0x1d82080c0e10156)))) (q (q (q (w 0x14040ef86bb0b4a 0x9bc16485670202 0x4060558029004e 0x1bfc164841b0795) (w 0x9c16f82ab0202 0x1b7a055c0290156 0xf6c1ee869b17f2 0xda423486f30686)) (q (w 0xb2453985010dee 0x11c1558b050dfe 0x2ae07080270156 0x13cc265841704fd) (w 0x2ac43240e189b2 0x1f245bd40ab839e 0x2cec4b688e700a2 0x17742d289cf127a))) (q (q (w 0x303c05b80bf0cd6 0xa2405684f300ce 0x13740ce834304de 0x2684495848a8203) (w 0x6044d181010dfe 0x2ec01386f30dbe 0xaa437d86e70dee 0x1bda08dc0ab0052)) (q (w 0x24f45e1411f8552 0x16940398629139e 0x1a54033866b0c16 0x9bc2798289015a) (w 0x11a033c565033a 0x50c37084a7057a 0x60424583f51596 0x29341b5852b0dbe))))) (q (q (q (q (w 0x2ac014828905f2 0x40403386f30832 0x1bec37a802709b6 0xc5401482a910ca) (w 0x3a039c11f0236 0x7244458519133e 0x1b840a1812b05fe 0x11c0c0816d04b6)) (q (w 0x1bfc2238b050dbe 0xa2415486e50dea 0x2641be80ab0052 0x47c08d8073004e) (w 0xa414482ac80e7 0x4ae58280468237 0x46e03980ab0235 0x1f0c36584f30d25))) (q (q (w 0x11944ed83fb07fa 0x111c242848b079e 0x4be0ba87b711da 0x121424584650a59) (w 0x1dbc0ba812f16c2 0x29bc5e98604825f 0x207c1a485e301ae 0x1a943258067059a)) (q (w 0x157c14480ad09b6 0x9c014840b008e 0x1f0c3dc876f0f7e 0x2a1c09787b880cf) (w 0xb7c17887bb0e56 0x187a097c029008e 0x18ac434413782ea 0x41c47684470caa)))) (q (q (q (w 0xfd41fe86cb0f6e 0x1ee42b284530ede 0x1ee406d848b08d2 0xa44ed848508d2) (w 0x2b1a083cb050f86 0x61408341398a42 0x4e410581370e56 0x1c94555873a8273)) (q (w 0xb74013858b08e2 0xb4c0148b050272 0x2c1413b88008273 0x4e409ec7bb0ef2) (w 0x2ac039811b025e 0x4e65828800825f 0x4f605580730279 0x1ffc03980350f75))) (q (q (w 0xa40558779049a 0x4f402380730f76 0x51e1378b548283 0xf1c33d823b10c1) (w 0x1aec0a8cae50af6 0x12a4013826f028e 0x1ff40978289015a 0xa42af80ab0ef2)) (q (w 0x11c03987bb0ace 0x1eec01a8141027a 0x6cc5e1413d80e6 0x1aec4fa81508283) (w 0x157c2b381470d5a 0xb241378289015a 0x2f7457a87ea82a3 0x151c2b287f706d2)))))) (q (q (q (q (q (w 0x55e55a871c82ab 0x11a423889b50fed 0x199c0aa829102ae 0x2f8c2fa85fb1046) (w 0xb241378289033a 0x4bc0a88047160a 0x46c09e84a90052 0x1c94305883a82ab)) (q (w 0x118423286bb0eee 0xfec229853d15ca 0x5f44c183cf090a 0x1e04582804710ea) (w 0x46c09e802902aa 0x234a0aac0270156 0x77c46f85090366 0x2a427288231106))) (q (q (w 0x7b430986150d76 0x9344a7814713d6 0x159c2af8289015a 0x2a616483cb04de) (w 0x265a0a3c1ff004d 0x1ac446f82811772 0x1a8430585a5107e 0xf2c05481470d5a)) (q (w 0x159c013826f0592 0xa2405684a90abe 0x2a609781550052 0x584214818b0eed) (w 0x7b447b86ad0482 0xb2414480ad12d6 0x2bca0a3c4f30efa 0xa0414182410066)))) (q (q (q (w 0xc7c5a188dd0522 0x2b430d860b0b4a 0xce164826f0512 0x122c1e7846305c5) (w 0x129a0abc183090a 0x1b14378877514fe 0x15a4019868d02ae 0x12a43be81470a8a)) (q (w 0x1a9401480270a56 0x2a402380270592 0x4f4055812f02aa 0x61424240338236) (w 0x11c3dc84690153 0x51e014855f0aca 0x118c23881070e55 0x41e0c280a908da))) (q (q (w 0x1cc019811b027a 0x20fc32541558156 0x1edc507806682af 0x14ac3df80290202) (w 0x14043b786a5058a 0x11c0ab857b1772 0x1dbc0a3812f02aa 0x46c09e80ab0066)) (q (w 0x7c4489406780e6 0x502024c0490392 0x237448689cf127a 0x2b430585a5004a) (w 0x960ce826f0512 0x1aec2c184530151 0x11c0248501004a 0xa2403387c3160a))))) (q (q (q (q (w 0x51c01487bf025e 0x4f405580330ede 0x11a012c0730236 0x4f40128567020e) (w 0x2ac03980330236 0xb7c0a84025804e 0x12646c8a748067 0x157c16f84f3027d)) (q (w 0x1ce5d58a5080cf 0xe52054c0d314cd 0x11fa055c3710c9e 0xeaa080c481153e) (w 0x972083c013001e 0x2b3c083411b82fe 0x4be0bf811b1346 0x189c1ef83c30705))) (q (q (w 0x13643c0413d8d06 0x23340ef413f97ba 0xa416f812a8283 0x51e4ac87788257) (w 0x1f920a8c2c111e9 0x5e44f74147828e 0x1ff403e87ba82ab 0x5b625481578fde)) (q (w 0x5d601380250052 0xa2415382f91499 0xd4405541838052 0x78c26340038006) (w 0xa240018a4d0157 0x11d407f41898052 0x240ba88630876 0x60c0c48a4b000a)))) (q (q (q (w 0xa242608a5307a2 0xdf401281090052 0xbc5a540038006 0x20e408c890d0442) (w 0x196430585bd0b4a 0x10cc4aa82cd058a 0x2f420584490ea6 0x1fbc3fe856501a6)) (q (w 0x161a9836d04de 0x12a40148025004e 0x12a40028002805f 0xe0128029004e) (w 0x165fd81e30759 0x3fe2b381410d61 0x941be816d004d 0xbc0c141418052))) (q (q (w 0xc0028141005f 0x12a419981568007 0x9c01280290512 0xe017800306fa) (w 0x238c53786b914b5 0x1d4c21982cd058a 0xca428083530432 0xa2405688450c0a)) (q (w 0x1594205802704de 0x94224802901a6 0x1629587bf008e 0x58458380ed104d) (w 0x2f42958005094e 0x112400180d30aca 0x1601380250052 0x11c15e8bdb0915)))))))) (q (q (q (q (q (w 0x143e18b050802 0x9401487b90892 0x18c401240058006 0xa401382df0592) (w 0x1fdc04f8662805f 0xb240128029005e 0x1fda017c003004e 0x11c582880d00fa)) (q (w 0x9401484a9005e 0x2b5a017c37d004e 0x1f420584eb09d2 0x3b62b2826f017a) (w 0xb4c16f898d008d 0x12a407641418052 0xb241be80250052 0xf2c0234157804e))) (q (q (w 0x1ccc369814104c2 0x220c30a8153029e 0xbc0ab80bd0cc6 0xa401380050592) (w 0x138a002c003004a 0x198c2fa882300be 0xbe224826f0ea6 0x1cc52580ab0665)) (q (w 0xa24002836d1476 0x1c52002c0030052 0x17e0c08a97035e 0x2d7c24584030da5) (w 0x136c27989e50baa 0x1ce3bb8981017a 0xafc55784090661 0x102c2248753108a)))) (q (q (q (w 0x122a055c0d304de 0x1ca0a0c143003e 0x11c2af805f0156 0x14ac05d8025004e) (w 0xdac1a9837d0132 0xa414482f9149a 0x17e0018005054e 0x2642958181094d)) (q (w 0x2524486407386fa 0x1c1c20584490aca 0x2a403981c10e2a 0x29341a9805f13ba) (w 0x1415380bb05f2 0x9c13782890006 0x122001c0250052 0x17ec2d286670d5a))) (q (q (w 0xa2002c2c90502 0x126012802716ae 0x1b4202fc0c10889 0x27942ea8b5f025e) (w 0x1dd45ee8919033a 0x1c4c04c82a70a56 0xc01280270fca 0x58c09f810e80e7)) (q (w 0x1b141ee83fb0196 0x46c24580a11286 0x2861a1844d13de 0x12405089570a79) (w 0xc01481811346 0x1c1a024c025004e 0xc0a38049061a 0x9c01280bd00e6))))) (q (q (w 0x3dc0ef4049854e 0x159c039cae50c46 0x1acc58280470abe 0x20c513871d0c2a) (w 0x1c4c386871b0592 0xa414480ad0952 0x2860138003004a 0x157c16f8ab10ead)) (q (w 0x58449d8bda8157 0x2ac3db844d090a 0x1aca055c43f0182 0x1cc4164886d144e) (w 0x114c23581710e56 0x9401485670156 0x2ae0248003004e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,32704913009175648984887211630271354934821810012176),(1,1892553),(2,3984965130020194762788),(4,119860593524869),(5,1035946125218201747),(7,119860593524871),(9,119860593524883),(10,80273342496881),(11,38387232159435558543073321),(12,761166618121920564),(14,1072088113765385341526052610086),(15,8855450585157538005193),(16,11363505130768278126597),(17,62871780459304331032797317),(18,1892376),(19,52),(20,1892406),(22,92915846938711),(23,8522787608210434334745),(24,936861435925176453),(25,38387527302839887047598121),(26,532541),(30,126455716831369),(32,631418941572030865646854316182),(33,126457260597391),(34,396356902940123156),(35,17047543934),(36,15503909057),(38,84628054391816724358004743),(39,14647043593583743614985),(42,140202162659535),(46,72845455256526777952116878),(47,122060220710935),(48,1148549861811667163),(50,900805697582047273),(51,4685981953161528049719),(52,7707617740913359772144672207970350),(57,4259877915452977000511443401181109927308394551),(62,262474119146958555059021324313),(63,3456759802610970293228846808983953707041480708),(64,7379562404179454894121),(65,508946894429790233),(68,1785067466335441070212333336469524),(69,557121377958224509252183334937),(71,61964864567030738534408327),(72,72845455265533977341075596),(74,557139212270719285252192338054),(75,8892344063957295898678),(76,12952928328),(79,93398411909294057350242357),(80,15503720604),(81,32039744282049511516610585),(82,1013424276643242024),(83,2292169803339871679434835162767377),(84,963857185367072791),(85,127008694263935),(86,1491011),(87,123158724812825),(92,132504104075336),(98,463901001746030612),(103,2393579375478051402244477753171975),(107,14647106643980540108804),(110,117660696887320),(111,1992487067235100303366),(112,1878063172926644277),(113,38387564029692099474923540),(115,35666558598352749440786457),(117,26296534923593984560586777),(118,252566064807418107842965970969),(120,314465182133594508309005803540),(124,1148536115969646727),(127,4685968426419056189462),(128,76775091562264502363340957),(129,1085491218744598681),(130,2150153321730821385886701845913631),(131,131956026753228),(138,17281748995341499459303909360840900616),(141,123708816728209),(143,15033966616),(144,9371765731442414837814),(145,1720444884228038750),(147,3800277006303482814486),(148,314470623701753339241715539993),(149,132506653827135),(151,1080987620056735889),(152,1387141674270367764),(153,1013431975708008608),(154,108203546837467422681391177),(155,140202833338521),(156,140203236524144),(157,6383316631413488566420),(158,1030000268824805644656580304964),(160,72543851139562954676232349),(161,123709756268701),(164,463901001746030617),(165,2556434542849445649564587560975017978394274199213122461700),(166,11806488200064943775769),(167,11806425149670160539665),(168,19647332230744382502076436),(170,123709488111775),(174,3800308532601191473177),(175,67102725648525156399825031),(179,1008893187613794337),(184,4685896363327325724697),(189,88521223381056),(194,123705863905344),(195,140202431144086),(197,140202833797280),(198,1040449724912705683),(199,84628054292737532555853841),(200,11544076420),(201,572019281995726896),(204,311992930234556744487521394729),(207,32039412209136485448138796),(211,105565331324969),(212,1144045712428294318),(220,103366958029716727928602697),(223,262460819745340580137078677510),(224,204821),(227,217897094172621145327458762772),(229,1035923583082487942),(230,1035927981531652230),(232,1085491219953017033),(235,11363685274753373151252),(239,14093884496544365289527),(240,4169464116846275280940),(250,13245334269153927553118),(251,1603338097092108329),(254,279806488290705078612448911406),(256,102266259734690),(258,1387144423317872665),(260,114859316544163674591764500),(263,132507124760780),(264,314473646274736963220564008998),(265,3416421),(266,8892344067806862033072),(275,126941269622481847775969294),(276,1603338096756564009),(289,10920940901734449225736),(291,115154538245350163896475721),(301,4685869359321881944095),(304,1148541613527785617),(305,8043748802220925706402),(309,15089733919008555704326),(315,7583834153),(316,132507124760773),(318,1032478869355378394698168442901),(322,31435687178092720689545236),(325,12281446424),(330,117653516058678),(332,1720444882482896927),(344,4685981960860659646512),(345,108202919607636519910301769),(346,126035017979635242799349786),(348,34156213174255431224787012),(349,1148549861811667150),(355,1387144422915194925),(359,4169428071556716175377),(360,38387564200847579093205057),(363,14610298723676822274079),(364,864776897945837609),(365,520008286304297976298397268974193741545544),(371,262472003194705813433917751340),(372,1720444884026351671),(375,38387896273771601955577903),(378,8854941593726779465753),(379,109963444289600),(381,869299739899117598),(382,115465033918149040544563279),(386,860288145685758111),(387,19647258416739891890298897),(388,77077212197062438848536726),(389,140202632405191),(390,900805690938171417),(392,1148550411030225055),(401,38387564223371075929227312),(405,32039412240662230179397641),(406,1008911877230993449),(411,3911173662221564788740),(412,72845344589573134576918664),(414,887298196832829572),(419,31132533394996425799409705),(423,13423386756),(424,13691822212),(430,886400735277397600362601693191),(432,107598567396308043606433843),(434,765085331731898899973743845420),(435,1148539962314211487),(436,1148549861476065481),(439,108202698242201285109932073),(444,1035941177416278150),(445,1035945575865442438),(447,1603343596999467076),(461,224307486244930),(463,123709756727431),(467,140203907621071),(471,132507124736176),(475,886400735609443500039457857577),(476,1878060425221275708),(478,126456051982423),(481,13577312604388730724423),(482,35666780058348179494715412),(487,15101190304),(490,1148544363179597958),(502,1085487370454220933),(511,38386641791578052368015415),(522,15385134061506068521010),(530,28413003779749663887237151),(533,93696436884977388666396697),(538,1387141674538803225),(545,1612345297286537254),(551,140202833338525),(558,3911137632875260166174),(559,4649056940367345631262),(567,1013423729102028959),(571,140202430939295),(586,26296830116540657879629855),(589,12654939360908164898836),(592,195720653889604),(593,1603338648861311012),(595,1148549861475950752),(605,115759001155155279460483110),(623,1080990367828746281),(630,56827052695601102729699516954838286358),(631,68623504908040331697814292930874253321),(634,4169455095903125192750),(637,1085480223628460205),(638,131951194325124),(639,15906472108),(645,11437553313092724842521),(651,26599393626345692048302100),(655,1603340847884345380),(657,1080969473349263401),(658,131957436235919),(659,314473645684369086472264359991),(660,1144045712428351662),(666,1085491220153868433),(667,111225344864159680946511889),(670,981897982156013608),(684,1085491218744901768),(693,396356902940123161),(716,108202661146027513818218537),(717,1823994134176776196),(718,1842008532686258180),(721,123709957873823),(722,3547445),(723,1878101108091347026),(724,114362699776135),(728,2629943),(733,3514649),(735,3219739),(741,1013398437045190677),(742,3252519),(744,3350823),(748,548888),(750,3547433),(751,1769972931565568044),(753,1783483730447679532),(754,9408924968810615922845),(756,9408852893621573304462),(757,220459195547714),(758,222658218803266),(759,4132548098606896791568),(761,15385134061506068627506),(764,3121461),(767,14056905430104596054036),(768,62870636653085369849487502),(773,3547447),(781,3547457),(782,120410952949913),(784,3911101596930945884178),(785,945882908765622199109221318703),(789,3481929),(793,900800198816596040),(794,217710416478274),(795,864771401797632064),(796,1143994578694602878),(797,13208377720715449393231),(798,963850593599782998),(800,819735405523927094),(803,9408852887574124347422),(809,3449175),(811,3449189),(813,103366958002694580072947734),(814,1035908187637710950),(815,684627416702812184),(817,1387141674270367769),(818,37388756340552061737519298384708681748),(819,3481957),(822,2576145826152975204138546903777321),(824,3449191),(825,3481959),(826,26856408471496634866208231671424183775909734703109),(829,33854018603831621241552942),(830,123155101302916),(835,3481969),(839,31133086873891925379137543),(840,657604719426961424),(843,15385052969222434889769),(844,51177427936563469212387987540404125700),(846,51177427936563469212387987541813526534),(850,62126433935401),(856,11437553318590417379350),(871,2576168111189302633407583976308806),(881,224307687571522),(887,1612358493171146822),(894,1616862092798517313),(898,1013428126947205273),(904,103366404595866019574505497),(912,110506354991173),(919,711649014467035166),(934,89464311009554755215458329),(937,3210048753788418170905),(938,900803498021822473),(939,35665710034614559919308822),(940,7932964725840985636894),(942,28412966764657727915679769),(943,7464206541237527728224084374716460),(946,59489605733910268203474826212166672452),(947,103367511405016790553796627),(959,15384913357633986404377),(971,1387141674136125481),(975,38387564200831634429632560),(976,26296534923593984560586772),(982,2576123542324171682469133957726216),(986,3800335553099242741780),(992,4685981958109330333749),(996,1787965339506745350),(998,11806488200064138469401),(1000,12618036865012607426579),(1002,15384980911628396961812),(1004,2150190453584585897409895756611588),(1008,140202632208543),(1018,257518126937652015980712460305),(1027,38387564200831634563891248),(1031,1603343596663513129),(1033,486445388296265769),(1035,1720444884563509310),(1038,314473645463003651239007477785),(1039,3383639),(1040,2810185),(1041,3383607),(1042,3837386672181757780009),(1043,2393542229418190921537392270819348),(1045,3416445),(1046,10921269704093625294884),(1047,1720444884228038718),(1048,255042247670882119209132957718),(1052,11437512784544503603222),(1053,11437373174605322559519),(1054,4685936901221664596009),(1055,3383679),(1056,210565000470588),(1059,9371959419221404950654),(1060,10268180520),(1061,13208400242012188368966),(1062,31133086873886978448998420),(1063,819741999438700567),(1064,1035942826683719814),(1065,9408839372378203242655),(1067,103669742931986839857840166),(1068,2548021),(1069,3416405),(1070,3137895),(1074,4295295000),(1075,123709487833238),(1077,9408924968812025667784),(1079,3137857),(1083,1387141674136051732),(1084,132506252288160),(1085,255042247670882120309248696342),(1086,3023207),(1087,3911061060685136248876),(1088,140202162249881),(1089,3416373),(1090,217895582757101217208311398420),(1091,2793781),(1092,31435318306269887820234772),(1094,314472437459597813035794300976),(1095,31435687268180657363517460),(1096,2109625641027444592700024500305942),(1097,3514709),(1098,572019281995808833),(1099,10805780510),(1100,93696104915636158239940630),(1101,3383655),(1102,2941285),(1104,3023129),(1105,9408924968810615922841),(1106,15033638952),(1110,13135117731545362112553),(1117,13245158579284530610196),(1119,257509664014224383754369138696),(1120,14093884496544566927454),(1121,93996011761017758568054792),(1122,3137879),(1123,115759001083088888255889478),(1126,3137847),(1127,38387896201690914952200230),(1130,7084198282787278888969),(1131,1387141674270367780),(1133,255042247670882127455470166036),(1135,11437553318590417379366),(1137,3514711),(1139,10920940895137580785702),(1140,38387564200831634094071849),(1141,26296424243129542303227924),(1142,109964048244800),(1144,131953610039350),(1145,19647332235247982129479712),(1146,19647332235247982129446932),(1147,4501491978483175751712),(1148,4501491978482571673632),(1152,88521356894224),(1153,3514697),(1154,1013428127618572447),(1155,7084369427269700354071),(1156,120410952949910),(1159,208920095178859),(1160,7748791630851748451635522859499567),(1163,4685864843627626668057),(1167,109962437632040),(1168,15975348768584749072392),(1170,1387138925356941337),(1171,10846928735012546469897),(1175,140202430685341),(1176,10330793722806957973524),(1177,2531609),(1179,11400659830442998251558),(1181,38386641647448567889256473),(1185,756683907134595081),(1186,314465182133603519358027694100),(1189,63477573697286618966887176396935454802),(1190,3481897),(1191,11806425149670294986793),(1192,84931392655893696445202454),(1193,125732122559049518329397256),(1194,217903744076384856869003640854),(1196,40135731519513),(1197,8892344053510458376246),(1198,2629913),(1199,123709756727494),(1200,3911061064534164914182),(1201,8855473093258928529472),(1202,208914793070643),(1205,208915397484604),(1209,118210789040275),(1210,93696104744499372399837215),(1211,1711434936193818669),(1212,113260906021007),(1213,11806208974137992618001),(1215,4685864843627962032153),(1216,963862685005815845),(1217,123709018054809),(1218,2576168112700828905866535981408297),(1219,1148550411231420561),(1221,4685972950910142726188),(1223,1400676112652476457),(1224,140202833535135),(1228,118210789040281),(1229,125736513019251449009946694),(1230,7261914757906156095120428235038757),(1231,132506252320928),(1232,1085491219684516000),(1233,123709756727456),(1236,15100805215),(1237,846786653429897554816993058823),(1238,68623545435718013092090820366304641049),(1239,1603389776219398180),(1240,8855401035659521876039),(1241,508963386768662564),(1243,886400735498763035596462563366),(1245,13208400242012188368934),(1246,140202833797303),(1248,1080943079768596521),(1250,13208400238713586106406),(1251,11438129865658947002390),(1252,60449501038489697494835225),(1253,38386641791579701098307606),(1254,8855121781692070961176),(1257,7379089482237511802905),(1258,1080983771162443888),(1259,140202162643145),(1260,1085491220154261664),(1263,6235476935105017602087),(1266,15385071003411683811348),(1267,31133049917342388060594217),(1269,38385793119740276307787798),(1272,1035949974515990728),(1273,130306088181958),(1275,208915733028924),(1277,4353913543185129709609),(1279,186922815791124),(1280,108203214755541699262603271),(1281,13208400238713585934383),(1282,10920801283549132300296),(1283,140202162503839),(1284,1148550411634475184),(1289,557140121105158536195325837472),(1293,229254013460500),(1294,968378385771577503),(1295,195720251244617),(1297,122060220391571),(1298,14905446628855839596585),(1299,1878041180814876697),(1300,217897094246462164817825415188),(1301,963817604156563481),(1304,945824577910272770927453806636),(1305,8296198800915111078599154133573652),(1306,11843381719552337100862),(1311,1035950524204638342),(1313,11474018942780788867080),(1315,112713431916677),(1321,114362901143750),(1322,54502404685479578232721733377042448425),(1325,1720444884563640414),(1326,77077913403047209287803025),(1327,11437553330685045162015),(1329,53198639737299335484866695),(1330,114362698752009),(1332,93696104744499372198453273),(1333,11437445232199360462895),(1334,517290344499812282895978840813343884034092),(1335,314468810017979600957679714348),(1336,11437274089914821238809),(1338,1711434935858372661),(1341,1013428127551529120),(1344,3800421132487614603289),(1347,123709487833241),(1348,8486470657790797070470),(1350,549700692145365843807275499662),(1352,12618036868861905264662),(1355,106114147688488),(1356,1085497267669508272),(1357,34156213174227390322515988),(1358,122058744070184),(1359,123709018071197),(1360,1603343596999467044),(1361,1085491220154228896),(1364,1013431975908991121),(1365,62126769479721),(1366,8437774580403684574902514461474823),(1368,15101313057),(1369,14899929223),(1370,123709957578905),(1371,8818579612809165349060),(1372,67963718123630520544414784668303507460),(1374,132506252460233),(1375,1013431975439179921),(1376,11400551738554248929284),(1377,1013428127551512736),(1378,123709488029855),(1380,1148550411231813822),(1382,1148548761964232863),(1383,1013428127551193233),(1385,1387144423049437209),(1386,2393542236974973494869998593818644),(1387,302093036513242585241462652948),(1389,125732454672478996179132433),(1391,292173496603584993957834391574),(1393,15101198431),(1394,1720444882952658999),(1395,126035018231857714196570165),(1398,132506252460239),(1402,1603338648525807652),(1406,4686022490505305563183),(1407,19647332235247982129446937),(1408,11437445230550093045801),(1409,3911061060684800499718),(1410,17114734823),(1411,3468379729263694389268),(1412,123159933731020),(1414,122060220588179),(1415,900812290423848985),(1416,12618104422856248205334),(1417,108202919607636518030991401),(1420,103367843446410118131081241),(1421,1531272257321115668),(1423,508963386433118249),(1425,108203030288100962167349295),(1427,7748194942241507982292309315633196),(1431,1603338648525545477),(1432,38387195099316973690331184),(1433,2150190453584401461496005454520324),(1435,127007083225174),(1436,1013431975439237265),(1439,208914457518133),(1442,279806488290705078612448911404),(1443,15033630741),(1446,14905541226988472623148),(1447,108203399286036679835312166),(1448,262466864817246089891268640812),(1449,1013431975439212689),(1452,8301971629724238290964),(1454,208915397091373),(1457,761170466546966615),(1460,111225344855152482161532945),(1461,1387144422915153940),(1462,886400735277397600360252645383),(1464,208914457567291),(1465,11341840408),(1466,1860051524471373874),(1467,11363487112520941248532),(1468,1085491218744582297),(1471,3991994022093203360272889059534160422334963716),(1473,812120101089538250969568321543),(1474,84628054328779523714351121),(1477,59155534442660339674166709402233806884),(1479,59485346398182940409836670139309899780),(1486,14130602310217630908421),(1487,132506251952273),(1488,631421964071222995437049077910),(1489,131951596797973),(1490,10470227989),(1495,72844643581776435227148424),(1496,1013398437381013534),(1497,123155503587415),(1500,115457101795695841719599151),(1501,11363685274753373192237),(1502,10957834391532142501929),(1503,15089945617330784911409),(1506,6247244621162717361810113422327814),(1508,125732122559045669837373448),(1511,1387141674538803220),(1515,113812943470724),(1517,1013415480079679518),(1519,93696104744499372399779865),(1520,756683909819277361),(1521,1387141674270367785),(1522,139646432968728),(1524,711652309847171095),(1525,1607818055877165076),(1526,13208332675371313324073),(1527,1085481323140268168),(1531,9371765736939972976680),(1534,38387896264742958868455449),(1535,7181353014),(1538,3911061037592707383300),(1539,8486470657788112715910),(1540,1657386792661680169),(1541,123709957873821),(1542,235851083227156),(1545,1400652473152479257),(1547,1603340847951962185),(1549,314468810017979600958149599278),(1551,72845197002109745213046920),(1553,4686004481607575781417),(1554,38387564200831634563891241),(1555,1720506464261365878),(1556,1391669466039394340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a05dc2c915fd 0x1b2c226834309b2 0x29e3db87c30e56 0x3de05e85b51709) (w 0xb4c0b080bb014d 0x162c2278485025e 0x2ac0238469160a 0x94014802704de)) (q (w 0x28602480a10006 0x2002053c2c901c5 0x1f9401280270106 0x1ca055c7bb0006) (w 0x14ac51386150d66 0x11c2af85670156 0xa414480ad0952 0x1ff400187e5004a))) (q (q (w 0x1ce01387bb0592 0x1f9401280830271 0x1eec03980270006 0x2b6a024c0490142) (w 0xa9c3bb407393ca 0x1243f180251456 0x15ec02340a18006 0x4ac2a08a090a02)) (q (w 0x15242a78267080e 0x20c58d87770fee 0x224c5c286d31456 0x17d42fe883f0b76) (w 0xa405e844d0cc6 0xb2400187e3004a 0x12401380a10f72 0x15d42fc8130808f)))) (q (q (q (w 0x12402387ee8143 0xb2415387be808f 0x24cc0984049804e 0xb344d640ab822e) (w 0x102c58d802f0c86 0x112c14480ad017a 0x9c02380250052 0x2ec024802e8177)) (q (w 0x9402380270052 0xbc3be80ba805f 0xf3c2318106805f 0xba024c11b090a) (w 0xbe013802512b2 0xc01289d30051 0x1f205dc02f008e 0x9c01280290952))) (q (q (w 0xc01787e9008e 0x9415387b6804b 0xbc00180bb0eea 0x964f285d48007) (w 0xa61668bbb0ae9 0x2dd407689df0525 0x198c3a985f51046 0x34c2b2826f0592)) (q (w 0x5841e2402f8816 0x1004240848b08a6 0x34c05e802f0f6e 0x9c29580990aca) (w 0x2ee2348abc808f 0x14ac04c87b90f6e 0x1ccc2b18a6881c7 0x3b623484710fe2))))) (q (q (q (q (w 0x3b455e886b0fc5 0xb2433185f51046 0x11c137800301c6 0x213c5884047804e) (w 0x126c55e845308e2 0x1e941de8449005a 0x1eac05e82c90176 0xc02387a30f3a)) (q (w 0xa8c2958099004e 0x238c19b8436808f 0x20ec05b80bf0c12 0x11c437080db0f42) (w 0x1bd455e840b08a6 0x1bec2b182c90176 0x1be437586f310ca 0x73c00182a3008e))) (q (q (w 0x1f8a023c0270556 0x1f9c3f489bd16c6 0x2ee02387eb0006 0x11a421d830b0575) (w 0xa9c3db802f0fc6 0xc37980bb0f46 0x2ee02380270556 0x3b4535807f138d)) (q (w 0x6942b485f51046 0x1405086630346 0x2f416484cd09e6 0x1fcc3f887b90fee) (w 0x1bfa002c26f0dea 0xbc37c86fb16c6 0xda415180ad000a 0xc1558047054e)))) (q (q (q (w 0x129a03fc0bb004e 0x38e05e80ab02c2 0x209c176845710fd 0x129c0b08bdb160e) (w 0x2f407182cd058a 0x1bb43df89070892 0xc00283bd00fe 0xa9c01382ab039e)) (q (w 0xa8c056804706d2 0x2d8c3d240058176 0x143d487ab0f5e 0x11c05d83690546) (w 0xc2c4f840058006 0x1202023c4690876 0x1fe15d858707a2 0x1bfa05dc8410245))) (q (q (w 0x2e7419b40e38556 0x9cc24d842d1296 0x102c2248ad7005a 0x3c439d846b0fee) (w 0x9c24682c9017a 0x20542ad856701c6 0x202404c880d0f86 0x38e22980050006)) (q (w 0x3b601b821b037d 0xa8c3d480bb0f61 0x1407184530006 0x3b41914035806a) (w 0x25dc59f86ef1376 0x9c076c4f3099a 0x1acc35a882b0ce2 0x159c2ad85030246)))))) (q (q (q (q (q (w 0xa9c3de87bf0f8a 0x140e78003006a 0x29b201ac0e308a6 0x2b427986ef05de) (w 0x1ad433885030512 0x159c4bb86b70d0e 0x133409186b31056 0xd40718453021f)) (q (w 0x1f143df80030f7a 0x45e0138005054e 0x220c1dc841d0505 0x7841e1884a8257) (w 0x13342798b7110fe 0x4fe15587008273 0x1ab42d281478cc6 0x19bc3418a6b0272))) (q (q (w 0xa24056812b0c06 0x158c40884f304de 0x202c4d981a3099a 0x19c0a9c2c90006) (w 0x11ac3fc40678592 0x9bc534802f0e7a 0x202c2b1814710b2 0x9a0a3c003000a)) (q (w 0x114c002811700ce 0x9a01ac03501c6 0x159c47c40678f82 0xe741e98a5281c7) (w 0x13fc54c41178802 0x83c0d4822b03e2 0x4820abc40114a6 0x4862b388f705be)))) (q (q (q (w 0x4843d881470e01 0x1415182ab0592 0xd443c8161004e 0x2f4461850a8243) (w 0x1e743e286ed17b6 0x2adc025846b0242 0x64427883b3175e 0x7c40fc81fb1532)) (q (w 0xaac0d4822b0462 0x21e40b080270546 0x14ac04c81570062 0xd42008003000a) (w 0x9e40f285588063 0x852090c4010a82 0x484294822b0062 0xd42008003022e))) (q (q (w 0x5c43984031800a 0x9c01787e308d6 0x1fb422982a30f46 0x1edc15586f3000a) (w 0xc401a852b0132 0x9c01787b68063 0xbe15182a70f46 0x120201ac3c108b9)) (q (w 0xc421d89f1079a 0xbe01787e30006 0xbe01782ab0de5 0x2dcc00180670df1) (w 0x19e0e788650556 0x19c1558abd0dfd 0x1409f802f0062 0xa9c0a987c480cf))))) (q (q (q (q (w 0xc455e8815004e 0x4aa08bc005005e 0x486279882b12ca 0x1408b82a30f61) (w 0x1b5c0bb8b38800b 0x1c8429841178e6e 0x140c44a84cd06fe 0x53c3538657022e)) (q (w 0x1a0c2b384f312d6 0x45e1648615029a 0x2f405082a30f5d 0xa8c478412b8592) (w 0x2f5a09fc32105be 0x1dc4ea83990046 0x1b6c09981430806 0x4fc0b081690e3a))) (q (q (w 0x5342b3873b0256 0xc08b82c90c2a 0x19dc30d814c8047 0xd4c07d84b50e76) (w 0x11243fb843b087e 0x1f6c404841f1316 0x12742a585550aae 0x27dc2ba87af0932)) (q (w 0xa1c21a828316d6 0x220c42d882b0cc6 0x159c05e80030046 0x21bc41740238592) (w 0x8a08bc2e5029a 0x140178031157a 0x1aec417402380ce 0x4ae28582f10c16)))) (q (q (q (w 0x2a841bf827b0829 0x212c33782130242 0xb43dc843b06a6 0x140c24684f3099a) (w 0x1ef42ad87bf0f86 0x2af415385670006 0x1401780310046 0xb7c3ab4005804e)) (q (w 0x9bc16f88f48047 0x1c9424a8848805b 0xc3bd8359089e 0x26a4293403184de) (w 0xc43c185671092 0x111c001877b06b2 0xa943b6403182fa 0x1c1c018c0270062))) (q (q (w 0x3340208724827f 0x1dba020c0030182 0x19420a3c72502ca 0x158402084331436) (w 0x1dec1ac840b088e 0x10637381c10006 0x2b3c4d1811b0a79 0xfd4230853c82a7)) (q (w 0x5b653d848b090a 0x1db2023c003008d 0x11c3bc41758542 0x5de29580b906fa) (w 0xdf405e891f1099 0x1dec0c1c77701a6 0x14ac05c844b0006 0x9a0c4c0270eee))))))) (q (q (q (q (q (q (w 0x6240ba41918306 0x1b9c09f877882eb 0x14ac05c877702ea 0x15cc60b413f82ee) (w 0x5d62678213144e 0xf7420389430719 0x189c2858725120a 0x133c1a181750c06)) (q (w 0xc3bd844d0306 0x4fc3c1852b0172 0x1db418a88650ef2 0x14f205cc0270542) (w 0x112c0c8413f933e 0x108415088650eda 0x5de001877b062a 0x5560bb81550eed))) (q (q (w 0x119429e83f50149 0x1dd40bc846f0b46 0x118c03040a582aa 0x11c0c140618006) (w 0x21943b68b0f004e 0xc3bd83150542 0x2a5c25340478eea 0x1db2023c0b9008e)) (q (w 0xc54150886502e2 0x11c3c180a50e4a 0x1de454e8453004e 0xd240d28284808f) (w 0x27401f8850814b 0x27602180850c02 0xf1205cc0030ef5 0x3342b0816515c6)))) (q (q (q (w 0x26f44c887770e4a 0x100401382ad017a 0x11c3b780030ef6 0x5fc0a941558dce) (w 0x5de2338aec82a7 0x4820c1c47d06cd 0xcaa0c4c615099a 0x38c01341918fa2)) (q (w 0x36c43d40e389e6 0x6b648880688353 0x15ec40b83c708b9 0x65c14341af8ace) (w 0x1d3440780988367 0x9c2fd8667129a 0xc3f882a70eee 0x9c4c08315052a))) (q (q (w 0x249401341bd854e 0x26040de8315052a 0x212a0dec027054e 0x70605d85030846) (w 0x9c40982a10dd5 0x1437380030df2 0x9dc37641c386fa 0x1437384f30386)) (q (w 0x7a0e1c6ff06fa 0xc03f401f87d6 0x1c943ae877680ff 0x1cec0b287c2838b) (w 0x1cea0a3c14705b2 0xb2455587f70eba 0x51c38682c9038a 0x1fc229847108d2))))) (q (q (q (q (w 0x70c1be8005004e 0x2f40ce807280ff 0x1b2c26684f3004e 0xc3b787bd0f86) (w 0x22fa039c37d000a 0x1b6c0ce84d100ae 0xb242918aab1012 0x6240a74147817a)) (q (w 0x51c3bd87810d8a 0x5fc03980270592 0xc002807f094e 0x4e2039c1c306fa) (w 0x15442a282830bf2 0x1a0c33789b30346 0x1fe16484cd0242 0x1734089892716d9))) (q (q (w 0x2f142a585e31402 0x1ab42d28283086a 0x90403f80a114ea 0x123405e84f3064e) (w 0x16d430a89b30346 0xb2426681210cde 0x44e2a28b4e80ff 0x4e616681a31365)) (q (w 0x8220a3c4630a69 0x2c9a0c4c8831056 0x2643e141a38ace 0x7160b989d88387) (w 0x1fc20dec1bd01b9 0x6f43dc41c98006 0x76400d8228837b 0x17ec560894d0cce)))) (q (q (q (w 0x13440da82c917c6 0x6c15287a48037 0xc3f887771302 0x20ba00dc0270556) (w 0x3743dc41d59082 0x44a00dc1090036 0x2c0430382110ce6 0xedc34c40dd836a)) (q (w 0xa0c0cb819b0aaa 0x26c2a04113850e 0x2a43d241978912 0x34c05540a9909e) (w 0xd94356897683c7 0x1f320f2c5670b4a 0x5cc0bf872517c2 0x6fe01b81be83db))) (q (q (w 0x2e120f7c4071551 0xf7c29841f1817a 0x257c1cf837883f7 0x9440b480e283ff) (w 0x2a8c5a987810d8a 0x14da071c0470ede 0xe940ff42039142 0x5f40b641ff8006)) (q (w 0x11c3b7416d8ef2 0xb2457180f0840f 0x5b43738027017a 0x1de420080470ede) (w 0x5cc55142098f06 0x1de4104872508d6 0x82e23484808413 0x8263bc84010412)))))) (q (q (q (q (q (w 0x11c104816d00e5 0x133405c420d8ef2 0x29d4013420f8f02 0x1e0427980470ede) (w 0x8343c185670412 0x48c22980e28423 0x20fc0f680030ef6 0x84435686a10c36)) (q (w 0x8243c0816d0dce 0x1e0c023876f0ef2 0x54c362416d841a 0x1dec48f8775059e) (w 0x11c3b7816d0006 0x133c05c41ed8ef2 0x268409f42098eea 0x5b40ff81ed0f02))) (q (q (w 0x5d407b413f8ef2 0x5f437380270eea 0x1de40a986c5027e 0x2e610380b902da) (w 0x2c3c373817d027d 0x2e60b687790172 0x3de00183a702ad 0xb2c1618b450645)) (q (w 0x22540e0863b0846 0x129c27987830dfa 0x1dc43be8781041e 0x1dec2b080470ede) (w 0x5f422387750006 0x2e43bb84490dce 0x11243ba86e716f2 0x4fe05c8777088e)))) (q (q (q (w 0xe840ab84630901 0x3dc29e41538802 0x12040aa847e81ef 0x3dc1ce8a9f16f2) (w 0x2e4001840102a6 0x1d9405a832a81ef 0x18ac33989ff0712 0x1584328865510b6)) (q (w 0x2ae205ac359091a 0x11541cd85d10cea 0x1d9c3b680410f06 0x2d4388842d0cb6) (w 0x82401883590dce 0x1dc43be8775123e 0x1dec24685610816 0x4fc05c87770006))) (q (q (w 0x1c940b980e28063 0x1cc3c18567103a 0x11c3b7840b08a6 0x1ddc01880f7027e) (w 0x67a020c1090172 0x2ec31d82410492 0x2d627986fd0646 0x10405a80730f05)) (q (w 0x1dec3b8877d0212 0x1ddc023876f0006 0x3dc10787810172 0x306c0ea40418062) (w 0xa943b68bf71646 0x129c3c186fd016a 0x83c02086e702fa 0x123401880f70f02))))) (q (q (q (q (w 0xc023877b0ede 0x2e43bb87710efa 0x1f9a018c7070ef2 0xc01787750292) (w 0x10650f87e8805f 0x482023c1f50ddd 0x1f641ae40b58592 0x9c4139819b0226)) (q (w 0xa0c143854b0aaa 0x133c60b40b989ae 0x18d43e487d481c7 0x194c21683550c42) (w 0x1acc35a80d901aa 0xb2414c84591396 0x29d206cc4470816 0x20ac57388d70926))) (q (q (w 0x102c16485671106 0x1ac406b863481ef 0xffc05f80f70c06 0x102c1648517088e) (w 0x2f444240d7888e 0x44e1f28b6881ef 0xc201bc0370711 0x2174589413f8d4a)) (q (w 0x52628184d50246 0x2e00180e50015 0x722033c067027d 0x20fc0d740e58ac6) (w 0x1cd40b286f6827f 0x55607780fb02a7 0x14a20b6c1690ded 0xe7413c848108d2)))) (q (q (q (w 0x108459b81f906a2 0xd3c27e8401067a 0x9a404d8396833f 0x142a1837b0916) (w 0x10041ce83b30132 0xc1a7835106fa 0x7cc00a84fd033e 0x1633e833d03f2)) (q (w 0x7a04dc56501c9 0x5b436a401f8802 0x5b6266863a81cb 0x23a0cfc4eb121d) (w 0xc15d408f82de 0x7262ad8c228383 0x20c20f6c50f05dd 0x111c42641f38896))) (q (q (w 0x7e6273867a83eb 0x292024c17f0091 0x11340f840a5817e 0x626164818883e3) (w 0x33a103c56717f9 0x134400b40cf8ac6 0x8262b38622802f 0xc20cbc407032d)) (q (w 0x15b413e420d8556 0x64246856101c6 0x19cc315899d0062 0x7d41be80410caa) (w 0x196c32882130946 0xd0c267840b088e 0x10612f80308033 0xc2071c2a30061)))))))) (q (q (q (q (q (q (q (w 0x99c01841f5854e 0x84612b8030841f 0xc203bc0770061 0x1bc018407980f2) (w 0x18e031803080df 0x72a018c1e70061 0x73c03d41cb839e 0x68e2ad81a280f7)) (q (w 0x1234221889d15e9 0x166416a8b00839f 0x17d427c88231136 0x19041648be31026) (w 0xc32e82a5004e 0x79e10682a90c6e 0x1a5c4448aad01bd 0x102c00c844701b2))) (q (q (w 0x5c2ad819d0686 0x29456040178592 0x18e206cc26f17c6 0x18dc33e89bd013e) (w 0x18cc27e80150132 0xb2404c863681bf 0x31432080df050e 0x2f400a819d12b2)) (q (w 0x197206fc1e70cbe 0x190206fc0df0006 0x18dc569821581c6 0x79c32f80150132) (w 0x30455880f6842f 0x39c397886708d6 0x1904164856304de 0x19f40fa80e30c6e)))) (q (q (q (w 0x197406f81e70cbe 0x82c31c42198006 0x85c2008637013e 0x113433e86330132) (w 0x13f400a80df0432 0x18e206fc1e70cbe 0xb7c348863304c2 0x23ac397816906b2)) (q (w 0x2f407381e30ea6 0xc32e85610892 0x19f416480df0c7a 0x2f220f1c1e70cbe) (w 0x85210bc64309de 0x78e0fa863703c6 0x2adc1c88a3f032d 0x19f434884010732))) (q (q (w 0x18cc04c86370fea 0x19744ac819d09a2 0x2f4224800303c6 0x13f400a80df0c7a) (w 0x9c0f3865f000a 0x5604c87be800b 0xc37c82a90f79 0x1041088200832f)) (q (w 0x14401b81d883c7 0x4c201bc6270baa 0x2a8c42840518592 0x30401181610912) (w 0x114c559843f0876 0xc2af802715ca 0x3c004800483b3 0x14140fd40098026))))) (q (q (q (q (w 0x4a416f815c801f 0x4a615287a68027 0xb744ba85b1129d 0x79e440873482bb) (w 0x1eec16e8825004d 0xc3fd84d10552 0x79e10681e70252 0x20e439a82d3140d)) (q (w 0x2b4c2fa882317be 0x9c3dd87a70ac6 0xc3fd81f501c6 0x7ee06081e70dee) (w 0x1bdc00181270ff5 0x7ec06081e7004e 0x10e423983ec824f 0xa6c55588010b16))) (q (q (w 0x1415087bb004e 0x49c3d380f501fa 0x2c7c3d340fd83f6 0x2640fa82a1004e) (w 0x49e1be80030ff6 0x20b42a141fb865a 0x147c1a084f10732 0x17ec4a68667115a)) (q (w 0x2f4584828707ee 0x275c16484d1033a 0xc3fd81fb1002 0x3f409387bb030e) (w 0x7ee01381e70dee 0x98c58484790879 0x2f7a0c3c1870eb6 0x2b4c39a85f51046)))) (q (q (q (w 0x1e9c2b1843f08fa 0x1eec0fd80e3004e 0xc3fd80fd024e 0x1bdc05781e70dee) (w 0x2ecc3f740fd83ce 0x36207ec0fd024f 0xa9410687a709a2 0x1fec24680270592)) (q (w 0x3f415487bb0006 0xa4c213836e81b3 0x6d42b088231136 0x12341378be30bea) (w 0x3143d340fd89a2 0x32c5218a7083cf 0x2aac03f41fb836a 0x19bc305814a80ff))) (q (q (w 0x10ec1a986ef0cee 0x4e40528453058a 0x9bc08781ed0142 0x13cc2b380bd0ab6) (w 0x1282050c4cd091a 0x123410985f30826 0x244417581be814b 0x1acc25a84b7105e)) (q (w 0x156c281866f0d06 0xd84052410f8ace 0x4e408782130242 0x123427985670ab6) (w 0xa843d340a5899a 0x1ff43e780a1021f 0x2640848bb30fde 0xc3fd87bb089a)))))) (q (q (q (q (q (w 0x47c01380d91006 0x98c5f7411f8f76 0x7da090c75b1612 0x9a09cc19d17d6) (w 0x229415287a7107a 0x200c00187fb023e 0x2bfc37b414b81b2 0x36440182df0296)) (q (w 0xb24013826f023e 0x1420dfc027023e 0x44441c86031106 0x52c37b81bf021a) (w 0x36440182df0abe 0x2002086c027023e 0x47c3fe87cf00fe 0x1fec013814b0dee))) (q (q (w 0x26bc1cc41118006 0x1b542fd84050cce 0x6742688307050e 0x1bdc01380bd023e) (w 0xb2407181bf8296 0x9c00187fb023e 0x44608687a70222 0x200408f8aab01c5)) (q (w 0x4343d3802703db 0xce40df820e8403 0x1fec10081210592 0x1c5c0aa89090006) (w 0x4440b0815301ca 0x52c08f810d0f4e 0x2bc0a58127004e 0x2b7a057c14b0dee)))) (q (q (q (w 0x9bc16f802d0216 0xfc01d8440805b 0x2a244cc403b815e 0x301a01fc00301de) (w 0x1e9c3d6816701d2 0x1b5426b824b007e 0x1fec002806b00de 0x200c3f280030016)) (q (w 0x2bc025811f01b2 0x2cc4013400b8076 0x1b54125803f8f9e 0x6343fd807900ea) (w 0xec05780710cfa 0x47c06c88030016 0x226c4e2400b8252 0x2bc02581db0ba6))) (q (q (w 0x200c00187fb0ab6 0x13443fd406b81b2 0x1504400406f8006 0x8c4037806b049a) (w 0x2bc0d5803d0396 0xf601d811f0006 0x1ae182815900b9 0x251438b873502c2)) (q (w 0x47c3ad82c901e2 0x9c05e80d91006 0xb4c229800b0dee 0xe3c01e829f03da) (w 0x3d4586897306a6 0xec057867d00f6 0x1bdc22687e5004e 0x674183403d8016))))) (q (q (q (q (w 0x1b436a80270592 0x1bdc22687e5007a 0xf608f80af0016 0x1fec01e803f0f4d) (w 0x364401811f0006 0x54c20d81fa807f 0x12c00187fb0e6a 0x1be37b811f015e)) (q (w 0x10fc1378453119d 0x19f403780f3004e 0xfc12586d500da 0x1e9c16f81b50ace) (w 0x47c06c8803007a 0x11343f2803b015e 0x2c37b80030ff6 0xf607187a68077))) (q (q (w 0xc3fd855b005a 0x1dc07280d91006 0xec013811f015e 0x2c37b844d0fca) (w 0x2e08f80270592 0x12ea016c14b024e 0xee269882f0a06 0xa0424684cf1851)) (q (w 0x65401382c904de 0x2b043358b2e807f 0x1ff41648be3003a 0x1fec268848d036a) (w 0xa9401387a70006 0x7610682a90f76 0xc5c33b85dd11cd 0x6d44f38bed068e)))) (q (q (q (w 0x3012036c35909ae 0x226c481806f8eca 0x6dc42b89aa80e3 0x1d61ac84d70ac2) (w 0x239a03cc50303c9 0x1ee11e8c090446 0x298a057c2c5179d 0xb840fe406380c6)) (q (w 0x115c1388a29038e 0x3343ae80f7017a 0x2ccc5c740d98592 0x13e42b68ad704e6) (w 0x17ec44d86670a3e 0x223c14383490bea 0x158424684d1033a 0x254402640e98816))) (q (q (w 0x1362b080d106c6 0x14e029819b117d 0xe6a077c01d0fdd 0x14145a840f3977e) (w 0x14dc18f84f7044a 0x2207ac2510226 0xad207bcac908ee 0x177c092856904ea)) (q (w 0x42e12985f10b7e 0x44003800d0009 0x3607786f6800f 0x1a62008c3fb0011) (w 0x3be17082d70f92 0x10e021815f06f1 0x2a32086c2c90e19 0xfcc049805d08f6))))))) (q (q (q (q (q (q (w 0x176003816f01f6 0x2daa049c27102a1 0x275c08341119106 0x2fac1144107925e) (w 0x11f43f04113833a 0x1ed42ab8888823f 0x7fa090c4d1033a 0x49e008812583a2)) (q (w 0x1cea094c1771306 0x1cda0a5c6ff01e2 0x52c05d86f901e2 0x7020a5c4530592) (w 0x156234848100aa 0x39a0a8c20303e1 0x25744bd40e78ac6 0x2c340358a1c82ab))) (q (q (w 0x23c04881cb000a 0x5bc0048087148e 0x16003840500ba 0x1202ec155031d) (w 0x1600180fb1212 0x16ec0a989310731 0x1b542fe8005080a 0xa1c3d383410fca)) (q (w 0x31408981390fea 0x2c164819d09a2 0x1bdc5a380030ff6 0x1ae09f85f4800b) (w 0x38c3d3805105be 0x1f3c3fe8421028a 0xc3fd855b168e 0x1f54010859c810f)))) (q (q (q (w 0x32406186e31106 0x534514845b0c2a 0x54c10382e501e2 0x2c16480870e6a) (w 0x1437b8b470f9e 0x17c08c40219002 0x27401f80310096 0xc3fd800b0fca)) (q (w 0x1442fe85bb0dee 0x1dc60f403f968e 0x21403181cd007e 0x1e9c020800302de) (w 0x30427d8186807f 0x3940f880ab0fca 0x17f42dd803f0daa 0x10408f87a700a2))) (q (q (w 0xb2423e81830622 0x1c37b8b470016 0x1cd4073803c807f 0x140108803007e) (w 0xc3fd800b1002 0x1f0401e40058dee 0x1f92005c0030ff6 0x41a010c6f70106)) (q (w 0x3e451180df148e 0x18540a786d50042 0x38c3d380511106 0xb24005880308fa) (w 0x2e29586f7168e 0x2aac005815300fd 0x1f3c3fe86f7000a 0x6ba002c0030ff6))))) (q (q (q (q (w 0x1ff416f88df119a 0x2204401400b8f9e 0x1e9c2b181b50016 0x1fec2108145054a) (w 0x263c4ba400b8006 0x1e9c010c563036a 0x1fec0058735054a 0x16002820d0006)) (q (w 0x1b02005ca350641 0x2a01ec6e1060e 0xf417288f30a96 0x114c1648567033a) (w 0x44c20c87f4807b 0x1c04268819d017a 0x58401e880b0dba 0x82c2408a9f0916))) (q (q (w 0x49400483fb0236 0xf6164800302ee 0xfe1f883fd0011 0xc1c3f58b530db5) (w 0x20245d186ff0272 0x106164819d1556 0x3092025c00308d6 0x17e37f86e105ca)) (q (w 0x1be439b80bd01e1 0x2f40a5804080c7 0x202202fc2c900be 0xc02f80779556) (w 0x152c5bf405f8096 0x8145bb828303c2 0x184c30a889b1106 0x1354126832700a6)))) (q (q (q (w 0x20543ef881102ca 0x14e38080bd0e7a 0xc02984690081 0x17c03b804b0592) (w 0xf60028003007a 0x1e7c020c2e50e51 0x1eba025c24d184a 0x1dc164804b107a)) (q (w 0x4a41528003150e 0x158c0da815c8097 0x202c39e88150f62 0x4a40258a870316) (w 0xc01e817d054a 0xb7c020403d800a 0x159c031855b0016 0x304c5ef40418592))) (q (q (w 0x202c39e87b10ac6 0x114c0b080410e02 0x82c2408a9f0916 0x49400480e307f6) (w 0x106164800302ee 0x1ebc16f806b0cc5 0x2b4164880d0dfe 0x134c0a886c88097)) (q (w 0x14e0ff87a3007e 0x1bac0298143003d 0x156c02585030f82 0x120c0a280410842) (w 0x12e0b98ac508d6 0x20243d480bd014d 0xc562804b0df2 0x75c0d1404b8082)))))) (q (q (q (q (q (w 0x184c30a883f1106 0xb94103814d0126 0x2e8c37f873b02ca 0x1fa029c2c90fb6) (w 0x1cb40ea81930632 0x75202fc2c9022e 0x2ffc02f86e105ca 0x14e16480530f82)) (q (w 0x202439b84f3040d 0x108402580530df2 0x7fa025c0410006 0x53c36e88470806) (w 0x1ec433188830c2a 0x20543808ac50906 0xb24227846b02e6 0x1fc40540538082))) (q (q (w 0x1c0439e881102ca 0x14c02a88150fbe 0x10600180410096 0x1694573841700a1) (w 0x102025c6bb0d66 0x16002803d041a 0xb24186809f10ed 0xf416c871c807b)) (q (w 0x2bb4093403d862a 0x10623480550902 0x2e9436f803d0e3d 0x76201ec7170082) (w 0x38c246870b0096 0x159c00187190ab6 0x1c2a025c0410e3e 0x1c743e0805381c6)))) (q (q (q (w 0xf438c871f0096 0x1400187170082 0x1c74474870a807b 0x156c172800a8097) (w 0x1c642298161112e 0xfec2b384810916 0x5dc09280090592 0x12a005c7170006)) (q (w 0xc38c800b054a 0x83438b80410e3e 0x1eec002c005007a 0x20ac33880ec8017) (w 0x2bc166887e807b 0xb340d9404b8262 0x17e292858c80ab 0xc3fd82a103cd))) (q (q (w 0x1eec0fa86f7017a 0xbb443f4063800a 0x9ac0558827058a 0x2aa035c0cb0736) (w 0xe6c035826b059a 0x2ee4025406b8196 0x180c30588830d76 0x5c428582f108b6)) (q (w 0x1aa025c5670abe 0x32c067811506ae 0x1ae2b1826f02c6 0x15cc007898510fd) (w 0x1a1c02a80af0172 0x1ad435b85a50ce2 0x156c2b388c10d76 0x5d44a9407789aa))))) (q (q (q (q (w 0x16602c8343099e 0x19bc501824700d1 0x384158813d0572 0x1134476848d09e6) (w 0x1ecc3df87b712c6 0x1ef43e185030ab6 0x1043e285670006 0x58c05288ba810b)) (q (w 0xd4c06087590dde 0x1b2c050843b087e 0x1efc05e808516a6 0x1f0c00187bd0f66) (w 0xf2042c0410f8a 0x1cac35986b50256 0x214229846b0246 0x156c281870d0ace))) (q (q (w 0x1efc37687bd0f86 0xc00281f50f8a 0x1c2a01ec0630082 0x1c7438f871b0096) (w 0x1c0c15080ad017a 0x1b7c020848502f2 0x72438c404b80c6 0x12c22982f50e3e)) (q (w 0xf402080030dbe 0x1da025c063000a 0x1cf439b87310e72 0x1e8a042c73b0e5a) (w 0x5c45ff87a900ee 0x1aa03bc0ad017a 0x1b6c3d7806b889a 0x1dc0e18809101a)))) (q (q (q (w 0x1de05e84df015a 0x1fb436e806b0f61 0x21403b880b1022 0x1ae05684df017a) (w 0x1bfc4e6855b1119 0xa8403586f90e02 0xf7400f84df0eaa 0x122c4d1845308d6)) (q (w 0x12c0c08c0b025e 0x10400180050842 0x2a6a025c063007a 0x140c5a9852309e6) (w 0x1043e280030f7a 0x1ae37687c3017a 0x20403584530391 0x1f143de87c30e1a))) (q (q (w 0xc002803d0096 0x19201ec0630082 0x7d404c818106fa 0x241fd848b0a56) (w 0x18c01e8177024a 0x104457386028097 0x38c3ce893b0a16 0x19600187bd0ab6)) (q (w 0x8e4278802503b9 0x960ce83af0a76 0xa7c54c843913e5 0x14a411882350456) (w 0x1e7404080bd004a 0x19400984d100ae 0x1c342b3811b0d96 0x1bb43de872b091a))))))))) (q (q (q (q (q (q (q (q (w 0x11ac0b0804b0f8a 0x241fd84810916 0xf42958177024a 0x1403180030082) (w 0x4c154800a8027 0x96154870c8017 0x18745618a130085 0xbc4395846b0e0a)) (q (w 0x135428180dd05a6 0x4a415287c30f3a 0x1f14106802502f6 0xaa40cb800b0082) (w 0x1400981090006 0x1c4294005800e 0x4e0038a5c8017 0x1ea2003c00703c5))) (q (q (w 0x1a1c0d640258066 0x16cc2dc882b107e 0x20ba01ec5670b6a 0x169441f80af05e6) (w 0x159c03486ad0d42 0x1b3a020c5eb0c1e 0x11a021c35f08aa 0x11e2b3835f08aa)) (q (w 0x5ac34680571241 0x8f40d88a330ebe 0x10401e81eb03d2 0x17ac2e2839b09aa) (w 0x2c644628122807b 0x106224840b08b2 0x4440d086511571 0x3cc1398807169a)))) (q (q (q (w 0x1e41028283050e 0x112420580bd0592 0x1ea025c39b0bda 0x2a4202bc5d50d06) (w 0x17d41af881f08be 0xb242248ad30ea6 0x2bc4c5857880c7 0x238c2d286b900aa)) (q (w 0x159c22c8b190cb2 0x3da02ac0bd0816 0x42a032c30f038a 0x220c41580b30052) (w 0x3fc30188eb043e 0x34c21582df13d6 0xa62b382c904de 0x296a035c2c9144d))) (q (q (w 0x8240dc82fd03f2 0x157430a86510d66 0x9bc0da889080ef 0x1ee463857880f3) (w 0x102c0c4865109d9 0x21620d81888103 0x21e028888713fd 0x137450283431779)) (q (w 0x1962388064811f 0x24637d82a90f7d 0x24e37582a90f39 0x17a04ec01b0de9) (w 0x2fa42f484710606 0x115427a405f8182 0x1ab409182e90aea 0xa0c2fa85a5107e))))) (q (q (q (q (w 0x159c281826f15fa 0x1404566872a8143 0x226458982d301b6 0x1584411889b1602) (w 0x1f0c15486fe814b 0x2ae04187e2814f 0x24e0498b1f032d 0x6ec345800f10fd)) (q (w 0x30342b982c5059a 0x9bc069875312aa 0x134c1ac84490816 0x15c0b680688167) (w 0x27942ff85710cde 0x1354279819d01d2 0x1b7c5d2844903ea 0x1c6400287150552))) (q (q (w 0x15e38d870f0006 0x1d4c38181370dbd 0xc38c8359092a 0x834039406984de) (w 0x1f0438f80690e26 0xb2400187190e3a 0x11c02540698e1a 0x1c540348052808f)) (q (w 0x1c7438b8057000a 0x14e38e805705b2 0x134c0b6887d001d 0x1bcc15487b6801f) (w 0x1a613781a880af 0xec22a824505cd 0x159c0a48afd0cda 0xee1ac81b50ac2)))) (q (q (q (w 0x1a45f482a90e55 0x1b82034c26f10f6 0xa205cc72b0552 0xb244bf802302d2) (w 0x34c00c402381a6 0x29bc1af86ce8053 0xb342b3840b10fe 0x159c0508afd058a)) (q (w 0x1584279803c8143 0x159c0218041163e 0x2c7c087403d8816 0xc3fd87bb03ea) (w 0x3160b280d88187 0x102c2b380430095 0x2ae40b6839a8097 0x194433781a5018e))) (q (q (w 0x133405a89b30102 0x102c2b082c909e6 0x2d1c0258081818a 0x1fec3e7802d0ffa) (w 0xc00281090fde 0x14006402d8186 0x6f2016c801005a 0x7d43de404b800a)) (q (w 0x169c05940b58006 0xa2438880ad0ca2 0x111c1ac85610816 0x7d43ce40b3817a) (w 0x38c02580b50166 0xbc3d140b390ca 0xb4059805701c6 0x2ce03987c4805f)))))) (q (q (q (q (q (w 0x1efc3d9879d0142 0x2f408480030f7a 0xbc0fa87b90892 0x21940718005005a) (w 0x28c15087a8805f 0xc40287e70f7a 0x28e22488da8143 0x102c2b3804312c1)) (q (w 0x149456640438892 0x10c3d882fb0bd2 0x31c06680a90146 0x7cc3ce87ab0182) (w 0x13400180051502 0xbc224802d0816 0x27243d140b5817a 0xbc02580a1016a))) (q (q (w 0x11c41878ba0816b 0x1efc39580430f8a 0x3345d880030542 0x7cc05180c1018e) (w 0x2f4224840b009a 0x12c05080b505ee 0x10e017802d00a6 0xec03c805f17c9)) (q (w 0x176400182a90dd6 0x1360cb83590122 0xf7401f88d50715 0x29423884890c4a) (w 0xec0c28be500c2 0x1343ce86ed00d2 0x65c1ac80910bb2 0x27402b84470516)))) (q (q (q (w 0xc00284df0086 0x22a01dc02f005a 0xc3de87a90302 0x11bc0a0403f8892) (w 0x129c3d880410e52 0xfc58f879d0302 0xc15087bc807f 0x112405e803c8083)) (q (w 0xa843d987bf0166 0x14c084803f0082 0x12c016803b005e 0xec14580928077) (w 0x1bd4055802f805e 0x1fa01dc0050036 0x1f2c3fc84a702c2 0x1bd400187f10fe6))) (q (q (w 0xec01780050036 0xd4168403d805a 0xdf401e8117112a 0x1fcc3f886f50076) (w 0xc002801b0f96 0x1f9a00dc02f0592 0x4d201ac0030106 0x1f1c3bf803b8cde)) (q (w 0xea01ec3350676 0x139427487e90312 0x2f4164803d008e 0x112405e80808077) (w 0x1f1a01dc0350076 0x19bc159403d8106 0x13a43f4818909a6 0xf401d84e509ce))))) (q (q (q (q (w 0x6c01780bd006a 0xc10686f8806b 0x38c10686ea8077 0xd401d87c1007b) (w 0x3d4000403f805e 0x18ac343861507ba 0x220c243881f1136 0xb2402885f50bf6)) (q (w 0x622384d30bb2 0x1f24279800f0c69 0x1c040b984710002 0xb2408285d90dc2) (w 0x102c13784470d1e 0x1a840cf4001841a 0xc54137800116ea 0xec01e85610816))) (q (q (w 0xb4017801b006a 0xd4033803f00a6 0x601782c9005a 0x4cc32886b305b5) (w 0x50c27980090312 0xc39b817308de 0x3e2ae857706fa 0x25fc39c872d008d)) (q (w 0x114c05d40358592 0x5cc0a1801f0906 0xb244bf800f006a 0x3e22480bd0816) (w 0x202c062844f0e6d 0x112400187d3100a 0x17d45ba8062806b 0x2b4c06980eb015a)))) (q (q (q (w 0x102c164828904de 0x314323403b8ac2 0xec22480ad0f62 0x1eaa01ec0e3006a) (w 0xd401d803d01c6 0x41be8067001e 0xb2401680530036 0x60178aab005e)) (q (w 0x112405e804503e9 0xe12007c7c30386 0x34431a8961009e 0x1f4432d82fd0bde) (w 0x189c32886b303e2 0x26c43f5806b0b6a 0x1124205880d0fb6 0x1274143401b8fee))) (q (q (w 0x1acc1b281890faa 0x2b5c1388a311316 0x15842b382c9091a 0x17e45ae402f8816) (w 0x120c229802f16d6 0x1f6c00d8143003e 0x159c0018809101a 0x1cec0b98449017a)) (q (w 0x1fdc00782c912fe 0xb40298001000a 0x133c10b89fe8037 0x1d4c246834302ea) (w 0xc40489b10fd6 0xb2422480bd0fb6 0x400287f7001e 0x3c18a810900e6))))))) (q (q (q (q (q (q (w 0x6c40a80050fee 0x1bfa007c02d0002 0x137c00b401b841a 0x202440687db0fd6) (w 0x14200fc0a70006 0xbe13781b5126e 0x233c4e08453157d 0x9bc0da82df1662)) (q (w 0x159c00f82a50f5e 0x1bfc3ed80031012 0x1fdc00780a70036 0x7e0168001000a) (w 0x1b6c4e0805b011d 0x205425380490fd6 0xb240be801b003e 0x400780a70dfe))) (q (q (w 0x1ee2000c053005a 0x1502007c00503ea 0x101c1078535184e 0x16d435981f10da6) (w 0x1fc42ad806b0e2a 0x1400787ef0006 0x261c369401b8002 0x17f439985bb03e2)) (q (w 0xc3f88ad301ce 0x1134000800f0fde 0x6e00d80050ff2 0x1400d80e30f49) (w 0x1ccc23884808037 0x27c41187f917be 0x1e9404d8ad30bea 0x6c3f1840101c6)))) (q (q (q (w 0x14000800f0fde 0x1ee45158098801f 0x3c00280010a56 0x14515800e8037) (w 0x16a41ea87f8803f 0xa1c1a0809f0722 0x1f8c200819d0226 0x6c16487ef003e)) (q (w 0x143f880bd001e 0x1eea007c0010006 0x10045ac401b83ea 0x43ce80290f6e) (w 0xc3de800f017a 0x6e071801b03ea 0xea00fc51d0011 0x1e9c3fd87fd0046))) (q (q (w 0xef400d80010a56 0x642011c003001e 0x1944359811d05fa 0x2f4205806b0b6a) (w 0x7bc36440298892 0xa403b816908a6 0x1c2c0b9895b00d6 0x245c3d487ab0e52)) (q (w 0x4295800312fe 0x3c16484490816 0xa601180ad0036 0x2dd4606803b00f9) (w 0x9bc56985f50bfa 0x162016c0bd0816 0x261c24386c907ba 0x1124385817308e2))))) (q (q (q (q (w 0x141ac8ad50152 0x112405e840b0002 0xb43d887a90046 0x3c00d8003077a) (w 0x179438540358052 0x213c332403b8002 0xd43d184010076 0xb2422480bd0002)) (q (w 0xef401687b10046 0xa4007801b0006 0x4c4ec801e806b 0x1b242388407028e) (w 0x5940b4870b0e52 0xb43d8803502c2 0xc1de80230052 0x38c00d8001001e))) (q (q (w 0x6e04c81a68027 0x14ac00d89590025 0x6e00981090002 0x43200fc56b0025) (w 0x2f439580e9153e 0x1ecc3dd840100aa 0x2643db80150f7a 0x42958003003e)) (q (w 0x1124007855d0026 0x5cc5cf4015801e 0x1c6439b86d70047 0x207400080030ff6) (w 0xb2402e85670816 0x4c00780bd002a 0x14341af807a8053 0x3a2016c55d08aa)))) (q (q (q (w 0xa400980bd0592 0x1b62014c00f002a 0x1ff439c871b0046 0x1b344808b9e8047) (w 0x8c01487cf0e5a 0x4c000881d00ba 0x159c16480bd0816 0x3c2248015001e)) (q (w 0xe442d483d4802b 0x1eec20081210682 0x2643db87c50f7a 0xc00280bd003e) (w 0x5400980010a56 0x1e5a00fc00f0892 0x17742d282431666 0x20443ef80e88047))) (q (q (w 0x5400980031016 0x7c00782c9017a 0x1ff43e780e8802b 0x4c00189910ff6) (w 0x3c16480bd0036 0x22200ac015003e 0x6e0018737033a 0x22419a873901d1)) (q (w 0x5400d819d0242 0x4c00780bd0592 0x2e2c34b4013803e 0x112400940158426) (w 0x1b404e400f801e 0x202a009c005001e 0x429580030066 0x2f8c42c883a8037)))))) (q (q (q (q (q (w 0x3c04e80030e6e 0x2b8c467401f800a 0xa613782df0ace 0xc2019c00f10c9) (w 0x25409d89790072 0x1c096814702b6 0xc4418480090016 0x2e9423883a713b2)) (q (w 0x2fa438080b10b96 0x176406b8087020a 0xcc16485610df6 0x1be404e80190182) (w 0x4002800d041a 0x1baa003c00f0006 0x3c106800701c6 0x260c1e78010800f))) (q (q (w 0x19a40db80708013 0x2dc05f81cf0cc2 0xd0c0ce81f7091a 0x65c2b084d7008a) (w 0x3c003809d0122 0x4c37c400b800a 0x2ad2008c00f0006 0x7c38c801b08e2)) (q (w 0x1c001801100da 0x27400582c9001a 0x89a008c005001e 0x19c42888a25011a) (w 0x25842cd869d01de 0x9cc59980750972 0x2ddc05783450aaa 0x176444187d50506)))) (q (q (q (w 0x1bec00582c90816 0x1404e83590ac2 0x3c00186f909ae 0x258452a4013800e) (w 0x114c22b80d50a6a 0x19440dc865b1356 0x15841be840b0c4e 0x2e0a00cc4d706b2)) (q (w 0x135c2b089ab1042 0x26dc0e982808063 0xe243b283bf0aaa 0x195431586730706) (w 0xc460284570372 0x4c05b80bf083a 0x19437080191106 0x34000840b0dbe))) (q (q (w 0x1bac37d800b0592 0x2741ac85610022 0xc37c84d7000a 0x5c3808007001e) (w 0xc37c86fb09ae 0x14007809d0bb2 0x1ea2009c00b000e 0x4c0088003054a)) (q (w 0x121423180088023 0x19bc037400982fa 0x2fc34b80370c4e 0x67424689fb016e) (w 0xd6426b80450686 0x2c16480110ac2 0x14007809d000e 0x14007800c800f))))) (q (q (q (q (w 0x96c2e5848a8017 0x38c04f86eb00a2 0x274380800b0802 0x14ac04c86ed000a) (w 0x4003800f0de6 0x1e8422b8b028023 0x1b7c2f286e1084a 0x38c375826f0d1e)) (q (w 0x102c2ec80110016 0x1bcc37d80030df2 0x1c04c86ed0592 0x3c04e80010a56) (w 0x1a5c4cd400b800a 0x102c20e8481066e 0x2fc05b84d10ac2 0xc00280148023))) (q (q (w 0x4e268819d0002 0x3a400684010021 0x1bcc37682c90016 0x176400186f90df6) (w 0x264002800f013a 0x2e000852b000e 0x14007801d0139 0x2de438640118016)) (q (w 0x1c04c800f00ae 0x44000800b0a56 0x202c1528024802b 0x2c106852b0006) (w 0x301200bc0150002 0xbc34780b7017e 0xb4005820d04de 0x2742b380150816)))) (q (q (q (w 0x1e8a00cc005001e 0x1fb400c801d854a 0x5c00580070fd2 0x5c00c8096804b) (w 0x40088025054a 0x2de438f40198016 0x2c0008011004a 0x1eac0da8028805b)) (q (w 0x1004152802d0032 0x441068017004a 0x5e00a80010016 0x228c152801f0f51) (w 0x83400380030fce 0x4400b80150592 0x1c4a00cc0010016 0x4400b8009000e))) (q (q (w 0x1c0a003c0010016 0x228c152870b0042 0x5c00c8009000e 0x2c008820d002a) (w 0x111c04c40078002 0x274000852b0dda 0x2e0078007000a 0x160a008c1030001)) (q (w 0x238c35d84370966 0x180c304860b15ce 0x116406d82f114be 0x1e740da80110172) (w 0x111c2b380570516 0x2f94019800d0816 0x2740cb8561000e 0x2c1548005001e)))))))) (q (q (q (q (w 0x664145879c8023 0xaa40088577041a 0x27404881970016 0x1a005c005001e) (w 0x14007809d1766 0x21435981de8023 0x2a642a084f10a02 0x159c37982390802)) (q (w 0x38c37584471662 0xc37c87010022 0x14007809d0bb2 0x834000800b000e) (w 0xe741d081008023 0x1bcc20081570dbe 0x40018bb3088e 0x1c002800f013a))) (q (q (w 0x4407e801a802b 0x274003800b0592 0x25a008c005001e 0x111c00a801d054a) (w 0x3c04e8007001a 0x460088001000a 0x1c00284470139 0x179436f4015801e)) (q (w 0x1404e80111766 0x3c00a86f3000e 0xac1bd40178002 0x2a642f189f30f92) (w 0xc7435e8239047e 0xb1c2b4816102fe 0x220c57386130916 0x1e843018823174a)))) (q (q (q (w 0x5c370883b05ba 0x158437d85d904de 0x102c00186f9091a 0xe9c200800b0592) (w 0x1bcc002809d1766 0x4003800f002a 0x16a41bd40178022 0x299401140198722)) (q (w 0x19ac05f89bb1096 0x9e411481130a02 0x4c33780190682 0x5c37580e309a2) (w 0x2ecc1648401074e 0x1bec2b080150de6 0x2742ec80030df2 0x440058005001e))) (q (q (w 0x7a009c001000e 0x83400187e71146 0x3400582c9002a 0x4c0088005001e) (w 0x27416480fd0002 0x3c003820d0016 0x1c2a001c013000a 0x340048003054a)) (w 0x400780110026 0x27000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h46 h50 h62 h64 h92 h122 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u122 (R u92 Z3091 92) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4137 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R Z1075 u69 69) 85),Z2054,Z3572⟩,⟨(R (R (R Z269 u5 5) u14 14) u38 38),(R (R Z1310 u28 28) u58 58),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3826⟩,⟨Z560,Z1588,Z2806,Z3939⟩,⟨Z819,Z1828,(R Z3236 u64 64),Z4030⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1140 21),Z2170,Z3645⟩,⟨Z402,(R u124 (R u92 Z1427 92) 124),(R (R u50 Z2563 50) u58 58),Z3873⟩,⟨(R Z613 u108 108),(R (R Z1629 u28 28) u64 64),Z2849,Z3961⟩,⟨Z900,(R u101 Z1891 101),Z3333,Z4052⟩⟩,⟨⟨(R u65 Z126 65),Z1191,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3694⟩,⟨Z512,Z1501,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3897⟩,⟨(R Z722 u110 110),Z1712,(R (R Z2910 u116 116) u128 128),Z3982⟩,⟨Z959,(R u37 Z1969 37),Z3447,Z4074⟩⟩,⟨⟨Z164,Z1222,Z2409,Z3775⟩,⟨Z539,Z1561,(R Z2672 u60 60),Z3919⟩,⟨Z777,Z1783,(R u57 Z3013 57),Z4007⟩,⟨Z1021,Z2018,Z3519,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),Z2060,Z3578⟩,⟨Z291,Z1341,(R (R Z2486 u108 108) u128 128),Z3830⟩,⟨Z565,Z1595,Z2814,(R (R Z3944 u14 14) u90 90)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1842,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4036 u90 90)⟩⟩,⟨⟨Z87,(R u85 Z1156 85),Z2187,Z3654⟩,⟨(R u1 Z408 1),(R u124 (R u92 Z1439 92) 124),Z2594,Z3877⟩,⟨Z645,(R u92 Z1633 92),Z2858,Z3965⟩,⟨(R (R Z934 u90 90) u114 114),(R u101 Z1898 101),Z3352,Z4058⟩⟩,⟨⟨(R u65 Z130 65),Z1197,(R u42 Z2227 42),Z3712⟩,⟨Z517,(R u62 Z1513 62),(R (R Z2645 u116 116) u123 123),Z3902⟩,⟨Z747,(R u50 (R u42 Z1732 42) 50),(R u57 Z2921 57),Z3986⟩,⟨Z983,(R u37 Z1974 37),Z3495,Z4080⟩⟩,⟨⟨Z177,Z1229,Z2414,Z3782⟩,⟨Z545,Z1566,(R u37 (R u21 Z2719 21) 37),(R Z3923 u90 90)⟩,⟨Z794,Z1796,(R u62 (R u57 Z3112 57) 62),Z4016⟩,⟨(R u21 Z1044 21),(R (R Z2035 u38 38) u48 48),Z3525,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1107 85),(R u46 (R u42 Z2118 42) 46),Z3613⟩,⟨Z334,(R Z1364 u28 28),(R u50 Z2545 50),Z3835⟩,⟨Z578,Z1599,Z2825,(R Z3948 u14 14)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1865 u108 108) u116 116),Z3317,(R (R Z4041 u48 48) u90 90)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),Z2193,Z3661⟩,⟨Z459,(R u21 Z1449 21),Z2604,Z3881⟩,⟨(R Z665 u69 69),(R Z1656 u128 128),(R Z2880 u64 64),Z3969⟩,⟨Z943,(R u101 Z1935 101),Z3424,Z4064⟩⟩,⟨⟨Z151,Z1202,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3718⟩,⟨Z521,Z1540,(R u50 Z2651 50),Z3906⟩,⟨Z757,(R (R Z1763 u106 106) u114 114),(R u57 Z2925 57),Z3993⟩,⟨Z990,(R u101 Z1987 101),Z3506,(R Z4086 u48 48)⟩⟩,⟨⟨Z182,(R u57 Z1242 57),Z2418,Z3787⟩,⟨Z550,Z1572,Z2753,Z3927⟩,⟨Z806,Z1801,(R u62 (R u46 Z3168 46) 62),Z4020⟩,⟨(R u85 Z1060 85),Z2046,Z3546,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1129,(R u46 (R u42 Z2128 42) 46),Z3618⟩,⟨Z378,(R u92 Z1372 92),(R u50 Z2554 50),Z3854⟩,⟨(R Z589 u28 28),Z1614,Z2838,(R Z3954 u14 14)⟩,⟨(R u50 Z896 50),(R (R Z1870 u108 108) u116 116),Z3322,(R Z4046 u90 90)⟩⟩,⟨⟨(R u65 Z115 65),Z1182,Z2214,Z3668⟩,⟨Z473,(R u85 Z1481 85),Z2618,Z3885⟩,⟨Z699,(R u37 (R u1 Z1677 1) 37),(R Z2885 u64 64),Z3975⟩,⟨Z953,(R Z1957 u110 110),Z3436,Z4069⟩⟩,⟨⟨Z159,Z1216,Z2401,Z3724⟩,⟨Z530,Z1557,(R u50 Z2659 50),Z3912⟩,⟨Z770,Z1773,(R (R u57 Z2929 57) u58 58),(R Z3999 u48 48)⟩,⟨(R Z1013 u28 28),(R u101 Z1998 101),Z3512,Z4093⟩⟩,⟨⟨Z187,Z1256,Z2425,Z3799⟩,⟨Z556,Z1583,(R u62 (R u50 Z2771 50) 62),Z3933⟩,⟨Z813,Z1814,(R Z3232 u64 64),(R Z4025 u48 48)⟩,⟨(R u85 Z1065 85),Z2050,Z3566,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4140 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2055,Z3574⟩,⟨Z284,(R (R Z1311 u28 28) u58 58),(R (R Z2483 u108 108) u110 110),Z3827⟩,⟨Z561,Z1589,Z2811,(R Z3940 u14 14)⟩,⟨Z821,Z1839,Z3237,Z4033⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1142 21),Z2175,Z3651⟩,⟨Z403,(R u124 (R u92 Z1429 92) 124),(R (R u50 Z2565 50) u58 58),Z3874⟩,⟨Z618,(R Z1630 u64 64),Z2850,Z3962⟩,⟨(R u50 Z901 50),(R u101 Z1894 101),Z3337,Z4053⟩⟩,⟨⟨(R u65 Z127 65),Z1193,(R (R Z2221 u108 108) u123 123),Z3707⟩,⟨Z513,(R u62 Z1504 62),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3899⟩,⟨(R Z723 u110 110),(R u50 (R u42 Z1726 42) 50),(R (R Z2911 u116 116) u128 128),(R Z3983 u90 90)⟩,⟨Z962,(R u37 Z1970 37),Z3467,Z4075⟩⟩,⟨⟨Z173,Z1223,Z2411,Z3776⟩,⟨Z541,Z1562,Z2700,Z3920⟩,⟨Z782,Z1785,(R u57 Z3014 57),Z4009⟩,⟨(R u92 Z1023 92),Z2021,Z3521,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),(R u57 (R u42 Z2067 42) 57),Z3579⟩,⟨Z300,Z1352,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3831⟩,⟨Z569,Z1596,Z2815,(R Z3945 u14 14)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1843,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4037 u90 90)⟩⟩,⟨⟨Z88,(R u85 Z1159 85),Z2188,Z3656⟩,⟨(R u65 Z434 65),(R u124 (R u92 Z1440 92) 124),Z2598,Z3878⟩,⟨Z647,(R u92 Z1637 92),Z2859,Z3966⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z3353,Z4059⟩⟩,⟨⟨Z141,Z1199,Z2232,Z3713⟩,⟨Z518,(R u62 Z1515 62),(R (R Z2646 u113 113) u123 123),Z3903⟩,⟨Z751,Z1751,(R u57 Z2922 57),Z3987⟩,⟨Z985,Z1983,Z3500,Z4083⟩⟩,⟨⟨Z178,Z1230,Z2415,Z3783⟩,⟨Z546,Z1569,(R u37 (R u21 Z2720 21) 37),Z3924⟩,⟨(R (R Z801 u14 14) u48 48),Z1797,(R u57 Z3118 57),(R Z4017 u90 90)⟩,⟨(R u21 Z1050 21),Z2042,Z3531,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4161,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),(R u42 Z2119 42),Z3614⟩,⟨Z335,(R Z1365 u28 28),(R u50 Z2548 50),Z3839⟩,⟨(R Z586 u28 28),Z1600,Z2829,(R Z3949 u14 14)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1867 u116 116),Z3318,(R Z4043 u90 90)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1169 85),Z2194,Z3663⟩,⟨Z462,(R u21 Z1452 21),Z2606,Z3882⟩,⟨(R Z666 u69 69),Z1659,(R Z2881 u64 64),Z3971⟩,⟨Z944,(R u101 Z1937 101),Z3432,Z4065⟩⟩,⟨⟨Z155,Z1205,Z2382,Z3719⟩,⟨Z522,Z1553,Z2653,Z3908⟩,⟨Z762,Z1765,(R u57 Z2926 57),Z3994⟩,⟨Z992,(R u101 Z1995 101),Z3508,Z4089⟩⟩,⟨⟨Z183,(R u57 Z1245 57),Z2420,Z3789⟩,⟨Z551,Z1574,(R u62 (R u50 Z2764 50) 62),Z3928⟩,⟨Z807,Z1808,(R u62 (R u46 Z3178 46) 62),Z4021⟩,⟨(R u85 Z1061 85),Z2047,Z3560,Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1130 21),(R u46 (R u42 Z2130 42) 46),Z3619⟩,⟨Z396,(R u92 Z1373 92),(R u50 Z2557 50),Z3861⟩,⟨(R Z590 u28 28),Z1620,Z2839,(R Z3955 u14 14)⟩,⟨Z897,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3325,(R Z4049 u90 90)⟩⟩,⟨⟨(R u65 Z116 65),Z1187,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3670⟩,⟨(R u42 Z474 42),(R u85 Z1487 85),Z2619,Z3886⟩,⟨Z718,(R u37 (R u1 Z1678 1) 37),(R (R Z2906 u116 116) u128 128),Z3977⟩,⟨Z954,(R u37 Z1959 37),Z3437,(R Z4070 u48 48)⟩⟩,⟨⟨Z160,Z1217,Z2402,Z3752⟩,⟨Z531,Z1558,(R u50 Z2660 50),Z3914⟩,⟨Z772,Z1774,(R u57 Z3010 57),(R Z4000 u48 48)⟩,⟨(R Z1014 u28 28),(R u101 Z2000 101),Z3514,Z4095⟩⟩,⟨⟨Z188,Z1293,Z2426,Z3820⟩,⟨Z557,Z1585,Z2795,Z3934⟩,⟨Z815,Z1817,(R Z3233 u64 64),Z4027⟩,⟨(R u85 Z1066 85),Z2051,Z3568,(R Z4134 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),Z2056,Z3575⟩,⟨Z287,(R (R Z1312 u28 28) u58 58),(R (R (R Z2484 u108 108) u110 110) u128 128),Z3828⟩,⟨Z562,Z1591,Z2812,(R Z3942 u14 14)⟩,⟨Z822,Z1840,Z3257,(R Z4034 u90 90)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1144 21),Z2177,Z3652⟩,⟨Z405,(R u124 (R u92 Z1430 92) 124),(R (R u50 Z2566 50) u58 58),Z3875⟩,⟨(R (R (R Z640 u5 5) u14 14) u45 45),(R (R Z1631 u28 28) u64 64),Z2855,Z3963⟩,⟨(R u50 Z903 50),(R u101 Z1895 101),Z3339,Z4055⟩⟩,⟨⟨(R u65 Z128 65),Z1195,(R (R Z2222 u105 105) u123 123),Z3708⟩,⟨Z515,(R u62 Z1507 62),(R (R Z2643 u113 113) u116 116),Z3900⟩,⟨Z724,(R u42 Z1727 42),(R u57 Z2919 57),(R Z3984 u90 90)⟩,⟨Z969,(R u37 Z1971 37),Z3472,Z4078⟩⟩,⟨⟨Z174,Z1224,Z2412,Z3778⟩,⟨Z542,Z1563,(R u37 (R u21 Z2710 21) 37),Z3921⟩,⟨Z783,Z1787,(R u57 Z3015 57),Z4010⟩,⟨(R u92 Z1032 92),Z2030,Z3522,(R Z4105 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4154,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1102,(R u57 (R u42 Z2074 42) 57),Z3591⟩,⟨Z320,(R Z1362 u28 28),(R u57 (R u50 Z2490 50) 57),Z3832⟩,⟨Z572,Z1597,Z2823,(R Z3946 u14 14)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1844,(R (R Z3261 u125 125) u128 128),(R Z4038 u90 90)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1166 85),Z2191,Z3658⟩,⟨(R u65 Z443 65),(R u92 (R Z1441 u90 90) 92),Z2600,Z3879⟩,⟨Z648,(R u92 Z1643 92),Z2863,Z3967⟩,⟨Z941,(R u101 Z1932 101),Z3372,Z4060⟩⟩,⟨⟨Z149,Z1200,(R u42 Z2238 42),Z3715⟩,⟨Z519,(R u62 Z1518 62),(R u50 Z2648 50),Z3904⟩,⟨Z753,(R (R Z1759 u106 106) u114 114),(R u57 Z2923 57),Z3988⟩,⟨Z988,(R u101 Z1985 101),Z3501,Z4084⟩⟩,⟨⟨Z180,Z1231,Z2416,Z3784⟩,⟨Z547,Z1570,(R u101 (R u85 Z2736 85) 101),Z3925⟩,⟨Z804,Z1799,(R u62 (R u46 Z3166 46) 62),Z4018⟩,⟨(R u21 Z1057 21),Z2043,Z3539,Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4164,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1110 85),(R u46 (R u42 Z2122 42) 46),Z3615⟩,⟨(R Z349 u69 69),(R Z1366 u28 28),(R u50 Z2551 50),Z3840⟩,⟨Z587,Z1606,Z2832,(R Z3951 u14 14)⟩,⟨Z883,(R (R Z1868 u108 108) u116 116),Z3319,(R Z4044 u90 90)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1170 85),Z2195,Z3665⟩,⟨(R u42 Z463 42),Z1470,Z2615,Z3883⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1666 1) 37),Z2882,(R Z3972 u48 48)⟩,⟨Z945,(R u101 Z1938 101),Z3433,Z4066⟩⟩,⟨⟨Z156,Z1206,Z2399,Z3721⟩,⟨Z525,Z1554,Z2654,(R Z3909 u48 48)⟩,⟨Z763,Z1770,(R u57 Z2927 57),Z3997⟩,⟨(R Z1010 u28 28),(R u101 Z1996 101),Z3509,Z4090⟩⟩,⟨⟨Z185,(R u57 Z1248 57),Z2421,Z3791⟩,⟨Z554,Z1577,(R u50 Z2766 50),Z3930⟩,⟨Z810,Z1811,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4022⟩,⟨(R u85 Z1062 85),Z2048,Z3563,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1131 21),(R u46 (R u42 Z2135 42) 46),Z3620⟩,⟨Z400,(R u92 Z1375 92),(R u50 Z2560 50),Z3866⟩,⟨(R Z591 u28 28),(R Z1627 u28 28),Z2840,(R Z3957 u14 14)⟩,⟨(R u50 Z898 50),(R u101 Z1889 101),Z3327,Z4050⟩⟩,⟨⟨(R u65 Z117 65),Z1189,(R (R Z2218 u105 105) u108 108),Z3680⟩,⟨(R u42 Z475 42),(R (R Z1496 u89 89) u125 125),Z2620,Z3895⟩,⟨(R Z719 u110 110),(R u101 (R u65 Z1692 65) 101),(R (R Z2907 u116 116) u128 128),Z3980⟩,⟨Z956,(R u37 Z1960 37),Z3439,Z4072⟩⟩,⟨⟨Z161,Z1218,(R (R Z2404 u45 45) u48 48),Z3756⟩,⟨Z532,Z1559,(R u50 Z2663 50),Z3917⟩,⟨Z773,Z1775,(R u57 Z3011 57),Z4003⟩,⟨(R Z1015 u28 28),Z2011,Z3515,Z4096⟩⟩,⟨⟨Z192,Z1296,Z2427,Z3823⟩,⟨Z558,Z1586,(R (R Z2801 u114 114) u126 126),Z3935⟩,⟨Z816,Z1818,(R Z3234 u64 64),Z4028⟩,⟨(R u85 Z1068 85),Z2052,Z3569,(R Z4135 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4149,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),Z2057,Z3577⟩,⟨Z288,(R (R Z1314 u28 28) u58 58),(R (R Z2485 u110 110) u128 128),Z3829⟩,⟨Z563,Z1592,Z2813,(R Z3943 u14 14)⟩,⟨Z823,Z1841,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4035 u90 90)⟩⟩,⟨⟨(R u65 Z70 65),Z1154,Z2179,Z3653⟩,⟨Z406,(R u124 (R u92 Z1438 92) 124),(R (R u50 Z2567 50) u58 58),Z3876⟩,⟨(R (R (R Z643 u5 5) u14 14) u45 45),(R (R Z1632 u28 28) u64 64),Z2856,(R Z3964 u90 90)⟩,⟨Z904,(R u101 Z1896 101),Z3341,(R Z4056 u48 48)⟩⟩,⟨⟨(R u65 Z129 65),Z1196,(R u42 Z2225 42),Z3710⟩,⟨Z516,Z1511,(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z3901 u90 90)⟩,⟨Z734,(R u50 Z1728 50),(R u57 Z2920 57),Z3985⟩,⟨Z971,(R u37 Z1972 37),Z3491,Z4079⟩⟩,⟨⟨Z176,Z1227,Z2413,Z3780⟩,⟨Z543,Z1565,(R u37 (R u21 Z2716 21) 37),Z3922⟩,⟨Z785,Z1788,(R u62 (R u57 Z3106 57) 62),Z4015⟩,⟨(R Z1038 u116 116),(R (R Z2033 u38 38) u48 48),Z3524,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4155,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R u57 Z2080 57),Z3610⟩,⟨Z331,(R Z1363 u28 28),(R u50 Z2542 50),Z3833⟩,⟨Z576,Z1598,Z2824,(R Z3947 u14 14)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1851,(R (R Z3263 u123 123) u125 125),(R Z4040 u90 90)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1167 85),Z2192,Z3660⟩,⟨(R (R Z455 u89 89) u105 105),Z1447,Z2601,Z3880⟩,⟨Z650,(R u92 Z1649 92),Z2866,Z3968⟩,⟨Z942,(R u101 Z1934 101),Z3399,Z4061⟩⟩,⟨⟨Z150,Z1201,(R u101 Z2317 101),Z3716⟩,⟨Z520,Z1529,(R u50 Z2650 50),Z3905⟩,⟨Z756,(R (R Z1762 u106 106) u114 114),(R u57 Z2924 57),Z3991⟩,⟨Z989,(R u101 Z1986 101),Z3505,(R Z4085 u48 48)⟩⟩,⟨⟨Z181,(R u57 Z1239 57),Z2417,Z3786⟩,⟨Z548,Z1571,(R u101 (R u85 Z2742 85) 101),Z3926⟩,⟨Z805,Z1800,(R u62 Z3167 62),Z4019⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2045,Z3545,(R Z4124 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1112 85),(R u46 (R u42 Z2124 42) 46),Z3616⟩,⟨(R Z352 u69 69),Z1367,(R u50 Z2553 50),Z3841⟩,⟨(R Z588 u28 28),Z1608,Z2837,(R (R Z3952 u14 14) u48 48)⟩,⟨Z894,(R (R Z1869 u108 108) u116 116),Z3321,(R Z4045 u90 90)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1171 85),Z2196,Z3666⟩,⟨(R u42 Z469 42),(R u85 Z1475 85),Z2616,Z3884⟩,⟨Z698,(R u37 (R u1 Z1672 1) 37),(R Z2884 u64 64),Z3974⟩,⟨Z946,(R u101 Z1941 101),Z3434,Z4067⟩⟩,⟨⟨Z158,Z1215,Z2400,Z3722⟩,⟨Z528,Z1556,Z2657,Z3911⟩,⟨Z768,Z1771,(R u57 Z2928 57),Z3998⟩,⟨(R Z1011 u28 28),(R u101 Z1997 101),Z3510,Z4092⟩⟩,⟨⟨Z186,(R u57 Z1251 57),Z2424,Z3792⟩,⟨Z555,Z1579,(R u62 Z2768 62),(R Z3931 u48 48)⟩,⟨Z812,Z1813,Z3211,Z4024⟩,⟨(R u85 Z1064 85),Z2049,Z3564,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1133 21),(R (R u42 Z2141 42) u58 58),Z3642⟩,⟨Z401,(R (R Z1393 u89 89) u123 123),(R (R u50 Z2562 50) u58 58),Z3868⟩,⟨(R u92 Z597 92),(R (R Z1628 u28 28) u64 64),Z2841,(R Z3960 u14 14)⟩,⟨(R u50 Z899 50),(R u101 Z1890 101),Z3328,Z4051⟩⟩,⟨⟨(R u65 Z118 65),Z1190,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3689⟩,⟨(R u42 Z479 42),Z1500,Z2639,(R Z3896 u14 14)⟩,⟨(R Z720 u110 110),(R u101 (R u65 Z1698 65) 101),(R Z2908 u116 116),Z3981⟩,⟨Z957,(R u37 Z1961 37),Z3443,Z4073⟩⟩,⟨⟨Z162,Z1221,(R (R Z2406 u45 45) u48 48),Z3763⟩,⟨Z533,Z1560,Z2666,(R Z3918 u14 14)⟩,⟨Z775,Z1782,(R u57 Z3012 57),Z4004⟩,⟨(R u92 Z1020 92),Z2017,Z3517,Z4101⟩⟩,⟨⟨Z193,Z1305,Z2434,Z3824⟩,⟨Z559,Z1587,(R (R Z2804 u114 114) u126 126),Z3936⟩,⟨Z818,Z1819,(R Z3235 u64 64),Z4029⟩,⟨(R u85 Z1073 85),Z2053,Z3570,(R Z4136 u48 48)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
