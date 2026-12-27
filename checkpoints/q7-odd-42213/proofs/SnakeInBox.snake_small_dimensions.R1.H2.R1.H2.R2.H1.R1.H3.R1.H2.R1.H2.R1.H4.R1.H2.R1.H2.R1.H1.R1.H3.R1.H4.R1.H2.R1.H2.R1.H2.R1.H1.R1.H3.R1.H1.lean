import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2687892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211553) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (lf 1630403) (lf 123710025195735)) (node (node (lf 110512261111941) (lf 3162443) (lf 110512261111941) (lf 110512261111941)) (node (lf 1532079) (lf 15436636262) (lf 1532079) (lf 1532079)) (lf 119310502109321) (lf 57731273269289)) (node (node (lf 7822230220957885309060) (lf 3539321) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751733905) (lf 53331750395977) (lf 132507191861423)) (node (node (lf 120409073901723) (lf 109961632350236) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 123709622493385) (lf 1720442135247568958))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 56628003282983) (lf 116560312827956) (lf 56628003282983) (lf 56628003282983)) (lf 117111478853765) (lf 1013431976714764496)) (node (node (lf 112710479126669) (lf 3408215) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185293) (lf 131954818023496) (lf 11611185293) (lf 11611185293)) (lf 1695939) (lf 132506789404841)) (node (node (lf 47832446984199) (lf 86871082516496) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 132506252353741) (lf 1085498367650955440)) (node (node (lf 990878240020267148) (lf 109961766567966) (lf 990878240020267148) (lf 990878240020267148)) (lf 139101174472885) (lf 6241869851) (lf 8121098337))) (node (node (node (lf 4764803079) (lf 3522869) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 123157516910646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47834057990151) (lf 13134568226422340206628)) (node (node (lf 113810124955783) (lf 3342691) (lf 113810124955783) (lf 113810124955783)) (node (lf 91277957943850287122137102) (lf 15772336214) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14027432133) (lf 1925227)) (node (node (lf 6715326495144419672198) (lf 136349106503696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953510041) (lf 1531274456545771588) (lf 1876181)) (node (node (lf 122606218076311) (lf 12215148598) (lf 122606218076311) (lf 122606218076311)) (lf 4228341815) (lf 68725987057693) (lf 3358983))) (node (node (node (lf 40133852209159) (lf 3506497) (lf 40133852209159) (lf 40133852209159)) (node (lf 15637749927) (lf 12885778496) (lf 15637749927) (lf 15637749927)) (lf 1646665) (lf 128108608413863)) (node (node (lf 1812127763) (lf 3342701) (lf 1812127763) (lf 1812127763)) (node (lf 26941055115281) (lf 138553766936676) (lf 26941055115281) (lf 26941055115281)) (lf 7449862223) (lf 132507057823917)) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (lf 1116998272919437464) (lf 122609976533143) (lf 68727732019293)) (node (node (lf 18143888220177) (lf 15435874339) (lf 18143888220177) (lf 18143888220177)) (lf 35738356260897) (lf 139103322218653) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 55528088969221) (lf 125355600674856) (lf 55528088969221) (lf 55528088969221)) (lf 55531042054213) (lf 123710025097375)) (node (node (lf 6198790635083801870468) (lf 3293515) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944579064430754) (lf 16107724912) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 8560262138234951729288) (lf 66527500738633)) (node (node (lf 47830433718291) (lf 3441021) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 62127843385361) (lf 1076488969238724782)) (node (node (lf 981886983818403986) (lf 125354795368476) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311925) (lf 119311307448473) (lf 1024065))) (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (lf 8412670172896167502018) (lf 123709958062288)) (node (node (lf 918828892453707908) (lf 3359067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218125) (lf 123159530176596) (lf 15906218125) (lf 15906218125)) (lf 1925339) (lf 136905372803301)) (node (node (lf 118207768879251) (lf 100065222246416) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036711958) (lf 123709085524113) (lf 1007667)) (node (node (lf 990895282651824268) (lf 125354929586206) (lf 990895282651824268) (lf 990895282651824268)) (lf 139100905906333) (lf 104576584825608357357961242) (lf 3162371))) (node (node (node (lf 79187223900077411688054791) (lf 3473719) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727112241161) (lf 15772074038) (lf 57727112241161) (lf 57727112241161)) (lf 98531217821735768159698950) (lf 15906676933)) (node (node (lf 927837191354310790) (lf 3457381) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11745419407) (lf 125359358771296) (lf 11745419407) (lf 11745419407)) (lf 15906480325) (lf 1007723)) (node (node (lf 1253401) (lf 10200834072) (lf 1253401) (lf 1253401)) (lf 16711606425) (lf 186923151433796) (lf 25233924200)) (node (node (lf 999886538786652302) (lf 1335363) (lf 999886538786652302) (lf 999886538786652302)) (lf 4228243487) (lf 105181121531399715726917660) (lf 3326217))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637815465) (lf 138551351017536) (lf 15637815465) (lf 15637815465)) (lf 44535120437257) (lf 1071984270166769830)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 62125695639569) (lf 136354877866086) (lf 62125695639569) (lf 62125695639569)) (lf 14027448463) (lf 139104127590605)) (node (node (lf 10404368998033204142098) (lf 131951596797976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228358203) (lf 118761685827734) (lf 68726792364093)) (node (node (lf 35736342700049) (lf 1925283) (lf 35736342700049) (lf 35736342700049)) (lf 4362477601) (lf 1826911) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 131952670539816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55531042021381) (lf 1004422578034032798)) (node (node (lf 7379454317793767399556) (lf 3293521) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7315267629) (lf 16913031292) (lf 7315267629) (lf 7315267629)) (lf 745549) (lf 66528037642281)) (node (node (lf 30238247673863) (lf 3408255) (lf 30238247673863) (lf 30238247673863)) (lf 3691405331) (lf 123709085573321) (lf 132507192107185)) (node (node (lf 51131384569883) (lf 138548935098396) (lf 51131384569883) (lf 51131384569883)) (lf 68723570745373) (lf 136903761928345) (lf 925793))) (node (node (node (lf 10000375941) (lf 3178801) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 136351522422836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 43432789811215) (lf 3342685) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228259887) (lf 15772319828) (lf 4228259887) (lf 4228259887)) (lf 6241787981) (lf 128108474212521)) (node (node (lf 118209782161559) (lf 109960827043856) (lf 118209782161559) (lf 118209782161559)) (lf 12819292327) (lf 5839167571) (lf 1666398938913718322)) (node (node (lf 52231030448159) (lf 131951999451166) (lf 52231030448159) (lf 52231030448159)) (lf 35738356244535) (lf 122060556427418) (lf 3252619))) (node (node (node (lf 13355786375) (lf 3178813) (lf 13355786375) (lf 13355786375)) (node (lf 10920940892388331929636) (lf 12885450816) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 118210990497927) (lf 57731273252903)) (node (node (lf 82209907356971112272592904) (lf 3408231) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16040452239) (lf 131956428636256) (lf 16040452239) (lf 16040452239)) (lf 15906480269) (lf 68727060930661)) (node (node (lf 153933305790472) (lf 100065759117336) (lf 153933305790472) (lf 153933305790472)) (lf 12148088985) (lf 1540282755446358086) (lf 1024123)) (node (node (lf 18144022470681) (lf 14227767331) (lf 18144022470681) (lf 18144022470681)) (lf 106115691372719) (lf 139103053766869) (lf 3522833))) (node (node (node (lf 79791760605864921497911300) (lf 3227975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 483375) (lf 14228676692) (lf 483375) (lf 483375)) (lf 99135754491495030974873608) (lf 62129454243941)) (node (node (lf 86321931657349) (lf 3506547) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783057) (lf 16643981419) (lf 106114751783057) (lf 106114751783057)) (lf 16040845519) (lf 1957999)) (node (node (lf 87421711769747) (lf 10469269532) (lf 87421711769747) (lf 87421711769747)) (lf 8254873627) (lf 136903762043093) (lf 16980353213)) (node (node (lf 1335331) (lf 16644333688) (lf 1335331) (lf 1335331)) (lf 12953559217) (lf 53332690001951) (lf 3375389)))) (node (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 105565196386356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 117111747322053) (lf 12986944728738600452128)) (node (node (lf 9887797121270329483268) (lf 3473749) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7315234829) (lf 125357748158536) (lf 7315234829) (lf 7315234829)) (lf 1695949) (lf 132506789404901)) (node (node (lf 47830836371475) (lf 3244417) (lf 47830836371475) (lf 47830836371475)) (lf 169328817643570) (lf 132505178595473) (lf 1085498367919587536)) (node (node (lf 10478164998020239958042) (lf 100066161770526) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 139101174472891) (lf 9150593986187708924056) (lf 8389599297))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774343) (lf 13087719478) (lf 127004935774343) (lf 127004935774343)) (lf 56630687899719) (lf 55531981545509)) (node (node (lf 87420906365063) (lf 3514795) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449468967) (lf 123159664394326) (lf 7449468967) (lf 7449468967)) (lf 7315497029) (lf 9150666052579048063176)) (node (node (lf 100615985488007) (lf 125353990062096) (lf 100615985488007) (lf 100615985488007)) (lf 12953510069) (lf 5839151123) (lf 2039989)) (node (node (lf 86441664369572614550765582) (lf 11275624488) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4362592311) (lf 51133398294557) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3309887) (lf 13355901063) (lf 13355901063)) (node (lf 11342766245) (lf 117660629778496) (lf 11342766245) (lf 11342766245)) (lf 127008023044231) (lf 13208364209916567371814)) (node (node (lf 936845489248256140) (lf 3178857) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 26941189333009) (lf 15301697636) (lf 26941189333009) (lf 26941189333009)) (lf 6376005711) (lf 68726792429613)) (node (node (lf 14563877015) (lf 109961363914776) (lf 14563877015) (lf 14563877015)) (lf 16711688361) (lf 12617996332616565440534) (lf 1007675)) (node (node (lf 35736342749209) (lf 15033172003) (lf 35736342749209) (lf 35736342749209)) (lf 105015642808479) (lf 139103322218709) (lf 3211543))) (node (node (node (lf 110512261111943) (lf 3408201) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433773) (lf 15033983072) (lf 1433773) (lf 1433773)) (lf 119310502125765) (lf 62129454243913)) (node (node (lf 6641530511650192507012) (lf 3408249) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833321) (lf 136355548954736) (lf 132503030833321) (lf 132503030833321)) (lf 1712209) (lf 7449731119)) (node (node (lf 120407060603027) (lf 100066027552796) (lf 120407060603027) (lf 120407060603027)) (lf 12819325083) (lf 123709622509721) (lf 1007679)) (node (node (lf 811043) (lf 100066832859176) (lf 811043) (lf 811043)) (lf 581699) (lf 52232909938719) (lf 3522845))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 116559507521576) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 123710025195679)) (node (node (lf 110511187435657) (lf 3195211) (lf 110511187435657) (lf 110511187435657)) (node (lf 1925295) (lf 1925187) (lf 1925295) (lf 1925295)) (lf 8560262142083443769540) (lf 66528037642341)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 44535388905489) (lf 131407143362735)) (node (node (lf 120409073868947) (lf 116558702215196) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 136904298930389) (lf 1024121))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 30239321546759) (lf 117659824472116) (lf 30239321546759) (lf 30239321546759)) (lf 125907571875973) (lf 1013431976714764496)) (node (node (lf 112711552966797) (lf 3473751) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906218149) (lf 136352864600136) (lf 15906218149) (lf 15906218149)) (lf 1794255) (lf 136904835915977)) (node (node (lf 84022336846697872777953286) (lf 10939924496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 30239992635415) (lf 123709085556881) (lf 1085497268139327664)) (node (node (lf 990895282651873428) (lf 116558836432926) (lf 990895282651873428) (lf 990895282651873428)) (lf 106115557073053) (lf 6376087635) (lf 8121098305))) (node (node (node (lf 2617434119) (lf 3359031) (lf 2617434119) (lf 2617434119)) (node (lf 1384489) (lf 125356540198966) (lf 1384489) (lf 1384489)) (lf 56630687883271) (lf 13134550210374361710628)) (node (node (lf 113811198828687) (lf 3375461) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 14832771277) (lf 893035)) (node (node (lf 7895918115861830975622) (lf 138548129792016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711688375) (lf 186923151433810) (lf 1876149)) (node (node (lf 105014032031887) (lf 12885426211) (lf 105014032031887) (lf 105014032031887)) (lf 34638307647519) (lf 68725718556749) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 3547567) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879653541) (lf 15772155968) (lf 11879653541) (lf 11879653541)) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 3422740499) (lf 3244399) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672361) (lf 15435915366) (lf 62125695672361) (lf 62125695672361)) (lf 14027448519) (lf 139104396091597)) (node (node (lf 17044376608787) (lf 126454038577176) (lf 17044376608787) (lf 17044376608787)) (lf 1116992775226982552) (lf 122060287959238) (lf 8389501021)) (node (node (lf 35736342732825) (lf 15436374118) (lf 35736342732825) (lf 35736342732825)) (lf 4362592317) (lf 139103053717709) (lf 3473689)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 126455112319016) (lf 55528894341157) (lf 55528894341157)) (lf 46734143692805) (lf 122610245099679)) (node (node (lf 7379382255801213173892) (lf 3342667) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 16643981379) (lf 1417261) (lf 1417261)) (lf 8560262142083443769480) (lf 66527500738601)) (node (node (lf 17044108140551) (lf 3539325) (lf 17044108140551) (lf 17044108140551)) (lf 3959857203) (lf 62128917192721) (lf 1974385)) (node (node (lf 981886983952621714) (lf 126454307012636) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538661785629) (lf 136904298930377) (lf 991345))) (node (node (node (lf 10000343173) (lf 3408175) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137479) (lf 12080472116) (lf 56628540137479) (lf 56628540137479)) (lf 7822338331541218279556) (lf 123709823844560)) (node (node (lf 1171471) (lf 3178845) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 125358553464916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1053962173398220994) (lf 132506789388489)) (node (node (lf 87421443301511) (lf 105562780467216) (lf 87421443301511) (lf 87421443301511)) (lf 1396146124410372118) (lf 132505178546321) (lf 811091)) (node (node (lf 1302559) (lf 126454441230366) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 14967087323) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 131953610063926) (lf 57727112224777) (lf 57727112224777)) (lf 118211393167559) (lf 130307497435301)) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 126458870415456) (lf 16040452263) (lf 16040452263)) (lf 13758931085) (lf 1941739)) (node (node (lf 18143619768329) (lf 10939990040) (lf 18143619768329) (lf 18143619768329)) (lf 12953493673) (lf 990910679573102740) (lf 16712016089)) (node (node (lf 999903581552459926) (lf 1597603) (lf 999903581552459926) (lf 999903581552459926)) (lf 96111964126363120197550110) (lf 123709890978005) (lf 3178765))) (node (node (node (lf 40133852274697) (lf 3293509) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637749897) (lf 13422362691) (lf 15637749897) (lf 15637749897)) (lf 57729259970569) (lf 127558852591782)) (node (node (lf 86321931657363) (lf 3359091) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494649641645491191824) (lf 138553901154406) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14966972615) (lf 139104127590573)) (node (node (lf 10404369013426501156891) (lf 136349643374616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094124083) (lf 122060220711062) (lf 14020088513050138345532)) (node (node (lf 53328528744465) (lf 16107044899) (lf 53328528744465) (lf 53328528744465)) (lf 11806208975238779502624) (lf 6510338139) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 136350717116456) (lf 125905692598437) (lf 125905692598437)) (lf 97926090784102505085681668) (lf 1843297)) (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 4094009381) (lf 116561655005256) (lf 4094009381) (lf 4094009381)) (lf 745551) (lf 62129453998121)) (node (node (lf 47830433718279) (lf 3441023) (lf 47830433718279) (lf 47830433718279)) (lf 92484965266054652776169490) (lf 132505178595529) (lf 132507191877809)) (node (node (lf 51131384602653) (lf 10940039198) (lf 51131384602653) (lf 51131384602653)) (lf 95509714830349899919622172) (lf 9150593986187843240136) (lf 925761))) (node (node (node (lf 11074117765) (lf 3277107) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 138550545711156) (lf 100617059377319) (lf 100617059377319)) (lf 1630279) (lf 59930430972003)) (node (node (lf 43432789794823) (lf 3318163) (lf 43432789794823) (lf 43432789794823)) (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 7315529805) (lf 136905372803273)) (node (node (lf 100615985488019) (lf 116557896908816) (lf 100615985488019) (lf 100615985488019)) (lf 12819292311) (lf 6107603027) (lf 2072825)) (node (node (lf 34636696870935) (lf 136350046027806) (lf 34636696870935) (lf 34636696870935)) (lf 4362592315) (lf 1810525) (lf 3260675))) (node (node (node (lf 11208351879) (lf 3277117) (lf 11208351879) (lf 11208351879)) (node (lf 10920940888539839889416) (lf 13087801408) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 127007083520135) (lf 61029808365639)) (node (node (lf 82209907429028706310520840) (lf 3457383) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 8781505959783715618958) (lf 136354475212896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8707854109071898083468) (lf 62129722662989)) (node (node (lf 1261025489527685128) (lf 105563317338136) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711590057) (lf 1540282755446358038) (lf 8389615707)) (node (node (lf 18144022470673) (lf 14228414548) (lf 18144022470673) (lf 18144022470673)) (lf 106115691372703) (lf 121510733455517) (lf 3358995))) (node (node (node (lf 79791760605869319544422404) (lf 3293511) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 876591) (lf 14362001475) (lf 876591) (lf 876591)) (lf 12101532526851584983048) (lf 66527500755045)) (node (node (lf 117108525703317) (lf 3539315) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 16644923512) (lf 132504104607919) (lf 132504104607919)) (lf 14966972559) (lf 7584211047)) (node (node (lf 102815008792731) (lf 10940022812) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550665754) (lf 119311441764505) (lf 139104127525053)) (node (node (lf 303139) (lf 16912449571) (lf 303139) (lf 303139)) (lf 106115624304816) (lf 6510338127) (lf 3391773)))) (node (node (node (node (lf 873787397950718084) (lf 3506473) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 12080144436) (lf 1368103) (lf 1368103)) (lf 125907840344261) (lf 123710025212121)) (node (node (lf 9887797121271134789636) (lf 3490133) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879686309) (lf 126457259802696) (lf 11879686309) (lf 11879686309)) (lf 1679555) (lf 136904835916005)) (node (node (lf 47832446984211) (lf 3309953) (lf 47832446984211) (lf 47832446984211)) (lf 169328347856932) (lf 123709085556937) (lf 1085498367919587504)) (node (node (lf 10478164998020038606860) (lf 105563719991326) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139100906021021) (lf 1794139) (lf 8389533793))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (lf 47833655336967) (lf 57731139018789)) (node (node (lf 96217938927759) (lf 3539297) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228243471) (lf 125358687682646) (lf 4228243471) (lf 4228243471)) (lf 5167947789) (lf 9150666052579048063144)) (node (node (lf 118208171532423) (lf 9664552976) (lf 118208171532423) (lf 118208171532423)) (lf 12282405033) (lf 6107586579) (lf 2072805)) (node (node (lf 86441664369572064459407374) (lf 12080021539) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4362592303) (lf 53332555767885) (lf 3416479))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 11879653543) (lf 123158187999296) (lf 11879653543) (lf 11879653543)) (lf 7896134315035445444742) (lf 13208337187768711561254)) (node (node (lf 936845489248256136) (lf 3211625) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 62125695688745) (lf 15772450916) (lf 62125695688745) (lf 62125695688745)) (lf 7449747535) (lf 110016824881924623630434348)) (node (node (lf 14563877013) (lf 116558433779736) (lf 14563877013) (lf 14563877013)) (lf 16711688345) (lf 122610110881991) (lf 8255135803)) (node (node (lf 53328528793625) (lf 15033720928) (lf 53328528793625) (lf 53328528793625)) (lf 864796144299262110) (lf 123709890928797) (lf 3277079))) (node (node (node (lf 92918464454789) (lf 3457353) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417379) (lf 15301640259) (lf 1417379) (lf 1417379)) (lf 128107668906183) (lf 62129454243881)) (node (node (lf 7822230220957885309074) (lf 3449251) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766673) (lf 138554572243056) (lf 106114751766673) (lf 106114751766673)) (lf 53331750412361) (lf 110620845065368920025317422)) (node (node (lf 120409073885339) (lf 105563585773596) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 136903762043081) (lf 909407)) (node (node (lf 1351843) (lf 105564391079976) (lf 1351843) (lf 1351843)) (lf 680003) (lf 6376054863) (lf 3440927))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 155655) (lf 155655)) (node (lf 29139809902597) (lf 117659019165736) (lf 29139809902597) (lf 29139809902597)) (lf 46734412161093) (lf 123710025162959)) (node (node (lf 110512261177481) (lf 3244363) (lf 110512261177481) (lf 110512261177481)) (node (lf 1532067) (lf 1597547) (lf 1532067) (lf 1532067)) (lf 7969930299079227113608) (lf 62129454227529)) (node (node (lf 17044108140563) (lf 3219847) (lf 17044108140563) (lf 17044108140563)) (lf 132503030800529) (lf 62128917192777) (lf 1080995317913796782)) (node (node (lf 837756402579759250) (lf 117658213859356) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977645) (lf 123709622493337) (lf 1024113))) (node (node (node (lf 4630618117) (lf 3260715) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 123157382692916) (lf 56628540153895) (lf 56628540153895)) (lf 125908377247941) (lf 123709958095064)) (node (node (lf 918828891648401540) (lf 3490135) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12684992653) (lf 138551887888456) (lf 12684992653) (lf 12684992653)) (lf 1925327) (lf 136904835915945)) (node (node (lf 84023517546408279781031942) (lf 92368640737296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638307581975) (lf 132505178579089) (lf 1007715)) (node (node (lf 990895282651873420) (lf 117658348077086) (lf 990895282651873420) (lf 990895282651873420)) (lf 139101174472877) (lf 6376087579) (lf 8120967233))) (node (node (node (lf 4764917767) (lf 3408183) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 126456051843126) (lf 22542605918217) (lf 22542605918217)) (lf 98530627489893313900199942) (lf 13134568224772871192612)) (node (node (lf 783713206245908614) (lf 3391845) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16040468655) (lf 136353804124246) (lf 16040468655) (lf 16040468655)) (lf 15906513101) (lf 909419)) (node (node (lf 7896026202252887867526) (lf 85772107743256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12282306713) (lf 186922681647172) (lf 1745077)) (node (node (lf 122608365592731) (lf 12886237248) (lf 122608365592731) (lf 122608365592731)) (lf 4228309039) (lf 51132995575837) (lf 3457287))) (node (node (node (lf 22541666164741) (lf 3178821) (lf 22541666164741) (lf 22541666164741)) (node (lf 11342749833) (lf 131954281152576) (lf 11342749833) (lf 11342749833)) (lf 40136939708425) (lf 130857454854342)) (node (node (lf 10109185075051814371347) (lf 3285391) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35737416572945) (lf 15772467302) (lf 35737416572945) (lf 35737416572945)) (lf 14966989007) (lf 139104396091565)) (node (node (lf 32437673631771) (lf 10201423896) (lf 32437673631771) (lf 32437673631771)) (lf 1116998272785121432) (lf 999917878962077846) (lf 8389500989)) (node (node (lf 53328528777241) (lf 1925155) (lf 53328528777241) (lf 53328528777241)) (lf 35738221944865) (lf 139103053652125) (lf 3490073)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 11275165736) (lf 55528894275589) (lf 55528894275589)) (lf 55530236715013) (lf 122609976598687)) (node (node (lf 7379454313395251101828) (lf 3178833) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703013) (lf 16644595832) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443753096) (lf 57731139051561)) (node (node (lf 30238650343447) (lf 3359103) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 101553901283135817486237712) (lf 62129856946225)) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 123709622395033) (lf 991329))) (node (node (node (lf 11074084997) (lf 3440943) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 15772057652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412634141899923931268) (lf 6913040483)) (node (node (lf 17043571204103) (lf 3277149) (lf 17043571204103) (lf 17043571204103)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 132506789388457)) (node (node (lf 118208171548823) (lf 9664225296) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973036613654) (lf 132506252353681) (lf 811059)) (node (node (lf 34636831121431) (lf 10604077086) (lf 34636831121431) (lf 34636831121431)) (lf 9298010295745849426076) (lf 14832853147) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3522871) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 136351656640566) (lf 57727649128457) (lf 57727649128457)) (lf 127007486189767) (lf 1062977070777794724)) (node (node (lf 44531361882121) (lf 3539301) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819226767) (lf 15033262176) (lf 12819226767) (lf 12819226767)) (lf 15906611405) (lf 1958123)) (node (node (lf 1261025489527685128) (lf 92369177608216) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953493657) (lf 1761367) (lf 2040041)) (node (node (lf 999903581552459918) (lf 13422362659) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115691405495) (lf 139103322218715) (lf 3244301))) (node (node (node (lf 40134926016521) (lf 3342661) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 13423370312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532530700077023300) (lf 130857387475110)) (node (node (lf 117108257235091) (lf 3391859) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783081) (lf 16107044971) (lf 106114751783081) (lf 106114751783081)) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 10404369013426366930962) (lf 138548666662936) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8254890043) (lf 123709622509781) (lf 16980484317)) (node (node (lf 53330676293657) (lf 16107462768) (lf 53330676293657) (lf 53330676293657)) (lf 12953575613) (lf 53332690001999) (lf 3293467)))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 138549740404776) (lf 125905692565637) (lf 125905692565637)) (lf 97926681079912863791333380) (lf 53332690051105)) (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094009357) (lf 117661166649416) (lf 4094009357) (lf 4094009357)) (lf 876635) (lf 66527500509225)) (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 132506252353743) (lf 132507057856721)) (node (node (lf 51131384569869) (lf 92369580261406) (lf 51131384569869) (lf 51131384569869)) (lf 106115557187765) (lf 9150593986187843240088) (lf 794689))) (node (node (node (lf 13221601413) (lf 3309875) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 105565330604086) (lf 127005338443943) (lf 127005338443943)) (lf 47834058006599) (lf 57731139264549)) (node (node (lf 43433863536647) (lf 3408225) (lf 43433863536647) (lf 43433863536647)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (lf 5436448781) (lf 136905372803241)) (node (node (lf 118208171532435) (lf 117657408552976) (lf 118208171532435) (lf 118208171532435)) (lf 12282290327) (lf 5704933395) (lf 2040037)) (node (node (lf 52231030431771) (lf 138549069316126) (lf 52231030431771) (lf 52231030431771)) (lf 35738356211759) (lf 53332555817045) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3309885) (lf 13355835527) (lf 13355835527)) (node (lf 10920940892388331929608) (lf 109964048269376) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 127008023109831) (lf 61029808136231)) (node (node (lf 792713258540826760) (lf 3506535) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 62129722662957)) (node (node (lf 153933775577096) (lf 10201096216) (lf 153933775577096) (lf 153933775577096)) (lf 16711590041) (lf 1540278906820018198) (lf 8389615675)) (node (node (lf 35736342749213) (lf 14362001443) (lf 35736342749213) (lf 35736342749213)) (lf 106115691307167) (lf 139103053766813) (lf 3391763))) (node (node (node (lf 110510650499207) (lf 3342663) (lf 110510650499207) (lf 110510650499207)) (node (lf 876603) (lf 14362894422) (lf 876603) (lf 876603)) (lf 12101532530700077023240) (lf 57731273498697)) (node (node (lf 117108257235077) (lf 3252619) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849681) (lf 16912449643) (lf 132503030849681) (lf 132503030849681)) (lf 16040714383) (lf 7449927759)) (node (node (lf 120407194837147) (lf 92369446043676) (lf 120407194837147) (lf 120407194837147)) (lf 12819341499) (lf 123709622509769) (lf 139104060407996)) (node (node (lf 319523) (lf 16912769148) (lf 319523) (lf 319523)) (lf 1597507) (lf 6510338079) (lf 3440925)))) (node (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 13087703092) (lf 30239724216359) (lf 30239724216359)) (lf 112713432342661) (lf 123710025212113)) (node (node (lf 86321394720901) (lf 3539285) (lf 86321394720901) (lf 86321394720901)) (node (lf 15906250925) (lf 13422649416) (lf 15906250925) (lf 15906250925)) (lf 1794253) (lf 136905372803303)) (node (node (lf 47830836371463) (lf 83572547584016) (lf 47830836371463) (lf 47830836371463)) (lf 1387141674136125476) (lf 132505178579145) (lf 8892402629997261095088)) (node (node (lf 10478164998020239958028) (lf 10603749406) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 106115557138605) (lf 6376104027) (lf 8389533761))) (node (node (node (lf 1543577607) (lf 3473717) (lf 1543577607) (lf 1543577607)) (node (lf 127005875298439) (lf 116560447045686) (lf 127005875298439) (lf 127005875298439)) (lf 56629748359175) (lf 59930162274341)) (node (node (lf 113810124972175) (lf 3228003) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449600047) (lf 126458199326806) (lf 7449600047) (lf 7449600047)) (lf 7315628109) (lf 9150634525732254580904)) (node (node (lf 118209782210711) (lf 15771762704) (lf 118209782210711) (lf 118209782210711)) (lf 12282405017) (lf 1744981) (lf 2072789)) (node (node (lf 87421577519247) (lf 12080930868) (lf 87421577519247) (lf 87421577519247)) (lf 4362592287) (lf 68725987057749) (lf 3514795))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 125357211287616) (lf 128104984289447) (lf 128104984289447)) (lf 8486430125394151096454) (lf 13208364209916567142438)) (node (node (lf 936845489248239752) (lf 3178861) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416622097) (lf 131956697071716) (lf 35737416622097) (lf 35737416622097)) (lf 6375989319) (lf 139104396091621)) (node (node (lf 14563877001) (lf 117657945423896) (lf 14563877001) (lf 14563877001)) (lf 16711491737) (lf 122610110881943) (lf 2072701)) (node (node (lf 53328528793617) (lf 15301640227) (lf 53328528793617) (lf 53328528793617)) (lf 860289795624386718) (lf 139103322218701) (lf 3375385))) (node (node (node (lf 110510650499205) (lf 3490121) (lf 110510650499205) (lf 110510650499205)) (node (lf 1532077) (lf 15302418532) (lf 1532077) (lf 1532077)) (lf 119311039013061) (lf 66527500755017)) (node (node (lf 7822230218758660702340) (lf 3473785) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 138555109113976) (lf 132504104607917) (lf 132504104607917)) (lf 44535523123217) (lf 132507192058063)) (node (node (lf 102815008776339) (lf 10469531676) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 119311441666201) (lf 909375)) (node (node (lf 1368227) (lf 11274838056) (lf 1368227) (lf 1368227)) (lf 811075) (lf 52232641437727) (lf 3490079))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195173) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 123156577386536) (lf 55528894308389) (lf 55528894308389)) (lf 55530505183301) (lf 123710025162911)) (node (node (lf 110512261243017) (lf 3260747) (lf 110512261243017) (lf 110512261243017)) (node (lf 1925307) (lf 16107044931) (lf 1925307) (lf 1925307)) (lf 8560226109437932765320) (lf 62129454227497)) (node (node (lf 30238247673875) (lf 3416479) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607889) (lf 53331750363153) (lf 1080995317913600174)) (node (node (lf 981871590655615122) (lf 123155772080156) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977629) (lf 136903762026697) (lf 1024097))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 56627600613383) (lf 125356405981236) (lf 56627600613383) (lf 56627600613383)) (lf 125907840311429) (lf 123709958095056)) (node (node (lf 918828892453732493) (lf 3539287) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906349229) (lf 117661971955796) (lf 15906349229) (lf 15906349229)) (lf 1794243) (lf 128108608430249)) (node (node (lf 87421443301523) (lf 98965710602256) (lf 87421443301523) (lf 87421443301523)) (lf 1396149973036711974) (lf 132506252353737) (lf 1007699)) (node (node (lf 8117414155484147122316) (lf 123155906297886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472861) (lf 8255135771) (lf 14167657960940944228416))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 12214689846) (lf 57727112241189) (lf 57727112241189)) (lf 98531217785703672605851654) (lf 13134568226422339960868)) (node (node (lf 927837190414786694) (lf 3424613) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819226791) (lf 138552827412566) (lf 12819226791) (lf 12819226791)) (lf 14832738501) (lf 876643)) (node (node (lf 7896026205551422750854) (lf 86871619387416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711606441) (lf 1531274456545771588) (lf 2039929)) (node (node (lf 855771350710796430) (lf 1597475) (lf 855771350710796430) (lf 855771350710796430)) (lf 4228309023) (lf 68725718556701) (lf 3178761))) (node (node (node (lf 40133852209157) (lf 3227973) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879653513) (lf 136352327729216) (lf 11879653513) (lf 11879653513)) (lf 57729259986953) (lf 130857454854310)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 131956831289446) (lf 62126769446953) (lf 62126769446953)) (lf 16040730831) (lf 132507057627309)) (node (node (lf 50029859676187) (lf 15771828248) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 122060287959190) (lf 8389369917)) (node (node (lf 35736342732817) (lf 1335403) (lf 35736342732817) (lf 35736342732817)) (lf 4362575921) (lf 9298154428528259072156) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 15771959336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042086981) (lf 1008928926708973774)) (node (node (lf 7379454317793767399558) (lf 3244369) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4094042157) (lf 16912449603) (lf 4094042157) (lf 4094042157)) (lf 647245) (lf 66528037642313)) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 101553901350691461298487312) (lf 132507192107217)) (node (node (lf 51129505521691) (lf 136349911810076) (lf 51129505521691) (lf 51129505521691)) (lf 68723570810909) (lf 136904298930329) (lf 991297))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 131953475846196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412670170696942895236) (lf 106993846205060452603936802)) (node (node (lf 25840603766799) (lf 3293533) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719399) (lf 14227955796) (lf 3288719399) (lf 3288719399)) (lf 5436448837) (lf 136904835899593)) (node (node (lf 118207768879239) (lf 13087408144) (lf 118207768879239) (lf 118207768879239)) (lf 11437260579116744491030) (lf 8855378520966094717072) (lf 679987)) (node (node (lf 52229017165847) (lf 15771877406) (lf 52229017165847) (lf 52229017165847)) (lf 1564735) (lf 14967070875) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 10920688686960707141640) (lf 138550679928886) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127008023060679) (lf 1892455)) (node (node (lf 44533509529617) (lf 3359079) (lf 44533509529617) (lf 44533509529617)) (node (lf 16040583343) (lf 15772418144) (lf 16040583343) (lf 16040583343)) (lf 14832738445) (lf 1941613)) (node (node (lf 153933775577110) (lf 98966247473176) (lf 153933775577110) (lf 153933775577110)) (lf 16711688373) (lf 52232641372183) (lf 2040025)) (node (node (lf 999903581552427150) (lf 13423108168) (lf 999903581552427150) (lf 999903581552427150)) (lf 106115691405471) (lf 123709890977949) (lf 3457297))) (node (node (node (lf 40134926082057) (lf 3211591) (lf 40134926082057) (lf 40134926082057)) (node (lf 483373) (lf 14227767363) (lf 483373) (lf 483373)) (lf 12101424440460528091144) (lf 1908841)) (node (node (lf 117108525670547) (lf 3424627) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849705) (lf 16108052592) (lf 132503030849705) (lf 132503030849705)) (lf 13893165199) (lf 9298226494919463764140)) (node (node (lf 10404369013426501148690) (lf 86871887822876) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341787) (lf 119311441764553) (lf 16980484285)) (node (node (lf 87046201075363972919820304) (lf 16643981347) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953575601) (lf 6510338135) (lf 3326235)))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 100067638165556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 97926681115943859833552900) (lf 6510338129)) (node (node (lf 42333143965709) (lf 3424597) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315365933) (lf 123158724870216) (lf 7315365933) (lf 7315365933)) (lf 12175328519692063703106) (lf 108807456308923179341512744)) (node (node (lf 30238650327059) (lf 3539327) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136125476) (lf 123709085573265) (lf 132507057660081)) (node (node (lf 10478164982626875817996) (lf 98966650126366) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 106115557187741) (lf 9150562459341049888920) (lf 8389599329))) (node (node (node (lf 13221666949) (lf 3375413) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 12214362166) (lf 127005875314855) (lf 127005875314855)) (lf 56630151028807) (lf 59930162520133)) (node (node (lf 43433863667727) (lf 3490145) (lf 43433863667727) (lf 43433863667727)) (node (lf 3154436111) (lf 138552693194836) (lf 3154436111) (lf 3154436111)) (lf 6241755205) (lf 132506789159081)) (node (node (lf 118209782145171) (lf 123154966773776) (lf 118209782145171) (lf 118209782145171)) (lf 104465886920854) (lf 6107619411) (lf 2040021)) (node (node (lf 86441664369572614550798358) (lf 11274616867) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 68725718605909) (lf 3326211))) (node (node (node (lf 11208417415) (lf 3211583) (lf 11208417415) (lf 11208417415)) (node (lf 10920940892388331913224) (lf 116561118134336) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 118211393151111) (lf 13208364209916567371846)) (node (node (lf 936828446616682632) (lf 3539303) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416622121) (lf 126459138850916) (lf 35737416622121) (lf 35737416622121)) (lf 5436465223) (lf 68726792429645)) (node (node (lf 10268893321) (lf 13087473688) (lf 10268893321) (lf 10268893321)) (lf 12953395353) (lf 1540282755446259734) (lf 1007707)) (node (node (lf 18144022437905) (lf 14362632278) (lf 18144022437905) (lf 18144022437905)) (lf 105015911309471) (lf 123709890928845) (lf 3490067))) (node (node (node (lf 110511187370119) (lf 3375433) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736881380318609442) (lf 15033172035) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 12101532530700077006856) (lf 57731273498665)) (node (node (lf 117108525670533) (lf 3375481) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751766697) (lf 16913358972) (lf 106114751766697) (lf 106114751766697)) (lf 8781650092566125265038) (lf 7449927727)) (node (node (lf 102814874558611) (lf 98966515908636) (lf 102814874558611) (lf 102814874558611)) (lf 12685107355) (lf 136904298930391) (lf 1007711)) (node (node (lf 417827) (lf 98967321215016) (lf 417827) (lf 417827)) (lf 565315) (lf 6376087639) (lf 3490077)))) (node (node (node (node (lf 872488965) (lf 3162411) (lf 872488965) (lf 872488965)) (node (lf 25841275035655) (lf 109963242962996) (lf 25841275035655) (lf 25841275035655)) (lf 125908377215173) (lf 123709890961617)) (node (node (lf 95118293082253) (lf 3359063) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992677) (lf 15772221512) (lf 12684992677) (lf 12684992677)) (lf 1925325) (lf 132506789404873)) (node (node (lf 47832447049751) (lf 85771570872336) (lf 47832447049751) (lf 47832447049751)) (lf 169328817643556) (lf 114912724066449) (lf 1085498367919390896)) (node (node (lf 121506572230805) (lf 13087522846) (lf 121506572230805) (lf 121506572230805)) (lf 106115557138589) (lf 8255152219) (lf 8389402689))) (node (node (node (lf 2617319431) (lf 3506485) (lf 2617319431) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 117659958689846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687948871) (lf 13134568226422340206660)) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (node (lf 7449468943) (lf 14362173526) (lf 7449468943) (lf 7449468943)) (lf 7315496973) (lf 9150666052578913616040)) (node (node (lf 118209782145159) (lf 131951059927056) (lf 118209782145159) (lf 118209782145159)) (lf 12953510057) (lf 51132995625029) (lf 2072757)) (node (node (lf 105014032031895) (lf 12214255651) (lf 105014032031895) (lf 105014032031895)) (lf 34638576148511) (lf 53332555767837) (lf 3547567))) (node (node (node (lf 22541666164743) (lf 3440961) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766217) (lf 126456722931776) (lf 11342766217) (lf 11342766217)) (lf 8486466157489704943750) (lf 131407277777063)) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 136354743648356) (lf 35737416605737) (lf 35737416605737)) (lf 7449731143) (lf 132507057823949)) (node (node (lf 972861642219094152) (lf 123155503644696) (lf 972861642219094152) (lf 972861642219094152)) (lf 864791196094234776) (lf 119311441649815) (lf 8389615677)) (node (node (lf 53330676293663) (lf 15302156388) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 123709890863261) (lf 3408153))) (node (node (node (lf 110511187370117) (lf 3539273) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433763) (lf 15435874371) (lf 1433763) (lf 1433763)) (lf 114912455598217) (lf 66527500754985)) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833297) (lf 53331750412305) (lf 132507192058031)) (node (node (lf 120407194820755) (lf 13087506460) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 136903762043033) (lf 778303)) (node (node (lf 1351717) (lf 13087604776) (lf 1351717) (lf 1351717)) (lf 1614019) (lf 6376054815) (lf 3522847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121a57fc5310aa5 0x241c4624b018d4e 0x1f0c44f85569607 0x2c1e0a987dd160b) (w 0xc62584c4cb0149 0x243c44f4b0b8612 0x196c396832a961b 0x2c464878842961f)) (q (w 0x2c561948b138fba 0xc9a58bc309029e 0x83c13b83c5043a 0x1eac3d888051046) (w 0x2c6600387a90f5e 0x1f7258dc115029d 0x2c7e2a98b1d961a 0x2c8630486030955))) (q (q (w 0xca2591c72f0aa5 0x2c9e08f8b258612 0x2432594c5310a85 0x4ac00d490d921e) (w 0x47c2aa4127824e 0x181422585649657 0x299c1ae89fa965b 0x2cc63938780965f)) (q (w 0x2cce39c873f15f9 0xd461a8834d13f5 0x2cd61e783d50511 0x295a59bc62d0cad) (w 0x2ce65338a550b0e 0x2cee2c8858f152d 0x2cec569858d1545 0x25642c5895e9677)))) (q (q (q (w 0x1fca59dcb3b12d6 0x243c44947f3920e 0x2cfe2a88b3d913e 0x2d0641d88fb0fe9) (w 0x284a5a1c35b165d 0x2cbe5978b4306ae 0x15445a2cb3d0a89 0x23ac3984b478a62)) (q (w 0x23ec41d48eb8f86 0x2a5c2be8ab89077 0x15e42c68a949693 0x23a44514b499692) (w 0x2c4441b4b4b91a6 0x2d3e3958642969b 0x29725a8c9071129 0x1ac64fd8a550d62))) (q (q (w 0x2d4e4fd83451469 0x2d4c1a0835713f1 0x253419f895296a7 0xc725aacb5312a2) (w 0x19aa5abc19d1682 0x22e445b4b59846e 0x169c1b8816e916f 0x169e227856886e3)) (q (w 0x25344a9835912d5 0x23ec44b4b5b965e 0x6742a387f5112f 0x2d7e303856696bb) (w 0x2d8652a858d14b5 0x48a5b1c6731591 0x20ec18f41238fb2 0x18623ecc3eb10be))))) (q (q (q (q (w 0xa2242fc5a50b42 0xd5c4ca4b6585ee 0xadc1934b679336 0x210c19342bb8576) (w 0x2dae293862a96d3 0x28ca5b6c3090635 0x1dd25b7c7390e66 0x1ef43fb4b718dba)) (q (w 0x1fde39e8ab48f7b 0xd5c4fb4b738e66 0x28821a8c3511432 0x22225bac73f0e7a) (w 0x9dc24b88271166 0x1cfc3998a3096ef 0x2dee3c38afc96f3 0x2df65518739143d))) (q (q (w 0x20a613b87b91051 0x2dfe41c890711f1 0x15425c0c72d0c85 0x13042454b838866) (w 0x241c41c4b858912 0x27c4546801a970f 0xd141ae8a4c951b 0x2e2e37187749713)) (q (w 0x22e441f45e58bca 0xc6c5c7c89b171b 0xc245c9c5451723 0x15f42c88ac4972b) (w 0x2a8c2bf8a948b23 0x23a444c45918b22 0x190c2a28b979192 0xc7439785469733)))) (q (q (q (w 0x2e6e45c889a863b 0x23e25cec6cf0ee9 0x181c2b24b9f96a2 0x2e8e48788ce9743) (w 0x29925d2c78b15a1 0x17743104ba78f16 0x2eae3c98af89753 0x9da5d6c72f0a89)) (q (w 0x1e3c52d4827904e 0x2ec62d9862a975f 0x1c225d9c5ad0c49 0x132438c4bb589da) (w 0x16ac26384aa976f 0x2ee6314862b09d6 0x1c820bcc1790b61 0xbe43914bbb8606))) (q (q (w 0x1e3c4a94bbd8dca 0xca43dd8844977f 0x2f065b683091072 0x267e4c9899f0035) (w 0x2f0e096812f0252 0x275c53a81271349 0x17040ce41279786 0x2f1e1dc832c978b)) (q (w 0x24225e4c83b1211 0x1cdc5494bcb91f6 0x2f3e041815e979b 0x205a5e8c3b9064d) (w 0x183a5e9c839120e 0x71c275860f8b5e 0x1efc4534bd5839e 0x15425ebc84d0ab2)))))) (q (q (q (q (q (w 0x1cbc18c4bd98bde 0x211e47d884697b7 0x1eba5eec06d1239 0x1c4118bdf91ea) (w 0x1c5ef888497c3 0xc2418b4bdf892e 0x2f9647a888497c7 0x224c3e1889f17b1)) (q (w 0x2254483887897cf 0x5d42ea85b097d3 0x2fb6184832697d7 0x2fbe1cd83a90511) (w 0x1eda5f8c2070c85 0x240c44047b78f72 0x18fa3dcc4970f96 0x23142a08bf38e56))) (q (q (w 0x2292462c7bb112a 0x2fd642588a59172 0x1a1c5fbc20704a1 0x2fee1dc8bec97f3) (w 0x25b25fec5bf0a85 0x190a5ffc7330f0e 0x2952600c2070d1a 0xfca601ca5d0812)) (q (w 0x14c42a84c0586fa 0x1c8414e8718980f 0x302e5fa85569813 0x303638c8c090ddd) (w 0x303e161825b047d 0x21f2608cbf50655 0x1efc3f34c139172 0x305620485408fcf)))) (q (q (q (w 0x1a484c8971211 0x2da23d7c7b10f5e 0x2f9c2a147b18f86 0x1cbc2a14b698a62) (w 0x225460cc31b182f 0x13143774c1b9072 0x11ca60ec71b0e42 0x5cc0e54c1f8d1a)) (q (w 0x2a643688aa09843 0x307e0378c1e9847 0x309650f8409144d 0x309e52184091475) (w 0x213240ec7bf1039 0x8d4144484d8f7e 0x30ae0b981a49853 0x2a623dfc7bf1081))) (q (q (w 0x9da420c4110816 0x14142364be197c2 0x208e4118276985b 0x11ca617c72d064d) (w 0x1a3456e4c3180de 0x221644284969867 0x11b21cac3950511 0x16c261ac4090d0a)) (q (w 0x141461a4c3782ea 0x30e602e8154986b 0x20e461dc9070fbd 0x21e261fc155187b) (w 0xb9c5fc4c419606 0x310e5d6831a97f3 0x205a41cc839112a 0xf1c58b4c459606))))) (q (q (q (q (w 0x23a443d4c47821a 0x1512624c7e310f7 0x2740d44c4b97d2 0x1eec44a8548989b) (w 0x1bc0358924989f 0x314e086832c98a3 0x1a62acb510fbd 0x20e262bc7ab0f52)) (q (w 0x102410381551876 0x1bc39a8b6f15c2 0x31661a18a689877 0xd6411f4c5b8f2a) (w 0x250c1838c1d04f2 0x317657b81fd03d6 0x30ec62fc3591429 0x316c552873518ba))) (q (q (w 0x113c331866100b6 0x1e4457d879514d2 0x316e1e38c529877 0x1cd45b7820715c1) (w 0x1e1c3998c3a98bb 0x22542a14c3b97fe 0x2c3441b48958f76 0x4545b6855518c3)) (q (w 0x23a440c4c638a62 0x2f62633c7e318cb 0x13446154c698866 0x302438c82890dde) (w 0x18c45fc8afb0a56 0x1ea43d58865082a 0x1c5528943136a 0x424087837d1322)))) (q (q (q (w 0x8c037805f00d2 0xc7c5fe85b30b76 0x306c41c8155029e 0x1f7440a88371126) (w 0x227c45087c30f76 0x285453481ed18d2 0x293c11b823b0686 0x86c0fe843318c6)) (q (w 0x27cc57b86630cc2 0x15523d4c531151e 0x45458d87ab963a 0x30442aa47bb8a62) (w 0x302608a83091073 0x1ea260dc79514d1 0x293c11b8a1518ba 0x2b1c2988b6f1812))) (q (q (w 0x30ec5ff821b0866 0x30263df831a8f53 0x30ae2a18c55029d 0x30ee0f981f70635) (w 0x1f823d4c7870f51 0x7f460747e191f6 0x29641a18a3e981f 0x31a6087899898c7)) (q (w 0xc6a3d4c7330f51 0xc241954c6b987a 0x31be3c38a1498db 0x293a638c72f0aa9) (w 0x1e1c55b4c738f0e 0x81c346825298eb 0x1f0c421832a98ef 0x1ccc3d48c748f87))))))) (q (q (q (q (q (q (w 0x210e04f80d88f53 0x2e363f28b8d0631 0x31d60cc87f30fbd 0x31da63ccc4902a5) (w 0x8dc4fd4c7b80de 0x1cdc3d44c7d946a 0x22e446586468f53 0x32061a487a898ff)) (q (w 0x21f45fd8c351475 0x206c47488b91092 0x205240ccbf91032 0x2f544da4bf9921e) (w 0xb1c41c8103023e 0x7f410d823f0592 0x293c184805b0866 0x1ea4309835d158e))) (q (q (w 0x2b1c2988c8116de 0xb1e3998737156e 0x9e460e881915f5 0x303c11f8a1514d2) (w 0xb1c227835d06b6 0x16c21981fd0436 0x2dbc3d486630cc2 0x1cd45708af71902)) (q (w 0xb1e3998737156e 0x31a197c84d065d 0xe3c4bd47a98592 0xe561ce83949033) (w 0xc62163c787058d 0x2c4c0a7439d969a 0x2f5640e8250969b 0x30d618d872d0c81)))) (q (q (q (w 0x320639084c50e35 0x952641c2c90191 0x321e3498c8580de 0x28ba644c785149d) (w 0x17fc2ab4c8b8f0a 0x1cac32b4c8d8872 0x2ec06d4c8f8aaa 0x324e2e385429923)) (q (w 0x32560b2816716ed 0x1aea64bc78515f9 0x326624284890a4e 0x326264dc78515f1) (w 0x9f41ed4c998aea 0x1a6c33543db84f2 0x2c0048142993b 0x2fa65f48476993f))) (q (q (w 0x158a463cbcb118d 0x4dc2b44bcb8c02 0x10245a785449943 0x1c7c32f8722969f) (w 0x2bfc59e85428cbf 0x1bc03489309947 0x235645c88d4994b 0x171c48788930a85)) (q (w 0x28842988aff113e 0xa2244fc9770e6e 0x15121cbc3970746 0x2d2c2aa4ca79806) (w 0x235443e4ca98cba 0x235663c847490fb 0x31e637a86f716ed 0x1552655c74315bd))))) (q (q (q (q (w 0x14c421c8b29167a 0x32b63798656967b 0xc761c785c70639 0x27d2657c78512d1) (w 0x146c3154cb18f0a 0x16a265ac5dd1967 0x24243b545a982ce 0x103c36b85471213)) (q (w 0x1dac4638640996f 0x2bba463c6d90406 0x18fa65cca9f0d66 0x59c0cc4b97972e) (w 0x22a448787f09977 0x14dc0b385a90332 0x28b459089968b53 0x23a446948a9943a))) (q (q (w 0x14c4612854491a7 0x32f628a86289643 0x231a65fc6070c51 0x181431448c78722) (w 0x177c3154cc18a2a 0x18042e786249987 0x233e5fc88ce998b 0x2baa5fcc7290f01)) (q (w 0x13e43154cc78e66 0x332e6458b6e9993 0x26d2666c7851565 0x26c2667cac70bfe) (w 0x31fc44d4cd18f0a 0x31fe3c28aee9137 0xc7644c883d0639 0x2322669cb8f0a8d)))) (q (q (q (w 0x10cc33548c991d2 0x25b266bc21b19ab 0x2c3447b4cd98f06 0x33760b9837a99b7) (w 0x25a266fc56d0acd 0x5cc0d14ce18f16 0x2e7e5cf854299c7 0x339634a867f1535)) (q (w 0x2a92673c783156d 0x1e0c5754ce98f06 0x33b63c18a4e99d7 0x2bf2677c0510cd5) (w 0x142423b4c9b9936 0x33ce262862a99e3 0x33d635585270e41 0x1a67bc4d10151))) (q (q (w 0x25464a47b78f6e 0xe440e98199033a 0x6dc05880af192a 0x74c3fa87fb0372) (w 0x2be34c866a812b 0x2b720dcc06d08ed 0x2bda0e9c6910d16 0x2e406d43918f06)) (q (w 0x1fee3c48a668173 0x29a264ac5150e41 0x33ee39f8cf98f06 0x2e9a67ec62d0cb1) (w 0x240a34cff8dba 0xb9449f41478016 0xb240e742e785ce 0x340e29680dc9a03)))))) (q (q (q (q (q (w 0x11ca682c62d0cb5 0xba45594d078872 0x1a7c2454d099266 0x1e244b64d0b8a4e) (w 0x343e23285449a1b 0x27c2688c78313e9 0x1e2c5174d138e72 0x345e3c18a329a2b)) (q (w 0xa2268cc5e90c49 0xeb268dc3a50732 0x328a1d6c2790502 0x1cec56f4ca38a62) (w 0x347e21c85509a3b 0x2864690c78916dd 0x24ac1748a649a47 0x1ffe43187fe9a4b))) (q (q (w 0x1502693c7371441 0x16cc68c489b9136 0x342e2298d0a9a33 0x105424b8be510cd) (w 0x26d408f8a4e97cb 0x2a942048ae09a53 0x2c2601a8b089a57 0x1ea2641c0531905)) (q (w 0x1b3438447a980a6 0x117e200845e8e13 0x1172382c6cd0e09 0x100422d445d8802) (w 0x10a61ff842888b7 0x10aa218c3ff0861 0xffc216442b87fe 0x10be1ff842e885b)))) (q (q (q (w 0x8fa596c5751659 0x7f4120423f83fa 0x1c1e36687068483 0x1bba376c6cb0dd9) (w 0x7ec10b46ef8d96 0x8660fd8218842f 0x31725dac6cd1769 0x1b0c36d4c5d8e66)) (q (w 0x8b60fa822c8db7 0x8ba118c1f50461 0x7dc189422f83ea 0x105e1fb84168627) (w 0x111220ac3f70829 0xfe4224444587f2 0x111e1fc84468893 0x1bea209c3f70825))) (q (q (w 0x1b1c31746fb8d8a 0x83e0f9820e8c5f 0x2d0a108c1f30421 0x43c6464b438e8e) (w 0x2ee61ff8bb8991b 0x16a265bc5c3196d 0x1b1463c45a98bf2 0x227e39c889e98f3)) (q (w 0x1a58cc1f31631 0x1eb400347b58f6a 0x1e3d980068f5b 0x1223d9c7c10091) (w 0x1f4c07240498f8a 0x1f163ea80e48f83 0x9da072c7d701c9 0x208413b47d3903e))))) (q (q (q (q (w 0x9de41282768fab 0xb023ebc82f0581 0x20b4160481f9056 0x208641983128583) (w 0xdca189c8350625 0x220424b4373909e 0x20ae4418496904b 0x125a416c887092d)) (q (w 0x222c24b482f9112 0x20ce45e862e892f 0x18ba41ac8c10c5d 0x23b4398462f917e) (w 0x22064778730909f 0x1cc2441c8f30e61 0x243c3d9473191e2 0x1f0648787c08f67))) (q (q (w 0x1f121b9c90f06e5 0x241c42747c5920e 0x1f3e47487ce909f 0x1f5a024c8e90091) (w 0x23ec44047d791d2 0x1f9645c87e49103 0x3923fec8b90ff9 0x218c3fc40e59172)) (q (w 0x1f4643187d08ff3 0x1f4a406c9031019 0x240c41247d39206 0x201e4828806904b) (w 0x1f523d6c9050f59 0x241441547d5920a 0x202647a88089057 0x219a408c8f51021)))) (q (q (q (w 0x23d4438486391ea 0x20ce47a883290cf 0x1a434c8e510d1 0x239413b400791ca) (w 0x20b6472882c84ef 0x21aa3f6c8b30fd9 0x22cc439486b9166 0x21ce459889090e3)) (q (w 0x1ed2443c8b3115d 0x22cc41747b59166 0x1fbe42d87ee905f 0x6a3e4c85b0f91) (w 0xffc00d44a18942 0x216e4e3801a87ff 0x6a444ca850035 0x100400d43f587ea))) (q (q (w 0x126e24d801a8803 0x6a253c4a70035 0x29f400d488b93fe 0x22be536801a9123) (w 0x6a459ca710035 0x2a4400d48b994a6 0x22fe544801a917b 0x6a460ca750035)) (q (w 0x2a0400d48e59472 0x23b64ab801a91d3 0x6a477ca790035 0x24bc00d48f1943a) (w 0x6e4bf801a91e7 0x12aa00cc0190955 0x3c25548f59396 0x5600a84aa801f)))))))) (q (q (q (q (q (q (q (w 0x216a255c9e911e9 0x279c444485b83e2 0xfd64e483f49113 0x18ba41ac1f91069) (w 0x7e4419462f83f2 0x222e4dc888a9067 0x22ba448c9df1121 0x274c45948af939e)) (q (w 0x22e64e288b89167 0x22fa45ec9f51179 0x275c46048bf93da 0x23964e088e49183) (w 0x23b2474c9e311d1 0x276c47748ed9296 0x23c64de88f091df 0x6a479c92311e5))) (q (q (w 0x227c5b7401b92e6 0x23d61038c34913f 0x264203bc0771a15 0x2a6247dc3870712) (w 0x2f82481c6950d16 0x814482c30d0616 0x2a32483c31f0632 0x2bcc00780150032)) (q (w 0x149c211848c921f 0x213419444238d56 0x1b7c29087189247 0x255e1e38b26925f) (w 0x122a4bfcb7f0631 0x2dda4e3c5270d6e 0x190c36182910972 0x10ec3d749cb8c82)))) (q (q (q (w 0x27fe2a985570a72 0x28762fe85f9105d 0x28e65178683144d 0x294e52186831495) (w 0x29b64d486891341 0x29c6341868f1531 0x29d652186891475 0x29e655586891525)) (q (w 0x289a53ec5150c41 0x2a92540ca1f0d12 0x2c9a542cae10d12 0x1902544c309073a) (w 0x104a548c83d1192 0x14cc5ef4c3590ca 0x31542a44d0b8a6a 0x16fc697c1551a5b))) (q (q (w 0x2d445d683189a63 0x89c5f04d33970e 0xbc41444be18442 0x41c3d74d3585f6) (w 0x5a607081689a6f 0x94269cc22519f9 0x2faa69dc1f503e6 0x34d44a04beb8c16)) (q (w 0x1f6a69ec9f115e6 0xca2092c125000e 0x34fe08387db8622 0x2b7a6a0cc6511f9) (w 0x2e726a1c6910d0e 0x4140a74d458b66 0x352639783289a8f 0x243a6a5c2250cb5))))) (q (q (q (q (w 0x22e26a6c60d0c16 0x353e00780150032 0x11da6a8c09d01b9 0xcaa6a9c06f0812) (w 0x1f406e4d558446 0x1d405c4d57813a 0x35662d985428173 0x54a656c62d1959)) (q (w 0x34da6adc05f0216 0x4341944d378222 0x2a3c368863e9abb 0x357e1fb83fd14f6) (w 0x15026b0c60d0ac9 0x1b6a6b1c3fb07ee 0x3596361882511ba 0x359e3728b3507e5))) (q (q (w 0xbae17587d31061 0x158a418c8251119 0xa4436d488d889e 0xfe41fb8c1e9ad3) (w 0x35b636386409ad7 0x23126b7c72d0cb5 0x196a6b8c6d7081e 0xabc67e4d73808a)) (q (w 0x1940aa4d758566 0x190446488fc9aef 0x342a6bcc62d0e92 0x358c2a18549081e) (w 0xe841cf89909af7 0x35ce0218d729afb 0x54c6bfc7e71201 0x18b431f4d818e92)))) (q (q (q (w 0x361603782529b07 0x143624984910a19 0x361e25b84bd0c8d 0x1dd26c4c6e51669) (w 0x20a44704d679ace 0x18fa6c5c6c31ad2 0x1d1455b44bd897a 0x363e22786649b1b)) (q (w 0x121a6c8c62d1ae5 0x1bc23a4d938a56 0x35b63618d6c9b2b 0xcda6cbc06f02a9) (w 0x544484d998476 0x95a6cdc00f0032 0x169a6cec20900ca 0x1cfc6c64d9f8ade))) (q (q (w 0x55463382569b1b 0x26841838d669b43 0x2a844e78a9f1262 0x4f419b4d67954a) (w 0xcdc02d856a9b47 0x353e5318d4e9b4b 0x231625784b31189 0x369e52583071251)) (q (w 0x36a636186c70c7d 0x36ae05e851901b1 0x36b6081821b066d 0xaaa6d7c0190801) (w 0x22126d8c09f0dca 0x36243914db390ce 0xb7c4134d8987e6 0x8ec33342d785ae)))))) (q (q (q (q (q (w 0x5446042df8dfe 0x36d65608019001e 0x15a26d6cdad04a5 0x15026dbc451027e) (w 0x1e545334db98a66 0x21ec23b4dbb8f1a 0x10342394dbd8fc6 0x190c62282529b7f)) (q (w 0x94a622c62d044a 0x1e1c5994dc1844a 0xc1c1f94dc38f1a 0x371e10d866a9b8b) (w 0x3626183852b1b11 0x19dc69c84df0cb5 0x223226fc2250c5a 0x113c2454dc98ade))) (q (q (w 0x1e026e6c69f1b97 0x243a6e7c7290de2 0x1eba6e8c5130a3a 0x356e6ad8d471aee) (w 0x235a6e9c21f04a9 0x17ac4424dd5909a 0x1ec440a45eb8be6 0x375e3f2814c8f63)) (q (w 0x1a4c6194dd99096 0x95463381529867 0xbf4179828898cf 0x37762f586189bb7) (w 0x11226efc78715c1 0x10cc2b54de190de 0x1e1c57d4de38206 0x36ba6f3c7911bcb)))) (q (q (q (w 0x22fa228c44b08a2 0x36be5778019002a 0x147e28f841d0919 0x2e165c284310911) (w 0x19ac33282cb047d 0x147e03e851e9bd3 0x37ae245802f0905 0x120a6f6c78714d1)) (q (w 0x40c1964def8862 0x2ec06c4df18aca 0x10cc2454df385ea 0x37de08689a49beb) (w 0x18fa6fcc0bd121d 0x29ba6fdc4070dae 0x8a41934dfd9ac6 0x8ac1954dff876a))) (q (q (w 0x208c3da8d371c03 0x135c32b4e03904e 0x10cc2364e0589b6 0xfdc2368a6a9c0f) (w 0xa406c4e0987f2 0x13044874e0b81b6 0x383e20885489c1b 0x164275856108b5)) (q (w 0x36c01480a89c23 0x1444314402981b2 0x1e1450a40a98c12 0x72416680c69c27) (w 0x128c3018e158396 0x28443998e129c2f 0x3866275845e9c27 0x27ea70dc78b1421))))) (q (q (q (q (w 0x17a42a84e1d8f12 0x38863998a129c3f 0x151a711c7891429 0x10242394e259736) (w 0x15e40968b5e9c4f 0x13e0278cee9c53 0x1c8a677c6df0c99 0x1e345094e2b8dbe)) (q (w 0x28243418a109c5b 0xb2c33182409c5f 0x1ccc6374e3180b6 0x38d609885689c67) (w 0x158a71bce33140d 0x185e2f486171c0e 0x2bfa3dcc7b90131 0x19f45054e07823e))) (q (q (w 0x219420a4e399402 0x27c06e4e3b98ae 0x38b67198e2c9c7b 0x199a44dc4091135) (w 0x1522719c665058e 0x10e42ab4e3f8812 0x38ce34d8e329c83 0x27fc08481130f6d)) (q (w 0x195a721c885092e 0x2212722c5571696 0x2d2c32d4e479012 0x39260b081989697) (w 0x323a678c06b19e1 0x902647cb0d1746 0x17643ba42418586 0x393629387229c97)))) (q (q (q (w 0x1512727c053039d 0x2fcc2a24b97972e 0x181428886209ca3 0x395629386289ca7) (w 0x168c2a14e578aea 0x7dc193459d8b3a 0x4542aa45a383ea 0x11bc035892c9cb3)) (q (w 0xfdc1fc84f90a5a 0x397658888f69cb7 0x1ffc6098617036d 0x300434688cd1196) (w 0xd744fe873514f6 0xff41fb87a51516 0x185e53583b703be 0x212c3fe85f5036d))) (q (q (w 0x40c0ef83b70652 0xee419441df946e 0x2c2c41b8b110fff 0x25f4730c3871cbf) (w 0x5840ef899d02ea 0x16bc2bd85670206 0x397a0efca370612 0x159c0818a370612)) (q (w 0x1cdc5374e5f8b5e 0x25f41c38e5e9cc7 0x16bc2b3814102ea 0x39963128a769cbf) (w 0x4b44ce81030c2e 0x77c73246178ace 0x16bc0b08e5f0c2e 0x159c0748a370b5a))))))) (q (q (q (q (q (q (w 0x34c20efc5af0e9e 0x29ac53b8a6f00de 0x7442bd85770ae2 0x3a44be899d0ace) (w 0x16bc1fb817902fe 0x79473246178b5a 0x151444e87e7029e 0x25f473183f707f6)) (q (w 0x159c081814102ea 0x25544fe86170e9e 0x77c528835b06b2 0x286a0efc5ad0b5e) (w 0x77e0ef86178e72 0x34c272fc73514f5 0x34b40a74d3183ca 0x1892732c1e50b7e))) (q (q (w 0x29da733c5ad0b5e 0x16f46b14e698f0e 0x39b63998a8e9cd7 0x39644508b511cd6) (w 0x39be53983f907f6 0x398a738c1ed029d 0x13e43134e639cde 0x160c2a28a6e9cdf)) (q (w 0x2d447318a770c4a 0xfec1fc8e591142 0x29cc2d685af07ee 0x39ce2df85489cc7) (w 0x1cdc5378be71cd5 0xfec1fc8733151e 0x39d60ef8a7317cf 0x398c4aa858f14ee)))) (q (q (q (w 0x29da0efca3703be 0x77e0ef8e751cce 0x398e1fd83f91cb1 0x29ca73acb8f0631) (w 0xd5c4fe4bd997b2 0x23ac3bb8c069cef 0xff41fd83f9161a 0x39ee34a8e769cf3)) (q (w 0x13e473c887708da 0x29cc5378a6b0c4e 0x18942bc85850b1a 0x29dc1fb83f90612) (w 0x16b40ef8a8b0f1a 0x286a73cca370b5e 0x39e673c8e7d869a 0x2a3a73fc783151d))) (q (q (w 0x2a2a740c7830e7e 0x1882741c1df0f06 0x29ac742c5270aea 0x29ec3418689150e) (w 0x398c3a48a730e76 0x224c5a88b0d11f2 0x3a1e1fb83fb0a8a 0x29ba744ce5914e5)) (q (w 0x2a3c745ce870e7a 0x25542d685af1d06 0x77c5458a371cf2 0x3dc210854a9cf3) (w 0xfe43478c2c9d07 0x1e3453b4c2d87ee 0x77c5458e791d1b 0x29ec344863e9cf3))))) (q (q (q (q (w 0xff41fb86cf0dba 0x3a4629686269d1f 0x29aa749c78f14a1 0x1e3c5454e958a4e) (w 0x39e452881df1d2f 0xfec1fc8b2a83bf 0x39e622686649657 0x190a74cc0c3039d)) (q (w 0x3c1fa4e9b8d16 0x3a7e28a8e9d8032 0x73a669ccd30631 0x29ea274c62909d2) (w 0x27f41038ea18e76 0xc641c78a8f06ae 0x151c44e87bf16da 0x16cc1fb83fb0612))) (q (q (w 0x1d2273ec97d1cfa 0x1d444754ea39cf6 0xc246b188931d4b 0x1784547834d1436) (w 0x16cc1fe83fb1cfa 0x3a6a6b1ce8d14de 0x39f61fe83f7040e 0x358a74dc44f1bd1)) (q (w 0x17647464ea78e82 0x23ac18b875f151e 0x39f446688c30f7e 0xfec7538a7b040e) (w 0x1d1450d830907fa 0xd5c4fe8a371ac6 0x2f6453b4d639d26 0xfe42c2857317b3)))) (q (q (q (w 0x15ce47b8b0d07f6 0x164c2a885e90c4d 0x2c343a383f914e6 0x1dd22c9c3fb11ee) (w 0x25f47478ea7874e 0x30b42df8a8f150e 0x164c2bc8a771cd6 0x118434a846d09f2)) (q (w 0x304c58183f707f2 0x15cc6fe8a6f11fe 0x2f622b9c8f916a2 0x15cc535858d0afa) (w 0x23dc58683fb07f2 0xf1c4ce45739cee 0xff41fc8d4a8b27 0x30b639d8a8e97b3))) (q (q (w 0x39f44278a7b0ea2 0xd5c50d89fd0612 0x2c0c1fe83fb069a 0x39ae74988f9146e) (w 0x2a1a73bc73d1cfd 0x27f434886951d2a 0x3a7a754c62b06ae 0x39ec5354e9f8a42)) (q (w 0x1d247468ea90b1a 0x358e6b18e931cd6 0x37ba735c6091d31 0x15d43718def9bd6) (w 0x3a3473dce4d0a4e 0x29ac53f8303089e 0x1a243398a8f150e 0x29cc4fe866f0d06)))))) (q (q (q (q (q (w 0x398c73e87490ebe 0x23ac46488f91616 0x22645a887bf161a 0x29bc2a2889d1126) (w 0xfdc1fd8a7b1cee 0xc246b1895507fa 0x1d7e7408a1b146e 0x1d7e3af87831859)) (q (w 0x20da616c78b150d 0x396c74a4d639d4a 0x248e49188a69cb7 0xea3afc75f1d25) (w 0xfdc5f84e81814e 0x2f544664e8d87fa 0x3a5628b862897ab 0xc6c74cc7bf1199))) (q (q (w 0x1d7c3998a8a9d53 0x159c27585689d57 0x23ac41b83189d5b 0x2d7e2bb8b5e9d5f) (w 0x334a758c3091ab9 0x2a3a669c3f707f6 0x2f62734ceab1cd2 0x2a0c74f4bd98d02)) (q (w 0x3aac3c48a8e9d3f 0x3acc1ad8a509d67 0x3ad63af8a8b1d67 0x27f275bc309109d) (w 0x294446183591d1a 0x29ec184878911d6 0xfec39c87351436 0x2a3c75cc75107fa)))) (q (q (q (w 0x28dc3af8a8b1d56 0x3af608a85589d77 0x3a2275fc785151d 0x3a261fd83f90aee) (w 0x3af61fd83f91d79 0x2674760c3c71d61 0x213475e8a730c0e 0xc243988883114a)) (q (w 0x17a43a883fd07f6 0xc243984ec38c2e 0x3b163a883fd07f6 0x185a763ce9f0c51) (w 0x397a764c8a51d8a 0x3b1c4fe8a870d0e 0x3a243c48a5106b2 0x28dc75d8ec31d92))) (q (q (w 0x2a3c3af8a8b03be 0x3ad44aa8e691d56 0x39a65a28e6283bf 0x15dc2c18a7314de) (w 0x3aa2744c3f707f6 0x3a367468ea9840e 0x3aae2b180590acd 0x28dc547866f1d71)) (q (w 0x370c53b4eb58e66 0xc247464eb98aee 0x3ae653d8eb91436 0x5409d84570ac9) (w 0x442f085dd030e 0x3aee1c48b0a88af 0x3a32761c7fd1095 0x3a3639a8a7b0cee))))) (q (q (q (q (w 0xd3c4fe8a1b0612 0x39b43c48a5106b2 0x15ec2b44ec7946e 0x1a3472f4ec980ae) (w 0x8e44fe8ec914d6 0x397e22c866b08b2 0x27f42b487351d71 0x397c33580570472)) (q (w 0x3ad47638a7f08b2 0x3afa72fc1df146e 0x13c5c24eb58e66 0x1a8c22987370e6a) (w 0x34646034eb98012 0x29dc5cd88a50a82 0x29bc54787871d8a 0x1ce439b87331436))) (q (q (w 0x28dc1fb83fb07f2 0x255272fce5f14e6 0x1e1c53b858f1d12 0x1512744c733151e) (w 0x357a75fc3f707f6 0x29ec342846d1882 0x397a763c3f707f2 0x3afa72fca371d12)) (q (w 0x73a744c8a116a2 0x1ac0a9412b8256 0x3b362d98dfc9d97 0x29ea767c38f0631) (w 0x1e345454ed196e2 0x1c441f94ed39cbe 0x3b5e34a87489dab 0x3b3276cc3c70651)))) (q (q (q (w 0x397c74b4ecd96a2 0xfdc1fd8e689d2f 0x3b6e3448ea09cd3 0x13e42c68a6b1c12) (w 0x4aa76ec6270c4a 0x62400a83790182 0x267476e85ad0bba 0x17a4586887b1656)) (q (w 0x15145a388931132 0xfdc1fd8a8307f2 0x29bc73489550022 0x397c54581df0e7a) (w 0x4ae7698a77146e 0x15cc5868e1f0c49 0x2cae1fd83f911ee 0x27f4543868b1da1))) (q (q (w 0x2cac1ab87490f16 0x2a2c74b8a51074e 0x29dc09585e11cbe 0x2eec4fe4b2b9da6) (w 0x54337868b09e2 0x189c53d85af0c7e 0x2a0c72d8b710bca 0x1dd436783fd07ee)) (q (w 0x294461685e1074e 0x228c581887b0f1e 0x2cac4aa8e591142 0x77c1fd83f90256) (w 0x29dc51b8e5f1516 0x134400a412b9da6 0x3a1c0d485af0c0a 0x1cfc39e8a6f01fa))))))))) (q (q (q (q (q (q (q (q (w 0x2a0c2f083a70eea 0x2cae4aa80090022 0x2eee2d78607030d 0x73a70fc0111d16) (w 0x5409d83790182 0x16b42ee81870312 0x2a0c5958bbb1c3e 0x29cc74989550022)) (q (w 0x77c72f8a8b0256 0x61e7698a77146e 0x6de0db8ec30651 0xddc595ccf30ee9) (w 0x2eec0c580150bc2 0x2a0c2d786070c0a 0x18920c5c5790022 0x2ecc2bc8a8308ae))) (q (q (w 0x29cc0c385790316 0x3b4c53b81df0256 0x38243478a868257 0x61e53584f91cb6) (w 0x62e0af834d01fd 0x397c545812b1cfd 0x77e28d86228257 0x29cc5378b451cb1)) (q (w 0xfec1fc85750b02 0x29ba22bca3707ee 0xc0c3914bb39d7e 0x1a5454389fd1d1e) (w 0x61c3a4866f0d1e 0x21ec46488f9030f 0x2eee535889916a2 0x2c0c43d88f7030d)))) (q (q (q (w 0x396445088a3161a 0x2eec5d9856d14e6 0x29ac51b83fb07f2 0x39fc3c78a5108ae) (w 0x23e47668572830f 0x16347518a6a88af 0x2554749858508ae 0x5474f4187830e)) (q (w 0x149c0c3862a88af 0x2ece34587488ae7 0x23fc6098cc91c11 0x15cc53586890e92) (w 0x15ce0c3874314f6 0x115a5ddc0151d39 0x130c22bc5151506 0x29cc6608bba99e7))) (q (q (w 0x33cc31485e90aa2 0x2c346fe85cb0bae 0x2ecc47c88f716a2 0x1e3c528834b13fa) (w 0x2a0c1fc874314f6 0x15cc2d9818707f6 0x2eee5418bba8ae7 0x30b2211c07f0845)) (q (w 0x182431145738ae6 0x37f630085b099e7 0x21c4e38bb90919 0x149c53d8e7d13fa) (w 0x29ac3378a830e76 0x32d42184e099db6 0x113c04084831c3f 0x255472c8a731b9a))))) (q (q (q (q (w 0x151444c88c91c12 0x29bc1fb83fb07f2 0x27f43398a7f0cde 0x149c39d8a7b0d16) (w 0x23e43a48edb14d6 0x15144498b51161a 0x29bc50d83f707f6 0x61e51b81870ae6)) (q (w 0x39fa2b9ce750a89 0x18145dd4187830e 0x61c6164dcd8c02 0x213c42241879cee) (w 0x334e1c78cd2985b 0xc246694e0992fa 0x29bc4be8617151e 0x16cc2eb85dd0bbe))) (q (q (w 0x29443c48e6c92fb 0x2a2c4be862a99a7 0x32b24beca37030e 0x173c7044cad8ce2) (w 0x3ad45454e098b66 0x164c3c04e5b830e 0x382431085e90c06 0x2eec3a888811226)) (q (w 0x303418486f10dfa 0x1cd450d8a6f151e 0x1a7439c87370e66 0x164e1fe83fb1506) (w 0xf1c08f8bd7164d 0xfe43018881933a 0x22024cec5e907f6 0xfe44ce8bbb0c12)))) (q (q (q (w 0x373453985e907f6 0x229c4268bc69103 0x294411281151d7a 0xd541a789fd12aa) (w 0x29cc4408a1b06a6 0x29fc31485e91b9a 0x25f472d8a870b26 0x164e51b81871516)) (q (w 0x86c53f8c9d1abd 0x2c0c5d1825517b2 0x21fc43c8877103a 0x1a4c174806d08e2) (w 0x138c5438a6b125a 0x2eec22b85110a2e 0x1d7427c83f707f2 0x21fe1848e0890ef))) (q (q (w 0x1cdc2d88a1b14de 0x4ac51b88770e72 0x39b42c981871516 0x185a43bc1871516) (w 0x13945398bbb133a 0x2a2c51b88771b9a 0x286a43bc593030e 0x37345398353133a)) (q (w 0x29bc43f8a8e86a7 0x1cdc3998a1b0b62 0x2a2c0958a370e72 0x61c5458353030e) (w 0x4ae43b89fd146e 0x29ac39987351d8d 0x2eec22b8511150e 0x13e40c38a8b0256)))))) (q (q (q (q (q (w 0xd64669412b8b26 0x357a1a9c1871516 0x21e458187350e66 0x27f4349806d08e2) (w 0x2a2c1fb83f906a6 0x146c53584f9030e 0x148c4968521150e 0x3962095c5930256)) (q (w 0x29cc53789551d12 0x4ac2bb85830b1e 0xfec1fc81871516 0x1e4453b412b946e) (w 0x3b2433541878256 0xd4e351844f1bd2 0x29da22bc87d0cad 0x1ccc547812b0f3e))) (q (q (w 0xd4c7468a7e8b27 0x164c528835913fa 0x28dc39c8a1b0612 0x4ac5f38a768b27) (w 0x3722c9c59314e6 0x21f629288778142 0x3b146b58ea1151d 0x3afc44c8b9b10f6)) (q (w 0x28dc39b8a6f0c2e 0x164c5358eb312aa 0x7b41ac8a508c2f 0x3afc44e87e702aa) (w 0x3acc4aa873714de 0x185c4fe812b14ee 0x86c5e88a508257 0x2db40ff826d06b2)))) (q (q (q (w 0xc1439c8a1b0612 0x4ac02e806b125a 0x3afc44e884d0f7e 0x27f435a873714de) (w 0x29ac75989550c2e 0x28dc0c38a870b26 0x4ac3af8a8a8257 0x61e20f84828257)) (q (w 0x158a2c9c2430d79 0xebc19b461788ba 0x2a2c1a08e928ebf 0x123243fc12b0692) (w 0x23e43a448818a4e 0x8c24becb03125b 0xa8410b499d9022 0x286e0be837a8543))) (q (q (w 0x10c251bc07d0909 0x29fe2418deb0992 0x22ca5ddcb230655 0x2ac400a800f0032) (w 0x3ac07888b2978f 0xbb61768b6497a3 0x2d961e083c516ed 0x3c00a801911d9)) (q (w 0x17346fe4bd792ce 0x144428d801497b3 0x334e591832897cf 0x357e5868b11022a) (w 0x36ba6b5c3750511 0x53a6d7caef001e 0x241418c4dcd83a2 0x4846aa820e920b))))) (q (q (q (q (w 0x209c41187b51012 0xcac02385549013 0x240447b884d161a 0x135c2234dfd8242) (w 0x396e6bf87489c13 0x1e244f94e5f829e 0x39b63c189ee9cd3 0x10243214e778e72)) (q (w 0x27ba73ec1f903e6 0x1cfc4f94e7f8f1a 0x1e3c4e14e779cee 0x3a266bf81549d0f) (w 0x36a745c5270e39 0x1a40aa4e8d8a5a 0x1d2472e832a9d1f 0x5400c885a9d27))) (q (q (w 0x454195485b801e 0x3a7639b89d09d2f 0x27aa74fc1e102a9 0x1cdc7364ea18f0a) (w 0x13b422d4ea393a2 0x361275ac6671d67 0x3a5a6c2c1f303ea 0x30ea74bc1f703ea)) (q (w 0x26ec0fc81f71ac6 0x358e75185311cee 0x27cc751c73b13b9 0x26fc19f8e869d7b) (w 0x26da743cb111d2e 0x1d2475e8e870d16 0x358c61d8b8711f2 0x3a8a743ce771376)))) (q (q (q (w 0xebc2d14e978d16 0xd041f989bf0b47 0xb541be83e71386 0x20743df8d3b062e) (w 0x7cc74b87491202 0x7dc5888d6313e6 0x3a1c4a48e771376 0x26fc1f18bec87cf)) (q (w 0x7d41ab83451386 0x1efc18b8e771376 0x7cc0fb87491202 0x2daa1f1ce771376) (w 0x16344404d3b8b1a 0x3af434489cd010e 0x276433785450806 0x270c3d187a513d6))) (q (q (w 0xf9c4db83e306ae 0x25242988b111ac6 0xdf45ce43e39d0e 0x134415486ec87cf) (w 0xf8e1f189ee8f4b 0x26ec1f188371875 0x30ec4dd43e39cee 0xf8c44e87bf1cee)) (q (w 0xf8e6b189f30e66 0x27cc1f1873d13a1 0x21c0af43e39ac6 0x1894272862a93a3) (w 0x358e3ab884e9877 0x3a1e29385810c55 0x39f274bcb8f0a85 0x1ccc7344e7d8d1a))))))) (q (q (q (q (q (q (w 0x39a41ac89c29cd3 0xe5c2d183f29d7b 0x27844b88e330dfe 0x93c34081e505aa) (w 0x1bc6c289dd02aa 0x15ec4ec89cd1cfa 0x27940f881f50aee 0x3af44db83e313aa)) (q (w 0x232463288371622 0x2db441f87e5107a 0x25240f98343137e 0x26ec73489c306b6) (w 0x10cc24441f19cee 0x94c32d840300ba 0xd4c4f086770c86 0x1cd44ee8e7d139a))) (q (q (w 0x2e8c63288c903e2 0x26fc5b68837107a 0x7e40f981f50686 0x39a44e183e313aa) (w 0x39dc4dd8ebd136e 0xd6c6c2894883e3 0x20743378e691386 0x1acc4e68e7d119a)) (q (w 0x1aa44ee8ebd136e 0x27cc7508e9d03e2 0x279442d41f18e66 0x7e60f88e7e83eb) (w 0x1c222d1c1290b4d 0x216e38d872309ce 0x1c8a4a4c52d197d 0x2daa4b8c6e30a42)))) (q (q (q (w 0x1a244e689b78aea 0xf8c4ea873b13ba 0x23e43a481f913b2 0x7cc0fb831b170e) (w 0x39dc4dd878b13d6 0x27524dfc1f113de 0x3a8a4e1c3e31982 0x270c2ba89cd0d12)) (q (w 0x26fc2ee85cd03ea 0x27643a4878b13d6 0x23e41f189d503f2 0x7c44f7831b170e) (w 0x7cc73b89bb03ee 0x7d62be85a683e7 0x18a20fbc5dd1655 0xe9c2f241f98a5a))) (q (q (w 0x26ee290862a87c7 0x7cc4f949bf8bba 0x7cc0f88e6c83e7 0x7ce43f895483e3) (w 0x20ca317c3fd0c5d 0xff441a483387fa 0x20d673181f287fb 0x1da2d1c57d0b45)) (q (w 0x19cc68240778b1a 0x25563398cfc90ff 0x108a4e1c6731b21 0x19cc6bc44238b1a) (w 0x27562ba8e52939b 0x31124ecc68d1aa5 0x2404849dd8cee 0x2c080408f811e))))) (q (q (q (q (w 0x19dc69c409181f6 0x4062e18d7081f7 0x2e12462c4b11189 0x2b5a4f0c489006e) (w 0x125a4f2c67f0d16 0x2fc22dac5b50b76 0x339471c45bb8c5a 0x32945ee895893d7)) (q (w 0x19cc4be85ba93df 0x2cae3d281a893e7 0x34cc47c4b6b8eea 0x25fc3a44bdd8e92) (w 0x2fc61848c0892ff 0x35d415e87b104a1 0x1ec607d82250cee 0xc2440b8b870635))) (q (q (w 0x14d44414c45840e 0x35a43da84130ea6 0x8c23284b90e1a 0x233432186411396) (w 0x94c128804117e2 0x1f4c43588dd188a 0x137c190812b104e 0x18b411286770cb6)) (q (w 0x1b1410383090f62 0x220a3a9c1f101f6 0x220a29dc75b0a76 0x218c3aa84131a16) (w 0x7c425c88851aca 0x315c2998c348eab 0x1d543ad853b1106 0x12e438682910ea6)))) (q (q (q (w 0x2334321864108ca 0x137c190812b17e2 0x10412880fb0d8a 0x89433b865b04a6) (w 0xc6a29dc1f10c5a 0x7c471d470d841a 0x1b9417f87228eab 0x1ec65c7831e8eb7)) (q (w 0x2eea435c5e112f5 0x15524e5cb11161a 0x190a61ac5390212 0x165a622c31b1d32) (w 0x329631286270a4e 0x33960a78b1d15fd 0xc9a59ec1151679 0x1962682c36906d6))) (q (q (w 0xacc1588c2f985e 0x354e21c86569a73 0x2bea6b2c11502a1 0x2b226b4c78b0f06) (w 0x2b6c6cd4d718f1a 0x35e608485529aeb 0x16046c2c5db0c55 0x39741944d918a4e)) (q (w 0x42421f8bde9b37 0x2f7e0f88aff0aa2 0x18fa719c4390aa9 0x101e39584070da6) (w 0x38e608d83110655 0x1d2271dc28d0421 0x2a9266dcaff19b6 0x1e1c5754e538f0e)))))) (q (q (q (q (q (w 0x2b743448aa09cc7 0x1e0c56a4a7194e2 0x2a7c69a89309cd3 0x23ca282c5050a16) (w 0x24f400a800f0032 0x14842ef86268a17 0x39de58188f49cdb 0x1d2448088f90f7e)) (q (w 0xb341528d6a9cfb 0x72c0e481a10346 0x15c02d85648343 0x12e436a8b76859b) (w 0x35ae0f886430c82 0xcb273fc44f1795 0x28da74ec3c7023e 0x17e42a94a378842))) (q (q (w 0x21d42234ea1821e 0x17dc2fd8b769d47 0xc2c18c4ebd83e2 0x148c28b800e9d87) (w 0x2560f880949d8b 0x241a63cc1f118f1 0x7c45f0490783e2 0x315e0f88c5697c3)) (q (w 0x1eb2003c1f1000d 0x7c468547ad83e2 0x1ede0f887b69a17 0x1ed23d7c1f10f5d) (w 0x7c441347b583e2 0x20a60f88828904f 0x1f4a411c1f11045 0x7c43ea47d383e2)))) (q (q (q (w 0x9de0f882768fab 0x35ea4ffc1f113fd 0x7c40924d7b83e2 0x2dde0f88b76824b) (w 0xbaa16bc1f105ad 0x7c46ad42eb83e2 0x362e0f88d8a9ab7 0x380a69bc1f11a6d)) (q (w 0x7c47214e0383e2 0x2d960f88b649c87 0x2022482c1f11209 0x4f45af41f183e2) (w 0x3ac0788a8c9013 0x1ed4409822e9d8f 0x2aec1038a049d93 0x2476042891c9d9b))) (q (q (w 0x16ec32084b90db5 0x1c72768c2070c5a 0x2b8214dc2a30536 0x454672471d8e6a) (w 0x3c00a88ee9da7 0x1c6276dcacf0032 0x125a76ec6e30a3a 0x1cb432c4edf8f6e)) (q (w 0x23dc4268ba30656 0x1b743914ee19202 0xc6a772c5271dc7 0x7446234ee7840e) (w 0x75c0f0896e9dd3 0x3bae2bc862a92df 0xfca614c1fd1851 0x1932153c2a7053a))))) (q (q (q (q (w 0x10d42a84215842a 0x1eb40914eed8bf6 0x3bbe0878ce48247 0xa041d54ef183b2) (w 0x1164335428184f2 0xe1c18c42398472 0x3bd62028ede9de7 0x12122c4c5890a95)) (q (w 0x3bde210854b0056 0xca277cc78515ed 0x154a77dc309022a 0x306277ec5ff021e) (w 0x240447c87bf16a2 0x81c77fc7491833 0x2bbc1818a0e9e03 0x1b3429387189e07))) (q (q (w 0x1a3c7814f058d96 0xc1c5774f038d2a 0x1e2c5774f07927a 0x95a785c3031e13) (w 0x16c3324f0d840e 0xe42787c6cd0cce 0x1cfc1c84f118e7a 0x8fa78acaf31e27)) (q (w 0x3c4c5164f1784ba 0x221443384469e27 0x1d246a082549e33 0x3c467888ab09e37) (w 0x2bca78ec73315ed 0x1cec1c84f1f8f16 0x3c8e1128bec9e43 0x552792c78d1db5)))) (q (q (q (w 0x81c60c4f2783ae 0x1dd439d85b31aea 0x1b2c25484a5093e 0x314e1128c529e53) (w 0x54a77cc7331df1 0x3c845794f2b83ae 0x1f9c0a84f218e6a 0x3c7e78f8aee9e5b)) (q (w 0x952790cf2115b5 0x3ca43a44f2f844a 0x392c39f8ab1145a 0xce45164e4b8d96) (w 0x392c1c84f29840e 0xfc47908a0f0cee 0x127c25284a91e4a 0x3c8c3be80fa9c97))) (q (q (w 0x3cc640a8b111746 0x3cce112820704a2 0xd0c1a78a49145a 0x283c790867705aa) (w 0x2f565ea86409e43 0x392e7258f2115e5 0x3732790c78715ed 0x3c2c7254f358fca)) (q (w 0x3c2c3998af29e17 0xc0c577878515ee 0xd0c6074e4b9c96 0x3be677c8aee9e17) (w 0x3cde7258ae50d3a 0xc5a63fc69d18fd 0x81c184825717a6 0x199c7878f0a97a7)))))))) (q (q (q (q (q (q (q (w 0x392c57286cd1e6e 0x2bcc7828f089e17 0x10cc3344f0f9e16 0x3c3c7924f378436) (w 0x12942548f0b15e6 0x4544e54f0f893e 0x1ac180893c9e73 0x3c0c6ca8475141e)) (q (w 0x2b9279dcf0b15e6 0x3cf63668e4b0cca 0x283c643821b0ccd 0x2bbc284893d0602) (w 0x304c79d84f90e32 0x1d2448088ff103a 0x392c57286cb05aa 0x2bcc54f8f030d9a))) (q (q (w 0x3c6a643c4331e16 0x321c79e4f3f80de 0x12942548bd71e1e 0x15c7274c87893e) (w 0x272c11f89af0bd2 0xa0c10d825d18b6 0x19b4524811507de 0x1d24480884d11ee)) (q (w 0x19bc3668e4b15ca 0x3c2c5798c871c9f 0x127c25284a917ae 0x9746428a0e9e1f) (w 0x15d43368a9f0436 0x207416a8f0f1b6a 0x392c57287491202 0x2bcc643866f0d9a)))) (q (q (q (w 0x12942548bd71e16 0x1edc7514c85893e 0x2bcc6428f249d47 0x127c25284a91e16) (w 0x14142838f06990b 0x141654f828713d2 0x2ac42b68d651581 0x35d40358c1f0812)) (q (w 0xc0c34c850b141e 0x12a4252849f060e 0xd8a4f4ce4b15ca 0x24f418086bf0e86) (w 0x2b3c4f48aef0a12 0x11ec54f8f3b0a0a 0x24043f38c850866 0x29243a488ff1826))) (q (q (w 0x3c2c5798c870cde 0x127c25284a917ae 0x14167858f1e88f7 0x81c55887451459) (w 0x1ac60f82570812 0x1a642858a0f1aea 0x2a7c28283070606 0x304c480881d05aa)) (q (w 0x392c572874911fe 0x3c2c5798c870cde 0x127c25284a917ae 0x307e34f8f0893d3) (w 0x3c2c579843313d2 0x27a66438e4b15ca 0x19b44d7821b18b5 0x2bca642c6cd0c0e))))) (q (q (q (q (w 0x3c5a727cf0b1c9e 0x36d4642866d059a 0x213414189e91c9e 0x2b9452487491202) (w 0x321c33786cd1c96 0x12a45eb8f0b15e6 0x3c9423d849f094a 0x12942548f0b15e6)) (q (w 0x1e3457942cd893e 0x1bc60f8a9e88f7 0x1d24480881d04aa 0xb5410d825d141e) (w 0x3c2c5798e4b15ca 0x3ca412b425d8cde 0x1a6434f8d7513de 0xb545078505060e))) (q (q (w 0x12942548e4b15ca 0xb34643866f093e 0x2a7c2848f3a859b 0xc0c353850b15de) (w 0x23fc60982cd0602 0x19bc7858af30e92 0x321c12e866d0866 0x127c25284a917ae)) (q (w 0x35047258ae50d9a 0x2bcc643866f0e92 0x1cbc72c425d9e16 0x3c1456742cd8656) (w 0x2a7c3c5878d15de 0x14163a4866f1e06 0x974282835b15e5 0x142639f8af68a0b)))) (q (q (q (w 0x2a7c6ba806d1e19 0x127c337869f0d32 0x11d24f4c4a9094a 0x3c0c03682551e6e) (w 0x1c6478284f9153e 0x283c2848a2d13d2 0x2b3c18383030a16 0x1e0c3c5878d15de)) (q (w 0x1b3416a835b15e6 0x1b2c25484a5093e 0x207412e8e4b15ca 0x141447f8c131202) (w 0x127e08d855284bb 0x298a252c5e70c49 0x141612e84a98f1e 0x57c07880eb0801))) (q (q (w 0x14263c78af281d7 0x2212254c4a915e5 0x189a4f4c5b90b8a 0x352472c4c1f8bb6) (w 0x2c34480884d022a 0x1e2478e4c8591ee 0x15dc2c5845a990f 0x14146438af29a83)) (q (w 0x190212ec25d14c6 0x68a282c293052e 0x3cca018c1a50062 0xc345f04c878cee) (w 0x3aac30b4d498616 0x392e3db88748c2f 0x10242dd4e4f888a 0x35be6b783269e07)))))) (q (q (q (q (q (w 0x95a782c84d1746 0x16c22e4f0780de 0x2fdc4678cfc9e13 0x97438d8ef8919f) (w 0x38ca785c6cb0d9a 0x1ccc7904f0f961a 0x2bdc63f8f0a9e2f 0x38d45604c7f8e66)) (q (w 0x10cc21c8a4912ce 0x304c23889dd13b2 0x81c49e88cb00da 0x283c27c852d0b76) (w 0x32e435a871f0812 0x97436586cd15de 0x2b943c28f0b0cde 0x1ce43a58a2d18fe))) (q (q (w 0x3c5c56787371562 0x11c63998af71e16 0x11c456d86a91df1 0x4b42b344719e16) (w 0x1d2e10383168d53 0x11ea02ac05508b9 0x232e567847b88e2 0x19b410d8c771e25)) (q (w 0x20746098d950866 0x1bc3a4890111fe 0x1a8456d8a9f141e 0x2bcc4b386990d3e) (w 0x13e438d866f08e2 0x1b2c57786cd0e3e 0x1d0c35e49dd84ba 0x149c38d84710696)))) (q (q (q (w 0x97436586cd0e3e 0x31fe2048f1095ef 0x208a65cc47115e6 0xf041028e359a6e) (w 0x94c1958d3905c2 0x283c1128f2f1e46 0xc2465c8adb0d5a 0x304c23b8af7145a)) (q (w 0x23fc426881d1746 0x1b043a4890111ee 0x13e438d866f1506 0x1ac2388af315ca) (w 0x149c54f852d127a 0x97436586cd0e3e 0x2bde2388f148d83 0x2bcc3568c7f15b5))) (q (q (w 0x149c54f871b08e2 0x97436586cd0e3e 0xfcc1be831895b7 0x26bc09283d3061a) (w 0x102c0a8815503ae 0x2b6c35e87411562 0x11d423b843d0872 0x23fc3f387bf1826)) (q (w 0x2bdc51687491202 0x24f403586c11492 0x232c293852d153e 0x19bc27c89dd15ca) (w 0x1b2c366871b0e3e 0x2bbc531825d1506 0x10f62388af312ce 0xc5a35ec107029d))))) (q (q (q (q (w 0x102469946c18616 0x24f62db8db89197 0x2f8432d49678812 0x20c6418850e935f) (w 0x277610484110c85 0x125a531c5fb1109 0x11c42844a838bf6 0x1bc23b443d887a)) (q (w 0x2b6e29486228a13 0x2b9641182230f5d 0x11c4579878b0879 0x42408987b6887b) (w 0x32e61be877498ff 0x36e62a183190b66 0x454020803f0599 0x18942948596859b))) (q (q (w 0xdbc0b54ef98c4e 0x8bc3ea880e9e17 0xeec1d988269e23 0x3c4e10089068767) (w 0xbc2a54f15863e 0x12a623884a8805f 0x3a9a78bc3410879 0x2d446dc4f1d8bc2)) (q (w 0x14c448088f90f7e 0x11c457986cb0e92 0x25fc5794db98612 0x2bdc516830908e2) (w 0xfcc71483dc9e3f 0x36e45608f1f06fa 0x1cf45588f171492 0x28b412e82870506)))) (q (q (q (w 0x12a41c8843d15ee 0xa0e2388af3159e 0x2a7a143c52d0e3d 0x1a4434a8aef1d16) (w 0x2bcc12e86cb0d9a 0xa0c3378acf08e2 0x283c1ab843c84bb 0x97623d84a904ba)) (q (w 0x1962141c1210f5d 0x2fc215ec2b5057a 0x44c0a84391840e 0x110c2aa443d80be) (w 0x1502238cc7f0f6e 0x23aa23dc40f097a 0x9d636482751042 0x121a254c1e900e1))) (q (q (w 0x22b42e446cb8a52 0x22c42e446cd905a 0x15542a88c7f0b3a 0x12dc1fb88f7161a) (w 0x2d4429885430a8a 0x149c2ca482191f2 0x17222cac489090e 0x124c223482d8926)) (q (w 0x78c43a88b10b92 0x5440aa811318fe 0x1534219859500ba 0x31fc5414a0f8292) (w 0x9d63638274945b 0x3ec71c86c51dbd 0x35b44154a49844a 0x111c71c886f048a))))))) (q (q (q (q (q (q (w 0x10441668a491d46 0x35942ce84b70812 0x1f9c42685430a8a 0x23e45818b511202) (w 0x396426e88351746 0x2c3408a8aff0a62 0x29a2415c74911ee 0x353a41aca4f0672)) (q (w 0x299465285e50c12 0x1cfc3c1883490df 0xabc1184a498f1e 0x353a54fc25304ae) (w 0x189a558c5cf0bbe 0x24a45208ac18a52 0x1a412b4acf9476 0x22ac26e882495df))) (q (q (w 0x12dc2ce85c91042 0x2d4429885430a8a 0x17c0a8482191f2 0x2bde63f87b715e7) (w 0x94a5f8c78315e9 0x1e3c67d4d6d808e 0x1e0c19c8a4e99f7 0x2922745c73f1b73)) (q (w 0xce44fc482b9056 0x2926415878f13f6 0x7840eb8f0b01c9 0x1edc0388d3f0622) (w 0xb3424b87ef0f92 0x167425b84090822 0x150c2a28b1b1aca 0x2bfc2988e5909ba)))) (q (q (q (w 0x2c3452482cd822a 0x23fc42687e716a2 0x1d2448088f911ee 0x1fbe41589fd141a) (w 0x23ac108826f0625 0x203c405859f153e 0xff403784351c86 0x31fc3aa87ad0f6a)) (q (w 0xfe40898109022a 0x84625b8b0d0aa2 0x842415c6ab1dc5 0x42408a800704ea) (w 0x2c342a883f90226 0x292667f87748423 0x1d5267fc78b1495 0x44c08482110872))) (q (q (w 0x12dc586855107f2 0x336c08a8e8a8423 0x136424b4e8b99f6 0x1c3aa82751b2a) (w 0x42408a83f718fe 0x17ec41242758a9e 0x22ac1f48a611e17 0x33e430a875d0b92)) (q (w 0x2b0449543e987d2 0x78c0f08a5b14aa 0xfdc2d985e907d2 0x207401382570816) (w 0x9d46bb86150046 0x15142ce843d096e 0x1fbc47b88ff1826 0x150c48087e7062a))))) (q (q (q (q (w 0x1d2447c8b510a62 0x3c2c45543e99d16 0x1d7419c85c9148e 0x2b3a6dcc6151b72) (w 0xfa46dc81e10672 0x9d42058d770c2a 0x23dc3f78315022a 0x16742f488ff1826)) (q (w 0x24043f3843d1d16 0x151425b83f70b66 0x23e45a885310a86 0x2b0449d43e98e92) (w 0x18545f28a9d159a 0x1374037806500d2 0xfa42aa81511cbe 0x16742d983f7096e))) (q (q (w 0x1fbc29885430a8a 0x23e45a889010fce 0x17a43a488f7161a 0x1cfc53443e99d16) (w 0x24ee3118acc8c2b 0x2b3e1298e3b04a9 0x36e601184650ea9 0x1374011846517c9)) (q (w 0x1674232c55502a2 0x150c2a284b715fe 0x1d0c5044e3b8a62 0xc7a1f4c3e90fde) (w 0xae412a47ef8ed2 0xe4c13b88529d17 0x3c2e0c9831e90a7 0xd9278bc78f1431)))) (q (q (q (w 0x3c7e3a3814907d2 0x32946ed86090955 0xc4c517836707c6 0xfcc31688eb0f16) (w 0x166c2cf83a71d46 0x1d1c2e489770926 0x1ed4298854d0a7a 0x285c1e985b307f2)) (q (w 0xc4e12e8a251466 0x1f403a801911e1 0xc1c34f848712e2 0x189c301878b145e) (w 0x5540f089270a52 0x1d612e8a290806 0x14a4243869f1a29 0x1d402e8069124e))) (q (q (w 0x2f7c24b8a2909aa 0x28cc61283130b72 0x5245158997144a 0x43c08a89010fce) (w 0x44c63f88b10866 0x15441fc8cdb0212 0x100c2d988f7161a 0x10243188543096e)) (q (w 0x23e45a885310a8a 0x1e2c36d40758e92 0x39f4103831f052e 0x238448087bf00ea) (w 0x2c342a883f918fe 0x151425b8cdb11ee 0x23e45a885310a86 0xadc06940758e92)))))) (q (q (q (q (q (w 0xc2c41382d904aa 0x7bc24a859f11d6 0x1e0204dc5c90136 0x1b2413986c50796) (w 0x16e40c98e431d86 0x18bc54f82010136 0x55421c8463086a 0x1d41088db90eaa)) (q (w 0x1f443df881d0fce 0x43c08a890d1202 0x31fc45887b507be 0x1eb442b880f1002) (w 0xfe40848c570f96 0x44c47b8b0d0aa2 0x150c2a284b719b6 0x1d2447c8b510a62))) (q (q (w 0x1cec51940758f06 0x12542e4409b944e 0x214442a87d3110e 0xc2c0c9828f0726) (w 0xf7c04d831b063e 0x94c12b82af0f06 0x151425b8411004e 0x1d40328d770a86)) (q (w 0x20743f385311e3e 0x23e45a889010f7e 0x2a0a03ac3e90e92 0xc6c361830d15ee) (w 0x119204dce7d040e 0x10f45868a2b04ea 0xc3447540d387ee 0x38ec6dc86c90d8e)))) (q (q (q (w 0x28b2108c55502a2 0x24ec24b42739456 0x36542cb84f909b2 0x153c63f875508c2) (w 0x17a40a4854d0212 0x34c10883f7087a 0x167421e8b0d0a7a 0x151425b83f70b66)) (q (w 0x249a069c5310a86 0x9cc0a880691582 0x16742f48a25184a 0x151425b83f70b66) (w 0x34c31885310a86 0x23e45a888ff1826 0x1d2447b89010fce 0x16743df809b0e8e))) (q (q (w 0x150c2a284b707ee 0x23fc60980d30a62 0x24043f388f916a2 0xfa43a3874911ee) (w 0x1cec68b409b80ea 0x15142088a2701a7 0x1d2447c8b510a62 0x3af2108c09b07d2)) (q (w 0x195c54f427394c2 0x2ddc3ea84e1101e 0x9d61298257055e 0x26b415bc3d3066d) (w 0xa3c1398275148e 0xc7c396830b07ca 0x86c15782110636 0x40c2a7825304ae))))) (q (q (q (q (w 0x5440d784b7004e 0x150c2a2859d1aca 0xc00080651aee 0x1f9c29880750136) (w 0x2d4448087bf103a 0x1d2447b8ba311f2 0x1d5421a84968007 0xfe4089810918fe)) (q (w 0xe3c6800280eb 0x26e1c2820b063d 0x1e2c5088cdd1bb5 0x25d450a83a707e6) (w 0x150c4dc85b90b6e 0x4544fc8f1f07a6 0xc66d810f132a 0x1d2447c8b510a62))) (q (q (w 0x1a7c6c4421184ba 0x1e2c1568a111a36 0xc7c761820b104e 0x28340f08193124a) (w 0x9742048a011372 0x386c34f859484e7 0x1724139815500ba 0x2f7c5058783142a)) (q (w 0x1f9c2a6853d0422 0x100c50689010f7e 0x15442198543096e 0x43c4ca88f7161a) (w 0x44c08487b51e3e 0x31fc45884091402 0x14c44fb85450822 0x336c3a488f916a2)))) (q (q (q (w 0x27f43a3814907d2 0x1b7429742118006 0x32c3158c3b03ee 0x28542cb8f1d074e) (w 0x2004230897503de 0x1eb43aa85b90b6e 0x5242a6853d00ea 0x12dc2d98a0d13fa)) (q (w 0x43c1ef81130212 0x285203aca09140e 0x9c18f873b0ece 0x36e4504815500ea) (w 0x4240898f1f0422 0x1efc3f38cdb0aa2 0x27f447b8b0d1202 0x27dc2a18545096e))) (q (q (w 0x1d2447c8b510a62 0x1d6001874707d2 0x54472f80410951 0x2a0c3e48c7f0aaa) (w 0x24043f384110812 0x28344fe88f7161a 0x14c42a18545096e 0x23e45a880750b3a)) (w 0x84600189fb0e92 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,50779349004302458756079641),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,62871669684270893469147278),(23,8117540287059636330629),(24,990895282651873413),(36,128450951049373550557331463),(39,127558852092039),(42,1035941177416278159),(58,415984427043286279477340577817),(59,8892371098750474723463),(71,900812294652559497),(72,954862087519273109),(74,4683326650489069047411050351887272877389692945),(77,1387164214929825837),(84,1013428677307343007),(87,1085494519158849702),(92,7674750854955969683591),(105,125906161967156),(114,15827675737901775372307),(117,534850247008262335703962157190),(125,13208364209366676987945),(128,15385147564608570695757),(145,163424406791147737239764647940),(146,212945636025492529259076435972),(147,689133764974657566),(149,1491011),(163,963870386419851397),(180,10404368998033204142103),(188,999920078253432979),(195,70126147119328882568274118),(197,4381525419301844682499234724905092),(208,4746633559128831128088861266329748),(219,232751467765222564116929134614),(220,99135754491495030840434705),(233,1080989263015518249),(239,8302034753247350726857),(248,28317776298909169624835092882556359134184931999748),(249,548888),(250,1040449724912705686),(251,1139534415280054460),(252,1085491220154351761),(263,10773348923201055662084),(264,3894638628328164030196447235973145),(266,8707908163811694452869),(267,810742502202318980),(268,1026919682631073957),(278,10846928735012546469894),(279,10847144907794660253702),(280,10847144912193109417990),(284,1044962121572753543),(287,819750800968704134),(288,1035925232349929606),(302,235),(315,1806001728584532012),(320,864795044384989340),(321,119989097627488584571437060),(323,8892402629996791070865),(333,8892402627796626940069),(336,810740302977540228),(339,130305081458861),(347,869295344537821334),(349,1396146124410445839),(350,13208337187768711503919),(352,126941269622481847775969294),(355,1121523314164293729),(358,39190326541199315507543640824677730869109844148249),(363,14905446628855839596585),(367,1085495069048758447),(371,1080943079768596521),(373,277330607695589446404865884176),(374,8633945523490613698722),(398,128150748948012475185659933),(407,15975159621249294188566),(424,84116934918184),(425,9187518998432269648040),(440,1270082716897075218),(441,124826092160020613624643610),(456,1950114167680049193),(458,8633945525140149616802),(459,8633945525139679756445),(462,170978085085234),(470,1135011022027219100),(473,1819512527936544812),(493,105565935476894),(497,1139543210634780829),(499,139102985756733),(500,54710091988563471920439321),(506,80273342496835),(510,224307217989731),(511,887298196832829572),(512,896305396087570564),(515,107598567378292547061915721),(521,11953868503918762827780),(522,11953940561512800755716),(523,11953940565911115702276),(529,8892362091551219982469),(532,1026937276964864197),(533,954875284611965060),(534,1026932878649892996),(535,1026937276696404100),(536,1026937276964839556),(542,1261055727171215367),(546,12027664488512367419398),(547,12027736546106405347334),(548,12027736550504854511622),(552,579421832775745762476176982148),(555,12138453053641413378118),(557,963883583378350214),(558,1035941177416278150),(559,1035945575865442438),(568,8296352310013454361379438493581316),(573,881516070503235683983752314957),(587,15053020595190753755202),(589,923326993851793540),(591,12617996332616565317651),(592,932334193106534532),(594,623989790068521253647528067228),(595,986377388634980484),(597,119860593524899),(606,107598235323386772811522116),(623,13208332683068297371689),(628,68010268680582949835628694),(642,13134550210374361653293),(644,99135754491495030840434713),(645,981897982155816976),(646,12396716470724299653136),(655,8560262140434175893637),(669,59488956659663841706005026728650768388),(697,3136315825087490465842),(708,8117526769666905809044),(712,977365239832690760),(713,9150634525732254580777),(714,41210956504515735694680840013048119432),(718,186923352809557),(721,1040449724912705683),(723,1040450275608436886),(724,302085178237183191116620750877),(730,123314344747336099095494722),(733,107598235332395619655786537),(754,1139543210634739869),(757,14610298741271156064322),(775,1008928926440472731),(778,105565263986752),(779,8486502191785355886792),(815,8892393620047616409767),(852,999917878961758361),(856,8597047484457519939624),(862,1261038134381191187),(864,1387141674538803236),(869,70125999477814051338330248),(870,2515281263158786803703400460992540),(877,13429788193594314162220),(886,1080994217999302828),(887,1135037413527748780),(893,13503521126143398363182),(898,131957436235950),(899,131957436039342),(900,131407076245678),(902,1387164214124494853),(910,138555176222820),(920,1927607717301207090),(933,11363649245956354228265),(937,886396201694690895436865437737),(938,247610980104290664207699984388),(941,9335137996364538290321),(943,100616455241791),(978,131957302001805),(980,113260906021007),(981,1265559329550417942),(982,1769950938648330244),(983,1787965337157812228),(984,187470759501860),(985,124824173590529663033212935),(986,1823994134176776196),(987,1842008532686258180),(988,2150158270771006118234128973406212),(989,3210116313280386695193),(990,3514653),(991,3547445),(992,15237379927543069720595),(993,1860016886029533206),(994,15384953880132746133523),(996,3350793),(999,3481873),(1000,3547409),(1001,1751958533056086060),(1003,128452426897000134244352014),(1004,19647332235247981995261984),(1005,1396149973036482579),(1008,3449113),(1010,3514649),(1011,3547417),(1014,3318043),(1015,11363757359288130379812),(1017,3416349),(1019,139104864895060),(1020,3547421),(1021,136352327770232),(1022,3514655),(1023,1396151622304153622),(1027,3219749),(1028,1121520016703283359),(1030,3186983),(1032,3252519),(1036,7084252354570109820981),(1038,3547433),(1039,125732343802867218601263118),(1040,513166414500883000288617107126252527099908),(1041,1783483730447679532),(1042,14352044320389790793794),(1043,1819512527466643500),(1044,1842030525603495980),(1045,9335137994715271078064),(1046,105181121531399714988720156),(1047,14942340130748496445506),(1048,2271892347914856037619194541916176),(1049,218259904036963),(1050,1135006620221702198),(1052,26297162157928486757777430),(1053,3449141),(1056,1026930671908069381),(1057,7674638263315883761806),(1059,3449143),(1062,3547447),(1063,1878068121400131634),(1065,307041168638452088749129302044),(1069,8892393620598848618670),(1071,12986944727088527310875),(1073,3252549),(1075,3252551),(1076,3285317),(1077,9335065932722111774748),(1079,189339731877807788951054050615010642082572409726959680),(1080,3318087),(1081,3318097),(1083,7674768869354344947848),(1085,3481929),(1086,8892253978219175354504),(1087,13208413748962578186278),(1088,72846340934460285912645768),(1089,1945622115810689074),(1090,14610298737421724516418),(1092,80273342496875),(1093,756685010740740136),(1094,1040453574210543817),(1096,1026900988382969956),(1098,229254349103186),(1099,3449173),(1101,267426484283608800526548410404),(1103,9187181161932111904790),(1106,3514711),(1108,8302039248048467902494),(1111,900800198816596040),(1113,954843394345042004),(1115,3514721),(1116,864771401797632064),(1118,1134987379439861884),(1119,1080944183911415920),(1120,963850593599782998),(1122,15385052987366054699085),(1123,2535603289261842429467073706270749),(1124,3481957),(1125,15385039467770274086965),(1127,272378244514577812723161440294),(1129,3481959),(1130,257515709381291294091886379016),(1138,819735405523927094),(1140,1035908187637710950),(1141,1860053722890649650),(1142,684627416702812184),(1143,1008886589873487968),(1144,810728206269186100),(1145,657604719426961424),(1146,107605761626497342771732521),(1149,1134992872366907445),(1153,1026930674324283433),(1154,6247244621162532862840330510188548),(1155,6247244621162532862840330510475270),(1156,12581242475300793319484),(1158,3383679),(1159,1117012568181407864),(1166,7416352309540343185424),(1169,1544768760739938326),(1174,27918278760),(1175,8892402627798036652237),(1182,1531292598890307652),(1188,8892344072205847748753),(1194,13208413752811003355174),(1195,1396163716932083743),(1203,12544348975607361216585),(1207,711654505246302225),(1208,9335137996365679403184),(1214,23958855784),(1215,544992733543440434),(1230,14647174191377277050886),(1231,711649014467035166),(1239,3991977687542609296293890848450006720660520964),(1243,1085491220020125897),(1245,1085491220020134093),(1247,1139543211977146573),(1249,13208413748962577801223),(1251,72846082639502610793832584),(1253,15237433991081509568534),(1254,544994935452770340),(1256,7969898756286629200020),(1258,1013430876867518665),(1260,99135643833552435346219033),(1262,107598235323386772274356229),(1264,574473094970082794893888102536),(1266,1035953266741813289),(1268,119687567270473414545522717),(1269,1035937876733272169),(1271,900803498021822473),(1273,4464575992129231691817),(1279,983027757818548728225922727940),(1287,7730791765905414290890745578105130715570395593096916929752577739380170756),(1293,855787295844065427),(1294,122407650373614628820762655),(1307,65289853509024612403519621),(1308,8855464075059792781364),(1316,76473007690308538030039104),(1321,8855464076159304409142),(1329,119687567279483363183394882),(1334,8412616104406569263134),(1336,1080989268317249641),(1338,8412616117600708796470),(1340,8412670170691841892436),(1342,8892344075504718643407),(1343,586853704731496090487578239174),(1344,8412616116501197168692),(1345,123314344738327250707513410),(1346,9298185943824139755625),(1348,3210012724991399206943),(1350,1116972980930379896),(1352,11400574283493642354724),(1359,6004321182859828938078344638955526),(1368,8302030241949530955840),(1383,6004316231099598000573751083728900),(1389,8302034753247350694033),(1394,17613609726801645310645872814238875652),(1399,89464347790445215033270289),(1401,1261030437330010119),(1407,1540282755446382614),(1408,69823140833611887920095368),(1409,3416421),(1410,1860038328989564950),(1411,28412966809682178847457288),(1412,108313439240333),(1413,169328817659957),(1414,3383639),(1415,886458763716739087168616841238),(1416,3383607),(1417,2547993),(1418,1265545583842967574),(1419,2287643992258695602198),(1420,3456759802112509794809503356636015011421011972),(1421,1261055728110796825),(1422,2810137),(1423,1265563178176757782),(1424,102767107283359978765328436),(1425,1540282755446104086),(1426,1396149973036736534),(1427,11437373172956055117855),(1428,186923151450197),(1429,72544293960510362747117716),(1430,1013428127551529110),(1431,84120693112872),(1432,1720435537103970366),(1433,12147720312),(1434,8633945526239057166495),(1435,13208364209916567396422),(1436,8006751685094735937600),(1437,977347096280104984),(1438,31133234447846165530992665),(1439,1535779155818987590),(1440,2531613),(1441,136899465838632),(1442,188571949088836),(1443,423386199433461828),(1444,977365238222078024),(1445,12654934865557425012774),(1446,170976205807638),(1447,107606942200102011332534308),(1448,3416405),(1449,84116934934568),(1450,35187996295192),(1451,227799103071384261606997467148),(1452,1044962120432017577),(1453,65974992961560),(1454,227806659927749087301925576716),(1455,1121520016703086742),(1456,8006751703237483102272),(1457,8412724170455587283040),(1458,262470492037476332793527459884),(1459,711652858059358238),(1460,436899747228983366),(1461,76473413554722349822222484),(1462,169328482099236),(1463,16711122996),(1464,1139543212245614780),(1465,16979525716),(1466,16979230772),(1467,262470492037476332793191841836),(1468,16979525684),(1469,138555109081185),(1470,109959216431156),(1471,3088693),(1472,13134550210372348305444),(1473,1540340480276619346),(1474,574473094970082794893887996036),(1475,3416373),(1476,92919001186358),(1477,1139543211641512124),(1478,154485410668594),(1479,2793781),(1480,187470289715236),(1481,3136315825087020679204),(1482,3136315825087154921508),(1483,32644834507279763442909252),(1484,31435797993682746101760036),(1485,3514709),(1486,139102986403949),(1487,207264116547666),(1488,8302007728899599098006),(1489,3383655),(1490,131956428709984),(1491,131954281226304),(1492,9335065933273479381197),(1493,136355548954689),(1494,186922681532467),(1495,123158188204128),(1496,123709555343453),(1497,206716307021865),(1498,131407076188334),(1499,8892402627796627202245),(1500,8634089655173444591813),(1501,103374594981762691779313686),(1502,9335137996364538290345),(1503,105563317805080),(1504,279253417023799318),(1505,968358042658701342),(1506,85838345315539250143535116),(1507,981901280825409620),(1508,3121461),(1509,1013430327178879174),(1510,136902620119112),(1511,7969898747490334834833),(1512,7822126636516986896468),(1513,257522055762161382530610438152),(1514,267426484283635801780595769380),(1515,981897982155882520),(1516,1139534415481462938),(1517,169330361204789),(1518,4464580486932766097461),(1519,31240779577655527425639675988981227375052806209540),(1520,2150190453584585897409895756611588),(1521,1387141674270367780),(1522,2150183033198643116711202311913476),(1523,8634089656273023344775),(1524,12581147876616525348872),(1525,1139531116677685405),(1526,1396149973036736550),(1527,9335106447525364908189),(1528,16912425067),(1529,13134568226422340083780),(1530,2810167),(1531,89464348029142593159110694),(1532,1720435537103798323),(1533,1396151622304178214),(1534,1531277205324840989),(1535,136899399000088),(1536,107598124629397786098835497),(1537,8412616123095850721344),(1538,106115624206397),(1539,1540282755446382662),(1540,238047824592932),(1541,1400671166997774358),(1542,623994626362167588914137268428),(1543,100067437764742),(1544,1544764912113598486),(1545,3514697),(1546,12544240884268099321929),(1547,186923151433779),(1548,1697907642758242340),(1549,138551351017569),(1550,623994626362167588914137006252),(1551,1013431976244936861),(1552,8191210155471250104470),(1553,8855464086055177527368),(1554,8412616116498780954676),(1555,8412616117598292582454),(1556,8634116660276118233255),(1557,3394583760613008416790),(1558,1400686560898859058),(1559,886458763938104537795170590758),(1560,99135754459968184181399577),(1561,1080989261941514281),(1562,1540278906014343187),(1563,999920078253449373),(1564,153940822065177),(1565,123709823844559),(1566,2531609),(1567,169876694179848),(1568,2924873),(1569,12545173125541533229092),(1570,31435797993673398306619428),(1571,247727118711250969),(1572,2695449),(1573,180875367694404),(1574,8117414155483744444549),(1575,229254349103172),(1576,756683907134595081),(1577,93695551328666361425813529),(1578,2793753),(1579,1751936540138848260),(1580,1135044007576961088),(1581,1396146123605008409),(1582,136897519493157),(1583,1135044008248049704),(1584,2810165),(1585,1121513960731312182),(1586,3481897),(1587,257506036793998641153001570312),(1588,6715326459403781218327),(1589,154484940881956),(1590,1396146124611698710),(1591,138549740183592),(1592,1540278906014556182),(1593,138550679707702),(1594,10367484533577982648346),(1595,89464237222577360865640456),(1596,33551491928950896100589612),(1597,89464237222577360865640473),(1598,8523260544995784310824),(1599,15089828501747556081668),(1600,1085498367650930864),(1601,113260906135695),(1602,13909236883231651323929),(1603,3800484172986658979881),(1604,138550679838774),(1605,131953475952692),(1606,12618036865012607475737),(1607,124825649627337670324174870),(1608,7674638264415529607304),(1609,1531292598487629853),(1610,8892402627797768069296),(1611,138555109081201),(1612,41210733388109899868707539066578862216),(1613,138555110064248),(1614,1121523316177813670),(1615,963857191877664901),(1616,972895730301067411),(1617,423388948346871830),(1618,614091105568215151004958228632),(1619,102767107283366575700852800),(1620,272378244514514778272773226518),(1621,136351589531748),(1622,1612350795918647366),(1623,131951596904472),(1624,16912769137),(1625,1013430876934611145),(1626,1139534415280054473),(1627,37783433323421443952320572),(1628,139104060407869),(1629,85837127803408787548921885),(1630,1085491220154351823),(1631,1013428677844271263),(1632,1085491219751690447),(1633,1013428677374484637),(1634,1013430327178879133),(1635,136904633712742),(1636,123709823844433),(1637,136905305260084),(1638,131955623436372),(1639,1135024764445753439),(1640,131951999557662),(1641,103374594981762692249214998),(1642,127558852329543),(1643,127558851551271),(1644,138548666638360),(1645,4464580491881843695638),(1646,855787295844065437),(1647,1013431976379195542),(1648,131951596871704),(1649,8117414171977157157012),(1650,3468379745756368805910),(1651,138552693170260),(1652,138551887863880),(1653,138553901129830),(1654,138550679904310),(1655,8892375604549394137252),(1656,99136086640974748669124625),(1657,8302025743848535875743),(1658,8892402626148500578480),(1659,1067447680156934276),(1660,138551350992960),(1661,12886384761),(1662,13208364209916567396390),(1663,131953610137654),(1664,8191210148874717225110),(1665,8892344050210917417096),(1666,1396149423549374502),(1667,99135754595085519187116040),(1668,8855391997672062066729),(1669,262468981064678267941168398340),(1670,138548666179608),(1671,12544168821175697858569),(1672,16912769145),(1673,12148039800),(1674,131953475919924),(1675,138550545686580),(1676,123709554417757),(1677,9335106449725394895010),(1678,139104864895076),(1679,12618036868861838114889),(1680,16710639668),(1681,136902084034612),(1682,8855301925678172479529),(1683,136901277941812),(1684,9297978755151536250903),(1685,9298185943824139460677),(1686,154487558414404),(1687,3394583752916427022344),(1688,3579051193653321211912),(1689,1878047778421571637),(1690,8633945523490613641361),(1691,14647012062339038109700),(1692,886458763716739078921877053478),(1693,1085491220020011161),(1694,9150454357554480742416),(1695,1396149973036507155),(1696,9187491977934352736390),(1697,1117018059497611305),(1698,139100838273117),(1699,1261025489930362899),(1700,2150190453584401461496005454520324),(1701,108202698242201285109932073),(1702,9150589481488032718968),(1703,981897982156210240),(1704,7674638254518985359493),(1705,108202919607636519910301769),(1706,11437229051169969717255),(1707,7674750854955835465861),(1708,186931808477266),(1709,119996218070693340481052697),(1710,11437260579116744433689),(1711,15237433991081979469849),(1712,7969961827575153287318),(1713,1878054926790836274),(1714,1261055728110739464),(1715,4462625347156688976063858680774672),(1716,16913399929),(1717,3969686470582679748221268326546125840978395172),(1718,89464347894028006462652423),(1719,886458763716739087169086742566),(1720,125359358943332),(1721,13208337187768711176199),(1722,1026940575633997924),(1723,1261030437799796741),(1724,12617996332616565071891),(1725,841831266974935055394060419076),(1726,869298644079050780),(1727,3088665),(1728,4464580457792821968904),(1729,13134568226422474448964),(1730,1013428677710053533),(1731,13134550210374026240036),(1732,42041724006838508032711102438137127057),(1733,307042983687456031321362907180),(1734,12147720276),(1735,1071984270166909129),(1736,1085491219550249117),(1737,72846340826363998915141768),(1738,99135754491495030974652441),(1739,1261048030589878297),(1740,1040435979809579158),(1741,1697891148070535190),(1742,89464348029139843910148101),(1743,1040449725718405270),(1744,31433842382078812738494472),(1745,968378385771577503),(1746,8191322747112812363911),(1747,7121262964898364047376),(1748,1603340298196131908),(1749,8892262985418564313228),(1750,732917933985353545507426983944),(1751,1080983771162443888),(1752,626470504595802700874704461969),(1753,12064648055249806393410),(1754,981902380337037398),(1755,972895730502393991),(1756,247610980067397176060280905734),(1757,16644571233),(1758,10367538587771379154952),(1759,99135754586070623149162501),(1760,89464348038150891455676424),(1761,1482849),(1762,1085473625820594321),(1763,127558852591655),(1764,1040453574143418569),(1765,70126220906306276918108296),(1766,1261024940040331286),(1767,1720506455603789875),(1768,9150670547930928717944),(1769,89464347790448513903558663),(1770,2941239),(1771,1932061834005889032),(1772,1400637077976170504),(1773,8892384591956164354210),(1774,8032705744873831698109764559454240),(1775,138553766740065),(1776,14462706768234515324934),(1777,122060219670551),(1778,138554572144737),(1779,16913399905),(1780,8560329690579020873862),(1781,8560262142083443769477),(1782,138551350796352),(1783,574473094970082798742581878982),(1784,767589927709886204974876516390),(1785,8892267488468435869836),(1786,8560262142083443261511),(1787,7895918079571503816727),(1788,74961444515344891086233720),(1789,107599010100150317097787465),(1790,13909236889828251287559),(1791,11437445232199360462895),(1792,11437445226701466550279),(1793,3456759802610970293228846808983953707041439748),(1794,13208337187768711651407),(1795,12617996332616766644255),(1796,12027736547755672788998),(1797,936845489248256133),(1798,9150566960191495512184),(1799,1531279404817883141),(1800,122608969900183),(1801,136905305161768),(1802,67102983763327300746215558),(1803,68010157743384189075587206),(1804,1035950524204638342),(1805,131952670613544),(1806,105564391579688),(1807,626466576952128180212448403588),(1808,139099496185896),(1809,138549739921448),(1810,1932094823381745732),(1811,99135754586077220420763656),(1812,123709487833241),(1813,8892375604549595537584),(1814,11275083816),(1815,8855464068462723014696),(1816,131404995559591),(1817,12618036865013211799574),(1818,2150098843603716468584700197396484),(1819,136904231419944),(1820,1396163716931960851),(1821,56831393532348857358355310152226381846),(1822,7674638263315883761800),(1823,1531279404817883209),(1824,12618036868861838041110),(1825,465523892125557326400555437718122614956036),(1826,272378244514564324466885181462),(1827,10810269458237556883522),(1828,10478448742390829416477),(1829,1472713363241877508),(1830,8892393620598513279152),(1831,212949263467218831024366600196),(1832,107606942218118060183298116),(1833,138551887667272),(1834,1085491220154351817),(1835,1085491220154343625),(1836,12617964804669589348377),(1837,18858582120),(1838,3088695),(1839,544992731664162838),(1840,2398324456702160904214),(1841,138553900974177),(1842,3579051193653321211926),(1843,123709756735643),(1844,138553498476640),(1845,8301967182757513912470),(1846,1085491220154261661),(1847,123709958094929),(1848,1261061226339966998),(1849,1531277205324726301),(1850,187470759501874),(1851,126041880375620437686001705),(1852,1071984270166843593),(1853,42041724001885539835292774635983650992),(1855,8523409192380991725769),(1856,4138096883630202113681146359382149),(1857,8117540287063193264261),(1858,8892344075504718635209),(1859,1085491220020109513),(1860,207260089524232),(1861,89464606297067675128766472),(1862,8892344050210917433480),(1863,1261030437799796753),(1864,1085491220154384529),(1865,4464580470438883541014),(1866,1013431976446255249),(1867,169880721203282),(1868,2924853),(1869,70126220901794978964242566),(1870,1396163716931960863),(1871,1261023840260202504),(1872,12617982821817683009561),(1873,252563344724350999821138575364),(1874,1860055372158091314),(1875,1139540462862344349),(1876,1607840595865649193),(1877,122060287959175),(1878,118761685901462),(1879,4501446951832616607794),(1880,11437260579116945760281),(1881,1076477972109123718),(1882,70126220897290830721892486),(1883,15385134050509878386741),(1884,1121523315305422983),(1885,1387177409069375541),(1886,262472003526792244406432153644),(1887,22817710147),(1888,1396146124611641369),(1889,169328817692725),(1890,8634089656273022886021),(1891,9150292209824074612856),(1892,252559716987521837668862312452),(1893,10330505461644010897425),(1894,8412679160296561352741),(1895,1387177408264028189),(1896,60487094653075555714904357878188310569),(1897,3468379745757912367129),(1898,8892407134144026886332),(1899,206716306792489),(1900,1396146124410314774),(1901,1008926177124515936),(1902,9335137999664684048585),(1903,262470492037476332790507159556),(1904,113945317250806005604073494),(1905,9335137996365947863216),(1906,76473450466229846036521136),(1907,1387164214124494889),(1908,247727118644125721),(1909,1013430876867526809),(1910,1540278906820091977),(1911,3468379745756368855065),(1912,3468379745758583447577),(1913,1387144422915194909),(1914,17614096571487847391846150224063021060),(1915,66498890031625530464845957),(1916,614086269754247217548077760657),(1917,11437373172956055117849),(1918,1540278906819698713),(1919,4464580490782197588004),(1920,36573843421024009725583401),(1921,881444743842984925567394422825),(1922,1072180899449401205105204060198),(1923,89464347903039054343864345),(1924,1035941177416278183),(1925,11363613213309903577117),(1926,89464348029142593159110664),(1927,15237474523479968129046),(1928,262474118076930293647676858374),(1929,6247244621162532862840330309115910),(1930,762603103169254499858438758406),(1931,105565196853300),(1932,2150187984958800258232302042628102),(1933,4464580466589988864008),(1934,1139540463197888669),(1937,11437445230550093045801),(1939,1261024939771830280),(1941,10330316306611169271816),(1942,238045945315336),(1943,89464348038150891925479432),(1944,10957829906074121445417),(1946,1932061284518535190),(1948,15237433991081509568537),(1951,36573843294899027950485529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687892,get4 s2687892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c0f183890b91 0x22ac011802702aa 0x17ec24b882518fe 0x1f9c4fd82111c76) (w 0x23dc58689010f7e 0x151425b8a0d13fa 0x1d42ce85310a86 0x23e45a8800313ee)) (q (w 0x2082108c3e90e92 0x784186862d1d4a 0x10403887b7088e 0x219c2aa81511cbe) (w 0x125c44287c918fe 0x2c3448087e70bf6 0x16742a184b711ee 0x14c42a284090822))) (q (q (w 0x1c63a488f916a2 0xfa44fb8a0d13fa 0xcda139c0750006 0x25d40b8888b00a6) (w 0x9c0aa831f0326 0x27f463f801d0046 0x265408a89f90206 0x72c0e78a83021e)) (q (w 0x43c4fc899507a6 0x9cc71d8103022a 0x1d42f4859d0422 0x2c3448087bf0fce) (w 0x12dc50689fd11ee 0xc4fb85430a8a 0x1d2447c8b510a62 0x286203ac78d07d2)))) (q (q (q (w 0x1e0c3c781718c2a 0x1a7c29384828423 0x9d628d8dae84e7 0xc4e4a7873f12d9) (w 0x30941c9cd3b1a29 0x1d4189834d144a 0x16cc10887830c62 0x23e45a885450a86)) (q (w 0x3382189c5310e92 0x33641d083e596e2 0x254c4b0894f0b66 0x23e45a885430f1e) (w 0x2b3a1f4c5310e92 0x202c2cf88eb0646 0x9c129432387fa 0x36e421c82250eaa))) (q (q (w 0x102c21a8ede88c7 0x12562c68bce88cb 0xf7c254c73f1069 0x18be1a08a1689c3) (w 0x34ec6b444e189c2 0x16cc39f8aa515aa 0x1edc3da83228caf 0x36e4298840b08ca)) (q (w 0x12dc022811b08c6 0x28941c98a1e8647 0x207427083230cae 0x2c342a885b31202) (w 0x336c298874911ee 0x84403a878303e6 0x150c2a2807507d2 0x14c43a488f916a2))))) (q (q (q (q (w 0x1d0c56c42118626 0x84618982111456 0x23aa189c99d1045 0x8841e5432386da) (w 0xe4e3c6821086db 0x23aa1e5c23d0cd5 0x2a7a1f4c6c90d8e 0xd3466c44e1901e)) (q (w 0x33ec39f80750caf 0x1e043c586fa8d8b 0x33e23e4c4930eae 0xb6441147d58f1e) (w 0x8041c2831e9043 0x214603a8bbe906b 0x329a42ac6c51e2d 0x221e29888578e76))) (q (q (w 0x3b4402e829104ad 0x121452f820711ea 0x16342938273082a 0x1e2c532888708c2) (w 0x24043df881d0f1e 0x100c3ae84331606 0x2d442a18545096e 0x1edc470886d11f2)) (q (w 0x23dc5868551008a 0x221e66d85310e92 0x221a49dc78f14c1 0x292452e488783e6) (w 0xc64103837d0f1e 0x1efc443830d0636 0x14c42a185b31202 0x221e3a488f916a2)))) (q (q (q (w 0x119413883c10f91 0x239c3aa84631632 0x2db43db82070402 0x207442683090236) (w 0x11448689010f7e 0x336c47b8b0d0aa2 0x14c42a18545096e 0x118e3a488f916a2)) (q (w 0x29223e4c887175d 0x1e3c18f8a5d06fa 0x16cc3e482050822 0x24043df85430a8a) (w 0x1d2429888f916a2 0x1f2603a885110aa 0x120a317c62f129d 0x21462c685270d56))) (q (q (w 0x23d418f82970db5 0x16e44a24297840e 0x10545b88465074e 0x1e2c4b4829712c2) (w 0x7cc3db886d11c2 0x11458189010f7e 0x336c47b8b0d0aa2 0x12dc2d989650eba)) (q (w 0x2d4429885430a8a 0x258242ac74911f2 0xc6c103886d8e76 0xdf41f24887861a) (w 0x814208831f12c2 0x24043df888710aa 0x14c42a185b30a8a 0xf963a488f916a2)))))) (q (q (q (q (q (w 0x2db4231c20508c5 0xf9603a83e490ab 0xf243c082b31d15 0x804475830b1046) (w 0x119454f83fd0b3e 0xa5c3aa8db90872 0x24043df881d0f16 0x151425b890d1606)) (q (w 0x1ebc47c8b510a86 0x1eb440787b711c2 0x23dc5868551008a 0xace66d85310e92) (w 0x48a232c341148d 0x154402281f30566 0x14c43a488f7161a 0xd04521412399b6))) (q (q (w 0x81c443c73b0567 0x1efc091830d0636 0x1d24232875d1202 0x48c20888868247) (w 0x23e45a885310a8a 0xfa423141238e92 0x14c4091830916da 0x24043df88f703e6)) (q (w 0x80458c41238e92 0x48c1f244638612 0x48e1c987c900ea 0x293a1c9c20708c5) (w 0x118e4b683e58682 0x2152232c7d50f06 0x11943a489010f7e 0x7cc091821117e2)))) (q (q (q (w 0x31a091c78d00ea 0x14542968521002a 0x84612e8627039e 0x209443484350829) (w 0x12dc2e488ab115a 0x14a42c6862a88cb 0x24fc550896915a2 0xb8c16d88228f93)) (q (w 0x170c2db8884904b 0xb86170882090ab 0x208656485e11311 0x1b02434c86b14b5) (w 0x2d8413946c18706 0x254c5328a5514be 0x123c416486b94b6 0x143e439850e905b))) (q (q (w 0x150c2a284b70ea9 0x221e1d383f290e7 0x2582456c20516d9 0x3952159ca5d0566) (w 0x178469d48e78b1a 0x26b60208d6c933b 0x1554021803d04a5 0x1cec54c49ad935a)) (q (w 0x292639d8ac8945b 0x29a2159c73b0565 0xace159846388c6 0xc3414b87af11bd) (w 0x151418d8d870822 0x81c4d682070a86 0x7cc298878f0566 0x24043df881d00ea))))) (q (q (q (q (w 0x2c3447c8b0316a2 0xa82159c74911ee 0x2f8432c40338066 0x8041c5831e8543) (w 0xace3c582b29583 0x22ac2aa811b18ad 0x119625b85c908ca 0x6441c9811b01c9)) (q (w 0x22b442688ff0702 0xc646fe88f707d2 0x2d4429885430612 0x24043df8b6d11f2) (w 0x17bc23240e58e92 0x150c2a2859d01ca 0x22b458688f916a2 0x23dc1f489010f7e))) (q (q (w 0x14c43a483091bfa 0x1d40f982b30246 0x6461038b6c81cb 0x24043df82b301ca) (w 0x239c52a40e58e92 0x392159c95314b6 0x89432e40e58f06 0x2b5439f8a2488cb)) (q (w 0x22b62f781229157 0x28ac567c73f15e9 0x1cfc39d8a2695ef 0x28cc3a18ae0977f) (w 0x1f6e08d87da979f 0x2ee2144c25d0511 0x97459a4bb984ba 0x2fc612e8c1c966b)))) (q (q (q (w 0xe525f7c25d17dd 0x9741cb439584ba 0x303612e8c0c872f 0x3a60ec25d1a35) (w 0x97469a400f84ba 0x5612e801499f3 0x362200cc25d0031 0x9746ed4cfb84ba)) (q (w 0x114612e84509a37 0x2f9a176c25d05d9 0x9747624be784ba 0x68612e81a09a6b) (w 0x2efa12ec25d1851 0xc8a5dfc24301ca 0x90c4564323861e 0x3943c18bce915b))) (q (q (w 0x23c25dfcbbf0486 0x17dc78c48f1801e 0xace1598a64979f 0x3940b884a90c5d) (w 0x12a63c182430006 0x155411284dd179d 0x14c4002811b1c72 0xf1475e400583e6)) (q (w 0xc3c19682030c5f 0x4846fe8223135a 0x17dc2fd88850f5e 0x1504208840f000a) (w 0x20745a88b0d182a 0x240447c88f7109a 0x48c29884a91766 0x2efc121800303e6))))))) (q (q (q (q (q (q (w 0x90c0018656800b 0x163459044a98e7e 0x12a4512894f0c4a 0x18c42f4800301ca) (w 0x23e45a880050b66 0x48c4568bbf1766 0x90c07281710486 0x6447240038f06)) (q (w 0x1e3c0014005801e 0x48e00c88bc8007 0x146c2888be7001e 0x6400a88e882e3) (w 0x2bdc00144a9801e 0xe12180e50f06 0x1d600180751299 0x37f2072cb9f0e91))) (q (q (w 0x1adc44046578612 0x5447848ad810e 0x222a57bc01911e3 0x1902590c00f0032) (w 0x1042aa4b9f8c5a 0xcf419d8074977f 0x3c00a8122867b 0x27462c689d08247)) (q (w 0x271e2c68087138d 0x15525e7c6dd0c99 0x16344564be78876 0x30a63168642915b) (w 0x222a5f3c12117cd 0x191a6b6c015001e 0x45471d46478da2 0x43c6e642cd859a)))) (q (q (q (w 0x43c0e88e5e9b0f 0x2b6e2c68ada9b13 0x36e61ec83d70511 0xcf619e834b1469) (w 0xcf450b833f1431 0x10445ef8a5e867b 0x295429886b10d4e 0x376e08a8cda8d63)) (q (w 0x3c00c80150035 0x149c35b87209bfb 0x3a2e01388729cfb 0x12590c0151641) (w 0xf341444ea5802a 0x3b462088ede9d8b 0x27da78fc2b5045d 0xb32362c0030d8a))) (q (q (w 0x21343f38b51161a 0x240447c88f711fe 0x1852790c0030e92 0x3c844a746158696) (w 0xcf4190812b0c2a 0x3b1219ec6c50f06 0x1e34512461587a2 0xc1a8833c8d8b)) (q (w 0xd4615c822e867b 0x3bd2762c40b0a89 0x102471d4ef58816 0x2d447624f218a8a) (w 0xff46b14ec591f2 0x2d44316847a9ac7 0x1e3c19e447b9606 0x3c965a8892c867b))))) (q (q (q (q (w 0x2d4a794c5310a8a 0x14543134b538f1e 0x2d4e5a980749e67 0x3cde6dc8c210511) (w 0x8c0138f0b02a9 0xc0388e3b18fe 0x12dc24b85ef067a 0x1f9c1fb85fb0bee)) (q (w 0x23e45a889010f7e 0x2d543a488f7161a 0xc25b86cd0f1e 0xfdc2fd85f70bde) (w 0x14c407287831e52 0x3cee3c68a4080e3 0x215e3c788570fa9 0x2fbc4b882c51db9))) (q (q (w 0x18244378d4f1e7b 0x1adc4cd8ca50c06 0x29944bd8a55021e 0x153453489c512a6) (w 0x5540f0892a90df 0x1ac42ca805d010a 0x14f44a98a6514aa 0xfdc20187470a9a)) (q (w 0xcfc29885510866 0x1ac62988551008a 0x118419f8f2510ad 0x2c3435848578a62) (w 0x16e448088f70fce 0x1d1c29e886f0e92 0xcfc25b85b30006 0x1e3c3c5885719b6)))) (q (q (q (w 0x3ca43c18071068a 0x215e3c6895e8d63 0x1e3c3c6833f14b5 0x1cec61346b18d62) (w 0x1ac45278f2908c2 0x22b467f486f8f06 0x21bc51d8f290806 0x21be3588f3b0d62)) (q (w 0x180c30480790009 0x1adc65289710b2a 0x28d45258c270606 0x14f43c7878b0e76) (w 0x100c2d987470a9a 0x26643c18a4f1e52 0x15442198cdb021e 0x25443a488f7161a))) (q (q (w 0x1c429886b110de 0x1c22002c6b11e76 0x1407240718a26 0xa4c10740058a62) (w 0xc0028b5281cb 0x3bd43db8d62800b 0x125a358c40b0812 0x3b1423687b70962)) (q (w 0x12c647f8c131dea 0x12dc01386390ea9 0x281a437c5450636 0x2d4e5008a111a76) (w 0x4ac32b84b110dd 0x17dc5a887bf0642 0x14c43bb884f0bf6 0xca42a787db11f2)))))) (q (q (q (q (q (w 0x240442683090efe 0x150c19e80050e92 0x1d2447c8b510a62 0x2fb41a887808963) (w 0x358e1e0882286a3 0x1512762cd1b07e5 0xc2477684390d62 0xc8409585310cae)) (q (w 0x2c3460388f916a2 0x336c08d874911ee 0x1ac6002833d0962 0x1adc13683571239) (w 0x3446b387c90606 0x86c4358193032a 0xaec70485c900e6 0x22c43e38bed0452))) (q (q (w 0x1d5c3bc882310ea 0xc8c3db87af18ae 0x9c1be8293109e 0x21bc20184b703fe) (w 0x14c42a2831b0632 0x2d44190812b0612 0x1d2039c5b30866 0x16cc358807316a6)) (q (w 0x23e429886570006 0x21344ab87d10f7e 0x1e2c3c1878f1202 0x2c346038ddb0f1a) (w 0x336c08d874911ee 0x150c002833d0962 0x14c43a488f916a2 0x28ac3c18ace800b)))) (q (q (q (w 0xfa447b4073800a 0x242203ac3090e92 0x65664985c7071e 0x1d4523833f1275) (w 0xc0028a0d00e6 0x4cc54640038a62 0x3ad433540058272 0x1e2457e40738d4a)) (q (w 0x146c20e848480eb 0x12c625b86cc867b 0x1714207809716b9 0x195e37f86668b93) (w 0x1454358c5cf121d 0x1de631486251cda 0x1f1e28b8523121d 0x14c42a28c551635))) (q (q (w 0x1f4618089408f93 0x18aa435cb4b1cb1 0x1824487486f8a5a 0x1b3620786cc90eb) (w 0x189a484c6091e65 0x78c615491d898a 0x38ea49dc96b131e 0x212c5a887e5114a)) (q (w 0x114c4f04957908a 0x21141944acf8d4e 0x2d4e79688a69697 0x62603cb0d1cb1) (w 0x243a66dc5cf0bbe 0x9a406d4d6782ea 0x36f40a9426b84d6 0x376e43d84749b7b))))) (q (q (q (q (w 0x32a2704c5e10c49 0x1e4c5334ca98886 0x149c5dc4eb595f2 0x1ac24e3c8ad138e) (w 0x106c32646b18bbe 0xd2c3fd4eed8dbe 0x3ca60018b330006 0x3ca23b1c7630c7d)) (q (w 0x7846154f298e72 0x2b543c28ad09e77 0xc1ac8a309e83 0x23c27a1c7891432) (w 0x28ca478c5cf19b6 0x195a7a1cf291e86 0x2bda12ec28904ba 0x3d0a7a2c5cd0bba))) (q (q (w 0xc7948a310e66 0x17ec0208f189e53 0x22840a88aff0aaa 0x5427a1c5310fbe) (w 0x11c45414f4780c2 0x2a0e2988f4315fe 0x38ea7a1c51b121d 0x20fc58687e51736)) (q (w 0x3d265858e3b906e 0x3d22039c23700e5 0x30f40a74f49822a 0x3d361dc8efa9e97) (w 0x3d3e09981391179 0x2dda7a8c84d1df5 0x15127a9c5c30b6e 0x3d565b686398c72)))) (q (q (q (w 0x243a7abc00300e9 0x68431381750a2a 0x299a7acce6d13e2 0xcda7abc0031eae) (w 0x90c5ad4f5b87b2 0x3d7e00183df1ebb 0x3d5a7b0c78715a5 0x1ac44dd4f5f9ebe)) (q (w 0x1de43018609121e 0x324c1c78e748ef3 0xc243bc898f1ceb 0x25027b1c33f149a) (w 0x14b46728f6583ae 0x17fc65185b30c56 0x14c47b189b3021e 0x153423085970006))) (q (q (w 0x3ca47b0853d0292 0x3d5456f4f638006 0x1b7c3df8b51109e 0x2bfc48788a71142) (w 0x14c42f486030c12 0x3d427aac1150612 0x150c651889d0efe 0x3d5465285b31ea3)) (q (w 0x14f419f8a4d022a 0x14c43a881490a9a 0xf1c19f8a4c9eab 0x2bfc45289150f02) (w 0x3d544d9810f0bfe 0x39f472686f10ea2 0x1c8a7aac6b70606 0x3d547b04f678a3a)))))))) (q (q (q (q (q (q (q (w 0x2bf47b18aa315fa 0x3ca47af8f570006 0x2c9a64dc0031936 0x30ac44e81b1109a) (w 0x43c29885431946 0x3d563c489528363 0x326a7abc78914a9 0x177c5eb4f5f868e)) (q (w 0x3bec3178afe9ec3 0x21345868383071a 0x300c44e88930ae6 0x4541848531194e) (w 0x3ca42308c9b0e6a 0x329e3bf8efa8c5f 0x45431785c31ea1 0x4ac2988789146a))) (q (q (w 0x326c1ae8f551e52 0x16cc651462f9ebe 0x454314862b0bd2 0x295451a858b0a4e) (w 0xd747aa862f0f12 0x3952317cf5f1936 0x7640a74e558b16 0x3d7e61e8b0a9ea3)) (q (w 0x121a7b1c5e91645 0x34ac7b4c05d0866 0x54472c852d0806 0x229431889430a8a) (w 0x255c0f48b510fca 0x3bec58b88451096 0xd1c52781150772 0x25b454786b50a62)))) (q (q (q (w 0x1ad67948c9b06ba 0x3bca44ac5b31129 0x1ad45344f6b970e 0x1e14532462f8c5e) (w 0x3db631786b58f12 0x2c341958cd71cb1 0x3dc628d8d4e9edf 0xede0ec83b7162d)) (q (w 0x29a47b9c79315f5 0x296a317c62f1eda 0x18bc7b6c7890f0e 0x3dde37087229eeb) (w 0x18bc7bcc79515a9 0xcaa317cf7514d2 0x14543844dc79b8e 0x3dee2f48afe9eeb))) (q (q (w 0x18be64d83590c5d 0x3b7a64dc7351a55 0x25b221fc443087e 0x3dac4224edf86ba) (w 0x3df601385449ed7 0x2e1c5a8831b10e6 0x3e062dc85429eff 0x3bcc2a286cd0a85)) (q (w 0x3aa366cb8716a2 0x103c76840eb93e2 0x3ac4c783870ae6 0x2ba43538acf13c2) (w 0x40c2a789d1195a 0x2fec19487db0086 0x18c4366884511a2 0xc2454585310a7a))))) (q (q (q (q (w 0x17ec56983b9010e 0x248c57f40eb8bee 0x22845df81508fb7 0x72a491c1130fbe) (w 0x1b345a54acf9ace 0x14c42fd85f70772 0x243a366ca4d0612 0x25aa5a5c5cd0bba)) (q (w 0x1b345dfc003068a 0x2a2c317875d1e52 0x13e423646cd8006 0x178470486271676) (w 0x22641c3887b131e 0x2fee56985450ae6 0x189405485cd121d 0x359e5518b3b196a))) (q (q (w 0x47c4d98bfb0812 0x153c5df8a4d0612 0x14c45698f5d0d9a 0x17a4001862f1e52) (w 0x8ac22188388d9b 0x1b362f786cc977f 0x29323ffc3090ffd 0x229c42687ff068a)) (q (w 0x25ac79486cd15fe 0x116c3364bfb8006 0x2a8c4568baa8cdb 0x32d2768c4030812) (w 0x3d765698aa31676 0xc1218bfb16b5 0x2e5c392835097f7 0x209c40786cf1bfe)))) (q (q (q (w 0x24343d687b50eea 0x8341be837f109a 0x15cc44e88930416 0xee41848545172a) (w 0x2a4301890e86a3 0x2cec7ae8e090e4b 0x17841a884091546 0x15ca1a8cad31516)) (q (w 0xd444c783871da2 0x47c090811b1366 0x14c41a28a4d0612 0x25ac3178f290486) (w 0x2fec0018ad30d9a 0xd46001824316b6 0x2d6a366c79115f1 0xd4400182430f2a))) (q (q (w 0xd46001862f1a3a 0x1c925cacd6715a5 0x2a8c59d8b951eba 0x3a5c779472595a6) (w 0x2e562d985e1131e 0x1adc4878f3d0bc9 0x1de465285970c06 0x2e5e2f089f11212)) (q (w 0x18bc2a6853d1756 0xc56983510292 0x359e2ff8ef097f7 0x17e62fc85fd0961) (w 0x2fec2fecd671365 0xfaa5fdc00306a2 0x3b0c1d9882905ba 0x1f945c388610136)))))) (q (q (q (q (q (w 0x26e0f183870fbe 0x53c0aa806318fd 0x172424b882f0136 0x17ec0f183870a62) (w 0x39240e440638bee 0x40c44e80bd0ff2 0x177449d8543121e 0x250477c85b30b9a)) (q (w 0x153429e85e900c6 0xe1c0a48a8b0a62 0xcda031c98f03c6 0x2ef43848db9046e) (w 0x165c14086b71dba 0x1484371862b0eea 0x32944848603121e 0x2ef46dc409b93e2))) (q (q (w 0x165c0b086b70396 0x14543fc86290332 0x150c487889d0c12 0x26c2d985cd0bba) (w 0x27c4298854d0a7a 0x40c57c809b931e 0xc540318ce50f26 0x2b4c1ef81490c5e)) (q (w 0x263c0f18f29070e 0x17f41a8800317f6 0xcda16ec3510006 0x1e5416e43b39b72) (w 0xc7a16ec003149a 0x2e1c5a88d331d16 0xb7468e862e8b93 0x137425842dd8006)))) (q (q (q (w 0x1f243dd8c2b0b36 0x146c28881e9121e 0x3be431385971282 0x153429e85e91c12) (w 0x524545875d0a62 0x17f6569818d022a 0xf8445387bf1615 0xc247698aff0fb6)) (q (w 0x30f458d4861822a 0x24ee18481e31de6 0x14c45698b950bf9 0x24ec4c788610612) (w 0x20a41c28b0a8bfb 0x16d41d883b5170e 0x17b458b8c2b0fbe 0x21842fe81ed1ce2))) (q (q (w 0x18bc29882dd022a 0x3ca41a880031516 0xb7419f8a6685bb 0xe2c58543b18006) (w 0x13745c38b65076b 0x2c5c61587df096e 0x78458d87c90f76 0x243c2cd8c37131e)) (q (w 0x165c4a0851b0a22 0x14f43128ef90c4e 0x52454585310a9a 0x16d656985e9022a) (w 0xc042f6c3af1809 0x1efc4a08efb1616 0x263c44e81e1109a 0x16cc2f08c2b0a86))))) (q (q (q (q (w 0x45456985310b6a 0x3be47b287c88b6b 0x153429e818d0bf2 0x17a456981491516) (w 0xed441345f98b66 0x28741df83c3170e 0x37342e28b170fbe 0x6c42fc898f03a2)) (q (w 0x2a2c3ae85b51366 0xa4c42941b1822a 0xad40c98369076b 0x1efc1958b0b16da) (w 0x328c3ed88a7109a 0x4540d88ed315fe 0x1d741d88a4d0612 0x299c79483510c5e))) (q (q (w 0x30aa1d8c00305ba 0xfca1dfc5bf03ca 0x1f6c0f583af0fa2 0x263c1d385ef1da6) (w 0x29341848115077e 0xb7453383b1067e 0x3ca4001853106a2 0x5b40dd43518c5e)) (q (w 0xd44399862e82db 0xec62c786288377 0x2b721fec7b707f9 0x43c7a845b58e6a) (w 0x17e64688b368b8b 0x20dc2088ba30a75 0x18b4798831b188a 0xe4a317c309040e)))) (q (q (q (w 0x30442a94393840a 0x1f460908bbe8f93 0x218610384091725 0x2e6c2a98d190a85) (w 0x14c441b883f161a 0x21341918392943b 0x150a191c89d1126 0xff41914bbf9722)) (q (w 0x1efc18c831b040a 0x20e2191c309113a 0x20e21fec2230876 0x199c332821b0866) (w 0x3046453855097f7 0x37a25c8cb9117f9 0x76c6724d199d66 0x2c0c14b4dff821e))) (q (q (w 0x7ac7474e09970e 0x21843968b989ce3 0x255c5c381909d17 0x45477d8e97908a) (w 0x3b465a98afe9d67 0x2a7c12b88111049 0x81c2048e8a9da7 0xc6c18588249d17)) (q (w 0x209640e87bf04ae 0x3b4276ec37d063d 0x3bd2778c10f0bfe 0x7446724ef587ee) (w 0x1f6a794c10f0bfe 0x23d279ec5ff078e 0x227444c87bf1192 0x17c62f88dfe9ea3))))))) (q (q (q (q (q (q (w 0x1efc6ffcac1120d 0x285a7aec113113a 0xcaa7b2c34f0686 0x3a5e08a83091d2e) (w 0x1efc58186cf11e9 0x16cc45388a10eea 0x3e0e2988ca30aa6 0x3b4471d805f1e29)) (q (w 0x229c3df831e9e2b 0x81c7c18aff06fa 0x33f41858be09f0b 0x3d445d188eb0daa) (w 0xdb236ac62d1126 0x23ac67e87810616 0xdb63168ba3121a 0x3e1e18f83e711e9))) (q (q (w 0x16cc1b688371186 0x2e6420886d50a86 0xdb637982070c5a 0x1d5c18d8c6117bd) (w 0x2164207836d0e52 0x18b45cc84110f6a 0x19a21b6c531040e 0x337414446d58dfa)) (q (w 0x3e2631d854490b3 0x22843df8b5116da 0x14c408a8aff114e 0x29042c58a3a9f17) (w 0x3e3e61e81509f1b 0x3a5c71d824716d9 0x194472c4e97822a 0x3adc42288a10656)))) (q (q (q (w 0x3e4608a85310612 0x3b527c9c6fd0e41 0x17543ed8ea7075e 0x2fec37e890f0bde) (w 0x2fee1f183a70a62 0x374476ac6fd0e31 0x1db62ea876d121e 0x33761f98cdd1a35)) (q (w 0x3a9c3728f95966a 0x2fec08f89b30eda 0x2e444c783a707c6 0x28c418489f10a62) (w 0x1db61a08a4d069a 0x239c48784eb1bd1 0x34ec2ee85cd00ee 0x1db61a0876d15a6))) (q (q (w 0x1db45c8ce8b1545 0xd3451882070a62 0xc1a88a1312d6 0x2fec34f8b9097f7) (w 0x28c41a88a130a62 0x1ccc001896b069a 0x2fee00186cc9723 0x26cc08f8a1d0635)) (q (w 0x29341848b3b0e4a 0xd3451882070682 0x2fec56983511426 0x14c4745800312d6) (w 0xd3451883511426 0x2ba45c8800312d6 0xc68e87330006 0x47c79e4a1d8e66))))) (q (q (q (q (w 0x1db25fdc3091723 0x2ba439d8adf040e 0x1ccc4b583571546 0x287433786cd16b6) (w 0x2fec526476d8e66 0x1cec6a14f3d8682 0x1c9479e89b29f2f 0x1db6399896b0eda)) (q (w 0x2d6c79ec68d1a39 0x1a1468e4f998e66 0x3e643b64f9b95f2 0x15c335476d943a) (w 0x1db63b68b789f33 0x3e764a6868b10d9 0x2cd47cfcc1d07e5 0x149c73e8bbd0dfe))) (q (q (w 0x2fec4a3878d12be 0xc0c121894b16aa 0x25647ce866f19c2 0x338650e876d12c6) (w 0x1a2c4ba85e1140d 0x1b9472648219042 0x26a45648f9d966a 0x2d9c7ce8a069f43)) (q (w 0x19bc1f98fa10d16 0x17740548d749f3b 0x2b240c0858d1a76 0x2a46b64fa39352) (w 0x6042c68d3b0bba 0x1a2c5b38a0702fa 0xfbc68d837b1f46 0x2d9e39d8bfb1f3a)))) (q (q (q (w 0x17742e680a90955 0x276c4c9858d1a76 0x3b525b3cbfb16ce 0x17345218ea50dba) (w 0x1a2c69d85270bba 0x19bc5b38b551482 0x1cec4814b558682 0x1e345aa4b679402)) (q (w 0x28743b68b6719c2 0x281c3458ac896ab 0x1c6c29386dd1adb 0x393276ac66f0e42) (w 0x30744ed8d3b0ee6 0xfc43c68ed50dfe 0x2d9c670866f16aa 0x277a3b9ca1d0eda))) (q (q (w 0x3e763458b558e76 0x1e3476a4fa39372 0x38ba7d2cd1b0dfe 0x1dcc39d81d383a6) (w 0x26a23b9ca1d0eda 0x1cec5384e2f8e76 0x33841ab87729f4f 0x3ea639d89e48ee7)) (q (w 0x1dcc1ab8fab9416 0x1dce670876d143a 0x3386513868b13ed 0x1db450e873b0e7e) (w 0xd5c4a74fad8ee6 0x1dce7d687730e7e 0x28227d6c3571295 0xd5c4b04faf8e76)))))) (q (q (q (q (q (w 0x1a247d8cfaf0e76 0x1db450e87730d2a 0x1a2c39d8ad88edb 0x1dcc1ab8a0c8ee7) (w 0x1ccc578800312ca 0x18bc526476d8eda 0x25ac1a683411462 0x2b7c57883511426)) (q (w 0x277429d49658e76 0x21245818c6511a6 0xc24103862d108a 0x3ece33b8d1c943b) (w 0x1ccc3b6896516b6 0x38f671e861492cb 0x3ec27dac73b15b9 0x2594001867f0ce6))) (q (q (w 0x3b94503476d8eda 0x263a4b2ca011412 0x206c0b987e51d3e 0x1a477882571366) (w 0x346c183894106f6 0x206e4f882d507de 0x26cc72685f115a5 0x27c430a83d30dca)) (q (w 0x81c40d85f187e6 0x2ba434f873b15be 0x524121831506c6 0x3042772c7330eda) (w 0x1a441688251d46 0x31fc69e87af1162 0x3e0c0b981130212 0x69431385e90c22)))) (q (q (q (w 0x1274268851b0822 0x1bb42a185450932 0x3c7436782a71ea2 0x6343c88ad30bc2) (w 0x2bc43ae85310a9a 0x18c457c8aa31516 0x7846d04825840e 0x351447a482d80d2)) (q (w 0x2e1c5a88b030a86 0x150c3698f509163 0x17ec2fb85b31e32 0x7047c185550c4e) (w 0x2fdc10d83370206 0x250469e852906f6 0x26cc3c88ad3105a 0xfbc412898f1e52))) (q (q (w 0x2a8c5458af105aa 0x81c57c824306c6 0x22c449188a1102e 0x1b4e2988149062a) (w 0x209608785ff1f05 0x20944d983d307e5 0x90c18a83630da6 0x2a8c772876d0292)) (q (w 0x1b4e3998d1d0e66 0x86c31381c10765 0x2ff412785b315a6 0x1f8c5a88c650a86) (w 0x37440f081550fbe 0x26cc0b98181131e 0x25041bd80691de2 0xfbc17e8d1b060e))))) (q (q (q (q (w 0xc541b1853105aa 0x2b7c10381490486 0xd8c2f889f10e76 0x7060a48243062a) (w 0x19bc0e08f9715f1 0x1ccc3b68aa30da6 0x2bc42f781b08383 0x6c47c58d1c8363)) (q (w 0x2bc41a8833f149a 0x284c2f8c76d0e66 0x70639981c10da7 0x20962f485b31949) (w 0x17342ee8df901b5 0x1a44a08ef90a52 0x2de2416c14900ba 0x17a441641c18382))) (q (q (w 0xefc2a9815115a6 0x20fc0818b0d0fca 0x81c18f8337106e 0xd8c11d873b15be) (w 0x14c42a6853d07e2 0x30741be8ae91546 0x26cc59a82431462 0xe841d3898f1e52)) (q (w 0x7044f883a50292 0x3d2247ac76d0e66 0xcfc52681b11f16 0x6c657883511516) (w 0xe8451888f51426 0x1ccc3b681c106fa 0xcdc11d88588383 0x1cec1038ade86a3)))) (q (q (q (w 0x347240dca311036 0x347247aca311f06 0xfcc40d8af906da 0x42408789b307a6) (w 0x2a2c57888f50226 0x90c51883630642 0xdb6399876d0292 0x1a421986cb1281)) (q (w 0x100c0a8855500ba 0x22c45cc87df1142 0x1aec56f862d040e 0x28c4121864f0a62) (w 0x17e235dcfb30e76 0x1aec2a78d1d1162 0xfcc40d8af90de6 0x17fc56989b307a6))) (q (q (w 0x14c41b1836d0bde 0x28c40a48fb30486 0xdb639f876d0e66 0xdb450985f116f1) (w 0x7043998aa30e66 0xefc7ae8bfc86db 0x3e1478a43bf8a62 0x2e6c7c08bde8be3)) (q (w 0x103c41b883f161a 0x81c5cc831f0822 0x20aa2fcc5310c5a 0x17e468e46bb8a4e) (w 0x307415685f10226 0x2a2c1be8a3113e2 0xe841d3898f15e2 0x2b7c68d86ba8be3))))))))) (q (q (q (q (q (q (q (q (w 0x27c433d867715f2 0x14f43b88ca48bf3 0x1d6475746cb8a9a 0x23245418d6b061a) (w 0x20dc41e8b87161a 0x2e6418f8411081e 0x1d66298862d040e 0x38ec6ff82271951)) (q (w 0x1d6637985310eb2 0x20b44a087e51d3d 0x37fc1f880bb107e 0x1d640818113039e) (w 0x17ec2fb86cb15f2 0x26cc59a85f10bd2 0xe942a6853d1e52 0x5241df8ad30bf2))) (q (q (w 0x28c44f88c1d055a 0xdf41d083a7131e 0xe643b68af11516 0x1ccc55181c106da) (w 0x1db41be81b08383 0x284c39983a11462 0x6c6399836d0382 0xc6c75f830d10e5)) (q (w 0x17c12587bf16a2 0x3b4445388a100ca 0xc345853115fe 0xdb639d8a428383) (w 0x740aa8c5510e5 0x8f44c4889103c2 0xdec0be83b306a2 0x24e468d82fd00d2)))) (q (q (q (w 0x38bc1e98cfb07e6 0x19bc7d48fb50e76 0x2d9a1a8c6910d16 0xfdc5a343bf8486) (w 0xefc1a885f187f2 0x44c084810f06da 0x14c40e08103022a 0x7060018f9d0d16)) (q (w 0x1cfc121873b19c1 0x70600181c10bf3 0x1b2e0958e9706d9 0x24e42d98f3b1041) (w 0x1cec7178cfb194a 0x19bc0a485310a9a 0x17bc52485ff0bd2 0x704121853d077e))) (q (q (w 0x1d66001868b1f3a 0x40c089810906a1 0x3ed439d875914f6 0xefc3b985ff0d96) (w 0x3e74348868b0a62 0xc2fc81c10006 0x346c37f8ed48383 0x1a2c1218fab1f6a)) (q (w 0x1e341df8f9d0d22 0xe6460e80030cfe 0x7060018f9d0382 0x346c59085af06f5) (w 0x185424383f3089a 0x151437286e30806 0x1745a88775194a 0x328c76888a10b66))))) (q (q (q (q (w 0x14c42a6853d15fe 0x282c293866f0292 0xc7c589f90ce6 0x2c34751855086a3) (w 0x150c590889309aa 0xefe29885b30bba 0x1dd448486e31641 0x8f4445801d077e)) (q (w 0xdec0be81810766 0xf4c1f98d1b05fa 0x44c084810f132a 0x282c4fc83510206) (w 0x3ebc50386731f16 0x17c40e080031402 0xc6c6e78e7c803b 0xcfc1d7863b1482))) (q (q (w 0x2d4448a83f30a8a 0x229c45088a50f7e 0x3e2c181853115fe 0x2ef459a43518006) (w 0x29044cc83f30a4e 0x43c19f83bf8606 0xc7c5866f06a2 0xd4419f8a7486a3)) (q (w 0xd4600186311f16 0xdb45fd8fa107e5 0xc337873b067e 0xd461a88a2d0606) (w 0x640078015115d 0x761a8801c8be3 0xcfc5258f8b1f69 0x704001801d1422)))) (q (q (q (w 0xebc5fc87da803b 0x2bfc452891507e6 0xcfc3788a17022a 0x28bc51283031cfa) (w 0x1e3400e89f7143e 0x3b4200ec73f0382 0xcfc02e89c1022a 0x26e44f6830304da)) (q (w 0x19bc00e81fb03fa 0x763c581c10006 0x3965b680e51615 0x2f044228635109d) (w 0x4543bf87771df6 0x7ee00185310612 0x39f465286fd1e89 0x7ec50f8a29144a))) (q (q (w 0x14f419083630606 0x742f485ef0292 0xd4600186730a9a 0x1dfc3bd87d71d79) (w 0x2ac0cc8295012e 0x13dc0b081970436 0x1bf41bd87f90cd2 0xd9c44e8899089a)) (q (w 0x346c2a181e11642 0x177441085cd05aa 0x189c49283f30b66 0x26542938cfb07a6) (w 0x27f45058a0713f2 0x19bc2988a0d1402 0x17bc2ff85e90006 0xcfc1df8a3a812f)))))) (q (q (q (q (q (w 0x18c43398351012e 0x17fc0e080030cde 0x35d204bc01d0bde 0x2cd45de85150e76) (w 0x25c465283f30b9a 0x3ebc5248e2f0606 0x2ac39f80968157 0x19bc0a4854d0a7a)) (q (w 0x17fc2f481c10006 0x39204bc01d0bde 0x255c65340ab900a 0xd2c08a8a2f03f6) (w 0x2844543833f1496 0x740e0809715da 0xa5675b8a2a812f 0x270204bc78b012d))) (q (q (w 0x2d540fd8351867e 0x26e439f83bf937a 0x6c400e81c1012e 0x282a00ec7330eda) (w 0x18c450081d31f4a 0x1bfc73e40978ce6 0x287c5148a2503a7 0x19cc7c5878d0bf3)) (q (w 0x74c52246cb8006 0x1e343acca751482 0x18c419f86730d96 0x3e2c52946cb8006) (w 0xcfc34186cb145e 0x17e2365c0030c62 0x19cc318875903f6 0x294a2fcc5ef0006)))) (q (q (q (w 0x1b2c2fc8a2f03f6 0x1a0c04b82ed067e 0x259204bc0030c62 0x19bc3c68e1b1a36) (w 0x1aec51245f98006 0x2c2c50f8a270d97 0x2bfc3c688a70f7e 0xcfc5214759822a)) (q (w 0x28ec35d8a408ee3 0x1dc43c68773867e 0x3d2451347598eb2 0x1dee190812b15b2) (w 0x206e56586bb1535 0xc7a486c71f21 0x287a410c3210256 0x1bfc40d88210d96))) (q (q (w 0x1ddc3bd86dd0e36 0x1b2e2f780030cde 0x17bc36587730ee1 0x2bb47a446cb8eb2) (w 0x33fa3acc78b145e 0x4ac3ac4771867e 0x30f418f47598642 0x1b2c3ac87708ee7)) (q (w 0x307404b85f905da 0x25e1d0839906fa 0x2d540018f8b06a1 0x25c4dc89bd077e) (w 0xb3204bc3a10382 0x2c341f487e51736 0x2c2c41b883f1622 0x720e0c5310612))))) (q (q (q (q (w 0x6c43b68733012e 0x34743468e8a803b 0x7451880978a62 0x182427441b18e66) (w 0x28c40d886d2859b 0x119c5a341b18e66 0x4540018ed108d6 0x255c363884e86a3)) (q (w 0x1dfc3bb8efb108a 0x1a24298830906a2 0xc8409581150006 0xefe39d8a8086a3) (w 0x1a547d7833f06d9 0xefc1a880030d12 0x11843b681b10006 0x70200ec73f003a))) (q (q (w 0x29720d8c3210256 0xd4634581c18e76 0x295452d8b61138d 0xdb61a889fb0f1a) (w 0x1ccc53389530006 0x1ccc5338ba7003a 0x7ec7c543e9803a 0x6040a141fb8006)) (q (w 0xcdc1bd8d4f0306 0x1e043ba83af0dc6 0xc6c2a187290b66 0x22943df8b51122a) (w 0x154431d88a71142 0x10cc2298289168e 0x19ac32b86f10dfa 0x2714298854d0cce)))) (q (q (q (w 0x19cc52f81490cde 0x299c0fd8a350006 0x1b52233c733003a 0x17746a744e9889a) (w 0x13a465285f98b9a 0x149c5de84670bd2 0x7ec63e878d14b6 0x153429e867314be)) (q (w 0xd444fd8a190cde 0x29543998a670006 0x7041f48149003a 0x1ccc5338ba7003a) (w 0x1a240e041fb803a 0x299c00181fb07d3 0x29920fdc01d0e66 0x299c001868306da))) (q (q (w 0xdb600e89530e66 0x1efc699863b063d 0x266a233c8a71142 0x2714081810f0766) (w 0x15542198b588d97 0x149c5de84670d96 0x28d463e878d14b6 0x299452f836d0362)) (q (w 0x19bc29886830ce6 0xc1a889fb1432 0x7ec1be873314ce 0x740e0801d14aa) (w 0x74533800307d2 0x144c7c9401d8e66 0x7639f801c8383 0x1a7c55141fb8f2a))))))) (q (q (q (q (q (q (w 0x17a465243518d3a 0x1e545698a0f0aa2 0x100c208840f0b66 0x1f945cd85450a86) (w 0xc7c41b883f161a 0x14c42a6853d0292 0x2a2c1a8864f0eba 0x3a321b6c207003a)) (q (w 0x7044a080c90106 0x7543ec82d505ca 0x26cc4c78281077a 0x2b4c392899d00ee) (w 0x28c41be835107be 0xbd4648428192d6 0xdb43ca828085eb 0xfa60bd85b08503))) (q (q (w 0xfa2233c6fd1cf1 0x359c14489b30c06 0x25ac3ba890f0dca 0x744ce85e10bca) (w 0x9ca365c73313e2 0x17fc20185510866 0x2c345cd89b30a8a 0x20dc41f8b3b0e4a)) (q (w 0x263c1c3831f06da 0xb7c0fd8ad30d96 0x2de4103801d0a62 0xd443998aa308ce) (w 0x26cc3ca872486db 0x29341dc8bfb1d66 0x745458af106da 0xa021b6c73316f2)))) (q (q (q (w 0x2a8c00e836d06fa 0x2b7c3998b79040e 0x238414b42818e66 0xc343df88c908e2) (w 0x150c5df889d1132 0x18b45cc840f0822 0xa5e33b8531040e 0x2e7a1b6ca1d1e45)) (q (w 0xb5c5ea46cb8cee 0xdfc18687b517c2 0x1efc18f88350636 0x1dd436786cb119a) (w 0x10443ae82970b66 0x22844d6862d1732 0x744588817040e 0x16a214bc6770a62))) (q (q (w 0x46421f85b90eae 0xe1c0ea8f850aa2 0x26744d9898f0bfe 0x103c14b896b0e4a) (w 0x22c45cc88a10822 0x2a2c578870b0a62 0x19dc103801d1546 0xa5e0fd8ad30c5a)) (q (w 0x741ef814906c9 0xb5c69d896a85af 0x20fc5cd85430b66 0x81c5518531063e) (w 0xa5c0fd8ad306fa 0x28c456f828115d2 0xa06710873b0e66 0xa5e186830b135d))))) (q (q (q (q (w 0x2b4a16bc2071135 0x284a0fdc73303f6 0xa043998a31012e 0xa0633b862e812f) (w 0xdfe03481e91b41 0x18aa2d4cbf50aa5 0xdd41d545b98b1e 0xeae11d8f5a86eb)) (q (w 0x5aa317c3091de5 0x80418b46d38b4a 0x1c960788c4c8dab 0x1ccc00e80971755) (w 0xff609083fc812f 0x30c05f82d10cd9 0x19b60798bd0817f 0x3bb23abc5751cfd))) (q (q (w 0x1a7c27447598d56 0x16ee33b85ba89d3 0x119a203c685080d 0xfec68544678d3e) (w 0x1dc61488d8a8edb 0x1d523bdc5371d41 0x19fc797475587ee 0x20863468f029037)) (q (w 0x271a416c3f91d45 0xfdc5f248358b1a 0x226e1fc8f1890e7 0x10fa258c3f70961) (w 0x4341db443f87f2 0x2fe16480be876f 0x34e2164c6bb1cf5 0x19dc46746bb8452)))) (q (q (q (w 0x14ee103853a9163 0x3592467c6771439 0x10242a248f580de 0x259621984829247) (w 0x26b6349868115cd 0x26be28987010e41 0x2d447bf8f890635 0x271e45388a10f7e)) (q (w 0x283e0f4806b02a9 0x28765d18c650a75 0x28b602e84031101 0x26a529c43f0cb5) (w 0xf7c0318ce50206 0x184c57885fd149a 0x2e5c4c7838703c6 0x153404b8d671366))) (q (q (w 0x28c44b5801d0a7a 0x1ccc0fd8d1d0e66 0x18e399801d1756 0x2b4a04dc60310e9) (w 0xd1403145fd8f2a 0x2e0c4f04345812e 0x48408d89d1138e 0x2be407587db0206)) (q (w 0x1184043858d1a76 0x19bc545853d0eba 0x184c578809705ba 0xc240fd8b9500c6) (w 0xee431885311462 0x1ccc1a28a4d003a 0x3c405281a481d7 0x1b947ac8e9102ea)))))) (q (q (q (q (q (w 0x1dd4081809b121e 0x24244c787ff0bca 0x2be41be8387109a 0x248c3428573113a) (w 0xb740758aa30812 0x2e540318af1012e 0x2934184801d03f6 0x14c43998a31068a)) (q (w 0x18a075c7331a3a 0x26cc5fd80971712 0x18e3998a3101d6 0x18a04bc05d1be9) (w 0x144400740638e7e 0x3c1444940eb8a36 0x375432d40f1913a 0xb760f1814e83f7))) (q (q (w 0xc6a1a2c7c30fb9 0xd045334573840a 0x21ac39688388f87 0x16a474e47db822a) (w 0x189a2d4c5ff023e 0x148404d486b8a2e 0x242604d862690eb 0x228c42688d31add)) (q (w 0x240c50049c7914e 0x28243398a0a93a3 0x1e3c00e49e193ca 0x1a24504401d80c6) (w 0x2822481c90313a2 0x33ca4e8c6890d2a 0x6042d849e58a22 0x289c3398a2894f7)))) (q (q (q (w 0x2d1e5b18aca9507 0x2d564ef867313c5 0x2d8634486731535 0x2d8454c867d15ad) (w 0x2d8e00c899e96c3 0x22ca416c5fb1059 0x2c0c7c34b678e6e 0x53a5c4c207170e)) (q (w 0x3d2c18d4b1f963e 0x39da5cac30d0212 0x1ccc55a4b97970e 0x2efe39b8ab2973f) (w 0x30745e8c6ff0e41 0x221a5eaccfb060e 0x1a7c5ea4bdf860e 0x260a5eacab31266))) (q (q (w 0x2f96559893317be 0x2fd6769830b0635 0x2fd25fbc68b172d 0x35a5fac7bf103a) (w 0x35e0ba81bd1a6a 0x6f630480bd039d 0x2fe62e685dd178d 0x2f40e784e501b5)) (q (w 0x1cc02c8b5889cb 0x178c48740738d4a 0x376c3f145d18ba2 0x17642f089828bc7) (w 0x30463018ca496b3 0x27406b4c4d978e 0xe041c5882681af 0xc7c10589049923))))) (q (q (q (q (w 0x1c342068b80994f 0x8c3214b81841a 0xf1429c8ec89953 0x2c346af89cb0aa6) (w 0x339608a83210256 0x1382679c3070e41 0x8040f844e18f5a 0x11c2ab41f1840e)) (q (w 0x2c3408a89cb19ca 0x342e0f0892699cb 0x30cc55086871531 0x4ac18481f08d0f) (w 0x5e400c41f18642 0x31a608a8c689867 0x34e62fb85370aa5 0x34f63d7811d13fd))) (q (q (w 0x2fb224fc539093d 0x9526a2c3c5043a 0x32426b3c2e900da 0x139c00a4d6b8f6a) (w 0x4846aa4d6f8982 0x362e184874a9aab 0x1d4a6d0c84d1e45 0xd5450c47539746)) (q (w 0x1e343664dcf86b6 0x21145c38ee68d9b 0x3a4a6edc3091bab 0xc2433f8df5844a) (w 0x38867d689b89bf3 0xc625c6cb8d029d 0x1f745c38b0d1646 0x212a717c14f0fbe)))) (q (q (q (w 0x38ee08f8efb1e6a 0xf1c08f8c0b164d 0x71c30781ce9817 0x334a307c0bb09ca) (w 0x240447b884d161a 0x3b843a44cd38e92 0x25040358aa29cef 0x9e413e83dc9cf3)) (q (w 0x38ee1e38e3a9cf7 0x1b2a73fc7bf1dcd 0x3a2e18482071d52 0x5522f1c5e302a9) (w 0x1cac0fd47738ee6 0x1cbc0fdc8390656 0x3a6418f47db8fb6 0x17fc1e38cd29d1b))) (q (q (w 0x74458f4e93823e 0x1df477d4b1f8bfe 0x3a760f08eca9d2f 0x38ba605c5ff1815) (w 0x1cac6a94ea1821e 0x4543ed4ea39a3e 0x1f6a754c2250fb7 0x2b723edc2250872)) (q (w 0x1e3c5d34eb39712 0x3af63c589ec974f 0x3bea073c0e701f1 0x31ac47a40f9873a) (w 0x31ae384871e873b 0x26b4550867b1535 0x280433c8a0a935b 0x2dca33cc9ad1422)))))))) (q (q (q (q (q (q (w 0x1cf400e8aa90f1a 0x145430486289d97 0x1f9c08781509da3 0x256c55a87491202) (w 0xfca769c01d0e7a 0x268c1e98ed59dba 0x81c12b82d51da6 0x24043df881d1406)) (q (w 0x7439e8ab50e92 0x740c88a029da7 0x3b763a489010f7e 0xd044ad806f1da5) (w 0x1a245ba8edd147a 0x280c55a8aab1526 0x295a770c73d003a 0x2ad47708ee58f1e))) (q (q (w 0x2aca770c73d003a 0x1df46474eed8f16 0x23dc08a8439190a 0x1dfc5c08ce4990b) (w 0x21343df8b031df6 0x240447c88f7190a 0xd5c510895b0e92 0x1cf43c78a570696)) (q (w 0x32161218689003a 0x28f43c7833f14ad 0x3b8400e873d190a 0x1cf45558a93156a) (w 0x1f6a642c733003a 0x1cec64247db8d02 0x2aac3458edc990b 0x2dd439e801d1406)))) (q (q (q (w 0x3b7600e8b73003a 0xfcc23882d51b39 0x1cbc18688e106fa 0x3b9c704831f07a6) (w 0x3c744c18d891346 0x16ec4e686cf0972 0x2ad43458a6f0eba 0x81c5818ecb0e66)) (q (w 0x11c639e801d1406 0x268c30a8d8717c9 0x1a44998bd50eb6 0x11c4556869f1da6) (w 0x1f9c47c85270e16 0x2c3448087bf103a 0xd044ad874911ee 0x1ccc55a868b13a6))) (q (q (w 0x32147658edd147a 0x1cf400e8a031556 0x11c639d801d16ea 0x11c4559878b1569) (w 0x3b94399873d003a 0x745b9801d0e7a 0x1d6e1e0882688e3 0x37c77d82290f6a)) (q (w 0x20419f88b3147a 0x10cc221859500f2 0x18fc4aa8b370806 0x8344268b031746) (w 0x240447c88f70416 0x29bc2a68749139a 0x1b3c35b8747155e 0x2aac339862d12b6))))) (q (q (q (q (w 0x16541a58a208b2b 0x39f437886b71c9a 0x1e2c55988350606 0x3b2c238878f14ae) (w 0x165600e873d190a 0x69458080db1611 0x19ac0bd825f1906 0x302c71d84331306)) (q (w 0xcfc51e8c4d1346 0x2fe45e38c1d0512 0x1cfc0e086ff1442 0x20d44ad8595155a) (w 0x1adc73e8971177a 0x295c55983030a4e 0x15343a3878f0f16 0x321400e873d13a6))) (q (q (w 0x745b984711d96 0x1a7c0e044718e76 0x36415280288383 0xa9615386ec8053) (w 0xfe61fc83fb0aa1 0xfee37982251ced 0x4664ff81191a79 0x16222cac06518fd)) (q (w 0x46c1414589883e 0x10cc2a78dc68507 0x21c643888128a9f 0x23860aa820d1951) (w 0x155a4aac0c305a5 0x272e58689cb0ca2 0x28ba580c4391861 0x4e419b4b099d66)))) (q (q (q (w 0x2dd62908bd68273 0x35e25eac0671b7d 0xc9432e4be58a72 0x154a32ecba3191e) (w 0x54a416c555105a 0x2bba618c10f03a2 0xf341bd4aef85d2 0x4e611e8138989b)) (q (w 0x31fe4ef8689139d 0x2e620fac13103e9 0x1a342048c450e5e 0x644444c85840e) (w 0x158a654c015001e 0x1cf45574d3d8ada 0x1e243998af49af3 0x36a26dfc34314c2))) (q (q (w 0x2a746bc840912fa 0x35e6744874892fb 0x1cec56c868912f9 0x1804654497d953a) (w 0x15d465a8e571982 0x2bd45668aed12fa 0x2bc43c1878d0f16 0x4f40de497d9b7e)) (q (w 0x371e2048da89b7f 0x32a271dc6fd0cc9 0x2afa654c5cd0bba 0x150a4beca4712fa) (w 0x1a8c3324e7797b6 0x3ace3c38aa89d13 0xd0c52b4ecb956e 0x1474384829a9da7)))))) (q (q (q (q (q (w 0x2b9214dc2790932 0x12fc04c4ae5843a 0x13643958550897f 0x16c11f44d99c0a) (w 0x1daa76ec6670cca 0xe3c2e383191792 0x381e2ff8e069793 0x102460a868d0ec5)) (q (w 0x28c43968cab0ec7 0x18c57e8bfb1722 0x22845818b510a62 0x26cc3c48b5b1c0e) (w 0x5240318afd149a 0x2e6c4528f209957 0x2e4a703c5310fca 0x612770c2050816))) (q (q (w 0x43472f4ef1850a 0x3c163c58ac29e07 0x1bb278ac78f14b1 0x1ccc5624f198e76) (w 0x29341848e609e43 0x3cbe2388aa69cc3 0x11c452c4f358e7a 0x3d2e2e686249e93)) (q (w 0x128c29785751e5d 0x11d27accf4b093a 0x1f9c60981531bc6 0x1ac3a4890111fe) (w 0x3d642938ca51526 0x75c2e6874709f2 0x1734313895b1266 0x3b961d38ee49eb3)))) (q (q (q (w 0xac7adc0c901a9 0xa7415480fd0012 0x1cec3768b6b04f2 0x3d647488ee50eea) (w 0x5e424e84a31346 0x3cba14ec5cd0e7e 0x29e214ec29d17d6 0x2a9c2ba8a798e76)) (q (w 0x1cf47a5829d08e2 0x3b9639d8aba853b 0x3bb2784c3ab1e11 0x1ac7acc9331d22) (w 0x29e653c8a931af2 0x260c53c81e11eb1 0x3cd42ba856d12b6 0xa767a585cd053a))) (q (q (w 0xa742c285791e5d 0xd0478a429d9e96 0xa7400e8f4b0af2 0x1dd439d82a494f3) (w 0xf4c60e8ca51e2b 0x12744eb878f14b2 0x7429e87470b9a 0xa927acca79053a)) (q (w 0x3d763728ba707a6 0x2974601868917b9 0xdf41d28a551432 0x289a7aecf5d0eea) (w 0x3d72728cc251ca2 0x15d42e6849d0f1e 0xa2439d829d1e96 0x3d645ec81810e7e))))) (q (q (q (q (w 0x10241c38bdc9ebb 0x277c63f89bd138a 0xcdc39d873f07a6 0x3d740fe89cf12e6) (w 0x3d642ba8beb027a 0xcda4b9c29d1e96 0x15d409e856b1e12 0x340419b4f0987b2)) (q (w 0x1a0c72f43d987b2 0x329449a8ac303c2 0x26141ec81031df2 0x5d4784895d1576) (w 0x1734251873b0b62 0x7429e87471e96 0xf664b98a79053a 0x1726397830d0b91))) (q (q (w 0x1a0e0f481d91241 0x1a0c4cd81d71255 0x1bc19f89f68d07 0x265c4bb81d11af2) (w 0x5c7784921943e 0x129c09f8da492e7 0x1cec21482190076 0x61413e8379014e)) (q (w 0xa2210cc973093a 0x1dd21bcc6151b32 0xde453cc6e5074a 0x3a40c1856b08ba) (w 0x14bc04782190022 0x1cfc048849d0946 0x1afc333845c811f 0xfcc39d80110662)))) (w 0xe9417d8707030a 0x74c27904fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,9150409306713055330424),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,16979255381),(20,62871669742819887648219278),(23,8117540287059636330629),(24,990895282651873413),(25,98967322140813),(36,128450951049373550557331463),(39,127558852092039),(42,1035941177416278159),(49,139096274690133),(56,8892407130296810021038),(57,75264155630653003640676503),(58,138555109081153),(59,8892371098750474723463),(71,104089312732008299770203623130871333093294352229954046072548688016),(72,954862087519273109),(74,4683326650489069047411050351887272877389692945),(75,8560262142083442728969),(77,9150598493085333971064),(84,1013428677307343007),(85,117277168147358637894205444),(87,1085494519158849702),(92,7674750854955969683591),(95,8523359642336978264207),(105,125906161967156),(107,557121078272726585324201902213),(114,93098061459255695694430212),(115,6641530511650326749316),(116,189339732045044319136418877918016961759121221176483985),(117,1013429776953188485),(120,103064763508823717417771046),(124,26296424243129542303432729),(125,13208364209366676987945),(128,15385147564608570695757),(140,983027757818548728225922801668),(145,1135026966690889852),(146,212945636025492529259076435972),(147,689133764974657566),(149,1491011),(156,1040435979809448071),(163,963870386419851397),(180,10404368998033204142103),(182,389329884951174371177438964367626783047694),(184,9298172442926567202940),(188,999920078253432979),(195,70126147119328882568274118),(197,4381525419301844682499234724905092),(200,1387164214258737193),(202,37783433354946641343717405),(208,549711874340248885204465402004),(216,26297272793356932942725145),(219,232751467765222564116929134614),(220,99135754491495030840434705),(221,761166618121920597),(222,8301967182756440096913),(224,1085494517682479280),(233,72846304040963890478440617),(239,8302034753247350726857),(248,421967749017621098016838501415330152333316),(249,548888),(250,1040449724912951449),(251,1139534415280054460),(252,1085491220154351761),(253,257522661221262924919569956886),(263,10773348923201055662084),(264,4888617854601231531188527614386326),(266,8707908163811694452869),(267,810742502202318980),(278,10846928735012546469894),(279,10847144907794660253702),(280,10847144912193109417990),(284,1044962121572753543),(287,819750800968704134),(288,1035925232349929606),(302,72846340961465389056073890),(309,1049453073729200270),(313,72846304040972138493558980),(314,72543851193610551338541168),(315,1806001728584532012),(320,3800484189479467655209),(321,14647106643980540108804),(323,8892402629996791070865),(324,102266259734690),(330,126037158072189611890327607),(331,3991977687542609296293890848427492571015880708),(333,72846340956972236735357093),(334,9335065933273679994964),(336,3991983132392807325053001755931206494487461892),(338,8855504633850288939198),(339,130305081458861),(345,67102467042792163320004632),(347,869295344537821334),(349,1396146124410445839),(350,13208337187768711503919),(352,126941269622481847775969294),(355,1121523314164293729),(356,5132046386948807711423298992128176),(358,8302007724501015715990),(363,2190757759251323293913484578168873),(366,1261043631738003478),(367,1085495069048758447),(368,14610298719827592028177),(371,1080943079768596521),(373,277330607695589446404865884176),(374,869296994543542434),(378,8892267488468435869832),(393,262474118076966323544475885574),(398,128150748948012475185659933),(401,464162762820157606665100919322827068424198),(407,15975159621249294188566),(414,68010047270111171421732997),(418,1265541735216627734),(424,1085495618804056136),(425,9187518998432269648040),(438,257522661737839316826474324009),(440,1270082716897075218),(441,124826092160020613624643610),(442,7084410015749225414812),(444,69822587363727434275111062),(447,31434469602905265302347793),(456,1950114167680049193),(457,51509734935509093791522631834990166022),(458,869298644079460514),(459,869298643609600157),(462,215423631761244701193729769497),(469,1040432130981879958),(470,1135011022027219100),(472,1121520017173250201),(473,6752283041383941660822),(474,307041168638452088749129244700),(475,292764215905869849),(479,9334953320186674749492),(485,1044962120432017543),(492,76472860125377990680109177),(493,105565935476894),(497,1139543210634780829),(498,1135013219238117430),(499,139102985756733),(500,999920078253678749),(506,80273342496835),(508,188022797295683),(509,36574175475934180680212502),(510,26297162171439285639913479),(511,887298196832829572),(512,896305396087570564),(515,13134590742770001485897),(521,11953868503918762827780),(522,11953940561512800755716),(523,11953940565911115702276),(529,8892362091551219982469),(532,1026937276964864197),(533,954875284611965060),(534,1026932878649892996),(535,1026937276696404100),(536,1026937276964839556),(542,1261055727171215367),(543,262474421489161483201370275844),(546,12027664488512367419398),(547,12027736546106405347334),(548,12027736550504854511622),(552,65894390187793823386845316),(555,12138453053641413378118),(557,963883583378350214),(558,1035941177416278150),(559,1035945575865442438),(561,1134975280113696792),(562,108202919607636518030991401),(563,132506654990537),(568,2072663),(573,126034354081518715711144013),(586,8301940140817106763921),(587,15053020595190753755202),(589,923326993851793540),(591,1540282755446136851),(592,932334193106534532),(594,623989790068521253647528067228),(595,986377388634980484),(596,1035947774888738918),(597,119860593524899),(600,307041169819187842248950194204),(606,107598235323386772811522116),(607,9887945740058032709636),(620,886468435123296013549608493126),(623,13208332683068297371689),(624,402911604467305548626650698080924291088388),(626,62568921720526025079791752),(628,1085494517682479270),(642,13134550210374361653293),(644,99135754491495030840434713),(645,981897982155816976),(646,12396716470724299653136),(647,122407871739043814562168848),(655,8560262140434175893637),(669,7261835529744121302002566739337220),(679,767592950577297070781524009010),(697,1387137825644027909),(708,8449599694788474642580),(712,977365239832690760),(713,9150634525732254580777),(714,123615875086324775648419849),(718,186923352809557),(721,1040449724912705683),(723,1040450275608436886),(724,391858251249270815),(730,136905304703076),(732,1121520017039032473),(733,13134545706772720951337),(738,1261055728781877273),(740,8458012418422933938069032061526022),(744,9335169515514951745656),(753,31435023117833409923325960),(754,1139543210634739869),(757,14610298741271156064322),(758,106114683756605),(760,981897982156275784),(764,9335065932723052347456),(766,136354475212865),(775,4543789646985258791548028705710216),(778,869299743725289634),(779,8486502191785355886792),(791,1387144423049437213),(796,12544240888116390019109),(803,107599010140684363212816420),(811,1085495069048692902),(814,1022571721747150195295640870967),(815,8892393620047616409767),(822,707149264137011284),(828,1080990367829262441),(833,864777999537676313),(835,1080989268317118505),(852,999917878961758361),(856,9150598491985956544632),(858,16107700349),(861,108210298305266000844955695),(862,1261038134381191187),(864,1387177408666705956),(866,123157382897716),(869,13134568225872583925796),(870,16644964449),(873,10404391531424638009371),(874,11363464594523139973161),(877,13429788193594314162220),(886,1080994217999302828),(887,1135037413527748780),(893,13503521126143398363182),(898,131957436235950),(899,131957436039342),(900,131407076245678),(902,1387164214124494853),(910,138555176222820),(914,8117414155484079988869),(920,1927607717301207090),(933,11363649245956354228265),(937,1022569606016082725675769102377),(938,30225949719762040749342724),(939,1040455223679312073),(940,1085493418036633764),(941,14905446627756126617644),(943,100616455241791),(945,7221379655909367276171702131302441),(950,32039670540121858879045636),(952,37480832969660160073408558),(953,2213847999418753818632),(956,74962293160179210921418872),(957,1540281106178498585),(978,131957302001805),(980,113260906021007),(981,1265559329550417942),(982,1769950938648330244),(983,1787965337157812228),(984,187470759501860),(985,124824173590529663033212935),(986,1823994134176776196),(987,1842008532686258180),(988,2150158270771006118234128973406212),(989,3210116313280386695193),(990,3514653),(991,3547445),(992,15237379927543069720595),(993,1116993323170463808),(994,15384953880132746133523),(995,9150598490336890331256),(996,28412966863738020437475350),(999,3481873),(1000,3800421137435417001991),(1001,1751958533056086060),(1002,16913006713),(1003,128452426897000134244352014),(1004,19647332235247981995261984),(1005,3800421132487614603289),(1008,3449113),(1010,3514649),(1011,3547417),(1014,3318043),(1015,11363757359288130379812),(1017,3416349),(1019,139104864895060),(1020,3547421),(1021,136352327770232),(1022,3514655),(1023,1396151622304178198),(1027,3219749),(1028,1121520016703283359),(1030,3186983),(1032,3252519),(1036,7084252354570109820981),(1037,89464975227449398050234376),(1038,3547433),(1039,125732343802867218601263118),(1040,107598198429891477224464425),(1041,1783483730447679532),(1042,614091105568179117805731045469),(1043,1819512527466643500),(1044,1842030525603495980),(1045,9335137994715271078064),(1046,6936836650514047669483581284073476),(1047,14942340130748496445506),(1048,2271892347914856037619194541916176),(1049,218259904036963),(1050,1085491218744680601),(1052,26297162157928486757777430),(1053,3449141),(1056,1026930671908069381),(1057,7674638263315883761806),(1059,3449143),(1062,3547447),(1063,1878068121400131634),(1064,72846230253987597116801177),(1065,307041168638452088749129302044),(1066,119688268305299409180672066),(1067,123155503849496),(1068,57430913191187504625344669),(1069,8892393620598848618670),(1071,12986944727088527310875),(1072,30528513261097222461079593),(1073,3252549),(1075,3252551),(1076,9335047902374241239068),(1077,1013431976714690705),(1078,139098422280216),(1079,1085491220020134033),(1080,2679079),(1081,262473514794756239832910438404),(1082,74962293160183062567575672),(1083,7674768869354344947848),(1085,3481929),(1086,8892253978219175354504),(1087,13208413748962578186278),(1088,72846340934460285912645768),(1089,1945622115810689074),(1090,14610298737421724516418),(1091,1139516821348941981),(1092,80273342496875),(1093,756685010740740136),(1094,1040453574210543817),(1096,1026900988382969956),(1098,229263006146642),(1099,3449173),(1101,262474119257666047147497807878),(1103,9187181161932111904790),(1106,3514711),(1108,8302039248048467902494),(1109,123153624596532),(1110,8892344063958235553945),(1111,900800198816596040),(1112,33249260523574189116170278),(1113,954843394345042004),(1115,3514721),(1116,864771401797632064),(1118,1134987379439861884),(1119,1080944183911415920),(1120,963850593599782998),(1122,15385052987366054699085),(1123,2535603289261842429467073706270749),(1124,3481957),(1125,15385039467770274086965),(1127,93997782959226897801060393),(1129,3481959),(1130,257515709381291294091886379016),(1136,7221231096757792477544315527307269),(1138,819735405523927094),(1139,1085491220154228889),(1140,1035908187637710950),(1141,1860053722890649650),(1142,684627416702812184),(1143,1008886589873487968),(1144,68010231742057156204273716),(1145,657604719426961424),(1146,10330568534580795875353),(1149,1134992872366907445),(1153,1026930677478531177),(1154,6247244621162532862840330510188548),(1155,6247244621162532862840330510475270),(1156,74961702841846459052318840),(1158,3383679),(1159,1117012568181407864),(1166,1067476821644902605),(1168,33234614852816863465192592613969395737),(1169,1531279404348096585),(1174,27918278760),(1175,8892402627798036652237),(1181,3210026233041367834649),(1182,1531292598890307652),(1188,8892344072205847748753),(1194,71938724074897649618436255),(1195,770030744659466993303550107670),(1202,8560262142083443753031),(1203,12544348975607361216585),(1207,711654505246302225),(1208,9335137996365679403184),(1209,89620802142363),(1214,7181353014),(1215,544992733543440434),(1230,9335137992515777699993),(1231,711649014467035166),(1238,1080990367828746281),(1239,8892375592454497632431),(1243,1085491220020125897),(1245,1085491220020134093),(1247,1139543211977146573),(1249,13208413748962577801223),(1251,103669226418631032005124134),(1253,124825465155388385798840342),(1254,544994935452770340),(1256,1026913082138239049),(1258,1013430876867518665),(1260,99135643833552435346219033),(1262,107598235323386772274356229),(1264,1035953269896061033),(1266,8302025743848468717727),(1268,119687567270473414545522717),(1269,1035937876733272169),(1271,900803498021822473),(1273,4464575992129231691817),(1279,983027757818548728225922727940),(1287,1261048032200433681),(1293,855787295844065427),(1294,8621046651157975999391358970568708),(1302,72846340934460285911605257),(1307,65289853509024612403519621),(1308,8855464075059792781364),(1316,139103254118496),(1321,487301963811353673864738312059618219671556),(1329,119687567279483363183394882),(1334,8412616104406569263134),(1336,1080989268317249641),(1338,8412616117600708796470),(1340,1139543211641413805),(1341,999920078253678751),(1342,8892344075504718643407),(1343,586853704731496090487578239174),(1344,8412616116501197168692),(1345,8486529193585601749044),(1346,9298185943824139755625),(1348,3210012724991399206943),(1350,1116972980930379896),(1352,11400574283493642354724),(1359,6004321182859828938078344638955526),(1368,8302030241949530955840),(1376,1387137825308483613),(1383,5030587289350263811487800436637816),(1389,8302034753246343667857),(1394,2150098843603716459575852614696964),(1399,89464680084040120937947153),(1401,1261030437330010119),(1403,981897982156111924),(1407,1540282755446382614),(1408,812120101642940573180854870041),(1409,3416421),(1410,1860038328989564950),(1411,28412966809682178847457288),(1412,8458391274926586852271346366087209),(1413,169328817659957),(1414,3383639),(1415,886458763716739087168616841238),(1416,3383607),(1417,2547993),(1418,1265545583842967574),(1419,2287643992258695602198),(1420,3456759802112509794809503356636015011421011972),(1421,1261055728110796825),(1422,2810137),(1423,3210102781039282954262),(1424,981897982156013608),(1425,1540282755446104086),(1426,1396149973036736534),(1427,11437373172956055117855),(1428,186923151450197),(1429,72544293960510362747117716),(1430,1013428127551529110),(1431,84120693112872),(1432,1720435537103970366),(1433,12147720312),(1434,869299742987010207),(1435,13208364209916567396422),(1436,8006751685094735937600),(1437,977347096280104984),(1438,31133234447846165530992665),(1439,1535779155818987590),(1440,2531613),(1441,136899465838632),(1442,188571949088836),(1443,8486529217774857560160),(1444,977365238222078024),(1445,9335169517714511872120),(1446,170976205807638),(1447,107606942200102011332534308),(1448,3416405),(1449,188567922065416),(1450,1035953269560516713),(1451,227799103071384261606997467148),(1452,1139534415614607388),(1453,65974992961560),(1454,227806659927749087301925576716),(1455,1121520016703086742),(1456,1035953272043544681),(1457,65894058146376852752597022),(1458,262470492037476332793527459884),(1459,1121476580557750356),(1460,436899747228983366),(1461,76473413554722349822222484),(1462,169328482099236),(1463,16711122996),(1464,1139543212245614780),(1465,16979525716),(1466,72846082648514208631816216),(1467,262470492037476332793191841836),(1468,16979525684),(1469,138555109081185),(1470,109959216431156),(1471,3088693),(1472,107605761608481293115760645),(1473,1540340480276619346),(1474,574473094970082794893887996036),(1475,3416373),(1476,126039851738175487900819497),(1477,1139543211641512124),(1478,2213848007115335213078),(1479,2793781),(1480,391859900516810783),(1481,3136315825087020679204),(1482,3209972179399069605907),(1483,15385071003414905135145),(1484,31435797993682746101760036),(1485,3514709),(1486,139102986403949),(1487,139102448975956),(1488,8302007728899599098006),(1489,3383655),(1490,131956428709984),(1491,16107700345),(1492,9335065933273479381197),(1493,136355548954689),(1494,186922681532467),(1495,123158188204128),(1496,123709555343453),(1497,206716307021865),(1498,131407076188334),(1499,8892402627796627202245),(1500,1013428677374435525),(1501,103374594981762691779313686),(1502,9335137996364538290345),(1503,136905304703060),(1504,279253417023799318),(1505,968358042658701342),(1506,85838345315539250143535116),(1507,981901280825409620),(1508,37783433354946639397535773),(1509,1013430327178879174),(1510,136902620119112),(1511,9335137996365947764900),(1512,8892375605649106927791),(1513,257522055762161382530610438152),(1514,99135754586070623149301765),(1515,981897982155882520),(1516,1139534415481462938),(1517,169330361204789),(1518,4464580486932766097461),(1519,9335137974922853458065),(1520,2150190453584585897409895756611588),(1521,1387141674270367780),(1522,1540282755445891091),(1523,12617964804669790674951),(1524,12581147876616525348872),(1525,1139531116677685405),(1526,1396149973036736550),(1527,1139514621251829917),(1528,76171219038349435975631020),(1529,13134568226422340083780),(1530,589387837002698821000118897628463897837574),(1531,15385129552409084207145),(1532,9335065932723455115348),(1533,391859900516835359),(1534,1531277205324840989),(1535,136899399000088),(1536,107598124629397786098835497),(1537,8412616123095850721344),(1538,106115624206397),(1539,15237402463136345677849),(1540,238047824592932),(1541,391851654179627039),(1542,76171219038349435975893196),(1543,100067437764742),(1544,5030634336814744725552723343433880),(1545,3514697),(1546,12544240884268099321929),(1547,186923151433779),(1548,1697907642758242340),(1549,138551351017569),(1550,1139516821281816738),(1551,1013431976244936861),(1552,8191210155471250104470),(1553,8855464086055177527368),(1554,8412616116498780954676),(1555,8412616117598292582454),(1556,13134550211474074664996),(1557,3394583760613008416790),(1558,1400686560898859058),(1559,886458763938104537795170590758),(1560,10330568511489306730504),(1561,8191345273908451582099),(1562,1540278906014343187),(1563,999920078253449373),(1564,153940822065177),(1565,123709823844559),(1566,2531609),(1567,169876694179848),(1568,2924873),(1569,12545173125541533229092),(1570,31435797993673398306619428),(1571,247727118711250969),(1572,2695449),(1573,180875367694404),(1574,869298094726373530),(1575,229254349103172),(1576,756683907134595081),(1577,93695551328666361425813529),(1578,2793753),(1579,1751936540138848260),(1580,1135044007576961088),(1581,1396146123605008409),(1582,136897519493157),(1583,1135044008248049704),(1584,2810165),(1585,1121513960731312182),(1586,3481897),(1587,257506036793998641153001570312),(1588,819741999438700567),(1589,72846488530926476014780590),(1590,1396146124611698710),(1591,138549740183592),(1592,1540278906014556182),(1593,138550679707702),(1594,10367484533577982648346),(1595,89464237222577360865640456),(1596,33551491928950896100589612),(1597,89464237222577360865640473),(1598,8523260544995784310824),(1599,1026930677142986857),(1600,1085498367650930864),(1601,113260906135695),(1602,3726683702386955296809),(1603,3800484172986658979881),(1604,138550679838774),(1605,131953475952692),(1606,12618036865012607475737),(1607,124825649627337670324174870),(1608,14905446626656480772125),(1609,1531292598487629853),(1610,8892402627797768069296),(1611,138555109081201),(1612,41210733388109899868707539066578862216),(1613,9298280519416314241093),(1614,1121523316177813670),(1615,963857191877664901),(1616,972895730301067411),(1617,423388948346871830),(1618,614091105568215151004958228632),(1619,6247244631740855176926266119995396),(1620,1139534415615606891),(1621,614073271440201325989157576777),(1622,1612350795918647366),(1623,131951596904472),(1624,16912769137),(1625,1013430876934611145),(1626,1139534415280054473),(1627,37783433323421443952320572),(1628,139104060407869),(1629,85837127803408787548921885),(1630,1085491220154351823),(1631,1013428677844271263),(1632,1085491219751690447),(1633,1013428677374484637),(1634,1013430327178879133),(1635,136904633712742),(1636,123709823844433),(1637,136905305260084),(1638,131955623436372),(1639,1135024764445753439),(1640,131951999557662),(1641,36573843389496062011432982),(1642,127558852329543),(1643,127558851551271),(1644,138548666638360),(1645,1013431426018943123),(1646,72844901930781153829314717),(1647,1013431976379195542),(1648,8412526037911579992116),(1649,8117414171977157157012),(1650,1022569303526504009374862876676),(1651,138552693170260),(1652,138551887863880),(1653,138553901129830),(1654,138550679904310),(1655,8892375604549394137252),(1656,99136086640974748669124625),(1657,8892402627796627103889),(1658,8892402626148500578480),(1659,1067447680156934276),(1660,869296994543485073),(1661,5132046386947922168615372374401169),(1662,13208364209916567396390),(1663,131953610137654),(1665,8892344050210917417096),(1666,1396149423549374502),(1667,99135754595085519187116040),(1668,8855391997672062066729),(1669,6641476413471297085465),(1670,138548666179608),(1671,12544168821175697858569),(1672,16912769145),(1673,12148039800),(1674,131953475919924),(1675,138550545686580),(1676,591805464999309062231362437254),(1677,1085473625552068770),(1678,139104864895076),(1679,12618036868861838114889),(1680,16710639668),(1681,136902084034612),(1682,8855301925678172479529),(1683,136901277941812),(1684,9297978755151536250903),(1685,9298185943824139460677),(1686,154487558414404),(1687,3394583752916427022344),(1688,3579051193653321211912),(1689,1878047778421571637),(1690,1013429776952729733),(1691,14647012062339038109700),(1692,188022595969046),(1693,1085491220020011161),(1694,1013431976379195590),(1695,1396149973036507155),(1696,9187491977934352736390),(1697,1117018059497611305),(1698,1396146124611772457),(1699,1261025489930362899),(1700,2150190453584401461496005454520324),(1701,108202698242201285109932073),(1702,9150589481488032718968),(1703,981897982156210240),(1704,7674638254518985359493),(1705,108202919607636519910301769),(1706,11437373169107428777991),(1707,7674750854955835465861),(1708,186931808477266),(1709,119996218070693340481052697),(1710,11437260579116744433689),(1711,15237433991081979469849),(1712,7969961827575153287318),(1713,14610298722576773791788),(1714,1261055728110739464),(1715,89464680084057713459642385),(1716,16913399929),(1717,2150098844510337046311130433110020),(1718,8412724196295184293984),(1719,1076480171736342663),(1720,125359358943332),(1721,13208337187768711176199),(1722,1026940575633997924),(1723,1261030437799796741),(1724,544992731664162824),(1725,841831266974935055394060419076),(1726,869298644079050780),(1727,3088665),(1728,4464580457792821968904),(1729,13134568226422474448964),(1730,1013428677710053533),(1731,1261055726500159513),(1732,4464580488029794443289),(1733,11363649245956488470569),(1734,12147720276),(1735,1071984270166909129),(1736,1085491219550249117),(1737,72846340826363998915141768),(1738,99135754491495030974652441),(1739,1261048030589878297),(1741,1697891148070535190),(1742,89464348029139843910148101),(1743,1040449725718405270),(1744,15975344272682642743337),(1745,968378385771577503),(1747,7121262964898364047376),(1748,1603340298196131908),(1749,8892262985418564313228),(1750,732917933985353545507426983944),(1751,1080983771162443888),(1752,626470504595802700874704461969),(1753,12064648055249806393410),(1754,981902380337037398),(1755,972895730502393991),(1756,860288145685758111),(1757,16644571233),(1758,257515709381282286892631638024),(1759,68010010385624174936973457),(1760,89464348038150891455676424),(1761,1482849),(1762,1085473625820594321),(1763,13134563722822712729673),(1764,1040453574143418569),(1765,70126220906306276918108296),(1766,1261024940040331286),(1767,136899465838644),(1768,9150670547930928717944),(1769,89464347790448513903558663),(1770,1400675013006606377),(1771,1932061834005889032),(1772,1400637077976170504),(1773,1400675013140848681),(1774,8032705744873831698109764559454240),(1775,138553766740065),(1776,14462706768234515324934),(1777,122060219670551),(1778,138554572144737),(1779,16913399905),(1780,8560329690579020873862),(1781,8560262142083443769477),(1782,138551350796352),(1783,574473094970082798742581878982),(1784,767589927709886204974876516390),(1785,8892267488468435869836),(1786,36573843430010865666301974),(1787,7895918079571503816727),(1788,4464575966839457521686),(1789,107599010100150317097787465),(1790,981897982155915292),(1791,6247244621162532862840330309050374),(1792,11437445226701466550279),(1793,3456759802610970293228846808983953707041439748),(1794,13208337187768711651407),(1795,1062184593451192378466970574870),(1796,8458666062552179270782037388599337),(1797,936845489248256133),(1798,9150566960191495512184),(1799,1531279404817883141),(1800,122608969900183),(1801,136905305161768),(1802,67102983763327300746215558),(1803,68010157743384189075587206),(1804,1035950524204638342),(1805,131952670613544),(1806,105564391579688),(1807,626466576952128180212448403588),(1808,106113811152920),(1809,138549739921448),(1810,1932094823381745732),(1811,99135754586077220420763656),(1812,123709487833241),(1813,8892375604549595537584),(1814,11275083816),(1815,28412966764657727915630614),(1816,131404995559591),(1817,12618036865013211799574),(1818,2150098843603716468584700197396484),(1819,136904231419944),(1820,1396163716931960851),(1821,1085495069048955078),(1822,4219219100147671792619265513889928),(1823,1531279404817883209),(1824,12618036868861838041110),(1825,465523892125557326400555437718122614956036),(1826,272378244514564324466885181462),(1827,10810269458237556883522),(1828,10478448742390829416477),(1829,1472713363241877508),(1830,8892393620598513279152),(1831,212949263467218831024366600196),(1832,7221379687042859955882813175799860),(1833,138551887667272),(1834,1121528813467713737),(1835,1085491220154343625),(1836,12617964804669589348377),(1837,18858582120),(1838,3088695),(1839,544992731664162838),(1840,74960115971417532077940758),(1841,138553900974177),(1842,3579051193653321211926),(1843,123709756735643),(1844,138553498476640),(1845,8301967182757513912470),(1846,1085491220154261661),(1847,123709958094929),(1848,1261061224729354257),(1849,1531277205324726301),(1850,4612068869479248314397),(1851,12545173129390964834357),(1852,9150485859658302169097),(1853,105015575683230),(1854,8892402623947866505385),(1855,1950114167545806889),(1856,4138096883630202113681146359382149),(1857,8117540287063193264261),(1858,8892344075504718635209),(1859,1085491220020109513),(1860,1121527164602753222),(1861,3984960646211910934569),(1862,196266852524068),(1863,1261030437799796753),(1864,1085491220154384529),(1865,544992735355396127),(1866,1013431976446255249),(1867,11437481273091007356953),(1868,2924853),(1869,70126220901794978964242566),(1870,10330505459994743455761),(1871,1261023840260202504),(1872,28412966764657727915679769),(1873,886468435344661454830715985993),(1874,981897982156128310),(1875,1139540462862344349),(1876,31435871731111196889522201),(1877,122060287959175),(1878,118761685901462),(1879,4501446951832616607794),(1880,11437260579116945760281),(1881,123159530414164),(1882,136355549544568),(1883,15385134050509878386741),(1884,1121523315305422983),(1885,1387177409069375541),(1886,16107462777),(1887,22817710147),(1888,1396146124611641369),(1889,169328817692725),(1890,8892199942722309013666),(1891,9150292209824074612856),(1892,252559716987521837668862312452),(1893,138553499222100),(1894,8412679160296561352741),(1895,1387177408264028189),(1896,1085491219751624863),(1897,1121512867729408064),(1898,11364063648598582534180),(1899,206716306792489),(1900,1396146124410314774),(1901,1008926177124515936),(1902,8781695141205104771240),(1903,1135044006637436952),(1904,25692699261630871540932613),(1905,9335137996365947863216),(1906,139102583029846),(1907,1387164214124494889),(1908,247727118644125721),(1909,1013430876867526809),(1910,131955623403604),(1911,3468379745756368855065),(1913,1387144422915194909),(1914,262470492295739760873408970758),(1915,66498890031625530464845957),(1917,11437373172956055117849),(1918,1540278906819698713),(1919,4464580490782197588004),(1920,36573843421024009725583401),(1921,4464580470437675524121),(1922,131955757621334),(1923,89464347903039054343864345),(1925,11363613213309903577117),(1926,89464348029142593159110664),(1927,15237474523479968129046),(1928,262474118076930293647676858374),(1929,6247244621162532862840330309115910),(1930,76473413518684757046051004),(1931,105565196853300),(1932,1139542663026540716),(1933,4464580466589988864008),(1934,1139540463197888669),(1935,10847144917140509089798),(1936,139102583193686),(1937,11437445230550093045801),(1938,22885113960),(1939,1261024939771830280),(1940,391859898906026009),(1941,10330316306611169271816),(1942,238045945315336),(1943,139102583947348),(1944,10957829906074121445417),(1945,1085491220154384591),(1946,16980295764),(1947,549700692219197857197899096214),(1948,15237433991081509568537),(1949,27808430166940115682902033),(1950,9335169459982365696041),(1951,36573843294899027950485529),(1952,138554573062240),(1953,74961702832839809687953528),(1954,9335065932723052249140),(1955,1261048029516054535),(1956,139102583783488),(1957,1139534415682822360),(1958,11437373174605322559513),(1959,9297983259302731743356),(1960,12581165904211053289513),(1961,2535563671855448907461402672087084),(1962,105563317837848),(1963,109964048703560),(1965,510084495341818303058164121734),(1967,154485410684981),(1968,68010231796101449700802584),(1969,1540353673946095638),(1970,136902150111284),(1971,8892393620597171101872),(1972,8560226109437797523465),(1973,1400655221797306397),(1974,15033958525),(1975,68627683403847410861092449757736149014),(1976,68010121075104613750276160),(1977,138554572243009),(1978,8892407130297883828398),(1979,8892375604549595300013),(1980,138553498501185),(1981,1540353673946374166),(1982,1531270608053379077),(1990,9187455929888497270838),(1991,169876224393224),(1994,72844901921765158481551517),(1996,1044962120431755399),(1997,9335169525954070257737),(1999,9334921800490532847778),(2001,1139503075641204841),(2003,1139542660542832745),(2006,106114214813720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x440c1837908b9 0xddc78a40118946 0x18540088185830a 0x1274251855f01d2) (w 0xcfc0478e910aee 0x15e42b685750c4e 0x18042e68bd91e96 0x4dc19981848023)) (q (w 0x23c74880110ad6 0x15b42bc8bd9093a 0x17343138f4b0aea 0x3e7a008c33f0c02) (w 0xcda047c0bb19f2 0x4f40e7808f0f52 0x23e251818107a6 0x346c372861507e5))) (q (q (w 0xf440048f5a81d3 0x27c67c80fd0056 0x14bc59582a50dda 0x3c740bd873b01d2) (w 0x23c0088179074e 0x2f6439f849d0946 0x3d2c2ba856d0af2 0x4630085cd0c4e)) (q (w 0x2dac0d48e910149 0xf6439d8973074e 0x5c00689f101fa 0x1cfc24e801104f6) (w 0x15e42bb8bd90b9a 0x463008f4b0ada 0x18e562806316e5 0x23e499806b1525)))) (q (q (q (w 0x3b92052c10f163d 0x288c3a488f91712 0x1a2c77240e98e7e 0x173456280e901fb) (w 0x4419f8a050686 0x1d746c6401188e2 0x5e6225856281d3 0x23e20c2c73d13a5)) (q (w 0x1a2c0d4c7491712 0xabc12b42199556 0x9ee103806f18ee 0x1f4c13d8e571525) (w 0xabe3858e0911ba 0x5446a4804317e9 0x2a4c0378c77081a 0x24cc28b86290aea))) (q (q (w 0x12e41578ab315de 0x2b04396830b0c86 0x1efc5818bf71dce 0x240447c87e7103a) (w 0x1a2c1038a6f0e92 0x8645ac8bf90c0a 0x280c5558a21156a 0xd0c39e8aa712b6)) (q (w 0x3a4190897d0eba 0x3a619f873b08e2 0x1c7a10cc4091b05 0x1cfc51142af89da) (w 0x23fc07e874885f7 0x3f600e8a050fca 0x2b0c55d83071dc5 0xc2e33786910d16))))) (q (q (q (q (w 0x14a478283071055 0x1a449a806f152a 0x1ccc56280fd02aa 0x7419f8a0512ba) (w 0x2a44773437981d2 0xc2c2d98efe874b 0x24d40378a950a52 0x2b1407e815500d2)) (q (w 0x3b34502895d0e66 0x1cfc511833f06f2 0x2aec0d480e9003a 0x2a54294830b06f2) (w 0x554034806f126a 0x28143998ac501fa 0x1cfc511895d067e 0x306207ec0e9003a))) (q (q (w 0xde648087bf1e16 0x1d241bc873b1d99 0x14b45614379803a 0x2b141bc86910616) (w 0x26140f089350686 0x257419f8a051e3a 0x3a400e873f1446 0x1b7455d40fd81fa)) (q (w 0xc2e348868b1586 0x2fdc55d86dd1e09 0x288c19f8a0511f2 0x7407e86cf0e7e) (w 0x2814185874901d2 0x3f4074801d067e 0x3f6074801d1e42 0x5e6302857502f1)))) (q (q (q (w 0x2e2477385b3182d 0x5543ef8b8716a2 0x2de44d98adf03ae 0x3a403487330e76) (w 0xb646e9430b87a6 0x2a8c2028ef516ee 0x14cc18c81790702 0x2b042a1872f0a6a)) (q (w 0x1f8c5c38b5118ca 0x7840aa8d2f0fbe 0x17845a5898f09aa 0xde60348a8b0b66) (w 0x1f7c40b8dad02a1 0x2b7c1bc82071712 0x25f4185873b16f2 0x1a419080e9003a))) (q (q (w 0xc2e07e87331282 0x112477081051c95 0x18b40a884d7008a 0x11dc239872d0e56) (w 0x102464287df10f2 0x3474037801d1712 0x181c2ba89b31546 0x2a2c07486270c56)) (q (w 0xce451880110f8e 0xde607e87330616 0x87c12a82db0f4d 0xc64417891b1922) (w 0x150c39785330eda 0x10145c38b5118ca 0x34bc3ef87e30816 0x36fa10fc06f02aa)))))) (q (q (q (q (q (w 0x7444d983d987a6 0x18a42ba8aa3043e 0x2d2c4c784d50c0a 0x28c41bc85b30bc2) (w 0x184c18587c70672 0x25f400883df0eba 0x2a2c19080e9003a 0xcfc50980fd0e66)) (q (w 0x15d4315421f8e66 0x2be45518dd10617 0x1cec56f8d430d1a 0x3cf455143799426) (w 0x87c1bc8b4b02f2 0xcfc0088a1312d6 0x26a210fc0fd0e66 0x7840e8893907b2))) (q (q (w 0x15221ecc9891af2 0x3c0461244499e4a 0x1bc1ec44498892 0x157e22483d99532) (w 0x28045048f251c7d 0x25822afc9030abe 0x157c4a7894d1e02 0xcfc074873f1206)) (q (w 0x17842d9821f01fa 0x35d439f84488abf 0x16cc2ee855f1642 0x87c48180e90022) (w 0x6a44a74449867e 0x39ba0d4c94d12c2 0x248450f89d90c0e 0x23e447f8b891826)))) (q (q (q (w 0x240c224873f0352 0xcfc07e821f01d2 0xcfc10f89030e92 0x148c30386268abf) (w 0x7840e889391352 0x26246ba806f1af2 0x6a4008855f1532 0x87c48184490e7e)) (q (w 0x2fca35fc33f01fa 0x2c0c3ba85450d9e 0x2f7447c837d16a2 0x2824204882b8e92) (w 0x20be48189f71402 0x20bc2af83d90d7d 0x240c07480fd0352 0xcfc224873f043e))) (q (q (w 0xf663c58b088353 0x1d2447c86051e66 0x35d42f283d88abf 0x443a488f90abe) (w 0x240c41781a9074e 0x3f410f84490e7e 0x39421ecc0e9067e 0x24b45a88b031712)) (q (w 0x240c074882f07b2 0xcfc224873f043e 0x1cec0d48f1d0d9e 0x6a60348f2a81d3) (w 0x18ac2f08dcd1bf9 0x267c0d488f30a52 0x240430381030fce 0x11443a485630ad2))))) (q (q (q (q (w 0x12ac00a8019001e 0x4465a81791642 0x3f40748575067e 0x114413943d9843e) (w 0x3c6d784a907fe 0x11262ba80150032 0x15d4348867f196a 0x157c65a8b208abf)) (q (w 0xcfc0088fa302f2 0x3f40748575043e 0x157e2ba8cb4843f 0x2f5a35fc0fd01d2) (w 0x87c1ec86bf02f2 0x4600880fd01d2 0x2814562868b1575 0x36d400e8bc681d3))) (q (q (w 0x461a0801081fb 0x117210fce5d17d9 0xcba1ecc4e3002a 0x2f0c1128901078e) (w 0x12a47528ed70612 0x3d142f8800f1642 0x40c2e685dd1696 0x2be46b38940865f)) (q (w 0x2a8a35fc6791dae 0x319447b86bf0e92 0x89419588491622 0x366a35fc3090cf2) (w 0x2a6c4d58ed7078e 0x1afe18486bf15d2 0x1afe35f8e1b165d 0x1afe35f8cff1499)))) (q (q (q (w 0x28c451783fb1451 0x19e435f8a1713ee 0x441ef832f1982 0x1594096810306b6) (w 0x17742e6862907b2 0x2340c546798af2 0x5400c800f065e 0x15e400886790c0a)) (q (w 0xd6c2e685e10bba 0x2f0c4268ed8865f 0x1d240c589010206 0x3a9404686950612) (w 0x5400c800f1642 0x445a58f450be2 0x17342f085dd0af2 0x11542b1408d86b6))) (q (q (w 0xcbc046818b8c0a 0x1cec555408d8af2 0x34243498bd3065f 0x1484036837d1566) (w 0x24cc5108a3d03ee 0x445498bc71406 0x18943008c3b1dd6 0xdf458546798af2)) (q (w 0x6e42048d748d27 0x17c4590850b0dba 0x1a4c3ba81f70a5e 0x240447f87bf1826) (w 0x6e627c8c3b0e92 0x6e60dc873b1205 0x1894300835b06f1 0x2f4c68e43798af2))))))) (q (q (q (q (q (q (w 0x1b41be8af905d2 0x250455181f70a42 0x6e41bc8a13121e 0x180461d8eeb0e66) (w 0x6e633c85790c4a 0x3a94526852119fd 0x30ec39980110372 0x15e431286011dd6)) (q (w 0x2bdc2908d148373 0x30ec30081b91462 0x15e40468eeb0c4a 0x2bdc291808d8e66) (w 0x18943008c3b1dd6 0x1e2c6d741f78af2 0x6e443787c70a46 0x189461d860103ee))) (q (q (w 0x14f439985791dd6 0x7de20085628373 0x34d400a80190956 0x17742bc85170c3a) (w 0xe0458c42e98b9a 0xca45858223022e 0x814103820117da 0x240460c884d0f7e)) (q (w 0x1a5418483c70e92 0x2c847528dfd133e 0x17c400a8019001e 0x32fc3028b4b1952) (w 0x15e4008812b0c52 0x17842ee85b30e66 0xba404643798b9a 0x3d12174c1b90a7a)))) (q (q (q (w 0xba431483790c0a 0x2320dcc5790372 0x17645fc86051d2a 0x2f1a046c1b90af2) (w 0x19e2174c5230e7a 0x30ec30082e90e7a 0x6e40468eeb0c4a 0x181474a408d8af2)) (q (w 0x23639f808c8373 0x232174c6011e95 0x1e2c487408d86ae 0x5e42bc82e9196a) (w 0x32d46d78733011a 0x2340bc857905d2 0x376c1e38bec86f3 0x35d4112899f15ee))) (q (q (w 0x112459086070e7e 0x1c2c41a88e710a2 0x3a9422883ff06f2 0x12ac0078019002a) (w 0xba40468cb502f2 0x502046c0110af2 0x442b185690c0e 0x15d41748451011a)) (q (w 0xde40bc801486f3 0x12aa1bcc57505d2 0x15d4174837902f2 0x640078575196a) (w 0x5021bcc57505d2 0x5e41bc41418012 0x268c6ec8ec086f3 0x142e2ec8a21147a))))) (q (q (q (q (w 0x152233cc47116f5 0x22ec3f381550046 0xffa35fc8b516a2 0xcda3e3c13f026e) (w 0x20be6dc813d04b6 0x53c0aa803d1af5 0xe6450d48dd9c1e 0x1b561c686d49237)) (q (w 0x150c01e80230ed9 0x24860a781550a92 0x54c01f80410cb5 0x1e2445c492d9386) (w 0x270e3c788b892e7 0x286e51f801d1479 0x2ada537c6030539 0x1bc47224a918f12))) (q (q (w 0x3b4c2388a909613 0x14dc2fb8d1e9523 0x2cae3c48a56963f 0x248a07cc30901f1) (w 0x19aa5accc850e56 0x2dae4eb844f03fa 0x12aa5bcc4711445 0x39b466086250b9e)) (q (w 0x1b2c14882509787 0x2c0c480881d0406 0x38c727420391f2 0x206c19683270082) (w 0x213411286bb057a 0x5c4b940e3903a 0x27d215ec013001a 0xaf64f882bd0e66)))) (q (q (q (w 0x5c009800d1385 0x5c3cc88b897eb 0xaf23ccc013001a 0x10dc23642bd97ea) (w 0x177c0ef446d9c0a 0x2fd629a854283bf 0x125456d819f01fd 0x159427780c708ba)) (q (w 0x15e430381cf0396 0x9fc009800d002e 0x67e1ad89f081ff 0xebc07f89db0f1a) (w 0xaf44c983150c9e 0x49c00980171182 0x3fe29e894b001a 0x26e2093c78d13b5))) (q (q (w 0x3fc791849586ae 0xaf207fc2bd1296 0x19fc3a44adb9f5a 0x2fe639a89f097ef) (w 0x222c46789df17ee 0x3fc58888f715b6 0x3fe0068013002e 0x2d56327874116a9)) (q (w 0x1252680c4ef039d 0x24043a088910722 0x1cdc5468b550e92 0x5c006894b057a) (w 0x5c07f88b30026 0x6a07fc013001a 0x1e5c4ed44959d9e 0xe4456d89b88f2f)))))) (q (q (q (q (q (w 0x2b6e5aa87491202 0x3400b866d0929 0xe3c58544958026 0x3400b801b0cdb) (w 0x1d2448087bf0026 0x22ba684c9f516aa 0x162402e84031a0e 0x16142ed815f0a96)) (q (w 0x1e5c009800d002e 0x2b6c4ef84951a12 0x240447f87bf1826 0x11c45aa89f50e92) (w 0x67c29e894b0612 0x32c224ac2bd1296 0x2d546fa45898e66 0xd6c1ab8a8d1116))) (q (q (w 0x252c009800d002e 0xc2424a8103057a 0x19fc710449581fe 0x274c0cf82bd0006) (w 0xaf44a580ff092a 0x252c1ad82bc81ff 0x12561e38f22833f 0x222c5fb8901109a)) (q (w 0x3fc15e894b06ae 0x5c006819f151a 0x138c22e40ff8026 0x1e5e2eb8cb2833f) (w 0x5c07f834111c9 0xaf44a58013001a 0x277e39f89bc81ff 0x26f44ef8d111a25)))) (q (q (q (w 0x1e3454640ff81fe 0x27246d98444937b 0x287441e444593ce 0x39624e4c309106e) (w 0x2e3c5b649e798c2 0x152a50ec20716b2 0x130c3124adb8bb6 0x2a343858ebc96ab)) (q (w 0x4c00b800d0b12 0x32c62e586248b13 0x7a47474cb38c02 0x34261e38d5c9a0f) (w 0x12aa689c52301b9 0x18fa69ac5d70b96 0x1cac2d98b9d973a 0x350e491837d0a92))) (q (q (w 0x158a15bc13d056d 0x4b45d04d678aee 0x1e0c45e4ba18af2 0x36663c58a8c9b1b) (w 0x19ac33282cb0e0d 0x366e3c288bc8e0f 0x366a6d2c06f02a1 0x76c0a74d9b8e66)) (q (w 0x36666cd8d989b5b 0x248a6cdc6a31bd1 0x36ce29888f518aa 0x3aaa56dc58515b5) (w 0x18047554db98c0a 0x2ad400e80749b7f 0x299c23880749b9b 0x37662388afc9ba7))))) (q (q (q (q (w 0x37d629889e71615 0x37f6351844d1bdd 0x38ea5cac2071729 0xc241ce4e0588aa) (w 0x38263058566873b 0x7ee112843903f5 0x184115834502a5 0xd160378dc08457)) (q (w 0x35e26e0cf991bd1 0x175c4dd4e1b80de 0x38ee1c7831e9c43 0x226a725c38315c9) (w 0x1a54783489b89ba 0x105e25784169c9f 0x15141be872b1739 0x39465a88b031a66))) (q (q (w 0x9ca72bc6010acd 0x3cc56d4e6f889e 0x1ca4397819495b7 0x3a3e3998d1c832b) (w 0x61a74ac6e71ecd 0x112c00741878d5e 0x1cec51c445188a2 0x12642738dfc8d5f)) (q (w 0x155a273ce890e0e 0x4545868f3919ae 0x18ac29088a88e0f 0x145c57b4cd78c4a) (w 0x1e2450c4e898a46 0x32616880c89d57 0x2dba690cd211b9d 0x26ec57b4ebd8f0a)))) (q (q (q (w 0x3b6630286011da7 0xc4471c85391859 0x4ec09a81f6985b 0x3d14769413b8ace) (w 0x2bda769c2e91982 0x18a2771c5150a42 0x18146dc8d67033e 0x6e4685419f8aee)) (q (w 0x342e2f08f4512ee 0x3a244cb81d7124d 0x342c312862b0c0e 0x177c57b4d0b85d2) (w 0x39b447886249acf 0x3b6431248f19982 0x2dbc2e38d269b73 0x4340a94d2792ee))) (q (q (w 0x3b8c65f899703a2 0x3a26690894f1cae 0x3b666908153129d 0x7844cb8949124d) (w 0x3a240818ed903a2 0x359a4a4cd21129e 0x33044788db90c02 0x1cdc71f8a2091e3)) (q (w 0x1f7c5a88735144e 0x1bc47889771292 0x34844a7835913ee 0x23c46938d231eca) (w 0x196c04b814c9293 0x212442588d30fca 0x265c0e88c5b021a 0x25dc50f8527197e)))))))) (q (q (q (q (q (q (q (w 0x19dc51788f11292 0x3d944fb8ebd044a 0x289c316874d06b2 0x253c51485770e6a) (w 0x131c66b40979a42 0x16a421984831bde 0x149c7b282251d52 0x14c4690894f0b16)) (q (w 0x289c4fb86771442 0x287c3ed8f6491e3 0x34844a789f711e2 0x1cd41ac8ccb0e9a) (w 0x25c5118a290e6e 0x23c65bc8d16812f 0x28a604b8a310a9a 0x1c22665c13d19bd))) (q (q (w 0x2dba66fc71905e6 0x17bc6514d238f0e 0x359e3388d829a4f 0x2b926dcc39707e5) (w 0x337c3914e89861e 0x1196219846499bf 0xe5c1d186ff17e1 0x348e6918a309db3)) (q (w 0x1994333805b181d 0x22a472a8a1e80b7 0x227c2d985df182a 0x14c439a8cd7144e) (w 0x288457f88a116a2 0x1e14517874f0e6e 0x348c5128a3116de 0x4547b241ab8356)))) (q (q (q (w 0x28c4690894f0356 0x19967b28a308357 0x1e0410d86f10ccd 0x245433283c718b6) (w 0x2bfc45388a5109a 0x1d440d58997021e 0x1cdc5108d21129e 0x2dbc3c28a2f0d3a)) (q (w 0x348c5128a31012e 0xd4c4a48a1e8357 0x25c2bb83590686 0x322c5188d23144a) (w 0x28c204bca3116de 0x199244fca2f1d7a 0x287c690894f1b66 0x6ac2f48e55144e))) (q (q (w 0x1cdc51080971446 0x348c5128a31113e 0x25c1ac89f6812f 0x315459440979462) (w 0x1cd404b41ab91ea 0x147471540979462 0x227e1e683368ccb 0x39bc3ab841915ed)) (q (w 0x1d0454148a98316 0x2a02454c56d1152 0x28e2454c8a90e82 0x1e3451288a90e82) (w 0xf661ec85649153 0x3224a4c13d0ad5 0x1843d740c989ea 0x1d0421649f780ce))))) (q (q (q (q (w 0x152c260847f085b 0x289e09e81ca88ff 0x1aa204bc0971d55 0x1e8c51846a98afe) (w 0x35cc70047a396de 0x303e3c78a309473 0x1b1260ac75d16de 0x305450c83030592)) (q (w 0x338445486af0cde 0x28c45418b79089e 0xb2639d875d16de 0xa2357c7a11449) (w 0x1e8a014c2f10176 0x3c0c4cb47a18eba 0x342c164851b197e 0x253c0088a170aea))) (q (q (w 0x2dbc5188b79011a 0x28645bc83790eba 0x2dbc51886af0f42 0x1e3451842c98eba) (w 0x28ba357c75d16de 0x28942ba82c91da6 0x2162164c6af16f2 0x2fbc75386e5166a)) (q (w 0x1e8634c8e048d5f 0x15a23d1c07b1aa1 0xc1c143485988b2 0x28cc3c18096850f) (w 0xb2468b48a98592 0xbe07a802e8593 0x25a0afc0f302bd 0x28c204bcb6f0e8e)))) (q (q (q (w 0x30da512c0970d8a 0x181457b45d38ba6 0x378c2394a2f8c02 0x2bde5ed8bfc9507) (w 0x22d45a888bb0f7e 0xd4265842a97b7 0x2fbe76f8a148997 0x71a26cc4d709b1)) (q (w 0x1ea60b983370f52 0x104a60ace9d124d 0x180c09144138046 0x1eba4f2c9e5186f) (w 0x1d52082c1050216 0x31562a28543096e 0xf2a645c72b1889 0x1e0c546445388a6))) (q (q (w 0x22fa670c8bd19af 0x1e1c47748bf9b32 0xf2e22c83ca9a17 0x2be222cc58913d9) (w 0x744ae45899ad2 0x7450249ed92b6 0xb9c6924d219406 0x348e2988e7485cf)) (q (w 0x2acc57d898d1586 0x2ad400e8ac49a4b 0xce01984d29aa3 0x21c622388711e3d) (w 0x35ce48087e71635 0x38061948f1f0655 0x1512702c5351245 0x180431447b18f62)))))) (q (q (q (q (q (w 0x175c4874eab8af2 0x1ccc0314ebd8b96 0x12fe14c84be9de3 0x1aa2665c6071995) (w 0x163405446a98c16 0x3c1e2f08e909df3 0x19921e7c3cf1235 0x161c0c346658d56)) (q (w 0x246e2ba8e6e830f 0x389a0afc58502bd 0x15e461d4e278d12 0x2c063408b009cdf) (w 0x21c2513c3d3144d 0xc2429d4871808e 0x112625584488a77 0x80a5e1cbc308b1))) (q (q (w 0x12646fe42038cee 0xd1634083449bfb 0xdfa4ffc3f913fd 0xfe408c437f85ca) (w 0x7ee34081fa8233 0x8aa1fcc67b07f5 0x19cc496422b8222 0x2a9433e8aea87f7)) (q (w 0x2bac3398ae0925b 0x3c2e00e8d689e13 0x1a4650a869115f5 0x291a78ac4dd16c9) (w 0xa5636486c7052a 0x3ada364c4dd10e1 0x92436448718ea2 0x22846b28e5915fe)))) (q (q (q (w 0x45429880030fbe 0x5447b485548d93 0x1f7c001866f0a62 0x743ea4d659142) (w 0x3cf641a8f0a9e4b 0x33627a5c01d19b2 0x255c1954f59803a 0x7468b4f5b8612)) (q (w 0x1dfc3648f389ebb 0x2db45e08837170e 0x3d7467686c9822a 0x1f5279cc64f003a) (w 0x746764f65867e 0x44ab8e009ed3 0xa4c3c1820f15ea 0x7408a81b10612))) (q (q (w 0x4ac7ae8f3919da 0x203446d8807003a 0x1c2c121869711b2 0x118400186311e16) (w 0x3d947a587430c9e 0x35646524001803a 0x14f42a685e911ce 0xcc3ac46978a62)) (q (w 0x60464f40338dbe 0xdf4211833706f6 0x346c18f82170c2a 0x193472681ff05fa) (w 0x5441258ed4900f 0xcdc081834112da 0x201c37087110c2a 0x100c2d980330246))))) (q (q (q (q (w 0x229c3f385450a86 0x2e1c5a886970aa2 0x149c33785310a9a 0x745198a1513ea) (w 0xecc17e8f76900f 0x15542a88103199e 0x1e0c4fa88071142 0x19ac33384330faa)) (q (w 0x14c400e854d0e8e 0x19bc3a180010a4e 0xece78584670006 0x264408787a91369) (w 0x25b40348e9f02a2 0xcd400e89430682 0x201e0fe86150fbe 0x121c326802d0111))) (q (q (w 0x2d442a2840310a2 0xbf41838d1b100e 0x1f5438c865f1c62 0x19bc22985270a62) (w 0x7f478584670006 0x740008a150766 0x197e60889b4805b 0x5ee1cb817b1899)) (q (w 0x2d44da811d0091 0x16c43e988a30c06 0x105422088650aa2 0x81412585c910e6) (w 0xdec1be831f0632 0x745478af50c62 0x16cc5c383670b36 0x14c42a28543096e)))) (q (q (q (w 0x108c4b6404996a2 0x60c4da88bd1e52 0x264456080490302 0x3c9430a869702f6) (w 0x11843a38b8716a2 0x450a821b08a6 0x1b7c09187431466 0x1b841448467003a)) (q (w 0x19bc78582df005a 0x1261d981fd0006 0x72c08186491ac9 0x361c4da86030302) (w 0x5ec4c8834112da 0x1243ef87d50c2a 0x1b7c37081230512 0xb7c293801d005a))) (q (q (w 0x3c2c23380030cde 0xb63c183b303fa 0x38e2024c9e50c45 0x1efc5b68323048e) (w 0xc2444e884d1aaa 0xc2018545016b 0x28cc57a86310a62 0x2d4001411d803a)) (q (w 0x4ac32786310a62 0x293c57a8001142a 0x1e0c00e8a33005a 0x255c123832a816b) (w 0xc2400181150d92 0x25b42c680488307 0x150c2d980330306 0x2fec4da811d016a))))))) (q (q (q (q (q (q (w 0x285457a8a4f1466 0x1184298801d0f06 0x193c3188f0b0a4e 0x6016812b0002) (w 0x33d2016c34d0fa9 0x1e044a186f1060e 0x22943ee89150352 0x29a457f87291abe)) (q (w 0x1e3c2ff8b91078e 0xce08a8f0b003a 0x39d2000c7430001 0x16ac69d4049832a) (w 0x180c31340b591ce 0x19fc575411d8b9e 0x3d6479e8783142a 0x60e000801d0006))) (q (q (w 0x28cc3ea834b1429 0x743c18bfb0066 0xca43bf8ca28067 0x197c18485b312ae) (w 0x15343ea834b1452 0x18c478587470a7a 0xcc57a81150292 0x4575867f142a)) (q (w 0x3da43c1801d0006 0x189a0c1c12b0306 0xcfc53441958b9e 0x28543c78247803a) (w 0x1e0c191caeb0cfe 0x60c0008003003a 0xc00083228307 0x18240914323803a)))) (q (q (q (w 0x1f5418186270cca 0x22b44b68033136a 0x150c2a285b30806 0x60c78585270a62) (w 0x4575867f142a 0x741918a4f0006 0xc24328832a8067 0x25b451981151cb2)) (q (w 0x2c343ea88350696 0xcc44e8893109a 0x19fc50a8f0b0a62 0x293c001800115d6) (w 0x63c1801d0646 0xc00e87831e11 0x17b419440338002 0x45418481b112ae))) (q (q (w 0x2b843458a148307 0xece5db8c0c8647 0x33643c188350645 0x47858003003a) (w 0xcfc1ee82a6882b 0x184213ec27d023a 0x3b6431383f3166a 0x1c8c26686e7093a)) (q (w 0xfcc1be81b087bb 0x26d41a58b351466 0x1b9c1ee8991014a 0x1a2c4fa85310a9a) (w 0x149c337872315c2 0xcc3ea83030382 0x10543c78247149e 0x3c2c00180010646))))) (q (q (q (q (w 0x23aa0d8c01d0f06 0xc2444987770c6a 0x28cc2a18ca30d92 0x29432f834b0b66) (w 0x48c377827d1322 0x293c37f81150362 0x91c3918e7d0382 0x1e3c57083230606)) (q (w 0x14f42a687830faa 0x19bc2988747003a 0x3c2c29384610006 0x524019864f0002) (w 0x145427b4001882a 0x29600788be8067 0x74676801d1ec9 0xd5c0c1896c8363))) (q (q (w 0x1e0c57a87d50606 0x90c3188f0b003a 0x345c0d883210256 0x29520c1c01d0e86) (w 0x28520d8c9fb0d2a 0x1e0c123caa50d2a 0xc00e80010306 0x60c3c18a848307)) (q (w 0x60008003003a 0x240a001c7831259 0x11220c1ca710606 0x246c3d087570836) (w 0x1eda13ec70b0c9e 0x55403380610d7a 0x28c37384d287bb 0xdac1b483288147)))) (q (q (q (w 0x27240118c4486d3 0x8947988be304a6 0xdae103862d0612 0x396477d8f150aa5) (w 0x105608a8b11161a 0x170c2db82251135 0x35541958e590aa6 0x2d445888b0d0a86)) (q (w 0x45429887df0fba 0x21546bd44418612 0x20fc4338a991736 0x2a6c5b68447193a) (w 0x894122843309ba 0xcac72c85530436 0x14c45358b11161a 0x544032843d0612))) (q (q (w 0x2a7400e8aa50882 0x255c71c4447822a 0x2db47738c55048a 0x19422388371126) (w 0xc24220843d02a2 0x4542988a6b153a 0x154a223c01d154a 0x112608a8e591136)) (q (w 0x2df2229c06502a1 0x45518a01088e 0x181c5aa8cbe888f 0x137639d8b60893b) (w 0x2b1a2cdc4711429 0x16142bc8ab70002 0xd6c7798a688b93 0x14a47338e168c6b)))))) (q (q (q (q (q (w 0x180c658464982e2 0x48c2908f728ca3 0x2b1c30389b48cbf 0x2ada34bcf4d1d82) (w 0x45457f86bd8e6e 0x1b2642588a50bd2 0x201e30383b71369 0x2bac6568e5515f5)) (q (w 0x158c5708433089e 0x212446985770e6a 0x201c2b381030ffe 0x177c091480d8aee) (w 0x21466eb883e906b 0x219e31284c30c51 0x1ac6788c4902a1 0x14c45a28e3290e7))) (q (q (w 0x293c40386169137 0x193c5b78347033e 0x25b444d8ac70aee 0x2a9439a8d2b06ba) (w 0x29a20cfc737156e 0x67e0cf861786b2 0x20361a3880d149d 0x28541ac8a6917de)) (q (w 0x1b2434b48d996de 0x2bec1a38a4f1caa 0x2dbc57a81bb0ce2 0x1cdc55b873515c2) (w 0x3b7c563835914d2 0x67e50a819f11b2 0x51600583470289 0x229c1f0884d1649)))) (q (q (q (w 0x293c72c87bb1bea 0x1cd45c28433068e 0xd64534858b0e9a 0x1cdc55b853116de) (w 0xf84004814487c3 0x333a0a2cac70292 0xc6c5278b230266 0x2c342a2863b16da)) (q (w 0x1f7c3ee8b8716a2 0x1e40408151117a 0x14c40dd814500ba 0x1cd45708af5158e) (w 0x5165b78737156e 0x5120ddc347149d 0x2dbc1ac8a69101a 0x27406b81a4828b))) (q (q (w 0x5444a185b300ba 0x4ec2a4837d11f6 0x2d4446587e503d2 0x21144258b17136a) (w 0x1ffc1dc8807076e 0x2adc39a8ae113ea 0x6ec5b785770e6e 0x5146958aa50c2e)) (q (w 0x27639b8ab70e6a 0x2c34383854f1cb1 0xc2444e8893109a 0x1cc2988a4f1246) (w 0x514552809d158e 0x2adc39a8ae116de 0x248a039c74d0e6e 0x1cc5f7409d8a62))))) (q (q (q (q (w 0x1ce50a819f15d6 0x25b41ac880714d1 0x159c1a38a4f06ba 0x1cc50a8b6f0aee) (w 0x4ee2a7855481af 0x2744258f6f1125 0x2a941ae896d1c0e 0x1cd45708a8f15ea)) (q (w 0x1cdc55b85310e9a 0x2765638b6f0612 0x1924315811d1069 0x26441db89b50152) (w 0x185c5f7893b1d72 0xd1c527809d0b16 0x35c563819f15d6 0x1ce5b78a1500e6))) (q (q (w 0x4345638b5f1369 0x2fbc1a38a4f022a 0x1ce0398103142a 0x2f4a04ec06b1285) (w 0x1a3478640d78d1a 0x67e18a8b6e828b 0x18920d2c1e31321 0x218438e41bb8bb6)) (q (w 0x14c40cf8a330612 0x1f620cfc6bd00e6 0x20c4a182e503ce 0x2bac3518c5d091a) (w 0x18d441b8b111e46 0x177c263899111f6 0x1cc0b881230c56 0xd5451983090b1e)))) (q (q (q (w 0x29a41a48a4f0772 0x39547b9408386b6 0xd6c53480830c06 0x48a041c58f0152) (w 0x1aa424e8cbf09c6 0x293a0f3c58f1742 0x2a940cfc349033e 0x20e04181e7158e)) (q (w 0x366a0f3c72b1c49 0x2b844678aeb1d72 0x10cc52782430e6a 0x333c2c785310ab2) (w 0x22940cf8aa51a52 0x28cc5638b271096 0x26d41e3807306aa 0x1af41a48a4f0106))) (q (q (w 0xb5434e8722833f 0x217479183eb15d6 0x20dc5c38afb1622 0x23ec77981d50f26) (w 0x48c2ef84cd1322 0x1cc1d88eab0c0a 0x26d41e3835b14d2 0xd2452783090106)) (q (w 0x18ac1aa8a33033e 0x180432f41d58b1e 0x29a42c78e6f0c4a 0x7a60ea819f06b6) (w 0x40c4c88f6b0651 0xf861848567198a 0xf8409185151ee5 0x7540f4861d0986))))))))) (q (q (q (q (q (q (q (q (w 0x29a451983c7033e 0xd241ad8355149e 0x20e2c78083136a 0x67e24184c71bdd) (w 0x181c65f849d07b1 0x40c0868e57136a 0x319462e834483ab 0xc240ea832b1092)) (q (w 0x2b1c2bb87391466 0x20c4b684610fb6 0x75603982250c9e 0x212403288d30a75) (w 0x81c798832b04a6 0x2b8418481e98cee 0x25b439c87351466 0xd5603982250106))) (q (q (w 0x26d472b8171197d 0x40c08a810d158e 0x754552858b06aa 0x301a0b8c08312da) (w 0x10cc56388370a62 0x2adc6cd835316da 0x1cdc75c8b6f18ba 0x25b403982430b16)) (q (w 0x5c457583210106 0x2b8450e86bc82e3 0x5c4552873516de 0x2c746d2417180e6) (w 0x2c020eac5311c66 0x3bd21aac5311896 0x30221ecc5f70bf6 0x2d64642889d0e5a)))) (q (q (q (w 0x2c0c5a743e1840e 0xf845b743eb96a2 0x12365708073154a 0x1af229dc52d1b09) (w 0x1512246c735091a 0x1f9c5a88151145a 0x10cc2aa88a71142 0x3d3c5638deb0a62)) (q (w 0x149c4b68103027a 0x1acc39b8ab70106 0x293c246858b15f6 0x2ee4440461d82e2) (w 0x149c6f5807d0c6b 0x2d445d8854280fb 0x149c0398d070fbe 0x2b1c298834314d2))) (q (q (w 0x2adc2c5861d16be 0x5c45278afb0e6e 0x18ee041896d091a 0x17a42a18433167d) (w 0x21bc72a85b3033e 0x2b1c298863b1286 0x2adc293861d16be 0x2bec35987350e6e)) (q (w 0x1d7a30ec48d0b16 0x22f456387d9026e 0x1447508e3105aa 0x220447d87191c9a) (w 0x2ee42ef84cd0a3e 0x67c2f484eb0246 0x90c4378e550b56 0x1ce451987350a4e))))) (q (q (q (q (w 0x7640398c5d0e6e 0xd0c534861d136a 0x1acc0b88a4f0b16 0x20c4b6848d15f6) (w 0x3b9c4ee82968a3f 0x20545c38b031746 0x18b433b8257102e 0x2bd4219844f15d6)) (q (w 0x37ac45e463b951e 0x1f641c2863b1942 0x28cc2938db7077a 0x2b8439b8ab70e72) (w 0x26d40ec8c5d0e6a 0x20c4b680690c3a 0x1cc28f894305ca 0x293c2c5834314d2))) (q (q (w 0x123457d86b302e2 0x18847b18ee685cb 0x1f742d98b87161a 0x43c2e28c2b0fbe) (w 0x7641728ac70a62 0x28cc570861d136a 0x1ce439a8ab714d2 0x2bec39b85270686)) (q (w 0x293c041896d00e6 0x1e4c246858b02e2 0x20e0b88a4f18b2 0x2c3a0b8c5db1d05) (w 0x240447b884d1746 0x5d42e785b085cb 0xef63a08ab6870b 0x1f22246c3c71369)))) (q (q (q (w 0x894458451f8bde 0x20c3c88ad48b63 0x20c0008afc8b8b 0x18863c68ad48c3b) (w 0x3d6a31dcafd0c3a 0x3de2324c115044a 0x293c62c865f8c3a 0x318477346718c76)) (q (w 0x28cc08a830915fe 0x17bc1ad873912da 0x2854338861d15aa 0x187456a8c1b0c76) (w 0x2db230ec63b0e3a 0x1f9c3df8151048a 0x45457f87c9114e 0x37a2122c3090a62))) (q (q (w 0xd6c534467188b6 0x18ec32f86168d2f 0x133c06c46178c3a 0x187634f845e899f) (w 0x1886563827d0c41 0x188419186170779 0xc8c123867f15d6 0x2bf2123ca150d22)) (q (w 0x14d477a43238e72 0xef62a485430a66 0x288a016c02d0645 0x5242cb83e10e72) (w 0xbea191c4610a7a 0x1ce456242fb87c2 0x1e2417d8ac68c43 0x18863a4862085f7)))))) (q (q (q (q (q (w 0x188231dccc913b1 0x16cc31d8c1311fe 0x2ae4204868d0a92 0xc8c1f08a231b86) (w 0x2ecc1a78ac48647 0x29641918b5111f2 0xbee1f08a2305f6 0xc8e0a7859502a9)) (q (w 0x134615484d10ddd 0x2c445868c710651 0x188634a8d948b2b 0x303a31dc0111a2d) (w 0x22b410b465f812e 0x1d6420d84230536 0x14ac05c429b8d56 0x43c2ab40b9860e))) (q (q (w 0x25c31d8a308847 0x28c4362865f1432 0x378c32d463b812e 0x197e397872b0656) (w 0x3b4a154c2a919ed 0x1a465128b790af2 0x1aa604b8f171461 0x289235ec06708ed)) (q (w 0x30544bb46c58c4e 0x1b8c1f186f1050e 0x1e0c3948a330f02 0x265c1e3810d1aba) (w 0x1b142f48607145e 0x23dc42687e7121a 0x1aa451287491202 0x25c518863b142e)))) (q (q (q (w 0x1aa604b8a3111e2 0x25c518860111e1 0x1cec61246c5944a 0x289404b8a31053a) (w 0x23fc60984771a2e 0x249c03586c50e92 0x1aa427c852d1dc6 0x25c5188a25143e)) (q (w 0xa7604b8a310592 0x25c51880d31501 0x3d1a069c8a9053a 0xb261de829d8222) (w 0x240447c87e716a2 0x3d1426a83bf0e92 0x18ec50b8a251456 0x22a450f80d30b66))) (q (q (w 0x345c04b8a311442 0x345a1dfc0971462 0x28c406983bf0bb2 0x345a069ca25012e) (w 0x28c4069894f0d22 0x25c5188d15012e 0x4b468085f8812f 0x13bc02a40d3811a)) (q (w 0xefe255845080ab 0x2fda1cac395012d 0x1d22277cc531cba 0x74c54a421f843e) (w 0x2aec3398689157a 0xe6468d8c1d0e76 0x1cec07441d393ae 0x2e1c47c874903a6))))) (q (q (q (q (w 0x28fc3a3837d1616 0x39fc48040e98022 0x281439d8abb1766 0x74e0088a3f0612) (w 0x121c13686631579 0x19cc2cb87210862 0x14b43d1805d0cde 0x24d40a8874910de)) (q (w 0x1f9447b81ff130a 0x2c445e081d103ae 0x3b040868c471096 0x1b943718b35134a) (w 0x275c5b887751576 0xebc0088a3f0e8e 0xc0c1ab895d07e6 0x2af231dc1d301d2))) (q (q (w 0x19bc33987210dfa 0x2c940888d7a8cc7 0x30644268b51041a 0x198c3a4890111f2) (w 0x145477284d5157e 0x16cc2e685dd01fa 0x4451f8aa70c76 0xd5c4ae83f3075e)) (q (w 0x1cf40e980e90606 0x3f639f809681d3 0x296455c8ac701d2 0x3c143c7878d0f06) (w 0x74e17d8aa681d3 0x297217dc56d1965 0x4544ab463b8f12 0x4bc42c46639df6)))) (q (q (q (w 0x1a461888e888ce7 0x1aa600e87870c2d 0x25a362c5bd1a4d 0x185c55b46c98e72) (w 0x1ca63c3871d958e 0xc2439b84711a49 0xd0c525474d8a9a 0x1d36364874d0ebf)) (q (w 0x77c3d1c5cf1b5d 0x26c42f480a90c4a 0x2efc1848b91048a 0x1b243a683431496) (w 0x28442c5835b12d2 0x1d7a0efcaa106b2 0x28442e58ab30502 0x1d3639a8add06b2))) (q (q (w 0x59c63c8be119f9 0x27740cc816502c6 0x20fc5d188c90f7a 0x7444638837107a) (w 0x2acc3a8838f1c76 0x12742eb8afb1362 0x1d346d784ad196a 0x2a1c576862d0cee)) (q (w 0x2b7410381790b16 0x16cc1ac8a110e6a 0x113c1a18de88e9b 0x162c1ac86a31d72) (w 0x18ac30082748fb3 0x1e8a13ac1790c4a 0x9d43a6898d0bbe 0x2b0c0bc87d915ce))))))) (q (q (q (q (q (q (w 0x2a84364858b03be 0x37920efc35b12d2 0x1a417542758e66 0x1d3608a8d2685d7) (w 0x77c13ac27515a1 0x1d362de874c83bf 0x39c44d28cfb1269 0x20fc58887e51d82)) (q (w 0x1cec7668b6d106e 0x24d23d1c01d13ae 0x40c4d2805d0c1e 0x53c62381551ce2) (w 0x261441f81e50fca 0xfb460e83a70632 0x275c3d1837d07e2 0x286c00e8d210612))) (q (q (w 0x1acc30987870e3a 0x7a2307c34306b2 0x11c438e41e9844a 0x1cdc3078aa70f0e) (w 0xbaa307c6c903be 0x1b0c1488d451a0a 0x3cc46ea836b04a6 0x81c33b8e8b190e)) (q (w 0x377c148c2250612 0x3c8a175cc7307be 0xbaa3d1c3091baa 0x398c1a187350e66) (w 0xd641a183530e66 0xd64307873318de 0x1ccc72942eb8d92 0xf54370885a8c1f)))) (q (q (q (w 0x3b623ffc3ef166a 0x30f474f480787e2 0xbac307480d9d9e 0x183e39a896085d7) (w 0x2ffa41ac73712b5 0x2f4a175c35b05d6 0x2f2416a8eaf0c66 0x1744a28723071e)) (q (w 0x2f5c44085df099a 0x18c40cf84eb1772 0xc24293862b0b56 0x20c3a8860f12b6) (w 0x1acc4ad89ed0a62 0x183e4ae8e55129a 0x2f5c319c4cd19bd 0x254430781790fb2))) (q (q (w 0x18ac2d586b30686 0xd6439b8e550a4e 0x1d1c4af89591676 0x154426389648c1f) (w 0x224c0548b0d1d4a 0x14c4651854318d2 0x3a9242cc62b0b66 0x1acc0bc87d90c66)) (q (w 0x18ce72a85ab0a4e 0x18ac2eb88591479 0x142c0c38c0c90b3 0x1740eb8eef147a) (w 0x31a4390848b1b4e 0x2a427884eb1332 0x18cc63188591d4a 0x395431585e90b56))))) (q (q (q (q (w 0xf7c5208f8d0a4e 0x183c1a186b3062a 0x1b240ef82eb06b6 0x13c439a8c0c830f) (w 0x17a43598ca3178e 0x149c31585ab0b66 0x3bc408a8e550b16 0x3b3a285c7470e6e)) (q (w 0x24cc4c181e110a2 0x1c8c02e83071946 0x131c26680831102 0x142c65a85d70bbe) (w 0x17a418486b3022a 0x149c31585b31caa 0x39241bd450b8b16 0x20fc49a87bd03c2))) (q (q (w 0xfbc18383f11a36 0x2614391838f1d9e 0x32d42ef84cd0106 0x149c31585b30d66) (w 0x3caa319c9d70b16 0x17442589350fca 0x122c0868ec1060e 0x13c427589a50e42)) (q (w 0x142c3198db50152 0x18ac2d583090d66 0x142e72a858b0a4e 0x67c66f84cd077d) (w 0x5e439a87d90e6e 0x395431585ab0a16 0xefe359858b0a4e 0x2b2414883531595)))) (q (q (q (w 0x142e50383df0e6a 0x3754319c7351591 0x281c18482250656 0x279c7734851822a) (w 0x2b246f485310866 0x1cdc39a8eb91552 0x142c55c88511596 0x142e50383090d66)) (q (w 0x200447780df0f59 0xc1c29580b91aae 0x544034893703de 0x261c2298b1b087a) (w 0x269c56a8e750882 0x4545fd801d0a62 0x15ec2c38ab91552 0xefc5668a070a16))) (q (q (w 0xd0c09581870612 0xbac30783df06b2 0x2e61ad86c903be 0x2a4c54a8359088d) (w 0x2f3206fc5830aee 0x2e454b8359088e 0x77c1ad82eb0c1e 0x7844c041878d92)) (q (w 0x24c44f78cc5029a 0x2d7c29685f10206 0x3b044d08cbf093a 0x20dc41f8b110fca) (w 0x1cd46608a991dce 0xd645008187152a 0x77c307830901be 0x2e454b835b0d92)))))) (q (q (q (q (q (w 0x81c71d40df85d6 0x77e7ba871a830f 0x2e406f83431475 0x37e3c38ab88173) (w 0x1c639180710e35 0x2db20f4c30903d1 0x44442687bf0726 0x37e448083c1020e)) (q (w 0xbae1128749043e 0x1f5a1c2c6030709 0xaec37b82290d76 0x5e46d742bb878a) (w 0x2b0c2ba82e9196a 0x35a43c68ad108e2 0xefe05c8aa115f2 0xca41b482b50769))) (q (q (w 0x13cc0e343b58656 0xce404b41c78396 0x111e26686ee8883 0x13ce34f844f1bd5) (w 0x149c0bc87090e41 0x275469e85e68a17 0x133438f460f8c0a 0x395c3158709001e)) (q (w 0xccc1e883ef165a 0x1aee293857509e6 0x18ac00882a7088d 0x149c2ba86ab0d76) (w 0x1c7c6608708854f 0x15d4279850b054e 0x177c00742a78a4e 0x331466084478c56)))) (q (q (q (w 0x2e5c468887e8a17 0x1a474f47d795c2 0x142c1d683f29003 0x4415385270aea) (w 0x183a153c6bb0672 0x183e24c84a30896 0x1f9c3c1815112d9 0x19bc02e87491202)) (q (w 0x15840078deb067a 0x18a444f86010206 0x341538d1b0482 0xd04279833f0012) (w 0x149c2ba850b0c1e 0xbf474a42a78022 0x183e3c1871c8a17 0xcf235dc011054e))) (q (q (w 0x163403f88810c3a 0xcf620e84990012 0x3a1a20ec0110c1d 0x1aee35d861d8bae) (w 0x117c015869f1101 0x3c2e58ef70a96 0x10842c080090a4e 0x113622682728057)) (q (w 0x18a222fc7831369 0x113400485271c32 0x11362c084210056 0x30c40a9896f123d) (w 0x24043f3845f021e 0x3a466c805d0e92 0x19bc03f80a90022 0x11346f58a37090a))))) (q (q (q (q (w 0x16040b884210056 0x16ac315402b8a4e 0xac20e407f8c52 0xae1df82a70d76) (w 0x48a0b8c6ab1c99 0x108600882a78f06 0x1e0c4da8d871321 0x19bc3a489010fce)) (q (w 0x160429380110906 0x27cc04b444d9b22 0x1d1450a8aeb15c2 0xecc35b869f0f06) (w 0x13ac2268403083e 0x4431480a909e2 0x107421085810a4e 0x10861a0896c883f))) (q (q (w 0x1fc20f80110f06 0x3a420e85810a4e 0x1004241441f877e 0x113609f81370f8e) (w 0x5400c83ff0905 0x5e42268e5708a2 0x6e4044444d8aea 0x15d45e5848b0956)) (q (w 0x1fc255445f8026 0xd0422f844b090b 0x15d4293833f089a 0x117e0dc8484889b) (w 0x112c0818e570955 0x2244798c990352 0x2fdc48087e708be 0x26e44c989e311da)))) (q (q (q (w 0x32fc00b80130682 0x114222fc4310aea 0x15d409b8ca11cae 0x36fc596801488a3) (w 0x3632242c575027e 0x1146242801108a2 0x34d4242c6011d09 0x117a275c1790956)) (q (w 0x113435586b70d3e 0x2e420f845109d6 0x107e01583bf0a4e 0x3442226c69f16d5) (w 0x15d46db44518022 0x346c3738c6a88bf 0x12641e6861507a2 0x27843eb8a1489d7))) (q (q (w 0x1c7c36787830c9e 0x441208e310cca 0xcdc10d8ca10866 0x15d42758339012e) (w 0x117c24d81370a4e 0x90619f84510c9e 0x15d42d3801119d5 0x4fc09b849a8673)) (q (w 0x4fe22882410672 0x1072120c30701b5 0xac20f813f0c3a 0x44674402b877e) (w 0x1e3454b402b8056 0xbd460e413f8056 0x346c1cb8ce285eb 0x1d1438e433985e6)))))))) (q (q (q (q (q (q (w 0xb6016896c883b 0xac20fc78d1cd1 0x2aa2228c0970e7e 0x281c6b68ac91e02) (w 0x13ae23880e888bf 0xac22fc78d08bd 0x1cf422885b30e76 0xefc30a86e50eea)) (q (w 0xf440938c1d067e 0x16cc5c4461d8056 0x2aa43a48eff11f2 0x281c56482070e7a) (w 0xcfc39d89e10f1a 0x2ae235dc02b08a2 0x363c27546e788e2 0x1dd41f9869f0e22))) (q (q (w 0x1cec39e845e8e23 0x1aec38885b3067e 0x4fc30e84510056 0x1cf4554445f877e) (w 0x1efc103831e8c3b 0x238465346bb9202 0x25d431681e507f6 0x1aec50689fd1416)) (q (w 0x1f9c3df8b031746 0x1d2448088f911ee 0x281c35d874887f7 0xdf44f08d7107f6) (w 0xfee60e82ad074e 0x8ec334844f09d5 0x30741fd869f0dfe 0xfec1a0885687f7)))) (q (q (q (w 0xefc22f813f0056 0x49c19f873b08a2 0x1e2451a41278056 0xfee19a8568827f) (w 0x3a22fc57705d1 0x20c56a4427884e 0x13b62768d408d77 0x296a388c01d1571)) (q (w 0x1e6c52747c78f12 0x1ccc1a38a411496 0x214661385448faf 0x90c399879d00e5) (w 0x309c5f988508f3b 0x1e743eb48519486 0xd1c5258359146a 0x1f5e291862a8f3b))) (q (q (w 0x293a42bc5e10ee9 0x1ccc64448598e66 0xd0c4a9485b9496 0x1ccc041485d8692) (w 0x2a52440c78510c3 0x2aec553889f87c2 0xf8452a48a99a42 0x2a82456ca5d14ae)) (q (w 0x284456e809707c2 0x120c2f48b829163 0x24fc2d985290c46 0x1f945cd8d070a86) (w 0x20dc41f8403161a 0xd244b4831f0f62 0x2acc56e82070a62 0x29941c4858b0d46))))) (q (q (q (q (w 0x1ccc04180970686 0x2b0c22784e68a53 0x22c4351858b0a52 0x1ce439b8a111566) (w 0x216c3ce87351102 0x262213ac27509cf 0x2b82294c98107c2 0x1e4413a462387c2)) (q (w 0x1e7661f8ee68f23 0x2b52458cdc3012d 0x1cdc55448c78e66 0xd0c3c98a5a91b3) (w 0x216c27382750f22 0xbfc05e884284eb 0x139e3c486ba85ff 0x1e4652d8789118d))) (q (q (w 0x139a42dca410686 0x145460648c78e66 0x2a9a46dcd410932 0x1e2445648e19522) (w 0x227e44f8aba91e3 0x23c2276c4ed11b5 0x1ce404b87370e6a 0x111a47dc34311b7)) (q (w 0x13a42798143070a 0x2400585270b16 0x177c2e7800e8287 0x9d40a188fa888f) (w 0x3cea0a1c3350692 0x24ac2e388fb8a62 0x1e244bd885d18c6 0x13cc03e8b2b0686)))) (q (q (q (w 0x50c46d85270b16 0x9d434e87370686 0x79c600407d8206 0xc7418f88c9107e) (w 0x50e2e38207071e 0x1c2c1af83e10171 0x18d20f3c0970486 0x1454223431d8a4e)) (q (w 0x50c1d8862512f2 0xc7451d8c271c22 0x37a427681e702ae 0x290c51e8739012e) (w 0x1a7439b873500fa 0x1d74121800904ea 0xd1c70e400990c2 0x2439980830686))) (q (q (w 0x27e41ac813e80fb 0x24399808300fa 0xd3c0f389f88013 0x4fc041407d86b2) (w 0x28f4399807d027f 0x290c42d82750e6e 0x14541d841e78e6a 0xc7409486711c22)) (q (w 0x55c6e080590802 0x27040f3835d0b1e 0x216c00482750d3a 0x16472a845a82af) (w 0x22cc5d88ca283cf 0xc762f481031182 0xc74099807f0c21 0x16422d852703ce)))))) (q (q (q (w 0x22cc1f088ae8267 0x4dc22788911116 0x199c02c86fd0266 0x1cdc39a874f0cd6) (w 0x1a7439c80970012 0x2619a834704ea 0x22a202cc8f11c39 0x27ea099c09708e2)) (q (w 0x240ab4137915a 0xf844d0400990b6 0x79e3c4808282af 0x1cdc39a8133026e) (w 0xd0c42d8739012e 0x16dc5314133868e 0x150c2a88c350f5e 0x1f945cd8433087a))) (q (q (w 0x20dc41f8273161a 0x1ec418f84030822 0x81c2988751196e 0x9ce558862a826f) (w 0x298409b838f12f6 0x295c63189fb14a2 0x149c6fe80970f12 0x1ccc04187350e6e)) (q (w 0x1cd431d82750b16 0x1ce409987330106 0x4ce1a3834310b6 0x26a409bc1571329) (w 0x20c2d3805882af 0x1cd409985770e66 0x1ce404b87370012 0x261a3834310b6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,1135033563357323369),(2,9150409306713055330424),(3,1805979735667294212),(4,9187518980833036124185),(7,119860593524869),(8,139103321989303),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,16979255381),(20,515044718680813029445344657553),(21,8301904128510815764552),(22,138550612819992),(23,8117540287059971874949),(24,990895282651873413),(25,72846562295392469364818062),(36,4612172453921891459101),(39,127558852092039),(42,126457260597391),(45,1071984270166638769),(49,139104865665144),(56,72846488539945769561882798),(57,1135044010395533352),(58,138555109081153),(59,8892371098750474723463),(62,616566984466014109461270667318),(63,123709756735696),(65,138555177050236),(70,1139534415212847257),(71,7822320286348798533641),(72,954862087519273109),(74,4683326650489069047411050351887272877389692945),(75,1474612),(77,9150598493085333971064),(78,9297807599670575439881),(81,72845898136035275568423069),(82,8855419053362740609158),(84,1013428677307343007),(85,117277168147358637894205444),(87,1085494519158849702),(90,1085491219952902297),(92,136902150586440),(95,8523359642336978264207),(100,131402243891334),(105,42041399458570964633667109215249047616),(107,250085953045711798476992749576),(111,123159664631894),(113,2654550175237601619135848983813537964417168734711540162564),(114,93098061459255695694430212),(115,6641530511650326749316),(116,14362288214),(117,1013429776953188485),(120,103064763508823717417771046),(124,3210012724991399206937),(125,13208364209366676987945),(126,2072628),(127,10939588632),(128,15385147564608570695757),(130,14647012049144898576388),(140,119998505593084561550729220),(142,1013430326641549469),(145,1135026966690889852),(146,212945636025492529259076435972),(147,9334921796638550655048),(149,1491011),(155,60452489798364497311080478),(156,1040435979809448071),(157,56830784941256282784241600118980493334),(159,9298280533164773785654),(160,6715326495144419672197),(161,309515538334565630801816657949),(162,89464237222577361335427080),(163,963870386419851397),(171,68916151172354951300423710),(175,8301994186211859808392),(180,10404368998033204142103),(182,389329884951174371177438964367626783047694),(184,8892393618949245837488),(188,123709488226505),(189,66195809909387146512580765),(193,8412616123651780976745),(194,16979877972),(195,11363757354887399415837),(197,1040455223477985487),(200,1387164214258737193),(202,1013431976647590045),(207,574473095154568256077478568134),(208,549711874340248885204465402004),(210,9297861642865567080473),(212,10330361345906179227665),(213,27808503967451400672452633),(216,7379562412979373547584),(219,232751467765222564116929134614),(220,1013428677844263057),(221,1013431976446304413),(222,8301967182756440096913),(224,1085494517682479280),(227,932349587141902486),(233,64685353223780759960363033),(234,31133049971391629963239446),(239,596758434119235757447298023598),(243,138555177050177),(244,31133566345106709893292054),(248,421967749017621098016838501415330152333316),(249,548888),(250,1040449724912951449),(251,67103352950414751847989380),(252,1085491220154351761),(253,31133049917338539434254358),(257,13909308957866978517030),(263,10773348923201055662084),(264,4888617854601231531188527614386326),(266,8707908163811694452869),(267,810742502202318980),(268,107598382910852910686052425),(271,4464580474287509905446),(277,31132533327436932286980103),(278,10846928735012546469894),(279,10847144907794660253702),(280,10847144912193109417990),(284,1044962121572753543),(287,819750800968704134),(288,8892267498363100971144),(290,28412966877248819520938009),(291,1134999473396588649),(302,72846340961465389056073890),(309,1049453073729200270),(313,68010047283624718680432704),(314,136905305677878),(315,1806001728584532012),(317,732891939054826197901163962393),(318,8892371100951109099721),(320,3800484189479467655209),(321,14647106643980540108804),(323,8892402629996791210129),(324,102266259734690),(328,277329702366310821784260517913),(330,1878101112252096594),(331,3991977687542609296293890848427492571015880708),(333,596756620619803342067488686233),(334,1261048031529345031),(336,3991983132392807325053001755931206494487461892),(338,8855504633850288939198),(339,1135026966690889849),(340,130302598029444),(343,8892393607403165769904),(345,67102467042792163320004632),(347,968380035039019167),(349,1052357243690878499665100554287),(350,1573027),(352,126941269622481847775969294),(355,1121523314164293729),(356,6896712543703496560642098813394969),(358,8302007724501015715990),(363,2190757759251323293913484578168873),(366,1261043631738003478),(367,1085495069048758447),(368,14610298719827592028177),(370,113945095885355379520225302),(371,1080969473349263401),(372,1139534415481471191),(373,2454434036766052258443254263259161),(374,869296994543542434),(378,5132046379694072084993725611253896),(381,123709756727509),(383,72845455409656312242610321),(389,1013430876867526857),(393,262474118076966323544475885574),(401,123622995624126564679286809),(407,139102448812116),(412,596753596976872535763031662740),(414,72846082630497610763542661),(418,89464311009554755215458329),(424,1085495618804056136),(425,9187518998432269648040),(426,31133049971391631775309849),(436,1396149423549374486),(437,31435871794156094114668585),(438,257522661737839316826474324009),(440,1270082716897075218),(441,124826092160020613624643610),(442,7084410015749225414812),(444,9335065929424383320257),(447,3837215523849770311697),(450,123709756268701),(456,1950114167680049193),(457,51509734935509093791522631834990166022),(458,869298643609600052),(459,869298643609600157),(462,26296830048980065459666969),(466,267426484283635804529978843172),(469,1040432130981879958),(470,1135011022027219100),(473,76171219038349435975893189),(474,51510100117918976274520047852777078806),(475,292764215905869849),(478,102762605791365006472323078),(479,131954348261448),(485,1044962121572868231),(487,1139516821147476115),(492,262472003526832780652107153414),(493,105565935476894),(494,123622995561076170835623961),(496,454910296507981865),(497,1139543210634780829),(498,1135013219238117430),(499,139102985756733),(500,999920078253678749),(501,15385052987366054633508),(506,80273342496835),(508,4464621029224144510998),(509,972895730301067431),(510,26297162171439285639913479),(511,887298196832829572),(515,13134590742770001485897),(521,11953868503918762827785),(522,562164084249966782458080325710832329916441),(523,11953940565911451246596),(526,138552827879548),(527,16913268857),(528,1135013221251383320),(529,12617996332615759814681),(531,1031444175261311109),(532,1026937276964864197),(533,954875284611965060),(534,959378884239335556),(535,1026937276696404100),(536,1026937276964839556),(542,1261055727171215367),(543,262474421489161483201370275844),(544,12953509940),(546,403595656811166602008797437958),(547,1013431426018943109),(548,465523892287816603229916375061739807645702),(550,1085494517279514710),(552,7121267437711665987636),(553,1261030437330010117),(555,12138453053641413378118),(556,1966243),(558,1035941177416278150),(559,1139547610023682263),(561,1134975280113696792),(562,108206203155103788065808425),(563,132506654990537),(566,886464203882927368394676707396),(568,2072663),(573,126034354081518715711144013),(575,66498890031626076663390340),(578,8892344074405139898569),(582,1134993975837974583),(586,11437445226701668032543),(587,15053020595190753755202),(589,923326993851793540),(590,1013428677844246687),(591,1540282755446136851),(592,932334193106534532),(594,623989790068521253647528067228),(595,986377388634980484),(596,1035947774888738918),(597,119860593524899),(600,307041169819187842248950194204),(606,107598235323386772811522116),(607,1207024624592855044),(613,116561655931021),(615,8154397742013869072526),(616,138554371768461),(620,108211478896886720404004943),(622,1139537162984693865),(623,13208332683068297371689),(624,402911604467305548626650698080924291088388),(626,62568921720526025079791752),(627,138555175993409),(628,1085494517682479270),(629,16980295801),(631,36573806351875132920946713),(633,72846304000439192561197189),(642,13134550210374361653293),(644,99135754491495030840434713),(645,8892375591354986143917),(646,12396716470724299653136),(647,122407871739043814562168848),(655,29319661228448992318504982),(660,68916151118271621449981980),(669,8892344072205713514641),(679,767592950577297070781524009010),(687,1139534415212945609),(697,1387137825644027909),(708,138555110064240),(712,977365239832690760),(713,9150634525732254580777),(714,15237402456538739040278),(717,92367298945064),(718,186923352809557),(721,1040449724912705683),(723,1040450275608436886),(724,391858251249270815),(728,33249260523575288963399721),(730,136905304703076),(732,1121520017039032473),(733,13134545706772720951337),(738,138555176222833),(740,9298172442373052661881),(744,9335169515514951745656),(745,999919528094982301),(753,31435023117833409923325960),(754,1139543210634739869),(757,14610298741271156064322),(758,106114683756605),(760,981897982156275784),(764,9335065932723052347456),(766,136354475212865),(775,138552828133497),(778,869299743725289634),(779,138546787311701),(782,139103254085716),(784,99136381680793537099407385),(785,76170738909512337499529257),(791,1387144423049437213),(793,136904230862944),(796,12544240888116390019109),(803,107599010140684363212816420),(804,17614360279953616567925543626128826393),(808,1013430327178862751),(811,1085495069048692902),(814,1022571721747150195295640870967),(815,7261870228034970504538159386648614),(817,2150183032292206961375767593132057),(818,1085493418036633776),(822,1387177408398270493),(825,1040450275608043655),(828,136347495702615),(833,864777999537676313),(835,1080989268317118505),(840,262463237633895815541051154436),(841,169337474703413),(843,1135044005563695168),(852,6510272597),(855,626470505776470883335402676381),(856,9150598491985956544632),(858,16107700349),(861,138555176222816),(862,99135754491495030840303621),(863,13023815693936053395461),(864,1387177408666705956),(866,563003285574426646),(868,2039860),(869,13134568225872583925796),(870,16644964449),(873,10404391531424638009371),(874,11363757328498919055401),(877,13429788193594314162220),(883,139103255052384),(886,1080994217999302828),(887,1135037413527748780),(893,13503521126143398363182),(898,131957436235950),(899,124830151204843860328374297),(900,131407076245678),(902,1387164214124494853),(904,1139533865389129813),(910,138552828133500),(914,8117414155484079988869),(916,138552828133473),(920,1927607717301207090),(933,11363649245956354228265),(934,4612122915425703354393),(937,1022569606016082725675769102377),(938,30225949719762040749342724),(939,1040455223679312073),(940,1085493418036633764),(941,14905446627756126617644),(943,1121528261563514934),(945,7221379655909367276171702131302441),(950,32039670540121858879045636),(952,37480832969660160073408558),(953,2213847999418753818632),(956,74962293160179210921418872),(957,1540281106178498585),(968,136904231616608),(971,1013428677710029001),(972,105564056035449),(974,30527332525343723378384904),(976,1085494519158989007),(977,3800484176835083935785),(978,131957302001805),(980,510088727061914897865130557584),(981,1265559329550417942),(982,1769950938648330244),(983,1787965337157812228),(985,124824173590529663033212935),(986,1823994134176776196),(987,1842008532686258180),(988,2150158270771006118234128973406212),(989,3210116313280386695193),(990,3514653),(991,3547445),(992,15237379927543069720595),(993,1116993323170463808),(994,15384953880132746133523),(995,123158188236896),(996,28412966863738020437475350),(999,3481873),(1000,3800421137435417001991),(1001,1751958533056086060),(1002,16913006713),(1003,1013430876934611089),(1004,9187519003930767466689),(1005,3800421132487614603289),(1008,3449113),(1010,3514649),(1011,3547417),(1014,3318043),(1015,11363757359288130379812),(1017,3416349),(1019,139104864895060),(1020,3547421),(1021,136352327770232),(1022,3514655),(1023,596757225119624645330263621791),(1024,1261030437598470161),(1027,5111763977345377460464585245212829),(1028,1121520016703283359),(1030,37780887443024900887027720),(1032,3252519),(1036,7084252354570109820981),(1037,89464975227449398050234376),(1038,3547433),(1039,125732343802867218601263118),(1040,107598198429891477224464425),(1041,1783483730447679532),(1042,614091105568179117805731045469),(1043,1819512527466643500),(1044,1842030525603495980),(1045,626464155263061719433565732917),(1046,6936836650514047669483581284073476),(1047,64986515109848999223640223),(1048,2271892347914856037619194541916176),(1049,218259904036963),(1050,136899398893592),(1052,26297162157928486757777430),(1053,3449141),(1056,1026930671908069381),(1057,7674638263315883761806),(1059,3449143),(1062,3547447),(1063,1878068121400131634),(1064,7221379687042859964890012430540854),(1065,307041168638452088749129302044),(1066,119688268305299409180672066),(1067,1139540463197847709),(1068,136901412487222),(1069,136904230830134),(1070,136901479104536),(1071,12986944727088527310875),(1072,16711950460),(1073,3252549),(1075,123709958062285),(1076,9335047902374241239068),(1077,1013431976714690705),(1078,139098422280216),(1079,1085491220020134033),(1080,15385147561308760498229),(1081,34155991655680763643478033),(1082,74962293160183062567575672),(1083,7674768869354344947848),(1085,3481929),(1086,8892253978219175354504),(1087,13208413748962578186278),(1088,16711950449),(1089,1945622115810689074),(1090,14610298737421724516418),(1091,1139516821348941981),(1092,80273342496875),(1094,1040453574210543817),(1096,1026900988382969956),(1098,229263006146642),(1099,3449173),(1101,3800421139085892550678),(1103,68916667825264620825124905),(1106,3514711),(1109,123153624596532),(1110,68916594038346598693904425),(1111,900800198816596040),(1112,794676),(1113,954843394345042004),(1115,3514721),(1116,864771401797632064),(1118,1134987379439861884),(1119,131951194325124),(1120,963850593599782998),(1122,15385052987366054699085),(1123,16710893633),(1124,3481957),(1125,15385039467770274086965),(1127,93997782959226897801060393),(1129,3481959),(1130,257515709381291294091886379016),(1132,136904230830164),(1134,6896712543703828633564471602970649),(1136,1121513969188003924),(1138,819735405523927094),(1139,1085491220154228889),(1140,1035908187637710950),(1141,1860053722890649650),(1142,684627416702812184),(1143,1008886589873487968),(1145,657604719426961424),(1146,10330568534580795875353),(1149,27808503967427209403219985),(1153,1026930677478531177),(1154,6247244621162532862840330510188548),(1155,6247244621162532862840330510475270),(1156,74961702841846459052318840),(1158,3383679),(1159,1117012568181407864),(1165,8892371098751414640836),(1166,1067476821644902605),(1168,6896712543703496560642099014533145),(1169,1531279404348096585),(1175,8892402627798036652237),(1182,1531292598890307652),(1188,999917328065290399),(1194,71938724074897649618436255),(1203,12544348975607361216585),(1208,9335137996365679403184),(1209,864771401797632125),(1214,7181353014),(1215,544992733543440434),(1230,9335137992515777699993),(1231,711649014467035166),(1238,1080990367828746281),(1239,8892375592454497632431),(1243,1085491220020125897),(1245,1085491220020134093),(1246,1116972980930379873),(1247,1139543211977146573),(1249,864771401797632121),(1251,103669226418631032005124134),(1252,93393320049403090404974596),(1253,124825465155388385798840342),(1254,544994935452770340),(1256,1026913082138239049),(1260,99135643833552435346219033),(1262,107598235323386772274356229),(1263,16979877940),(1268,119687567270473414545522717),(1269,1035937876733272169),(1270,1139528367697231896),(1271,900803498021822473),(1273,4464575992129231691817),(1275,14647043593583743614985),(1279,119998505593084561550655492),(1287,1261048032200433681),(1299,8191322748762079879322),(1308,886458763716739102561779728391),(1316,139103254118496),(1321,487301963811353673864738312059618219671556),(1334,8412616104406569263134),(1335,9335065931620386021460),(1336,1080989268317249641),(1338,8412616117600708796470),(1340,1139543211641413805),(1341,999920078253678751),(1342,8892344075504718643407),(1343,586853704731496090487578239174),(1345,812155769086766438446113415176),(1346,9298185943824139755625),(1348,3210012724991399206943),(1350,1116972980930379896),(1359,6004321182859828938078344638955526),(1368,8302030241949530955840),(1376,1387137825308483613),(1383,5030587289350263811487800436637816),(1389,1013427027301343385),(1394,2150098843603716459575852614696964),(1399,89464680084040120937947153),(1401,1261030437330010119),(1403,102770058298488782059905053),(1407,1540282755446382614),(1408,99135717629532080812924953),(1409,3416421),(1410,1860038328989564950),(1411,28412966809682178847457288),(1412,591766774650192435390859231254),(1413,169328817659957),(1414,3383639),(1416,3383607),(1417,2547993),(1418,1265545583842967574),(1419,2287643992258695602198),(1420,3456759802112509794809503356636015011421011972),(1423,1540287703517159497),(1424,981897982156013608),(1425,1540282755446104086),(1426,1396149973036736534),(1427,11437373172956055117855),(1428,186923151450197),(1429,116561118470228),(1430,1013428127551529110),(1431,84120693112872),(1432,1720435537103970366),(1433,12147720312),(1434,869299742987010207),(1435,13208364209916567396422),(1436,8006751685094735937600),(1438,31133234447846165530992665),(1440,2531613),(1441,136899465838632),(1443,8486529217774857560160),(1444,977365238222078024),(1445,9335169517714511872120),(1446,170976205807638),(1448,3416405),(1449,188567922065416),(1451,227799103071384261606997467148),(1453,65974992961560),(1454,227806659927749087301925576716),(1455,1121520016703086742),(1456,1035953272043544681),(1457,65894058146376852752597022),(1458,262470492037476332793527459884),(1459,1121476580557750356),(1460,436899747228983366),(1462,169328482099236),(1464,1139543212245614780),(1465,16979525716),(1466,72846082648514208631816216),(1467,262470492037476332793191841836),(1469,138555109081185),(1471,3088693),(1472,107605761608481293115760645),(1474,574473094970082794893887996036),(1475,3416373),(1476,126039851738175487900819497),(1477,1139543211641512124),(1478,2213848007115335213078),(1479,2793781),(1480,391859900516810783),(1481,3136315825087020679204),(1482,30528586917451534510006291),(1483,15385071003414905135145),(1484,31435797993682746101760036),(1485,3514709),(1486,881489780646695507367008419908),(1487,139102448975956),(1488,1013428126947205273),(1489,3383655),(1490,131956428709984),(1491,16107700345),(1492,9335065933273479381197),(1493,136355548954689),(1494,186922681532467),(1495,123158188204128),(1498,131407076188334),(1501,103374594981762691779313686),(1502,9335137996364538290345),(1503,136905304703060),(1504,279253417023799318),(1505,8302034751048260018333),(1506,85838345315539250143535116),(1507,981901280825409620),(1508,37783433354946639397535773),(1509,1013430327178879174),(1511,9335137996365947764900),(1512,8892375605649106927791),(1514,99135754586070623149301765),(1516,1139534415481462938),(1517,13023838211936069525533),(1518,4464580486932766097461),(1519,9335137974922853458065),(1520,2150190453584585897409895756611588),(1522,1540282755445891091),(1523,12617964804669790674951),(1524,12581147876616525348872),(1525,1139531116677685405),(1526,1396149973036736550),(1528,76171219038349435975631020),(1530,186923151433747),(1531,206716307038249),(1532,15369265272),(1533,391859900516835359),(1534,1531277205324840989),(1535,136899399000088),(1537,8412616123095850721344),(1538,106115624206397),(1541,391851654179627039),(1542,76171219038349435975893196),(1545,3514697),(1547,186923151433779),(1548,1697907642758242340),(1549,138551351017569),(1550,1139516821281816738),(1551,1013431976244936861),(1552,8191210155471250104470),(1553,8855464086055177527368),(1556,13134550211474074664996),(1557,3394583760613008416790),(1558,4501446954581060010003),(1559,886458763938104537795170590758),(1561,8191345273908451582099),(1563,76170628674970787597508732),(1564,153940822065177),(1565,123709823844559),(1568,2924873),(1569,12545173125541533229092),(1570,31435797993673398306619428),(1571,247727118711250969),(1575,229254349103172),(1576,756683907134595081),(1577,93695551328666361425813529),(1579,1751936540138848260),(1581,1396146123605008409),(1583,1135044008248049704),(1585,1121513960731312182),(1586,3481897),(1587,257506036793998641153001570312),(1588,819741999438700567),(1590,1396146124611698710),(1594,10367484533577982648346),(1595,89464237222577360865640456),(1596,33551491928950896100589612),(1597,89464237222577360865640473),(1598,8523260544995784310824),(1599,1026930677142986857),(1600,1085498367650930864),(1601,113260906135695),(1603,3800484172986658979881),(1605,31435797926119403896061988),(1606,12618036865012607475737),(1607,124825649627337670324174870),(1608,14905446626656480772125),(1609,1531292598487629853),(1610,8892402627797768069296),(1611,138555109081201),(1613,9298280519416314241093),(1617,423388948346871830),(1618,614091105568215151004958228632),(1620,1139534415615606891),(1621,614073271440201325989157576777),(1623,131951596904472),(1628,139104060407869),(1629,85837127803408787548921885),(1630,1085491220154351823),(1631,1013428677844271263),(1632,1085491219751690447),(1633,1013428677374484637),(1634,1013430327178879133),(1635,136904633712742),(1637,1013428127954034847),(1638,131955623436372),(1640,131951999557662),(1641,36573843389496062011432982),(1642,127558852329543),(1643,1116972980930379901),(1644,138548666638360),(1645,1013431426018943123),(1646,72844901930781153829314717),(1647,72846488539945770031890625),(1648,1135043455338201220),(1650,1022569303526504009374862876676),(1651,138552693170260),(1652,138551887863880),(1654,138550679904310),(1655,8892375604549394137252),(1656,99136086640974748669124625),(1657,8892402627796627103889),(1660,869296994543485073),(1661,5132046386947922168615372374401169),(1663,131953610137654),(1665,8892344050210917417096),(1668,1396146124410314777),(1669,1008886589873487997),(1670,138548666179608),(1671,12544168821175697858569),(1673,8301958167859664355464),(1676,591805464999309062231362437254),(1677,1085473625552068770),(1678,139104864895076),(1679,12618036868861838114889),(1680,1139528367697362984),(1681,4612077878327770497053),(1685,9298185943824139460677),(1686,154487558414404),(1687,3394583752916427022344),(1688,3579051193653321211912),(1689,1878047778421571637),(1691,14647012062339038109700),(1692,188022595969046),(1693,1085491220020011161),(1695,1396149973036507155),(1697,7221379694595104197815076257300541),(1698,1396146124611772457),(1699,1261025489930362899),(1700,2150190453584401461496005454520324),(1701,108202698242201285109932073),(1702,9150589481488032718968),(1703,981897982156210240),(1704,1139547059529613432),(1705,108202919607636519910301769),(1706,11437373169107428777991),(1708,186931808477266),(1709,119996218070693340481052697),(1711,15237433991081979469849),(1712,7969961827575153287318),(1713,14610298722576773791788),(1715,13134590746619634556996),(1716,16913399929),(1717,2150098844510337046311130433110020),(1719,1076480171736342663),(1721,1697904891965734937),(1722,1026940575633997924),(1723,1261030437799796741),(1724,544992731664162824),(1725,841831266974935055394060419076),(1726,869298644079050780),(1727,3088665),(1728,4464580457792821968904),(1729,13134568226422474448964),(1731,1261055726500159513),(1732,4464580488029794443289),(1733,11363649245956488470569),(1735,1071984270166909129),(1736,1085491219550249117),(1737,72846340826363998915141768),(1738,99135754491495030974652441),(1739,1261048030589878297),(1740,80273342496881),(1742,89464348029139843910148101),(1743,1040449725718405270),(1744,15975344272682642743337),(1745,968378385771577503),(1746,1261048030589820950),(1748,1603340298196131908),(1749,8892262985418564313228),(1750,1261061224058265622),(1752,626470504595802700874704461969),(1753,30528587061584316315541529),(1756,7121298993149788831901),(1757,16644571233),(1758,257515709381282286892631638024),(1759,1013430327178879111),(1762,1085473625820594321),(1763,13134563722822712729673),(1764,1040453574143418569),(1765,70126220906306276918108296),(1766,1117009263874203713),(1767,136899465838644),(1768,9150670547930928717944),(1769,136352327729239),(1772,136347764326487),(1773,1400675013140848681),(1774,8032705744873831698109764559454240),(1776,14462706768234515324934),(1779,16913399905),(1780,8560329690579020873862),(1781,8560262142083443769477),(1782,138551350796352),(1783,574473094970082798742581878982),(1784,767589927709886204974876516390),(1785,8892267488468435869836),(1786,26297272838395678129823769),(1787,7895918079571503816727),(1789,107599010100150317097787465),(1791,6247244621162532862840330309050374),(1793,3456759802610970293228846808983953707041439748),(1794,1531279404348022803),(1795,1062184593451192378466970574870),(1796,986407080079646870),(1797,936845489248256133),(1798,9150566960191495512184),(1799,1531279404817883141),(1801,136905305161768),(1802,67102983763327300746215558),(1804,1035950524204638342),(1805,4464580480333884162073),(1807,626466576952128180212448403588),(1808,1085491219751674061),(1809,138549739921448),(1810,1932094823381745732),(1811,99136381775375726545518600),(1812,123709487833241),(1813,8892375604549595537584),(1814,11275083816),(1815,28412966764657727915630614),(1817,12618036865013211799574),(1818,2150098843603716468584700197396484),(1819,136904231419944),(1821,1387177408263913501),(1822,4219219100147671792619265513889928),(1823,1531279404817883209),(1824,12618036868861838041110),(1825,465523892125557326400555437718122614956036),(1826,272378244514564324466885181462),(1827,10810269458237556883522),(1829,170158797070203461017491916287379673071620),(1830,8892393620598513279152),(1831,89464975092337560468619289),(1832,1032518465439133596885661024309),(1835,1013430327178879126),(1837,18858582120),(1838,3088695),(1839,544992731664162838),(1840,74960115971417532077940758),(1842,3579051193653321211926),(1845,8301967182757513912470),(1846,1085491220154261661),(1848,1261061224729354257),(1849,1531277205324726301),(1850,4612068869479248314397),(1851,12545173129390964834357),(1852,9150485859658302169097),(1853,105015575683230),(1856,4138096883630202113681146359382149),(1857,8117540287063193264261),(1858,8892344075504718635209),(1859,1085491220020109513),(1861,3984960646211910934569),(1862,196266852524068),(1863,16979525732),(1864,1085491220154384529),(1865,544992735355396127),(1867,11437481273091007356953),(1868,2924853),(1869,70126220901794978964242566),(1870,10330505459994743455761),(1871,1261023840260202504),(1873,886468435344661454830715985993),(1875,1139540462862344349),(1876,31435871731111196889522201),(1878,118761685901462),(1879,4501446951832616607794),(1880,11437260579116945760281),(1881,123159530414164),(1882,136355549544568),(1883,15385134050509878386741),(1884,1121523315305422983),(1885,1387177409069375541),(1886,9150598491986426708088),(1887,22817710147),(1888,1396146124611641369),(1889,169328817692725),(1890,8892199942722309013666),(1891,9150292209824074612856),(1892,252559716987521837668862312452),(1893,138553499222100),(1894,8412679160296561352741),(1895,1387177408264028189),(1896,1085491219751624863),(1899,206716306792489),(1901,1008926177124515936),(1902,8781695141205104771240),(1904,25692699261630871540932613),(1907,1387164214124494889),(1908,247727118644125721),(1909,1013430876867526809),(1910,131955623403604),(1911,3468379745756368855065),(1912,16980295800),(1913,1387144422915194909),(1914,262470492295739760873408970758),(1916,1013423729102020761),(1917,11437373172956055117849),(1918,1540278906819698713),(1921,4464580470437675524121),(1923,9335137992517186986129),(1927,15237474523479968129046),(1928,262474118076930293647676858374),(1929,6247244621162532862840330309115910),(1932,1139542663026540716),(1933,4464580466589988864008),(1934,1139540463197888669),(1935,10847144917140509089798),(1936,139102583193686),(1937,11437445230550093045801),(1939,1261024939771830280),(1942,238045945315336),(1943,139102583947348),(1945,1085491220154384591),(1946,16980295764),(1947,549700692219197857197899096214),(1951,36573843294899027950485529),(1952,138554573062240),(1953,74961702832839809687953528),(1956,139102583783488),(1958,11437373174605322559513),(1960,12581165904211053289513),(1961,2535563671855448907461402672087084),(1962,105563317837848),(1963,109964048703560),(1967,154485410684981),(1968,68010231796101449700802584),(1971,8892393620597171101872),(1974,15033958525),(1976,68010121075104613750276160),(1981,1540353673946374166),(1982,1531270608053379077),(1991,169876224393224),(1994,72844901921765158481551517),(1997,9335169525954070257737),(2003,1139542660542832745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217402cc73303cd 0x1fc7b0862a8267 0x216c004813283cf 0x1ccc05c813e8013) (w 0x9d4004870b08c2 0x1e24039413390b6 0x28ec04b83e10e66 0x28f40a4807d146a)) (q (w 0x216c13a8a430e6e 0x1ce400487350266 0xd6c399813e80e7 0x216c004807312a2) (w 0x2164039c7870013 0x1c72099c34700fb 0x4fe399873700e6 0x1f400482c707f5))) (q (q (w 0x1a742bd844f0cd6 0x2a92004c13f04ea 0x285455b800907c2 0x1cdc399807315c2) (w 0x4cc39c80970e6a 0x1bf422a86688013 0x170c2db841480e7 0xe740d587dd0402)) (q (w 0x14c4190812b1b4a 0x1f608a801d0c2e 0x81c7738e990c8d 0x10602084488267) (w 0x486090843b0aad 0x12243348d6f0915 0x6ae1ad8a56827f 0x257213ac7330e51)))) (q (q (q (w 0x1ccc35d42c786b6 0xd743998d0c863b 0xec41ac89528763 0xec612183b11686) (w 0x1a3420483090265 0x33045ba81e68267 0x2514662813312d2 0x25644b084090286)) (q (w 0x1ce43ec8735012e 0x241ad894d12be 0x15dc4af41338762 0x257a099c1330afe) (w 0x14840f343fb86b6 0x3b7468c86fd002a 0x251c1c28cdd07aa 0x1a744a2880717f6))) (q (q (w 0x252c4ae89690286 0xc843a3835b16b6 0xec43ae83df0012 0x2e420484610c62) (w 0xfec09987850d92 0x21541de41338e9e 0x4ac5a88eb71066 0xd6c4b041e78642)) (q (w 0x20d2099c1330e6a 0x2aa2099c13306b6 0x4cc18e43fb8e22 0x10064b68f550267) (w 0xcb220ac73906bd 0xc8409583290d22 0x1006399840088b7 0x2e8430380d30c49))))) (q (q (q (q (w 0x34e52d858f1e92 0x373c18482071725 0x1cd452e80091806 0x18dc712448b8a62) (w 0x2f243a58eaf107e 0x16cc558897b071e 0x18ac3018f7089db 0x373c18484ed0c4a)) (q (w 0x24298848b1df2 0x163c39a8a5d0ea2 0x13b639b8a568917 0x38a452c89fb0916) (w 0x296c4cd80d30d76 0xebc00483b9078e 0x34e20081330762 0xc7618e81330f8d))) (q (q (w 0x16c76e827917e1 0x25ec55886248917 0x159c6918a588aa3 0x20dc58883290206) (w 0x17a42a8838f0e96 0x1bf41c889170f02 0x1cdc52b848b0de2 0x18c43c28a650d3a)) (q (w 0x1d742c780d30642 0x231c4fd80090612 0x4cc200831d0762 0xc7639a8a5c81a7) (w 0x1d4409988c701a6 0x1ccc53440d38d92 0x4cc46380d30763 0x4ce3a2809681a7)))) (q (q (q (w 0xc84095838d1c95 0x122e3998dec8803 0x4b46b0455181a6 0x1ccc39b871c8c07) (w 0x15461ad85508c6b 0x2ffa31dc79b0171 0xd4a2a8c0d30aa2 0x1542338c0090642)) (q (w 0x280a069c0d30f2a 0x37aa2a8ca010812 0xb4406c40eb81d6 0x1a4608a8df685a3) (w 0x1360268057027d 0x1aea02bc0150149 0x15a052cad10f0a 0x4fe2ef8cdb0b9e))) (q (q (w 0x15a0e9c1d31575 0x33140dc80578032 0x13e44ec45cf8fae 0x28443428a088e23) (w 0x7452c47298d0e 0x15ec552473994ae 0x15c454a47458e3a 0x15ec55345718b0e)) (q (w 0x2a922b8c5711526 0x311a3a2c7450b0e 0xf84503474f83b6 0x1f1e6458b928f63) (w 0x1f6656e83e11421 0x201e42587e502a1 0x5445cd8e0513ed 0x232c58587df107e)))))) (q (q (q (q (q (w 0x1e72419c3210256 0x3e3c773479d80de 0x21665898da4906b 0x1ec656487b1152d) (w 0x216608688591d81 0xc841ac8eb91bd1 0x19aa42dc6a30012 0xfc788488b84be)) (q (w 0x2c940a88ee7056a 0x229c42687e70f7e 0x155441c838d0706 0x2aa408a85311bea) (w 0xc2455c8acd1592 0x1ccc38e82751153 0x1b2439a8433089e 0x236e327800901a6))) (q (q (w 0x2ae43cf863b14b1 0x29a43ca86ba91e3 0x19c438e491f8e66 0x247c1ac87370e66) (w 0x236c42d46719eda 0x1c1a338c6710e6e 0x2c2c41b8b110a9e 0x4ea2a7c3091bea)) (q (w 0x2274449884d161a 0x153c3b385431946 0x295c52c8531022a 0x34c004830900b2) (w 0x1ccc33880830d46 0xd4a02cc7370d92 0x3ac39b8b851116 0x16422787350eae)))) (q (q (q (w 0x19c435180090642 0x4ee28d805680b3 0x16423088810171 0x37d450240598ce2) (w 0x12dc22443539406 0x16745668b930a86 0x9143a685311aaa 0x20dc5868b110612)) (q (w 0x23c45b6883f1736 0x162c06980090c9e 0x1ccc02c87450af6 0x916364820708c2) (w 0x190c32086d70825 0x315c19588650492 0x17c0328b111192 0x3b9c41a8837107a))) (q (q (w 0x81c18483210256 0x1ccc3a2872b0a72 0x9142b881150d92 0x24069846100b2) (w 0x1b24184851e8827 0x4542c585871552 0x118402c82450ae2 0x1126209800901a6)) (q (w 0x362c41b8b0d1059 0x20d2111c2230802 0x18ec59c440180ca 0x10041118b9503da) (w 0x2abc08a84130892 0x1d1c12285711552 0x34c00483090c9e 0x1643a285870b16))))) (q (q (q (q (w 0x7b636484610e66 0x86c3518cd50aa9 0x88e00480d3022a 0x2c2c10583831e21) (w 0x1efc77d82b50636 0x193c11188a7109a 0x1ccc02c87450612 0x34c0f686c908c2)) (q (w 0x1e1c45441ed8012 0x161c2c580d30c9e 0x1ccc02c87450af6 0x2431886c908c2) (w 0x7b414a88a0848b 0xc8412280470446 0x11e36483150012 0x1d142bd858b11e1))) (q (q (w 0x7b6230873300b2 0xa540a885c30081 0xc5419085430b3a 0x2aa2020cb51022a) (w 0x1f9445280410bde 0xcac3e488451096 0x7b408a8245008e 0x2436483090c9e)) (q (w 0x1d142c3858b01a6 0x106230873300b2 0x1040f685311d65 0x1643a285870b16) (w 0x2aa2020c4610e66 0x15ec2c3858b04ea 0x1d34319404780b2 0x162c0698009008e)))) (q (q (q (w 0x118439980590e8a 0x2952020c1ed0082 0x1e7c25f806b0172 0x1f2c1b8876b0f36) (w 0x7c0038c570fd6 0x66408681070222 0x242c0aa814f178a 0x20fc3df87e50f7a)) (q (w 0x4ac767838f0b82 0x10400483090642 0x11e06981e50d92 0x11a42028d371bb9) (w 0x5540a7854900ce 0x4ac3f28b9b116e 0x2a9406980090642 0x1663998af50082))) (q (q (w 0x2a94069806f18bd 0x34c20f6c7330082 0x3bcc53481ed1936 0x2adc2df8059107e) (w 0x2418481e5008e 0x1b2406980410e66 0x12740dc8bc6808f 0x268c49985771cae)) (q (w 0x55a02ccaa9154e 0x90c44f87b116be 0x9c41b78bed045e 0x203c25f819b02de) (w 0x34dc3d687cd0fd2 0x14cc5e487351082 0x171c73a85490e4e 0x434083811100b2))))))) (q (q (q (q (q (q (w 0x193c40681510206 0xe3c02083210256 0x1ef43f288371622 0x1aec767883f1736) (w 0x1b241848733008e 0x2fb202cc0d30012 0x9c41b780691d92 0x1f343f4816f097e)) (q (w 0x52c69b8199033a 0xc84095810d0222 0x1ef441b8b11071e 0x52e1848ecf107e) (w 0x1bc54c86d10171 0x300c01f82b51d92 0x52c16e832b164a 0x14d40118bc90e6a))) (q (q (w 0x39d42a487270a66 0xc84095864f0b8e 0x1f9441b8b110082 0xc24767883f1736) (w 0x52e06980090d92 0x1bc50183591655 0x10402c814b1526 0x34c39980470d76)) (q (w 0x1ccc60d40478e6e 0x2b841f08a1506b2 0x1ccc55b8041154a 0x1e1c39a87370d92) (w 0x6e409f85ce80b3 0x2e5c40b8aef1262 0x1a1c6118a99040e 0xd6438587351402)))) (q (q (q (w 0x2a5c4c080b90aee 0x1aec02080d30d92 0x138c6ba413f8e66 0x181c24e8cbf0aca) (w 0x52e081810d1352 0x35d424e8ec11351 0x36943ee8b110316 0x1b2400483e10296)) (q (w 0x52e2bb8cc501a6 0x4340eb87291b79 0x314449284f90a42 0x12743eb862b026e) (w 0x4de50484090bbe 0x52c09b818b1641 0x1b240208009198a 0x25d209bc57701a6))) (q (q (w 0x1043d881370a52 0x311a09bc6c9027e 0xd6409b413f83ae 0x52e46c81378e6a) (w 0x177c31585211999 0x331439b818b178e 0x1e144c641578aee 0x55c39b89828337)) (q (w 0x1ccc35d81370296 0x52e3c4897a826f 0x353c62387d70d05 0x2ac430386011336) (w 0x62c3c48ab10c4a 0x15dc36480d30012 0x4dc39986bb0296 0x11c02c81370f22))))) (q (q (q (q (w 0x74c1ac8a04808f 0x11c54a80d30e6e 0x2b1a09bc7350082 0x4dc52c87330f12) (w 0x3d7c0a74047808e 0x1f040da86d2826f 0x8140f889ff0a72 0x208c41387ed073a)) (q (w 0xcac10e8efb161a 0x52e18481151622 0x205a0abcf8f1d9d 0x74409b418b972e) (w 0x1ccc3c285c4836b 0x11c2a686348373 0x544687855483a7 0x1cc43f388a11736))) (q (q (w 0x2abc2988883109e 0x45418486c70e6e 0x34c02386c90012 0x37439a84d083db) (w 0x23c182852d0e46 0x10439980d31406 0x3c42047c05d0e6e 0x2c2c1e083c5071a)) (q (w 0x212c41f8efb0656 0x544030808f1c0e 0xc84095864f11ea 0x1b2400481150612) (w 0x1d440f680d3008e 0x1b540a5406183a6 0x280a047c3091d9e 0x79a0a5ca5706b2)))) (q (q (q (w 0x248c57f8be70bf6 0xf04047814b0a62 0x2c445868efb1e9a 0x1f7c3ee8b8716a2) (w 0x1b24327873700c2 0x7b40698009022a 0x18602381d30ea2 0x212c1ac8f4d14b5)) (q (w 0x4ac03e8e07140e 0x34c02381150642 0x1d440f686c90012 0x16403088d903a6) (w 0x1b2403e8bbe80b3 0x7b402380d30012 0x260dc81d30ea2 0x2450883590d69))) (q (q (w 0x260e981b900b2 0x1a9434d87d9177d 0x6e436480090d3a 0x2405c8f568013) (w 0x260e981b90082 0x1064d486071575 0xb1413c86ef1c99 0x149c6f78c0d176a)) (q (w 0x1664408aa0808f 0x18639986b50105 0x1f5a047c009198d 0x182c53d40d38bbe) (w 0x74e78c87748297 0x2aa0f3c39f012d 0x1544205883f0fa6 0x20e444d8e070452)))))) (q (q (q (q (q (w 0x14c430b8383071a 0x27f45018d2106a6 0x4541848461141a 0x2852055ca050872) (w 0x16cc36787690eea 0x232c2a4821906fa 0x7b633a8b511606 0x2c820f8c34f012d)) (q (w 0x3b044ca849d1982 0x282420481ed108a 0x34842bb873508be 0x24505873d1406) (w 0x2d6c71b870b0172 0xd0c4fc83df0e8e 0x11da111c34f012e 0x32fc27c852d18a2))) (q (q (w 0x211443c8ec1132a 0x282433a840903da 0x14f405585770e6a 0x1c2c05c80091416) (w 0xf7c3a38b5b1c6e 0xd3c04b834313f2 0x38847688b208157 0x2c820f6c9950ca2)) (q (w 0x28146628cc11c42 0x22947678c8d12ea 0x3b04422884b170e 0x2ac501858303da) (w 0x25c1848223142a 0xd0c5ad834f13f2 0x24505874707be 0x384c71b870b0172)))) (q (q (q (w 0x10441068c448157 0x88e183887683db 0x180a117c06702a1 0x1d5c07542458896) (w 0x1cac31c831a84eb 0x2d4448087bf0e5a 0x1e84481427991f2 0x26fc590429593d6)) (q (w 0x181453e434f9982 0x27ec3998e2286a7 0x14845d440ab8156 0x2844174834e86df) (w 0x284c3c1878b142a 0x19bc4b8434f8156 0x25c68d830912fe 0x1dd41be83a10732))) (q (q (w 0x27e44dc85dd0dc6 0x16cc799439d8022 0x2534506829d077a 0x23e43f38b5109aa) (w 0x181414a87491202 0xa5600889f91402 0x23e41be8b031739 0x1d2413c855112fe)) (q (w 0x25c50489d10612 0x2c842e6873f0e76 0x444fc839d052a 0x1e3c3c589fb1422) (w 0x280c2bc85751402 0x2ac509834f0ada 0x1e0c50a8471140a 0x281a055c0ab1426))))) (q (q (q (q (w 0x25a055c0ab1c5a 0x1d0c04b4295869a 0xd2e1a58096869b 0xd8a1a7c31506c9) (w 0xc541af4363862a 0xd8618a836086bf 0x25a10bc315042d 0xc541d643659666)) (q (w 0xe7e6be8096873b 0x25a048c3150121 0xc541ba433b8676 0x39e18a80e686eb) (w 0x25a14dc3150535 0x107404b402d805a 0x10445d6870c812f 0x8c0108c42862b))) (q (q (w 0x2ad40048aac8743 0x2b146558aa2875b 0x104e0888af28803 0x3c4a20ec201063d) (w 0x3a7a224c31f055a 0xa2c22d444b80d6 0x146e3a38ef0896f 0xc241958d451c69)) (q (w 0x150c39586588a3f 0x153e1e083928a53 0xb6c03283c11c05 0x19ec128825305c6) (w 0x29cc55f83450172 0x41c5f6883d18ca 0xc2441b8b110656 0xd64502822503e2)))) (q (q (q (w 0xf7c6318009157a 0x1c8c260864c80cb 0x4442a7806484a3 0x2c445f6832b020e) (w 0xc245398abf106e 0xf7c631822503e2 0x2455e8359140a 0x94636f825080cb)) (q (w 0x31ec36087531029 0x1b541128abb1d9a 0x19439a8a050612 0xf7c631851b158e) (w 0x2e40f88009157a 0x201c195406586b2 0x146c3c28ac683e3 0xf0428f406580ca))) (q (q (w 0xb6e102820117da 0xb8e00a800f16c5 0x372a09dc5110275 0x14c4649432b8aea) (w 0x33147a1862a8983 0x14460bc85750d62 0x2a8a014c0290729 0x3bc24d451b9b2e)) (q (w 0x1cf445e40ef9d06 0x147e39b8a8d0f06 0x1cf42c48d69192d 0x29922a7ce870e6e) (w 0xa9c75e43bf877e 0x172c2eb873702f2 0x32fa153c54f0bb2 0x15462ba854f8a4e)))))))) (q (q (q (q (q (q (q (w 0x2e8c193872d1a95 0x155648088f7109a 0x2b521d6c4eb0759 0x11c423145719492) (w 0x2b1c6658a4e88c7 0x161e55b8ad5136a 0x295c4cd8ccb1e91 0x1cf451e45898022)) (q (w 0x161e2c3861d0b12 0xac2318f3f0b35 0x29a456a878b067e 0x118e2c38471149e) (w 0x118c123c33f048d 0x161c2388a69149e 0x161e00e861688c7 0x15d478d806f1549))) (q (q (w 0x181c714856712da 0x91c19f8a150e3a 0x29a44da8a4f027a 0x91e29e871d15aa) (w 0x44046836301f9 0x257a2c4c74701d2 0x1a5478d806f0682 0x166c3c581268b37)) (q (w 0x161c2c48a41140e 0x166e19f8a408b13 0x30741f9830319fd 0x16242cd80111382) (w 0x20ba2c4c463048e 0x1394740459b85f2 0x17742fc88b90852 0x844029825904be)))) (q (q (q (w 0x5f4048873b066e 0xcec1448f370302 0x181c09e81cb039e 0x271439c859b1c52) (w 0x9840ef8bbc80a7 0x90c51a833718fa 0x2e9c2cd80530dca 0x28d439c813d138a)) (q (w 0x266c29e824714b6 0x1bc714895280a7 0x14c4fd81b11e36 0x91c39c8a5b14aa) (w 0x159a029c99b0a7a 0x181c09e80530aea 0x266c51a873914b6 0x118c29e82470b12))) (q (q (w 0xf241e282b1056a 0x14e1d782ad0776 0x37c20d8c10302a1 0x15520efc4330caa) (w 0x153c5324211844a 0x181c2b2810307f2 0x15d41128c5b1336 0x19fc3a48901109a)) (q (w 0x3a145d3424792a6 0x1cac4cd8d590c0e 0x10cc1728d4b021a 0x23dc5a88ba3048e) (w 0xa9c52b874911f2 0x91e4a9867f044a 0x9665c38b511ced 0x30ea12fc3411499))))) (q (q (q (q (w 0xb9624c84a30bce 0xcee6608b4b0c55 0x19652c8065058d 0x2b1a0a1c4090285) (w 0xe1c1c4898510ae 0x8c2dd43bb86fa 0x272463288c904a6 0x1b3c1dd8d8b107a)) (q (w 0x94e33b82251d16 0x3b341298349147d 0x2aec0048abd140a 0x2b143648ac506ba) (w 0x94c1638a5884a7 0x2b1439a8ac50292 0x3bc456380df04a7 0xb1e3998ac681bf))) (q (q (w 0x37a1ddc76d1245 0x1b3456943f988e2 0x13965bd8ad288c7 0x1a4451f454f883e) (w 0x19e4562455598d2 0x166e36e841e8b13 0xa417880bb099d 0x8846ff4029872a)) (q (w 0x2c427e80d085e3 0x34621c865c8163 0x24043df87ef1831 0x2f2c6df845c872b) (w 0x1e242c3445d8aee 0x24251845c899f 0x14cc2028e4688bb 0x150c2a48027041e)))) (q (q (q (w 0x83e47c8b511832 0x16765f680431649 0x170623b84d71c4d 0x15a2e2c7690a91) (w 0x17742e683bd09aa 0x45c1c945e78b66 0x2db4592859d0702 0xd8a08bc3c71616)) (q (w 0x2e2a1c9c7470022 0x2dfc5b645ef8bba 0x21341da45f98e92 0x3c0c4bf890103a2) (w 0xc2408687490bf2 0x180e00e80e88bf7 0x94e79a801d04a6 0x50230bc73312d5))) (q (q (w 0x157c1bc400b8016 0x35421bcc4eb0283 0x1cf40a083790e66 0x2a8c7208ac48283) (w 0xd5e1ab80aa86f3 0x2c2a2afc08d09d5 0x21b4319c4091a86 0x1efc5a88b030c6b)) (q (w 0x25643a4890111f2 0x1cf42af895b0282 0x258c3d089688c73 0x1a2433e868f12c2) (w 0x157c4ac89ed0c72 0x185c31cc73d0282 0x18ec04683f88c77 0xb6c5b643f98c72)))))) (q (q (q (q (q (w 0x1784154864c85b7 0x9ac70584cb04ca 0xc0406c80db0c4e 0x21aa135c517017a) (w 0x75c4c789410bc2 0x179a154cc4703a2 0x112c11587df16a2 0xc242f0898f03c2)) (q (w 0x40c439422b95e2 0x2be44a0856b0d0a 0x2be228bc3030602 0x16cc3b68f33080e) (w 0xc542a48545053a 0x2e1c5a88b030fca 0x2bc426a88451096 0x40c2b543158812))) (q (q (w 0xfcc203c3af164a 0x115428b8315183a 0x10241f080ab13e2 0x5045518ab50c0a) (w 0xfe4747873d1aa2 0x8d41ea89548bcf 0x115428b85e70e06 0x26cc2048d510c0a)) (q (w 0x1cf455a83e10156 0xfe40a08aa31d1e 0x73409a81888a2f 0xe6460e80c31cd6) (w 0x181425183f3110e 0x250411587748187 0xc0c18083f1054a 0x354431884990186)))) (q (q (q (w 0xf8405589f11366 0x2a8c747873d156a 0x145c57483f90282 0x13dc05e8940826b) (w 0x359a0c4c61f0456 0x13e436784771882 0x1740c486270eea 0x2be435c870504da)) (q (w 0x18b462281ff0c62 0x145c57486750812 0xf8405583ef07da 0xc24193821b07aa) (w 0xebc59281030aca 0x2a8c18a89b3026a 0xfe47478ab50282 0x62639e8d510c0a))) (q (q (w 0x1d74309870b0f4d 0x115c23941cd87be 0x1bcc136843300ba 0x73457c86b90312) (w 0x2c9410d8d371232 0x4d41d783ef064e 0x19d462281ed03fe 0xc5428b8ae90c5a)) (q (w 0x18c418483210256 0x2ac2048d510c0a 0x3a3c39e8ab507c2 0xaa41fc81411546) (w 0xfe439e8d510c0a 0xec45941358e66 0x5cc0be80a70122 0x98c17682670182))))) (q (q (q (q (w 0x73c0e581bd05ee 0x274c30484990186 0x25fc3868d6a8077 0x3bb2048caaf1306) (w 0xf5404885e10d5e 0x4ac08181070076 0x10a44e981490642 0x1efc0a084990c62)) (q (w 0x1cf415d862d1472 0x2e8c47e8901109a 0x1a241fc874911ee 0x3bb201dc309026a) (w 0x2c941d780c30606 0x213439e89d30076 0x4d434487491202 0x19aa01dc13509d6))) (q (q (w 0x1154061826904b6 0x2ab41d68455080e 0x240442689d30076 0x182409a86890e92) (w 0xc841b1873d1346 0xfe409a87470292 0x1d24480884d1d82 0xee09a83f90d12)) (q (w 0x246304826b06c5 0xee39e803b065d 0x313c6d484bd0775 0x2d442048279041a) (w 0x2b72053c8f91606 0x16cc79980c18f16 0xa740538ad90592 0x240447c87e716a2)))) (q (q (q (w 0x1cec30287490bf2 0xec30184d507f2 0x1bf464a403b826a 0x19bc5b08a710306) (w 0x50439d803b0187 0x1cec061403b826a 0x12c42cf8eb682fb 0x8346bd863f0a7e)) (q (w 0x4443678a9904f2 0x26041da8f1d0e76 0xc244bf84d50c26 0x2d44480884d0bf2) (w 0x2a743a488f91606 0xfe439e8a93026a 0x50401d875d07be 0x103c5b2859c8313))) (q (q (w 0x14cc0488a991af6 0x15242a18931004e 0xc84095819303c2 0xa4c3a3814909aa) (w 0x21342fc830912fe 0x1d2447c8b511202 0xfe454e85fb1342 0x1cf4549875d07be)) (q (w 0x62401d8141026a 0x2c644f48d7a8123 0xf41d081071a6e 0xe040488d791cbe) (w 0x21343df8b510312 0x17e448088f90526 0xc84095874912fe 0x4d454e84d50612))))))) (q (q (q (q (q (q (w 0x1cf40a0803b1526 0x50409a817d07f2 0x14b464182408077 0x2ac550830104da) (w 0x54402e824b0f16 0x2f0449887e503fe 0x3b041e381d71096 0x2684086866f188e)) (q (w 0xefa048c1410076 0x1ccc55183df0f16 0x1dbc38d41358282 0x2cd45b086ff07e6) (w 0x60453c873b0512 0x25c42f885cd17b2 0x24409a83630606 0x7454a87331546))) (q (q (w 0x273c337803b0642 0x25c2048c1490282 0x1d042f88a710306 0x11c454a856d05d2) (w 0x1ccc55141358cde 0x2444ac4135826a 0x2a4c00e8a95011a 0x24601d8141026a)) (q (w 0x29b209ac1411f4d 0xfa40c089891dd2 0x18045ec8a7904ba 0x1cec63f8d750b9a) (w 0x25c4344803b0282 0x19bc34a80ab0606 0x50426e8091026a 0x244344808d10da)))) (q (q (q (w 0x4d430183ac826b 0x4d639e80910cfa 0x5f648780090951 0x6044c78ee91365) (w 0x25ac574825d07d2 0x11745ec8a7913e2 0x19d40be85cd0c02 0xec0488135011a)) (q (w 0x19bc18189710282 0x244747868d0156 0x1ccc7cd417d826a 0x24609a809102fa) (w 0x24604881351de1 0x3c1c09ac601121d 0x75c4c7894107c6 0x25ac01d8c4703a2))) (q (q (w 0x112a0becef1011a 0x60e1be898f1ebe 0x3a441f988871282 0x29e44f88607166a) (w 0x504551803b1696 0x626778808d12d6 0x26cc0c4830306c5 0x3bc4046832102fa)) (q (w 0x1a4c3ba417d8e66 0x24043df85dd0dc6 0x6260be80910e92 0x256c5378ec11345) (w 0x9e431f4193978e 0x26844d481cd8812 0x2b62106c8f91606 0x8342fd8a9d1b8e))))) (q (q (q (q (w 0x1d743ba8b710d9e 0x23e4581814107be 0x24043df8b0b06fa 0x8ae0be80910e92) (w 0x173465485fb05c5 0xec1ef875d0456 0x2242115c17d0122 0x6400a84090e76)) (q (w 0x17342a485f1001e 0x22c13642418b66 0x2cd4006801303fa 0x1c5438b83f306c6) (w 0x29e43ba86271d22 0x7fc11586070482 0xc845858b6d06fa 0x1efc3a3803b0282))) (q (q (w 0x1d2447c8b511202 0x2582045c17d0122 0x18d44ac422b8c66 0x24043df81410116) (w 0x1d2447c8b0316a2 0x64c301817d0122 0x1d24480884d0312 0x157c0be80910076)) (q (w 0x1bb2045c73d02fa 0x39ec39d87a51a26 0xe9c0a883f300ba 0x263c3f283011e3a) (w 0x744055884b1282 0x311c42c8ec103ae 0xc8455189b3021a 0x5f6399808b0282)))) (q (q (q (w 0x15dc22f849d00ad 0x14403d84a68313 0x6fc0e1856b01aa 0x60467c87a5054a) (w 0x358a03dc17f08b2 0x73c0818b251066 0x232c15680bb108a 0x1dd41be8c1d07da)) (q (w 0x2ac3e3820b00f6 0x1cec56f83e10812 0xc2402b852f17b2 0x2a8c57884590122) (w 0x181c5a586270282 0x22c0c4873d156a 0x1dd205dc17d0076 0x13144a08f1d0306))) (q (q (w 0x2d2c31380bb0a46 0x5f430381891546 0x185c045803b0282 0x1dd4374822a8177) (w 0x23e45818b510bba 0x1efc4ad869312b2 0x50439e87491202 0x1bac11540d58122)) (q (w 0x15c2e6877503a6 0x25644ad869301aa 0x24043df808b0076 0x1d2447c8b0316a2) (w 0x35604881410e7a 0x18fc04586e90181 0x15242d987750d9e 0x24043df8b0b06fa)))))) (q (q (q (q (q (w 0x2c0c5a885450e56 0x306048874911f2 0x26a449c807b0725 0x2b6456e85fb19e2) (w 0x18045ec81d30dd6 0x1b3c31f80c100ae 0x15142d9872b0eea 0xec1ef875d0a92)) (q (w 0x23e45818b510116 0x2c2c1be88ff1826 0x1d2448080d50f7e 0xd8a060c0bb0122) (w 0x26a4313852f00f6 0x74c3758ad90bf6 0x17343008bd90eea 0xf7c3ae832100ae))) (q (q (w 0xdf43a3808b0076 0x24043df80d51616 0x2ec04881410e92 0x3b04020862682fb) (w 0x17743ba86e9098a 0xdf4426854d02fa 0x24043df80d51616 0x10605d80910e92)) (q (w 0x5f62ee891d0ee9 0x1dd4313807b0a5d 0x5f402b85cd17b2 0x2a742fd40578c0e) (w 0x2c0c31f820d0812 0x1d2413c863111f2 0x17ec06089a080f7 0x15c03d86c30c7a)))) (q (q (q (w 0x1043188ee70156 0x1d745b68b0b06fa 0x22c01d830907be 0x5043a489010f7e) (w 0x3bb405d80d50122 0xee39e808b0176 0xec00e86031e41 0xee39e803b1e5e)) (q (w 0x3f401d808d04a5 0x2db423680a68077 0x23fc60987bf0812 0x18b4480884d1472) (w 0x10647b8ba30612 0x19bc34682390155 0x1ee60e877480af 0x862045c69f1b1d))) (q (q (w 0x44462b40918cea 0x4b40e540a7820e 0x3c2138cee8177 0x356049819c8183) (w 0x50633e82110e91 0x2a3207fc0ff13c5 0x1002094c129025e 0x3baa097c54d0002)) (q (w 0x1c7a0bec5df0a42 0x1cec5a3417f8dc2 0x60e3968ee68303 0x626306860b1db5) (w 0x1c220c9c2fd0555 0x6fe38c872305de 0x70e4d981d912d5 0x74e4c781e312d5))))) (q (q (q (q (w 0x1d22019c6fd0065 0x15a20ecceb11cba 0x1e3447741e38206 0x22c410385f8841b) (w 0x1e8c07e42198d16 0x23bc01d82470772 0x23a43998a8d0432 0x3a6a10cc0ab1122)) (q (w 0x22fc19082190d3e 0x181425542198e76 0x197c2a2422b8c02 0x8e6201841b0456) (w 0x1114414830f1471 0x21fc4ee849701c6 0x404316820309be 0x2e8c49e82391122))) (q (q (w 0x23dc4268b511606 0x19fc3a4890111f2 0x118420183f51112 0x22fc22688e9044a) (w 0xa9c45983ff0a9a 0x27c405c841481c7 0x2ac6cc846101c6 0x38e0a4832107fe)) (q (w 0x40639a8737085d 0x224421783910265 0x2a3434a87491202 0x158a101c8af0202) (w 0x8ae2b684250456 0x125c41880cf07b9 0x22cc215893d095a 0x2bc474881b0456)))) (q (q (q (w 0x11cc26b84330406 0x20745a88c130a12 0x240447c88ff0fce 0x40454686950e92) (w 0x22fc07188af00de 0x2ac1fa88891b32 0x184c1ff81fd0806 0x3fc0a48219117a)) (q (w 0xffc2a688bf089a 0x3fe3cc83fe81c7 0x3fc4fa873b1c3d 0x3fe1ff82a70aea) (w 0x149c35b8499037d 0x113415384310992 0x6fe1ff854d117e 0x38c4f984511381))) (q (q (w 0x36640df80ab01fe 0x113447484610806 0x22441ff854d117e 0x1acc38483b281c7) (w 0x126407189f10e66 0x1534226827f0862 0x22fc29382a707fe 0x1cec39a8ce081c7)) (q (w 0x2392071c0e301ff 0x335a0dfc0110076 0x27d2080c0e30202 0x3fc21781010e7a) (w 0x27c2071c3ff01c6 0x22f43c181018e6e 0xffc07188c108e2 0x22cc0008bf883fb))))))))) (q (q (q (q (q (q (q (q (w 0xffc07188c103fa 0x162c263862a8407 0x80c21784310a4e 0x7f4459800113e2) (w 0xffc45f80e31182 0x9fc38487188003 0xffc00488bf0d66 0x126445f842f0a3a)) (q (w 0x23bc4de84310992 0x410640e38002 0x38e07183ff0202 0x1cec45e80011a15) (w 0xd644de400181c6 0x4060c288bc81c7 0x27c405c83e113bd 0x38c05541858f1a))) (q (q (w 0x22446cc8101030a 0xaf40df88ef0e76 0x6fc4e140e3917a 0x61635b80aa8203) (w 0x22f43c6810111dd 0x404399890e8203 0x128424d88bd094e 0x149c09d410181c6)) (q (w 0x38e00b80e28277 0x9120dfc78d0cf1 0x13042c341fd8afa 0x62630381888407) (w 0x1e5a0bdc28502f5 0x1494111420d8b02 0x88e346827a8433 0xa2115c3a91b61)))) (q (q (q (w 0xf5c3d4402983ce 0x90633b836a8473 0x402122c6890b81 0xd7405542478f06) (w 0x94e17c80aa8497 0x2aa12ec3010155 0x1ab405542638606 0x9a635080aa84cf)) (q (w 0x2aa135c6a70155 0xd640554279868e 0x9fe19f80aa84f7 0x2aa142c34b0155) (w 0xbbc0554293860a 0x96e12d80aa854b 0x2aa042c0850155 0x1e40554087810e))) (q (q (w 0x98613080aa80f3 0x2aa119c2330155 0x8dc0554235846a 0x84e10980aa846f) (w 0x2aa040c0810155 0x9b4055426584ca 0x8fe121823e8157 0x22210bc243042d)) (q (w 0x90c1a740898486 0xaa6121836284db 0x2a32121c24306bd 0x21c24442ad848e) (w 0x2146c940878afa 0x1d0452b4085830a 0x1e2408042bd94ba 0x91c546835b1172))))) (q (q (q (q (w 0x366405c89728593 0x1d2454642e38202 0xb8e5c388f905c6 0x2a343a483951399) (w 0xc7c1c488b90172 0x19dc10383e105c6 0x2242171c1011b32 0xab207fc2e301fe)) (q (w 0x3fe07f88e90012 0x102404885c51195 0x22e2171cb0316a2 0xbb6080879f04f6) (w 0x7dc16e8bc30035 0x2d7c30387e50206 0xedc75d899f107e 0x9ec13c88b911ca))) (q (q (w 0x40417688ef0aee 0x2a3407f82c911da 0x6e1568b67048e 0x3fe16a814504c5) (w 0x6c46083b901f1 0x40416488ed0712 0x7dc13c88e483ef 0x7e20fbc27b1172)) (q (w 0x149c2c584831c32 0x1e7c1bf88ef11e6 0x22bc05c86b31172 0x22441f082070cee) (w 0x240fb88e90e6a 0x147c4598247151a 0x22fc0808d990036 0x616488ed0002)))) (q (q (q (w 0x91c00dca8d0d92 0x7de268871e8203 0x250a0fcc609186d 0x1bf474e8721060e) (w 0x176c09189910a2a 0x69453485d70b96 0x3cb448041a58bb6 0x10e478f86950e92)) (q (w 0x2eec2ab8d5f13ee 0x2214408849f0242 0x45469c83210256 0x1dfc19442479622) (w 0x91c58881150e5e 0xc1c0fb8daa848f 0x48c34c89430dfa 0x175c2e581a51d3a))) (q (q (w 0x69660f86271322 0x250c74e83851321 0x1454290852d0246 0x26d45348ad5034a) (w 0x3602091cce715d6 0x396c09141a5822a 0x2bf42c385e90bfe 0x7de56381150d76)) (q (w 0x161c56a81f90245 0x12b40df89b5158e 0xf1c1dc8435048e 0x2c346af85570aa6) (w 0x1e2c57d874911ee 0x396c3a38af50fb6 0x339447b4123958e 0x7e672d8749045e)))))) (q (q (q (q (q (w 0x7e447b84391609 0x48e56381230e92 0x7e60a880210635 0x7e43da8af50eb5) (w 0x2a3c3a489010f7e 0xab63a08ae0848f 0x334a164c71d0416 0x2f9459182c9048e)) (q (w 0x396c3a488f7161a 0x81c1564247958e 0x203c38e8247045a 0x7e45f28a8f0f5a) (w 0x1efc47b8b0d1646 0x2b1c72d87491202 0x30a425c8640845b 0x2bd421f874115c2))) (q (q (w 0xab2123c71d158e 0x8c41b488230a0a 0x1c7457a8317048e 0x155c47c8b03109a) (w 0x1ebc2a985370e56 0x2f9454787ad101e 0x23dc5868b2303f2 0x396c3a489010f7e)) (q (w 0x2aa0fcc22d158e 0xcaa116c23704d2 0x7846bc42318a4e 0xb265fa87b4848f) (w 0xb762b584790acd 0x1d52176ccbb131d 0x124c42f8d7b08d2 0xf400387eb02de)))) (q (q (q (w 0x13fc04c400781c2 0x1c2f5826f0c32 0x39cc5fe84bb0eda 0x2c2c3e5883f1736) (w 0xf40928c570f5e 0x2f6c12c87df02aa 0x2d04585400781c2 0xf40038125033a)) (q (w 0x38412c87df02aa 0x2d5c3978b5c800f 0x7e0108023003e 0x1fd444b883b15ed) (w 0x55400f80070332 0x1e02003c2590fbe 0x39415c88dd0be6 0x225c41d8d4517da))) (q (q (w 0x1fc43fa8b11121a 0x9ac551401f878a 0x8a471f80ab15d2 0x2fb458c82630436) (w 0xe0444b88471a8a 0x1ed464883c50716 0x860ff838714ce 0x24842f586f90f01)) (q (w 0x2ba2011ce730976 0x86c11480ab04d2 0x21346a28bed04c6 0x844898023113a) (w 0x1ebc0aa805d03fe 0x299c3da8c91078a 0x2e6c0114021870e 0x38641b883f121a))))) (q (q (q (q (w 0x38418d80210d99 0x1ebc3da8c91078a 0x2d4448b80228043 0x82011c845109a) (w 0x8c5f68229011e 0xf143c68309071e 0x861c0838b1046 0x24345f682b90f01)) (q (w 0x248444e8893109a 0x5bc24984910b4a 0x1fa400f8021032e 0xe041c58823078a) (w 0x2640668618803f 0x1862010c7cd0bd6 0x65c01084b50eee 0x22745a887f9116a))) (q (q (w 0x7c39383710a86 0x7e3f4838b02aa 0x1c9c15c85eb0f01 0x2ff45f68b19081e) (w 0x2c44486831b1ce6 0x1f7c3ee8b8716a2 0x208c40283c5003e 0x4441848d37014e)) (q (w 0x7e1c58381020e 0x8657880b914c1 0x383a011c0b90761 0x23e184870d171e) (w 0x4340f2801f000d 0x1cbc39583a4800f 0x7e1038f510a86 0x297a04cc6f5166d)))) (q (q (q (w 0x29e004896306b6 0x33612982a50511 0x4d2070c3df1b75 0x15dc1a941258c0a) (w 0x1b7c212864c826b 0x98c133872282df 0x9be29086df032f 0x12e06e804b01b1)) (q (w 0x40206ec0f70009 0x8ec11e828902ee 0x1bfc387807a81ef 0x276c3c78a5b0116) (w 0x22e3c1857080f7 0x5de14883b90f45 0xc346a4804309c1 0x81c7738b8102a2))) (q (q (w 0x23e458187bf0fce 0x240440e8c7b00de 0x31b413f8a408087 0x68a01ec03f007a) (w 0xb0c11f403f86fa 0x9e0138b6c847b 0x294a11fc3831d85 0x1d84757830d1a92)) (q (w 0x1b2c2a186d90b6e 0x20fc5d188c91736 0x103c2088837107a 0x19dc1038b99063e) (w 0xa462c385310c5a 0x44c22187ab0879 0xb0e238841e8573 0x69c62381d1130d))))))) (q (q (q (q (q (q (w 0x6242d585af134e 0x21142d98c4e8313 0x40c0058c6d0296 0xa1410d818905ba) (w 0xd401b895f0156 0x37bc2188b490902 0x290420184611552 0x49c37282890e7a)) (q (w 0x1bfc20f8edb183a 0x166c5a3844f0382 0x276c52d82c301d2 0x132439084610e16) (w 0x1bba005c66f0e46 0x192c15184310e7a 0x1c8c264800b0072 0x296c131878f0cde))) (q (q (w 0x1a2c045400b8f1e 0x75c58b80fc806b 0xf3c4d383c7021a 0x24dc04080790202) (w 0x21c042848712be 0x2d1c37f844f0512 0x49c36e86e51482 0x1c2c4ed841f0dce)) (q (w 0x1c8c390800b08c2 0x1e3c52d803504c6 0x2d34636400b8cde 0x15ac4c3810303c2) (w 0x3f43ba85ab0baa 0x86c11a870f183a 0x21c4af866b1b1e 0x49c5208181089e)))) (q (q (q (w 0x19bc4ed841f0dce 0x1184385878f14b6 0x24dc289851d1db6 0xd601a800b0a56) (w 0x1b9c44685ab00f5 0x107c289851d1db6 0xd423e841f0302 0x1a24045400b8016)) (q (w 0x2e5d2800b152e 0xfca01ac4e3055d 0x2b2459a8ee704c6 0xc244ed86dd0dca) (w 0xdf44268ec1134e 0x1d2448087bf1616 0x14c10f403781fa 0x2ac3da821b1922))) (q (q (w 0x261c123805d007a 0x14742898edb0baa 0x61467d8723126e 0x3b9c2048263152e) (w 0x2fd4013873b1592 0xdc3ba85b30a92 0x2c2c5b6837d03fe 0x1d744ed8acd14ee)) (q (w 0x23e45a887bf0612 0x24044268ec1134e 0x2c30e80fd0e92 0x10245244037974a) (w 0x23e45a885490073 0x2b2436781cc807b 0xf42d98b710eea 0x1d2409388f91606))))) (q (q (q (q (w 0x1cf45548a410e16 0xf60058ba5006e 0xdf4093803917b9 0x2c39e8aa9007a) (w 0xdc5208ba50e16 0xd5a01bc75d1156 0x2b2448087bf0322 0xd0452087490e76)) (q (w 0xdc4af82950016 0x38a005cbaf083e 0x195a01bc00d0026 0x3d9a01cc269046a) (w 0x1e34005403d830a 0x21341128c2e8017 0x14e47b8ba31202 0x3c00a80190201))) (q (q (w 0x562ee85cd001f 0xf438c82a50e11 0x4451e4019830a 0x33fa03cca570076) (w 0x2c5d3803b0022 0x1b3c65c88ca80f7 0x2c0c39d88511486 0x28ec3a488f916a2)) (q (w 0x77c029408781fa 0x240442683c70422 0x38fc1c5820e8117 0x1d2447c8b5104b2) (w 0x300c344882a81c7 0x1e452a873b14ba 0x49e07e878f0016 0x4439d8a75010d)))) (q (q (q (w 0x1e3c03c81270076 0x1a2407140878016 0x29544348a5d115a 0x49e2d98a5114c2) (w 0x25e452183e101c5 0x30c4be812b1476 0x184c093803b0022 0x17842d9878f00f2)) (q (w 0x21c00a84d50e76 0x21e07e800b08e2 0x149c238830b01d1 0x1ee03d800b010e) (w 0x21c03d81790029 0x1cf423880e90016 0x1b841298722802b 0x27423a407b84ce))) (q (q (w 0x250a043c4f90a5a 0x1a64497409d8a5a 0x38e00a87d48187 0x293c1848c0512fd) (w 0x1d22093c0e3002a 0x2adc5278ae10082 0x13bc4da404195d6 0x52e575896d149e)) (q (w 0x26d20c0c623156d 0x6264b68a4f03b2 0x25b45fb8d7f1b49 0x1f6c52741a795d6) (w 0x4840fc41cd95d6 0x3bec15a88f7161a 0x2404426811518da 0x546b441218e92)))))) (q (q (q (q (q (w 0x77e2c2862883b3 0x5c00680130001 0x49e3c181268003 0x49c001c0150005) (w 0x2c3c185c8824f 0x22c4da41f9802a 0x543c18aeb149e 0x2ec001808b8e92)) (q (w 0x5430740bb83f2 0x84600a8ce6841f 0x2ea11ac01519d1 0x1894433800f0b5a) (w 0x83c00581f91982 0x38c0ec812704c6 0x1d1c09382630552 0x49a05dc1d901c6))) (q (q (w 0x49e0ec80e304c6 0x2bac52784951369 0x2404426878304a7 0x181c09382a39dae) (w 0x83c00a800b0176 0xd5c07140bb846a 0x62413387fe854b 0x5415287830082)) (q (w 0x400181d901c6 0x10605d83af046a 0x2e8409680550391 0x219c00785ad0116) (w 0x7640fc8cc10c4a 0x2c020820f0006 0x293c175896c8117 0x22c3c18af515d6)))) (q (q (q (w 0x4ac00180150082 0x2ee3c181888117 0x22c30382a30081 0x8d400a800b041e) (w 0xdf46e289428083 0x2644184897f0896 0x38c00a8a4f12da 0x24043f3823503b2)) (q (w 0x22e3c180030e92 0x2bac4b68439010d 0x189c2b680e90f06 0x304c04585db0376) (w 0x54005874911fe 0x104001823503b2 0x62600a8cd88117 0x18040e4ce21001d))) (q (q (w 0x3a0fcc56d0c0a 0x388431285150b96 0x3a0efc58503be 0x15b424e86511982) (w 0xc00a80ba8547 0x3a477d8cec8177 0x240442680bb0546 0x5400581890e92)) (q (w 0xebc020800303b2 0xabe00a8cec8177 0x2c0ef80bb0115 0x3a8a045c04103b2) (w 0x1e0c5758f230efa 0x23dc4268b0d1746 0x8d400a87491202 0x7e407442b58006))))) (q (q (q (q (w 0x7640058127056a 0x22c2f48041055e 0x3a415a8356824f 0x17a409380bb03f2) (w 0x38c00580410116 0x38a020c2af03b2 0xa4748408b850a 0xe7c12389430a5a)) (q (w 0x316c16a89b507e6 0xdc57582251036 0x207442681d90016 0x1bc00a87491202) (w 0x8d400182af0116 0x38c02082950312 0x10404540378f06 0x209c7be87b48177))) (q (q (w 0x1bdc146872f061e 0x206c193832d008a 0x8941a2814100a6 0x2d4440e8af515d6) (w 0x24044268d3f11f2 0x2ec3c1806f0e92 0x8440958037075e 0x6240018235002a)) (q (w 0xabc0718041052a 0x1e0c246814a806f 0x10414a8015008b 0xdc30382af01c6) (w 0xa1201bc00b041e 0x4cc07180370082 0x9fc07140378082 0xd040714041806e)))) (q (q (q (w 0xdf42244053806e 0x26441838dc51b72 0x42c0eb81d11286 0x1544a440bb8002) (w 0x26d430381cf00ab 0x69c70d81030176 0xc0ec80e3002a 0xc84107854d12fa)) (q (w 0x24043df800b006e 0x3b5c47c8b511d7e 0x8d402981890422 0x1c22093c7830082) (w 0x14b4143884309ea 0x75c0e889431322 0x208457086e11c36 0x540058aeb136a))) (q (q (w 0x3b5c47c8b030006 0xf4411a82110082 0xf3468d83d30c2a 0x7640718037024e) (w 0x1e0c02981890002 0xdc21080e28083 0xbec0e44053802a 0x105a093c56d1982)) (q (w 0x33c7278145040a 0x2214418832310c6 0x188425784d9092e 0x3a421c8b1f1602) (w 0x304c13f806f024e 0x1f9c40e8b0d1746 0x1d2448088f711fe 0x2a3c57a8aeb00a6)))))))) (q (q (q (q (q (w 0x38c00a800b0c26 0xc11a81d90e16 0xe020853d006e 0x1cbc29b85731c85) (w 0x1e0c00140419a3e 0xc22080368007 0x1a4c1f9400381c6 0x3b5c48087bf01c6)) (q (w 0x16cc7754037846a 0x2b9402d8bf50e26 0x2b8410082050d32 0x1b407f825704aa) (w 0xc1c68d894306ce 0x7cc000803705aa 0x207434a800315ea 0x240415788f916a2))) (q (q (w 0xa9411a82111dae 0x38c0ec8015041e 0x264201bc1890016 0x3bac4da85df022e) (w 0x395c0078521093a 0xdc1d78b250206 0x213457a81f3055e 0xa9476b89010f7e)) (q (w 0x7642e4820f1982 0x5411a81890016 0xde0c480e30682 0x3a029c7411509) (w 0xf9202dc6510c12 0x1a5402d89b51d26 0x49c71080e9054a 0x542e4803703be)))) (q (q (q (w 0x38c0c4823503b2 0x5f400740378016 0xda08bccc1198a 0x1ec57040378f06) (w 0x17421980871c4e 0x86c08180ab0ad6 0x87c5928607166a 0xfcc76083af136a)) (q (w 0xdf40ff884d1826 0x25fc2fc890111fe 0x8d4000800b0e92 0xdc00a8211041e) (w 0x764131800304d2 0x6c2043c30901c6 0x16b42a481cb08d6 0x26d44a18e910b66))) (q (q (w 0x1f945cd8ec10896 0x2c2c41b883f1622 0xfcc6dc837d1322 0x40ec80e30016) (w 0x50601b8015046a 0x250c4c8852d0329 0x52e62381d703a2 0x193426583ed0555)) (q (w 0x26d459a82130dc2 0xe430081410296 0x2a1413787a1001e 0xdc000800b010e) (w 0x9a41078211002a 0x38c0ec82630006 0x50613f8a4e810f 0x21e0718015010e))))) (q (q (q (w 0x21c0a487470551 0x16cc12c414b806e 0x31c6e28e9106fa 0x2ec4da8607039e) (w 0x2ee0818af5151e 0x1b840eb809d0e45 0xf3430a89b51a36 0xb7c1e580bb07a6)) (q (w 0x1f9c3df8da50296 0x1a643d0890111f2 0x1a540c08ed71c36 0x2c1078211010e) (w 0x400181d901c6 0x21e00a8037046a 0x4843a481f71ae5 0x38c1ef800b0c26))) (q (q (w 0x8d4001864f03b2 0x27601b80e9002a 0x54005812700a6 0x38c0a081d9010e) (w 0xcc46dc4053802a 0x2b8434c866b05be 0x10ec18384e1040e 0x8bc5f289430866)) (q (w 0x17fc0d484231322 0x193c0718d89021e 0x1bc54780010006 0x240440e87e701d2) (w 0x293c76b88f7161a 0x21c01b8127013a 0x14c34a800b03b2 0x5dc015046a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1335349),(1,15436677241),(2,9150409306713055330424),(3,1182071540368354799847419423767130289849163780),(4,2040039),(5,1835129),(7,14631420108),(8,139103321989303),(10,2072697),(12,596758434045349691515028971560),(13,80273342496888),(14,16979255381),(15,32644834507276464907788329),(16,540493535116853312),(17,1121464484452958272),(19,1387146622072692741),(20,547232368628052524075070922804),(21,8301904128510815764552),(22,138546787024920),(23,8117540287059971874949),(24,990895282651873413),(25,72846304040975437431095438),(26,1085497266461532336),(27,109959283384344),(28,132506654728232),(29,139103321989175),(30,8892393605753495486504),(31,990878240020267069),(32,31243031957005462884253126987209399862195376168985),(33,513163423697340037771125675764930922749977),(34,623991299749785994869109874729),(35,41875570502413029924815108706328477897),(36,4612172453921891459101),(37,936845489248239751),(38,574474001738252496559116836999),(39,127558852092039),(41,900788103315628072),(42,69521425950593787916181647),(43,8523364110197779636297),(44,1121528263711719496),(45,8302039254647753506975),(48,136905305628864),(49,139104865665144),(50,136903559659584),(56,72846488539945769561882798),(57,8892375605649576943782),(58,138555109081153),(59,8892371098750474723463),(60,1139534415010627648),(61,1085493418237730856),(62,262469585601352522006712885273),(63,123709756735696),(64,110510113595432),(65,138555177050236),(66,8892235975917911023656),(67,954873080487813173),(68,5608458792079585214505),(69,8120598568),(70,1139534415212847257),(71,3726656680787983114245),(72,13134568225872584286281),(74,4683326650489069047411050351887272877389692945),(75,138552827412532),(76,13208337187768912961606),(77,9150598493085333971064),(78,64684910605525025894621237),(81,72845898136035275568423069),(82,1135044011402985568),(83,136896043286552),(84,1013428677307343007),(85,8560081975006121230376),(87,1085494519158849702),(88,673463260349553025464565596168),(90,1085491219952902297),(92,136902150586440),(93,900788103315628063),(95,8523359642336978264207),(96,72846340952475784269037701),(97,8892402627248280838349),(100,131402243891334),(102,1085469776657268776),(104,1022571721747150195295842197559),(105,1013428677172764817),(106,10478385691996046229533),(107,250085953045711798476992749576),(110,614082641537667584993763958904),(111,117658012811350),(112,16643792961),(113,1572985),(114,93098061459255695694430212),(115,5756068781163868618805),(116,14362288214),(117,70125999554385140944257157),(119,4462664967283202742408972254486662),(120,103064763508823717417771046),(123,571983612852525207852974039172),(124,3210012724991399206937),(125,13208364209366676987945),(126,2072628),(127,732933348158817309264225673224),(128,9798992004),(130,14647012049144898576388),(139,8892344072205847732377),(140,119998505593084561550729220),(142,1013430326641549469),(145,343040185220511621448535602385297124565014),(146,9150598493086072537208),(147,132506252402901),(148,9150553418602596302968),(149,1491011),(151,614086268942419310728731877461),(153,1744948),(154,9187564039927376830671),(155,2213857015963857395734),(156,1040435979809448071),(157,123709689569481),(159,247727118644092945),(161,37782658488106155097006109),(162,89464237222577361335427080),(163,963870386419851397),(171,37780887443024900887068680),(175,8301994186211859808392),(180,10404368998033204142103),(182,389329884951174371177438964367626783047694),(183,8892375604549931081892),(184,8892393618949245837488),(187,33853723433382603550695449),(188,123709488226505),(189,8080543201829485658269),(191,8892402626147359522989),(192,76170739305850545184874537),(193,1387164217211527209),(194,132506789158952),(195,11363757354887399415837),(196,10201538584),(197,10957852425724612747305),(200,1387164214258737193),(201,72846488364282292471103628),(203,8892393618948104921128),(205,131951865339932),(207,574473095154568256077478568134),(208,549711874340248885204465402004),(210,36573843357953270420283400),(212,10330361345906179227665),(213,1121512865716142144),(218,18135916674775370298499094),(219,232751467765222564116929134614),(220,2039921),(221,1013431976446304413),(222,8301967182756440096913),(223,16643792983),(224,1085494517682479280),(225,9150296712871999447073),(227,932349587141902486),(230,623991299749632836744430034969),(233,9150287705672744706081),(234,31133049971391629963239446),(236,1966201),(239,1085491220154327193),(241,118761685827607),(243,106115556941876),(244,31133566345106709893292054),(246,31435797993682744155455493),(248,2029367048981818032136),(250,1040449724912951449),(251,23021338319060455129677749655524807247829766774809),(253,31133049917338539434254358),(254,968387732828315801),(257,186922815889437),(262,123709353992393),(263,14363033721),(264,14228070484),(266,8707908163811694452869),(267,774709854475821097),(268,8892253987565024190600),(273,89464237222577361268318233),(277,76473450213997476484194449),(278,72846303851798961427906600),(279,1261048029516054533),(280,72846340961486832418758792),(281,100617059360808),(282,13422764104),(283,127005875298344),(284,62266579616683123390202000),(286,819752450168766505),(287,169333179768885),(288,3800484175735572308009),(289,864791194214244393),(290,812125239503877955159625072648),(293,16711360552),(296,8892375604549393973412),(297,767598995169893507983779209257),(300,1878051627853119541),(301,11879637032),(302,106114751537192),(303,1116998820728602678),(304,15637733416),(305,132504104607784),(306,11074084904),(307,132506789388328),(308,132506789404712),(309,128108608430120),(310,1116998270905131049),(311,8892362091551488745512),(313,68010047283624718680432704),(314,574474001996506921287833665669),(315,1806001728584532012),(316,16711606312),(317,16711688232),(318,8892371100951109099721),(319,12953509928),(320,3800484189479467655209),(321,14647106643980540108804),(322,12952436776),(323,8892402629996791210129),(324,102266259734690),(328,2150190464163756914855506216394793),(329,132503030603816),(330,12953264180),(331,3991977687542609296293890848427492571015880708),(333,596756620619803342067488464949),(334,1261048031529345031),(336,3991983132392807325053001755931206494487461892),(337,1085491219684565151),(339,123709488275657),(340,1116992773346992169),(342,138552760303716),(343,12214804534),(345,67102467042792163320004632),(347,968380035039019167),(348,3800421137434477273095),(349,1052357243690878499665100554287),(350,105559827841088),(352,126941269622481847775969294),(355,136903559970902),(356,122416283436329225825599492),(358,8302007724501015715990),(360,8818480512724427219084),(363,2190757759251323293913484578168873),(365,6288309580235187063405507865002009),(367,1085495069048758447),(368,14610298719827592028177),(369,126035128844769811512238133),(370,9298172441827256950940),(371,1080969473349263401),(372,1139534415481471191),(374,5760818392849094546946794960715807),(376,51177428028172845766521490408034508806),(378,5132046379694072084993725611253896),(383,72845455409656312242610321),(393,262474118076966323544475885574),(398,136902083379264),(412,596753596976872535763031662740),(413,626472622171562598313636790392),(414,72846082630497610763542661),(422,1876020),(424,1085495618804056136),(425,8892344074404938571983),(426,31133049971391631775309849),(427,12953264168),(432,1116998272919207989),(434,8322482228),(438,257522661737839316826474324009),(439,9335137992517187469517),(441,124826092160020613624643610),(442,7084410015748688412725),(444,846825948168123464490605592598),(450,123709756268701),(459,869298643609600157),(462,1135011021691519029),(469,1040432130981879958),(472,136902083575872),(478,102762605791365006472323078),(479,131948912115776),(485,1044962121572868231),(492,262472003526832780652107153414),(493,105565935476894),(496,454910296507981865),(497,1139543210634780829),(499,139102985756733),(500,999920078253678749),(501,15385052987366054633508),(509,1139533865390080096),(510,26297162171439285639913479),(521,1261038134985170951),(526,1387141674136084521),(534,959378884239335556),(536,1026937276964839556),(543,262474421489161483201370275844),(544,12953509940),(547,1013431426018943109),(549,1261048029784514577),(553,1261030437330010117),(557,767554863178799545422083964932),(558,1121520016971981000),(561,136355549806712),(562,108206203155103788065808425),(563,132506654990537),(568,2072663),(573,126034354081518715711144013),(575,66498890031626076663390340),(578,8892344074405139898569),(581,136902083354688),(587,15053020595190753755202),(590,1013428677844246687),(594,623989790068521253647528067228),(603,767575114309623100191906381828),(607,1207024624592855044),(615,5839167553),(616,138554371768461),(620,108211478896886720404004943),(624,402911604467305548626650698080924291088388),(626,138555109933176),(627,138555175993409),(628,1085494517682479270),(630,136902083248192),(633,72846304000439192561197189),(645,8892375591354986143917),(646,12396716470724299653136),(647,122407871739043814562168848),(648,9150598488687086116984),(653,84633957858870501090525209),(660,886467830881751647515994398758),(669,8892344072205713514641),(679,16913465568),(680,1085491219684466847),(682,963870386418819095),(697,1387137825644027909),(707,8322211925),(708,136353804124257),(712,977365239832690760),(713,9150634525732254580777),(714,15237402456538739040278),(721,1040449724912705683),(723,1040450275608436886),(724,391858251249270815),(728,33249260523575288963399721),(730,136905304703076),(732,1121520017039032473),(733,13134545706772720951337),(743,72543851202621599487598737),(744,9335169515514951745656),(745,999919528094982301),(753,31435023117833409923325960),(754,1139543210634739869),(758,106114683756605),(759,1139543211977056444),(766,136354475212865),(778,869299743725289634),(791,1387144423049437213),(803,107599010140684363212816420),(804,17614360279953616567925543626128826393),(808,1013430327178862751),(814,1022571721747150195295640870967),(817,2150183032292206961375767593132057),(818,1085493418036633776),(822,1387177408398270493),(825,1040450275608043655),(843,1135044005563695168),(852,6510272597),(855,626470505776470883335402676381),(856,9150598491985956544632),(858,16107700349),(861,138555176222816),(862,99135754491495030840303621),(863,13023815693936053395461),(864,1387177408666705956),(866,563003285574426646),(868,2039860),(869,13134568225872583925796),(874,11363757328498919055401),(877,13429788193594314162220),(893,13503521126143398363182),(900,131407076245678),(904,99139628402332699426365465),(910,138552828133500),(914,8117414155484079988869),(933,11363649245956354228265),(934,4612122915425703354393),(935,436879403981725721),(939,1040455223679312073),(940,1085493418036633764),(943,1121528261563514934),(945,7221379655909367276171702131302441),(950,32039670540121858879045636),(952,37480832969660160073408558),(953,2213847999418753818632),(956,74962293160179210921418872),(957,1540281106178498585),(974,30528070408622419048923161),(976,1085494519158989007),(982,1769950938648330244),(983,1787965337157812228),(985,124824173590529663033212935),(986,1823994134176776196),(987,1842008532686258180),(988,2150158270771006118234128973406212),(989,3210116313280386695193),(990,3514653),(991,3547445),(993,1116993323170463808),(994,15384953880132746133523),(995,31435797935126603150802980),(996,28412966863738020437475350),(999,3481873),(1000,3800421137435417001991),(1005,3800421132487614603289),(1008,3449113),(1010,3514649),(1011,3547417),(1017,3416349),(1019,139104864895060),(1020,3547421),(1021,136352327770232),(1022,3514655),(1024,1261030437598470161),(1028,1121520016703283359),(1030,37780887443024900887027720),(1036,7084252354570109820981),(1038,3547433),(1039,125732343802867218601263118),(1042,614091105568179117805731045469),(1043,1819512527466643500),(1052,26297162157928486757777430),(1062,3547447),(1065,307041168638452088749129302044),(1066,119688268305299409180672066),(1068,2693472361880909766681),(1070,136901479104536),(1072,16711950460),(1075,123709958062285),(1079,1085491220020134033),(1080,15385147561308760498229),(1082,74962293160183062567575672),(1085,3481929),(1086,8892253978219175354504),(1088,16711950449),(1090,14610298737421724516418),(1094,1040453574210543817),(1098,229263006146642),(1101,3800421139085892550678),(1106,3514711),(1110,68916594038346598693904425),(1122,15385052987366054699085),(1123,16710893633),(1124,3481957),(1125,15385039467770274086965),(1127,93997782959226897801060393),(1129,3481959),(1130,257515709381291294091886379016),(1132,136904230830164),(1134,6896712543703828633564471602970649),(1136,1121513969188003924),(1139,1085491220154228889),(1141,1860053722890649650),(1149,27808503967427209403219985),(1154,6247244621162532862840330510188548),(1155,6247244621162532862840330510475270),(1156,74961702841846459052318840),(1158,3383679),(1159,1117012568181407864),(1165,8892371098751414640836),(1169,1531279404348096585),(1188,999917328065290399),(1203,12544348975607361216585),(1208,9335137996365679403184),(1230,9335137992515777699993),(1238,1080990367828746281),(1239,8892375592454497632431),(1243,1085491220020125897),(1245,1085491220020134093),(1251,103669226418631032005124134),(1253,124825465155388385798840342),(1260,99135643833552435346219033),(1271,900803498021822473),(1275,14647043593583743614985),(1287,1261048032200433681),(1299,8191322748762079879322),(1340,1139543211641413805),(1343,586853704731496090487578239174),(1345,812155769086766438446113415176),(1348,3210012724991399206943),(1350,1116972980930379896),(1359,6004321182859828938078344638955526),(1368,8302030241949530955840),(1376,1387137825308483613),(1383,5030587289350263811487800436637816),(1389,1013427027301343385),(1407,1540282755446382614),(1409,3416421),(1411,28412966809682178847457288),(1412,591766774650192435390859231254),(1413,169328817659957),(1414,3383639),(1416,3383607),(1418,1265545583842967574),(1419,2287643992258695602198),(1423,1540287703517159497),(1425,1540282755446104086),(1427,11437373172956055117855),(1428,186923151450197),(1430,1013428127551529110),(1431,84120693112872),(1432,1720435537103970366),(1434,869299742987010207),(1438,31133234447846165530992665),(1445,9335169517714511872120),(1448,3416405),(1449,188567922065416),(1453,65974992961560),(1458,262470492037476332793527459884),(1460,436899747228983366),(1462,169328482099236),(1464,1139543212245614780),(1465,16979525716),(1467,262470492037476332793191841836),(1469,138555109081185),(1475,3416373),(1476,126039851738175487900819497),(1478,2213848007115335213078),(1480,391859900516810783),(1483,15385071003414905135145),(1485,3514709),(1487,139102448975956),(1488,1013428126947205273),(1489,3383655),(1493,136355548954689),(1508,37783433354946639397535773),(1511,9335137996365947764900),(1512,8892375605649106927791),(1514,99135754586070623149301765),(1519,9335137974922853458065),(1520,2150190453584585897409895756611588),(1522,1540282755445891091),(1524,12581147876616525348872),(1525,1139531116677685405),(1528,76171219038349435975631020),(1533,391859900516835359),(1537,8412616123095850721344),(1541,391851654179627039),(1542,76171219038349435975893196),(1545,3514697),(1547,186923151433779),(1550,1139516821281816738),(1552,8191210155471250104470),(1557,3394583760613008416790),(1558,4501446954581060010003),(1561,8191345273908451582099),(1564,153940822065177),(1565,123709823844559),(1577,93695551328666361425813529),(1586,3481897),(1587,257506036793998641153001570312),(1594,10367484533577982648346),(1595,89464237222577360865640456),(1596,33551491928950896100589612),(1597,89464237222577360865640473),(1600,1085498367650930864),(1603,3800484172986658979881),(1606,12618036865012607475737),(1607,124825649627337670324174870),(1608,14905446626656480772125),(1611,138555109081201),(1617,423388948346871830),(1618,614091105568215151004958228632),(1623,131951596904472),(1630,1085491220154351823),(1632,1085491219751690447),(1633,1013428677374484637),(1634,1013430327178879133),(1638,131955623436372),(1640,131951999557662),(1646,72844901930781153829314717),(1647,72846488539945770031890625),(1650,1022569303526504009374862876676),(1657,8892402627796627103889),(1665,8892344050210917417096),(1668,1396146124410314777),(1670,138548666179608),(1677,1085473625552068770),(1678,139104864895076),(1679,12618036868861838114889),(1681,4612077878327770497053),(1685,9298185943824139460677),(1686,154487558414404),(1687,3394583752916427022344),(1688,3579051193653321211912),(1689,1878047778421571637),(1693,1085491220020011161),(1699,1261025489930362899),(1700,2150190453584401461496005454520324),(1702,9150589481488032718968),(1705,108202919607636519910301769),(1709,119996218070693340481052697),(1711,15237433991081979469849),(1716,16913399929),(1723,1261030437799796741),(1729,13134568226422474448964),(1731,1261055726500159513),(1735,1071984270166909129),(1736,1085491219550249117),(1738,99135754491495030974652441),(1742,89464348029139843910148101),(1743,1040449725718405270),(1744,15975344272682642743337),(1745,968378385771577503),(1746,1261048030589820950),(1750,1261061224058265622),(1753,30528587061584316315541529),(1756,7121298993149788831901),(1757,16644571233),(1762,1085473625820594321),(1764,1040453574143418569),(1766,1117009263874203713),(1768,9150670547930928717944),(1769,136352327729239),(1772,136347764326487),(1773,1400675013140848681),(1776,14462706768234515324934),(1779,16913399905),(1783,574473094970082798742581878982),(1785,8892267488468435869836),(1786,26297272838395678129823769),(1789,107599010100150317097787465),(1793,3456759802610970293228846808983953707041439748),(1795,1062184593451192378466970574870),(1796,986407080079646870),(1798,9150566960191495512184),(1799,1531279404817883141),(1802,67102983763327300746215558),(1808,1085491219751674061),(1813,8892375604549595537584),(1815,28412966764657727915630614),(1817,12618036865013211799574),(1821,1387177408263913501),(1822,4219219100147671792619265513889928),(1823,1531279404817883209),(1825,465523892125557326400555437718122614956036),(1826,272378244514564324466885181462),(1830,8892393620598513279152),(1832,1032518465439133596885661024309),(1835,1013430327178879126),(1840,74960115971417532077940758),(1842,3579051193653321211926),(1845,8301967182757513912470),(1846,1085491220154261661),(1848,1261061224729354257),(1850,4612068869479248314397),(1852,9150485859658302169097),(1858,8892344075504718635209),(1859,1085491220020109513),(1861,3984960646211910934569),(1862,196266852524068),(1864,1085491220154384529),(1867,11437481273091007356953),(1875,1139540462862344349),(1876,31435871731111196889522201),(1878,118761685901462),(1879,4501446951832616607794),(1882,136355549544568),(1883,15385134050509878386741),(1886,9150598491986426708088),(1888,1396146124611641369),(1890,8892199942722309013666),(1891,9150292209824074612856),(1893,138553499222100),(1895,1387177408264028189),(1899,206716306792489),(1904,25692699261630871540932613),(1907,1387164214124494889),(1911,3468379745756368855065),(1913,1387144422915194909),(1914,262470492295739760873408970758),(1917,11437373172956055117849),(1918,1540278906819698713),(1923,9335137992517186986129),(1927,15237474523479968129046),(1937,11437445230550093045801),(1939,1261024939771830280),(1945,1085491220154384591),(1952,138554573062240),(1961,2535563671855448907461402672087084),(1962,105563317837848),(1974,15033958525),(1981,1540353673946374166),(1994,72844901921765158481551517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2687892 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc11d80bf05a5 0x61e980011b72 0x264456080430559 0x49c57a8a8f0002) (w 0x10e52789010f7e 0x26d402180ff0559 0x240404e881d0176 0x1a540378ed7024e)) (q (w 0x54005808700a6 0x8d400181d901c6 0x22c01bc783006e 0x2314104876c8087) (w 0x104c2a283eb048a 0x1bc34a8d2b13b2 0x14e5a88ae115ea 0x4540d281f70245))) (q (q (w 0x7641ef861301d2 0x1a5400580030c9e 0x62411a804300de 0x540718037052a) (w 0x23e402982108007 0x23fc60989010fce 0xabc00181270e92 0x1a5400a81d90882)) (q (w 0xa540c4800b0086 0xd3411a80e3006e 0x4ea001c783006e 0x160431486250b96) (w 0x18ac266800e806f 0x10e2ba817900fe 0xdc03f84f1001d 0x10c1078581041a)))) (q (q (q (w 0x61413187211c9a 0x546b4852701c6 0x2b82029c0030016 0x1e0c1298aeb119e) (w 0x131c48d8cdf0d56 0x10c03f862b001e 0x8442ba855102f2 0xabc6b48527041e)) (q (w 0x2c00a878b0056 0x14c071800308c2 0x94c6ed8ae0810f 0x13c4606869f0f06) (w 0x1d0403f805b001e 0x21c2c0820d006e 0x149c01582af00a6 0x540058d690f16))) (q (q (w 0xde001846101c6 0x35a410785510089 0x543c5802b055e 0xa5400184610016) (w 0xae02980e3006e 0x67c437804f0111 0x13cc13e844f0462 0x15d4029802b0d3e)) (q (w 0x2c6b4820f0a4e 0xdc14a8003002a 0x13c4308402b81c6 0x18a403f8c0d00b6) (w 0x1e0c04b40459c42 0xc01b802b054e 0x3a001c00b002a 0x4c080400b817a))))) (q (q (q (q (w 0x36b2006c017001a 0x10247284013821a 0x5e290800e802b 0xae188853511d5) (w 0xde370809f0325 0x2062027c3090da9 0x3bc07340538712 0x13404084c308fe)) (q (w 0x113c6cf84890906 0x13600684190ade 0x36a03fc2671c55 0x3a005c87d0016) (w 0xa4c43e800b0a32 0x9941158b348017 0x9745f58bdf0016 0x5cc0e3400b801a))) (q (q (w 0x2fac1f18ec5001e 0x2f3a040c00d074e 0x2b7c20181ff04ce 0x2e1c4658d33063e) (w 0x3b4339801a810f 0x2263848c808037 0xcdc119826104b6 0x81c74685ba8117)) (q (w 0x2763a08ade812f 0x5c04fc48508b9 0x231a00bc1350b72 0xf8456440bb8f2a) (w 0x1d405d87f6817b 0x148419d40bf8176 0x36e1748353121e 0x181c7368f33001d)))) (q (q (q (w 0x39e1f08d1c81c7 0x3a606d85751546 0x2a8c00a87df141d 0x1fc01e866f15be) (w 0xe6c4a080cd12e2 0x1794371852101a6 0x341748353121e 0x21f40e18c38802b)) (q (w 0x3c1c1498607024a 0xf64b58a0f1282 0x3c06284550065 0x3c1c14483e901c6) (w 0x494372803900ae 0x19d42f7877515d2 0x1f7c0438e5106fa 0x1cec56f8409007a))) (q (q (w 0x3a400a85751546 0x2eac00ac00d12d6 0x2fc3ca8ad30b66 0xce05d80750176) (w 0xe62bc80db00e9 0x16cc3ca8ad30066 0xce05d8bab0176 0x9b202bc3db06e9)) (q (w 0x8dc19b407f87be 0x36c1b0855d0116 0x4942f780570c0a 0x1e4c57c807f0c0e) (w 0x2bf202bc3df00ea 0x2a8c2e383e11a3a 0x2b4c2b68575156a 0x2ec019898f0f2a)))))) (q (q (q (q (q (w 0xba41a9800e80ff 0x2fe03a808b86de 0x2b4c019805700fe 0x1fe2d980bb0f2a) (w 0x2b4c0198057017d 0x2fe2d980bb0f2a 0x1f7c5078e911281 0x2a8c2e38afd010e)) (q (w 0x2fc2b68575156a 0x263c4b5838700fe 0x1e54569803300ae 0x2ec5d585b30176) (w 0x40c0988e608067 0x21e2bc80da80ff 0x2b4c01985b31756 0x2ec03a87950176))) (q (q (w 0x1ccc39b8eca8067 0x296c2de8a68817f 0x6042de80bc818b 0x31439a80b904f6) (w 0xcc39980bf0a7a 0x31452b40bd8e16 0x3a2c1f38240817f 0x2f43998de6818b)) (q (w 0x29605e8733014a 0xfca05ec38d0839 0x1d3c4d940cd87aa 0x38e052846281b7) (w 0x341d380cd0d5d 0x3b613f8a4c81d3 0x3a4077c9b30e9e 0xe9c7ca40e984c6)))) (q (q (q (w 0x243a07fc00d14f2 0xb7c233828902f6 0x2e24365866f15d2 0x250473887df1606) (w 0x1d3c526861517be 0xf8455180ff1366 0x1b3c56f80e9040e 0x29e475383e316e2)) (q (w 0xe9c4b585b301c6 0x1cf455a85bf131e 0xcc0528a6715a6 0x2945698b7b001a) (w 0xe0c1e18b76814b 0x38e0868137162e 0x434071838d026d 0x17410c8e7881c7))) (q (q (w 0xec0088a4c81d3 0xee20586bc8023 0x299c090c011192d 0x2be405280330247) (w 0x235421b80e28263 0x2ad2071c1d7021a 0x2bf44c785c7024e 0xcc53380a50022)) (q (w 0xe1448741378262 0x4fc4d981419cda 0x14544a0827f149a 0x16cc09b86271d22) (w 0xcc53380a512d6 0x1d9c699413f8262 0x2ad47608409108a 0x2b7c13f8127149a))))) (q (q (q (q (w 0x181c09289b304de 0x4457e896b027e 0x2940198a670262 0x52e2d989b6827f) (w 0x5f60ba8a270551 0x60663c83c90581 0x88416c810518cd 0x11d421b885516ee)) (q (w 0x21ec05e823f0076 0x146c3ef87e3170e 0x243c0be89b303ae 0x3a4427c85151282) (w 0x2bc42d98e6d0c4e 0x16dc4b5806f1516 0x4dc0938ab50b86 0x4fc340801115fa))) (q (q (w 0x299c098814b1546 0x1eca01dc0a50066 0x8146a4810b0166 0x1dcc18c8907086e) (w 0x1e041e487671ea6 0x243405e823f18f2 0x146c3ef87dd170e 0x2a8c0378a8b15e2)) (q (w 0x2ce3a885c30b6e 0xc1c05082d10e11 0x2cc0eb8941050e 0x4944d985210dbe) (w 0xec2f486050c0e 0x2b7c0088afd15d2 0x4dc0938ab507c2 0x52c551896b027e)))) (q (q (q (w 0x2940198a670262 0x40420182148077 0x15ac2198c3308de 0xa246dc86e10666) (w 0x1f8c0bd887b1a36 0x293428d83cb05be 0x5f44d9885903ae 0x3a4448784f91282)) (q (w 0x1a640378e6d0c4e 0x2ad41f08adf0f42 0x34551896b024e 0xdec06080f68167) (w 0x1f8c632824f03fe 0x250410d81d70a36 0x346c18380af0c2a 0x156c1cb82d505fa))) (q (q (w 0x18ac37f8723149a 0x148406186df10b2 0x180430381251366 0xec3d086990166) (w 0x49c55a83e115be 0x2a8c09f806f026e 0x299c4b581310296 0x3405280330b66)) (q (w 0x33342e3819a8077 0x2ce13d803a815f 0x1ad405288610075 0x1cdc05740b38166) (w 0x29401d87330106 0x24fc0718a4a815f 0x1e141df8ae715da 0x33442db89ad0256))))))) (q (q (q (q (q (q (w 0x1cdc6668343195e 0x13e409d84ad13de 0x18ac6628607001e 0x2bc31285cf1876) (w 0x2401987330106 0x2cc2d9803b0aee 0x29401d8061014a 0x1b3c0c5825680c3)) (q (w 0x81c640871905aa 0x39342b08a7e815f 0xb2c16782c5066e 0x3a057c0af0e12) (w 0x18409a809f1376 0x16cc052803b0aee 0x15341f085908077 0x16bc48740618076))) (q (q (w 0x250204fcead0ace 0x4a40db872503ba 0x68c0b0809f0206 0x2ba403086731d8e) (w 0xf1c2fa83091d16 0xd0436789b3149a 0xe9c1f18ea701fe 0x2b7c5b985bf131e)) (q (w 0x2bf423183570e76 0xcc533803b0b66 0x186569878715a6 0x27e0198b2f0075) (w 0xd0452682410139 0x15e407a801b15d2 0x171c55a838f013e 0x299c01d808d15fa)))) (q (q (q (w 0x2be200dc0610066 0x20f44648647024e 0x2b7c3a5868d040e 0x29343a084030612) (w 0x2a8c00d83410a96 0x171c1c78ab5054e 0x23457e85790b66 0x27c0198a670076)) (q (w 0x15e408b401b80c2 0x2960468c96813f 0x30604f80b395f2 0x299c030801b131e) (w 0x2fa00dc03b0066 0x6c1ad87370e66 0xc72030c0330076 0x13b2061c6f30b62))) (q (q (w 0x25ec39980830b8e 0xb9c061408386b6 0xd2451a8a650b9e 0x1841258083002e) (w 0x6c2bf835b014e 0x16cc019803b0292 0x1f9c003814e802f 0x6e0f288bb0d7e)) (q (w 0x2e1c58880271c05 0x132013c5350716 0x37241358d4d0c16 0x307406a8df28067) (w 0x141c4a08dc506fa 0x1fcc45d861909f2 0x2c5c3ef87e70efe 0x1d3c4d981e5029e))))) (q (q (q (q (w 0x19c698403b801a 0xebc01d404d8816 0x15340268007162e 0x7945458af1002e) (w 0xf041e280268077 0x2e3461587df0fba 0x794732814f162e 0x23c68e40278612)) (q (w 0x1cf455a8027000e 0x2a2c57880170a9a 0x2dea013cb7b131e 0x9c076404d8e7a) (w 0x9e4b58ad315d2 0x2a8c39e803b1569 0xee13f8a4d15a6 0x18645b284ff1281))) (q (q (w 0x1dfc1c58533010a 0x2e346158403081e 0x23c0038e65162e 0x2ad439d801b15be) (w 0xc2401d844f0066 0x5c2a6827f149a 0x2b4c0f28a8b15e2 0x118c013896b131e)) (q (w 0x2dec4b58ad301de 0x704038400795a6 0xd42b28599030a 0x7ac58b86e50206) (w 0x243c4a083af166a 0x3346a6800b07e6 0x2b4c4b5873d17d6 0x118c1f183a704c6)))) (q (q (q (w 0x2b4c06d800d000e 0x36ec27280ed12d6 0x305c773400795a6 0xaa2005cb8716a2) (w 0x20200dcdc507a6 0x9e15483d3027a 0xc2410d82b71499 0x1cec56f879d18f6)) (q (w 0x1bc0aa87e318ca 0x8140b387b88067 0x1fcc3b98199033a 0x5543ef8b871582) (w 0x88c3b881448077 0x1cec56f868d172e 0x13ec283803b0702 0x26cc2fa86190a02))) (q (q (w 0x2a2c57880170066 0x1f8c63287df0e16 0x1bc0aa87e71176 0x2a8c5bd875d03ca) (w 0x3417a801a8067 0x6cc26d8b308077 0x2e6c0cc88dd0a86 0x18618f883f0f7a)) (q (w 0x1efc46481830c89 0x227444c84b3095e 0x1f7c10388dd110a 0x92440f40718016) (w 0x2dc36d801f049a 0xf24038848f09b6 0x1434030838b1922 0x237c3da85f50c32)))))) (q (q (q (q (q (w 0x26cc6ad8d47111e 0x17402f852b0076 0x53c73881551282 0x1f7c45a89111aee) (w 0x1cec56f82070016 0x5c3ae873d156a 0x7943858a8b15e2 0x263c533803308c2)) (q (w 0x25ac569800708c6 0x2b4c0708ad316f6 0xce0268ad2803f 0xf8456f873b16f5) (w 0x2a8c5698033156a 0x38f45ef4033800e 0x174526852b060e 0x39c40aa80131282))) (q (q (w 0x2b7c0ed800b0fbe 0x5c013873b1366 0xcc0268ab514ce 0x2b4c0038463003e) (w 0x2b4c5bd800d12d6 0x3c9a003cad301c2 0x1a005c9411cf2 0x368a009caf90246)) (q (w 0xa2200fc9490cc2 0x3459a4027801a 0xee0068d1a8067 0x1852026c00d0341) (w 0x3419c405f801a 0x1c60068cdc80c3 0x36e2014c00d0051 0x14b40cb400d801a)))) (q (q (q (w 0x38fc2258adf1282 0x1dac3678127156a 0xe3c00980170ea2 0x242c41f8b9b0fca) (w 0x2bf41848ecf0f7e 0x25ac0038a670022 0x181c28a81408103 0xcc380800c8107)) (q (w 0x189c03d87210d62 0x181c13182670106 0x3a440ba8e1480f7 0x15ac358890f00a2) (w 0x86c08180730156 0x2ba4193832904d2 0x7fc1f98091075e 0x2c2c5b6837d0eca))) (q (q (w 0x226442687bf1192 0x2b7c2048549113a 0x5c3038e6d00f6 0xc24131801115fa) (w 0x2044c78127156a 0x1c53380131546 0x202c20480e480a3 0x2d4414e82c90a92)) (q (w 0x211458a822f170e 0x26cc760810d078e 0xc24545801700a2 0x4c5518127156a) (w 0x4a028c96b000e 0xa1a039c007024e 0x12e02580d90192 0x146533805101d9))))) (q (q (q (q (w 0x98c0c280431c99 0x299c00980510a4e 0x1ee1548051800e 0x3c00f829f04a1) (w 0xddc2d68055004e 0x6f40e581cf073a 0x181c1e9801b0c4e 0x25044d9852d060e)) (q (w 0x146c225810303a2 0xe3c12c87df1b4a 0x4457e8017031a 0x1ec0038a670026) (w 0x1cc55a83e115be 0x6e028896b1546 0x73c48787a100a9 0xf4c09e817d1cda))) (q (q (w 0x2b7c03d80130c0e 0x2a8c0398ab507c2 0x299c00d898f00a2 0x13e46ca401f800e) (w 0x1934358866f0c4e 0x15ac3708433006a 0x9e1f9833300be 0x2ba405682270301)) (q (w 0x13543d0876d16ee 0xec179817b121e 0x2bc4736802705aa 0x602013c5331516) (w 0x2ddc16a8be1015a 0x2c41f98ae90eda 0x1934049805f0d32 0x148436f84d30146)))) (q (q (q (w 0x9c30281250d62 0x14d4299831b03fe 0x8fc2a1837d0e5e 0x9643e7887b017a) (w 0x102c2028b8716a2 0x1f7c3f187e10806 0x32c0eb800b1a5e 0x2bf45458af1002e)) (q (w 0x1ec03780130022 0x1cc55a83e115be 0x263c028896b1546 0x26cc0038a670036) (w 0x7fc01b400b803e 0x1cbc6e2831b00be 0x2d4412c854306fa 0x1bdc4834027970e))) (q (q (w 0x22743df8781017a 0x13543d083bd15d2 0x1d445458af1002e 0x1b7c050804a806b) (w 0x5fa01bc3070a5a 0x37143c0805f0de2 0x3a44358803506fa 0x6bc0d68037024a)) (q (w 0x24446d2851b0216 0x14b418380270fbe 0x5c3a8800b1282 0x299c009801115fa) (w 0xf8456f807b000e 0x25ac5518073156a 0x26cc00d898f00a2 0x10c66f400b803e)))))))) (q (q (q (q (q (q (q (w 0x299c13e81790a4e 0x2c00986ab000e 0x31e401282a08037 0x7e2dd86770c5a) (w 0x113c1a8819f0c55 0x1b6436b801f15d2 0x2bc400b87510ed6 0x15d415384611516)) (q (w 0x2bf44c7838f0a4e 0x5940b18adf0022 0x242c0cc819d05da 0x1efc5d188c90f7a) (w 0x38ec41b883d107e 0x74400d8adf040e 0x2bf400b898f071e 0x15444d980510022))) (q (q (w 0x1c005801314ce 0x1c005851112d6 0x2a009cbab0017 0x1cec03a401b8f12) (w 0x19d46c140258016 0x8b43e68ae9097e 0x293418681ff13ee 0x3bcc18f819d0526)) (q (w 0x39e4033806b0c5e 0x1efc3fc88c900ba 0x102444e88991a5e 0x25ac5518a8b1c7e) (w 0x6c57e4027870e 0x2b7c0138b730037 0x5c4c781d3004a 0xf2013c0130016)))) (q (q (q (w 0x1cf455a84091a5a 0x1d40058007002e 0x4c013802515be 0x1f7a012caa30016) (w 0x9e55a851b04b2 0x176402b808b1755 0x6c003856d0016 0x263c0e98387004e)) (q (w 0x25ac012800b002e 0x1cf400a8ab4804b 0x2c00385e10026 0x960058075004a) (w 0x3a1201ac44f04e9 0x940bc8b4b00ae 0x6c009800b000e 0x2c2f080148037))) (q (q (w 0x6c00982a7156a 0x2c03a8007004a 0x2e53380b3000f 0x2a009c4651741) (w 0x299a005c4631756 0x2dcc5bd4015814a 0x9659780068037 0x2a8c01bc0e716e5)) (q (w 0xf6569802516f6 0xf1c3be80131365 0x20dc5888ba31e46 0x293459786811616) (w 0x2ba44c7838f1546 0x1c01e808d15fa 0xc8412f401394ce 0x3824252404b800e))))) (q (q (q (q (w 0x15e4303812d093a 0x17a44334051811a 0x395c378800f0f02 0xca410d81030cce) (w 0x1444d983c7064e 0x2c4448686990ea2 0x2c2c0a1883715be 0x29340098309165e)) (q (w 0x49c1c78ab50096 0x15e40468afd1982 0x263c0038a67007a 0x1e54009caa30016) (w 0x21c6608b4a807b 0x1d400385790016 0x4e01e8ad30026 0x26ca01ecb4b010d))) (q (q (w 0x3c8c2e883c703fa 0x1d0456f8ddb018a 0x12e5268013000e 0x12c55a82811a39) (w 0x2dec0128a4d15d2 0x58c00f404b95a6 0x67414c816702ca 0x23243de86cb0332)) (q (w 0x20f441f840f1746 0x81c18f8097106e 0x299c1a0804a803f 0x12e56980e1000e) (w 0x1462be812d0b4d 0x20dc58881e30651 0x2bf439d8adf0322 0x293418483c70f0e)))) (q (q (q (w 0x113c02889b30afa 0x4c0258b2f15a6 0x2b4c0fa8795000e 0x12e00380130096) (w 0xa6c56f828104bd 0x2d4660890f06ae 0x2ad4003857d0016 0x2ba4009804b054e)) (q (w 0x2cb401e800a80a3 0x12c4c7800700fe 0x14453380750026 0x1dc2798a8c807b) (w 0x12c293803d0b46 0x1c00580130afa 0xa3c1e088528027 0x19dc1b682410562))) (q (q (w 0x2ad439d8adf190e 0x6345788afd0e7a 0x4c5338341149a 0x2b4c3c38025000e) (w 0x30401ec5fd15d2 0x3ad4025c0070026 0xe466086b080a3 0x15e40258a6700a2)) (q (w 0xe60038013007a 0x9656980e10049 0x2b4c012803716f5 0x1c00a80259546) (w 0x9404f8bab15f2 0x363a00ac013000e 0x37442ea8ea70e1e 0x1cf41f1873b1bde)))))) (q (q (q (q (q (w 0x36ec34f844f0afa 0x2c009878715fa 0x2b4c00380150072 0x1dc0758a8c8027) (w 0x2c34f80130eae 0x542be85a3089e 0x1ccc003c0070072 0x1522009cde70017)) (q (w 0x89416d401597d2 0xef2012c7bf109a 0x1cdc00340378222 0xaec11f8e028073) (w 0x2e8c3a883090056 0x1aec13d86b48057 0xf600380130016 0x89444e88d70a51))) (q (q (w 0xf842da404b804a 0x2c35d87851566 0xe4003803d0026 0x2c02c8a968017) (w 0x2aaa005c0070026 0xc840958ad90096 0xefc0dc80068073 0x1c463800b08c2)) (q (w 0x9ec534400b8026 0x4e00387870e66 0x22643df820b0055 0x1f1c422889d1126) (w 0x300c0f682e30a92 0x18b433a873714ae 0x254c52f8a6114ba 0xc24095827b14aa)))) (q (q (q (w 0x1aec39a80090642 0x9e451a402b8e66 0x5c009802b04f6 0xf845564013800e) (w 0xf6004802b95ae 0x7c444e86f5006d 0x2aac03780250072 0x4ac184896115b2)) (q (w 0x256a012c2250642 0x9601281770502 0x28f201bc3431485 0x2e401b83e10686) (w 0x1a0401240378e16 0x1c2c05c8735007a 0x1cd401b40258e6e 0x4c00b8737004a))) (q (q (w 0x22b2012c0070016 0x1c01287350e6e 0x2ec00340138026 0x1e1c01140138026) (w 0x1184003800b0e16 0x10c00c40258026 0x1cd439980470a4e 0xa9c004857b0d66)) (q (w 0x74400f401982f2 0x7e528897b00a6 0x24ac7428069015d 0x266c00f80d30bbe) (w 0x6412186771012 0x295c52e804702f2 0x296c15385270e6a 0x840118a5f004a))))) (q (q (q (q (w 0x1acc3998009002e 0x4c23080b90af6 0x2ec003800b0e16 0x34344a94017800e) (w 0x118405c8733002e 0x1c005870b0026 0x1e541ad848a8017 0xa041a48a348027)) (q (w 0x297c52b873514ba 0x1cdc463835b0012 0x1c005824b0026 0x2b4a005c589000f) (w 0x299c57c800b0242 0x1c6ec8ac48027 0x2be43c98012802f 0x1f743978f0e8027))) (q (q (w 0x7e00380628033 0x2e1c2ca85ed1615 0x8e0a887df0fba 0x9624c85151211) (w 0x148404d85d3121d 0x55c00c8150806f 0x2a8c562827f00de 0x31e200cc96b000e)) (q (w 0x2f458f84750a06 0x2c34647887b047e 0x1f7c3ee87e3170e 0x1a04037843902a2) (w 0x2fc43168b088073 0x17a43a08adf0b26 0x263c2ed84390c4e 0xf65518ae90d02)))) (q (q (q (w 0x2b1454580391281 0x2ba44b580071546 0xe8c01e403995fa 0xe4183852d1b8a) (w 0xf4c00c898f04fe 0x272c32e4019949a 0x3e441b877d0efe 0xe6184838f1d9e)) (q (w 0x39e4074809b1d21 0x213474b8e44807b 0x2b7c453862d0cea 0x24242f4826f06f2) (w 0x2b4c21c80130c4e 0x2a8c4b587db037e 0x9401b8007158a 0x4c01c898f0bb6))) (q (q (w 0x2b4c551843912d6 0x640038ac5037e 0x299c00981bf15a6 0x2b14574801f15fa) (w 0x14b43914019800e 0x19c3bf8ce4806f 0x3b3c0ab80f9106e 0x3201cc309071e)) (q (w 0x2c4437f8efb075e 0x10cc10d87dd0cd2 0xf401181f102a2 0x9a401c898f0bb6) (w 0x2bf43278aa304c6 0x1c0098ac508e2 0xaa44b58a4d0612 0x38ec103809c8047))))))) (q (q (q (q (q (q (w 0x1c562847115fa 0x8e201cc7df170e 0xec030802501ba 0x1c00085db060e) (w 0x263c01c81508003 0x8c13f806f0002 0x4c00c800b15a6 0x664b58aa314ce)) (q (w 0x3bec58582630bd9 0x381c425883f00fa 0x4c5788a8b149a 0x1c562896b14ce) (w 0x2b1436285868047 0x209457f4039800e 0x1f745a88b0d0a86 0x2b4c13f8da50fbe))) (q (q (w 0x2ad429880230072 0x299c0098ac50032 0x664b580071546 0xec0b981c70471) (w 0xa5a011c3d3060e 0x1cb410282011746 0x112c40687730fba 0xe3c340806f03c2)) (q (w 0x164c1ce80888073 0x26c3a083071b8a 0x25040de8ebd1d22 0x2bc4545898f0072) (w 0x4457e801312d6 0x1c5628ae90872 0x39b456740399546 0x2e8c04c8040807b)))) (q (q (q (w 0x233446187bf161a 0x81c66f86cf0c82 0x1d0456f85930c5a 0x17a404d84ad0a42) (w 0xe42ed8025007a 0x2a2c57484390d02 0x1c5518ac515e2 0x112a01cc01312d6)) (q (w 0x5842d981e118ea 0x6f40e386271282 0x25ac00985150c12 0x73c0b7809a8083) (w 0xeac56f80c70d32 0x1dcc0ff82070272 0x25ac009894103c2 0x10d4287404b871e))) (q (q (w 0x10345ea881308ee 0x319443d84e1153e 0x81c3468e3b107a 0x26c256874115be) (w 0x3af402580cb1d22 0x44c7838f0082 0x9fc03780390c9e 0x2c569801115fa)) (q (w 0x2a8c009870b1516 0xf4c08481130206 0x25ac00c8115149a 0x65338007158a) (w 0x10e42c385bd16d1 0x196a01cc007158a 0x1cb446887bf05e2 0x80c73a8259113a))))) (q (q (q (q (w 0x161c298838f0b8e 0xf443a862a8083 0x1a04020898f0d62 0xe456982cd04fe) (w 0x2bc45458ae90872 0x44c0818aa30026 0x6408a8a4d07a6 0x2ad45338ac512d6)) (q (w 0xe600380010b2e 0x7844a08307006d 0x171c02480270d9e 0x161c298896b071e) (w 0x4c0038ac5156a 0x263c011800c804f 0xb7c3548ad3004e 0x9fc1f08adf0d32))) (q (q (w 0xf4c0008ab50072 0x640818115149a 0x25ac0038ac51546 0x161a000ca670026) (w 0x293400d80198e9a 0x6e0038ac512d6 0x149c3a085810089 0x32945868f7a804f)) (q (w 0x26bc58586b1106e 0x4541f9800d06fa 0xc24691898f04c6 0x4c0c28027156a) (w 0x2bf44b58007158a 0x21c442240378022 0xebc3318efb0c5a 0x9c55a8531006e)))) (q (q (q (w 0x2b145788a8b030a 0x1c526801312d6 0x2b4c154801115fa 0x45338ae90036) (w 0x3428580328037 0x1c840e086ff121e 0x263c08e82a904c6 0x149c0138ab51a46)) (q (w 0xd4457e800b15a6 0x2934184801b08e2 0x299c0098007158a 0x3af200dc00108c2) (w 0x9e74385810152 0xde18388011281 0xa443f38adf02e2 0x1241c7889d0d9e))) (q (q (w 0x4c5788a8b0406 0x2b14298801115fa 0x243a01cc96b000e 0x2b7c3558665135e) (w 0xfcc006837d0522 0x1c5628af11516 0xc444a87de807b 0x8c081800502a2)) (q (w 0xfc44a0817300d2 0x47401e83070076 0x9fc2938039131e 0x9c55a853107a6) (w 0x25ac0038ac50026 0x1f9c01b8e4c807b 0x80c024889d0d9e 0x14c40088afd0026)))))) (q (q (q (q (q (w 0xde4b58007158a 0x111a022cbd10019 0x1419a803109d2 0xec01183f102e6) (w 0xd4401b898f008a 0x9c55a803d15d2 0x2c569852704fe 0x4230801b07a6)) (q (w 0x6d2000ca670026 0x302c4d94005871e 0x1c56284390002 0x299c57480ed1546) (w 0x9c415f816c8037 0x4643f488e30df6 0x8bc3bd8be50f02 0x1f743fe88a5122e))) (q (q (w 0x10d46af884b109a 0x302c00283c71d82 0x8e2ff8751021e 0x2b1400d864f01da) (w 0x26cc385896b000e 0x4457e80130002 0x2a8c533800b15a6 0x29343ed80228037)) (q (w 0x2b1400089b30e16 0x2bf4009896b000e 0x299c0058ad30022 0x3232013c01b1546) (w 0x6c551806f16a6 0x2b1400089b3021e 0xc6574896b000e 0x7441c785ff1c5d)))) (q (q (q (w 0x2b1400089b3021e 0x2b4c0088afd000e 0xde4b58a670016 0x19ac16f83310019) (w 0x1a346fd403d8d32 0x390c395803d15be 0x2c8c3bd85530ae6 0x10d45c38b03161a)) (q (w 0x2c1c3ef87dd0866 0x4c5788a8b02a6 0x2b4c0088afd021e 0x6c0378a670016) (w 0xc4013896b1546 0x26cc2ff8037131e 0xf60038ac50002 0x11439186e100bd))) (q (q (w 0x1b5418940458d32 0x2c8c63b82230876 0x2c3463286c10aae 0x1f7c3ee87e3170e) (w 0x544024c20700de 0x2504296804515be 0x2bc42ff803d03ae 0x44d9810f0026)) (q (w 0x4457e8007158a 0x1bc533800b15a6 0xc844b58aa30036 0x263c018864f004e) (w 0x27455a4037806e 0x6a42ff8eef0092 0xdc183894103ae 0x9c19080310c9e))))) (q (q (q (q (w 0x4c5788aa30036 0x2b1400089b3021e 0x4457e896b000e 0x6e533800b15a6) (w 0x263c6c88bfb1569 0x26cc0878013000a 0x25ac0038ac50002 0x2c569801115fa)) (q (w 0x299c076801b14ce 0x2e1c0c38ade800b 0x361c55a87df0e82 0x25ac0038ac50072) (w 0x4457e80011366 0x6c533800b15a6 0x2412013c00515d2 0x31e43c087670792))) (q (q (w 0x245422980bd047e 0x229c45287e70f7e 0x328c77e85c30b6e 0xae408787510bfe) (w 0x364455a80318a62 0x2ba40028027131e 0x1c5628af11516 0x44d9801312d6)) (q (w 0x2c569801115fa 0x38ba002c01b14ce 0x9e08781d1071e 0x11402e84d11a05) (w 0x1f9c18381511c9a 0x29340eb88a71282 0x2ad45fd8eef15fe 0x17fc013898f1b22)))) (q (q (q (w 0x1184293800506a2 0x44d9810f0036 0x4c4b58007158a 0x2c569801115fa) (w 0x1e2400b400194ce 0x5aa000c001000b 0x14e43e2818f0b42 0x9dc41387eb0f6a)) (q (w 0x6e23f862a802f 0x3832013cb2f0001 0xde328862b1876 0x1d2002c005004d) (w 0x5d402640278e7a 0x26cc1e38a888073 0x2bf40ef838f0136 0x1c56280111c42))) (q (q (w 0x40058ad30b0a 0x9c533403d931e 0x1165268027807a 0x176c079802f0035) (w 0x2b4c2c2804502be 0x10b200dc0010016 0x16147108037028e 0x6c0138adb0bb6)) (q (w 0x2b4c0098a4d000e 0x243a00dc0010016 0x2412013c09b0072 0x13c1d783f306fa) (w 0x229c42687bf0652 0xc243e48553043a 0x245a017c5870a62 0x1a643c08ae91b42))))))))) (q (q (q (q (q (q (q (w 0x1b7c38f87230de2 0x2c5698521000a 0x2e6c4b38168806f 0x1d2c41b883f06e6) (w 0x1d441e0803715be 0xbc14187e91722 0x133c5338e6d0bd2 0xff42c38d23131e)) (q (w 0x14c47708a8b15e2 0x2b4c0028007158a 0x205201cc3090016 0x1a6412a8ae901a2) (w 0x1c8c19286f10cde 0x2b1436f80370e3e 0x2b4c2908005000e 0x35c56f40378016))) (q (q (w 0x1d4401c82e1006e 0x17a4017828300da 0x263c2678a671cda 0x2bc41fe85871a46) (w 0x2b142988ee11516 0x2c5698005000e 0x7141f9402f8612 0x39b4017837d007e)) (q (w 0x263c0128061004e 0x299c2c383091a46 0x2b4c0038ac5099e 0xfbc610402f8016) (w 0xb5c56f40378076 0x1c84367866f0d32 0x14c400286fd0e3e 0x3bd201cc007158a)))) (q (q (q (w 0x3c44e38541163e 0x3201dc4390a62 0x46c01d83af1cd6 0x2ba4340822503f6) (w 0x187c26a80370072 0x2bc42d986b10c36 0x348c4c7853107fa 0xc240058ad3000a)) (q (w 0x360038ac50b0e 0xbc01382191281 0x5740ad800d004a 0x2c5698d23131e) (w 0x133c53385870612 0x5640038ac50002 0x4c000812f0ef2 0x2b4c5518d23131e))) (q (q (w 0x161c52683090016 0x1c562801b156a 0x6e12f87fa801b 0x11c457e87890f85) (w 0x340008007158a 0x1d642858216801b 0x151c31b8adf0d56 0x2f24757883f1736)) (q (w 0xcf42d985310cda 0xf404d8d3b156a 0xc243c48a6711ce 0xe3c562800d000a) (w 0x18c57e8751131e 0x40058ad30026 0x18c57e801b000e 0x293200dc001000e))))) (q (q (q (q (w 0x18441728341007a 0x2bf43c48a67016a 0x163400d88e7003e 0x2c5698001001a) (w 0x2b4a00dc013000e 0x4006800b11ce 0x7c661809a803f 0x2b4c00d85270b1a)) (q (w 0x4009800d0016 0x13a411e81c0803f 0x1e043298ae900ee 0x3adc45289170ab2) (w 0x14c4422884b109a 0x2ad408f83c7164e 0xd046c88611149a 0x239c3c48a67016a))) (q (q (w 0x1d4400f89b30bfe 0x4c00d899d15fa 0x2c56980050002 0x60038ac5001a) (w 0x2405381151489 0x2e3998000800b 0x360058de71e81 0x25b2009c06f0bc5)) (q (w 0xd6c52e401b8d2e 0x6ac4ad401f92c2 0x4430800c804f 0xe64408000805f) (w 0x257201dc8610001 0xe4006403d81be 0x29941ad8968801b 0x25641ad8a548073)))) (q (q (q (w 0x266c1ad8946807f 0x12639b8000808b 0x9ec1f086490ebd 0x245738aed150e) (w 0x2acc3c48a65077e 0x340038ac30092 0xe2017c001005e 0x124559802f099e)) (q (w 0x400680071586 0x40038064801b 0x400382c70f12 0x9ec1d88000805f) (w 0x9ec00040398002 0x3db2026cf6d0097 0x13401c404f8172 0x402584ec8073))) (q (q (w 0xe341148016809b 0x20e4450840b0706 0x38cc44d8df50f76 0x4542c38439167a) (w 0x5e29883090fa2 0x162c29380a904e5 0x344cd801714aa 0x40048a5f14a2)) (q (w 0xc24691897b14c2 0x2fec0178587146a 0x134025802f146a 0x5e00082790072) (w 0x5c000879511b1 0x12e3c480168073 0xe6025803b0071 0xe401784cf002d)))))) (q (q (q (q (q (w 0x2439981cc802f 0x1e1c01780170002 0x640f482bc8073 0x2e452f8a35022a) (w 0x1c2c00080090072 0x6600b802f001a 0x160c710805b0375 0x55c55689ab1316)) (q (w 0x14184807d0046 0x1c2c5718acb148a 0x2c0e6806f001a 0x4004802f0032) (w 0x160c3144005802e 0x235451e85e909f2 0x1a0403781d5160e 0x8e3ed8a410872))) (q (q (w 0x194402d8cbd001d 0x215201cc5831c42 0x2c345d18b2909b2 0x1f7c3ee87af16a2) (w 0xd540aa85e30816 0x44c2aa8039147a 0x4ac00380230212 0x291c21c868100de)) (q (w 0xbc00b87db1482 0x24a2011c001001a 0x7440eb89790a76 0xe62c180391332) (w 0x2ca46ca84fd10a9 0x22844518b5110f6 0x7bc1ec8d1f0077 0x102c02087af1006)))) (q (q (q (w 0xd5401882b90212 0xe451e853103aa 0x10e45238a410046 0x73400286810fb6) (w 0x4ac00b800d0016 0x640008009005e 0x1405c8242800b 0x524006870b0002)) (q (w 0x2ec0004005802e 0x2002c0050017 0xaa00cc0050686 0x5c00080090e6a) (w 0x295c05f8b688047 0x8c21c87330032 0x184c024802f0002 0x1aa452b40198f2a))) (q (q (w 0x6405c802f0092 0x1e54000800d0e16 0x7403c83fa8033 0x125c3638d52803b) (w 0x2f458f84d918f2 0x2e1c5868ba3047e 0x4c0aa87df0fba 0x4e21c868100de)) (q (w 0x10468f803b03dd 0x43c21c868107b2 0x1edc00987af1006 0x42429882b90816) (w 0x4e1aa840503aa 0x4a015c73515b1 0xf841aa802b07ee 0x5c000802311c2))))) (q (q (q (q (w 0x6400e871d000a 0x160248007005e 0x11c1488cc300a5 0x149c2c5873514ba) (w 0x294452b8a5b0d66 0x2e452a802114be 0x343858009000a 0x7438e8001002e)) (q (w 0x124003802f0032 0x1ccc00d40058016 0x1e5400280010f0e 0x9c5cf84e68013) (w 0x1400080090092 0x2e39a80008013 0x24267800516b5 0x4e0038005007a))) (q (q (w 0x400583e1003d 0x2e00280130012 0x1c00284cf0079 0x3d52005c0090016) (w 0x34385800b0172 0xf400485870002 0x13a009c007000a 0x34000870b0016)) (q (w 0x1c002803d0b0e 0x47c02240178012 0x17a455887c90152 0x348c4bd82b31a76) (w 0x217451a8309044a 0x14c42c3803f014e 0x1c002803d0012 0x184c385800b0172)))) (q (q (q (w 0x4009824b0b1e 0x161c3c48017001a 0x1c002803d0012 0x1636480018006) (w 0xd32003c00101f9 0x422040098002 0x3600081328017 0xb2009c00106c9)) (q (w 0x40f340178002 0x6e00080288033 0xa1200ec0010529 0xc57c40018002) (w 0x371400d8e90803f 0x14b4679401b8a5a 0x6a43c089410de2 0x357c45287dd122a))) (q (q (w 0x4541e385ff1dfa 0x8e35d8afc8043 0x25aa013c10702a1 0x145744029800a) (w 0x14003854e8057 0x5e3c48016805b 0x24001800515bd 0xc3c48012805f)) (q (w 0x740028a668063 0xa601880030052 0xa1a009c0030025 0x6a437889410086) (w 0x212c46987e501f6 0x4342938c531092 0x25201cc5511366 0x5342f489410fc2))))))) (q (q (q (q (q (w 0x223401dc4ad10de 0x8c46f7819f00ba 0xe40158351089e 0x74408683c70002) (w 0x15444c789b30b8e 0x2ad43c48a670a22 0x118415385750a4e 0x2bc4190812b005a)) (q (w 0x1cbc49140398012 0x1f745a88b111a12 0x2ad408681510fbe 0x403789b3001a) (w 0xe4551803114ce 0xc01780290026 0x21ec3888626807b 0x146c69787e30b66))) (q (q (w 0xfe551840900de 0x39b40128385001d 0x8946f0400f8c0e 0x4ac6ce82550f5a) (w 0xbfc4a040258642 0xfcc0198025019e 0xa742398103006e 0x207443d8151004e)) (q (w 0x5444e88990fce 0x64204806f0a92 0x64038401589aa 0x1ac428a8014804b) (w 0x2a8c01f800f0b66 0x3e30382a3156a 0x1f9c43d8a8302a1 0x171c71f889d1132)))) (q (q (q (w 0x2ad4204800f131e 0x1bc01e86070546 0x2a8c0188a670002 0xa4017802d0072) (w 0x3e00280130006 0x563c4800b14cd 0x3c0098003149a 0x1a34551400f800a)) (q (w 0x1fec0008511004f 0x3c0178013005a 0x453340318006 0xea01cc789006f) (w 0x67c02e888d0b8e 0x8c448d8ab50862 0x15d42938035089e 0x19dc551802b054e))) (q (q (w 0x4341e380390d1a 0x2bc4337802d149a 0x263c4d981d11516 0x200ac0150012) (w 0x543fd8551004e 0xc014802d0062 0x14007802f0026 0xc0028ac48003)) (q (w 0x1457c40018002 0x5a000c0030002 0x25ac00e8a670e7a 0x25ac00e8a671b9a) (w 0x1d2007c0010006 0x11c40114007800e 0xc3c4802d0c26 0x5600180370002))))) (q (q (q (q (w 0x6c1d784b70065 0x1e0018006802f 0x230c574876306a1 0x357c112872d1126) (w 0x14c401085a91722 0x17fc1e3800d156a 0x54000802f1366 0x2bf43a88a4d001e)) (q (w 0xb40038a670022 0xcc038401b8006 0x114c426845b0516 0x357c57f87dd114e) (w 0x6600c811515e2 0x2d4423d8e0f087d 0x894616832d108a 0x45431686771d52))) (q (q (w 0x1bf4606401d8a62 0x1ac400e8ae90d3e 0x17dc3138e6d0b66 0x5400080190bd2) (w 0x1d44526800f15e2 0x1c533801115fa 0x3455a801b005e 0x2401685270006)) (q (w 0x246d98aa28013 0x540178025075e 0x1c533801b149a 0x4001800d156a) (w 0x114c00b4009801e 0x21343f389410bd2 0x171c44e88fb1946 0x2ad4004898f0406)))) (q (q (w 0x4457e801b001a 0x293408a800714ce 0x2bc400a8001005a 0x374a003c00f0006) (w 0xc00080070016 0x6002801f000a 0x87850025 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h44 h59 h63 h64 h80 h92 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3470,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,Z4022,Z894,Z894⟩,(R u101 (R u65 Z1698 65) 101),Z2409⟩,⟨⟨Z183,Z3661,Z183,Z183⟩,⟨(R u85 Z1066 85),Z4090,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1859,Z2657⟩,⟨⟨Z511,Z3864,Z511,Z511⟩,Z1225,Z2022,Z2842⟩,⟨⟨Z660,Z3949,Z660,Z660⟩,Z1506,Z2260,(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z4039,Z943,Z943⟩,Z1753,(R Z2482 u128 128)⟩,⟨⟨Z288,Z3718,Z288,Z288⟩,⟨(R u85 Z1108 85),Z4110,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1894 101),Z2680⟩,⟨⟨Z532,Z3897,Z532,Z532⟩,Z1341,Z2051,(R Z2910 u128 128)⟩,⟨⟨(R Z719 u80 80),Z3969,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1539,(R u37 Z2285 37),(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z4056,Z985,Z985⟩,Z1783,(R Z2563 u58 58)⟩,⟨⟨Z344,Z3774,Z344,Z344⟩,⟨Z1154,Z4128,Z1154,Z1154⟩,(R u101 Z1932 101),Z2700⟩,⟨⟨Z559,Z3915,Z559,Z559⟩,(R u92 Z1426 92),(R (R Z2138 u44 44) u58 58),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z763,Z3986,Z763,Z763⟩,(R u63 Z1566 63),Z2345,Z3340⟩⟩,⟨⟨⟨Z150,Z3618,Z150,Z150⟩,⟨(R u92 Z1024 92),Z4073,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1818,Z2630⟩,⟨⟨(R u1 Z417 1),Z3817,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1194,Z4146,Z1194,Z1194⟩,(R u37 Z1972 37),Z2792⟩,⟨⟨Z618,Z3932,Z618,Z618⟩,(R u92 Z1443 92),Z2214,Z3166⟩,⟨⟨Z788,Z4003,Z788,Z788⟩,Z1609,Z2371,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,Z4026,Z899,Z899⟩,Z1726,Z2417⟩,⟨⟨Z188,Z3668,Z188,Z188⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4096,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1868,Z2661⟩,⟨⟨Z516,Z3876,Z516,Z516⟩,(R u57 Z1239 57),Z2030,(R Z2858 u127 127)⟩,⟨⟨(R Z669 u69 69),Z3953,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1513,Z2264,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,Z4043,Z954,Z954⟩,Z1759,(R (R Z2486 u80 80) u128 128)⟩,⟨⟨(R Z298 u69 69),Z3733,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1112 85),Z4115,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1901 101),Z2684⟩,⟨⟨Z542,Z3902,Z542,Z542⟩,(R (R Z1364 u28 28) u59 59),Z2055,(R u57 Z2925 57)⟩,⟨⟨(R Z723 u80 80),Z3973,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1546,Z2299,Z3317⟩⟩,⟨⟨⟨Z113,Z3577,Z113,Z113⟩,⟨Z999,Z4060,Z999,Z999⟩,Z1791,(R u122 Z2584 122)⟩,⟨⟨(R Z352 u69 69),Z3780,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1167 85),Z4133,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1937 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z565,Z3920,Z565,Z565⟩,(R u92 Z1430 92),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z772 u80 80),Z3991,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u63 Z1573 63),Z2353,Z3359⟩⟩,⟨⟨⟨Z158,Z3637,Z158,Z158⟩,⟨(R u92 Z1033 92),Z4077,(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z1831,(R Z2643 u113 113)⟩,⟨⟨(R u65 Z443 65),Z3830,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1201,Z4151,Z1201,Z1201⟩,(R u101 Z1988 101),Z2796⟩,⟨⟨(R Z640 u5 5),Z3936,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u21 Z1449 21),(R (R Z2220 u105 105) u123 123),Z3178⟩,⟨⟨Z794,Z4008,Z794,Z794⟩,(R u64 Z1626 64),Z2382,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4030,Z908,Z908⟩,Z1732,(R Z2434 u127 127)⟩,⟨⟨Z193,Z3694,Z193,Z193⟩,⟨(R u21 Z1080 21),Z4100,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1875 37),Z2665⟩,⟨⟨Z520,Z3882,Z520,Z520⟩,(R u57 Z1251 57),Z2042,Z2889⟩,⟨⟨Z681,Z3959,Z681,Z681⟩,Z1520,Z2269,(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,Z4047,Z962,Z962⟩,Z1763,Z2541⟩,⟨⟨Z309,Z3749,Z309,Z309⟩,⟨(R u21 Z1131 21),Z4119,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1907 37),Z2689⟩,⟨⟨Z548,Z3906,Z548,Z548⟩,(R u92 Z1372 92),(R u57 Z2067 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z734,Z3977,Z734,Z734⟩,Z1554,(R (R Z2325 u105 105) u125 125),Z3322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1011 u28 28),Z4065,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1800,Z2604⟩,⟨⟨Z375,Z3786,Z375,Z375⟩,⟨(R u85 Z1171 85),Z4137,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u101 Z1941 101),Z2764⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z3924,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,(R u92 Z1434 92),(R (R Z2191 u44 44) u59 59),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z778,Z3995,Z778,Z778⟩,Z1584,Z2361,Z3399⟩⟩,⟨⟨⟨Z164,Z3645,Z164,Z164⟩,⟨(R u21 Z1050 21),Z4082,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1841,Z2648⟩,⟨⟨Z496,Z3840,Z496,Z496⟩,⟨Z1216,Z4156,Z1216,Z1216⟩,(R u101 Z1998 101),Z2806⟩,⟨⟨Z645,Z3941,Z645,Z645⟩,(R u21 Z1467 21),Z2252,(R u122 Z3203 122)⟩,⟨⟨Z830,Z4012,Z830,Z830⟩,(R u92 Z1643 92),Z2389,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z4035,Z931,Z931⟩,Z1749,(R Z2457 u44 44)⟩,⟨⟨(R Z270 u5 5),Z3712,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1086 21),Z4106,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1889 101),Z2674⟩,⟨⟨Z525,Z3889,Z525,Z525⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2047,(R Z2906 u128 128)⟩,⟨⟨(R Z694 u10 10),Z3965,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1530,Z2275,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,Z4052,Z972,Z972⟩,Z1773,Z2551⟩,⟨⟨Z331,Z3763,Z331,Z331⟩,⟨(R u21 Z1142 21),Z4124,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1911 37),Z2694⟩,⟨⟨Z555,Z3910,Z555,Z555⟩,(R u92 Z1421 92),(R u57 Z2080 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z749,Z3982,Z749,Z749⟩,(R u63 Z1560 63),Z2336,Z3328⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3611,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1017 92),Z4069,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1811,(R Z2616 u59 59)⟩,⟨⟨(R Z403 u80 80),Z3793,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1188,Z4142,Z1188,Z1188⟩,(R u37 Z1960 37),Z2771⟩,⟨⟨(R u92 Z601 92),Z3928,(R u92 Z601 92),(R u92 Z601 92)⟩,(R u92 Z1438 92),(R Z2196 u59 59),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z783,Z3999,Z783,Z783⟩,Z1596,Z2367,Z3424⟩⟩,⟨⟨⟨Z177,Z3653,Z177,Z177⟩,⟨(R u85 Z1060 85),Z4086,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1846,Z2653⟩,⟨⟨Z506,Z3859,Z506,Z506⟩,⟨Z1221,Z4162,Z1221,Z1221⟩,Z2011,(R u63 Z2826 63)⟩,⟨⟨Z651,Z3945,Z651,Z651⟩,(R u85 Z1487 85),Z2256,(R u64 (R u63 Z3215 63) 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4018,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2395,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z896,Z4023,Z896,Z896⟩,Z1712,Z2412⟩,⟨⟨Z185,Z3663,Z185,Z185⟩,⟨(R u85 Z1068 85),Z4092,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1865,Z2658⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,Z1226,Z2024,Z2851⟩,⟨⟨Z663,Z3950,Z663,Z663⟩,Z1507,Z2261,(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z944,Z4040,Z944,Z944⟩,Z1754,(R Z2483 u80 80)⟩,⟨⟨Z293,Z3721,Z293,Z293⟩,⟨(R u85 Z1109 85),Z4111,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1895 101),Z2681⟩,⟨⟨Z533,Z3899,Z533,Z533⟩,Z1355,Z2052,(R Z2911 u128 128)⟩,⟨⟨(R Z720 u80 80),Z3970,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1540,(R u37 Z2287 37),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z989,Z4057,Z989,Z989⟩,Z1785,(R Z2565 u58 58)⟩,⟨⟨Z346,Z3775,Z346,Z346⟩,⟨(R u85 Z1156 85),Z4129,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1933 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z560,Z3916,Z560,Z560⟩,(R u92 Z1427 92),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z764,Z3987,Z764,Z764⟩,Z1570,Z2346,Z3341⟩⟩,⟨⟨⟨Z152,Z3620,Z152,Z152⟩,⟨(R u92 Z1026 92),Z4074,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1819,Z2639⟩,⟨⟨(R u1 Z420 1),Z3821,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1195,Z4148,Z1195,Z1195⟩,(R u101 Z1985 101),Z2793⟩,⟨⟨Z619,Z3933,Z619,Z619⟩,(R u92 Z1444 92),(R (R Z2217 u105 105) u123 123),(R u64 Z3172 64)⟩,⟨⟨Z789,Z4004,Z789,Z789⟩,(R u64 Z1610 64),Z2372,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z4027,Z901,Z901⟩,Z1727,Z2421⟩,⟨⟨Z189,Z3670,Z189,Z189⟩,⟨Z1076,Z4097,Z1076,Z1076⟩,Z1869,Z2662⟩,⟨⟨Z517,Z3879,Z517,Z517⟩,(R u57 Z1242 57),Z2031,Z2859⟩,⟨⟨(R Z670 u69 69),Z3954,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1517,Z2266,(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z956,Z4044,Z956,Z956⟩,Z1760,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z300,Z3742,Z300,Z300⟩,⟨Z1128,Z4116,Z1128,Z1128⟩,(R u101 (R Z1904 u69 69) 101),Z2685⟩,⟨⟨Z543,Z3903,Z543,Z543⟩,(R (R Z1365 u28 28) u59 59),Z2056,(R u57 Z2926 57)⟩,⟨⟨Z724,Z3974,Z724,Z724⟩,Z1547,(R u101 Z2304 101),Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z4061,Z1005,Z1005⟩,Z1796,Z2586⟩,⟨⟨Z353,Z3782,Z353,Z353⟩,⟨(R u85 Z1168 85),Z4134,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1938 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z570,Z3921,Z570,Z570⟩,(R u92 Z1431 92),(R Z2165 u105 105),(R u122 Z3092 122)⟩,⟨⟨(R Z773 u80 80),Z3992,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1574,Z2356,Z3372⟩⟩,⟨⟨⟨Z159,Z3639,Z159,Z159⟩,⟨(R u92 Z1035 92),Z4079,(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z1834,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z486,Z3833,Z486,Z486⟩,⟨Z1206,Z4152,Z1206,Z1206⟩,(R u101 Z1995 101),Z2797⟩,⟨⟨(R Z642 u5 5),Z3937,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1452 21),(R (R Z2222 u105 105) u123 123),(R Z3183 u58 58)⟩,⟨⟨Z795,Z4009,Z795,Z795⟩,(R Z1627 u28 28),(R u63 Z2385 63),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z4031,Z922,Z922⟩,Z1734,Z2435⟩,⟨⟨Z247,Z3707,Z247,Z247⟩,⟨(R u21 Z1081 21),Z4103,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1879 37),Z2666⟩,⟨⟨Z521,Z3883,Z521,Z521⟩,Z1256,Z2043,Z2895⟩,⟨⟨Z687,Z3962,Z687,Z687⟩,Z1524,Z2270,(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3559,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z967,Z4048,Z967,Z967⟩,Z1765,Z2542⟩,⟨⟨Z318,Z3756,Z318,Z318⟩,⟨(R u21 Z1133 21),Z4120,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1908 37),Z2690⟩,⟨⟨Z550,Z3907,Z550,Z550⟩,(R u92 Z1373 92),(R u57 Z2070 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z736,Z3978,Z736,Z736⟩,(R u63 Z1557 63),Z2329,Z3323⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1013 u28 28),Z4066,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1801,Z2606⟩,⟨⟨Z376,Z3789,Z376,Z376⟩,⟨Z1180,Z4138,Z1180,Z1180⟩,Z1957,Z2765⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3925,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 Z1435 92),(R (R Z2193 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z779,Z3996,Z779,Z779⟩,Z1585,Z2362,Z3401⟩⟩,⟨⟨⟨Z165,Z3649,Z165,Z165⟩,⟨(R u21 Z1052 21),Z4083,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R Z1842 u44 44),Z2649⟩,⟨⟨Z498,Z3841,Z498,Z498⟩,⟨Z1217,Z4157,Z1217,Z1217⟩,(R u101 Z1999 101),(R u63 Z2811 63)⟩,⟨⟨Z647,Z3942,Z647,Z647⟩,Z1470,Z2253,Z3204⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4013,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1656 u80 80) u128 128),(R u63 Z2390 63),Z3452⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3514,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z936,Z4036,Z936,Z936⟩,Z1750,Z2462⟩,⟨⟨(R Z272 u5 5),Z3713,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u85 Z1103 85),Z4107,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1890 101),Z2675⟩,⟨⟨Z528,Z3891,Z528,Z528⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2048,(R Z2907 u128 128)⟩,⟨⟨(R Z696 u10 10),Z3966,(R Z696 u10 10),(R Z696 u10 10)⟩,Z1536,Z2276,(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z87,Z3566,Z87,Z87⟩,⟨Z980,Z4053,Z980,Z980⟩,Z1774,Z2557⟩,⟨⟨Z334,Z3764,Z334,Z334⟩,⟨(R u21 Z1143 21),Z4125,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1912 37),Z2695⟩,⟨⟨Z556,Z3912,Z556,Z556⟩,(R u92 Z1422 92),(R u57 Z2083 57),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z750,Z3983,Z750,Z750⟩,(R u63 Z1562 63),Z2340,Z3331⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1020 92),Z4070,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1813,(R Z2618 u59 59)⟩,⟨⟨(R Z404 u80 80),Z3794,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1189,Z4143,Z1189,Z1189⟩,(R u37 Z1961 37),Z2777⟩,⟨⟨(R u92 Z607 92),Z3929,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u92 Z1439 92),Z2201,(R u57 Z3124 57)⟩,⟨⟨Z784,Z4000,Z784,Z784⟩,(R Z1603 u127 127),Z2368,Z3427⟩⟩,⟨⟨⟨Z179,Z3656,Z179,Z179⟩,⟨(R u85 Z1061 85),Z4087,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1852,Z2654⟩,⟨⟨Z508,Z3861,Z508,Z508⟩,⟨Z1222,Z4163,Z1222,Z1222⟩,Z2016,Z2829⟩,⟨⟨Z654,Z3946,Z654,Z654⟩,(R (R Z1496 u89 89) u125 125),Z2257,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4019,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),(R u63 Z2399 63),Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,Z4024,Z897,Z897⟩,Z1723,Z2413⟩,⟨⟨Z186,Z3665,Z186,Z186⟩,⟨(R u85 Z1069 85),Z4093,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1866,Z2659⟩,⟨⟨Z513,Z3868,Z513,Z513⟩,Z1227,Z2028,(R Z2854 u127 127)⟩,⟨⟨(R Z665 u69 69),Z3951,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1511,Z2262,(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3522,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z945,Z4041,Z945,Z945⟩,Z1755,(R (R Z2484 u80 80) u128 128)⟩,⟨⟨(R Z296 u69 69),Z3722,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1110 85),Z4112,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1896 101),Z2682⟩,⟨⟨Z538,Z3900,Z538,Z538⟩,Z1358,Z2053,(R u57 Z2923 57)⟩,⟨⟨(R Z721 u80 80),Z3971,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1541,(R u37 Z2291 37),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z992,Z4058,Z992,Z992⟩,Z1787,(R Z2566 u58 58)⟩,⟨⟨(R Z347 u69 69),Z3776,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1159 85),Z4130,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1934 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z562,Z3918,Z562,Z562⟩,(R u92 Z1428 92),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z766,Z3988,Z766,Z766⟩,(R u63 Z1571 63),Z2347,Z3345⟩⟩,⟨⟨⟨Z155,Z3632,Z155,Z155⟩,⟨(R u92 Z1029 92),Z4075,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1822,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z429 u10 10),Z3823,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1199,Z4149,Z1199,Z1199⟩,(R u101 Z1986 101),Z2794⟩,⟨⟨Z621,Z3934,Z621,Z621⟩,(R u92 Z1446 92),(R Z2218 u105 105),(R u64 Z3173 64)⟩,⟨⟨Z790,Z4006,Z790,Z790⟩,Z1620,Z2375,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z4028,Z903,Z903⟩,Z1728,Z2426⟩,⟨⟨Z190,Z3689,Z190,Z190⟩,⟨(R u21 Z1077 21),Z4098,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1870,Z2663⟩,⟨⟨Z518,Z3880,Z518,Z518⟩,(R u57 Z1245 57),Z2034,Z2863⟩,⟨⟨Z671,Z3957,Z671,Z671⟩,Z1518,Z2267,(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3539,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z957,Z4045,Z957,Z957⟩,Z1761,(R u57 Z2490 57)⟩,⟨⟨Z305,Z3746,Z305,Z305⟩,⟨Z1129,Z4117,Z1129,Z1129⟩,Z1905,Z2686⟩,⟨⟨Z545,Z3904,Z545,Z545⟩,(R (R Z1366 u28 28) u59 59),Z2057,(R u57 Z2927 57)⟩,⟨⟨Z730,Z3975,Z730,Z730⟩,Z1551,(R u101 Z2311 101),Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1008,Z4062,Z1008,Z1008⟩,Z1797,(R Z2590 u113 113)⟩,⟨⟨Z366,Z3783,Z366,Z366⟩,⟨(R u85 Z1169 85),Z4135,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u101 Z1939 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z586 u10 10) u28 28),Z3922,(R (R Z586 u10 10) u28 28),(R (R Z586 u10 10) u28 28)⟩,(R u92 Z1432 92),Z2170,(R u122 (R u92 Z3093 92) 122)⟩,⟨⟨(R Z774 u80 80),Z3993,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1580,Z2358,Z3375⟩⟩,⟨⟨⟨Z160,Z3641,Z160,Z160⟩,⟨Z1038,Z4080,Z1038,Z1038⟩,(R Z1839 u44 44),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z489,Z3835,Z489,Z489⟩,⟨Z1213,Z4154,Z1213,Z1213⟩,(R u101 Z1996 101),Z2802⟩,⟨⟨(R Z643 u5 5),Z3938,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1456 21),Z2250,(R u122 Z3201 122)⟩,⟨⟨Z796,Z4010,Z796,Z796⟩,(R u92 Z1633 92),Z2387,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z4032,Z928,Z928⟩,Z1735,Z2439⟩,⟨⟨Z261,Z3708,Z261,Z261⟩,⟨(R u21 Z1084 21),Z4104,(R u21 Z1084 21),(R u21 Z1084 21)⟩,(R u37 Z1885 37),Z2667⟩,⟨⟨Z522,Z3885,Z522,Z522⟩,Z1288,Z2045,Z2897⟩,⟨⟨Z691,Z3963,Z691,Z691⟩,Z1527,Z2272,(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z4050,Z969,Z969⟩,Z1770,Z2545⟩,⟨⟨Z319,Z3759,Z319,Z319⟩,⟨(R u21 Z1140 21),Z4121,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1909 37),Z2691⟩,⟨⟨Z551,Z3908,Z551,Z551⟩,(R u92 Z1375 92),(R u57 Z2074 57),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z740,Z3979,Z740,Z740⟩,Z1558,Z2330,Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1014 u28 28),Z4067,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1808,Z2613⟩,⟨⟨(R Z400 u80 80),Z3791,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1182,Z4139,Z1182,Z1182⟩,Z1958,Z2766⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z3926,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,(R u92 Z1436 92),(R (R Z2194 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z780,Z3997,Z780,Z780⟩,Z1587,Z2365,Z3403⟩⟩,⟨⟨⟨Z174,Z3651,Z174,Z174⟩,⟨(R u21 Z1057 21),Z4084,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R Z1843 u44 44),Z2650⟩,⟨⟨Z500,Z3854,Z500,Z500⟩,⟨Z1218,Z4158,Z1218,Z1218⟩,(R u101 Z2000 101),(R u63 Z2823 63)⟩,⟨⟨Z648,Z3943,Z648,Z648⟩,(R u85 Z1475 85),Z2254,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4014,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1659,(R u63 Z2392 63),Z3454⟩⟩⟩,⟨⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨Z941,Z4037,Z941,Z941⟩,Z1751,Z2463⟩,⟨⟨Z284,Z3715,Z284,Z284⟩,⟨(R u85 Z1106 85),Z4108,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1891 101),Z2678⟩,⟨⟨Z530,Z3895,Z530,Z530⟩,(R (R Z1313 u10 10) u58 58),Z2049,Z2908⟩,⟨⟨(R Z697 u10 10),Z3967,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1537,(R u37 Z2278 37),(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3568,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z982,Z4054,Z982,Z982⟩,Z1775,Z2560⟩,⟨⟨Z335,Z3769,Z335,Z335⟩,⟨(R u21 Z1144 21),Z4126,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1913 37),Z2697⟩,⟨⟨Z557,Z3913,Z557,Z557⟩,(R u92 Z1423 92),Z2117,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z761,Z3984,Z761,Z761⟩,(R u63 Z1563 63),Z2341,Z3337⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨Z1022,Z4071,Z1022,Z1022⟩,Z1814,(R Z2619 u59 59)⟩,⟨⟨(R Z405 u80 80),Z3810,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1190,Z4144,Z1190,Z1190⟩,(R u37 Z1969 37),Z2790⟩,⟨⟨(R u92 Z611 92),Z3930,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u92 Z1440 92),Z2203,Z3158⟩,⟨⟨Z786,Z4001,Z786,Z786⟩,(R Z1605 u127 127),Z2369,Z3432⟩⟩,⟨⟨⟨Z180,Z3658,Z180,Z180⟩,⟨(R u85 Z1062 85),Z4088,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1855,Z2655⟩,⟨⟨Z509,Z3862,Z509,Z509⟩,⟨Z1223,Z4165,Z1223,Z1223⟩,Z2018,Z2838⟩,⟨⟨Z656,Z3947,Z656,Z656⟩,Z1500,Z2258,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4020,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),Z2400,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3489,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z4025,Z898,Z898⟩,Z1724,Z2415⟩,⟨⟨Z187,Z3666,Z187,Z187⟩,⟨(R u85 Z1073 85),Z4095,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1867,Z2660⟩,⟨⟨Z515,Z3875,Z515,Z515⟩,Z1228,Z2029,(R Z2856 u127 127)⟩,⟨⟨(R Z666 u69 69),Z3952,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1512,Z2263,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z946,Z4042,Z946,Z946⟩,Z1757,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨(R Z297 u69 69),Z3724,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1111 85),Z4114,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1898 101),Z2683⟩,⟨⟨Z539,Z3901,Z539,Z539⟩,(R (R Z1363 u28 28) u59 59),Z2054,(R u57 Z2924 57)⟩,⟨⟨Z722,Z3972,Z722,Z722⟩,Z1542,(R u37 Z2296 37),(R u64 Z3290 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,Z4059,Z993,Z993⟩,Z1788,(R Z2567 u58 58)⟩,⟨⟨(R Z349 u69 69),Z3778,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1166 85),Z4131,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1936 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z564,Z3919,Z564,Z564⟩,(R u92 Z1429 92),(R (R Z2142 u10 10) u58 58),Z3052⟩,⟨⟨(R Z771 u80 80),Z3990,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u63 Z1572 63),Z2348,Z3351⟩⟩,⟨⟨⟨Z156,Z3635,Z156,Z156⟩,⟨(R u92 Z1032 92),Z4076,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1828,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u65 Z434 65),Z3825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1200,Z4150,Z1200,Z1200⟩,(R u101 Z1987 101),Z2795⟩,⟨⟨Z622,Z3935,Z622,Z622⟩,Z1447,(R (R Z2219 u105 105) u123 123),(R u64 Z3174 64)⟩,⟨⟨Z791,Z4007,Z791,Z791⟩,(R u64 Z1621 64),Z2380,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,Z4029,Z906,Z906⟩,Z1729,(R Z2429 u127 127)⟩,⟨⟨Z192,Z3691,Z192,Z192⟩,⟨(R u21 Z1078 21),Z4099,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u37 Z1873 37),Z2664⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,(R u57 Z1248 57),Z2035,Z2888⟩,⟨⟨Z675,Z3958,Z675,Z675⟩,Z1519,Z2268,(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z959,Z4046,Z959,Z959⟩,Z1762,Z2511⟩,⟨⟨Z308,Z3747,Z308,Z308⟩,⟨(R u21 Z1130 21),Z4118,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1906 37),Z2687⟩,⟨⟨Z547,Z3905,Z547,Z547⟩,(R Z1367 u59 59),Z2060,(R u57 Z2928 57)⟩,⟨⟨Z731,Z3976,Z731,Z731⟩,Z1553,(R u101 Z2317 101),Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1010 u28 28),Z4063,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1799,Z2594⟩,⟨⟨Z373,Z3784,Z373,Z373⟩,⟨(R u85 Z1170 85),Z4136,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1940 101),Z2753⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z3923,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,(R u92 Z1433 92),Z2188,(R u122 (R u92 Z3094 92) 122)⟩,⟨⟨(R Z775 u80 80),Z3994,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1582,Z2359,Z3395⟩⟩,⟨⟨⟨Z161,Z3644,Z161,Z161⟩,⟨(R u21 Z1046 21),Z4081,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R Z1840 u44 44),Z2647⟩,⟨⟨Z492,Z3837,Z492,Z492⟩,⟨Z1215,Z4155,Z1215,Z1215⟩,(R u101 Z1997 101),Z2804⟩,⟨⟨(R Z644 u5 5),Z3940,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1461 21),Z2251,(R u122 Z3202 122)⟩,⟨⟨Z801,Z4011,Z801,Z801⟩,(R u92 Z1637 92),(R u63 Z2388 63),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z4034,Z930,Z930⟩,Z1737,(R u64 Z2443 64)⟩,⟨⟨Z262,Z3710,Z262,Z262⟩,⟨(R u21 Z1085 21),Z4105,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 (R Z1888 u5 5) 37),Z2670⟩,⟨⟨Z524,Z3886,Z524,Z524⟩,(R (R Z1310 u28 28) u58 58),Z2046,Z2901⟩,⟨⟨(R Z693 u10 10),Z3964,(R Z693 u10 10),(R Z693 u10 10)⟩,Z1529,Z2273,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z4051,Z971,Z971⟩,Z1771,Z2547⟩,⟨⟨Z320,Z3762,Z320,Z320⟩,⟨(R u21 Z1141 21),Z4122,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1910 37),Z2692⟩,⟨⟨Z554,Z3909,Z554,Z554⟩,(R (R Z1393 u89 89) u123 123),(R u57 Z2076 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z747,Z3981,Z747,Z747⟩,Z1559,Z2335,Z3327⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3608,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1015 u28 28),Z4068,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1809,(R Z2615 u59 59)⟩,⟨⟨(R Z401 u80 80),Z3792,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1187,Z4141,Z1187,Z1187⟩,(R u37 Z1959 37),Z2770⟩,⟨⟨(R u92 Z599 92),Z3927,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u92 Z1437 92),(R (R Z2195 u44 44) u59 59),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z782,Z3998,Z782,Z782⟩,Z1591,Z2366,Z3408⟩⟩,⟨⟨⟨Z176,Z3652,Z176,Z176⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4085,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R Z1844 u44 44),Z2651⟩,⟨⟨Z503,Z3858,Z503,Z503⟩,⟨Z1219,Z4159,Z1219,Z1219⟩,Z2009,(R u63 Z2824 63)⟩,⟨⟨Z650,Z3944,Z650,Z650⟩,(R u85 Z1481 85),Z2255,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4017,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),(R u63 Z2394 63),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3517,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z942,Z4038,Z942,Z942⟩,Z1752,Z2472⟩,⟨⟨Z287,Z3716,Z287,Z287⟩,⟨(R u85 Z1107 85),Z4109,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1892 101),Z2679⟩,⟨⟨Z531,Z3896,Z531,Z531⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2050,(R Z2909 u128 128)⟩,⟨⟨Z704,Z3968,Z704,Z704⟩,Z1538,(R u37 Z2284 37),(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z983,Z4055,Z983,Z983⟩,Z1782,(R Z2562 u58 58)⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,⟨(R u21 Z1145 21),Z4127,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u37 Z1915 37),Z2699⟩,⟨⟨Z558,Z3914,Z558,Z558⟩,(R u92 Z1425 92),Z2122,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z762,Z3985,Z762,Z762⟩,Z1565,Z2342,Z3339⟩⟩,⟨⟨⟨Z149,Z3616,Z149,Z149⟩,⟨(R u92 Z1023 92),Z4072,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1817,Z2627⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨Z1193,Z4145,Z1193,Z1193⟩,(R u37 Z1970 37),Z2791⟩,⟨⟨(R Z613 u80 80),Z3931,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u92 Z1441 92),Z2205,(R u64 Z3162 64)⟩,⟨⟨Z787,Z4002,Z787,Z787⟩,Z1606,Z2370,Z3433⟩⟩,⟨⟨⟨Z182,Z3660,Z182,Z182⟩,⟨(R u85 Z1065 85),Z4089,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1857,Z2656⟩,⟨⟨Z510,Z3863,Z510,Z510⟩,Z1224,Z2020,Z2839⟩,⟨⟨Z657,Z3948,Z657,Z657⟩,Z1501,Z2259,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z883,Z4021,Z883,Z883⟩,(R u101 (R u65 Z1692 65) 101),(R u63 Z2401 63),Z3467⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
