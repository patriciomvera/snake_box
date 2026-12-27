import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2693879 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 14832738501) (lf 1076488969238724782)) (node (node (lf 17043571204103) (lf 12080021539) (lf 17043571204103) (lf 17043571204103)) (lf 106114751766697) (lf 9076798001593970114710) (lf 16980549813)) (node (node (lf 118207768879251) (lf 14227767363) (lf 118207768879251) (lf 118207768879251)) (lf 12819325083) (lf 6376087639) (lf 3350935)) (node (lf 53328528793617) (lf 1614019) (lf 66528037642341) (lf 3490145))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 1925293) (lf 14966972615) (lf 141303419314353)) (node (node (lf 7674638256168252833928) (lf 1925155) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 2040033) (lf 8389615675)) (node (node (lf 10268876937) (lf 16644595832) (lf 10268876937) (lf 10268876937)) (lf 106115557187741) (lf 15101206689) (lf 3326247)) (node (lf 123708011454623) (lf 56630687883271) (lf 16175145189) (lf 3211631))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 14027432081) (lf 13651140117477859147826)) (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 516119) (lf 53332555816989) (lf 141304224522429)) (node (node (lf 981886983818403986) (lf 15772336214) (lf 981886983818403986) (lf 981886983818403986)) (lf 1564735) (lf 9003074085041039229092) (lf 3178821)) (node (lf 1466531) (lf 1908935) (lf 1925347) (lf 3408249))) (node (node (node (lf 10268778629) (lf 98966650126366) (lf 10268778629) (lf 10268778629)) (lf 12819226791) (lf 51132995510293) (lf 2007157)) (node (node (lf 117110136348821) (lf 15772057652) (lf 117110136348821) (lf 117110136348821)) (lf 991257) (lf 139103053766813) (lf 141304224686305)) (node (node (lf 34636696870935) (lf 138553766936676) (lf 34636696870935) (lf 34636696870935)) (lf 106115691323553) (lf 127008828350631) (lf 3473749)) (node (lf 6641602578041397330052) (lf 1695939) (lf 139104127393965) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 15771762704) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 14832738445) (lf 62129856913489)) (node (node (lf 96217938927759) (lf 1597475) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607917) (lf 1843415) (lf 9298276040562678857908)) (node (node (lf 118208171532435) (lf 15033172035) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 122609976598687) (lf 3383707)) (node (lf 53328528777233) (lf 1613893) (lf 13282196226605860044840) (lf 3309923))) (node (node (node (lf 11074183301) (lf 125354526933016) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 10403094675) (lf 16107462768) (lf 10403094675) (lf 10403094675)) (lf 4094074901) (lf 1117015867253227672) (lf 16980598971)) (node (node (lf 10404369013426501148690) (lf 123159530176596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3326251)) (node (lf 106113677893777) (lf 15503843527) (lf 15638241449) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 16174948497) (lf 2007251)) (node (node (lf 83417800140907063963435012) (lf 131952670539816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3422871575) (lf 53332555767885) (lf 9445872513900345000124)) (node (node (lf 33537319477269) (lf 125359358771296) (lf 33537319477269) (lf 33537319477269)) (lf 4228341791) (lf 9003074085041038983332) (lf 3342663)) (node (lf 55528088969221) (lf 1908933) (lf 62129722662989) (lf 3506553))) (node (node (node (lf 11342585993) (lf 116558836432926) (lf 11342585993) (lf 11342585993)) (lf 16040583343) (lf 12544308434414017740820) (lf 8121131061)) (node (node (lf 1677910035) (lf 12885450816) (lf 1677910035) (lf 1677910035)) (lf 8120606761) (lf 139103053717709) (lf 141303956119745)) (node (node (lf 105014032031895) (lf 136354877866086) (lf 105014032031895) (lf 105014032031895)) (lf 141300197728417) (lf 9076870068535266394278) (lf 3408215)) (node (lf 6912548903) (lf 1925339) (lf 1957999) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 1044928033423917192) (lf 6376005711) (lf 13577312605488510992432)) (node (node (lf 1187857) (lf 14362001443) (lf 1187857) (lf 1187857)) (lf 132504104607889) (lf 1761433) (lf 2039929)) (node (node (lf 963857191877664902) (lf 15435874371) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723839311925) (lf 1585320401457348688) (lf 3408153)) (node (lf 53330676293657) (lf 11953940561512599404548) (lf 128108608659625) (lf 3457381))) (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (lf 3288703013) (lf 53331750395921) (lf 1007733)) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 14832853147) (lf 68726792364093)) (node (node (lf 102814874558611) (lf 15772319828) (lf 102814874558611) (lf 102814874558611)) (lf 106115557073053) (lf 59930430971973) (lf 3522869)) (node (lf 8264866511433774596240) (lf 15503777927) (lf 16712016041) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 10469859356) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 5704933395) (lf 2023635)) (node (node (lf 117110136283283) (lf 12080144436) (lf 117110136283283) (lf 117110136283283)) (lf 434217) (lf 53332555702301) (lf 210014909087838)) (node (node (lf 121506572230805) (lf 131956428636256) (lf 121506572230805) (lf 121506572230805)) (lf 106115691405471) (lf 57731273252903) (lf 3260747)) (node (lf 99517413531813) (lf 1908873) (lf 68726792429645) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 126454441230366) (lf 24740957921293) (lf 24740957921293)) (lf 62125695639569) (lf 1761367) (lf 7852564565)) (node (node (lf 1677910023) (lf 123158187999296) (lf 1677910023) (lf 1677910023)) (lf 8120705049) (lf 1826911) (lf 1157563658807279808)) (node (node (lf 8191210140627843104910) (lf 16643981419) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 3539287)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 7584210991) (lf 9663963152)))) (node (node (node (node (lf 873787397950718084) (lf 92369177608216) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 7449731143) (lf 141303419363561)) (node (node (lf 7674566190327676371080) (lf 15301640227) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 483379) (lf 15101239449) (lf 1153058410315284712)) (node (node (lf 2214797335) (lf 1925315) (lf 2214797335) (lf 2214797335)) (lf 68723570810909) (lf 1585320401457250336) (lf 3522845)) (node (lf 106113677910173) (lf 125908377182341) (lf 16712016103) (lf 3424615))) (node (node (node (lf 10134560903) (lf 10469269532) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 14027448465) (lf 1007699)) (node (node (lf 46732801122323) (lf 13087604776) (lf 46732801122323) (lf 46732801122323)) (lf 1098977826827436180) (lf 9224371956933029675162) (lf 14020088513050138345532)) (node (node (lf 120409073901723) (lf 123159664394326) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 107598678076773038304034852) (lf 3178813)) (node (lf 417827) (lf 14027382981) (lf 876643) (lf 3424627))) (node (node (node (lf 11342520455) (lf 138548935098396) (lf 11342520455) (lf 11342520455)) (lf 7449468943) (lf 14698602707) (lf 1859795)) (node (node (lf 99516071190661) (lf 123157382692916) (lf 99516071190661) (lf 99516071190661)) (lf 532505) (lf 68725718556701) (lf 1720442135247568958)) (node (node (lf 8117414157133615939724) (lf 15301697636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356260897) (lf 13208337187768711561254) (lf 3211601)) (node (lf 125905424130181) (lf 1695949) (lf 132507057823917) (lf 3506557))) (node (node (node (lf 112710479126669) (lf 136350046027806) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 1540282755446358038) (lf 16712114389)) (node (node (lf 2080563207) (lf 15772155968) (lf 2080563207) (lf 2080563207)) (lf 8254873627) (lf 6510338135) (lf 3227907)) (node (node (lf 18144022470681) (lf 136355548954736) (lf 18144022470681) (lf 18144022470681)) (lf 565315) (lf 57731273498665) (lf 3375457)) (node (lf 127005338427527) (lf 7315496973) (lf 132507192058063) (lf 105562780467216))))) (node (node (node (node (node (lf 548871) (lf 123154966773776) (lf 548871) (lf 548871)) (lf 97318121824421) (lf 15906480325) (lf 1974385)) (node (node (lf 9961593105863934074886) (lf 12080930868) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318390276241) (lf 1761493) (lf 16443547861)) (node (node (lf 87421443301511) (lf 14228676692) (lf 87421443301511) (lf 87421443301511)) (lf 16845889723) (lf 6376054863) (lf 3416479)) (node (lf 53330676293663) (lf 1630403) (lf 62129454227497) (lf 3514795))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 16040714439) (lf 141303419117745)) (node (node (lf 1204243) (lf 1335403) (lf 1204243) (lf 1204243)) (lf 837768498751226002) (lf 1843353) (lf 1007707)) (node (node (lf 720660063086346376) (lf 16912449603) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472891) (lf 9445746397716005126304) (lf 3162411)) (node (lf 88521223381137) (lf 12027664488512300269574) (lf 132506789388457) (lf 3285391))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 132506252353741) (lf 2023669)) (node (node (lf 46731190509573) (lf 126455112319016) (lf 46731190509573) (lf 46731190509573)) (lf 319511) (lf 68725718605909) (lf 139104127525053)) (node (node (lf 981886983952621714) (lf 131955757547606) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592287) (lf 8707908163813707907236) (lf 3227973)) (node (lf 1859747) (lf 1630345) (lf 2056427) (lf 3424633))) (node (node (node (lf 11342520453) (lf 105563719991326) (lf 11342520453) (lf 11342520453)) (lf 11745419407) (lf 12544308438262509879364) (lf 8389599349)) (node (node (lf 117110136283269) (lf 131953475846196) (lf 117110136283269) (lf 117110136283269)) (lf 4362510377) (lf 139103322218709) (lf 141304224686273)) (node (node (lf 86441664369572614550798358) (lf 15435915366) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 141300197744817) (lf 131407143297191) (lf 3490133)) (node (lf 8412490009117514285188) (lf 1794255) (lf 8855504637150434525356) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 131951059927056) (lf 1335429) (lf 1335429)) (lf 792726454291169416) (lf 15906480269) (lf 62129856913457)) (node (node (lf 96217938911367) (lf 1335363) (lf 96217938911367) (lf 96217938911367)) (lf 106114751733905) (lf 16711950551) (lf 16712130791)) (node (node (lf 118208171532423) (lf 15033983072) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311931) (lf 1008928926708973774) (lf 3244303)) (node (lf 53330676293661) (lf 55531042086981) (lf 132506789404901) (lf 3375461))) (node (node (node (lf 13221666949) (lf 126454038577176) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 62128917192783) (lf 9445818464107209818288)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (lf 3557072917) (lf 1794139) (lf 16846119099)) (node (node (lf 87421711769747) (lf 125358553464916) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138605) (lf 15504023779) (lf 3506477)) (node (lf 123708011454621) (lf 13893165191) (lf 16712081641) (lf 3408241))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 1728595) (lf 2007219)) (node (node (lf 86321931657363) (lf 136350717116456) (lf 86321931657363) (lf 86321931657363)) (lf 4228177943) (lf 68725987057749) (lf 9445872513899808129212)) (node (node (lf 85837127663781805736280084) (lf 126458870415456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 516143) (lf 1892455) (lf 3162443)) (node (lf 55528894341157) (lf 1613961) (lf 62129722662957) (lf 3539321))) (node (node (node (lf 11342651529) (lf 117658348077086) (lf 11342651529) (lf 11342651529)) (lf 8781505959783715618958) (lf 12544308438262509764628) (lf 8389566565)) (node (node (lf 47830433718291) (lf 13087801408) (lf 47830433718291) (lf 47830433718291)) (lf 8120606745) (lf 139103053717661) (lf 141303419248833)) (node (node (lf 105014031999119) (lf 138553901154406) (lf 105014031999119) (lf 105014031999119)) (lf 869299194305052832) (lf 8781695141208057757862) (lf 3424599)) (node (lf 3154436103) (lf 1053962173398220994) (lf 7584211047) (lf 83572547584016)))) (node (node (node (node (lf 1597575) (lf 86871619387416) (lf 1597575) (lf 1597575)) (lf 1044931881915957384) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 44531361898505) (lf 14362632278) (lf 44531361898505) (lf 44531361898505)) (lf 8855234388183685070992) (lf 16711868569) (lf 206716307144808)) (node (node (lf 963857191810515078) (lf 15436636262) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311917) (lf 12986944728738600452128) (lf 3522841)) (node (lf 53330676293649) (lf 15369609413) (lf 136905372803303) (lf 3506533))) (node (node (node (lf 4764917767) (lf 136349643374616) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 62128917192721) (lf 958563)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 14967070875) (lf 14020088513050675347548)) (node (node (lf 120407060603027) (lf 131955623329876) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 107598678076773038304280644) (lf 3408183)) (node (lf 1335331) (lf 127008023109831) (lf 1925227) (lf 3506545))) (node (node (node (lf 9731907719) (lf 15771861020) (lf 9731907719) (lf 9731907719)) (lf 4228243495) (lf 6107619411) (lf 2023603)) (node (node (lf 86321931657349) (lf 13087703092) (lf 86321931657349) (lf 86321931657349)) (lf 434201) (lf 68725987057693) (lf 210014909087806)) (node (node (lf 121506840682645) (lf 136354475212896) (lf 121506840682645) (lf 121506840682645)) (lf 106115691307167) (lf 61029808365639) (lf 3293515)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 68726792429613) (lf 3391869))) (node (node (node (lf 86321394720901) (lf 10604077086) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446929) (lf 52232641470535) (lf 7852433461)) (node (node (lf 47830433718279) (lf 125357211287616) (lf 47830433718279) (lf 47830433718279)) (lf 8120508441) (lf 53332690034775) (lf 1157561459784024256)) (node (node (lf 8191210140627843072142) (lf 16644923512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1153027620231053472) (lf 1908841) (lf 3391835)) (node (lf 96218610196615) (lf 6241755205) (lf 7449927759) (lf 10939924496)))) (node (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 7449862223) (lf 141303419363505)) (node (node (lf 7674638247921714299016) (lf 15302156388) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 417811) (lf 2040021) (lf 2056315)) (node (node (lf 2214797333) (lf 16107044931) (lf 2214797333) (lf 2214797333)) (lf 68723570745373) (lf 1585320401323032608) (lf 3522847)) (node (lf 88521357598865) (lf 8412670172895966150788) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 90673421238059478307602444) (lf 132506252353743) (lf 1007667)) (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 9002857884217955877012) (lf 1810525) (lf 14020088509751603462204)) (node (node (lf 120409073868947) (lf 125358687682646) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971869) (lf 130307766132901) (lf 3350935)) (node (lf 811043) (lf 1630405) (lf 1007723) (lf 3506547))) (node (node (node (lf 92918464454789) (lf 10603487262) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 14430134419) (lf 1859763)) (node (node (lf 117108257235077) (lf 125356405981236) (lf 117108257235077) (lf 117108257235077)) (lf 991297) (lf 68725718491165) (lf 141304224751857)) (node (node (lf 8117414157133615890572) (lf 15772450916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362575905) (lf 13208364209916567142438) (lf 3375445)) (node (lf 99517413499013) (lf 1679555) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 918828891648401540) (lf 138549069316126) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849705) (lf 1540278906820018198) (lf 16712114357)) (node (node (lf 5838725143) (lf 131954281152576) (lf 5838725143) (lf 5838725143)) (lf 12819341499) (lf 53332690001951) (lf 3252619)) (node (node (lf 18144022470673) (lf 138554572243056) (lf 18144022470673) (lf 18144022470673)) (lf 581699) (lf 66528037642343) (lf 3408225)) (node (lf 783718705347707014) (lf 14027432133) (lf 132507192058031) (lf 9664225296))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125353990062096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289447) (lf 13758931085) (lf 62129856946281)) (node (node (lf 87420906365063) (lf 12885426211) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833321) (lf 16711868629) (lf 16443547829)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 12550824091) (lf 6376054815) (lf 3449251)) (node (lf 18143888220177) (lf 1728707) (lf 66527500738601) (lf 3539297))) (node (node (node (lf 11074117765) (lf 117657945423896) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 13893165199) (lf 9445818464107210014928)) (node (node (lf 1543675923) (lf 1925283) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 16711950489) (lf 1007675)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 1859683) (lf 3244331)) (node (lf 106113677893785) (lf 12027736546106338197510) (lf 16712016101) (lf 3309935))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 132505178579089) (lf 2056437)) (node (node (lf 46732801187861) (lf 11275165736) (lf 46732801187861) (lf 46732801187861)) (lf 4228276263) (lf 51133398294557) (lf 9445872513900345131228)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 532543) (lf 9003056068993060733092) (lf 3211591)) (node (lf 1351717) (lf 1712325) (lf 1941613) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 10603749406) (lf 92919001391241) (lf 92919001391241)) (lf 16040452263) (lf 12544200348022960848916) (lf 8121131109)) (node (node (lf 7822122132367603810436) (lf 136351522422836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362510361) (lf 139103322218701) (lf 141304224555201)) (node (node (lf 86441664369572614550765582) (lf 15772467302) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557105825) (lf 135805189808295) (lf 3539285)) (node (lf 8412526040113556504708) (lf 1925327) (lf 9298240007368015970476) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 136349106503696) (lf 1597573) (lf 1597573)) (lf 1044931881915957412) (lf 8707854109071898083468) (lf 62129722695761)) (node (node (lf 927837190414786694) (lf 14227767331) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607913) (lf 15101255833) (lf 16712130775)) (node (node (lf 963857191877664914) (lf 15301640259) (lf 963857191877664914) (lf 963857191877664914)) (lf 68723570860085) (lf 1843297) (lf 3178773)) (node (lf 35736342700049) (lf 55531042021381) (lf 136904835916005) (lf 3391845))) (node (node (node (lf 13221798021) (lf 10201423896) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 53331750412305) (lf 9445818464106941382832)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 93091568025196665124454420) (lf 8255135771) (lf 2072701)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138589) (lf 1876069) (lf 3178801)) (node (lf 106113677861009) (lf 15503909063) (lf 136905372803241) (lf 3441009))) (node (node (node (lf 13745036271623) (lf 125354795368476) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 5839167571) (lf 2056439)) (node (node (lf 99516071190675) (lf 138549740404776) (lf 99516071190675) (lf 99516071190675)) (lf 1396149972701069334) (lf 53332555767837) (lf 9335178535360133824700)) (node (node (lf 85837127663781805736230924) (lf 15033262176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 516127) (lf 61029942616135) (lf 3195211)) (node (lf 55528894275589) (lf 1908945) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 1155085) (lf 123155906297886) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 121510330671253) (lf 8389566549)) (node (node (lf 2080579607) (lf 116561118134336) (lf 2080579607) (lf 2080579607)) (lf 4362412057) (lf 139103053652125) (lf 1157563659344281824)) (node (node (lf 7010483411371519295630) (lf 16107044971) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1153027620231151792) (lf 9076843046387410583718) (lf 3473751)) (node (lf 6912598055) (lf 5436448837) (lf 62129856897071) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 10200834072) (lf 1335443) (lf 1335443)) (lf 1044931881915941000) (lf 5436465167) (lf 13577312605488242360368)) (node (node (lf 44531361882121) (lf 15033172003) (lf 44531361882121) (lf 44531361882121)) (lf 1466419) (lf 1843413) (lf 17249018103)) (node (node (lf 1253401) (lf 1925187) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 1585320401457348640) (lf 3277083)) (node (lf 88521357631641) (lf 15369674949) (lf 16175145191) (lf 3359079))) (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 12396716465226540220432) (lf 958547)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (lf 1098981675319574692) (lf 14698569883) (lf 14020088513050675347516)) (node (node (lf 102815008776339) (lf 136353669906516) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472861) (lf 107598678076773038304280612) (lf 3506487)) (node (lf 303139) (lf 127008023044231) (lf 893035) (lf 3359091))) (node (node (node (lf 92919001325703) (lf 131951865233436) (lf 92919001325703) (lf 92919001325703)) (lf 3154436111) (lf 5839151123) (lf 2056419)) (node (node (lf 99516339658901) (lf 116560312827956) (lf 99516339658901) (lf 99516339658901)) (lf 991285) (lf 68725718556749) (lf 210014908956734)) (node (node (lf 6936696433977169445004) (lf 138553498501216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015844126878) (lf 13208364209916567371846) (lf 3342667)) (node (lf 99517145063557) (lf 647235) (lf 139104396091621) (lf 3416479))) (node (node (node (lf 95117487743109) (lf 15771877406) (lf 95117487743109) (lf 95117487743109)) (lf 91880723694654925561987088) (lf 52232641372183) (lf 16980582645)) (node (node (lf 5838675991) (lf 126456722931776) (lf 5838675991) (lf 5838675991)) (lf 1531963) (lf 6510338139) (lf 3162371)) (node (node (lf 8191210140077751713934) (lf 16912449643) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1153027620096835744) (lf 62129454243941) (lf 3440987)) (node (lf 127005338443943) (lf 7315497029) (lf 7449927727) (lf 92368640737296)))) (node (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 14966989007) (lf 132507191877809)) (node (node (lf 7674638256168252850316) (lf 15435874339) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 1745049) (lf 1024123)) (node (node (lf 10330320810210796666888) (lf 16107724912) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 95507501207548606221221916) (lf 17248821471) (lf 3227941)) (node (lf 106113677910169) (lf 1630279) (lf 15638257833) (lf 3506535))) (node (node (node (lf 13355786375) (lf 92369446043676) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 132505178595473) (lf 811091)) (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (lf 1098981675319459988) (lf 53332555817045) (lf 141304224653533)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905906333) (lf 130307497435301) (lf 3522881)) (node (lf 1351843) (lf 1712327) (lf 1941739) (lf 3252619))) (node (node (node (lf 9731907717) (lf 10940039198) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 14698569875) (lf 1728691)) (node (node (lf 117110136316053) (lf 126455917625396) (lf 117110136316053) (lf 117110136316053)) (lf 335897) (lf 139103322218715) (lf 141304224751841)) (node (node (lf 1302559) (lf 131956697071716) (lf 1302559) (lf 1302559)) (lf 11806208975238779502624) (lf 131407277777063) (lf 3391829)) (node (lf 125906229502117) (lf 1794253) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 918828892453707908) (lf 11274616867) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783057) (lf 1540282755446259734) (lf 16980549861)) (node (node (lf 5838659591) (lf 136352327729216) (lf 5838659591) (lf 5838659591)) (lf 12685107355) (lf 6510338127) (lf 3293443)) (node (node (lf 53328528793629) (lf 138555109113976) (lf 53328528793629) (lf 53328528793629)) (lf 680003) (lf 62129454243881) (lf 3440993)) (node (lf 1035923583015338118) (lf 14832771277) (lf 132507191861423) (lf 13087408144))))) (node (node (node (node (node (lf 1106053) (lf 126453501706256) (lf 1106053) (lf 1106053)) (lf 97318121808009) (lf 15906611405) (lf 62129856946257)) (node (node (lf 113809185431687) (lf 12886237248) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 14430150809) (lf 16443416757)) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (lf 9224227824150620029082) (lf 122610245099679) (lf 3547567)) (node (lf 53328528777241) (lf 1859779) (lf 66528037642281) (lf 3228003))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 14966972559) (lf 9445818464107210014896)) (node (node (lf 10134659219) (lf 16107044899) (lf 10134659219) (lf 10134659219)) (lf 33538661834773) (lf 2039961) (lf 16980599003)) (node (node (lf 10404369013426366930962) (lf 117661971955796) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021045) (lf 6913040483) (lf 3309867)) (node (lf 123705863938201) (lf 14430101703) (lf 136904835899561) (lf 3342703))) (node (node (node (lf 13356032135) (lf 116558702215196) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 16175079633) (lf 2007267)) (node (node (lf 46732801122309) (lf 15771959336) (lf 46732801122309) (lf 46732801122309)) (lf 4228276247) (lf 68725718605853) (lf 9445872513900345131196)) (node (node (lf 33537319477275) (lf 138552827412566) (lf 33537319477275) (lf 33537319477275)) (lf 516155) (lf 9003074083391570215076) (lf 3227975)) (node (lf 55528894308389) (lf 14027366537) (lf 68727060930661) (lf 3473785))) (node (node (node (lf 10268844169) (lf 13087522846) (lf 10268844169) (lf 10268844169)) (lf 12819226767) (lf 12544308438262509879316) (lf 8121131093)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 3557105689) (lf 139103322218653) (lf 141303956250817)) (node (node (lf 86441664369572064459407374) (lf 131956831289446) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 141300197728433) (lf 9076870068535266394310) (lf 3359063)) (node (lf 1368103) (lf 1794243) (lf 9298226494919463764140) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 5436465223) (lf 13577312605488510992464)) (node (node (lf 927837191354310790) (lf 14228414548) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030800529) (lf 2040023) (lf 16577781975)) (node (node (lf 963853893275631750) (lf 15302418532) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570860061) (lf 53332690051153) (lf 3375385)) (node (lf 53328528744465) (lf 11953868503918561476612) (lf 15638257893) (lf 3424613))) (node (node (node (lf 1105927) (lf 15771828248) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 62128917192781) (lf 9445818463007429755056)) (node (node (lf 12013756563) (lf 16912449571) (lf 12013756563) (lf 12013756563)) (lf 99517816152213) (lf 104576584825608357357961242) (lf 68727329366077)) (node (node (lf 120407194837147) (lf 14227955796) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472885) (lf 59930162520133) (lf 3326257)) (node (lf 123708011454617) (lf 14430036103) (lf 16175145129) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 126454307012636) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 6107603027) (lf 2023651)) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 532533) (lf 68725987057741) (lf 9445872510601273245884)) (node (node (lf 121506840682651) (lf 15772418144) (lf 121506840682651) (lf 121506840682651)) (lf 4228243487) (lf 61029942616103) (lf 3244363)) (node (lf 88253503491431971867082756) (lf 1712265) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 15944059559941) (lf 125354929586206) (lf 15944059559941) (lf 15944059559941)) (lf 35737416605713) (lf 9003002017000365523092) (lf 8389566517)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (lf 8120705065) (lf 8265136760400524181660) (lf 1157563659344150720)) (node (node (lf 8191210140627843104918) (lf 16108052592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153027620231151776) (lf 9076870068535266164902) (lf 3490135)) (node (lf 6912532487) (lf 6241787981) (lf 7584211023) (lf 86871082516496)))) (node (node (node (node (lf 1597587) (lf 10939990040) (lf 1597587) (lf 1597587)) (lf 483375) (lf 6375989319) (lf 13577312604388730732592)) (node (node (lf 6493974569610265067656) (lf 15033720928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 434227) (lf 16711950549) (lf 16712130793)) (node (node (lf 18143619768341) (lf 1597547) (lf 18143619768341) (lf 18143619768341)) (lf 68723570810925) (lf 12986944728738600452128) (lf 3326235)) (node (lf 88521357631633) (lf 15369543813) (lf 132506789404841) (lf 3408231))) (node (node (node (lf 9597689991) (lf 86871887822876) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 16174948559) (lf 1007715)) (node (node (lf 46731190509587) (lf 11274838056) (lf 46731190509587) (lf 46731190509587)) (lf 1098981675319574676) (lf 16846119067) (lf 14020088513050675216444)) (node (node (lf 120407194820755) (lf 138552693194836) (lf 120407194820755) (lf 120407194820755)) (lf 103915996946589) (lf 107598678058756990325784612) (lf 3522871)) (node (lf 319523) (lf 8486466157489704943750) (lf 909419) (lf 3391859))) (node (node (node (lf 10268778631) (lf 136349911810076) (lf 10268778631) (lf 10268778631)) (lf 7449600047) (lf 14295916691) (lf 2056371)) (node (node (lf 117108525703317) (lf 117659824472116) (lf 117108525703317) (lf 117108525703317)) (lf 532521) (lf 51132995575837) (lf 210014103650366)) (node (node (lf 8117414157133615939732) (lf 126459138850916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1581121) (lf 13208364209916567371814) (lf 3178833)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 132507057823949) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 131951999451166) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 1540282755446358086) (lf 16712114405)) (node (node (lf 5838659603) (lf 12885778496) (lf 5838659603) (lf 5838659603)) (lf 4228358203) (lf 53332690001999) (lf 3187075)) (node (node (lf 1318945) (lf 16913358972) (lf 1318945) (lf 1318945)) (lf 1597507) (lf 66527500755045) (lf 3318163)) (node (lf 127004935774343) (lf 7315628109) (lf 110620845065368920025317422) (lf 98965710602256)))) (node (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 16040730831) (lf 141303419347121)) (node (node (lf 7674638256168252850312) (lf 15436374118) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 16711852185) (lf 8389615707)) (node (node (lf 10805780629) (lf 16643981379) (lf 10805780629) (lf 10805780629)) (lf 106115557187765) (lf 15101304993) (lf 3227943)) (node (lf 106113677910161) (lf 56630687948871) (lf 136905372803301) (lf 3228009))) (node (node (node (lf 10134610055) (lf 98966515908636) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 16174948557) (lf 679987)) (node (node (lf 46730922074117) (lf 123156577386536) (lf 46730922074117) (lf 46730922074117)) (lf 417815) (lf 68725987057755) (lf 141304224653501)) (node (node (lf 981886983952629915) (lf 14362173526) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298023808194401632412) (lf 9003074085041039229124) (lf 3547567)) (node (lf 1368227) (lf 14027382921) (lf 1958123) (lf 3375481))) (node (node (node (lf 92919001325701) (lf 92369580261406) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 1744981) (lf 9224480056518695862450)) (node (node (lf 99516339626117) (lf 12080472116) (lf 99516339626117) (lf 99516339626117)) (lf 991273) (lf 139103053766869) (lf 141304224751809)) (node (node (lf 34636831121435) (lf 136354743648356) (lf 34636831121435) (lf 34636831121435)) (lf 106115691421873) (lf 128108608413863) (lf 3424597)) (node (lf 125906229436549) (lf 1925325) (lf 139104127590573) (lf 3383707))) (node (node (node (lf 1171471) (lf 11275624488) (lf 1171471) (lf 1171471)) (lf 132504104607919) (lf 12617996332616565440534) (lf 16980549845)) (node (node (lf 87421443301523) (lf 138551351017536) (lf 87421443301523) (lf 87421443301523)) (lf 16845873339) (lf 6510338079) (lf 3326211)) (node (lf 53328528793625) (lf 811075) (lf 66527500754985) (lf 3473761)) (node (lf 1384489) (lf 15906513101) (lf 1080995317913600174) (lf 116557896908816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fe1cf84f708ed 0xace159864b0579 0x260606f81db066e 0x260e06f81d50565) (w 0xd344c2c69d0da9 0x26262268478930f 0x262e359863908c5 0xf4a4c6c6390da9)) (q (w 0x1f543c6498f8b3a 0x1b2a4c8c7ab0f1b 0xada365c6cf0c8a 0x1f7c3b346cf865a) (w 0x265627f89869327 0x1dec4cbc7d50fa5 0x266e28a86b31333 0x15224cec5d1099e))) (q (q (w 0x15a22a1c5430c8e 0x1b4a2a4c6530cb6 0x21c04d499f8bd6 0x11e24d0c3eb00fa) (w 0x113423349a38c7e 0x269e3ef87dc934b 0x1adc36a89a98fa2 0x624d5c69d0a0a)) (q (w 0x11ea4d6c0ff0206 0x190c15b49af81f6 0x1acc4cb87aa9363 0x1f7436b47ab8c1e) (w 0x175446d49b38e12 0x25f24dac8e311ce 0x23c24dbc67b0d02 0x1b124dcc6df0dba)))) (q (q (q (w 0xd4c11649bb8c9a 0x149c2aa49bd86a2 0x270624d88d4937f 0x126c47649c391ca) (w 0x127449a49c591fa 0x208a4e4c4a7138f 0x272441989cb8936 0x273e2518952939b)) (q (w 0x128441349d1894e 0x23524e9c9d11066 0x1f7c3df49d5893a 0x1f7c3ad49d78fba) (w 0x23f24edc76713b3 0x27764a988790342 0x21b24efc7cf0e99 0x1de24f0c1af033a))) (q (q (w 0x27963ee89e38fbe 0x74410549e78a32 0x276c23449e98502 0x1134333847713d7) (w 0x1c243da864093db 0x27be24e89288f6b 0x1db24f8c57b0c29 0x1d424f9c79b0f62)) (q (w 0x27d61eb87150f46 0x1dec4fbc7d50eb9 0x20a42d2883293f3 0x27f624e88ec93f7) (w 0x11dc4f1c9e30ecd 0x1e063c1878093ff 0xbe625682f90251 0x1ada256c69d0da1))))) (q (q (q (q (w 0x1f143af4a018fb2 0x281631c86d09407 0x1d74381877b0a35 0x282616086d4940f) (w 0x1b4a505c4a311e1 0x11342324a0d8d3a 0x75c4ad822c941f 0x1b52508c1bd03a2)) (q (w 0x69441b4a13868a 0x285e0ca816c942b 0x286641f80dd108d 0x8b250dc653056d) (w 0x129c4724a1d8502 0x28861468374943f 0x212a511c40b0d99 0x1f7c3d44a258946))) (q (q (w 0x239a514c795144f 0x24d2515c67b0cea 0x1b2a516c8e501ba 0x195c3634a2f8baa) (w 0x19fc49a4a318c96 0xa343134a338cea 0x28de31886d4946b 0x24ca51cc1d70569)) (q (w 0x1d4a51dc8e301ba 0x8641eb87270eee 0x1a0433a88e4947b 0x290614f82b6947f) (w 0x34400c4a4381a2 0x291e146836c948b 0x1b22524c1d10565 0x29363408a4b865e)))) (q (q (q (w 0x1196232863508d5 0x1ca610c87010e51 0x293e19d86810d91 0x2352528c6a90459) (w 0x35e50c80d501ae 0x6250cc23d0459 0x1b2a490c8ad1242 0x2512529c4ed0bb6)) (q (w 0x1d8252ac491094e 0x20a252bc7910f62 0x11aa52cc8310b02 0x1e0c3b1446b940e) (w 0x296e26588348ec7 0x297646c81af119d 0x297e49481af11d9 0x298649c81af11dd))) (q (q (w 0x842531c28d0429 0x1f0a532c1bd037e 0x27dc3e04a678f8a 0x29ae120822c94d3) (w 0x1e52536c35306a2 0x1a8c36a47958fbe 0x29c631d86d494df 0x862539c4e107d5)) (q (w 0x289c3ee47278e4e 0x84a53ac6d3144f 0x293a53bc59d03ee 0x108c3004a7989ce) (w 0x29f6375862c94f7 0x4ce22e81330971 0x85222eca690d25 0x18ba53fc28103a2)))))) (q (q (q (q (q (w 0x11e2540c5dd050a 0x1d9c3ee8a83931a 0x2a1628c87790e12 0x217642e88670031) (w 0x41608281070202 0x224c48389ad10d5 0x134c0a64105820a 0x223c4d6886890cf)) (q (w 0x13e454249ad9206 0x16bc1468212950b 0x69419a8374950f 0x2a2e3e287d69513) (w 0x1ada522c0e31489 0x1a7435b4a8d89a6 0x145e0c48516951f 0xdaa548c69d0d69))) (q (q (w 0x1792549c26104b6 0x12cc2854a958806 0x5b60b9816d0842 0x197a210c3950a89) (w 0x13e423b44b38d56 0xf5c4ef87a0952f 0x1f143b547a18bee 0x11dc54cc7e313bf)) (q (w 0x2a763de86f89537 0x179254fc0050e4a 0x2a8629f8545048e 0x179412082470429) (w 0xc9c19c822c9547 0x1454e874e954b 0x171435a4a9d87ae 0x1c243e886b2954f)))) (q (q (q (w 0x1c0c3e986b69553 0x26664cc86b69557 0x1d9c54b4aad8a36 0x2ac63ad8aaf8e12) (w 0x12e202dc05b0429 0x8b225cc12f09c2 0xcf41164ab3853a 0x13b453943298652)) (q (w 0x1784015840c867b 0x2a41f5822d0032 0x56c0ac812f025a 0x4ca097c33d0652) (w 0x1cc1f580190d4e 0x4be19e812f00f2 0x1b52099c1c70a6d 0x1c0437f41c793ca))) (q (q (w 0x103614f80b0867b 0x1514120861f1529 0x17860eb8541042a 0x7ea37fc2cf1039) (w 0x29ce0238701837e 0x2a563f387810a21 0x14fa55ac99509fe 0x1f4255bc4630712)) (q (w 0x2a3c23b8ab99326 0x1b9c40e831109f2 0x2af628686f09577 0x1a7423b8ab90d65) (w 0x2aec41885c709f2 0x20d440d88290996 0x198433a867b0cee 0x181c3684ab9889a))))) (q (q (q (q (w 0x1f443f185110d66 0x1dac38487050ef2 0x19b426584770ece 0x1b7c41a84f90d3a) (w 0x1e0c3b74abb889a 0x2af2560c735157f 0xeb441288311576 0x2af61ce849b1046)) (q (w 0x5b40b880ad021d 0x204c097826304c2 0x62c0c187eb1022 0x1454214843302ee) (w 0x6fc28683830a22 0x209427c882f008e 0x5b60678a40825f 0xcec561c9830032))) (q (q (w 0xb5c16788191036 0x1a6c36a4ac58706 0x2042564c341158f 0x4bc2668acb958a) (w 0x11dc3b387090ef2 0x2aec40e8abd09f2 0xea402381bf1062 0xeb44128ab9089a)) (q (w 0x4be1ce849b1046 0x145435b83591309 0x1c143bc87d10fc6 0x11dc3b3876b0e12) (w 0x1a7433684cb06b3 0x1b6c40e883509f2 0x2094226812f0dce 0x126c411839d075a)))) (q (q (q (w 0x1a742268358825f 0x20921acc4cb0cda 0x20d41ac8ab9875a 0xe7437386db103a) (w 0x4bc278849b1046 0x2b3634e86b2957b 0x1de428a818b1595 0x6fc23b87670e12)) (q (w 0x113409784f1008e 0xeb44128abb103a 0x126c4118abd1062 0x2aec28686f1073a) (w 0x2af441883ad104a 0x4be1ce849b1046 0x2aec09786750de1 0x14341ce83ad104a))) (q (q (w 0x2af4418849b1046 0x1b7c562881c825f 0x132c40888350cea 0x11c0df812f099a) (w 0x119a097c49b1046 0x2aee33984cd018a 0x157c55ec68b0d31 0x1902565c12f158b)) (q (w 0x119c23182a70a5e 0x132c34e86b70d66 0x19d433b88351052 0x1f443ad86731596) (w 0x1c0c3db87670e12 0xe7427c84770ed2 0x2b2e24d8823089a 0x206c567c67b0d31))))))) (q (q (q (q (q (q (w 0x4bc2af868b1596 0x27fc28a412f9572 0x2ae64fc851493ff 0x1452565c44d08ed) (w 0x278c28a4ad19332 0x1c4e383871295a7 0xdd41b983311379 0xc841b74ad58332)) (q (w 0x2b54140822d137a 0x10cc28c4ad78332 0x2b6e16988d495b3 0x1a2c34c867b0cf2) (w 0x238a56ec12f0abe 0x28d62e285c7146a 0x119c22683ad11ad 0x2f456b883e95bf))) (q (q (w 0x1d7c4ca886115be 0x1f5c38487050fba 0x233c51a86b30fa2 0x238446d82d90d3a) (w 0x1a6433d867705a6 0x158c2af81bf0d16 0x158e0fa84cb0cda 0x1f5a382c0bd107d)) (q (w 0x1acc232875f9406 0x15042a285c50712 0x18e42334a358cda 0x1be40024adf8d6e) (w 0x19dc29f46f98df6 0x17142e3893b0df7 0x1134558846695c3 0x98412d836c95c7)))) (q (q (q (w 0x2b9e173812e95cb 0x2b8c57383ad1179 0x132c336839d0182 0x158e0978add0ac6) (w 0x189c31683ff0bcd 0x1de408d851487ff 0x2b8c54b87670e12 0x235c573c44d09f2)) (q (w 0x19b41ce867b075a 0xc2435b4ae98996 0x2b86570894295d7 0x2bb627c84ff10d5) (w 0x2b742b18ae90d31 0x158e097855f0d16 0x1e9a259c4590965 0xfd43594add8e52))) (q (q (w 0x1cde383873695d3 0x8b2577c29f0031 0xb640974af183ea 0x1c1e383873095e7) (w 0x862398ca9f0431 0x1d7c23347258e4a 0x18e43594a9f8d66 0x19b43ad87d108ce)) (q (w 0x1d3e3a783d695eb 0x8b257bc32d1585 0x7141594af9863e 0x8b257ec53715f7) (w 0x2bba19bc337064a 0x2bbe15e82b703aa 0x2bfe47c83371081 0x118c580c6390d6d))))) (q (q (q (q (w 0x2c0e381875d0fa6 0x1dfc3d7c7b10f5d 0x2b12582c51b0c2e 0x90c15b4ac58cea) (w 0x2c2616c88b4960f 0x1b7c0978b0b85ba 0xb6447d4b0d958a 0x2c4616988ce961f)) (q (w 0x2c560978b1385b2 0x1a6258bc6db0d31 0x1c1258cc6750dbe 0x2bc15147058182) (w 0x1c0c3ae84648547 0x2c762ef85409637 0x2c7e0c881871081 0x12590c9f70e21))) (q (q (w 0x28aa37ac6f70dea 0x133423346f785a6 0x2bdc54981fa9647 0x61c47f8859065a) (w 0x2c960df81770322 0x1452593c44d152d 0x13e442c8b29899a 0x2c9416c88ff15ee)) (q (w 0x2c9616988e7037e 0x1334595c1870a29 0x2c9416e88cc965b 0x2c945578778964b) (w 0x4bc023839d0706 0x1bdc1d68947089a 0x13e41ac46f7825e 0x2abe590846686b3)))) (q (q (q (w 0x1bec590c38908c5 0x2cbe16e88bc964b 0x67c1b54b3183ea 0xad440082031667) (w 0x146c18f829d0866 0x29fc0c3822d137a 0x26541e1884910d6 0x1b9c33d894315ee)) (q (w 0xb6416988ef11ae 0x11c0df838303f6 0x157c3f0877b1282 0x2cc437b85630996) (w 0x2b8257bc12f075a 0x1b9c34e86b30776 0x1c0c3e982d911de 0x4bc2b0855f15ee))) (q (q (w 0x158c265866d075a 0x19b42658ae70dee 0x1bde097839d0dee 0x2cb44208aff1585) (w 0x2a5c3b387090ef2 0xb64477844d09f2 0x1b7c5898b0b03ea 0x1a2c1ce83830d32)) (q (w 0x19d42af8047037e 0x1c2627c89fe8e07 0x4bc1d687030ded 0xeb424d89268def) (w 0x1f4e16c88ec8e07 0x4bc37b8ac50dbe 0x2b1436f8b1495c3 0x7d45528aee95cf)))))) (q (q (q (q (q (w 0x2c32577c675037e 0xb6447c4af783fe 0x291457b8b0915de 0x2b1436f8ae115ce) (w 0x4bc02381bf0706 0x2b161cc8544948b 0x2b0a4d5c34d1355 0x19ec0df81f5066e)) (q (w 0x2b8616e88ba9587 0x126c37b812f03ea 0x1c0e37b870295cf 0x134c33585c71551) (w 0x11f4423892b0ece 0xf0c07a8ac30bc2 0x2b9c38184f903f6 0x23b4373869d1266))) (q (q (w 0x24c449b856315e6 0xe741c1867b0936 0x15842af8047037e 0x2b6c52286f7025e) (w 0x5ca097c12f0dee 0x13e445e41fb81ce 0x158634e86b88abf 0x287a097c49b025d)) (q (w 0x133457145638d22 0x48a35cc0c50ce6 0x19404f46f781ce 0x291636d862c8e07) (w 0x2aea097c4a7025d 0x281e22684cd140e 0x2aa629a8a5708cd 0x2b72561c5c70d65)))) (q (q (q (w 0x95c32085f70376 0x181c18682a70826 0x1b444c285b50472 0x1eec35986b70a22) (w 0x1e0c3e887790fc6 0x1dac3b787df0f8a 0x11345938ae30ece 0x13e4265869d0cde)) (q (w 0x236131808c8ed7 0x1dbe1668ac108f5 0x21a23c1c32b15f1 0xa3c3814ac181f6) (w 0x1b4451386108e07 0x1514201854095b7 0x2b9e3af846295bb 0x1ada3efc7df0f15))) (q (q (w 0x3ec3b74aef8ebe 0x29d4308476f869a 0x11ec31e855494eb 0xdbc13e878295e7) (w 0x13644d24af786e6 0x195c11e82b4934b 0x119a57cc2410d8e 0x1a74577c4d915de)) (q (w 0x27a584c66d15ff 0x17ac3684b0d8112 0x2cb626c8466962b 0x2cc63688a270c29) (w 0x15b259ac7c50fc5 0x2cde345858d0a56 0x18ba59cca8b0f1d 0x1aca2aec62b0aba))))) (q (q (q (q (w 0x2f457f462b8c6e 0x276c2334aff8cda 0x14144c44b3b9312 0xcbc4bb8782967b) (w 0xc84198822c967f 0x2abe557811c9683 0x87c14e81e30569 0x2d160d583749687)) (q (w 0x28f2211c4230bfd 0x2a3a5a3c5f30bea 0x18f42ac4b4989b2 0x261e28289869697) (w 0x18425a6c4a51039 0x14344e94b4f9322 0x2d4e2f5855496a3 0x15525aac5eb0c21))) (q (q (w 0x1f143c74b578c6e 0x295e52b85328f1f 0x1f7259acb350f31 0x1a7459847dd93b2) (w 0xdd414489bc93b3 0x1ec43cd4b3186de 0x2d660f485588f37 0x1e425adc5c70d69)) (q (w 0x35415947918f62 0x2d7612d83728f63 0x2d7e1958783137a 0xdbc1ba82871379) (w 0x9f4044826a96c3 0xcac3c18b5f137a 0x195c15b426b96c2 0x12ec05986c916bf)))) (q (q (q (w 0xdd25b1c46308d2 0x101c28f85e30482 0x1f0a5b2c6c70d92 0x1a7434986b71516) (w 0x2d2c23d47c38cc6 0x2d2e4c987be9517 0x1a4a5b3c4d90f85 0x2d2c23c49d793ae)) (q (w 0xc1a5a5c44d0d26 0x2a644c44b69825a 0x2db64eb898496d7 0x2dbe01080230565) (w 0x119a5b8c2df1065 0x25ca534c69314d2 0x199c49b4b7385be 0x17543634b758cc6))) (q (q (w 0x24cc2f5892c96ef 0x24b4226893c96f3 0x2df62f5855696f7 0x1d9a5bfc2df1269) (w 0xaca3b3c5370fbe 0x97450c47df8166 0x14145b589869433 0x2cb442b4b8181f6)) (q (w 0x2e0e33680b301aa 0x28625c2c03d0ad9 0xdd415b82bd053a 0x2e1e3338b4a857b) (w 0x1aca5c4c3671619 0x14145a5475f8ebe 0x191c32d82b49697 0x2cf25c6c5411717)))))))) (q (q (q (q (q (q (q (w 0x1d763ae87d50ed2 0x2cf6323865b0571 0x2e3e2d084470c59 0x125c8c40b00f9) (w 0x13644d5433d867a 0x11343ae8b2c9727 0x161c2c2895c8ebb 0x2e5e07d8876972b)) (q (w 0x27a5cccb8110f1 0x77c15c4b9b810a 0x149c2ab4b9d8d0a 0x113422e8b2c973f) (w 0x2c1c15c445d8cce 0x240038112960f 0x2bee1848afa9743 0xb5c5d1c2df11f9))) (q (q (w 0x1cf639f873c974b 0x1b325d3c5270ab1 0x11e25d4c5c50d36 0x91c3654bab9532) (w 0xcb45b38810975b 0x9c44184baf8612 0x11345844bb18fd6 0x20725dac0bd1767)) (q (w 0xb744194bb79616 0x444007810c9773 0x6844de8372821b 0xb7c16e8b508223) (w 0x2eee59a86d696a3 0x26923ccc7c50f31 0xc8c11649a58cc6 0x198c5b64bbd8666)))) (q (q (q (w 0x2efe295856696db 0x1c6a59dc44d1675 0xb7c472471b8e7e 0xbcc4724bc185a2) (w 0xb9c4194bc39036 0x21ea5e1cbc305d2 0xa241ba4bc581f6 0x16f43634bc78656)) (q (w 0xdbc15b82bd0cae 0xa7c08942bd865e 0x9412281e29793 0x236020808c9797) (w 0x18025e5c1bd1795 0xe0c1db46018b7e 0xe6e1c0839a876f 0x17fa0fec1bf03f9))) (q (q (w 0x16f42f145ff8b7e 0x17962de85e48bc7 0x78a2f3c5bd0bcd 0x6f40f041e3837a) (w 0x7960de81e483c3 0xa8a53dc5bf14f5 0x6f450c42a3860a 0x108e2df84229433)) (q (w 0x26c2367c0d50d9d 0x6dc0f849b18ca6 0xe461bc839083e3 0xe921d1c37b0745) (w 0x6d40e743a586f6 0xe3e1bc838e839f 0x14a22fbc5b70bed 0x16453b45298b72))))) (q (q (q (q (w 0x1086341842094ef 0x2b1258ec67d1639 0x19b45964ac58d06 0x2be619c8af8965b) (w 0x2d0a551c5bd1545 0x67c5b04b438452 0x2d2e3338b4a96c3 0x2a7a4cec66b1339)) (q (w 0x16dc5a34a9f8cda 0x9ae0cf826a968f 0x26822f0c67b0bc1 0x1b945b249a18026) (w 0x2d8e3408b6296cb 0x862002c6fd0009 0x1cac11d42198e46 0x1bf63a583d68477))) (q (q (w 0xf5a391c74d07ad 0x1d4c1eb472b8ea2 0xf5e3aa83d68e97 0x12ba3a6c773095d) (w 0x1e1c29444af8eea 0x14a63c485288ea3 0x19023a9c7b70c81 0x1eec32047558f72)) (q (w 0x1d363ea874c8c83 0x1d523a9c7d50ea5 0x1cfc38c47558f8a 0x8663e682188e33) (w 0x1c8a37ec7cd0df9 0x1ef438e47238f9e 0x1c7e3de871e8e3b 0x1d1a39fc7bd0e85)))) (q (q (q (w 0x1ef43cf47438f7a 0x1d463de87508e8f 0x12395c7a30e55 0x1ddc3a540058eee) (w 0x1c5e39d87168e97 0x1cba390c73b0e41 0x246400c472f8e76 0xf861f080188e77)) (q (w 0x621c2c3850031 0x222400c43818702 0x1dd648b80188ee7 0x621bbc3770031) (w 0xe1c00c43838706 0xf6e1ed8018870f 0x621f3c3e70031 0x243c00c47779172))) (q (q (w 0x1e2648180188f0f 0x623cfc8eb0031 0x247400c47a3924a 0x1ee648380188f6f) (w 0x623ddc9130031 0x242c00c47bd9042 0x1f3646980188f8b 0x623e7c7fd0031)) (q (w 0x5c1f54019908a 0x3600683ea802f 0x1cea009c01307d5 0x70415143eb914a) (w 0x1cee0d987728547 0xdda3b9c8a30ee9 0x70c1c343779116 0x14a60dd8528870f)))))) (q (q (q (q (q (w 0x1dda3a8c1bb0ea1 0x226c3c3477590fe 0x1e1e44787888eef 0x1e8a3c4c8870f3d) (w 0x22a43db479f9162 0x1ede44987b88f47 0x1ef23dcc89f0f75 0x225c3e247bb902e)) (q (w 0x1f1644187cc8f7b 0x623e6c7f30f9d 0x1a0457c40199076 0x17862d385e08f9f) (w 0x24823eac0071341 0x25cc0068013002e 0x1ff63358b5a8fe7 0x150414e85d9067d))) (q (q (w 0x1a1459e82b30572 0x792410c5a303ae 0x167453b8211047a 0xa7c15c484583ee) (w 0x1994495488983ae 0x17ac46e48a58cce 0x160446d48b991c6 0x16044bd48d391c6)) (q (w 0x160449948eb92c2 0x16044b349039256 0x10a405049078aee 0x97413380969217) (w 0x244e01482b4921f 0x8b448bcb43053a 0xdd41b787cf04ba 0x1d041c74919857a)))) (q (q (q (w 0xacc5e5815a923b 0x265c3158534924b 0x2a72315c66b0f1a 0x11aa4d0c451089e) (w 0x2bf257cc4cd017a 0x119423180b30c7a 0x91c2f14afd8ce2 0x27dc3c68afc9687)) (q (w 0x2d0e2038b4295fb 0x194c36386c9056a 0x9045284b5b8c9a 0x2462528c6cb0d92) (w 0x78a48cc32f0d02 0xad415b8029048e 0x2f3636586c90cae 0x245e14e8917056d))) (q (q (w 0x9f6143827d0459 0xdaa074c0e90df1 0x7a42ab4bcf8682 0x29ba5e8c5270bd6) (w 0x10bc1eb4bd389ea 0xac0724bd58856 0x12ec34d86c897af 0x18425ecc5110daa)) (q (w 0x12e25edc5b50b6e 0x1166353850708b2 0x12e622d81090161 0x2f76067812b053e) (w 0x22b44b9827d1019 0x2f864f2851497bf 0x2f8e25e84f517a6 0x2f962c3858312bd))))) (q (q (q (q (w 0x12f45f3c4f50a29 0x269c4c6846697d3 0x14543bd877913ee 0x2fb635486c897d7) (w 0x78a5f3c4c117cd 0xa1c03e4bef847a 0x101403e4bf1880a 0x2fce2f58b9e880b)) (q (w 0x2fd61a684ff0dad 0x141e28485070fe5 0x1e22284c52716a5 0x2d4e0068013002e) (w 0x2ea63078ba90da1 0x176039805d0141 0x1b525fbc0531735 0x14d444c4bf98692))) (q (q (w 0x3a20dac1b50376 0x1c6c0b140e981e2 0x248c2e3853282c7 0x2fee1bc837f121a) (w 0x25d25fec4cb0a35 0x2ffe2da85bb0d6a 0xc72600c69d0ff9 0x1a8435b431d8e72)) (q (w 0x2482601c30f0e73 0x2b32602c05d17ee 0x2482603c66b0b8e 0x1b4a604c1090216) (w 0x118a127c24f04a2 0x1d5a128c37d06f2 0x14d23abc4350dfa 0x9945524c0b8b72)))) (q (q (q (w 0x1ce2606c1bf0b7e 0x1e443e3430b8616 0x11941c589a08e73 0x2162607c25108ce) (w 0x23a2608c32f065a 0x304e491891b0dc6 0x1b4260ac5dd1379 0x1b5260bc5bb0b6e)) (q (w 0xfdc2994c198d4a 0x30761d685669837 0x1b4260fc44907a5 0x308627e85190826) (w 0xe02605c5b51815 0x17740f14c23805a 0x5c0098776984b 0x22c459f4c27801a))) (q (q (w 0x6f46114b3f865e 0x2d4e47c8b529847 0x1f1a614c6a50da5 0x5c1c14c2b8f36) (w 0x1e9e3d385f6985b 0x1cc2617c7430e9d 0x305431743138626 0x4c3db473186e2)) (q (w 0x30564a08017001a 0x1b32602c1971809 0x2ce42994c318d52 0x19ac2e883ed0d66) (w 0x11240cf87309673 0xdb2398c6e30522 0xbfc48b4c338682 0x30d635486c685ff))))))) (q (q (q (q (q (q (w 0x118c61bc5310d65 0x30ee4fb89971873 0x2b425f0cbe11309 0x30fe27f8c3d8d3a) (w 0x1d3a620c0131845 0x2faa621c4fd09ea 0x1de2622c4cd017a 0xcec52949b39366)) (q (w 0x9a43c14c478db6 0x67c5b0826b15ee 0x3126265851484d7 0x312e26484310a35) (w 0x8b2626c4d30a29 0xad2144c28904fe 0x392627c1c1037a 0xcb441d4c5182a6))) (q (q (w 0x31560d4837498a7 0x315e57e83091605 0x316607080e30031 0x1ffa62dc32d0565) (w 0x223c498886904d6 0x20ec1968c4e98bb 0x25bc135880a98bf 0x256c13588049017)) (q (w 0xe9c1d78c2c98c3 0x318e34f86b2985b 0x1c0262cc0d118b1 0x31962b6856704ca) (w 0x14544fcc9f908cd 0x244e48982b698cf 0x1b42634c5e9173d 0xad24f2c51513ca)))) (q (q (q (w 0x194c3638913184a 0x107c2ff4c258c9a 0x31b605e8b2c98d7 0x7c2637c2511201) (w 0xd41d1471f8e3e 0x1e4c3b18462806b 0x174459c85330c72 0xe2c4c543ed87da)) (q (w 0x265c4fb866b0ba2 0x104c20785548f27 0x2ce63358c569317 0x1aea1f6c66b07d9) (w 0x2fc2324c578b8a 0x299c3494c71871a 0x31d628a8c738efa 0x22ca63bc7810f91))) (q (q (w 0x62c5944c7985aa 0x31f606a82b698f7 0x2b6a63fc7530fc1 0x1ff256dc5eb0d3a) (w 0x29d2640c7e1132e 0x29a253ac5c70d3a 0x141459d4a69889a 0xaf634082bc9907)) (q (w 0x17543624c858dca 0x32263d7860e990f 0x232a645c7c10d25 0xb6c45a4c8d85b6) (w 0x322e3c68c8a991f 0x22fa5c2c03b1709 0x11e2648c4a30abe 0x14ca649c51513c6))))) (q (q (q (q (w 0x31dc28c4c958b8a 0x16044644c978d26 0x2aac3f04c999182 0x1452555c9850d3a) (w 0x282423c4c9b8abe 0x32764c989a71413 0x1d6c35b82a908cd 0x132c34e8c9d0fa2)) (q (w 0x1b1a64fc44d0ce6 0x2b5419a836f14da 0x3286219861694db 0x9cc651c4331609) (w 0x329607d8c9284e7 0x17ac36b4ca789f6 0x32ae6398b289953 0x22f4656c4fb1311))) (q (q (w 0x3fc0808caf90be 0x3ec4c44cb181ce 0x15041848c569967 0x2e740ef865b0566) (w 0x41c6574b9d8d0a 0x2e7262bc0e70206 0x2a3c4664b9d81b2 0x2d6a657c309065e)) (q (w 0x18e46494c25984a 0x324265bcad1196b 0x1a7461d4c918922 0x233437189189877) (w 0x2e1c2c088c91876 0x1da4333887f118e 0x32e6460844d08f2 0x1512646c4a71919)))) (q (q (q (w 0x1a140ef8cbb967a 0xe245c385731972 0x11e43b489f708c6 0x323445a844d0cce) (w 0x22ec09180e71922 0x22f425388cb093a 0x217a646c0610922 0x127445d819d1966)) (q (w 0x264c6478491117a 0x129c46585150ef2 0x32340bb84a3117e 0x124425188bf0abe) (w 0x77c0d28924991b 0xcec16d82b3116a 0x132c26688cd107a 0x128c45f8c8d0976))) (q (q (w 0x129c465849d1176 0x15b42bd88c2991b 0x10c022853b170e 0x24942af88c901ce) (w 0x69437180570246 0x22d436686c90eea 0x194c32b865b053e 0xcec15b82db0566)) (q (w 0x1334466883d0d02 0x127445d84bb0996 0x129c4658491117a 0x14ee64684a3117e) (w 0x32461c4842907a5 0x2e1c23185110ae6 0x264c27d89f70ef2 0x11462b885f0ed2)))))) (q (q (q (q (q (w 0x15c09180e70206 0x32ba62bc44d0cce 0x199c23c8769132e 0x1d041c84caf889a) (w 0x30c1fa83918dea 0x265c58184670d76 0x62428a877b13ee 0x3f409180670fea)) (q (w 0x22dc43e8caf01ce 0x2334184844d0cce 0x1b3c41e855f065e 0x28c2968685056e) (w 0x22f462b8775053e 0x22ec25388cb0922 0x2a72657c8bf093a 0x1ed41c6897f0d3e))) (q (q (w 0xafc3c98b391326 0x2e1c3e087bf01fa 0x199c2bb85270d26 0xf0c6324a9d889a) (w 0x30ec3b44cb987a2 0x48c0738cb1170e 0x233454e88c31972 0x21f432186470d02)) (q (w 0x113433388c5116e 0x32bc2af88c10146 0x14ec62b8c8d0eea 0x22ec25388cb117a) (w 0x128c45f8491093a 0xae458381e2953b 0x1dd414f8caf153a 0x124445e853b18ae)))) (q (q (q (w 0x127445d84a71196 0x2a7664684a3117e 0x5dc0ce8ca710bd 0x127445d844d153a) (w 0x128c45f8491117a 0x129c4658c8f0a76 0x1dec0c58c9a8a77 0x20f4266846713ee)) (q (w 0x199c25188bf01aa 0x22f422684a71196 0x2cc24e88bb0922 0x2fc404c4a9d8a76) (w 0x217c1e98085013e 0x6240be84290fea 0x11dc28a8511073a 0x10cc4644b07907a))) (q (q (w 0x22d42af8b0697e3 0x27dc4c9877b153a 0x29a423385730eb6 0x33441e8775099a) (w 0x47c09080d901aa 0x128c45f853b0166 0x127445d844d0cce 0x129c4658491117a)) (q (w 0x17c43528a3c8243 0x11dc36b86d50832 0x31e229dc993134e 0x48625388cb0242) (w 0xada51bca370d25 0x7742a04a9d8d0e 0x10a404f45d98bb2 0x264c4c44b078112))))) (q (q (q (q (w 0x144262bc0fb1877 0x164c34c4c798ef2 0x4bc2b44c8d8d16 0x18c464e412f8ace) (w 0x13ec28c4c8f8ef2 0xe745934c9b8306 0x32be2958540994f 0x1bea658c59f0d31)) (q (w 0x155a65cc58d0a56 0x1b6c6584cbd966a 0x20641ab8b0a9963 0x16046394cbf8242) (w 0x9f456a4c738cd6 0x71c28a43218642 0x330617088ca838f 0x22ea661c1211032))) (q (q (w 0x14ac0974cc58936 0x11e2663c68b0b1a 0x163434c4cc981ea 0x11346624ccb8d16) (w 0x330c09088191992 0x333624788bc9993 0x1de44c98cc31992 0x17bc3684ccf8a2a)) (q (w 0x334e16988b299a3 0x1552664c9931991 0x1a624f9c47d13e6 0x26ec6584cd58cea) (w 0x334a4ddc6770baa 0x206432686c9065e 0xdd2658c6750242 0x1fd266bc1a904fa)))) (q (q (q (w 0x1aa466b85ab17e2 0x1de419a85190d92 0x22f42668cc9107a 0x1a6424d848f1176) (w 0x21fc46386751962 0x12ec6618cbf116a 0x132c6624bf1999e 0x330c5f88cb1919a)) (q (w 0x1b7c6584bf1999e 0x32fc45a8ccf17e2 0x289c3074bf19986 0x330a513c5eb162a) (w 0x2cec6664cb18936 0x22ea662c4cb0cda 0x1b7c4668cc51962 0x46c6618cbf116a))) (q (q (w 0x48440c8bf10232 0xc861908b609963 0x1fd40c3883d1962 0x2fc40bf885f031e) (w 0x231c43f81211032 0x157a3faccbf116a 0xdaa2afc7f5091e 0x330242fc19f04fa)) (q (w 0x157e09088190abe 0x2bce4c9879515e5 0x157c5b0c4a1117d 0x157e09088191982) (w 0x1b4a5f8c4470c5d 0x295c2344cb1966a 0x149c2ba8534997f 0x330e2298c929983))))))))) (q (q (q (q (q (q (q (q (w 0x246a662c0f508f5 0x322c5fd4cc98b02 0x28625fdc90d0b02 0x322e1ba836f0602) (w 0x207a666c69d0ea5 0x61c28d4ccf8926 0x336616c881e99af 0x94266dc2d911d1)) (q (w 0x234266ec4cb0cda 0xa7c6114cdf85a6 0x337a611c2b3056e 0x308c2374ce1865e) (w 0x3396070832d19c7 0x339e05e84cd08c9 0x336a674c0a906ed 0x293c66f4ceb8dbe))) (q (q (w 0x339c491884319d6 0x27dc24d890119ba 0x12844848cc50ed2 0x12dc1bc837d06f6) (w 0x331a676c9050962 0x129c40f4cef8bd2 0x33b62478ced19e3 0x2a3a679c2cf11a1)) (q (w 0x2b9e26c831515ce 0x33d61be837b1989 0x234267bc4f918f5 0x292a67cc6c9065e) (w 0x2a5c4824cfb8dbe 0x36e06d8ce899fb 0x178a67fc18115b1 0xa7c123837703be)))) (q (q (q (w 0xdda680c2b70566 0x34040668d0381b2 0xcbc36486cd0dc6 0x12dc1ee82d511a2) (w 0x2342680c9230962 0x34043408d0585aa 0x12444824d019246 0x1d6c4c98b271a0f)) (q (w 0x2344343890119ba 0xdda684c37b05aa 0x7d40ea822d0276 0x1ac543821514fe) (w 0x1a4c2b985771222 0xb7c09087c1051a 0x12744808cdd13ee 0x222c4868bfb1236))) (q (q (w 0x340433186ad122a 0x222209dc2d511a2 0x15cc5ce83770152 0x4843e087d90d26) (w 0x132c4fb876305be 0x324a5cec66319ba 0x3ec685c4fb02fa 0xddc09b88651a1b)) (q (w 0x210c1cc890509a6 0x36c672846f090e 0xdf409d8b9d1202 0x12d42588d011a12) (w 0x242206dc2d511a2 0x33b448f80db0946 0x4de170891e81b7 0x36e06d881f19da))))) (q (q (q (q (w 0x26ba09dc2e1103d 0x23a21ccc37d06f6 0x247c06d84b185b6 0xea42b340db99da) (w 0x12d60eb82b28753 0x30720b1c1630ee1 0x58c23f49af8d1e 0x15a20b1c37d06f6)) (q (w 0x276c1284b9d8406 0x2222128c6670732 0xcb40a043998d0a 0xb7c45b4c1d85fa) (w 0x2424686890499cb 0x12ec1be8499090e 0x6940ce813c99db 0x33f667e8908827b))) (q (q (w 0x33f2680c3350d95 0xdf41bd84a30922 0x2d6267ec7bf1326 0x340a5acc37f06f6) (w 0x322c1594d038152 0x342603581229917 0x4fc0568d0f833a 0x344617e832d183a)) (q (w 0x242443284cb04a1 0x1244251819d120a 0xddc056806b0246 0x240468882b303aa) (w 0xdda688cd03093a 0xadc159829f03aa 0x248c340832f1a27 0xb544688d031a22)))) (q (q (q (w 0x12c406d82df0242 0x340e24e89008243 0xadc0ef829f06ed 0x6a404f4d118566) (w 0x486090813a9a2b 0x58e07d84fb02c5 0xbf4167891311a1 0x345e47486750282)) (q (w 0x346633a833b1225 0x24143ad8993164d 0xdf41bd849308c6 0x34646794d1b86f2) (w 0x4ca68bcd1711d2 0x2432099c37f06f2 0x1d843c881330b4a 0x19cc1bc837d08c6))) (q (q (w 0x1a6c3da41338ae6 0xdda3b0c37f06fa 0x36c090891f1a2e 0x1b7636e8a788f23) (w 0x344448686711a35 0x12ec275890119b2 0x242406f833b0cea 0x1b7647486570dba)) (q (w 0x65468889831249 0x37c36e8cdb103e 0xc140a181410676 0x19d406d87910546) (w 0x1b761bb8121123e 0x292c06f814f1915 0x1b7c33a86570546 0x4cc34c42a3866a)))))) (q (q (q (q (q (w 0x2b5c53688b70c9a 0xdbc180825d0286 0x13ac0a7890106ea 0x19d448a888b0976) (w 0x2942099c3350dbe 0x66456a836f04ba 0x4cc36486a90286 0x1b7c33a89151116)) (q (w 0x1d6c2344133866a 0xdf433980c10ec2 0x23420a1c29706f2 0xcd415189130266) (w 0xddc33a80db122a 0x4ce090891f0dba 0xb4c40f813d06dd 0xbf4180891311a2))) (q (q (w 0x1b7c0998141060a 0x19d406d83770dba 0x337a099c121123e 0xa8e40f813d856e) (w 0xdba17ec675093e 0x13bc09e881f035e 0x19d4180813105fa 0x101c36f80af0152)) (q (w 0xdd412e8a6a8263 0x4f648a888b06de 0x4f40d2819d027d 0xdec23d413f8546) (w 0x4c409f42a386fa 0x19d436f86c90d8e 0x33ca098c0af0152 0x2bc0548675056e)))) (q (q (q (w 0x2402098c13111d2 0x234435c813f8936 0xbf633a837b056e 0x207c24b81431201) (w 0x234417e8909094a 0x207a17ec675056e 0x121424989010286 0x234442182fd120a)) (q (w 0x19d405480af056e 0x124c169881e8287 0x207c24f890085fb 0x1da43a982d30ce6) (w 0x241407d850508fe 0x50c095886505fa 0x1a6c15b88d1052e 0xdfc1be837b0262))) (q (q (w 0x2be05780a90cea 0x4c60cd80650245 0x207c16c8ce111d1 0x36c09980af094e) (w 0x1da2057c121123e 0x126c48f40db999a 0x244c67441338242 0x2344184867b056e)) (q (w 0x1f6414a82970d6e 0x33743ad87630f6a 0x19b4265837f06fa 0x19ec48941438d3a) (w 0x24040a189088337 0x247c05789230266 0x19ec15b40af8242 0x50e34e8a128267))))) (q (q (q (q (w 0x48448f84a1015d 0x33d406089ea815f 0x122c24b89051202 0x22da090c37906fa) (w 0x1a3434c42fd85ba 0x11fe0858480860b 0x183a36ec5d50a81 0x33723b0c5331322)) (q (w 0x248c565879193b6 0xdec33c86751202 0x1294090881e9323 0x2404491876b1212) (w 0x19ec33c867511a2 0x1a62090c37b0cc2 0x4843b5c68b0b32 0x11a2090c9050a96))) (q (q (w 0xde41be86730182 0x33143c8892293b7 0x126c40f890119d6 0x24141be837b094e) (w 0x207a3c8c48f0242 0x242425286e919b6 0x48624781210f22 0xada3c8c4a11211)) (q (w 0x19343298a4f02a2 0xbf419d85b1159e 0x248c4688a2b1086 0x27dc66e89db19ce) (w 0x207c4808cc50ed2 0xdf41bd84a70936 0x1e44247890506f2 0xbf6147862c82a3)))) (q (q (q (w 0x23a4509c4f90285 0x248c54b8a990dce 0x29ae1be837b0db6 0xd1449186df11d1) (w 0x17ac58a86d70d3a 0x246c54b8a9909f2 0x5441be837b14d6 0x241409089110f22)) (q (w 0x1541094121891e 0x1e464f6890082a3 0x674091849d0166 0x27b61bc837b0206) (w 0x17ac3b7871f0e15 0x17c40c0863b0106 0x58c36a81671826 0x3ec1a6899517ea))) (q (q (w 0x207c02c89ed10ca 0xf5416f82e10fea 0x1c6c27c88e90006 0x2a5c55f87e70ee2) (w 0xb6c092837d06f6 0xe090891f015e 0x502041c18f15b1 0x247a092c6a9096e)) (q (w 0x247a0b1c1210276 0x26f41b543d585b6 0xc6838162896f 0x24442bb890c8007) (w 0x84c10a81f703ae 0x22dc4688055051a 0x1a4c16f82d50ae6 0x23a41978d048e17))))))) (q (q (q (q (q (q (w 0x2ac45b1471f85b6 0xdf41bd82d511a2 0x1c7e38f866706f2 0x10cc23581891085) (w 0x246c3fd80b301aa 0x1c2c13581030246 0x23443e08865033a 0xb544fb825111d2)) (q (w 0x248c66e84cb05b6 0x245444580570e3e 0x247c333890506f2 0x67406e812288d7) (w 0x22dc47488d100aa 0x40c16f82db05aa 0x12442358d028e3f 0xe0018121015e))) (q (q (w 0x248c486832f0969 0x4ea235c6630cca 0xe090891f0006 0x34121eac12107a9) (w 0xf5447486e51496 0x48448f84e30cfe 0x3c09280031212 0x27ac67a4125815e)) (q (w 0x138e1bc837d017a 0x207a3b7c67d190d 0x199c27187f58946 0x49448489011086) (w 0x4960018121123e 0x1b2c09e830106dd 0xf5447486e5066a 0x242409281a709ce)))) (q (q (q (w 0x48448f813b0006 0x24142468162824b 0x4960018909024a 0x1e4209ec2970ea5) (w 0x33920b1c0b301ba 0x1a74320430180aa 0x1d8c4c982a3057e 0xde41be84690eb6)) (q (w 0x1234482866306fe 0x219215fc4991202 0x2cc09181031702 0x12644828901057e) (w 0x4ec18081af091a 0x49449183d511d2 0x247c05780031212 0xcb40ab40038242))) (q (q (w 0xa3431740af8356 0x49617087f48243 0x33414f845b0161 0x714108413b8202) (w 0xc062bb8692857f 0xf56106826106e5 0x151222dc5d51869 0x1b9452544e38a56)) (q (w 0x1fd633e8b768f23 0x1fee34783ad0add 0x1792284c5750a11 0x128448f49eb8492) (w 0x2d644884125824a 0x1e6c2d88599116e 0x33d467849ed8ae6 0x27b43b6848f120a))))) (q (q (q (q (w 0x12ec4ed8cf893db 0x23a463789231202 0xd14318869d0936 0x27dc3f386d70da2) (w 0x193467a8769157e 0x17ac092890909f2 0x27b434c868b1222 0xc144824a6b99e2)) (q (w 0x2a7a182c9ed14d6 0xdf44f6c0c10d3a 0x333c09289090996 0x24342e3867b11a2) (w 0x240433a89230cee 0x264233cc3050cf2 0xc1433c890509f2 0x4fa182c1251212))) (q (q (w 0x11dc3b489f719ba 0x242427c837d06f6 0x1b7c491813f824a 0x33ac6784679860a) (w 0xc1430181250de2 0x123c48243058cf2 0x4fc4824305860a 0x129c66c413f891e)) (q (w 0x1b9c2d58cd48cf3 0xc1448d867911d2 0x12ec0598a0e860b 0x210c67d832d056e) (w 0x24044ed8ce711a2 0xc1424d864d0ca6 0x13e44c8813f1246 0xde467a876913ee)))) (q (q (q (w 0x123c48281251212 0x4fe678867911d2 0xc1622280790141 0x189a09bc13f026d) (w 0x33b443246798bfa 0x3741978d130e3e 0xb5445b88e911a2 0x4fc48f82df05b6)) (q (w 0x210c33f8137103e 0x4041bb471f89d6 0x115c2064991820e 0x15402f837693b7) (w 0x219407d890494d7 0x23a4091819d090e 0xb5446880dd05b6 0x4dc40f813f123e))) (q (q (w 0x276c5354a6d81ce 0x22dc00180e714da 0xb5446880dd05be 0x4dc40f813f123e) (w 0x29b627d851493b7 0x264c432877902fa 0x1b3c15180ff1086 0x115c14f8905081a)) (q (w 0x49448480030276 0x1a1c09b881f01ba 0xa8c2b98766881b 0x9dc0f989050426) (w 0x1e0c4c88377121a 0xadc0e281d503ae 0xde448a888b0572 0x4dc40f8a6b06fe)))))) (q (q (q (q (q (w 0xdf406d82a288af 0x4fc48f866306fe 0x121c48240db852a 0x248c331845701b6) (w 0x103434380dd0e3e 0x23a416a88d113b6 0xb7c45b84bb05b6 0x4dc40f813f123e)) (q (w 0x241427d89fe81b7 0x5dc0ce848710ca 0x103453580db0246 0x23a446880dd13b6) (w 0xb7c16d82d5116e 0x494484837d06f6 0x4dc40f813f123e 0x2a5c68340db8976))) (q (q (w 0x118c3ad899306f6 0x199c1bc837d0976 0x49448480db1202 0x4dc40f813f123e) (w 0x23e047870281b7 0xa8e0d280d502ad 0x94648082511209 0x26f424e849110ca)) (q (w 0x160448d828d06d6 0xacc25a81d1121a 0x4fc48f89151116 0x842206c137103e) (w 0x75c488845783ee 0x1c2c48d8bfb0af6 0xddc23189f70f82 0x33406c890114d6)))) (q (q (q (w 0x198c1bc837d01ba 0x15cc09f891f1246 0x942381c137103e 0xddc689813b0d0e) (w 0x246c488828d14ee 0x6742c0857710ca 0x12d420681d5121a 0x210c26987030566)) (q (w 0x49448480030546 0x248c06d813f123e 0x29aa001c137103e 0x75c34282151112) (w 0x1ac0fa8a8681b7 0x16042bb891b1222 0x134c38180db121a 0x1e0c19682771086))) (q (q (w 0x242448a888b0006 0x248c09f891f024a 0x12c409b881f0ae6 0x247c672813f123e) (w 0x33f440f4003827e 0x247c3318693026e 0x34144918003027e 0x58a001c13f123e)) (q (w 0x4dc40f837906f6 0x247c16a88d109f2 0x36e0928909027e 0x2434349870b1991) (w 0x36c25a846b1a26 0x1a0454b89930f7e 0x22dc47488d1065e 0xdec16f82db05aa))))) (q (q (q (q (w 0xc09b881f06fa 0x4fc48f81251212 0x4dc248881e8007 0x2222001c003120a) (w 0x2c5a06dc685019a 0x1a1c15c41258cea 0x164c092413781ba 0x4fe25d86cc8277)) (q (w 0xc1a0b1c6850571 0x5c3c34251826a 0xdde4988013001a 0x103606680d90f0d) (w 0xad2235c25f0bfd 0x2872258c1d7053a 0x9ec109470384ee 0x11b41cd470b83ea))) (q (q (w 0x5f455c446d8056 0x28f238fc4cd1576 0x266a3b3c3470696 0x207e33684cb0d3a) (w 0x2102016c02d03c1 0x2f450d81e18676 0x2c8a421c6750166 0xcec47988410ce2)) (q (w 0x19d415c8a1b03ae 0x23bc22684a111e2 0x842432c653091e 0x2a94158821504b6) (w 0x119c33888f29117 0x1b2415a84bb03ae 0x2c7c025811c916f 0x219445b833b1116)))) (q (q (q (w 0x1dc43b4871313ee 0x2edc42184f91312 0x194c34b86951626 0x19d447c88870c9a) (w 0x113425088f1022a 0x23ba34ac48f11de 0x23f424789c5089a 0x132c34e89e48d2f)) (q (w 0x8b41948c309087 0x2e4063833c8653 0x22de2658b0290cb 0x3400980170f75) (w 0x8410548d1905e 0xc6454640218052 0x19c09140298d3a 0x190455f898891d3))) (q (q (w 0x6ec0dc844d09f2 0x17c444873a8c83 0x127c446488980aa 0x243661585569203) (w 0x1cea324c6490161 0x1a4a39dc0cd01b2 0x11e2486c5eb121a 0x17544574911940a)) (q (w 0x1714318869d036a 0x248e16f887c9237 0x1b1a4c8c2db1109 0x308a4edc4e50bc6) (w 0x222a502caa50e76 0x150459e8b8b00d6 0x1a0445081b30baa 0x7dc502488b83ae)))))))) (q (q (q (q (q (q (q (w 0x2816108854503ea 0x1b944c84a1b8a56 0xc0c2588b64943b 0xdd4381836f1442) (w 0xb6c442832f035e 0x22840d982df10fa 0x287425288ab0d02 0x22aa181c4a51156)) (q (w 0x7d41064a1d85c2 0x75c258822d0e06 0x161c2bd887d113a 0x6cc2ea85df114e) (w 0x15cc19786811142 0x29e6170881494d7 0x128445543038606 0xb7440a43038606))) (q (q (w 0xcbc52388a6951b 0x155c34a83410bd6 0x1cdc3cd82cd05b2 0x13e423c87710eda) (w 0x223407a889d089a 0x2b3c24d88910d16 0x6e40db85b1091e 0x2a6618188950376)) (q (w 0x1f3c14681d70bc5 0xdb436382b5080e 0x1a541a0832f1496 0x1dc439b82cd05b2) (w 0x3d424d888d1312 0x194c346889109f2 0x2a642b98acf0c9a 0x225434081b9036e)))) (q (q (q (w 0x129c40a46958606 0x2c7234ac6951497 0xb7443e4a9983ba 0x6741b74ab18d2a) (w 0xdbc3e789bc9573 0x22840d9819d06ea 0xd3442d4ad7865e 0x21f416b888515ae)) (q (w 0x2c5e55888150d2a 0x1cd455f89891201 0x3ec27d8b17059a 0xb5c4428ad710b6) (w 0x6e40db8ab1102a 0x1a5443e8303112a 0x21f42498a8c8e6b 0x1a5639a88910d2a))) (q (q (w 0x15cc2bb888b1131 0x8b414e82b68e6b 0x29dc3858a7f0e76 0xa3445081b300d6) (w 0x21f4197888b8b2e 0xb8416f8885102a 0x1a54455868105b6 0x1a6c48d86c69203)) (q (w 0x216c27f834d0daa 0x2254340832f15ae 0x269c3e0878d0606 0x1cd444e491b8f7e) (w 0x21f417088151202 0x1cd634a88ab05be 0x223444c80dd0969 0xb8440a86670cca))))) (q (q (q (q (w 0x1a4c480c2df10fa 0xb8440a87351236 0x264419786951156 0x286a39ac6951156) (w 0x227444c806b03ae 0x161c2bd858110fa 0x1a0445081b30ae6 0x1cd445386951156)) (q (w 0x1ac0eb8a049237 0x163c34088a10366 0x181c44e81b50a56 0x13fc5fa8bd90bd6) (w 0xb7c43e8681069a 0x1f043c68ad710b6 0x1f243c087bf134e 0x225439a88a70d26))) (q (q (w 0xb8440a891b0606 0xb6c442832f1202 0x2e3234ac6951156 0x2aca39ac1d70b52) (w 0x6cc15982b703a2 0x2434455491b9142 0x6dc37186df114e 0x124c448490d8376)) (q (w 0x1e6c3f286d709f2 0x1b6c45385eb0aae 0xb6c16c88ab102a 0x6dc4868885068a) (w 0xb64525490d8376 0x281634a86df110a 0x7d40fb873b1235 0xed459388909237)))) (q (q (q (w 0xe7406e873b111a 0x1a042a4856f056e 0x223250dc303112a 0x3742b58891194e) (w 0x286c15b864f0d1e 0x21f448d859d0a92 0x1a0417082df102a 0x2b6250dc303112a)) (q (w 0x17a450d4a8d8312 0x221419787bf1326 0x2814455869305b6 0xc0c44a890d113a) (w 0x10cc3f84a1b8d2a 0x248c136828b0c2a 0x16740e8820c8fe3 0xb7c40a887d1236))) (q (q (w 0x22840d989bd05c2 0x269c5fa885b065e 0x229c50d87f10f7e 0x1ebc16d88850dc6) (w 0x281445586930f8e 0x1a54340890d113a 0x29e2486c303112a 0x1fc4486836b033a)) (q (w 0x229c50d8bf510b6 0xb6c442832f0dc6 0x1efc3e389a70f5e 0x225450288ab0d26) (w 0x22aa3f8c6950606 0x1a5419786df1202 0x17ac65e49018fe2 0x24360dd81b7133e)))))) (q (q (q (q (q (w 0x331c59b825f0845 0x127c44686711132 0xb5c40a887d1236 0xc0c44a868105b2) (w 0x1bcc1a2890d113a 0x1fc431886950606 0x281648088850c06 0x22340eb86711131)) (q (w 0x166c48d849f041a 0xb6416b881510fa 0x1bcc1a2890d113a 0x18c434a83030d02) (w 0x1fc450288850c06 0x32743bc490d9202 0x223444884f919ee 0xb6440a849f0926))) (q (q (w 0x243419d88390de6 0xc0c44a8901110a 0x1fc431a86310d2a 0x264445543038c06) (w 0xc0c45386db0dc6 0x36415943038d2a 0xb6452588aa8de7 0x29ac39a47f185b6)) (q (w 0x161c2c0887d1132 0x1b8c36f88a71156 0x1a5634a8681065e 0xc0c34a87f11109) (w 0x1a565dd85568607 0x1d4a3f8c0b31469 0x6ec0dc866d089a 0x1a7427c8b148373)))) (q (q (q (w 0x6ec0db8b7c9073 0x1a7427c86d0836f 0x1a7407a86408377 0x129c44688150cda) (w 0x224418188af0936 0x19062508895091e 0x225632082db1155 0x6d239dc73b1111)) (q (w 0x124453c41b58e72 0x1e0a39cc6411156 0x6cc035888b0e16 0x165c44a88851142) (w 0x15142018aa29113 0x67425b488b8a82 0x22345c0885b096f 0xa3438586870f06))) (q (q (w 0x22bc45081b31112 0x29fc39c88910606 0x1674170881500d6 0xb7c43e8895110a) (w 0x1a4a42dc6411156 0x22642c085c7036a 0x22bc42d88a70cc6 0x6d632088ab0606)) (q (w 0x1a1429581d71115 0x1674035885b036a 0xb8416f881510fa 0x6d632088ab0606) (w 0x216e342831f0961 0x6de3df8795036d 0x6da43ec6411439 0x227432088ab0af6))))) (q (q (q (q (w 0x22bc3318693036a 0x1904455857b0606 0x1cea0dbc1b5113a 0x85453c868500aa) (w 0x1c0c0db88a70b46 0x22840d981d710b6 0x225444286411156 0x6ce32088ab1246)) (q (w 0xc0c45786630d25 0x22740d988990aee 0x6ce32088ab036a 0x6d6181869d115d) (w 0x6d40dc849d1119 0x6cc3e087391122 0xc0c457887d102a 0x6cc16a88808367))) (q (q (w 0x6de0bf8a6c836b 0x6ce0d982d31101 0x6e6205824b0bc5 0x14420dac1b51155) (w 0x129c0da430389f2 0x1b220d9c1b3102a 0x9e458641b589ce 0x18bc20f860084f3)) (q (w 0x110c317441f8c4e 0xcd43fa44438bb6 0x1ce619a8a528c83 0x14a239dcb351629) (w 0xdfc3a8452986fe 0x1006200846c86ff 0x1ce2206c0dd0819 0x15dc5d3446d8dc6)))) (q (q (q (w 0x1d462bb8b9e8e73 0x116a097c68b025d 0x1b6c4dd445b8cfa 0x21f633d8cfa902b) (w 0x1c2a3c8c6810f21 0xcb4151470b8b2e 0x12c634284b08547 0x1e4a440c57d17a1)) (q (w 0x1a1439a479389aa 0xa633780288e6b 0x2d6a422c0071089 0x19b458148858c86) (w 0x222e44d8c609113 0x202a446c6431849 0x1a045e6480b9152 0x225627c8c9e9123))) (q (q (w 0xf5244cc68719c5 0x61c57c43d584ee 0xfb626a83ec913b 0x31d2450c1871889) (w 0x193c2b748a78cc6 0x164422456b8ad6 0x21163338a688adf 0x22ae2bf858512ad)) (q (w 0x22be46580691019 0x240646580591241 0x2436003800f18a1 0x246e25e84c907ad) (w 0xe42491c0171881 0x75c5db43918366 0xe2447985d50a86 0x27dc59d84650ce2))))))) (q (q (q (q (q (q (w 0x207407a89890ed2 0x26ee32686989323 0x12ec2668841149e 0x23c427c86751322) (w 0x23bc2d584a70942 0x281634889c5091e 0x286e35384e1149d 0x224450ec5ad0249)) (q (w 0x1b6c5278a2f0c9a 0x13e44c84a4b8676 0x26c447780b301aa 0x19d42d586990d1a) (w 0x23c4476833b0db6 0x292c25d84e709d6 0x2f436d8a049323 0x2644420849b11da))) (q (q (w 0x11e24c8c4a7103a 0x256c6134a0589f2 0x114c07584789497 0x1d0437e86f509e6) (w 0x146a3a0c1b3071e 0x502529c69318ee 0x5060b98175032a 0xe441eb84c308c5)) (q (w 0x118a534c1b3067a 0x265c4fb84d515d2 0x1adc00e831294d7 0x265c4fb846708c6) (w 0x1c3406443138366 0x30fa064c1b30dea 0x329443746f589a6 0x1a4c31a86651276)))) (q (q (q (w 0x1c3628a877d14ce 0x3ec282834d1505 0x264c53cc9a714db 0x2ac607f87bc9547) (w 0x62441b4ab38206 0x6043f64ad78fde 0x1f3256bcad702fa 0x2024009800d002e)) (q (w 0x278e4f189889013 0x322574c4cb0a22 0x2be607a80f701fa 0x2c52581c63919a1) (w 0x172c51e49e793ce 0x6cc29b853507ea 0x1a8c28086d087eb 0x3bc2828910961b))) (q (q (w 0x1d263a483a481df 0x6cc28085031479 0x14641f78514962f 0x2d1e0d98b4696b3) (w 0xcf24d0c1b31341 0x6cc37c433d8366 0x160d980048df3 0x1ca2393c1b30e4d)) (q (w 0x6cc39247298366 0x8660d982188e4b 0x28f25adc1b3181d 0x6cc0744a3d8366) (w 0x14ee0d9853a81d3 0x21923b3c1b30ecd 0x32c49041b38366 0x2d96002872690cb))))) (q (q (q (q (w 0x2d643ab826f1479 0x6cc1eb426f8a32 0x2dde30086288367 0x82c4bc81e717e5) (w 0x167403585af12d2 0x15d434a4b7d8ae6 0x319a5c6c5270bd6 0x1ef25d3c4f3097a)) (q (w 0x253c00b800d0026 0x176c21f8624976f 0x1d4c15380c89777 0x52429780a50066) (w 0x1acc23b8989003a 0x277c23384630d6e 0x1f843f189f7132e 0xc34e88430376))) (q (q (w 0x14be27c8671089a 0x103c5e6c33d07ad 0x741c580a50066 0x118c23b89890a22) (w 0x27dc4ef878108ce 0x11343f087e30fce 0x23425e8c4f90ce2 0x31325ecc4ed09c2)) (q (w 0xa7c3dd4bf38316 0x2d125fdc2b516de 0x291c40c4b459682 0x304e0be8812981f) (w 0x1b1c36586a709dd 0x309603187ba9847 0x309e2ce8a770426 0x8e10980230419)))) (q (q (q (w 0x211a5e1cbc30abd 0x15a205dc0c10176 0x30632d86530b3a 0x15ac578c1bf15e1) (w 0x1b44208860e9857 0x1ebc3df89a70bde 0x16645674c318f8e 0x234261ac68b06c6)) (q (w 0xf7c2528c3f85a6 0x4ba620c3e907ca 0x31162e085bf0b32 0x23846228c41129d) (w 0xb544b94c35986a 0x231a622cc351883 0x1614626c96f051a 0x19f43634c518b02))) (q (q (w 0x25da630c5bd0b86 0x16f425d84cb0d96 0x269c27c898498df 0x19a41a086930f7e) (w 0x170c33f86c698eb 0xeec2a14c778b7a 0x16fc2b485670406 0x15aa643c5c10b7a)) (q (w 0x150429f82030776 0x16f42df8c870c86 0x190c2b34c878b82 0x18941e283bd0a7e) (w 0x321c463858712de 0x16fc2b98c5112b6 0x2eda1dec5c10b7a 0x231a643c94118ea)))))) (q (q (q (q (w 0xb844684c9f96e6 0xb8424e882e994f 0x2e7265ecc3512e6 0x2e762e085bf0412) (w 0x16fc2b480470acd 0x81464f40478b82 0x33361e085709993 0x17042df80471992)) (q (w 0x197c05583ea9993 0x17042e18913056e 0x197e66685688157 0x20ba666c5c10b7e) (w 0x264c4298cc501aa 0x25043df844d08ba 0x2cc1ce89af0d26 0x80c10282b30ace))) (q (q (w 0x89c2df8ccd0e02 0x25dc49886670b82 0x1a145258c510d02 0xd7c65e8cc90156) (w 0xf7c1f48c4511c2 0x2ae61a897307ca 0xe963a787430749 0x35442983bd08b9)) (q (w 0x25dc05982e1105e 0x1a3c36382b71282 0x16f42e180ab0c86 0x30d44b9835f06c6) (w 0x32f44988c4511c2 0x35422e88528157 0x2e740f143bd8166 0xef46534cc58442)))) (q (q (q (w 0xdfc2968cc50566 0x14043a98a6b0e9e 0xfa41f283df089a 0x1c2a589150b66) (w 0x269c369841b0f82 0x1a7433386930f7e 0xdfe023857316da 0xdfc60a83b508fd)) (q (w 0x89c5b6835509e2 0xfa41f283df0456 0x25cc02385730682 0xa5465e8931186a) (w 0x25dc62288e10cba 0x170c1af864b0d8e 0x2ac32985bd06c6 0x2e74380865e86ff))) (q (q (w 0xb8441780d90566 0x194c14f837f07d6 0x25cc62288e10156 0x170411385bf186a) (w 0x13e45c340ab86be 0xf941ef84a3176e 0xdfe253897307d2 0xacc25381d5193d)) (w 0x3b581b2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,1823994134176776196),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(16,792726454291046533),(17,1044931881915957381),(20,1711436584387518493),(22,887308094182588581),(26,1468220762757849127),(35,1108014716520554631),(45,8560081976655388745861),(46,7674638256169058181253),(65,12987016787982039588881),(70,113260906021007),(71,40047212624302040913125438072646934662),(85,1058472918978650289),(87,68010194790009567702106260),(93,954848886466486293),(96,1071983716921057446),(100,163423802254450952530827460612),(107,689132662241525788),(109,1031423831812808851),(116,1787965337627713540),(119,14094852763865636397081),(130,689133764974657566),(134,117658348617879),(136,633896030576466281221019943071),(144,77380144848956864553558185),(146,1139547611433148648),(151,9187550532977523703905),(152,6235715653377287422097),(153,1121499673456427156),(155,959366238378950809),(157,1139547611433148647),(158,15385134060406556999733),(159,9335178535360133562461),(160,4503234731298638596562915014361230),(161,210015110283329),(168,8560081976655523029127),(177,1031423832416878740),(182,1098981675319402643),(205,1121499673456427141),(217,2150158272886700134584118252052486),(218,77380587633871626576560285),(219,12986944727638752878617),(220,131957302001805),(221,1720443784515035223),(227,4501442454832206561312),(231,10773132750418941878276),(240,9334917296341484306460),(241,1026915284316102788),(242,1026919682631049348),(248,10847144907794660253702),(253,8191210140627843006487),(254,126455515504774),(268,1751958533056086060),(285,129359047465727611898200076),(295,210014908588079),(296,75564874335441879278280851),(309,77379886400857008009109649),(311,32154285007306824286073148460228420721737407512608),(313,279807093712985204192258031633),(316,62870599741582824055120008),(318,8633945523490613641361),(324,8892384591956164354210),(337,8117436686676624883865),(345,103366241058964),(350,77380587377131808972079252),(351,1044928033423687717),(380,1270082716897075218),(382,77380144857964063808102545),(383,9261364528668149719208),(384,1693419988130259045),(385,1585320401323090000),(386,72845344589573134576918664),(389,14020088509750529499195),(393,312047864918742110069964456201002068973286597073190918),(398,117268165960611931365933084),(400,77379886400846562447302801),(404,5132053815798301307210009802981533),(411,8633927506343123763357),(414,1842008532686258180),(428,4612122915425703477313),(443,981901280825409620),(447,8670658822566920757270),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,1459212463857246212),(456,30225949706249592599789572),(460,1031423831812767891),(461,1026937276964839556),(465,1468220762757849094),(466,262474119257666047147430658054),(468,9076870068535266394319),(474,1058449278673035397),(475,1035945575865442438),(478,4766814437399274150297129768902741),(490,77379812613877415105822880),(491,15053020595190753755202),(493,923326993851793540),(496,932334193106534532),(499,986377388634980484),(501,129202415255684),(502,37782769240641937435402317),(506,32519705027659348935003224510071125509804759826468),(511,5192920853161189796119410466226348),(512,125359158239381),(514,887303695062114436),(518,815235655193903188),(527,77380144848956866029813934),(528,1044961022799683748),(529,131957435981998),(545,77380587593332632860598448),(555,8560329674634894049415),(556,1139531116677685405),(557,9445872508951535780027),(558,37783396443445195127889940),(562,1531274456545656852),(565,131957436039345),(566,1139543210634780829),(575,74357129229057803179778183),(598,210015110414430),(599,126941712488478997090025498),(600,1031427681311695017),(601,74357940935341591244529842),(602,1031427680908943508),(603,579414275993122874328551252121),(604,7932901679850289528979),(625,9003056070092773687460),(643,9150589481488032718968),(644,1612350795918647366),(651,106389051217826614903808017),(660,222108194734179),(663,309518259008063673663643885592),(669,562165247648998981496703378317034425663532),(673,1062977070777794724),(676,1071984270166614182),(686,77380144848956314797605031),(687,1376296),(688,1711436585126035516),(689,136901278507060),(693,1071984270166769830),(695,1040456870329131143),(748,73753367372096930460377261),(752,5213203265182545509298726564601992),(753,1080994217999302828),(754,1135039063399170220),(755,1135037413527748780),(763,13503521126143398363182),(767,131957436039342),(768,131407076245678),(789,126035128867289459990429732),(800,77380587633869977577595037),(804,9039706321523815121043),(828,77380144848956864486310063),(842,33249297426094277888819238),(843,105561170010176),(860,3579060210201176481821),(869,1153060608667254972),(871,9002880402216092672153),(878,76473561187228334476247204),(889,846776246755074181),(890,37783211944464413677051933),(891,720660062952030231),(892,1787965337157812228),(893,9187541525778134745284),(894,14352044320389790793794),(895,105563317248024),(896,95668787273862),(897,8633945523490613698722),(898,810733700538114069),(899,3547445),(900,3579082729299630407712),(901,1085494515534733448),(902,4624919275726429454689014100230176),(905,3547417),(907,3350811),(908,3547421),(909,3547423),(910,3252517),(911,29319919496391666742583325),(912,3350823),(913,14499618272979467206722),(914,1783483730447679532),(915,1819512527466643500),(916,1842030525603495980),(917,14794766178158820032578),(919,3350833),(920,5132046387553528776555256953954449),(922,1062975418758766761),(923,3547447),(924,13208413748962578186278),(925,1616859344019447902),(926,3547457),(927,3252549),(928,3813571724790965261636242407384220219666907140),(929,3252551),(931,3252585),(932,1837524728295251974),(933,14942340130748496445506),(934,126035018123768025208995866),(935,14610298737421724516418),(936,13208413752811003355174),(937,15385134060406556999730),(938,15532708012996233412658),(939,277330608654923736974124138512),(942,309520071880230184809012576276),(943,12581242475301330321500),(944,2353039321721917269672125079879748),(945,3514709),(947,32039854985043497655459884),(949,140754200461543),(951,9445872513900143747292),(953,80273342496875),(954,756685010740740136),(955,1026900988382969956),(960,3514721),(961,8633945525140149616802),(963,954843394345042004),(964,864771401797632064),(966,3416421),(967,3449189),(968,9335178524913699397813),(969,1878069770868924493),(970,3383655),(972,3449191),(973,3481959),(975,1134987379439861884),(976,2271904730338006202848682145497134),(977,1080944183911415920),(979,15053047628335000698926),(981,2535603292889062664220725840937040),(983,3481969),(984,846776246755106969),(986,15237560107816880586802),(987,963850593599782998),(988,1035908187637710950),(989,684627416702812184),(990,1008886589873487968),(993,563016480854868028),(994,810728206269186100),(998,657604719426961424),(999,1153060604975915181),(1001,116561118134297),(1002,38884340957047103400135936313234882695),(1006,3137877),(1007,103366241058837),(1016,40546159957512829663820024801894563925),(1017,1117012568181407864),(1018,9445872513900143747260),(1021,1071984270166909094),(1022,14020088513050473963580),(1028,981897982155816976),(1029,77380107761785892322017296),(1034,1139547611097506012),(1039,4612172460519766794272),(1040,623994626029937016361509421204),(1052,14093875484396838723671),(1057,4612181467719021535264),(1058,4464580490782332067860),(1069,1031430430090764457),(1070,711649014467035166),(1071,579414276066963901515499298961),(1074,74959193782878819228614776),(1075,703187724824897537175839735820),(1086,9335178538107838931125),(1088,1612350795918647337),(1090,77380587620358628872519861),(1092,15385147558010427047996),(1093,77379665039928123292680208),(1094,77380587620352029118341288),(1096,77380587534779238151790760),(1098,563003285574426677),(1100,66498779337639292866560134),(1102,35062427820024499074736153),(1104,35062427860559644097486873),(1106,125358553636981),(1107,37783396443450693290524704),(1109,1035953266741813289),(1111,1116968032187777040),(1115,126035128903314407644758076),(1116,1080990366486618164),(1128,981897982155882520),(1129,8855464075059792781364),(1140,720660063086346385),(1141,9298240002412830990441),(1152,9150242661430939549736),(1153,8855464092651978825812),(1155,1080990362527146085),(1157,6493974569610130817105),(1158,8154415732221512163463),(1159,7047444454062500708488),(1160,14094852763866106617878),(1161,1098981675319574661),(1163,9003038032051945513128),(1164,5192923326925279062997258722361504),(1165,123314344747336099095494722),(1166,1747442840008957956),(1168,1116972980930379896),(1169,8634058124478226407589),(1170,564567155771003225575670390932),(1215,12618036870511105556559),(1216,99517413433477),(1217,846776247090651269),(1218,210015110283326),(1219,210015110225951),(1220,1540282755446382614),(1221,13208337187768711651407),(1222,210013029818430),(1223,8523332619641111781512),(1224,9335174030108285902912),(1225,3383639),(1226,210015110307871),(1227,3416445),(1228,13023964333070359429180),(1229,309521886338974382107604516896),(1230,37783433323428041827393568),(1231,1720442135448969278),(1232,262468981064678267941168398340),(1233,1540282755446104086),(1234,102763306898245296610058260),(1235,3383679),(1236,3137917),(1237,4612208486567536721951),(1238,7822108621017824526366),(1239,1071984270166999255),(1240,135802303979668),(1241,194071185047614),(1242,8744567407048492089396),(1243,134702322122872),(1244,1157564209166024768),(1245,1153059510028239080),(1246,8633945526239057166495),(1247,13208364209916567396422),(1248,136901277941812),(1249,98964100251700),(1250,105561170018368),(1251,136349710483540),(1252,10268639316),(1253,136899398893592),(1254,8053751832),(1255,136349710483552),(1256,10268639328),(1257,8053850136),(1258,98966314844212),(1259,210564597842024),(1260,37783101322570959992520752),(1261,42540427933790804778689814218281549996),(1262,9150310206077084893214),(1263,3449175),(1264,869283249036984350),(1265,1589822351347458070),(1266,4501501003276764282912),(1267,36876406926330942429200416),(1268,7121258459103539544200),(1269,1135039063399170237),(1270,37782916774054983438344217),(1271,123155570753620),(1272,111225640025578959729721392),(1273,272378244514564324466885181462),(1274,10441334576763365851202),(1275,3416405),(1276,13023923784178958221332),(1277,1049422284114919448),(1278,105563384610880),(1279,29319919527919614859722784),(1280,15790975944126792171580),(1281,3449173),(1282,1540284404713799702),(1283,29319661241973535297241117),(1284,14094852770463176384594),(1285,105563384709184),(1286,210015110414398),(1287,12544200349122673803284),(1288,6863004042621361627236),(1289,1720443783642538049),(1290,7121168378863580069916),(1291,57429843203460139597349006),(1292,1053947328648847525),(1293,1153060607526084765),(1294,1139547611433148585),(1295,98966315139124),(1296,9445818439364976648352),(1297,76473782561661419192287373),(1298,85772175409180),(1299,36876406948852789460844624),(1300,3023207),(1301,136905640345652),(1302,9150274193224595308596),(1303,9445872508951536042172),(1304,1153060608666992819),(1305,139104663568468),(1306,40546159957512829663711936759556907028),(1307,14095005892301422313534),(1308,9003042535651170205865),(1309,8855126288044705611828),(1310,262470492037476332793191841836),(1311,139104663568436),(1312,1098981675319328915),(1313,1098995419684708499),(1314,76473745654672370307825840),(1315,9445818439365111021737),(1316,846776247359185044),(1317,1026940575633997924),(1318,9445872513898734166197),(1319,9445872513898734067869),(1320,5192923329947815094563755007525026),(1321,36574286156395326885986336),(1322,10268639318),(1323,103065206253218178899132484),(1324,8855464059666629992472),(1325,9297843613625530097688),(1326,6641553030194527731764),(1327,7822144650911939199040),(1328,7895931627206777421888),(1329,8892375584755768656008),(1330,127554691555464),(1331,3449209),(1332,31058303747765227726485680817637741508883378126852),(1333,126035128930346450769559629),(1334,210029672849439),(1335,210013029883966),(1336,210013029646387),(1337,109413085282471),(1338,37783101322570960462135344),(1339,127005405552775),(1340,227072103079967),(1341,131407076188334),(1342,72846562326919316090921136),(1343,8560158544446727987336),(1344,77380587593332631719485609),(1345,14094852755069543628822),(1346,3579060207451860369430),(1347,1085473624411127944),(1348,9445872482559699689625),(1349,886468435123296013548869959702),(1350,12987016787982039621649),(1351,1711436585662906428),(1352,1711436585663037500),(1353,869298093920936096),(1354,1724931989905834064),(1355,1540284404713799750),(1356,9335097462319832539309),(1357,1724930340168548422),(1358,959370086871089300),(1359,37783433354950489835978772),(1360,5111771407403575510474127448834244),(1361,27716673567),(1362,9335106447525834768546),(1363,14020592917858611003452),(1364,19275996696640531701791571590420660244),(1365,4612208487667383910460),(1366,309521886338924839761984585760),(1367,2352987320683521356116354364768264),(1368,67705712652168438530211936),(1369,8264857501485405077600),(1370,563003285909930015),(1371,56497139313180040295859044488357519442),(1372,9445602264933595340953),(1373,12544222866021097578525),(1374,1153058410180968679),(1375,3514711),(1376,954849988260298775),(1377,114852565098911132782731356),(1378,8560320698775009263749),(1379,210023566000190),(1380,210023566794846),(1381,1540282755446382662),(1382,1711436585663037532),(1383,1153058410315186357),(1384,309521886338924840862301519904),(1385,1544788004811014176),(1386,77379886400854259230040221),(1387,711654512695975969),(1388,12987016787982039646225),(1389,37783101313563761341874224),(1390,9003056068993060806820),(1391,940937193163764738970586939412),(1392,116559507521561),(1393,35062427851553545898213396),(1394,1153027620096827559),(1395,37783211890433315192709149),(1396,37782510954693660796125206),(1397,14020376745076497219676),(1398,117658348167263),(1399,309521886338870791067555569684),(1400,8634116660276118233255),(1401,124825649627337670324174870),(1402,15200680126069894455316),(1403,633896029395861152452834492561),(1404,26296571781038489540403204),(1405,99515734925349),(1406,1032498818955718821412696924228),(1407,4612068869479717904409),(1408,14020088509750529646652),(1409,1720437186371412047),(1410,279807093712985204193264795680),(1411,53199193144132843315724369),(1412,4612068869479717904404),(1413,12886278169),(1414,210014103625815),(1415,131954281152537),(1416,105565196386329),(1417,12886376473),(1418,1720442135448969310),(1419,262472003526792244406432153644),(1420,1139547611433074881),(1421,1878051627853185044),(1422,9335097462319832473764),(1423,864776896871931929),(1424,12544673243026936209490),(1425,102762974748764479068282900),(1426,56497240725228058554211164224613949522),(1427,1540284404713824326),(1428,12986944728738130296861),(1429,12986944728738600034329),(1430,12544348966810663755796),(1431,117659019165721),(1432,633898146528692006745246269599),(1433,7121298999746992791697),(1434,3137895),(1435,1121523316177813670),(1436,1032496701269499159556171407428),(1437,35062317171089103640510484),(1438,124806717800596),(1439,869298644079460476),(1440,8633945525139679756445),(1441,1080994217999442085),(1442,633896030576466281221154160797),(1443,33551491928950896100589612),(1444,14020088509750059696157),(1445,4464580488033418338326),(1446,1121520015158804504),(1447,13171484235866900856880),(1448,1843241),(1449,981897982156210240),(1450,13577312604388730921008),(1451,13208422760010325221446),(1452,1585320401457225760),(1453,56494542842846765292210624021519187972),(1454,9445602264932722991264),(1455,1130537659506532500),(1456,136900472733736),(1457,6896653167013176940455133813817412),(1458,262463237744553761983627837444),(1459,4612231011162609123357),(1460,75564874335441879278280861),(1461,1724930340168572950),(1462,563016480854884414),(1463,103366240837765),(1464,136349642727448),(1465,16644923433),(1466,138552693170293),(1467,596758434119235748101247860910),(1468,1080990368634101844),(1469,1035945576267300947),(1470,7261716726793206568054068362543205),(1471,136353669611561),(1472,68725315903519),(1473,6896633338210592205112012689809490),(1474,9076843046387410083975),(1475,4464580491881843695638),(1476,5213094309532466471032427897823368),(1477,124807187701924),(1478,4169428086951623770150),(1479,9445818464106740195504),(1480,1067447680156934276),(1481,37783211899442163177742365),(1482,1080989263015518249),(1483,1080950779504418839),(1484,9150296698028592652373),(1485,62870636594538024132477063),(1487,13208364209916567396390),(1488,117658348609669),(1489,136352327270441),(1490,16644571177),(1491,287231408923033159851550441492),(1492,520012606275053889263090421656877483671632),(1493,1724930340168548374),(1494,9445872497403912102053),(1495,3914973049549123976342590081114136),(1496,8855121781692070961176),(1497,4612077878328240087060),(1498,4612077878328240087065),(1499,1008926177124515936),(1500,136349643374633),(1501,9445872508952140120269),(1502,9335106449725394895010),(1503,9076870068535266418886),(1504,16644472873),(1505,136351522816152),(1506,1134993975838171159),(1507,9445818439364506919072),(1508,7896021713497137275014),(1509,125355601207437),(1510,262470492037476332790507159556),(1511,869298093987987519),(1512,7768425352015874300990411751727170),(1513,210013231210558),(1514,123314603042287727034376258),(1515,7822306782151550607506),(1516,9335047910074916995096),(1517,1657386792460812336),(1518,968373436358566035),(1519,9150454357554480742416),(1520,4612122919274463871008),(1521,436899197338763296),(1522,1117018059497611305),(1523,1585320401255530525),(1524,1585320401255964704),(1525,287231409033736142290602426388),(1526,9445872510600199241915),(1527,1026918033095172228),(1528,9445818463007429894320),(1529,12987070831177568362525),(1530,210014103674911),(1531,7674638256169192398983),(1532,1720442134173540383),(1533,604171565363247490315808981016),(1534,12987070831176964505632),(1535,1711506404651393084),(1536,1711436585461653564),(1537,14020088509750529450013),(1538,614081130122138649675026276472),(1539,1711436585461653596),(1540,9150553421901131186296),(1541,13134604256868827963428),(1542,1139542110049312935),(1543,633898145016045481901508853784),(1544,869298644079050780),(1545,5829855727764107403288),(1546,981902380337037398),(1547,25636462686),(1548,210013029646395),(1549,881448370657337264750505599044),(1550,8043649714781443809426),(1551,8892375587506359509128),(1552,14094897806459651350560),(1553,5192923329947888899567644306800796),(1554,6235684124330732601368),(1555,69821960097858387293913112),(1556,210014103388219),(1557,589330189420618157237992784041),(1558,70730204196258027511496836),(1559,12064648055249806393410),(1560,13909394532861196697679),(1561,1153027620096835647),(1563,940872213290279995358088757317),(1564,63145226128570631869835850936364998738),(1565,1860038328989687830),(1566,37783211944483109401493536),(1567,981897982155882549),(1568,16644923445),(1569,14610298741271156064322),(1571,9335174030109158318237),(1572,12987070831177568526368),(1573,12986944723789791100945),(1574,1058452027183333416),(1575,134153036538019),(1576,8670839006686471856229),(1577,869298644079370268),(1578,9445602263833278390417),(1579,1860038328989687839),(1580,959366236432547868),(1581,869294244891959444),(1582,77379074744117759553290256),(1583,1098984424098521116),(1584,1153060608600219836),(1585,14020088509751603462235),(1586,74357498236005667501834374),(1587,287231409033736142291944603668),(1588,13208945174268498190374),(1589,131957436063918),(1590,12544348966810663755801),(1591,9445791415012325826645),(1592,12544240884268098854917),(1593,1589839396059619429),(1594,57730820117609706506870837),(1595,1153060608600088764),(1596,1855536379099578448),(1597,12986944728738130567197),(1598,9002857884217955819673),(1599,14130755463394307489842),(1600,14130768977492731273276),(1601,35062243361593707529945108),(1602,76472859994752709356159124),(1603,319902647711659327500098574753439993888821),(1604,15680241429891399876688),(1605,633896029395852145253445492884),(1606,1153058410181042407),(1607,1589834996200955986),(1608,1044943974328574021),(1609,29319919527919614859411478),(1610,107603142224867673034735684),(1611,36574286156395327020204064),(1612,8855464068462723014696),(1613,12986944724889504325663),(1614,1860053722622255186),(1615,16644923560),(1616,111225344855152483302244369),(1617,279807093712985204191117180945),(1618,29319919527919614859411487),(1619,981897982155882617),(1620,1720437186975481918),(1621,299616552193190518949847236637),(1622,12618009843415648559126),(1623,9003074085041173471396),(1624,197370525368382),(1625,1540282755446382623),(1626,37178048044889095121666070),(1627,2535588431865492539136796390588438),(1628,1121526065091354820),(1629,73753035317174659844440212),(1631,2353026940507877405000005461770260),(1632,107598678099293235598630948),(1633,29319919527921814218211350),(1635,1121527164602982497),(1637,1153058410180960485),(1641,98967321116697),(1643,12986944727638283100185),(1651,12544222866020157857817),(1655,1121523316177100897),(1659,12986944724889839869981),(1663,12987016787982039638033),(1664,9445872506202152771741),(1668,761196308224721044),(1669,29319845718422569682706454),(1670,3579082729299630088221),(1671,7121204408210355830932),(1674,62871263855893024783581320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f42e186810d8d 0x129c42289728837 0x231a32fc9311282 0x89c2bf85771422) (w 0x129c4b94b9d8456 0x24c426c865f173a 0xad442980b301ba 0x197e32986cf056e)) (q (w 0x15dc5ce854112b5 0x16f42b9869912e6 0xef44984b9d8b82 0xb7c46343bd81ba) (w 0x1a743da85271422 0x1efc331822b044e 0xacc22686630d26 0x2e741de82b7052a))) (q (q (w 0x250405589650cbe 0xd8c20d89770922 0x1274498465f86be 0x129c4b9865f173b) (w 0xdfc10386f68cbf 0x15dc1de82b303c6 0x19ec4988a4b12e6 0x250432f86870d0a)) (q (w 0xf941ef82210922 0x2ac4b283b507d2 0xd7c20d897706c2 0xb54470422186c6) (w 0xdfe174897286c3 0x25da1dac6750d8d 0x31dc2438499190e 0xef61f483e507be)))) (q (q (q (w 0x2c9c5e983a10365 0x118c4bf8a4b0716 0x27dc4c989a718c2 0x21143e087bf12ee) (w 0x24542d9869318ea 0x31bc22686690682 0xfa41ef83e5176e 0x6ce1de89310946)) (q (w 0x30521decb470da5 0xf941ef81b30922 0x25941af836307d2 0x6ce11088e10156) (w 0x8862bd857f1899 0x259425389730366 0x10cc52941b38156 0x19a634e899e8cbf))) (q (q (w 0xf941f481b3194d 0xbac47046f787be 0xe54341853e933f 0x29d261ac5c10b7a) (w 0x25941a0826d0bd6 0x170c1da4a758156 0xb7446343b58b7a 0x29d44b7828d188b)) (q (w 0xf941f481b311a2 0x25cc1da897707be 0xd7e1b1835f0dee 0xd7c2ba85791899) (w 0x2382055c0ab12ca 0x1504508835f85a6 0x16f411582270b4e 0xfa40d988d10b82))))) (q (q (q (q (w 0x256c33b83df07ca 0x311437b89730156 0xf941ef81b311a2 0x12ec54740ab87d2) (w 0xdbc18489310cce 0x2bac1b741b392ee 0x210c3f08177132e 0x132c34e84f90376)) (q (w 0x28f237bc66d1282 0x1b7c1da4a758b9e 0xb74253882e95d7 0xed2626c8c7188b) (w 0xed61138977167e 0x267a626cc4d193d 0x89c2e186c7167e 0x267a630c9770b7a))) (q (q (w 0x198409f4c6f8d02 0x299c3c086930a36 0x63c4f887ad0f66 0xd9c3728bb70866) (w 0x20242de85c304da 0xf7c1f483e50516 0xa344b782210bd6 0x31bc630413f989a)) (q (w 0xd8209fc977027e 0x2cfc1b04c618d02 0x89c2e18c610d8e 0x24c2630c9770b7a) (w 0x31be24e86930cce 0x10cc4f887ad14ce 0x20bc63086e5176e 0x20241368221027e)))) (q (q (q (w 0xf7c1f483e50516 0x3134146896f0bd6 0x1294277413f92ee 0x16f436283e907be) (w 0x1b7c57583350b86 0x25dc09f89730cea 0x30fc09f8973093e 0x25cc36f83b511c2)) (q (w 0xfa41f28977027e 0x1bdc498413f87be 0x128424d848f176e 0x17ac1f483e507be) (w 0x6840d985228d8b 0x23444a080ef10ea 0x16a461a84a30912 0x10a4219895b129e))) (q (q (w 0x2d544f884f10b8e 0x264c4d387af162a 0x1f043df87c7132e 0xfa41f283df0d26) (w 0x198c34e86ad0bd6 0x25cc11086c512e6 0x2024146896f0d8a 0xf7c1f483e50516)) (q (w 0x4fc13680ab189a 0x129c25186ec81df 0x4fc626828d0d5a 0x63c4f241b381de) (w 0x25045db84cb09f2 0x30d424786e91262 0x15d42bd895b12e6 0xfa41f283df0ae6)))))) (q (q (q (q (q (w 0x24c2110c69d0bd6 0x1e04242851b0996 0x185427c87b3182a 0x2edc219818f13b2) (w 0xfa41f283df0dd2 0x267a242c2210bd6 0x2d542e3895b0e6a 0x198c34987c70f5e)) (q (w 0x16f4110848512e6 0xd9c0d988d112de 0xa34404813f01de 0xf7c1368c4d0516) (w 0x253a077c3e907ca 0x1664097813f8942 0x3bc4b285c10b7e 0x194c32182b88367))) (q (q (w 0x121619e87488443 0x6cc291c2e112e5 0xfa41f283df11a2 0x12940978bb68367) (w 0x199462886928d8b 0x1cd663781b28def 0x8ac1138a1106c1 0x150434283608e93)) (q (w 0x256c2e085bd0e92 0x1bdc39a8573193e 0x127c49846f78d22 0x25cc2cc86c48e6b) (w 0xf941ef85bf0dee 0x3bc4b285c107d2 0x2cfc20d46f78366 0x310220dc977044e)))) (q (q (q (w 0xf941f485c10d8a 0x25940d985bf07be 0x16644b246c581de 0x34c091474981de) (w 0x231c3a4837e8f5b 0x3dc23c437f8d8a 0xdfc2cd8c408f67 0xdfe07789650d8a)) (q (w 0x113427881fb08f5 0x127404689311596 0x11c1ce87010516 0x67411385690ace) (w 0xf942e08a6d10ea 0x1efc4c989a70b7e 0x2ac07789650dee 0x3641f540478366))) (q (q (w 0x1040a041fb819a 0x3072020c00f0086 0x88415a8171019a 0x1c041458203011a) (w 0xf9411582270082 0xdfc47080ab07d2 0x194c32181b3033a 0x2edc5938b9c8083)) (q (w 0x1042b5839d0946 0xf941f48a6d10ea 0x264c4d385bf07be 0x25940d986f70f7e) (w 0x157a020c04701de 0x142c020408d96a2 0x15a434789410946 0x17041f483e50b7e))))) (q (q (q (q (w 0x1060d980ef12ca 0x15941d680471281 0xf0407789650082 0x11e0ce88748083) (w 0x814463874916e5 0x16fc055c5710ace 0x10407789650b82 0x134c24c894e8283)) (q (w 0x214c34e86630d6e 0x1b3c4b98309167e 0x504329868b056e 0x1f0434380dd132e) (w 0x89c1bf86f711c2 0x50607789650366 0x8161848b49167d 0x269425d86cd12ed))) (q (q (w 0x81415b80b308ce 0x25044298667089a 0x1a2c34786cf12e6 0x89c2e186430ca6) (w 0x13bc36642218b7a 0x25dc20d86e50d02 0x16f41f483df0b86 0x265c11080aa87bf)) (q (w 0x1bdc47087c113ee 0x6cc2e085bf06fe 0x24c402080ef12ca 0xb6c47c40418282) (w 0xb6c4b940ab8082 0x256c508854081df 0x17042de822b044e 0x26603e80988283)))) (q (q (q (w 0x5064ad86850281 0x6ce11b82390a69 0x20ba110c2571479 0x8ae47c84a705b2) (w 0x10605589730082 0xad415c80d5067d 0xe8407e8a8a8157 0xdfe16b88c6846f)) (q (w 0xf9632186530569 0x277c4c4849b1261 0x13e407a81bb0fc6 0xfa634689410bd6) (w 0x4fa1afc3b506bd 0x2b3c345896507d2 0x189c4b782d311c2 0xd7c2de85bf0082))) (q (q (w 0x4fe11584a7105e 0x1f844ad89f71649 0x16f422681bb0a5e 0x16fc09789650bd6) (w 0x19b4373896f0b82 0x25dc374894f0996 0x250439a813f0dbe 0x1d021afc82f0926)) (q (w 0xe841cf83ef003e 0x142451385330d66 0x171c2ba85271982 0x24c461a895b0cd6) (w 0x1e3434e89150b66 0x277c3cc87e1132e 0x13e42f581bb0fc6 0x210c08c8988803f))))))) (q (q (q (q (q (q (w 0x6ec3f189df003e 0x250200fc5eb09f2 0x25941af801f091e 0x253c4b78977025e) (w 0x16fc37486e70dbe 0x7e115813f0b82 0x1b4a08cc4bf168d 0x4fe2f5869d1902)) (q (w 0x1b5a00fc5b1003d 0x7c463422b868a 0x172451e401f988a 0x2a6c58a435f8b96) (w 0x20bc00f8522876b 0x13f42f986d087d3 0x7241c685368837 0x103c58184768393))) (q (q (w 0x3ac079833c8a47 0x3ce34e8b1481d7 0x29aa299c4d31655 0x128c1f44565889a) (w 0x7c62045c3929e 0x3422346c8e10b93 0x18dc2ab46c581aa 0x2e7237bc5eb162a)) (q (w 0xfa41608701970e 0x170c27c801f12e6 0x3540738d088e6b 0x2cfc49883df170e) (w 0x231c47c849d033a 0x1cd45b68b7305b6 0xfa411385c911c2 0x170c27c801f12e6)))) (q (q (q (w 0x21d407d870087bf 0x7c4b984f907be 0x1eb21efc5c307d2 0x19c04f45c980be) (w 0x8de0f782368e03 0x94e12982570aad 0xfa41ef84911281 0x1cd624883e887bf)) (q (w 0x3ba3a0c1891651 0x106453440ef803e 0x6ec052801d0066 0x269c2318467152e) (w 0x1de44fb85651326 0x13e42888ae90ef6 0x1b8c4bb869d0996 0x25bc31486270852))) (q (q (w 0x16cc2df85870b0a 0x15cc02089150b7a 0x25cc2e1866707be 0x11a2d9c44d003e) (w 0x7ec4bb8d091702 0x25943138a770dc6 0x5042c0857712de 0x25cc02085bd0b7e)) (q (w 0x231c1ef8573003e 0x23e41f489410b66 0x2592023c68d01de 0x17042df857f135e) (w 0xf7c2b9801f12e6 0x11e39a804683f7 0x231c1bf85b311f1 0x13ec574897686ff))))) (q (q (q (q (w 0x189c43a84290dc6 0xfac4b780ff0c52 0x16fc0a081d50b02 0x25cc07385c30b7a) (w 0x84c0218215003e 0xdfc1f480ef11f2 0x11c1ef85730082 0x1ac00f897306c2)) (q (w 0x7f200fc3e906fe 0x231c1f58023135e 0x25040fd81070202 0x89c2df8047003e) (w 0x15cc1f480410b82 0x12741f4401f87be 0x6d200fc01f1262 0x118a011c6e10676))) (q (q (w 0xeda020c38b1836 0xf4c04f8425010a 0x3be19781e0808f 0x1b34080c69b0da1) (w 0x6640d5886c820f 0x6d620c8ba88283 0x24920f0c201173d 0xdd20fdc0d5065a)) (q (w 0x7ea100c32f0dca 0x2b241b741fb834a 0x103c0da42278d92 0xd860d78200836b) (w 0xf5a1bfc6a517f1 0x1b5c36a84190d46 0xfa61a38c1887bf 0xfae35282f70da9)))) (q (q (q (w 0x109641f864111c5 0x16ce37086e311e1 0x12122dec6550a7d 0x7c11645bf803a) (w 0x170600f87d4845b 0x2b522e1c01f1379 0x7c2f04641803e 0xffe00f83fe8bc3)) (q (w 0x2a8219bc01f066d 0x7c3c1468d803e 0x1d2600f8b408e6b 0x28623c1c01f1661) (w 0x7c08847d5803e 0x202600f8bbc8223 0x2bda417c01f1549 0x7c0064853803e))) (q (q (w 0x21d600f8918801b 0x9f2463c01f14a1 0x7c009427d803e 0x5e00f80168027) (w 0x9aa398c01f0e61 0x7c144426b803e 0x238600f8c2c8513 0x322a42fc01f10bd)) (q (w 0x7c19048f9803e 0x1c0e00f87028643 0x12da194c01f0651 0x7c49144b7803e) (w 0x246600f8b44922b 0x2bc2491c01f1855 0xa643da401f803e 0x24c616287b4924b)))))) (q (q (q (q (q (w 0x24924a0c0ff0f3d 0x68440946a18d42 0xdaa492c9e1104e 0x1a14367494f84da) (w 0x18ac57d86ba92b7 0xc7610c831c8c57 0x1ee24b2cc4f10e9 0x25be00680170026)) (q (w 0x2882315c9970c55 0x1f024b9c32d0356 0x18ae2e386930c56 0x1bac1468bc70221) (w 0x267e3428cba92ef 0x50442581a1106d 0x6f40b1889a8283 0xf5439a41638382))) (q (q (w 0x1c0c1b543d583ae 0x1c0c1b949a58b86 0x27660ce8a14937b 0x27c625b81d30429) (w 0x231c42d86a913b5 0x288413b87cf0e06 0x806340832f0402 0x267e0eb85a9133d)) (q (w 0x138a4edc5a91975 0x17542a14a118b22 0x6f415c4a158b46 0x149c29b4a198382) (w 0x2a2e0f9821094a3 0x206a54dc5df0d8d 0x2a863828811018a 0x1b3403b80790bc5)))) (q (q (q (w 0x16bc5f84aa582b6 0x2b2e25189549593 0x14e256acd09117d 0x75c50845398b8e) (w 0x2b40ab4ae98d0a 0x9ec142822c95d7 0x83e2d7820f15e3 0x2bde4ec819510c5)) (q (w 0xacc32b81d71549 0x2bee340833b056e 0x2a94366840b00f5 0xacc32b81d10046) (w 0x260c63e84b502b6 0x8e340833b01aa 0x3422325c64b16d1 0x2cc3c0851502ee))) (q (q (w 0x199c34988450f92 0x1b12552cb8701ce 0x20ba581c84115ee 0x2eec363862f04be) (w 0x2c9634085db087e 0x1d3a595c1950d89 0x15bc37c88dd12fe 0x2cc6226852d071a)) (q (w 0x7cc024c08b0091 0x2d160738b869683 0x1eea4edc1d713b5 0x2d2640880cf01be) (w 0xf4a34fc69f0e99 0xe3437c474d80b2 0x111c2d7862c96e7 0x2ea62658aa4973b))))) (q (q (q (q (w 0xf5a5ddc2df0abd 0x2fa45ac80eb081e 0x13e408b80bf0a32 0x195c51140eb86f6) (w 0xadc57d81d100f6 0x260c34082b302b6 0x32a416586f69447 0x117c28684a895f7)) (q (w 0x14e25dec69108e2 0x20a40e28ac308c2 0x2cc33384b50566 0x24944bb8831175e) (w 0x1a7441388171026 0x1a4c3e089970f1a 0x2eec17085398cce 0x20725d7c505177a))) (q (q (w 0x2ebe5d78bf185c2 0x5c60b8803f02dd 0x7444d2c12d1349 0x2be19680af0566) (w 0x5c64d285c302e1 0x1d9c3348a771055 0x1eec0b8822f0502 0x20c44c180af019e)) (q (w 0x204c4088977065a 0x5041708827102e 0x14142788bbd1776 0x1a742b285030a02) (w 0xde422e87bf134e 0x2ebc23384bb08d2 0x1a4c3e089f7089a 0x55a057cbf10cce)))) (q (q (q (w 0xb8440d4baf934a 0x2eba057c0af17f3 0x2a9a60cc36b0502 0x1ea553c5410612) (w 0x5541b584090516 0x2ebe4d285c3175e 0x80260dc2e11249 0x205c41a82018dca)) (q (w 0x306c1708c1d904e 0x2eec5de8505015e 0x14e2057cbf917e2 0x1efc4c982e11966) (w 0x2d2a29cc6670d26 0x30744928b4b81f6 0x2ef429c8c1b85c2 0xe9229ccbbb015e))) (q (q (w 0x106416387b50aa6 0x11dc36883790066 0x27dc4c989a708d2 0x1f043df84d50986) (w 0x2db43498845170e 0x154e333844d0d3a 0x1a041978b5f1499 0x12ec2e28aa896bf)) (q (w 0x14e42a98c1a9553 0x2fc40578bbd1776 0x2acc43640af97f2 0x1bac4b9453995aa) (w 0x754251853892e7 0x14e64f082df0566 0x2c5c33485290d41 0x21542e385cf0ece)))))))) (q (q (q (q (q (q (q (w 0x93441b884b12ee 0xcb439a8b670d6a 0x278422685390612 0x1d2c3df89a7132e) (w 0x1a7434987c10aca 0xc28185010cce 0x314a294c4f90a0a 0x6f411182b3040a)) (q (w 0x1a4c3e089970a52 0x141429c45298cce 0xcbc565453989f2 0x14a429cc5390acb) (w 0x28922e7c4f90166 0x13e422e852901aa 0x13e429c445d8b9e 0x7b41fa452988ba))) (q (q (w 0x252417a85270ea2 0x7140e881d7045a 0x1efc3ca87c10f1a 0x14e60f382cc85eb) (w 0x1c0c1b5820b0682 0xbd415a8295053a 0xe741d28b410bd6 0x21b4281850108f6)) (q (w 0x1cdc01784f90a0a 0xbd63df89930f96 0x216c2d487030429 0x16cc3c1483783ae) (w 0x11a407b8b728b67 0x135c4fb874f05ea 0x254434988450f82 0x40c41b89490b66)))) (q (q (q (w 0x1ef4340802f00aa 0x113443689551096 0x140c28080030cce 0x173c27c850513c2) (w 0x36406680d508ba 0x128c4aa832f0a52 0x313a17ac45d09f2 0x88c4588b3f0d02)) (q (w 0x2bc5dd845d05ea 0x117627c8a0a85eb 0x14a602a81030245 0xadc0ea829f0f11) (w 0xbd422e45cf8566 0x128c46c42f5815e 0xbd427c80af08bb 0x282e14085c285eb))) (q (q (w 0x442559cab906ea 0x2acc19983230e06 0x315c4ec4ab98dca 0x2a9434984cd0f7e) (w 0x2d2c4f04acb8cce 0xbd40578bbb1596 0x1be40da874e93c3 0x20dc42681b5871a)) (q (w 0x1b8c02a885501ee 0x1a0411384690032 0x2cc06680d90066 0x342454b88591076) (w 0x264c4d387af0d8a 0x1f1c0738c1113ee 0x12f426687c10f7e 0x1a4c5c384bb0992))))) (q (q (q (q (w 0x199c2268aa51752 0x81c1b542278006 0x2d9c51242078566 0x48c1038309065a) (w 0x2db45c3834101ce 0x2bc17a89e1044e 0x2d1456a46c59776 0x170c103483b85be)) (q (w 0x6f40738bc50246 0x8045c382b303a2 0x159415981bd1076 0xbd44f082270d8a) (w 0x2522103cbbb015e 0x16cc41b8951036a 0x1ebc436846908ee 0x13144fb8993134e))) (q (q (w 0x3ec07b84bb09ae 0x21143e087bf0f8e 0x199c2268693170e 0xbc340884b0006) (w 0x89c44b87bd00aa 0x8020dac22712aa 0x6d2113c681189e 0x15410541b58946)) (q (w 0x22c43cf870303e6 0xcbc18f8b3f0562 0x33406c8553036a 0x278410380b301aa) (w 0x6d617a80af1776 0x133407380fb1605 0x81e4788aa5170e 0x81a262c4cd1549)))) (q (q (q (w 0x2bc17a81b50946 0x131441f41b59776 0x81e4678a5d034a 0xbd41038b451a11) (w 0x135e0da8bbb015e 0x82c10985a303c9 0x185c2e2832883cb 0x27c4214826d0502)) (q (w 0x19f42d488e307a6 0x2acc5a088db0dc6 0x3ec07b88611662 0xbc02a8389073a) (w 0x1ebc3e28469152e 0xcd406589f71326 0x1efc3e380e701a6 0x132425e883f0f82))) (q (q (w 0x13143498b870976 0x199c22688d9154a 0x81c46788830006 0x154c4738bbb015e) (w 0x6d417a84d70166 0x2ae45a58860898b 0x2cc2a988e7098a 0x220c467820709ae)) (q (w 0x2eec05782f5036a 0x6d639081f0815f 0x7c605a80bf0679 0x1a141598b3d154d) (w 0x7dc2c88210840f 0x9bc0d9835c85eb 0x149c36b85f5168e 0x27dc293804084df)))))) (q (q (q (q (q (w 0x75c271435d8f1a 0x2be16d80ae898b 0x184226bc2eb0f75 0x19f42de44e38be2) (w 0x20a43b785a30baa 0xdb22a9c8351062 0xb5405745658dc6 0x16ce1448370815f)) (q (w 0x25b4184894f17b5 0x684100897717fe 0xd041a2894d11ee 0x1b44369887309f2) (w 0x264c4d387af14da 0x1f043df87c7132e 0x16dc2dd88a30d26 0xb7c05788c50cce))) (q (q (w 0x1f022dec0af11be 0x16e422685bb027a 0x2bc33386930b7a 0x16f62118568815f) (w 0x185e42b80bd1065 0x209a362c0ad060d 0x11da390c84b017a 0x2afc3c0898901d6)) (q (w 0x8e418e40eb889a 0xbdc422c2571077 0x261425686b70d66 0x27e24a7c69d0996) (w 0x27862268cf7099a 0x27e634e831515dd 0x1bda512cc5f110d 0x1db455f879b0fce)))) (q (q (q (w 0x2a9e2668b3a954b 0x1a52565c59b1579 0x33bc46e4ad58bd6 0x2c72577cb150da2) (w 0xb644194b0383a6 0x2d1605784a31663 0x24825a5c4a30c2d 0x2a7a5b3c0ff0206)) (q (w 0x215c26c8b739696 0x50c0a4894e970f 0x2afc4cb87e70d6e 0x2cec4c48c930ed2) (w 0x1a7422684f90996 0x260c5248bae929f 0x14741b74a49865a 0x27a428ec5c302e2))) (q (q (w 0x29c08789010086 0xcb42518a491306 0x2bc45681ff08e2 0x25dc4bc85c7170e) (w 0x254c5a288fd13ba 0x22b422680e7129e 0x2bc5c088790d3a 0x2e1e2fd8568821f)) (q (w 0x253c07a8b2b1065 0x2e0443c8b4512a6 0x254a5a2c10f015e 0x1f64251878119ee) (w 0x13644fc86b70c2e 0x11345a28857062a 0x14724fcc69d015e 0x2cd45cf451d8332))))) (q (q (q (q (w 0xd044b485eb0cd2 0x27a41b58a7703ce 0x25e4480851d0502 0x3d44a7895312e6) (w 0x33c06a89211066 0xcb40cc89831492 0x2e0443c88ad03fe 0x147605789f911fa)) (q (w 0x25dc4bc85c716e5 0x215c26c88ad0342 0x8141468bce93d3 0x1f645a08979130a) (w 0x1d8c1ce85c7134e 0x2b8c54f89210eb6 0x2cc06680d91706 0x20cc0ce806b1a12))) (q (q (w 0x254c27c894f01ea 0x147442b84d913d2 0x21e408789f911fa 0x2bc226869d1702) (w 0x81607d8cac821f 0x33c0958649056d 0x7cc109451d853e 0x1cd24f4c27b0c93)) (q (w 0xa2c1b5809f0112 0x22b42148433101a 0x2cd6686887893f3 0x2d9a5a0c4a31065) (w 0x273a5a2c2b303aa 0x273e0578b31015e 0xcec595898316cd 0x2d165a28d0896e7)))) (q (q (q (w 0x11345d4c4f91925 0x2dcc42b818b099a 0x1041ef4baf815e 0x18dc19e89f70f1a) (w 0x1c2436a80c30ef6 0x33dc5f184f917a2 0x1334226834513c2 0x3dc07e8bbd8316)) (q (w 0x2bc5b98857175e 0x13345278856975f 0x2ebc5984bcf8976 0x2bc4be8003139e) (w 0x96413785f6975f 0xd0c3018bf506fe 0x9663a587a50306 0xcec06a81a31445))) (q (q (w 0x25e4219880d1662 0x59464d841504b2 0x1e343bc87e710ae 0x132425e873d0e36) (w 0x264c55f84bb099a 0x262464987710ed2 0xd0c4e784fb0306 0x11345d7887901f6)) (q (w 0x60e057897d0006 0xd342828b6b0da9 0x68e07d87910d36 0x68c12cc4bb1905) (w 0x27740d7861701f6 0x22b44a982010356 0x1f9c56341a391fa 0x26246498abf179e))))))) (q (q (q (q (q (q (w 0x288427c834102ee 0x113414686e306da 0x694511426f865e 0x246a1a1c32f01aa) (w 0x17c416681b5836a 0x1b5c5388ca90bde 0xa2c0c7880c882b 0xd044fc836b0a32)) (q (w 0x24840178901082a 0x7fc0cc8a49019e 0x133442b8983115a 0x59401882cc8bef) (w 0xd340bf8a71082a 0xd0c41985f710f2 0x1cdc38d87790fce 0x26243b88993157e))) (q (q (w 0x12ec266885709f2 0x9bc4bc832f03fe 0x17de04f880c8687 0x10cc3818055007e) (w 0x144414e8bc90852 0x1de415b8b451a12 0x324c4c980b302ee 0x113423889891676)) (q (w 0x25e419784f9115a 0x292443c403f84de 0x2cc30b817702fe 0x22b42268b3b1926) (w 0xfc27c826f9066 0x68c47e89b70686 0xd8c5cd434392fa 0x62421489f9101a)))) (q (q (q (w 0x1543bd85150a22 0x119c490897913ee 0x36437184cd09f2 0x2acc42b80b3019a) (w 0x20cc0ce8b73168a 0xd0c07d80f510f2 0x60c47e832f0346 0xc226810f12fa)) (q (w 0x2482087c0af115a 0x60e294812300be 0x151c3bd83891111 0xcfc21982490a36) (w 0x4c44bc829d101a 0x208415982b9167a 0x132c35681d70d0a 0xbe427b89f48347))) (q (q (w 0x2fcc35b86bb07f2 0x1dec3ec88670296 0x1d944fb87630e32 0x68c0598b83174e) (w 0x2cac42b83150316 0x3d407b88791066 0x132c4a780e701f6 0xc2268357139e)) (q (w 0x68e057810f12be 0xbe6251894f12a5 0x22b40ff8901106d 0xcb415980cf1306) (w 0x2bc4af833f83ae 0x151c14f8bd687f3 0xc241598b8b056a 0x117c54f86b70b8a))))) (q (q (q (q (w 0x1f6434e84f78d0a 0x185c26c8b2d0ec6 0x75c22683f910ae 0x43c17c80af12be) (w 0xbe605781a311fa 0x3644908055106d 0x20cc0ce80db0306 0x39c07d80f510f2)) (q (w 0x22b40d188fd05f2 0x60e057810f12be 0x1e440d1c2d911f9 0xad406a86571066) (w 0x1a14273833b0566 0x17ac5ab42f992be 0x17542d1854087f3 0x84130822c8d77))) (q (q (w 0xa7c36380e50bbe 0xacc15a836d0cae 0xcbc42d86e50e06 0xbe42518b3111fa) (w 0x75c34288ad08be 0x86057897d12be 0x2ea217cc33b0f61 0x133401f88fd0316)) (q (w 0x1a1422682f910ae 0x2bc598403f83ae 0x133419f88568e7b 0x1cf447e84f904de) (w 0x257c0108953007e 0x2c82010c0af12fa 0x17143bd854713ee 0x25e421982730a36)))) (q (q (q (w 0x2cf409886bb101a 0x215c0c584cd0d0a 0x8b201fc1d705f2 0x14942588131963a) (w 0x79c0f98559105e 0x25a423a85a90422 0x1e543bd82f50a2a 0x24843ad89f700aa)) (q (w 0xfc05980d908ce 0x36c456844d0316 0x39c2518953099a 0x2bc0eb82f910ae) (w 0x12dc2d48b1c807f 0xcbc42d87031716 0x21e4419803f11fa 0x25f401080fb01ea))) (q (q (w 0x43c4af81d70306 0x115a010c0af115a 0x6bc100403f8b3a 0x12c45c58130821f) (w 0x84410a825b105e 0x75c03585a90263 0x8064af88ad0307 0x2a2a137c32f0345)) (q (w 0xac1c0822d1202 0xad42a28b1d053e 0x7fc25882b31716 0xae2d481d7115a) (w 0x1984100883304de 0x19c44af866d12fa 0xcf2010c021015e 0x8064bf83d7046e)))))) (q (q (q (q (q (w 0x8de02f80550f3d 0x9be06a83370565 0x4c60eb8a650261 0x19a2139c4a70041) (w 0x269c3da8b9f058a 0xb6441842c58f2a 0xcfe3388cbe85eb 0x1842127c24f09c5)) (q (w 0x31fc61444578462 0x8223ac6a50532 0xe3459c44b18942 0x50c20c87e1090a) (w 0x138e27c84cb06b2 0x269c3da82c71309 0x1b9c4188ac30fa2 0x4bc29284e3103a))) (q (q (w 0x19ec226882b1596 0x3dc34e84f90ce2 0x132c29785e901fa 0x265c1858312858f) (w 0x50e34e81430fc2 0xffc31683cf14fd 0x50c40e86e7051a 0xb1c2fa85eb1062)) (q (w 0x14bc07b80fd0bd2 0xc226894f09f2 0x20a433880210b62 0x9cc41388350996) (w 0x16401f41438962 0x303412f820c807f 0x2cf4159812f105e 0x2ef407e8c92858f)))) (q (q (q (w 0x113426680b70316 0x309a185c4f90ce2 0x4bc116801f04be 0xadc32d829d053e) (w 0x74418588110676 0x205c2d880b3058e 0x19ec56586df103a 0xf641cd898e8627)) (q (w 0x15ac12f846b18d6 0x1640fb8a770762 0x1eec5a48a4089c7 0x204419d898309c6) (w 0x1b7c40e831313c2 0x117c3458acb143a 0x20a433885b10cf6 0x1a8c2308bd08627))) (q (q (w 0x1f843c687530a6e 0x71414a88311952 0x26c415982b7143a 0x2cc18588110676) (w 0x13e4338867b089a 0x1d32185c3450a4e 0x23445a483ab086e 0x311c50d89b10736)) (q (w 0x260c2d886db143a 0x8021d5c8110676 0x262425e838d01ee 0x277c3cc846708d2) (w 0x1f843f189f706ba 0x27841d588311952 0x113422f83450616 0x20ac27c88290ce2))))) (q (q (q (q (w 0x5dc5f542018626 0x303c51084bb0682 0x26c444286c90166 0xcbc36f8acf0c9a) (w 0x7fc27c8201103a 0x20a433885b10cf6 0x9cc00188270286 0x8b20a1c4b10042)) (q (w 0xadc159829d03a2 0x15aa189c3370403 0x7dc53b83b10c36 0x1c840a08a48866f) (w 0x21b444b80b3017a 0x1a843b383bc88c3 0x14042e985d1134e 0x2cec54f875b0a06))) (q (q (w 0x212c29384d9165a 0xa3456586411296 0x19b444b844d0dce 0xef65c0886d0d3a) (w 0xdac278826d15b5 0x29fc4a585c302e2 0x33c3de805909c6 0x5041968a491306)) (q (w 0x171c54f84d91096 0x21b423083bd12a2 0x225c478869d1702 0x113422f89551292) (w 0xb6407a85b10cf6 0x1186336894e877b 0x9dc3cf80590c91 0xadc4c18313053e)))) (q (q (q (w 0x2f450c8c1110b2 0x31a44b545258166 0x2a1c56583ff03ce 0x25842d886e7051a) (w 0x79c15f83f48a5f 0x17ac4f986f7073e 0x25ac1a583470a4e 0x14bc4bd84e3082a)) (q (w 0x1e7c017805914fe 0x304442c898302da 0x149459d84cd097a 0x11844b088ff0ce2) (w 0x1cdc3c6879b0fce 0x1dc43b4876d157e 0xb641de84f91312 0xc0ff845f01ea))) (q (q (w 0x842d882730cf6 0x324a1dec1430962 0x138c3de452582fe 0x14be19d898302da) (w 0x16c43458a1d09c5 0x7140598aa88a6f 0x26c429386c710fa 0xcbc4a5864d07ca)) (q (w 0x23c43388acb0d32 0x151e33d89491372 0xd74586839f07ad 0x7c447a85eb0a12) (w 0x1da4338802f0a6e 0x23ec4c488f30b9e 0x2b3c50e80f50dbe 0x1e7415989b103aa))))))))) (q (q (q (q (q (q (q (q (w 0x2f407580ef0fce 0xc226845f0166 0x173e27c85b10cf6 0x19ec36f89bb10f9) (w 0x5b427187888c23 0x264442088f51306 0x12ec26680ef0c22 0x19262d8867b08be)) (q (w 0x23cc43786df1115 0x324c0db8671031e 0x1da44fb844d08ce 0x6de4c489930ef2) (w 0x171451e845707e9 0x41c35281ed073e 0x17ac58a86f70a12 0x23cc47d86710a4e))) (q (q (w 0x192430880ef1322 0x12ec26684c9097a 0x1e6c3d787e7036e 0x1da43b68abf0f1a) (w 0x13e42e780f51312 0x151c2d8867b0006 0x12c40a183bd05b2 0x41e01085b1089a)) (q (w 0x265c23380b3040d 0x13e44c287e113ee 0x19b422683450d3a 0xf2c2f041438996) (w 0x75c4ed8b3d036f 0x81e2d88acf0cf6 0xef62f681ed0aad 0x209a258c5cd14e9)))) (q (q (q (w 0x75c2d888350286 0x194c10341438942 0x81e0eb867b0572 0x50a2a3c069101d) (w 0x33c27b414385b2 0x1d8c3dd869d0fb2 0x20dc233805900c6 0x209c40e866d0996)) (q (w 0x12840eb8817106a 0x2aba27bc2070166 0x33c42584d9030a 0x18c03487bd1006) (w 0x3d441b804b00b2 0x255444b88f10cda 0x1e7a0c2c0b3089a 0x20dc4c1816d00b2))) (q (q (w 0x22c447f8c1110b2 0x151a2e6c4cb099a 0x23fc6498837031e 0x113423084f91162) (w 0x13dc0c285cd01ea 0x113425082070286 0x41c01082730cf6 0x33dc64789e08287)) (q (w 0x2d2440e882709f2 0x2fec1cc832f0166 0x6160eb844d0f76 0xcbc103c2d911e1) (w 0x75c3de829f056a 0x21040b6878889ef 0x12ec266861101de 0x5b43e645478cf6))))) (q (q (q (q (w 0x61c0c780ef0fda 0x151c07a8ba901df 0x12840c284f705b2 0x4c402c806300d2) (w 0x11342d881070286 0x8613980210cf6 0xdd20a1c0ff0f89 0x9ce0d081110486)) (q (w 0x287a27bca5708c5 0x17360108547815e 0x8405784a111c9 0x149627d85248b9f) (w 0x3d42e7846111b1 0x8447385cd1036 0x173631b83f488c3 0x151e01085471035))) (q (q (w 0xb6441f8335119d 0x178625d84cd0d92 0x63c46783210fed 0x324c4308aa10322) (w 0x19342f085251676 0x220c22686db143a 0x45405788e50cea 0xc8607a84f90ce2)) (q (w 0x17841eb81f11675 0x1424586839f0742 0x237445c864d06ba 0x2c4c36f8acb0d32) (w 0x1e6c3f3832111c6 0x26243b4876d157e 0x236c33885b109f2 0x118433a8003089a)))) (q (q (q (w 0x173c46c80af11ca 0xc86010854701ea 0x109425d81871925 0x109636f8603102a) (w 0x144459d81f117a9 0x2c3431881ef0bc2 0x238c45c8aef0dee 0x1f9c46e864d084a)) (q (w 0x2b2c34c879b0ef2 0x1b7c3b68993157e 0x169c27c8b131312 0x23642a380f50642) (w 0x113423086750b9e 0x8405788e50006 0x17c02a83868043 0x36c2d181310d76))) (q (q (w 0xe4c2a141ef83ae 0x75c1f243218bae 0x288408f89b0884b 0x118650e8991065e) (w 0x6c41db8069183d 0x100427785c307c6 0x54c20385dd121a 0x1b1c62789b10fea)) (q (w 0x1934197837506da 0x28744c8828d0c22 0xede33d8acb0b5a 0x101e31783c50df5) (w 0x1b1c1b785df0b85 0x173e16780208a8f 0x20c22f6c2e51061 0x40c4a0466185a6)))))) (q (q (q (q (q (w 0x140c1cf89f28d43 0x190c32785448e7b 0x2e7a321c1d9072e 0x6542e4474d9962) (w 0x1e4612d81fc8ec7 0x5a660c816902ad 0x5c6140836702e1 0x20ca3d2c26d0c29)) (q (w 0x26940ac47b185a6 0x28f20acc28106ce 0x342240ac4d50986 0x225401048218166) (w 0x21f62f7848490cf 0x1a740dd8607153d 0x1dec28884cb089a 0x119c3ad89f7134e))) (q (q (w 0x20d2444c4cb089a 0x13e4444488b894e 0x63c219851a9113 0x2a3c4d48a12921b) (w 0x253e44a89d29283 0x824dbc189140d 0xb4c057897d129e 0xb3c47e494f8042)) (q (w 0x273e07a89889377 0xdd24edc4a71039 0x8324eec1a50e92 0xab24f9c1bd037e) (w 0x129c41449f5838a 0x281e05789d293f3 0xb4c010486790ce 0x841698866943b)))) (q (q (q (w 0x219c445894e90cf 0x2f32433c02105a6 0x26ea4a7c3a1073e 0x2bc4338a238dca) (w 0xa2c6024a418042 0x14442148433101a 0x3fc06981690976 0x5a60d288ad16ce)) (q (w 0x79c1fa859d057d 0x17bc2f889690c6e 0x32a436a8bd3059a 0x21e41a68bf506fe) (w 0x2aec42b833502d2 0x27dc3c687790fce 0x1da44c98abf0e6e 0x113407389890ee2))) (q (q (w 0x2bc48f88670ce6 0x8414b84f900d6 0x1c9c0e583f4857f 0x1e6c3a586a5077a) (w 0x132425e878d0ea6 0x2cec39e87690eda 0x13e4339844d1312 0xfd62f58527052e)) (q (w 0xfd427c82c31719 0x1ea421986148993 0x9b41458795101a 0xd04165836b173e) (w 0x25a42f583f50992 0x172406589210ade 0x219c01082a5066a 0xafc29680af123e))))) (q (q (q (q (w 0x2df410a43f58166 0x9e440484b7048a 0x10a4406828b0142 0x1dec28a85110312) (w 0x13343ad89f70f2a 0x34241fa88571576 0x219c010844d033a 0xafc27c806b115a)) (q (w 0x3422264c0af12a6 0x1c7c42b81a507ea 0x25e415f84c910f2 0x13e42e788fd0dc6) (w 0x2bc2268a4112a6 0x1c0a15fc8670042 0x1141c183630d8a 0x1a6c060856b0426))) (q (q (w 0x1b542f481e712d2 0xd345fa82cd1952 0x5a443c8ba1052e 0x26ec371833512f2) (w 0x1de43f38abb10ae 0x264c55f873713ee 0x39c4c487710ed2 0x1ac456844d08e2)) (q (w 0x288c4a984f90b52 0x17244324045815e 0x562060c1a51a12 0x142c1ee84e100f6) (w 0x5c44d28a17084e 0x27c4140828b06c6 0x5660d285c9066a 0x2afc39b87e70829)))) (q (q (q (w 0xd344c48b3b0ee2 0x2cc0ac887901f6 0x6940608d09005e 0x22b448f81ff08e2) (w 0x1b8c4bc895309f2 0x9e440489f082e3 0x624214880d0516 0x1dec0ce85150a22)) (q (w 0x133438f89f710f2 0x26ec0b888571576 0x288c4a984f9008a 0x113415f895f0b52) (w 0x22b443380210ce6 0x253a022c06b015e 0xd7c19f838b071a 0x20ca15fc527089a))) (q (q (w 0x2d92022c0af008a 0x13e44a941cd839a 0x11219fc8fd0dca 0x141443c4045943a) (w 0x22b447e81af1572 0x219c4a985cf1066 0x21e21afc4f9015e 0x33fc43c43dd81f6)) (q (w 0xa34559880d12f2 0x69454483350516 0x27dc3bc8abb10ae 0x11344c487691326) (w 0x173c47e83f5915a 0x20cc02288670042 0xd7e503835f015e 0x34243b1856f10c9))))))) (q (q (q (q (q (q (w 0x13262e189bc884f 0x67455983330646 0x23f407d887909c3 0x22b4433835f0b9e) (w 0x1160578833008a 0x2f4c288842f0a75 0x21e407d83f486bf 0x173e25d8c668a77)) (q (w 0xb9601082e50089 0x11601082d30089 0x276a362c0690429 0x219c36f8021059e) (w 0x49c0b3473d808a 0x246c00080310e2e 0xdfc2f782cd082a 0x625e8bf5069a))) (q (q (w 0x1cf2018c069008d 0x20aa023c02105a6 0x1aec4544127894e 0x2eac5fa4167837a) (w 0xdba20ac4f901f6 0x204c0cc84bd8b86 0x1fd441885eb082a 0x27d238bc817066a)) (q (w 0x19343fa86bb0612 0x2bec418473d8c9e 0x1c1c3ca89a70e7a 0x2aec59d87650eb6) (w 0x1c5c4088aa1099a 0x19cc152844d1606 0x13e4327864d052e 0x18b413488088e7b)))) (q (q (q (w 0x5dc214837506e6 0x19cc1468c670a22 0x20c41de82be8e97 0x1dec35186a50e96) (w 0xe7c07b87950f6a 0x1ae459d875b13ee 0x204455084cd1576 0x19cc1528047089a)) (q (w 0x205c01082970006 0x309215fc52709f2 0x29ec05883d300b2 0x434134814f02a6) (w 0x19041b683750c5a 0x2c640b828d086e 0xa0420a86411025 0x2c441885e30bd6))) (q (q (w 0x13b42e284f70712 0x1b2436384bb17b2 0x27e429382bf066a 0x193432886530e7a) (w 0x205c40e85b10d32 0x11342388127094e 0x11c56580210ce6 0x1a444e9410d8cea)) (q (w 0xdba086c10d029f 0xafe0cc86411416 0x43601082d30219 0x1a643268a9b0e2d) (w 0x19d4348882913f6 0xb442af44ed866a 0x20aa38bc10d09ef 0x2d44413473d8ed6))))) (q (q (q (q (w 0x1d8e019887c8e97 0x1dae1b981770a25 0x1b1c2d285ab1685 0x4cc4d88657159e) (w 0x206c1978b5f0566 0x2c344a748658cea 0x129c4324867952e 0x173a43ec7170166)) (q (w 0x19c443a889102ee 0x274c4fd85a509f2 0x19d4348844d0d32 0x328a2e7c32f102e) (w 0x151c3f58bb102ee 0x17ac20a881304d6 0x12ec2e289d31062 0x223452686c70fea))) (q (q (w 0xcbc39e85cf0c9a 0x113440b88191036 0x21f425386750d22 0x26222a3c717021a) (w 0x113427c886701ee 0x151c4ed45cf8bd6 0x1f940e485ce8a8f 0x1e6c3c6835d157e)) (q (w 0x113444087970f3a 0x276a0e4c5270ce2 0x1b221aec5470dbe 0x2afc25d87e70202) (w 0x157a080c9891676 0xb742af42e785ce 0x4361ae810d0a8f 0xd7636f832f1119)))) (q (q (q (w 0x20b42d882dd1189 0x1b7c33a8699094e 0x25322e7c10d11ee 0xb2c36c47178942) (w 0x1e5c3f084790aae 0x19cc09e473d8ed2 0xb740eb88c4827b 0x2cc233867112b2)) (q (w 0x129c4d883e5105a 0x237c1978a4d0976 0x13e439e89f7027a 0x16e42db85bb089a) (w 0x1a2c4b1864d0dbe 0x12f60d084bc827b 0x23dc2e7813d0e2d 0xe6c1e9410d821a))) (q (q (w 0x4342b98b18827b 0x2c4a38bc9db0b9f 0x1cf638b82a50b9e 0xc4c13cc06904f1) (w 0x5dc58f84290ff2 0x324c288890d0166 0x14b433886491676 0x23ec4438675089a)) (q (w 0x26244c987791322 0xf2c098479789f2 0x218a262c8f3098a 0x14b43cb86490a4a) (w 0x2c2c07a84c5089a 0x23d408685730cea 0x173c39e88cf0e2e 0x150c35f8b8a898b)))))) (q (q (q (q (q (w 0x75c09883cb0a8a 0x15d445a88f3159e 0x264447d84c50afa 0x15cc33a873d119e) (w 0x2d82262c5cf021a 0x26e434c45258af2 0x4342b98675098a 0x173e3458126898b)) (q (w 0x2c2324c4a71031 0x12ec5ec84630712 0x2aec40883350d92 0x170a058c44d08e2) (w 0x1b1e363836d0bba 0xab412681cb0399 0x2a8436383091012 0x3ec07b88130c82))) (q (q (w 0x2a5c23c86a50742 0x1d6c38389930f6a 0x13e414680b10eca 0x129c14b88171062) (w 0x193433a844d054a 0xc34586530ca2 0x19242ba85270ce2 0x4342e785790ae6)) (q (w 0x206a058c4c50dbe 0x22120e5c831076e 0x72c50f832f08c2 0x15e42ba86490162) (w 0x11c422f850d0b9e 0x1b7c262810d0d22 0x2c634889d30a5a 0x1504199832f0059)))) (q (q (q (w 0x20c42ea87f50df6 0x193c32686751052 0x7fc2be84a70dbe 0xa34203402d8ae6) (w 0x1faa0e5c6df0baa 0x5dc0c483730516 0x2aec0598864839b 0x1dec31889f718ce)) (q (w 0x170c0e6851513ca 0x20c42f58d0d1026 0x13b440884cd0396 0x205c41484f91606) (w 0x129c36f864f089a 0x15cc2e7802d0c92 0x274c05884c5021a 0xedc442402d8d22))) (q (q (w 0x2374197835d0163 0x11c422f850d05a6 0x73634581150dbe 0x1a2c0e684a11295) (w 0x736296802d098a 0x1b62126c35d19a5 0x7c42f483d70d46 0x10a42168081148a)) (q (w 0x144c0b287f70716 0x12ec1a081a908c6 0x1b241b6837510c2 0x46c38283350c82) (w 0x220c33886df0cea 0x2042f08b3a8103 0x19d422688e3051a 0x15d433886df0ae6))))) (q (q (q (q (w 0x1da44fb87710e36 0x2afc3f389930ef2 0x20607a84f91312 0x2c636f832f0161) (w 0x143412682d30102 0xc326847108be 0x7342bc852d022a 0x20608684c5005a)) (q (w 0x2c2126c4a111b1 0x18444428a210a3e 0xb4c12680b1865e 0x14b40e680810a4a) (w 0x4342b9847108be 0xb408a86df098a 0x75c16e88c28103 0xb4c46e832f056a))) (q (q (w 0x255c34586530cea 0x7fc17341cd8d16 0xab6169802c849b 0x2c636f80b111b5) (w 0x40608082bf0e09 0xcd441f8aa11645 0x1f9c58a86310202 0x1da455f886113ee)) (q (w 0x236427c8989082a 0x238c44188b90942 0x4543458675089a 0x28e2080c0f50dbe) (w 0x2c40e58101065e 0x19d4238845f0abe 0x194c327810d0ae6 0xb7415680b1822a)))) (q (q (q (w 0x13140168081039a 0x233a040c9db005b 0xb7404041019322 0x23ec4c88b108397) (w 0x1a2c47a810d0aea 0x7360168081098a 0x16405980ef0239 0x4c415c804b00d2)) (q (w 0x1c4c16988cf03ae 0x23c427c89890ee2 0x73447984a10c86 0x20407a81cb116a) (w 0x19d42628653005a 0x237a016c10d0ae6 0x25b425083b705a6 0x11c42bc8575118a))) (q (q (w 0x1b7c22f84a7105a 0x1fd44b6408191ee 0x237c058832f0afa 0x1934040895905a6) (w 0x20b455e89630d32 0xb447b86df094e 0xb633a810d0ae6 0x8b2040c5f90c59)) (q (w 0x1af40ad408b8116 0x2c62a2853f004a 0x3be43c871f10ad 0x114086c2d11195) (w 0x72e01680af02b7 0xaf20e6cb5112a5 0x2cd2156c1a501aa 0xdbc1ba87cf0b86)))))))) (q (q (q (q (q (w 0x308a15fc32f115a 0xb9e33e853f0726 0xafc686819d10f1 0xafe45682ad10ae) (w 0x23941568857099a 0x22b4419844d0396 0x232c0e680af005a 0x73601680af008a)) (q (w 0x28f21aec0610f59 0x1b5c1c5842b0be2 0x118c288837f17a6 0x2afc4fb87790fce) (w 0x17321dbc7691326 0x1b5c36a85f10bde 0x674077437f86fe 0x34c05840ef834a))) (q (q (w 0xd7a058c67d072e 0x1d6c4fb89a70ef6 0x1d8a069c44d08c6 0x2a5c23c8615014a) (w 0x264c3d78467071a 0x1de43bf89f715fa 0x19c422685110ef6 0x13340fd885686bf)) (q (w 0x10cc1af44078976 0x2bc1368bdf06bf 0x118602b81228857 0x2604262c92116ce) (w 0x242a276c0d502da 0xacc28880671796 0x6240598779101a 0x26246498b3b1326)))) (q (q (q (w 0x9c41af4513889a 0x119c3ee83de84e3 0x23a419e80b315c6 0x144c07380fd01ee) (w 0x34c42b838b071a 0x113425b822f09da 0x14b42038671115a 0x34e1b5834112a6)) (q (w 0x243c42b8bcb05f1 0x34c43c83551a1a 0xcbc48b844d06d6 0x1144a9852d080e) (w 0x20340d68067015e 0x245c203842b04e2 0x254c02288cb0a5a 0x122069c32f015e))) (q (q (w 0x2d9c1d8805703f2 0x2c414e8921045a 0x22b44ad816d09da 0x1262c7852b065e) (w 0xa4c07bc25b0ad5 0x150430a81dd0bd2 0x1dfc1ce85c50f5e 0x6242888709160a)) (q (w 0x9b429580910866 0x10741ec809884e3 0x248404281730a16 0x244c15b80a916ce) (w 0x1aa414e83070272 0x20345ef8067050e 0x11c4024885704e2 0x1b944a986e312f2))))) (q (q (q (q (w 0x2661b1858f065e 0x2f7c07d81811925 0x215a138c95b053a 0x26443c82711a1a) (w 0x152204cc6e512a6 0x256c39b82950a72 0x26242f488570ee2 0x21e407d84151a1a)) (q (w 0x22b422683410b86 0xcbc04c836a850f 0x6741ee8c928133 0x1134143809902ee) (w 0x2a6405786e512a6 0x15b204cc52b0b1e 0x248411683b103f2 0x5b40588653053a))) (q (q (w 0x133442b895b034a 0x14ac2c78a990132 0x239419780d312be 0x11400181cb147e) (w 0xcfc4b488ad1066 0x1b944a986e312f2 0x266057802d039a 0x21e4069c4cd1a19)) (q (w 0x72e0d2819d10ae 0x148c3048b0d0749 0x14ea0e6c511085e 0x20cc16888cb09c2) (w 0xa4e27c802d115a 0x109c07389e302d1 0x269c3bd81cc82d3 0x27dc01981cd9326)))) (q (q (w 0x2aec35c8b3b0eb6 0x13e4339844d018a 0x182c036823a852b 0x55415582a90c0a) (w 0x2b41a68415076e 0x5a408988790196 0x19cc59d844d01de 0x3040738989157e)) (w 0x232c152852d0ade 0xcd427c84710b06 0x1b64b4829510ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2341885182108557240172180560144270209999031801506431205398),(1,67),(2,1823994134176776196),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1040433780048076967),(16,6235476935654773530676),(17,626465670073138378874262102169),(20,1711436584387518493),(21,626472622282261061758958772344),(22,1139547600761561152),(24,38552277361872608387087034337868374161),(26,1468220762757849127),(31,127004935749767),(32,7221379653189394876021174654615629),(34,9150346227178059522133),(35,9482387620504831451221),(36,23478191431495896372720140902535773230228013523064),(45,8560081976655388745861),(46,7674638256169058181253),(54,12706374292432903569847145953280395505250642832494127613493301),(64,77380144830941916288377008),(65,12987016787982039588881),(69,6862963503626974257287),(70,1843368),(71,40047212624302040913125438072646934662),(76,5131927506619408376014766806138904),(85,5111771392894694557955879068795033),(87,66527433515093),(88,42706581388693543860016531557657550981),(93,954848886466486293),(96,614076596392051668385677754488),(100,163423802254450952530827460612),(105,3579060210201981607965),(107,689132662241525788),(109,1031423831812808851),(116,1787965337627713540),(117,1062184593820167800035664404501),(119,41209982773048835322558027308538150965),(121,1720443784716410974),(123,8781695141206178537647),(128,9335174030108284944436),(130,689133764974657566),(131,564555368042947902978929631284),(134,136350717116469),(135,76472859994752709825937561),(136,77379554359460933129224351),(140,2535576054278599099717986134999084),(144,77380144848956864553558185),(146,1139547611433148648),(147,136904633532440),(151,9187550532977523703905),(152,9335097462316812542088),(153,1121499673456427156),(155,959366238378950809),(157,1139547611433148647),(158,574473094822490829554969542788),(159,4612194981816908103740),(160,869283245211238428),(161,54407528636407517608443956),(167,16710893592),(168,8560081976655523029127),(172,1575594754280554523784678771703780459522761600533722628231),(173,74957828512123440069255221),(177,99516742271076),(179,76473561133181836385869936),(180,102032884035702139389796322946432391895999265057012930976689086549),(182,1098981675319402643),(184,105736374182209111320013365567672335368947126954873673925712863317),(193,9335083925128846000281),(194,23112715642944993285115251890314897407997811269656),(205,1121499673456427141),(209,136352327729177),(217,107598678058756990325727277),(218,144296673199048180279921125094338419023878),(219,636377351706831180216216756393),(220,131957302001805),(221,1720443784515035223),(227,4501442454832206561312),(228,18777495633402585519724586903007674409),(229,5030515475225687905585696223174738),(230,38003647828312216696088445868567098410568105082886),(231,10773132750418941878276),(240,886398317425758372751909134373),(241,1026915284316102788),(242,596741507091464576815783280772),(247,76473561187226681987113113),(248,15089819494548301324294),(253,68916889154720540321357977),(254,126455515504774),(256,73751411787511295856885908),(258,1540284404713824287),(259,123158187999257),(263,72844643581776435227148424),(268,1751958533056086060),(272,2251609936497372893390938420232236),(275,76472859994756558921998496),(277,210014103650369),(278,102266259734690),(283,9297920205609078169724),(294,3557105689),(295,115465993126336620609208367),(296,75564874335441879278280851),(297,13208337187768711503919),(300,66797431570193261424459796),(309,9445602259984048185489),(311,6678505071188846551193),(312,185596551796181332994057892058855676290731171151233055),(313,77379554359460932659462303),(316,7674633757517434577041),(318,869296994543485073),(323,1520409200652434048483585048253576233693098971182614110293),(324,1085473625552068770),(329,42540427792628158323344519770623352856),(330,153825244249113913092046628517470051672093),(337,8117436686676624883865),(342,77380587377131808972054681),(345,103366241058964),(350,77380587377131808972079252),(351,348491185592923165821293184567254446694482),(354,562167241815565688842840129648422380388434),(355,42041886261163274119500206725678661729),(370,74959636293042663605313601),(371,42540427899124856495402945262357282972),(378,131951596798017),(380,1139510222534189209),(382,77380144857964063808102545),(383,9261364528668149719208),(384,1693419988130259045),(385,1585320401323090000),(386,72845344589573134576918664),(389,12706380413437062832081237698011885924180123667476860979314709),(393,73751153501566317282697364),(398,262462633392378466706752110620),(400,1085495068914720932),(404,626471413061253001856599474333),(411,9482711948955758174343),(414,1842008532686258180),(415,77682819079699906169593920),(417,2765538797133904755885849359611364784044769302),(428,4612122915425703477313),(430,720662262310944901),(432,9335065917328211706009),(443,981901280825409620),(447,34897321281830441369981017766758135176786583257119),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,1459212463857246212),(456,30225949706249592599789572),(460,1031423831812767891),(461,1026937276964839556),(465,1468220762757849094),(466,262474119257666047147430658054),(468,9076870068535266394319),(469,42041886283445289276024519215609511960),(474,36876406926329292692013126),(478,13208377720715449483311),(490,5192871331931180512407868379775136),(491,15053020595190753755202),(493,923326993851793540),(495,1010274528383776625181474701374),(496,932334193106534532),(498,135802303979684),(499,986377388634980484),(500,25636356155),(501,210013029638203),(502,37782769240641937435402317),(506,23386847579154239854161697383430741436447683158038),(508,13208422761659592663110),(511,633901471333153050184327233708),(512,125359158239381),(514,887303695062114436),(518,815235655193903188),(522,495449291163844639),(525,1720442134777831503),(527,77380144848956866029813934),(528,1044961022799683748),(529,131957435981998),(530,1112515014659842217),(545,77380587593332632860598448),(555,111225344864161882049978405),(556,1139531116677685405),(557,9445872508951535780027),(558,98966314942516),(560,720660063086346375),(562,1531274456545656852),(565,131957436039345),(566,1139543210634780829),(570,4280140074941199925307),(575,74357129229057803179778183),(578,30830486412040401280090116),(598,210015110414430),(599,126941712488478997090025498),(600,2535581007852476998544656895000622),(601,74357940935341591244529842),(602,1031427680908943508),(603,58337607564905675761115289),(604,7932901679850289528979),(606,77379554359467530198991007),(610,614066622385086949073238392952),(612,633883637647874614081497596063),(619,5608467797629438206005),(624,77380587377125211902304409),(625,594281345077942879772140953732),(635,1376309),(643,9150589481488032718968),(644,1612350795918647366),(651,106389051217826614903808017),(654,6936791010669057196179),(660,6235720160275651002503),(663,2821376423085784627917347176419367233369907296),(665,12987070831177568067609),(667,626472924034096129093510684804),(673,1062977070777794724),(675,1376281),(676,1071984270166614182),(681,5192841611395714041080515931176984),(686,77380144848956314797605031),(687,1376296),(688,1711436585126035516),(689,136901278507060),(690,9335137974922853712048),(693,1071984270166769830),(695,1040456870329131143),(729,633898145016045481903791554720),(734,609139043437913678974176051366),(735,252563344687448504474666156038),(736,4422080338314117699579800034803847),(737,869299742987010207),(740,6235720159176139391109),(748,73753367372096930460377261),(753,1080994217999302828),(754,1135039063399170220),(755,1135037413527748780),(758,1080947480969355317),(763,614081130122143145027645145104),(767,131957436039342),(768,131407076245678),(776,9335174025162362724533),(779,9150287705672744869909),(789,3671482606295977316798508206694492),(800,9445602257235269116061),(805,75566903486297736943493277),(815,299616552525263439123747962897),(816,131951596798005),(820,1720443784716410942),(828,77380144848956864486310063),(838,623995533130310267332200071364),(842,33249297426094277888819238),(843,105561170010176),(847,126035128804232467466305562),(848,9297875169613139968124),(861,76473561187226685007012004),(866,1044931881915941009),(867,42540427933790804815425656034757460127),(869,1153060608667254972),(871,9002880402216092672153),(878,76473561187228334476247204),(889,846776246755074181),(890,37783211944464413677051933),(891,115465624150917801633890342),(892,1787965337157812228),(894,14352044320389790793794),(895,105563317248024),(896,7674638256168789745806),(897,869296994543542434),(900,3579082729299630407712),(901,1085494515534733448),(902,4624919275726429454689014100230176),(905,3547417),(908,3547421),(909,3547423),(910,3252517),(911,29319919496391666742583325),(912,8264843990133075779605),(913,14499618272979467206722),(914,1783483730447679532),(915,1819512527466643500),(916,1842030525603495980),(917,14794766178158820032578),(919,3350833),(920,626470506219192748801013309585),(922,869298644079460514),(923,3547447),(924,13208413748962578186278),(925,1616859344019447902),(927,3252549),(928,12986944728738130272273),(929,3252551),(931,3252585),(932,869298643609600157),(933,83569326497816),(934,36876296250373398803759142),(935,14610298737421724516418),(936,13208413752811003355174),(937,15385134060406556999730),(938,15532708012996233412658),(939,277330608654923736974124138512),(942,309520071880230184809012576276),(943,12581242475301330321500),(944,2353039321721917269672125079879748),(947,32039854985043497655459884),(949,7140042064123183455770915153608784),(951,9445872513900143747292),(953,80273342496875),(954,756685010740740136),(955,1026900988382969956),(960,3514721),(961,77380144655277888233537695),(963,954843394345042004),(964,864771401797632064),(966,3416421),(967,3449189),(968,126455716831366),(969,1878069770868924493),(970,3383655),(972,3449191),(975,1134987379439861884),(976,2271904730338006202848682145497134),(977,1080944183911415920),(978,13577600837514064363600),(979,15053047628335000698926),(981,2535603292889062664220725840937040),(983,3481969),(984,136349643374645),(985,1540282755446358035),(986,15237560107816880586802),(987,963850593599782998),(988,1035908187637710950),(989,684627416702812184),(990,1008886589873487968),(993,563016480854868028),(994,810728206269186100),(998,657604719426961424),(1001,116561118134297),(1002,105015844151461),(1007,103366241058837),(1016,40546159957512829663820024801894563925),(1017,1117012568181407864),(1018,9445872513900143747260),(1021,1071984270166909094),(1022,14020088513050473963580),(1028,1139516821281816738),(1029,77380107761785892322017296),(1034,2535563671855448907461402672087084),(1039,4612172460519766794272),(1040,761196308224720917),(1047,1139514621721690274),(1051,8449478080004202184840),(1052,14093875484396838723671),(1053,269902967459890680502558244892),(1057,4612181467719021535264),(1058,2251617368972795316747496375877660),(1065,77378373754332164943773841),(1069,1031430430090764457),(1070,711649014467035166),(1071,58337681405932862709162129),(1088,1612350795918647337),(1090,77380587620358628872519861),(1092,37783212016542352371523604),(1093,138555176222744),(1096,77380587534779238151790760),(1098,563003285574426677),(1100,66498779337639292866560134),(1102,35062427820024499074736153),(1104,35062427860559644097486873),(1106,125358553636981),(1107,37783396443450693290524704),(1109,1035953266741813289),(1111,1116968032187777040),(1115,126035128903314407644758076),(1123,633901773675207329297907171490),(1128,981897982155882520),(1129,8855464075059792781364),(1136,8043748802220791185540),(1140,720660063086346385),(1141,9298240002412830990441),(1148,77378373745324965554774164),(1152,9150242661430939549736),(1153,8855464092651978825812),(1155,1080990362527146085),(1158,12987016787981905371153),(1160,14094852763866106617878),(1161,1098981675319574661),(1162,981897982156251301),(1163,9003038032051945513128),(1164,77379554359460933263442077),(1166,1747442840008957956),(1168,1116972980930379896),(1169,71939646596761015184359593),(1170,869283245211238424),(1176,124826092403235885767188519),(1184,37783211944482009554362428),(1197,8449478080004806123673),(1202,5192923329947593612037680822288544),(1207,1035947774888738918),(1209,8892344059559182409885),(1211,596755108134165072296501575839),(1215,12618036870511105556559),(1216,99517413433477),(1217,846776247090651269),(1218,210015110283326),(1219,210015110225951),(1220,1540282755446382614),(1221,13208337187768711651407),(1222,210013029818430),(1223,8523332619641111781512),(1225,3383639),(1226,210015110307871),(1227,3416445),(1228,13023964333070359429180),(1229,309521886338974382107604516896),(1230,37783433323428041827393568),(1231,1031432078955454612),(1232,262468981064678267941168398340),(1233,1540282755446104086),(1235,3383679),(1236,3137917),(1237,4612208486567536721951),(1238,7822108621017824526366),(1239,1071984270166999255),(1240,135802303979668),(1241,194071185047614),(1242,8744567407048492089396),(1243,29319661241973535297216529),(1247,13208364209916567396422),(1248,136901277941812),(1249,98964100251700),(1250,105561170018368),(1251,136349710483540),(1252,10268639316),(1253,136899398893592),(1254,8053751832),(1255,1540282755446382617),(1256,10268639328),(1257,8053850136),(1258,98966314844212),(1259,210564597842024),(1260,869283249036443676),(1261,136902083084312),(1262,77378373691277921869865113),(1263,3449175),(1264,35062427829034446907219988),(1266,4501501003276764282912),(1267,36876406926330942429200416),(1268,8892375574860163776647),(1269,1135039063399170237),(1270,37782916774054983438344217),(1271,123155570753620),(1272,38552257027463477718431273704848826504),(1273,127555161366691),(1275,3416405),(1276,136904499298328),(1278,105563384610880),(1279,29319919527919614859722784),(1280,15790975944126792171580),(1281,3449173),(1282,1540284404713799702),(1284,14094852770463176384594),(1286,210015110414398),(1287,12544200349122673803284),(1288,9003051565391419875492),(1289,1720443783642538049),(1290,9335137994714465509540),(1292,134152566628500),(1293,1153060607526084765),(1294,6235476935654773530649),(1295,98966315139124),(1296,9445818439364976648352),(1298,1098977825819983900),(1299,36876406948852789460844624),(1300,3023207),(1301,136905640345652),(1302,9150274193224595308596),(1303,9445872508951536042172),(1304,1153060608666992819),(1305,139104663568468),(1306,40546159957512829663711936759556907028),(1307,14095005892301422313534),(1309,8855126288044705611828),(1310,262470492037476332793191841836),(1311,139104663568436),(1313,1098995419684708499),(1315,9445818439365111021737),(1316,477899565293223516106281689236),(1317,1026940575633997924),(1318,9445872513898734166197),(1319,9445872513898734067869),(1320,107598678058758090038738980),(1321,36574286156395326885986336),(1322,10268639318),(1324,8855464059666629992472),(1325,9297843613625530097688),(1326,6641553030194527731764),(1327,7822144650911939199040),(1328,7895931627206777421888),(1329,8892375584755768656008),(1330,127554691555464),(1331,3449209),(1332,31058303747765227726485680817637741508883378126852),(1333,126035128930346450769559629),(1334,210029672849439),(1335,210013029883966),(1336,210013029646387),(1337,109413085282471),(1339,127005405552775),(1340,227072103079967),(1341,131407076188334),(1342,72846562326919316090921136),(1343,8560158544446727987336),(1344,77380587593332631719485609),(1345,14094852755069543628822),(1346,3579060207451860369430),(1347,1085473624411127944),(1348,9445872482559699689625),(1350,12987016787982039621649),(1351,1711436585662906428),(1352,1711436585663037500),(1353,869298093920936096),(1354,1724931989905834064),(1355,1540284404713799750),(1356,9335097462319832539309),(1358,959370086871089300),(1359,37783433354950489835978772),(1360,810733705034899477),(1361,27716673567),(1362,12654975398504162902054),(1363,287231409033713624290250899476),(1365,4612208487667383910460),(1366,309521886338924839761984585760),(1367,2352987320683521356116354364768264),(1368,67705712652168438530211936),(1369,633883637721648075729028767897),(1370,563003285909930015),(1371,56497139313180040295859044488357519442),(1373,12544222866021097578525),(1375,3514711),(1376,954849988260298775),(1377,114852565098911132782731356),(1378,8560320698775009263749),(1380,9445818463006959730857),(1381,1153058410180960425),(1382,1711436585663037532),(1383,1153058410315186357),(1384,309521886338924840862301519904),(1385,1544788004811014176),(1386,34155991790805249769848870),(1387,711654512695975969),(1388,12987016787982039646225),(1389,37783101313563761341874224),(1390,9003056068993060806820),(1391,940937193163764738970586939412),(1392,116559507521561),(1393,35062427851553545898213396),(1394,1153027620096827559),(1395,37783211890433315192709149),(1396,1040457421158785193),(1397,66497856775238581576958099),(1398,117658348167263),(1400,1085469776657326242),(1401,124825649627337670324174870),(1402,15200680126069894455316),(1403,5940558740992907526172),(1404,26296571781038489540403204),(1406,1032498818955718821412696924228),(1407,4612068869479717904409),(1408,14020088509750529646652),(1409,9335097462319832473769),(1411,53199193144132843315724369),(1412,4612068869479717904404),(1415,131954281152537),(1417,12886376473),(1418,1720442135448969310),(1419,262472003526792244406432153644),(1420,1139547611433074881),(1421,1878051627853185044),(1423,864776896871931929),(1425,102762974748764479068282900),(1426,633901773896662857965731487906),(1427,1540284404713824326),(1428,12986944728738130296861),(1430,12544348966810663755796),(1431,117659019165721),(1432,136349643374657),(1433,7121298999746992791697),(1435,1121523316177813670),(1437,35062317171089103640510484),(1438,124806717800596),(1439,869298644079460476),(1440,136354542321688),(1443,33551491928950896100589612),(1444,6678405983748827086872),(1445,9150598456246056689685),(1446,1121520015158804504),(1447,13171484235866900856880),(1448,1843241),(1449,981897982156210240),(1450,13577312604388730921008),(1452,1585320401457225760),(1453,56494542842846765292210624021519187972),(1454,9445602264932722991264),(1455,9445872497404247711892),(1457,6896653167013176940455133813817412),(1458,262463237744553761983627837444),(1459,9150301217023463555192),(1460,75564874335441879278280861),(1462,563016480854884414),(1463,103366240837765),(1464,136349642727448),(1466,138552693170293),(1467,596758434119235748101247860910),(1468,1080990368634101844),(1469,1035945576267300947),(1471,136353669611561),(1472,68725315903519),(1474,9076843046387410083975),(1475,74357830281905344559308966),(1476,5213094309532466471032427897823368),(1477,124807187701924),(1479,9445818464106740195504),(1480,1067447680156934276),(1481,37783211899442163177742365),(1482,1080989263015518249),(1483,1080950779504418839),(1484,9150296698028592652373),(1486,9445818464106471358633),(1487,13208364209916567396390),(1488,117658348609669),(1489,136352327270441),(1490,16644571177),(1494,9445872497403912102053),(1497,4612077878328240087060),(1498,4612077878328240087065),(1499,1008926177124515936),(1500,136349643374633),(1501,1376377),(1503,9076870068535266418886),(1504,16644472873),(1505,136351522816152),(1506,1134993975838171159),(1507,9445818439364506919072),(1509,125355601207437),(1512,7768425352015874300990411751727170),(1513,210013231210558),(1514,123314603042287727034376258),(1518,968373436358566035),(1519,9150454357554480742416),(1520,4612122919274463871008),(1522,1117018059497611305),(1523,1585320401255530525),(1524,1585320401255964704),(1525,287231409033736142290602426388),(1526,9445872510600199241915),(1527,1026918033095172228),(1530,210014103674911),(1531,7674638256169192398983),(1532,98966248038452),(1533,604171565363247490315808981016),(1534,12987070831176964505632),(1536,1711436585461653564),(1537,14020088509750529450013),(1538,614081130122138649675026276472),(1539,1711436585461653596),(1540,9150553421901131186296),(1541,13134604256868827963428),(1542,1139542110049312935),(1544,869298644079050780),(1545,5829855727764107403288),(1546,981902380337037398),(1547,25636462686),(1551,8892375587506359509128),(1552,14094897806459651350560),(1553,5192923329947888899567644306800796),(1556,210014103388219),(1559,12064648055249806393410),(1560,13909394532861196697679),(1561,1153027620096835647),(1563,940872213290279995358088757317),(1564,63145226128570631869835850936364998738),(1565,1860038328989687830),(1566,37783211944483109401493536),(1569,14610298741271156064322),(1572,12987070831177568526368),(1573,12986944723789791100945),(1575,134153036538019),(1578,9445602263833278390417),(1580,959366236432547868),(1581,869294244891959444),(1582,77379074744117759553290256),(1583,1098984424098521116),(1585,14020088509751603462235),(1586,74357498236005667501834374),(1587,287231409033736142291944603668),(1589,131957436063918),(1590,12544348966810663755801),(1592,12544240884268098854917),(1593,1589839396059619429),(1596,1855536379099578448),(1597,12986944728738130567197),(1602,76472859994752709356159124),(1604,15680241429891399876688),(1606,1153058410181042407),(1608,1044943974328574021),(1609,29319919527919614859411478),(1610,107603142224867673034735684),(1611,36574286156395327020204064),(1612,8855464068462723014696),(1614,1860053722622255186),(1616,111225344855152483302244369),(1618,29319919527919614859411487),(1620,1720437186975481918),(1621,299616552193190518949847236637),(1623,9003074085041173471396),(1626,37178048044889095121666070),(1627,2535588431865492539136796390588438),(1628,1121526065091354820),(1632,107598678099293235598630948),(1633,29319919527921814218211350),(1635,1121527164602982497),(1637,1153058410180960485),(1643,12986944727638283100185),(1651,12544222866020157857817),(1659,12986944724889839869981),(1663,12987016787982039638033),(1664,9445872506202152771741),(1668,761196308224721044),(1669,29319845718422569682706454),(1670,3579082729299630088221),(1671,7121204408210355830932),(1674,62871263855893024783581320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a408980cb15d5 0x133442b83350182 0x3bc238806d0976 0x232c2b7844d09f2) (w 0x25a4152852d0b06 0x432036c6e312f2 0x428840c1805a 0x1c6c3bc87e70c12)) (q (w 0x264c55f84150e6e 0x2d9c4c488790ee2 0x5140b880b101ce 0x13e42868573089a) (w 0x1ac0ff86e312f2 0x2c626682948003 0x19cc14b80010181 0x14ac22684f901de))) (q (q (w 0x25a4419806d12be 0x25e40588857066a 0xc04c82930dc6 0x2344a94001805a) (w 0x600089d280db 0x30629585d505cd 0x215c266844d057d 0x1b2077c8ad055a)) (q (w 0x22b40778953021e 0x1ac53f410d9066 0x12413888788227 0x2032024c6e512a6) (w 0x624059816991d2 0x254c2268c931676 0xa7c02b892083ff 0xacc15b812303be)))) (q (q (q (w 0x1d6c4fb81cc8477 0x8ec0598ae308ce 0x254c22681ff01fa 0xe5c0ef8544839b) (w 0x144430486d083ff 0x264c55f87790fce 0xa4e2268a0904e3 0x1e045078c910a21)) (q (w 0xa4c3f087e713ee 0x18c449083b100ae 0x8ec0e680b3019a 0x1134686887916ce) (w 0x25a429581ff12a6 0x12442b857317ca 0xcbc226828706d6 0x14ac54c86e512a6))) (q (q (w 0x1b8c4bc8be512d2 0x10c2b640498ae6 0x194c11d89210762 0x215c36780d502da) (w 0x254c1978049099a 0x25a429581ff0dca 0x15cc371897917ca 0x15e22681ca8093)) (q (w 0x3340e5c4e31241 0x39c1a141cd81b2 0x257c33881cd1a12 0x15c02488cb0306) (w 0x1b8c372833f12a6 0xc356845f021a 0x25a445680990ae6 0x20cc00088e5147e))))) (q (q (q (q (w 0x12616a8001805a 0xe4c48a84370c5d 0x150429f86a70512 0x22fc2c2894880af) (w 0xdd454481af0182 0x19f436e40c18ae6 0x21fc2c2889b021b 0x7362b981bd0386)) (q (w 0x2152143cb951931 0x2082149c83d0b0e 0x1c0c109429581ce 0x195402b42a994ca) (w 0x175433e87f508b6 0x25442c0894880af 0xafe0358a648557 0x206402b85851051))) (q (q (w 0x22ca173c1cd0ae6 0x16fa1afc8db0b0a 0x269c36b8b630832 0x1de401980a513ee) (w 0x14543848c670ef6 0x199c22684f91926 0xdb41a080c1076f 0x22440bb82890976)) (q (w 0xd7c3408965122e 0xb9c02b81cd08be 0x2642b98003039a 0x20c2060c0490002) (w 0x22ca0e6c8190b0e 0x2cea173c8e30b0e 0xdbc05985c3172e 0xaf62958a99057a)))) (q (q (q (w 0x5dc0ce8b971925 0xaf627c844d057a 0xaf41eec5870abd 0xa1c3338573099a) (w 0x231a149c2ad0526 0x21dc0598b9704b2 0x12f4642836f04ba 0x19f44a881af06c2)) (q (w 0xa4c1ee852b1532 0x313c14385730cce 0xa1c33e81cd05ce 0x12400080990182) (w 0xa242fd86268183 0xb9c40485d5039b 0xc8c197888306be 0x404c85730182))) (q (q (w 0x34c52e40c18092 0x2a241ba8861107e 0xa34226881b09c2 0x13345a48b5e84b3) (w 0xa1e00183b70976 0x234435484dd1499 0x2a042fc85fb045a 0x209c2238443173a)) (q (w 0x28840bb8a77050e 0xa1e146836d0682 0xedc25d811f16bd 0x33415b411f82ee) (w 0xd540ea829d0f7a 0x1ac53b870b042a 0xa1c1b084e1023e 0x1a04510836d0682)))))) (q (q (q (q (q (w 0x2642b9800304b2 0x30414680490002 0x2642b9828d13e6 0x12ec652411f8182) (w 0x9dc3fb88c70302 0x20fa12cc67d0516 0x113412c8a8901a6 0x141422e84e110c2)) (q (w 0x206c46984e110c2 0x1c0c00f820c84b3 0x14ac42d81d71606 0x21dc0698854850f) (w 0x34c4264293889a 0x1134149858110de 0x138415682ab0527 0x9641438a59021e))) (q (q (w 0xafc40b42598ae6 0x408f8258857b 0x15cc06082bd0092 0x1ac154411f8132) (w 0xc8c197801f1036 0x15cc060811f0666 0x259a060c0490132 0x15cc455858700ae)) (q (w 0x30cc1db411f913e 0xa4c266817d051a 0x13840c1894b10e2 0x213c08f88c3021e) (w 0x227c46e82ad065e 0x26400180c11056 0x238a024c0490002 0xb5446e40c185aa)))) (q (q (q (w 0x1b8c16f88c8823f 0x404c855f0b0e 0xb5440d42598092 0xe5c0ec8a108527) (w 0xa1c1498000855b 0x124371800114b2 0x2642b98259057a 0x56608181588527)) (q (w 0x12ec35e89f7156d 0x2b44c481570ed2 0x11340658d0901ce 0x1052056c67d0cce) (w 0x5642b588610bd2 0x2b43e283b103ee 0x1ac2268471034a 0x1b9446c84f90a56))) (q (q (w 0x319a056c67d055a 0x1fdc0c48c93052a 0x11340ce89f10516 0x21820acc8d9099a) (w 0x20fc26681591a1a 0x236403584f9015a 0x15cc22682d511a6 0x2b637286e30cce)) (q (w 0x3343d185810eed 0x15cc48982b709c6 0xa5600f82a882b3 0x1ac53f8159053a) (w 0xa4c0568681050e 0x124371800108be 0x2642b98259057a 0x255c41b811e815b))))) (q (q (q (q (w 0xaf4415890700d6 0x2c440d411f8ae6 0xc41888271022 0xcbc00f821300d6) (w 0xccc1b38323066a 0x15cc12c811f015a 0x1b9437180010132 0x15c4b640018092)) (q (w 0x228c2c2858712b2 0x10544a640498ae6 0x16dc1468375035e 0x26645184e110e6) (w 0x256414382d511bd 0x231404c896d0b02 0x20b4451844d0092 0x25c4057857312c6))) (q (q (w 0x237a024c001005a 0x1f841438753052e 0x13e460b88c512b2 0x25b44a685870b02) (w 0x113402486e30dca 0x258c2dc85bb1146 0x25c405785730cce 0xa52024c001005a)) (q (w 0x1b8c0e6409980d6 0x161c4ac896d0baa 0x202404c88c50b0a 0x228c02483330646) (w 0x2bc2b98963105a 0x6016800112e2 0x3432024c97102b5 0x3bc03640ad889a)))) (q (q (q (w 0x23944b880451066 0x15c4af406d8092 0x22b42be857912f2 0x133405640b18ae6) (w 0x274c1468a8910ae 0x22b441984e110f2 0x14141fa89d2815b 0x138443c80fb11ca)) (q (w 0x257c0c188ad1066 0x232c05689790aea 0x20cc000806d0162 0x1bda036c02d115a) (w 0x1a52056c795134e 0x1d6c23386330582 0x35442b84cd015a 0x11e4073823b0166))) (q (q (w 0x21e44af819d154a 0x11340f484150392 0x25c402288cb0bd6 0xc0248a3f11ca) (w 0x254c37189791066 0x12ec19440b18dca 0x184c28888570b8a 0x27dc3d787791576)) (q (w 0x22b43b4876d1326 0x5c44db885681df 0x10cc077847901ce 0xa2c13b8281101a) (w 0x105443c89f104da 0x25e44568971089a 0x19f437289530dc6 0x1ac0c188e50ce6))))))) (q (q (q (q (q (q (w 0x15f42ba88cb12be 0x25e42f580b10ae6 0x22b403686e3067e 0x1b6000802d1066) (w 0x205c41880571051 0x232402b88c08163 0x15c43740ef90fe 0x308c1fe862e823f)) (q (w 0x56633e85d5145e 0x56442680d31291 0x2a241ba81af023e 0x15cc226845f051a) (w 0x302069c4e1015e 0x34c0acc95d0306 0x15cc05880ef057a 0x22a40ac40d3815e))) (q (q (w 0x34c37188c91062 0x2bc2bf857b0aee 0x2392036c00100da 0xb4036832f0092) (w 0x10a43bd876a8093 0x189c31789f704d2 0x175427c84cd1576 0x25e44af828913a6)) (q (w 0x22b4226857d0af2 0xfd44a940d38ae6 0x9841b981af01f6 0x1ac43c82a90a0a) (w 0x34c46584e10e06 0x1242b988ad1066 0x22b440483230002 0xcbc472833510ae)))) (q (q (q (w 0x2c1a024c02d00da 0x1dec406851100ce 0x21e463389f70312 0x254c38f84cd1576) (w 0x1b9419f836706d2 0x202406286730092 0x20cc456885711ca 0xcbc19a802d089a)) (q (w 0x994313404980da 0xb5402440c58552 0x202438180c481a7 0x22cc47189b500d6) (w 0x1ab4069881b1106 0x15cc036832f0646 0x2bc2bb857b0afe 0x302062c0010092))) (q (q (w 0x2bc2bd80c50dc6 0x4036832f0092 0x1262de856c8003 0x2036c2d30001) (w 0x3d41a140c585ba 0x247c4b880010d5a 0xac4af8671005a 0x239406288cb005a)) (q (w 0xae016806d147e 0xac19782d311c9 0x15a015c02d0002 0x170c2d940578b42) (w 0x31614689f280db 0x600082e10055 0xae4ae857b12ad 0x233a069c45b0511))))) (q (q (q (q (w 0xb400088fd05aa 0x231c200898e81df 0x7dc53b856b0c3a 0x36406687890762) (w 0x2074035870b0402 0x56645a8681110e 0x562040c4370101 0x15dc47a852d05c2)) (q (w 0x2bc07785730b0a 0x566000802d11fa 0x18b40adc3bf0e15 0xce42fd827b1246) (w 0x221c0ac882f064e 0x161445a80ef0ae6 0x23f4057857711ea 0x18920acc001005a))) (q (q (w 0x8b45a985fb086e 0x221c3fa845b0d4e 0xee407b41718baa 0x20bc2fd86250c4e) (w 0x2a6429f839302e2 0x221c2bf88f50a56 0x3de2ea86810ae6 0x18bc60683c7041d)) (q (w 0x20bc193827b0c4e 0x28542a086550fea 0x175407b88b503ae 0x15cc443815911e6) (w 0xb400088fd015e 0x207207bc0ef0d02 0x56645a88870306 0x1604479817185c2)))) (q (q (q (w 0x3dc47d85870393 0x447e80af01de 0x45d140f7805a 0xcdc3c441cd805a) (w 0x1c2c10080d9019a 0x22d4443881d00d6 0x15dc47a857305c2 0x7a647e80af11e6)) (q (w 0x9ec491815b0c51 0xc9c35f83390bf6 0x15dc47a81e9105e 0x2bc2b9888711e6) (w 0x3bc340802d11fa 0x407b81cd116a 0x3bc01688fd02e2 0x23ea07bc001039a))) (q (q (w 0x3bc0e680f70392 0xb400088fd015e 0x8b2016c2d70003 0x17e41d440ef8bba) (w 0x56e12d862681ef 0x56a0b8c5fd0c49 0xb42af415b84ca 0x7262c58cae805b)) (q (w 0x14620e6cb4f1981 0x18c44f241e9885a 0x5a60738168841f 0x2bda013c0270809) (w 0x1684190423b828a 0xa4e3318acc84b3 0x59a14ac67d0d75 0x1a140ff41678386)))))) (q (q (q (q (q (w 0x3de2ca80f683ff 0x32214bc37d1341 0x15ec5aa40c98006 0xab61bc83908553) (w 0x8a173c37b0909 0x19ac5614023834e 0xc4e50c8312834f 0x262139c1bd04e5)) (q (w 0x13fc67f40998b3a 0x80662782008643 0x29aa194c66d116d 0xdec1d243338cda) (w 0xce60ce8ab2866f 0xa1a19fc5b50961 0x19c402042878b22 0xd0e1a384748083))) (q (q (w 0x2d6a0e6c5750399 0xdec1ef435f8ce2 0xdf6332862a86f7 0x5b214bc29714d1) (w 0x178a1c8c6810676 0x100c1e583c913d2 0x78c627829d045a 0x14f444c8007048e)) (q (w 0x195c366865d08de 0xacc34084eb056e 0x59a1d2c33b01c2 0xcbc11341678cfa) (w 0x8e2738022844f 0x25da0f7c67d03dd 0x66452443a98342 0xdee60b837a876f)))) (q (q (q (w 0xdf2163c59b058d 0x19b414b437d8b02 0x4ee345813a852f 0x2042092c5ab0249) (w 0xee625d84cd149e 0x3ba1dfc67113c1 0x3be36486cb0d52 0xf1e21b85fd0c59)) (q (w 0x21e4c2d90001 0x287c40d43dd859e 0xa521efc3c907ba 0xefc4fc429583ae) (w 0xefe22f84a70756 0xefe1df84a71061 0x61602c80630309 0xefc09881670306))) (q (q (w 0x428685b10cea 0x260c27187ba82cf 0x20ac408833b0722 0x84338857513c2) (w 0xa9422f882d1052 0x6121dfc4a70c06 0x59c1df813100d6 0x428685b10cea)) (q (w 0xb41ef83c913a6 0x61616c882882cf 0xefe0b383dd11c9 0xb9e2f785eb05cd) (w 0xf260b38b310001 0xd5c1eecba51195 0x24821fac1670002 0x260c0b6820113d2))))) (q (q (q (q (w 0x215c06a83fd8676 0x1ac251895313c2 0x44bc83f50b5e 0xf240b383bf0d02) (w 0x5b40e544018ce2 0x72e340833b1306 0x72c42b89e113a1 0xb942b9857512d2)) (q (w 0x19c4200860307ea 0xefc4b8845f0a5a 0xb961e481670002 0xb944af818307b9) (w 0xefc1ab88ad0792 0xc1a0b3c1670002 0x7e459b41398272 0xb5c2af41838762))) (q (q (w 0x1a04193891683f3 0x9e6224827885cb 0x416782d91035 0x2f4436b4307894e) (w 0x62c38484ab0a9a 0xee4093830b11a2 0x13e41a2882d0756 0x1c8416c89f9078e)) (q (w 0xcec41781d715e2 0x26c459282b9064e 0x49409d864d0ca6 0x2864226845f0db6) (w 0x16c40b380b30cea 0xc01683070002 0x3f417386d6824b 0x1de46498709134e)))) (q (q (q (w 0x30c67b818b099a 0x113405183911022 0x416c84f9068a 0x75c29b87ba8617) (w 0x20ac16381d50616 0x19d450c845f05b2 0xc1c00081670166 0x12d429742c7805a)) (q (w 0xb1c390894b0676 0x19d40b380b308be 0xb42d8830705ea 0xe02163c001024a) (w 0xe64098839700b2 0xb64416430b933e 0xc2c0c28575020e 0xa9409282f5058e))) (q (q (w 0x59c05986751432 0xb418380010b62 0x2cc4083c4a1094e 0x61634083fc824b) (w 0x118c19e838b06f5 0x324c4fb89a701fa 0x13343bd87790e12 0x30c05b8cf70316)) (q (w 0x1ac1a2818510ae 0x257c33884f9024a 0x59c059844d0616 0x15cc00088ad123e) (w 0x254c4b8802d008a 0x72a07ec3df020e 0x8aa092c8ad0616 0x1de401989a705ce)))))))) (q (q (q (q (q (q (q (w 0x13e467b87091926 0x616266818b089a 0x6120e5c82f0401 0x49442b80c3016e) (w 0xc2c4af857512d2 0x117c1ef80fd12f2 0x445681670166 0x25c401680450ae6)) (q (w 0x2cc207ec10712a6 0x4083802d0046 0x3f2011c3df01fa 0x41c0b380231696) (w 0x23042bb88c28047 0xb6c000402d9156 0x15dc46e40018046 0x153423b40fd91b6))) (q (q (w 0x49634081ca820f 0x59e41485771055 0x616035870b0249 0x1a044178bed0459) (w 0xae483802a8397 0x8ae426858110a9 0xb1e45485811135 0x20c20a1c1030285)) (q (w 0x108c2b6430780d6 0xc9e2758d008617 0x103c6108639152d 0x88620c8220867b) (w 0xdee295858f0841 0x2b2a12ec25d0459 0x90c11643978dbe 0x114c35184ae8487)))) (q (q (q (w 0xe5c58943ab8a02 0xb8451982d311ca 0xb7445943b98002 0x20ca1dcc3b905a6) (w 0xefe1dc881b05aa 0xf1e1dc86ff1035 0xf1c1cb82d11031 0x4411867f1036)) (q (w 0x1eca1dcc3b9077e 0x1ca43d343bf88aa 0x1aa42ee806c878f 0x722036c6c90d96) (w 0xaf443f43c98cfa 0xf7e0358a8687bb 0x2f0a0f2c1f303c9 0x66403643f5854a))) (q (q (w 0xad2036c67f09d6 0x170c32b83fd83a2 0xcbc1468a470d8e 0x20cc16e88ca8803) (w 0x86c10f8354880b 0x3ec07a881286ab 0x103e32a87f4880f 0x3ba20ac4df11a1)) (q (w 0x19e440440ef9012 0xcbc212441d851a 0x1b619a806c8847 0x224219ac4d10a35) (w 0x16540404425865e 0x20c456c87ea8103 0x20440c487ea884f 0x10b662788828857))))) (q (q (q (q (w 0x48a19ac42f0669 0xcf428c404f809e 0x1e043df89a71326 0x17a4314433d8f92) (w 0x11e401983368887 0x17ec077433788ee 0x145421484bb0c5a 0x482223c6e30a32)) (q (w 0x17544fe81218dc6 0x29e43df44538b46 0x3ec23c86350d26 0x1006371840088ab) (w 0x2afc3df87e7146d 0x204c1a084551326 0x205c3718401148e 0x263419b445b865e))) (q (q (w 0xa2c1b583411952 0x2d645f38427033e 0x1f2419e89a70f02 0x20c427c882d0f7e) (w 0xa1c56a882a866f 0x11e441482c10586 0x1a4c31986350cca 0x205c22a8813066e)) (q (w 0xb5440d832f09f2 0x1a441b42c39062 0x109c34986651052 0xb0c4c987790f7e) (w 0x206c1d2881108b6 0x207440b84f905aa 0xb8424e8bbb0cfe 0x9e440487308587)))) (q (q (q (w 0x1b8c2d7806d0856 0x31e2036c81702ee 0x20ac36680ad0976 0x79c0fb84290496) (w 0x214105809f012e 0x34432b87bb00a2 0x4940e883fd01c6 0x204c1b583530b86)) (q (w 0x2044215817d0516 0xcbc22d83a51062 0x205c27c82d51036 0x12745dd867f103a) (w 0xb6c17082c302ee 0x9e63328692815b 0xdaa161c5a90841 0x10a422943378b86))) (q (q (w 0x3ec16a8a8501fa 0x152c5dd8001069a 0x56c543433d815a 0x1754404806b02b7) (w 0x138419e886f023e 0x2b42bb85731776 0x10fc20a411f8dc6 0xe54090841d0aa6)) (q (w 0x47c0b380b10baa 0x15ec2a586ad0dc6 0x2b42b982bd0aee 0x15ec06040b19776) (w 0x2c44fe881c8183 0x2c605680010182 0x2c424e83b91055 0x20a2058c2db05c2)))))) (q (q (q (q (q (w 0xcbc5c540c1893a 0x7bc0eb8295103a 0x15dc5dd82db0182 0x2c4060c2e1015a) (w 0xa5624e882a823f 0x61606e82bf0309 0x204c2238aa30ef1 0x2074200828d09f2)) (q (w 0x19fc14a8185102e 0x2c405685731776 0x47e16d82e1023e 0x75c1978b8b0585) (w 0x15ec01588fb057f 0xa1c52c42c38a96 0xa5424e8817103a 0xafc01542878586))) (q (q (w 0xa1a15fc2c311ea 0xa1e5dd80ad05c2 0xafc161c1d706f5 0x47c14380b0857f) (w 0x20ac2bd88308163 0x2c616d80b0823f 0xa1e47a857711e5 0x3f605682d501f9)) (q (w 0x484193844915ad 0x127440e806d0dc6 0x3f42ea80ad0ae6 0x11243f6433d9776) (w 0x4863718121064e 0x1fe414784490061 0x63c1ca812110c6 0x175419e818702fe)))) (q (q (q (w 0x15cc5dd847101fa 0xa52018c177015a 0x2c401880c105c2 0x30624e83b88063) (w 0x304c40840fd8062 0xe940c2881d00da 0x2b405880fd0ae6 0xb6c17080311776)) (q (w 0x1274170811e8063 0x2962036c031015a 0xc4056849d05c2 0x3f415f80c081fb) (w 0xc40568bbb00da 0x30624e811e80db 0x12741dc82c314b1 0xc403681910182))) (q (q (w 0xc60568bbb0162 0x1b647d857b11e9 0x2b639383a10009 0x1254018849d104d) (w 0x38c3dd403185c2 0x2bcc165855a8163 0xb6c40e40c18f2a 0x4861458b3281fb)) (q (w 0x6164178bad0395 0x1cb214ac0550f79 0xbb447e42198432 0xb0e537837e857f) (w 0x1d32165c5f9177d 0x192a0f6c34b03da 0x29cc2b342ed8c8a 0x194c5b443278ad2))))) (q (q (q (q (w 0xc7c144433d8c9a 0x2f1c3c1811106ff 0x8c5cc897c872b 0x10561308b5c8047) (w 0x23ba20ec2d517f1 0x446b442785b2 0x43c3443f91aa 0x161449d44478062)) (q (w 0xdda229c8bd128a 0x1f121bbcc150002 0xb843dd445585aa 0x13f42f786d688b7) (w 0x1e640f0853488bb 0x2b6c3f087e30f1a 0x19ac29380f30bd6 0x1a4c4e641e18b8e))) (q (q (w 0x1fbc07f87cc88eb 0x942030c06700c2 0x2b12128c6a90646 0x23ba191c1df167a) (w 0x1d241b74477815e 0xfec5bb44858356 0x17c14a43fb87b2 0x40188928852b)) (q (w 0x12be2d68a628957 0x15b2100c7350401 0x1a3c1d681bf0386 0xc421f44b19126) (w 0xcb407244bd91ae 0xe4e1c985e489c7 0x70410e867b0155 0x1032055c229037a)))) (q (q (q (w 0x19ec15c80ab0002 0x224c0de80110382 0xb3c3c440ab8926 0x4445680ab0f8a) (w 0x2ae40b80150016 0x1e221e4c5d50791 0x4400584e785b6 0x2bc44744eb802a)) (q (w 0x6f40e0813689db 0x2ae27580aa8a03 0x28f2275c6671645 0x11442334417882e) (w 0xb5424988ac8a17 0x4400a87b7102e 0x168421045138016 0x248228fc1c3037a))) (q (q (w 0x127c456452385aa 0xaf2292c81705aa 0xf7215ec4f70b62 0xf7605785730afe) (w 0x223c1ee82bd1159 0x78215ec5130a4a 0xb7c3ba41e18af2 0xf7424887b68a27)) (q (w 0x7040de8137111e 0x205c00a80110016 0x10b21eec2bd1106 0x1496441832f0d02) (w 0x317c2498bb31125 0x2cc4588137111e 0xc240de81c10572 0xf74456867b085a))))))) (q (q (q (q (q (q (w 0x2ac15e88830a4a 0x123c3db4137902e 0xaf64eb84ac8383 0x17940e181bd15b9) (w 0x70c0de821d0a82 0x86610c827487bb 0x30a213ac72f04e9 0xb8409b442d868e)) (q (w 0x14de16e87748a5f 0x227c2cc868b0091 0x88c0e181bf026e 0x14ee17587c48a73) (w 0x15521d1cc2f0745 0x221a01ac557006a 0xbc4175853d8a4a 0x12c42ce85128aa7))) (q (q (w 0x2484223852f113e 0x14be00880150016 0x163c1bd84ed0961 0x12fc631437b837a) (w 0x58e0b188828963 0xf742d482f30ee9 0x248429786030d0a 0x14ec00880150016)) (q (w 0x4400a800b1242 0x161c3ba44ed9136 0x4dc44f809906f6 0x226c27688170156) (w 0x2c4908229043a 0x144a1bdc011002a 0x2ac09b889f0132 0x2c00a821d102e)))) (q (q (q (w 0xbc410ec2290022 0x4400a800b1242 0x1e1c3438a248453 0x265c14984cb09a6) (w 0xbac44182790f82 0xdec2c085c7043a 0x2c490852f1162 0x8761148011002a)) (q (w 0x8a62d2867707b9 0x108444780010381 0xbae15285248383 0x4400580150381) (w 0x7062d281c3037a 0x4400580150a6d 0x126c449888f143a 0x87429c88a3091e))) (q (q (w 0x70411442f18c06 0x1a2c185812e8383 0x7043bb8575113e 0x180c10e82f10ae6) (w 0x6fc008800b002a 0x225a097c2230386 0x24820e0c12f0942 0x2ac0e081c38aa6)) (q (w 0x2c00a801106ae 0xb1a10ec2a50a7a 0x225a111c57307ba 0x116a097c12f0912) (w 0x2c0e089210a02 0x88a114c011002a 0x1e1a111c2c70d0a 0x87411180af0452))))) (q (q (q (q (w 0x5400581c11242 0x1eda10ec6030022 0x54005821d025e 0x70449084550022) (w 0x4be00880150016 0x2d605a80bf0009 0x15b42b382650bfd 0xb8424787f2817f)) (q (w 0xf6c1f084910f76 0xd20e0c12f07ce 0x1f541ba421d8e86 0x1a34525422386de) (w 0x8a630185730b02 0x160411486851495 0xbc62cc8c64858f 0xc2e2d286770d19))) (q (q (w 0x2482174c2e91241 0xdee24d849d09ae 0x180c525830b0a45 0xdec1bb8381070e) (w 0xf841ed83e70382 0x1a2411443dd825e 0x1dcc1c38921008a 0xddc3c38c150702)) (q (w 0xf841ed83e70382 0x132c4f64229825e 0x12842538bb70f76 0xf7429685c70452) (w 0x11341688775054a 0xddc3cf8787182a 0xf6c1f381c106f6 0x2fa114c12f07c2)))) (q (q (q (w 0x15d405fc7b90d16 0xddc010830b0eee 0x180c2d8849b0f0e 0xe0c1c08773070e) (w 0xf841f381c1182a 0xb46114812f07b6 0x12ec2698c5908dd 0x127422d437b8d0e)) (q (w 0xb1c3b980210f0e 0xe1c1c082290f8a 0x24840e08c15088e 0xf6c1f083e705a2) (w 0xb4628982c7825e 0x1ee4178c68b05e1 0x69c3e887951102 0xb1c3ba83830d3a))) (q (q (w 0xb443f9830b0eee 0xf6c1f083e70d5a 0x180c1c3812f0702 0x132c2508bb685a3) (w 0xf6c1f0849b0f0e 0xc2e168812f07ce 0x1e1c1bd8495176d 0xb441858921015e)) (q (w 0x70460a83850702 0x4bc1ed83e107ce 0x1fca114c2290f8a 0x1e7c22383770936) (w 0xf9c0e08c150452 0x70609783db07c2 0x161c2be80bf0fe5 0xb1c3ba81c10ae6)))))) (q (q (q (q (q (w 0xe0c1f383870c06 0x2fe09783db07c2 0xc3c18d824f1479 0x25f20e0c4db098e) (w 0x1ff2114c0010cda 0x1a741498c310382 0x269c3e089970b8e 0x7063e387af0f7e)) (q (w 0x1eda127c0dd1539 0x1a4a163c05500be 0xecc16542d18b0a 0x8f4123841e8597) (w 0x1aac09c423d8436 0x145420884348273 0x914013430b8a36 0xdde19789ea804f))) (q (q (w 0x27921bdc4f91879 0xe9c0064383996a 0x9a4116438591c2 0x310c3518b14870f) (w 0xe9e3a287430e46 0x10fa10ec21d0e49 0x2704473845f091e 0xf6e1ec85e28767)) (q (w 0x18bc3168249070d 0x8c4660424985f6 0x8c633285cb0552 0x2cea02dc28b00b5) (w 0x324a154c4f90cda 0x1134154811b8236 0x206c1d989c30996 0x239425088d90ac6)))) (q (q (q (w 0x19b42268c66870f 0x3d41c343dd8996 0xe1e47285631036 0xe1c1f0c48f11ad) (w 0x13e41f0438791ca 0x239425088d9070e 0x132c4cc8510870f 0xe9c01a43e18cda)) (q (w 0xf9e3ca89a7074f 0x34a208c6771995 0xb2a069c27f1012 0x12445fc42cb8d1e) (w 0x10d621985168843 0xecc47284210979 0x1b8c06944218d5a 0x13fc0bf851881a7))) (q (q (w 0x11242d782fc887f 0xb2e2c582ca85fb 0x269c35988450959 0x1f043df82f7132e) (w 0x1a743498b6d0f86 0x1d2419881e4888f 0x79602a8007051a 0xcc640d82e1070d)) (q (w 0x11560d682910141 0x12e222dca290c1d 0x198c5484135826a 0x12e6376833888df) (w 0xc0649588a50601 0x97617d823f04b9 0x1d5225ec30f1479 0x11d422689890592))))) (q (q (q (q (w 0x154459389cc8593 0x19ac34e82c90aee 0x1f8c4ef8a6709f2 0x52406442c98a4e) (w 0x1adc05282a7071a 0xe84233875508c6 0x113462489890996 0x27dc33584750ab2)) (q (w 0x277c53387e1132e 0x1f9c3c087e30f32 0x132c61c42a78a4e 0xa9c2bb89cd089a) (w 0x13e4335869d0592 0xa9e3f0899713ee 0xe3a164c66b0961 0x1a142ec401b8036))) (q (q (w 0x11d605f87a2871f 0xafa097c12f1151 0x37c23a42bf85e6 0x441242f3819e) (w 0x44a244b19046 0x130c34f44d7926a 0x344058444f889e 0x130e17b883a8163)) (q (w 0x14a44d6851d0f0d 0x5740ca80d51306 0x13e081804e832b 0x77c15b829f017d) (w 0x12b226dc2b30d0a 0x4ba276c98504ae 0x199c11445138a3e 0xe5e33a83968453)))) (q (q (q (w 0x290a062c0c5025d 0xa8409a45178d0e 0x2c606e80b0826b 0xff2087c2eb021d) (w 0x67429442eb8656 0x6160de818487fb 0xc8a01cc03900c1 0xd44128406181c6)) (q (w 0xbfe32282fe84a3 0x3ba02bc6e300ad 0x160413c40ef8dc6 0x92612e824884f3) (w 0x130a12ec66505a1 0x16dc1e342d18b6a 0xe5637583948647 0x7021e3c40307f5))) (q (q (w 0x302c16141c18b02 0x21c42bb886e8587 0x25ac2bb896087f7 0xa4c4d484ac8987) (w 0x2b245ce85c50bd2 0x204440984d90a0a 0x25cc375828d0752 0x20d440b80af14b2)) (q (w 0x1bac5c743a98002 0x1cd400f8265023e 0x205c42d87030656 0x147c01d8bfa8a3f) (w 0x75c381820d042a 0x20741d4885b0d0a 0x2340578573102e 0x128c20e82e105b6))))))))) (q (q (q (q (q (q (q (q (w 0x23342c3897a8753 0x15a412d83268a3f 0x41c25643278c52 0x148e0068474820f) (w 0x14a6496857f1175 0x16b4297c6e7159d 0x14e6000892a8a6f 0x1f8c08b89df08f1)) (q (w 0x13e42f58b1513ca 0x741678af8822f 0x324c3bd89f708c6 0x132c2268c4918ce) (w 0x23b41d488ee88f3 0x104c191453b91fa 0x14445a382570c0e 0x24b2209cb6d095a))) (q (q (w 0x1b1229ec0010062 0x13ec64b45518516 0x22ea2a9c4330302 0x23fa2aac8cd0062) (w 0x1c0c106455785b2 0x7a2acc1d710b6 0x23fa2adc21314fe 0x2a9c42c456385b6)) (q (w 0x12841d4897c8acf 0x15e6170897c8adf 0x20dc2c1c2d511cd 0x1ac47588b10b1f) (w 0x20d44be80af0a3e 0x147e4be85630af2 0x163a2b1c2db12f9 0x130c2bf88cd00d6)))) (q (q (q (w 0x20d405788b112d6 0x342a2c7c97d0af2 0x216443d8bc5099a 0x1c2c59f89dd0672) (w 0x239c466828d00d6 0x22c42c782d505be 0x25f42bc8835089a 0x158c47f856f12aa)) (q (w 0xb7c466451f8a3e 0x9c1e9456392fa 0x1942148455042a 0x6243bd880f0606) (w 0x2cc2758c6713ee 0xe740738bc51a1e 0x8a42268b271312 0x25f427c80af0ae6))) (q (q (w 0x1bbc2b186ed051a 0x13342bc88350a3e 0x9e2b7895510b2 0x203c35081d500b5) (w 0x5f40c48d0910f6 0x2ca447380b302ee 0x27dc3bc8abb09d6 0x216401387691326)) (q (w 0x13e40578573089a 0x1bbc2b1895512fa 0x15e441a856f0a3e 0x22c41db8582804f) (w 0xb340f383de80b7 0x16c43d834d14e2 0x1bb427c8d0901ce 0x1bbc01381a50ac6))))) (q (q (q (q (w 0x1cdc2bc88350a3e 0x25f455f87e70ee2 0x160a02dc56f12aa 0x20d44be805b01aa) (w 0x130a02dc0270af2 0x7dc0f28bc513e2 0x35411b879f0426 0x39c2e48d090196)) (q (w 0x9c0d2805b1312 0x1bbc3768563051a 0x255445884f90a3e 0x25f405785730ade) (w 0x852013c579106a 0xb7441a405b83b2 0x1964668027094e 0x9a065c631038d))) (q (q (w 0xdd20f2c2d31116 0x8de0bb81871822 0x29ec1c4843707a5 0x19c413284690c02) (w 0x2a1c41b896107fe 0xa34458811d0096 0x2f4608813288ab 0x27dc11b84550166)) (q (w 0x26243b887690e26 0x255427c844d01ea 0x1b9c345828d0ade 0xbac4ba80210ae6) (w 0x19451585370ca6 0x222c01381e50766 0x2cc2b34237804e 0x7d405f8201019e)))) (q (q (q (w 0x19c42ba896b14ee 0x84c10a896103aa 0x203c034828b106e 0x26244c987790106) (w 0x25ec253883501ea 0x255445884f9046e 0x9c1d98a2b0ade 0x1940f280210ae6)) (q (w 0xb64445406592ea 0x9e03288ff004e 0x24dc0138491128d 0x5f459441e5893a) (w 0xece31a8a04846f 0x102e125840b0bcd 0x1e342e981b308dd 0x51c22341b3932e))) (q (q (w 0x12fc1d585150f86 0x13e43e4878114ce 0x115627c84ec8757 0x2f041c3c691070d) (w 0x11be37e891c88d3 0xb262e382c917a9 0x118a234c4691165 0xb4435b44c3889a)) (q (w 0x13ae34e86630526 0x1aca276c4d319ad 0xfc6267851107e2 0x147e148844917ed) (w 0xcc202dc06300b5 0xb32198c45f13aa 0x1f8c39b89df1346 0x16c0a145378fd2)))))) (q (q (q (q (q (w 0x238c68788db051a 0xc0c30680b30a62 0x1de4149846708c6 0x132c33187d10eb6) (w 0x21840578573089a 0xb8440d88cf1702 0xb6c234833111aa 0x239446c842111ce)) (q (w 0x113427c8c9d070e 0x236419888d50d3a 0x113a02dc42111ce 0x124420e4143828e) (w 0x16c46b838711ca 0x51e00e82ac80b7 0x16a125c24b1721 0xec0fe405b8946))) (q (q (w 0x239402d841c855b 0x8d410c405b870e 0x8da10cc60f0c2a 0x1eda11ac86b15da) (w 0x21403a88e9019a 0x170c04f80a102d6 0x1d6449826b06c6 0x48411bc2df1179)) (q (w 0xcbc03380750607 0x10a40bb8c7b11de 0x20040c388250a22 0x13343c085150312) (w 0xa2c11b43319272 0x3643db8085013e 0x2160338429019a 0x250a1c3cb890e69)))) (q (q (q (w 0x77c148893b06fa 0x4141c382b306d6 0x10a4033808511d2 0x1d4435889304d6) (w 0x21ac19881e500ce 0x5f421488251002 0x23bc0bb81870312 0x1e0463d85150a22)) (q (w 0x21649c8849099a 0x9ac03a83870605 0x1d60ce80671126 0x4e642f829d0271) (w 0x941be85431275 0x79404b807d01b2 0xcbc1b383770112 0x9ac0ce87350656))) (q (q (w 0x8da03ec9431126 0x1f409c85c314fe 0xf3460a80671126 0x112421c83c50882) (w 0x24e40a284cd00ea 0x217a033c49d124e 0x1cc2e18155025a 0x35447481051302)) (q (w 0x224c0338849065a 0x2954251819d02ba 0x71c3188bea80cf 0xdbc1bf837280e7) (w 0x245c14440758dce 0xd84113807d81a6 0x25e0d78681065e 0xa34197868100f9))))) (q (q (q (q (w 0x24ec12e8a5480fb 0xadc53386570fea 0x2fac28a80b30efa 0x2bb40bb83410d02) (w 0x25c49c8375033a 0x1b8c197807d06da 0x1c32069c8bd1126 0x195c4a287f508a6)) (q (w 0x34c493824f093e 0xdd40ce8aed02ee 0xcbc03e80971272 0x2242069c8930dc6) (w 0x32c0694105945e 0x67457681770682 0xdb404b893906ea 0x41425d889300fa))) (q (q (w 0x802065c32f0dc6 0x2cc0358a8704c2 0x24ec266867117d6 0x32c24e81ef124e) (w 0xd040bb819d15da 0x2a241b683751092 0x1b8c04b807d1272 0x25e4498681065e)) (q (w 0xd04065caed17c1 0xd5c53084d302ee 0x694424809703ca 0x224c5238a210672) (w 0x298437a886a81a7 0xc241ab8177033a 0x2514331832d1092 0x25c0f280d3094e)))) (q (q (q (w 0xa341ea83fe820b 0x10541ef41398656 0x224c0698735020a 0x2642bb893c81a7) (w 0x416184831f0f86 0x6be0be834d038d 0x2bb443584cb0d3a 0x10a40478800844f)) (q (w 0x191c55a818101ee 0x10c1a083130196 0x34241b58a93127a 0x3540d285771362) (w 0x2bb41138849088e 0x29fc08284b710d6 0x224c0358a870b5e 0xa341ab82a5127e))) (q (q (w 0x132c37389450cc6 0x25c0f2849d124e 0x10e06986eb1272 0x75c2d182c70429) (w 0xa34021893b01b6 0x23e39a805a8087 0x16a065c85b00b5 0xb8441a40d3865e)) (q (w 0x3de01881e501b7 0x170c39a81dd0565 0x74237410586a6 0x14ac2c5838e844f) (w 0x211c2658c10858f 0xcc626689368607 0x14e2181c30309a6 0xb844af43398062))))))) (q (q (q (q (q (q (w 0xe3e1a9874886ff 0x9a1e2c3f91629 0x11d21e6c001112a 0x4e451043d581fe) (w 0xb7436c88bf0bd2 0x1a744c48abf0fce 0x255449480fb0a0a 0x22ea09cc93910da)) (q (w 0x211c16e832d1442 0x1a740e384d30996 0x9c49b43f982fe 0x277c4e7441d928e) (w 0x261443588690fc6 0x4e4576841d07f2 0xcbc03e83748273 0x170c1a0813887f3))) (q (q (w 0x1b9c1fc8bc700ea 0x20945c088128273 0xfe420e8139139a 0x1284247849b0b56) (w 0x2f1c34880750b86 0x126c27140758dce 0x540058c4f1432 0x2cea03ac67b00ea)) (q (w 0x132c27c811b8236 0x9c22681398cda 0x25444a180f50002 0x108641884a1091e) (w 0x111e22680f50271 0x24ca234c48f1285 0x16c03a84210936 0x132c2334075894e)))) (q (q (q (w 0x1d425386608843 0x12bc130824288df 0xbec12483cf150e 0xa34062837306ea) (w 0x1d2121c5ab0dce 0x1d6237824309ee 0xf72121c26103f9 0xf3c0ad424989f2)) (q (w 0x56e146862f083e 0xc3412b803316c9 0x2e406381c7062e 0x1a741bd88431926) (w 0x19cc27c82490e12 0x9c17dc4cb089a 0x123c4e988250962 0xc348849b1046))) (q (q (w 0x5dc25382d3105a 0xc24099430d80ea 0x924336837b0166 0x194c01383178996) (w 0x209441184b113a6 0x16ac247849b159e 0x291a1e7c6e70d22 0x14142af886d0b86)) (q (w 0xf7644b8b3b05ba 0x75c36c85e907fd 0x2afc2af87e7051a 0x14141a6898905ba) (w 0x8f41ee84d90282 0x1a7415b82b50166 0x9941ff423d8cda 0x12c2af8a87106e))))) (q (q (q (q (w 0x212c26c8aaf05ba 0xcb419587350e42 0x3d444b823d06ca 0xf3c226866d062e) (w 0x19ec64684a102ee 0x10742d58acf0ca6 0x8f623886e70936 0xc0c1bd86351925)) (q (w 0x11c420e8309065a 0x75c570430389f2 0x146218bc66b1256 0x1e0408e81650126) (w 0x1fa43f387130e36 0x21a43ff834d132a 0x24e0bb81990352 0x266c2e2815b15c1))) (q (q (w 0xc5c049884709a6 0xc0c15b82b50166 0x8f449480f509f2 0x12840bb83cf0d3a) (w 0x2b3c329867b191a 0x1b9c24d841d0b56 0x18e40e3409388e2 0xd0411ec4f91926)) (q (w 0xdb425d80f51252 0xcbc03e8a4d0002 0x2b3c32680930a4a 0x1b9c2d5849b0942) (w 0xc340bb805b079e 0x4a2049c4a700ea 0x52c2f48715085a 0x10c438c862d0e56)))) (q (q (q (w 0x269c3ed84510852 0x2a7c27a84fd155a 0x207c1848af50d66 0x2f4266869d0cda) (w 0x212420e8801148e 0x664200826b0b86 0x24fc449817702ba 0x4a61468927120a)) (q (w 0xbf41f182690c01 0xadc0a981b109de 0xcbc30885db148e 0x4a4576881f083a) (w 0x22f40ad82eb0b8a 0x249c49c865305ba 0x123c24d84a1159e 0x32341e780930b56))) (q (q (w 0x1b9c186805b0cf6 0x24e03a8177094e 0x24cc000844712f5 0x20c425089510936) (w 0x24c23484a70126 0xc400089328253 0x4a416a89788297 0x56e170883082a7)) (q (w 0x9a609489790946 0xbae68783fd07a9 0x52c4bd8b8110ed 0xacc0ea82ea85fb) (w 0xc7c25c82fc85d7 0x20dc53f802b0132 0x45416f88c9060e 0x9a40a9805b025e)))))) (q (q (q (q (q (w 0x250c05785730296 0x25e40ad812912f2 0x56c4bc402b8252 0xac499849d0252) (w 0x25e4248815a8057 0x20da015c02b0252 0xea4423409980d6 0x57c22741539092)) (q (w 0xfac28a83f10826 0x269c34e84ff16da 0x8e43e487810f7e 0x1a4c3e089970526) (w 0x10720adc4cb0cce 0x32aa07bc94701ee 0x79441a415f8cce 0xa4c1f8841284d3))) (q (q (w 0xeac4cb89a70f02 0xc3c3e087bf0f92 0x198c3e186930636 0x1bca149c4d30d3a) (w 0x134c42341db83b6 0x16bc08942fd8996 0xc0e29e893c8227 0x462183c3391275)) (q (w 0x269c0dd4119899e 0xc5e37385fe861b 0x2ba219cc6df159d 0x25520dbc52b036e) (w 0x449c43658942 0xf3e4d985148757 0x26221eacad308f9 0x1a7402384cb04e2)))) (q (q (q (w 0x4424404789f2 0xcc1734271908e 0x13e459381bb1312 0xf76336888885cf) (w 0xf8e336866b1255 0x14ba1f5cacf00b5 0x10821f8c68b0b26 0x4013866d089a)) (q (w 0x7d413b820c87ff 0x16c0708c5a8827 0x27dc26189cc883f 0x17a41c486d10fc2) (w 0x1abc4148cc71972 0x1a442e285c70d62 0xb9a218c69d09f2 0x280c1df8463003a))) (q (q (w 0x1f443eb8993134e 0x132c1ee86b305cf 0x126c411844d0cda 0x10c4223c69d09f2) (w 0x11be34889cc8863 0xc320cac33b0329 0x1adc1f087d10c0e 0x13e409484470862)) (q (w 0x19b4412830d8d3a 0x117c1cb841d0996 0x19b4173443188de 0x13e41ee844d0996) (w 0x53c253843085cf 0x25041ad84788863 0x132c336800309f2 0x10c440e814506b7))))) (q (q (q (q (w 0x129c2588835104a 0x5160a7846f08be 0x51440883151281 0x209441a866d0996) (w 0x53c253881d0962 0x123c237845f0862 0xeae1d58928828b 0x6ba218c2d711e1)) (q (w 0xb9c60341af89fe 0x2b3c1dc44478996 0x10921dcc68b0dbe 0x123c41244258dbe) (w 0x166440e83b908f3 0xc3440e43b9894e 0xee441a84cb0cda 0x129c23c814f094e))) (q (q (w 0xca20a7c4a71396 0xc362658afd0612 0x5160a281f9029d 0x2a7a0a7c6711141) (w 0x2ed205ec4d9017a 0xd1411e41f9862a 0xb7445f43298322 0x11e600985228773)) (q (w 0x11e2194c0f50651 0x151c0a24479802e 0x23b400088ee895f 0x1a2c0db8ace8973) (w 0x5120dbc58d00b6 0x81c0a244c385b2 0x7dc23a42078942 0x80402480e301a2)))) (q (q (q (w 0x104c39a8b8b025e 0x9dc0f14413825e 0x15a42a48b8b0336 0xcb41b58a9304be) (w 0x171c05e884b0282 0x11341f889510a5a 0x21b41a9821b0d3a 0xeac49480651702)) (q (w 0x11c40a2849b0b32 0x506103805b0d16 0x1ad4425830902d9 0x1da42e28997017a) (w 0xeec23a847b1972 0x60c17881ff073a 0x5044a4852b036e 0x113407a83f10cf6))) (q (q (w 0x5142cc869d0cda 0x81c494806500b6 0x506238849b0756 0xeac4a481b70771) (w 0x60e23881450936 0x66e63583d90279 0xd8c381865516d1 0xfc53b8049055e)) (q (w 0xee418982f303ee 0x60c2e380bd1096 0x2e0443681410e6a 0x11342cc8acf0d3a) (w 0x126c49483ab00ca 0x19ec0a2868b08e2 0x81c1f88951025e 0x123c49c406580b6)))))))) (q (q (q (q (q (q (w 0x2b2c046406580ca 0x16c10386e90cf6 0x2e142ad406580ca 0x11d411282770cb6) (w 0x3840b682010266 0x104c0ea812f065a 0x1a2c33d83f10b36 0x13cc2608cc28267)) (q (w 0x4a426189c48283 0x123c59741838d22 0x4ec23441e3828a 0x107209dc1830002) (w 0x4ec09c8201891e 0x1a5c032818308be 0x123c47780f50d22 0x4e60a281290986))) (q (q (w 0x214424d8047108d 0x9dc0cd8316808f 0x29dc02c83b10ad6 0x4cc4c180bf03ee) (w 0x180c33d832d02da 0x1a2c02d8acf0272 0x17bc19f41338b36 0x266c4f283470696)) (q (w 0x50426983e3047a 0x4cc023849b030e 0x6dc27c869d0de2 0x3d4257859b159e) (w 0x16c0a280030d16 0x4e435686030a1a 0x74419b404780ca 0x1a4145819f070e)))) (q (q (q (w 0x146c40084290aa2 0x1f644358781121a 0x21246038187035e 0x4bc0a2848f1276) (w 0x1bc434e81b7008e 0x166c345805b159e 0x4e430180650a1a 0x4ee03282fd0d5a)) (q (w 0x143409d81330de1 0x16c567849b00ca 0x1ab40db859b0d16 0x11c0f181390c06) (w 0x126c2478926808f 0x4ee2cd81e28267 0x4ec2478339084d 0x804000868b00b6))) (q (q (w 0x4ee0a2804708be 0x151a0c1c49b126d 0x60c19489c5072e 0x514348813b0266) (w 0x109209dc04700ca 0x16c1cb86df0822 0x2ba20c1c13b0976 0x1b32098c1310796)) (q (w 0x15ac32a846b07b6 0x29dc1d881d10ada 0x260c23a81f7007e 0x123c138833b0722) (w 0x4e4301867b0d16 0x19409984cd0976 0x166c24d81310276 0x271201fc4af00b6))))) (q (q (q (q (w 0x60c01f800105b2 0x80201fc1450d22 0xb4c023803f0936 0xa2c62a403f828a) (w 0x3cc4d48c00808f 0x4c6169882480cb 0x41e4c989a7020d 0x1eac3e8842f07cd)) (q (w 0x17ac2e38575034e 0xe9a09cc69d0a4e 0x4e4267850f08b6 0x15d429380f30836) (w 0xf7209cc5c70d3a 0x1a74265844d022e 0x4e62f58138822f 0x4ee22684cb08c5))) (q (q (w 0x3ca0a2c32d00b5 0xd445b44183952a 0xf720cdc32d053a 0x26a460341b78166) (w 0x279209cc66b0272 0x61c1c141e38c72 0x16a100c4f901ea 0x1f7c02d42079226)) (q (w 0x132c0ad87c2844b 0x8f62278a3c82b7 0x14d212fc5950ff5 0x16a138c5cb08ae) (w 0x35402d40e181c2 0xa7e14f805a81ab 0xa607989a90051 0xd042e18ac11505)))) (q (q (q (w 0x3ce4d38993111e 0x10341ef81f50249 0xb5453b882300b6 0x223c180830305c2) (w 0x7bc2388001051a 0xb5402d82e11046 0x29dc18141258002 0x11c41a083631952)) (q (w 0x48454687fe83df 0xbac423840d03de 0x29b443484e1032a 0x1f244c989a70f02) (w 0x24ac27c82790f7e 0x43c04c832f0756 0xb5416f805b0aaa 0x180c44784710d5a))) (q (q (w 0x43e00082e11046 0x19b43b287db15bd 0x48438c814c8243 0x74402d412189b2) (w 0x65615a805a829b 0x16a0e8c2b900b5 0xc7c02d41ef856e 0xad6195805a855f)) (q (w 0x16a06ec0dd00b5 0xacc02d42b78576 0x37e06f805a8567 0x16a067c0cf00b5) (w 0x34402d40cd819a 0x36606c805a81a3 0x16a071c0e300b5 0x1a1c02d42b98d02)))))) (q (q (q (q (q (w 0xbc6342805a8577 0x16a0eac1d500b5 0xc9402d429d853a 0x75e0eb805a8603) (w 0x16a0eec1dd00b5 0xac402d41df83be 0xc0e53f805a8563 0x16a189cb6f00b5)) (q (w 0x214c02d4317905e 0xc965c5805a863f 0x16a194cb3d00b5 0x245c02d432b97ba) (w 0xcbe442805a865b 0x16a19bc39900b5 0x9ac02d433b98ba 0xd46405805a84d7))) (q (q (w 0x16a1c1c4b500b5 0x293402d439791f2 0xe9e206805a8733 0x16a151c2a300b5) (w 0x286c02d43b99362 0xf6e5fd805a8777 0x16a1f2c3e500b5 0x7ec02d436186c2)) (q (w 0xdf61be805a83f7 0x16a1f3c95b00b5 0xa9455043f1906e 0x10365a4805a854b) (w 0x16a208c51d00b5 0x9bc02d43b7876e 0xbe617c805a84df 0x16a0b6c16d00b5)))) (q (q (q (w 0x56402d43a5874a 0xe461c8805a82b3 0x16a172c2e500b5 0x93c02d41ff83fe) (w 0x104e211805a849f 0x16a0e5c1cb00b5 0x61402d44018802 0x186030805a830b)) (q (w 0x16a1cac39500b5 0xddc02d441b8a02 0x108e28b805a86ef 0x16a17fc2ff00b5) (w 0xbcc02d40b18162 0x109626d805a85e7 0x16a227c55900b5 0xbac02d44578de6))) (q (q (w 0x216042805a85d7 0x16a1fcc3f900b5 0x10c02d4097812e 0x19e033805a8087) (w 0x16a1c3c38700b5 0x76c02d4105820a 0x1f603e805a83b7 0x16a089c11300b5)) (q (w 0xb1c02d40998132 0xc36186805a858f 0x16a19cc33900b5 0xfc496405b8336) (w 0x8c4a2419b926a 0x116e17088248047 0xd629385eb0069 0x11a617084a31049))))) (q (q (q (q (w 0x116c4a182d50085 0xc0415b447b917a 0xca42a242b7853a 0x10a421985f6895f) (w 0x130616d88f2896b 0x23ea261c2e101f9 0xb8441144cf8056 0x24cc481855289b7)) (q (w 0x3cc3df44e1914a 0x1b8c092811306da 0x1ffc27d809909c2 0x223c0ce81ad10d2) (w 0x24d41b0892901a6 0x104c19740f3894e 0x34c36f85b107d6 0x4940878934824b))) (q (q (w 0x208a1b0c9271266 0x4a449a82e101e6 0x180c14686e307f2 0x3ce493888f06c2) (w 0xb842af88230922 0x223c02b892b04ba 0x12ec0c2425d81a6 0x85427f851515ca)) (q (w 0x1ac52f83df10d2 0x208c20085af02ee 0xb7c2af807d07f2 0xae41ab888f05c2) (w 0x1f243c086e301a6 0x43c499407d84ba 0x1244493410f9392 0x34c02b410f821e)))) (q (q (q (w 0x9e000802680af 0x215a0c2c2e111f9 0x2e04013415382a6 0xd86021894284bb) (w 0x132c1b6c4691271 0xf1e1e3839a87d7 0x7ba09cc4cb0271 0xb6c52a4401853e)) (q (w 0xb7c04c88bc8827 0x104c4778a551126 0x11a617089448827 0x2821cac1a10729) (w 0xdd458f440b8816 0x5c418b44e182ee 0xb4c4e641718d82 0x2442277c45f09c7))) (w 0x2402279c993134e 0x27bc49d1772 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,67),(2,1823994134176776196),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1459212463857246217),(15,1040433780048076967),(16,6235476935654773530676),(17,1117010365936238677),(19,8322211925),(20,37783101291041914310008861),(21,16107708528),(22,1035953269896061033),(24,139102516093015),(26,886463599752063460756744224846),(28,689133765309743120),(31,2040039),(32,881516070503235683983752314957),(33,72845676707532602547552308),(34,9150346227178059522133),(35,9445602263832808628369),(36,74357793388417197140197542),(39,5903674260050381250695),(43,9335137994714264125492),(45,9224241334397867106356),(46,7674638256169058181253),(48,1044961021926613044),(50,4612194981816908365884),(51,64684652508751575856627764),(54,8855473088856117289024),(57,29319919527918514005606420),(58,136902150979696),(62,76473450376138055299530804),(64,1153054011261837488),(65,12987016787982039588881),(66,8701708381787453740757421566631988),(69,6862963503626974257287),(70,1843368),(71,869298643609600052),(73,136905372475504),(75,76473450385145256701771828),(76,8449478073406662582324),(85,12886237208),(86,17614360247762339142214889415664353284),(87,66527433515093),(88,959348643239198744),(90,14942245541958624911366),(93,954848886466486293),(94,37783433354946641343520793),(95,80273342496881),(96,124825649627337670324174911),(98,127556302217379),(100,15717068780756244143063044),(101,1031430430090666036),(102,84122639949876),(103,86321663205428),(104,117107988783156),(105,139101174472756),(106,86321931657268),(107,689132662241525788),(108,84122639835188),(109,138548666663033),(110,117108257234996),(111,86321663090740),(112,117108525670452),(113,117107988668468),(116,1787965337627713540),(117,1062184593820167800035664404501),(119,76473561187221734990135458),(121,76472454251958078204969012),(123,138552827412601),(126,105563317805080),(128,9335174030108284944436),(130,69218124476426572079988788),(131,124826203034163481707995218),(134,9335137996365948010660),(135,9335133481768787845204),(136,77379554359460933129224351),(137,8892199933375184838708),(139,37783101291041913840508953),(140,309518561313305554164122075180),(141,2352999702804366486664462070915094),(143,8855473066865884733464),(144,37782068079683264107937804),(146,9335174029558597099572),(147,136904633532440),(148,16711688304),(151,1966243),(152,117657945423925),(153,16710811732),(154,968376734893375635),(155,10939588632),(156,2535581006945672002919285360599106),(157,102763306875732796166021188),(158,574473094822490829554969542788),(159,4612194981816908103740),(160,3579078225696647258134),(161,1032479775164267866584403681309),(162,106115556941876),(163,3689691126248151072774),(165,1139542655241158743),(166,95119098552372),(167,30528956037004784692338713),(168,8560081976655523029127),(169,9150598488138068492316),(172,76473007564137370592018456),(173,37783396443450692686331935),(175,36573843403010710727557149),(177,89620130594868),(179,8486529178192438960152),(180,74959304463342710789693456),(182,1098981673708707892),(184,42041724011790268927789950927698673716),(193,37783101291041914310328400),(194,136352327270425),(202,1098981675118133300),(205,116556286443604),(209,136352327729177),(211,14020088513050473963612),(215,549492487027417117),(217,1032479776160504647003449081901),(218,144296673199048180279921125094338419023878),(219,5497692746047784935509),(220,131957302001805),(221,1720443784515035223),(224,933444573017660715312148398109),(225,76473708409852867841654809),(227,4501442454832206561312),(228,9003096605238333579428),(229,77380587498725151291490356),(230,287236245327382478658266857508),(231,10773132750418941878276),(232,1098976176620339252),(234,92919806599220),(235,125905424130100),(237,846771847970201652),(238,125905692565556),(239,125905155432500),(240,4612194981816908365865),(241,4058720597063177494560),(242,16912687228),(244,12986944728737727643665),(246,4501501007125659033647),(247,1098981675118002228),(248,15089819494548301324294),(252,4612077878328575631385),(253,68916889154713392757547060),(254,126455515504774),(255,1044961022799028276),(256,4058720595963329880089),(258,1540284404713824287),(259,1098981675117879348),(263,4317033562539668766752),(268,500914421684389411279827512961182669799440),(270,487302628465918862921509093492559708536876),(272,2251609936497299083896645445173292),(273,9445602263833949544608),(274,103365099290645),(275,262470492258846274375257702421),(276,136347294294101),(277,8855464061865653248028),(278,102266259734690),(280,111234310031324049505558573),(282,106393368044172988272779293),(283,117659019452502),(285,725165861937610782),(286,4649875532691273095368191056345694518378856474),(289,126456656355462),(292,4612122915425703165972),(293,130302598029444),(294,3557105689),(295,959370086669557812),(296,9334921798841399500947),(297,13208337187768711503919),(300,132506520756388),(302,5839167519),(303,1085498367583903910),(308,16912449560),(309,9445602249538486280244),(311,6420205617060791918644),(312,7464808182514804135206361469042733),(313,9445746381770133381279),(314,123615026459538941398024208),(316,206716307120229),(318,869296994543485073),(323,8486529200182671515712),(324,1085473625552068770),(329,170161290184098417419432903223329142767645),(330,8264902537481343279200),(331,462804790350093481308189430282135533568004),(334,12550823988),(335,12013690932),(337,8117436673482284015668),(338,702645110458195989),(339,115759259378045464332656664),(340,37782510945686461540909076),(341,8855464099249048592480),(342,126455515504777),(343,106115557187636),(344,103914923008052),(345,103365100077108),(346,106115557072948),(347,9002853371271070253108),(348,16980549684),(349,16443416628),(350,4612231017761356972126),(351,136352327082009),(353,520010609654045720836650860347833543065631),(354,562167241815565688842840129648422380388434),(355,1085494519158644788),(356,8276163990502839726534314276036674),(357,1085494519158989007),(360,32945590051500394952376348),(370,1139536062601035828),(371,14056981996249016885333),(372,9150242659781671559209),(373,594269556464515905282519498804),(374,9039760383413524357277),(376,16443547700),(377,1080950232232017972),(378,131951596798017),(380,1139500876215558196),(381,309517049934625066598818816032),(382,954848891298914397),(383,1130528863346294836),(384,103916399468596),(385,8560158540048412770356),(386,72845344589573134576918664),(387,1139536064412590180),(389,871611341558262914637088686096),(390,1032479775533247790653549084724),(393,103363288014900),(395,1139514621251829812),(398,262462633392378466706752110620),(399,77378373754321719448969268),(400,1585329197751197713),(401,33854018585804027250196524),(402,124807187562548),(403,4990069521537040652818874308886696),(404,124805576818740),(405,968361341596360756),(406,9003038032051945406516),(407,77380587620358628872519732),(408,9298113844446847803421),(409,15385147574503101579341),(410,12987016787980898795549),(411,1031417233333706804),(412,9335174032859749425204),(413,77379074744064431091859472),(414,9113547359708362563741),(415,309519165997544756919495245870),(417,522478036491845691),(424,77380107761773794539503632),(426,12819210398),(428,4612122915425703477313),(429,4612122915425703436316),(430,720662262310944901),(431,6896281739058667973788143892611076),(432,64684652553787569915740212),(434,138555176222816),(438,117655865131094),(443,8855504620655411175476),(445,37783211944482009554321440),(446,44734867556757390949580852),(447,136354743484441),(448,887298196832829572),(449,1031427680103465012),(450,981902929958592674),(451,42705668583689964851082303422520688692),(455,7121303503895436451997),(456,139098758209588),(457,9298240007367680368812),(458,8892344059557907259444),(459,77378373745313420347080756),(460,9445872513898734166068),(461,1026937276964839556),(465,262470492332633250670230126598),(466,139102516387892),(467,689132665597231156),(468,123703179010133),(469,1139533865390080096),(473,1540295400501207062),(474,36876406926329292692013126),(475,58336906525573332853751860),(476,135802303709236),(477,1153060607525888052),(478,13208377720715449483311),(479,188022797295635),(482,115465624150917801633890374),(483,4888635188179928286629064565178500),(484,1139543212379906212),(486,53332153114677),(487,4058720597063177322528),(490,29319919527919614054105110),(491,15053020595190753755202),(493,604171564736004140367616573464),(494,4612194978517433884692),(495,1085473624411127961),(496,37783433305411993446514748),(497,125358553669749),(498,135802303840308),(499,8449478078354129362996),(500,25636356155),(501,7895769480027804713045),(502,37782769240641937435402317),(504,8449478073406662443060),(506,136350717378613),(508,77380587593311188155629620),(509,8486529181490973843486),(510,7121204408210355814535),(511,1531277205459083284),(512,1098981673104728116),(514,136350717378680),(515,86871619854359),(517,623993417067295968429570400392),(518,5608481308422950846488),(519,9445872508951536099516),(520,6936691930377273630772),(521,1031441972680376372),(522,1153027619224346784),(523,2150170653798176453410861072367660),(525,117108928356404),(526,138552828133500),(527,959372834509135924),(528,102763306875732796031778836),(529,117110606028852),(530,8449455543861774262324),(531,117660629778457),(533,5756068777312087449624),(534,25636487227),(536,123158187999273),(538,106389641527148872808505361),(543,1585320400517324825),(545,8892393620597372223599),(547,4612194980717128245333),(551,70126147015721899064049716),(553,9150611998933997396054),(554,1720443783642538031),(555,846766900167876660),(556,1139531116677685405),(557,117657945710678),(558,1720437186572705854),(560,720660063086346375),(562,1531274456545656852),(564,136353803845657),(565,131957436039345),(566,1139543210634780829),(567,16710795288),(570,131951194325124),(571,7896071221203576725568),(572,131956026753228),(573,7896075724803740975144),(575,74357129229057803179778183),(578,77379554359468629844836509),(597,1139533859148005463),(598,210015110414430),(599,73753035317174658703458356),(600,1139528367697231896),(601,74357940935341591244529842),(602,5030473384961714991453310915715153),(603,58337607564905675761115289),(604,1139528367697559616),(606,20771337592410081520240228793716146205),(608,125357211459684),(609,12886147193),(610,614066622385086949073238392952),(612,633883637647874614081497596063),(615,16107044928),(619,1139547059529613432),(621,116558434082900),(624,77378189223827284806606873),(625,8053751861),(627,864771401797632121),(629,7707625170970856638685789620125724),(630,12987070831176628543513),(631,14295171125),(633,1860047125552488470),(635,9150544407554111340664),(643,9150589481488032718968),(644,1612350795918647366),(645,12544308438262509371411),(649,15369674915),(655,8892199926227688104071),(658,139101174259764),(660,8486457129394494054484),(665,12987070831177568067609),(667,14130629346659406233622),(669,9150598488138068787264),(673,1062977070777794724),(683,138551351017497),(686,77380144848956314797605031),(687,1376296),(688,1711436585126035516),(690,9335137974922853712048),(693,1071984270166769830),(736,4422080338314117699579800034803847),(737,869299742987010207),(753,1080994217999302828),(754,1135039063399170220),(758,1080947480969355317),(779,9150287705672744869909),(800,9445602257235269116061),(815,299616552525263439123747962897),(820,1720443784716410942),(869,1153060608667254972),(892,1787965337157812228),(896,7674638256168789745806),(897,869296994543542434),(900,3579082729299630407712),(902,4624919275726429454689014100230176),(905,3547417),(909,3547423),(910,3252517),(913,14499618272979467206722),(914,1783483730447679532),(915,1819512527466643500),(923,3547447),(924,13208413748962578186278),(925,1616859344019447902),(927,3252549),(928,12986944728738130272273),(929,3252551),(931,3252585),(932,869298643609600157),(933,83569326497816),(935,14610298737421724516418),(936,13208413752811003355174),(939,277330608654923736974124138512),(942,309520071880230184809012576276),(943,12581242475301330321500),(944,2353039321721917269672125079879748),(947,32039854985043497655459884),(951,9445872513900143747292),(955,1026900988382969956),(960,3514721),(963,954843394345042004),(964,864771401797632064),(966,3416421),(967,3449189),(968,126455716831366),(969,1878069770868924493),(970,3383655),(972,3449191),(975,1134987379439861884),(976,2271904730338006202848682145497134),(978,13577600837514064363600),(983,3481969),(984,136349643374645),(986,15237560107816880586802),(989,684627416702812184),(990,1008886589873487968),(993,563016480854868028),(1001,116561118134297),(1002,105015844151461),(1016,40546159957512829663820024801894563925),(1017,1117012568181407864),(1021,1071984270166909094),(1034,2535563671855448907461402672087084),(1039,4612172460519766794272),(1052,14093875484396838723671),(1057,4612181467719021535264),(1070,711649014467035166),(1071,58337681405932862709162129),(1102,35062427820024499074736153),(1104,35062427860559644097486873),(1107,37783396443450693290524704),(1111,1116968032187777040),(1128,981897982155882520),(1140,720660063086346385),(1152,9150242661430939549736),(1158,12987016787981905371153),(1160,14094852763866106617878),(1164,77379554359460933263442077),(1168,1116972980930379896),(1169,71939646596761015184359593),(1170,869283245211238424),(1176,124826092403235885767188519),(1207,1035947774888738918),(1215,12618036870511105556559),(1219,210015110225951),(1220,1540282755446382614),(1221,13208337187768711651407),(1222,210013029818430),(1225,3383639),(1226,210015110307871),(1227,3416445),(1229,309521886338974382107604516896),(1230,37783433323428041827393568),(1235,3383679),(1237,4612208486567536721951),(1239,1071984270166999255),(1247,13208364209916567396422),(1251,136349710483540),(1252,10268639316),(1254,8053751832),(1256,10268639328),(1257,8053850136),(1260,869283249036443676),(1261,136902083084312),(1263,3449175),(1266,4501501003276764282912),(1267,36876406926330942429200416),(1271,123155570753620),(1275,3416405),(1278,105563384610880),(1279,29319919527919614859722784),(1280,15790975944126792171580),(1281,3449173),(1286,210015110414398),(1289,1720443783642538049),(1299,36876406948852789460844624),(1302,9150274193224595308596),(1304,1153060608666992819),(1306,40546159957512829663711936759556907028),(1309,8855126288044705611828),(1310,262470492037476332793191841836),(1320,107598678058758090038738980),(1321,36574286156395326885986336),(1322,10268639318),(1324,8855464059666629992472),(1325,9297843613625530097688),(1329,8892375584755768656008),(1336,210013029646387),(1339,127005405552775),(1342,72846562326919316090921136),(1347,1085473624411127944),(1351,1711436585662906428),(1365,4612208487667383910460),(1366,309521886338924839761984585760),(1367,2352987320683521356116354364768264),(1368,67705712652168438530211936),(1370,563003285909930015),(1375,3514711),(1384,309521886338924840862301519904),(1387,711654512695975969),(1389,37783101313563761341874224),(1395,37783211890433315192709149),(1398,117658348167263),(1407,4612068869479717904409),(1408,14020088509750529646652),(1412,4612068869479717904404),(1415,131954281152537),(1418,1720442135448969310),(1419,262472003526792244406432153644),(1420,1139547611433074881),(1421,1878051627853185044),(1427,1540284404713824326),(1430,12544348966810663755796),(1431,117659019165721),(1437,35062317171089103640510484),(1440,136354542321688),(1443,33551491928950896100589612),(1446,1121520015158804504),(1448,1843241),(1459,9150301217023463555192),(1462,563016480854884414),(1464,136349642727448),(1466,138552693170293),(1468,1080990368634101844),(1469,1035945576267300947),(1471,136353669611561),(1472,68725315903519),(1474,9076843046387410083975),(1475,74357830281905344559308966),(1479,9445818464106740195504),(1481,37783211899442163177742365),(1487,13208364209916567396390),(1488,117658348609669),(1490,16644571177),(1497,4612077878328240087060),(1498,4612077878328240087065),(1500,136349643374633),(1501,1376377),(1509,125355601207437),(1513,210013231210558),(1519,9150454357554480742416),(1520,4612122919274463871008),(1524,1585320401255964704),(1527,1026918033095172228),(1530,210014103674911),(1534,12987070831176964505632),(1536,1711436585461653564),(1537,14020088509750529450013),(1538,614081130122138649675026276472),(1539,1711436585461653596),(1540,9150553421901131186296),(1551,8892375587506359509128),(1563,940872213290279995358088757317),(1565,1860038328989687830),(1569,14610298741271156064322),(1572,12987070831177568526368),(1573,12986944723789791100945),(1586,74357498236005667501834374),(1587,287231409033736142291944603668),(1590,12544348966810663755801),(1592,12544240884268098854917),(1593,1589839396059619429),(1604,15680241429891399876688),(1609,29319919527919614859411478),(1610,107603142224867673034735684),(1614,1860053722622255186),(1616,111225344855152483302244369),(1620,1720437186975481918),(1627,2535588431865492539136796390588438),(1632,107598678099293235598630948),(1651,12544222866020157857817),(1668,761196308224721044),(1670,3579082729299630088221),(1671,7121204408210355830932),(1674,62871263855893024783581320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127403183f500c1 0x140624e87b087eb 0x140406883370809 0x12741e883f509ee) (w 0x144c1f8840481a3 0x20cc0d180d1093a 0x17ac48840d1893a 0xcde4c989a709f2)) (q (w 0x269c4c984f91221 0xa4e27c829287e3 0x9a0fcc1f9004d 0x1aa402d435b86b6) (w 0x18dc64a86cc87eb 0x128441944058d36 0x2094258803109ef 0x12c617084890946))) (q (q (w 0x122425884a109ad 0xfc4b744b1892a 0x2cbc41245018fe6 0x2ec15288228a0b) (w 0xa9617089348177 0x7ba23dc47b1289 0xa7c287c2b901a6 0x145e0ea82b28a27)) (q (w 0x147647782db1289 0x1422291c2d91049 0x6b438045098e76 0x14e62388a548a5f) (w 0x1644065801f089d 0xbf41988858803f 0x10cc0c4851a8197 0x148a227c7ff0663)))) (q (q (q (w 0x23ba291c69114aa 0x14f630185230126 0x14163488a550a09 0x109a0f1c1e318cd) (w 0x1a4452a8825024a 0x4c2092c5050a7a 0x494348813194aa 0x16041b08452824b)) (q (w 0x104c49d8a550d22 0x250c021823686c3 0x1f041f58997180e 0x295433283610d26) (w 0x249a021c4131276 0x10e02183eb893a 0x1f243c0823507d5 0x24ec33283610d26))) (q (q (w 0xb0a11aca550826 0x212417c81c5069a 0x1e34001886b046a 0x1a4c3df89a70f82) (w 0x104c49d866506c2 0x251c04b894314aa 0x19c40042358086 0x7ec25d85110866)) (q (w 0x1e0444980d5076e 0x19941b086930f92 0x250c52a84131276 0x8d40218947012e) (w 0x7ec04283ea83f7 0xd8434987c90a1a 0x2954209893b0cca 0x2140338aec810b))))) (q (q (q (q (w 0x294c26683ea80cf 0x19c40084330312 0x10c4a380971286 0x104c49d866506c2) (w 0xedc11b404394aa 0x2bb4021884901aa 0xdb452a8893010a 0x8542af404394aa)) (q (w 0x216144837280cf 0x7ba04bc1450565 0x157a0fdc6470cb6 0x9fc1ba41d783ae) (w 0x4dc44f42358dd6 0x25e06a8096846f 0x334161c29f03a1 0x76e15a81da85f3))) (q (q (w 0x21da1b0c6e307f1 0x144a1b6c855035e 0x77c22b43b7819a 0xd86292836083bf) (w 0x1f52021c4910085 0xf9c1ba836f053a 0x100204bc1a5012e 0xb943764375819a)) (q (w 0x170c25b885f0522 0x4ec01342e584d6 0xfe6073898887d7 0x5a20dbc1b70085) (w 0x92415481770312 0x95c11e41698996 0x8e41a481610832 0xdec4ce88790ef6)))) (q (q (q (w 0x71c4f28c9313fe 0x5dc0ce8c49103e 0x19b4265891f12e2 0x58627c869d089a) (w 0x106412b80ad0645 0xdec2e3823905ee 0x207c0e389e513fe 0x1a74226866d0996)) (q (w 0xa2c25b40ad89f2 0xe41c3423d85ca 0x9ac214823d11d2 0x52443c880d07c2) (w 0x584056817d0312 0x247c45689710a5a 0x30c27c869d0a1a 0x14ba01cc169016e))) (q (q (w 0x1a7427c83e10852 0x20345ef8089138e 0x23c15783090086 0x2de069897d115a) (w 0x271c11ec66d06f5 0x134c18480430312 0x34c4be814510ae 0x2d9c47440b7816e)) (q (w 0x2cc1ff8a2c8553 0x1b543f089f70552 0xdac34e81db0682 0x1b8c148897d096e) (w 0x9ac02184f9033a 0x127426b42a9915a 0x22b413582a90dda 0x2dc02184710a1a)))))) (q (q (q (q (q (w 0x10c00089c88553 0x15c430c856c85cb 0xa9c01e803b12d2 0x24844af86d50246) (w 0x76c0ee834116ce 0x1bb414484b706d6 0x108c127829d0446 0xacc0ce8115115a)) (q (w 0x13e428681fb0772 0xb944be869d0086 0xd260ce84c4807b 0x2ba081c10308c1) (w 0xe1e3bb87870b0a 0x13e45b643e18206 0xa7c16f83488803 0x12dc0a6855f03b6))) (q (q (w 0xf8412782b3037a 0x10c0ce855f17de 0xa3425b43e18566 0xacc0de814d05d6) (w 0x188430f853e884f 0x11d41c084b706de 0x40c17881dd020a 0x109c0fd819d07c2)) (q (w 0x24a2082c2b3037a 0xd0401680af0802 0xf0c1e8836b18ca 0x794178812317de) (w 0x108c1db837501fe 0x10c0ce8105001e 0x109c0fd83b90566 0x24a41498846801f)))) (q (q (q (w 0xbb401680af125e 0x188430d861f064e 0x79437682890c46 0x10c00183570572) (w 0x43a016c19d06de 0xcb414486ed0002 0xdbc021849d005a 0x77c2e184b7033a)) (q (w 0x7ec1dc800f03b6 0x3e15981bd084e 0x215c14482ff00b5 0x257c1b780390dda) (w 0x76c0ef85c3096e 0xacc0de8427033a 0x24d417281e50086 0xb60078953007a))) (q (q (w 0x5a401cc0c30159 0xbc442b895f0312 0x2d9c05183750822 0x79449a802d0692) (w 0xaa4172803d101a 0xc007897112a6 0x32c1be400f8086 0xb6494892b1266)) (q (w 0x3434267837d10dd 0x2bc155822b0196 0xb61ab802d089a 0x215c43c84cb1a19) (w 0xf6226802712a6 0x2b649484fb10d1 0x27240218031021d 0x4160f28043004e))))) (q (q (q (q (w 0x215434e84d306d9 0xf44e3416992a2 0xb20edc043094e 0x41435681db093a) (w 0xe0c5dd402d8086 0x1ea016c1db005a 0x945e58409008e 0xe5c10f82a302aa)) (q (w 0x69415980970446 0x9425386ec804b 0xe940874025805a 0x10c01680250002) (w 0x8e01189348003 0xbac000c4a30001 0x129c0074025811a 0x6ba000c001004a))) (q (q (w 0x1a7443c885709a6 0x24d40b0895e804b 0x944a9402d92a6 0x2bb406581c6808f) (w 0x2e044f7407b8d3a 0x14da046c04310da 0x21a44ca834d01f6 0x277c1fc8d08812f)) (q (w 0x1b545f087e302ee 0x276207dc4cb0d3a 0x29dc42e80a30072 0x21e4437804507f6) (w 0x5dc124800310e6 0x153419140398086 0x1c3411c82f70832 0x1c2401c834f005a)))) (q (q (q (w 0x5dc40f8843047a 0x132c07d834106d6 0x12740f38097089a 0xe0c28b83df051a) (w 0x10c2388aed0c06 0x4253800f011a 0x2bc0838322805b 0x95c3bc82f70832)) (q (w 0x8f438480250472 0x2f8440f88431892 0x132c2268177034a 0x1c9406186f88073) (w 0x95c17b82d10066 0x324c05285b50472 0x207c421823d0e12 0x132c2268be10492))) (q (q (w 0x2fbc5d0835c808b 0xa4414e8ad707ce 0x6f402184710512 0x52401980c88147) (w 0x262459380a5003a 0x277c1ff813b0d6e 0x1f843f189f7132e 0x28c1b583410daa)) (q (w 0x8a42658039008a 0x10c08a800306ae 0x7634e84a70c06 0x157c00e849d16fd) (w 0x23457682b3005a 0x11c400084a7001e 0x1f426b400f8086 0x3c0f28027093a))))))) (q (q (q (q (q (q (w 0x40218471094e 0x106c44740018946 0x212c0bd8802801f 0x66a00ecad710da) (w 0x269c35b8b150cc6 0x10d43bd8779132e 0x1ffc17e869d09f2 0xc24021849d108e)) (q (w 0x27bc06981e5028a 0xce2c380ae805b 0x157c01984a712a5 0x24942e183730e06) (w 0x212c26c89ab10da 0x5141848043022a 0x180c09782af056a 0x794251802d0cda))) (q (q (w 0x1ada01cc00101a6 0x116336869d05ce 0x10c01680390996 0x128c06981e50612) (w 0x2bb4555402d8002 0xe633684710996 0xe44258b9310d9 0x5f403d40a38cda)) (q (w 0x127403dc8470676 0xc7c1a080a3011a 0xb404881ad04d6 0x10c2388603025e) (w 0x34c0f281450612 0x1ea016c4a30002 0x2341a0849d08e2 0x10c007826b063e)))) (q (q (q (w 0x406981e5028a 0x1ee0d680910946 0xd0401c8b8110d9 0xc240b4829106e6) (w 0x406981e5028a 0x1ec0d6802d0946 0xe1c45640398086 0xf7c296803f0abe)) (q (w 0x6fc09b8163113e 0x13c1a880150016 0x1ec22f803904d6 0x10c08a8091035a) (w 0x2dc4a94039805a 0x133c2e18084809f 0xd5c057858502c6 0x157c06284c880f7))) (q (q (w 0x13c057807b0ae6 0xabc15a804300ea 0x67401684a30002 0xdcc13f802a80eb) (w 0x1d4007808f0b86 0xb400082b5033a 0xdec24e82fc80eb 0x79433181450612)) (q (w 0x794046804301a6 0xe403a801d01a6 0x11c00081450946 0x406981e5028a) (w 0x5a404980750946 0x7940a2802d00ea 0x76251800101a6 0x51418480a313dd))))) (q (q (q (q (w 0x21b41a680d303ca 0xb625180010086 0x128c301849f0dd9 0xe600080d3003a) (w 0x211c434869d035d 0xe417e804505fa 0x34c0f281450612 0xe6021802d0002)) (q (w 0xe40b486e70049 0x406981e5028a 0xe6016801d0946 0x79c3e88c3b012d) (w 0x39c34e83df0d6e 0x157c24e8d0905fa 0x1a4433186ed05be 0x11c40168aed0072))) (q (q (w 0x7940a283090086 0x741b484a301a6 0x248c496402d8002 0x11f42f4839d0a9a) (w 0x1f444c983f11312 0x39c3e186b70ae6 0xc2424e8d0f05fa 0xb415782b5028a)) (q (w 0x79433184f90d3a 0x2eec021800101a6 0xe4253804e8073 0xe600084a3005a) (w 0x82022c1d50429 0x112010c0af12e2 0xd9c0048bbb052a 0x2ac468740098ae6)))) (q (q (q (w 0x2bc0048bbb07fa 0x129c4a9849d1252 0x128c00e802d0072 0xf2000c0010086) (w 0xb7c5164009815e 0x57406a8009003b 0x7600e80008013 0x9c05783dd12a5)) (q (w 0x15f4253801d005b 0x128c02180010166 0x624124401d8abe 0x67428f880d0073) (w 0x264c102803d90f2 0x215c49083ff0eb6 0x35406c80b312a6 0x133c2538001019a))) (q (q (w 0x10c01384a306ae 0x1142bf80ae808b 0x11e00e855f0086 0x14a403e829303c9) (w 0x28b406b8929125e 0x7425384cf008e 0x374021800306ae 0x76251854b0002)) (q (w 0x32c2bb817d114d 0x24ac43480ad03ca 0x28b406b892901e6 0x37406a804308e2) (w 0x12dc25380990946 0x1ac2d78a630562 0xa3408a81370002 0x741ab84cf0226)))))) (q (q (q (q (q (w 0x845c083fa808f 0x12dc0238027008a 0xa342d78a630562 0xd5c25384cf0226) (w 0x1ac2a580010086 0x45409b801d0132 0x11e2bd80ae808b 0x8602184a70041)) (q (w 0x842ba84a712bd 0x7404c8043008e 0x860228115026e 0x129c51681c104f1) (w 0x24bc079892b03ca 0x264022802101ae 0x3742388003003a 0x10c08a81370002))) (q (q (w 0x20143bd8330803b 0x1334596828b13ee 0x7dc426894902a2 0x406a80b3003e) (w 0xc0c01383a9089a 0x10c019855f00aa 0x7c04c8956803f 0xac01985810abe)) (q (w 0x33406c812f08ea 0x10c2b9801d0002 0x147c01c8806803f 0xbf46868871033a) (w 0x354059894b109e 0x9c00e800101ba 0x8602183a9089a 0xe65dd81f707bd)))) (q (q (q (w 0x157a010c01f0042 0xac425b404580aa 0xa34089806b042a 0x217416f855f018a) (w 0x1ef400c82fd1a1a 0x3641d4801f0042 0x406680dd01aa 0x15cc0218027089a)) (q (w 0x10c0db80268033 0x343401e401f8002 0x2cc1ab801f099e 0x33406c8921089a) (w 0x35400c885709b2 0x274c02180270002 0x203200cc019022a 0x940bb81890a3e))) (q (q (w 0x2cc25189530492 0x248406a8857004e 0x2bc00080cd01b2 0xb200fc0430032) (w 0x2bc00f89790946 0x405980430032 0xcc4376833a8033 0x1a4c00487c90f02)) (q (w 0x10c30180d70b0e 0x740cd86630d5a 0x6406e892905fa 0x113a004c00101aa) (w 0x29dc495828b18e6 0xbf4004855f0132 0x3c1d380d701aa 0x24a400e819b125a))))) (q (q (q (q (w 0x2600080dd0032 0x128c004810f03c9 0x180c00080dd0032 0x2401c8a3a8013) (w 0x641d3819b125a 0x129c00e800101ba 0x26108855e8003 0x97a007ca870abd)) (q (w 0x61c55640198bf6 0xfc49e401d89a6 0x113418a8b08803f 0x1fac0c888028043) (w 0x6340c98826805b 0x2ac2cb80c48073 0xba42af403d846e 0x2ac16c88868087))) (q (q (w 0x70c2d680c4808f 0x129c01e8042809f 0xf623a81150002 0x157a021c24d0a49) (w 0xf43dd8043009e 0xf63cf804708ea 0x157a021c2d90f11 0x5401e40478b5e)) (q (w 0x13e1508250807b 0x9a016c0390059 0x924013403986b2 0x1d65da802680ab) (w 0x9a03dc66d0841 0x198c15e407d888e 0x23617884ae810b 0x6ca048c5f503d9)))) (q (q (q (w 0x16dc3d040938cca 0x2661bc8226812f 0x9a051c4f901d5 0x1b0c0b840a585f6) (w 0x2b631884048157 0x157a01ac5750069 0xa0c2af40b78502 0x316142855e8187)) (q (w 0x157a064c14d0abd 0xa2c2af40cd84ee 0x366146855e81af 0x157a06ec5a70abd) (w 0x168c2af40e78b62 0x3ce2c8855e81d7 0x157a07dc5a90abd 0x16742af41058b2e))) (q (q (w 0x43e147855e820f 0x157a089c2030abd 0x8242af412f84f6 0x1a6034855e826f) (w 0x157a035c06b0abd 0x1442af405f80be 0x16602c855e80a3 0x157a09dc1d50abd)) (q (w 0x7d42af414983e6 0x5460fb855e829b 0x157a0aac1d30abd 0x18c2af415d83b2) (w 0x586106855e80c7 0x157a0b1c20b0abd 0x427341698426 0xbc40eb854482e3)))))))) (q (q (q (q (q (q (q (w 0x11c0348c1e82f7 0x5c616a8170831b 0x24820c8c0eb02f5 0x10a0b8c171094e) (w 0x5c43dd80bf0252 0x1eec17080439242 0x142c00240bf82e2 0xfc0934005816a)) (q (w 0x314097822c816b 0x1f9c3ce83c4824f 0x28401b809c82e3 0x20d40188822806f) (w 0x3fe07f80be813b 0x64e1d881510ad5 0x67603387910011 0x10a062c0c500cd))) (q (q (w 0x5cc095812d0116 0x4478404382de 0x22e4a982db05aa 0xb64413412b894e) (w 0x94c20b416f8256 0x2d1c36989bf095a 0xf20b9c69d0a4e 0x19a01ec00b0022)) (q (w 0x52401d822d0192 0x4140a68b86834b 0x4c00b80be835b 0x139426e800d801a) (w 0x2ac207810c8027 0x1ab401e80eb03ae 0xf60d28160802f 0x19f42ef81550a81)))) (q (q (q (w 0x90412380668157 0x69623b88ec82ab 0xf4033805f017d 0x35413782b7025e) (w 0x75c17882f901d6 0x1e404384788367 0x58a03cc037013e 0x324062408783ce)) (q (w 0x21e0e28086813f 0x197417983af08fd 0x2fa062c1950566 0x2e00a800b0022) (w 0x27dc4cb8b0100f5 0x4bc03340118996 0x35c0348066802b 0x10ac32f87ea80f7))) (q (q (w 0xdcc0668484836f 0x61c19a41bd8356 0x70e0958826837f 0x2820e3c29d0329) (w 0x1de0cb80770186 0x414097814d02d1 0x4be17984248187 0x4ba0cbc29d0965)) (q (w 0x11443da412f828a 0x441441d38536 0x137c00641d591e6 0x3ec0ae806683b3) (w 0x3cc2a0415d80c6 0x23c426588fe83b7 0x296c41141dd91da 0x224027822c83bf))))) (q (q (q (q (w 0x7b624787b08113 0x301425a80770111 0x10cc40688af01ae 0x1de00581990852) (w 0x2fa044c53903d9 0xef410e41ed809e 0x7d6005822c83e7 0x19020fbc00b0b85)) (q (w 0x2c04742038016 0x8160058748811f 0xc5a088c00b0221 0x2c13e42098016) (w 0x83600583848417 0x2462108c00b10bd 0x2c13742138016 0x72e00581ca842b))) (q (q (w 0xe3a077c00b01dd 0x2c135421d8016 0x89e00583948447 0x10a02bc00b00ad) (w 0x2c0d940438016 0x6f600581bc8367 0xf2093c00b024d 0xd3443c400b8016)) (q (w 0x2dc0fb836e807b 0x1d6a115c2030332 0xc00286f903a6 0x5841568066800b) (w 0x8ac10e81bc83a7 0x18e455f897e837b 0x13e41cf850902e2 0xe7c28183b482e3)))) (q (q (q (w 0xfcc1f78760843b 0xe7c2818508845b 0xfdc11642378d3a 0x14ac34181da845b) (w 0x8ac066820483b7 0x2dc0fa42038406 0x10e0fb8042840b 0x1ec424e83cd1269)) (q (w 0x1ec211cc089128a 0x25f211cc23913a2 0x98c0ba423d8962 0x150405b85e48483) (w 0xb4c0e1424780ce 0x9360b788f08493 0x20b2098c0890261 0x9c4e64251894e))) (q (q (w 0xdea129c13105a6 0x95e26983190cde 0x208a014c4f90051 0x95c129425f894e) (w 0xa426742578262 0x95c0c3818b016a 0xa612981310472 0xb4c11c84a71021)) (q (w 0xa6124802904af 0x8e428684b106c9 0x9ae52a88248493 0x2eca137c4970471) (w 0x129c13788230176 0xc64044826b0472 0xa601482d30492 0x17ac4d380c10cd1)))))) (q (q (q (q (q (w 0xa601482568177 0x32060c125128d 0x16405f41258872 0x129c409406380c6) (w 0x2c5c1cf83b48493 0x1a7422684d5102a 0x265c603829684af 0x1f8421783a113ee)) (q (w 0x2e40638183076a 0xf7427c821d0376 0x132c226869d0bd6 0x13bc12f8251016a) (w 0x94c001808904d6 0x2e616981c30472 0x129c11c40c7899e 0x2e605c80c70bda))) (q (q (w 0x9245a686e90379 0x2e4271813104ba 0xa616982390052 0xb3c0148b510171) (w 0x44410d81d28053 0x195408640b984e6 0x111400640c78ede 0x4c625883aa8223)) (q (w 0x101a0c1c4a51045 0xe241f540b98172 0xb43eb818d1406 0xe40528a8f073a) (w 0x19cc00181c30996 0x4a440e8311105a 0x9c11c80290c06 0x224169826b09c6)))) (q (q (q (w 0x207417182390942 0x8e401486030252 0xf34095402985a6 0x224169826b0052) (w 0x1294014402d89c6 0xa616a802d0472 0xb62f784fd0da1 0x251a01cc4b1126d)) (q (w 0x33410240898962 0x4ae10587ea814b 0x7620ddc4ab12a9 0x41c3fd41bd89d2) (w 0x226044893883b3 0x3201cc0391251 0x110409242058102 0x2fc0298078824b))) (q (q (w 0x14e092820b00ba 0x29f203cc47b11dd 0x9c04e412581b2 0x7940188412813b) (w 0x27220f2c029090e 0x65a0f2c1e508be 0xb0c05f41978052 0x36e0f280da8417)) (q (w 0x116a10dc0cd03e9 0x79406d80310906 0x1b8407580c681b7 0x342063c02903ae) (w 0x36e24d802901b6 0xa406983e50671 0xa4209882483cb 0x3f607e8832843b))))) (q (q (q (q (w 0xf6a11cc3250a81 0xddc12383e5170a 0x3cc0ed817b0806 0x328409540f38a56) (w 0x55c19f826d025a 0x66425d84bf06e2 0x204427580e1028a 0xb437683e90682)) (q (w 0x13e4200829308aa 0x1a7400186ad0a1a 0x204c419882d06ae 0xa40008831130e) (w 0xec058820a805b 0x364030816100ce 0xa40eb82f101d6 0x1ab417880f28077))) (q (q (w 0xa401d81d701b6 0xa4c24a882680c3 0x209401d8061023e 0x75c20f88110906) (w 0x20cc16f82db0986 0xc06d849d105a 0xa420f403b8052 0xec17080d080c3)) (q (w 0x67201dc49b0052 0x20ca02fc0bf00be 0x124410e40d185b6 0x15c0ac40db81a2) (w 0x13c40ba40f38052 0x29c0d78ad11026 0x10ac13082630152 0x51404781d11022)))) (q (q (q (w 0x18c1ed829f0612 0x1ec033816100b2 0x1a740ef881d01b2 0x3cc1348b750922) (w 0x3ac0eb803b05e2 0x29e16f821d0052 0xa4412800111dd 0x4ae06d849101e7)) (q (w 0x14ac18482251469 0x6dc215811f155a 0x1a7455a88130406 0xbc413486ed03be) (w 0xec41186670a1a 0x3ec03d87eb0866 0x47e014883103ae 0x2fc0fa81490011))) (q (q (w 0xa7405581ff00c6 0x34c0ca8325053e 0x75c17880fb023e 0x207405380ab8052) (w 0x29e16f812b01b6 0x47e419800111f9 0x29e01480db014e 0xc9402280150411)) (q (w 0x3ac1e4810d00be 0xa40eb82f105f2 0xd6c0c58be0802b 0x9c26584f9068a) (w 0x8fc0aa823881b7 0xa40eb806705e2 0x4ae06d8934821b 0x4b6053803b05b6))))))) (q (q (q (q (q (q (w 0x43c3bc87410ff1 0x1ac4208067193a 0x15cc22681d70366 0x1a7427c8471034a) (w 0xec00088ed004e 0xe4a0aac2df0052 0x1ac0bd8541021a 0x1b4019852b03ae)) (q (w 0x6942b9815511f6 0xbc400088ed0972 0x1b6014803b08e2 0xc240a2842b06f5) (w 0x1ec033805907b6 0x207417881d701b2 0xa401d88230996 0x15cc04e866705be))) (q (q (w 0x55601d8823015e 0x55441880330155 0xec0368823103a 0x4b408f812d014e) (w 0x1b617080338052 0x5140b68313017d 0xa41fa40a78052 0x19c086821a8157)) (q (w 0x4bc0ca8059053a 0x3ec0eb82f1028a 0x2ac029411f8052 0xa40cc832b08b2) (w 0xacc19287f0825b 0x19c02c80a6825f 0x3ac0eb82f101b2 0x25e40d180a78052)))) (q (q (q (w 0xa4178812e82ab 0x4545dc8154825f 0x15a0aac06d0066 0x2a412040578052) (w 0x18c12181fd1812 0x141c295832900b2 0x28d4033816102ba 0xbc40eb80d904b2)) (q (w 0x25f42d0803b126a 0x1a745dc802900ae 0x25e402b897d004a 0x251416c88fd099a) (w 0x185c42b818700aa 0x24d4019811502aa 0x25f202ac06d0076 0x171418480d30ac2))) (q (q (w 0xe240bd8543064a 0x1dec4fb899719ce 0x1ec266880d121a 0xec49a811f10ae) (w 0xa407d81d70c06 0x15403680330346 0x15e1e0848080ab 0x7d2054c20f03c5)) (q (w 0x4d405f415583da 0x4545dc8054826b 0x2072019c06d0066 0x123c13584a701b6) (w 0x4a423780330d22 0xec3e940558066 0x3020abc12900db 0xcc0ab8027091e))))) (q (q (q (q (w 0xc040e3415780aa 0x28c50041598052 0x3d40978b3b0612 0x123c477869d09f2) (w 0x132c336859f03ae 0xb6416e802911ee 0x4ba036c12900da 0x1b40ab40a38612)) (q (w 0x133a036c0550066 0x374097415785b2 0x55a097c02903ae 0x97a02ac05500da) (w 0x232036c0330076 0x75c02c83cb05e6 0xefc0a3408d8052 0xccc4ef83a107d6))) (q (q (w 0x1f843f183b513ee 0x20e427c83dd0cda 0x9ac013844d0d3a 0x2d4348852d091e) (w 0x1b602a803300da 0x96c0fa414785b2 0x234033810d0012 0xa40eb82f102b2)) (q (w 0x23601380c08013 0x249c42380cb0401 0x75c0f2848f023e 0x180c01d8b7901ba) (w 0x23b416e8029007e 0x10cc00e40cb8076 0x1ec18488491002 0x1a74477812f023e)))) (q (q (q (w 0x3740eb8603022e 0x123c04684cb0cda 0x2bfc427410d8052 0x23d45bd8309028a) (w 0x132c34e810d025e 0xfc01d848f011a 0x1b402a81470196 0x1b416e80290066)) (q (w 0x15601d81828067 0x154036c2db1269 0x208c494800111da 0x15601480330076) (w 0x31c009843b002d 0xcc00a88270dc2 0xa40ca40138052 0x5e01481d0802b))) (q (q (w 0xaca063c02903dd 0xa407040cb8052 0x38e01480e281c3 0xae2086c029039d) (w 0xa415d41478052 0x5d601482f082bb 0x34a0bdc0290539 0xa404740d38052)) (q (w 0x60e0148208811f 0xcba0c5c0290655 0xa410341958052 0x68e0148398833b) (w 0x4020d7c0290775 0xa41ed41018052 0x73e01483e4838f 0x10320e8c02906f9)))))) (q (q (q (q (q (w 0xa418e41db8052 0x796014821483c7 0xe420b6c02902d9 0xa40e541ed8052) (w 0x7be01483a48397 0x108a0fec029049d 0xa405841ff8052 0x81e01484ea8163)) (q (w 0xb1a104c02906c1 0xa4149420b8052 0x33e01480ce841f 0x16a10ac0290619) (w 0xa4111405b8052 0x35601480d48447 0xbca0a2c0290289 0xa406f42258052))) (q (q (w 0x89e014822681bf 0x20ebc02903ad 0xa428740018052 0x7ee01481fa8473) (w 0x32209dc0290275 0xa417c40c98052 0x6ce01481b2847f 0x27a062c0290189)) (q (w 0xa4005409f8052 0x64601481908017 0x2542014c02903a9 0x9a401980130962) (w 0x2242498ba48027 0x15401380330002 0x4c019874b0026 0x54c010853a8027)))) (q (q (q (w 0x70c252848d043a 0x49c0bd80170166 0x8fc02f804500ce 0xec0ba80010366) (w 0x3ac0eb854b0066 0x209c24580d0802f 0x15400980170066 0x74c1328b8e8043)) (q (w 0x207437580d902c2 0x3ac0eb854b0042 0x1540098017104e 0xea427b40218066) (w 0x5c4138021104a 0x4e00980550066 0x400980330861 0x4c3a5801316a2))) (q (q (w 0xb6c4bc40138066 0x23ec0198951094a 0x4e00988310002 0x252c413803f0115) (w 0x9a200bc0130066 0x122400b40218962 0x15400b83a9043a 0x54c1c48ae6808b)) (q (w 0x19b401d81b30322 0x2d44252852b089a 0x154010848904d6 0x5c252801312d2) (w 0x11425288fd008a 0x2092010c0170002 0xfc41983a90912 0x4c02a80211056))))) (q (q (q (q (w 0xb6c47d4017802e 0xfc000802192f2 0x4c00b89671062 0x5ba00bc2e10027) (w 0x4a447840458066 0xcc00b8953008a 0x15616c8012808b 0x7d42eb81970a01)) (q (w 0xb2c34781ad0392 0x5d44b4852b0416 0x37c05f405f83ae 0x74c13281608113) (w 0x1052045c0d9024a 0x5840e9808b0a42 0x17c37580d90a96 0x75c075801711fa))) (q (q (w 0xb74022848b00aa 0x128429d40178026 0x5e4557405f8076 0x22e43c804b09b2) (w 0x54c30b8229089a 0x24d411380b900ce 0x128406c80a7128a 0x1bac08a81d701d6)) (q (w 0xb7401d84b1083a 0x5c170854b00be 0x17e009804500aa 0x2e647a803f0a75) (w 0x19c0a986170115 0x75c06c80a7044e 0x113433681150076 0x251407a82dd128a)))) (q (q (q (w 0x12c420e85a10252 0xb8401d819b0172 0x11402a801700be 0x4e00981570026) (w 0x209a00bc145018d 0x254a022c0330922 0xb840224055891e 0x70a022c03300aa)) (q (w 0x17e019805585c2 0x23c40fc80091095 0xcc49480130c06 0x4ba004c0dd0076) (w 0x212c26c80750612 0x17c4a98009023e 0x180c0e189391252 0xeac20e869d0026))) (q (q (w 0xb7401d80450066 0x1224004c0330386 0x208c00089fc8067 0x24d202fc03b008b) (w 0x135a045c03b0942 0x2512053c41d011a 0x11a410e401f803e 0xb6c1d4805e8173)) (q (w 0x1d202fc0b91682 0x1a740a984d90146 0x14ec05380fb023e 0x17c17082d90116) (w 0x75c301803b0172 0x2400984a116a2 0x10f408840098066 0xb6c13540138136))))))))) (q (q (q (q (q (q (q (q (w 0xee03688ec8067 0x7a202fc2d90309 0x2954419406d89fa 0x22e16c807585b6) (w 0x61404584911039 0xdaa045c51d0116 0x26e0a2819903ee 0x68c36686e30bc5)) (q (w 0x58a051c00901a6 0x1592053c0b70192 0x7da05bc0d301b2 0x4ec06540b98192) (w 0x2c4068c0bf018f 0x52400740b183fe 0x120c41140dd80b2 0x36404d40df8002))) (q (q (w 0x3ae11580c90dda 0xd4c0fb80c903a5 0x2fc07180c681f7 0x22c17080de817f) (w 0x3160e780c4818f 0x3aa06fc22501a1 0x342071c061028a 0x38400b40d183fe)) (q (w 0x7fc05f401782ba 0x3ae1708826817f 0x20c42f581d91055 0x4462f48001001e) (w 0x47e2f983a30e71 0x41c4d781db03f5 0x3e408f882b02a2 0x10408881e7059a)))) (q (q (q (w 0x29c44c685e90c6e 0x269c5fa8bd30daa 0x1cdc4fb878d0f2a 0x1a4c3e587c10f7e) (w 0xd5c01480030cce 0x5141a684ff105a 0x10600480011022 0x11b404081af11a1)) (q (w 0x29640b380d90dc6 0x20440f680630082 0xe6a020c0090002 0x174034818d060a) (w 0x10a406c83ad0fd6 0x29640b381770302 0x77c0ad8be1156a 0x4408804104d2))) (q (q (w 0xd3427f800308be 0x196c4d740418012 0x2cc13485e90472 0x2f841e7857302ce) (w 0x13340be815f00e6 0xd3427f80010082 0x27c04d40418012 0x18c37680d9008e)) (q (w 0x50a02ec18b0406 0x2832039cbe909ea 0x294c3b384290886 0x6343f5842b00da) (w 0x1cc0b9882b075a 0xe2406c80470b8a 0x269c3c088310d66 0x265c3c982150f2a))))) (q (q (q (q (w 0x1f240e0831b061e 0x1a4c3e187c10f7e 0xd5c01480030cce 0x4408869d105a) (w 0x544007406d8012 0x4d40fa400f80b2 0x7ec064813b035a 0x62039c68f0196)) (q (w 0x14c458d4019829a 0x20628a899b0ef6 0x27dc4cb8c3708c9 0x120408480e481f3) (w 0x191c32d8659033a 0xc6c03881208213 0x1fac625876700e3 0xc1a0836b033e))) (q (q (w 0x17a45068001105a 0x13d427e8109135e 0x204422f808109e2 0x59c1d6868f0ae6) (w 0x3e43f0877b0002 0xd5c014869d0166 0x7da040c0090cce 0x10ac1b58069013e)) (q (w 0x23c039808102ee 0x59c06c800f0032 0x174036857314b2 0x117c000826903be) (w 0x29c04d40198012 0x18543a8826d03ce 0x20c43f585eb0866 0x2ac104806300a6)))) (q (q (q (w 0x40cc818b08b2 0x14e00483570052 0x36405b804701f5 0x7cc4c5821880db) (w 0xef41188331085a 0x133403688310bd6 0x20ac29380531022 0x204c41683570052)) (q (w 0x1f043c680010082 0x1e043df89a70f2a 0x1a4c3e387af0f92 0x27a029c0090cce) (w 0x3c0fb80c9038e 0x34c0a38001016e 0x1e940b44081820e 0x41c0c981510bd2))) (q (q (w 0x18c3f5843301be 0x20c4069818b025a 0xdaa07dc0010102 0x67c06b807b0172) (w 0x3ec40884cd036e 0x14c08380811062 0x199c34987c70f5e 0x34c00080411026)) (q (w 0x2964040816680a7 0x104409801900a6 0x240458001018e 0x11b40d782048033) (w 0x5a2020c0d90dc6 0x37c0a880a70436 0x62c055804100c6 0x52020c10701a6)))))) (q (q (q (q (q (w 0x7dc06485dd1462 0x34c0a386e3016e 0x661708018802b 0x4f2029c0cf0111) (w 0x834006813b086e 0x11c23681af00ce 0x7b403180d90dc6 0x5340aa400d8012)) (q (w 0x5a4064813b02a2 0x674072407b80ce 0x40bd804f0472 0x1ea027c0d3028e) (w 0x64075407b820e 0x6616f808b0002 0x64040c2e101e5 0x7d200cc08b06ae))) (q (q (w 0x344064817b01ba 0x3840308145002e 0x132c2418934802f 0x5fc27f834d17c2) (w 0x21e2044c0011066 0x25f44a9808900ba 0x136026811c80bb 0x112400280e9101a)) (q (w 0x18a4393872518e2 0xd1c1a5871313ee 0x17142e985e90c7a 0x319c5f087850ef6) (w 0x247c299881f1086 0x257c335869d12e2 0x1600484d3030e 0x3c06e83c707a5)))) (q (q (q (w 0x3640038059075e 0x2f2055c009008e 0x2e62e883ed0c7a 0xeb44d7810900e5) (w 0x17d42f489690d1e 0x247c3b38a3d141a 0x14d2039c04712e2 0x1bc3c785c5021a)) (q (w 0x4843eb86290a4e 0xc3c60185e9012e 0x1d9c0398a0d042e 0x310c3ab871d00e2) (w 0x247c21480ab0172 0x257c335869d12e2 0x13c42698187004a 0x11c00284fd09ea))) (q (q (w 0x36442b89350c2e 0x24000883312f2 0x1cc017835e812f 0x1dec18d830f13ee) (w 0x2ff400e838b071a 0x1a744b88097113a 0x61c012895f0cd6 0x13f427a84f109a6)) (q (w 0x24d430b8047000a 0x20cc4bc80d910ae 0xb3204bc0090002 0x18fc51e876703d6) (w 0x300c621831b01d2 0x446388c6d06be 0x1cdc4fb89970f26 0x134c33587e90fc2))))) (q (q (q (q (w 0x339a05cc4fd09ea 0x19ac1c585d10ebe 0x1bc07440c789a6 0xc3c2a78121059a) (w 0x1d9c0398a0d0532 0xc2c21480710156 0x1624399877b09da 0x94335809701f2)) (q (w 0x2e427884d3030e 0x1c8c3ac8c430e8e 0x13d44af869d018e 0x185c023800509fa) (w 0x25e406c8857126a 0x247c4b880011066 0x3a408e40718012 0x1d5c04a806f0e22))) (q (q (w 0xc2400e81210022 0x13d427e8c4300e2 0x25c448f8047000a 0x61c4bc80d90cd6) (w 0x215c49a80c70c2e 0x257c00088330d3a 0x25f402e84830012 0x80c43c400592a6)) (q (w 0x1e0448640118112 0x88c0d3880d0fb2 0x4442b802509a6 0x257c00286030dda) (w 0x25f434e80011066 0x251416e800912a6 0x22c00080191066 0x360f7800c800b)))) (q (q (q (w 0x203406b81a9006d 0x20cc21f83210852 0x9540da40118002 0xb340b2845d1952) (w 0x1de439b871b134e 0x3b41a680110f0a 0x44198971123e 0x17ac6444011805e)) (q (w 0x14644b4877f0aea 0x4443c80770082 0x12ec36685c50372 0x51c0f7893512be) (w 0x34c0f680df12f2 0x46004869b0c76 0xf5c04d803d08b9 0x5ec064838b014a))) (q (q (w 0x269c11c80cb08c6 0x1de405981f113ee 0x4428a8c670ef6 0x44198971123e) (w 0x7bc4af89350ce2 0x7b406f802f12f2 0x24351863901a6 0x21e4096880c8023)) (q (w 0x4419817f031e 0x10c06480c4803b 0x13fc43c81990216 0x74008802589e2) (w 0x7b406f8007028e 0x2514006895301a6 0x4604580050032 0x10a440680d71a29))))))) (q (q (q (q (q (q (w 0x59421f832100fe 0x1fa43f3871b0f02 0x20cc076834d0daa 0x279c4b4402f8002) (w 0xbc43c80770082 0x1c4bc8901003a 0x254c06981ed01be 0x1c0088025001a)) (q (w 0x25144a9800d01be 0x7b406981470032 0xf3a006c0050116 0x9842f481cb0976) (w 0x11241aa81690c5a 0x1b8c06c804700d2 0x4605b8341002a 0x13a426f843d0b81))) (q (q (w 0x92c009401d837a 0x68c36582670d4e 0x1c028801d01de 0x34c0a380bf06aa) (w 0x5405b86e301b2 0x1c0a78934800f 0xd0443c81b109fe 0x257c05b80150412)) (q (w 0x215c000883312a6 0xd3445040078012 0x13fc24189350ce2 0x20cc4a9895f10f2) (w 0x4e00488570002 0x31c41af82c10099 0x84438989f7101a 0xd043c2877b0bde)))) (q (q (q (w 0x25c445085150152 0x19c40008833030e 0x5600484cd12be 0xd400ec07b12d1) (w 0x243462188af0e86 0x27dc3ca877b037e 0x257c4b8891f0eb6 0x2427e80011066)) (q (w 0xd4025801c804b 0x1de43898795023a 0x4419895f0f0a 0x15c033401d8012) (w 0x7dc0b58245039e 0x67c10884b50142 0x2434214880d115e 0x310c3a1801d0a36))) (q (q (w 0xd7c1c5844b01e2 0x946738c7108ce 0x20cc0c38971123e 0x13344af86710002) (w 0x5427e84f1014a 0x185c00480d3128a 0x4c2418935009e 0x25144a9800712f2)) (q (w 0x215c04580050002 0x20cc16e8019001a 0x1604580010032 0x148c0024007891e) (w 0x14094800711de 0x30409c8132801b 0x24ec348801f120a 0x24e40068009127e))))) (q (q (q (q (w 0x257a002c005000e 0x12e2003c0090982 0x14238893505b6 0xc424e8832801b) (w 0x141348027001a 0x141538a128027 0x24c08c8206802b 0x2443e08347132e)) (q (w 0x1a4c5b6820f010a 0x13e447b88fd050e 0x149c2a58003000a 0x54004866b0d3a) (w 0x4e02f80070026 0x60c0fa817b03f9 0x1ac08280c3013e 0x14009803112d2))) (q (q (w 0x9a400680311066 0x25e2006c005004e 0x14134800d0296 0x48c09d80fe801b) (w 0x35411d81e50206 0xb04649401580d6 0x157200cc4f917c2 0x43c22481690816)) (q (w 0x640bb81890ff2 0x30c43180151082 0x41c035844d04ba 0xb6c47a88ed03ba) (w 0x5600486ad000a 0x5447e80db0335 0x1ab43778005093a 0x4c00680fd0042)))) (q (q (q (w 0x234237400d80be 0x4e0028471001a 0x155c58782d90201 0x2732009c00d0026) (w 0x3200ac8ed05b2 0x36c41140198936 0x7600289db094e 0x23b40ee844d0235)) (q (w 0x1427c80f505b2 0x7e00483e30d5a 0x3400c801d803a 0x127440e400d8026) (w 0x3415f800d05ae 0x14177812a8027 0x23f42c281a48033 0x4c00c800911e6))) (q (q (w 0x4e006800508e2 0x4a006c2d70019 0x7c4ed40198936 0x3447d810111fe) (w 0x20ca006c0130032 0x440d84013813a 0x1427c806d0412 0x3dc4be40118002)) (q (w 0x138400780108033 0x6406986e3017e 0x4c238801701b2 0x4a008c0050002) (w 0xac008800105ba 0x10aa008c005001a 0x23c1bd80c300d2 0x59c00780b10612)))))) (q (q (q (q (q (w 0x5c40884d3041e 0x198c000882d06ae 0x441988310012 0xc6c110400f8006) (w 0x2f844f283d505ee 0x134c0a08cb7133a 0x19ac34e84f9030e 0x25e400b8856803f)) (q (w 0xb844b8895f003e 0x14001800f01ea 0x3e004800d0022 0x3c006800116e1) (w 0x32a007c00f05ba 0x514029809b0192 0x11c400784a88023 0x4a40068001000a))) (q (q (w 0xc1c4b0400d801a 0x3f2007c00912be 0x1a00bc05f093a 0x1400b803b00fa) (w 0x5e24d8007801a 0x1c348808d0029 0x5600b800508e2 0x5400b801d000d)) (q (w 0x2e7c0438a50800f 0x1f8c4ef87990766 0x17ac27c80ad162a 0x5619b878b0aea) (w 0x5404c801b0239 0x1d3c406873f01ae 0x16425d84d10106 0xcdc100870f0ef2)))) (q (q (q (w 0x13e42f5857502e2 0x34c05f815d08be 0x3d40a08971123e 0xc40f78857030e) (w 0x1aa425d80a2802b 0x11ac052820107b2 0x64c0b480a70bd2 0x25a40a8810700b2)) (q (w 0x2fc0ae8603002a 0xc40f7885701a6 0x11c4009800f0032 0x1c000800d000a) (w 0x4c007c2dd0936 0x4e00280070002 0x117c009800f08dd 0x269c3d7802c801f))) (q (q (w 0x1f043df87c7132e 0x20cc01482790b02 0x2400083570c06 0x18c0bf802e8027) (w 0x514071816d10f2 0x25c44af801f10ae 0x1ab40ae84f905c2 0x3c00980f50d3a)) (q (w 0x1c0018005001a 0x3c00982dd0012 0x3e002800d000e 0x10cc164823304e9) (w 0xcdc5138adb0fa2 0x4e03285750122 0x136a007c49b001d 0x39a00ac001004e))))) (q (q (q (q (w 0x1b7c0ca8b1905ba 0x208c0698015126a 0x142388027083a 0x1c000800d0c06) (w 0x2d200ac009001e 0x7444d388331072 0xf7460380b30fa2 0xd5c014882303be)) (q (w 0x5e00486ad0002 0xa9200cc00906fd 0x5400b801900fa 0x140068007001e) (w 0x24ac08b89568033 0x784009401b8012 0xc03e892f125a 0x171c34e84f901ea))) (q (q (w 0x5c00c803f0036 0x1c1ab800f002a 0x5bc001c005001a 0x6ec24d8952800f) (w 0x932006c003000a 0x1544a9400f8006 0x3e00781290006 0x24c2009c00300a9)) (q (w 0x13cc5cf866908e6 0x1a743ca89a70176 0x17ac293800d0cd6 0x254c01f894b0aea) (w 0x3d400789490026 0x2400280030386 0x212c26384bc802b 0x9c411681c500c2)))) (q (q (q (w 0x1ea46038c011982 0x23c400a87d10f16 0x25344848091000e 0x8dc2e3866b0d3a) (w 0x17ac293800d000a 0x254c01f894b0aea 0x3c00189490026 0x160405740078012)) (q (w 0x19c422682c4801b 0x17ac29380270d3a 0x254c01f894b0aea 0x140038929001a) (w 0x2400780031292 0x301c13882568027 0x4c3e8878b0f52 0x253448483430122))) (q (q (w 0x9c34e8671089a 0x252c2ba85eb0a4e 0x24a40068953007e 0xc4a48005000e) (w 0xa2001c009001e 0x16170800905b6 0xc00284a112bd 0x8d410940058012)) (q (w 0x36437581ab028a 0x362448002800f 0x344a282db00f1 0xc250800316a2) (w 0xea424a8822801f 0x5624a80028027 0xc28682db13a5 0x1264001401785b2)))))))) (q (q (q (q (w 0x20ca009c0030026 0x4c000c8fd0002 0xc00083a9008a 0x21e430b875c8027) (w 0x54c07a82e1126a 0x107400382270cd6 0x45400a81310a76 0x11c4002850d0026)) (q (w 0x5c0018b51001e 0xa002c0030942 0x133c00282f50946 0x122c0014005800a) (w 0x1e16c803300ea 0x1e003800d0101 0x3400384a11289 0x125402240078006))) (q (q (w 0xb8400380030752 0x125c01c400d85b6 0xc2868027047a 0x4fa007c00d000e) (w 0xdac117834103c6 0xc0d080050136 0x7140ac4013828a 0x2941b181cd05da)) (q (w 0x2441a1801304da 0x1a742f585750a4e 0x3c00285c70cd6 0x2a009c1450456) (w 0x4410f80c9020e 0x44c024400b8136 0xbb40ac8655026e 0x2941b1805b067a)))) (q (q (w 0x4c4b4800b019a 0x2f40a981450456 0x5449a844d0046 0x23f44b8895f0b8e) (w 0x11c430180030002 0x3c34e800d000e 0x60048005002e 0x2d4400084a10005)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h27 h28 h36 h63 h64 h91 h100 h108
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,(R u101 Z1936 101),(R Z2858 u127 127)⟩,⟨⟨Z305,Z3983,Z305,Z305⟩,Z1219,Z2222,(R u121 Z2979 121)⟩,⟨⟨Z542,Z4081,Z542,Z542⟩,(R u85 Z1487 85),(R u63 Z2394 63),Z3328⟩,⟨Z786,(R u101 (R u65 Z1692 65) 101),Z2658,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1064 85),(R u101 Z1995 101),Z2903⟩,⟨⟨Z405,Z4006,Z405,Z405⟩,(R u121 Z1280 121),(R u108 (R u100 Z2266 100) 108),(R u57 Z3112 57)⟩,⟨⟨(R u108 Z606 108),Z4098,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1529,(R u108 Z2479 108),Z3506⟩,⟨Z813,Z1785,(R u100 Z2685 100),Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3946,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u100 Z2050 100),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z475,Z4026,Z475,Z475⟩,(R u28 (R u27 Z1347 27) 28),Z2333,Z3200⟩,⟨⟨(R Z669 u69 69),Z4128,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1553,Z2589,Z3632⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 (R u100 Z1852 100) 108),(R u101 (R u85 Z2745 85) 101),Z3859⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3964,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1166 85),Z2135,Z2946⟩,⟨⟨Z504,Z4045,Z504,Z504⟩,(R u28 (R u27 Z1404 27) 28),Z2365,Z3304⟩,⟨⟨Z736,Z4146,Z736,Z736⟩,Z1640,Z2636,Z3712⟩,⟨Z930,(R u101 Z1894 101),Z2799,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1028,(R u101 Z1940 101),Z2865⟩,⟨⟨Z334,Z3990,Z334,Z334⟩,Z1223,(R u108 (R u100 Z2254 100) 108),Z2998⟩,⟨⟨Z551,Z4085,Z551,Z551⟩,Z1500,Z2426,Z3341⟩,⟨Z792,Z1712,(R Z2672 u36 36),Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3932,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),Z2011,Z2908⟩,⟨⟨(R u65 Z437 65),Z4010,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 Z1300 28),(R u108 Z2272 108),(R u121 Z3138 121)⟩,⟨⟨(R Z644 u5 5),Z4115,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1536,Z2511,Z3525⟩,⟨Z817,(R u100 Z1797 100),(R u100 Z2689 100),Z3826⟩⟩,⟨⟨⟨Z139,Z3951,Z139,Z139⟩,(R u85 Z1111 85),(R u100 Z2056 100),(R u121 Z2933 121)⟩,⟨⟨Z480,Z4030,Z480,Z480⟩,(R u27 Z1355 27),Z2340,Z3207⟩,⟨⟨Z683,Z4133,Z683,Z683⟩,(R u63 Z1569 63),Z2593,Z3651⟩,⟨Z899,(R u108 (R u100 Z1858 100) 108),Z2765,Z3863⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3970,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1170 85),(R Z2141 u44 44),(R u57 Z2950 57)⟩,⟨⟨(R u27 Z515 27),Z4065,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u28 Z1409 28),Z2372,Z3309⟩,⟨⟨Z762,Z4151,Z762,Z762⟩,Z1648,Z2642,Z3718⟩,⟨(R u27 Z945 27),(R u101 Z1901 101),Z2806,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1039 u92 92),(R u37 Z1960 37),(R Z2881 u64 64)⟩,⟨⟨Z353,Z3997,Z353,Z353⟩,Z1228,(R u108 (R u100 Z2258 100) 108),Z3052⟩,⟨⟨(R Z563 u91 91),Z4089,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1513,(R (R Z2456 u44 44) u64 64),Z3433⟩,⟨Z796,(R Z1735 u36 36),Z2677,Z3780⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3936,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1077 21),Z2026,(R u57 Z2915 57)⟩,⟨⟨Z455,Z4014,Z455,Z455⟩,Z1331,(R u101 Z2311 101),Z3178⟩,⟨⟨Z650,Z4119,Z650,Z650⟩,Z1540,Z2553,Z3570⟩,⟨Z825,(R u100 Z1801 100),(R u100 Z2693 100),Z3830⟩⟩,⟨⟨⟨Z173,Z3955,Z173,Z173⟩,(R u21 Z1133 21),(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨Z495,Z4036,Z495,Z495⟩,(R u28 (R u27 Z1396 27) 28),Z2344,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z704,Z4137,Z704,Z704⟩,Z1582,Z2604,Z3666⟩,⟨Z920,(R u108 (R u100 Z1864 100) 108),Z2770,Z3873⟩⟩,⟨⟨⟨Z261,Z3974,Z261,Z261⟩,Z1201,Z2170,(R u57 Z2954 57)⟩,⟨⟨(R u27 Z520 27),Z4070,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u28 Z1413 28),Z2382,(R Z3314 u127 127)⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,Z1656,Z2646,Z3724⟩,⟨Z959,(R u37 Z1908 37),(R u63 Z2815 63),Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3922,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z2890⟩,⟨⟨Z401,Z4001,Z401,Z401⟩,(R u57 (R u27 Z1248 27) 57),(R u108 Z2262 108),(R Z3100 u92 92)⟩,⟨⟨(R u28 Z571 28),Z4094,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1519,(R (R Z2460 u44 44) u64 64),Z3458⟩,⟨Z806,Z1758,(R u100 Z2681 100),Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3941,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),(R u100 Z2044 100),(R u57 Z2924 57)⟩,⟨⟨Z469,Z4021,Z469,Z469⟩,(R Z1338 u92 92),Z2325,(R Z3182 u64 64)⟩,⟨⟨Z660,Z4124,Z660,Z660⟩,Z1544,Z2567,Z3598⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1845 100),(R u37 (R u21 Z2719 21) 37),Z3837⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3959,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1145 21),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨Z499,Z4041,Z499,Z499⟩,(R u28 (R u27 Z1400 27) 28),Z2348,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z721,Z4142,Z721,Z721⟩,Z1609,(R Z2618 u59 59),Z3690⟩,⟨Z925,(R u101 Z1889 101),Z2792,Z3878⟩⟩,⟨⟨⟨Z288,Z3978,Z288,Z288⟩,Z1214,(R (R Z2193 u44 44) u59 59),(R u121 Z2975 121)⟩,⟨⟨(R u27 Z529 27),Z4074,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u21 Z1467 21),(R u63 Z2388 63),Z3321⟩,⟨⟨Z778,Z4162,Z778,Z778⟩,(R u37 (R u1 Z1666 1) 37),Z2651,Z3758⟩,⟨Z981,(R u37 Z1915 37),Z2838,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3909,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1016,(R u101 Z1937 101),Z2859⟩,⟨⟨(R Z323 u5 5),Z3984,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1220,(R u108 (R u100 Z2251 100) 108),(R u121 Z2980 121)⟩,⟨⟨Z543,Z4082,Z543,Z543⟩,(R u85 Z1488 85),(R u63 Z2399 63),Z3331⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),Z2660,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3929,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u101 Z1996 101),Z2905⟩,⟨⟨Z406,Z4007,Z406,Z406⟩,(R Z1282 u91 91),(R u108 (R u100 Z2267 100) 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z612 u92 92),Z4099,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1530,Z2485,Z3517⟩,⟨Z814,(R Z1787 u36 36),Z2686,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),Z2051,(R u121 Z2930 121)⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,(R u28 (R u27 Z1349 27) 28),Z2335,Z3204⟩,⟨⟨(R Z670 u69 69),Z4129,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u27 Z1559 27),Z2590,Z3635⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 (R u100 Z1853 100) 108),(R u101 (R u85 Z2746 85) 101),Z3860⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3966,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1167 85),(R Z2138 u44 44),(R u57 Z2947 57)⟩,⟨⟨Z505,Z4046,Z505,Z505⟩,(R u28 Z1405 28),Z2367,Z3305⟩,⟨⟨Z747,Z4148,Z747,Z747⟩,Z1641,Z2639,Z3713⟩,⟨Z932,(R u101 Z1895 101),Z2802,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1036 u92 92),(R u101 Z1941 101),Z2866⟩,⟨⟨Z343,Z3991,Z343,Z343⟩,Z1225,(R u108 Z2255 108),(R u121 Z3027 121)⟩,⟨⟨Z556,Z4086,Z556,Z556⟩,Z1504,(R Z2429 u127 127),Z3385⟩,⟨Z793,Z1729,Z2674,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3933,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),Z2019,Z2909⟩,⟨⟨(R u65 Z441 65),Z4011,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 Z1302 28),Z2276,(R u121 Z3150 121)⟩,⟨⟨Z645,Z4116,Z645,Z645⟩,Z1537,(R u121 Z2516 121),Z3533⟩,⟨Z819,(R u100 Z1798 100),(R u100 Z2690 100),Z3827⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,(R u85 Z1112 85),Z2064,(R u121 Z2934 121)⟩,⟨⟨Z486,Z4031,Z486,Z486⟩,(R u27 Z1358 27),Z2341,Z3208⟩,⟨⟨Z694,Z4134,Z694,Z694⟩,(R u63 (R u27 Z1571 27) 63),Z2594,Z3661⟩,⟨Z901,(R u108 (R u100 Z1859 100) 108),Z2766,Z3864⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3971,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1180,(R Z2143 u44 44),(R u57 Z2951 57)⟩,⟨⟨Z516,Z4066,Z516,Z516⟩,(R u28 Z1410 28),Z2374,Z3310⟩,⟨⟨Z767,Z4152,Z767,Z767⟩,(R Z1653 u92 92),Z2643,Z3719⟩,⟨(R u27 Z953 27),(R u101 (R Z1904 u69 69) 101),(R u63 Z2811 63),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3919,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1040 u92 92),(R u37 Z1961 37),(R Z2883 u64 64)⟩,⟨⟨Z360,Z3998,Z360,Z360⟩,Z1231,(R u108 Z2259 108),(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z564 u91 91),Z4090,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1515,(R Z2457 u44 44),Z3439⟩,⟨Z797,(R u100 Z1750 100),Z2678,Z3782⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3937,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),Z2031,(R u57 Z2916 57)⟩,⟨⟨Z459,Z4017,Z459,Z459⟩,(R Z1335 u92 92),(R u101 Z2317 101),(R Z3179 u64 64)⟩,⟨⟨Z651,Z4120,Z651,Z651⟩,Z1541,Z2562,Z3574⟩,⟨Z830,Z1808,Z2700,Z3831⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3956,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1140 21),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z496,Z4037,Z496,Z496⟩,(R u28 (R u27 Z1397 27) 28),Z2345,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z710,Z4138,Z710,Z710⟩,Z1587,Z2606,Z3668⟩,⟨Z922,(R u100 Z1867 100),Z2771,Z3874⟩⟩,⟨⟨⟨Z284,Z3975,Z284,Z284⟩,Z1202,Z2181,(R u57 Z2956 57)⟩,⟨⟨Z521,Z4071,Z521,Z521⟩,(R u28 Z1414 28),Z2383,(R Z3315 u127 127)⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,(R Z1657 u92 92),Z2647,Z3735⟩,⟨Z968,(R u37 Z1910 37),(R u63 Z2823 63),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u37 Z1972 37),Z2894⟩,⟨⟨Z402,Z4002,Z402,Z402⟩,(R u57 (R u27 Z1251 27) 57),(R u108 (R u100 Z2263 100) 108),Z3105⟩,⟨⟨(R u28 Z577 28),Z4095,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1520,(R (R Z2461 u44 44) u64 64),Z3467⟩,⟨Z808,Z1763,Z2682,Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1102,Z2045,(R u57 Z2925 57)⟩,⟨⟨Z471,Z4023,Z471,Z471⟩,Z1339,Z2329,(R Z3184 u64 64)⟩,⟨⟨Z663,Z4125,Z663,Z663⟩,Z1545,Z2580,Z3613⟩,⟨(R u21 (R u1 Z849 1) 21),(R u108 (R u100 Z1846 100) 108),(R u37 (R u21 Z2720 21) 37),Z3840⟩⟩,⟨⟨⟨Z179,Z3961,Z179,Z179⟩,(R u85 Z1156 85),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z500,Z4042,Z500,Z500⟩,(R u28 (R u27 Z1401 27) 28),Z2349,Z3301⟩,⟨⟨Z723,Z4143,Z723,Z723⟩,(R u28 Z1618 28),(R Z2619 u59 59),Z3707⟩,⟨Z926,(R u101 Z1890 101),Z2793,Z3879⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3979,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1215,(R (R Z2194 u44 44) u59 59),(R u121 Z2976 121)⟩,⟨⟨(R u27 Z531 27),Z4075,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1475 85),Z2389,Z3322⟩,⟨⟨Z779,Z4163,Z779,Z779⟩,(R u37 (R u1 Z1672 1) 37),Z2652,Z3759⟩,⟨(R Z983 u91 91),(R u101 Z1932 101),Z2839,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R u101 Z1938 101),Z2860⟩,⟨⟨Z331,Z3987,Z331,Z331⟩,Z1221,(R u108 Z2252 108),(R u121 Z2981 121)⟩,⟨⟨Z545,Z4083,Z545,Z545⟩,(R u85 Z1490 85),(R u63 Z2401 63),Z3333⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),Z2662,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3930,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1997 101),Z2906⟩,⟨⟨(R u1 Z408 1),Z4008,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,(R u108 Z2268 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,Z1532,Z2488,Z3521⟩,⟨Z815,(R Z1788 u36 36),(R u100 Z2687 100),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3948,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),Z2053,(R u121 Z2931 121)⟩,⟨⟨Z478,Z4028,Z478,Z478⟩,(R u27 Z1352 27),Z2336,Z3205⟩,⟨⟨Z671,Z4130,Z671,Z671⟩,(R u63 (R u27 Z1560 27) 63),Z2591,Z3644⟩,⟨Z883,(R u108 (R u100 Z1855 100) 108),Z2753,Z3861⟩⟩,⟨⟨⟨Z184,Z3967,Z184,Z184⟩,(R u85 Z1168 85),(R Z2139 u44 44),(R u57 Z2948 57)⟩,⟨⟨Z507,Z4047,Z507,Z507⟩,(R u28 Z1406 28),Z2369,Z3306⟩,⟨⟨Z749,Z4149,Z749,Z749⟩,Z1646,Z2640,Z3715⟩,⟨Z934,(R u101 Z1896 101),Z2803,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1037 u92 92),Z1957,Z2871⟩,⟨⟨(R Z349 u69 69),Z3995,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1226,(R u108 Z2256 108),(R u121 Z3028 121)⟩,⟨⟨(R Z561 u91 91),Z4087,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1507,Z2435,Z3412⟩,⟨Z794,Z1732,Z2675,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3934,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2020,Z2910⟩,⟨⟨(R u65 Z443 65),Z4012,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1313,(R u37 Z2296 37),Z3158⟩,⟨⟨Z647,Z4117,Z647,Z647⟩,Z1538,Z2541,Z3545⟩,⟨Z820,(R u100 Z1799 100),Z2691,Z3828⟩⟩,⟨⟨⟨Z146,Z3953,Z146,Z146⟩,Z1129,(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨Z488,Z4032,Z488,Z488⟩,(R (R u27 Z1367 27) u59 59),Z2342,Z3209⟩,⟨⟨Z697,Z4135,Z697,Z697⟩,(R u63 (R u27 Z1572 27) 63),Z2600,Z3663⟩,⟨Z903,(R u108 (R u100 Z1861 100) 108),Z2767,Z3866⟩⟩,⟨⟨⟨Z247,Z3972,Z247,Z247⟩,Z1182,Z2161,(R u57 Z2952 57)⟩,⟨⟨(R u27 Z518 27),Z4068,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u28 Z1411 28),Z2375,(R Z3311 u127 127)⟩,⟨⟨Z771,Z4154,Z771,Z771⟩,(R Z1654 u92 92),Z2644,Z3721⟩,⟨(R u27 Z954 27),(R u37 Z1906 37),Z2813,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1041 u92 92),(R u37 Z1962 37),(R Z2884 u64 64)⟩,⟨⟨Z366,Z3999,Z366,Z366⟩,Z1235,(R u108 (R u100 Z2260 100) 108),(R u108 Z3084 108)⟩,⟨⟨Z565,Z4092,Z565,Z565⟩,Z1516,(R (R Z2458 u44 44) u64 64),Z3446⟩,⟨Z804,(R u100 Z1752 100),(R u100 Z2679 100),Z3784⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R Z2034 u36 36),(R u57 Z2917 57)⟩,⟨⟨Z463,Z4019,Z463,Z463⟩,(R Z1336 u92 92),(R u101 Z2320 101),(R Z3180 u64 64)⟩,⟨⟨Z656,Z4121,Z656,Z656⟩,Z1542,Z2563,Z3578⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,(R u37 (R u21 Z2710 21) 37),Z3833⟩⟩,⟨⟨⟨Z175,Z3957,Z175,Z175⟩,(R u21 Z1141 21),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z497,Z4039,Z497,Z497⟩,(R u28 (R u27 Z1398 27) 28),Z2346,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z718,Z4139,Z718,Z718⟩,(R (R Z1605 u91 91) u127 127),(R Z2615 u59 59),Z3670⟩,⟨Z923,(R u37 Z1878 37),Z2790,Z3875⟩⟩,⟨⟨⟨Z285,Z3976,Z285,Z285⟩,Z1203,Z2188,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z522 27),Z4072,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1447,(R u63 Z2385 63),Z3317⟩,⟨⟨Z776,Z4158,Z776,Z776⟩,(R Z1658 u92 92),Z2648,Z3737⟩,⟨Z969,(R u37 Z1911 37),(R u63 Z2824 63),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3925,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u101 Z1986 101),Z2895⟩,⟨⟨Z403,Z4003,Z403,Z403⟩,(R u121 Z1268 121),(R u108 (R u100 Z2264 100) 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z587 u44 44),Z4096,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1521,(R u108 Z2467 108),Z3491⟩,⟨Z809,Z1765,(R u100 Z2683 100),Z3791⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),Z2047,(R u57 Z2926 57)⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,(R Z1340 u92 92),Z2330,Z3198⟩,⟨⟨(R Z666 u69 69),Z4126,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1546,Z2586,Z3619⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 (R u100 Z1849 100) 108),(R u101 (R u85 Z2736 85) 101),Z3854⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3962,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1157 85),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z501,Z4043,Z501,Z501⟩,(R u28 (R u27 Z1402 27) 28),Z2358,Z3302⟩,⟨⟨Z724,Z4144,Z724,Z724⟩,(R Z1630 u64 64),Z2627,Z3708⟩,⟨Z927,(R u101 Z1891 101),Z2794,Z3880⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3981,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1216,(R (R Z2195 u44 44) u59 59),(R u121 Z2977 121)⟩,⟨⟨(R u27 Z532 27),Z4076,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1481 85),(R u63 Z2390 63),Z3325⟩,⟨⟨Z781,Z4165,Z781,Z781⟩,(R u37 (R u1 Z1677 1) 37),Z2654,Z3760⟩,⟨(R Z988 u91 91),(R u101 Z1933 101),Z2842,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3911,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1027,(R u101 Z1939 101),Z2862⟩,⟨⟨Z333,Z3988,Z333,Z333⟩,Z1222,(R u108 Z2253 108),(R u121 Z2982 121)⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,Z1496,Z2421,Z3339⟩,⟨Z790,(R u101 (R u65 Z1704 65) 101),Z2665,Z3769⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3931,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u101 Z1999 101),Z2907⟩,⟨⟨(R u65 Z434 65),Z4009,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1294,(R u108 (R u100 Z2269 100) 108),(R u121 Z3137 121)⟩,⟨⟨(R Z643 u5 5),Z4114,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1533,(R u57 Z2490 57),Z3524⟩,⟨Z816,(R u100 Z1796 100),Z2688,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u100 Z2054 100),(R u121 Z2932 121)⟩,⟨⟨Z479,Z4029,Z479,Z479⟩,(R u27 Z1353 27),Z2339,Z3206⟩,⟨⟨Z674,Z4131,Z674,Z674⟩,(R u63 (R u27 Z1566 27) 63),Z2592,Z3645⟩,⟨Z898,(R u100 Z1857 100),Z2764,Z3862⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3968,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1169 85),(R Z2140 u44 44),(R u57 Z2949 57)⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,(R u28 Z1408 28),Z2371,Z3308⟩,⟨⟨Z750,Z4150,Z750,Z750⟩,Z1647,Z2641,Z3716⟩,⟨Z936,(R u101 Z1898 101),Z2804,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u37 Z1959 37),(R Z2880 u64 64)⟩,⟨⟨(R Z352 u69 69),Z3996,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1227,(R u108 (R u100 Z2257 100) 108),(R u121 Z3039 121)⟩,⟨⟨(R Z562 u91 91),Z4088,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1510,Z2437,Z3432⟩,⟨Z795,(R Z1734 u36 36),(R u100 Z2676 100),Z3778⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,Z1076,Z2025,Z2911⟩,⟨⟨(R u65 Z449 65),Z4013,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1322,Z2299,Z3176⟩,⟨⟨Z648,Z4118,Z648,Z648⟩,Z1539,Z2547,Z3551⟩,⟨Z822,(R u100 Z1800 100),(R u100 Z2692 100),Z3829⟩⟩,⟨⟨⟨Z172,Z3954,Z172,Z172⟩,(R u21 Z1131 21),(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨Z491,Z4035,Z491,Z491⟩,(R u28 (R u27 Z1395 27) 28),Z2343,Z3210⟩,⟨⟨Z701,Z4136,Z701,Z701⟩,(R u63 Z1573 63),Z2601,Z3665⟩,⟨Z904,(R u108 (R u100 Z1862 100) 108),Z2768,Z3868⟩⟩,⟨⟨⟨Z258,Z3973,Z258,Z258⟩,Z1196,Z2168,(R u57 Z2953 57)⟩,⟨⟨Z519,Z4069,Z519,Z519⟩,(R u28 Z1412 28),Z2377,(R Z3313 u127 127)⟩,⟨⟨Z773,Z4155,Z773,Z773⟩,(R Z1655 u92 92),Z2645,Z3722⟩,⟨(R u27 Z956 27),(R u37 Z1907 37),(R u63 Z2814 63),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3921,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1050 21),(R u37 Z1969 37),(R Z2885 u64 64)⟩,⟨⟨Z400,Z4000,Z400,Z400⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2261 108),(R u108 Z3086 108)⟩,⟨⟨Z566,Z4093,Z566,Z566⟩,Z1518,(R Z2459 u64 64),Z3449⟩,⟨Z805,(R u100 Z1754 100),Z2680,Z3786⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3940,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),(R u100 Z2043 100),(R u57 Z2923 57)⟩,⟨⟨Z466,Z4020,Z466,Z466⟩,(R Z1337 u92 92),(R u101 Z2322 101),(R Z3181 u64 64)⟩,⟨⟨Z657,Z4122,Z657,Z657⟩,Z1543,Z2565,Z3579⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R u37 (R u21 Z2716 21) 37),Z3835⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3958,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1144 21),(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨Z498,Z4040,Z498,Z498⟩,(R u28 (R u27 Z1399 27) 28),Z2347,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z720,Z4141,Z720,Z720⟩,Z1606,(R Z2616 u59 59),Z3689⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),Z2791,Z3876⟩⟩,⟨⟨⟨Z287,Z3977,Z287,Z287⟩,Z1213,(R (R Z2191 u44 44) u59 59),(R u121 Z2974 121)⟩,⟨⟨(R u27 Z528 27),Z4073,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u21 Z1449 21),Z2387,Z3318⟩,⟨⟨Z777,Z4159,Z777,Z777⟩,Z1659,Z2649,Z3756⟩,⟨Z972,(R u37 Z1913 37),Z2829,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u101 Z1987 101),Z2900⟩,⟨⟨Z404,Z4004,Z404,Z404⟩,(R u121 Z1271 121),(R u108 Z2265 108),(R u57 Z3111 57)⟩,⟨⟨(R u108 Z604 108),Z4097,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1527,(R u108 Z2474 108),Z3501⟩,⟨Z811,Z1782,Z2684,Z3795⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),(R u100 Z2049 100),(R u57 Z2928 57)⟩,⟨⟨Z474,Z4025,Z474,Z474⟩,(R u28 (R u27 Z1344 27) 28),Z2332,Z3199⟩,⟨⟨(R Z668 u69 69),Z4127,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1550,Z2588,Z3620⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1851 100),(R u101 (R u85 Z2742 85) 101),Z3858⟩⟩,⟨⟨⟨Z181,Z3963,Z181,Z181⟩,(R u85 Z1159 85),Z2117,(R u121 Z2945 121)⟩,⟨⟨Z502,Z4044,Z502,Z502⟩,(R u28 (R u27 Z1403 27) 28),Z2361,Z3303⟩,⟨⟨Z727,Z4145,Z727,Z727⟩,Z1634,Z2630,Z3710⟩,⟨Z929,(R u101 Z1892 101),Z2797,Z3881⟩⟩,⟨⟨⟨Z300,Z3982,Z300,Z300⟩,Z1217,(R Z2196 u59 59),(R u121 Z2978 121)⟩,⟨⟨Z539,Z4077,Z539,Z539⟩,(R u85 Z1482 85),(R u63 Z2392 63),Z3327⟩,⟨Z784,(R u37 (R u1 Z1678 1) 37),Z2656,Z3761⟩,⟨Z989,(R u101 Z1934 101),(R Z2856 u127 127),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
