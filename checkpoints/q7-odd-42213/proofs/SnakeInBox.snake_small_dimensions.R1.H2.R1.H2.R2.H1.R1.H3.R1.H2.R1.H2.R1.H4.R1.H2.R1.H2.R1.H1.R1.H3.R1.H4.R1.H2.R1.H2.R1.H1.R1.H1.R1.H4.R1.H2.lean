import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2676426 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 89464347826477860678565896) (lf 14227955796) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8486466157489772093634) (lf 130307497435301)) (node (node (lf 24740957921293) (lf 3424615) (lf 24740957921293) (lf 24740957921293)) (lf 35737416605737) (lf 7449731143) (lf 16980484325)) (node (node (lf 12282159251) (lf 92369580261406) (lf 12282159251) (lf 12282159251)) (lf 35737953558569) (lf 52232641372183) (lf 8121147479)) (node (node (lf 319523) (lf 116560312827956) (lf 319523) (lf 319523)) (lf 864796144299262110) (lf 105181121531399715726917660) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 1532077) (lf 126459138850916) (lf 1532077) (lf 1532077)) (lf 114912455614661) (lf 9076870068535266394278)) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (lf 3691421747) (lf 53331750395977) (lf 1076488969238724782)) (node (node (lf 1777813) (lf 11274616867) (lf 1777813) (lf 1777813)) (lf 12819325107) (lf 66526426882133) (lf 8121032761)) (node (node (lf 88255274378863047984037892) (lf 125356540198966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630403) (lf 53332690034775) (lf 3490067))) (node (node (node (lf 4764852231) (lf 3424597) (lf 4764852231) (lf 4764852231)) (lf 12685025453) (lf 876623) (lf 15638257893)) (node (node (lf 29139004465171) (lf 3539327) (lf 29139004465171) (lf 29139004465171)) (lf 93091568025198314593337364) (lf 5839167571) (lf 974899)) (node (node (lf 10478164980977407000588) (lf 15033172003) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 139100906021045) (lf 16711885015) (lf 16980598971)) (node (node (lf 30239724216359) (lf 136352327729216) (lf 30239724216359) (lf 30239724216359)) (lf 112713432342661) (lf 1008928926708973726) (lf 3309861))) (node (node (node (lf 40133315338247) (lf 3375457) (lf 40133315338247) (lf 40133315338247)) (lf 7449600047) (lf 7315497029) (lf 16712016073)) (node (node (lf 14295408773) (lf 10469269532) (lf 14295408773) (lf 14295408773)) (lf 93696104730989123407855638) (lf 102762974726248130400632900) (lf 1859763)) (node (node (lf 1302685) (lf 13087604776) (lf 1302685) (lf 1302685)) (lf 4362592311) (lf 14967070931) (lf 909407)) (node (node (lf 127005875364007) (lf 16644595832) (lf 127005875364007) (lf 127005875364007)) (lf 56630687899719) (lf 1859683) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 1335429) (lf 1335429)) (node (lf 792726454291169416) (lf 123159664394326) (lf 792726454291169416) (lf 792726454291169416)) (lf 1646665) (lf 1062975421309026468)) (node (node (lf 918820095555379332) (lf 3178861) (lf 918820095555379332) (lf 918820095555379332)) (lf 11215908654132681342992) (lf 14966989007) (lf 16980484269)) (node (node (lf 14429708439) (lf 10603749406) (lf 14429708439) (lf 14429708439)) (lf 66524816023605) (lf 103367511405016791359471638) (lf 974903)) (node (node (lf 1368227) (lf 126455917625396) (lf 1368227) (lf 1368227)) (lf 4362592317) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3408201) (lf 10000343173) (lf 10000343173)) (node (lf 1925295) (lf 138553766936676) (lf 1925295) (lf 1925295)) (lf 114912455614601) (lf 9076870067985174806694)) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 123709085573321) (lf 15906709681)) (node (node (lf 17044376608787) (lf 12214255651) (lf 17044376608787) (lf 17044376608787)) (lf 33539064504349) (lf 53332287332425) (lf 16712122600)) (node (node (lf 99517145063557) (lf 136351656640566) (lf 99517145063557) (lf 99517145063557)) (lf 46734412161093) (lf 6510338079) (lf 3211543))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 1679555) (lf 16712016103)) (node (node (lf 46731190509573) (lf 92368640737296) (lf 46731190509573) (lf 46731190509573)) (lf 103915996881045) (lf 5839151123) (lf 811091)) (node (node (lf 10537361557) (lf 15435874339) (lf 10537361557) (lf 10537361557)) (lf 139101174472885) (lf 136903762026697) (lf 114852565098911132447113276)) (node (node (lf 56627600613383) (lf 14227767363) (lf 56627600613383) (lf 56627600613383)) (lf 125908377247941) (lf 1843297) (lf 3326247))) (node (node (node (lf 40134925950981) (lf 3490145) (lf 40134925950981) (lf 40134925950981)) (lf 12819243183) (lf 14832771277) (lf 9150634525732254580904)) (node (node (lf 117110136283269) (lf 105563585773596) (lf 117110136283269) (lf 117110136283269)) (lf 105015642841255) (lf 102762974726246480931749908) (lf 8121131109)) (node (node (lf 1581215) (lf 123156577386536) (lf 1581215) (lf 1581215)) (lf 4228341791) (lf 53332555817045) (lf 1024097)) (node (node (lf 8486285992611741450374) (lf 117661166649416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687883271) (lf 8634112179769926238370) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957384) (lf 136353804124246) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 57729796874311) (lf 61029808136231)) (node (node (lf 25840603766799) (lf 3285391) (lf 25840603766799) (lf 25840603766799)) (lf 106114751766697) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 118209782145171) (lf 117658348077086) (lf 118209782145171) (lf 118209782145171)) (lf 4228358203) (lf 8191327264458147414166) (lf 16712130791)) (node (node (lf 29140078370853) (lf 138550545711156) (lf 29140078370853) (lf 29140078370853)) (lf 12953575601) (lf 139103322218701) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3539273) (lf 11074117765) (lf 11074117765)) (node (lf 3288703013) (lf 138553901154406) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170899) (lf 123709085556937) (lf 130857723101360)) (node (node (lf 981871590655615122) (lf 1597475) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311925) (lf 119311441764553) (lf 2056315)) (node (node (lf 125906229502117) (lf 109964048269376) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715013) (lf 6376054815) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 1794255) (lf 136904835915945)) (node (node (lf 12147925139) (lf 13087408144) (lf 12147925139) (lf 12147925139)) (lf 846776247694688404) (lf 14295916691) (lf 2056439)) (node (node (lf 8117414155484147122316) (lf 16643981347) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971869) (lf 15101272265) (lf 139104127525053)) (node (node (lf 88859811120685952352403462) (lf 15033172035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412670172896167502018) (lf 12986944728738600517712) (lf 3457321))) (node (node (node (lf 11342520455) (lf 3375461) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 14832738445) (lf 1007723)) (node (node (lf 47830836371475) (lf 123155772080156) (lf 47830836371475) (lf 47830836371475)) (lf 1107989974220161190) (lf 121510330671253) (lf 8389566549)) (node (node (lf 1843357) (lf 15771959336) (lf 1843357) (lf 1843357)) (lf 4228243487) (lf 68725987057749) (lf 794689)) (node (node (lf 22542605918217) (lf 13422649416) (lf 22542605918217) (lf 22542605918217)) (lf 113812943986823) (lf 107598678076773038304280644) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 876603) (lf 15033262176) (lf 876603) (lf 876603)) (lf 99135754491495030974873608) (lf 108203214782563847118569510)) (node (node (lf 783713206245908614) (lf 3391859) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879653521) (lf 16040714383) (lf 13503516619794991923246)) (node (node (lf 14563860629) (lf 10604077086) (lf 14563860629) (lf 14563860629)) (lf 12819341499) (lf 9076798001593970114710) (lf 16577781943)) (node (node (lf 55528088969221) (lf 109963377180726) (lf 55528088969221) (lf 55528088969221)) (lf 581699) (lf 139103053652125) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315234853) (lf 16913358972) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443769480) (lf 66527500738633)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (lf 29140480991253) (lf 14027399313) (lf 958547)) (node (node (lf 33537051025429) (lf 14227767331) (lf 33537051025429) (lf 33537051025429)) (lf 68723570745373) (lf 136904298930391) (lf 1007707)) (node (node (lf 8412490009117514285188) (lf 125357211287616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926090784102505085681668) (lf 123710025162911) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3178845) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 1053962173398220994) (lf 15638241449)) (node (node (lf 117110136283283) (lf 126453501706256) (lf 117110136283283) (lf 117110136283283)) (lf 30239992635415) (lf 1744981) (lf 2056419)) (node (node (lf 10551960982613777367054) (lf 98967321215016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1564735) (lf 8255152219) (lf 1139548160517701820)) (node (node (lf 100616656707719) (lf 15435874371) (lf 100616656707719) (lf 100616656707719)) (lf 8412670172895966150788) (lf 15101305049) (lf 3195179))) (node (node (node (lf 13490004101) (lf 3506533) (lf 13490004101) (lf 13490004101)) (lf 8781505959783715618958) (lf 5436465223) (lf 2056427)) (node (node (lf 47832447049751) (lf 136349911810076) (lf 47832447049751) (lf 47832447049751)) (lf 9076653868811560468630) (lf 990909030104334484) (lf 7852433461)) (node (node (lf 1843345) (lf 105565196386356) (lf 1843345) (lf 1843345)) (lf 106115691372703) (lf 68725718556749) (lf 3162371)) (node (node (lf 89464347826477860678582308) (lf 117661971955796) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127008023109831) (lf 107598678076773038304034852) (lf 3522869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402149) (lf 15772319828) (lf 128104447402149) (lf 128104447402149)) (lf 7896134315035445444742) (lf 1062977070778040516)) (node (node (lf 42333143965709) (lf 3457383) (lf 42333143965709) (lf 42333143965709)) (lf 26941055115281) (lf 5302181903) (lf 15906676941)) (node (node (lf 14429642899) (lf 98966650126366) (lf 14429642899) (lf 14429642899)) (lf 66524816023607) (lf 103367511432038939215151174) (lf 8121147447)) (node (node (lf 417827) (lf 117659824472116) (lf 417827) (lf 417827)) (lf 860289795624386718) (lf 105181121531399715324264476) (lf 3260675))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 1925293) (lf 15301697636) (lf 1925293) (lf 1925293)) (lf 128106595147973) (lf 8781695141208057757862)) (node (node (lf 10035389090457605750792) (lf 3375481) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3959857203) (lf 44535388905489) (lf 16040960209)) (node (node (lf 14563844233) (lf 11275624488) (lf 14563844233) (lf 14563844233)) (lf 9224227824150620029082) (lf 53332287348809) (lf 113643491687329514818043960)) (node (node (lf 88255274414894044026257412) (lf 126456051843126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1728707) (lf 53332690001999) (lf 3522835))) (node (node (node (lf 2617434119) (lf 3473749) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 876635) (lf 136904835916005)) (node (node (lf 46731190509587) (lf 3211649) (lf 46731190509587) (lf 46731190509587)) (lf 93091568007182266614972436) (lf 6107603027) (lf 1007715)) (node (node (lf 10478164998020038606868) (lf 15033720928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139100906021021) (lf 123709622493385) (lf 2072701)) (node (node (lf 56628003282983) (lf 138551351017536) (lf 56628003282983) (lf 56628003282983)) (lf 125908377215173) (lf 1008928926708908190) (lf 3326245))) (node (node (node (lf 40134925950983) (lf 3408225) (lf 40134925950983) (lf 40134925950983)) (lf 7449468943) (lf 5167947789) (lf 16712016041)) (node (node (lf 14295670933) (lf 92369446043676) (lf 14295670933) (lf 14295670933)) (lf 93696104703966975552176150) (lf 102762089264516544363790356) (lf 1728691)) (node (node (lf 12953313437) (lf 109962437656616) (lf 12953313437) (lf 12953313437)) (lf 4362592287) (lf 16846151899) (lf 909375)) (node (node (lf 127005875298439) (lf 16912449603) (lf 127005875298439) (lf 127005875298439)) (lf 47833655336967) (lf 6913040483) (lf 3375405)))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957412) (lf 125358687682646) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 48933166964805) (lf 1062977070777794724)) (node (node (lf 918828892453732493) (lf 3244397) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783081) (lf 16040730831) (lf 15906480301)) (node (node (lf 12282159239) (lf 13087522846) (lf 12282159239) (lf 12282159239)) (lf 66524279119913) (lf 103367511432038939215052822) (lf 7986798679)) (node (node (lf 1466531) (lf 12080472116) (lf 1466531) (lf 1466531)) (lf 4362575921) (lf 139103053766813) (lf 3375365))) (node (node (node (lf 11074084997) (lf 3424585) (lf 11074084997) (lf 11074084997)) (node (lf 1532067) (lf 15435915366) (lf 1532067) (lf 1532067)) (lf 119311039013061) (lf 1908841)) (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (lf 92484965266054652776169490) (lf 14027448521) (lf 130857723298000)) (node (node (lf 32437673631771) (lf 12215148598) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860085) (lf 66526426865737) (lf 16712122584)) (node (node (lf 125906229469349) (lf 138550679928886) (lf 125906229469349) (lf 125906229469349)) (lf 55530505183301) (lf 6376087639) (lf 3375389))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 1794253) (lf 15638257865)) (node (node (lf 46732801187861) (lf 100065222246416) (lf 46732801187861) (lf 46732801187861)) (lf 103366241173668) (lf 6107586579) (lf 811059)) (node (node (lf 12684861595) (lf 15436374118) (lf 12684861595) (lf 12684861595)) (lf 139101174472877) (lf 14564368585) (lf 139105067180253)) (node (node (lf 56628540203047) (lf 14228676692) (lf 56628540203047) (lf 56628540203047)) (lf 117111747289221) (lf 53332690051153) (lf 3375401))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 15906513101) (lf 893035)) (node (node (lf 7822230220957683957892) (lf 109961632350236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 100617327796375) (lf 102762974726248130400518164) (lf 8121131093)) (node (node (lf 1843359) (lf 125355600674856) (lf 1843359) (lf 1843359)) (lf 34638307647519) (lf 68725718605909) (lf 1024065)) (node (node (lf 8486322024707295297670) (lf 123158724870216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98531217785703672605851654) (lf 1876069) (lf 3277107)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 1044931881915941000) (lf 138552827412566) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 48933166964745) (lf 108203214782563847118798918)) (node (node (lf 43432789811215) (lf 3342703) (lf 43432789811215) (lf 43432789811215)) (lf 11879686313) (lf 13893165199) (lf 1957999)) (node (node (lf 118209782145159) (lf 123155906297886) (lf 118209782145159) (lf 118209782145159)) (lf 8254890043) (lf 9076798002144061571222) (lf 16712130775)) (node (node (lf 55528357437477) (lf 105565330604086) (lf 55528357437477) (lf 55528357437477)) (lf 12953559217) (lf 139103322218653) (lf 3522821))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 4094042157) (lf 16643981419) (lf 4094042157) (lf 4094042157)) (lf 7969930299079227113608) (lf 66527500755017)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 14027432137) (lf 130857454665904)) (node (node (lf 981886983952629915) (lf 1597603) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221912093) (lf 136903762043093) (lf 1024123)) (node (node (lf 125905692565637) (lf 116561118134336) (lf 125905692565637) (lf 125905692565637)) (lf 55531042086981) (lf 123710025195735) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 1925327) (lf 128108608430249)) (node (node (lf 14295408787) (lf 116557896908816) (lf 14295408787) (lf 14295408787)) (lf 103366241058964) (lf 14698602707) (lf 2023651)) (node (node (lf 1302559) (lf 16644333688) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 16711950553) (lf 139105000063196)) (node (node (lf 100617059377319) (lf 15033983072) (lf 100617059377319) (lf 100617059377319)) (lf 7822338331541218279556) (lf 15101321437) (lf 3506473))) (node (node (node (lf 13490004103) (lf 3391845) (lf 13490004103) (lf 13490004103)) (lf 12819226767) (lf 15906480269) (lf 1941739)) (node (node (lf 47832446984211) (lf 125354795368476) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220161174) (lf 990910679573217476) (lf 8389566517)) (node (node (lf 15100780689) (lf 136350717116456) (lf 15100780689) (lf 15100780689)) (lf 106115691405495) (lf 53332555767837) (lf 8389599329)) (node (node (lf 31339370061863) (lf 15772221512) (lf 31339370061863) (lf 31339370061863)) (lf 127008023060679) (lf 107598678076773038304280612) (lf 3424565)))) (node (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380318609442) (lf 15772418144) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 99135754527523827993837576) (lf 128108608413863)) (node (node (lf 927828394321764486) (lf 3473779) (lf 927828394321764486) (lf 927828394321764486)) (lf 12953460881) (lf 8781650092566125265038) (lf 16040911055)) (node (node (lf 1237129) (lf 15771877406) (lf 1237129) (lf 1237129)) (lf 12685107379) (lf 1777753) (lf 16577650871)) (node (node (lf 55528894341157) (lf 116560447045686) (lf 55528894341157) (lf 55528894341157)) (lf 680003) (lf 8265136760400524181660) (lf 3326223))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 7315365933) (lf 138555109113976) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443753096) (lf 66527500738601)) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (lf 33538930286629) (lf 15101206673) (lf 958515)) (node (node (lf 51129237069845) (lf 14228414548) (lf 51129237069845) (lf 51129237069845)) (lf 95509714830349899919622172) (lf 15101272279) (lf 1007675)) (node (node (lf 8412526037914533249156) (lf 126456722931776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926681079912863791333380) (lf 123710025097375) (lf 3490079))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154436111) (lf 1679437) (lf 136904835899593)) (node (node (lf 12147990677) (lf 15771762704) (lf 12147990677) (lf 12147990677)) (lf 34638307581975) (lf 51133264076869) (lf 2056403)) (node (node (lf 10671579287) (lf 100066832859176) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 104576584825608357357961242) (lf 139104060407996)) (node (node (lf 127005875314855) (lf 15436636262) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 15101305041) (lf 3244331))) (node (node (node (lf 13490266249) (lf 3539301) (lf 13490266249) (lf 13490266249)) (lf 1450033) (lf 6376005711) (lf 1941613)) (node (node (lf 47832446984199) (lf 138548935098396) (lf 47832446984199) (lf 47832446984199)) (lf 35737953558581) (lf 990910679573102740) (lf 2023543)) (node (node (lf 1843393) (lf 12080144436) (lf 1843393) (lf 1843393)) (lf 106115691307167) (lf 51132995575837) (lf 3187075)) (node (node (lf 89464347790445215167578120) (lf 123159530176596) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 118211393151111) (lf 130307766132933) (lf 3359031))))) (node (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 128104984289447) (lf 136353669906516) (lf 128104984289447) (lf 128104984289447)) (lf 8486430125394151096454) (lf 1062977070778040484)) (node (node (lf 24740957888517) (lf 3506535) (lf 24740957888517) (lf 24740957888517)) (lf 35737416572945) (lf 7449731087) (lf 15906676909)) (node (node (lf 10671546503) (lf 100066161770526) (lf 10671546503) (lf 10671546503)) (lf 66524279136297) (lf 103366625961301253300994070) (lf 974951)) (node (node (lf 811043) (lf 123157382692916) (lf 811043) (lf 811043)) (lf 1581121) (lf 123709890978005) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 1433763) (lf 15772450916) (lf 1433763) (lf 1433763)) (lf 110514274869385) (lf 9076843046387410583718)) (node (node (lf 10035389090457605734408) (lf 3408249) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3557187603) (lf 53331750395921) (lf 16040730801)) (node (node (lf 1777801) (lf 12080021539) (lf 1777801) (lf 1777801)) (lf 1548349) (lf 66526963769431) (lf 136905775456473)) (node (node (lf 99517413531813) (lf 12214689846) (lf 99517413531813) (lf 99517413531813)) (lf 1859779) (lf 6510338135) (lf 3178773))) (node (node (node (lf 4764917767) (lf 3490133) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 12175328519692063703106) (lf 128108608659657)) (node (node (lf 46732801122323) (lf 3342721) (lf 46732801122323) (lf 46732801122323)) (lf 93091568025196665124454420) (lf 5704933395) (lf 1007699)) (node (node (lf 10478164998020038606860) (lf 15301640227) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 106115557138605) (lf 136904298930389) (lf 68727732019293)) (node (node (lf 30239321546759) (lf 13422362691) (lf 30239321546759) (lf 30239321546759)) (lf 117111478853765) (lf 1008928926440472734) (lf 3211559))) (node (node (node (lf 22541129293829) (lf 3440993) (lf 22541129293829) (lf 22541129293829)) (lf 91277957943850287122137102) (lf 7315628109) (lf 15638012073)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (lf 93696104730989123407757334) (lf 102762974726248130400632852) (lf 1126035161941164210)) (node (node (lf 15100797085) (lf 116559507521576) (lf 15100797085) (lf 15100797085)) (lf 34638576148511) (lf 9224371956933029675162) (lf 14093861976347205419070)) (node (node (lf 6715398561535624495238) (lf 16913031292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56629748359175) (lf 106993846205060452603936802) (lf 3522861)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 126458199326806) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 57729259987013) (lf 1892455)) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (lf 11879702697) (lf 14027448463) (lf 139104127590605)) (node (node (lf 14429642887) (lf 109961766567966) (lf 14429642887) (lf 14429642887)) (lf 66524816023593) (lf 103367511432038389123694614) (lf 7986798647)) (node (node (lf 1859747) (lf 15772057652) (lf 1859747) (lf 1859747)) (lf 11806208975238779568176) (lf 123709890928845) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3457353) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064430754) (lf 15772467302) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 114912455598217) (lf 66527500755045)) (node (node (lf 3422740499) (lf 3539321) (lf 3422740499) (lf 3422740499)) (lf 12282405043) (lf 15101206735) (lf 130857723297968)) (node (node (lf 50029859676187) (lf 12885426211) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977645) (lf 66526963769417) (lf 136905708339416)) (node (node (lf 125905424130181) (lf 12885450816) (lf 125905424130181) (lf 125905424130181)) (lf 55531042054213) (lf 52232909938719) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 1925325) (lf 15638257833)) (node (node (lf 46732801122309) (lf 105562780467216) (lf 46732801122309) (lf 46732801122309)) (lf 103366241173652) (lf 14430150867) (lf 679987)) (node (node (lf 12684861589) (lf 1925155) (lf 12684861589) (lf 12684861589)) (lf 139101174472861) (lf 16711885013) (lf 139105067180221)) (node (node (lf 56628540137479) (lf 14362001475) (lf 56628540137479) (lf 56628540137479)) (lf 125907840311429) (lf 6510338137) (lf 3408169))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 14832738501) (lf 909419)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (lf 135801968320663) (lf 121510599237829) (lf 8121131061)) (node (node (lf 15101075615) (lf 126455112319016) (lf 15101075615) (lf 15101075615)) (lf 4228309039) (lf 51133398294557) (lf 991329)) (node (node (lf 1384489) (lf 125357748158536) (lf 1384489) (lf 1384489)) (lf 118211393167559) (lf 55531981545509) (lf 3309875)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 385069) (lf 125359358771296) (lf 385069) (lf 385069)) (lf 57729796874309) (lf 108203214782563847118798886)) (node (node (lf 9961593105863934074886) (lf 3482023) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12953460909) (lf 16040845519) (lf 7449927759)) (node (node (lf 7896026205551422750854) (lf 125354929586206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228341811) (lf 9076770979996205891734) (lf 16712130743)) (node (node (lf 29139809902597) (lf 12214362166) (lf 29139809902597) (lf 29139809902597)) (lf 106115624304816) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 7315267629) (lf 16644923512) (lf 7315267629) (lf 7315267629)) (lf 8560226109437932765320) (lf 66527500754985)) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 15101206733) (lf 129757943038128)) (node (node (lf 981886983952621714) (lf 13422362659) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538661785629) (lf 14564384981) (lf 8389615707)) (node (node (lf 125906229436549) (lf 117660629778496) (lf 125906229436549) (lf 125906229436549)) (lf 55530505150469) (lf 123710025195679) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 1794243) (lf 16712016101)) (node (node (lf 99516339626131) (lf 117657408552976) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 14430134419) (lf 2023635)) (node (node (lf 10551960982613777399830) (lf 16912449571) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 7084401006900703232156) (lf 16711885001) (lf 139105000063164)) (node (node (lf 96218610196615) (lf 15301640259) (lf 96218610196615) (lf 96218610196615)) (lf 8412634141899923931268) (lf 15101321425) (lf 3522857))) (node (node (node (lf 110512261111943) (lf 3424613) (lf 110512261111943) (lf 110512261111943)) (lf 16040583343) (lf 8707854109071898083468) (lf 1958123)) (node (node (lf 30238650327047) (lf 126454307012636) (lf 30238650327047) (lf 30238650327047)) (lf 1107986125593821334) (lf 990910679573217428) (lf 7852564565)) (node (node (lf 15101075613) (lf 138549740404776) (lf 15101075613) (lf 15101075613)) (lf 106115691405471) (lf 53332555702301) (lf 8120967233)) (node (node (lf 26940786663433) (lf 136352864600136) (lf 26940786663433) (lf 26940786663433)) (lf 118210990497927) (lf 107598382910851810972958756) (lf 3473717)))) (node (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 1433773) (lf 136354475212896) (lf 1433773) (lf 1433773)) (lf 99135754527527676485877768) (lf 131407143297191)) (node (node (lf 927837190414786694) (lf 3506547) (lf 927837190414786694) (lf 927837190414786694)) (lf 7084346957107568115856) (lf 1712209) (lf 16040911023)) (node (node (lf 1777815) (lf 136350046027806) (lf 1777815) (lf 1777815)) (lf 12685107355) (lf 53332287348821) (lf 1117028512710705334)) (node (node (lf 55528894275589) (lf 117659958689846) (lf 55528894275589) (lf 55528894275589)) (lf 811075) (lf 9298167940976811278492) (lf 3522833))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1543577607) (lf 1543577607)) (lf 90673421238059478307602444) (lf 745549) (lf 57731139051561)) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93089501971846011145191444) (lf 8265082710607389065360) (lf 974947)) (node (node (lf 51131384569883) (lf 14362001443) (lf 51131384569883) (lf 51131384569883)) (lf 106115557187765) (lf 136903762043081) (lf 8255135803)) (node (node (lf 8412526040113556504708) (lf 12885778496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111747322053) (lf 122610245099679) (lf 3522847))) (node (node (node (lf 1122313) (lf 3293533) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 7315529805) (lf 136904835899561)) (node (node (lf 14295474325) (lf 136349106503696) (lf 14295474325) (lf 14295474325)) (lf 93694038668630720082395158) (lf 51133264076821) (lf 2056371)) (node (node (lf 122608365592719) (lf 105564391079976) (lf 122608365592719) (lf 122608365592719)) (lf 35738356211759) (lf 14967087323) (lf 1007727)) (node (node (lf 127004935774343) (lf 1925315) (lf 127004935774343) (lf 127004935774343)) (lf 47834058006599) (lf 15101272273) (lf 3260715))) (node (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 7449747535) (lf 68726792429613)) (node (node (lf 10256632915856606773254) (lf 10603487262) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 31339772813353) (lf 1761367) (lf 991351)) (node (node (lf 1335331) (lf 13087703092) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 68725718556701) (lf 3195139)) (node (node (lf 89464347826474012186542088) (lf 125358553464916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007486173319) (lf 130307766132901) (lf 3408183))))) (node (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 138552693194836) (lf 128104447385737) (lf 128104447385737)) (lf 8486466157489704943750) (lf 1044961022799544484)) (node (node (lf 774704907479523460) (lf 3539303) (lf 774704907479523460) (lf 774704907479523460)) (lf 11215908654132681343016) (lf 14027448519) (lf 16980484301)) (node (node (lf 12282224791) (lf 105563719991326) (lf 12282224791) (lf 12282224791)) (lf 35737953542185) (lf 103367511432038939215151126) (lf 974935)) (node (node (lf 1351843) (lf 125356405981236) (lf 1351843) (lf 1351843)) (lf 35738356260913) (lf 139103322218715) (lf 3326211))) (node (node (node (lf 78582687194285503361908741) (lf 3375433) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1532079) (lf 136354743648356) (lf 1532079) (lf 1532079)) (lf 128107132035271) (lf 9076870068535266164902)) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (lf 3959873587) (lf 53331750363153) (lf 15906709713)) (node (node (lf 118757323341960) (lf 12080930868) (lf 118757323341960) (lf 118757323341960)) (lf 35738222026805) (lf 66526426882121) (lf 136905708339416)) (node (node (lf 125905692598437) (lf 15772074038) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 53332690001951) (lf 3162391))) (node (node (node (lf 4765048839) (lf 3539285) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 1695949) (lf 128108608659625)) (node (node (lf 29139004465157) (lf 10939924496) (lf 29139004465157) (lf 29139004465157)) (lf 93091568025198314593222676) (lf 6107619411) (lf 1007667)) (node (node (lf 10478164998020038557708) (lf 15302156388) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 106115557138589) (lf 15101272277) (lf 8389500989)) (node (node (lf 56628540153895) (lf 13423370312) (lf 56628540153895) (lf 56628540153895)) (lf 125907571875973) (lf 1004422578034032798) (lf 3227943))) (node (node (node (lf 40133315338245) (lf 3473761) (lf 40133315338245) (lf 40133315338245)) (lf 11879702695) (lf 14027432133) (lf 136904835670185)) (node (node (lf 117110136348821) (lf 100066027552796) (lf 117110136348821) (lf 117110136348821)) (lf 93696104730988573316399126) (lf 102762974708232082422267924) (lf 8389599349)) (node (node (lf 1302673) (lf 117659019165736) (lf 1302673) (lf 1302673)) (lf 4228341815) (lf 1810525) (lf 1024121)) (node (node (lf 8486322024707362447522) (lf 116561655005256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 56630687948871) (lf 15504023779) (lf 3457327)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 15772336214) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 40136939708425) (lf 61029808365607)) (node (node (lf 17043571204103) (lf 3211631) (lf 17043571204103) (lf 17043571204103)) (lf 12953460911) (lf 14966972615) (lf 139104127590573)) (node (node (lf 14429905047) (lf 116558836432926) (lf 14429905047) (lf 14429905047)) (lf 1531963) (lf 9076798002144061571270) (lf 7986667575)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 12953575613) (lf 139103322218709) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3490121) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (lf 119310502109321) (lf 57731273498697)) (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (lf 12550840499) (lf 14027448465) (lf 1071986469257216176)) (node (node (lf 837756402579759250) (lf 12886237248) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977629) (lf 123709622509781) (lf 16712007896)) (node (node (lf 99517413499013) (lf 13087801408) (lf 99517413499013) (lf 99517413499013)) (lf 46734143692805) (lf 6376054863) (lf 3440925))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 1695939) (lf 136904835915977)) (node (node (lf 10182836931262867980292) (lf 9664225296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 99517749035156) (lf 14698586323) (lf 111830139851395718072385586)) (node (node (lf 14832345237) (lf 1925283) (lf 14832345237) (lf 14832345237)) (lf 139100905971885) (lf 136904298930377) (lf 139105067049149)) (node (node (lf 88858040197222780681601030) (lf 14362894422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125908377182341) (lf 6510321753) (lf 3424553))) (node (node (node (lf 9740205138888510980100) (lf 3342691) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11745419407) (lf 15906480325) (lf 876643)) (node (node (lf 30238650327059) (lf 117658213859356) (lf 30238650327059) (lf 30238650327059)) (lf 855784546461073558) (lf 121510599237781) (lf 8389566565)) (node (node (lf 1581213) (lf 11275165736) (lf 1581213) (lf 1581213)) (lf 4228309023) (lf 53332555767885) (lf 991297)) (node (node (lf 31338833174565) (lf 126457259802696) (lf 31338833174565) (lf 31338833174565)) (lf 127007486189767) (lf 57731139018789) (lf 3375413)))) (node (node (node (node (lf 873787397950718084) (lf 3522881) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 483375) (lf 126458870415456) (lf 483375) (lf 483375)) (lf 99135754527527676485877828) (lf 108203214755541699262988326)) (node (node (lf 113811198697607) (lf 3359091) (lf 113811198697607) (lf 113811198697607)) (lf 12953460905) (lf 14966972559) (lf 7449927727)) (node (node (lf 1237141) (lf 126454441230366) (lf 1237141) (lf 1237141)) (lf 94905178124558541550665754) (lf 9076798002144061472918) (lf 16577781975)) (node (node (lf 55528894308389) (lf 13087719478) (lf 55528894308389) (lf 55528894308389)) (lf 565315) (lf 139103053717661) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (node (lf 4094009381) (lf 16912449643) (lf 4094009381) (lf 4094009381)) (lf 8560262138234951729288) (lf 57731273269289)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 15101206729) (lf 958563)) (node (node (lf 1286173) (lf 13423108168) (lf 1286173) (lf 1286173)) (lf 68723570810909) (lf 123709622509769) (lf 8389615675)) (node (node (lf 6641602578041397330052) (lf 123158187999296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042021381) (lf 123710025162959) (lf 3408159))) (node (node (node (lf 13355901063) (lf 3440987) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 1925339) (lf 15638241481)) (node (node (lf 117108525670547) (lf 123154966773776) (lf 117108525670547) (lf 117108525670547)) (lf 31339772698647) (lf 8043744303020015894674) (lf 2023603)) (node (node (lf 10551960982613777399822) (lf 16912769148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 9298023808194401632412) (lf 1794139) (lf 139104999932092)) (node (node (lf 127005338443943) (lf 15302418532) (lf 127005338443943) (lf 127005338443943)) (lf 8412670170696942895236) (lf 123709890961617) (lf 3162411))) (node (node (node (lf 11342520453) (lf 3457381) (lf 11342520453) (lf 11342520453)) (lf 16040452239) (lf 1695823) (lf 1925347)) (node (node (lf 47830836371463) (lf 10469859356) (lf 47830836371463) (lf 47830836371463)) (lf 1107989974220062870) (lf 972894631594852500) (lf 7852564533)) (node (node (lf 1581201) (lf 100067638165556) (lf 1581201) (lf 1581201)) (lf 106115691372719) (lf 68725987057693) (lf 1729450434685042752)) (node (node (lf 31338833174537) (lf 138551887888456) (lf 31338833174537) (lf 31338833174537)) (lf 127007083520135) (lf 107598678058756990325784612) (lf 3506485)))) (node (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 1417379) (lf 138553498501216) (lf 1417379) (lf 1417379)) (lf 99135754527527676485861384) (lf 9076870068535266394310)) (node (node (lf 927837191354318991) (lf 3539315) (lf 927837191354318991) (lf 927837191354318991)) (lf 1466419) (lf 53331750412361) (lf 16040714415)) (node (node (lf 1220745) (lf 138549069316126) (lf 1220745) (lf 1220745)) (lf 16845873339) (lf 48934106603593) (lf 2039929)) (node (node (lf 88253503491431971867082756) (lf 123157516910646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1614019) (lf 1826911) (lf 3391763))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 745551) (lf 66527500509225)) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (lf 93091568025198314593337380) (lf 1728595) (lf 974931)) (node (node (lf 10478020865789331144716) (lf 14362632278) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 139101174472891) (lf 14564384969) (lf 16980599003)) (node (node (lf 1368103) (lf 15772155968) (lf 1368103) (lf 1368103)) (lf 125907840344261) (lf 122609976598687) (lf 3178789))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 22541129293831) (lf 22541129293831)) (lf 4228243471) (lf 6241755205) (lf 128108474212521)) (node (node (lf 12147925125) (lf 86871887822876) (lf 12147925125) (lf 12147925125)) (lf 93696104730989123407855654) (lf 51132995510293) (lf 1859795)) (node (node (lf 8191210140077751713934) (lf 11274838056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356211743) (lf 14832853147) (lf 1007679)) (node (node (lf 100617059360903) (lf 16643981379) (lf 100617059360903) (lf 100617059360903)) (lf 56630151028807) (lf 1013431976714764496) (lf 3309867))) (node (node (node (lf 15944059559941) (lf 3408231) (lf 15944059559941) (lf 15944059559941)) (lf 26941189333009) (lf 6375989319) (lf 13429788191944845393964)) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (lf 66524279136309) (lf 48934106488855) (lf 8121147495)) (node (node (lf 303139) (lf 109963242962996) (lf 303139) (lf 303139)) (lf 105015642808479) (lf 105181121531399715726983196) (lf 3227907)) (node (node (lf 89464347826477860678582280) (lf 126458065109076) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023044231) (lf 128108474179749) (lf 3473719))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28f6186830312b5 0x28fe1f085230a05 0xbbe17786d705ed 0x141a17bc2ad05e5) (w 0x194c21a4a418982 0x290e4598872886b 0x141628586bf0a09 0x2122285c3470599)) (q (w 0x291641386bf9172 0x200430b86cb05c5 0x21443c787911106 0x18dc0e38505109e) (w 0x1fea3c7c70f07c2 0x70416f4a479172 0x1f6c0d0821b06da 0x1dfc3bd87810f7e))) (q (q (w 0x68638480030ef2 0x1efe36b86e10c41 0x13d4340803507a9 0x133c39f875309e6) (w 0x2d605a812e9493 0x1b3428341498292 0x1b6c27a4a4b8d82 0xa841704a4d8ea6)) (q (w 0x1392528c0f9149f 0x5a529c4c10a3e 0x22da52ac0d101be 0x3e428448b79172) (w 0x295e260870f0a3e 0x144628886d50a2d 0x13da28bc5b707da 0x296e0748a59878a)))) (q (q (q (w 0x261a52ec6c30ec9 0x1d5252fc9910d02 0x1b443a94a618692 0x270c0b6891e94c7) (w 0xdec1164a65943e 0x178c309437586ea 0x15342aa89e686f7 0x27d42a58a0494cf)) (q (w 0x154c4f54a6994ce 0x15444fa4a6b8aaa 0x1eb2536ca6b143a 0x38c27a47ad9166) (w 0x29c6333872e94df 0x29ce42488b91079 0x184a53ac50309c6 0x130453a4a5d94ba))) (q (q (w 0x1fcc45387ae94eb 0x29e6459881094ef 0x5ec53dc1691225 0x29fe45c886094fb) (w 0x140c540ca7309cd 0x130437585211507 0x1e5c44b86ce950b 0x27ac2a589fa912f)) (q (w 0x15442a389e6950f 0x229c3f94a87950e 0x27ac29f8a088fe7 0x14ec2a889e89513) (w 0x29f44db4a899512 0x2a360b589069517 0x213a547ca8b02f6 0x1fba548c883112a))))) (q (q (q (q (w 0x2a5616f8a93948e 0x2a5e4d48a711331 0x256a54cc6c90bed 0x22f43b24a97952e) (w 0x20fa54dc8810f1a 0x2a7e4318a9d9166 0x130428e85d109c6 0x2a8e43085d09543)) (q (w 0x180a552c6810c05 0x29fc4244aa78cbe 0xb0a554c5d114ff 0x29dc1624aab85fe) (w 0x21ac4344a77828e 0xe3453c87f090d3 0xbca556c2bd14f3 0xfcc28a4aaf8e36))) (q (q (w 0x210645388409563 0x2ace0a384e90f5e 0x174255ac5b90a25 0xef42794a9f953e) (w 0x26c42a889b6877b 0x2ae61fa8510956f 0x203a542c7011509 0x18b450a4abb9172)) (q (w 0x2afe0b788de957b 0x203a3d4c7a901f9 0x1fcc1634ac1948e 0x2ab41c686bb1026) (w 0x2ab6330872e8fe7 0x8b2561c6d70599 0x15544c74ac58522 0x96c16f4ac792fe)))) (q (q (q (w 0x1fec16f425f84be 0x2aae1508aaa8ff7 0x2b262b3867b0eb1 0xaf616386bb0579) (w 0xb1e4b280e312b1 0x2b2e4bb80e31335 0x2b3633387150e59 0x2b3e4c780e31409)) (q (w 0x1d52568c6810eb5 0x1e443d84ad38dba 0x281c07189908f23 0x1f7c42f88388f63) (w 0x1caa41cc21b088a 0x27d44f48ad58e26 0x2b660ec82f495af 0x28ea56dc7150e55))) (q (q (w 0x199c3964add8ed2 0x2b8614b839495bf 0x1d5a571c3f5002d 0x1ae42754ae58692) (w 0xc943ab44e389c6 0x5060a0813f0ace 0x13ae10d87890fc1 0x1f8617f8a951555)) (q (w 0x229254ac7130e59 0x13d2573c7f11166 0x1c0c3f04ae9899a 0x16410747e18542) (w 0x2bb60ec82ee95d7 0x1d5a577c6cb0bed 0x1d041164af186a2 0x2bd62cb84f495e7)))))) (q (q (q (q (q (w 0x2bde21b84670871 0x1fc257cc23f0459 0x278400b47f19166 0x1a1c3ad4afb92a6) (w 0x1fda57fc59915fb 0xb0c580c84510d6 0xbec582c4e71607 0x2842583c6f90542)) (q (w 0x27a2584c53f0aaa 0x2c2658489f50a82 0x2c2e43b88951085 0x5a586c5f709ce) (w 0xd441664b0f856a 0x2c4e0e982ee9623 0x2c5616286cd09d1 0x2c1258bc86b1089))) (q (q (w 0x5ec4bc4b198df2 0x2b8a58ec9851637 0x5ec4d94ae38742 0x26d2590c9fb163f) (w 0x2c965048b2382f6 0x26da593c2970425 0x244a594c17102de 0x6241074b2b82c2)) (q (w 0x19ec3ad4b2d830e 0x2cc62d98ab8965f 0x21f2599c5b90a21 0x2cde4388b359172) (w 0xbd259cc6810d55 0x185a59dc6d50dc6 0x1cfc2b24b3d966e 0x2d062c885de967f)))) (q (q (q (w 0x86a5a1c6cd09cd 0x1dbc4db4b458fbe 0x194c0ee8210968f 0x2d2e2c98af09693) (w 0xbd25a6c4910d41 0x76c38c83f7161e 0xa440d28212961f 0x1a2414986b48523)) (q (w 0x1541458210969f 0x2e41578115045a 0x5a05cc291165a 0xbd247fc8ff1216) (w 0x62c495890b8e36 0x9243564b518312 0x2c425a9c6650426 0x40400b4b11855a))) (q (q (w 0xa5c1084b558216 0x229c45a4b578cca 0x2d6e388872696b3 0x204a5aec36105bd) (w 0x214a3e7c7cf114e 0x204e401850d0f2a 0x140a5afc3c30c0d 0x1b341604b618b4a)) (q (w 0x2d962b384f296c7 0x21945b3c8a71055 0x20ac20e4b69883a 0x1e36432806b0f1a) (w 0x1f6c415c8a10efd 0xd3c1164b6b8006 0x2dbe1668b6d8682 0x1114001882b1069))))) (q (q (q (q (w 0x2dc638887289057 0x6bc167461b8c36 0x2dce15082be835f 0xb3a5bac8a11069) (w 0x1c1c5b04b77855a 0x2dee3cb884916f3 0x2df641f88b31051 0xbec5bfc2a105bd)) (q (w 0xd4c1164b818e12 0x1e243c34b838686 0x1e2615880bc8f0f 0xb341be82450459) (w 0x2e1615682f7059e 0x21425c3c2b30dc9 0x2e2e4008b8990d6 0x7e206ac0d51621))) (q (q (w 0xacc1164b8d832e 0x3960728b10971f 0x13925c0c3611701 0x2e4637c85730196) (w 0x2e4e0cb863d0bed 0x2e564dc83ad1361 0x2e5e260870f0a05 0x2e6635982430d55)) (q (w 0x14125cdc5330e4d 0x1c3c5284b9d9716 0x2e7e5c582e294a3 0x1382417c86b105d) (w 0x210445a4ba1875a 0x1e043bf80029083 0x1e5e3cb87fa8f03 0x1c1c2728a7316c1)))) (q (q (q (w 0x99c1ca47fb8982 0x12f435548b584da 0xb0c36684e496c3 0x2e9624e86aa9747) (w 0x1ab4359846b0d21 0x16942d48910974f 0x25fc1d689869753 0x26841d689989757)) (q (w 0x7845c782f2975b 0xdc1eb4b8f8312 0x2ebe15682ca87af 0x200a3eac7950fa9) (w 0x75c11648038f2a 0x1e563ca87f89763 0x86a3fccb6b0435 0x1b2c16f47db8fb6))) (q (q (w 0x2ece41a844496d7 0x26c25dac33d0459 0x290c3e64bb78ee2 0x2eee01982cc9773) (w 0x25e25dec2450599 0x22544164bbf8ee2 0x2df65be84e6905b 0x25725e0c68f0c09)) (q (w 0x15bc2704bc38ee2 0x1dec3bc8002978b 0x23ec2b984e48ef3 0x1f4644a87d08ef7) (w 0x14225e3c4c116f1 0x1dc44e14bc9973e 0x2f361d384e09797 0x35606a80e5002d))))))) (q (q (q (q (q (q (w 0x2f3e387835f05c9 0xb7617286c105b9 0x2122172c5490805 0x1dc44d946c19576) (w 0x2f4615082e29577 0x6240f282ad16dd 0x2f4e3b4897496df 0x5a5eac3cf0c0d)) (q (w 0x18f40fe4bd7806e 0x16944b34bd9832e 0x264c0ed895c97b7 0x1c9c5cd82e497bb) (w 0xc0448042e58742 0x15cc3fd4bdf920a 0x1cb25f0c0cb0df2 0x15543974be38a9a))) (q (q (w 0x2f9e45c87ca97cb 0x2f225f4c5550e4d 0x2c2c2724bc98e1e 0x13342894beb8be6) (w 0x276137809c97db 0x1c3c1738b8b0a11 0x2ed61a28bb497df 0xb025f8c0bb09ad)) (q (w 0x154c3964bf39526 0x2fde1d384fa97eb 0x21c25fcc4cd09ed 0x1b2c2f94bfb9172) (w 0x2fba5ffc2c317fb 0x1ab2600c36f01f2 0x2ab2601c6b308d6 0x2fc43724c058a9e)))) (q (q (q (w 0x19e422b867713ba 0x2fc62be8a5293bb 0x1b5c3aa85fd0595 0x17f6397872b0da2) (w 0x2b52603c6550e51 0x2eec5d74c098a72 0x15f42724bbb855a 0x303625b86b09817)) (q (w 0x303e095812d1071 0x1caa608c4b70865 0x19243944c138a8a 0xe0260bc711182b) (w 0x21d260cc21d0442 0x16dc2874b5996b2 0x30763ea81fa9837 0x307e26985b30a1d))) (q (q (w 0x1c6c08884d50a29 0x290453984e49843 0xd2451c8bb49847 0x309e1d38608984b) (w 0x2e54614c6f509cd 0x2a442844c2b9372 0xabc0dc82ca985b 0x22cc43f4c2f8442)) (q (w 0x30ce33089989863 0x30d602b805905e9 0x30de30b81ef0be5 0x30e634a86971071) (w 0x303261dc12b0285 0x1b2430b4c0d8cf6 0x30fe25b843a987b 0x106a620c0370371))))) (q (q (q (q (w 0x193c3964c43948a 0x9b40f44c458a9e 0x1b8c59d82f3188f 0x312e364850c9893) (w 0xbd41798c35188d 0x1422623c10f0a2a 0xf8428f8a5314e6 0x1caa529c4c10e16)) (q (w 0x19540dc4c4d8aa6 0xb340158245189f 0x1b342864c51859e 0x314e3ff884f05ce) (w 0x178c30b8883112a 0x19544d889b907c2 0xb9a62ac62b0cc2 0x22f43ff87650d8e))) (q (q (w 0x220444188a7112a 0x3e42d88c5498af 0x71c5468c5586de 0x1c4c38a89b51326) (w 0x31664dd8c4d0df6 0x1cba62dc5530e5d 0x185a62cc55318b2 0x2144365886b110a)) (q (w 0xcdc2be8b1498bb 0x31745f74b158196 0x314a5f7c70b0a12 0x314e1b780f90b62) (w 0x156a62bcc570c29 0x21043a44c5d825a 0x317e45388749083 0x64c3a48b590be5)))) (q (q (q (w 0x27ca3a4c6ef0cfa 0x2c2c2f84b598cc2 0x318e33d875498c3 0x50c42a88b90f55) (w 0x3196263812d18ba 0x220a633c6551341 0x30c441f4883912a 0x2eac28f84e6907f)) (q (w 0x3162618c4090982 0xce43a44c5982f6 0x1d260878b508673 0x2f9c43e4b51988e) (w 0x311e33089e697cf 0x1fe2634c091181d 0x4ac094808f0122 0x1382635c15502b2))) (q (q (w 0x2c52636c57d14e6 0xbd258ac8430fea 0x1caa637c1bf01da 0x31ce2a98c718e22) (w 0x316263ac89510ed 0x1b741664c5998e6 0x159c05f875718ef 0x17e263cc4e109ce)) (q (w 0xb340c786dd18c6 0x1fdc1624c7b85a6 0x21145c9886b0d96 0x32c44a84e110ee) (w 0x65c1d68b150afa 0x2c560f082f0908b 0x2f5a63ec6bf1145 0x2ee27a84fb0176)))))) (q (q (q (q (q (w 0x2f5e014802b05a5 0x2ed461287671469 0x18fc31a89ee98ff 0x320e34087549903) (w 0x2122642c7551471 0x14245fdc5f717f6 0x321e2f183e1075a 0x322651a8305134d)) (q (w 0x13da57cc26915f1 0x1b841654c8b81c6 0x323e37082ce991b 0xa648c4cd1915) (w 0x20460747878f0e 0x28ba649c143028e 0x16cc2884c95838e 0x326613a86b0992f))) (q (q (w 0x2fba64dc06b083d 0xc641c04c9d87c2 0x32863b589c0993f 0x4b44154ca382f6) (w 0x329e0da82ce994b 0xecc04781291949 0x1ee42fb815902aa 0x11dc45c88a710e2)) (q (w 0x101c424884d0bc6 0xf6c325850d145e 0x28cc25b84330876 0x13044a889df13c2) (w 0x552652c6f51422 0x139c270813b8276 0x22e4453883d0f72 0xeb42838849109a)))) (q (q (q (w 0x32a637a84c10a3e 0x12dc652862b0875 0x32965088ca913ea 0x329205dc58f0175) (w 0x28441b187070b62 0x32ae13882f0994b 0x2ec5138ca51409 0x64653818f006e)) (q (w 0x42c0878b55059e 0x278407681170236 0x23e40b5891d055a 0x32960bc88dd02e2) (w 0xab417b826d05e9 0x13c024849a995b 0x116405e869f002e 0x161c2ed85d30266))) (q (q (w 0x12634087530b22 0x49c167802b0372 0x32be116817102d6 0x21ac4388885186d) (w 0x18c442488511172 0x20c0a04c378bc6 0x20d415584450256 0x1dfc42f88a10fda)) (q (w 0x1fc01341418f0a 0x1b3c0a08003076e 0x29740fb875d0d2a 0x1ebc44d87930c2e) (w 0x225440c887f1176 0x21dc43d88b3114e 0xc042f9887310ea 0x1bd42f1863106c6))))) (q (q (q (q (w 0x86c26d8c3a8283 0x1eac43887df0be2 0x21f43c288b910be 0x6640c986170006) (w 0x140c078814103de 0x11642ab8c370a1a 0xfc4358867b0d0e 0x130401d85b1096e)) (q (w 0x1bd42f1863107b6 0x19a425686b28283 0x7b451381410802 0x277c4f08a351466) (w 0x5065178a1112a2 0x1a043a985db0d61 0x9d4139805b0282 0x2b3c0ef82ef04d2))) (q (q (w 0x32bc05f811f14aa 0x1b5437d87190e36 0x9446528cad0da2 0xc941a78341045a) (w 0x278451a82b703da 0x270418089a9055a 0x24746518a3b02f6 0x23740b888f902d6)) (q (w 0x1b443aa414182f2 0x7be60c868905ee 0x1d040fbccad0459 0x1a043aa85578da2) (w 0xab416581ef0372 0x45c51a81ed03df 0x5ac0a082cd01be 0x270418089a9055a)))) (q (q (q (w 0x5066518a3b02f6 0x30422edc7671385 0x178c4d8861707b6 0x7840fd89bb00d6) (w 0x8f23bfc9b9037e 0x32a404089b1181a 0xd6457c827518d6 0x26f44d6892d137e)) (q (w 0x317441547df831e 0x13940e4875d0186 0x159c30b861308ee 0x10cc3a983db080e) (w 0x26c41d9867b096e 0x178c64385f70be6 0xbc436887191376 0x215c442877f0fbe))) (q (q (w 0x1f8c41e88710f72 0x22e4453886b0f96 0x2904424884d10a2 0x8b44d984c10a42) (w 0x1d9c4e183410176 0xb3c0d7818f006e 0x24b44df89af064a 0x6407689bd135a)) (q (w 0x26e4374863b0e02 0x16c447482ad194e 0x1dfe15682cd136a 0x2c523efc5e30c29) (w 0x1f7c4dd87e38e32 0x221463583590ec6 0x2144453886b0f72 0x26cc2908a41109a)))))))) (q (q (q (q (q (q (q (w 0x270c1a080bb045a 0x26bc16781af0ece 0x26f44d6892d137e 0x26e4380801901da) (w 0x16c447482ad194e 0x1dfc0f98283059a 0x5c40bc811b119a 0x43c4da8107120e)) (q (w 0x2d5465389b90c76 0xab44d7810b14aa 0xc340bd83051326 0x32b464f40bb8282) (w 0x1b5402441af85ee 0xd041168cad0da2 0x5c40b589bf135e 0x7b4093802b0372))) (q (q (w 0xab416682cf048a 0xbdc36a80bc8093 0x1241ab8319063a 0xb34167824502e2) (w 0x32bc1ab4049855a 0xbd459d83190da2 0x12400b804d05de 0xb3c16682450056)) (q (w 0xab44df81ed024e 0x26e2024c171135e 0x7ce33d8681186e 0x20f427285670ea6) (w 0xf6c28188491172 0x16c4260852100b6 0xbbc4dd89b504e6 0x77c36887190e36)))) (q (q (q (w 0xc341828993195a 0x7ba3bfc6eb0dfa 0x26fc0f6877f16da 0xc3448383051326) (w 0x47c52a89b30bb6 0x12405f80df01c6 0x2ec1828993135e 0x5040bd830d02d6)) (q (w 0x2ee5de82ce8093 0x50600380050229 0x313a0f7cb890a19 0x26623bfc2cf0176) (w 0x195433089a11952 0x1dfc06d8acb11ce 0x2f7c2d883630282 0x3164180899d02d6))) (q (q (w 0x1cbc15b81ed01da 0x1c5437d86d71812 0x1223bfc0490e56 0x314409347b998b2) (w 0x21265be841a906b 0x1bd41f0851f00d6 0x19844d08999175a 0x2b2c260862b0caa)) (q (w 0x5e44658835017e 0x1ee4180899d1346 0x1b5c38887150efe 0x1243978c090e56) (w 0x264a024c2b703da 0x26a23bfc9c1060a 0x1dfe3bf830d0602 0xbc23dcc819102d))))) (q (q (q (q (w 0x32a438c81e106b2 0x63c5b68c871376 0x35416782cd11d2 0x16c43b389b91386) (w 0x4645aa8907194e 0x146c07681070216 0x1bac4df89af055a 0x2a3240bc7010982)) (q (w 0x99c17748358b62 0x1a7c3588af9109b 0x16442c385d708b2 0x20d428181f30ea6) (w 0x1b4438c89bb07c2 0xb345b68341195a 0x26bc156851b059e 0x1c0426086eb137e))) (q (q (w 0x14ec4da863f102e 0x172455b85471366 0x1242a9877f1382 0x154c4e085db02f6) (w 0x1220f9c17b0092 0x185a0f9c1f30242 0x20d61f088178bc6 0xd8c47c8ca9144d)) (q (w 0x247406a8ca70b62 0x41c085811916aa 0x1c1c4f082ad01da 0x19a42ee86b281ab) (w 0x1ac2428c5510aa6 0x214434087530bae 0x214613882670baf 0xbbc13482750bad)))) (q (q (q (w 0x32b4368871910a2 0xab40f682cd16da 0x284451d8a3501aa 0x29b42a38a050a76) (w 0x1dac09085530b92 0x7cc186817b0efe 0x6ba024c0490aa6 0xab41668cad170a)) (q (w 0x6be385883481ab 0xb3c27b83c30371 0x175e2ee86b083e7 0x177625b864b0871) (w 0x290241ac05505e1 0x229c44048518a3e 0x1d2616a874890af 0x24ba439c55315b5))) (q (q (w 0x24aa43ac04902f6 0xc34180895310e6 0x13d2024c04910ea 0xc3458d48758b1e) (w 0x8b243bc0490616 0x302a43ec34b067e 0x187a440c6f90196 0x1304611489b8bce)) (q (w 0x2786522841c914f 0x140a522c02d09ed 0x5ec4e04a5587c2 0x1244c783071597) (w 0x1ef243bc87310ee 0xc144bb47bd9032 0xbf44d44b15931e 0x2c5658a8b558616)))))) (q (q (q (q (q (w 0x21dc4bb83011635 0x5ec4c940498092 0x21dc18382fd1637 0xfdc2ee40498092) (w 0x11145ba881c8bbb 0x310416748778776 0x293437186890d02 0x151c2c78a6f09f6)) (q (w 0x3e44d54b7581c6 0x1b643044b7d923e 0x268a5dec753170b 0x28a25efc91701f2) (w 0x452605c9f7075a 0x6e208ac2ad0562 0x272606c031048e 0x61c606405380a6))) (q (q (w 0x79e0c481e6813b 0x101a350c6750d41 0xe8420044078742 0x10161d084048803) (w 0x100a2f4c3a50bd1 0xe7c1e844038742 0x135e1d184d687a3 0xf4a1ecc39f07b1)) (q (w 0xe7c1ea43d3873e 0x145e29b851687ab 0x7aa0f2c18903c9 0x6240f441eb8312) (w 0x1a46339869083d3 0x6da0dcc1870371 0x61c0dd41b7830e 0x6f60c381bc8377)))) (q (q (q (w 0xbda5a6c6751699 0xe7c1eb4c0d8e2a 0x2e6e3898b9a87af 0x3242608c7150e51) (w 0x61c57c4c238a6a 0x142e06d850a95f3 0x73a33fc66b0cfd 0x6040e841cf8302)) (q (w 0xaae0c182aa83a3 0xfaa1ddc3970775 0x5fc0cf43eb8732 0xee61cb83b8833f) (w 0x179234cc66d0d31 0x5fc0d145e58cde 0x2aae3768aaa8347 0x2f1a5a4c0751691))) (q (q (w 0x18bc0d74bc78a3a 0x28fe3858a3e835f 0x2d723f0c6ed0fc1 0x1bdc5c94b5d8e12) (w 0x2f3e07c8bce9727 0x2d4a61bc70918a5 0x14743fd4b538526 0x2e3e38c8b8e8ff7)) (q (w 0x3122617c22b185d 0x11545244c3b8daa 0x2c3e1d08b0e9493 0x319252ec70514b9) (w 0x19b461c45ad8b5a 0x211637988449873 0x2d42620c70d18ad 0x1c1462a4b5185aa))))) (q (q (q (q (w 0x313e3858c869893 0xa0d0c17f0341 0x1df400147858f0a 0xe3c180028efb) (w 0x9a3c1c78b004d 0x1e7c05840278f26 0x1e4e3d080b08f17 0x86a058c7a30161)) (q (w 0x1f6410d479f8fae 0x86e3ee821a8f43 0x99211ec7e50479 0x1fac15542658fce) (w 0xaae3f682aa8f47 0xc5a3ebc805062d 0x20cc2224317900e 0x1f7641b84448fb3))) (q (q (w 0x156a222c83b0889 0x21bc2f2455b90aa 0x1f9644c86ce8bcb 0x1b3a3f3c89f0d9d) (w 0x22e43da46cf913a 0x1f5e45c87d68f6b 0x1e2a2adc8b90ab5 0x22cc18b478b9166)) (q (w 0x1f9645987e4862f 0x1eea132c89504c9 0x21ac3c947bb90d6 0x1ece40c87b28f27) (w 0x9a3cec8190f39 0x206405840279032 0x8f640c823c8163 0x1e7a3d3c8af0f4d)))) (q (q (q (w 0x22bc3ec479f915e 0x1df6458877c8fb3 0x1f1a3d0c8b10f41 0x228440e47c79142) (w 0x1fb6448881e8fd7 0x86a001c8910005 0x22443ee421b9122 0x201642f88208fbb)) (q (w 0x1e12403c85f10b9 0x20343cd478590be 0x1f0e40687c28f37 0x5a3e4c80d0f91) (w 0xe8c00b444f889e 0xe7e1cf80168747 0x5a406c931002d 0xe9400b43a18742))) (q (q (w 0x11262248016874b 0x5a22ac455002d 0x275c00b481992c2 0x207e4e38016903b) (w 0x5a410c9cb002d 0x279400b4833935e 0x20ee4e78016906f 0x5a42ac997002d)) (q (w 0x274c00b485d93b6 0x21ae4be801690bf 0x116200bc8d1002d 0x24cc22c4015802a) (w 0x2e005845890df 0x21ba008c01108b1 0x6342f44459929e 0x20360be880c8bd3))))))) (q (q (q (q (q (q (w 0x17921d2c18d0749 0x248c40c45e5830a 0x20764a3881c9033 0x208240fc937103d) (w 0x24bc41948219276 0x20de4ab88369067 0x215241dc93f1075 0x252c42e48559256)) (q (w 0x217e4a1885e90bb 0x5a435c92710d5 0x2e3c1774017918e 0x224628e8be090df) (w 0x211244ac44b1491 0x1c6c5a84845866e 0x2e615680b89133 0x2ffa44ec62f189d))) (q (q (w 0x404419489f832e 0x2b041c648a18216 0x17e2457c35f14a2 0x2bbc15f48b1832e) (w 0x1cc2ee48b3832e 0x18fc31d89ec8bbb 0xa9415187f89173 0x231e15e82c1032a)) (q (w 0x234632b83c30875 0x71c6244931896e 0x1c4438a89bb1326 0x2ec01581b89267) (w 0x290c459494f859e 0x2bea459c6f70fe2 0x28d40058011002a 0x12dc1e3843a92c3)))) (q (q (q (w 0x40457d497d8cae 0x3e417049978216 0x1c6431249af86be 0x200c17049c783b6) (w 0x1d0414983549397 0x1a043ad87530d6a 0xbfc52849cf8cb2 0x2b9c16049d386de)) (q (w 0x6ac15882ce93af 0x12dc332843893b7 0x8d4230883893cb 0x29262f985f70cd6) (w 0x2bbe4bf83e11311 0x141426483e30f01 0x6a41674b518a0e 0x29025f0c2ad171f))) (q (q (w 0x177a5ffc7010a42 0x1bb44c34c49895a 0x31a40ac4c4f8dd2 0x31460ac809302aa) (w 0x22be19782fb115d 0x2fce1508bf314a1 0x2062629c35f05f6 0x13e240cc10b0202)) (q (w 0xcc1654c55874e 0x30be61782af18af 0x20aa62cc81b0771 0x17da415c4c50986) (w 0x2fc36482d3031e 0x290c37a84e309c2 0x2d0c1604c5d953a 0x2bca5a1c7f1153a))))) (q (q (q (q (w 0x90e3ad87570486 0x2bce38985330e55 0x70e0e181c90ff1 0xb3401982490371) (w 0x1d6c3ab86dd0596 0xabc61782cc98cb 0x31a636d8514985f 0x7e2643c1c70fbd)) (q (w 0xb82648c18102fe 0x1f444544c9f8552 0x32be2b38b2e994b 0x185a658c7410ead) (w 0xfc42194cb3838e 0x32de2ca83bc996b 0x2c00880151065 0x32ee0e282e29973))) (q (q (w 0x5fc0c285f31289 0x32fe05f84f4997b 0x1382660c5bf0a21 0x19fa661c39b072e) (w 0x19ac3ec8cc59112 0xa243cf87e8998f 0x33261b382de8513 0x332e38b83f30a1d)) (q (w 0x3322666c2350cfd 0x1e1c4114cc9854e 0x333e1cb80230772 0x144a668c2ad0599) (w 0x2db2669c4cd0a62 0x33560c4867504e2 0xb7a66bc6cb0c2d 0x11430b4cd984aa)))) (q (q (q (w 0x95c12987de99b7 0x17cc63a88a899bb 0x1ba437f85e30e46 0xd241a388fa99bf) (w 0x338e1a48cd099c3 0x17c266dc04319b5 0xd245d74ce58bc6 0xb4436e875699cf)) (q (w 0x3334275888c99d3 0x11942f844eb8cd6 0x33ae1f9861e88cb 0x1d4a40bc6ff102d) (w 0xdc1cf4ced8cf6 0x33c634481b899df 0x2072010c02103f9 0x33ce00580150022))) (q (q (w 0x33d626685311561 0xbda67bc6ff0fbd 0x20bc4554cf98e36 0xd244ab8c2499f7) (w 0x33be0c38cee984b 0x17c265cc9bf1971 0x167267ec66b0cde 0x22a267fc4f708da)) (q (w 0xe82680c7231106 0xa045a24d03802a 0x784310427d84fa 0x4441d4d058d3a) (w 0x341e50780150016 0x7ca684c3770729 0x296c15880d90176 0x342e26184e083e7)))))) (q (q (q (q (q (w 0x1db4686c7711381 0x32563148c949a1f 0x7fa688c70d190d 0x2ee40fe4d1397ce) (w 0x2ee62f181c70bee 0x18c464384810c2d 0x321e0e3870d0bc6 0x332a68ac2350be5)) (q (w 0x8b2298c531099a 0x1d04312861f04e2 0x1d6c3ab86890db2 0x346624e85d09a2f) (w 0x192c68dc3f30871 0x347e34987649a3b 0x348625584b312c1 0x13d427b846d07a9))) (q (q (w 0x36600380d91a47 0x2eba692c7410ea9 0x39607283510372 0x1d52693c69d0c4d) (w 0x34a61168b6d0d12 0xf52695c01119dd 0x1dc44c94d2d8016 0x13dc2368d2c9a5f)) (q (w 0x200c4434d3189ea 0x1f2a69ac2df1a67 0x1f3c1c647978f2e 0x133429984f48f9f) (w 0x34e65218cfc9a6f 0x1c340e38d130c2d 0x8b2689c6310bc6 0xb2a69dc295051e)))) (q (q (q (w 0x174269ec18b030e 0xfd46814d3f90c6 0x1c346594d0387da 0x2bdc1ec84369a83) (w 0x17a633b85e89a87 0x351621c802d0861 0xb326a3c3d90861 0x3b416e4c5798ae)) (q (w 0xc946314d498a22 0xfd4089851098c7 0x353626a83a29a97 0x26d26a7c53d15a9) (w 0x146c3954d518ee2 0x315c67882ca9aa7 0x33c636886d70eaa 0x13826aac46f07a9))) (q (q (w 0xb7a6abc879162e 0x3566386835d0396 0x184a6adc1cd05c5 0x271223ec47d08f2) (w 0x35761cc8397082e 0x1caa6afc6eb114d 0x2ab26b0c7130a82 0x3b41774d638a92)) (q (w 0x1dbc4b94d65837e 0x5ec4ae8c051acf 0x6e42fe8d669ad3 0xe041794d6b8492) (w 0xab43688741195a 0x35b46b587549adb 0x2ebc62b81170242 0x25740b582ad059a))))) (q (q (q (q (w 0x1c1c6544d6b82f6 0x259c4b58d6d8b62 0x45c40c810f194e 0x359a40cc2ad01da) (w 0xd8c40c8cad0e2a 0x35ac5b68b7512ca 0x5ec48088e312ba 0x248c4b8816b02e2)) (q (w 0x135e26b86e49033 0x20666b4881912c5 0x1d4a6b5c58f09f5 0x5ec4ae4d6f8d02) (w 0x21cc4b983091ae3 0x25aa40cc81912b2 0x3e42d88ca90caa 0x2dd437d896712ca))) (q (q (w 0x154c395872f1812 0x28f417d897312b2 0x2404471895d06be 0x256c0b5817102f6) (w 0x35a44b189231032 0x28f63b589749033 0x20660bd895d1032 0x1caa6b4c4870805)) (q (w 0xeb420d4d738dae 0x14ec0848ab49aeb 0x35de34186b4956b 0x141436482d70c2d) (w 0x35e635f8b350a06 0x49a6bdc76d12e5 0x24026bec2f5009a 0x1c4c28981090b52)))) (q (q (q (w 0x167c40c8969099a 0x35fe40c896917b6 0x105c2e883a716c9 0x129c6bc882710c2) (w 0x23244b1852307c2 0xbec4ae81770cc2 0x1c44315895b12da 0x259c36a86fb0e2a)) (q (w 0x35fc579872b0e5e 0x144a5b2c81912d2 0x77c1774d79821e 0x25a45b28d7a9aff) (w 0x1db44b44b659032 0x2b6c4b94d819032 0x2cec28a4d839b02 0x5a44ae4d85821e))) (q (q (w 0x361e6c1895b05f6 0x2e446c4c16f11c5 0x169c283884b153a 0x1c3c6c3890101f2) (w 0x25a44b384c10a3a 0x25745b289651032 0x2d966c1895b05f6 0x2d926c3c0730745)) (q (w 0x256c17f897315aa 0x1dc44b44ad59b06 0x360e4ae8b659032 0x33c26c5c48f0809) (w 0x1da44ba83490caa 0x36366bd872f0e56 0x25b26c7c0f917fd 0x25726c8c9630c66))))))))) (q (q (q (q (q (q (q (q (w 0x2b544ac8b651b1a 0x6e256ac81912d2 0x181a5b2c0370bfe 0x206c1dd4d8d991e) (w 0x2ec0dc481b8ef2 0x25ca6cac2cf1b27 0x360656a85551b02 0x129c4b583ad1541)) (q (w 0x19544ac85730196 0x1ca467188e31192 0x25d4090816f02ee 0x259c4b28bdb0ed2) (w 0x2a862a087150a9a 0x28fa6cbc7bf05e1 0x2a846bd4c3d987a 0x25a456a8d8112c6))) (q (q (w 0x6c43024aa19032 0x15046bd4d998d0a 0x2b5440c896917b6 0x15cc06588a697b7) (w 0x259407c86f91b37 0x25cc2a0854d12ce 0x146c40c896905fe 0x2f6c550895b15aa)) (q (w 0x5a4480816f11c6 0x25641a48bd29b3b 0x2a844ad87091b3a 0x21425e9c81912d2) (w 0x15044b34d9f81f2 0x3686381870f12e6 0x232625381771191 0x3e46d1c6bf10a1)))) (q (q (q (w 0x5a42e8890110c2 0x15042a6896712ca 0x256c6d08bdb0a36 0x258c4648ad51542) (w 0x35ec40c89691b02 0x3552464c81912d2 0x1d6427c80370c02 0xb4c16686dd0dc6)) (q (w 0xb1e15b8965058e 0x1b742b9850b11c5 0xb1e2b38757058e 0xb1c4ba85771b11) (w 0x360440c89691192 0x36744ac42c797a6 0x2a844ad8da1058e 0x1882163cd8315aa))) (q (q (w 0x2e8230dc61f0c36 0x179c30248198dea 0x210c63a85f69193 0x2b5613a8caa9543) (w 0x29025d0c4cd0a29 0x20d46064bd38e16 0x6ba41ac2ad0e2a 0x12743584bdb966a)) (q (w 0x35ee02a81e89957 0x360638886430e51 0x331a354c6a90729 0x2a443094d838472) (w 0x298c6034d898a0a 0x1b743a94d9d8d02 0x36961f0841c9b43 0x1cb26d3c707114d))))) (q (q (q (q (w 0x2d9229ec65b0a7a 0xeb4586472d8176 0x1bd42f1862f16cb 0x150c1e184f29b53) (w 0x36b660289689b57 0x5526d7c58f0eb5 0x19244b64db1827a 0x36d663084e69b67)) (q (w 0x138a6dbcc1712d9 0x177a6dcc529075a 0xb7a6ddc5b70952 0x228a6dec1810306) (w 0xd841704dbf948e 0x13cc01a84f49b83 0x15c43788cc29b87 0xb341588cee9b8b))) (q (q (w 0x18ac3944dc785a6 0x372e25b85de9b93 0x198c4ec8cb312bd 0xe741cc862b0c92) (w 0x2c041604dcd9106 0x1db40bd89d09b9f 0x29be2a38a6e9ba3 0x374e25b85370bbd)) (q (w 0x26b26eac76d13a1 0xfbc30f4dd78ede 0x376e0d582d29bb3 0xb02675c71719d5) (w 0x5a40984ddd8196 0x37446eb413182de 0x377e38b85149ba3 0x1d6a6f0c249036d)))) (q (q (q (w 0x1ec0934de3869a 0x2ac638b8ab09bcb 0x32ce1ce83991965 0x13da574c53515d1) (w 0x35146a34de78786 0x37a61a587549a8f 0x2f1a4e5c9cb10a5 0x13844e6883d0d7e)) (q (w 0xe6c1cc851b0a82 0x59409a4deb872e 0x37b63ca887a826b 0x14526f7c6d509ed) (w 0xb026f8c513091e 0x170a6f9c8970fde 0x37d62898515091e 0x13da6fbc54d0e55))) (q (q (w 0x13d26fcc4f508da 0x18dc6594cff99fe 0x163427d4cb38e1a 0x143c02b85129bf7) (w 0x37fe1fd85109bfb 0x25ea700c7130e51 0x1eec4004e038df2 0x381e2948dc49c0b)) (q (w 0x382638985390e4d 0x1452705c6810c09 0x19543974e0d80aa 0x1a0434383d49c1f) (w 0x24260b589089c23 0x180a709c80316b9 0x15545564e158786 0x233c14c86b29c2f)))))) (q (q (q (q (q (w 0x184c24e84a70d26 0xe741cb8399082e 0x233e2aa8ade8533 0x2bd256fc0710421) (w 0x1b6c3ab4e1981ba 0x387631f87229c37 0x37f26ebc17b1bad 0xb8270fc6d10db6)) (q (w 0x1f92702c1551c0a 0xa841604e218542 0x12c41df84329c47 0x389e14b86b49c4b) (w 0x13ea714c34915a1 0xe8a715c0e30786 0x135405e4e2d89a2 0x38be08180d10562))) (q (q (w 0x2cc628b8b310021 0x38c6182863b0e45 0x38c2692c6811a49 0x4346ff4e318e06) (w 0x25f2719c5b71bff 0x3894598497d80f2 0x2cc6039810d07ea 0x389637585210e45)) (q (w 0x181a71ac4d11bcd 0x16cc59f4e378bce 0x38e66e784e6967f 0x1d4a71dc7e50ff9) (w 0x11ac71ec4f30db6 0xfcc3134e3f88ce 0x32cc4ec4e418e2e 0x390e3308649138a)))) (q (q (q (w 0x30244e68c371211 0x257c65981c71106 0x1cbc6028663138a 0x26541cc8c7113b2) (w 0x1cba484cdd713be 0x154c4844e458cc6 0xafa484cdd713be 0x2cd430b4dd78662)) (q (w 0x392626a8ab09c8f 0x1ca2725c07b129d 0x169451f4e4d8cc2 0x22145c48d61139a) (w 0x19244af89d91c86 0x26541cd872f0cc6 0x385c4e2890913a2 0x20bc2e58d5c9c9f))) (q (q (w 0x213c4428a3f1032 0x390c4ec89d51086 0x18ac32486551b9a 0x24244e8839b0e52) (w 0x272428d8e17138a 0x15044e6870f0a9a 0x1ca22e5c9951c9e 0x172c4af8d5d8cc6)) (q (w 0x37ac0d58e028b97 0x367434085670c0a 0x257c14c862f13aa 0x220c7038cb313c6) (w 0x212c4278a9d105a 0x1c4439289d916f2 0x272438785cb0da6 0x146c2a0854d139a))))) (q (q (q (q (w 0x26541cd83991c9e 0x385c4e2890913a2 0x172e1a88ad08533 0xa644ef89091ba9) (w 0x1ad424586ac8533 0x265634f86ac9213 0x10ca334c1ed0cd1 0x43428880730912)) (q (w 0x1574202850e9967 0x37366fc859d08a2 0x2ba26eac54b1c55 0x134c2894ae981c6) (w 0x181c6f086029bd7 0x83a701c6df1bc3 0x34c71a4e0783b6 0x35f60858d7c9c57))) (q (q (w 0x301a71ac8a50e45 0x277c14c8e438e2a 0x159c6764e4f9ba2 0x1f92728c5f119db) (w 0x25ec3988e538572 0x19ec0c78b770ea6 0x17dc2b380bf13c6 0x330c2738dc50be2)) (q (w 0xe6c6fb89c90dea 0xa6438a839d072e 0x20f44388b791096 0x2dec385839b0732) (w 0x2f8a5bdc39b0732 0x148c4e489c50cc2 0x330e14c87150a3a 0x257c6e2c55514e1)))) (q (q (q (w 0x2dec3178631138a 0x30544ec4b7b9986 0x1db44ef871516f6 0x275672789d50532) (w 0x1caa4ecc55d0b85 0x277c2a082990e36 0x27364ea89cd0eda 0xa644e6887313a1)) (q (w 0x27346e889de939b 0x27562c784f2939b 0xb3a5bdc1db05e9 0xd40934c1581c6) (w 0x13c6c24cc3805a 0x170a026c71b009a 0x1c546fb4dd18896 0x2fb638d8bec9c9f))) (q (q (w 0xe3272ac0e319c5 0x3441674e57850a 0x392c0934e598356 0xc2c5218e349c97) (w 0x2dde0d58b769c6b 0x10c46a2846f07b1 0x397652582e29cb7 0x4400580151041)) (q (w 0x37c4104e5f9406 0xffc6a64e6181a2 0x353638b85110a26 0x398e0d582af0595) (w 0x1ab2562c28b1589 0x1d6c5c1869d051a 0x75c14682109ccb 0x39a638c82f09ccf))))))) (q (q (q (q (q (q (w 0xf625f4c71117d1 0x100a735c03509e2 0x39b631086230e2e 0x6bc1f081f10835) (w 0x33d638b8cf49cdf 0x6da5c3c719170d 0x180c1228e71806e 0x23a273ac6051ce7)) (q (w 0x99c1074e7786a2 0x2db41648e798426 0x185c12e81ce9cf7 0x179c4e341cf8c26) (w 0x31406687869cfb 0x161c2698b3e9cff 0x3a0652582e0967f 0x1d4c12583190459))) (q (q (w 0x41c04d4e838eae 0x14602982ef00a2 0x14e01980290411 0x26e087853b0a21) (w 0xef273ec6471cf9 0x11c28443bd8b1a 0x228c40186bf05c6 0x24a2742c0fb115a)) (q (w 0x60c6eb4e878e12 0x6ac4a24dd782fe 0x375e3798dd69d13 0x2272745cc091281) (w 0x2a44282489d8982 0x229a746c3e1035e 0x2cc4064e8f8ace 0x74c5b68bbb059a)))) (q (q (q (w 0x5f4606883505e2 0x2eee38a82ad129a 0x2522029c05317c1 0x199c32889351d1a) (w 0x16c438a87290302 0x276c49e89451aa6 0x42c40681110166 0x14e076871500a6)) (q (w 0x24d24edc0df194d 0x153c49c893d1ada 0x329e39585451812 0x329c6a9c7711281) (w 0x390c4a280e511c2 0x24b407688fd00a6 0x32b41bf826d04d2 0xd6438a821d06ee))) (q (q (w 0x396090872a80a7 0x2db415682cd0e2a 0x14e0be894d00a6 0x1c54395854f1aa5) (w 0x24f42d48e8c994f 0x21cc08788fd1282 0x24d40768181020e 0x24b40f08949194e)) (q (w 0x20d46068ce316de 0x390c4a282ad05e2 0x146c0298bbb129a 0x1cac08c87150e56) (w 0x14e38a8053181a 0x185a08cc2410411 0x1da44a04b6f985a 0x30b633089349777))))) (q (q (q (q (w 0x1c5439585531775 0x185a029c05312aa 0x6140c0870b07c2 0x24e42a68c8a9777) (w 0x17dc25f83a7075a 0x5fc0c18a430fca 0x43c28a4ca7830a 0x3a60748b8e9aa7)) (q (w 0x25425c7c11315b1 0xeb42fb4d6d8ece 0x3a4e0c2817f1d23 0x14c74ac76d12a1) (w 0x3a660bd89409d2f 0x1dbc4a84e979d2e 0x14e74b892d00a6 0x24b25f0c0df17c1))) (q (q (w 0x1db44a04e978ede 0x3a763b389549d37 0x203606880df1019 0x3a7e0d48029041d) (w 0x296a750c3771625 0x1cbc4a84ea38a96 0x1dbc6b089509d4b 0x2ba2753c17b125a)) (q (w 0x1a044644ea98b1e 0x18cc4a289490356 0x2d72755c62b0c72 0x30b2756c1830302) (w 0x3a4a616c62b1776 0x251449a89390dea 0x198c32a866116ea 0x21fc521862b02fa)))) (q (q (q (w 0x1cbc3888949185a 0x30b6753893d0e56 0x3abe07c816b11f9 0x6043918dbf05c5) (w 0x34045dd4eb18306 0x252429383030dd2 0x193449a892d128a 0x1c3c332817b0cb2)) (q (w 0x340631580531252 0x1bac758ceaf1d61 0x2dd418289390a42 0x18ac6808b759242) (w 0x3a9c49e870f02fa 0x30b44a880531252 0x1c3c0be8b749a03 0x14c4948ea7127a))) (q (q (w 0x24a25bacc2d12a2 0x3a22757c0531d5e 0xe9c33d8c150bea 0x21d46b58a4d0dc6) (w 0x389449c80e30b1e 0x1ff45238a431146 0x5fc0c1818105c6 0x14c494870f030a)) (q (w 0x2dd47578c2d12a2 0x24b22facea7127a 0x17d41818b7582f6 0x30b44a880531252) (w 0x2db44068dc68beb 0x1ec73385dd0876 0x18b449a8949096e 0x25444a6817d0c72)))))) (q (q (q (q (q (w 0x3a262fa8d01185a 0x323c646807b1cf5 0x1a047558605126a 0x25140d5894d02fa) (w 0x340461689511d12 0x2db46e34e7b8bea 0x1aac40686030d3a 0x12dc2f385dd0d02)) (q (w 0x18ec49a8949128a 0x39ec490863f0c6a 0x25340be8d010bea 0x22b20becc2d12a2) (w 0x3ac22face251c26 0x24a438183050c7e 0x17d2406c6eb00a6 0xc0c38181830302))) (q (q (w 0x20344908eab16ea 0x254428d80531252 0x24e42a889350aa6 0x5f429d893d0a8e) (w 0x25140d58e0a82fb 0x2e5c4278883035e 0x24e449a85a507c2 0x146c2a685551292)) (q (w 0x1ca439786d30e22 0x6046b0893d0cc6 0x5f44a080531252 0x2f1c2a689388beb) (w 0xf845dd88851712 0x155449a480d8c6e 0x1c4449e8949101a 0x203639787290e26)))) (q (q (q (w 0x25024a6c1b11781 0x17d4490817d101a 0x25245dd8934901b 0x1ffc44186490cc2) (w 0x24b25bac80d0c56 0x23f47568c2d82d2 0x2dd4680c2e301f2 0x24a438781830302)) (q (w 0xdbc47e4b7580a6 0x2dd4180892d02d2 0x17d449080531252 0x196c678872a9c27) (w 0x1c446fb4e7b8aaa 0x2eec42889491272 0x220c5c48e7b126a 0x384c17387ff1002))) (q (q (w 0x5a447e80f90b4e 0x2dd4180892d0692 0x24a40c181810e1e 0x24840be894100a6) (w 0x17d6406862b0bea 0x17d4406cd611279 0x25440be8e9a8beb 0x14c743417d8bea)) (q (w 0x214623783d28beb 0x3a2c0be876912a9 0x5ec3b5892c96eb 0x1f92709c17d12aa) (w 0x6140c186f10982 0x21fc3998ca69cf7 0x25244a28bbb0dde 0x5f44aa86490caa))))) (q (q (q (q (w 0x18ac5ba893d0bea 0x24b2377c661126a 0x198c4904ca78ee2 0x2f8c36b8c149d0f) (w 0x3a2e3778be49d13 0x24e473d884b172d 0x1ccc2d283e10a9a 0x1ca439787111292)) (q (w 0x5f44aa80531252 0x24d429186ef0bea 0x24f470989411d16 0x32940fe405396ea) (w 0x25440be8e9c8beb 0x75c693405380a6 0x7ce26881f282fb 0x1bbe31184871cd9))) (q (q (w 0x238249ec33d1cc5 0x2fc06e82c5066e 0x2494379817f0306 0x1c445f14b7580a6) (w 0x349e0b788e0994b 0x39b619b8e13925a 0x1c8631587211d49 0x17dc73dc6551289)) (q (w 0x13dc1d387210e5e 0x1bcc0c2817f0a9a 0x2dd45218053124a 0x12fc49c8d6d0fe2) (w 0x14c49286f30fca 0x24b2390c183030a 0x39b415f4b7582de 0x1fc40bf87211bae)))) (q (q (q (w 0x60c02989250de6 0x305c4a447218e66 0x21fc6b189351776 0x24e43b389510e42) (w 0x2eee2a6872e8e43 0x1d9c4a887210c56 0x316c4a047219272 0x2cdc7494dd78ed2)) (q (w 0x24d44a28949035e 0x60433086550c92 0x1bcc6eb8e6d8c56 0x35b43908053124a) (w 0x35b617f87228e43 0x1cc44aa8d6f1289 0x180c2b38bcc9baf 0x252434085e70ea6))) (q (q (w 0x18ac31d8635128a 0x2f3602989250df2 0xb0c1c580cb1c25 0x1f543ca8c91057e) (w 0xc2c5e68e25115a 0x1484390895502fe 0x6140c188970e62 0x130402989250df2)) (q (w 0x164c5978cbc8717 0x24b43ba89411906 0xc9406588e102de 0x1e5452182bf0586) (w 0x60c71288ad114a 0x1be4390895502fe 0x23824aac053124a 0x5ec0b789411722)))))))) (q (q (q (q (q (q (q (w 0x14c4928309125a 0x24945c88d26979b 0x30fa65ece9900a6 0x18e449a807b0aa2) (w 0x139c2b383a71bae 0x14c49286f909ca 0x5c44704d278c56 0x1dd44a08d270196)) (q (w 0x2f344aa8cbd125a 0x1484390838b1242 0x6140c188970e62 0x130402989250df2) (w 0x1c861928b2e8717 0x2dd21c5c38b12a1 0xb0c06588e10ede 0xe2c3f78bcd11c3))) (q (q (w 0x1be4260817f0306 0x25442908053124a 0x5fc0c188e08717 0x238602989250df2) (w 0xc24496817b1d35 0x1e54029892511c2 0xe2e4a8838b108e 0x14c49286f91cd9)) (q (w 0x5a447e48e18716 0x155449a83e11802 0x1ca439787111292 0x13040c1818111c2) (w 0x164c3ab48e18716 0x25046028934925b 0x25561c5851d0a3e 0x1be42a98e6d0e5d)))) (q (q (q (w 0x2dd61c58053124a 0x25044aa88e1194d 0x39b439448e196ea 0x1c5402989250df2) (w 0xe2e1c588e11252 0x23861c58bbb1271 0x24e24aac0bf17ed 0x2dd638a838b1bee)) (q (w 0x14c49282fd1d0d 0x2fde6f78df6979b 0xb0c2fb80bf074e 0x221c43f87951486) (w 0x252437b81af0a9a 0x19743288935128a 0x5fc0c181810cce 0x18ac0298925030a))) (q (q (w 0x23845ba8929179a 0x23f249ac38b1272 0xafc07c8387185a 0x1e546de82e31922) (w 0x60c0c088030faa 0x18ac029892502fe 0x23845ba8929179a 0x37da1c3c9351242)) (q (w 0x23f61c589390daa 0xb0c3f78a471a01 0xe9c47e84f7017e 0x15341c3887b0bee) (w 0x6140bf81830302 0x24a41c58939179a 0x1bdc470862b16ea 0x238473d8053124a))))) (q (q (q (q (w 0x163c70d887480a7 0x14c74a417f8a8e 0x25040bd8e968303 0x14c4a881810307) (w 0x60658084e480a7 0x14e406870700a5 0x40c72441859d2a 0x1ad424586a0870f)) (q (w 0x1740fe438b8d5a 0x238601b83d2901b 0x1ad247ec6890eb5 0x2ac2490c687096a) (w 0xd3464149258a7e 0x133429788749253 0x24e61a68afe926b 0x14c4a881850305))) (q (q (w 0x60e1ce85e480a7 0x39820c2c46d1cd5 0x152c715439d81c6 0xe1e29f83868bcb) (w 0x1772498c5431261 0x18b440b45dd8aa2 0x25063168cf6902f 0x389230dc7110c35)) (q (w 0x1ba471849458e02 0x25462348e3e9293 0x2e3a4bec55112f9 0x19347334b758e36) (w 0x2f363278be8971f 0x22520bec64d02f9 0x1c3c4d748958b12 0x22c637b88b0935f)))) (q (q (q (w 0x7ca5f4c62d19bd 0x1c6c6c241f38026 0x2cc629f8b30985b 0x2272648c5371b75) (w 0x1be45a1489d8a3e 0x329e3808d5e9687 0x227a65ec70f1d09 0x18c45dc489f8dee)) (q (w 0x337e3878e5c9773 0x171267bc64d1cc9 0x189a2e0c5c108a2 0xb1a2e2c6230da6) (w 0xac472c430d861a 0x189e3188d108c47 0x227206cc4d101b1 0x1484653489d8dea))) (q (q (w 0x10dc01a8d42994f 0x25cc03a8afa9a03 0x34460d28ce680eb 0x349e2b4856f0889) (w 0x178c0cb86f70bed 0x172e2c985ca9abf 0x2bc2695c0151a55 0x165c073835118ee)) (q (w 0x32066408d9081cf 0x1bfc3168e351abd 0x364672984e69b0b 0x1fe26ddcb431149) (w 0x95418880a919b6 0xb8c0fc82c3057e 0x200c3ea879516fe 0x14c0e3870d0542)))))) (q (q (q (q (q (w 0x7e411982be8623 0xa843ea87950622 0x1e5c0fc4311838e 0x1c343188cdd04c2) (w 0x1e123cbc627038e 0xb8c0118cdb0152 0x290c52382c30bee 0x1bdc3e687cb0fe2)) (q (w 0x178c16a82990542 0x71c31881970e1a 0x6c16147f980a6 0xa6415087950622) (w 0x13143f3431185aa 0x33343c283b90e6a 0x292400f840f08c2 0xc4443d85f70be6))) (q (q (w 0x1fe40fe81f9007e 0x2d143cf88051112 0x321c16a82990dee 0x1c340e386310c2e) (w 0x65c15087970bc6 0x1cd602986270cda 0x132e39e84cb0fcd 0x1cdc1dc882b0fcd)) (q (w 0x11845d98cc70fd6 0x130c62c43b980a6 0x1cf426587e70ef2 0x118411a87350772) (w 0x21ec2fb85f3081e 0xb5414c86f70622 0x7e4313866d190e 0x18c430b81fd007e)))) (q (q (q (w 0x14c2f1870d038e 0xee60ce82c28623 0xaf2265c0531035 0x159c19284e51602) (w 0x1ca239bc7530eaa 0x1c09a473d8da2 0x27604e81b902a2 0x198c4ae89331519)) (q (w 0x3584397872b136a 0x23a209ac9b70aa6 0x1a6c30d41518b26 0x162c57847979972) (w 0x357463247eb8e7e 0xd445788ad10da2 0x20166b089b48ff3 0x25744c981c7035e))) (q (q (w 0x2a84271481b9372 0x2c445d780bf031e 0x14a462e887f1036 0x26c45ca85e30dea) (w 0x195433089bb1372 0xd4431586630c92 0x24ce06d8ac29037 0x26cc1a8881b0e52)) (q (w 0x159c2c98597136e 0x20fc0d747f98ff2 0x20fe73785f69037 0x210c59a882d18ea) (w 0x147c2608819107a 0x2014524c6f50bc6 0x20142b98134900b 0x1fe447489b3172a))))) (q (q (q (q (w 0x26ec331895d0c56 0x26c432a89b90c92 0x11bc3ad41358cc2 0x13be27782cc900b) (w 0x1b5c645872d1829 0x1534071872b0daa 0x4d633181350e5b 0x2a8652386bf19bd)) (q (w 0x1814578c46d11c1 0x31663408d9d0c06 0x212c54e88191372 0xf842b984c116f2) (w 0x26ec4db89b31362 0x146c2a9854d0aaa 0x1cbc4da86d30e22 0x23a409a8d610e52))) (q (q (w 0x39fc69341358ff2 0x14c37c881909ce 0x321e3318c108ff3 0x1bdc1618ded0bed) (w 0x2dae5b5861499bb 0xf5266fc25704aa 0x37e42ffc0370bfe 0xe8a6dec0e31916)) (q (w 0x1b8c015894f00e2 0x1c2c5174dd7830e 0xf843094def8e02 0x285270dc5e31c27) (w 0x28946794e258eda 0x1a241a7875a99e7 0x12dc2a185de9c57 0x3400280ea9c63)))) (q (q (q (w 0x1c2c1f0850881d7 0x6bc69982e29c6b 0xaa41714e3f8e1e 0x1e940674e4981e6) (w 0x68a067c0530ef2 0x31f44a242318462 0x364c60a47a597fe 0x14d46e64c7d81c6)) (q (w 0x29ea6c9c0e315d2 0xf840d78883186e 0x75c50b8d931412 0x2ed45628209037e) (w 0x286c50a899f13d6 0xab436b80770012 0xb4c1a38349055e 0x1b8c75180e30352))) (q (q (w 0x75c6e64a7b81d2 0x115c0a08209176a 0x49c67f81690726 0x1dc00280091b86) (w 0xd1c1a482ad0dae 0x3a8c07181a905a6 0x22a6c9c0e90dc6 0x13b6276803908e2)) (q (w 0x24526e6c7691425 0x22140d789a1186e 0xf8420b882f105a 0x39763b489f69cb3) (w 0x397472c87691461 0x9c4358849d1b9a 0x31fc31581bf03ae 0xe9c1e783cb0d22))))))) (q (q (q (q (q (q (w 0x82410984ed09f2 0x240bb81690726 0xd241a282ad00ee 0x38c0d482d3068e) (w 0x146c07486e31d46 0x2f52276c54d0a6a 0x13b453d4bd58cb2 0x6a46478d9317aa)) (q (w 0x13e2276c0e3000a 0x11541cf8a7b8b3a 0xd2456e4bd58892 0x2f5263fc54d0eda) (w 0x323e0c380e31bae 0x321253dc3d514f5 0x28d4642c6730ee6 0x38c63f82cd0dba))) (q (q (w 0x114453d4d938a9a 0x2f5402d8401088e 0x29ee53f85048803 0x129c07c83e10ba2) (w 0x26a45088a2f11ba 0x159c3b6891d14d2 0x2e3c5d4840115ca 0x5dc08e812504e6)) (q (w 0x5a41ca88b502de 0x69414b8d93045a 0x1b7437182b1055e 0xb3469e8cd105a6) (w 0x38c26c8c7f1bb6 0x14d42a5851b09da 0x178c50b44018a9a 0x19ec5218b8f0be6)))) (q (q (q (w 0x287c28287551096 0x16c2d8876707b6 0x75450a86e904e6 0x244c07c8395023a) (w 0x2b14116807102d2 0x63c0d2863910be 0x1b7415882af133e 0xb3466882d3142a)) (q (w 0x146c27680e31bb6 0x250c2a589eb1436 0x100450e85351412 0x1d9c50e4a7f8a9a) (w 0xd2450f854d18ff 0x822200ca7f0802 0x4741774a7f83aa 0x287a6c9c37703a6))) (q (q (w 0xd245388dcd98fe 0xac431182cd01b2 0x36f26ebc40101c6 0xb4c37180b916ae) (w 0x43402a8a1b059a 0x38c038812702d2 0x13b46eb885f0802 0x39763b38a1e9cb3)) (q (w 0x36f272cce590692 0x8246fb8a710daa 0x36f2730c3930422 0x1b5c37180b9119e) (w 0x287473082cd05a6 0x49c08680551cb2 0x5a46eb885f00e2 0x100427680e31436))))) (q (q (q (q (w 0x49c02a8b568173 0x13dc1ea839f00f6 0x34f437182b11bf2 0x36f60718ddb059a) (w 0x80c1038e6115b9 0x100405c8dbd0692 0x2b7c6474dd789da 0xd1c1a484ed0422)) (q (w 0x1ec06c4c8f8356 0xe4c0d58211191e 0x9c45d340d98802 0x3643978a35045a) (w 0x61c0d58dd70726 0x36f419e8349068a 0x8b206cc4ed0802 0x115c0388ac514fe))) (q (q (w 0x1b8c1588cff17aa 0xd1c06c82cf0316 0x36f41a28349067a 0x36620084ed01c6) (w 0x2e606c876d0171 0x5a06cc2390cfd 0x236c008800b002a 0x3cc07d80ce802f)) (q (w 0x13b629789d48803 0x29fe025804f0a21 0x2e9e38b83f3183d 0x2f561b780f905b9) (w 0x31aa1f5c82507d5 0x14c607482580a6 0x31ae0298c92981f 0x231a61cc0531871)))) (q (q (q (w 0x14c0e148c780a6 0x1de602987788387 0x1df2001c0530005 0x14c415477d80a6) (w 0x1e1e02987869057 0x1e123c0c0530f01 0x14c5a2478580a6 0x31460298c50968b)) (q (w 0x1e7a3edc0530fb5 0x14c3d0479f80a6 0x86e029821a8f43 0x20e25a8c05316a1) (w 0x14c13e483980a6 0xa26029828884fb 0x13aa647c053199d 0x14c73f44eb80a6))) (q (q (w 0x324e24e86b480a7 0x333e2a685351421 0x36f641c83ab0be1 0x2d126ebc54113f1) (w 0x3dc2834e598f0a 0x1c7c6678dd69cc3 0x76c32386209baf 0x65c4b34e658bce)) (q (w 0x1ec1094e679416 0x118433f4e6b8cce 0x1bdc2f18d5f0be6 0x74c1164e6d832e) (w 0x1b4436e874105ea 0x39fe3bc87989cf7 0x2d92742c7850f81 0x4442f4b658bc6)))))) (q (q (q (q (q (w 0x3a1e50d80150016 0x3a2e34384b30d55 0x105a749c7870889 0x387224fc49f07ba) (w 0x4442894e1d8616 0x1ad274ac4d50e36 0x3a6625b8e978d02 0x166a402c46d1009)) (q (w 0x3a6e3aa875b0e7e 0x35b274ec1970585 0x11a42194d6d8e06 0x844015820a9d4b) (w 0x2ec60c48bb09d4f 0x43c1794eab8b8a 0x2fb2756c6e30daa 0x10142884bed821e))) (q (q (w 0x1df43d44eaf9a9a 0x87411383548f53 0x3ace05480ce9d63 0x16862d185a11765) (w 0x22a2d1c2570d31 0xcbc6ee408b849a 0xea4749424d8df2 0x2dee38c8b7a9d6b)) (q (w 0xf14070854b09f5 0x1e5454e8ba29d6f 0x25c25d1c8ad114a 0x12dc3554eb9852e) (w 0x1d5275dc6730cea 0x181275ec6730cf2 0x19cc226860311c2 0x18fc75c4ebf8cee)))) (q (q (q (w 0x399638c8e649d83 0x3af4761c7731471 0x3b1e02784029d8b 0x802764c42b0c05) (w 0x38c6684ecb832e 0x22744f94ecd9912 0x3b3e2a685551406 0xbd2768c6d718ad)) (q (w 0x1244b84ed3821e 0x3b5e07c8bee9dab 0x3b662a987691d0d 0x2d8276dc1c716fd) (w 0x114c22686750536 0x18d475c4b618ce6 0x19dc3398e149d73 0x3b766048a1a9c2b))) (q (q (w 0x10ac5b085451d7d 0x195430186ab0e5e 0x3afe33b86730cea 0x3b0a5b0c17b16c1) (w 0x19cc33c859b0ea6 0x115c22684531d0e 0x3b7c1a38c849dbf 0x2d8475d8e151d0e)) (q (w 0x88c30186051ce2 0x114c33b86730cf2 0x3afc51a844d08ae 0x3b141a68ec296c3) (w 0x11342298e871dbe 0x63c6134c8588ae 0x1f544178201083e 0x3874613c8ad1156))))) (q (q (q (q (w 0x19dc33986ed0616 0x19cc61387229c2b 0x1dcc6124c278cee 0x26341148c271d9a) (w 0x1ac253852d1c2a 0x30943aa4c27946a 0x263461386e71472 0x129c2968c851c2a)) (q (w 0x113411486791d0e 0x1bfc339845708a6 0x2632613c06b146a 0x1b9c3768a3914c2) (w 0x309a373c6730cf2 0x2d8432b89f302f6 0xa6c00b897104f6 0x3ae4226845708a6))) (q (q (w 0x14f2530cebf146a 0x2984512453d8e26 0x2d860bd8a1a94c3 0x8ec39a4c278eda) (w 0xa8476d82bf06ce 0x2cd452387f10e0a 0x1f3452185f30f96 0x321631885e3032e)) (q (w 0x38561788d7b05e5 0x114c22b8d611a0d 0x309e6138a35089a 0x1d4c75cc7691471) (w 0x113433c8e870b36 0x5ec339845708a6 0x1b5c397872d0a16 0x309475e4ebf8e56)))) (q (q (q (w 0x3afa761c2291472 0x114c2268ec31db2 0x1d9c6124ebf88ae 0x35ec1784c259da2) (w 0x28e217bc2ad05ee 0x246a6bdc76719ce 0x22b44018bd502d2 0x2d82762c1c71292)) (q (w 0x29847628ecd8a4a 0x3afc6448a35184e 0x31f2644c971134e 0x8a46124ec59d46) (w 0x30940dc8d7a984b 0x3afc51a8c8905ee 0x18341c882290446 0x323a17bca610bd6))) (q (q (w 0x141c1f082c30992 0x16c43d285051496 0xbbc07681071236 0x1afc0fc81bf0392) (w 0x22b445187d50f2a 0x36143918be908c2 0x1c14318839104f6 0x29840cb86f7184e)) (q (w 0xbdc4c689710616 0x3b3a48dcc271d9a 0x3072612c19701da 0x6bc00b888700d6) (w 0x113413d8b590536 0x2984318845708a6 0x6fc3948c2712e2 0x1c543958c2505de)))))))))) (q (q (w 0x309c1c8891b146a 0x25c417b898d032e 0x32140fc491b94c2 0x269c0e382fd183b) (w 0x263437b81971236 0x2984318827b05ee 0x5ec05c42f792e2 0xbde14b82f69237)) (q (w 0x186c17b86491459 0xbdc51686770cea 0x6fc1ed85c494c3 0xfae3c383ea984b) (w 0x27ca613c76d1469 0xa5c76a4c898c96 0x1b9c391876d1436 0xdcf))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,981897982155816976),(16,732891937394475107831146151941),(19,130868728892618215167950853),(36,15099961385),(38,972895729294057607),(40,927845989125062799),(41,15089819494550180372486),(58,74960817064825511073480744),(69,1067465272343003277),(77,1013431976379072695),(78,310374907631947240924395466014091417723028),(88,130869245464505973024653331),(90,837756402579759253),(92,1008923427472842921),(93,99517749108884),(103,19949194611137382822494212),(106,609137228573228533610041229460),(108,1639378441399271461),(114,16712122517),(115,139102516584605),(116,959366238378991749),(117,954862087519248519),(138,7896021713497137275014),(140,6973648475517619568776),(152,119859720708242),(154,1139547607808778304),(157,708130115659372098959154790421),(160,963870386419851397),(164,102265185853589),(168,9335065932722111774748),(190,1108012515215138985),(191,1139534415078588564),(192,93393799624234754296659988),(193,224307217989731),(194,125359158239381),(207,10773132750418941878276),(208,28317776298905680239081928889019472716925268705284),(209,10773348927599370608644),(215,13208332683068834390054),(219,810742502202318980),(220,1026915284316102788),(221,1026919682362613892),(222,1026919682631049348),(225,2150190453584585897409895756611588),(231,59488916131983744046680402108340305926),(232,10847144912193109417990),(242,819750800968704134),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981531652230),(247,129661648008656573673553942),(249,7969952817076222886035),(251,609137228351867604726197797014),(269,1806001728584532012),(280,10773348927599706152964),(286,130870204740245898366582796),(289,76473192157747075364536482),(294,93090424349583742737989661),(303,93696104703966975552249871),(306,128452426897000134244352014),(318,14905446628855839596585),(324,32038895664264827462058000),(328,8560158544446727987336),(332,1491011),(341,14905230450026009223186),(350,11363464596172608667668),(355,11274756136),(366,11437260579666835849238),(370,75264709114047156589224070),(375,104465886920854),(379,129205569724519),(390,92367097438265),(392,487333532955966191557898434356806246760452),(395,126035017979635242799349786),(412,2535603289261842429467073706270749),(442,8633945526239057166495),(445,108203214782563847118823494),(451,127008023060627),(453,1062977070844739758),(462,99515802632276),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(476,762606126775057607192802918405),(477,11953940561512800755716),(478,8302007727800893153481),(488,1026937276964864197),(489,954875284611965060),(490,1026932878649892996),(491,1026937276696404133),(492,1026937276964839556),(501,252563344724350999821138575364),(512,215421516141055859897210675204),(513,963883583378350214),(514,1035941177416278150),(515,1035945575865442438),(538,69823140833611887920095368),(546,15053020595190753755202),(548,923326993851793540),(551,932334193106534532),(554,986377388634980484),(556,119860593524899),(562,881448370657337264750505599044),(574,108203214755541699263078479),(591,812120101421584155593287475268),(613,247610980104290664207699984388),(619,619044376919506660841263349906),(625,12544200349672429617172),(629,37480722140567033904218156),(630,9335065929424987373764),(631,8154438278809367519410),(642,12617996333166656798742),(645,106115020243101),(648,999917878962077846),(651,1013428127551529110),(664,1040453574143418569),(670,136904567349449),(683,626473528607483721824894992534),(685,124826092304153396034289690),(720,119687567288493311217205314),(721,1648378493358686257),(726,302085178237183191116553625620),(736,123160269340830),(738,1071984270166769830),(741,1139536614907093149),(747,1071986468787527856),(749,138551350992960),(750,127008694149255),(754,125908377215123),(756,15436906723),(762,113945095673670252974342152),(766,9335174023512826806453),(767,1049450876786745509),(781,1121527164670107874),(785,125906229469331),(787,13208364209366676987945),(820,9150634525732254580777),(831,1639378441399271468),(840,1135037413527748780),(844,1648378493358686254),(848,131407076245678),(852,1067481217745010876),(863,3383639),(864,2810177),(871,129359564235807841105625138),(883,931001941055748742302460084312),(887,589329584920792349826102902918),(912,139102985756733),(918,1121524414615560360),(922,7261357684282907819923501408944169),(923,344407298485793898796376122307242885414932),(926,16846364904),(932,14429905059),(956,1751936540138848260),(957,56497301374353818056886856690868830228),(958,1769950938648330244),(959,1116998272918429737),(960,1787965337157812228),(961,124521868339641412000743429),(962,1823994134176776196),(963,1842008532686258180),(964,7748447747163028619411),(965,126033542186047456325828627),(966,874017103053775739517267157009),(967,2089320948503085798942478038278166),(968,3514653),(969,129660319644891343849947155),(970,3547445),(971,616564265785070720821954609216),(973,3350799),(974,3547409),(975,1751958533056086060),(976,1769972931565568044),(977,14757656497436332810258),(978,36573843389496063554945046),(979,3186967),(980,19949268407121976427069444),(982,3416349),(984,1134989028035821620),(985,3547421),(986,3383583),(988,3547457),(989,3514655),(990,3547423),(991,1071984270166614182),(993,3350821),(995,3252519),(996,3350823),(999,10957658747848140193840),(1000,3481897),(1002,3547433),(1003,124826092160020613624643610),(1004,14352044320389790793794),(1005,1783483730447679532),(1006,14794766178158820032578),(1007,108203214782563847118823462),(1008,36572293687334791633207316),(1009,1040435979809603759),(1010,126035018231867610875183154),(1011,130568490055422470280331314),(1013,139102919237789),(1014,3285317),(1016,3416373),(1017,160950945671164982053652693012),(1020,31058091870267404045425355146334599523536998932486),(1021,35062427851553545898213396),(1025,3547447),(1026,139101979844796),(1027,3318109),(1030,89465565527763905669283876),(1033,93998336330025013019721750),(1035,13208413748962578186278),(1036,102762421323925919114084425),(1037,12581143384562709635110),(1038,1026900988382969956),(1039,900800198816596040),(1040,954843394345042004),(1042,389300641935207681905832873525591345864708),(1045,262468981064678267941168398340),(1046,3481929),(1047,3514697),(1049,864771401797632064),(1050,1121500773102297223),(1051,1134987379439861884),(1052,262470492037476332793191841836),(1053,963850593599782998),(1055,32705069114394032561562431790843370025581464289321),(1056,103065538357668497993728060),(1058,2535551290943898797158613677056029),(1060,19275915527383199544317861489042161672),(1062,855784546394038422),(1064,1067469673342738564),(1066,819735405523927094),(1067,3449191),(1070,1035908187637710950),(1071,1008886589873487968),(1076,3514721),(1077,810728206269186100),(1079,8634116662475879710870),(1081,16711950519),(1082,9335065929974743187604),(1083,2150183033198643116711202311913476),(1086,9335106449725394895010),(1088,102763306749625409194074141),(1089,3481959),(1096,3579060210201176481821),(1098,1139531116745236680),(1099,124826092412252981700476978),(1100,69521204589670400959856808),(1101,9076870068535266418886),(1102,31133566489239492302766102),(1103,7221300422609028972431230869250068),(1104,864791743903596608),(1107,2393611563733162676467502080507924),(1111,26296534901074886576562205),(1112,107598382910851808959569961),(1113,1032473428561865710277509947433),(1114,106115489980583),(1115,3383679),(1116,1026930674324283433),(1123,3434472669205577010997255577311419464090288134),(1124,1062977070912282788),(1127,136905708085417),(1128,8449581680390435315848),(1136,954875284611965093),(1150,139102986404013),(1151,711649014467035166),(1156,129757943029936),(1157,968374537145335958),(1165,117110941851817),(1168,1139538264174731440),(1170,1040449725517078678),(1172,1139548160047718557),(1174,1139548159779242141),(1176,1031448024021803144),(1177,135802303979677),(1178,1139534415213011092),(1180,139101979811997),(1182,1031430430090764457),(1184,13208413752811003355174),(1186,13872496536164938457144),(1188,13872496534515737878569),(1190,9335097462319832539309),(1191,8412530547011919970441),(1192,1139529467276435661),(1194,990910679572062229),(1200,1117012568181407864),(1214,125909182521477),(1226,1062977069301235887),(1227,1116993323036344440),(1239,93694961046367352297766943),(1251,8560329705973257527465),(1253,103669742742809814099181590),(1254,67),(1255,626466878999079603339101806748),(1257,11437526309087281061919),(1258,9335065929974743187652),(1259,113945538413550667857018900),(1260,1008928926910234782),(1261,125906229543045),(1262,9076856547839504171159),(1264,103669226351082535891025928),(1266,8302007721203017785480),(1310,138549739921448),(1311,103366958043230825345597513),(1312,103367511432038939215175702),(1313,3416421),(1314,7969952822021810364549),(1315,3383607),(1316,2109625644956638050465994297081897),(1317,12617996333166656643094),(1318,9335115471769868869780),(1319,93696104730989123407880214),(1320,93694961032856553415680031),(1321,287233222348656069942127542292),(1322,846786653983331405525146026057),(1323,103366367693365725098336287),(1324,7969952822025367224453),(1325,7969952822025367494789),(1326,945894392933638166542572634174),(1327,1067452076055625780),(1328,136904969822385),(1329,139104798736604),(1330,1134975282261262366),(1331,136903760969800),(1332,119305065365576),(1333,136903761068104),(1334,119305065463880),(1335,1013430876733325493),(1336,136903694819497),(1337,2810197),(1338,2393557093766823631470802110021652),(1339,2352987313126665153439487945244684),(1340,11400380605617169432624),(1341,13023824702788266934294),(1342,12952797214),(1343,999917878961578119),(1344,103669669072943054303297556),(1345,19608465930100859682899665421626540052),(1346,36573474423088291454156820),(1347,119303454752840),(1348,119303454769224),(1349,123151745286174),(1350,123707943551006),(1351,6442975262),(1352,2941271),(1353,2548021),(1354,136904768684247),(1355,7969813160950237675560),(1356,107598678058756989319151652),(1357,13245311748956566044734),(1358,3416405),(1359,12581116359116990382160),(1360,1022566885453503851782761398294),(1361,15200554017583746711632),(1362,1139538264443338948),(1363,8707894651363880632489),(1364,12654903335411828588624),(1365,11363739315200122454036),(1366,16711876809),(1367,968378385771675798),(1368,8523368657784919367830),(1369,2352987320683521518265182873354252),(1370,1108009217821393055),(1371,977386678698704960),(1372,8191327264457543041159),(1373,116561118240852),(1374,8412724170455587283040),(1375,106113475526684),(1376,2629943),(1377,135802303979668),(1378,8633945523490613698722),(1379,977380083239551028),(1380,1139548157295566941),(1381,136354542321728),(1382,1121515067961434281),(1383,1116974629257904180),(1384,139103590645948),(1385,139104060145843),(1386,1108016912255041711),(1387,972887478728573000),(1388,9076622340864785694855),(1389,16711876791),(1390,138555109081185),(1391,1044931881915957383),(1392,106115624304809),(1393,7933005284632488460420),(1394,1139548159443738805),(1395,3088693),(1396,120960709206197),(1397,8560185559446818193543),(1398,855784545856962695),(1399,8486403092793753395252),(1400,995412079304810661),(1401,16711868629),(1402,9335025395928627650708),(1403,8560262140434176327816),(1404,1053947328648847525),(1405,1116972980930379896),(1406,139102986543292),(1407,139101979771037),(1408,2793781),(1409,103065206019002957306298388),(1410,19275591001400993670928681107156402196),(1411,1785062519713513864012229450694676),(1412,119305065381960),(1413,2924885),(1414,19275915559573569796066474858350149652),(1415,571989054014909715107240132740),(1416,1139511323186667668),(1417,855784546259771542),(1418,1116992775226073129),(1419,3514709),(1420,1785062519713513823478733091405844),(1421,123707272462390),(1422,98962489475124),(1423,123709285892160),(1424,116554675683392),(1425,123709420126272),(1426,117654187327552),(1427,1044941227764777096),(1428,10536878144),(1429,123155839189022),(1430,127554691555464),(1431,139102986403949),(1432,8634107674520226177159),(1433,8302007728899599098006),(1434,3383655),(1435,2941285),(1436,1139541563179573456),(1437,116010759012502),(1438,107900983300638041969311782),(1439,1139534415481462938),(1440,9335065933273479381197),(1441,1032468592268291441402105470996),(1442,1819512527466643500),(1443,123158188204128),(1444,1040442026653720711),(1445,1139548159779184797),(1446,131407076188334),(1447,1139538263033618601),(1448,65969876167093161339265914265216925700),(1449,1071967223843987592),(1450,1116992766971650089),(1451,905329639316308104),(1452,136904970149960),(1453,136904768807128),(1454,11437274090465718059046),(1455,8560320698775009566884),(1456,15772164192),(1457,93091568128783305247465492),(1458,19275915564526236647572706930163220500),(1459,3449161),(1460,106691540900119108827791368),(1461,59489240650539215899052608955766726694),(1462,9335106447525834768546),(1463,19608222563471558921442954922405707798),(1464,16712007911),(1465,93091568025198314727579684),(1466,968374537145360519),(1467,1031424932129874068),(1468,12618009843965539008582),(1469,1040432131183288470),(1470,9297978755151536250903),(1471,93696104730989123407880230),(1472,1396151622304178214),(1473,9335106447525364908189),(1474,1130533264211607716),(1475,9224412492627606724791),(1476,3514711),(1477,2810167),(1478,732891939054749636707565772838),(1479,127005338443912),(1480,102762273731957281459183645),(1481,107598124629397786098835497),(1482,8412616123095850721344),(1483,103366625961301253502320695),(1484,130857454665901),(1485,136904768676053),(1486,11474298200596664598550),(1487,103669742715787666243502102),(1488,9076770979996407218326),(1489,7646755650474334818982092440109076),(1490,130857723297873),(1491,8523409192380991725769),(1492,117658348167263),(1493,8412616116498780954676),(1494,8412616117598292582454),(1495,103366375415972),(1496,8634116660276118233255),(1497,14610298737421724516418),(1498,8633945525140149616802),(1499,109964048474184),(1500,2353014560199572512209739983388680),(1501,16712007893),(1502,9335115476717939490980),(1503,105565196656692),(1504,9335097462319832473764),(1505,105564391350312),(1506,841834289141892124979080306756),(1507,1540284404713824326),(1508,1785067471473744751977227037753366),(1509,138551351017569),(1510,16711999689),(1511,93694961046367352297668639),(1512,93696104703966975753502742),(1513,103366958029716727928627222),(1514,11437373169657520111647),(1515,103366240837765),(1516,732891031327367257607480066056),(1517,15237474531176885067814),(1518,8523260544995784310824),(1519,8486322015906839584791),(1520,100617462030469),(1521,136905708339413),(1522,16712007881),(1523,2941225),(1524,36573991003988746660413476),(1525,157908964938879235701076567981177285410836),(1526,999917878962200759),(1527,17282053251296826546188019068156821526),(1528,841837009925958029095454613524),(1529,2352974934330993490893130210467860),(1530,136905708339425),(1531,1121515068766847124),(1532,972895731307806868),(1533,103669669145009445507989540),(1534,107598678076773038303895588),(1535,12618117933655130808342),(1536,217903744076384856869003640863),(1537,130857454641328),(1538,16711950537),(1539,16712122597),(1540,16711950551),(1541,9298185943824139460677),(1542,1121500773102297238),(1543,2150128559605231334346751075393563),(1544,16712007863),(1545,136905708282069),(1546,117110136520868),(1547,2040039),(1548,105565935476894),(1549,74357239914028594649227462),(1550,157908300304598920944402122992308378189860),(1551,9076811514592278274246),(1552,972895730301067411),(1553,118211795779765),(1554,1071984270165729319),(1555,16644923489),(1556,102762421305909871135719444),(1557,6896583826352857004366684597256212),(1558,972895730301067430),(1559,1026924081684324520),(1560,6896583820305423996690734640431124),(1561,1121524412534292534),(1562,1107994922022486151),(1563,15643230826159879274527),(1564,33551491928950896100589612),(1565,69521019978091384634785926),(1566,487341176321185540725606491530273262977062),(1567,8560302678878136598664),(1568,2231322579063310946018978504687638),(1569,103669226351078687398985736),(1570,1121531562649460937),(1571,1121524414547656776),(1572,1013431976714764495),(1573,103367511454560235886788630),(1574,16712122593),(1575,125356406153333),(1576,389300641935232441916208542080267184160785),(1577,287228385649131817761157406740),(1578,990909030103941189),(1579,103366241173637),(1580,76473745614135025456545992),(1581,16712007905),(1582,8458230324885248585012813404741700),(1583,3449189),(1584,103065206253218178899132484),(1585,139104999022653),(1586,9335079442970970595496),(1587,1121524412534521910),(1588,9261373529272213880982),(1589,3166850113202627131669033295454382120826470417),(1590,849264650161674814345081028637),(1591,1107986125592780823),(1592,16711999704),(1593,16711999713),(1594,3481957),(1595,138001327235220),(1596,6896645719727638112269359454502980),(1597,7221164273386064983183097988948036),(1598,8412674663849934520452),(1599,136354475253856),(1600,1035937876733272169),(1601,139105000005820),(1602,735371445984768881072695320617),(1603,16711606441),(1604,129208254521416),(1605,972894631594852533),(1606,124807187701924),(1608,1013430876867518665),(1609,129757942775889),(1610,41211057931422660685249863994376003623),(1611,8302021240249378193558),(1612,1062963874087960751),(1613,812120101089506725772176728081),(1614,17282053251296826546201529867038933014),(1615,93696104730989123407626259),(1616,136352327770232),(1617,136354542362744),(1618,136904768807125),(1619,36573474445607390108893204),(1620,19608161693956502602547372067463077910),(1621,130857722839121),(1622,1107986125795221654),(1623,139100838273117),(1624,139102986404027),(1625,65289927291497307614773383),(1626,65289669037080275546341511),(1627,9335025395928628043977),(1628,981897982156210240),(1629,767558489734897463723628347399),(1630,933433389199311043900706537479),(1631,990910679573217301),(1632,7969961827575153287318),(1633,118760477474949),(1634,1747464832456163372),(1635,37480722203628425615786028),(1636,11437512782895303286822),(1637,8523395679932775022793),(1638,1639378441399271473),(1639,119311306784854),(1640,103366375415956),(1641,9076798001594171465878),(1642,1139542110049312935),(1643,108203214755541697383784486),(1644,767558489734897463724165423142),(1645,108203214755541699262603271),(1646,2109620692288900960889202582781972),(1647,59489240650537402473218025833338626086),(1648,869298644079050780),(1649,1139516820879220884),(1650,107598678076773038438522948),(1651,1139516820879220900),(1652,9335043396581295685780),(1653,8781695141208057897161),(1654,139104999022685),(1655,108312969494662),(1656,9335165015761937146024),(1657,1026940575633997924),(1658,1040449725718405270),(1659,626468995135876361187879043229),(1660,968378385771700374),(1661,3088713),(1662,13134604256868827963460),(1663,623989487689483388551901184148),(1664,574473094970082794893888102536),(1665,579421832775745762476176982148),(1666,9076843046387410460847),(1667,981902380337037398),(1668,869298094457880751),(1669,102762974726249779869425732),(1670,136352327729249),(1671,16644571233),(1672,9334921796642577686697),(1673,255046176052530008154142220296),(1674,881448370657337264747552546852),(1675,5132058766953921801512386387476642),(1676,12987449133546267705432),(1677,70126220906306276918108296),(1678,8523368657784785150088),(1679,14094388899703167893566),(1680,1117012568382709880),(1681,68916741670855888258367620),(1682,139103590383803),(1683,123314344747336099095494722),(1684,76473782516606729610182818),(1685,8634058124478226407589),(1686,70730573144651400432124101),(1687,105565330874422),(1688,4746648413806832134428326526255252),(1689,2941239),(1690,108505446021268330798006310),(1691,1121517267924459668),(1692,15385107033861393260612),(1693,1053948428160475298),(1694,12617949347),(1695,15348127970173423124560),(1696,108202698242201285109932073),(1697,574473094970082794893887996036),(1698,8560262142083443769477),(1699,574473094970082798742581878982),(1700,6288096687799387791154188489515046),(1701,8191327264457543311495),(1702,69823657410009289765077124),(1703,16711868617),(1704,117660629868630),(1705,9076770979996205891767),(1706,1067478469435760772),(1707,107900909459610304393134148),(1708,93695551342177711003418671),(1709,767558491468895913001336619015),(1710,16712122537),(1711,107598235332395619655786537),(1712,2040023),(1713,16711852233),(1714,104465885880343),(1715,136350716665896),(1716,963885232645791878),(1717,9335065929974743072916),(1718,113643491678315717419524149),(1719,139105000005852),(1720,123706332938280),(1721,16711876787),(1722,812120101569158107083049582600),(1723,1044961021591658672),(1724,9076798002144061571255),(1726,9076770962401871954055),(1727,855784546259615879),(1728,16711999717),(1729,37480722203628425615786021),(1730,299616552156315041901262053417),(1731,7785431311700773118084),(1732,19608344260406572436277187413438677014),(1733,1035950523265114246),(1734,8560320682280187363476),(1735,103367622112502831582208031),(1736,4650168178185767948605416452004964240816775205),(1737,977387234293833897),(1738,8412530547011919970436),(1739,74357719601440899886145702),(1740,1044961022799421613),(1741,19608465937530313344243866009583460374),(1742,139104932896988),(1743,846786653651258485350775316511),(1744,139104060407987),(1745,124825944730198057176080406),(1746,812120101642945084477869203464),(1747,287230502265566441726428758036),(1748,255046176716743414041964478484),(1749,8449622216635707965641),(1750,1121506819408920616),(1751,1139540463198052540),(1752,708130115659372115451963482134),(1753,1121524411595014184),(1754,19275996696640531701773557191911440404),(1755,136900472782888),(1756,102762421346446116274118676),(1757,933433389125461019410175533076),(1758,266401423530833523479219857332663364526229284976967724),(1759,3088695),(1760,93696104744499922289967126),(1761,990910679573217413),(1762,16711753897),(1763,887312492832915590),(1764,16712122473),(1765,1013431976714764489),(1766,138555109933152),(1767,103065206037019005284663316),(1768,1008928925903593630),(1769,1013431976714756297),(1770,1031445275242733749),(1771,136903760986196),(1772,74357719601440902302261449),(1773,1031427680908943508),(1774,762606126184779812882075762717),(1775,8523368657784919343254),(1776,70126147164355531113824388),(1777,1139540462862344349),(1778,972888031773245588),(1779,8449581680390569533588),(1780,1139548160517480621),(1781,9076798003793396162710),(1782,2924853),(1783,136354877857879),(1784,9076770979996205965462),(1785,20273120547284908781218140492195577876),(1786,609134207218058826352623337622),(1787,16712122581),(1788,972894631594926228),(1789,8302007727800557535380),(1790,9076798002144061571207),(1791,999917878962151559),(1792,16712007895),(1793,70126147096801536703266948),(1794,2393557084698699248605933741490198),(1795,8560329682331811217544),(1796,136904768757975),(1797,1139538264443338916),(1798,74356907868128918665224327),(1799,16711983320),(1800,1139541011276013700),(1801,886400735498763035597200875593),(1802,74357424264358147099312296),(1803,2040009),(1804,1139529467276443805),(1805,886400735498763035597402202185),(1806,930967483902603376592316440617),(1807,1130525566757953671),(1808,1032478869355459468289500438581),(1809,93091568025198314727579668),(1810,125359358943332),(1811,1062977069368484009),(1812,1139536614571647157),(1813,139102986346669),(1814,959382729979379844),(1815,118209647952019),(1816,1013431976714739913),(1817,1013428677844263047),(1818,103366958002694580072947734),(1819,1044962122512498852),(1820,19275591001400993670946697155134767124),(1821,93998484012079937745469490),(1822,9335115471769868869828),(1823,2089338279360887753966861708214294),(1824,8781695141207319584934),(1825,16711983287),(1826,16711876777),(1827,124825944775242850415198246),(1828,93696104843579114092019731),(1829,68916741616796748334940308),(1830,16712122569),(1831,16711852215),(1832,7221164292122016912313637610954820),(1833,8458066897759923964227587458506773),(1834,1139527816666603701),(1835,96716463925156082222440465),(1836,262463237744553761983627837444),(1837,586853704731496090487578239174),(1838,138553498476640),(1839,981901280825409620),(1840,846786653651262990050518097927),(1841,1031427681311695017),(1842,1071983720276615337),(1843,8412679160296561352741),(1844,1040435979809603750),(1845,1121506819946389668),(1846,7383678546517717019819654160678953),(1847,487338849888236706186831970438570788069413),(1848,887308094182588581),(1849,584377824689863841435209760933),(1850,71335183677961894706446504),(1851,9334917296341484306460),(1852,1044931332160127112),(1853,626473528607483716876891340950),(1854,1040457421293019305),(1855,1193490186344906756),(1856,56830784658964547859598668365763633174),(1857,76473782516625421978943650),(1858,1319590975911280644),(1859,1008926177124515936),(1860,1121523864859746468),(1861,1139541563179376841),(1862,255046176938117856474140295190),(1863,4482704711318607666511923858554900),(1864,881448370657337264749968695332),(1865,262470492037476332790507159556),(1866,999917878961954963),(1867,1139538264443191472),(1868,9335097462319765594288),(1869,76473265962750964663812252),(1870,762606126775057607192803090452),(1871,8560104494653659848837),(1872,869295345141883030),(1873,959382182841196677),(1874,66801121450496542247518344),(1875,1044931881915957381),(1876,1139534415213011125),(1877,589330189420618157237992784041),(1878,118211661512887),(1879,4503229787095005882048728666259588),(1880,864795044384989340),(1881,19949194611138482535448580),(1882,17614096571487847391846150224063021060),(1883,120960574890117),(1884,16913358945),(1885,129208187363529),(1886,16980467900),(1888,8670839006686471856201),(1889,129205569757308),(1890,68916630976875698041798824),(1891,963883583378350217),(1892,71335183677961896585732297),(1893,732891939054749636707565772808),(1894,1058452023425048663),(1897,1108003718115508390),(1899,17282053251296826546188019068156821535),(1901,767558491468922935149192454185),(1902,136904970002528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676426,get4 s2676426 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676426 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27cc3b68ebb1435 0x1c04373862b1d82 0x186e324861a991f 0x19d46478d7b946a) (w 0x323e17b8a2d0cee 0x18ac7608ceb13e5 0x341c33b86fd0dce 0x11342298457191e)) (q (w 0x35ec33a82f7145a 0xbdc51686770cea 0x19dc33a861a8dcf 0x33cc0358eca8c37) (w 0x18ac325864113e6 0x323e22b8453089a 0x1ac0ff8c250839 0x3aec24e89f31d82))) (q (q (w 0x3b0c4c68c8f0d56 0xa5c00b89710092 0x1d9c3b68a1b0536 0x19d413d861b146a) (w 0x19cc22b8453089a 0x22b43ea82f7145a 0x5e37388ab105e 0xa6e3028e710c05)) (q (w 0xb1a30dc0f30a0d 0x193c65246e78092 0x5ec50d8525146a 0x100c50782f7145a) (w 0x193c62d4c2588a6 0x148428e8a351436 0xbdc5168c251406 0x5c2298403141e)))) (q (q (q (w 0x37dc2968a3488a7 0x27cc38b817b1436 0xbdc516845307e6 0x31c451a452d802e) (w 0x146c2968a030a56 0x114c1f989f3002e 0x5a229c2f7145a 0x27cc1ff8a0f0a3e)) (q (w 0xbdc516845307ee 0x286c3888c128a5b 0x193e2938523146a 0x27cc2968a03002e) (w 0x114c1ff83f7141e 0x28d2229c2f7145a 0xbdc51687111d9a 0x14b4325861e8a5b))) (q (q (w 0x19dc33a864f13e6 0x14b622982f7145a 0x814087805503c9 0x1334314861f0a2a) (w 0x146c2968a0f0e2e 0x28b433b82290cea 0x14b600b845305ee 0x1c5c51a8521141d)) (q (w 0x14ac644464f8e22 0x193c30f8a61146a 0x114c2968a03002e 0x19dc33a82f7145a) (w 0xbde3b789be802f 0x34c0934453802e 0x1dbc51a452d8206 0xbde17b8a348c9f))))) (q (q (q (q (w 0x2eca33bc2ad18f9 0x1e04067856d0af6 0x27ce0f88b5c819f 0x5c530c771137d) (w 0x19445b84c259436 0x13b626684ec8ca3 0x31f62c784cd1b85 0xbba59dcb3b0a25)) (q (w 0x15c2034c89820e 0x32960788786991f 0x33ce11b823b0be5 0x1c5415689dd05e9) (w 0x114c2a98a3493bb 0x35ec3b88a1a9af7 0xd5a6bdc017137e 0xd5e16582cf01b6))) (q (q (w 0x114c51a8d7b0e5d 0x28d628d872e88a7 0x71c0cb86f71839 0xeb46af4c1d8c62) (w 0x30f61f08c3c9af7 0x1e3a037ce7f00dd 0x335c16f4e7f81f2 0x3aee4018b3519af)) (q (w 0x5c11181790539 0xbba111cc250452 0x198c1114229821e 0x1b5c165422388a6) (w 0x26fc111864e88a7 0x1647064017802e 0x1afc59a8c3c8447 0x309602c84048c9f)))) (q (q (q (w 0x1ab261ec6371491 0x383600b86730cea 0x11346fb85530b35 0x1c4475fc72b08ae) (w 0x3b2e0c782bc9d83 0x19e43398ebf0ea5 0x383275fcebd069a 0x193c5ac4ecd8cc6)) (q (w 0x65c0e382bf0fde 0x18ac2d28ecd12e2 0x2d8437b82a11c1a 0xd341928ec1145a) (w 0x1bec33c86730ea6 0x1c544d38713141e 0x3af41a4898d1d7e 0x3afe32a8e0c96c3))) (q (q (w 0x3ae475f8b611449 0x19cc33a85d696c3 0x2d8450d872b002e 0xe9c6458a028baf) (w 0x107420c898d0a3e 0x22143ea882f17b2 0x236c30b806b110e 0x25c424e84bb038e)) (q (w 0x2d6433186b107c2 0x18ac00b86730cea 0x2d8450d85e31c1a 0x1c9451689a7141e) (w 0x1bec38887150e26 0x106670685d70daa 0x383420c86551449 0xbf472789a68833)))))) (q (q (q (q (q (w 0x1d4c1a6898d0b36 0x19e451c8ec31d7a 0x25c43398457089a 0x106470686630dce) (w 0x1b9c3b48a1a889b 0x113470684190cc6 0x113676689708833 0x263222bc41914c1)) (q (w 0x7fc6bd81bf13ba 0x20c441487d51486 0x280c1d6851f082e 0x344c4d387151826) (w 0x12ec46d806b050a 0xf8422b8a1b0dce 0x10644df862b141e 0x28b45ac844d03da))) (q (q (w 0x383432a8a250c92 0x19cc33a86b1093a 0x115c76e4017802e 0x2a4c15f4017802e) (w 0x65c37b82be8833 0x65c37b8418889b 0x115e00b8c268833 0x107225dc033036d)) (q (w 0x70c30b45d799f6 0x19d63c2827c8ce7 0x19e60cc83b70bed 0x7260e483e9102d) (w 0x1c963ed81c50f01 0x105a02bc0570805 0x1c6431448318756 0x25c601684fa91b7)))) (q (q (q (w 0x286c0bd801705ed 0x3ec3c0401788ae 0x964130861485ef 0x115e070812684c3) (w 0x8224c6c53f1bc9 0x2a624d3c1bf031e 0x119427049bf875a 0x1e8c44b44658766)) (q (w 0x160210cc6710432 0x3a4a3d1c7dd10b6 0x71c3138e490cda 0x27761a48e768fbb) (w 0x345a155c3150555 0x192c17c861f19aa 0x264c4dd82ad0e32 0xc5600b8b95125e))) (q (q (w 0xc54501c34918c9 0xd6415588970bc2 0x22dc15b86eb0eca 0x1c04290850307b6) (w 0x1712155c6bf0982 0x2db432581e10d3a 0xc5600b892f0eae 0x7f4100825303a1)) (q (w 0x11e02381fc941f 0x2b4250dc6571d2d 0x8540e84a258ace 0x283c11881a303fe) (w 0x7f411881fe8347 0x26846718a2883a3 0x7c20784ca842b 0x97612e81fe8463))))) (q (q (q (q (w 0x86e19d821b1015 0x19fa405c76f12f1 0x23a2516c2bd0476 0x29864db8a3982e2) (w 0x2a3254cc56d0ede 0x1cc418a4b5981e2 0x17ac1ed89930556 0x26ec24083ad1362)) (q (w 0x148435f850307ce 0x2a32155c4c10e02 0x111415583159b1e 0x270c5ac87850f0e) (w 0x11407689cd136e 0x1c0429086bf0a06 0x159c3b783b70982 0x1e944a288a308be))) (q (q (w 0x139454c87671016 0x25144528a9d09ce 0xaae37585210982 0x120632584b70861) (w 0x2a660f180d110bd 0x2a625b0c073106d 0x334438c82f518ae 0x280c50f4a99855a)) (q (w 0x2c742f5817b184f 0x159c1558767070a 0x25144528a9d09ca 0xaae37585210982) (w 0xc10c87dd07d5 0x110c3378897015a 0xeb415586710882 0x22b440189cd076e)))) (q (q (q (w 0x1394273845f166a 0x11437588a5153a 0x251445186bf0a06 0x1e9426087010a42) (w 0x1e1c07981a28007 0x2b622287c30f92 0x2c420d1cb590995 0xb640e8421981b6)) (q (w 0x1e140c187c1112e 0x8644c980f30f0e 0x13042ac856d11d2 0x103c1f080ad12f2) (w 0x117c4e181a307ba 0x1bac3b789b7008a 0x22b43ea87a5139a 0x251445186bf0a06))) (q (q (w 0x2b626087010a42 0xab417a86d11add 0xc544c941a3837e 0x26dc4dc89c30346) (w 0x7f43b780ed12f2 0x1f54056801f004a 0x228c35f8567115a 0x2b63b387a5128a)) (q (w 0x71c265802503f9 0x3a4a0e8c23107c2 0x139a155c3af07ba 0x229454e84e5015a) (w 0x130429089450dd6 0x38a450f40ad8006 0x2c740bd8a1505b3 0x240a220c3850ace))))))) (q (q (q (q (q (q (w 0x1d9c220444382d2 0x229454e84e5015a 0x130429089450dd6 0x5ec4de40038006) (w 0xe0018a190ede 0x270c47482191325 0xc4e1898896815b 0xa220c16f11f5)) (q (w 0x15f461340038eda 0x1f062b3816f11e2 0x2d9474d8ea513d5 0x47c0dc8a170d12) (w 0x2a640c781850242 0x339c6718c6518ae 0x1d9c50f82190692 0x3b435f850307b6))) (q (q (w 0x1f042728ca7107a 0x1c0437584d90bd6 0x1f0e15685210982 0x23c42b3857d05b1) (w 0x7da16cc2ad0a16 0x320c69281b10da2 0x1d9c50f834919ce 0x285416c8ca701da)) (q (w 0x250c4db899f0f86 0xc143b68017130a 0xe0018049061a 0x8b20fbc0170aad) (w 0xbd41b983770312 0x3a4a2abc01705e6 0x1f0e064856d0af6 0x26ea010c01b0041)))) (q (q (q (w 0x3543e1871907ce 0x2fc4e68993015a 0x5c3a1892f137a 0xc05480ed062a) (w 0x228c35f8503008a 0x13043808521128a 0x1dbc2ed89b70f4a 0x1bac1a48c78815b)) (q (w 0x1f262608521062b 0x1d9c6708cd11355 0x1f7615b8003017e 0x1f746c7876714c9) (w 0xe1400184df0f92 0x229454e82b7015a 0x1f264a288a30d7e 0x130429084df0629))) (q (q (w 0xc540bd8a1e862b 0x229454e87c90afa 0xadc0018945015a 0x267c16c87c0815b) (w 0x1241868305136e 0x68c40640ad815a 0x26c455b8e4b024e 0x1c640c789bb07c2)) (q (w 0x264c15680d5059e 0x20ca0d1c017125e 0x392c09389db00e6 0xf843c489b1156e) (w 0x1c641a089bb0266 0x3542c382cd0daa 0x24bc4c981a3055a 0x1ea40a9876f136e))))) (q (q (q (q (w 0x1afc281804501da 0x5c09b89cd0e02 0xb6634c87648347 0x26da18ac43f0e72) (w 0x3acc0d18d8f151a 0x27343808503008a 0x229454e84e10046 0x2a445687d5015a)) (q (w 0xadc00180bf0f4a 0x1afc37584c10a42 0x2b63b789451146 0x2b40d1c76f0bb5) (w 0x10fe0bd899e815b 0x9fc3ed45db99c6 0x176c6c78a7c84ff 0x1afc15b8003017e))) (q (q (w 0x1e2605689451146 0x1e243e0c17b1cb9 0x176c72e40ad815a 0x1241868305136e) (w 0xadc00180bf015a 0x2ef2056c80b0007 0xf843408a0f031e 0x13044d88c2b081e)) (q (w 0x8d4100430d874e 0x65c44f8e6d00ba 0x12041dd84331376 0xc342048551096e) (w 0x22b43ca87d50ede 0x159c3a183db1486 0x1394273845f074e 0x208c4528a9d0dd6)))) (q (q (q (w 0x1df43e28787111a 0x228c35f8503008a 0x13043808521128a 0x1dbc4de430d8f4a) (w 0xc364e6830c881f 0xc943b78ad11371 0xa9416182c1032e 0x159c4568795061a)) (q (w 0x130429086eb09ca 0xc364a288a5153a 0xaac10b83670629 0x224c26581d10342) (w 0x2aac3c381970322 0x1f5440182a101e6 0x11445b88ad0f2a 0x1c0445186bf0a06))) (q (q (w 0x1394273845f0f4a 0x2a7426085210dd6 0x2d1a18ac945114a 0x103c4e68315061a) (w 0x103e1928ad0861b 0xedc3b782bd1372 0x139c2b3830d032a 0x22b43ca86eb09ca)) (q (w 0x130429088a5153a 0x8ec19d430d928a 0x1e2652185f91166 0xc343b780cb14c1) (w 0xc58e40ad815a 0x227a186c0ad070a 0xc523e4c197145a 0x97218acaab032a)))))) (q (q (q (q (q (w 0x1f6c1b8876504ae 0x15640c888970546 0xf841558a0f0306 0x1f543e484cb0462) (w 0x22dc52188ad0f2a 0x1bac27284e708be 0x22343c088a5153a 0x1143be87c50f0e)) (q (w 0x251445186bf0a06 0x1e9426087010a42 0x140c02289cd0f52 0x14844a288a30d7e) (w 0x8c63d284c10e02 0x95e36886dd0aad 0x97615081910341 0x8c21b8c17b0159))) (q (q (w 0x65c1db82c3054a 0x130427388ad0f2a 0x14844a288a5153a 0x103c16045598dd6) (w 0x1e540ca8231054a 0x1bac2728567115a 0x229454e84c10a42 0x28642ac8a15128a)) (q (w 0x103c15e42318e86 0x1e542ac8a150462 0x159c50c8743115a 0x130429086eb09ca) (w 0xc544a288a5153a 0x25144568795139a 0x65c12e42319432 0x32c59488f084bb)))) (q (q (q (w 0xe1418683710462 0x1f040d140ad815a 0xc2c4c240ad815a 0x1db400180ad0092) (w 0x1fb41ee83ba8007 0x160442c885b0fb2 0xd344c940ad88be 0x15ac5d9423191ce)) (q (w 0xa0c13f430d8af2 0x28542c988f284ff 0x5460a889b6862b 0x9fc129806f03f9) (w 0x94e4e687810fb6 0x26c44dd8ab70901 0x96c0ab4371936e 0x94c0fc425984b2))) (q (q (w 0x132a129c9cd0386 0x96e27284e708be 0xe321ddc7510c11 0x3b2c5de440f8272) (w 0x12063408ad1064a 0xaae1d483e30555 0x11a2acc16b11bd 0xf40fe4047807e)) (q (w 0xf602385090086 0x23c2023c1710ab1 0x32c023c0471656 0x15ae3c0888a8ab3) (w 0x15e60c5818905e1 0x1f060c883350579 0x216428480f30ef1 0x160622f8581015a))))) (q (q (q (q (w 0x106a3c9c0f30f25 0x18623e2c3e300c6 0x16c453e4619838e 0x1f6624886aa8f93) (w 0x1f0a3eec6d90c05 0x190430147ed8186 0x208e0798c9e901b 0x1e1c012801f03f9)) (q (w 0x1a3c0db48599c92 0x20362f3880c90b7 0xdd2116c0170459 0x5c4374375802e) (w 0x222e00b8b8290df 0x2be2507c0171769 0x5c43e4a2d802e 0x298600b8b6c90fb))) (q (q (w 0x2a06ac01701a9 0x5c121400b802e 0x4600b80108487 0x345a00ac0170029) (w 0x5c6944a65802e 0x2be600b8d309533 0x34ea588c0171a59 0x5c6814b2b802e)) (q (w 0x2cc600b8b3096b3 0x2b125b6c0171d05 0x5c67b4ac5802e 0x2ed600b8d2a9707) (w 0x2ec2613c0171d55 0x5c73d4bb1802e 0x7d4664827e802f 0x1be4e6878100de)))) (q (q (q (w 0x1ea20fac2a70625 0x23c2054c9cd0152 0x2d12189c16f02f6 0x176c4c2435d86ba) (w 0x16c454747a9943e 0x7b40018c9f8b4a 0x33263f684e68007 0x3386005801510a9)) (q (w 0x20da001c76f0005 0x4a40584cf7802a 0xa8417f8cbc8163 0x11fc23d8416997b) (w 0x11fe5398e3488f7 0x29ce03d8665187d 0x13844d88ab7074e 0x363255bc9b71032))) (q (q (w 0x283a61fc1ab0cb2 0x61c1674cfb83a6 0x32c1894d038316 0x182a694cb1d1a2f) (w 0x34ae32c81a70d0a 0x34b6456880314a1 0x17ca55fc169157d 0x336c0e74d318bc6)) (q (w 0x34ee3238e36839f 0x33de005801119ed 0x3636193832d1689 0x37962a8807b13c9) (w 0x383632c86810c15 0x1422714c29f0fc9 0x15445394e3787c6 0x39b62f185f694e7)))))))) (q (q (q (q (q (q (q (w 0x49a71bc0fb1c6d 0x2bb273bc07b0aa2 0xa4c1164aed8216 0x19941068e7b851a) (w 0x2afc0b08906841b 0x28e60bd8a389d07 0x8b25d7c1ab175d 0x2a21bec37f06fa)) (q (w 0x162c65c40a9819a 0x3a961358a6086ff 0x26e2755c2450eb5 0x13841d38c3f156e) (w 0x12dc33286b2956f 0xf741558cc8987f 0x15b429086eb0982 0x2c615280b09993))) (q (q (w 0x3ace196819b057d 0x20cc4dd82b516f5 0x33860088ce09d73 0x342475ec3730459) (w 0xd2414b8ebf872a 0xedc7494ec19a22 0x3b2e1568b7a9d87 0x194c5bd86e1138d)) (q (w 0x3b3e0bd89689d9b 0xc768c95d0eda 0x3b6633d85f29dab 0x3b764cf8ce3143d) (w 0x3b7e0c38ce712ad 0x31de1a48c7715c9 0x2fae2b3867b17d5 0x84a770c1bf05cd)))) (q (q (q (w 0x6ac49e865f158a 0x2e540d58e0c9dc7 0xa341044ee5874e 0x3b9e53082c903aa) (w 0x27ac0df807116ad 0x200c65482e710be 0x6a450a829f0562 0xb4c6ed82cd10a6)) (q (w 0xd2407c8d8f06de 0x29f43b38a1f1dba 0x5ec380876d0626 0x3af61bb8ebc9dbb) (w 0x3b0a688cd1115da 0x55450a80930252 0x2a7463c8ad102b2 0x159c2bd856d0f7a))) (q (q (w 0xdbc65388531096 0x34444cf80f91b1e 0x217c50f803b0692 0xc4c53e894311ae) (w 0x34406f87670eda 0x5ec0bb8edd017e 0x3b5429086eb0982 0x822688cc9f139a)) (q (w 0x26da761c1d500e2 0x159c55b4edd8eda 0x363c4258a9d0eae 0x3b742e4816b120e) (w 0x334416689930dba 0x3ba629086eb0982 0x39dc1ac8ca91361 0x2ddc4508b131372))))) (q (q (q (q (w 0x29cc7724eeb97c2 0x4ec2734ee5874e 0x1ef454e836f156e 0x3bac429884b1326) (w 0x1c0437584c11482 0x4ee4db8ee50a42 0xf842f18bfb0a05 0xb3c4dc89bb031e)) (q (w 0x26c41568b771d96 0x3b407c8e771326 0x5ac4838ee50276 0x2774530876d136e) (w 0x1c0437584c11dd2 0x26ea09dc92f0a42 0x26c44c983e11d96 0xf6c35f8de51b1e))) (q (q (w 0x3b9463c8a85107a 0x3b9c29086eb0982 0x20cc3b689b7151e 0x34406f811f022e) (w 0x1d9c4e1813b017e 0x34444978c9f1daa 0x2ade3b68b1c8277 0x6f25fdc76d1309)) (q (w 0x327e10482110cb2 0x2ada688c6590d59 0x1c64656413b8276 0x3ad61d78eb49b1f) (w 0x322276aca6119a1 0x9a4104437d86fa 0x1dbc09d4c8994c2 0x3b9653e89068277)))) (q (q (q (w 0x1b2c66383350589 0x211c3ca8b0d0bf2 0x331e273884318ea 0x2a3a773c16d1375) (w 0x3ba62d885a50ede 0x2dec370864d138d 0xf6c1f08ee7138f 0x3bae0b589009dcf)) (q (w 0x140a776c76f1dc9 0x28e2777c3e11886 0x3bc63b7813b0196 0x5c38c817d16d9) (w 0x68c49789bb1832 0x1dbc51c417d8ede 0x5f45768eb89de7 0x1e0400c817b0ede))) (q (q (w 0x3bcc2bd856d1766 0xf741f08ee501e2 0x17244e685671dce 0x11407683db0ede) (w 0xf766f289b082fb 0x5f60be8eb982f6 0x20f41ed86bf17fe 0x1dbc77884e7150a)) (q (w 0x3ba429086eb0982 0x331c5688e249dcb 0x84c0e9818f10fa 0x27ac03d866516ae) (w 0x271c50b83e107ce 0xf6c35f8bff01da 0x2a142bd856d107a 0xa5c694831309ce)))))) (q (q (q (q (q (w 0x1db44db8943143e 0x1bac2608ee50ede 0x3ba409d82b70a42 0x2a164e685670ece) (w 0x2c6e542876f1635 0x2c6c772c76d133d 0x41c7734a85950a 0x28e466480b11dda)) (q (w 0x137c1cb84c107c6 0x2a7475c876f0b92 0x1c0452088531096 0x5f41ed876f0a42) (w 0x1f720bec76f07b6 0x2c6e6b786590d02 0x5ec3b781a31856 0x26c2615c3a70812))) (q (q (w 0x30ac0bd8ee794e6 0x5f4281884b153a 0x148438084c10ede 0xe9c2b38ee90276) (w 0x3b320beca8509be 0x5bc47a4c2b961e 0x3bb60b788ea9d9b 0x9241164ef19362)) (q (w 0x21f41ca875b06e6 0x19945ab821303a6 0x38941d689eb00f6 0x287c4db82971636) (w 0x1d9c3b7876d1286 0x5f454283a70ace 0x102458d8bac82fb 0x26ac54283a70ace)))) (q (q (q (w 0x29ca77ac76702fa 0x26645428ef7874e 0x264a542c17d1dea 0x2a147724ef582de) (w 0x271c4dd417d82fa 0x3ae277cc17b150b 0xf6c1848ef907c2 0x2ffc281894501da)) (q (w 0x20f454e86bf114a 0x4ec29087010982 0x32c77943099dd2 0x5f4375830909ca) (w 0xc2626085210276 0x2d4c4a2c4ab0d41 0xe541b9822d169e 0x199410881d310fa))) (q (q (w 0x285c1f089eb00f6 0x1afc28183db138e 0x1394653883d01da 0x250c50f82971a52) (w 0xc243b7876d136e 0x148438086eb0982 0x1d9c774813b056e 0x10fc4c9417d82fa)) (q (w 0x5f60be876f0eda 0x5f4184c76f1da1 0x17b426540038006 0x139c161845f004a) (w 0x10fe1b387da82fb 0x130465e8cc9008d 0x229454e82d50532 0x1db4456880313a6))))) (q (q (q (q (w 0x35b445186bf172e 0x1e9407985210dd6 0xc09d82ff1dd2 0x72c53e83708bdb) (w 0x1e043af87db16fe 0x9411b87e503ea 0xb0c160817d074e 0xa84260855909ce)) (q (w 0xf6c54e82d50532 0x130465e87010bda 0x200c4e98795114a 0x2e5c3b6876f115a) (w 0x1bac6b688a30d7e 0x3ba43d280f30a42 0x5f6001813b05fe 0x1db40be855909c9))) (q (q (w 0x22944018a9d13a6 0x4ec0018d6d115a 0xe29086eb0982 0x26f409dc17b1431) (w 0xe001876f0eda 0x21020bec76d0275 0xdc6440857d066e 0x17b671a8a91035d)) (q (w 0x28ea2a7c54f14e1 0xf04219475f8ed6 0x155c06a43c18962 0x114a3d2c2ad0176) (w 0x322208cc1a50232 0x20c55948418592 0x139a559c57b0766 0x3b1c1084b539d6a)))) (q (q (q (w 0x2d4e54e8b5297ff 0x30c64c3881b1861 0x9a403a80b305dd 0x197c74f820b041e) (w 0x74c0d58b7703da 0x289c4fa8baf14c2 0x2f0203ac9531476 0x2fc5864c89834e)) (q (w 0x329e16582cd031e 0x106a65ec69d0c41 0x199473c4cc980ba 0x1e8e1d987a29d3f) (w 0x28bc44e89a70bd9 0x269e14684c1171e 0x1a746138d690d65 0x63c103889d145e))) (q (q (w 0x2bec15880d1059e 0xa344d3807700e2 0x254c27e8a610682 0x1a7c35849a793ea) (w 0x3ae60388afa9ad3 0x199461f8cd50421 0x29844d3828d00f6 0x11fc40c49a792a6)) (q (w 0x1964302447f8982 0x2f041164ec78d02 0x3ba623683d29da3 0x1ec6f2866515d5) (w 0x123c22585c695d7 0x379425b85df07b2 0x16441ec4ef394e6 0x3b42779ca731de6))))))) (q (q (q (q (q (q (w 0x99c5308e63191a 0x197c731c20f0426 0x2152768c1ab00f6 0x198c73c40ff81fe) (w 0x3be63c085a09cf3 0x7aa77dc3d90875 0xb3c1338d0100b2 0x1ec3338e6b041e)) (q (w 0x233c38886d70aaa 0x111c2438efa919f 0x2c2c63c4e6b9a86 0x33a585c6f518f6) (w 0x106c40c847b0036 0x1afc4178b17172e 0x3cc07d887110f2 0xf845b2889d0bee))) (q (q (w 0xeb437a84c10bc6 0x1bd46ab85f6819f 0x6ac5968e6288f7 0x355e0df820e98f7) (w 0x386a6dac6f51b69 0x1a4c5d24a919522 0x2e961f08e1b082e 0x3572731c7fd05c1)) (q (w 0x3bee0d582cf0dae 0x181c302803510a1 0x1b4c36b82cf006b 0xfa40e68bee90a3) (w 0xabc0d2822c9dfb 0x2faa77fc2cd05a6 0x1d54572818f017e 0x1b442298ac30bc6)))) (q (q (q (w 0x19443948349142e 0x2fae50a89b70dea 0x38d239ec73d15c9 0x25fc4c48aef1886) (w 0x17b40c78d5695df 0x1382621c4c1113a 0x154c7224c6198c2 0x206424f8d269aaf)) (q (w 0x213c3c38a9d105a 0x28fc777801d1096 0x3c0638784c1019e 0x3b1c30181ad1dd1) (w 0x297c6ce8c070da6 0x3ba632e85eb0e86 0x394637a8e5109c1 0x2396472834d12f1))) (q (q (w 0x8b44b0869f187d 0x1d0439f86871cf6 0x2d3c4a987570eb6 0x139a781c665096e) (w 0x5c447c4f05803e 0x2972784c57d1e0f 0x213c5c48883117e 0xf9c2d786950a06)) (q (w 0x1f0c75a8db49e17 0x29cc07880f713ea 0x289c1ec85e3134e 0x1d4c6b7867b0d0e) (w 0x38ac48e81f70eae 0x37bc5178f0b02d6 0x23e44cb856d1d96 0x3c2451d821917c2))))) (q (q (q (q (w 0x254c26084d90ace 0xc65147c38006 0x178c1d6847a9947 0x2ddc1678a27031e) (w 0xeb453a4b77855a 0x24745d785b1144e 0xbd408c837d1082 0x2bec57681d900e2)) (q (w 0xf845bb80bf01a2 0x28bc15689530982 0xc5f089971d96 0x29b42f58ef28233) (w 0x46403a89f502d6 0x328c51d8be10e0e 0x13644d48a1d0f86 0x1d64e6800309fa))) (q (q (w 0x321c08ccd57133d 0x2c4c0688ed486fb 0x28ec5f0899715f6 0x1d41ac8aed1946) (w 0xdf44d48953143a 0x214439440758006 0x3bca3e1c65d0356 0x1dac51d8be11da2)) (q (w 0x27d40b5817b1382 0x21064d48953143a 0x21043958715152d 0x136403a851b0a3e) (w 0x1d60f6800309fa 0x28ec3b88ec11381 0xc4d489530ed2 0x2b0a428cc871083)))) (q (q (q (w 0x39146ae8a758242 0x1dc44c98349152f 0x210442887691356 0x19ec630407580ea) (w 0x2cd41d685e3174a 0x2064421882d107a 0x5ec50e48418982 0xc3b589c110a3)) (q (w 0x269e1a789a696ef 0x29044258a9d18f2 0x13040b5891d0b62 0x5ac48e4ba58dea) (w 0xeb45d28ca381f2 0xc51d870f1dab 0x1dc03883a49e13 0x188c32c8c7b1d8e))) (q (q (w 0x3c245134c7b8356 0x27d40018a3b18f6 0x6145854f098006 0x247407c89a71e06) (w 0x31ec0b583a7144e 0x3c2400184c114e6 0x269e0018a3b143a 0x3c0e77981411985)) (q (w 0x27d45398c7b02d6 0x13644d3851b0a3e 0x28ec50e82d509fa 0x136c63549a78006) (w 0x1d45bb89a689b7 0x2d5a5bbc771134f 0x200c03d829f1dc2 0x2fc42989f5059a)))))) (q (q (q (q (q (w 0x3e46d38a411952 0xd6448e86f50ae6 0xe540b48a2711f2 0x169414b8c7b02de) (w 0x3b861a4851d0e1e 0x31e2784c55d0b35 0xd2786c6f5075a 0x196401acddb191a)) (q (w 0x27d47868a270356 0x2702787c34909b2 0x1da451d8b771dc2 0x269e03a8003134e) (w 0x2dde3b58d57143d 0x28a46058cc91885 0x38d4427882d07c2 0x39e2664c4c113ee))) (q (q (w 0x63c53082cf0246 0xeb42f180cf194e 0x250c50b8a150dea 0x146c53585530dae) (w 0x13047228d5d18f6 0x194403a82d50532 0x48e4d38b77134e 0x2854420857d11e1)) (q (w 0x26dc3e186f10a16 0x154c2aa8a17143e 0x1b5c32884d914d6 0x198c397851b0e52) (w 0x5b60b6891694d7 0x269c091870f14d5 0x17645f54a6b80ea 0x1b441a4873d1906)))) (q (q (q (w 0x39146ae81350a36 0x13040918a6b0cc6 0x146c72245d9934e 0x3cc07d8f0094d7) (w 0x33245148c0b16ef 0x13646e287c313ee 0x147403a82d50532 0x198c3288a310b4a)) (q (w 0x1d64d385d90ed2 0x357409a834914e9 0x1d43b88a759c8a 0x310a03ac9a70bb2) (w 0x13044c48aef00ba 0x17665d5898712fe 0x1da4577cd571309 0x1d44c88003131e))) (q (q (w 0x263c3b88aee97d7 0x2612577c0750006 0x355c4c74c0b8ee2 0x2eac5bb4c438006) (w 0x26244bd897f0bb2 0x310c4c285a5130e 0x25dc3288e450a36 0xc4c78663190e)) (q (w 0x263c722855500ea 0x1ad22ecc0750006 0x176477486811d92 0xa5c3948e450da6) (w 0x13643318aef12f2 0xc03a898f17d6 0x212c54e8d9080eb 0x1be42608e35113a))))) (q (q (q (q (w 0x17662f183ad0a3e 0x1f9427382b90bed 0xae637c8a9d1486 0x1efc2488e7b17fd) (w 0x76c5bd89c70566 0x6760ce8b068bef 0x101a3dfc0bf1b69 0x227621b843b090e)) (q (w 0x197c0d683c70c15 0x2dde1f18e9295df 0x6b41e38e071139 0x1ec32f89970216) (w 0x2dee0658f06913b 0x3fa5f5c6d30c0d 0x6bc51740ff820a 0x28fa082c1bf03b6))) (q (q (w 0x30d41d04a919522 0x34041ed87fa9887 0x2e44580824c994f 0x28fa580c2a105f6) (w 0x332626083ad1502 0x1d7a6c8c26703d5 0x1be471c4e798006 0xc73c89c09c73)) (q (w 0xf844e38a2e9cf3 0x2a7a4e3c50307b6 0x23e446e8b91094e 0x287254fc16f02ee) (w 0x3ba60bd8ec98ed2 0xc51d8e790006 0x3c0625986b49cf3 0x932783cd571cf1)))) (q (q (q (w 0x19746084f118fe2 0x1c2c38789a29e27 0x295c5c589ae9e2b 0x1dac3b489b69e2f) (w 0x1ca278dcf071e33 0x1dc450f4f1d8cba 0x3c6c4e18f071e3f 0x3c6e6ab8a169e0f)) (q (w 0xc4c2be86631081 0x29b472248418df2 0x3c8e3288f1a9e43 0x21060018f211082) (w 0x2106420870b1e45 0x39e2792c3851651 0x210403a4f279c8a 0x21063b48e791e0e))) (q (q (w 0x82a3e3c7c70b41 0x2852794c1870312 0x63c1624f2b9aae 0x211c33d87950c0a) (w 0x23c4440833706e2 0x267c1508d171e4a 0x3c4c37c84c11aae 0x1ccc33187290da6)) (q (w 0x5bc47943719e56 0x1d43b483709e4b 0xdc64208e791e0e 0x1102420cc5b1429) (w 0x194451883e11122 0x37144fb8d57143e 0xdc473c8f0700ea 0xfa41f38e9286e3))))))))) (q (q (q (q (q (q (q (q (w 0xdc428d8f269cf3 0x68400e841a86e3 0xcb41938803105a 0x139c71c88471086) (w 0xbec15086f9160e 0x2c1e78887fc865b 0x2a0e1ed83a71505 0xb0c12d802509cd)) (q (w 0x96e37c87f1153a 0xaaa749cb8b1481 0x1e8c2724f078ad2 0x1fc454e824d09ce) (w 0x9405647a38df2 0xb0c27384e50a12 0x1fc454e8b89049a 0x130417087fd1002))) (q (q (w 0x672056c2a10df2 0x272c520419d876e 0x5ac2d8891c8a13 0x2c3436582c49397) (w 0x1e8c7314f118df2 0x13042d785ab06c2 0x1d2731c2fb0542 0x3c9e0018a1d16f6)) (q (w 0x3cb62c3859112c1 0x3cbe00189cb1439 0x2f22798c00316f5 0x3cba799c1cd07d2) (w 0xbec6e04f358b4a 0x29cc4fa4dc18542 0x2a7427383a7075a 0x13043838a411096)))) (q (q (q (w 0x3cde03a86f90006 0x3cda329c6531c0d 0xc50e8f351e4e 0x3ce60b788f89e6f) (w 0x139c41e86bf138d 0x271e38384c1075a 0x1afc28183db1bc9 0x1be426084e7107a)) (q (w 0x27d477b870700ea 0x3b403a86f9138e 0x5ac50e4ef78006 0x3cf607c891d1e77) (w 0x287479a8ef71352 0x3bde7938f370006 0x212c54e8b911e71 0x3c9e26087071482))) (q (q (w 0xc03a87711382 0xd7279bcef71e6a 0x1f7c517435b86b6 0x6fc0ed87070d26) (w 0xa5c5ab86650d66 0x27d42e8807b093a 0x2a7454f8b3510c6 0x23e45c88573107a)) (q (w 0xc26089a902de 0x3cfe0b4891c86bb 0x1dc44e0835d01f2 0x1d479a8ef71e6e) (w 0xd84056435d8006 0x2b617d870f0b56 0x3bde1d385671635 0x212c54e84e709ca))))) (q (q (q (q (w 0x35bc36c8ec69e6b 0x229c77b84e69e6f 0x29044258a9d1e62 0x287437c84c10e0e) (w 0x69c00b4ef78006 0x5e34087531e6e 0x28bc28183e113e9 0x124434d86bf1bca)) (q (w 0x12b427286ab107a 0x164447c89610196 0x5c2b385930b0e 0x130438386590d02) (w 0x3b400189530df2 0xc50e89a91dee 0x1c3c1b08508802f 0x287465182fb0542))) (q (q (w 0xd745138f2f002e 0x5e001837100ea 0x23e406581810499 0x60637c85670b26) (w 0xc50e80171595 0x26520d3c771002f 0xd0e1a1888b1cf6 0xd0c6928e7b1211)) (q (w 0x3a5a1a1c6590d02 0x174424e8659052e 0x247454e85a710c6 0x23e40b48b910ae6) (w 0x3c9a74bc4c102de 0x270277bc91d01f2 0x289c00b81a71d2e 0xc1b8807506ba)))) (q (q (q (w 0xefc3ee8752802f 0x8dc10d41a78d1a 0xa5c3448ebe8437 0x2b673180ac86bb) (w 0x285a3eec7391d69 0x1944731c72f0aa6 0x16942d885589d7f 0x21cc50b455980ea)) (q (w 0x3e40234f2f9346 0xa8417d83610a12 0x1c1c00b8c870232 0x4662ac80750196) (w 0x15663318c111345 0x1b208cc7710231 0x111420d84170946 0x1de43c388290f32))) (q (q (w 0x3ad4196819d0f46 0x1b617d82a1139a 0x2b407d80f30a02 0x7b426085af0b56) (w 0x1c1c1b8874300ea 0x2e02056c9cd0232 0x22fc3f287650c1e 0x212c5c487391006)) (q (w 0x3c2c5cb806d10a6 0x3ec0798f2307c2 0xd8479080ad0a12 0x13041be82a105f6) (w 0x1d437c81ed0006 0x1c1c1b880170e86 0x1e1c0c1406d8232 0x37cc1d783ad015b)))))) (q (q (q (q (q (w 0x1b208cc6f91c72 0x37144cc406d8ee2 0x2a745218e50833b 0x38d42ec884b0e62) (w 0x178c1d6870b0982 0xae43988e50865b 0x26e215cca9d1486 0xeb415c43719e4a)) (q (w 0x3bd447342b98bc6 0x212c15c83711e26 0x13041f08a3f1122 0x19442ac87070b4a) (w 0x73c25087c68947 0x212c43f8417147e 0xdf20e7c2b91052 0x6721bec0750946))) (q (q (w 0x13821bec37d190e 0x183c69387e50fba 0x73452e8f0b00a6 0x1c3c37c8c0106de) (w 0x212c54e85a50542 0x2e2445f884f1106 0x3141f084c116f2 0x140649489068947)) (q (w 0xd0c1bfc59906fd 0x3b1a1a1c1691b3a 0x159c6ce4559830e 0x140407c84a3114e) (w 0x16944e686f90686 0x3c7436985590da2 0x2de442582b906e2 0xf8403a88910e1e)))) (q (q (q (w 0xb121a1c4c106fa 0x237c192818f0946 0x23a40b48c831d8e 0x3c7436886d30686) (w 0x212c3ca82b906e2 0x13044488b7910a6 0xa8438789cd0df2 0xd0e1f0807506fa)) (q (w 0x212c54e8b911d99 0x2f7c48b85a70a0e 0x13041a189bb02d2 0x1c3c16a865100ea) (w 0x2e44778434386fa 0x169c283884b153a 0x26c40b4890d01f2 0x128e38784c11b8a))) (q (q (w 0xd0e1be80750686 0x2d4a280c71f1e41 0x214c425856d0162 0x295c5298efd1e16) (w 0xcb2058c0f906de 0x355c795891301f2 0x2c448945d982d2 0x316c47881690196)) (q (w 0x1be426085d90cba 0xf8438789cd00ea 0x17666ab89b68163 0xdf41a185010162) (w 0x2c40b785d88163 0xd0c3288f1b0686 0xd0e70b89628163 0xedc1becb350621))))) (q (q (q (q (w 0x32141618cdd0fde 0xa8437c81970bc6 0x15bc272450185fa 0x38e43fb81d1162e) (w 0xa8437c84c10582 0x65412e41d185fa 0xe5413d81f904bb 0xd641b381d1064a)) (q (w 0x1f344258edb16f2 0x3cc07d825b0ffa 0x71c15087070982 0x141a0e8c50105fa) (w 0x1b44494456f973e 0x183e0658abe8bb3 0xbf42b780f903a2 0x13042d28343038e))) (q (q (w 0x7461508707139a 0xd0e0e88dad12c5 0x21da32ec0f914f9 0x1394273800108be) (w 0xf9c2d58a9d04b6 0xb8c5e4856f0ffa 0x1304280865d1e66 0xa8438386f9139a)) (q (w 0x3cca32ec2fd038e 0x34a432e479981f6 0xadc05881d10686 0x25ac2ec8c0683a3) (w 0x1d8c76d434391c6 0x220c1a182fd0c32 0x212c42788030572 0x13044488b7910a6)))) (q (q (q (w 0x29f21a1c3e10e0e 0xd0c76781c71802 0x2c426081d107c2 0x31cc4b441d18542) (w 0xeb4582434392da 0x28522ecc6f9032e 0x17640bd8a171b02 0xd0c17e82a10982)) (q (w 0x23d41a6892c8687 0x197662686d10e22 0x19743d1cc17142d 0x2de21a1c3430196) (w 0x1fbc39c86bf0556 0x13041608e390232 0x139a08cc7070df2 0x2c5c5bc84e51e0e))) (q (q (w 0x13043f787f70d7e 0x200c0fa825c8cbb 0x7d617e8847107a 0xaac3678b890a05) (w 0x139c19d85690e76 0x20240fa8b9109ca 0x6543c387790306 0x46432e82c3046e)) (q (w 0x1c1c37c80f301f6 0xa8417e85d90b4a 0x86c16141198982 0xdb442987950582) (w 0x1424520857306ce 0x1c1c37c8119114e 0x46617e85a50542 0x2afa0c1c0f90c1d))))))) (q (q (q (q (q (q (w 0x60c284821b86de 0x36dc17e81190196 0x2c43a183430b4a 0x7441508707139a) (w 0x8de58184e48307 0x1c4450b8c0513dd 0xaae38f8a6d0e56 0xd0e4b68bcd12c5)) (q (w 0xb0c0ca80ad03e9 0xa8442387950582 0x2e4455f40ad85fa 0x2b637c80ad03eb) (w 0x15a64758bcd11e9 0xb0c3fb8b1703e9 0x1be426080ad032e 0x3cc17e82a10e0e))) (q (q (w 0x86a056c0fb01f2 0x2b445385090ae6 0x169415087070df2 0x5bc2b440ad85fa) (w 0xaac1a180ad0196 0x273405881d10306 0x1d6c33d88b0815b 0x2f220c1c56709be)) (q (w 0x3c120e8c1c507c6 0x7f43fb806f162e 0xd9c12e82c303f2 0x96c3fe87cd1db6) (w 0x71c15086f9139a 0x20243c4406f8a02 0x29043bc83671096 0x1be426081d10a12)))) (q (q (q (w 0x32c17e82a10e0e 0xeb40cb80c5019a 0x85c1b382d883a3 0xafc458823b0676) (w 0x11dc3ca88b718ea 0x211c41e88430d86 0x162c40c847b1972 0x1be43a185670b32)) (q (w 0x65c47482fd0542 0x19243cb41f5875a 0x1d5c36c873f15fe 0x127c58b87f8842f) (w 0x22cc15f88290fee 0x20240fa8217064a 0x3ec02987791126 0x13040cb83ad03a2))) (q (q (w 0xa8438386f90e86 0x26c4058895d05fa 0x31406689bb179a 0x7462d280cb11d2) (w 0x26e44db864317e9 0xa8426085d90232 0x2f344d8871105fa 0x7444dc41199376)) (q (w 0x2dc46268643136e 0x1d0c4dd87110232 0x3a0a08cc0b112ba 0x1c1c2d2856f01f2) (w 0xbf406588e9038e 0x2ca426082a112ba 0x273408c80cb11d2 0x28920e8c0b1015a))))) (q (q (q (q (w 0xf8416087fb064a 0x15bc079806f0cba 0x1c1c37c89cd0b4a 0x130415082fd0f32) (w 0x7d628089b9038e 0x1394273813d0b01 0x2a743c58b890582 0x1ff440085ab0fe2)) (q (w 0x40798e490ade 0xa8438386f90982 0xf846008a8c8003 0x7d44db800100de) (w 0x1e640e381d10a02 0x2b44ae82fd0232 0x2c43a184c10542 0x2d92000c707139a))) (q (q (w 0x268a037c6f9032e 0x2b63948b710e2a 0x4664d18bcd1331 0x74605686491d99) (w 0x27ba0fac0010196 0x1c5439585550c92 0x326a08cc0ad0232 0x1e9c07e4217894e)) (q (w 0x156c44480ab025a 0x3a6c22d8cc70cfe 0x1d6c2b381d1026e 0x19ec11d86c3064a) (w 0x65c4588b931e22 0x17244e6874309b2 0x31d441e88470f2a 0x1be41d684e71086)))) (q (q (q (w 0x141c24f83e31b66 0x210c35f882d16f2 0x13041d684e7107a 0x169405687070df2) (w 0x195451040ab8232 0x2b405580fd8c92 0x2ac3248f2e8157 0x2c400080ad03ea)) (q (w 0x155438a89988157 0x30cc056c72f0e52 0x1cac2aa8eec8233 0x212a08cc1190e2a) (w 0x130408c8a3f0572 0x320c4d041d18196 0x7d636887150462 0x7d439486551e49))) (q (q (w 0x1c1c2d281d103eb 0x34a406580ab0002 0x4b42ad41d1856e 0x86e0788e790e72) (w 0x19e41d98169121a 0x1cac2aa89631abe 0x210c63a8c330e2a 0x2e4444888a7107a)) (q (w 0x13042f181190ae6 0x169438386f90162 0x196c4d04119815a 0x19544f642319332) (w 0x8c438a872b0aaa 0x7d2056c0ad0232 0x2b41f08cc91122 0x437c89cd0b4a)))))) (q (q (q (q (q (w 0x2662056c1d10156 0x1c544cf8119980a 0x7d638f8a6d0e56 0x267c0378c6718b5) (w 0x8c60fa84c112b6 0x1ca403786551429 0x8c4439871512d2 0x2ac0e880ad03ea)) (q (w 0x1be00080b10982 0x212c15c86551371 0x169438384c1147e 0x2ac32489ba8157) (w 0x1ca439585551362 0x264c4398715136e 0xdf2000c00100de 0x17cc43d88710faa))) (q (q (w 0x1be15085e3032e 0x200c4f781c705cd 0x3e452088530c92 0x266414f890d06de) (w 0x169438382cd02d2 0x29b44b1834919c6 0x1cac3948555158e 0x2b1c55640ab8e3e)) (q (w 0x7461a480ad92fe 0x2ae39581210155 0x2b638f8cf10159 0x7d62aa865b0e5d) (w 0x2ac3688c830159 0x4058871f03a2 0x2b61d68b0a8157 0x74632480fd1312)))) (q (q (q (w 0x290c4168883107d 0x1bd42f1884b109e 0x26144c38bab16f2 0xf8420484c112b2) (w 0x30040e3896a8463 0x5a40568215122a 0xf8411882cd053e 0x1ca43a184c103a2)) (q (w 0x26220e8cc07189a 0xd2460382310c92 0x7463948c4d03a2 0x10244c38bab1491) (w 0x8542f58a5e842b 0x1d5c4ac89890ace 0x1b443a18ac30eaa 0x8c211dc1d10e22))) (q (q (w 0x297c14d423182f6 0x8c412ec6550bd6 0x8ec1a583491312 0x1d0c0e886d30e22) (w 0x2564524898883a3 0x102467889871756 0x1b443ab85671906 0x30c2118c0e50e22)) (q (w 0x97411dc9870dea 0x25644c48977038e 0x1c54118834b0692 0x2fc07286d30e22) (w 0x2c43a180ab03a2 0x4d44bc40ab8002 0x600080ab0163 0xeb42ec86cb1619))))) (q (q (q (q (w 0x3ad2055c6f9032e 0xd2467840e5872e 0x16c41b7850883a3 0x1e5463a889e84bb) (w 0x3852155c8471086 0x227a16cc2f1116a 0x1d6c3ca8a430cf6 0x141c2b388531096)) (q (w 0x1c1c37c84c11b4e 0x214c3ca82bc8677 0x1c1c19d8a41064a 0x1c8444f433b832e) (w 0x5bc47b4343857a 0xeb46da437d8196 0xdf46038a2309bf 0x1304395855513e2))) (q (q (w 0x44de866f0cd6 0x2b41d687be86fb 0x19ac2608c071446 0x15544f845098cde) (w 0x262c1a4872b0a12 0xdf600089bd06fa 0x141c30a82db0ec9 0xb6e425887f1176)) (q (w 0x27c2284c6f91c41 0x288c0fa81ab0462 0x114c05f84e50dea 0xd2454e86d7059a) (w 0x14244c58ae50ace 0x19bc37d8715134a 0xb6c36884c10ce2 0x19b433884c10b4a)))) (q (q (q (w 0x1c4451586fb0cde 0xdf409d8715134a 0x1712000c001137a 0x3724000413b8d36) (w 0xb6e39f87568463 0x5bc1b78ca911e9 0x27bc0b4891717be 0x268c2d2872f0aaa)) (q (w 0x1c5438886fb0c56 0x114e2aa896286fb 0xdd2284c34b0379 0x156e3aa83950d12) (w 0x1cbc22984a30339 0xdf431786310c56 0x67611887150002 0x114c0ce8a75158d))) (q (q (w 0xdf431786310e5e 0x8c4000862b0e3e 0xdf6536872e833b 0x1c7c0ce8e630c5e) (w 0x8c438880010c56 0x28840fa8c58833b 0x1c44369862b09b2 0xd2c1a48e7088a7)) (q (w 0x27b2251c6030c0a 0x1b4c31b855518b2 0x31622b4c62b0e5e 0x1606315896b0aaa) (w 0xf8453a8891130d 0x1cbc2aa89ed06e2 0x16042aa8c590c56 0x1364229872f0ad2)))))))) (q (q (q (q (q (q (w 0x8c436980010c56 0x102462c4371833a 0xdc4420872f14da 0x18ac38f84d9033a) (w 0x67611886d30002 0xdc64c28c0512fd 0x18c44d88dc512b9 0x9140db44538c5e)) (q (w 0x7d43158c588ad3 0x426c84531372 0x67438889bb0da6 0x1a6c35940018462) (w 0x25846908b2b033b 0x37a44a9873f0e82 0x180c30283bf1ce2 0x8c632285e70d02))) (q (q (w 0x201212ec0f904b9 0xdc73883d30696 0x1a0432086030c0a 0x19401344538bce) (w 0x23741f583b700fe 0x3c42e8817708f2 0x2a74453804510c6 0x2e442b98891108e)) (q (w 0x5bc48e88f90196 0x65c37a84c102d2 0x2734013c7070b4a 0x4001801712e6) (w 0xe5413a86b2808b 0x12743258b2b1532 0x218416685d10dba 0x290445386bf017e)))) (q (q (q (w 0xd244a9870f01f2 0x78c57d44798b4e 0x34408b82f50b03 0x26a467182ad01be) (w 0x5a42b3891d08f2 0xd246178c6519e2 0x5c4fa8045131e 0x17ac0008003145e)) (q (w 0x15cc54f40458dea 0x1694260816f11f2 0x183e2b988f88bb3 0xc2ec461582de) (w 0x237441682168c87 0xd2478681771086 0x1141d68643131e 0xc00b89730982))) (q (q (w 0xa8412e40458002 0x214232ec70f0c87 0x1160008003008a 0x27d400b82b70461) (w 0xc5178045144e 0xefc74d466f8002 0x265c2ab46718c06 0x19c634086708f13)) (q (w 0x19bc4c7834902de 0x179c26c89f50c8a 0x45178045144e 0x114a322c5c90006) (w 0x19be26c8409056e 0x3e42538aa91481 0x5a40bb891d11ba 0x5bc47c85730b4a))))) (q (q (q (q (w 0x276c0d887888f17 0x26a41568ce70e32 0x1914337898f0f16 0x1145138707002e) (w 0x21440008003145e 0x1712022c0010006 0x216c303464584ce 0x5a477b46078c06)) (q (w 0x842337c5a50002 0x1e2614b807b03b6 0x19bc4d4802712e6 0x28bc022862b139a) (w 0x8c2013c00113ea 0x28bc0138a271d2e 0x214400089f5056e 0x176442840278002))) (q (q (w 0x9e01380010bb3 0x2fc090811f194d 0x11e4337c9a919c6 0x13645138c2f0dea) (w 0x5bc47c85730692 0x19c223cc169123a 0x172423c86718bce 0x11e626c834902de)) (q (w 0x1e5e75e8ee11351 0x1ec14b8291072a 0x21444a9834908f2 0x2bea23cc62b13ea) (w 0x11e402247a780e6 0x4013898f145e 0x1efe40283d288f3 0x181430187c7836a)))) (q (q (q (w 0x18f451385e70d02 0x17423e6c4090c56 0x218c46e87dd894e 0x15cc7878a9d02ee) (w 0x5ec0b48a1d1752 0x5bc47c87cd12e6 0xd2426084fd09b2 0x9c4c784790812)) (q (w 0x9e0228001145e 0x11e638082ff0c85 0xefc5da84ab0d69 0x1814301873f1656) (w 0x258c22988b88f9b 0x25a431d8a149013 0x1ab425b8681107f 0xb1a420c62b0d66))) (q (q (w 0x19c441f485b8616 0x19c6315816f02f6 0x248c31d8e0b128d 0x21de3158187031a) (w 0xadc404876d0ce1 0x224e022802709b2 0x2cac34e876d1081 0x21dc449833f10fa)) (q (w 0xadc02284d91012 0x11e44cf4809804e 0x46c2fb484194fa 0x3ca40ed821100f6) (w 0x21dc3b6884090ef 0x210614b84fd02f6 0x224e5968ac50421 0x11431588411011)))))) (q (q (q (q (w 0x1b643e64809804e 0x1f363408c831a4a 0x21060bd876d142d 0x2cb2404c0271012) (w 0x256245cc93700f6 0x27aa46fc9870c76 0x13643b6817b0ce2 0x1ab2338c027008a)) (q (w 0x21f43408b2b0d3a 0xcfc1a4892711be 0x9c022862b0ce2 0x34416646719012) (w 0xe0c0d482af10be 0x1ec5a48b8f0426 0x5a443b876d13d6 0x13f455b839502f6))) (q (q (w 0x202401380450c56 0x224a157c671052e 0xd245d8897f00f6 0x19c4157834b067e) (w 0x210440480450c56 0xd243e342af804e 0x1a0422986050c06 0x18ac640896b0bce)) (q (w 0x6b43df860288a7 0x19c62f38ec70d02 0x1364338817b1c49 0x122c25e47bf8c56) (w 0x1ab40bd817708d2 0xa5c3408ad10d6a 0x114c31587bf1442 0x1364204863f0c72)))) (q (q (q (w 0x309c2438bfe8f7f 0x3ca443e869d0d66 0xcfc1a58bb1052e 0x3af4080886e8f8f) (w 0x1f1e27e87c69013 0x11e408d82ef1345 0x1ab413882751126 0x5a443e8681122e)) (q (w 0x252c5108989052e 0x1efc19f83490f8e 0x102431f863908a6 0x11431584d9055e) (w 0x6b469d4027804e 0x4f43c94045878e 0x32c272825b0582 0x4f654e82a10982))) (q (w 0x9c000817d1465 0x5a410d891c804f 0x20f46d383b70766 0x2e444488573161a) (w 0x16940b788f90196 0x2734260819710a2 0x1bd4519801712e6 0x17d8bc6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9335173945988599160896),(1,66527433515093),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,74959636293042663672438869),(16,89464347826474012186419205),(19,76471678993253293529669696),(26,574473397053909695618010652836),(30,465555461777269711263840507267469782843399),(34,1040457421494231173),(35,6442696732),(36,15099961385),(38,972895729294057607),(40,927845989125062799),(41,15089819494550180372486),(43,963883583378350231),(54,51081027056884454653599809),(55,19275996696641136275219697266059452420),(58,6235476935654773530676),(69,1067465272343003277),(77,1013431976379072695),(78,310374907631947240924395466014091417723028),(84,25691666153878105062809606),(85,17282012686477014779950871359279931412),(86,42040648907882479308633680435722469449),(88,1139547607807819828),(90,837756402579759253),(92,1008923427472842921),(93,99517749108884),(103,1182081070102621323906698701715227506674925604),(106,74356022280282247196229780),(108,1639378441399271461),(114,262470492295739760873408970758),(115,139102516584605),(116,959366238378991749),(117,954862087519248519),(126,136904834859108),(127,819742553490358326),(130,7261716711681375559422779744510025),(138,7896021713497137275014),(140,1121520014487781430),(145,3671534594034602380215771791368244),(152,119859720708242),(154,1139547607808778304),(157,1044962121036120230),(158,2630074412706642076008537650788723465253448580620911616006),(160,963870386419851397),(164,102265185853589),(168,9335047902374241239068),(182,1035951622306185246),(190,41209982671522942132695278153403899957),(191,1139534415078588564),(192,2821381865111129489465398906522467213079126066),(193,59155777727555370786110820945139933205),(194,125359158239381),(206,1044962121103302832),(207,10773132750418941878276),(208,28317776298905680239081928889019472716925268705284),(209,16913006713),(211,9335097462319430082761),(215,13208332683068834390054),(219,810742502202318980),(220,1026915284316102788),(221,1026919682362613892),(222,1026919682631049348),(225,2150190453584585897409895756611588),(228,108203325431501441642864647),(231,57220833327320964906520535603561905316719196377160856434406808156913503895575),(232,9335165015762272690344),(242,819750800968704134),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981531652230),(247,129661648008656573673553942),(249,7969952817076222886035),(250,16711983305),(251,76473819180408546650243222),(262,60755385385630143480086664),(266,37886648971121421084241755067770109993),(267,812120101421584147895967621137),(268,139100503318685),(273,9076770979996205637767),(276,118210252169382),(278,102266259734690),(280,5132063717807273762735238409420920),(283,19275672138467955724196203581304766484),(285,4624835079179773564950567679475732),(286,130870204740245898366582796),(289,9335043396581027332258),(294,93090424349583742737989661),(297,27038962371691806019827911825009506821073671340036),(299,1130509621624406166),(300,10551960974367977103386),(302,292180448849497572301842300959),(303,93696104703966975552249871),(304,108203214755541699262930991),(306,128452426897000134244352014),(318,14905446628855839596585),(319,14610298719827592028177),(324,32038895664264827462058000),(328,8560158544446727987336),(332,1491011),(333,71335183677961894102401192),(341,844307751627136604152753627156),(348,567633027253073910914024390960517946613813),(350,11363464596172608667668),(355,11274756136),(364,609136019684333936175377432744),(365,139102986657980),(366,11437260579666835849238),(370,75264709114047156589224070),(375,104465886920854),(379,119989097627488584571437060),(388,11275280424),(390,119688268305299409180672066),(392,487333532955966191557898434356806246760452),(393,12952797212),(394,9335079443514820132892),(395,126035017979635242799349786),(406,42038944992342920971059411685986443286),(412,2535603289261842429467073706270749),(413,2821185841862173148996119464759394340104749076),(417,484613270905248446009908226648235730829332),(427,76169411023214990914322596),(429,14905446628856175190060),(430,76473302716614328085455010),(440,1121495269704794164),(442,869299742987010207),(445,108203214782563847118823494),(446,1121523858617925704),(447,9335047910077265846336),(451,127008023060627),(453,1062977070844739758),(462,99515802632276),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(476,762606126775057607192802918405),(477,76473007717346079250292900),(478,8302007727800893153481),(480,68010047270111171421732997),(488,1026937276964864197),(489,954875284611965060),(490,1026932878649892996),(491,1026937276696404133),(492,1026937276964839556),(494,8301926651459975839808),(501,252563344724350999821138575364),(512,215421516141055859897210675204),(513,963883583378350214),(514,1035941177416278150),(515,1035945575865442438),(519,792301272474860606768871071765),(524,93997708987587075187818537),(538,69823140833611887920095368),(543,14610298722576773791788),(544,138551418126364),(545,106114952101918),(546,15053020595190753755202),(548,923326993851793540),(550,93091014622876103306788905),(551,932334193106534532),(554,986377388634980484),(555,972894627567829125),(556,119860593524899),(562,59157542118927522824365464420080042061),(572,36573253062159405932781599),(573,2109620692289786548737523050905636),(574,108203214755541699263078479),(575,255046176864330880180107681814),(576,762647537207484560066054889492),(591,812120101421584155593287475268),(593,626468995062080380993931813032),(605,810742502202318997),(613,247610980104290664207699984388),(619,619044376919506660841263349906),(621,212523713521858119062874945332025236183443566644854801),(623,2190757759251544668354817846485012),(625,12544200349672429617172),(629,37480722140567033904218156),(630,1139534415213011140),(631,8154438278809367519410),(640,257522661737839312978049310740),(642,12617996333166656798742),(644,76472970675221550867980420),(645,106115020243101),(648,999917878962077846),(651,1013428127551529110),(662,972895731307405448),(664,1040453574143418569),(670,136904567349449),(679,136904298799273),(683,9076667379610442629270),(684,1139536614974103715),(685,76473782331960244063977631),(692,851279296895164548),(693,1643850149081956356),(695,19608019702233996458672811654976421910),(700,135252682399907),(704,74961924036119613473325176),(720,119687567288493311217205314),(721,1648378493358686257),(726,302085178237183191116553625620),(736,123160269340830),(738,1071984270166769830),(741,1139536614907093149),(747,113945095817806883876028424),(748,614076594583959964499606839349),(749,9334921795540850835510),(750,127008694149255),(754,125908377215123),(756,15436906723),(758,255046176716752421241219235862),(762,113945095673670252974342152),(763,574474001590606476477851779222),(766,9335174023512826806453),(767,1049450876786745509),(771,626467786025566774630070681732),(775,9150287688079015387221),(778,9150454321265228095573),(780,886400735498763035595321565225),(781,846786653651262990050518294547),(785,125906229469331),(787,13208364209366676987945),(801,292180448849497572301842325535),(802,8781695141206178537647),(807,8376927351593283010995480424947750),(808,16711999657),(809,8523301086195570999432),(814,26599578147827425649008671),(820,9150634525732254580777),(823,1551071084182497568231161744856134122140798221148140249142),(824,626467786099367270521226363049),(825,32702415023542671729326757736682564768141433520132),(826,2150098845719447346883892655210500),(827,8412674664949647474820),(828,881448370657337264749968433157),(831,1639378441399271468),(840,1135037413527748780),(844,1648378493358686254),(848,131407076245678),(852,1067481217745010876),(863,3383639),(864,2810177),(871,129359564235807841105625138),(883,15100870713),(887,589329584920792349826102902918),(912,139102985756733),(914,17613609726801645310645872814238875652),(918,1121524414615560360),(922,7261357684282907819923501408944169),(923,344407298485793898796376122307242885414932),(926,9335174025162362724533),(932,14429905059),(943,138555109081153),(956,1751936540138848260),(957,56497301374353818056886856690868830228),(958,1769950938648330244),(959,1116998272918429737),(960,1787965337157812228),(961,124521868339641412000743429),(962,1823994134176776196),(963,1842008532686258180),(964,8560329692229026635945),(965,41209982671527173151644453125954805815),(966,874017103053775739517267157009),(967,2089320948503085798942478038278166),(968,3514653),(970,3547445),(971,2821381859793609185091701199236143897496969301),(972,255042247670922653255986462727),(973,3350799),(974,3547409),(975,1751958533056086060),(976,1769972931565568044),(977,136904230879328),(978,9076622342513583374484),(979,9150490364358582894712),(980,67706967008232606685118516),(982,3416349),(984,1134989028035821620),(985,3547421),(986,3383583),(988,3547457),(989,3514655),(990,3547423),(992,93089354384378223936118804),(993,9187509989583680348329),(994,812120101089538250969568321543),(996,106109315309655),(998,76473118411310325072101538),(999,10957658747848140193840),(1000,3481897),(1002,3547433),(1003,124826092160020613624643610),(1004,1062977069368598727),(1005,1783483730447679532),(1006,106389051217826615441039377),(1007,108203214782563847118823462),(1008,36572293687334791633207316),(1009,1040435979809603759),(1010,126035018231867610875183154),(1011,130568490055422470280331314),(1013,139102919237789),(1014,262471398990104467994314973190),(1016,3416373),(1017,160950945671164982053652693012),(1020,31058091870267404045425355146334599523536998932486),(1021,35062427851553545898213396),(1025,3547447),(1026,139101979844796),(1027,3318109),(1028,8523265057398753345683),(1029,105565196853300),(1030,129757876101316),(1033,93998336330025013019721750),(1035,13208413748962578186278),(1036,102762421323925919114084425),(1037,12581143384562709635110),(1038,1026900988382969956),(1039,900800198816596040),(1040,954843394345042004),(1041,93696104843582412694151187),(1042,389300641935207681905832873525591345864708),(1045,262468981064678267941168398340),(1046,3481929),(1047,3514697),(1048,812120101569158104334538973254),(1049,864771401797632064),(1050,1121500773102297223),(1051,1134987379439861884),(1052,262470492037476332793191841836),(1053,963850593599782998),(1055,8412724196295184293984),(1058,2535551290943898797158613677056029),(1060,19275915527383199544317861489042161672),(1062,855784546394038422),(1064,136352394838112),(1066,819735405523927094),(1067,3449191),(1068,37363092622690908750083621025418102599588860182534),(1069,92367097372725),(1070,1035908187637710950),(1071,1008886589873487968),(1076,3514721),(1077,810728206269186100),(1079,1040435979809554582),(1081,16711950519),(1082,9335065929974743187604),(1083,8560329699375181070505),(1086,1139516821281816738),(1088,102763306749625409194074141),(1089,3481959),(1093,1139514621251829917),(1096,3579060210201176481821),(1097,8560158547195238596744),(1098,1139531116745236680),(1099,124826092412252981700476978),(1100,69521204589670400959856808),(1101,9076870068535266418886),(1102,5030604623533497340282486998098040),(1103,7221300422609028972431230869250068),(1104,864791743903596608),(1107,2393611563733162676467502080507924),(1111,26296534901074886576562205),(1112,107598382910851808959569961),(1113,1032473428561865710277509947433),(1114,106115489980583),(1115,3383679),(1116,127554691555400),(1123,3434472669205577010997255577311419464090288134),(1124,1062977070912282788),(1127,616563056158162221608379687076),(1128,8449581680390435315848),(1133,8781690634857772146854),(1136,954875284611965093),(1138,9334903780586948034588),(1150,139102986404013),(1151,711649014467035166),(1156,129757943029936),(1157,968374537145335958),(1165,117110941851817),(1168,1139538264174731440),(1170,1040449725517078678),(1174,1139548159779242141),(1176,1031448024021803144),(1177,135802303979677),(1178,1139534415213011092),(1180,139101979811997),(1182,1031430430090764457),(1184,13208413752811003355174),(1186,1076486768806142126),(1188,13872496534515737878569),(1190,9335097462319832539309),(1191,8412530547011919970441),(1192,1139529467276435661),(1194,990910679572062229),(1200,1117012568181407864),(1208,8117540287059636330629),(1214,125909182521477),(1222,968384432145875092),(1226,1062977069301235887),(1227,1116993323036344440),(1235,74960079298628309811388501),(1239,93694961046367352297766943),(1247,881448370657337257603008897060),(1251,22655316126870466281826318955342503753292796469268),(1253,1117016410699849815),(1254,67),(1255,626466878999079603339101806748),(1257,11437526309087281061919),(1258,9335065929974743187652),(1259,113945538413550667857018900),(1260,1008928926910234782),(1261,125906229543045),(1262,1139514621720789020),(1264,103669226351082535891025928),(1266,8302007721203017785480),(1273,767542471467787569887063613449),(1281,9335079442971306139816),(1287,869298644079460514),(1293,1139536613766406320),(1302,105015844151461),(1306,16712007769),(1308,15100018716),(1310,138549739921448),(1311,103366958043230825345597513),(1312,103367511432038939215175702),(1313,3416421),(1314,7969952822021810364549),(1315,3383607),(1316,2109625644956638050465994297081897),(1317,12617996333166656643094),(1318,9335115471769868869780),(1319,93696104730989123407880214),(1320,93694961032856553415680031),(1322,846786653983331405525146026057),(1324,7969952822025367224453),(1325,7969952822025367494789),(1326,945894392933638166542572634174),(1328,1139514621721690274),(1329,139104798736604),(1330,626472017376638421467923972258),(1331,136903760969800),(1332,119305065365576),(1333,16711491673),(1334,119305065463880),(1335,1013430876733325493),(1336,136903694819497),(1337,123708548612265),(1338,1139547607070482496),(1339,2352987313126665153439487945244684),(1340,11400380605617169432624),(1341,13023824702788266934294),(1342,12952797214),(1343,999917878961578119),(1344,103669669072943054303297556),(1345,33068542322030613306058537814301753364),(1346,59848912444900099224289344),(1347,119303454752840),(1348,119303454769224),(1349,123151745286174),(1351,6442975262),(1352,19608344260406572546971165953113079881),(1353,2548021),(1354,136904768684247),(1355,136901815607465),(1356,9335178503470605254818),(1357,13245311748956566044734),(1358,3416405),(1360,1022566885453503851782761398294),(1361,15200554017583746711632),(1362,1139538264443338948),(1363,8707894651363880632489),(1364,12654903335411828588624),(1365,11363739315200122454036),(1367,968378385771675798),(1368,8523368657784919367830),(1369,2353009603604228695642527703924753),(1370,1108009217821393055),(1372,8191327264457543041159),(1373,116561118240852),(1374,8412724170455587283040),(1376,2629943),(1377,135802303979668),(1378,869296994543542434),(1380,1139548157295566941),(1381,136354542321728),(1382,1121515067961434281),(1383,1116974629257904180),(1384,139103590645948),(1385,139104060145843),(1386,1108016912255041711),(1387,972887478728573000),(1388,9076622340864785694855),(1389,16711876791),(1390,138555109081185),(1391,1044931881915957383),(1392,106115624304809),(1393,7933005284632488460420),(1394,1139548159443738805),(1395,3088693),(1396,120960709206197),(1397,1013420428419694727),(1398,104465886945415),(1399,1062975419631083653),(1400,995412079304810661),(1401,16711868629),(1402,9335025395928627650708),(1403,8560262140434176327816),(1404,564566552341255224669725327508),(1405,1116972980930379896),(1406,139102986543292),(1407,139101979771037),(1408,240186967125711118610161115165),(1411,93997118714294714619019293),(1412,119305065381960),(1414,19275915559573569796066474858350149652),(1415,571989054014909715107240132740),(1416,8412697195593711812805),(1417,855784546259771542),(1418,1116992775226073129),(1419,3514709),(1420,1785062519713513823478733091405844),(1421,1139536614571671721),(1422,98962489475124),(1423,123709285892160),(1424,116554675683392),(1425,123709420126272),(1426,117654187327552),(1427,1044941227764777096),(1428,10536878144),(1429,106115355779234),(1431,139102986403949),(1432,1031448024156020871),(1433,8302007728899599098006),(1434,3383655),(1435,2941285),(1436,1139541563179573456),(1437,74357129233564150579642518),(1438,107900983300638041969311782),(1439,1139534415481462938),(1440,9335065933273479381197),(1441,1032468592268291441402105470996),(1442,1819512527466643500),(1443,123158188204128),(1444,1040442026653720711),(1445,1139548159779184797),(1446,131407076188334),(1447,1139538263033618601),(1448,65969876167093161339265914265216925700),(1450,1116992766971650089),(1451,905329639316308104),(1452,65894390187793823386845316),(1453,136904768807128),(1454,11437274090465718059046),(1455,8560320698775009566884),(1456,9298064316948259307644),(1457,93091568128783305247465492),(1459,3449161),(1460,106691540900119108827791368),(1461,59489240650539215899052608955766726694),(1462,9335178522162974015650),(1463,19608222563471558921442954922405707798),(1464,16712007911),(1465,93091568025198314727579684),(1466,968374537145360519),(1467,17614096576439607659686152916426702852),(1469,9150598436452498317333),(1470,9297978755151536250903),(1471,93696104730989123407880230),(1473,76473265994280557752893597),(1474,1130533264211607716),(1475,9224412492627606724791),(1476,3514711),(1477,2810167),(1478,732891939054749636707565772838),(1479,127005338443912),(1480,102762273731957281459183645),(1481,107598124629397786098835497),(1482,8412616123095850721344),(1483,103366625961301253502320695),(1484,130857454665901),(1485,136904768676053),(1486,11474298200596664598550),(1488,9076770979996407218326),(1489,7646755650474334818982092440109076),(1490,23112760238983727631638931978652739180579317645334),(1491,8523409192380991725769),(1492,117658348167263),(1493,8412616116498780954676),(1494,8412616117598292582454),(1495,1031427681043259561),(1496,1040433780048076967),(1497,14610298737421724516418),(1499,109964048474184),(1500,2353014560199572512209739983388680),(1501,16712007893),(1502,9335115476717939490980),(1503,105565196656692),(1504,9335097462319832473764),(1505,105564391350312),(1506,841834289141892124979080306756),(1507,1540284404713824326),(1508,1785067471473744751977227037753366),(1509,138551351017569),(1510,16711999689),(1511,93694961046367352297668639),(1512,93696104703966975753502742),(1513,103366958029716727928627222),(1514,11437373169657520111647),(1515,103366240837765),(1516,732891031327367257607480066056),(1517,15237474531176885067814),(1518,8523260544995784310824),(1519,8486322015906839584791),(1520,100617462030469),(1521,136905708339413),(1522,16712007881),(1523,2941225),(1524,36573991003988746660413476),(1525,1112516666678870180),(1526,999917878962200759),(1527,17282053251296826546188019068156821526),(1528,841837009925958029095454613524),(1529,2352974934330993490893130210467860),(1531,1121515068766847124),(1532,972895731307806868),(1533,123157382897716),(1534,107598678076773038303895588),(1537,130857454641328),(1538,16711950537),(1539,16712122597),(1540,16711950551),(1541,123157382438964),(1542,1121500773102297238),(1543,2150128559605231334346751075393563),(1544,16712007863),(1545,136905708282069),(1546,117110136520868),(1547,2040039),(1548,105565935476894),(1549,74357239914028594649227462),(1550,31133566349611409837785129),(1551,9076811514592278274246),(1552,972895730301067411),(1553,118211795779765),(1554,1035941177416278183),(1555,71939646596761015184359593),(1556,102762421305909871135719444),(1557,69822882498114117493244036),(1558,972895730301067430),(1559,1026924081684324520),(1562,1107994922022486151),(1563,15643230826159879274527),(1564,33551491928950896100589612),(1565,69521019978091384634785926),(1566,255046176864326375480163336233),(1567,1071980419862626473),(1568,2231322579063310946018978504687638),(1569,74356280534697629862477956),(1570,1121531562649460937),(1571,1121524414547656776),(1572,1013431976714764495),(1573,103367511454560235886788630),(1574,16712122593),(1575,125356406153333),(1576,389300641935232441916208542080267184160785),(1577,287228385649131817761157406740),(1578,990909030103941189),(1579,103366241173637),(1580,76473745614135025456545992),(1581,16712007905),(1582,8458230324885248585012813404741700),(1583,3449189),(1584,19275996696640531701791573239889805380),(1585,139104999022653),(1586,9335079442970970595496),(1587,1121524412534521910),(1588,9261373529272213880982),(1589,3166850113202627131669033295454382120826470417),(1590,849264650161674814345081028637),(1591,1107986125592780823),(1592,16711999704),(1593,16711999713),(1594,3481957),(1595,1139531664957284500),(1596,6896645719727638112269359454502980),(1597,139103590326441),(1598,9335065929974877429893),(1599,136354475253856),(1600,1035937876733272169),(1601,139105000005820),(1602,735371445984768881072695320617),(1603,16711606441),(1604,9335097462319832473769),(1605,972894631594852533),(1606,124807187701924),(1607,1035945575865442455),(1608,1013430876867518665),(1609,129757942775889),(1610,41211057931422660685249863994376003623),(1611,8302021240249378193558),(1612,1062963874087960751),(1614,17282053251296826546201529867038933014),(1615,54408155911284314405404804),(1616,136352327770232),(1617,9150598436452632551447),(1618,123615875086319277955923972),(1620,19608161693956502602547372067463077910),(1621,130857722839121),(1622,1107986125795221654),(1623,139100838273117),(1624,139102986404027),(1625,65289927291497307614773383),(1626,65289669037080275546341511),(1627,9335025395928628043977),(1628,981897982156210240),(1629,767558489734897463723628347399),(1630,9076843046387410395302),(1631,990910679573217301),(1632,7969961827575153287318),(1633,118760477474949),(1634,1747464832456163372),(1637,8523395679932775022793),(1638,1639378441399271473),(1639,119311306784854),(1640,103366375415956),(1641,9076798001594171465878),(1642,1139542110049312935),(1643,59489240650537402473281080076882337830),(1644,767558489734897463724165423142),(1645,108203214755541699262603271),(1646,2109620692288900960889202582781972),(1647,59489240650537402473218025833338626086),(1648,981897982156128310),(1649,1139516820879220884),(1650,107598678076773038438522948),(1651,1139516820879220900),(1652,9335043396581295685780),(1653,8781695141208057897161),(1654,139104999022685),(1655,108312969494662),(1656,9335165015761937146024),(1657,107598678058756990325727277),(1658,1040449725718405270),(1659,1135026966690889852),(1660,968378385771700374),(1661,58337644489923968843964578),(1662,13134604256868827963460),(1663,623989487689483388551901184148),(1664,574473094970082794893888102536),(1665,12148039828),(1666,9076843046387410460847),(1667,981902380337037398),(1668,869298094457880751),(1669,102762974726249779869425732),(1670,136352327729249),(1671,16644571233),(1672,1071986469055627433),(1673,255046176052530008154142220296),(1674,881448370657337264747552546852),(1675,869247510345326613),(1676,12987449133546267705432),(1677,70126220906306276918108296),(1678,8523368657784785150088),(1679,14094388899703167893566),(1680,1117012568382709880),(1681,68916741670855888258367620),(1682,139103590383803),(1685,125907236135081),(1686,113944468511401592092008479),(1687,105565330874422),(1688,107598678076773038438522916),(1689,2941239),(1690,108505446021268330798006310),(1691,1121517267924459668),(1692,15385107033861393260612),(1694,12617949347),(1695,15348127970173423124560),(1696,108202698242201285109932073),(1697,574473094970082794893887996036),(1698,8560262142083443769477),(1699,574473094970082798742581878982),(1700,6288096687799387791154188489515046),(1701,8191327264457543311495),(1702,69823657410009289765077124),(1703,16711868617),(1704,117660629868630),(1705,9076770979996205891767),(1706,1067478469435760772),(1707,16711950505),(1708,93695551342177711003418671),(1709,767558491468895913001336619015),(1710,16712122537),(1711,107598235332395619655786537),(1712,2040023),(1713,16711852233),(1714,104465885880343),(1715,136350716665896),(1716,1062963875161702575),(1717,9335065929974743072916),(1718,113643491678315717419524149),(1719,139105000005852),(1720,123706332938280),(1721,16711876787),(1722,812120101569158107083049582600),(1723,1044961021591658672),(1724,9076798002144061571255),(1725,881444743842984925567394422825),(1726,9076770962401871954055),(1727,855784546259615879),(1728,16711999717),(1729,37480722203628425615786021),(1730,299616552156315041901262053417),(1731,7785431311700773118084),(1732,19608344260406572436277187413438677014),(1733,1035950523265114246),(1734,14905446628856040955950),(1735,1040432131384664214),(1736,1035927981732978822),(1737,977387234293833897),(1738,8412530547011919970436),(1739,74357719601440899886145702),(1740,1044961022799421613),(1741,19608465937530313344243866009583460374),(1743,846786653651258485350775316511),(1744,139104060407987),(1745,124825944730198057176080406),(1746,812120101642945084477869203464),(1747,287230502265566441726428758036),(1748,255046176716743414041964478484),(1749,8449622216635707965641),(1751,1139540463198052540),(1752,708130115659372115451963482134),(1756,102762421346446116274118676),(1757,933433389125461019410175533076),(1758,266401423530833523479219857332663364526229284976967724),(1759,3088695),(1760,11437512786193771044886),(1761,990910679573217413),(1762,16711753897),(1763,887312492832915590),(1764,16712122473),(1765,1013431976714764489),(1766,138555109933152),(1767,103065206037019005284663316),(1768,1008928925903593630),(1769,1013431976714756297),(1770,1031445275242733749),(1771,136903760986196),(1772,74357719601440902302261449),(1773,1031427680908943508),(1774,762606126184779812882075762717),(1775,8523368657784919343254),(1776,70126147164355531113824388),(1777,1139540462862344349),(1778,123708548628649),(1779,8449581680390569533588),(1781,9076798003793396162710),(1782,2924853),(1783,136354877857879),(1784,9076770979996205965462),(1786,609134207218058826352623337622),(1787,16712122581),(1788,972894631594926228),(1789,8302007727800557535380),(1790,9076798002144061571207),(1791,999917878962151559),(1792,16712007895),(1793,70126147096801536703266948),(1794,2393557084698699248605933741490198),(1795,8560329682331811217544),(1796,136904768757975),(1797,1139538264443338916),(1798,1139536612960837796),(1799,16711983320),(1800,1139541011276013700),(1801,886400735498763035597200875593),(1802,74357424264358147099312296),(1803,2040009),(1804,1139529467276443805),(1805,886400735498763035597402202185),(1806,930967483902603376592316440617),(1807,1130525566757953671),(1809,93091568025198314727579668),(1810,125359358943332),(1811,1062977069368484009),(1812,126037121178707512993267794),(1813,139102986346669),(1814,959382729979379844),(1815,118209647952019),(1816,1013431976714739913),(1817,1013428677844263047),(1818,103366958002694580072947734),(1819,846786653429897554816993255431),(1820,1785062519713513841494781069770772),(1821,93998484012079937745469490),(1822,9335115471769868869828),(1823,2089338279360887753966861708214294),(1824,8781695141207319584934),(1825,16711983287),(1826,16711876777),(1827,124825944775242850415198246),(1828,93696104843579114092019731),(1829,68916741616796748334940308),(1830,16712122569),(1831,16711852215),(1832,484618587817305862075757153863399555874884),(1833,8458066897759923964227587458506773),(1834,1139527816666603701),(1835,96716463925156082222440465),(1836,262463237744553761983627837444),(1837,586853704731496090487578239174),(1838,138553498476640),(1839,981901280825409620),(1840,846786653651262990050518097927),(1842,1071983720276615337),(1843,8412679160296561352741),(1844,1040435979809603750),(1845,574473094970082798192624205956),(1846,107598678058758090038738980),(1847,487338849888236706186831970438570788069413),(1849,584377824689863841435209760933),(1850,71335183677961894706446504),(1851,1013420428419580052),(1852,2150190460839210870385628521054212),(1853,102266461036706),(1854,1040457421293019305),(1855,2089320948503085798942478038278175),(1856,56830784658964547859598668365763633174),(1858,1319590975911280644),(1859,1008926177124515936),(1860,1121523864859746468),(1861,1139541563179376841),(1862,255046176938117856474140295190),(1863,4482704711318607666511923858554900),(1864,881448370657337264749968695332),(1865,93998336330025563111202838),(1866,999917878961954963),(1868,9335097462319765594288),(1869,76473265962750964663812252),(1870,762606126775057607192803090452),(1871,905319743711641736),(1872,869295345141883030),(1873,959382182841196677),(1874,9335128965523971645602),(1875,1044931881915957381),(1876,1139534415213011125),(1877,1139540462862180517),(1878,118211661512887),(1879,4503229787095005882048728666259588),(1880,864795044384989340),(1881,762606126775098141238918266925),(1883,120960574890117),(1884,9150346249170507038840),(1885,71952842199210164903807937833893027878),(1886,869299743725289634),(1887,1121523861906309216),(1888,9334921796642577653922),(1889,792729753027379335),(1890,68916630976875698041798824),(1891,1139536614974103716),(1892,136354475253880),(1893,1040432131384615062),(1896,9335083936124767641762),(1897,1108003718115508390),(1898,23112760238983727631638931978652739180579317686327),(1899,17282053251296826546188019068156821535),(1900,107603142224867673034735652),(1901,767558491468922935149192454185),(1902,123158188204096),(1903,869295345544487036),(1905,69218419633349396719222920),(1906,123157517115446),(1907,8301917644260721098816),(1908,136352394879096),(1909,123706332741662),(1911,19608222563470349995623340293432573960),(1913,42041460313225904630281209115651063940),(1916,2150175607069896720337864199553028),(1917,1121522213444722836),(1918,2109625641027444646747068654862343),(1919,6936791018916199809172),(1920,1062977069167222960),(1921,344403642885946610731263665090808289501342),(1924,8265145769249046364316),(1925,292185285143085369020371296318),(1930,126456051982423),(1931,1764780107389852886432211284672543),(1932,15033958525),(1935,138553498501185),(1937,136900539891808),(1939,41209982671520826180411011880530124822),(1941,1121521662883037280),(1942,9335169517714511872120),(1943,1121522757898338358),(1946,6957492960929640052733381219860500),(1948,136352394838044),(1949,136350113136736),(1950,9150125545297619116055),(1951,136352394838046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676426 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc35988611a31 0x3e41c18a4104ea 0x24742d2866f05aa 0x5a42b38395143a) (w 0x30bc6328b2b02f6 0x1c2c26c817d131e 0x289c37a8a33002e 0x86e4fa89530f9a)) (q (w 0x1f4444186790621 0x1bd43fe87ff1486 0x96e15081970bc6 0x86c32b817d144d) (w 0x38a4166417d93ea 0x29043ae80bf1096 0x71c07c8c411b4e 0x10ca157c70b0982))) (q (q (w 0x1fec39f83db1a42 0x48408f81851532 0x26a46718d09017e 0x24745d48359055e) (w 0x5a42b38395143a 0x30bc6328b2b02f6 0x1bd42f1817d131e 0x13f410d8657144e)) (q (w 0x5c4b989f512a6 0x1f34513417d9466 0x86e31589530c62 0x26a42e8835d1925) (w 0x3c9c54e80f910c6 0x24742d384c11722 0x23e42b9895302d2 0x1e5a157c29702de)))) (q (q (q (w 0xabc4a9898f0522 0x1ec4288297072a 0x18ac10d897313ea 0x44fa802702fa) (w 0x248c3e6896a82fb 0x11a435a421b92c6 0xa463408ad11d36 0xa5c0b7817b1c4a)) (q (w 0x86c001862b09b2 0x18d431680030c56 0x5f6013817d0006 0x237448e84a518d5) (w 0x218c0bb81690ba2 0x211c54e83e70f66 0x16942b98b911122 0x32c4e684c110a2))) (q (q (w 0xc9401382511466 0xd3447c895310fa 0x40be8349131e 0x25ac74c89688437) (w 0x1a0450a42af92c6 0x224c1388c3f0d5a 0x5ec4f543e780f6 0x2cac3b682af07ce)) (q (w 0xcfc43e80030c56 0xabc45c8922855f 0x18b431a862b02fa 0x5f6013821b0006) (w 0x86e0a3808318d5 0xabe00085d902f9 0xeb463285671491 0xf9e31b81ed0bd6))))) (q (q (q (q (w 0x6c43c58ebd1351 0xe540bd82cb143a 0x34946418b2b0dba 0xf9c513870b12a6) (w 0x18bc63d8a2687cf 0x263c1f3897300ea 0x28cc0be8027055e 0x17644c742af8002)) (q (w 0x40be82af0692 0xf9e3198002855f 0x9e013817d055e 0x290c2728caf113d) (w 0x5f637c87f1153a 0x286a157c6570f99 0xabc50a4453896e 0x2aa2ecc9eb094b))) (q (q (w 0x1a7443e466f8c7a 0x3494595478b8d5a 0xd60d580348f27 0x1ab439f869b1971) (w 0x91411f88051906 0x179c302829b0c06 0x18d44dc89bb0d02 0x1e5e31581ed0c76)) (q (w 0x241c3b6816b136d 0x44e0897908f2 0x3b9c76e4479804e 0x84414981bd006e) (w 0x18b44dd81db1c0e 0x1ec001862b0bd6 0x12ac1bf47bf9362 0x39ec22986b50522)))) (q (q (q (w 0x26e4692868115a2 0x18ac49784d90f7e 0x11e44c989b112ba 0x44e080030f2e) (w 0xfbc09d4291804e 0x26e433889ba8277 0xa4420486390c66 0x1e5c4ae862b09b2)) (q (w 0x9c00089c10006 0xc6c18c8e688523 0x2f74108837f9cf6 0x24bc03d84791326) (w 0xa443cb895d0c56 0xc31689bb1362 0x19c601380011382 0x1e545a185ef0579))) (q (q (w 0x2a122f7c8531096 0x1efe49789bb161e 0xd4c14681d3193d 0x2d3435547c79116) (w 0x3b744d883dd096e 0x1efc30687c71d62 0x2bbc23c89931142 0xa44315892f0d02)) (q (w 0x257403d86711372 0x44e080030f2e 0x273a148c0271362 0xf4c233846d1706) (w 0x179c7638603035a 0x18cc4dc89bb0d02 0x18ac49784090c72 0x388a0d6c79712ba)))))) (q (q (q (q (q (w 0x6b414843dd85fe 0x9c4e0800309b2 0x61421a41ad8002 0x2d242e286a50486) (w 0x34441983f703ba 0x1ec5c78eff01be 0x672148c95d125e 0x17ac148419d8956)) (q (w 0x18ac31d862d1376 0xc31c89b1035a 0xa4601380011382 0x1a741468c3f1db9) (w 0x6b4497829114c2 0x18e44d8863b12ba 0x2704001862d1376 0x1aaa148c0270002))) (q (q (w 0x8b465c869d0956 0x24bc6418d250e7e 0x108432243f78d02 0x298434e86ab0d5a) (w 0x253430183bf07ee 0x18d44d889bb0bce 0x1a04315892f0c7e 0x3354216820c877f)) (q (w 0xa344d886ad0d6a 0x26ec53083410c66 0x181436c85e71906 0xefc4ae81ab1c1a) (w 0x24bc14889b90d02 0x9c4e080030c56 0x396a000c1ad0002 0x212c35a850307b6)))) (q (q (q (w 0xcbc3f9817d04f6 0x23e42d883630196 0x65c0b884b7123a 0x263c50e8f3b060e) (w 0x130426c8a6d16b6 0x2013c7070002 0xfbc53241ad8ee2 0x254c39f874b12c2)) (q (w 0x43b88026841b 0x836368820c804f 0x9ec1ed8e5b0d69 0xcbc2f787f30a06) (w 0x23e42d883630196 0x3cec25b8171123a 0x65c0d68a6d143a 0x1c1c5e6898f060e))) (q (q (w 0x9c00084c109b2 0xa46344822c804f 0x1b643a08d050eb6 0x2dc44fa43bf8eae) (w 0x27d2013c02707ef 0x2852216c6490c96 0x289c3888c45035a 0x2dc2013c42d004e)) (q (w 0x5e446e4435885a 0x17be3f98479850a 0x247447c83630196 0xc9450e8f3b02e2) (w 0x65c3b8898f060e 0x10d60008435131e 0x3114322c7711429 0x9c21a8a270e22))))) (q (q (q (q (w 0x9e21683f70002 0x37621fbc0790f4d 0x99c35644358d36 0x1c9c0d68a6c8ce3) (w 0x21cc4f546a58e2a 0x1a963528661035a 0x18c43a5c25b1db5 0x18c44d147a786c2)) (q (w 0x139411b82ab0542 0x1d2a11bc1970df2 0x1e9c4cc42ab86c2 0x1efe18389ed13de) (w 0x1f1e50b892d11e9 0x1f364738171133d 0x3343e3863100de 0x19ec2b382370196))) (q (q (w 0xc1c37c87550eae 0x9345498eda846f 0x268418a82a106c2 0x1b443ab82371442) (w 0x1efc33081ad0e52 0x426083070d4a 0xdc211bc707004e 0x8de11b8315835a)) (q (w 0x31d43e3c6311a61 0xaf439b87f50cf6 0x1aaa420c6f9032e 0x9c433848918d3e) (w 0x190c0b589168ce3 0x418389a3142e 0xaac3e6489f9e2a 0x227c31888410196)))) (q (q (q (w 0x3c5400083070982 0x23cc3f8813c8557 0x3b6c0b887fd1002 0x285415083610f32) (w 0x1b441558a211342 0x1efc33081ad0e52 0xc1c35282991e2a 0x9c00084c10df2)) (q (w 0x4f618a8237064a 0x39e42b687390b59 0xcbc19d850301e2 0x5c448e88f90b62) (w 0x212c1db83b31e76 0x28cc260817d161a 0x418386f913be 0x28742f18631032e))) (q (q (w 0x5f60d68a1d16f6 0xd8c46e82850fe5 0xc1c79d891d02f2 0x287419281970002) (w 0x28bc6f7817d035a 0x4f44c78a27004e 0x263c0d68a1d16f6 0x8fc35a4027827a)) (q (w 0x1b4c73a8c82827b 0x5f632a86810da2 0xaae0138237980e 0x348414d813d0c09) (w 0x1d6c3aa858b0db2 0x181209ec6570d02 0x385218ac29b047e 0x164c12083550632))))))) (q (q (q (q (q (q (w 0x1b842f38d6f1906 0x9ac18a86d30db2 0x287422984b70d56 0xc564fa86570d02) (w 0xaac0008385035a 0x22444b0433b804e 0x35bc2cc858b1a42 0xd4c445829b0db2)) (q (w 0x195c4a98681027a 0x3cec629891c827b 0x23e458080cb065e 0x130419d89a9027a) (w 0x1be44fa80270002 0x1d62013c2ab131e 0x25a209ec73f0b16 0xaae4b18c05035a))) (q (q (w 0x2a2013c02712e6 0x212c3e285030b62 0xf8419682b91052 0xeb460886491e5e) (w 0xc1c260863d0156 0x2a638382d50002 0x2a605488731429 0x267c1b0874b0f45)) (q (w 0x4183863d0e0e 0x5c432188e68573 0x2a438382b9008e 0xc1c31e80ab0196) (w 0x9c0d684c10002 0x2ae0b58914808f 0x268450a870f0c86 0x418380a9008e)))) (q (q (q (w 0x2612023c1ad004e 0x33142f840a990e6 0x3cc2bd8a430ef2 0x17b4200887f01f6) (w 0x64c0cc823b035e 0x85406785e3038e 0x2a44bb8c171312 0x261c5d586f50c7a)) (q (w 0x6b4023898b12f6 0x9c20487430982 0x178c0e74047846e 0x25b438583e1065a) (w 0x1304608862b0c92 0xb541d6895f12de 0x33e43989688153 0x3c5c77540a98152))) (q (q (w 0x25a460b896d07c2 0x2a44ad82a1035a 0x2a616389590002 0x11c054823712d5) (w 0x1f143fc4047804e 0x13044178b17093e 0x236a054c3ad0c7a 0x70420b89a907b6)) (q (w 0x19fc5c684a1037e 0x1e1444687db04fa 0x1a6c01e80530f02 0x210c4b086bf105a) (w 0x1d6c40c858b107a 0x3343a18aff0306 0x19bc06588f9018a 0x178435e87d30982))))) (q (q (q (q (w 0x17e433d8d7b145e 0xc9c1928eb30c7a 0x21e45c986cb057e 0x2a43fb8307075a) (w 0x65c37c8a3313be 0x5c450e403d8002 0x32c47c803d00a7 0x418384c10cde)) (q (w 0x2a60d68a1c807b 0x1a5c7094183808e 0x19043e28a2f118e 0x182430283a70c56) (w 0x20b43e082bd031e 0x20f44218795166a 0x32c19784e5108e 0x164c38386cb11f2))) (q (q (w 0x2b4436c85670302 0x277c51984c11906 0x1a0400083070df2 0x60a0e7c03d144e) (w 0x1904464421582e2 0x18dc1f086728477 0x65459a823b145e 0x1cdc41e818f0322)) (q (w 0x139436582a50546 0x13042b381810e9e 0xc1c37c89df1466 0xf451386810002) (w 0x1a40e14181839e 0xa9415186171092 0x38e41f0887f0d96 0xe9c517862b1686)))) (q (q (q (w 0x9145de823b0c0a 0x1b643a08355045e 0xe1426081811ade 0xc1c37c89df1466) (w 0xf451386810002 0x23e406581cf064a 0x60c10a8707131e 0x9e013804712e6)) (q (w 0xa6a01ec6310a01 0x141a023c7530db2 0x1c2c52a41819716 0x70e18c83548307) (w 0x73e3478eab1781 0x7fa10ac2a10499 0x11cc045406380c6 0x93629b8ba68117))) (q (q (w 0x276a13ec53517d9 0x14bc63e42b9855a 0x3fe08380fe864f 0x357a09dc64b0275) (w 0x1c3c724432d8c62 0xd4e3768d6c8677 0x208a1d9c5350a59 0x1c246e044738e1e)) (q (w 0x14b60c68558893f 0x10d21eec6ed07b9 0xe6c41544358c96 0x13ae11a84ea8737) (w 0xee22acc6e91b09 0x1c2c70d43b98dee 0xe5e1cb84ca8b17 0x3872265c63d1af5)))))) (q (q (q (q (q (w 0x1c6c59d45998dda 0x17b63868eda8b5b 0xfaa321c2fd1839 0x1c3430c43998732) (w 0x186637a867887d7 0x11fa337c70f1c6d 0x4c404447f8a3e 0x19e669e8efe8ce7)) (q (w 0x2e8a33fc2fd0e69 0x1c2c32746bd8df2 0x1cd617e8c848c9f 0x3c2a39bc0fb1df9) (w 0x195462c47598e0a 0x976387825c8f47 0x35212dc2fd04b5 0x1c2c6c440d59a06))) (q (q (w 0x1f160e58cde8f7f 0x11923e6c6f51619 0x1bd463044658dea 0x1be318806e8fa7) (w 0x17da2b7c70f0add 0x18bc73745f78c9a 0xc460cb83108ff3 0xf52404c5511de5)) (q (w 0x1cbc2fd8dc31ac6 0x151436a84f308de 0x304c368858f0ea6 0x162e317858a8bf7) (w 0x30f22f6c2fd0bd9 0x1bdc39a4819875a 0x96e318825a8e6b 0x1ba3e2c70d0f89)))) (q (q (q (w 0xbf4188406f8dee 0x208e1d68c288623 0x212441e81f117b5 0x20ae37a88231b52) (w 0x21061d383db0861 0x1e8a446c3511265 0x208a3d1cc070da6 0x3b5a40dc4c11036)) (q (w 0x1c54726435f86be 0x22863b8899e913f 0x26640d68c05133d 0x231e3b88a169173) (w 0x16d62da85870bbd 0x4330877106f9 0x16c47498bce9193 0x27ac0b5890d01f2))) (q (q (w 0x305c4f781c7035a 0x445c83010e0e 0xaae15586a51192 0x26845d686f51091) (w 0x6fc32746a58812 0x36a40f8881a9173 0xeb441541f18982 0x18ac46383e10c8a)) (q (w 0x1e8c00084c11822 0x20ae60b84d90812 0x169431e81f11ddd 0x267c4d08bad1346) (w 0x13643d18c171056 0x20ae20487070982 0x7c435248c990e6 0x130426c87a318ce))))) (q (q (q (q (w 0x268c1f0862b0812 0x31342a987110e5e 0x19120f8c82b1192 0x2234394862b015a) (w 0x4260835101b6 0x2b626c84090f46 0x231c0e3881b0c89 0x426c87a3182e)) (q (w 0x27ca352c1f10812 0x117426f85f90d96 0x105c0348787088a 0x1bd431e83ad1092) (w 0x31d441688471006 0x222ec8231086 0x5ac5ef481b871a 0x223638381830a0e))) (q (q (w 0x5e422e83e111b1 0xa1444685ab0b5e 0x11cc3378cfd1036 0x1ee440186bf18ea) (w 0x208c423883d1086 0xb5426083ad0dea 0x1176192800106c2 0x71c1f0835f0155)) (q (w 0x1cbc315845d01fa 0x1304626855319e2 0x1a9460b8001139a 0x102426c87a303e2) (w 0xc04373882a8157 0x33a055c0010156 0x33e055895b035a 0x8e42398e85033d)))) (q (q (q (w 0x211c00e84df1006 0x208c6d485e31092 0x1cdc1f083ad0dea 0x1e8c4b5401d8982) (w 0x154c397862b003a 0x305c4b681ad12d2 0xb1c4af80cf06c2 0xadc15584090156)) (q (w 0x7600084d9004e 0x18ac33389f100d9 0x1d6c3a082908157 0x67e44580cf8eae) (w 0x7c6255869f0d65 0xdf211cc3d30c15 0xa4600080ab035a 0x33f403642ab803a))) (q (q (w 0xdf63d1864486bf 0x3c8a22ecc171311 0xd7c000862f0ee2 0x1bd4411884318ea) (w 0xd7e00084c1075a 0x13643d187711e55 0xaac1af84090002 0x391c3f7401d803a)) (q (w 0xd7e54985ec8557 0x267c31585011429 0x2b6c50b872f03ea 0x25a44f58985179a) (w 0x2cd43e8831088e7 0xb8c27f83ea89bf 0x14060e387fd10fe 0x147c28e8c0508e5)))))))) (q (q (q (q (q (q (q (w 0x27ba2d5c01d0a36 0x266401e872b0e22 0x21cc2d5896312fe 0x146c28f851d08e6) (w 0x198451a4473803a 0x16be0be872a8b57 0x146c23985ab13da 0xe32239c01d0a3e)) (q (w 0x13fc30b45ab901e 0x1c2c3fe887f05ba 0x147c70b89ea8c8b 0xfa433a46678a3a) (w 0x185c1c682a70552 0x1d74441880f0fce 0x31043ff8a471006 0x186407c85b1179e))) (q (q (w 0x19140b58a43121a 0x33c437a85e3064a 0x1b9c4e684c113da 0x71c1b089f10df6) (w 0x27bc3d1851f12c6 0x147c26c8e171332 0x18ac395871110e6 0x19be28d86670e5e)) (q (w 0x19d670b817b1361 0x147c23986670cde 0x29ac00e4473803a 0x1dc450e401d88e6) (w 0x199e00e80a888e7 0x2a0c539466f82d6 0x368a352c4c11bca 0x208c4e3883d01da)))) (q (q (q (w 0x27d23f3c7070982 0x26a433387e70d4a 0x1c1c013898f0df2 0x74337891d0b62) (w 0x206e17d865c8fcf 0x39f42fb849100ad 0x3cd40c140579cca 0x1a944fa8057145e)) (q (w 0x1be44a984c109fa 0x9c4d485b10e0e 0x247440d87e7144e 0x744c780010cde) (w 0x195c55245f78cce 0xf6c03984388cdf 0x34406f850315f6 0x3b441e8e4b0d7e))) (q (q (w 0x1f9e26088a709ca 0x2a74281884109cd 0xe3440788110d7e 0x5e419288dd050a) (w 0x13043f3856718ca 0x154425b85f70002 0x1a94373801d12e6 0x11ec22d80d88fcf)) (q (w 0x10cc1d383d90fa6 0xf6c3bc80731112 0x37c281861915f6 0x392c35f8c7501a2) (w 0x3c407b883d1086 0x136445384e501da 0x1bd42f589df0982 0x141c30c8ca481b3))))) (q (q (q (q (w 0x204435f8a431cc2 0x2374142838d101e 0x31942228179064a 0x3642b3857b0ada) (w 0x192c51785e30eb2 0x25cc37387e70c56 0x24742d883630d4a 0x8642a88f3b11f2)) (q (w 0x13043a185eb0dea 0x1c1c00089df1466 0x17dc00e89a9055a 0x36633384b70b92) (w 0x320c11686d91299 0x1aac1358a611a4a 0x289c22986810cae 0x254c25b80d908f7))) (q (q (w 0x36633385f7003a 0xbd462b80d10b01 0x363c38c8a6101aa 0x141c0c180ed145e) (w 0x140e156870712a6 0x208c41e86bf1396 0x17dc00083850982 0x3644fa86671352)) (q (w 0x6c40fb4551803a 0x16061568c830596 0x1a7c3588a2d1099 0xf4c4b08609095a) (w 0x1b4c6b785910b0e 0xd041a78cad03ee 0xae44cb858114c2 0x3642a88a270d02)))) (q (q (q (w 0x26a42fb895309b2 0x303a06cc667003a 0x7041c684850502 0x5540ac8db10eca) (w 0x200c3de88bf17aa 0x214c5c4857b0f72 0x97428388a70d8e 0x3cec48e85b101f2)) (q (w 0x6b450e817111f2 0x28cc26089730efe 0xb54383838513be 0x1bd400080d906c2) (w 0x272c3524281803a 0x414084730e0e 0x2a140c6f5003a 0x3a3a242c4b10952))) (q (q (w 0x97453082430d76 0x247413585b101f2 0x12dc2298f3b0d56 0x195c34081ad143a) (w 0x3b444b9877f0e0e 0x254c2fb8281144e 0xe1406c82d5003a 0x1a7453042818002)) (q (w 0xf4c25a88050d56 0x179c11d8603036a 0x20f2254c6810c82 0x141a2a8c8471d76) (w 0x1afc33387071946 0x130441180d9107a 0x272c00e828113ea 0x3922bdc01d0cce)))))) (q (q (q (q (q (w 0x3cc27384e50ada 0x1cdc3ac8bef0aa2 0x28bc1f08637038e 0x172c254897311f2) (w 0x13642bd8a2718f6 0x17dc4a98a330982 0x406c83610e0e 0x74333828113ea)) (q (w 0x15ee69986168aa3 0xf8431b81c705be 0x31ec2548973145e 0x1aec35b86f5144e) (w 0x17dc4a984d90aa2 0x406c83610e0e 0x199c00e828113ea 0x31ec76a8a268aa3))) (q (q (w 0x199c2a886e70d4b 0x1c1c06c828113ea 0x17ba06cc5f7003a 0xd8c140ca27032e) (w 0x26a448e832f062a 0x5c479e8f3b11f2 0xe1450e86e712e6 0x36428f851d131e)) (q (w 0x32d44b04551803a 0x17be2c38591030a 0xdec2f8869509b5 0x204459a87ad1486) (w 0x2acc128867b101e 0xc945308753071a 0x17bc7158c6503ee 0x178c31888dd050a)))) (q (q (q (w 0x17740398a2f02f2 0x392c06880df15f6 0x277c51985eb0dea 0x1b9c4b9851b12a6) (w 0xab40b888f9096e 0x3a9435544db86c6 0x195c34084530b02 0x247426d85f7944e)) (q (w 0x12dc79e8f3b1352 0x147450e89530982 0x74383851f13ea 0x154406c84ff01da) (w 0x26a418a82808aa3 0x263c37c832f18a6 0x23e41c286e712e6 0x287479d891d02e2))) (q (q (w 0x7406c851f0a3a 0x11bc0fb87528503 0x17bc2198e2b07b2 0x34406f8afb00e6) (w 0x136426d8e4b07b6 0xab425b851b12a6 0x1b0428643158bd6 0xa1426dc3db071a)) (q (w 0x5e401b88dd0866 0x37c62b82cf064a 0xab4373897300f2 0x265c18a85f68bdf) (w 0x146c4a984c10bde 0xa044fa84b70e0e 0x3cec48e85b106c6 0x36428f851d143a))))) (q (q (q (q (w 0x79218ac551003a 0x192c09d819d04ce 0x396c19284da8bef 0x171c39f87530eae) (w 0x192c2fb8f2d0bbe 0x130426c84fd0bba 0x12dc38386e70a36 0x24742d8836313ea)) (q (w 0x147c28e8a1d1e76 0xc542a8801d01b2 0x4ac0948e5889b7 0x185c0aa8193007e) (w 0x220c3dd81f903fe 0x200434b86190fa2 0x2f546208a430ffe 0x71c2f186310c8a))) (q (q (w 0x277c51984db145e 0x154438386e712e6 0xd8c2d8817111f2 0x147450e8f3b123a) (w 0x7418a89a901b2 0xa0423c847b0bd6 0x12dc79d891d06c6 0x27d428e8a1d12a6)) (q (w 0x744b980d90a3e 0xa062ee85f6807f 0x147450e803f1595 0x135a01fc01d01b2) (w 0xbb411684510e82 0x3a7c2f4840705d6 0x146618653041e 0x20245a78037000e)))) (q (q (q (w 0x19944f284b714e6 0xcbc62989a900f6 0x5c40bd88f91382 0x136427e8f3b123a) (w 0x147450e851b12a6 0x36428f89f5007e 0x17ac00e898f0df2 0xbb619788f885d7)) (q (w 0x101a022c0451855 0x279425b86810fb2 0x39dc07580450cbe 0xcbc62989a9113a) (w 0x5ec48e88f91382 0xbac513816b02e2 0x136427e898f0df2 0x147450e851b12a6))) (q (q (w 0x147c4fa803f00f6 0x29ca022c01d01b2 0x3b440b582eb9e06 0x136428d851f13ea) (w 0x147450e804509fa 0x7401f895301b2 0xc545f08808862b 0x13f40228ed102d6)) (q (w 0x147450e895309b2 0x7406c851f13ea 0x1dc44a1401d807e 0xd8c6548a14807f) (w 0x244c38382b90b62 0x6b44f588f110be 0x3b4080810b020e 0x9c1c2821901aa))))))) (q (q (q (q (q (q (w 0x385c00e80bf0002 0x147c4f540458e2a 0x41e0d680d98a3a 0x206439b87590fd9) (w 0x285c50a88f10c6e 0x136460b87a3015a 0x28644f589cd0982 0x267c06c800106c2)) (q (w 0x9c022810712d2 0x11600e8e1701b2 0x11450e851d0359 0x2b61a08c2e808b) (w 0x33a43a082490139 0x2d2c1a887eb0eb6 0x5ac0a0409d8b26 0xb3c05d81270372))) (q (q (w 0x21cc39586d7129e 0x6045ea41078aa6 0x60638785b101f2 0x7405f84fd020d) (w 0x3272013c027008a 0x1e8a0d6c1c70c6e 0x1364013821983ea 0x23ac065897e804f)) (q (w 0x25e406588e8862b 0x147c6028314880f 0x9c022801d02e2 0x11405f84fd020e) (w 0x9e26c8219003a 0x11400e8b7b131d 0x2fc04e4107804e 0x2760838045003a)))) (q (q (q (w 0x28ba10cc16b0089 0x2a745218e510bc6 0x1e9442586d10e32 0x3b407c89a90a06) (w 0x24742d883631952 0x29b431e83ad0432 0x1142e480bf0982 0x41c513897312a6)) (q (w 0xe1400e809d11f2 0xc5601387070002 0x392c0dc80ed0bdd 0x11ee15682cf0176) (w 0x1ee43ed83330719 0x7140e088530f02 0x3e40c082a70a0e 0xd8c23d89a904ba))) (q (q (w 0x12dc23c891d0b62 0x2fc26089f51e76 0x28cc02286e70b92 0x324083897313be) (w 0x7404e88f90186 0xc5401387070002 0xab44a7812684bb 0x32a407680f91352)) (q (w 0x5ac48e85b106c6 0x11405f831504ba 0x27447c8107144e 0x9c3838001003a) (w 0x27041b1847a84bb 0x16c42e489a90bb6 0x203c2078154862b 0x103e4008a470f76))))) (q (q (q (q (w 0x56428680930731 0x5e43da86bf11ba 0x1f6c199838d101e 0x71c0e082a70f02) (w 0x103c5ea89af038a 0x277c51986e708f2 0xdbc07c85b112e6 0x12dc3838315038b)) (q (w 0x3cec48e89f5017e 0x147c0bd89c10b92 0x114260825d0a36 0x23e406180c9020e) (w 0x27600e8027013a 0x213c401888319ad 0x29842c0425d90a6 0x26a4355899704d6))) (q (q (w 0x195c229897d096e 0x1a044a989f5038a 0x71638385cb11f2 0x9ec79684ad0d61) (w 0xc940fb838d1ade 0xae405d82cd132e 0x2ee3408953055a 0x2ec4d481c70301)) (q (w 0x220c45f8a5d0d26 0x214c4278b890f72 0x28bc31b83e10306 0xd8c0e284090952) (w 0x23e406480c30b62 0x2fc26084d90b96 0x254c02286e7003a 0x86448e809d12e6)))) (q (q (q (w 0x2ee0008107004e 0x71453082af1381 0x1aac06480c304d6 0x195c22984b711f2) (w 0x7426086810b96 0x247404e8953008a 0x147c4fa81070432 0x3714013c0270176)) (q (w 0x460888a0808b 0x27aa04ec0270cc6 0x58448c40bb8ee2 0x9c317806d11ee) (w 0xdf400e80cb0002 0x27417d865d09b2 0x194405d88c70002 0x302c0228001004e))) (q (q (w 0x29ac0138d570002 0x323c6a14045804e 0x49c46781a91cd6 0x2f3403d8ed1159a) (w 0x2ac05d8d030aaa 0x2fc01384d909fa 0x2760008045003a 0x3afc50a862f0245)) (q (w 0x1f0c15b87711432 0x9c02284d90812 0x9c331809d0002 0x2ae1488026813b) (w 0x21fa05dcc5b0139 0x162c37a83ad1a72 0x1b43368a2b1446 0x194405580bb0c56)))))) (q (q (q (q (q (w 0x404e854f0f86 0x29ac013804509b2 0x2760548045804e 0x298473d81d30421) (w 0x272054ccd10682 0x263c022801d16f6 0x2a417540ab808a 0x27d40b58a6d00f6)) (q (w 0x2a663d85c912a6 0x2e944d480ed1d95 0x28bc1d687070d4a 0x18ac04e80a90c5e) (w 0x5c27e84d9017e 0x9c63d8a271466 0x5e02280ab003a 0x263c4d3862b0151))) (q (q (w 0x28740b888f90196 0x28cc00b851d0a3e 0x7405f8027008a 0x285a00bc4d909fa) (w 0x200ec9690c6a 0x600b85210ede 0x5e210846707a5 0x9e2f38e730475)) (q (w 0x8b2022cabd142d 0x27ba04eca611962 0x2882054c6390c5a 0x2a605489ed0c66) (w 0xe7a055c6d90ead 0xb9431240bb80e2 0x6344a988210276 0x4c004800f0312)))) (q (q (q (w 0x290c1a140c98c96 0x2b42083c1970fe2 0x48e3208681004e 0x35e06b84d115e9) (w 0xefc21a868708b1 0x1d6c05587190c96 0xbd20e2c7570e7e 0x18220fbc18b0312)) (q (w 0x6f210cc68d0792 0xa461058ea70492 0xb962c4859512c1 0x2582175c2690459) (w 0xc5636d873f196e 0xcce14b835d0d69 0xd0e19483351689 0x3a721bec46707a9))) (q (q (w 0x541cf43998dee 0xf3c1e484590022 0x541d184f887a7 0x1164008800b1622) (w 0x10741d58b76881f 0x3dc5a8441f883e 0x132430d40f78f02 0xdb40e08b7e88f3)) (q (w 0x18a424c805a88f7 0x16c448343fd87fa 0x38442f449982f6 0x1dc75c44a981a6) (w 0x135e07d8cba89a3 0x76c1df837f10ed 0xdfe38c858f0c9a 0x19ec0cb8bfd0899))))) (q (q (q (q (w 0xefe6b78753142a 0x41c45980bf18a9 0x28540cb85f289b7 0xaf2281c67b0d02) (w 0x20fc0cb88b312aa 0x21da286c969142a 0x21ba290c64d052e 0x31c3c2454f9d7a)) (q (w 0xf544ea45518182 0x15462a883428b03 0x2bea2e5c2a10899 0x2e640f18d450ce6) (w 0x348434d813b07de 0x7160e2858905ca 0x1ff409c87f10731 0xadc58a8a511c0a))) (q (q (w 0x2db20f1c0f90542 0x6745c782e5062a 0x25cc14b807b072a 0x7144d4836f03c6) (w 0x1c1c19282af144e 0x24740b788f912a6 0x9e22f7c9c102d2 0x67434e81e100a2)) (q (w 0x7141c7839310fa 0x29420e2c17712a6 0x8c45138b150832 0x26a415082b703da) (w 0xc5443e87568463 0x1ec0ce8b8f05ca 0x27044a98973052e 0x26a41b782308833)))) (q (q (q (w 0x5a42f781c5123a 0x27d421684191382 0x149428d877118e2 0x38b20e2c5cd0a46) (w 0x8c609384f500aa 0x7ac216c1f105c9 0x49c0a080550462 0x8840de423192a6)) (q (w 0x75415783950706 0x38410d8afb064a 0x24c11880bf01a6 0x1eb43dd81590122) (w 0x3e417387fd1002 0x13f44d482a106de 0x84c6f78a33056e 0x23e40df8169123a))) (q (q (w 0x8440bb88dd02de 0x254c14b807b0cca 0x1d5439f8d208463 0x74c43e835d0666) (w 0xa5c03d82110462 0x254c4e689730cca 0xd2c02342319382 0x1912199c681055e)) (q (w 0x11343f885010ec6 0x71c15086310bc6 0x21f421683328a03 0x254c157833f1656) (w 0x19403743338cae 0x1d6c0bb867b11ba 0x71c0cb863103fa 0xe62216c3250e6a))))))))) (q (q (q (q (q (q (q (q (w 0x1e5423d84d70aa2 0xca433f88871006 0x8cc216859711f2 0x2c5415086430a02) (w 0x8ce51982b71352 0x2bec61d80d309e9 0x35fa216c99712a6 0x95a2f7c87d071e)) (q (w 0x17bc3ad87570d12 0x254c75b8997085a 0x1d441c98d6884af 0x1a2475e439390fa) (w 0xbba216c3950d6a 0x4c4006810103d2 0xe443a082b30646 0x31422fbc28f1656))) (q (q (w 0x184c27fc46109fe 0x290c42b832d0f8e 0x230445d88bd0f7a 0x1ac439886930eca) (w 0x3af411786890eaa 0xe4c2fb839506b2 0x95c2c482e51a42 0x5a447c88dd123a)) (q (w 0x65c119816f02ee 0x289c37b86310bc6 0x270411881ed0666 0x17342e7851b0ee2) (w 0x254c51982b7139a 0x1494517852313ea 0x8f2119c1c51bde 0x200c2f6423d8102)))) (q (q (q (w 0x19fc1ca888706b2 0xcd4194827b064a 0x1f1a280c6430a02 0x8ca2e6c67b1486) (w 0x140447545cf9ac6 0x258c70c89ed05fa 0x1cac72286d502fa 0x2b6c4cc870b056e)) (q (w 0x173c4f78bb70a36 0x71629181c50466 0x2a64751821d0371 0xb3405686dd0dc6) (w 0x2e41a482af05a6 0x1b5436b8ec48467 0x2b3c1198d0c8a03 0x44a9898f13ea))) (q (q (w 0x71429185250b92 0x173e396872e8a4b 0x186e6b1897f1c8a 0x146c29181c50a4a) (w 0x149606383b8838b 0x194e2c484cf09e5 0xc4232ec1c71541 0x1f444418399018e)) (q (w 0xa843fe87ff0fe2 0x1f4442c466785fa 0x31c1dc8cdd0fea 0x199c26b833b0efa) (w 0xa840cb86310bc6 0x1ac21dcc2fd038e 0x32ac2e8466d8912 0x2fa233fc5670ea2))))) (q (q (q (q (w 0xf8453d46a5832e 0x8c434f89f50cfe 0x28bc2d2856705ca 0x12fc65f8bf28d6f) (w 0x20045c485070d72 0x2d5a35cc0f914a2 0x22fc3b246bb80f6 0x14143df8b890d86)) (q (w 0x9c435d89f507c2 0x2d427a46c18d26 0x2d639f84cf0aca 0x47c57d81d5193d) (w 0x7566e184f501a6 0x6fc046869f04f1 0x200c3de82e702b2 0x141c343885312c2))) (q (q (w 0x75436d84bf0ea6 0xadc0f686b7016a 0xdbc07c82a1070a 0x2cac43e834b0b4a) (w 0x24741a68953067e 0x27d41998a26811b 0xbf42f6878f0cce 0xd3447c808d12e6)) (q (w 0xdbc51785a5056e 0x23e2046c91d01f2 0xccc70c8a270cce 0x1e3c0c089f5097e) (w 0x25cc17e81c70bda 0x60607c836f056e 0x13d464f80d30175 0x1b3a05dc4f31b86)))) (q (q (q (w 0x178c3178a910eba 0x12fc6b78a270dee 0x14145c480bb0db6 0x1adc35d89f507c2) (w 0xd2c43e808d04da 0xa844a98385056e 0x3e42e484fd0b82 0x28bc0c0829703da)) (q (w 0x24740e287070b4a 0x1d5c36d81d4811b 0x1afc43085d10ace 0x27d41f084a70a0a) (w 0x237410e88b50d76 0x1f92361c29702ee 0x18bc548884b0eba 0x8c425f89f50a0e))) (q (q (w 0x159c37b85e30dca 0x34943ab8a270bd2 0x1b0c1c187410642 0x6040f6808d15c2) (w 0xadc0e2891d01f2 0x28bc2d283850e0e 0x13f416a871d0542 0xdc27d408d82d2)) (q (w 0x45c4cb86b70412 0x74c58980ed0236 0x3af443e838503da 0x254c19f8b2b0696) (w 0x9e445c89f48303 0x123425588610c56 0x1a7c1c9867f0d5a 0x2cac43e82e50ea2)))))) (q (q (q (q (q (w 0x1412118c953067e 0x209c427864f1aca 0x1ac253841d105a 0x95c4fa83e10c6e) (w 0x25cc0bb88dd0462 0x254c1a58ebd0302 0x162a0c0ca2f0b4a 0x27d451388bd10ae)) (q (w 0x1a4c33286590eca 0x1412118c6b1169e 0x18ac35f864f18de 0x27d4356886107c2) (w 0x1274255848b0ba2 0x1cc41ac8ebd0462 0x159c17286d10dba 0xd743ad8755072a))) (q (q (w 0x8c62d28953052e 0x25c1f88d210935 0x25841cf8d550d3e 0x1b6c39f84f31b86) (w 0x35c0cf875715a2 0x254c2cb89391bc6 0x17dc2c4824281af 0xed41964257851e)) (q (w 0x1ef45218c51104a 0x1a4c3b288c11176 0xccc6908a270d62 0x25cc51989df056e) (w 0x129c4f085048643 0x27d41f0863700d6 0xc864b985a50642 0x18ac253864f1545)))) (q (q (q (w 0x6ec199860313ea 0x35f404484f1049e 0xbd40df81e9000a 0x1b74398832101da) (w 0x16242ca86d10db2 0x1a243ad87550ace 0xd641bb8ebd045e 0x5dc46e8257072a)) (q (w 0x60411880d711f2 0x172427e85c1123a 0x16944a98707056e 0x2344d48169145e) (w 0x2d44b0408d838a 0x309c6018751090e 0x60632686ad0d66 0x1ae440088690cfd))) (q (q (w 0x16941b782fd14a2 0x124c3144257864a 0x9e40bb86e100a2 0x1c6475e81e11cd2) (w 0x6044b982571352 0x172427e85c1123a 0x2cac1a6834b0e0e 0x254c43e869d067e)) (q (w 0x1a04320802680a3 0x1460b48050804f 0x1a0417381bf0521 0x1a6c43686ad1006) (w 0x19342b382e50ba2 0x1a240ea83828303 0x1d5c3ad86db0e82 0xa8407c84a70302))))) (q (q (q (q (w 0x14840bb89a911ba 0x2b8420c835913ea 0xadc0f682970c9a 0x13f42d283850e0e) (w 0x1f020eac91d00a2 0x223c3be87a1018e 0x1b143b282630d32 0x141428384830082)) (q (w 0x1eec5c488c102b2 0x200c094812b0fe2 0x294470287fd1002 0xa841b780f905fa) (w 0x2094078877c8083 0x168c1d883e3111e 0x7ec3b28217083a 0x1f543de88b716ce))) (q (q (w 0x218443281bf032e 0x17443148a2710da 0x121c315864100d6 0x1ac435689f5093a) (w 0x1cc423b869b086a 0x1d542b382e50db2 0x3af411786890eb6 0x1c644a9839506b2)) (q (w 0x169430680411352 0xc8a0fdc9df1466 0x1d0415985890262 0x2cac1c886730486) (w 0x23740fd8295051e 0x25cc02089a902ee 0x247406b88f903aa 0x1c1c2e484fd0b82)))) (q (q (q (w 0x16944a98a3313be 0x2340b480510c1a 0x34b41a94051838a 0x3e432e408d85fe) (w 0x1ab4340829081af 0x4ea098c64d1762 0x41a0eacb8d037e 0x1b6c71284f5017e)) (q (w 0x142121c75715a2 0x39fa028cd0f0eda 0x258a12bc9a9162a 0x3e428280d707c2) (w 0xe3c47e40d78d7e 0x174417785671d7a 0x20b43278867037e 0x129c035841d104e))) (q (q (w 0x95c0bb811d11ba 0x453483e10c6e 0x169415b897312a6 0x3e45ce8a5084af) (w 0x19c3c1426386de 0x66c04a80c70762 0x303c3cd8787010a 0x19e0968129088a)) (q (w 0x21603384a11061 0x21451386811a21 0x277c3608a5d0d2a 0x20b435f82511466) (w 0x2e2445f884f1106 0x214c3de815902aa 0x23e42d283e10a0a 0x224a042c29702de))))))) (q (q (q (q (q (q (w 0x734042862b024a 0x214c40182e7037e 0xa841b780f90a0a 0xcfc43e8d931352) (w 0x29a41f085a512a6 0x19c51340858002 0x24c2b3857515a2 0x5642e881cb039a)) (q (w 0x1ef443082e702aa 0x129c42986bf1006 0xa8407c88dd0a0a 0x8c41ac89a902ee) (w 0xf8447c808515c2 0x277c0008a6902de 0x247412b85a51466 0xddc08e886e80cf))) (q (q (w 0x4c44b980411352 0x21f447c8b2b0d3a 0xadc1a6834b067e 0x16944a98a3313be) (w 0x16940204085945e 0x28cc4ef8f390083 0xa541c8886e812b 0x47447c88dd03f6)) (q (w 0x2544d4816f02ee 0x24740338085145e 0x3e40c08cb0812b 0x26a425383830542) (w 0x49429088dd171e 0xa5c570835902ee 0x29a4042809512e6 0x169415b800109fa)))) (q (q (q (w 0x1c1c0338a2f123a 0x1440e2876d02d2 0x113432787ee80a3 0x19e31782a1038e) (w 0x3a02028c0511a1d 0x22b445188030d7e 0xb2a042c7010e46 0x156c1ba86dd034a)) (q (w 0x2561a4829715c2 0x55423c812d083d 0x643de86bf16ce 0x6e4436886110ca) (w 0x289c34485d10c7a 0x1d5423b84a700d6 0xdbc07c88dd1906 0x1b742b382e513ea))) (q (q (w 0x8cc16989a902ee 0x38c72a82cd18ee 0x254c51989df0b92 0xd2407388f90b4e) (w 0xe0a073c91d12e6 0x39a094c21d0442 0x17243838d0f0172 0x1443b6898f038a)) (q (w 0x1440b48d0e80a3 0x1a2412086b080a3 0x60617e82c681cf 0x1d4c6e18d5509e5) (w 0x7ee1f08262834b 0x8c60c0890112c6 0x19c3f780d71219 0x19e0c082a1089a))))) (q (q (q (q (w 0x23d4515804112d9 0x27b2020c6fb122e 0x1d520fdc91503f6 0x19c0fd42578d52) (w 0x2ea40c080410462 0x12743c6406789fa 0x5dc1c9867f1196 0x2cac43e83e10d3e)) (q (w 0x24ac4d1895b1332 0xc9419f806719c2 0x18ac36889cd04ae 0x1ff212bc4fd1752) (w 0x1bdc0cb87550b9a 0x8c40fd83250bda 0x1b440c0804100ce 0x232a020c4fd1752))) (q (q (w 0x21e40bb88690fba 0xe3c3aa867b0f8e 0x256c4cc86f7032e 0xd6402089a11346) (w 0x273427e8ba904ae 0x22543978adb18e2 0x6942ca85671c32 0x358c6fb86d10daa)) (q (w 0x199c2f640418a9a 0x5f40b4804080cf 0x841cc40419bee 0x1f1c43d87d50f2a) (w 0x1bdc318819700de 0x3a32037c1c70542 0xbc417981bf01da 0xa24032878083f7)))) (q (q (q (w 0x11ec11a83670fb6 0x2dfc0fe833b09ae 0x190c318866700de 0xa8438781c70e6a) (w 0x1960cb82d50532 0x71c74680f90885 0x186c56d845d12ee 0x261c02881c50a9a)) (q (w 0x8dc02089590b4a 0x1132020c051038a 0x716150806f18c6 0x26ea118c7711371) (w 0xe2422642358ee2 0xa8440187950bda 0x165c06e8a4c846f 0x19ec3b8806511d2))) (q (q (w 0x2b6c697806f0cd6 0x8c212bc0510a9a 0x34bc0c082570b5e 0x15346388adb046a) (w 0x8c60208bc300a2 0x8d60d78be717b1 0x1060208231177d 0x82c75385090ea9)) (q (w 0x153472242318522 0x106028804104af 0x35bc58d873f07a5 0xb8c364857a84c7) (w 0x15342e742919792 0x1cac2fe81d0858f 0xb1c02842cb8692 0x13bc39e43218082)))))) (q (q (q (q (q (w 0x1dc409a43238692 0x39146ae86d70646 0x14419080410cc6 0x28543528a168083) (w 0x1464c28a1d12d2 0x1e5426d86db077d 0x4d64528a43115a 0x19ec27c83a71161)) (q (w 0x1d5c3ad83218db6 0x41c05f8135064a 0x1d4a09ac8a51486 0x113436d86cb1db2) (w 0x65c521858f09b6 0x36bc19087568647 0x41c05f8323064a 0x274a083ca430b1e))) (q (q (w 0xc8615082bf1526 0x94c33d827f0479 0xa8c0e48a4d0f02 0x21fc05f80c70182) (w 0x1e5428682bd089a 0x20fc50c89d10faa 0x25a450a819710b6 0x140c1d38e3c8547)) (q (w 0x178c151887b065a 0xa8e41f8a1512d2 0x1a740f0864b1b2d 0x267c1518a170e32) (w 0x5dc1c788d70642 0xd3443e88f114fa 0x146c0cb8943064a 0x4d4391852713d6)))) (q (q (q (w 0x1c1c41f8969142a 0x25c02d42a390b6 0x47c45a899f186a 0x274c74384a9022e) (w 0x1a2453e84f5045a 0x1d0439f87fd0d0e 0x1d6c36886db0dba 0x146c15187570486)) (q (w 0x250c38381350e46 0x10441f8a1512d2 0x1f545ec409790b6 0x16640df806b115a) (w 0x27ac13c88d70a4e 0xe4c255848d095e 0x21f4595869f071e 0x4d64a18707067e))) (q (q (w 0x267c1b781e30641 0x16c40cb8a1d0e0e 0x90e09c839883c7 0x3b45258155057e) (w 0x1d5436886dd05ea 0xe541ac8ebd0d12 0x2f6410081bf04f6 0x1ef43ea819700d6)) (q (w 0x228c35f88ad0f2a 0xafe38c84348547 0x19ec28180510bc2 0x261442d883f12d2) (w 0x347a028ca1d189e 0x2cac16c86b106b2 0x1b743988741086a 0xc863aa86d10db2))))) (q (q (q (q (w 0xa8c4f584ab00a2 0x16c441f89430e0e 0x29f40f1817711ae 0x285450e885b189e) (w 0x2294521898512d2 0x285a028c8a3116e 0x140c3e385e1057e 0xc84151c1970cf6)) (q (w 0x14429389eb0956 0x22944518a43116e 0x16c441f89430e0e 0x216c6278a7d03c6) (w 0x26144b48a15143a 0x9ec0ea85f680a3 0x3af443d83950faa 0x25a44a186890546))) (q (q (w 0xcb427f837a83ab 0x1ef452188570f8e 0x1d9446088bb117a 0xd6475e8693045e) (w 0x2cac50b82d90d62 0x1b743988741086a 0x7543aa86d10db2 0x1c8c29389eb0956)) (q (w 0x16c446b81e300a2 0x27443838a7d02ee 0x65c41f89431432 0x285450e885b189e) (w 0x3a1c09a898512d2 0x165c2c4859511e2 0x285442d8c4f012e 0x1044c28a1d12d2)))) (q (q (q (w 0x22943ca810680a3 0x37b415e4097915a 0x19ec05f88b1026b 0x194c3a98875074e) (w 0x65c2c7873f099e 0x1460bd805083ab 0xf8403585d70e45 0x12bc4f588d70a4e)) (q (w 0x1a7c358849d0956 0x78e2c485951d0e 0x14144cf80ed0aad 0x27ac1f085b101ae) (w 0x1c8c4518a7d0d7e 0x1b4432b89eb0a4e 0x1c1c6b78da1008e 0x2614376885b0d02))) (q (q (w 0x9c00e8a170696 0x2cac50b801d03c6 0x1c1c19f802710fa 0x216c34089691286) (w 0x285a023c9850dda 0x1274320806b1b4a 0x5dc35886ad11ae 0x1c1c2d887650d26)) (q (w 0x20bc53e863f0a4e 0xd6445188ab116e 0x18fc39883950e46 0x176464187930a4e) (w 0x25a442d86ed008e 0x1c1c4c28943143a 0x1202023c6810bd6 0x1ac206bc4f9017e)))))))) (q (q (q (w 0x12ec27c41e3892a 0x2cac6b4422f8c12 0x11a151c33f10fa 0x11e020805102f6) (w 0x11c0208b471439 0x75428d872280a3 0xa0c11e42bf812e 0x72415280c704a6)) (q (w 0x1e5459a844d057a 0x1f1c43d88710faa 0x1acc33d864b1376 0xd5414e830f0d62) (w 0x171c466849501ce 0x5ac0bc8a391d62 0x26c425b81711c62 0x65c04b87230a4e))) (q (q (w 0x26f44dc8797057e 0x11c27e876f12ba 0xc9402886e70b1e 0x11c4058c4f0e02) (w 0x7262a381d4818f 0x2e1c02a80b30749 0x26a418d886f1cd2 0x247462983550386)) (q (w 0x370c2da80bf029a 0x28bc2a184b710ea 0x72431e863113ea 0x144373858f099e) (w 0x11c4e08973064a 0x1a243a6898f0dee 0xab 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,66527433515093),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,954878033323925636),(14,8486511172590022500448),(16,89464347826474012186419205),(19,9335092958717722132648),(26,70126147101307335890870441),(30,31133566480215799031472148),(31,15033720897),(32,139102515896407),(34,8486529217774857560160),(35,76473708635058690820735063),(36,15099961385),(38,972895729294057607),(40,76473708684609281838088279),(41,136349978919008),(42,344406966199332415601921582254888212799575),(43,69823915655410877516292258),(49,732891938021731965830582026247),(50,17614360282429495871688017083852202013),(51,31133566376633007601950749),(54,51081027056884454653599809),(55,32644797613768524266119209),(58,6235476935654773530676),(66,20106926453280817346578104861594148886),(69,130302598054029),(70,299612924825390811113144623135),(74,9334921795542260662431),(75,62645001308131281641637824069403844649),(77,1013431976379072695),(78,9335043392732535292066),(84,1035953272043544681),(85,139103456428220),(86,1139536062601142440),(88,1139547607807819828),(90,5131999341600316051704229162893468),(92,1008923427472842921),(93,36558151411985507248388626541884784802),(99,5132063716899989048163564663021655),(100,9076838526290880299092),(103,1139531664621682850),(106,9076662876011016405140),(107,6247608624803713592706987312218165),(108,1008916273667170389),(114,262470492295739760873408970758),(115,1139541561568633005),(116,959366238378991749),(117,954862087519248519),(123,540425225560827177691266369660657659428868),(126,136904834859108),(127,87421308928054),(130,7261716711681375559422779744510025),(131,567642168433969843439146687684363862581289),(138,7896021713497137275014),(140,1121520014487781430),(145,9335092958719802507432),(148,105015575683230),(152,626469599487903020087214702761),(154,13171245515396144726036),(157,127007486189734),(158,1139540462795194525),(160,963870386419851397),(164,102265185853589),(168,9335047902374241239068),(182,1035951622306185246),(190,9335174033409303806120),(191,1139534415078588564),(192,92362802389045),(193,103366958029716727928602697),(194,125359158239381),(206,1044962121036144816),(207,1139531663682060445),(208,28317776298905680239081928889019472716925268705284),(209,16913006713),(210,626473226154834541713504747720),(211,9335097462319430082761),(214,2089306092920198452038083394478102),(215,13208332683068834390054),(219,810742502202318980),(220,1026915284316102788),(221,1026919682362613892),(222,1026919682631049348),(225,7084410015749225414812),(226,6247608631146257103082712321138729),(231,9335097462319832858797),(232,9335165015762272690344),(241,1062972121566273712),(242,819750800968704134),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981531652230),(247,129661648008656573673553942),(248,1044948926493753519),(249,7969952817076222886035),(250,16711983305),(251,135252212474006),(253,40877614981350712287078843122203680841),(262,42041926865598377950549786048836632696),(266,93090424349583742872231965),(267,812120101421584147895967621137),(268,9335083949870810767524),(269,386578382959305066761281567924922548912145),(273,9076770979996205637767),(276,118210252169382),(278,102266259734690),(279,39216871107069651019518920144064970920),(280,5132068669869625429635903767519398),(281,626465367583519143373130973332),(282,2089338279360887753965761592606728),(283,1072087207587529462419015770153),(284,584377824689800799288105926788),(285,129757876101284),(289,6247232240250835160568904196268059),(294,1040455223679312073),(299,16711852201),(300,10551960974367977103386),(301,93997782959226897801060393),(302,6957158679337665959704388629356582),(303,93696104703966975552249871),(304,108203214755541699262930991),(305,9335083946572275892393),(306,128452426897000134244352014),(318,122060220833975),(319,14610298719827592028177),(320,8523409185782915055784),(324,32038895664264827462058000),(328,160630559239934251580816217814850313961494),(332,1491011),(333,71335183677961894102401192),(337,76473265890690621108625570),(341,93393873465262491872837670),(343,9335083936125573103778),(348,125906363785349),(355,136903493329064),(357,9335174016364457664680),(364,609136019684333936175377432744),(365,139102986657980),(366,11437260579666835849238),(370,9335169515514951745656),(373,860289795288826018),(374,9150287688076867641397),(375,104465886920854),(379,119989097627488584571437060),(388,11275280424),(390,119688268305299409180672066),(392,7261835529744121302002566739337220),(393,12952797212),(394,626473529124141192270933729400),(395,126035017979635242799349786),(403,1139534415213011077),(406,13134545706772720951337),(412,2535603289261842429467073706270749),(413,11437373169657520111635),(417,14905446626656480772125),(425,13872496536165005320245),(427,76169411023214990914322596),(429,14905446628856175190060),(430,76473302716614328085455010),(431,11400551742402673942569),(440,1121495269704794164),(445,108203214782563847118823494),(446,1026935627428962436),(447,626467483646483884533622317218),(451,127008023060627),(453,1062977070844739758),(457,76472712488368409822077090),(459,30225949719762040749342724),(460,93091014604860055328464916),(461,32039670540121858879045636),(462,99515802632276),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(473,118211795378312),(476,556767253001527639625914131648641593843741),(477,76473007717346079250292900),(478,8302007727800893153481),(480,68010047270111171421732997),(488,1026937276964864197),(489,1031444175731146949),(490,1026932878649892996),(491,1026937276696404133),(492,1026937276964839556),(494,11363739317949035880468),(499,544992185599828041),(501,108202919607636518030991401),(507,1117003218305491064),(510,609136323133350497794323972231),(512,215421516141055859897210675204),(513,963883583378350214),(514,1035941177416278150),(515,7084360458005006254101),(519,564567156877952006079993413780),(534,626467785250654900348721168546),(538,1108012517094449353),(543,14610298722576773791788),(544,138551418126364),(546,15053020595190753755202),(548,923326993851793540),(550,93091014622876103306788905),(551,932334193106534532),(553,1139536614907257008),(554,986377388634980484),(555,972894627567829125),(556,119860593524899),(562,7221379649562506723196548432937037),(569,136354475212865),(574,108203214755541699263078479),(575,31133566511758590756855830),(578,1013429776953188485),(588,1013396783953010752),(591,1396151622304178198),(593,626468995062080380993931813032),(594,626465367140761254057028124768),(596,1008923424519667808),(613,107598198429891477224464425),(616,1116985626119446648),(623,8621046651157975999391358970568708),(625,12544200349672429617172),(629,4575283464424686755886),(630,1139534415213011140),(640,9113718510239037694120),(642,12617996333166656798742),(645,106115020243101),(648,999917878962077846),(651,1013428127551529110),(656,1040449174620266665),(658,93091014604860055328366597),(662,139103590228131),(664,1040453574143418569),(670,136904567349449),(679,8523265057398753345686),(680,262463237855265752723526688774),(683,9076667379610442629270),(684,36573806527533662142373929),(692,851279296895164548),(693,1643850149081956356),(695,1906764406487333341657515841339414),(700,135252682399907),(704,5132014198391834056808925222207620),(709,13208364209366677250121),(716,113643491687314119574593577),(720,119687567288493311217205314),(725,15200409884801337065520),(726,8191327264456335212694),(736,123160269340830),(738,1071984270166769830),(741,93091014622876103441031209),(749,9334921795540850835510),(750,127008694149255),(754,125908377215123),(756,15436906723),(758,11437445230550093045801),(759,76471679385118692946919559),(762,113945095673670252974342152),(765,139104932864213),(767,1049450876786745509),(771,626467786025566774630070681732),(775,9150287688079015387221),(778,9150454321265228095573),(780,107598235323386772274356229),(785,125906229469331),(787,13208364209366676987945),(801,3800484172986658979881),(802,69121965406459675224003245069211983910),(807,1022569908321500267456127115302),(808,16711999657),(819,93997782959210404992327709),(820,9150634525732254580777),(822,1071986468653228208),(823,1139536614974365892),(824,129757942767783),(826,136904297742400),(827,8412674664949647474820),(828,846776247426293908),(840,1135037413527748780),(848,131407076245678),(861,110513871986854),(862,933434598162037657476048125972),(863,3383639),(883,15100870713),(887,589329584920792349826102902918),(912,139102985756733),(914,17613609726801645310645872814238875652),(922,10957829906074121445417),(932,14429905059),(933,19608222563472465505014597166687494185),(943,138555109081153),(957,56497301374353818056886856690868830228),(959,1116998272918429737),(960,1787965337157812228),(962,1823994134176776196),(963,1842008532686258180),(964,8560329692229026635945),(965,626468995062089370050976153762),(968,3514653),(969,9335083931727190958242),(970,3547445),(971,76471642451064060195110953),(972,255042247670922653255986462727),(974,3547409),(975,1751958533056086060),(977,1139547610292060360),(978,9076622342513583374484),(979,2393579379407503082889087952527401),(980,67706967008232606685118516),(982,3416349),(984,1134989028035821620),(985,3547421),(986,3383583),(988,3547457),(989,3514655),(990,3547423),(993,9187509989583680348329),(994,886458763716739079472035536943),(995,107598678076772488547999780),(996,106109315309655),(998,2109620692289638961272484285153300),(999,10957658747848140193840),(1000,3481897),(1002,3547433),(1003,124826092160020613624643610),(1005,1783483730447679532),(1007,108203214782563847118823462),(1008,36572293687334791633207316),(1009,1040435979809603759),(1010,126035018231867610875183154),(1016,3416373),(1017,160950945671164982053652693012),(1020,59489605696771159777096836939048624165),(1021,35062427851553545898213396),(1025,3547447),(1026,139101979844796),(1027,3318109),(1029,105565196853300),(1030,129757876101316),(1033,93998336330025013019721750),(1035,13208413748962578186278),(1036,31133566511758590756855849),(1038,1026900988382969956),(1039,900800198816596040),(1041,102762421305909871135760404),(1042,389300641935207681905832873525591345864708),(1046,3481929),(1047,3514697),(1049,864771401797632064),(1050,1121500773102297223),(1051,1134987379439861884),(1052,262470492037476332793191841836),(1053,963850593599782998),(1055,8412724196295184293984),(1058,2535551290943898797158613677056029),(1064,136352394838112),(1066,819735405523927094),(1069,92367097372725),(1070,1035908187637710950),(1071,1008886589873487968),(1076,3514721),(1077,810728206269186100),(1079,1040435979809554582),(1081,16711950519),(1082,9335065929974743187604),(1086,1139516821281816738),(1088,102763306749625409194074141),(1089,3481959),(1096,1062977069368598703),(1098,1139531116745236680),(1099,124826092412252981700476978),(1100,69521204589670400959856808),(1101,9076870068535266418886),(1103,16711753911),(1111,26296534901074886576562205),(1113,1032473428561865710277509947433),(1114,106115489980583),(1115,3383679),(1128,8449581680390435315848),(1136,954875284611965093),(1138,9334903780586948034588),(1151,711649014467035166),(1156,129757943029936),(1157,968374537145335958),(1165,117110941851817),(1168,1139538264174731440),(1170,1040449725517078678),(1176,1031448024021803144),(1178,1139534415213011092),(1180,139101979811997),(1182,1031430430090764457),(1184,13208413752811003355174),(1186,1076486768806142126),(1188,13872496534515737878569),(1192,1139529467276435661),(1200,1117012568181407864),(1208,8117540287059636330629),(1214,125909182521477),(1222,968384432145875092),(1226,1062977069301235887),(1247,881448370657337257603008897060),(1254,67),(1257,11437526309087281061919),(1259,113945538413550667857018900),(1260,1008928926910234782),(1262,1139514621720789020),(1281,9335079442971306139816),(1287,869298644079460514),(1308,15100018716),(1310,138549739921448),(1311,103366958043230825345597513),(1313,3416421),(1314,7969952822021810364549),(1315,3383607),(1318,9335115471769868869780),(1319,93696104730989123407880214),(1324,7969952822025367224453),(1325,7969952822025367494789),(1328,1139514621721690274),(1329,139104798736604),(1331,136903760969800),(1332,119305065365576),(1334,119305065463880),(1335,1013430876733325493),(1336,136903694819497),(1338,1139547607070482496),(1339,2352987313126665153439487945244684),(1340,11400380605617169432624),(1342,12952797214),(1343,999917878961578119),(1344,103669669072943054303297556),(1347,119303454752840),(1348,119303454769224),(1349,123151745286174),(1351,6442975262),(1353,2548021),(1354,136904768684247),(1355,136901815607465),(1356,9335178503470605254818),(1357,13245311748956566044734),(1358,3416405),(1360,1022566885453503851782761398294),(1363,8707894651363880632489),(1364,12654903335411828588624),(1365,11363739315200122454036),(1367,968378385771675798),(1368,8523368657784919367830),(1370,1108009217821393055),(1372,8191327264457543041159),(1373,116561118240852),(1376,2629943),(1377,135802303979668),(1378,869296994543542434),(1380,1139548157295566941),(1383,1116974629257904180),(1384,139103590645948),(1385,139104060145843),(1386,1108016912255041711),(1387,972887478728573000),(1388,9076622340864785694855),(1389,16711876791),(1390,138555109081185),(1391,1044931881915957383),(1392,106115624304809),(1393,7933005284632488460420),(1394,1139548159443738805),(1395,3088693),(1396,120960709206197),(1397,1013420428419694727),(1398,104465886945415),(1400,995412079304810661),(1401,16711868629),(1403,8560262140434176327816),(1404,564566552341255224669725327508),(1405,1116972980930379896),(1406,139102986543292),(1407,139101979771037),(1411,93997118714294714619019293),(1412,119305065381960),(1419,3514709),(1420,1785062519713513823478733091405844),(1422,98962489475124),(1423,123709285892160),(1424,116554675683392),(1425,123709420126272),(1426,117654187327552),(1427,1044941227764777096),(1428,10536878144),(1429,106115355779234),(1431,139102986403949),(1432,1031448024156020871),(1433,8302007728899599098006),(1434,3383655),(1435,2941285),(1436,1139541563179573456),(1438,107900983300638041969311782),(1439,1139534415481462938),(1440,9335065933273479381197),(1442,1819512527466643500),(1443,123158188204128),(1446,131407076188334),(1447,1139538263033618601),(1450,1116992766971650089),(1451,905329639316308104),(1452,65894390187793823386845316),(1454,11437274090465718059046),(1455,8560320698775009566884),(1456,9298064316948259307644),(1457,93091568128783305247465492),(1460,106691540900119108827791368),(1461,59489240650539215899052608955766726694),(1462,9335178522162974015650),(1463,19608222563471558921442954922405707798),(1465,93091568025198314727579684),(1466,968374537145360519),(1470,9297978755151536250903),(1471,93696104730989123407880230),(1474,1130533264211607716),(1476,3514711),(1478,732891939054749636707565772838),(1479,127005338443912),(1480,102762273731957281459183645),(1482,8412616123095850721344),(1483,103366625961301253502320695),(1485,136904768676053),(1488,9076770979996407218326),(1492,117658348167263),(1495,1031427681043259561),(1497,14610298737421724516418),(1500,2353014560199572512209739983388680),(1501,16712007893),(1506,841834289141892124979080306756),(1507,1540284404713824326),(1509,138551351017569),(1510,16711999689),(1512,93696104703966975753502742),(1513,103366958029716727928627222),(1514,11437373169657520111647),(1515,103366240837765),(1518,8523260544995784310824),(1521,136905708339413),(1522,16712007881),(1525,1112516666678870180),(1528,841837009925958029095454613524),(1531,1121515068766847124),(1532,972895731307806868),(1533,123157382897716),(1538,16711950537),(1539,16712122597),(1540,16711950551),(1542,1121500773102297238),(1543,2150128559605231334346751075393563),(1546,117110136520868),(1547,2040039),(1548,105565935476894),(1549,74357239914028594649227462),(1551,9076811514592278274246),(1552,972895730301067411),(1553,118211795779765),(1554,1035941177416278183),(1558,972895730301067430),(1559,1026924081684324520),(1563,15643230826159879274527),(1564,33551491928950896100589612),(1568,2231322579063310946018978504687638),(1569,74356280534697629862477956),(1571,1121524414547656776),(1572,1013431976714764495),(1573,103367511454560235886788630),(1574,16712122593),(1575,125356406153333),(1576,389300641935232441916208542080267184160785),(1579,103366241173637),(1581,16712007905),(1582,8458230324885248585012813404741700),(1583,3449189),(1586,9335079442970970595496),(1587,1121524412534521910),(1588,9261373529272213880982),(1590,849264650161674814345081028637),(1591,1107986125592780823),(1592,16711999704),(1593,16711999713),(1594,3481957),(1595,1139531664957284500),(1596,6896645719727638112269359454502980),(1599,136354475253856),(1600,1035937876733272169),(1601,139105000005820),(1603,16711606441),(1604,9335097462319832473769),(1605,972894631594852533),(1606,124807187701924),(1608,1013430876867518665),(1610,41211057931422660685249863994376003623),(1611,8302021240249378193558),(1612,1062963874087960751),(1616,136352327770232),(1622,1107986125795221654),(1625,65289927291497307614773383),(1628,981897982156210240),(1630,9076843046387410395302),(1632,7969961827575153287318),(1637,8523395679932775022793),(1638,1639378441399271473),(1639,119311306784854),(1640,103366375415956),(1641,9076798001594171465878),(1642,1139542110049312935),(1644,767558489734897463724165423142),(1645,108203214755541699262603271),(1646,2109620692288900960889202582781972),(1649,1139516820879220884),(1650,107598678076773038438522948),(1651,1139516820879220900),(1653,8781695141208057897161),(1654,139104999022685),(1655,108312969494662),(1656,9335165015761937146024),(1657,107598678058756990325727277),(1658,1040449725718405270),(1659,1135026966690889852),(1660,968378385771700374),(1661,58337644489923968843964578),(1662,13134604256868827963460),(1663,623989487689483388551901184148),(1664,574473094970082794893888102536),(1665,12148039828),(1667,981902380337037398),(1669,102762974726249779869425732),(1671,16644571233),(1673,255046176052530008154142220296),(1674,881448370657337264747552546852),(1675,869247510345326613),(1677,70126220906306276918108296),(1678,8523368657784785150088),(1680,1117012568382709880),(1681,68916741670855888258367620),(1682,139103590383803),(1685,125907236135081),(1689,2941239),(1690,108505446021268330798006310),(1691,1121517267924459668),(1694,12617949347),(1695,15348127970173423124560),(1696,108202698242201285109932073),(1697,574473094970082794893887996036),(1698,8560262142083443769477),(1699,574473094970082798742581878982),(1700,6288096687799387791154188489515046),(1701,8191327264457543311495),(1702,69823657410009289765077124),(1703,16711868617),(1704,117660629868630),(1705,9076770979996205891767),(1706,1067478469435760772),(1707,16711950505),(1708,93695551342177711003418671),(1709,767558491468895913001336619015),(1710,16712122537),(1712,2040023),(1713,16711852233),(1715,136350716665896),(1716,1062963875161702575),(1717,9335065929974743072916),(1719,139105000005852),(1720,123706332938280),(1721,16711876787),(1722,812120101569158107083049582600),(1723,1044961021591658672),(1724,9076798002144061571255),(1726,9076770962401871954055),(1728,16711999717),(1729,37480722203628425615786021),(1731,7785431311700773118084),(1733,1035950523265114246),(1734,14905446628856040955950),(1736,1035927981732978822),(1737,977387234293833897),(1738,8412530547011919970436),(1740,1044961022799421613),(1741,19608465937530313344243866009583460374),(1743,846786653651258485350775316511),(1744,139104060407987),(1747,287230502265566441726428758036),(1749,8449622216635707965641),(1751,1139540463198052540),(1756,102762421346446116274118676),(1757,933433389125461019410175533076),(1758,266401423530833523479219857332663364526229284976967724),(1759,3088695),(1761,990910679573217413),(1762,16711753897),(1763,887312492832915590),(1764,16712122473),(1765,1013431976714764489),(1766,138555109933152),(1767,103065206037019005284663316),(1768,1008928925903593630),(1769,1013431976714756297),(1770,1031445275242733749),(1771,136903760986196),(1773,1031427680908943508),(1774,762606126184779812882075762717),(1775,8523368657784919343254),(1776,70126147164355531113824388),(1778,123708548628649),(1779,8449581680390569533588),(1781,9076798003793396162710),(1784,9076770979996205965462),(1786,609134207218058826352623337622),(1787,16712122581),(1788,972894631594926228),(1789,8302007727800557535380),(1790,9076798002144061571207),(1791,999917878962151559),(1792,16712007895),(1793,70126147096801536703266948),(1794,2393557084698699248605933741490198),(1796,136904768757975),(1797,1139538264443338916),(1799,16711983320),(1800,1139541011276013700),(1802,74357424264358147099312296),(1803,2040009),(1804,1139529467276443805),(1807,1130525566757953671),(1810,125359358943332),(1811,1062977069368484009),(1813,139102986346669),(1815,118209647952019),(1816,1013431976714739913),(1817,1013428677844263047),(1818,103366958002694580072947734),(1821,93998484012079937745469490),(1823,2089338279360887753966861708214294),(1824,8781695141207319584934),(1825,16711983287),(1826,16711876777),(1829,68916741616796748334940308),(1831,16711852215),(1833,8458066897759923964227587458506773),(1834,1139527816666603701),(1835,96716463925156082222440465),(1838,138553498476640),(1839,981901280825409620),(1843,8412679160296561352741),(1844,1040435979809603750),(1846,107598678058758090038738980),(1853,102266461036706),(1859,1008926177124515936),(1860,1121523864859746468),(1861,1139541563179376841),(1862,255046176938117856474140295190),(1864,881448370657337264749968695332),(1866,999917878961954963),(1869,76473265962750964663812252),(1872,869295345141883030),(1876,1139534415213011125),(1878,118211661512887),(1879,4503229787095005882048728666259588),(1880,864795044384989340),(1883,120960574890117),(1886,869299743725289634),(1888,9334921796642577653922),(1889,792729753027379335),(1892,136354475253880),(1897,1108003718115508390),(1903,869295345544487036),(1905,69218419633349396719222920),(1906,123157517115446),(1908,136352394879096),(1916,2150175607069896720337864199553028),(1917,1121522213444722836),(1920,1062977069167222960),(1924,8265145769249046364316),(1932,15033958525),(1935,138553498501185),(1942,9335169517714511872120),(1951,136352394838046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676426 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce37b87f1020d 0x247446e83631cad 0x2044083c16b02f2 0x25cc19286e70166) (w 0x7564e081c9931e 0x10e413380a70539 0x150c09d83ef033a 0x18f431889f5145e)) (q (w 0x258425681d50c56 0x11c343868900aa 0x289a02ac97300a2 0xc52053c9c10392) (w 0x27d45178543086a 0x1b64053863d0c62 0x289c02a87530da2 0x163c02380c712e6))) (q (q (w 0x77c4c9405580a2 0x241c22789d300b6 0x123c0698117023e 0x21d46e185bb092e) (w 0x1c8c3fe851b0bbe 0x8b425680970166 0x24bc4dc8cb90f2e 0x313c3b7897912ba)) (q (w 0x41a04bc6e70b1e 0x20442a38e1905da 0x27d2053c9730dce 0x18ac31e8a2f041a) (w 0x29c52180b30f8e 0x289c4e086f7032e 0x1cfc04b8973131e 0x1a1c34486db0e82)))) (q (q (q (w 0x36bc3ab87070cf6 0x1b9c2c7804700aa 0x5e4466405580a2 0x35c1d3841b00d6) (w 0x22b44558795105e 0x1bb41f085270e46 0x25e44ae89bb1362 0x48c3738c810ede)) (q (w 0x163c6b786db1b56 0xe3456085ec812f 0x247417883631352 0x59413d826704d2) (w 0xf4c34f84ad0d62 0x1b9c1aa822f045a 0x263c4b98953064a 0x151c2ef40a79382))) (q (q (w 0x12b407384950167 0x29c122821912c2 0x1d0439f8097145e 0x1c1c36886d90db6) (w 0x35bc56881231b42 0x1442c780550d02 0x71c0d74047808e 0xdbc293808480a3)) (q (w 0x244c4f585b101f2 0x38c0b487a90466 0x20fc4a182b70e86 0x1dbc4db8a150dd2) (w 0x1560208a1d008e 0x15418280e30bb5 0x2874023876f136e 0xb3202ac04112d2))))) (q (q (q (q (w 0x320c36e809781c6 0x287402a8b470692 0x21202ac0470082 0x21607c85b106de) (w 0x154023858f1405 0x17c45218644814f 0xa044dd85e3038e 0xdbc04285271362)) (q (w 0x11bc33d89071972 0x29340b584cf074e 0x38c2a38a6f1ad6 0x25744dc86e90c76) (w 0x163c02382d50ede 0x31e05380550dce 0x19dc06bc0371829 0x19dc06b8d6a823f))) (q (q (w 0x264c0718547055a 0x15402380c70ede 0x6fc64a40c7814e 0x26a206bc0f905ba) (w 0x177c24780d7023e 0x203c256869f148e 0x1a1c1b1810712c2 0x1b8c36f84cf064a)) (q (w 0x29346b5891d0daa 0x151c0b58a6f02fe 0x2744b986e701c6 0x27042c78e2b12a6) (w 0x11c02a80a7018e 0x35bc36d8a6e814f 0x11c02a858f014e 0x267c1b7808c808f)))) (q (q (q (w 0x45438d930c72 0xbe202ac1691226 0x267c07681d31d7a 0x200c35f89d30a0e) (w 0x178c2f8887b10e2 0x1a7c0988a17008a 0x19ec34383a71d0e 0x2d436a86e3097e)) (q (w 0x15427a8a4d09f6 0xa5c50a86e90e02 0x89c10e816f130a 0x244c2d884fd0b82) (w 0x7c202ac94302d2 0x1a1c743808d8cca 0x149c52680b513d6 0x89c2e080550a36))) (q (q (w 0x5bc0b4829709fa 0x29e43e80ce80ab 0x12a407081bd1d85 0x29c10e829700aa) (w 0x15605c8a1d1286 0xe4a042c2ff0109 0x3af45708279091a 0x1a7c10e829703a6)) (q (w 0x149c04689ea816b 0x11405a899f010a 0x874113869f0262 0x3a1c14b8a150dd2) (w 0x244c4c285950b12 0x27aa046c94302d2 0x18ac31c8045033a 0x31bc0d740b5942a)))))) (q (q (q (q (q (w 0xf8435f8b350a0a 0x11142638182818f 0x3c444287871712 0xbd40df8e8d102e) (w 0xeac03084f7023a 0x105c20e83a70762 0x186063882707c2 0x1ac43498a9b0b15)) (q (w 0x16c43808061093a 0x1994255842c80c3 0x45c56c40c7852e 0x31c4f580610952) (w 0x1b4436d86dd0e62 0xd742908755142e 0x274427e8085133e 0x244c23b86e91432))) (q (q (w 0x250c570835902d2 0x18614b817711ae 0x67421c8b4d0d65 0x27ac332807b0956) (w 0x21f4030851b0a4e 0x2d450a8943011a 0xa5c2ca85891d0e 0x15405c8041130a)) (q (w 0x1560208a1d008e 0x2d1a030c4ab0871 0x1560208a1d00aa 0x2362c485951d0d) (w 0x265411640b584c6 0x1b643a08c891cf6 0x21f2063c6590d02 0x320c5a38297132a)))) (q (q (q (w 0x1a0432c80b5018e 0x1044a18a1d00aa 0x2d60bd8055808e 0x22545268687081d) (w 0x35e25a85de819f 0x38c06740f18b8e 0x32e2067c58f0a8e 0x151c0b5889501e2)) (q (w 0xe82078c4fd0b1e 0x133c27a80d315d6 0x379475b85c7037a 0x2d3c083c54302d6) (w 0x3c425b86651c62 0x3c6497858f09fa 0x133c53740cf819e 0x33c33289211972))) (q (q (w 0x3c4715809d051a 0x33e2c7876f125e 0x35ac37180e907a9 0x163c2a38a6f01c6) (w 0x1d5c36d80ba81e3 0x8741468eb103a6 0x163c6e185808177 0x1b8c5b681fa823f)) (q (w 0x2ec08f86d50db6 0x2144c9837f1376 0x5ac0b889070932 0x24bc2c784fd0a8e) (w 0x26c431c85270dd2 0x3c422389791372 0x216067876f088e 0x2ee718848f1bc9))))) (q (q (q (q (w 0x2162c780cf010a 0x22542e380d712c1 0x13f42c7854702d6 0x2d40238055010a) (w 0x133c5378106819f 0x2d3c3a9868712c2 0x12dc3328e31062a 0x163c27e80cf0a86)) (q (w 0x15405a808512a6 0x7bc44240cf808e 0xbc4179810501da 0x22bc1f080d79352) (w 0x1acc30f827b145e 0x3e4409849e820b 0x193451783e101ae 0x1d5c34481c3020a))) (q (q (w 0x1b8c25f86df0ea6 0x47c47c86d50db6 0x289c2c7854702e2 0x24744c789f51382) (w 0x167c2dd8495091e 0x2cc38384ad088e 0x21406784ad0b1e 0x3c40238055016a)) (q (w 0x1540678447008e 0x163c02380cf0176 0x31c131408580aa 0x163c042852d1ade) (w 0x692023c04700aa 0x15346fb86d10daa 0x8dc443805080ab 0x31c44c28a17010b)))) (q (q (q (w 0xc04023854d058e 0x11a059c04112d2 0x393c4cf405580aa 0x26141dc8a16816b) (w 0x95c1638c7112d2 0x231446189d10a9a 0x1ddc05a8a150e1e 0x104023871f0e86)) (q (w 0x11c12b80b28177 0x285402380bb016a 0x154020859711e2 0x2f8a020c04113d6) (w 0x104163865502fa 0x358c0238257008e 0x393c4c94041808e 0x2ce35086b080ab))) (q (q (w 0x10205ac4590745 0x712020c0470bf6 0x1440c088870f2a 0x7444cd89ff1302) (w 0x27f436887150e22 0x1040008965140a 0x30dc0b4890e808f 0xf8402881c71106)) (q (w 0x44fe896513fe 0x3dc5d940bb8082 0xec426384c90d2a 0xcb451f858b0756) (w 0x209c52186bf166a 0x1ac4c0841d1052 0x243c4698ce3094e 0x2b6c0b481770242))))))) (q (q (q (q (q (q (w 0x27fc05d83e11336 0x272438385a5182e 0x18f450285231402 0x27f44fd876d12ca) (w 0x2aec000804113ce 0x2ee000804113f6 0x243c0df80f91d19 0x169453a81690462)) (q (w 0x19446ae89ff0da2 0x198c2918385052e 0x281405d8c871336 0x279c4fe89fb0eda) (w 0x27ec55d80410002 0x5ec05dc0010082 0x33e3b789b2818f 0x1040008a05018e))) (q (q (w 0x35e60b89fe818f 0x11e38f80471899 0x1b9c4b2808501ad 0x21602080011366) (w 0x33c446983251cad 0x30dc626890f02ce 0x71c44388830f72 0x259437383e100a2)) (q (w 0x26cc042898106c2 0x402089fd008e 0x216715809c808f 0x31c4f3804701ad) (w 0x11e05d80410002 0x10402388731335 0x355c06380bb0002 0x1e8c023c0bb018e)))) (q (q (q (w 0x1044fd876d140a 0x4067817b0002 0x1e8c502409d8082 0x1040008047013a) (w 0x2763b689fa808f 0x397a05dc0010082 0xd3449c813d0956 0x9ec33d88ed0d6a)) (q (w 0x604321806f00ca 0xe144b280471402 0x1ca2032c0410002 0x2f344ff40c783a2) (w 0x260444f899b00ca 0x2ec5028c47018e 0x4023840913fa 0x29a439340658082))) (q (q (w 0x24ec157834902fa 0x104502865b0812 0x19404e80470002 0x27ec55d80410002) (w 0x2812032c0410002 0x402089fb0eda 0x19603280471b8a 0x402080cf02f6)) (q (w 0x2ee1af81c4813b 0x11c04e8c051409 0x106000804100ca 0x128a023c64b0339) (w 0x1a046b78ad10db2 0x2764ee88e480cb 0xf4c00a83a50775 0x16542c480110016))))) (q (q (q (q (w 0xf0c2a584f2818f 0x3c669e8926819f 0x24da07bc54b1bcd 0xbda082c1890d76) (w 0x119c301410781e6 0x18b44dc411f88d6 0xe9430141239376 0x541e9800b0022)) (q (w 0x1ab444a89510916 0x4c634082971c4e 0x10c209dc0e11c05 0x2a09ec43b009e) (w 0x2120b2c4ab0966 0x24920b3c22b044e 0x1b343e6417f821e 0x65c31e83ad19ba))) (q (q (w 0x69603c8456833b 0x226a0e2c3ad19f9 0x2d8c27241c98d36 0x7563b489fa83a3) (w 0xc5a0efc1c10e49 0x4ec27941ef8256 0x24c44fb413b89f6 0x7c650f8a071452)) (q (w 0x188430f805903c9 0x1c242d88d9e83cb 0x32c6e7888083f7 0x52c097420d8de2) (w 0x56e0ad80b7063a 0x161c6e542198eae 0x1d4c353872e844f 0x1d5a117c73f0b0e)))) (q (q (q (w 0x34202414b8296 0xc740ad812f0a22 0xdbc3f042318eae 0x241c203899312f2) (w 0xe40df818f0ede 0x1a9c35184550dde 0x1d6c11581670116 0x45c08d812f0156)) (q (w 0x37f405b815b021e 0x2cfc11887171bd6 0x5c40bd816b09a6 0x177c0bc8d6f07a2) (w 0x112c2c3873f08a2 0x26d201cc22709b2 0x5ec01c808b8ede 0x52c59f40398002))) (q (q (w 0x37aa05bc5870e7e 0x114411887170432 0x2cfc0b585870e7e 0x8bc50840b7816e) (w 0x42c385df016e 0x161c2ef84b70072 0xbec583849e8073 0x27e2097c9a90542)) (q (w 0xc740a4414b8082 0x1cfc26788750aca 0x2dc3ab814b0b0e 0xe40b585870e7e) (w 0xe62c385df096e 0x2de344834b0eb5 0x5263a18edf1d81 0x1ac20adc3ad19c9)))))) (q (q (q (q (q (w 0x1c6c6a942198922 0x341c0008e5e844f 0x143c36f8628845f 0x36fc5bf42318e2e) (w 0x8de36f850e8467 0x8f624380110809 0xf6201cc5b30071 0x31a2129c4390cae)) (q (w 0x9e63a982638da2 0x170a140c04115b9 0xa0e28885150ac2 0x5760ae8497013d) (w 0x9a41598ac50701 0x2f2134c2ef05ea 0xa9626a82b50222 0x1b5c15ec6e30a1d))) (q (q (w 0xe841d1850e857f 0xbc62958d7485db 0x281a17bc76f1065 0x27ec6eb87690082) (w 0x80217ccadb0aa6 0x806142806b0f9e 0x19e218ac2b31655 0x634312431b941e)) (q (w 0x24fc38b83f30312 0xc8e32a8de08643 0xd5a199c76b12ad 0x8ac0c3818b043e) (w 0xd5e6998050843f 0x355c01f435d8bda 0xfe1b0835d1246 0x15e40fb80ff0701)))) (q (q (q (w 0x2400988550e2a 0x3fe1158225001e 0xfe01f8e17126d 0xb3c10f80010739) (w 0x24fc0c3800f0316 0xfc07f421f9ac2 0x21ac6b0893f1066 0x4c004800f043e)) (q (w 0x254c38880c8807f 0x419940c99296 0x188434d84030192 0x252c38886490c4a) (w 0x20cc0c68189007e 0x3c4a98d61127e 0xcca01fc0130012 0x251c32a86050d02))) (q (q (w 0x20cc0c68187007e 0x4c004800f12a6 0x326340823a807f 0x4c007800905ed) (w 0x61c0c58c1481ff 0xfe07f803e8313 0x43c13e8d8b0a29 0x3fe29a84cd0e36)) (q (w 0x62e23e83df082d 0x250a10fc68d0c11 0x18d439142258eda 0x61c32b8b5e8457) (w 0xd240784333831a 0x358441d40f1924e 0x4c3b489570082 0x1db44a9800f0012))))) (q (q (q (q (w 0x240bd89428013 0xbfc5274009807e 0x1fbc26f87f48027 0x2cbc2f8403f8542) (w 0x2cca1afc6c90ace 0x37f21bac53b0212 0x10451d437f8b66 0xe2607084f68703)) (q (w 0xe4e06880df1075 0x42e080810b1075 0xe766fc85ff09ed 0xcdc10643b585a6) (w 0x290c4df84e0841b 0x7221dcc6f5153a 0x9241c541c987f2 0x2f4211fc21d047e))) (q (q (w 0x16f46f5438b838e 0x71c1f082908777 0xacc11642918e1e 0x196409842b38aae) (w 0x124424a85108263 0x1c5c1fc8c1a877f 0x65c2f18cdc87a3 0xe261e2838887c7)) (q (w 0x178c19681c71679 0xec401f43ef8c62 0x1c34150844d07de 0xfbe56d89aa8763) (w 0x28c44ba835d1425 0x391457989f71452 0x17ec6b18e0f18e2 0x154c1f7855306c2)))) (q (q (q (w 0x29c41ea435d8bf6 0x1b5c6fc8c8b01d2 0x154c77d8c4d0daa 0x17ec1ae87b11322) (w 0xd744c882c709b2 0x5ec4e140e98bf6 0x3c02074c5fb01d2 0x40c28a435d8d16)) (q (w 0x2d641f6800a87df 0x101e1e48dfa8807 0x2642207c65518b5 0xd5c1b844198082) (w 0x172402481c717aa 0x35844c18adb12ee 0x261c2a98c731312 0x240c6ab8959081e))) (q (q (w 0x132471d435782d6 0x8b21b8c2a90676 0x35844c1441d84ea 0x92c20e44198832) (w 0x92e18c86b50d66 0xd5c4c287690831 0x107615381de86af 0x1c9a18ac3150729)) (q (w 0x12cc6bb441f8caa 0xa3c43e8792885b 0x72638b81c88887 0xf4c225c6831019) (w 0x133429a850e889b 0x117638d8d7888b3 0x1c5c22c44798a7e 0x11f666d8d5a88f7)))))))) (q (q (q (q (q (q (q (w 0x1442240c87d055d 0x33bc21b44838806 0x123603c8d868917 0x2f12248c4471ba1) (w 0x19040e444938752 0x146408e850e8393 0x12761ff8dde8933 0x1c6c15a811105e9)) (q (w 0x12860708a44893f 0x144a251c0e112e1 0x2fec4c744af8e2e 0x333c27a44bb86ae) (w 0xe1c1f9848a898f 0x904175448b8a7e 0x117c1cb42418632 0x15fa175c4e709ca))) (q (q (w 0x32218cc583087a 0x1dbc4e14397830e 0x2c1e6821e887b 0xd3c168421f836a) (w 0x1dac4fb41b18362 0x2594000896685a3 0x836260820c869f 0x117e50280011421)) (q (w 0x132606980e1089d 0x10da0d2c54b0349 0x135e1d0839f0c96 0x1a044068af10191) (w 0x1a0432b860489b7 0x25820c3c18d030e 0x5720c6c5850b1a 0x163c046415d84e6)))) (q (q (q (w 0x42e087810a811b 0xef2037c2fd00dd 0x1bd40e243bd8a86 0xdfe269837e838b) (w 0xfba216c6570859 0x18e417843ef89aa 0x8ae37f822a85e3 0x3a420adc6f502b5)) (q (w 0x90412544df8dea 0x92e29484928483 0x1e92188c2a10621 0x1c3412e44939a06) (w 0x139e00785ee84bb 0xee21d8c2fd0761 0x1c3c1b843b9875a 0xf8e31883e286e3))) (q (q (w 0x1e9a277c70d0e95 0x7dc13444f98e1a 0xa4631b829084d3 0x2ea23ec70d08f9) (w 0x5ec0d140bb85fa 0x792281c00109ff 0x796357862104ce 0x126a21ec17b0879)) (q (w 0x89c42a449b895a 0x285a113c3a10746 0x26d21d1ca15065a 0x14164e089b30a06) (w 0x392284ccd903f1 0x13840968093011e 0x1ef454e815502b2 0x30c429884b13d6))))) (q (q (q (q (w 0x3e46d385071c2e 0x28640bb88d706de 0x287c2be86f10982 0x5bc0bd88f10002) (w 0x55653e85b10e0e 0x141e081810d10bd 0x1a04286cb851905 0x1bac29587228a27)) (q (w 0x7c00d8cdc8a43 0x1cd45b981fd007e 0x65c2f182a1038e 0xc3419c88ea8037) (w 0x1e143c0850b168a 0x185c16883e91362 0x1f944418619054e 0x1ffc34a86971486))) (q (q (w 0x16c45ea8c410ffa 0xdc4486836f01f2 0x13044fb873302d6 0x18ac37a85e30002) (w 0x27b40e389e70dae 0xb1c3958ad70e5e 0x391470786e712c6 0x1c7c38689c513e2)) (q (w 0x266438889ef0aa6 0x25fc2a98adb0e56 0x6ac00b81e485a3 0x179c38b861f036a) (w 0x796320880d0476 0x28ba11dc6551c11 0x104506430d8ede 0x12c420243399812)))) (q (q (q (w 0x111c2ef8e1f0a1e 0x31221b8c6db0da2 0xce418644b18b6e 0x2bfa0bac1751376) (w 0x31c4518430d864a 0x142e3308e088673 0x149e2608a811c69 0x14b6260851f1045)) (q (w 0xce22a1cd5712e9 0xce628f84c1035a 0x18dc1f0825d0305 0x156e28f84c1038e) (w 0xce22b2c3db0835 0x247c4d58b7d06de 0x150c6048a1310e6 0x154c0748a0702d6))) (q (q (w 0xc42074cc0513ee 0x305c51843399106 0x2c6436587cc8a87 0x15e61b7891e8aeb) (w 0x82a2bdc5a50add 0x15fe0d5893d158a 0x160607485031475 0x16042c1c76d143d)) (q (w 0x1db451d458b9476 0x169e2c08f1e8b47 0x18c451887111b91 0x27da2d7c58b12ea) (w 0x28c431b85b59c2e 0x162c2d78a291b02 0xedc01f45af92ea 0x7f400f82ea876f)))))) (q (q (q (q (q (w 0x291c3e88b170676 0xb0c3f787f50fee 0x1e640e386f91632 0x15ea175c4c10542) (w 0x160450f851d0982 0x16d42c5457b838e 0x17b41b381a08b77 0x65c0c882a1146e)) (q (w 0x28fa0c8c9e3032a 0x2a745c4824b0b42 0x16ec0c887fd1002 0x28dc2bd80f3020e) (w 0xa843cc86f913c6 0x13042c08a1f0a3a 0x26440c08975032a 0x15ec0b08b7c8323))) (q (q (w 0x1ff454e8b9111f6 0xa840c0897505aa 0x160450f851d1322 0x58447d41958982) (w 0x3be432741618196 0xc42125c3af0752 0x92c0fe82eb003e 0x1fbc3fa8b350fa2)) (q (w 0x2df40b08b190586 0x278c51b819505c6 0x1be438782d50b5e 0x6043cc8975038e) (w 0x287c28e89910542 0x5860c884c10b02 0x314148825b05d5 0x6440b080f30676)))) (q (q (q (w 0x160450f851d038e 0xa840c085af12ea 0x305c2c540c59322 0x31606281619462) (w 0x7e20c8c5730881 0x2d140c985f3199a 0x220c3c282dd04c2 0x213c15482a71006)) (q (w 0x28dc5e9856f10a6 0x1bd40e3870f13c6 0x287c28e84650f96 0x1864260883d0b02) (w 0x178c2d7897510e2 0x64c68a419582c2 0x92e51b8255087e 0xd6c12ac1691385))) (q (q (w 0x28dc12581f90326 0x1bd44ba81c70b5e 0x1f2c0b08a290bc6 0x36c3bd424b90e2) (w 0x1e45b0425b817e 0x98672581270562 0x92c2ad89f70aaa 0x3cc5be81070f0a)) (q (w 0x162c16a89e301da 0x16bc4ba88710c32 0x20f412d81610bc6 0x14740628a290dea) (w 0x41e2608581143e 0x15bc0ca82a90ad5 0x147426089e3020e 0x18640e38581143e))))) (q (q (q (q (w 0x178c2d7897510e2 0x2dba083c1611452 0x3ee38783e901f6 0x20dc03986611a01) (w 0x155426c80df01a2 0x27dc1ed855504c2 0x2a843278b9701da 0x3142c581070d7e)) (q (w 0x71c51485e301f6 0x14742d7816112ea 0x3162608581143e 0x270c0c888190b69) (w 0x287c51480c50602 0x162c4ba81610b02 0x2df42d38254818b 0x5a42bc40fb85aa))) (q (q (w 0x25d426089f7035a 0x287c28e816101f6 0x162c0fa89c30b02 0x160450f8771018a) (w 0x3162c08a1f0b4a 0x23ec2b988190a85 0x287c70b816f13ee 0x301c51489750b02)) (q (w 0x162c06289ab0e2a 0x321c062c5a71386 0x10442e840fb8b16 0x2a7435f8863178e) (w 0x41e2d2851d107a 0x103420a8aa9178d 0x1474260810709c2 0x2df46cd41078b4a)))) (q (q (q (w 0x3ec0b7816911f6 0x147451b806d1386 0x169438380c50df2 0x2f2a036c581143e) (w 0x41c2b988fb02de 0x1be42c08a1f13ee 0x3142c5806d1b8a 0x1f0c3178a2880db)) (q (w 0x1c445188be513ee 0x162c20c84d91aba 0x31403680750c56 0x1544555406d946e) (w 0x3ee17f86ed16e6 0x287c07484ff1475 0x41c16385a2820f 0x58405c8bca82c3))) (q (q (w 0x310a083c1070b92 0x58615680df01a2 0x34fa0c8c43d0b05 0x358451d41958772) (w 0x281c0368a130322 0x13140724107820e 0x39627184e50986 0x13ea0c8c2ad1215)) (q (w 0x2b5470a41f58796 0x28605081588497 0x11e212ac5b70135 0x202c4c7425b9d5a) (w 0x8dc675426186ae 0x9841c28b1c846f 0x2caa130c4bb0b92 0xa5c1a48443185e))))))) (q (q (q (q (q (q (w 0xbae5688c6485c7 0x17440c783b910c5 0x129c31b82d31416 0x146c0908dd70f46) (w 0xb2c16389e9141a 0x1db45088e17182e 0x2ea44b382eb0ace 0x23540bd8a0902d2)) (q (w 0x2842180c34902ee 0x28241808a970eda 0x1422180c34902f6 0x7060e088030faa) (w 0x282219dc2a30ea9 0x283c13043578eda 0x8ce119835286b7 0xb021abc17b06ad))) (q (q (w 0x32c150832f14f2 0x161c2c88d068773 0x22e1ab808a8797 0x281a1f4c34904c1) (w 0x3662206c0410ee6 0xc5a208c5e70c82 0xa9e39d82a706ce 0x1c5c1f98537046d)) (q (w 0x7d62c681f4846f 0x107218bc10d0939 0x1da403642a98552 0x2c2453383678002) (w 0x124a20ac71f14da 0x106638a811d0242 0x23aa20ec41515b5 0xd640b78b7f0cce)))) (q (q (q (w 0x9ec00d8325072a 0x1c3432186f70302 0x27aa21ec963038e 0x98416589f70ed2) (w 0x31c44f7817b087a 0x19544f686630c56 0x105420e89990e5e 0x1b450342cb9c2e)) (q (w 0xedc1f144159426 0x107a1dbc2a10732 0x9b40f5441d8e26 0x10f63b48a08883f) (w 0x10fe35a89450d59 0x1bc31887470035 0x72c3e282648883 0x72e1b6825f0d2e))) (q (q (w 0x2fe212fc3f10861 0x40c4c642659b8e 0x33ec2bf436d81a2 0xb6618a82d887e3) (w 0xc5632583f31a89 0x33da1dec4cd0779 0x192c19044658ece 0x2cac34580b28643)) (q (w 0x111c1b98ebd06ee 0x5ec3b689ea8167 0x127654c826088f3 0x190434084430d69) (w 0x5241a482ea8977 0xfc61f88bae8987 0x13862b8857711d9 0x5ec27dc76d1cb9))))) (q (q (q (q (w 0xd7432580b289ff 0x395474d40b38966 0x53c0dc86890166 0x130c62b82af072a) (w 0xd246738ce305c6 0xab427f80f10292 0x52623c817b04c2 0xcc01b854b09ed)) (q (w 0x47417a414f8376 0xf1401781e909ee 0x127c1ab402f800a 0xd5a1a4c1e9089e) (w 0x334c1ab435d8226 0x1a8424a834906ba 0xbc04484b90d62 0xddc325814f049e))) (q (q (w 0xdcc5958ebd0166 0xbe36e86db0da2 0x12ac2e1827d1a0d 0x12041bc802f0d6a) (w 0xdcc59580b306ee 0x165c02087550e7e 0xbe75e86890eb6 0x2262e184ab03c5)) (q (w 0x2cc017816f1d35 0x3af434483731656 0x2ce0208356805f 0x52415b817b005d) (w 0x1e2421f402f88f2 0x2cac344802f0cca 0xddc1b984791d7a 0x5ec1bb822510fa)))) (q (q (q (w 0x53e014844e805f 0xbc570871b05b1 0xd260208a0883c7 0x2ca0f1c1e30165) (w 0xe5414a886f021e 0x2ca0f1c02f03c6 0x1a740f085c507e6 0x205c50b41e18c96)) (q (w 0x1fbc59a876d1c4a 0x1e409380bf0582 0xa7c15a840308aa 0x1bb4343874d0dca) (w 0xf6c2f4885b064a 0x14fc38d810f0a2a 0xbcc2ae8da08583 0x139c0df82c10112))) (q (q (w 0x96c756810f05de 0xa3c0b480b30e36 0x282a044c87d03c2 0x5ec04440b38082) (w 0x5240f1802f08f2 0x1b4c370824a8113 0x1a04013829b0d5a 0xadc23c80890cae)) (q (w 0xa3c1a5802f0292 0x1aea013c1e310fa 0x78c43e802703a6 0x9e0bd822508f2) (w 0x287a017c3cd0015 0x4504408981d2 0x5262c9875a81d3 0x15d20f0c3770fc5)))))) (q (q (q (q (q (w 0x2220cec19d0d92 0x89602081e38ed6 0x672125c3630401 0x6761d6863d032e) (w 0x96e34d83f90b89 0xa6e150819719b9 0xb06266853309e5 0xb72074c0e913f5)) (q (w 0xb5414c82e10552 0xd766798dbc8553 0x3302132c26504c1 0x12146a243738212) (w 0x2d600580b486f3 0x8964db82251411 0x39205ac0110169 0x1dac50943cd953a))) (q (q (w 0x120678c89c288f3 0x12160008bf100d9 0x98225cc713183d 0x2bcc4b34347868e) (w 0xd3a261c9750082 0x1da44ba84c31ac2 0x130e0bd8969069f 0x13044718c6d0305)) (q (w 0x31428f81710b62 0xeb460b896d0002 0x30e43b240c58dea 0xb1e163826089cf) (w 0xdca284cc5704c1 0x192c720451d87da 0x15461f68cb28a87 0x4ea126c24d06f1)))) (q (q (q (w 0x28f209dc54b0786 0x130c4ae89670082 0x130e09587d686f3 0x2d021bccd6106f1) (w 0xde46b34555896a 0xd3c4b943799ae2 0xc261bc89690612 0x98206dc0db04c1)) (q (w 0xac4130434f981a 0x151c07081f48563 0xde607c829083eb 0x33d201ac6470069) (w 0xb3c130455b821a 0xb361668260859f 0x98219ec33d04c1 0x38c1304345868a))) (q (q (w 0xb4e169826081c7 0x982068c0d104c1 0x6a413040df81be 0xab615682608353) (w 0x9821aac2b706a9 0x6ac13043418682 0x6d60da82608357 0x6ea0dbc2b7036d)) (q (w 0xadc0de41bb856e 0xb261648260837b 0x9821a8c35104c1 0x322c130456b97ae) (w 0x15c661182608adf 0x9822bacc7904c1 0x354130457794c2 0x15e6656826081ab))))) (q (q (q (q (w 0x9822bdcc8d04c1 0x454130457f98ba 0x160667c8260822b 0x9822c1ccd104c1) (w 0x296c13041f383e6 0x164e66a82608b17 0x9822cbc83504c1 0x319413045a199e2)) (q (w 0x16966ea82608b47 0x9822d3cddb04c1 0x2b9413045af9b8e 0x16ee71782608b6b) (w 0x9822e0cea904c1 0x188c13045c595d2 0x173656182608b8f 0x9822e7ce2b04c1))) (q (q (w 0x2e413045d79d12 0x3ae15b80ea8173 0x9822ecc91b04c1 0xadc75842b98572) (w 0x176e2ed82608bd3 0x982249c49304c1 0x31dc13045ef9dc6 0x17f63e182608bef)) (q (w 0x9822ffc2b70c0d 0xadc0be40ad815a 0x25604a826082fb 0x70a04bc09704c1) (w 0x140413041c3856e 0x59e0b382608a03 0x982042c08504c1 0xadc191431b8636)))) (q (q (q (w 0x6260c482608647 0x15a21dac3b504c1 0x36541304569856e 0x87e10f82608c0b) (w 0x9820d8c1b104c1 0x64413041e583ca 0x41e08382608323 0x9820b0c16104c1)) (q (w 0xc0413043f187e2 0xe4e1c982608603 0x982171c2e304c1 0xdb413042eb85d6) (w 0x106620c826086db 0x4ea208c41104c1 0xd4130413b856e 0x9860458a10806b))) (q (q (w 0x377206bc0d71409 0x119c30542b78542 0x301a233c6830d6a 0x189a0beca0b02fa) (w 0x181e38681c71a6a 0x182e06b80011419 0x4ca30cc5371a35 0x18c3c2461b8abe)) (q (w 0x11a44b0406383be 0x325c00846218aba 0x4341fa85370a2e 0x34c00484f3073e) (w 0xef426685371d6e 0xef6266853709ea 0x161400a81030a2d 0x53a311c3bd0b1a))))))))) (q (q (q (q (q (q (q (q (w 0x53e278843314fe 0x13340a78a59089d 0x16dc6ff800907da 0x12dc31183bd0a6e) (w 0x53c232818c829f 0x163c2c2858d0a16 0x1644201414f877a 0x35840a5418d8b0e)) (q (w 0x1b2c6a0414b940a 0x200c1decb3505be 0xb32232c8ad1146 0x384427644f187d2) (w 0x142e0a78daf064e 0x26dc4f584a5143d 0x403644a59286 0x1b615f82ce8003))) (q (q (w 0x16161ed86111a91 0x11922c6c6d7059d 0x2232c1c70e1a 0x1dcc00046118ece) (w 0x285402b8a168c47 0x1024311894312d2 0x18e431f850309fa 0x267a02bc0030c66)) (q (w 0x428180570ee6 0x15c140885080af 0x188e294885080af 0x34ac40681211131) (w 0x186c1d38a27054a 0x2dc34484e31b72 0x174451d8863153a 0x129c06587690ae6)))) (q (q (q (w 0x5dc0b788dd11f2 0x8840bd8a1d0b52 0x2bec26a82b50aae 0x43c0a986230e36) (w 0xda419484c28443 0x24c3c080a304fe 0x1b3436284c5075e 0x2a745c884e301ca)) (q (w 0x21b443188610f3a 0x129c37c85a90ba2 0x24e03585730196 0xec31189df12e6) (w 0x5bc47c817711ba 0x28ea051c17b143a 0x8243b482490eaa 0x1b741598269071e))) (q (q (w 0x3a840ec84d115da 0x5ec50e80a316ea 0x43c0a9871b12a6 0x2b72006c221001a) (w 0x1a3c28640a38696 0x36e41d38a270366 0x28ec4318a9d09c6 0x32c2d487690ba2)) (q (w 0x129c0b788f90ae6 0x5ec50e817711ba 0x28e0bd8a1d0146 0x24c2e883e516d1) (w 0x25cc31b806b0b52 0x153c1598a2f1d42 0x23e425385730146 0x5dc0b78a1d11ba))))) (q (q (q (q (w 0x277c087800d02f6 0x36311871b12a6 0x1be43f88a9d03a1 0x26a40068a108127) (w 0x6da006ca3300ae 0x180c27b80330492 0x1c9c36986d517d6 0x28e2c6872a80af)) (q (w 0x452072c40f1411 0x6a4167812702d6 0x1b9c002855301be 0x6ce439899c822b) (w 0x456591811505f6 0x49c0b588730281 0x52450941418aa6 0xc94197833111de))) (q (q (w 0x282c1db81b28293 0x3841c989f9081e 0x355c4b38141017e 0x1460b8a0d022a) (w 0x1bdc1d68bb8822b 0x2fdc05189f91cce 0x305c5068873133a 0xac014805d0aa6)) (q (w 0x1dc3738967005a 0x394505807913d2 0xcb2014c5c9022a 0x1f4463a81fd003e) (w 0x5242e587f5007e 0x18c40e3806f0cf6 0x28344b38e670366 0x28446ab8a0b182e)))) (q (q (q (w 0xb62a98d72803f 0x290c2748ced02b5 0x21fc3668a13153a 0xd8431386070ed6) (w 0xfe1d686f50c62 0x1ac43dc827b0719 0xf2c27484ad108e 0x395a02ec7530ace)) (q (w 0x5e443d88d50f72 0xc94318867b02b6 0x291c13d85aa81cb 0x1b342568b5d0d62) (w 0x3943a9805d0796 0x71c1b085a1064a 0xfc34983ad0dea 0x11e450589670da2))) (q (q (w 0x2fc3958c0513d2 0xb1c4fc802d0c0a 0x154c60b8a0d1aae 0x284400f81b30052) (w 0x7c6ab86e6803f 0x103c2e48b251422 0x1b541ce401f9422 0x1dc450440298146)) (q (w 0x39b2016c9b5003e 0x5bc477403f98ea 0x18bc0ca405d8ae6 0x84c505805d031e) (w 0x129c28d8dd7024a 0x95c14b86630f46 0x284c6e282cb1c8a 0x5a446a8ba90ed2)))))) (q (q (q (q (q (w 0x305c506802d02ee 0x17600f8a091422 0xc042f6866702f9 0x1744b38c17141a) (w 0x35440b788ef1422 0x3542051c01f1412 0x28a072c8d502ee 0x85c07240a386de)) (q (w 0x124c2658879105e 0x4743158a0b075a 0x146c6eb8b090242 0x283456d8729180e) (w 0x259c00f8a09182e 0x28c4ce871500ba 0x2b6a02eca131422 0x1da402e40a38832))) (q (q (w 0xb200fc01f1412 0x7e00f891102d2 0xe6419680230621 0x2a746dc40238542) (w 0x176045801e805b 0xb62072c2b10599 0x37407b411595c2 0x476020808a81ef)) (q (w 0x152c2f2848d11a1 0xcdc4d541418666 0x195c09d414991ce 0x11a425580b48277) (w 0x5042f284cf02fb 0x121c05a413b8276 0x197c553843708d6 0x133c36f854b0786)))) (q (q (q (w 0x5042f28333091a 0x656020801e816b 0x2d409d41b3823a 0x2d40be85a4816b) (w 0x2d62f284cf0282 0xe8209dcadd1439 0x50621d843100e6 0xe9421b807b0645)) (q (w 0x179419983a115f6 0x2d41c483c30ade 0x15a0bec6570a96 0x152c05a856f1b8a) (w 0x162409d83c30cae 0x33c234817d0022 0x195c0a084ab096e 0x17942a580b50712))) (q (q (w 0x7c202bc3330786 0x442c4876d0ece 0x136420485eb00e6 0x50425580cf08d2) (w 0xccc2f283890cae 0xf0c2a580b500ae 0x167403d85fe80af 0xe8422a83a5086e)) (q (w 0x50423484b700ae 0x3dc06783890cae 0x17942a580b50ade 0x97a02bc3c30666) (w 0x4f205ac0110956 0x284205ac0b50966 0xd2427d40cf8502 0x4f634084fa81ef))))) (q (q (q (q (w 0x11720a0c8910aed 0xdfc202417d8a76 0x74638985390972 0x143c2ef83710479) (w 0x11d420141f18db6 0x1dac0004217884e 0x305c22881d08443 0x2dfc021801283a3)) (q (w 0x8f63ca82b68087 0x2aaa12bc59115f9 0xf3212fc35315ce 0xdbc53e4269839a) (w 0xa966048a2684ff 0x288a16cc5b312c1 0x7c20e2c9f1038a 0x1b6c36885b707a2))) (q (q (w 0xc0615884f083e3 0x144a191c1a905a5 0x18c5a24331831e 0x15d2031c2d50532) (w 0x2a741d6857f06be 0x47422f43339486 0x18bc01f8842823b 0xfe37a8db9075a)) (q (w 0x13f44fa8b091571 0x21f43ad435f821a 0x290c196833286d3 0x8da1b8c3ad0dea) (w 0x18bc0ad42378c96 0x266c281899c82b7 0x11442cd437f933e 0x1c7c00f4393888e)))) (q (q (q (w 0xe9604988a4873b 0x2e821abc357003d 0x53c1cf850707ea 0x15c28081f30b16) (w 0x14d42b881890bb2 0xfa46e641f3899a 0x16bc0bd858d1bee 0x38c6918005006e)) (q (w 0x7cc2b884cd0a6a 0x186c2dd41f386ae 0x16bc1cf8347067a 0x5a42b885c50312) (w 0xfa42ce418981c6 0x29fc5d0855d0b9a 0x49c0b7817b009e 0x11b429a80e3021a))) (q (q (w 0x7ca027c5c50ae2 0x15c40278189079e 0x35846e6418986ae 0xcf616981f387d2) (w 0xcf21dbcd6118fd 0x358450e43c381be 0x285c1f982bc8797 0xe4c33d89d90f8e)) (q (w 0x14844f585a30eaa 0x1ff45238a431146 0x1b7441f830505c2 0xb342e68a1d053e) (w 0xedc08383e91ac2 0xf0c0c781a90612 0x5a4489836f0e12 0x43c4cf80ed02de))))))) (q (q (q (q (q (q (w 0x285437a80df024e 0x59421942bd93f6 0xf3610983088787 0x37c15e81b50679) (w 0xaf40f9856a857b 0x15fc56485f883e7 0xeb44a488a51486 0x6d41848a15107e)) (q (w 0xb4c19186dd031e 0x37c1f485db059a 0x150450e84fb0dd6 0x27ec0f9851b1512) (w 0x6d60bd818906ae 0x13c40f9c767020d 0x5ec42f80d10562 0xd5c0bd83cb036a))) (q (q (w 0x94e1298550836b 0x2b4464189d91c3d 0x1d8416b80a0857b 0x28620d84170a42) (w 0x21fc45286130c2e 0x178c1d687b71052 0xfec15e8a150666 0x14ac37e86eb07b6)) (q (w 0x3c242da42bd8c66 0xb5e28882630922 0x267c1ff82bd142d 0xd6416b80590322) (w 0x27ec00782e3072a 0x16650e89eb07d2 0x41c02c83f505ad 0x2ca46b0810d076e)))) (q (q (q (w 0x235c53e8169070a 0x1194290405982ee 0x6463198703060a 0x6241ab80590369) (w 0x205c050837a80b3 0x1ef459a882f114a 0x21ec43888791486 0x169c50a83ad1cda)) (q (w 0xd6437581910612 0x1262050c703031e 0x17dc371839313b2 0xe1459484fb09e2) (w 0x6461c785cd02d2 0x71c15ec5f50a41 0xc8e184830500d6 0x27ec05083db0321))) (q (q (w 0xb4c0bb88d714fa 0x1b7c1fe40a1871e 0x5741398499013e 0x5761ff810d00b6) (w 0xc24182806b0579 0x5740c8c1bf03ba 0x235c0b480a1142e 0xb4c0c785cd02ee)) (q (w 0x358450e8703071e 0xd450a40a193f6 0x18fc31c8a170612 0x176c27d40358c66) (w 0x28741c780350142 0x146c0da81891ac2 0x48454483570a7e 0xc22050c059024a))))) (q (q (q (q (w 0x290c452894915c2 0x18cc37583ad1cda 0xc8a0aec2d3031e 0x63c0ae8a150356) (w 0x576319870305a6 0x574139c3e903e5 0x267c0bb88d7142e 0x358450e810d0b02)) (q (w 0xaf637082cc82bb 0xff43148277013d 0x63c15e819100b6 0x235c0b4827305a6) (w 0xd6a04fc70302ee 0x18fc01a8309171e 0x57438b83ff013e 0x4940508581133e))) (q (q (w 0x146c29f8a890242 0x2874086800f00b2 0x6d40c489fb1ac2 0x6ac184403586ae) (w 0xd60bd803480b3 0x27e06882b1059d 0x14fc0368cef0865 0x135a050c10d0206)) (q (w 0x48416b41258642 0xfa42c18161021e 0xd20aec71b01e2 0x34418041898eda) (w 0x14d402782648323 0x2b8c6a1404f81c6 0x41459385ef0352 0xdb429f807b0cca)))) (q (q (q (w 0x1cfc6fa41058812 0x48408b86d10db6 0x3c404a85f70b6a 0x1964268821281e3) (w 0xc6a090c5c70356 0x2fc1088a2f03ae 0xccc6dc862b0c5e 0x129c2e88863153a)) (q (w 0x247437a88dd0b52 0x14a4268856702ee 0x6440788095144e 0x41c09089f507d2) (w 0x254c3b48297020a 0xd5c05c8d61140a 0x2560c480350b92 0x129c1d6857f1a7d))) (q (q (w 0x3502078c63d0a52 0xf6c17381059a66 0x49c14f82bf01da 0x142431885e3038e) (w 0xbb451780df00f2 0x27d4584835f0a86 0xe0c45a827501e2 0xc242f580ad0b42)) (q (w 0xe541ac8a050322 0x27640bb88dd0ace 0x16a404a82eb0726 0x5744d48709123a) (w 0x254c171816f02d2 0x1da408383e9009e 0x6241ab80350b92 0xe0c2348c98815b)))))) (q (q (q (q (q (w 0x289c3408d251d36 0xbac0b4815d015a 0xb8c0b7804f072a 0xd5c3b4810707d2) (w 0x254c04a80350b92 0x34407240358312 0x2560878578809f 0x2b6081810d15f5)) (q (w 0xd61ab8d610069 0xd2072c28b1d85 0x10401a40f18502 0x2f8c2a683b48243) (w 0x25e04b86e30b9a 0x31fa0aec3671429 0x10408341898ed2 0x6d601a81890323))) (q (q (w 0x1da45908155133d 0x1cac28d8041020e 0xe140da80a3012e 0x62204bc5cd006a) (w 0xd40c880971c2e 0x1da4083409782f6 0x25a0c4c3e90147 0x15c4f5419184e6)) (q (w 0x64476441b593f6 0x5ec04b83e9020e 0x2e605c82c68427 0x6b40ae85fd0611) (w 0x147c1b780f908fe 0x244c50b857d0982 0x1da44cf88f113f6 0x305c1658e170172)))) (q (q (q (w 0xd1c01a81690426 0x5ec04b83e9020e 0x741f8804482bb 0x6b64a180030c56) (w 0xae450a847f0595 0x165c076810110be 0x285c0d68a1d069e 0xd6c75e857d03c2)) (q (w 0xd44a188f113f6 0xfa40838345068e 0x5760ae82ad012e 0x2e40ae8189012d) (w 0x28740c880f1012f 0x25e0bd8191012e 0x5ec20482cb1d91 0x27ea05cc0350002))) (q (q (w 0x38c01a8acf081a 0x102404b82cb02f6 0x43b380b881e3 0x28a05cc03501e2) (w 0x5ec4fd80f18242 0x1fea090c09701c6 0x57600086f109c2 0x1afc0c4c7c90305)) (q (w 0x5744788485107a 0x25c07180db017e 0x36400086f10982 0xf840bd80b90242) (w 0x2c9a06cc0350596 0x2a464080710356 0x27d440f80030c56 0x25c06880df006a))))) (q (q (q (q (w 0x36409080b90c1a 0x3c41f38a1c8007 0x5ec09080d90006 0x184401a4003806a) (w 0x1c603883088153 0x2a40bd83671439 0x1040f940a9806a 0x38c05480d7006a)) (q (w 0x5b2054c003012e 0x1afc43989a303f6 0x2e44f78485107a 0x41c4ff86f1017e) (w 0x1c7c27e80e30c16 0x36c0548c1711ea 0x2e601a8003012e 0x13f4071860b0145))) (q (q (w 0x285c01a80970e3e 0x2a460b80030172 0xc240c082908007 0x21cc47340358542) (w 0x355c26580c4812f 0x60c4258a4318ce 0x305c4d184c10b62 0x58c48240a38a3e)) (q (w 0x316c00189990146 0x25e2a9809715b6 0x25c051c4090595 0x25c0b788f0812f) (w 0x13040c440978ed2 0x211418440a98a3e 0x285c62d8d5701fa 0x121441e86bf0152)))) (q (q (q (w 0x1be460b82cb0a3e 0x25c00180cb0982 0xd9c0aa40978ed2 0x147c1654097812e) (w 0x2cd41884097812e 0xf439a8871019a 0x358400f40a98996 0x25e38f80970173)) (q (w 0x25c38f80010171 0xd40b48b7c812f 0x28c4fb85231c8a 0x2242a68e4f1356) (w 0x305c00184151462 0xd638f8d61003e 0x28e38f8d610329 0x355c0ea4035806a))) (q (q (w 0x18a062c097006a 0xcac3ea81c10512 0x221c079806900d6 0x14471f82350762) (w 0x18bc38682a107c2 0x1bc33e8197038e 0x1a638f80b880c7 0xc24031c18100c5)) (q (w 0xd40018385018a 0x266c38f80d71402 0x25c03482cb05f2 0x195462d81d480d3) (w 0x25c01a806913fa 0x25e3b4803480d3 0x305c0bd8769142d 0xec450a40b9806a)))))))) (q (q (q (q (q (q (w 0xc0bd80c5933e 0x39141848adb012e 0xf845dd86550a9a 0x1c7c0348af3003e) (w 0x18a04bc2cb0172 0xcdc0a488f311ee 0xc2400f8655012e 0x39140b78af31776)) (q (w 0x1c7c001838515b6 0x1a42a680350e86 0x26aa01ac0b90596 0x18e4cf8773112a) (w 0xe445a686850d61 0x18c1778ebd06ee 0x28ea031c17b0012 0xbbc3b4837716da))) (q (q (w 0xf5403189a9143a 0x276425e856309e6 0x37c42488ae30b86 0xd46fe82231742) (w 0x89c086817b02ee 0x18e0b483b30012 0x19942c481850169 0x6f40724069814e)) (q (w 0x26a204bc003043a 0x5ec031871b1dca 0x1d241134063806a 0xc5c03140b590aa) (w 0x3ba2031c3b3016a 0x22542e140b5806a 0x123c05a8a3b0173 0x2d601a817b02d2)))) (q (q (q (w 0x5a402d84970171 0x5ec50e87691476 0xf52066c035021a 0x29206bc4f31ade) (w 0x1744209878100fe 0x21a41738617015e 0x200c3ce8b35112e 0x1c3443d887110f2)) (q (w 0x3bc70240a5894e 0x9415d812d0f0a 0x2942f885f306ba 0x1f6c3cf87e9050e) (w 0x1c3415083350686 0x29631785e30dee 0x185c2f8840b0ba1 0x1eb459a8c5f10c6))) (q (q (w 0x18bc2f187ab0f5e 0x20e439c80a4815f 0x129c057836f0436 0x66c2f883ab0e1a) (w 0x178c37b862f0be6 0x55c0968bb281b3 0x221c07787bd0f02 0x1a5c04887df1882)) (q (w 0x17cc01283ab01b2 0x1bdc1b7870d0be2 0x86a012c62f0bc6 0x1f7c34b875d014a) (w 0x2bc0128871166a 0xe0c37b862f061e 0x7b40988ae1144e 0x19ec3a888b503ce))))) (q (q (q (q (w 0x28cc16a89cd070a 0x24741b78a2f0e1a 0x27d425387691476 0x159c0df80350006) (w 0x11dc24480d70676 0x1da451d80cd0172 0x167c05a82630922 0x2fc01d800f00c6)) (q (w 0xc5c0b788f9024e 0x23740bd8a1d02d2 0x960868177006a 0x35a01dc20f0611) (w 0xb94279875308de 0x387c6ff87691476 0x5ec01a8a1d004a 0x13ec7088752804b))) (q (q (w 0x13cc0128e1f02f6 0x2be3b68024814b 0x220c30b840b19c9 0x1ff43ff85e31486) (w 0x1a045bf8233142a 0x16c19d81bf0cf6 0xfec24b84890da2 0xdbc44a85c31be2)) (q (w 0x27ac53e863309fe 0xc5c0078169142e 0x1bb4381810d02f6 0x94057800305fe) (w 0x1624008405b80c6 0x29427d80af8b2a 0x5ec012805b1bfe 0x16e04b8068804b)))) (q (q (q (w 0x13ec1b780bb0612 0x3c50b8a7d142a 0x1db4001805702f6 0x3c1d98ae304c6) (w 0x49a034c10d024e 0x1da451d805700b6 0x434007817b143a 0x19c184400f806a)) (q (w 0x2474513836f001e 0x15c03488f9145e 0xc18b816f004a 0x3e0318169006a) (w 0xdac3e884eb1719 0x1d0c23087f506ca 0x16741f183990fc2 0x2fe427980bf01ba))) (q (q (w 0x65c31682ff0542 0x199418481c700de 0xe842248455086e 0x494004885d073e) (w 0xecc007881d11fe 0x13f40018057029e 0x492012c53f02d2 0x16e29f84fd070e)) (q (w 0x1ad43aa87411655 0x221c11e81b480cf 0xc2400d83eb142a 0xbfc37689eb0d76) (w 0x31c11c4069933e 0x314233868100ca 0x1456f85690612 0xc940348409080a)))))) (q (q (q (q (q (w 0x23c419f8b2b07d2 0x1a7c1388693069a 0x250c43e869d142e 0x10a45ab406587b6) (w 0x1144f586811c4e 0x9c40328633003a 0x250c43e869d142e 0x101408982ee803b)) (q (w 0xd2400e80270812 0x1a7434f827504e2 0x3a1a032c94310fa 0x1584246843515ee) (w 0x1a632589430dbe 0x25e2df85bd1d0d 0x2ce2052c295049d 0xb6a05ac4b70cae))) (q (q (w 0x217a05cc5c313b2 0x241cf40c58eda 0x336020883a818f 0x332062c17b0189) (w 0x113c062896115e6 0x20dc004844908aa 0x3363ba8afa818b 0x33206bc041106d)) (q (w 0x20cc276885f15e6 0x20ec41b80c7018a 0x5ec17b40c581ae 0x3363328308818f) (w 0x31e3b680c710bd 0x8bc0638d6112c1 0x112441b8455018a 0xe72062c009089e)))) (q (q (q (w 0x14fc28e40d78082 0x36e244862081b3 0xa04bc5b9012d 0x61c15740dd9a2e) (w 0x4e381801281cb 0x1132078c3970975 0xbf42e540f3888e 0x44e17d821481fb)) (q (w 0xaca090c54b0711 0x1be415b412583ee 0x10e38180428263 0x13e20a4c2fd09dd) (w 0x147c293415585fa 0x576381823282af 0x6a0b1c2fd0535 0xbec1dc401b8c62))) (q (q (w 0x8e17e802282db 0x5020c0c423042d 0x1c140e541418ea2 0x56c3a28e528307) (w 0x1d42f1870b08fe 0x220c41687f90612 0x10242f581c5109e 0x212c5218e6d02ae)) (q (w 0x18bc260851f1c6a 0x1d61d680010de2 0xc220abc6630611 0xa5c18441858526) (w 0x62632c8308830f 0xc220c8c64d0611 0x8141844195851a 0x1ee03d83088357))))) (q (q (q (q (w 0xc2203bc0770611 0x74c18441a98352 0x7160eb8308835b 0xc220e5c1dd0611) (w 0x81c18441d383b6 0x75e101830883ab 0xc220ecc1d90611 0x82418441db8416)) (q (w 0x786108830883bb 0x6e20f3c1ed03d1 0x7b40db41b983da 0x6ee0f681ba836f) (w 0xdc20f4c1ed0539 0x1ec21b41ed8c5e 0x15c4d941f38a7e 0x10da0fbc9b91362))) (q (q (w 0x137a0fdc07b019a 0x6be2f181af166e 0x316a101c36f0025 0x1dac062420582ae) (w 0x31c57d80351066 0x31e0ab872e818b 0x3b4a103c4b70c31 0xd44dd42098e36)) (q (w 0x654116420b982e 0xe14687420f830a 0x27d458484828423 0x114422384fd12a6) (w 0x1ec06684388427 0x85e2db82d8842b 0x243a111c5390961 0x6da113c9f90b72)))) (q (q (q (w 0x182423a82470062 0x3a018c4b50d06 0x134254422f80e2 0x2346e184f500c6) (w 0x267c38d810f1be2 0x312031c4cd02f6 0x80c4cf423381a6 0x712101c0ed021e)) (q (w 0x2ac053832501fa 0x1a4c055c5430c3e 0x1dbc3b284fb136e 0xfcc38b89430dfa) (w 0x1c5c05542358c96 0xda2055c64b07e6 0x26dc055869d0d46 0x287c055c9430ede))) (q (w 0x1fc446082350e66 0x200c2cf89d906de 0x143c50a899f0ffa 0x134c1e3810f0406) (w 0x12ac0b284370506 0x14fc0a9831500f2 0x8d632583f30e2e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8322211925),(1,1581108),(4,163),(5,119860593524869),(6,614076594583946446002062794783),(7,534855084593347402508578906244),(8,119860593524871),(9,11437526295343385714710),(10,119860593524883),(11,954878033323925636),(13,287233222680575850134834159657),(14,42041683437065122646802528441948119136),(15,14362280022),(16,89464347826474012186419205),(17,7261984144513478249273217291558953),(18,4361245490717866703300932697792567),(19,1139516820878729288),(20,616568799330636213230876393524),(22,126034243374027727887212564),(23,1031444175261311109),(24,567044850603538130252585148457),(26,2040001),(28,1139534415481471191),(29,1044926384022028328),(30,31133566480215799031472148),(31,255046177048816334215395442708),(32,2072663),(33,93696215411453565665189895),(34,8486529217774857560160),(35,127007486189744),(36,15099961385),(38,972895729294057607),(39,12617670708),(40,108202661339699891323461673),(41,136349978919008),(42,1121513418089037878),(43,15369674953),(44,125905154768936),(45,8523364146483743998084),(46,1753174),(48,8560262141533687955592),(49,76472528052456168652275766),(50,5132041435188613604346011772199008),(51,76473265998777561921323170),(52,40878446661669149811897687528074002528),(54,67103352950434544265363508),(55,3984960646211910934569),(56,9195020328),(58,3800484190580992712726),(59,9195003944),(61,13490004008),(66,1139531663682060340),(68,138555176222816),(69,14362288214),(70,1139532216055480416),(73,1032469801304868081667202785300),(74,1108003718115483700),(75,1004420928095117408),(77,1013431976379072695),(78,1139514613868953628),(79,11007057972),(80,4503227309099122650508594013863988),(81,2072825),(82,8707732500884695056524),(83,1139531664957227170),(84,31133566480225694770438185),(85,28136727877345625180739945376799799770443101429813),(86,1117010915222388856),(87,1139532216055480455),(88,1139547607807819828),(89,139103523487844),(90,1139541562978214089),(91,139102986444973),(92,9335061430222936572062),(93,626473221542612510257459929129),(98,9798992004),(99,16711876648),(100,139103724937380),(102,15638011944),(103,136353804124257),(104,10000425012),(106,9076662876008936013876),(107,16980582614),(108,118211393167519),(109,1117015317967151224),(110,106109315227669),(111,10000310324),(113,14295408692),(114,1139536613296578748),(115,1139541561568633005),(116,1139533865390080096),(117,954848892909838389),(120,1139537714687377601),(121,1040457422635442381),(123,123159664599136),(125,51177732271744540592822693277680771078),(126,11363649245956488470569),(127,8486470664937690030214),(130,93997819861729392307134505),(131,16912449588),(133,100615448461398),(137,11363577191111229612061),(138,74357424277872794943283362),(140,1121520014487781430),(142,139104865665236),(143,1044961022799651021),(144,117112082866309),(145,8486529200182671515712),(146,9076667379610174193814),(148,105015575683230),(151,614073270037942501373718536214),(152,93090424327065744735379485),(154,13171245515396144726036),(157,138555109933176),(158,130307497656441),(160,626467785730337810705343070260),(164,257522661737839316826474324009),(165,139102448975956),(167,123709488275657),(168,9335047902374241239068),(170,31133566480221296723927081),(171,16712015912),(173,13134568225872584286281),(174,299612924825278217823925477414),(176,9076694401207132921908),(177,257522057164172480027539349524),(178,119860794826885),(179,139102986395700),(182,287227781186231017645824933917),(186,1139537164662710374),(190,1013431976379170999),(191,1040449725517078711),(192,4787225613019065034864830427971724),(193,8620910540315676669257053832101935),(194,11879686184),(195,12953460776),(196,15638241320),(197,59489605733910268203474826212166672452),(198,76472860120872193237770402),(200,15638257704),(202,11879702568),(206,250090487439953623464771133460),(207,1139531663682060445),(208,28317776298905680239081928889019472716925268705284),(209,16913006713),(210,117111478468741),(211,9335097462319430082761),(212,90718635196456),(213,128104984272936),(214,100617059360808),(215,257522661737848336671320621092),(216,9335083923479846879284),(217,2072790),(218,1031447466413293640),(219,774709854475821097),(220,1026915284114505769),(221,1026911433608568873),(222,1026915284114505781),(224,8782575543664582236356120462827556),(225,7084410015748688412725),(226,127005338427432),(228,127008962699471),(229,127004801294376),(231,9335097462319832858797),(232,1121520016971981000),(233,127005875298344),(234,128104178720808),(235,128104313167912),(236,100616522227752),(237,1044931881714614312),(238,792724804889280552),(239,2150098843603716459575852614696964),(240,1044931881714384936),(241,138555175993409),(242,589330793846625478553500041268),(243,1035923583015108649),(244,7084346957107567919145),(245,1035927981531652230),(246,8458391259205938975283804702842921),(247,1032478867289171909012273487901),(248,621513909916163516803092963528),(249,8560257634635324358696),(250,123709353992325),(251,864746109674258496),(253,972888033719779368),(256,2109551357672841624860280198823953),(257,767590532135614251436977070111),(258,16711950376),(259,8560329705424642711688),(260,118209782366374),(261,16710942784),(262,309511609399492896150295822365),(263,102266460979240),(264,16643792961),(265,74961592138863465278144584),(266,972891882211819560),(267,9150598493086072537208),(268,1062963875161890992),(269,386578382959305066761281567924922548912145),(271,76473007717344430653481012),(272,5839167553),(273,1121520017039089871),(274,1121519466880434272),(275,8302039252440206442526),(276,118210252169382),(277,113643491678315167663718441),(278,102266259734690),(279,534855084593347402508511772712),(280,71939609662750368669941926),(281,117107988676740),(282,4685791280568314712744196571570207),(283,8781690634309627207881),(285,136904567431383),(287,127558785278117),(288,1044949475578585250),(289,6247232240250835160568904196268059),(293,2109551357672767819861340178341905),(294,574474001996506921287833665669),(297,294039692322463433646375140678487245906052),(298,1013428127551504567),(299,139103322087612),(300,10551960974367977103386),(301,1044962121573064870),(302,849258302821425414186044153894),(303,36573843362456871457030164),(304,16644751446),(305,1130522268155822230),(308,4649863282526246500604122436533447690750844948),(316,76473265944738765915865238),(318,122060220833975),(319,106109315047479),(321,609134207144267341509550129302),(324,32038895664264827462058000),(332,1491011),(337,76473265890690621108625570),(338,1026944424527986788),(339,1878034033922203674),(340,51509978423460749717120252819319996420),(341,93393873465262491872837670),(342,12282388532),(344,12013690932),(348,125906363392052),(351,999917878962077875),(352,1121517267924459716),(356,103914923008052),(357,16711688264),(359,97867541938228),(360,1121520015695740980),(361,103365100077108),(366,11437260579666835849238),(370,9335169515514951745656),(376,99136381775375726545518600),(380,136903426236500),(390,139101979516989),(393,12952797212),(394,8523368657784785150085),(395,1040450275608510599),(396,12839492374438441811996),(403,1139534415213011077),(406,13134545706772720951337),(408,1139536612960993317),(412,1052338497703708889209842769924),(413,76473782525626025237815458),(416,139100906020916),(417,14905446626656480772125),(420,139103255052384),(424,139100905775156),(425,13872496536165005320245),(426,7084401006900166230069),(435,6510272597),(441,972895730905170079),(442,123709488152735),(444,2089306092919866334079714331009055),(446,1026935627428962436),(447,7896161326732369723446),(448,136347764326487),(451,127008023060627),(452,972894631594893445),(453,767558491468895913001538101270),(457,1008927826794635420),(460,93091014604860055328464916),(461,32039670540121858879045636),(462,16711860310),(465,881482829618542753614930550825),(466,933434598162037659675272847380),(473,118211795378312),(477,9076784491345179041942),(478,562197980131808863023061021624809118048294),(479,1076479072627450006),(480,68010047270111171421732997),(481,65894427067769522454855813),(486,1044931881580167208),(489,1031444175731146949),(490,1026932878649892996),(491,1026937276696404133),(492,1026937276964839556),(494,11363739317949035880468),(503,1108004270018969747),(507,1117003218305491064),(512,215421516141055859897210675204),(515,8449622214436684669076),(519,16711983329),(520,127008962355252),(522,138552828133500),(526,136904567357655),(527,1035932929870848134),(534,125907840344240),(538,1108012517094449353),(542,123159664631894),(543,8707908164361785835694),(544,309520072470598066507396587561),(545,1139536612759576738),(546,15053020595190753755202),(549,127008962617540),(553,1139536614907257008),(555,972894627567829125),(556,1108007568553976006),(562,933438225492831272879184601129),(569,136354475212865),(573,1040453574143418566),(574,7261870192367526728186649626689543),(576,138553499058240),(581,70126220901794977823129734),(582,950370033166598281),(584,123160269267102),(585,1107986123714625588),(589,8781663611061588770958),(590,9335178503470135394356),(591,118209782268051),(592,972894631594369157),(593,990910679572619397),(594,67706782432692284393324608),(596,1008923424519667808),(599,8523395679932775022742),(600,1013430876934693071),(611,8117526774611486638166),(612,959380530956247174),(621,9335092958719869878472),(625,12544200349672429617172),(627,519971729775709069431165598762729023684652),(630,1139534415213011140),(637,16913268857),(642,9150598488138068787264),(643,1008924524165496928),(645,1139534415213011132),(648,999917878962077846),(651,1013428127551529110),(656,113643491687322916473086008),(658,93091014604860055328366597),(662,12544240881519320178708),(664,1040453574143418569),(670,136904567349449),(679,8523265057398753345686),(682,1139534415682797773),(683,9076667379610442629270),(684,36573806527533662142373929),(685,1040449725718405255),(690,99139259480963673385107464),(699,1139514621251829812),(701,124807187562548),(706,51512088066452581575586299112174583863),(713,1139542110049198132),(716,113643491687314119574593577),(726,8191327264456335212694),(730,1139548159443738676),(733,118207835955252),(736,1139534415213010996),(742,135802303709236),(743,139102986281012),(747,1121523864859607092),(750,127008694149255),(756,864795044049289269),(758,11437445230550093045801),(765,139104932864213),(775,9150287688079015387221),(778,9150454321265228095573),(781,995397782834741403),(819,93997782959210404992327709),(820,9150634525732254580777),(822,1071986468653228208),(823,1139536614974365892),(824,129757942767783),(826,136904297742400),(840,1135037413527748780),(848,131407076245678),(862,933434598162037657476048125972),(912,139102985756733),(922,10957829906074121445417),(943,138555109081153),(959,1116998272918429737),(960,1787965337157812228),(962,1823994134176776196),(963,1842008532686258180),(965,626468995062089370050976153762),(968,3514653),(970,3547445),(977,1139547610292060360),(985,3547421),(986,3383583),(989,3514655),(990,3547423),(1000,3481897),(1002,3547433),(1005,1783483730447679532),(1008,36572293687334791633207316),(1016,3416373),(1017,160950945671164982053652693012),(1025,3547447),(1026,139101979844796),(1027,3318109),(1035,13208413748962578186278),(1036,31133566511758590756855849),(1042,389300641935207681905832873525591345864708),(1047,3514697),(1049,864771401797632064),(1064,136352394838112),(1071,1008886589873487968),(1081,16711950519),(1086,1139516821281816738),(1089,3481959),(1098,1139531116745236680),(1113,1032473428561865710277509947433),(1114,106115489980583),(1115,3383679),(1136,954875284611965093),(1156,129757943029936),(1168,1139538264174731440),(1170,1040449725517078678),(1178,1139534415213011092),(1184,13208413752811003355174),(1200,1117012568181407864),(1214,125909182521477),(1254,67),(1259,113945538413550667857018900),(1260,1008928926910234782),(1308,15100018716),(1313,3416421),(1315,3383607),(1318,9335115471769868869780),(1329,139104798736604),(1339,2352987313126665153439487945244684),(1342,12952797214),(1349,123151745286174),(1351,6442975262),(1353,2548021),(1354,136904768684247),(1357,13245311748956566044734),(1358,3416405),(1367,968378385771675798),(1368,8523368657784919367830),(1370,1108009217821393055),(1373,116561118240852),(1384,139103590645948),(1385,139104060145843),(1389,16711876791),(1390,138555109081185),(1393,7933005284632488460420),(1401,16711868629),(1403,8560262140434176327816),(1404,564566552341255224669725327508),(1405,1116972980930379896),(1419,3514709),(1423,123709285892160),(1428,10536878144),(1429,106115355779234),(1432,1031448024156020871),(1434,3383655),(1436,1139541563179573456),(1438,107900983300638041969311782),(1442,1819512527466643500),(1443,123158188204128),(1450,1116992766971650089),(1461,59489240650539215899052608955766726694),(1465,93091568025198314727579684),(1478,732891939054749636707565772838),(1480,102762273731957281459183645),(1482,8412616123095850721344),(1485,136904768676053),(1488,9076770979996407218326),(1500,2353014560199572512209739983388680),(1514,11437373169657520111647),(1518,8523260544995784310824),(1521,136905708339413),(1532,972895731307806868),(1538,16711950537),(1540,16711950551),(1543,2150128559605231334346751075393563),(1547,2040039),(1548,105565935476894),(1552,972895730301067411),(1554,1035941177416278183),(1558,972895730301067430),(1569,74356280534697629862477956),(1573,103367511454560235886788630),(1576,389300641935232441916208542080267184160785),(1601,139105000005820),(1608,1013430876867518665),(1616,136352327770232),(1628,981897982156210240),(1630,9076843046387410395302),(1637,8523395679932775022793),(1639,119311306784854),(1655,108312969494662),(1663,623989487689483388551901184148),(1669,102762974726249779869425732),(1671,16644571233),(1673,255046176052530008154142220296),(1678,8523368657784785150088),(1680,1117012568382709880),(1681,68916741670855888258367620),(1682,139103590383803),(1689,2941239),(1691,1121517267924459668),(1696,108202698242201285109932073),(1697,574473094970082794893887996036),(1698,8560262142083443769477),(1699,574473094970082798742581878982),(1701,8191327264457543311495),(1702,69823657410009289765077124),(1703,16711868617),(1706,1067478469435760772),(1708,93695551342177711003418671),(1712,2040023),(1713,16711852233),(1716,1062963875161702575),(1719,139105000005852),(1726,9076770962401871954055),(1729,37480722203628425615786021),(1734,14905446628856040955950),(1736,1035927981732978822),(1744,139104060407987),(1756,102762421346446116274118676),(1757,933433389125461019410175533076),(1761,990910679573217413),(1769,1013431976714756297),(1784,9076770979996205965462),(1790,9076798002144061571207),(1791,999917878962151559),(1792,16712007895),(1794,2393557084698699248605933741490198),(1796,136904768757975),(1797,1139538264443338916),(1799,16711983320),(1817,1013428677844263047),(1825,16711983287),(1831,16711852215),(1844,1040435979809603750),(1846,107598678058758090038738980),(1859,1008926177124515936),(1861,1139541563179376841),(1866,999917878961954963),(1869,76473265962750964663812252),(1878,118211661512887),(1879,4503229787095005882048728666259588),(1886,869299743725289634),(1920,1062977069167222960),(1924,8265145769249046364316),(1932,15033958525),(1942,9335169517714511872120),(1951,136352394838046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676426 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x141c49280691a99 0x1c5c1f98387046a 0x94a034c53f1286 0xa0c42f848d0956) (w 0x250c1f78ba10a2a 0x26da11ac5070a7e 0x7ec1ec876f001e 0x28543b38a1f0176)) (q (w 0x141c1318069142e 0x267c1b786d50a7e 0x54c24882350e36 0x35bc27d423580e6) (w 0x141c288826313b2 0x8540fd84ab078e 0x23c20fdc53f02a6 0x1294192834d0262))) (q (q (w 0x13ec3b3876f136e 0x7ec2f687fd0fe2 0x285c20482ff06de 0x15c4fd85eb00d2) (w 0xa0c246806083f7 0x1c6c0878c210a2a 0x54c32b81fb133e 0x115a030c53f1286)) (q (w 0xf3c5fc41fb80ee 0x102401384fa8473 0x8f64db8035143a 0x1334002804d001d) (w 0x1364ec84f4801f 0x37c400784a902d2 0x14ac4fd84cd04fa 0x1c6c087823d13d6)))) (q (q (q (w 0x26dc01a8a1d0a36 0x141c0268eae847b 0x12a4266851b1286 0x91e04684fa809b) (w 0x27ec28d804d0946 0xd450e89eb0a56 0x146c250404d936e 0x287429589fb099a)) (q (w 0x186a127c9b7006a 0x348c05e8c83063a 0x1b4436b84f519fe 0x141c42f816f1be2) (w 0x13340268451049e 0x14ac4fd84a902d2 0x26dc01a8a1d13d6 0x1d844a0404d8a36))) (q (q (w 0x7740cd81bf104a 0x285c1d18e6d030e 0x28543768a1913a2 0x23c0cd80fa817b) (w 0x167c0ac88250122 0x2f438b83f908b2 0xf3c6778a150c72 0xc50c89d1074e)) (q (w 0x641b78035143a 0x267c27b83b3018a 0xc4c07684cd047a 0x290c3f8817711ae) (w 0x1eec3ff88830ffa 0xc09382031002 0x27ec25481691226 0x26dc01a8a1d0a56))))) (q (q (q (q (w 0x91c27a408f8a36 0x133428d804d011e 0x27ac29589fb0952 0x1364db8035143a) (w 0x298a047c2031225 0x13346fe8dff015e 0x170c24a866c8123 0x24634084430122)) (q (w 0x2be00284cd045d 0x285427d88950121 0x290c3e888830046 0x17b43fe87ff0fe2) (w 0x2a2c0a9836f015e 0x13340268317142e 0x250c4f5852b13f6 0xc11e899f0a36))) (q (q (w 0x1364db8035143a 0x2874001823514f9 0x144400289b7006a 0x146c086804d07ea) (w 0x244c57b8096817b 0x287400180610cae 0x144403989b7006a 0x146c086804d07ea)) (q (w 0xeec0b24073817a 0x244c0628d450212 0xe1c1f987170c96 0x2874001851b00d2) (w 0x1cc02689b7006a 0x5240c383cc80d3 0x28540228a7d06de 0xf141e38cef13f6)))) (q (q (q (w 0x146c0038079086e 0x26dc01a8a1d0006 0x1cc026823d133e 0x350a003c069142e) (w 0x287c05d807b004a 0xdbc0308a150ece 0x2874001823d133e 0x285c02689b7006a)) (q (w 0x141c26a826300d2 0x146c039800710be 0x8419c4007951e 0xdbc2f687e10ffe) (w 0x28540cb873514fa 0x18ac0668657038e 0xc11e899f05fe 0x1344db8035143a))) (q (q (w 0x17b2010c069142e 0x34cc40b4025820a 0x61c0f081bf05be 0xbfc31685e3004a) (w 0x1f82030c0030542 0xf340df818f01ba 0x2874001818703c2 0x743554073806a)) (q (w 0x39434083c7002e 0x942f084fb0cde 0x15c0da80730c6a 0x267c37e8061142a) (w 0xd450e8003047a 0x285c0268409136e 0x8400383db00d2 0x13ec3378a14802f)))))) (q (q (q (q (q (w 0x18d401285e10bc6 0x267c00b807b084a 0xd450e8003047a 0x1a450b804d136e) (w 0x1e010800707b6 0x267c003836f151d 0xd450e80f7047a 0x5e3b78007936e)) (q (w 0x1cac07180290e5d 0x28740518a1e803b 0x1c1c28f19002e 0x37c0d482d2800f) (w 0x861ed82aa802f 0x127c179826d03cd 0x892014c2b50222 0xea026c4fd006a))) (q (q (w 0x26da01dc3cd1b22 0x18618182ff0006 0x13450e84fd01ed 0x75404f80c4809b) (w 0x13ea034c07100ee 0x10bc1e640738082 0x25c05c40a39a8e 0x21f405185310177)) (q (w 0xfcc023869d09f6 0x1cc045813d008a 0x11bc3598943136e 0x2ea051c62b0d6a) (w 0x14c4023869d0aee 0xf6402281bd0d22 0xdc30082490116 0x1ad423780a300e6)))) (q (q (q (w 0x1dbc31589430d66 0x11e3b789b7030e 0x285c50a80f109f5 0x1dbc4db86350c76) (w 0x28e1f981f280e7 0x13ec1a48681008a 0x1cc0c386b5008e 0x11e315876f136e)) (q (w 0x394356806503e5 0x61c31580450d02 0x179c33740658692 0x1a7443e875480e7) (w 0x28c03240bb8d46 0x26dc31584fb0692 0x1cc27d40658ede 0x18d431d8a17142a))) (q (q (w 0x2a4c009406580ca 0x16d41b78a150156 0x25c2ae89131ade 0x1cfc5588ccb01da) (w 0x12cc743834909a6 0x13ec013899f0956 0x141c28840738812 0x1141e38d6f0aba)) (q (w 0x13ec1a4873f00e6 0x108425584b31d0e 0x26dc02380650856 0x1cfc05d40458ede) (w 0x72408f86ad1d0e 0x13ec1a480f10d02 0x61c50b8a150bce 0x27ac31f86330c72))))) (q (q (q (q (w 0x26dc3158943008a 0x121c10c40458ede 0x143c7438b2b008f 0x1b4436d873f0e82) (w 0x49a032c9430eaa 0xcc01589fb0a6a 0x1c18581bb033a 0x75c11f402b8bd6)) (q (w 0x1a2456982f503a6 0xac0c383951d7a 0x43c38d80031286 0x3a6a015c0270692) (w 0xbd40ec81d301fe 0x1a240528ad308e2 0x61c1ca8ebd016e 0x18a019c10f0e36))) (q (q (w 0xc2c0ce40638a6a 0xc003802b0066 0x9c20483851652 0xb5403189fb01ba) (w 0x1462015c9430692 0x1b6c17a8491184a 0x320c5698e9b0726 0x28543408ad109b6)) (q (w 0x2ca420480630056 0x1c6c0b4810f004e 0xae1a4838505aa 0x32c35e88050661) (w 0x1a0400389fb1d36 0xce4788ad10ace 0x1946f88097011d 0xd2429a8595011a)))) (q (q (q (w 0x1b4456886810006 0xca032cc830db6 0x184001806502de 0x22b4401802b133e) (w 0x7f402f82888067 0x3ec06081df171a 0xe640e083350652 0x14943ea80fd032e)) (q (w 0x12ba032c2a10f2a 0x285c26685350b3e 0x4e40c189fb04b2 0x97c5b980fb0196) (w 0x1843768a1913a2 0x1e543de88a90542 0x200c10188a3166a 0x1ce0038353115a))) (q (q (w 0xd0c3ed873b03dd 0x76c0c88a170306 0x1e14039818f0336 0x4c0df80ef0f02) (w 0x29f413f815d0086 0x23c42928065030e 0x2cd40198a1502de 0x228c45488030f2a)) (q (w 0xa841a988ad114a 0x1bf4015899f00c2 0x1140038a1913a2 0x4e0018349070a) (w 0x11c19d848908b1 0x13d43a8874f011a 0x2fc4fd84cd0a6a 0x22b43ca83dd0262))))))) (q (q (q (q (q (q (w 0xd24003806106a6 0xd3447883250006 0xae4a1887d051e 0x6b418589d70b31) (w 0x155c06e8229053e 0x43c013837713f6 0x1c015899f00c6 0x21f419280030dda)) (q (w 0x250c1a486fd0696 0x244c1018510804f 0x11c15183730912 0x14d427a8751011a) (w 0xf7409880bf13f6 0xd4c45688030f2a 0x1b5438d899f00c2 0x21f4478828f004e))) (q (q (w 0xc0098325069a 0x11400389430692 0x822009cb4709f6 0xe941154027837e) (w 0x360a015c6ed0616 0x178c0ad8e6d0316 0xe540b481288067 0x39426d40438696)) (q (w 0x1904340878b15a2 0x71465e40458886 0x33478040618322 0x4e3b6801280c7) (w 0x22b440181c716d5 0x312032c8a3166a 0x2e0058011002a 0x2382008c5910b0e)))) (q (q (q (w 0x83c3018e0b1242 0x2b446b7831f0db2 0x560c486810012 0x20bc019856d1a15) (w 0x22ac54e8a43166a 0x262019c8a51146 0x37fc1ba823104de 0xfe424d853b02f2)) (q (w 0x65435040738b6e 0x18e06680630d56 0x1a8407381e90d61 0xe9c2b28278811b) (w 0x21c4198475021a 0xd54099821f0b76 0x234417821d1652 0x32e411584b51156))) (q (q (w 0x7c4024806b156a 0x298c36c86db0e82 0x1a046b78ad1002a 0x233401c86eb0b92) (w 0x2c7c295853b02f2 0x5ec4d889bb0c66 0x1dbc00980410116 0x1ac40d58208811f)) (q (w 0xd4c35089930d56 0x1a1c01985e91b42 0x32e422d8257096a 0x273437e86eb0e86) (w 0x28e42e48b290c66 0x26ec2ac853b0072 0x14ac020808b02f6 0x25e009876f163e))))) (q (q (q (q (w 0xf5c0d4808708e9 0x1ac4034827103ba 0x148402481951242 0x1a1c04285cf0066) (w 0x32e404b845b096a 0x2e545948a390962 0x14ac319808f1372 0x273401c89b11376)) (q (w 0x172429d817b02f2 0x10404587430012 0x4c3b78b1f0dd6 0x19a410740338dfa) (w 0x572047c6ab0d62 0xd4c1b788a504d2 0x18cc29586eb05fe 0xc940158188812f))) (q (q (w 0x1dbc58f8c831672 0x4c00884ad0ace 0x26e401388168057 0x139441e802b166a) (w 0x1b8c25f83bf07b6 0x5f4087809b0db6 0x1bac06580971326 0x26f42db84770ace)) (q (w 0x2c7c29585c902a2 0x4429d816b120e 0x1dbc00980410116 0x5042bd8e0a804f) (w 0xae004818900b2 0xdbc232858500c9 0x20ca032c8ad1006 0x1944c98e950572)))) (q (q (q (w 0x12b401580490456 0x4429d85b71bfe 0x5c02788328057 0x15dc34f808e80cb) (w 0x25e00487510682 0x12411581ed1149 0xac4dc809700ca 0x37fc0b58907004e)) (q (w 0x1bf4375871f0a76 0xcc00884ad0b6e 0x2c7c29580410116 0x26c44dd86330026) (w 0x9e009817b0ede 0x32401781cf036d 0x5422586410bce 0xbfc6dd8352802b))) (q (q (w 0x9045ee8e688057 0x672017c9930322 0x18e4015802f0092 0x32c00a89b9172a) (w 0x26c429580270012 0xc9425a8a39163e 0x32e43438da104ae 0x14ec01c876f0962)) (q (w 0x5600980410116 0xf6c455882f05e1 0x1ac4dc86290e46 0x18ac32082670092) (w 0x1b6435586b100c2 0x5404287530d3a 0x233465c84b50d0e 0x14ec0bc80390962)))))) (q (q (q (q (q (w 0x9c38b86eb0012 0x14ac37e80410116 0x4c3b78b1f1362 0xae01b81b6802b) (w 0x56009817b0029 0x44017c69b00e5 0x1040458027002a 0x195c0d340158026)) (q (w 0x5e42f4808c804f 0x12dc03184b702e2 0x324465c868704ae 0x10404585370072) (w 0xce3b780150026 0x9e402581031065 0x192c1f98207062a 0x324465c8687096e))) (q (q (w 0x9e2025c5370072 0x350416e83db01da 0x22b4401836f038e 0x2502030c8a3166a) (w 0x303a032c6fd1536 0x1ecc0fc813f0326 0x350403e88870faa 0x71c2f183db0302)) (q (w 0x10cc67782ce80e7 0x9e408d8117021a 0x4b40a240979b42 0x17c3c387b3088a) (w 0x1f406184dd110e 0x1cc6a08d130032 0x25c1ed8ae30302 0x1a5474586b104f6)))) (q (q (q (w 0x18439180650d26 0x2544c9836f038e 0x1bac0bc85bb119a 0x26f44d6859f163e) (w 0xc9422d86fd120e 0x26ec2f1812314c6 0x18c02480271372 0x214128809d096e)) (q (w 0xd440b381330012 0x1cc46e985b904ae 0x1a1c02580330ea6 0xe4648876f1972) (w 0x10404580150a6e 0x9e009817b0026 0xdbc4be81491371 0x18d44c988330142))) (q (q (w 0x40c08d8117120e 0x5ac10a8dff0136 0x145c2db84b70a6e 0x240c68b1f0026) (w 0x10404580150022 0xce01380130ede 0x12e2db869b046d 0x12c3b780331375)) (q (w 0x22c00a80270022 0x4c0bd80130082 0x1a842f485c0802b 0x1d4c0a68741011e) (w 0x12c41e98d5506fa 0x24d4004871f0a16 0x13b4193814f0b1e 0x22c00a852f0072))))) (q (q (q (q (w 0x8ca013c0130082 0x13340138033862e 0x54193852f126a 0x5ec00980410116) (w 0x61435a40158026 0x312013c1890d0a 0x9a025c97d1662 0x38c36f80870062)) (q (w 0x101c34184f308ea 0x12d40fa817907a6 0x68a013c54702e2 0x5ec0094015802a) (w 0x34406a4013802a 0x13450440158202 0x17e0ca83cc8063 0x18629d810f0b59))) (q (q (w 0x26e2031c0031325 0x43c2ab40658006 0x47c00540738e36 0x1ad435686d90d3e) (w 0xce266803280fb 0x2582043c1571529 0xcb2045c1c901e6 0x289a04bc197026a)) (q (w 0x180a04cc63d0116 0x35bc36c8e0b0056 0x27632a8b9a8057 0xae32a86810055) (w 0x142a050c5410839 0x28544fe8935029a 0x2fc18680968147 0x34dc6e183a707aa)))) (q (q (q (w 0x353c26682c10a66 0x240cf821d0056 0x15541258226812f 0x88c0b9800b11a6) (w 0x279c6c681d10a72 0x18c404b8a0113f6 0xc1c1288d4f09fa 0x87401580a3032e)) (q (w 0x285a04bc009033e 0x38244fd40a382ea 0x28c04b81571736 0x1d0c18c8807182e) (w 0x78c09b87710ace 0x55450a40978ee2 0x2b6c043899f0056 0x87460b80a30a82))) (q (q (w 0x159c6048009033e 0x1dc40f18771012e 0x302457989fa8057 0x19540ce8a14812f) (w 0x1c6a78a9513d6 0x21c0658541060e 0x25c604854111e2 0x14a003c7710056)) (q (w 0x70a015c0070ee2 0x12c400540539832 0x23a043c5550072 0x1d4c01987410d42) (w 0x53c49a8327004e 0x17542d985b7140a 0x14ec04382170d0e 0x32451340278012)))))))) (q (q (q (q (q (q (q (w 0x2343f9818f032e 0x23646e8385050a 0x26a4358827b02d9 0x23e37c8aaf0d42) (w 0x18740b682091351 0x64435a86ab04f6 0x1a1c6d08279011e 0x43c097408f8df2)) (q (w 0x32c046409781da 0x9c04b808f060e 0x95c1b185e900a6 0x5e42ea891d0d0e) (w 0x21c2db85b9042e 0x14ec47c832f070a 0x28740158567004f 0x1c3af8771000e))) (q (q (w 0x35bc340807c800f 0x1bc390801a8057 0x1cfc015401b8dee 0x29c0c38d6f0312) (w 0x2bc119402b8012 0x133466784c71b86 0x183c037c4fd140a 0x37c203ec56702de)) (q (w 0x370c27983d3015a 0x23e42b98a05199e 0xd3453186db0e7e 0x13f456886811ade) (w 0x26a2046c9c10ace 0x3c2f1863102c6 0xcc06283a7145e 0x370c27980bf01a6)))) (q (q (q (w 0x28142668ccf098e 0x1c4e0856709fa 0x1f40468a270c2a 0x287400389c11476) (w 0x27040bd8a1d0ed2 0xb92003cd61000e 0xac0c486811212 0x24116402b830e)) (q (w 0x236004857680fb 0x153a047c0090939 0x2404240a38012 0x296004848c810b) (w 0x1322053c0090885 0x2462140ab8012 0x2f600481608177 0x45205fc0090319))) (q (q (w 0x2457140c18012 0x19e00480668187 0x242022c0090089 0xfcc12640098012) (w 0x2be46e180328123 0x34e07082388067 0x2bc1d981210189 0x1ec29f8a05099a)) (q (w 0xa8417e839881ab 0x37e2c7802681bb 0x1eec736819b1049 0xb9c3fe88011486) (w 0x7740bb81bf11ba 0x7ec1d3803701da 0x348c5fc80190942 0xdbc05586f70c5e))))) (q (q (q (q (w 0x24741728a270b52 0x2bc0b4806f0056 0x23e44ef8a33030e 0x1c3415089c113ea) (w 0x13f45028ccf099a 0x13cc1e48a268033 0x1ac2015c5950036 0x29341df851101b6)) (q (w 0x1a0405580ad008e 0x289c00480d3014e 0x24741b785ed0cce 0x2d54015896102d2) (w 0x270447c88950032 0x133451789a9143a 0x2b7427e8a05199e 0x1b142734009943a))) (q (q (w 0x4b409584630102 0x50c0a384e31722 0x21843d98a9d116e 0x129c2e8886d10c6) (w 0x662d485290196 0x2b4474d846900cd 0xfc51381890d02 0x28744e083250576)) (q (w 0xae47c80cb09b2 0x73407783af0341 0xb8416184e31b72 0x200c3ca8a9d05be) (w 0xca4015886d10c6 0x129c00c85d1066a 0x16a41b7817711ba 0x28cc0038169123a)))) (q (q (q (w 0x1c3415089c113be 0x14a447c80cb0df2 0x6650e8add143a 0x11f430b83df0735) (w 0x2e441d783a90d92 0x21fc3fb8b1709c6 0xa8404981310ffa 0xae29480cb0e1a)) (q (w 0x1ac435082750729 0x2b4474d839308d2 0x28ea01fc0a70d02 0xac192803f066e) (w 0x2a40e38637144e 0x2426c801916aa 0x27d447c8a33000e 0x28bc4d48a1d1382))) (q (q (w 0x1acc06d847a8013 0x1bc172869b07f2 0x660c88187140a 0x1744513802d10c5) (w 0x13640658529008a 0x23742d484a70032 0x1c0b48177123a 0x2b744e08a1d11f2)) (q (w 0xb940194019943a 0xae27e8ccf099a 0x1ff43f882431165 0xe9c1b78e0505c2) (w 0x3b45fc859f123a 0x37c4055847b06e6 0x289c384802b07f2 0x225404583170132)))))) (q (q (q (q (q (w 0x13f450284cd199e 0x1c5c15089f511f2 0x1140ce8a268057 0xac26c80cb0a52) (w 0x2b744e089f511f2 0x26a4004801916aa 0x3fa004ca1d13ea 0x6627e8ccf001e)) (q (w 0x36502800d1e7d 0x6616a89f50032 0x37c409d82e5016d 0x1c6c27e84cd199e) (w 0x3408780190146 0x27044fa800905aa 0x1dc4004c9c102f6 0x6606f875e801b))) (q (q (w 0x5ac46e821b1239 0x9c796847702f2 0xcbc4ef8a33000e 0x1e446ac875f11f2) (w 0x44c3f787f7148e 0x23e400c8a050196 0x287400482fb0542 0x287200cca2f001a)) (q (w 0x2cf40ad400d801a 0x289c33d85e30c5e 0xbcc0298c830eaa 0x1b6c37183db037e) (w 0x37c404d806102d6 0x1c140138f2d0b6e 0xe144fa80df140a 0x43c38d8a2f0012)))) (q (q (q (w 0x644d4800d0a76 0x9a00cc0090ebe 0xbc796402b9e5a 0x640068009004e) (w 0x28ec3b58008801b 0x9440f54009801a 0x49c3c280eb168a 0x3b407a80ef0256)) (q (w 0x1ed43c88c510286 0x1fdc040808300fe 0xa841628a770fde 0x6f4002841e801b) (w 0x3419280e5072a 0x136406586f911ba 0x28ec06a81770086 0x1c4d4836f0ed2))) (q (q (w 0x63c0f08a3313be 0x23e40668187079a 0x1ec0b4891d0b52 0x492002c0090a7e) (w 0x43c38d81ad047e 0x61c0f083cd000a 0x2704004807b019a 0xdbc06c891c800b)) (q (w 0x199c00d85ed05ca 0x2447c8057144e 0x2472003cb551352 0xe2c1b780ed02be) (w 0x291c2af8f090bda 0x4c439f87ef1ade 0xc94690827704ea 0x1ad4356843f085a))))) (q (q (q (q (w 0x195c053868101ca 0x2814065803d144e 0x270400488f9000e 0x2d544d48a2f0e0a) (w 0x287456e8a1d000a 0x6940148afa800f 0x1c6c087853f001e 0xe3c3388228801b)) (q (w 0x29c34080e5087e 0x84162400f8cae 0x1cc756829f0a2a 0x1c6c087821d06ee) (w 0x352c1c989d88033 0x6409281e7016e 0x1c6c087853f037e 0xe3c05c401982d2))) (q (q (w 0x30b411485ad07da 0x35f200dc10f0a7e 0x22d417481e701d6 0x6c00c83250182) (w 0x289c0cb86310bc6 0x1c1429f8169001e 0x23e4065871b145e 0x1c0068a050df2)) (q (w 0x244e08a1d000a 0x28741088a1d15ba 0x7840e5848a800b 0x192c0c3807b079a) (w 0x34840528d1c800f 0x14fc08483bb1562 0x2bea006c3870e2e 0xe1c2ad84cd0242)))) (q (q (q (w 0x3b412d8282801f 0x291c16f82e1037e 0x32c51380dd0fde 0x28ec0078a05008a) (w 0xa84384836f0ed2 0x14fc47c89a916aa 0x3448e87170c96 0x27040038a1d07e6)) (q (w 0x10d2003c009000a 0x43c0bf82830dbe 0x3e1f987170a7e 0x28740078771000d) (w 0x160048005001a 0x145c015400782f6 0x53c50288f9012e 0x27043af8009000a))) (q (q (w 0x27040b78005800e 0x1e02003ca1d0422 0x38ca004c0f501de 0x5c4003400d8a76) (w 0x21cc4c94005800a 0x166b08004800f 0xe04508400f819e 0x214200cc76b000a)) (q (w 0x3e00c89c1001e 0x66007800501ad 0x270a00dce4f05f1 0xd44d94021806a) (w 0x1406b8088804f 0xbf41bc4029801e 0xd4483402b8542 0x10f2015c02b005b))))))) (q (q (q (q (q (q (w 0x640f140338a8a 0x17ec6b189ea8033 0x3a460289e6807b 0xf60008089007a) (w 0x8200cc019001d 0x14007876901ae 0x31a01fc7710043 0x3c00280310a8a)) (q (w 0x82c0b5802a8087 0x1dac0078005003e 0xd43b580548057 0x10c014802b001e) (w 0xa6002803f0062 0x3c015c2050061 0xf400f4043800a 0x7da01ec00f000a))) (q (q (w 0x3c165820b0882 0xfc01886f30092 0x10c01e876b000a 0x46201ec029007e) (w 0xc4014803d0036 0x6e0078005007e 0x6c013814b03c5 0x7a00dc00f007e)) (q (w 0xa600d800506ce 0xae00780050056 0x4150820d1471 0xac024801f0036) (w 0xae00280290062 0xc40158035000d 0x1e00780050052 0x1c0028221003d)))) (q (q (q (w 0x97462540078036 0x1c2c2d8836f004a 0x31a00dc0f9038e 0x9600780070a36) (w 0x7dc1f086370035 0x290c3e888830046 0x2f543fe87ff0fe2 0x1540b581c7005a)) (q (w 0xd4105801f004e 0x840188049001e 0x19d200dc025000a 0x84018801b0a3e) (w 0x3c002801f000e 0x16009803f0032 0x1e03c83870189 0x1774003809100b5))) (q (q (w 0xc6b08d0e800f 0x35842e08a1d000a 0x140838013000a 0x3c0d98106801f) (w 0xd04692400f800a 0x1dac0074019800a 0x863b4800e8037 0x6c011c0131381)) (q (w 0xef200dc0050006 0x27400d4025948e 0xa4019872e8053 0x3e00d800f0caa) (w 0x6c01885451c1d 0x3e007802109fa 0x6e06280770075 0x314061810d0a29))))) (q (q (q (q (w 0x1400189b48043 0x4c00189c08053 0x232015c0050422 0x6c2bd807100be) (w 0x27c0c480c91c16 0x2aea00dc00500b2 0xb620482cb001e 0xb4000853d0739)) (q (w 0x1e8c503402d8056 0x38041ce4033801e 0xb432a80330002 0x2812015c7690056) (w 0xac4fd840f0026 0x14167402d801e 0xd600280d08067 0xab201dc0050561))) (q (q (w 0x14164403d800a 0x10e002808c807f 0x164a022c005011d 0x142dd4047800a) (w 0x15600285d680a7 0x2c202bc0050801 0x1415c4059800a 0x17e002849280b7)) (q (w 0x59a030c0050b99 0x140424067800a 0x1c600281b080df 0x792039c00505a1) (w 0x1405e4077800a 0x1ee002810680f3 0x170203fc0050821 0x140714081800a)))) (q (q (q (w 0x1b6002806c8107 0x13a001c0050005 0x140d4404f800a 0x76002801c810b) (w 0x1a2044c0050129 0x1400b4069800a 0x560028014802f 0x18a032c00500c9)) (q (w 0x6c03d4005800a 0x18e0098a1c8037 0xec01a807100f9 0x2d4025801904d6) (w 0xd66b0806308a6 0x350464183db04c5 0xe3407686cb064a 0x2cd440a82dd05be))) (q (q (w 0x7fc3e587d1148e 0x5e446e828500d6 0x14ec00989f50c6e 0x1c341b0803500c6) (w 0x1746b0877f038e 0x1ec015802d0002 0x3584011801b0006 0xb4000800300ba)) (q (w 0x4c0508a1c8037 0x3282018c02b0062 0xd66b080030026 0x960e3870d0049) (w 0x141201dc76b0035 0xc401a803b081e 0x6e00d800f0006 0xac50b8c1700c5)))))) (q (q (q (q (q (w 0x1a7403e40318036 0xd6007807f00ee 0x8ec01a8013145d 0x4340805d0032) (w 0x6c016876b00f6 0x4c20789c10062 0xaa200dc0310006 0x4c4d440098012)) (q (w 0xac00d899f0476 0xdfc20789a8805b 0x6c4cf800f005a 0x1cc4fa401b8056) (w 0xb609582a68057 0x22405d82630089 0x16c08580150a76 0x6c38d84fd007a))) (q (q (w 0x4c23940158032 0x4c00a8a3a8033 0x2843b58019070a 0x3c08e8414802b) (w 0x6c721876b002a 0x3c0018022801f 0x18a007c01b1c86 0x1ea00ac0031a1e)) (q (w 0x43c02f40198ed6 0x8e6b080148037 0x543b880590901 0x8c1ce40318006) (w 0x1845f14015802a 0x9141c481b88047 0x2f8c02a80230daa 0x198400780830a92)))) (q (q (q (w 0x3c0598a288047 0xc40268014806b 0x282c00982a4802b 0x42018c00f002a) (w 0x6c037807904aa 0x6e38d80150112 0xc601884fd0069 0x1e29d864b000d)) (q (w 0xc4007876b00c9 0x2c00680c4801f 0xe412b8017009e 0x243ed400b8a76) (w 0x1d442568d688013 0x49a006c0430022 0x774042803f015a 0x24843588069008e))) (q (q (w 0x21c10b85d50d0e 0x2c0218195001a 0xca005c53b1812 0x45c08d83c3006e) (w 0x2fc10982bf015a 0x102401c80870022 0xf02006cd610a76 0x841fb802507b6)) (q (w 0xe3436d8053101e 0xc943a98a630266 0x174c12b868700ce 0x1c517800d042e) (w 0xa1429d803902e2 0x366b0817911ba 0xf6c03681170a21 0x28bc5dc8d13031e))))) (q (q (q (q (w 0x14ec0438011005e 0x2046b08a050dea 0x291c0168008802f 0x64c0cc880f1022) (w 0xc941288201071a 0x85c008825700de 0xeb403580170b6e 0x23e4142800d13ea)) (q (w 0x5c45198a0511ba 0x540408d6102f2 0x260a983610e12 0x18c40158007145d) (w 0x24744d480090c7a 0x2c604816b0036 0x2734007801500f6 0x1e009801f0ed6))) (q (q (w 0x4c0018d611381 0x1e00380290013 0x5402480130015 0x98400380090032) (w 0x1c7c604801e800f 0x62003c015000e 0x2e00380098082 0x1c00180091381)) (q (w 0x81400a40038026 0x8c00e40098006 0x2400180150a8a 0x2a7402b852c801b) (w 0x6bc43f857d0332 0xac02880751032 0x340138001180a 0x82c0028631038e)))) (w 0x1c00780150016 0xa6400480030e3e 0xa800310e6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h63 h64 h76 h80 h92 h120 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676426 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1015,Z4118,Z1015,Z1015⟩,Z1812,Z2586⟩,⟨⟨Z261,Z3787,Z261,Z261⟩,Z1193,(R u37 Z1970 37),(R u120 Z2790 120)⟩,⟨⟨(R u76 Z541 76),Z3963,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1399,Z2188,(R u57 Z3002 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4039,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1603 u127 127),Z2353,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1062 85),Z4141,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1845,Z2642⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,(R u57 Z1239 57),Z2022,(R Z2858 u127 127)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z3981,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,(R u85 Z1484 85),Z2226,(R u64 Z3070 64)⟩,⟨⟨Z906,Z4057,Z906,Z906⟩,(R u101 (R u65 Z1698 65) 101),Z2383,Z3408⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1104 85),(R u37 Z1880 37),(R u120 Z2674 120)⟩,⟨⟨Z465,Z3886,Z465,Z465⟩,Z1311,(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨(R Z693 u16 16),Z3999,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1533,(R u76 Z2259 76),(R u121 Z3138 121)⟩,⟨⟨Z941,Z4076,Z941,Z941⟩,Z1751,(R Z2431 u127 127),Z3495⟩⟩,⟨⟨⟨Z148,Z3758,Z148,Z148⟩,(R u21 Z1144 21),(R u37 Z1911 37),(R u120 Z2690 120)⟩,⟨⟨(R u76 Z500 76),Z3941,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1364,Z2138,(R u121 Z2943 121)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4021,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,(R u63 Z1560 63),(R u101 Z2313 101),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z980,Z4098,Z980,Z980⟩,Z1773,Z2488,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u92 92),Z4124,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1818,(R Z2592 u122 122)⟩,⟨⟨(R Z295 u69 69),Z3810,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1206 u56 56),(R u101 Z1986 101),(R u120 Z2794 120)⟩,⟨⟨(R u76 Z545 76),Z3967,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1407,Z2194,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4043,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u64 Z1610 64),Z2361,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1068 85),Z4146,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1851,Z2646⟩,⟨⟨(R u1 Z408 1),Z3862,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1251 57),Z2042,(R u120 Z2898 120)⟩,⟨⟨Z619,Z3985,Z619,Z619⟩,Z1506,Z2234,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z923,Z4062,Z923,Z923⟩,Z1723,(R u63 Z2392 63),Z3424⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u101 Z1890 101),(R u120 Z2678 120)⟩,⟨⟨Z477,Z3900,Z477,Z477⟩,Z1331,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨(R u80 Z698 80),Z4003,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1539,Z2263,Z3183⟩,⟨⟨Z946,Z4081,Z946,Z946⟩,Z1755,Z2435,Z3506⟩⟩,⟨⟨⟨Z157,Z3762,Z157,Z157⟩,(R u85 Z1157 85),(R u101 Z1933 101),Z2697⟩,⟨⟨Z505,Z3946,Z505,Z505⟩,Z1378,Z2142,(R u57 Z2948 57)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4025,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,(R u63 Z1569 63),Z2330,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z985,Z4104,Z985,Z985⟩,Z1785,Z2537,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u92 92),Z4130,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1824,Z2613⟩,⟨⟨Z308,Z3823,Z308,Z308⟩,Z1219,(R u101 Z1996 101),Z2804⟩,⟨⟨Z554,Z3971,Z554,Z554⟩,(R u21 Z1449 21),Z2218,(R u121 Z3027 121)⟩,⟨⟨Z894,Z4048,Z894,Z894⟩,(R u80 Z1640 80),Z2369,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3660,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1077 21),Z4152,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1865,Z2651⟩,⟨⟨Z429,Z3868,Z429,Z429⟩,(R u121 Z1271 121),Z2048,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z666 u69 69),Z3990,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1513,Z2251,Z3105⟩,⟨⟨Z927,Z4067,Z927,Z927⟩,Z1728,(R u63 Z2401 63),Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R u101 Z1895 101),Z2682⟩,⟨⟨(R u76 Z488 76),Z3905,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1339 u122 122),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨⟨Z722,Z4011,Z722,Z722⟩,Z1545,(R u76 Z2267 76),Z3204⟩,⟨⟨Z962,Z4085,Z962,Z962⟩,Z1759,(R Z2457 u16 16),Z3512⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3775,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1168 85),(R u101 Z1940 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z525,Z3952,Z525,Z525⟩,(R Z1389 u92 92),Z2161,(R u57 Z2952 57)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4029,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,(R u63 Z1573 63),Z2341,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z992,Z4108,Z992,Z992⟩,Z1798,Z2562,Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R u21 Z1057 21),Z4135,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1841,Z2619⟩,⟨⟨(R Z347 u69 69),Z3835,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u120 Z1227 120),(R u101 Z2000 101),(R Z2829 u56 56)⟩,⟨⟨(R u76 Z595 76),Z3975,(R u76 Z595 76),(R u76 Z595 76)⟩,(R u85 Z1475 85),Z2222,(R u121 Z3040 121)⟩,⟨⟨Z899,Z4053,Z899,Z899⟩,(R u37 (R u1 Z1672 1) 37),Z2375,Z3351⟩⟩,⟨⟨⟨Z87,Z3668,Z87,Z87⟩,⟨(R u21 Z1083 21),Z4159,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1869,Z2661⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1296,(R u120 Z2056 120),(R u57 Z2917 57)⟩,⟨⟨Z677,Z3995,Z677,Z677⟩,Z1520,Z2255,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z932,Z4071,Z932,Z932⟩,Z1734,Z2415,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2686 120)⟩,⟨⟨Z495,Z3911,Z495,Z495⟩,Z1355,Z2117,(R u121 Z2939 121)⟩,⟨⟨(R Z749 u16 16),Z4017,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1553,(R u37 Z2284 37),(R Z3209 u122 122)⟩,⟨⟨Z970,Z4089,Z970,Z970⟩,Z1763,(R u80 Z2474 80),Z3519⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3782,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1180,(R u37 Z1959 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z531,Z3958,Z531,Z531⟩,Z1393,(R Z2168 u122 122),(R u57 Z2956 57)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4035,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,Z1585,Z2346,Z3317⟩,⟨⟨Z1011,Z4114,Z1011,Z1011⟩,Z1808,Z2567,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3579,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1019,Z4119,Z1019,Z1019⟩,Z1813,(R Z2588 u122 122)⟩,⟨⟨Z262,Z3789,Z262,Z262⟩,Z1194,(R u37 Z1971 37),(R u120 Z2791 120)⟩,⟨⟨(R u76 Z542 76),Z3964,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1401,Z2191,(R u57 Z3003 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4040,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1605 u127 127),Z2355,Z3323⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1064 85),Z4142,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1847,Z2643⟩,⟨⟨(R Z378 u16 16),Z3858,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u57 Z1242 57),Z2024,(R u120 Z2888 120)⟩,⟨⟨(R u76 Z606 76),Z3982,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1496,Z2228,Z3076⟩,⟨⟨Z908,Z4058,Z908,Z908⟩,(R u101 (R u65 Z1703 65) 101),Z2387,Z3410⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3712,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u37 Z1885 37),Z2675⟩,⟨⟨Z466,Z3888,Z466,Z466⟩,Z1312,(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨(R Z694 u16 16),Z4000,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1536,Z2260,Z3158⟩,⟨⟨Z943,Z4077,Z943,Z943⟩,Z1752,(R Z2432 u127 127),Z3496⟩⟩,⟨⟨⟨Z151,Z3759,Z151,Z151⟩,(R u21 Z1145 21),(R u37 Z1912 37),(R u120 Z2691 120)⟩,⟨⟨(R u76 Z501 76),Z3943,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1365,Z2139,(R u121 Z2944 121)⟩,⟨⟨(R u80 Z806 80),Z4022,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u63 Z1563 63),(R u101 Z2316 101),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z982,Z4099,Z982,Z982⟩,Z1774,(R u57 Z2490 57),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u92 92),Z4125,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1820,(R Z2593 u122 122)⟩,⟨⟨(R Z297 u69 69),Z3813,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1213,(R u101 Z1987 101),(R u120 Z2795 120)⟩,⟨⟨(R u76 Z546 76),Z3968,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1409,Z2195,(R u57 Z3013 57)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4044,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u64 Z1621 64),Z2365,Z3329⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1069 85),Z4148,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1855,Z2647⟩,⟨⟨(R u1 Z417 1),Z3863,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1256,(R u120 Z2043 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z621,Z3986,Z621,Z621⟩,Z1507,Z2237,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z924,Z4063,Z924,Z924⟩,Z1724,(R u63 Z2394 63),Z3451⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),(R u101 Z1891 101),(R u120 Z2679 120)⟩,⟨⟨Z478,Z3902,Z478,Z478⟩,(R (R Z1336 u92 92) u122 122),(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨⟨(R u80 Z700 80),Z4004,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1541,(R u76 Z2264 76),Z3192⟩,⟨⟨Z954,Z4082,Z954,Z954⟩,Z1756,Z2437,Z3508⟩⟩,⟨⟨⟨Z160,Z3763,Z160,Z160⟩,(R u85 Z1159 85),(R u101 Z1934 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z510,Z3949,Z510,Z510⟩,Z1381,Z2143,(R u57 Z2949 57)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4026,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1570,Z2335,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z988,Z4105,Z988,Z988⟩,Z1788,Z2541,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1041 u92 92),Z4131,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1827,Z2615⟩,⟨⟨Z309,Z3825,Z309,Z309⟩,(R u120 Z1221 120),(R u101 Z1997 101),Z2806⟩,⟨⟨Z558,Z3972,Z558,Z558⟩,(R u21 Z1456 21),Z2219,(R u121 Z3028 121)⟩,⟨⟨Z896,Z4050,Z896,Z896⟩,(R u80 Z1646 80),Z2371,Z3338⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1078 21),Z4156,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1866,Z2655⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),(R u120 Z2049 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z668 u69 69),Z3992,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1514,Z2252,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z928,Z4068,Z928,Z928⟩,Z1729,Z2409,Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u101 Z1896 101),Z2683⟩,⟨⟨(R u76 Z489 76),Z3907,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1340 u92 92) u122 122),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨Z724,Z4012,Z724,Z724⟩,Z1546,(R u76 Z2268 76),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z967,Z4086,Z967,Z967⟩,Z1760,(R u80 Z2465 80),Z3514⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3776,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1169 85),(R u101 Z1941 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z528,Z3953,Z528,Z528⟩,(R Z1390 u92 92),(R Z2164 u122 122),(R u57 Z2953 57)⟩,⟨⟨(R u80 Z818 80),Z4031,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1580,Z2342,(R u64 Z3276 64)⟩,⟨⟨Z994,Z4109,Z994,Z994⟩,Z1799,Z2563,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4136,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1842,Z2630⟩,⟨⟨(R Z348 u69 69),Z3839,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u120 Z1228 120),Z2009,(R u120 Z2838 120)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z3976,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R u85 Z1478 85),Z2223,(R u121 Z3041 121)⟩,⟨⟨Z901,Z4054,Z901,Z901⟩,(R u37 (R u1 Z1677 1) 37),Z2377,Z3390⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨(R u21 Z1085 21),Z4165,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1870,Z2662⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1299,(R u120 Z2057 120),(R u57 Z2918 57)⟩,⟨⟨Z678,Z3996,Z678,Z678⟩,Z1524,(R u76 Z2256 76),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z933,Z4072,Z933,Z933⟩,Z1735,Z2417,Z3465⟩⟩,⟨⟨⟨Z139,Z3746,Z139,Z139⟩,(R u21 Z1141 21),Z1905,Z2687⟩,⟨⟨(R u76 Z497 76),Z3913,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1358,Z2128,(R u121 Z2940 121)⟩,⟨⟨(R u80 Z751 80),Z4018,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1554,Z2299,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z971,Z4090,Z971,Z971⟩,Z1765,(R u80 Z2476 80),Z3521⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3783,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1182,(R u37 Z1960 37),Z2753⟩,⟨⟨Z532,Z3959,Z532,Z532⟩,Z1395,(R Z2169 u122 122),Z2999⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4036,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,Z1587,Z2347,Z3318⟩,⟨⟨Z1012,Z4115,Z1012,Z1012⟩,Z1809,Z2579,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1022,Z4121,Z1022,Z1022⟩,Z1814,(R Z2589 u122 122)⟩,⟨⟨Z264,Z3791,Z264,Z264⟩,Z1199,(R u37 Z1974 37),(R u120 Z2792 120)⟩,⟨⟨(R u76 Z543 76),Z3965,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1403,Z2192,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4041,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1606,Z2356,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1065 85),Z4143,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1848,Z2644⟩,⟨⟨(R Z379 u16 16),Z3859,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u57 Z1245 57),Z2026,(R u120 Z2895 120)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z3983,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,Z1500,Z2229,Z3086⟩,⟨⟨Z920,Z4059,Z920,Z920⟩,(R u101 (R u65 Z1704 65) 101),(R u63 Z2388 63),Z3412⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3713,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u37 (R Z1888 u5 5) 37),Z2676⟩,⟨⟨Z469,Z3892,Z469,Z469⟩,Z1313,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨(R Z695 u16 16),Z4001,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1537,Z2261,Z3166⟩,⟨⟨Z944,Z4079,Z944,Z944⟩,Z1753,(R Z2433 u127 127),Z3500⟩⟩,⟨⟨⟨Z153,Z3760,Z153,Z153⟩,Z1154,(R u37 Z1913 37),(R u120 Z2692 120)⟩,⟨⟨Z502,Z3944,Z502,Z502⟩,Z1366,Z2140,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u80 Z807 80),Z4023,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1565,Z2325,(R u63 Z3237 63)⟩,⟨⟨Z983,Z4100,Z983,Z983⟩,Z1775,Z2511,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z4126,Z1038,Z1038⟩,Z1821,Z2594⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,(R u120 Z1215 120),(R u101 Z1988 101),Z2796⟩,⟨⟨(R u76 Z547 76),Z3969,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1412,Z2196,(R u57 Z3014 57)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4045,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1627 u16 16),Z2366,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4149,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1857,Z2649⟩,⟨⟨(R u1 Z420 1),Z3864,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1265 121),(R u120 Z2045 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z622,Z3987,Z622,Z622⟩,Z1511,Z2240,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z925,Z4065,Z925,Z925⟩,Z1726,Z2395,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),(R u101 Z1892 101),(R u120 Z2680 120)⟩,⟨⟨Z479,Z3903,Z479,Z479⟩,(R (R Z1337 u92 92) u122 122),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨(R u80 Z709 80),Z4006,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1542,(R u76 Z2265 76),Z3193⟩,⟨⟨Z956,Z4083,Z956,Z956⟩,Z1757,(R u64 Z2441 64),Z3509⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3764,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1166 85),(R u101 Z1936 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z512,Z3950,Z512,Z512⟩,Z1387,Z2154,(R u57 Z2950 57)⟩,⟨⟨(R u80 Z813 80),Z4027,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u63 Z1571 63),Z2336,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z989,Z4106,Z989,Z989⟩,Z1796,Z2551,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1044 21),Z4133,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1830,Z2616⟩,⟨⟨(R Z323 u5 5),Z3830,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1223 120),(R u101 Z1998 101),(R u63 Z2823 63)⟩,⟨⟨Z564,Z3973,Z564,Z564⟩,(R u21 Z1458 21),Z2220,(R u121 Z3029 121)⟩,⟨⟨Z897,Z4051,Z897,Z897⟩,(R (R Z1654 u92 92) u128 128),Z2372,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1080 21),Z4157,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1867,Z2656⟩,⟨⟨(R u65 Z437 65),Z3876,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),(R u120 Z2051 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z670 u69 69),Z3993,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1517,(R u76 Z2253 76),(R u57 Z3111 57)⟩,⟨⟨Z929,Z4069,Z929,Z929⟩,Z1731,Z2412,Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),(R u101 Z1898 101),(R u120 Z2684 120)⟩,⟨⟨Z491,Z3908,Z491,Z491⟩,Z1341,(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨(R Z747 u16 16),Z4013,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1547,(R u76 Z2269 76),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z968,Z4087,Z968,Z968⟩,Z1761,(R u80 Z2470 80),Z3515⟩⟩,⟨⟨⟨Z177,Z3778,Z177,Z177⟩,(R u85 Z1170 85),Z1957,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z529,Z3954,Z529,Z529⟩,(R Z1391 u92 92),(R Z2166 u122 122),(R u57 Z2954 57)⟩,⟨⟨(R u80 Z819 80),Z4032,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1582,Z2344,(R u64 Z3283 64)⟩,⟨⟨Z995,Z4111,Z995,Z995⟩,Z1800,Z2564,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1060 85),Z4138,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1843,Z2639⟩,⟨⟨(R Z349 u69 69),Z3840,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1229,Z2011,(R u120 Z2839 120)⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z3978,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,(R u85 Z1481 85),Z2224,(R Z3050 u127 127)⟩,⟨⟨Z903,Z4055,Z903,Z903⟩,(R u37 (R u1 Z1678 1) 37),Z2379,Z3399⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1102,(R u37 Z1875 37),Z2663⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,Z1309,Z2059,(R u57 Z2920 57)⟩,⟨⟨Z681,Z3997,Z681,Z681⟩,Z1527,Z2257,(R u57 Z3124 57)⟩,⟨⟨Z934,Z4073,Z934,Z934⟩,Z1749,Z2421,Z3467⟩⟩,⟨⟨⟨Z141,Z3747,Z141,Z141⟩,(R u21 Z1142 21),(R u37 Z1908 37),Z2688⟩,⟨⟨(R u76 Z498 76),Z3915,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1362,Z2130,(R u121 Z2941 121)⟩,⟨⟨Z770,Z4019,Z770,Z770⟩,Z1558,(R u101 Z2304 101),(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨Z972,Z4094,Z972,Z972⟩,Z1770,(R u80 Z2479 80),Z3522⟩⟩,⟨⟨⟨Z247,Z3784,Z247,Z247⟩,Z1187,(R u37 Z1961 37),Z2771⟩,⟨⟨(R Z533 u12 12),Z3961,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1396,Z2170,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z830,Z4037,Z830,Z830⟩,Z1591,Z2348,Z3319⟩,⟨⟨Z1013,Z4116,Z1013,Z1013⟩,Z1810,Z2580,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z4122,Z1031,Z1031⟩,Z1817,(R Z2591 u122 122)⟩,⟨⟨(R Z294 u69 69),Z3792,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1204 u56 56),(R u101 Z1985 101),(R u120 Z2793 120)⟩,⟨⟨(R u76 Z544 76),Z3966,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1405,Z2193,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4042,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1608,Z2358,Z3327⟩⟩,⟨⟨⟨Z61,Z3652,Z61,Z61⟩,⟨(R u85 Z1066 85),Z4145,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1850,Z2645⟩,⟨⟨(R u80 Z396 80),Z3861,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u57 Z1248 57),Z2029,(R u120 Z2897 120)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z3984,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1501,Z2231,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z922,Z4060,Z922,Z922⟩,Z1712,Z2389,Z3422⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u101 Z1889 101),Z2677⟩,⟨⟨Z476,Z3899,Z476,Z476⟩,Z1314,(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨(R Z697 u16 16),Z4002,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1538,(R u76 Z2262 76),(R u64 Z3173 64)⟩,⟨⟨Z945,Z4080,Z945,Z945⟩,Z1754,(R Z2434 u127 127),Z3501⟩⟩,⟨⟨⟨Z154,Z3761,Z154,Z154⟩,(R u85 Z1156 85),(R u101 Z1932 101),Z2693⟩,⟨⟨Z504,Z3945,Z504,Z504⟩,Z1367,Z2141,(R u57 Z2947 57)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4024,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,(R u63 Z1566 63),Z2329,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z984,Z4103,Z984,Z984⟩,Z1782,(R u121 Z2516 121),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1039 u92 92),Z4128,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1822,Z2607⟩,⟨⟨Z305,Z3820,Z305,Z305⟩,(R u120 Z1217 120),(R u101 Z1995 101),Z2797⟩,⟨⟨(R u76 Z548 76),Z3970,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1447,Z2217,(R u57 Z3015 57)⟩,⟨⟨Z883,Z4047,Z883,Z883⟩,(R u80 Z1635 80),Z2367,Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3658,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z4151,Z1076,Z1076⟩,Z1859,Z2650⟩,⟨⟨(R u1 Z421 1),Z3866,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1268 121),(R u120 Z2047 120),(R u120 Z2908 120)⟩,⟨⟨(R Z665 u69 69),Z3988,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1512,Z2250,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z926,Z4066,Z926,Z926⟩,Z1727,(R u63 Z2399 63),Z3454⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,(R u101 Z1894 101),Z2681⟩,⟨⟨(R Z480 u12 12),Z3904,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1338 u92 92) u122 122),(R u121 Z2096 121),(R u57 Z2929 57)⟩,⟨⟨(R u80 Z710 80),Z4008,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1544,Z2266,Z3194⟩,⟨⟨Z957,Z4084,Z957,Z957⟩,Z1758,(R u64 Z2447 64),Z3510⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3774,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1167 85),(R u101 Z1937 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z524,Z3951,Z524,Z524⟩,(R Z1388 u92 92),Z2156,(R u57 Z2951 57)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4028,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,(R u63 Z1572 63),Z2340,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z991,Z4107,Z991,Z991⟩,Z1797,Z2557,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3619,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1050 21),Z4134,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1839,Z2618⟩,⟨⟨Z345,Z3833,Z345,Z345⟩,(R u120 Z1226 120),(R u101 Z1999 101),(R u63 Z2824 63)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z3974,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1470,Z2221,(R u121 Z3039 121)⟩,⟨⟨Z898,Z4052,Z898,Z898⟩,(R u37 (R u1 Z1666 1) 37),Z2374,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1081 21),Z4158,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1868,Z2657⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R u120 Z2054 120),(R u57 Z2916 57)⟩,⟨⟨Z671,Z3994,Z671,Z671⟩,Z1519,Z2254,(R u57 Z3112 57)⟩,⟨⟨Z930,Z4070,Z930,Z930⟩,Z1732,Z2413,Z3462⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u101 Z1901 101),(R u120 Z2685 120)⟩,⟨⟨Z492,Z3909,Z492,Z492⟩,Z1349,Z2112,(R u121 Z2938 121)⟩,⟨⟨(R Z748 u16 16),Z4014,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1550,Z2276,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z969,Z4088,Z969,Z969⟩,Z1762,Z2472,Z3517⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3780,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1171 85),Z1958,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z530,Z3955,Z530,Z530⟩,(R Z1392 u92 92),(R Z2167 u122 122),(R u57 Z2955 57)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4034,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,Z1584,Z2345,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z997,Z4112,Z997,Z997⟩,Z1801,Z2565,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1061 85),Z4139,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1844,Z2641⟩,⟨⟨(R Z350 u69 69),Z3841,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1235,Z2016,(R u120 Z2842 120)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z3979,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u85 Z1482 85),Z2225,Z3052⟩,⟨⟨Z904,Z4056,Z904,Z904⟩,(R u101 (R u65 Z1692 65) 101),Z2382,Z3403⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R u37 Z1879 37),Z2667⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,Z1310,Z2064,(R u57 Z2921 57)⟩,⟨⟨(R Z692 u16 16),Z3998,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1530,(R u76 Z2258 76),(R u121 Z3137 121)⟩,⟨⟨Z936,Z4074,Z936,Z936⟩,Z1750,Z2426,Z3488⟩⟩,⟨⟨⟨Z147,Z3756,Z147,Z147⟩,(R u21 Z1143 21),(R u37 Z1910 37),Z2689⟩,⟨⟨(R u76 Z499 76),Z3940,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1363,Z2135,(R u121 Z2942 121)⟩,⟨⟨Z776,Z4020,Z776,Z776⟩,Z1559,(R u101 Z2311 101),(R u64 (R u63 Z3215 63) 64)⟩,⟨⟨Z979,Z4097,Z979,Z979⟩,Z1771,(R Z2482 u128 128),Z3524⟩⟩,⟨⟨⟨Z258,Z3786,Z258,Z258⟩,Z1188,(R u37 Z1969 37),(R Z2777 u56 56)⟩,⟨⟨(R u76 Z539 76),Z3962,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1398,Z2179,(R u57 Z3001 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4038,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1596,Z2352,Z3321⟩,⟨⟨Z1014,Z4117,Z1014,Z1014⟩,Z1811,Z2583,Z3577⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
