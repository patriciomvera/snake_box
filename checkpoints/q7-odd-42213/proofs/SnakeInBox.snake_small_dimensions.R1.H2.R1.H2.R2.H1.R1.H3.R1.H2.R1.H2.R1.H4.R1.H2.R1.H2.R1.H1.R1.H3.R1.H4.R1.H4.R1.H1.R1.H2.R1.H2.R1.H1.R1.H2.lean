import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2753376 : Store4 := (node (node (node (node (node (lf 57349) (lf 8855234388183685070992) (lf 122060556427418) (lf 3178821)) (node (lf 5570224147) (lf 68723570810925) (lf 9445746397716005126304) (lf 126456051843126)) (node (lf 53328528793629) (lf 9445602264933595545776) (lf 139104127590605) (lf 53328528793629)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 8523849851) (lf 8560118009301034123428))) (node (node (lf 13221568645) (lf 846777897163456660) (lf 139103053766869) (lf 3211631)) (node (lf 117108525670533) (lf 139100905971885) (lf 56631493189671) (lf 117661971955796)) (node (lf 1351717) (lf 1026932878649892996) (lf 132507192058031) (lf 1351717)) (node (lf 11879686309) (lf 62127843418185) (lf 1153060608667254972) (lf 11879686309))) (node (node (lf 11208417415) (lf 31339772813353) (lf 69825498701911) (lf 1753174)) (node (lf 819742003734659206) (lf 69823216705567) (lf 7584161893) (lf 139654083887216)) (node (lf 810742502202318980) (lf 118211393151111) (lf 132507192107217) (lf 810742502202318980)) (node (lf 7449600047) (lf 132506252353737) (lf 141304224555201) (lf 7449600047))) (node (node (lf 112710479126669) (lf 12819341499) (lf 123710025162911) (lf 131951999451166)) (node (lf 86322065875085) (lf 105015911309471) (lf 132506789159081) (lf 86322065875085)) (node (lf 100616656707719) (lf 14631420108) (lf 549502932790951986) (lf 100616656707719)) (node (lf 62126769446953) (lf 6376054855) (lf 3178789) (lf 62126769446953)))) (node (node (node (lf 1204357) (lf 3959873587) (lf 68725718605909) (lf 3342663)) (node (lf 84672462880915) (lf 106115557187741) (lf 1876069) (lf 109964048269376)) (node (lf 53330676293661) (lf 9445602263833815416992) (lf 1135037413527748780) (lf 53330676293661)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 8523833403) (lf 8560118009301034107016))) (node (node (lf 13221666949) (lf 103366241058964) (lf 139103322218709) (lf 3187075)) (node (lf 954848892909928580) (lf 9298023808194401632412) (lf 468430992672604198) (lf 123159664394326)) (node (lf 55528894308389) (lf 56629748359175) (lf 1144046262788341934) (lf 55528894308389)) (node (lf 12684992677) (lf 62127843385361) (lf 69827176546398) (lf 12684992677))) (node (node (lf 1122313) (lf 3825655849) (lf 52232909938719) (lf 1966192)) (node (lf 120407194837147) (lf 69823216607263) (lf 7047258153) (lf 120407194837147)) (node (lf 30239724216359) (lf 1646665) (lf 9445818464107210014928) (lf 30239724216359)) (node (lf 16040468655) (lf 8855378520966094717072) (lf 3187075) (lf 16040468655))) (node (node (lf 113809185431687) (lf 35738222026781) (lf 122610245099679) (lf 123156577386536)) (node (lf 52229017165851) (lf 1581121) (lf 68727060930661) (lf 52229017165851)) (node (lf 127005875298439) (lf 7315497029) (lf 8389566565) (lf 127005875298439)) (node (lf 91882494582086001678942224) (lf 14967038103) (lf 3227943) (lf 91882494582086001678942224)))) (node (node (node (lf 2483101701) (lf 2213861519564692815892) (lf 68725987057693) (lf 3293515)) (node (lf 29139004465157) (lf 139100906021021) (lf 4280113054993776934948) (lf 125357211287616)) (node (lf 123705863954577) (lf 117111747322053) (lf 62129856897071) (lf 123705863954577)) (node (lf 1532079) (lf 14966972615) (lf 563017031416119356) (lf 1532079))) (node (node (lf 4764917767) (lf 279253966913945622) (lf 139103322218653) (lf 1277980)) (node (lf 30238650327047) (lf 35738356211759) (lf 62129454243941) (lf 126459138850916)) (node (lf 10773132750418941878276) (lf 12027736546106405347334) (lf 1974385) (lf 10773132750418941878276)) (node (lf 15906349229) (lf 114912858284177) (lf 1153061708313116862) (lf 15906349229))) (node (node (lf 110510650499205) (lf 4362543145) (lf 69825364418591) (lf 100066027552796)) (node (lf 837756402579759250) (lf 106115691405471) (lf 128108608659657) (lf 837756402579759250)) (node (lf 56628540203047) (lf 936859236700815496) (lf 9445818464106941382832) (lf 56628540203047)) (node (lf 16040452239) (lf 1744981) (lf 3260675) (lf 16040452239))) (node (node (lf 1187857) (lf 68723570860061) (lf 1843297) (lf 117659824472116)) (node (lf 88521357615255) (lf 292768064666533936) (lf 68727060930605) (lf 88521357615255)) (node (lf 26940786663461) (lf 14832771277) (lf 7852564533) (lf 26940786663461)) (node (lf 132504104607919) (lf 712777) (lf 3260715) (lf 132504104607919)))) (node (node (node (lf 4630683653) (lf 4279914871868140847124) (lf 105180088500219139439820828) (lf 3211615)) (node (lf 99516339626131) (lf 106115557073053) (lf 129757943210148) (lf 125357748158536)) (node (lf 123708011454621) (lf 125907571875973) (lf 69826438291503) (lf 123708011454621)) (node (lf 4094009381) (lf 16040714383) (lf 140754468831452) (lf 4094009381))) (node (node (lf 13355786375) (lf 12819292327) (lf 139103053652125) (lf 1490998)) (node (lf 100615985488019) (lf 69823350956079) (lf 7584161895) (lf 131956831289446)) (node (lf 125906229469349) (lf 127008023060679) (lf 508967238281003056) (lf 125906229469349)) (node (lf 4228243495) (lf 123709085556937) (lf 141304358904001) (lf 4228243495))) (node (node (lf 900799099506311300) (lf 106115288703145) (lf 123710025195735) (lf 100066161770526)) (node (lf 51129505521685) (lf 140200686117047) (lf 128108608430249) (lf 51129505521685)) (node (lf 10847144912193109417990) (lf 181425459019852) (lf 1007715) (lf 10847144912193109417990)) (node (lf 62125695688745) (lf 14295793812) (lf 3178761) (lf 62125695688745))) (node (node (lf 7674638256168252833928) (lf 35738221912093) (lf 123709890896033) (lf 116560447045686)) (node (lf 8191210140627843104918) (lf 106115691389105) (lf 13429788191944442740780) (lf 8191210140627843104918)) (node (lf 3837174995301750325256) (lf 13758931085) (lf 1892567) (lf 3837174995301750325256)) (node (lf 132504104607917) (lf 1794139) (lf 3326257) (lf 132504104607917))))) (node (node (node (node (lf 155655) (lf 3691421747) (lf 1810525) (lf 3342661)) (node (lf 10134659219) (lf 68723570810909) (lf 1153045214564843680) (lf 131953610063926)) (node (lf 35736342749201) (lf 9445602264933595545760) (lf 139104127590573) (lf 35736342749201)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 8389615707) (lf 8560081976655523119240))) (node (node (lf 11074117765) (lf 103366442524836) (lf 121510733455517) (lf 3285391)) (node (lf 117110136348821) (lf 139100905971869) (lf 61029808136231) (lf 123159530176596)) (node (lf 29140078370853) (lf 1026937276964839556) (lf 140203907735759) (lf 29140078370853)) (node (lf 12685025453) (lf 62128917192781) (lf 2089087) (lf 12685025453))) (node (node (lf 13355901063) (lf 3825655861) (lf 69825498701903) (lf 1835104)) (node (lf 963857191810515078) (lf 34638307647519) (lf 62129454227529) (lf 139654889193596)) (node (lf 1026915284316102788) (lf 963883583378350214) (lf 141303419347153) (lf 1026915284316102788)) (node (lf 4058562945784431820814) (lf 123709085524113) (lf 141303419248833) (lf 4058562945784431820814))) (node (node (lf 918828892453707908) (lf 12685107355) (lf 140202833862863) (lf 138549069316126)) (node (lf 8117414157133615939732) (lf 105015642808479) (lf 1080992019110461608) (lf 8117414157133615939732)) (node (lf 127004935774343) (lf 5436448837) (lf 1024117) (lf 127004935774343)) (node (lf 62125695639569) (lf 6376054807) (lf 3227941) (lf 62125695639569)))) (node (node (node (lf 1204359) (lf 3691405331) (lf 68725718605853) (lf 3162443)) (node (lf 1220629) (lf 139101174472891) (lf 59930162274341) (lf 116561118134336)) (node (lf 88521357631633) (lf 1613893) (lf 1957999) (lf 88521357631633)) (node (lf 163831125229612) (lf 4058707078566841466894) (lf 2072701) (lf 163831125229612))) (node (node (lf 1105927) (lf 1499191) (lf 123709890928797) (lf 3219847)) (node (lf 1237015) (lf 1564735) (lf 495453140528185382) (lf 138552827412566)) (node (lf 55528088969221) (lf 56630687948871) (lf 1080995317645164718) (lf 55528088969221)) (node (lf 11611185293) (lf 62128917192721) (lf 69827176546366) (lf 11611185293))) (node (node (lf 9740205138888510980100) (lf 35737953542185) (lf 69825364451359) (lf 2064508)) (node (lf 120409073885339) (lf 96111964126363120197550110) (lf 7584161865) (lf 120409073885339)) (node (lf 56628003282983) (lf 114912455614661) (lf 9445818464107210014896) (lf 56628003282983)) (node (lf 12819226791) (lf 6107619411) (lf 3195139) (lf 12819226791))) (node (node (lf 113810124972175) (lf 68723839311931) (lf 140202699612319) (lf 125355600674856)) (node (lf 34636831121431) (lf 35738356260913) (lf 62129722662989) (lf 34636831121431)) (node (lf 1035923583082487942) (lf 7315628109) (lf 8389566549) (lf 1035923583082487942)) (node (lf 106114751783081) (lf 122060220711062) (lf 3162411) (lf 106114751783081)))) (node (node (node (lf 4630585349) (lf 4279914871868140961828) (lf 68725718556749) (lf 3342667)) (node (lf 46732801187861) (lf 106115557138605) (lf 4280131071041755185188) (lf 139650862661696)) (node (lf 123708011454623) (lf 125907840344261) (lf 69826572574799) (lf 123708011454623)) (node (lf 12483674284) (lf 16040714439) (lf 563017031415988284) (lf 12483674284))) (node (node (lf 4765048839) (lf 252231819058266134) (lf 139103053717709) (lf 1294366)) (node (lf 47832447049751) (lf 35738356211743) (lf 7047274597) (lf 131956697071716)) (node (lf 10773348923201055662084) (lf 118211393167559) (lf 62129856946257) (lf 10773348923201055662084)) (node (lf 3288719399) (lf 132506252353743) (lf 141304359002353) (lf 3288719399))) (node (node (lf 110512261111941) (lf 106115288719541) (lf 69825364353055) (lf 105563585773596)) (node (lf 981871590655615122) (lf 140200686117051) (lf 128108608659625) (lf 981871590655615122)) (node (lf 56628540137479) (lf 1044945627757707400) (lf 9445818463007429755056) (lf 56628540137479)) (node (lf 8781505959783715618958) (lf 121510330671253) (lf 3293443) (lf 8781505959783715618958))) (node (node (lf 7674566190327676371080) (lf 35738221977645) (lf 53332690051105) (lf 123157382692916)) (node (lf 88521357615247) (lf 292768064666533920) (lf 68726792429645) (lf 88521357615247)) (node (lf 31338833174565) (lf 15906513101) (lf 2089191) (lf 31338833174565)) (node (lf 106114751766697) (lf 794709) (lf 3309867) (lf 106114751766697)))) (node (node (node (lf 4630814725) (lf 103916265447589) (lf 123709890978005) (lf 3318163)) (node (lf 117108525670547) (lf 139101174472877) (lf 1062977070777794724) (lf 126457259802696)) (node (lf 123708011454609) (lf 125908377247941) (lf 13503521126143398363182) (lf 123708011454609)) (node (lf 7315234853) (lf 8781650092566125265038) (lf 140754468831420) (lf 7315234853))) (node (node (lf 10134610055) (lf 855785096552431766) (lf 9298167940976811278492) (lf 1572928)) (node (lf 118208171532435) (lf 69823350956063) (lf 62129454243881) (lf 138553901154406)) (node (lf 125905424130181) (lf 118210990497927) (lf 508967238012370992) (lf 125905424130181)) (node (lf 3154436111) (lf 132505178579145) (lf 141304358772929) (lf 3154436111))) (node (node (lf 24740957921293) (lf 105565532897448) (lf 140202833862875) (lf 105563719991326)) (node (lf 51131384569877) (lf 106115691307167) (lf 132506789388489) (lf 51131384569877)) (node (lf 100617059377319) (lf 1695949) (lf 1007667) (lf 100617059377319)) (node (lf 35737416622097) (lf 120960574849172) (lf 3178773) (lf 35737416622097))) (node (node (lf 1204243) (lf 68723839311917) (lf 1153045214564942032) (lf 117659958689846)) (node (lf 8191210140627843072142) (lf 141300197744825) (lf 139104396091621) (lf 8191210140627843072142)) (node (lf 3837174995301750308872) (lf 15906611405) (lf 1892535) (lf 3837174995301750308872)) (node (lf 106114751733905) (lf 6376104027) (lf 3211583) (lf 106114751733905))))) (node (node (node (node (lf 141838207991812) (lf 3959857203) (lf 68725987057755) (lf 3211591)) (node (lf 10403094675) (lf 68723570745373) (lf 1153045214430625952) (lf 138550679928886)) (node (lf 53330676293663) (lf 9445602264933595480224) (lf 1080994217999302828) (lf 53330676293663)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 8389615675) (lf 8560118005452542083208))) (node (node (lf 13221601413) (lf 103366442524820) (lf 139103053766813) (lf 3342703)) (node (lf 117110136283269) (lf 139100905906333) (lf 495453140528414790) (lf 138552693194836)) (node (lf 55528357437477) (lf 1630279) (lf 140203907735727) (lf 55528357437477)) (node (lf 11879686285) (lf 53331750395921) (lf 69827243663423) (lf 11879686285))) (node (node (lf 13356032135) (lf 35737953558569) (lf 69825498701855) (lf 1867876)) (node (lf 50029859676187) (lf 69823216672815) (lf 62129454227497) (lf 50029859676187)) (node (lf 1026919682631049348) (lf 1035941177416278150) (lf 132507057660081) (lf 1026919682631049348)) (node (lf 11879702695) (lf 132505178546321) (lf 1157564759124345024) (lf 11879702695))) (node (node (lf 43432789811215) (lf 104466222637210) (lf 123710025097375) (lf 139648580960286)) (node (lf 8117414157133615890572) (lf 140200551768223) (lf 1049465172316979368) (lf 8117414157133615890572)) (node (lf 100617059360903) (lf 6241787981) (lf 958565) (lf 100617059360903)) (node (lf 62126769446929) (lf 52232641372183) (lf 3309861) (lf 62126769446929)))) (node (node (node (lf 9798992004) (lf 1482805) (lf 68725987057741) (lf 3195211)) (node (lf 29139004465171) (lf 103916399665309) (lf 4280131071041755430980) (lf 117660629778496)) (node (lf 106113677910173) (lf 55531042021381) (lf 69826572574823) (lf 106113677910173)) (node (lf 1433773) (lf 14027448519) (lf 68726792364093) (lf 1433773))) (node (node (lf 1543577607) (lf 34638441930791) (lf 139103322218701) (lf 1179664)) (node (lf 30238650327059) (lf 35738356244511) (lf 1071984270166769830) (lf 125359358771296)) (node (lf 55528894341157) (lf 56630687883271) (lf 1144046262788145326) (lf 55528894341157)) (node (lf 15906218149) (lf 123709085573321) (lf 69827176415294) (lf 15906218149))) (node (node (lf 110510650499207) (lf 4362543157) (lf 69825364418639) (lf 2080894)) (node (lf 120407194820755) (lf 96114251522628260181950494) (lf 7584161833) (lf 120407194820755)) (node (lf 30239321546759) (lf 128107132035271) (lf 8892402629997261095088) (lf 30239321546759)) (node (lf 12819226767) (lf 5839151123) (lf 3227907) (lf 12819226767))) (node (node (lf 96217938911367) (lf 33539064504349) (lf 122609976598687) (lf 126455112319016)) (node (lf 52229017165847) (lf 35738356260897) (lf 62129722662957) (lf 52229017165847)) (node (lf 1035927981531652230) (lf 3984911095072614285324) (lf 8389566517) (lf 1035927981531652230)) (node (lf 132503030849705) (lf 712789) (lf 3195179) (lf 132503030849705)))) (node (node (node (lf 2483134469) (lf 4279914871868140961812) (lf 68725718556701) (lf 3227987)) (node (lf 46732801122309) (lf 106115557138589) (lf 130307766132933) (lf 116561655005256)) (node (lf 106113677893777) (lf 125908377215173) (lf 69826572574767) (lf 106113677893777)) (node (lf 4094042157) (lf 13893165199) (lf 563017030879117372) (lf 4094042157))) (node (node (lf 10134560903) (lf 279253966913847318) (lf 121510330736797) (lf 1376296)) (node (lf 47832446984199) (lf 69823350956087) (lf 57731273498697) (lf 138553766936676)) (node (lf 99517413531813) (lf 127007486189767) (lf 62129856946225) (lf 99517413531813)) (node (lf 4228259887) (lf 123709085573265) (lf 141304359002337) (lf 4228259887))) (node (node (lf 110512261177481) (lf 101717107974313) (lf 105784551419033653416149022) (lf 139648446742556)) (node (lf 1286173) (lf 106115691372719) (lf 132506789404873) (lf 1286173)) (node (lf 10846928735012546469894) (lf 1044949476249747592) (lf 1007733) (lf 10846928735012546469894)) (node (lf 1450033) (lf 14765695172) (lf 3326211) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 35738221977629) (lf 436900847076114464) (lf 125356405981236)) (node (lf 105014166282395) (lf 292768064398032928) (lf 68726792429613) (lf 105014166282395)) (node (lf 3837174995301750325284) (lf 14832738501) (lf 2089175) (lf 3837174995301750325284)) (node (lf 132503030833321) (lf 696393) (lf 3326251) (lf 132503030833321)))) (node (node (node (lf 10000343173) (lf 101716973625493) (lf 139103322218715) (lf 3309933)) (node (lf 117110136283283) (lf 139101174472861) (lf 127558718357668) (lf 131954818023496)) (node (lf 864779649745649808) (lf 125908377182341) (lf 13503584176538181550126) (lf 864779649745649808)) (node (lf 7315365933) (lf 1712209) (lf 140754468700348) (lf 7315365933))) (node (node (lf 11208351879) (lf 1515577) (lf 1826911) (lf 1638472)) (node (lf 100615985488007) (lf 34638576148511) (lf 7047274569) (lf 139653412798566)) (node (lf 125906229502117) (lf 127007083520135) (lf 508966138500743216) (lf 125906229502117)) (node (lf 7449468967) (lf 132506252353741) (lf 141304224686305) (lf 7449468967))) (node (node (lf 42333143965709) (lf 4228358203) (lf 123710025195679) (lf 125354929586206)) (node (lf 88521223397525) (lf 140200686117039) (lf 132506789388457) (lf 88521223397525)) (node (lf 96218610196615) (lf 1794253) (lf 811059) (lf 96218610196615)) (node (lf 62126769446957) (lf 120960574849172) (lf 3211543) (lf 62126769446957))) (node (node (lf 1543675923) (lf 68723839311901) (lf 1013431976714698912) (lf 123157516910646)) (node (lf 1318945) (lf 106115557171361) (lf 139104396091597) (lf 1318945)) (node (lf 101716168319113) (lf 1695823) (lf 1761463) (lf 101716168319113)) (node (lf 132504104607913) (lf 4501428942933745877018) (lf 3277119) (lf 132504104607913))))) (node (node (node (node (lf 1106053) (lf 3557187603) (lf 53332555816989) (lf 3227975)) (node (lf 10403111059) (lf 106115557187765) (lf 6913040483) (lf 139650191573046)) (node (lf 35736342732817) (lf 9445602264933327044768) (lf 1135039063399170220) (lf 35736342732817)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 8523833435) (lf 8560118009301034123400))) (node (node (lf 11074183301) (lf 101167217803412) (lf 123709890928845) (lf 3252619)) (node (lf 810733704834072708) (lf 7084401006900703232156) (lf 495453140528414758) (lf 139652204838996)) (node (lf 29139809902597) (lf 56630687899719) (lf 132507191861423) (lf 29139809902597)) (node (lf 15906250925) (lf 62127843418129) (lf 69826438225983) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 4362543159) (lf 69825364451415) (lf 1884262)) (node (lf 87421711769747) (lf 69823216672799) (lf 7047258185) (lf 87421711769747)) (node (lf 1368103) (lf 1035945575865442438) (lf 141303419314353) (lf 1368103)) (node (lf 12819243183) (lf 132506252353681) (lf 3162371) (lf 12819243183))) (node (node (lf 87420906365063) (lf 1548349) (lf 140202833862815) (lf 109962437656616)) (node (lf 1302559) (lf 9371806279240076607646) (lf 1941613) (lf 1302559)) (node (lf 127005875364007) (lf 6241755205) (lf 958517) (lf 127005875364007)) (node (lf 91880723694654925561987088) (lf 423386199232135190) (lf 3211559) (lf 91880723694654925561987088)))) (node (node (node (lf 1409359877) (lf 33538930286629) (lf 53332555702301) (lf 3244363)) (node (lf 46732801122323) (lf 139100906021045) (lf 4280131071041755430948) (lf 123158187999296)) (node (lf 123705863954589) (lf 11953868503918762827780) (lf 62129856897103) (lf 123705863954589)) (node (lf 1532077) (lf 14966989007) (lf 563017031416119388) (lf 1532077))) (node (node (lf 2617434119) (lf 279253966913945638) (lf 123709890863261) (lf 100065222246416)) (node (lf 47832446984211) (lf 69823350956091) (lf 1908841) (lf 126458870415456)) (node (lf 55528894275589) (lf 12027664488512367419398) (lf 1144045712428351662) (lf 55528894275589)) (node (lf 12684992653) (lf 132505178595529) (lf 69826371108926) (lf 12684992653))) (node (node (lf 110512261111943) (lf 3825639465) (lf 52232641437727) (lf 86871887822876)) (node (lf 120409073901723) (lf 106115691405495) (lf 7047028777) (lf 120409073901723)) (node (lf 56628540153895) (lf 1044949476249747652) (lf 9445818464107209818288) (lf 56628540153895)) (node (lf 16040583343) (lf 12470404365078758055954) (lf 3252619) (lf 16040583343))) (node (node (lf 927837190414786694) (lf 68723570860085) (lf 9371950412022486253726) (lf 131952670539816)) (node (lf 52231030448159) (lf 35738221944865) (lf 68727060930637) (lf 52231030448159)) (node (lf 1384489) (lf 14027432133) (lf 7852564565) (lf 1384489)) (node (lf 106114751783057) (lf 794711) (lf 3244331) (lf 106114751783057)))) (node (node (node (lf 2483200005) (lf 4279896855820162596884) (lf 68725718491165) (lf 3178845)) (node (lf 10182981046450943836164) (lf 139101174472885) (lf 129757943210180) (lf 117661166649416)) (node (lf 123705863938193) (lf 117111478853765) (lf 69826438291535) (lf 123705863938193)) (node (lf 7315267629) (lf 16040845519) (lf 563013732344234044) (lf 7315267629))) (node (node (lf 11208302727) (lf 12416639127) (lf 139103053717661) (lf 1474612)) (node (lf 10256777031044682629126) (lf 35738356146207) (lf 57731273498665) (lf 139653278580836)) (node (lf 99517145063557) (lf 113812943986823) (lf 508967238281003088) (lf 99517145063557)) (node (lf 7449485359) (lf 132505178595473) (lf 141304358904033) (lf 7449485359))) (node (node (lf 756683911430455428) (lf 106115288719529) (lf 105785658228184424664121374) (lf 92369580261406)) (node (lf 51129505521691) (lf 106115691372703) (lf 132506789404841) (lf 51129505521691)) (node (lf 10847144907794660253702) (lf 1044949476249731208) (lf 958515) (lf 10847144907794660253702)) (node (lf 35737416622121) (lf 14765695124) (lf 3350935) (lf 35737416622121))) (node (node (lf 7674638256168252850312) (lf 68723839311925) (lf 123710025212065) (lf 109963377180726)) (node (lf 8191075032088930599054) (lf 292766964886405152) (lf 13429734148748914294828) (lf 8191075032088930599054)) (node (lf 3837174991453258285064) (lf 15906480325) (lf 2089143) (lf 3837174991453258285064)) (node (lf 106114751766673) (lf 794697) (lf 3211569) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 103915996881045) (lf 123709890977949) (lf 3342701)) (node (lf 99516339626117) (lf 103915996946589) (lf 1892455) (lf 139651399532616)) (node (lf 1008894837821505680) (lf 954875284611965060) (lf 132507192058063) (lf 1008894837821505680)) (node (lf 3984766962290204639244) (lf 62127843434513) (lf 139104060407996) (lf 3984766962290204639244))) (node (node (lf 13355835527) (lf 35737953558581) (lf 69825498701915) (lf 1736788)) (node (lf 118208171532423) (lf 69823216705591) (lf 7047274537) (lf 138554572243056)) (node (lf 125906229436549) (lf 127008023109831) (lf 132507192107241) (lf 125906229436549)) (node (lf 4228243471) (lf 123709085556881) (lf 141304224686273) (lf 4228243471))) (node (node (lf 86321394720901) (lf 4501284810151336230938) (lf 123710025162959) (lf 126454441230366)) (node (lf 103914654638235) (lf 140200686117023) (lf 128108474212521) (lf 103914654638235)) (node (lf 127005338443943) (lf 1794255) (lf 679987) (lf 127005338443943)) (node (lf 35737416572945) (lf 1761367) (lf 3277079) (lf 35737416572945))) (node (node (lf 5570207763) (lf 33538661785629) (lf 1153045214564941984) (lf 125356540198966)) (node (lf 35736342749213) (lf 7121298999747529801888) (lf 139104396091565) (lf 35736342749213)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 139653413519542) (lf 6789194545579406164104)) (node (lf 132503030800529) (lf 14967087323) (lf 3350935) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b1607f82b305e5 0xb1c363c5810b59 0xb4c16e81928d93 0x12a42ae823285a7) (w 0x1b3622286c88d97 0x1d2367c50d0b55 0x1a61b0806300d2 0xf5c27d80290641)) (q (w 0x342368c59907aa 0x8c206ec0dd010a 0x11741b046d38ab6 0x1b5e10182308dab) (w 0x16042c946d98166 0x8a40be82248db7 0x117c19983ea82fb 0x8de11b82248dbb))) (q (q (w 0x29436fc31707b1 0xb4416d81928dc3 0xb6e24384a485a3 0x11ea371c62b0c19) (w 0xa842ce46e58782 0xcec02346e78b6a 0x1ba61218216808f 0x191c375c5790c81)) (q (w 0x1bbe2c085a88ddb 0x1bc631a82590c75 0x16aa379c31107a9 0xcec1f546f58b02) (w 0x1be615a85ac8def 0x2da37dc5b50b39 0x7cc0c945dd8bba 0x159c10186e88dfb)))) (q (q (q (w 0x6fc0dd822e8dd3 0x6fe18883dc8377 0x84237fc3c10909 0x1842108c2190aae) (w 0x62c1ac85f30c36 0x155e04e82248433 0x32380c09d0019 0xa5c2ce47038676)) (q (w 0x1c1e133859c8e0b 0x17d60c585d70be9 0x1242384c2df01f5 0xa8c2ce470b8aba) (w 0x1c3e21b83d68e1b 0x1c461a9836f06a9 0x10e4389c4fd0b41 0x192426086448873))) (q (q (w 0x1c5e0ad823a8e2b 0xd8238cc4870921 0x139c2d0471b875a 0x1c7e2c385ac8e3b) (w 0x62a390c42d08f5 0x14342d745f38be6 0x13640b181868e47 0x1c9e218870c8e4b)) (q (w 0x1542394c3930a5d 0x1434252472b8b86 0x119c384472d890e 0x7f40c347098226) (w 0xa0c2c9472f89c2 0x29438047318822 0x1cce21a81be8e03 0x8ba39ac0fd05ed))))) (q (q (q (q (w 0x71417f4737856a 0xc5424e47398396 0x1cf6041800c8e77 0x18861ac86e30c41) (w 0x173239fc2bb05e9 0x1d0600285ef0c4e 0x125c24e81ad0a0d 0xa3c15081928e87)) (q (w 0x1d1e13e85928e8b 0x123a3a4c2030425 0x1094200474b8ab2 0x80c117474d8192) (w 0x64a3a8c23f0e9f 0x1752148c291054a 0x26411242a58bae 0x175e2c0858e8bab))) (q (q (w 0x1a0a3a8c2b50ea1 0x15223a9c67f09d2 0x15242848551034e 0x1d562788590834f) (w 0x16423abc1d505ed 0xa6416845358a6a 0x1d660868309060e 0x17362e785cd0009)) (q (w 0x72e0e581c50601 0x152c2a883730a11 0x1d6e13385928b9f 0x163a3aec5f50c49) (w 0x57c0c9475f86d2 0x1d063a0818a8ec3 0x8ba2f7c5ef0315 0x156424647638aba)))) (q (q (q (w 0x183e30783588ecb 0x64a143c2870325 0x1002146c29f051a 0x89214fc46b0192) (w 0x156c2d641a98352 0x17242e380048ecf 0x172615982348b8f 0x1da6045840307ad)) (q (w 0x163a3b5c31d0939 0x1dbe2b4876d89d2 0x8543b8c55b0b25 0x26c06380888ee7) (w 0x38e06480e28eeb 0x1dde27882810b21 0x1b8e1ac86e30c31 0x11f2143c293050d))) (q (q (w 0xc2c1ee477988c2 0x1df600f83568ef7 0x16b23bfc0fd05e5 0x123a3c0c4510576) (w 0x152a3c1c2170aba 0x8da3c2c55106e6 0x16a23c3c223004e 0x106c38d47898a1a)) (q (w 0xf541a8871b884e 0x1c041ec478b862a 0x1e363c58315006a 0x30e00480070185) (w 0x1cc1da83bf06c1 0x64c13280e10196 0xbfc2e181a10402 0x89405481190606)))))) (q (q (q (q (q (w 0xf40b282870446 0xf60058007006e 0x32e14482990325 0x164a070c487094d) (w 0x8062b58581082a 0xa260c781430445 0xa6628b85190431 0x1b221dfc50d01c1)) (q (w 0x157c1f3478f88a2 0x1e4e0f883068f23 0x12123cac5590949 0x1e6621687978772) (w 0x15a42748173091d 0xb420b9c487077e 0x1e6e181830903f2 0x120a3cec4610905))) (q (q (w 0x16423cfc3b308be 0x100c1ee47a189d2 0x1e962b186da8f47 0x7c40e9850b0b51) (w 0xc5432281730c92 0x18cc22883f10c7a 0xf5438080bd0076 0x1604127863707ae)) (q (w 0x191c25f857d0c82 0x18e416a823b0af6 0x1e923d3c23d0492 0x192c3d387a98806) (w 0x1c043d483d68f4f 0x80431f87a702ca 0x93c31b82490c72 0xa5431882670c96)))) (q (q (q (w 0x93c31b8297050e 0x8061f6863e82cb 0x5943d3c5770c99 0x16a20b2c2490c72) (w 0x16042be864108a2 0x192432686330a1a 0x170c2dd81130c96 0x72c39c86470b82)) (q (w 0x92431c823d02ce 0x18f43c6820082cf 0x50c39cc04307e2 0x20c1118641001a) (w 0x8ec2be8787046e 0x5bc0c682d502ce 0x18dc1248639047a 0x10c40544167849e))) (q (q (w 0x2c2e0859d0852 0xb3c0c940a9800e 0xb3c39c823a8f1b 0x16b239cc13d0326) (w 0x44c155863308a2 0x19242e183090602 0x19140a181730342 0x2a432585810e72)) (q (w 0x15f411182250c82 0x92431c823d02de 0x1c0b3824f0c6e 0x114436340a9897e) (w 0x1ce62bd864682e7 0x2a612486390152 0x8ec3c3873d046d 0x192c2e0859a846f))))) (q (q (q (q (w 0x19040d684510d8e 0x18cc0c9857d0446 0x8dc15582d7059e 0x8f42bb864d0152) (w 0x93c31b82490c72 0xfb432040a982ce 0x92411c8638846f 0x88211cc1650152)) (q (w 0x18f239ec01d003e 0x15ec0b5478787ea 0x19242e1830082d7 0x19140a183bf0342) (w 0xefe1f8863c8343 0x193432081a10f16 0x12fc2bb857d007a 0x5a401b80450c8e))) (q (q (w 0x88c112802702d6 0x59c05481470472 0x92431b863902ca 0x8f40b7863b049e) (w 0x2a627d859a807b 0x19e20b2c50d0ddd 0x15420b3c67b07da 0x120b4c4db0782)) (q (w 0x11641f5416b854a 0x8e60f882868343 0x1aca152c3a90a79 0x12aa3c5c4cd0992) (w 0x19c03b47ab864e 0x1ebe09f82268f5b 0x14e20d4c1a9044d 0x9f436d47b18a1a)))) (q (q (q (w 0x8e01180e48f67 0x1e023dac4870951 0x78c32447818b02 0xc540a141e38c5a) (w 0x1ee611383d90f6f 0x1eee1e084d506a9 0x1ef608982d1060d 0xf21d4c3a90c59)) (q (w 0x10a41eb403d84a2 0xa6c14581928f7f 0x1eee19e87ba8537 0x1f06342827d0ca1) (w 0x1f0e14981f90611 0x1722392c04f0e49 0x174c00245c98166 0x172e2e580048ba7))) (q (q (w 0x62a002c5d10009 0x17b40c545d18bd6 0x62e2f8818a8bd7 0xd622f6c60b06b1) (w 0x18441ac45f18c1a 0xd6630983588c17 0x17421e7c615079d 0x18a42f645d18c52)) (q (w 0x172e31585ca8bdb 0x17c22f5c62b0bd5 0x189c2f145f18c56 0x17a631385e88bc7) (w 0xf3a303c6270c0d 0x188c00243cf8c4e 0x62e311818a800b 0x182a2e9c61b0ba5))))))) (q (q (q (q (q (q (w 0x17fc2fc460b8c36 0x17fe1ae86d08bf3 0x1e0a034c00700d1 0x4a4249460d8252) (w 0x4a438582128c23 0x185623183608c27 0x1a6230dc3170019 0x1d02311c4cf0992)) (q (w 0x49c313c207040a 0xd5a093c211042a 0x18a61e084db062a 0xbda309c5710c25) (w 0x2cc118462b84ea 0x15a43d046d18566 0x185622d86148e17 0x1e0e28281b10b39))) (q (q (w 0x1b6616382430db1 0x90c3d0c2030429 0x1f1e15d82f28f8b 0xa92315c24d0c55) (w 0xd520f2c1e509d2 0x1a52152c3c109c2 0x182a34ac3ed07e2 0x1b123e4c44f0892)) (q (w 0x4dc11347cb848e 0x130426586988f9b 0x12cc26086b88d33 0x1e0e3c185988f9f) (w 0x1f462b185650d69 0x118c3e9c3b308f5 0x15942b386748fab 0xf541bb87828ceb)))) (q (q (q (w 0x84a3ebc4290b32 0x1e323ecc1290ae2 0xc2418181ef03ee 0x7bc16a830683ef) (w 0x16aa0f7c1f70536 0x9c11141f78a16 0xc3a144c2890f1b 0x15642c747db8c02)) (q (w 0x8923eec569091e 0x10fc38f42898512 0x1c7e0a780e0887f 0x1d323efc1e105ed) (w 0x2ec044474d88d2 0x2643f1c0c70fc3 0x1f9e12982228fcb 0x12a21bcc37900c5))) (q (q (w 0x11142d747e9829e 0x28c1eb47eb858e 0x1bca3f7c4370fdb 0x156c11747f18866) (w 0x17c02880788fe7 0x17e02687ac80a3 0x124a03cc2c10b59 0x2fc37b47ad8aca)) (q (w 0x1fd6274848c8def 0x15823fbc5810e15 0x16142c947f98412 0x129a3fec2710ff7) (w 0x16aa3ffc5110296 0x153a400c1b5036e 0x2002401c5ab0a16 0x6ce0da81b30fe6))))) (q (q (q (q (w 0x12a23f9c2530449 0xc425448058aba 0x201e243848e8063 0x1232018c02f0061) (w 0xa5c1114809890e 0xdac249480b84a6 0x16242d6449386ce 0x139c2cc480d855e)) (q (w 0x204615782f2901f 0x1b1a409c7650b21 0x2ac1f54815888a 0xc9421e83ea902f) (w 0xbd240dc0ab1033 0x16242d5481d856e 0xf641ba843a903f 0x147c19f839a9043))) (q (q (w 0x1ae236806b076e 0x13da19fc5b30b39 0x146a1dbc60b0c3a 0x9ac40844f78c4a) (w 0x189615c82f48c3b 0x1ee2166c5fd0599 0x17f6370809d0352 0x1ee6118855b0df1)) (q (w 0x1fce14a80a30fe5 0x20462b484f30b1d 0x12dc38f83870951 0xfaa254c14f090e) (w 0xc82411c0ab064a 0x20961eb83d906ea 0x1d1a413c009013a 0x7c40c947478822)))) (q (q (q (w 0xccc1b041f983f2 0xd8e1b1848c9053 0xd523dcc2b50f71 0xd3a415c04d078a) (w 0xd3a010c3550042 0xacc17a482d8646 0x20c604e83d8905f 0x8d23c6c78d0449)) (q (w 0x69a419c3eb0156 0x18407248358a46 0x13f4219859880c3 0x28c1468224906f) (w 0x76e0ed881c851b 0xcba40ec3770641 0x54c11948398066 0x20f613b85909077))) (q (q (w 0x20fe213841b06c1 0xbca1d2c3a508e9 0xeb42414475856a 0x1ba421c4651083) (w 0x1be07c80f7039a 0xf7207cc391068d 0x13ec2cc41cd8852 0x204e2b488128723)) (q (w 0x139c246484589d2 0x19ac260866e908f 0x1f0c16983029093 0x21360a880e09097) (w 0x1ec23dbc3170f6d 0x99c3d247b18972 0x1ede3db83dc909f 0xf523fac5690fe9)))))) (q (q (q (q (q (w 0x10a42d04851862a 0x21561e0855290a7 0x123a0f7c11b03dd 0xf5a42bc4870962) (w 0x16aa42cc3d50052 0x14942d845358a6a 0x28418b83dc90b7 0x16f41e3848090bb)) (q (w 0x117c1d6847c90bf 0x148c23185b090c3 0x219618a83d890c7 0x13f4416c0211059) (w 0x126a433c8550782 0xdd41ec4869862a 0x20841eb486b87ae 0x21b60ef82f49043))) (q (q (w 0x120a437c5810df1 0xddc28248718222 0x2fc1a083ea90e7 0x21d627d84988683) (w 0xc8243bc10f08fd 0x85243cc4fb09fa 0x21ee101856d047e 0x21f610a808b07b1)) (q (w 0x11f243fc4610ded 0x143437a48818772 0xbda442c2c71107 0x119423e4887820e) (w 0x222e22c84009113 0xbc2446c5c10e09 0x116c200488f856a 0x1d5613d87549123)))) (q (q (q (w 0x224e217810f08f9 0x21c244ac2b50461 0x6c4283487188ce 0x225e0f0853a8a0f) (w 0xd3a44cc3af0aa1 0xccc1d784db062a 0x227619a83549137 0xd5a44fc38f06a1)) (q (w 0x10a41ea48a18782 0x10a42da85989147 0x229e21e847c914b 0x89a454c2550449) (w 0x612455c2550272 0xddc1914185809e 0x20d2456c34f0042 0x20d62db835b0766))) (q (q (w 0x1bf2296c1c90a59 0x7b40c346fd83d6 0xe41a3415f82be 0xe4e1a783570726) (w 0x22be1b583fb06b1 0x22c615f82c50431 0x222a044c09d0111 0xee41b0488b883a)) (q (w 0x132c35c48b3875a 0x9840c948b5897a 0x22de2ce85990362 0x1cc2313c6270429) (w 0x109c37947318b02 0x7441cc852a9173 0xdfe1bf833083a3 0xbca1ccc0a50f99))))) (q (q (q (q (w 0x1b3a295c27d01fe 0xddc18f47cd856a 0x160422085a8863f 0xa1c16987928883) (w 0x22623c9c84b0f86 0xdcc24b45238a46 0x1c76133871c9097 0x16723bdc08b0ef5)) (q (w 0xe3c2424899886e 0x1ed625987b4871f 0x22ee27e83bd0aa5 0x22f62df829d0871) (w 0x3823eac5b70fa9 0x135c0af48bf8966 0x17fe21085fe82bf 0x1842396c4b10e59))) (q (q (w 0x130c0f246118ae2 0x76e08181da83cb 0x1f5a261c56d0e61 0xd9440847318b6a) (w 0x1e4e2dc87928faf 0x1fd20f7c5c103dd 0x15c430647f58982 0x204625b87188c1b)) (q (w 0x18d2433c5bd10cd 0x12dc38f425184a2 0x1f162b387c48e3f 0x230625f84c90d61) (w 0x1d02386c4370e19 0x6d412e807d0062 0x8cc0ba82170426 0x230e0a782030e9e)))) (q (q (q (w 0x230c0ba81950425 0x85a461c14f0406 0x5dc10188c3001e 0x230e097821682ef) (w 0x1682462c14f0465 0xf0c24248c786ee 0x1d8e3b184a69193 0x12920dac1b7036a)) (q (w 0x1682193c487064e 0x1212150c4ff0542 0x170c1e0842b0232 0x17c430c84568b43) (w 0x2bc105823288af 0x1acc263869c815f 0x1d2c38546198d32 0x143416385ae8d33))) (q (q (w 0xe3e1c7847e8e97 0x8c4117802f016d 0x10402283ea816f 0xd401c83ea9197) (w 0xda42768218919b 0x16a21b4c491091e 0x16aa2c3c587088e 0x113410c46d38da6)) (q (w 0x12cc34048cf888e 0x93417948d18cfe 0x1762469c2bb020a 0x174c2f248d58b8e) (w 0x17a40aa45e58266 0x157425341558bde 0xfcc31f48d78466 0x231e1ba88c691b3)))))))) (q (q (q (q (q (q (q (w 0x60246dc129042d 0x18f200fc187003e 0x12b21d4c6490752 0x185c20c48dd8ec2) (w 0x5c2f248df8bda 0x14da2f2c213042a 0x238628985a90702 0x1dca28dc1b70a35)) (q (w 0x1a82471c4150126 0x1a5634a869707ea 0xd0a1ccc2550731 0x53c11743438072) (w 0x1a860a781788d2f 0x93c34bc2030d2d 0x1b5e12186d691cb 0x16ac363844b0531))) (q (q (w 0x23a6278821891cf 0x1a82475c2c70469 0x46c24246a18492 0x23be1e6856091db) (w 0x18d2478c08b0f89 0x3fc39f48f3807a 0x1ee605987b891eb 0x23de01480850019)) (q (w 0x216247cc767045d 0x91c44748fb8852 0xf961f28234911f 0x6660cc819d091d) (w 0x1cda0cec42b0fd9 0x17723f6c14f100a 0x12a2e5c20b0b96 0x178c2f745dd91aa)))) (q (q (q (w 0x10f447c45e38262 0x1fb41f288f8900b 0xd121f2c14f056a 0x144410c48d5808a) (w 0x23fe2c0859091fb 0xa62480c2b51105 0x13ac10c4903880a 0xfc1a2490589da)) (q (w 0x110c28b85a8807f 0x1dd605c87748887 0x1246095830d0921 0x1bd2483c2af103d) (w 0xf0c23e45338a66 0x242e0dc81789213 0x24362f7814d0b99 0x163a487c1e105e1))) (q (q (w 0x862488c58307f6 0x7741784913832a 0xc1a48bc27b122b 0x17ac2f3430784ae) (w 0x163c1b285368bcf 0x179c0ab436589de 0xc1a2f3c51502af 0x1e54367430785ae)) (q (w 0x11443dc46cf8a1a 0x179e2f385ae8f2b 0xbca3dcc0ed05e5 0x156425349198206) (w 0x247628687891237 0x247e0dc81c1094d 0x1605b80050bbd 0x2de094848702ed))))) (q (q (q (q (w 0x14ea0bbc0950b99 0x1c9a1c0c3890702 0x13d42c845df8b7a 0x24862c285908e4f) (w 0x248e09482750421 0x2496139812d0421 0xd3a393c27b0e4d 0x17ca493c4d50782)) (q (w 0x136c2a949298412 0x116c1b0492b89f6 0x24861358920925b 0x24be195814b0431) (w 0x24c616782d50325 0x3e007801702f5 0x1e2499c1bd0bdd 0xadc2f740798b12))) (q (q (w 0x16fc3474935855a 0x53c25549378b7a 0x24ee28181409273 0xbca49ec1e10a79) (w 0x18e206dc0db01b2 0x16143fc493f84a6 0x190c08986328ff3 0x250e0ea82fe9283)) (q (w 0x18e24a2c0bd0475 0xaf422b49478aee 0x142222bc8b10432 0x1741b648b186ee) (w 0xa2e14586fc80bb 0xc2418182cf0df9 0x1d14172885a8613 0x18c404986368dfb)))) (q (q (q (w 0x252627088548127 0xcfa4a5c2470c71 0x1c6219fc5b30dfa 0x7d40c945b38242) (w 0x46432d46fd83da 0xb840c9494d821e 0xa2c18342e185c6 0x26404f800c8517)) (q (w 0x160c1fe43078c62 0xf04270855087fb 0x7f42708393129f 0x25160b0894492a3) (w 0x1704089828b0611 0x61c26e81448517 0x14542d5430982fe 0x16ac28d82f092a7))) (q (q (w 0x255640082f08a37 0x6024abc5150a71 0x14ba00fc01f028a 0xafc2f74145875e) (w 0xe462de839092b3 0xbfa4adc35d08dd 0x1d943b64115822a 0x1db640089568ecb)) (q (w 0x127424c8029063d 0x14440a884a68053 0x144627788e8863f 0x107c474c42f06c1) (w 0x14f41c1853892af 0x21de21888768707 0x12124aac2b912a9 0x1054318495d877a)))))) (q (q (q (q (q (w 0x80c11f8894882b 0x257e15d8722912b 0x1672177c2ef0a79 0x1c7430649618522) (w 0x147c2a8471d8422 0x125c49d849c8a3f 0xc6409f849c9277 0x1e2e3c5884892c7)) (q (w 0xa2a424c04906a1 0xf04495428b84ae 0x259601a80589257 0x7e12b815b003d) (w 0x259e35984b90d61 0x167228fc3af0a3d 0x13f41b04969884a 0x201e25b880692d7))) (q (q (w 0xa62212c4250b3d 0x25b62d685a9055e 0xeb44b7c46508f5 0x196032838a92e3) (w 0xdce2cc83730f05 0x84a1c5c50f11f9 0x941bc41238246 0xde62de88ba804b)) (q (w 0x24aa2ebc5630bad 0x15c446148bb8b7a 0x1a8625f86a09187 0x1dda248c56f0921) (w 0x15b441e456f8ada 0x20f62b688e28eef 0x219a3f6c2450fd9 0x5440da48679176)))) (q (q (q (w 0xf9612283e4836b 0xc9a471c23f0f41 0x107423d4327896a 0x149c2a844b588ba) (w 0x1e6436a4527875e 0x10c40878877071e 0x1b561c98548871f 0x5d219fc467067d)) (q (w 0x1d7428e48fd8976 0x1d7608486308a3b 0x1202495c28f0511 0xc9442443b5876a) (w 0x199e311866692e7 0x230433584b30cd9 0x12e425f866e8cdb 0x199c263866a8cdf))) (q (q (w 0x117423f46238c46 0xeb44444667883a 0x191425986468cd7 0x1d163a2859c9113) (w 0x14840af834311b9 0x1f3c4b3415f8322 0x230612686368f9f 0x1a6a46ec0ab1129)) (q (w 0x1c7234dc69d0972 0x4bc313469d8252 0x4be2b889250422 0x1cec49d80270399) (w 0x1c3a013c4d1062a 0x14842a841cd8136 0x1c3e44c86308c4f 0x1cea312c1d70c49))))) (q (q (q (q (w 0x15ec31c471d89a2 0x62e0c582cc8e77 0x17ca0e3c1c70325 0xc82166c26d04fe) (w 0x81410a436f86de 0x24961f786429133 0x236a49dc42910a1 0x232431645718ae2)) (q (w 0x9d417980fd020e 0x1b44319838f0c62 0xfc431e82430406 0x18fc1f786430852) (w 0x238a1c7c2b507da 0x20342f348c984e6 0x22543a880b507c6 0x16f432488c9056a))) (q (q (w 0x193424f816f071e 0x159c1f786430ae6 0x9c2b88644871f 0x18f4321838f0c6a) (w 0x18fc31d83f107de 0x1cec121820307da 0x1c1c3e240278c6e 0x1e641b0438f8c6e)) (q (w 0x2504421866707c7 0x15c62e084710c66 0x18fc2e08429071d 0x2494013873b07da) (w 0x99c13a870e804f 0x179e21b8960871f 0x217a333c35b12b5 0xc6c1b0470f822e)))) (q (q (q (w 0x171c2ed80968637 0x171c00b82128b8f 0xfbc3df86428f33 0xfb431f80270116) (w 0x20362078218804f 0x1214273839d1279 0x1dec30948438b32 0x1dec108469d8d3a)) (q (w 0x13da309c1290c26 0x2442e944f78bea 0xc8445145d3811a 0xb362e982cc8643) (w 0x230a02dc05b033d 0x10841ea419f8122 0x5600a81328ba7 0xc023bdc2031189))) (q (q (w 0xb9a42fc1fd04b2 0xf6a173c18d031e 0x2cc31943db903a 0xb9617288b69187) (w 0x18423a0c12d0e81 0x10a434e46118616 0x1f5234ec4290e0e 0xfc434f48b78852)) (q (w 0x94c3c681428d3f 0x2232405c2971016 0x2741ed488d8852 0x224437280d10012) (w 0xcfc45b836108b6 0x19344958837114a 0x8ac214870d04b6 0xf6e4a3864c867f))))))) (q (q (q (q (q (q (w 0xd82448c29b0b39 0x18f245bc4210866 0x15fa193c647064e 0xfc431e894f0a42) (w 0x22440fe83df0456 0xc22462c5a30852 0x1c5c27080c312ca 0x7bc498801f02b6)) (q (w 0x6340fe82570516 0x7c4628638803f 0x7e1ef84291122 0x10a42ff896b0b31) (w 0x56e41b892c8187 0x10a406186e50c9a 0x10a43ea869e8187 0x1674148811c83df))) (q (q (w 0xe5c4a781ed03fe 0x7bc37f86e512e2 0x216419041ef8852 0x1fc41df428b8852) (w 0x1a6a184c4290f06 0xeb423d4321916a 0x1a7e04180a68d37 0x25ba41bc3b908f5)) (q (w 0x53c05b48b58766 0x18dc0518630816f 0x201c0b888be918b 0x135428f41718aca) (w 0x1ec428681708a3f 0x201e0a7891c82e3 0xb6a407c80f0f61 0x161a287c50f0656)))) (q (q (q (w 0x1e643e248c98a1a 0xb9617285b08f33 0x19221d8c3b11139 0x189a44ec6470972) (w 0x29a313c74503da 0x4e40134085810a 0x1a7431b48db8e3a 0x23cc49b86350c8a)) (q (w 0x2236446863a923b 0x19b41f78925123a 0x1ab405b86729257 0x19a635786690cfa) (w 0x16f431a869d0c89 0xfbc33a86690c6e 0x15fa334c2510cda 0xf042de85510a4a))) (q (q (w 0x3f42ce82670eae 0x10a42de86ff0e8a 0x24ac1288669124a 0xcfa2bfc3df077e) (w 0xba42de88f308ea 0x3f42ce82670c72 0x24ac33484290dfe 0x24942de857f09ca)) (q (w 0x1394214839089cb 0x19b448e4391924a 0x1b52272c92507de 0x15fe27d831509b6) (w 0x1394150880b0c75 0xf042bf84290722 0xf7c49285bd077e 0x15fe38387c689cb))))) (q (q (q (q (w 0x22d425ac4b506c1 0xf6c2bf86698c66 0x15fe2de88f30852 0x1bfc07e84e50fe2) (w 0x10a42de83bf0782 0xe461c8822b124a 0x1bec42182670e69 0x119c31944e583c2)) (q (w 0x142c15580ff0b62 0x99c29c82f105ee 0x193445286fb09ce 0x78438684290c62) (w 0x19ce483892e8cdb 0x18ea33ac80f0c99 0x19d2184c3090b82 0x10a432481e109ca))) (q (q (w 0x249418488f30cde 0x19ca272c3910c6a 0x3842c384ed09d6 0x193428687b10e5a) (w 0x24942da83910cde 0x1924322863503c2 0xe44492830909ca 0xd5c01c834e8613)) (q (w 0x249449d83be8723 0xc26323830909cb 0x6e40aa812d06d1 0x161c3918079065a) (w 0x114436c872d01c2 0xda624385650a1a 0x149c0ad801f0c99 0xefc27086e50e0a)))) (q (q (q (w 0x24dc31d889103fa 0x2494214830907de 0x5bc2878368803f 0x19342b886490c8a) (w 0x1c1431b415b8e62 0x1434193815b06d3 0x18ec2e087310c9a 0x7c3e786450c92)) (q (w 0x7e18489250852 0x30e2de81ef0185 0x1fc41e089710969 0x20dc285832682b7) (w 0x16d4233878305ca 0xad4159864d0c66 0x1c8a0f7c6450852 0x19a2172c72d07c2))) (q (q (w 0x30c3f883c10f2a 0x91c21482e90b7a 0xb94398864c864f 0xefc193864903de) (w 0x249400f83090c8a 0x16f4214815a83df 0x7fc2f3811c82b7 0x16bc285894f03da)) (q (w 0x1b9421e86ff05d2 0x18cc15d85bd0852 0xc2406183bf02b6 0x30e492801f05d2) (w 0x1ec20ffc1ef07b5 0xcb40aa890503ba 0x1cb428780e10b0e 0x5bc15c82af0a1a)))))) (q (q (q (q (q (w 0x191432482e50c92 0xc240f780c303fe 0xd8200fc889003e 0x2422061c3af0776) (w 0x139400f40e1822e 0xb3c132401f8c8e 0x7be013801e83bb 0x7fe49285bd067d)) (q (w 0x192432685b50cd9 0x92132c8f30c6a 0x1dc0398351034a 0x249444681ee80e7) (w 0x18cc3ca81fe80ef 0x23cc0f7815b0afe 0x1fc41e0807705d2 0x16f421486ff01fa))) (q (q (w 0x1ca0adc3bf124a 0x18b41e18067009a 0x13631880fd020e 0x13417a82b50e75) (w 0x18c419e88f50c66 0x27405280a3001a 0x19240f082650f7e 0x7c0ad88f30c6a)) (q (w 0x1dc49283bf03de 0x19e0c88744809b 0x13642de83c10c4d 0xd0c10d818280e7) (w 0x14841d984ad02be 0x16743a286270dfa 0xa84033876109ae 0x1dfa033c5bd0852)))) (q (q (q (w 0x8740c1407784ce 0xeb4398852d0e4a 0x58c0278355095a 0x2940068073067a) (w 0x136421487bf013a 0x7bc02683bf00e7 0x7ba026c925003e 0x249400f83df00ce)) (q (w 0x19e02686230c32 0x714256833d0e01 0x1d1429087bf0aa2 0x10a43c585bd0782) (w 0x1340f78073095e 0x13600f892500ce 0x20ba033c07d0b8d 0xcf41a7407381fe))) (q (q (w 0x174c04e800d1166 0x4fc49284290f6e 0x125c46d850303de 0xefc38e831509a2) (w 0x1eba00fc01f009a 0x10f42d7404d814a 0x56e0a4890c80fb 0x1e820afc4e70eed)) (q (w 0x106c23e41918ada 0x131429c41a588ba 0x8e43de41c589d2 0x3420f7c7c30f36) (w 0x3c4043826301be 0xf220ffc59d010f 0x86e1ae835f0bfe 0x86c1e0885106e5))))) (q (q (q (q (w 0x7c31f421b883a 0x3211cc3ed043b 0xd3424e8265827e 0x190443f83eb0696) (w 0x11ec11c83c106e6 0x33c15380f1019a 0x6c423f8113021e 0xa8620e859d0b32)) (q (w 0x15e446a81d30325 0x150434a835f07d6 0x3cc15083c90a8a 0xd7c06780f101ea) (w 0x11fc088821b06ba 0x16642ce81b108f6 0x222c32040cf883a 0x18da067c239019e))) (q (q (w 0x90c31c40f18422 0x484078863701e7 0x16741b9849d04ce 0x24c2be834b069a) (w 0x4740ff870507d6 0x11ec1e183c108fe 0x37e06f859c81e3 0x11fc11b888b01e2)) (q (w 0xd12078c41d019e 0x21c06883eb0016 0x222a043c59d04c6 0x37e20e847f01be) (w 0x21a078c0f10f0d 0x107423f835f0af2 0x21e06f888b019e 0x37206fc21b0d29)))) (q (q (q (w 0x1efc3388401051e 0x167431f841d003e 0x21c20e847f019e 0x21420040cf81e2) (w 0x83434a87bf10b2 0x11ec06f8117019e 0x216043841d08fe 0x3c41e1821b0c7d)) (q (w 0x116420e847b010a 0x21e1008640810b 0x1902067c2390c81 0x37e11c80dd8afa) (w 0x16aa078c45f0d35 0x117c42040f59236 0x7fe16386d683a7 0x18fc31b80930f89))) (q (q (w 0x37c31c84310852 0x12542cd829704ce 0x23341a883550646 0xd84078845f0852) (w 0x214414800d1166 0x15e427140f18b82 0x1fc428088ad09fa 0x16641bb8351009e)) (q (w 0xcec1dc85c1085a 0x165a078c0f1001a 0xa7a10dc5950aaa 0x13a42f242398846) (w 0x9ac467428f89e2 0xa04091429f84f6 0x4fe09f876a8247 0x13e2150c40506b1))))))))) (q (q (q (q (q (q (q (q (w 0x1442153c5f50c3e 0x126a167c5850b06 0x854090855b02be 0x1a8a0afc2770422) (w 0x17ba108c3ed003e 0xbc2172c32f0c0e 0xdac46f430984ee 0xc9e37184548647)) (q (w 0x712196c2b50da5 0x100c10d41c583c2 0xcfe185848b07ba 0x22021a1c517064d) (w 0x2540024345885e 0x86204ac203011e 0x23c0bb434b870a 0x1bc1ca80f6811f))) (q (q (w 0x109c3cb406f87d6 0x5de15f881e81ef 0xd3625388390949 0x11fa1dcc1130f39) (w 0x106c23f43c986e2 0x1b221f0c45907b7 0x14d44474405887a 0x10be2b18581056a)) (q (w 0x201a22ac5810edd 0x22c3d1448b8976 0xa143b68218892b 0x9c620b840b04e2) (w 0x9840c682dd0551 0xb7642587428553 0xe061c085130ddd 0x17d428882850b21)))) (q (q (q (w 0x170c1e388ec896b 0x2384138870a898b 0x9c627485810bae 0x164a272c7710fb1) (w 0x78447e44ed8ab2 0xc260f0830889f3 0xd82280c1cf0e51 0x2572281c4350846)) (q (w 0x170c42f4513884e 0xa14278821a8a43 0x960d5802489e3 0x13b2296c27d110d) (w 0xce449344ed8806 0x14d621183d68673 0xf5a2a0c42b08f9 0xa5c2834545813a))) (q (q (w 0xad411f82f28a0f 0x40c436457184fa 0xd6c1af843a8aff 0x161605d800c8877) (w 0x12022cac007014d 0x7c429745998f52 0x8240ad459d8a92 0x16762ce855282b7)) (q (w 0x7c60f8829b0151 0x1bd214dc2470659 0xad42d545c7858e 0x179624387f48ba7) (w 0x7c2018c0311075 0xc9425241f18b7e 0x17fe1e188708bcf 0x20a230cc20904bd))))) (q (q (q (q (w 0x6bc031461f86f2 0x6be2f383ea80c7 0x16522f3c5c30a25 0x23dc20045958016) (w 0x3343f0462387aa 0x189e2b188fe819b 0xa3a07ac50d01e9 0x164c2cb85590062)) (q (w 0x158c25c87c5011a 0xa3e14182430406 0x68e13081a3038d 0x1742009c013061d) (w 0x320e3c2b7055a 0x167a130c2650ed6 0x4f43f342658866 0x18ea09ec931050e))) (q (q (w 0x1e1c31f425184a2 0x165e2138360855b 0xd5a296c1df0a59 0x19b618886698776) (w 0x164428d836b0c41 0xfec2c085630f4a 0xe242b185810b26 0x164228dc6f50d8e)) (q (w 0x65e13d82f1032e 0x1c3a310c427106d 0xb5409e466f8862 0x2a62df80a8827b) (w 0x248a16ac5bf1121 0x15b409146718496 0x7be2e181ee8247 0x2da272c56909c9)))) (q (q (q (w 0x130413840b7896e 0x12de3c0863284e3 0x1e0432646738c9a 0xece1d9839a8ceb) (w 0xa04313819b0e91 0x10642eb419b8ac6 0x16042b18511096a 0x10662f6861706b2)) (q (w 0xf5a25ac5bd10a5 0x41c43646178136 0x11841e4879c8cfb 0x117c22c83608793) (w 0x66e121819a8d2b 0x1a6e12682771231 0x6e60dc81c10955 0x20b20e0c45d07b5))) (q (q (w 0x21721bac34f06ea 0xc741ec43db8856 0xd161a28828863b 0x326064841f0801) (w 0x198a34ec41b10a1 0xc9441946a3858e 0x12cc40446ad8fda 0x66431346af8aca)) (q (w 0x16dc372419989ea 0x17b62f687da8da7 0x1bfa36ac5690e4d 0x25b236cc5c30226) (w 0xafc30c46e3919e 0x12fc35642bf8b12 0x5b22c4c2b5029e 0x43c2a0416d806e)))))) (q (q (q (q (q (w 0xbbc2c8454188ce 0xfa177c3a109de 0xa240fc403f872a 0xa260fe829703e2) (w 0x1f120f8c1f11175 0xa1c31b43958506 0xe161c284a4850f 0x18da1d0c3c112a1)) (q (w 0xd9c3af4297852e 0x12962de872086cf 0x56a071c42301c5 0x2164006415b8416) (w 0xb9617287e88417 0x284277c09b0019 0x1ab605086de8c33 0x152c2a981cf0289))) (q (q (w 0x73c297414585f2 0x32622e80c8839f 0x3217cc09b0fc5 0xbe637b82f90d5a) (w 0x14640a881b50385 0x11fa0dac2c50376 0x13920ddc1190856 0x18441ee41c38806)) (q (w 0x6fa22ec4030b1a 0xcdc1a741bf884e 0x13961298636866f 0xd42103c20711dd) (w 0xd42022c045006e 0xdec28440438086 0xccc22f839a86f7 0x152e14186308737)))) (q (q (q (w 0x12122c6c2830c4d 0x15f4043461191d2 0xcd619a89268d5b 0x121624183ff0909) (w 0x1bee01b80350475 0x152427a84db0c89 0x105c205850b0432 0xb2416085930dde)) (q (w 0x158c31386c709ce 0x7740fc45498b02 0x94c2fe830101a6 0xaac13382830c6e) (w 0x18c422886c70a92 0x11c408989410c96 0x16841e085c301be 0x152c31b40d386fa))) (q (q (w 0x164c133830304a6 0x16042b186c70556 0x120c201843d0c96 0x37c32680d30dfe) (w 0x34e2d083c10b86 0xc2c18a86af0c89 0x147c1c984e70c8e 0x7f4270894f1292)) (q (w 0xf042e1836101a6 0x1422069c0870aee 0x15ec297859d031a 0xf042e180df034e) (w 0x77634e835f0aee 0xd9c27987d700b9 0x6643778299082e 0x160436384870582))))) (q (q (q (q (w 0x18c4322862d0c8e 0x1354319864b0c9a 0x1f4421e81dd095e 0x1a7437286d9098a) (w 0x15dc06983f90836 0x21c2d085c301be 0x34e28586f480bb 0x15f4324805d0c81)) (q (w 0x1b642bb846e80bb 0x15f40438621084e 0x170c02e835b06ba 0xf841b0405d8c92) (w 0x18f20eec79f0a26 0x1fcc31b405d80ba 0xb04164821883f3 0x190c1f780dc84a7))) (q (q (w 0x74006435d80ba 0x84610886a88727 0xb2a1f0c40d1205 0xd82165c5eb0bf6) (w 0x156c3bb445188d2 0x1834045845c898b 0x32094c1290fba 0x17d222ec85d0c2e)) (q (w 0x131410a44d584f6 0x144e2308876898b 0x1a620e1c1c30c25 0x1842297c4e90ad2) (w 0x6c42844549890a 0x167604e82288363 0x17ee27485690ec9 0x8c4117802f0129)))) (q (q (q (w 0xac428e40958406 0x56c11a42b1856a 0xcfc297415b8462 0x85219fc4e91026) (w 0x8fc2b886db01b2 0x8fe13e856d0406 0x1d4c25885691011 0x183634186810cfe)) (q (w 0x18da27cc14f09f1 0xc6c1ea4295852a 0x184628687ea8637 0x18da309c78d0c6d) (w 0x22cc23e46218de2 0xb1420c46998d3a 0x1bd40bb8365089a 0x16042b185870dde))) (q (q (w 0xb1605d83ea82ef 0x18da0cec19d0c6d 0xef425240a38146 0x12962b68772877b) (w 0x18da09ac1350c6d 0x89c31b42238446 0x8961128636844f 0x18da149c2930c6d)) (q (w 0x88431b42298452 0x29e10680a68443 0x18da04fc09f0c6d 0x27431b40998132) (w 0x2960528636813b 0x18da12cc2590c6d 0x5f431b4137826e 0x95612a863682fb))))))) (q (q (q (q (q (q (w 0x50209cc1390c6d 0x87c31b4141841a 0xa8e1518636843f 0x18da2c3c6e70c6d) (w 0x6a431b46d98e7a 0x1b9e3f786368353 0x18da378c7e50c6d 0x17f431b46fd904e)) (q (w 0xa3614686368bfb 0x18da37fc7010c6d 0x22431b47018f26 0x1b8637086368113) (w 0x18da382c8ab0c6d 0xe6431b47079152 0x177e2ef86368733 0x24a386c93f0c6d))) (q (q (w 0xc1c31b4093841a 0x17562ea8636860f 0x2302387c9630c6d 0x4fc31b4721841a) (w 0x7be0f78636827f 0x1a7a013c20d004d 0x151431b469f841a 0x141e28386368a8b)) (q (w 0x18da290c5210c6d 0x155c31b47259062 0x4f609e86368aaf 0x1652130c2610c6d) (w 0x13431b420d841a 0x16562ce8636809b 0x57a144c2890c6d 0x14341a6459d8ace)))) (q (q (q (w 0x112c1294637890e 0x2004489425388a6 0x238429c891104ba 0xd9437786f50c4e) (w 0x106212ec5810ac6 0x114c19382c10592 0x1c5442242c98896 0x185a193c6450c92)) (q (w 0x16342eb86310806 0x192c432864509d2 0x106632686490f7e 0x10642a284030edd) (w 0x160443286450c92 0x10663df864b0c9a 0xd3c1ab803904c1 0x9ac26a40398e4a))) (q (q (w 0x13162b684c484c3 0x191a26ac4e904b9 0x188c1b046178af2 0x22e442c869f0dba) (w 0x1bfc43f843d0c47 0x94111472790fe 0x96c2a3807500c6 0xfac152882b0076)) (q (w 0x170c1e0833b119a 0x170c08e800d004b 0x15f41e086e508fa 0x1b84393843d1172) (w 0x18da031c54507aa 0x1abc27585f10c0a 0x151e229844b00eb 0x198a2f8c5e50d85))))) (q (q (q (q (w 0x1b0e2f885470bca 0x1adc32e88850d69 0xf7c07886490d86 0x1b0e24f87cf0692) (w 0x1a44359850d0535 0x252c31d429b8d6e 0x112c03a86488d23 0xcb203ac64d08a6)) (q (w 0x199432d86610a1a 0x1b0c14d869100ea 0xfac055834907be 0x1f3c21e800d0676) (w 0x18343424075893e 0x1a0c2a386588537 0x1f3c03a86870cfe 0x151418580630aea))) (q (q (w 0xd241ef86e107aa 0x185c24f857d10a2 0x83431140638e4e 0xd82031c43d00c6) (w 0x1d619d86dd0342 0x11f42e180250239 0x22e42be83c10dca 0x198a012c3d510b2)) (q (w 0x6862f881650e96 0x1adc32e86c90d69 0x192424f829b0342 0x1a8c34241a18616) (w 0x68214dc1650b5e 0x63c13188730b3e 0xa6c32640d181a2 0x1a408e80f10c92)))) (q (q (q (w 0x142c294818d0392 0xd8445988610736 0xec01280d10802 0x3403a83e9006a) (w 0x15d442c83d5014e 0x185c24f857d10a2 0x188a012c0631172 0x20c36e836108b2)) (q (w 0x2e45c800b0a8a 0x2c012887f0415 0x18cc0ff864c8017 0x1d405580258c72) (w 0x6742ba887f1172 0x2174006857d0016 0x2e1eb800b0136 0x2522031c58111cd))) (q (q (w 0x155c2e181fd0362 0x1a611e88f30d22 0x1d62e181fd1291 0x1a4a053c7a50c95) (w 0x29c33286550f96 0x5f413381b100ea 0x2ac05d8025054a 0x100c21588290aea)) (q (w 0xd8436e808310ca 0x10a4213857d0836 0x204432e40d18016 0x1654090864d11d6) (w 0x170c0a7848305fa 0x3442fe825b0c6a 0xf64185802500d2 0xeb422f80ab0176)))))) (q (q (q (q (q (w 0x21943e8857d0aea 0x106c1b086dd0106 0x1a60058429084e 0x1d6c18585b30b29) (w 0x19fc46886850b02 0x943e880690d0e 0x15d42be84290806 0x219405d80ab0af2)) (q (w 0xd8436e808307b2 0x191c00584270836 0x115435c40258af2 0x1a635d86bd0d62) (w 0x1afc16385470e45 0x17c436040d18cc6 0x1794342417d8d6e 0x10620c6c67f0d06))) (q (q (w 0x15d436e8083004a 0x2c213841b06c2 0xd444668392804b 0x68618a8865031f) (w 0x19720c7c3d3031d 0x19220d8c6b50b8e 0x3440e4c6af09d2 0x1f3c0c6817d0362)) (q (w 0x6842ba834907be 0x142c03483d90616 0x3443f803b0736 0x6840c783d9062e) (w 0x1b7422f85790afa 0xd8445988290aea 0x109c20d84290806 0x34a034c0250016)))) (q (q (q (w 0xec32f839b058e 0xf6418b800d10fe 0x1aec35e8681031e 0xf04012800b0852) (w 0x15e436e857500d2 0x3462be833308be 0x1bd4163871f0cad 0x191431c864d0c96)) (q (w 0x10a40608035054a 0x226c2ba80250016 0x15f419986dd00d2 0x1b7c006403581a2) (w 0x21fc068c333031e 0xf04012800b006a 0x34201ac45f00d2 0xd428583b30076))) (q (q (w 0x1b741e080250016 0xd84034833308be 0x2e005841b084e 0x9620e842d1051) (w 0xd61e085c30771 0x1bd4363840b0685 0x105c3d240698f4a 0x5da034c27d00d2)) (q (w 0x65c46740d18882 0x1fa2069c5810d8e 0x178a0bbc22f0aba 0x1f742fd87fd0036) (w 0x21e4451417d89d2 0x63600584b511f6 0x192c0c7c0df0c71 0xc9425188328343))))) (q (q (q (q (w 0x5de0a781768363 0xd5a0ffc14f0ea1 0x7ba105c4db0186 0x104425241ef8226) (w 0x101c406429b8506 0xbf61f78640854b 0x1a7c1f583438c86 0xd841ff8865003a)) (q (w 0xd3c1b883c1075e 0xd5e26d831506a6 0x1ba4342829b0ca1 0x2194045857b01e6) (w 0x10ec1a3871d0242 0x11c41ab83df003e 0x175c37486848537 0x19042ba857d0c9a))) (q (q (w 0x48427384fb0116 0xc5424e849710ca 0xa6e14d840309b6 0x190a1b8c4290421) (w 0x170c1d043938536 0x219400e80568743 0x3e41d084830236 0x170c31483c1062a)) (q (w 0x7600e886480af 0x15c31d872102bd 0xd84325808b066a 0xe4c34e842710ca) (w 0xd5c26d831506e2 0x190a02bc29b0ace 0x15e14d80570016 0xf5402b820d10c9)))) (q (q (q (w 0xebc19b4057862a 0x13bc43240f986c2 0x214421a842301f2 0x57e18a84db00ae) (w 0x108c0af801d0415 0x7618a805710a2 0xc5400e87250019 0x3e41dd839080af)) (q (w 0x74387831500ae 0x23341a9405789b6 0xf541ff83430676 0x1c3c02b869d001a) (w 0x136c18a801d0e4a 0x18d41248638803b 0x3e617d814480af 0x4f609e84e50475))) (q (q (w 0x2194370809d0019 0x57e2db8862828b 0x182106c44500f1 0xcc0aa4061886a) (w 0x112c229835882ab 0x1564302834c8537 0xbee40f85ab0bd6 0xbe3a7802f0dad)) (q (w 0xcd62ac88470b3d 0x33a19bc42d0e25 0x21a1abc64d0aea 0x74c1f14371803e) (w 0x2ac36b4393810a 0x10f423d802507d6 0x18cc16386490e46 0x170404288b30772)))))))) (q (q (q (q (q (q (q (w 0x205a1d0c0cf06ae 0x156c23d8231004a 0x143439185ab087a 0x10b403e847a875b) (w 0x170404286dd06c2 0x89404180f080fb 0xeb411e807d0c26 0x18cc16383a1052e)) (q (w 0x1924459850d0772 0x1704067808506ae 0x253c28088ac80fb 0xa5c29084e100ea) (w 0x8f407980570512 0x15e0f883c10b82 0x1d40fe861f1159 0x1704042800b09c2))) (q (q (w 0x1c4a03ac1f10782 0x3c60428829004a 0x2404181430451 0x1b741cd803b0182) (w 0x13f445683610a7e 0xa5c078859b09fe 0x15c03a86350d2e 0x127c03e83c103e2)) (q (w 0x21400585a30456 0xe4c4a082c70226 0xd5c23885c1019e 0xfaa004c0cf0c2e) (w 0x11941da403b8d3e 0xf5c1c6803a80af 0x117c47d81bb08f6 0x1704214801f0c82)))) (q (q (q (w 0x1d61fa863e8077 0xee01d80090559 0x1f1203ec8230955 0x24c31f408384ce) (w 0xd8404188c68127 0x228c3df80850116 0x7c320803b0b82 0xda201dc009055a)) (q (w 0xec2e0863f0852 0x1f7a004c0090f0e 0x18ec324864b04ee 0x18ec2be894a8077) (w 0x3061cc82008107 0x68c0c084e1077d 0x1bfc10f81610476 0x93412883ed0c7e))) (q (q (w 0x20c320894b047a 0x5cc31940cf8c76 0x7c32582ab05c2 0x18fc4a5823d0352) (w 0x3c631d824d07da 0x64c00682630111 0x3c411d871702c2 0x33c0d485770c9a)) (q (w 0x9441f6863f0182 0x20c320894b047a 0x12da044c63b049a 0x584326823b05c2) (w 0x89409a86ff0aee 0x7c32580890446 0x20c32083ed0c7e 0x252c1268251047a))))) (q (q (q (q (w 0x15dc33940898c76 0x20c32040bd817a 0x7c06e408387da 0x15dc33a40c19296) (w 0x15f432080c10c96 0xe6400680b90c66 0x94412680830c7e 0x2f4044863b1296)) (q (w 0x304325857d0c82 0x18ec4a580830c7e 0x15ec44e40838112 0x2e61f680dc8113) (w 0x2f631d86ad1295 0x304090852f0c95 0x894113864504ce 0x224324823d0e0a))) (q (q (w 0x252c12680bd0106 0x612060c2510c76 0x191409c83bf09be 0x192c2bb864d04e2) (w 0x15f43188641003e 0x30437f80a302c2 0x9340418649017a 0x18ec11e894b04a2)) (q (w 0x241c15c88ce817b 0x1434441816506ca 0x1ce4060c5810eaa 0x18ec32685310112) (w 0x6941b040898ac6 0xbac06940cf837e 0x180a069c26b03ae 0x5d4009814b04c2)))) (q (q (q (w 0x1c641b380d302f6 0x8a438381210c6a 0x99c13e86310146 0x33a009c3d10b02) (w 0x18c41e080a30cd6 0x25b41f0840b0c86 0x3f415788cf0dde 0x1e0431982f705e2)) (q (w 0x160405e863b12aa 0x17c00640cf8806 0x1463ba810b00a2 0x190c4b68111114d) (w 0x14431884110816 0x1462018581078a 0x41c205861d0dc5 0xb8c4a2405f8b02))) (q (q (w 0x18c43ba828d001a 0x18d412a839900be 0x754028862d03be 0x189c4aa84f3019e) (w 0x1e043198013014e 0x191444484870332 0x18ec05e8349003a 0x191c32585810ac6)) (q (w 0x8042bd8649077e 0xdc4326864b0112 0x7431e401387be 0x190a028c889097a) (w 0xfdc31e405f87ee 0x29e00980dc8113 0xaac2be81730c81 0xb6432682d70c66)))))) (q (q (q (q (q (w 0x190a067c0df0c96 0xfb437540d387e6 0x164c13b80a681e3 0x168c067863b0ac6) (w 0x127c028410b8b02 0xf840ce864280a3 0x9f413b826b0c62 0x19c400941738c76)) (q (w 0x41c06d806903d2 0x11cc2fc88df01fe 0xbc41b588af076e 0xfec0b982f30c4e) (w 0x14640cb85170216 0x158c15586c70dea 0x168c067863b017a 0x4e05c863f0b02))) (q (q (w 0x2e632284c70c79 0x1ce2009c0130e71 0xaac00986f50a1a 0x1da42c940138f4e) (w 0x36e2958630819f 0x19ea085c6cd0c65 0xd420b9c00901be 0x62431a40c38186)) (q (w 0x4e609c863482f7 0x6420c2c44d08ad 0x18d2067c56d019e 0xe2427b41898e5e) (w 0x1d9c0c9c5d30323 0x5c03341a38ab6 0x18c407f8632802f 0x424082864e80cf)))) (q (q (q (w 0x4263ae8642820b 0x6a62bb82e9014d 0x158c27983670d5d 0x29e2bb80a68377) (w 0x100c17685330bad 0x3f41ce84810b32 0x16f421c869483bf 0xcda0f8c2a30cde)) (q (w 0x7c0b3423b8b7a 0x138431a42518cf6 0x98e236834084ab 0x15a144c4b10a1d) (w 0x12ec3ff40578222 0x92e12583088223 0x82a122c24509f1 0x2c433420b8632))) (q (q (w 0xa8e28c884c851b 0x13120ccc5650331 0x90405b42af84ee 0x9062c08954816f) (w 0x162215cc5550669 0x12c431b42d7848e 0x4a609481c285b3 0x18d20f9c1f30c69)) (q (w 0x4d431a41f583ea 0x7ae0f58634826b 0x18d20fdc1fb0c69 0x137431a41fd83fa) (w 0xb8e269863485c3 0x18d2175c4df0c69 0x136431a42ed89ae 0x95e12b863485ef))))) (q (q (q (q (w 0x18d212cc2590c69 0x15431a41ed83da 0x13e027863480ab 0x18d209bc1370c69) (w 0x58c31a415d82ba 0x4ee09d863482c7 0x18d2029c0530c69 0x60431a416182c2)) (q (w 0x5fe0bf86348303 0x18d20c3c1870c69 0x5bc0a141838306 0x5060b781408287) (w 0x138a12dc16f04b5 0xfb4068416f82de 0x5f62b4817c81a3 0x502184c1390939))) (q (q (w 0x50624e8497035a 0x68a0d6c1fd030d 0x8c411a8209037a 0x160415a85d30daa) (w 0x6b612b81ac8347 0xc020dec29d12d1 0x9dc43d425784b2 0x87610e864a866b)) (q (w 0xb22094c4e90251 0x1434441816506ca 0x15640d742c98b02 0x1c8c2d580ab087a) (w 0x6be28682c70dae 0x2172139c2731229 0x9dc0e143378a06 0x4a21a0c4c9049e)))) (q (q (q (w 0x20f2094c4c9049e 0x58c256435784ea 0x22c19f4163867a 0xfc07d433d8f8a) (w 0x136c334403f87d6 0x206436740fb8626 0x201416b43138e46 0x7d40bd4371829e)) (q (w 0xad4217851a83eb 0x6c00c86e8871b 0xe4e13788988033 0xd2a1ccc51d06c9) (w 0x16ac16d86ef123e 0xb6e2c084870532 0x15b427a812d091d 0x9540b081ac8697))) (q (q (w 0x53c3b14161809e 0xe6e22f87d2835b 0x1a2c00480df0cf1 0x5dc0d881ac81bf) (w 0x4e443a41ad858e 0x57402c41b185c2 0xe863cf836080b3 0xeb608983c90382)) (q (w 0x7060e0846506c1 0xece241871b08fd 0xd821dac0f70c2a 0x57c2d8845b1172) (w 0x7041cb846e82bf 0x179c2418485034e 0x2c40a986ca834f 0x15f431c43298652))))))) (q (q (q (q (q (q (w 0xede2ba8086872f 0xd120fac13503e9 0x38408b8355083e 0x190208bc3c300aa) (w 0x4521a2c3ed0aea 0x11ac08f411583f6 0x15440b48361078a 0x149442d85cf0f0a)) (q (w 0x148c38082870552 0xa4c14a82970b72 0x1924265863c823f 0x3fe07f862a82d3) (w 0x8e04f80230451 0x225a053c0a70c71 0xb3c29c42a9870e 0x128419584a3040e))) (q (q (w 0xc1e6815907ce 0x85401987908007 0x49a019c0970b9a 0xca007c001001e) (w 0xcc2001c5e90006 0x1f22019c37f0552 0xcc1f3844f0732 0x53413085f30c12)) (q (w 0x156c2af8149029e 0x9ac05986d10b92 0x25e13787fa8067 0x2ce31985ff0c59) (w 0x992093c5730c8d 0x22c1bb87c504ce 0x536219886b07aa 0x18f20acc08b055d)))) (q (q (q (w 0x196a10ac64b0fe2 0x40608286530202 0x14ea082c3f906c1 0x99615585a71286) (w 0x13da09dc13b0935 0xb8c24c41b7836e 0xad446e83128553 0xb3e1e08778855f)) (q (w 0xd8209dc3190275 0x16f41de80850736 0x7460e885b08633 0xc6e22c845f0635) (w 0x17ba198c4150c7d 0x30a1bfc26f0502 0x14c18b835f0666 0xc6c18c40c3866e))) (q (q (w 0x20a414643378852 0xa362de808506f2 0x12012c02506e9 0x16101808d0122) (w 0x1732181c2d10605 0xc0a056c0b1015a 0x2c63ac810d03e6 0x32050c0a10639)) (q (w 0x98c00641f3863a 0x117c2cb831a8607 0x6040b6817a8637 0xc7600d85ec82db) (w 0x69a1afc8b30a81 0x170c1e0801d076a 0x1b6c1918590834f 0x1dd400643238b02))))) (q (q (q (q (w 0x7ac065437587b6 0xed2058c7590162 0x3141fe40cb8b76 0x41c2b840c58892) (w 0x84c1668216820f 0x19342b886388427 0x119c16f81d0842f 0x74605588c30e12)) (q (w 0x14343d5822d1105 0x14c027800c845b 0xb36101879880a7 0xb7e31e801d0c89) (w 0xd1e1a78391068d 0x7660ec890b12a5 0x159c1c98495012d 0x5ce0b9868c812f))) (q (q (w 0x1e416080e904bd 0x1e62c0826f040a 0x1aaa06fc0df0d49 0x2432540e982e6) (w 0x28431841738342 0x2fc05d8283001a 0x19342c0803f019e 0xfc437640a18aea)) (q (w 0x13a40508644819f 0x5cc441825d0556 0x18cc31d84610226 0x143424f81af055e) (w 0x19041cb85750c9a 0x6862be80f28143 0xd240b486490142 0x190403a805f019e)))) (q (q (q (w 0x10a418c40a187e2 0x170c08c81dc840b 0x946128868484bf 0x225437c87b90129) (w 0x17a04ac24d056a 0xa6a160c63b02e6 0xdac19486c902d6 0x163404686330b26)) (q (w 0xeb414183950122 0x17c12f85c30c62 0x2842b3824300ea 0x160431d80cf097a) (w 0x19042ba864d0582 0xa2a067c641072e 0xd2402f8337029a 0xe5c03a86410142))) (q (q (w 0x5a03ac6410c96 0xcd43a4802f012a 0x159c15a8895047e 0xe5c13b8581049a) (w 0x15d432680cf00ea 0x1aa200bc3f10c82 0xd8c29b407581d2 0x79a04ac56709d6)) (q (w 0x14dc29c85f70756 0xd82050c2a70bd6 0x1fc406181cd0606 0x8e41af40cf8e9a) (w 0xfb400f80de81d3 0xe1206fc21100ea 0x174c17d85af0ab2 0x145c197414d856a)))))) (q (q (q (q (q (w 0x52c48d85a882d7 0x3dc0e0414b8a32 0xedc35340f78766 0x79e17588688383) (w 0x3da108c40d0541 0x3241b040f78226 0x32621581bf0cd6 0x44e344805d0ced)) (q (w 0x1e220dfc1fd0e55 0x220c1b2856f04a6 0x16042b3850d0972 0x90e08c80ca8473) (w 0xd1c22d831106c1 0x32608780c884a7 0x743698835107d 0xedc326425f84aa))) (q (q (w 0x13443be81408517 0x156c2b741418e3a 0xd5c31841238246 0x2f431d800b0c7e) (w 0xa8600b863d006a 0x20a41f580210b09 0x43c44982cf083e 0xf04230887f0542)) (q (w 0x1b6a010c0170c7a 0x146a150c5670662 0x8431982bb049a 0x192400b863d04aa) (w 0xa62153c5750c9a 0x1bd4209840900f2 0x12cc1a587a50f8e 0x2c31f82a7090e)))) (q (q (q (w 0x8431982bb049a 0x192400b863d04aa 0x1a5203cc5750c9a 0x95402a811701f6) (w 0x3ec34d862c81f7 0x18cc15d80790c8a 0x192412a80210542 0x193400b863d0016)) (q (w 0x74c2a440218aea 0x18ec03cc5c30232 0x15d432682a10042 0x18f432483c10016) (w 0x1e43184021802e 0x8413b82830c76 0x192400b863d0782 0x193426186308043))) (q (q (w 0x1fc16640798aea 0x121c3e280310ac2 0x742bc86471112 0x80c1f9863f05be) (w 0x3542be863901e6 0x18f4324856700f2 0x15d43268581002e 0x41203cc0210c86)) (q (w 0x153416d83bb075e 0x163c28584e709e6 0x110c3038211069a 0xa8c243837f0bea) (w 0x15e431c86471112 0x160412a85670afa 0xa0432085750c9a 0x9dc31d81fd04de))))) (q (q (q (q (w 0x5c31e801d05be 0x192403c88d90c86 0x8632080210c86 0x144c04988e3072d) (w 0x18f42de800b0ace 0x2f41784079802e 0x193431d86330576 0x8ec1b0407f8aea)) (q (w 0x21421882910736 0x1e403f41058b7a 0x7b4082863104ea 0x5cc146863b03aa) (w 0x192c00b863d04aa 0x15f423a863880f3 0x42412685750c9a 0x1fc06788d880ff))) (q (q (w 0x15d432688d30c66 0x190c32580170c7a 0x1904324802100f2 0x14096895880ff) (w 0xc43a481b50b9a 0x121c3e28091011a 0x742bc86471112 0x15d4326856705be)) (q (w 0x80c00b863d0c82 0x190c31888d901ce 0x3cc31c864900f2 0x8403f863b06ba) (w 0x3e2002c0170c82 0xc1428f82d109fe 0x1d3408680b106c2 0x15d400288bd053a)))) (q (q (q (w 0x5c31e82550c82 0x1fc31d85bf03fa 0x1632480210c96 0x54c3a4820d0e81) (w 0x23e4048808d02a2 0xb7c2bc86470f8a 0x159c31883f30c7e 0x19341638445002e)) (q (w 0x149c1b0408d8aea 0x16fc21b81bd05aa 0x4b44994091917a 0x1d2410687eb011e) (w 0x18fc47c802f0f8a 0xa7405486450122 0x18cc22282c7011a 0xd7431c80f3000a))) (q (q (w 0x159c03f863b03fa 0x18f412a85750c9a 0x1e4321864b002e 0x1632086490042) (w 0x51c45f816b0f69 0x173403d80530306 0x17ac2f781210c0a 0xc40cf81b50426)) (q (w 0x15e43238889090e 0x19042ba864d0ace 0x7f400b863d04aa 0x9fc13682030c8a) (w 0x18e413386490152 0x9d431d835d01e6 0x8432580050c62 0x150c1c7402f802e)))))))))) (q (q (q (q (w 0xd541d78361084a 0x30c0e680530e06 0x9541f9863f042a 0x190c32580170c7a) (w 0x236203dc26700f2 0x1ec31d81fd0122 0x1e43218005005e 0x192412a80210c96)) (q (w 0x1632080170c7a 0xe5a010c5791139 0x18f400580930f8a 0x130c326402f802e) (w 0x3203cc6410aea 0x20a42368263058a 0xf6421088b7062e 0x18e4478807b87ae))) (q (q (w 0x1e432582150afa 0x18f4017864311b2 0xbe3188641002e 0x1429880210c81) (w 0x110c45b82b880f3 0x25416c830f06fa 0x14341e8819f090e 0x64273836c80ff)) (q (w 0x540f383a3081e 0x1fc32280a10266 0x17ac2f086010c0a 0x191c28681b50ba2) (w 0x1e437481210af2 0x1ec31c808b0406 0x5c31e82150afa 0x1432085750c9a)))) (q (q (q (w 0x18ec0b986430c96 0x18ec0b9864311b2 0xa0c136827504fe 0x684318802f04ce) (w 0x22740d740158c82 0x37431c85790c8e 0x5431980050a62 0x5632085750c9a)) (q (w 0x6606380bb00dd 0x45c00c813b0019 0x139c274864505d6 0xabc31d817304ba) (w 0x18e4298802110fe 0x118400a810f0afa 0x18f42bc86470a1a 0x15d43268005002e))) (q (q (w 0x1bcc1b040198c82 0xbe423684690a06 0x190400a88d90043 0x6432180170c7a) (w 0x3840ed862c8033 0x1b3c07a843d02aa 0xaec483827312be 0x192c0b984310c76)) (q (w 0x22742868239035e 0x5c31e86eb0c8e 0x14c432085750c9a 0x643198015000a) (w 0x2b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10960903368291275250983251076266721139850265512013155388390159122065178628),(2,61578422951976),(4,139103321989175),(5,123709488275657),(7,19275915458049791562120600571586355205),(9,12819292285),(10,1013357198916886568),(11,598069),(12,87416946204712),(14,132506520821961),(15,16980287575),(16,968391031363199133),(17,8117414157133615767604),(18,5132024102819174781986969403130057),(19,139103723774005),(20,8560320691077555454101),(24,31435871780643096209276935),(25,94295812902629903164557681732942546756180024054063135),(26,8892344071655152689311),(28,70126147105815334437290036),(29,76171181937598936929083424),(30,15099961385),(31,569519521387264314457717989526),(33,7674750865950549016711),(34,936859236566360199),(35,64987179143083960426365063),(38,1031441425005322292),(39,110510113611816),(40,132505446195303),(41,110510717607976),(42,110510650499112),(43,9445746396615620681873),(44,60452748093337568881442856),(45,32643210955081356404826129),(46,1013416031312281672),(47,1835081),(48,64382863906313925882445969),(49,314474552710721133830688047135),(50,33248928387619565296934929),(51,86871888109601),(52,2576175535806965506194185419735069),(53,8892371093253319286929),(57,2398328961401165701149),(58,963838496421363776),(59,851268844621643832),(61,76472491149955874713493652),(62,67103315584016754831310871),(65,16174809145),(66,1153060607929049303),(67,1753300),(68,1638497),(75,7859195749650670223413),(76,86321663205428),(78,117107988783156),(79,86321663090740),(81,117108525670452),(82,117107988668468),(83,12885344308),(86,1787959290716413956),(87,391843957598109715),(89,9445881507352817156112),(91,4280108551391263760425),(92,15302459497),(94,1572921),(96,314474553190503136026113531969),(98,37782326473742124616769565),(100,8301994210401518330004),(101,9408852904619508506784),(102,986406526565646483),(104,38388006967750141697253431),(105,1835093),(109,5755947136689090527263),(110,1499222),(111,1139528361791193152),(113,66196547783641049131622548),(116,9408852904619508228253),(120,1892437),(121,12214280245),(123,9445746392766927610015),(125,596756318240729447622268559400),(127,292763116058697757),(128,864778000343506977),(131,38388006751547119590678545),(133,711638568502304823),(136,508963389318750249),(137,8301935614672255844406),(138,58337681405931762861875240),(143,5172611206155225509463818109321268),(145,4612194955975163486249),(147,2089062),(148,7858875987482875699241),(151,250083535194077072818136317958),(154,95118829191208),(155,90718635196456),(156,125905154768936),(158,8449478081103512387636),(159,1044961021926613044),(160,571997517012268459160481734697),(161,1026915284114505769),(162,1031441426146181172),(165,4685941425714630090793),(166,21103725755664602350473020748891275308),(171,30829748429675369062522886),(172,5497692743296858128437),(173,18740416487085179190558724),(174,96218475716648),(175,633902378027517757306911137982),(176,8892235973168259457064),(177,8781695141206379520040),(178,572025879736934494),(179,117661972742198),(180,16107765865),(182,574473698252265859756737200168),(183,1080992019110461481),(184,4685981960860659916841),(185,15101075580),(187,31435871654545605244936233),(189,8560118009300698333224),(190,20771479603946580095619379956856193053),(191,6789194543930004275240),(192,8560118009300832780328),(194,21103441779643301547947994440788197420),(195,8560118009300832550952),(196,72845197092194933309243432),(197,38083487868852574695555102),(198,9335137992516717682876),(199,2072630),(200,33854018585813373099032620),(201,21103969164386584899639153138088656940),(203,37783433390964441904250925),(204,4686036001857030864941),(205,572025875844210733),(206,123709353599028),(208,14428872757),(209,2576175538527270028809979585552406),(210,8302021238599640678559),(211,5111763977345156036496301869244576),(212,12281454644),(214,4503227284614795707067855928631327),(216,1139543212244238376),(217,571987942693019695),(218,38387232159433359519793199),(219,33854018585804027250221100),(220,468430990793498671),(221,563017030543646797),(223,72846562326919316090921000),(224,14228111444),(225,527400239504812618151795007529),(226,4612194985665198825513),(227,1751935993403244575),(228,1080932636958695492),(229,9445602263833815408807),(231,1144045712428351679),(232,5192928280498898865038376628051991),(236,314473646385417401823291318280),(238,9445818456958974992544),(239,5192853998652575074272923622055969),(241,131951059410985),(242,4612194980715517452305),(245,106114751782952),(247,8892344059559383654452),(248,76473450434696947499671604),(249,1031441422589509766),(250,72846340749789057327202344),(251,131400163344446),(252,959372835784204340),(253,106114751537192),(254,132504104607784),(255,4685936901221664596009),(256,1736791),(258,9335137992517187461333),(259,4501528025423814238227),(261,8892362087702929145989),(266,117111746691144),(267,76773504723357473976877085),(268,3320765255823988736044),(269,68726725247036),(270,8322211924),(271,103914923008052),(272,846777896022474804),(273,103366442385460),(274,103366442254388),(275,101166076821556),(276,103365100077108),(278,2576175538829575279709226740949047),(283,1753173),(284,4686036006804967039007),(285,1139543211977056444),(287,4686035980413466746909),(288,4686035980413802315823),(289,9408852904619508506781),(290,4169428067157797052452),(293,4612194960923569856553),(296,117659959001142),(297,42373848454192669013187199460074701001),(298,132506789158952),(299,77378373754336014173110312),(300,106115287646248),(301,105565532897321),(302,4686036006805437251688),(303,631425591254523737340808601640),(304,1842040971433844782),(305,118211392823431),(306,32071438946926878123630532403470663743),(312,572025879736918045),(323,106115557081140),(324,508963389520404559),(325,1736830),(327,309519165776192822588979085341),(329,106115557072948),(330,106115556941876),(331,139101174472756),(333,1837538473331490847),(335,314474552415622775944287592494),(337,4685941425715099918383),(338,29319882571365127322697757),(340,1062976521021718568),(342,1736904),(344,274853519207739438184538759212),(351,571990141984759834),(356,21104030021522241047149958414679572511),(357,19345137664825822487609374),(358,2352967506086147290346875735130118),(359,72846082657524706085961887),(361,140200686117036),(363,67103315660577396190797865),(365,2576175536109455283082613892792364),(366,9298240004618901397700),(367,132505446154312),(368,132506789388328),(369,128108608659496),(370,1159778962943551258738346680586494669800939526),(371,1144019320927789214),(373,128108474212392),(374,132506789404712),(375,2535603292889062637182083565887521),(379,128108608430120),(382,1753185),(387,81922609283100),(388,1044961020785098792),(393,64985297399527713069129790),(397,8449622218285310992597),(398,27203930345656096844718117),(399,4169432591651031146543),(400,131956832010345),(401,2576175539735974437966575181463580),(403,1080989263283650620),(406,4685968426419123314710),(408,116558702551133),(411,9335137994716412043477),(412,8892371098751414640836),(414,527400239836867544817705869365),(415,64380760693736904388812860),(416,7858875980883390013481),(417,1835222),(418,2089045),(419,70126184003807081819349188),(421,4612154448320548741165),(428,224306412503116),(434,37783433390990833404936269),(435,563017031415865413),(436,1153060607593291828),(439,1026935627428962436),(440,532352604087808329931486060585),(441,9445872508401713119441),(442,68009936571622432433217670),(445,1135037413527888044),(448,4686036006805034360880),(449,508966138500735024),(453,34156250045217882449068076),(454,38388006918185803831509047),(456,1044949476249731207),(457,4612208468423514431508),(459,1761334),(461,9445818456959310553295),(464,77380144799409572540940448),(466,3579091739247328362513),(468,131954818285649),(470,77380144799407923139190943),(472,8560329695528098078856),(474,9445881507353623863456),(475,2089172),(478,1139543211977195725),(479,1638487),(487,14647120165776485146642),(498,38387232159450402621153321),(514,1004372544281042975),(543,69825498669118),(552,1004420928229703839),(554,572025879736918108),(558,990909029500035206),(581,4685981958111276490793),(584,3837377684775725506565),(585,4280113054993441464356),(596,463926292258414633),(618,4686036006805437218917),(630,995364244911054908),(632,563012082002665501),(635,33854018585804027250196524),(643,8855504620655411175476),(648,37783101318059662709833774),(649,9445872500154502996125),(653,314474553042879622397307617336),(661,4611978786491785797661),(662,4611978783192244264977),(663,4612194982366663901220),(666,120410818715796),(674,120960574447668),(677,85770296074293),(683,959370087072161844),(703,2398355983548215975953),(707,9408979012007419551796),(718,574473396463276047658897547284),(720,8892344070555641061533),(741,25993934493262710520725508),(743,633901471333153050184327233708),(744,213858904293420),(746,846777895552704564),(747,69827377856604),(750,2656412220204165152772),(751,1139543211976663092),(754,563012082741321796),(757,216057927548972),(758,27203930345656096844718084),(759,217707194990636),(761,222105241501740),(762,224854020571180),(773,222657145061452),(775,217709342736460),(776,4685981958111477817375),(779,1761382),(780,117108525670534),(781,959377234770149510),(782,4686035980413735206944),(784,101709120962600),(786,4685765759487485222944),(787,69827377856572),(819,1144036915261579422),(822,8892375595753301155976),(830,2398355983548215959569),(844,69219305207690767401296032),(846,1031448024424554697),(848,463901001410486280),(866,2398346976349900759069),(867,69827377741886),(868,572025878461472799),(869,31435871654542306642804758),(870,572025878662799391),(874,563017030409134125),(876,846777894210412596),(877,572025879938170940),(880,117111478329396),(882,9445818456959444811977),(883,139102516387892),(885,1892438),(887,69827377872990),(888,968361341596360756),(890,69827377872958),(891,999917328266420359),(893,855785096552194183),(894,1026937826451808308),(895,117107988676660),(897,968384434159108228),(901,563017031214735420),(902,106115287662644),(904,1044947826982305928),(906,16107995241),(910,1040457422299799716),(913,572019281996005438),(914,117111142899764),(921,959379434061930644),(923,4685765759488022167590),(925,1892406),(927,4685765759487552258079),(929,9298240004618901356740),(931,4612235521360111607837),(937,8855464076159572877366),(951,563017031214735452),(955,563017030878896181),(957,3800281511003427250198),(960,572025877991792671),(967,572025877991710751),(978,69827377725500),(979,1499262),(982,486445941139210276),(985,4686036008453496381469),(989,8892371098750474584199),(991,139103322153108),(992,9297978754048064987190),(996,1824010081726464031),(997,292766964819157021),(998,4686022496006085025847),(1000,16913301621),(1002,1148550411231920335),(1016,139102516781257),(1019,572025879736918076),(1020,4612208489865736052791),(1022,563013731270221853),(1024,69827176046639),(1025,633898146602546530435076145214),(1034,572025878662856735),(1035,122060220710935),(1037,118203875909655),(1038,1067478469435760772),(1040,9298167939327207899284),(1042,1026937826451816580),(1046,70126110207823587592184006),(1050,77078319244940828349309135),(1060,936859236700815369),(1063,103912372674652),(1064,125908847075529),(1066,77380144848956865694474416),(1067,4280153591239049781284),(1074,125908377215124),(1079,572025878461554743),(1081,1080994217999245484),(1086,64382531540606443579678770),(1087,1013428127148531847),(1089,572025879736934462),(1092,15436906601),(1097,8302034746649542385821),(1102,16108011625),(1103,8228180212511533465736),(1104,8892375602350102446216),(1106,1148557009039925461),(1112,1135037413527691436),(1113,123709689569481),(1115,139103053717710),(1121,86867257516055),(1122,117107988004892),(1124,572019281995980887),(1125,122060220457095),(1126,122060220211335),(1127,38386900045993434027507756),(1131,33249297426071185527193622),(1132,1736801),(1138,463904850171043881),(1146,4685765759487552249885),(1148,4685896367175817945126),(1152,4686036006804967137335),(1159,4169256928723025199145),(1163,4612194960923569881133),(1165,554003234286264358),(1168,563013732344012859),(1172,1819484489450373164),(1178,1783461190794838047),(1180,4058752127206894788649),(1182,4169450606598088564777),(1184,106113677393950),(1189,12214345785),(1190,1013398437381013534),(1195,123709890871453),(1209,936859236565573641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753376,get4 s2753376 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753376 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x191c39182c7072d 0x5432184450dd6 0x1432085750c9a 0x19040d080190c66) (w 0x22843dd861a800b 0xd8200ac25500a6 0x69402a83b10cda 0x85c08380fd0c5a)) (q (w 0x18e41e085a304aa 0x18f41ef80870af6 0x14013864b002e 0xbe4a081a68033) (w 0x64318809b0191 0x954073802f0c76 0xf7c0438015004e 0x5c31e8643000a))) (q (q (w 0x18cc3c7873a802b 0x14013864b002a 0x193200ac00507de 0x187200ac0150ae6) (w 0x102c16d839301b2 0x22c09740198ace 0x18c41ba80c90056 0x1ddc31984f30032)) (q (w 0x1e0413b82410db6 0xf7c043805d0c76 0x159c1a580170c7a 0xfb410e8581090e) (w 0x9dc11f82cc8033 0x1e3c018802f0c76 0x81c00c86390406 0x87400f85310b02)))) (q (q (q (w 0x14416f848707da 0x18f41ef8643010e 0x94a00cc567002e 0x64326825f106a) (w 0x21c1e0801f003a 0x95400283df0c86 0x5432380170c7a 0x125a00ac00507de)) (q (w 0x13a432282eb062a 0x1924286825d09ce 0x5c31e83df010e 0x227432383ed043a) (w 0x6600280150af6 0x9dc2748159067d 0x16740458864804f 0x19240138645062a))) (q (q (w 0x18f41ef8087002a 0x141f6821d002e 0x6600c87a6805f 0xc543a1842710a1) (w 0x141ef8087003e 0xc600b863d05ee 0x142c06481630c31 0x19343c7825d0c66)) (q (w 0x18ec31881190196 0x13a419e802f0506 0xbdc01886450e2a 0xf7c04380150c92) (w 0xfb410e80170c7a 0x14600c8639000a 0x66c0da83650309 0x160428681651192))))) (q (q (q (q (w 0x80c1f6821d1106 0x214432240558ace 0xa0c147833d0806 0x18ec06581190c62) (w 0x18f41ef8087005e 0x19341f6821d002e 0x144323889d00aa 0x192432180190c72)) (q (w 0x18c2017c005002a 0x9c141863b0486 0xbc1758645067a 0x191c44e80550c9a) (w 0x87400c863900a2 0x18f4321808707da 0x192400283df002e 0x5600283ef002a))) (q (q (w 0x1c5200cc3ed0439 0x174298889d0062 0x5405e801701e6 0x542bd80f2804f) (w 0x542bb80f2805f 0x123a018c7f70c9a 0x121c0138567041e 0x174274802f0c8e)) (q (w 0x5405e801701e6 0x17401880050032 0x5405e801701e6 0x9e32180050032) (w 0x22cc1a3835b0e85 0x191417583150d3a 0x174298802f004e 0x5c31e8643010e)))) (q (q (q (w 0x3cc05e858b07be 0xfbc0028019002a 0x2dc30b4005800a 0xb1c01a8632802b) (w 0x191c0ff88e50c76 0x1400b863d0af2 0x24e2013c5750c9a 0x1434245877b1036)) (q (w 0x13342bc802f8c8e 0x15f431c80270c92 0x1412785750c9a 0x152c0e140278c86) (w 0x13241a0863b0b42 0x64002824f05be 0x18f401380870c82 0x502018c643002e))) (q (q (w 0x191434e88b3062a 0x1401886490252 0x9c04386410032 0x14632180170c7a) (w 0xb2c0ec89730371 0x160411c88830182 0x22cc09184cd0ace 0x191418a80970d3a)) (q (w 0x6401886490252 0x21c002824f0c82 0x190c00b863d004e 0x1a62037c0510c8e) (w 0x62c233811109da 0x25c09185670c66 0x191c0948645062a 0x92c037864d00a2)))))) (q (q (q (q (q (w 0xec07e863b04ee 0x1400c824f0c92 0x18f43218087003e 0xc40138641002e) (w 0x1174015804a80f3 0x176c001842b02f2 0x24d4033800f0bb2 0x3bc08182b7038e)) (q (w 0x1e407380ff01d6 0xec0f0824b04ee 0x7c1f685670c76 0x18f43218087099a) (w 0xc43248123002e 0x93c01386410032 0xcac0324003800a 0x1f24288838b073e))) (q (q (w 0x164c2c8836b0816 0x250402886470ace 0x18c4141811b0c5a 0x1bc32680cb0232) (w 0xc5404b85f30006 0x18f404381290c8a 0x19240918643002e 0x9c32080190062)) (q (w 0x21f2007c005049e 0x444007403b8ace 0xa0c01d855b0aba 0xc06581190c62) (w 0xc54127806f0c9a 0xc432481290c8a 0x21c3208019000a 0x5c31e8643004e)))) (q (q (q (w 0x152a001c0510c8e 0x230c326803b01d2 0xc3bd80550406 0x191418a80510c8e) (w 0xc432484cd0252 0x9c32080870032 0x93c00b863d0c86 0x5431c4003800a)) (q (w 0x142b386450afa 0x7446c400f8c82 0x192400b863d001e 0x3e00183ef0006) (w 0x37431c86eb005d 0x93c32085750c9a 0xfbc002800f099a 0x116418d40038006))) (q (q (w 0x3e3f8807a800b 0x56071806106c1 0xdc200bc43d05ad 0xb7401c401d856a) (w 0x9e001831509a2 0xbac19d804f06a5 0xbe0018315028a 0xbc31e833700bd)) (q (w 0xc4a018c01f0c82 0x143415a832d0156 0x12e2bc86470077 0x193402f80090c76) (w 0x192400f86410aea 0x18f4018816900a3 0x192c00f8641005e 0x192c00f8641072e))))) (q (q (q (q (w 0x15600186e68063 0x98c32386110c65 0x192432188b70af2 0xb7c0058851028a) (w 0x192c244864d0c7a 0x1ae2030c0030aea 0x19626684bf0af2 0xfdc030c061072d)) (q (w 0xcdc028863880cf 0x192c03386430afa 0x19040188061099e 0x222018c64b003e) (w 0x9241cb4051805e 0x2f40b9864300a2 0x192c00f86410062 0x18c429580688063))) (q (q (w 0x15e43218647033a 0x14400186410062 0x146320863b056a 0x5b40bd811b00b1) (w 0x170c0ee813f0302 0x4e42bc82e103fa 0x1660018259005e 0x2fc05d86ff03e5)) (q (w 0x18cc4a08461007e 0x191c44182c90556 0x16432481690af2 0x158c02880890c86) (w 0xc41e88641005e 0xb7a01fc0030456 0xefa028c48907e2 0x192444186470e3a)))) (q (q (q (w 0xc431d82b500a2 0x166001803f0272 0xbac34e88b30071 0x88a01cc003062a) (w 0xaa418483770a0e 0x1434323806185c6 0x192401c816901a2 0x9641f7864300a2)) (q (w 0xc409c803f00b2 0x484114403f8006 0x6dc27b814902ea 0x146c0cb826704d6) (w 0xad42c086f507ca 0x146a02cc0030ac6 0x18c416b806784fa 0x10f41fb8643033a))) (q (q (w 0x122429882df0d8e 0xc32082b50062 0x19243e6861680df 0xc42c0864100de) (w 0x9f4462805880df 0xf94363851b089a 0x122429882df099e 0xc03782b50062)) (q (w 0xa7c177863c80f3 0x1454013890f05ea 0x1f3436386f50c8e 0x1e432484cd03c2) (w 0x18ec2b182b500de 0xfc01885810b16 0x122402f82de80df 0x10f40d6861680f3))))))) (q (q (q (q (q (q (w 0x170c1d686330d92 0x122416f84cf00f2 0x8ca03cc6410062 0x10f4192855d102e) (w 0x14342458939094e 0x19240328617029e 0x144032c64100f2 0x133428680d080a3)) (q (w 0x191c01383be80f3 0x194028864900f2 0xc42c5803f00de 0x14637f8226807f) (w 0xa1a032c003044d 0x232c111817f03d6 0x14037c003119a 0x22432180650dfe))) (q (q (w 0x160018139005e 0x6040bd803700a1 0xc09c82e103fa 0xbc09c8060805f) (w 0x8b431e40378006 0x22741f786430072 0xbc32480370c8e 0x92405e80050c82)) (q (w 0x16018803f047a 0xacc48b8033121d 0x19342ba8342805f 0xe431e4033800a) (w 0x1904019803787e2 0xe6002864d0aea 0x14b436580b50bb9 0x3a41a88631064a)))) (q (q (q (w 0x1a8431980490022 0x158c0f0802f048a 0x19040a780af0c7a 0x1a8201fc64d0aea) (w 0x1b2c0f183251092 0x16ec06581d10236 0x22cc0a7803f0c76 0x1a743248647113a)) (q (w 0x18f416f8315004e 0x1904018858b0912 0x24a2013c64d0aea 0x12611a82310292) (w 0x12415e82c30be9 0x312024c3590c16 0x9a028c3cb0816 0x190401c803307e2))) (q (q (w 0x9e002864d0aea 0x190a019c57505f9 0x15d43208033006e 0x14013864d0492) (w 0x18740c9886e800b 0x1902013c5810c4a 0xde0028033872e 0x18e201cc5111279)) (q (w 0x10c09e4061800a 0x13400680450df6 0x1c9445980a70e1a 0x18f400983150d3a) (w 0xc41f883ef0c86 0xdc00280610006 0x4e001819c800b 0x5e15a80170d8d))))) (q (q (q (q (w 0x156c48d85a5045d 0xde00288d88063 0xa542ea86d90019 0x13c01440438006) (w 0x964110817b0086 0x4e4002829503fa 0x1142014c00305c2 0x1431f404384c6)) (q (w 0x13600181b0808b 0xa4a030c0030449 0xc11440798006 0x1fe001822080f7) (w 0x272045c0030145 0xc052408d8006 0x2460018130811f 0xa5a049c003043d))) (q (q (w 0xc31040958006 0x26e0018586812f 0xa1a04ec0030445 0xc37840a18006) (w 0x29600186fc8147 0x1b82054c00306d1 0xc37f40ab8006 0x2c600185de815f)) (q (w 0x151205ac003060d 0xc2ab40b78006 0x30600181f88177 0xa5204cc0030131) (w 0xc04f40c38006 0x31600181ee813f 0x4e2063c00302f9 0xc12c40cf8006)))) (q (q (q (w 0x36600181f081a3 0x6a2070c003026d 0xc09a40e38006 0x3be001825681d7) (w 0x7d2079c003023d 0xc05340f58006 0xe0018022814f 0x8e325804d0c91)) (q (w 0x5cc01e801d0c75 0xdc0028643010e 0x15d432640238046 0x8c002828a809b) (w 0x1c0c02783548047 0x35404f80b50132 0x3420f820a8133 0x28c43f82cf00a6))) (q (q (w 0xbcc07e81030c66 0x18b404c807b04ce 0x252c06780fb0782 0x26617080370c86) (w 0x1eca04fc0050559 0x27c04c86310662 0xedc326856b056a 0x2660228023000a)) (q (w 0x5b4198884f0395 0x170c0fe80290302 0x193404c863b012e 0x33c24f8005076e) (w 0xdc011864305c2 0x190a014c045046e 0x10140d64099806e 0xd4156409f897e)))))) (q (q (q (q (q (w 0x193404f8633006b 0x190c01e8005076e 0xedc326801d0c76 0x190c01e8023000a) (w 0x11411b8029006e 0x9ec0c840238c92 0x146c36386f504d6 0x11407886468053)) (q (w 0x2b40ad40238046 0x28e06880c4813f 0x16b411a881b02ed 0x18e2018c14f0062) (w 0x30c03040238046 0x191c44e803a815b 0x2401185310c76 0x2f42bc864b0132))) (q (q (w 0xee04c864b0012 0x8c12e84e70931 0xbac0678531113a 0x8c323850d0076) (w 0x4541d48264819f 0x3c615585310186 0xbfc13281fb0751 0x3c419887a504ce)) (q (w 0x220c15582c71282 0x2404377863b012e 0x1419086470a1a 0x8c01d8531006e) (w 0x191a01bc579019e 0xec01182c71106 0x118403e88d68077 0x191c319814f0a1a)))) (q (q (q (w 0xdc266803b007a 0x8e2bc80230132 0xa2c0118005010d 0x8dc2be8639000a) (w 0xe940f44005808a 0x145c30585f7054a 0x5342f985eb087e 0x23e40ca826902a2)) (q (w 0x17c39f84450f96 0x18cc12d8631056a 0x40411e86391112 0x8e002849f00aa) (w 0x51c05d8053030d 0x7447c826704aa 0x1cfc22287cb03aa 0x18c415a82470112))) (q (q (w 0x40401186390c66 0x8e30b863b00aa 0x192a01bc5650f65 0x18cc15a88150046) (w 0x190432486390c76 0x32011c63f0c86 0x10c01dc0ab0dee 0x3c3f8808d015e)) (q (w 0x222021c089001f 0x1d1c31880218042 0x1594021864b0b02 0x190431f80050c8a) (w 0x8e32180230c76 0x11604780e100c9 0x8e320857d0045 0x12e29887150095))))) (q (q (q (q (w 0x8c31c894b000a 0x19042be863b0c82 0x954324402381a6 0x1f604580ac80cb) (w 0x16fc282408781a2 0x1404a80a90b3e 0xf4c44f88b6811b 0x18404e80eb011a)) (q (w 0x2ec381805307d6 0x23605580d1012a 0x191a047c0d10311 0x18cc22285790e46) (w 0x1040478649001e 0x3431982c7011a 0x854055800f00a6 0x25405d805f0112))) (q (q (w 0x3e31c80d10c96 0x2bc00680e100fd 0x15f400740418176 0x5940328710801f) (w 0x10f4234864706c2 0x1c0c01d857904c6 0x2ac05d804100a6 0x3406688208077)) (q (w 0x1b4023405f815e 0x17c02780bf02ba 0x21c068803b0142 0x224055800f0b16) (w 0x15f431c800f0216 0x3e32180230c7e 0x192c36680210c65 0x185a010c63100aa)))) (q (q (q (w 0x111416388f9029e 0x10c31940238492 0x52c172403b8046 0x10f432384a9090e) (w 0x17c01586f70af2 0x22426483490156 0x10442c787fd09ea 0x18cc01d864b0b02)) (q (w 0x159401080d50046 0x18fc1cb80050c8a 0x19040698643001e 0xdc318400f87de) (w 0x1912010c0050c8a 0x3c3214023800a 0x95401286e4801f 0x1410285bd0782))) (q (q (w 0x20b41998956804b 0xf040878893059e 0x12fc1f2402b800a 0xee04580c8806f) (w 0x772021c3f100b9 0x16f4320818d00ee 0x98419140478c92 0x11c4295844b0536)) (q (w 0x18c202ac6c7001e 0x6ec02a80690026 0x12cc15186f50a2e 0xf442b2800f08e2) (w 0x18c202ac581056a 0x192c02a801300ce 0x3c01182b5008e 0x2141d040338066)))))))) (q (q (q (q (q (q (q (w 0x7a4038811d0b7a 0x9a411d85eb0bee 0x1f2c0d9826704f2 0x18c417480e700e6) (w 0x3c32586490162 0x118401282ac808f 0x3c32480470c66 0x17ba012c64b0066)) (q (w 0x9e413481d7013e 0x11e15a87cb11ea 0x1eb42ac84e71005 0x75418684910256) (w 0xf1c31888f5008e 0xad42bf862d01b2 0x11e00785bd0992 0x18c4035867d0c59))) (q (q (w 0x144c1de864706c2 0x16f415a801d010a 0x11c319800f08c2 0x8c01286490c7e) (w 0x76320864b0066 0xe5a012c0e30c71 0x86200ec641003a 0xe2422580290376)) (q (w 0x1cfc37a86c71002 0x160436a861d0576 0xb42e540478046 0x5e40ba87370022) (w 0x68c0eb814901da 0x5c4378029004e 0x742c086d5056a 0x18a008c0230992)))) (q (q (q (w 0x68c11881bb0412 0x160436a804701da 0x5e011886f056a 0xaa013c3310041) (w 0x5c31982ad04aa 0x1904007886f087a 0xcc00e80270c92 0x190200bc641072e)) (q (w 0x19041cb80170022 0xf0412a81be8023 0x2041fa83ce802f 0x183c10487f90462) (w 0x121c0dd819905b6 0x1b1c22584530b02 0x3ba00ec565058e 0x191a013c07905ce))) (q (q (w 0x173c31e82ed003a 0x162c37a850b002e 0x9c31982c702e6 0x8ac0fe80d1018a) (w 0x142d1800f0b86 0x21544588338803b 0x7425780b91112 0x3440fe80c5004e)) (q (w 0x5cc2c585c30b46 0x76002822b001e 0xb1c2bc80310c8d 0x18ec324801d0992) (w 0x7601180110c82 0x250431981dd0069 0x170c3208471003a 0x3c008863b0c92))))) (q (q (q (q (w 0x1efa008c641072e 0xba405e401d815e 0x192c004863a8053 0x73c2a74009801e) (w 0xf541cd836f103a 0x14007800b0b46 0xdec23c88028057 0xf40fe849f0056)) (q (w 0x1c00785c303ba 0x1041808617000a 0x20c0fe85c3047a 0x1ba003c00f007a) (w 0x20940068093080a 0x2c052803d047a 0x8f40228005001e 0x1c0078633007a))) (q (q (w 0x18cc16385810b16 0x170c01e81fd004e 0x1e2d18083001e 0xfd431e81f7002d) (w 0x18cc16380070c7e 0xf400485810106 0xa42be8639001e 0x31405e40078022)) (q (w 0x1c0078011047a 0xefa003c6490c82 0x3c1f6863f0076 0x4606b82be801b) (w 0xf7c32c878104a1 0x1e040068632802f 0x44467400d8032 0x105c15a886f05e6)))) (q (q (q (w 0x84012827d0482 0x160436a800d0c62 0x3600380230032 0x18cc3c780430c71) (w 0x3400c863b0146 0x192a006c007001e 0x461ef847101be 0xdec28486670dc9)) (q (w 0x168c1e082550aa6 0x102010c005001e 0x170c0b0802100f2 0x860fe800f0146) (w 0x162012c019000d 0x8c264886f089a 0x9e0458639000e 0x18c401b827d0719))) (q (q (w 0x38c00380270c72 0xfb431f800d004a 0x440074025800e 0x3da013c025000e) (w 0xae12d863d0b86 0xfc401580c50c75 0x3c31c878f0c66 0x940138007001a)) (q (w 0xfc402e863a801b 0x940068007001e 0x3600383ed0c7e 0xc03d81ab0285) (w 0xe002808b01ca 0x9600682e90105 0x2f4051878f0c65 0x4431c800f007a)))))) (q (q (q (q (q (w 0x1c0068025001e 0x86010863a804f 0xf7c01083f10225 0x162c013822b007a) (w 0x3411e80250022 0x1c100800f000e 0x12c32040078c92 0x37431c8005000e)) (q (w 0x240c7400d8052 0x242004c00d0c96 0x8a010c5d10bc2 0x1c28684b909aa) (w 0x3431d40258012 0x58c05a8060801b 0x18c400982ad05ee 0x191c12e82710a16))) (q (q (w 0x189c13380d1001e 0x8c00384c109d2 0x360048025001a 0x8c27481710c2d) (w 0x19040038009001a 0x1cda006c0190013 0x842ae800102ae 0x233c1b38493091a)) (q (w 0x1b1c135827b0a2a 0x13042eb86270dea 0x158c2c0800909d2 0xad400680071202) (w 0x77c01c40018046 0x111c48782f504d6 0x1b1c1c08515087a 0x426681e10dea)))) (q (q (q (w 0x1714004800f056a 0x162c003853105d2 0x52000c5a3001a 0x19dc0f2862f00ae) (w 0x22c00b80c9021e 0x189c20182670f82 0x19fc3a981670bae 0x241ef800f0002)) (q (w 0x1c29882e90b8a 0x142d1800d0b16 0x1f4318400181c6 0x25c31f82710c76) (w 0x1c006800907da 0x5e0008023002b 0x1e3c318894d0005 0xfb431c863f04e2))) (q (q (w 0x1fdc1338009001e 0x1c00684550806 0x5e00080170046 0x9c431d80c10c61) (w 0x5c00083ed0c7e 0x3400480070046 0x52003c0290003 0x4011800f007a)) (q (w 0x4640014001800e 0x1902001c0c30856 0x1932003c001009a 0x7c00340098002) (w 0x4145864b001b 0xc2c3ea81c8801f 0xd8421583dd0c9a 0xfbc29a87330c86))))) (q (q (q (q (w 0x41f681c10116 0x18f40038023001e 0x36a00ac00707e2 0x105c2f640178566) (w 0x1c2c10d801b0b06 0x1924274828910ae 0x119c13e825f064e 0x5c32686330c62)) (q (w 0xfc41f685690b16 0xfc431e8001000a 0x3c00a83ef0c86 0x8c00383ed0382) (w 0xba405e86390002 0x5600087a6801f 0x3e0048127001e 0x1794144831d10ad))) (q (q (w 0x3d4169401789d2 0x3cc02080ef009e 0x16e4068863d04aa 0xfbc003401b83fa) (w 0x2dc029866c8043 0x118c22d847706c2 0x16dc12f8255076a 0x6c007868f0d12)) (q (w 0x190400f80210c92 0x40e080090aea 0x242ba864107e2 0x9627880c68037) (w 0x190a013c00f0c75 0x4403a40298042 0xc7c20b80248023 0x49c0288487002e)))) (q (q (q (w 0x962c1876e802f 0x18c406580171281 0x8c26085630c7a 0xa40088639000e) (w 0x7040078027010e 0x242ba801b0042 0xfc4003400f8002 0x92007c00f0023)) (q (w 0x15dc00740178816 0x3e00483450012 0x2ca00dc0010381 0xf413e852d0d8a) (w 0xaac0af4021801e 0x53c46b82350a16 0x15cc07b86471186 0x4c31880210c76))) (q (q (w 0x132400c85b70c72 0x2c3208645007a 0x19242bb8005001e 0x6c01480090c7a) (w 0x1334007400b8022 0xdcc43983908023 0x10a4452801d0136 0xfa009c0050b6a)) (q (w 0x179449e830b073a 0x192c322863909d2 0x5bc01e80110026 0x40078531093e) (w 0x8ac0534013800a 0x2c004863d0026 0xac2009c02905d2 0x9f429782f1024a))))))) (q (q (q (w 0xe0c31980e90c62 0x13a40e2802f1242 0x4400386450c72 0x1f44325803d03c2) (w 0x14000800f001a 0x4c014800b01c6 0xfc400d863d0012 0xc31d4007800e)) (q (w 0xa1402d4003801e 0x14f41d38049024a 0x5c0f1862d0706 0x3dc4a0811b1186) (w 0x18c431d80cb0b76 0x13a4298863d0006 0x11c40e0801f0c96 0x15d43208029007a))) (q (w 0x191400580110012 0x4002800f000e 0x242ba864107e2 0xc00a86388007) (w 0x4145400387a2 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h44 h60 h64 h76 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753376 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1231,(R (R Z2325 u105 105) u125 125),Z3632⟩,⟨(R u1 Z421 1),Z1518,Z2485,Z4058⟩,⟨Z781,Z1654,Z2796,Z781⟩,⟨Z1037,(R u37 Z1960 37),(R u57 Z3106 57),Z1037⟩⟩,⟨⟨(R u65 Z65 65),(R Z1335 u89 89),Z2361,Z3820⟩,⟨Z503,Z1544,Z2610,Z4114⟩,⟨Z883,(R Z1761 u97 97),Z2839,Z883⟩,⟨(R u85 Z1103 85),Z2023,(R Z3210 u122 122),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1396,Z2388,(R (R Z3930 u12 12) u76 76)⟩,⟨(R Z559 u76 76),Z1569,(R u60 Z2658 60),Z4164⟩,⟨(R Z930 u81 81),Z1809,Z2888,(R Z930 u81 81)⟩,⟨(R u21 Z1144 21),Z2054,Z3306,(R u21 Z1144 21)⟩⟩,⟨⟨Z288,(R u85 Z1475 85),Z2415,Z3977⟩,⟨Z702,Z1591,Z2692,Z702⟩,⟨Z970,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R u57 Z2929 57) u59 59) u185 185),Z970⟩,⟨Z1200,(R u44 Z2175 44),Z3488,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1248 57),Z2335,Z3651⟩,⟨(R (R Z455 u89 89) u105 105),Z1529,Z2541,Z4067⟩,⟨Z793,Z1658,(R Z2804 u117 117),Z793⟩,⟨Z1041,(R u37 Z1972 37),(R u57 Z3118 57),Z1041⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1339 u89 89) u122 122),Z2367,Z3866⟩,⟨(R Z507 u76 76),Z1550,(R (R Z2618 u59 59) u179 179),Z4124⟩,⟨Z898,Z1775,(R Z2854 u117 117),Z898⟩,⟨(R u85 Z1107 85),Z2030,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1107 85)⟩⟩,⟨⟨Z141,(R u60 Z1403 60),Z2395,(R (R Z3936 u12 12) u76 76)⟩,⟨Z648,Z1573,(R u60 Z2662 60),Z648⟩,⟨Z941,Z1818,Z2906,Z941⟩,⟨(R u85 Z1159 85),Z2060,Z3318,(R u85 Z1159 85)⟩⟩,⟨⟨Z333,Z1503,Z2421,Z4025⟩,⟨Z728,Z1606,Z2764,Z728⟩,⟨Z982,(R u37 Z1911 37),(R u57 Z2951 57),Z982⟩,⟨Z1205,(R u123 Z2215 123),Z3501,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1309 u154 154),Z2345,Z3668⟩,⟨Z476,Z1536,(R Z2565 u178 178),Z4071⟩,⟨Z812,Z1749,Z2813,Z812⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R (R Z3180 u64 64) u190 190),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1364 u59 59) u155 155),Z2371,(R (R Z3918 u12 12) u76 76)⟩,⟨Z529,Z1558,Z2648,Z4141⟩,⟨(R Z904 u17 17),(R Z1788 u33 33),Z2859,(R Z904 u17 17)⟩,⟨(R u85 Z1111 85),Z2044,(R Z3261 u125 125),(R u85 Z1111 85)⟩⟩,⟨⟨Z180,(R u60 Z1412 60),Z2401,Z3945⟩,⟨(R Z665 u69 69),Z1582,Z2676,(R Z665 u69 69)⟩,⟨Z954,(R Z1866 u108 108),Z2910,Z954⟩,⟨(R u85 Z1171 85),Z2117,Z3323,(R u85 Z1171 85)⟩⟩,⟨⟨Z353,Z1510,Z2435,Z4040⟩,⟨Z751,(R (R Z1628 u64 64) u160 160),Z2768,Z751⟩,⟨Z990,(R u101 Z1933 101),(R u57 Z2955 57),Z990⟩,⟨Z1217,(R u60 (R u44 Z2231 44) 60),Z3522,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1314 u154 154),Z2351,Z3752⟩,⟨Z491,Z1540,(R (R Z2589 u113 113) u122 122),Z4106⟩,⟨Z819,Z1754,Z2824,Z819⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),(R (R Z3205 u122 122) u125 125),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u123 Z1385 123),Z2375,(R (R Z3924 u12 12) u76 76)⟩,⟨Z550,Z1562,(R u60 Z2652 60),Z4150⟩,⟨Z924,Z1799,(R (R Z2881 u64 64) u184 184),Z924⟩,⟨(R u21 Z1140 21),Z2048,Z3299,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z189 u76 76),Z1431,Z2409,Z3965⟩,⟨Z684,Z1586,Z2683,Z684⟩,⟨(R Z962 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2923 57),(R Z962 u17 17)⟩,⟨Z1189,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3351,Z1189⟩⟩,⟨⟨Z405,Z1514,Z2476,Z4054⟩,⟨Z773,Z1637,(R Z2778 u53 53),Z773⟩,⟨(R Z1014 u148 148),(R u101 Z1938 101),(R u123 (R u121 Z3039 121) 123),(R Z1014 u148 148)⟩,⟨Z1223,Z2276,Z3551,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1239 57),Z2329,Z3641⟩,⟨(R u65 Z434 65),Z1519,(R Z2486 u108 108),Z4061⟩,⟨Z785,Z1655,Z2797,Z785⟩,⟨Z1038,(R u37 Z1961 37),(R u57 Z3111 57),Z1038⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1336 u89 89) u122 122),Z2362,Z3823⟩,⟨Z504,Z1545,Z2613,Z4115⟩,⟨Z894,(R Z1763 u97 97),Z2840,Z894⟩,⟨(R u85 Z1104 85),Z2025,Z3211,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u60 Z1398 60),Z2390,(R (R Z3931 u12 12) u76 76)⟩,⟨(R Z560 u76 76),Z1570,Z2659,Z4167⟩,⟨(R Z932 u81 81),(R Z1813 u97 97),Z2899,(R Z932 u81 81)⟩,⟨(R Z1154 u151 151),Z2055,Z3310,(R Z1154 u151 151)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1481 85),Z2416,Z3979⟩,⟨Z720,Z1596,(R Z2695 u124 124),Z720⟩,⟨Z972,(R u37 Z1906 37),(R u60 (R u57 Z2947 57) 60),Z972⟩,⟨Z1201,(R u44 Z2177 44),Z3491,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1251 57),Z2339,Z3661⟩,⟨Z459,Z1530,Z2560,Z4068⟩,⟨Z805,Z1712,Z2806,Z805⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1983 u167 167),Z3158,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z88,Z1341,Z2368,Z3868⟩,⟨Z512,Z1553,(R (R Z2619 u59 59) u179 179),Z4131⟩,⟨Z899,Z1782,(R Z2855 u117 117),Z899⟩,⟨(R u85 Z1108 85),Z2031,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1108 85)⟩⟩,⟨⟨(R Z163 u12 12),Z1405,Z2398,(R (R Z3938 u12 12) u76 76)⟩,⟨Z654,Z1574,(R u60 Z2664 60),Z654⟩,⟨Z943,Z1845,Z2907,Z943⟩,⟨(R u85 Z1166 85),(R u57 Z2076 57),Z3319,(R u85 Z1166 85)⟩⟩,⟨⟨Z335,Z1504,Z2424,Z4026⟩,⟨Z730,Z1608,Z2765,Z730⟩,⟨(R Z985 u81 81),(R u37 Z1913 37),(R u57 Z2952 57),(R Z985 u81 81)⟩,⟨Z1213,(R (R Z2218 u105 105) u108 108),Z3517,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1310 u154 154),Z2346,Z3670⟩,⟨Z478,Z1537,(R Z2567 u178 178),Z4078⟩,⟨Z813,Z1750,Z2814,Z813⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),(R (R Z3181 u64 64) u190 190),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1365 u59 59) u155 155),Z2372,(R (R Z3919 u12 12) u76 76)⟩,⟨Z531,Z1559,(R u60 Z2649 60),Z4144⟩,⟨(R Z906 u17 17),Z1796,Z2862,(R Z906 u17 17)⟩,⟨(R u21 Z1130 21),Z2045,Z3292,(R u21 Z1130 21)⟩⟩,⟨⟨Z183,Z1421,Z2402,Z3946⟩,⟨(R Z666 u69 69),Z1583,Z2677,(R Z666 u69 69)⟩,⟨Z956,(R Z1868 u108 108),Z2911,Z956⟩,⟨Z1180,Z2161,Z3325,Z1180⟩⟩,⟨⟨Z401,Z1511,Z2439,Z4041⟩,⟨Z752,(R (R Z1629 u64 64) u160 160),Z2770,Z752⟩,⟨Z991,(R u101 Z1934 101),(R u123 (R u121 Z3036 121) 123),Z991⟩,⟨Z1219,(R u60 (R u44 Z2235 44) 60),Z3524,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1325,Z2356,Z3756⟩,⟨Z492,Z1541,(R Z2590 u113 113),Z4107⟩,⟨Z823,Z1755,(R Z2829 u53 53),Z823⟩,⟨(R u21 Z1083 21),Z2009,(R (R Z3206 u122 122) u125 125),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1388 u89 89),Z2379,(R (R Z3925 u12 12) u76 76)⟩,⟨Z551,Z1563,Z2654,Z4152⟩,⟨Z925,Z1800,(R (R Z2884 u64 64) u184 184),Z925⟩,⟨(R u21 Z1141 21),Z2049,Z3300,(R u21 Z1141 21)⟩⟩,⟨⟨Z261,(R (R Z1445 u76 76) u124 124),Z2411,Z3966⟩,⟨Z690,Z1587,Z2685,Z690⟩,⟨Z967,(R u101 Z1889 101),(R u57 Z2925 57),Z967⟩,⟨Z1190,(R (R Z2168 u105 105) u122 122),Z3412,Z1190⟩⟩,⟨⟨Z406,Z1515,(R Z2482 u108 108),Z4055⟩,⟨Z775,Z1639,Z2790,Z775⟩,⟨(R Z1015 u148 148),(R u101 Z1939 101),(R u123 (R u121 Z3040 121) 123),(R Z1015 u148 148)⟩,⟨Z1225,(R u37 Z2278 37),Z3608,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1242 57),Z2332,Z3644⟩,⟨(R u65 Z437 65),Z1520,(R Z2487 u108 108),Z4063⟩,⟨Z787,Z1656,(R Z2802 u117 117),Z787⟩,⟨Z1039,(R u37 Z1969 37),(R u57 Z3112 57),Z1039⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1337 u89 89) u122 122),Z2365,Z3825⟩,⟨Z505,Z1546,(R (R Z2615 u59 59) u179 179),Z4122⟩,⟨Z896,Z1765,Z2841,Z896⟩,⟨(R u85 Z1105 85),Z2026,Z3226,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1399,Z2392,(R (R Z3932 u12 12) u76 76)⟩,⟨Z622,Z1571,Z2660,Z622⟩,⟨(R Z934 u81 81),(R Z1814 u97 97),Z2901,(R Z934 u81 81)⟩,⟨(R u85 Z1156 85),Z2056,(R Z3312 u124 124),(R u85 Z1156 85)⟩⟩,⟨⟨Z309,(R (R Z1496 u89 89) u125 125),Z2417,Z3980⟩,⟨Z723,Z1599,(R Z2697 u124 124),Z723⟩,⟨Z979,(R u37 Z1907 37),(R u60 (R u57 Z2948 57) 60),Z979⟩,⟨Z1202,Z2188,Z3495,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1288,Z2343,Z3663⟩,⟨Z465,Z1532,(R Z2562 u178 178),Z4069⟩,⟨Z806,Z1732,Z2811,Z806⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),Z3178,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1346,Z2369,(R (R Z3895 u12 12) u76 76)⟩,⟨Z524,Z1556,(R Z2643 u113 113),Z4133⟩,⟨Z901,Z1785,(R Z2856 u117 117),Z901⟩,⟨(R u85 Z1109 85),Z2042,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩⟩,⟨⟨Z174,(R u60 Z1407 60),Z2399,(R (R Z3939 u12 12) u76 76)⟩,⟨Z657,Z1579,(R u60 Z2665 60),Z657⟩,⟨Z944,Z1850,Z2908,Z944⟩,⟨(R u85 Z1169 85),(R u57 Z2080 57),Z3321,(R u85 Z1169 85)⟩⟩,⟨⟨Z343,Z1506,Z2426,Z4027⟩,⟨Z731,Z1609,Z2766,Z731⟩,⟨(R Z988 u81 81),(R Z1931 u166 166),(R u57 Z2953 57),(R Z988 u81 81)⟩,⟨Z1215,(R u60 (R u44 Z2226 44) 60),Z3519,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1311 u154 154),Z2348,Z3701⟩,⟨Z479,Z1538,Z2579,Z4103⟩,⟨Z817,Z1752,Z2815,Z817⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),(R (R Z3182 u64 64) u190 190),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1366 u59 59) u155 155),Z2373,(R (R Z3922 u12 12) u76 76)⟩,⟨Z532,Z1560,Z2650,Z4146⟩,⟨Z920,Z1797,Z2863,Z920⟩,⟨(R u21 Z1131 21),Z2046,Z3293,(R u21 Z1131 21)⟩⟩,⟨⟨Z186,Z1422,Z2404,Z3960⟩,⟨Z671,Z1584,Z2679,Z671⟩,⟨(R Z957 u17 17),(R Z1869 u108 108),(R u57 Z2915 57),(R Z957 u17 17)⟩,⟨Z1182,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3327,Z1182⟩⟩,⟨⟨Z402,Z1512,(R (R Z2459 u64 64) u176 176),Z4042⟩,⟨Z753,(R (R Z1631 u64 64) u160 160),Z2771,Z753⟩,⟨(R Z1011 u148 148),(R u101 Z1936 101),(R u123 (R u121 Z3037 121) 123),(R Z1011 u148 148)⟩,⟨Z1221,(R u60 (R u44 Z2237 44) 60),Z3525,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1328,Z2358,Z3816⟩,⟨Z495,Z1542,(R (R Z2591 u113 113) u122 122),Z4110⟩,⟨(R Z824 u76 76),Z1758,(R Z2832 u53 53),(R Z824 u76 76)⟩,⟨(R u21 Z1085 21),Z2011,(R (R Z3207 u122 122) u125 125),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1394,Z2382,(R (R Z3928 u12 12) u76 76)⟩,⟨Z555,Z1565,(R u60 Z2655 60),Z4153⟩,⟨Z927,Z1801,(R (R Z2885 u64 64) u184 184),Z927⟩,⟨(R u21 Z1142 21),Z2051,Z3304,(R u21 Z1142 21)⟩⟩,⟨⟨Z262,(R u21 Z1449 21),Z2412,Z3973⟩,⟨Z698,Z1588,Z2686,Z698⟩,⟨Z968,(R u101 Z1891 101),(R u57 Z2927 57),Z968⟩,⟨Z1197,(R (R Z2169 u108 108) u122 122),Z3424,Z1197⟩⟩,⟨⟨(R u1 Z408 1),Z1516,(R Z2483 u108 108),Z4056⟩,⟨Z777,Z1644,Z2793,Z777⟩,⟨Z1029,Z1958,(R u123 (R u121 Z3041 121) 123),Z1029⟩,⟨Z1226,(R Z2299 u173 173),Z3610,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),Z2333,Z3645⟩,⟨(R u65 Z443 65),Z1527,(R u57 Z2490 57),Z4064⟩,⟨Z791,Z1657,(R Z2803 u117 117),Z791⟩,⟨Z1040,(R u37 Z1970 37),(R u57 Z3117 57),Z1040⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1338 u89 89) u122 122),Z2366,Z3854⟩,⟨(R Z506 u76 76),Z1547,(R (R Z2616 u59 59) u179 179),Z4123⟩,⟨Z897,Z1773,Z2842,Z897⟩,⟨(R u85 Z1106 85),Z2027,Z3231,(R u85 Z1106 85)⟩⟩,⟨⟨Z139,(R u60 Z1401 60),Z2394,(R (R Z3933 u12 12) u76 76)⟩,⟨Z645,Z1572,(R u60 Z2661 60),Z645⟩,⟨Z936,(R Z1817 u97 97),Z2903,Z936⟩,⟨(R u85 Z1157 85),Z2057,Z3317,(R u85 Z1157 85)⟩⟩,⟨⟨Z331,Z1500,Z2418,Z4022⟩,⟨Z724,Z1605,Z2753,Z724⟩,⟨Z980,(R u37 Z1910 37),(R u60 (R u57 Z2950 57) 60),Z980⟩,⟨Z1203,(R (R Z2196 u59 59) u171 171),Z3500,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1299,Z2344,Z3665⟩,⟨Z469,Z1533,(R Z2563 u178 178),Z4070⟩,⟨Z807,(R Z1734 u33 33),Z2812,Z807⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R (R Z3179 u64 64) u190 190),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1363 u59 59) u155 155),Z2370,Z3902⟩,⟨Z528,Z1557,Z2647,Z4134⟩,⟨Z903,(R Z1787 u33 33),(R Z2858 u117 117),Z903⟩,⟨(R u85 Z1110 85),Z2043,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1110 85)⟩⟩,⟨⟨Z177,(R u60 Z1409 60),Z2400,Z3940⟩,⟨Z660,Z1580,(R u60 Z2667 60),Z660⟩,⟨Z945,(R Z1865 u108 108),Z2909,Z945⟩,⟨(R u85 Z1170 85),(R Z2086 u33 33),Z3322,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1507,Z2434,Z4030⟩,⟨Z734,Z1620,Z2767,Z734⟩,⟨Z989,(R u101 Z1932 101),(R u57 Z2954 57),Z989⟩,⟨Z1216,(R u60 (R u44 Z2229 44) 60),Z3521,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1312 u154 154),Z2349,Z3742⟩,⟨(R Z481 u12 12),Z1539,(R (R Z2588 u113 113) u122 122),Z4104⟩,⟨Z818,Z1753,Z2823,Z818⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),(R (R Z3184 u64 64) u190 190),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u123 Z1377 123),Z2374,(R (R Z3923 u12 12) u76 76)⟩,⟨(R Z534 u12 12),Z1561,Z2651,Z4147⟩,⟨Z923,Z1798,(R (R Z2880 u64 64) u184 184),Z923⟩,⟨(R u21 Z1133 21),Z2047,Z3298,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z188 u76 76),Z1425,Z2406,Z3963⟩,⟨Z675,Z1585,Z2680,Z675⟩,⟨(R Z959 u17 17),(R Z1870 u108 108),(R u57 Z2918 57),(R Z959 u17 17)⟩,⟨Z1187,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3328,Z1187⟩⟩,⟨⟨Z404,Z1513,Z2465,Z4053⟩,⟨Z772,(R (R Z1632 u64 64) u160 160),(R Z2776 u53 53),Z772⟩,⟨(R Z1013 u148 148),(R u101 Z1937 101),(R u123 (R u121 Z3038 121) 123),(R Z1013 u148 148)⟩,⟨Z1222,(R u60 (R u44 Z2240 44) 60),Z3546,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1331,Z2359,Z3817⟩,⟨Z502,Z1543,Z2594,Z4113⟩,⟨(R Z825 u76 76),(R Z1760 u97 97),Z2838,(R Z825 u76 76)⟩,⟨(R Z1102 u150 150),Z2021,(R (R Z3209 u122 122) u125 125),(R Z1102 u150 150)⟩⟩,⟨⟨(R u65 Z127 65),Z1395,Z2385,(R (R Z3929 u12 12) u76 76)⟩,⟨Z556,Z1566,(R u60 Z2656 60),Z4163⟩,⟨Z929,Z1808,Z2886,Z929⟩,⟨(R u21 Z1143 21),Z2052,Z3305,(R u21 Z1143 21)⟩⟩,⟨⟨Z284,(R Z1470 u157 157),Z2413,Z3974⟩,⟨Z700,Z1589,Z2689,Z700⟩,⟨Z969,(R u101 Z1895 101),(R u57 Z2928 57),Z969⟩,⟨Z1199,Z2170,Z3427,Z1199⟩⟩,⟨⟨(R u1 Z415 1),Z1517,(R Z2484 u108 108),Z4057⟩,⟨Z780,Z1653,Z2794,Z780⟩,⟨Z1036,(R u37 Z1959 37),(R (R u123 Z3050 123) u124 124),Z1036⟩,⟨Z1227,(R u101 Z2304 101),Z3613,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
