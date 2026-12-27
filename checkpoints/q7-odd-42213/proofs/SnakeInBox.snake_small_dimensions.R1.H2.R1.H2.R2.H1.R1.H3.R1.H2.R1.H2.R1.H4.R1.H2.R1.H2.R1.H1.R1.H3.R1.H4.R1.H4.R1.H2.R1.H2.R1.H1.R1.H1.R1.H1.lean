import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1885664 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 123709085556937) (lf 3342667) (lf 141838207991812)) (node (lf 10404369013426501156891) (lf 9298154428528259072156) (lf 123155772080156) (lf 10404369013426501156891)) (node (lf 103366442524820) (lf 132506789404841) (lf 126458870415456) (lf 103366442524820)) (node (lf 55531042021381) (lf 1139548160517701820) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 13691388045) (lf 12544200348022960848916) (lf 3277149) (lf 13691388045)) (node (lf 88521357615255) (lf 140202699579599) (lf 1638472) (lf 88521357615255)) (node (lf 3825655861) (lf 140203773452495) (lf 3825655861) (lf 3825655861)) (node (lf 127008023060679) (lf 1024113) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 117110136316053) (lf 119311441764553) (lf 3391859) (lf 117110136316053)) (node (lf 123705863938201) (lf 13134550210374361710628) (lf 138549740404776) (lf 123705863938201)) (node (lf 106115288719513) (lf 2056437) (lf 106115288719513) (lf 106115288719513)) (node (lf 8560262142083443753096) (lf 3408153) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 100066162573463) (lf 1810525) (lf 98966247473176) (lf 100066162573463)) (node (lf 1044936280432255112) (lf 7047274597) (lf 117660629778496) (lf 1044936280432255112)) (node (lf 69823216672799) (lf 16577781943) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906480325) (lf 3506485) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 2617319431) (lf 123709085524113) (lf 3375445) (lf 2617319431)) (node (lf 85837127663781805736280084) (lf 52232909938719) (lf 139648446742556) (lf 85837127663781805736280084)) (node (lf 134153036538004) (lf 132506789159081) (lf 131956697071716) (lf 134153036538004)) (node (lf 125908377215173) (lf 8523604031) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 44531361898505) (lf 9003002018649834406036) (lf 3318163) (lf 44531361898505)) (node (lf 18144022470681) (lf 1843297) (lf 1867876) (lf 18144022470681)) (node (lf 3825655833) (lf 1974385) (lf 3825655833) (lf 3825655833)) (node (lf 126458200129735) (lf 925761) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 1237015) (lf 123709622493385) (lf 3219847) (lf 1237015)) (node (lf 106113677861009) (lf 129757943210180) (lf 123157382692916) (lf 106113677861009)) (node (lf 101716973658265) (lf 2056403) (lf 101716973658265) (lf 101716973658265)) (node (lf 1794253) (lf 3162395) (lf 1794253) (lf 1794253))) (node (node (lf 10330428900450345598996) (lf 105181121531399715726917660) (lf 117657945423896) (lf 10330428900450345598996)) (node (lf 4228243495) (lf 7047274537) (lf 139650862661696) (lf 4228243495)) (node (lf 140200686117023) (lf 2056315) (lf 140200686117023) (lf 140200686117023)) (node (lf 14966989007) (lf 3506487) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 40133852274697) (lf 14430150867) (lf 3490133) (lf 40133852274697)) (node (lf 103914654638235) (lf 123710025195735) (lf 105563719991326) (lf 103914654638235)) (node (lf 11437260579666835849238) (lf 139104396091597) (lf 138554572243056) (lf 11437260579666835849238)) (node (lf 125358554284229) (lf 1148555360443547838) (lf 125358554284229) (lf 125358554284229))) (node (node (lf 46732801122323) (lf 1540282755446358038) (lf 3391845) (lf 46732801122323)) (node (lf 87046201075363972785569808) (lf 1013431976714764448) (lf 2080894) (lf 87046201075363972785569808)) (node (lf 3825639449) (lf 1085498367919390896) (lf 3825639449) (lf 3825639449)) (node (lf 12101532526851584983048) (lf 3350935) (lf 12101532526851584983048) (lf 12101532526851584983048))) (node (node (lf 47830836387863) (lf 1794139) (lf 1179664) (lf 47830836387863)) (node (lf 7084274890716363292816) (lf 57731273482311) (lf 109963377180726) (lf 7084274890716363292816)) (node (lf 1548349) (lf 16980549813) (lf 1548349) (lf 1548349)) (node (lf 6241787981) (lf 3522845) (lf 6241787981) (lf 6241787981))) (node (node (lf 88520954929301) (lf 139103053766869) (lf 138548666662936) (lf 88520954929301)) (node (lf 3691421747) (lf 57731139051561) (lf 131954818023496) (lf 3691421747)) (node (lf 1581121) (lf 16980599003) (lf 1581121) (lf 1581121)) (node (lf 16040714383) (lf 3547567) (lf 16040714383) (lf 16040714383)))) (node (node (node (lf 110512261243017) (lf 1744981) (lf 3473751) (lf 110512261243017)) (node (lf 52228882915351) (lf 123710025162911) (lf 1376296) (lf 52228882915351)) (node (lf 135252279746710) (lf 13503521126143398363182) (lf 135252279746710) (lf 135252279746710)) (node (lf 56630687899719) (lf 8523849793) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 46731190509573) (lf 9076798002144061571222) (lf 3285391) (lf 46731190509573)) (node (lf 123705863954585) (lf 194620404039779) (lf 109962437656616) (lf 123705863954585)) (node (lf 106115288719541) (lf 811059) (lf 106115288719541) (lf 106115288719541)) (node (lf 128107132035271) (lf 3211529) (lf 128107132035271) (lf 128107132035271))) (node (node (lf 47832447049751) (lf 14967087323) (lf 85772107743256) (lf 47832447049751)) (node (lf 127555698294953) (lf 130857454854342) (lf 131953610063926) (lf 127555698294953)) (node (lf 139101174472861) (lf 17114783975) (lf 139101174472861) (lf 139101174472861)) (node (lf 14027432133) (lf 3260715) (lf 14027432133) (lf 14027432133))) (node (node (lf 7969822190145161560200) (lf 139103322218701) (lf 98966515908636) (lf 7969822190145161560200)) (node (lf 31339638579221) (lf 132506789404901) (lf 139652204838996) (lf 31339638579221)) (node (lf 869299194036617376) (lf 8389500989) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 101553901350691461298454544) (lf 3195211) (lf 101553901350691461298454544) (lf 101553901350691461298454544))))) (node (node (node (node (lf 872488965) (lf 132505178579145) (lf 3457357) (lf 872488965)) (node (lf 10404369013426366930962) (lf 1826911) (lf 125354795368476) (lf 10404369013426366930962)) (node (lf 134153036562613) (lf 128108608430249) (lf 131956428636256) (lf 134153036562613)) (node (lf 11953940561512800755716) (lf 1139544861982818492) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 25840603766799) (lf 1531274456545656852) (lf 3342685) (lf 25840603766799)) (node (lf 105014166282383) (lf 140202699579551) (lf 1736788) (lf 105014166282383)) (node (lf 4362543159) (lf 131957436235982) (lf 4362543159) (lf 4362543159)) (node (lf 127008023109831) (lf 1024097) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 117110136348821) (lf 123709622509769) (lf 3252619) (lf 117110136348821)) (node (lf 106113677893777) (lf 13134568226422339960868) (lf 100067638165556) (lf 106113677893777)) (node (lf 101717107875993) (lf 2007251) (lf 101717107875993) (lf 101717107875993)) (node (lf 745551) (lf 3473689) (lf 745551) (lf 745551))) (node (node (lf 117658348617879) (lf 68725987057749) (lf 100065759117336) (lf 117658348617879)) (node (lf 385069) (lf 57731273498697) (lf 126456722931776) (lf 385069)) (node (lf 96114251527134608856825886) (lf 16577650871) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15906480269) (lf 3522869) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 4764803079) (lf 132506252353681) (lf 3391829) (lf 4764803079)) (node (lf 85837127663780156267462668) (lf 52232641437727) (lf 1294366) (lf 85837127663780156267462668)) (node (lf 1499191) (lf 13429788193594314162220) (lf 131956831289446) (lf 1499191)) (node (lf 125908377247941) (lf 14093884496544365527102) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 44532435656713) (lf 9002984002601856041108) (lf 3342687) (lf 44532435656713)) (node (lf 18144022470673) (lf 6510338141) (lf 1884262) (lf 18144022470673)) (node (lf 4362543157) (lf 132507192107217) (lf 4362543157) (lf 4362543157)) (node (lf 1646665) (lf 794689) (lf 1646665) (lf 1646665))) (node (node (lf 30238247673875) (lf 123709622493337) (lf 3416479) (lf 30238247673875)) (node (lf 123705863905425) (lf 134155989721284) (lf 138550545711156) (lf 123705863905425)) (node (lf 106115288604825) (lf 137455464251602) (lf 106115288604825) (lf 106115288604825)) (node (lf 1794255) (lf 3195163) (lf 1794255) (lf 1794255))) (node (node (lf 10330428896601853558792) (lf 123709890978005) (lf 123155503644696) (lf 10330428896601853558792)) (node (lf 106114751733905) (lf 7584161893) (lf 117661166649416) (lf 106114751733905)) (node (lf 140200551833759) (lf 8389615675) (lf 140200551833759) (lf 140200551833759)) (node (lf 14966972615) (lf 3522871) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 40134926082057) (lf 14698586323) (lf 3539285) (lf 40134926082057)) (node (lf 8117414157133615890572) (lf 140202833862875) (lf 123155906297886) (lf 8117414157133615890572)) (node (lf 104465954168982) (lf 139104127590605) (lf 139654889193596) (lf 104465954168982)) (node (lf 125358554316997) (lf 1148555359906676926) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 29139004497941) (lf 1540278906820018198) (lf 3457381) (lf 29139004497941)) (node (lf 106113677910173) (lf 1013431976714698912) (lf 98967321215016) (lf 106113677910173)) (node (lf 4362543145) (lf 1085498367650955440) (lf 4362543145) (lf 4362543145)) (node (lf 12101532530700077006856) (lf 3416479) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 47830433718279) (lf 6376104027) (lf 100065222246416) (lf 47830433718279)) (node (lf 55528894308389) (lf 57731273252903) (lf 117659958689846) (lf 55528894308389)) (node (lf 68723570810909) (lf 16443547861) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241755205) (lf 3490079) (lf 6241755205) (lf 6241755205))) (node (node (lf 119307280507029) (lf 123709890928845) (lf 139648178307096) (lf 119307280507029)) (node (lf 3959873587) (lf 7584161865) (lf 138551887888456) (lf 3959873587)) (node (lf 106115691389089) (lf 17114816731) (lf 106115691389089) (lf 106115691389089)) (node (lf 8781650092566125265038) (lf 3227973) (lf 8781650092566125265038) (lf 8781650092566125265038)))) (node (node (node (lf 109961364504713) (lf 1531274456545771588) (lf 3490135) (lf 109961364504713)) (node (lf 86441664234464075638292494) (lf 140202833862863) (lf 1474612) (lf 86441664234464075638292494)) (node (lf 135252682399894) (lf 140203907735783) (lf 135252682399894) (lf 135252682399894)) (node (lf 47833655336967) (lf 1040497) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 46732801187861) (lf 9076798002144061472918) (lf 3342703) (lf 46732801187861)) (node (lf 123705863954577) (lf 1876069) (lf 125355600674856) (lf 123705863954577)) (node (lf 101717107974313) (lf 679987) (lf 101717107974313) (lf 101717107974313)) (node (lf 8560262142083443769540) (lf 3326217) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 100615985504407) (lf 14832853203) (lf 86871619387416) (lf 100615985504407)) (node (lf 127555161366664) (lf 135255501365446) (lf 138550679928886) (lf 127555161366664)) (node (lf 139100905971869) (lf 17114783959) (lf 139100905971869) (lf 139100905971869)) (node (lf 14832771277) (lf 3309867) (lf 14832771277) (lf 14832771277))) (node (node (lf 17044376608787) (lf 123709890863261) (lf 100066027552796) (lf 17044376608787)) (node (lf 31339638464533) (lf 128108608659657) (lf 125358687682646) (lf 31339638464533)) (node (lf 869298094524989600) (lf 1139548161054703836) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123709085573321) (lf 3244363) (lf 123709085573321) (lf 123709085573321))))) (node (node (node (node (lf 4630585349) (lf 132506252353741) (lf 3260753) (lf 4630585349)) (node (lf 10404369013426501148690) (lf 69825498701911) (lf 131951865233436) (lf 10404369013426501148690)) (node (lf 1098981675520925844) (lf 132506789388489) (lf 138553498501216) (lf 1098981675520925844)) (node (lf 117111747322053) (lf 2089087) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 43432789811215) (lf 121510599237829) (lf 3211615) (lf 43432789811215)) (node (lf 8191210140627843072142) (lf 140202699514015) (lf 1753174) (lf 8191210140627843072142)) (node (lf 31339772715033) (lf 139654084813006) (lf 31339772715033) (lf 31339772715033)) (node (lf 117661570236615) (lf 1024065) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 98966516727957) (lf 123709622509721) (lf 3449251) (lf 98966516727957)) (node (lf 123705863938193) (lf 130307766132933) (lf 105565196386356) (lf 123705863938193)) (node (lf 106115288703145) (lf 2056439) (lf 106115288703145) (lf 106115288703145)) (node (lf 181425459019852) (lf 3490073) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 1253401) (lf 53332555767837) (lf 105563317338136) (lf 1253401)) (node (lf 163831125229612) (lf 7584161895) (lf 131954281152576) (lf 163831125229612)) (node (lf 106115691372703) (lf 860217) (lf 106115691372703) (lf 106115691372703)) (node (lf 6375989319) (lf 3359031) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1122313) (lf 8855378520966094717072) (lf 3424597) (lf 1122313)) (node (lf 85837127663781805736230924) (lf 69825364418591) (lf 98966650126366) (lf 85837127663781805736230924)) (node (lf 11437260579666835947542) (lf 139104396091621) (lf 138553901154406) (lf 11437260579666835947542)) (node (lf 116561924391109) (lf 1148555360443678942) (lf 116561924391109) (lf 116561924391109))) (node (node (lf 82814444134824463330082835) (lf 1761367) (lf 3514795) (lf 82814444134824463330082835)) (node (lf 18144022437905) (lf 1013431976714764496) (lf 1966192) (lf 18144022437905)) (node (lf 31339638497305) (lf 132507057856721) (lf 31339638497305) (lf 31339638497305)) (node (lf 40136939708425) (lf 3195139) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 47830433718291) (lf 123709622395033) (lf 3383707) (lf 47830433718291)) (node (lf 123708011454617) (lf 134156258156740) (lf 139650057355316) (lf 123708011454617)) (node (lf 4228358203) (lf 16980549861) (lf 4228358203) (lf 4228358203)) (node (lf 14631420108) (lf 3326235) (lf 14631420108) (lf 14631420108))) (node (node (lf 10330428900450345598984) (lf 139103322218715) (lf 126454038577176) (lf 10330428900450345598984)) (node (lf 132504104607913) (lf 7047258185) (lf 125357748158536) (lf 132504104607913)) (node (lf 105565935550622) (lf 8523833435) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040714439) (lf 3277119) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 79790579942186610048679940) (lf 14698602707) (lf 3359063) (lf 79790579942186610048679940)) (node (lf 1302559) (lf 123710025162959) (lf 138549069316126) (lf 1302559)) (node (lf 135252682408119) (lf 131957302001868) (lf 135252682408119) (lf 135252682408119)) (node (lf 1630279) (lf 1148553160883421374) (lf 1630279) (lf 1630279))) (node (node (lf 46731190542357) (lf 9076798002144061571270) (lf 3539301) (lf 46731190542357)) (node (lf 123705863954589) (lf 1013431976446263456) (lf 100066832859176) (lf 123705863954589)) (node (lf 4362543129) (lf 1085497268139327664) (lf 4362543129) (lf 4362543129)) (node (lf 114912455614661) (lf 3547567) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 47832447000599) (lf 6241869851) (lf 117657408552976) (lf 47832447000599)) (node (lf 56628540153895) (lf 1108016365787996358) (lf 125356540198966) (lf 56628540153895)) (node (lf 106115557138589) (lf 16443547829) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315628109) (lf 3522847) (lf 7315628109) (lf 7315628109))) (node (node (lf 6789122479188201341064) (lf 139103322218709) (lf 86871887822876) (lf 6789122479188201341064)) (node (lf 3691405331) (lf 7584161833) (lf 117661971955796) (lf 3691405331)) (node (lf 106115691323553) (lf 139654890217690) (lf 106115691323553) (lf 106115691323553)) (node (lf 1712209) (lf 3375433) (lf 1712209) (lf 1712209)))) (node (node (node (lf 15944059559941) (lf 1531274456545771540) (lf 3539287) (lf 15944059559941)) (node (lf 86441664369572614550798358) (lf 140202833862815) (lf 1490998) (lf 86441664369572614550798358)) (node (lf 1515577) (lf 132507192058063) (lf 1515577) (lf 1515577)) (node (lf 56630687883271) (lf 1040481) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 46732801122309) (lf 9076798001593970114710) (lf 3482023) (lf 46732801122309)) (node (lf 123708011454623) (lf 57731139264549) (lf 126455112319016) (lf 123708011454623)) (node (lf 101717107974297) (lf 1666398938913718322) (lf 101717107974297) (lf 101717107974297)) (node (lf 8560226109437932765320) (lf 3490067) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 118209782161559) (lf 16846135515) (lf 1245208) (lf 118209782161559)) (node (lf 127555698237576) (lf 135255904018630) (lf 139650191573046) (lf 127555698237576)) (node (lf 138551351550108) (lf 17114783927) (lf 138551351550108) (lf 138551351550108)) (node (lf 15906513101) (lf 3375413) (lf 15906513101) (lf 15906513101))) (node (node (lf 32437673631771) (lf 139103322218653) (lf 105563585773596) (lf 32437673631771)) (node (lf 11363464596172608782356) (lf 128108608659625) (lf 131955757547606) (lf 11363464596172608782356)) (node (lf 1613893) (lf 1139548161054703804) (lf 1613893) (lf 1613893)) (node (lf 132505178595529) (lf 3260747) (lf 132505178595529) (lf 132505178595529))))) (node (node (node (node (lf 1006706695) (lf 132506252353737) (lf 3342673) (lf 1006706695)) (node (lf 10604478619) (lf 53332690001951) (lf 138548935098396) (lf 10604478619)) (node (lf 134152768102548) (lf 132506789388457) (lf 139653010145376) (lf 134152768102548)) (node (lf 125907840344261) (lf 8523833439) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 13825605775) (lf 9003002018649834406084) (lf 3277151) (lf 13825605775)) (node (lf 1318945) (lf 8265145767599913156766) (lf 1835104) (lf 1318945)) (node (lf 3825655849) (lf 139654017630414) (lf 3825655849) (lf 3825655849)) (node (lf 126457663258823) (lf 925793) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 116558702772373) (lf 119311441666201) (lf 3187075) (lf 116558702772373)) (node (lf 123708011454621) (lf 134156258181349) (lf 117659824472116) (lf 123708011454621)) (node (lf 106115288703129) (lf 2023635) (lf 106115288703129) (lf 106115288703129)) (node (lf 1695949) (lf 3522841) (lf 1695949) (lf 1695949))) (node (node (lf 10330320810210796666888) (lf 68725718556701) (lf 109961363914776) (lf 10330320810210796666888)) (node (lf 4094009381) (lf 7047274569) (lf 138551351017536) (lf 4094009381)) (node (lf 140200686117047) (lf 852024) (lf 140200686117047) (lf 140200686117047)) (node (lf 14027448519) (lf 3408183) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 40133315338247) (lf 5839167571) (lf 3473749) (lf 40133315338247)) (node (lf 88521223397525) (lf 105785658228184424664121374) (lf 100066161770526) (lf 88521223397525)) (node (lf 11437233557518980268054) (lf 132507057823949) (lf 139653412798566) (lf 11437233557518980268054)) (node (lf 125358017413317) (lf 1148555360443678910) (lf 125358017413317) (lf 125358017413317))) (node (node (lf 1220629) (lf 1540282755446358086) (lf 3342691) (lf 1220629)) (node (lf 18143888220177) (lf 8302034753247350751392) (lf 2064508) (lf 18143888220177)) (node (lf 3825639465) (lf 1085498367919587536) (lf 3825639465) (lf 3825639465)) (node (lf 12101532530700077023300) (lf 3326211) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 30238650343447) (lf 977398781112287384) (lf 3506559) (lf 30238650343447)) (node (lf 123708011454609) (lf 1892455) (lf 105565330604086) (lf 123708011454609)) (node (lf 4228341787) (lf 16980549845) (lf 4228341787) (lf 4228341787)) (node (lf 1679437) (lf 3440925) (lf 1679437) (lf 1679437))) (node (node (lf 10330428900450345582600) (lf 123709890977949) (lf 131951596797976) (lf 10330428900450345582600)) (node (lf 132504104607889) (lf 7047258153) (lf 126457259802696) (lf 132504104607889)) (node (lf 139650863194294) (lf 17114833147) (lf 139650863194294) (lf 139650863194294)) (node (lf 16040845519) (lf 3350935) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 79791760605864921497911300) (lf 119861130461395) (lf 3408215) (lf 79791760605864921497911300)) (node (lf 52231030448159) (lf 140202833862871) (lf 139648580960286) (lf 52231030448159)) (node (lf 1107989974287310998) (lf 138554371768524) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 47834058006599) (lf 1040509) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 46732801155093) (lf 8191327264458147414166) (lf 3342701) (lf 46732801155093)) (node (lf 106113677910169) (lf 1013430876934635680) (lf 105564391079976) (lf 106113677910169)) (node (lf 3825541145) (lf 811091) (lf 3825541145) (lf 3825541145)) (node (lf 110514274869385) (lf 3383707) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 47832446984211) (lf 6376087635) (lf 123154966773776) (lf 47832446984211)) (node (lf 1384489) (lf 135255904026855) (lf 126456051843126) (lf 1384489)) (node (lf 139101174472885) (lf 16443416757) (lf 139101174472885) (lf 139101174472885)) (node (lf 100344827939109294114897932) (lf 3326241) (lf 100344827939109294114897932) (lf 100344827939109294114897932))) (node (node (lf 7969822190145161576584) (lf 123709890928797) (lf 1277980) (lf 7969822190145161576584)) (node (lf 1482805) (lf 7047028777) (lf 131955623329876) (lf 1482805)) (node (lf 869299194305118368) (lf 2072701) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 101553901350691461298487312) (lf 3457353) (lf 101553901350691461298487312) (lf 101553901350691461298487312)))) (node (node (node (lf 42333143965709) (lf 1531270608053633044) (lf 3178845) (lf 42333143965709)) (node (lf 86441664369572614550765582) (lf 140202699612375) (lf 1572928) (lf 86441664369572614550765582)) (node (lf 31339772813337) (lf 140203907735759) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211393167559) (lf 1040449) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 99516339658901) (lf 123709622509781) (lf 3359091) (lf 99516339658901)) (node (lf 106113677893785) (lf 57731139018789) (lf 131952670539816) (lf 106113677893785)) (node (lf 106115288719529) (lf 2023669) (lf 106115288719529) (lf 106115288719529)) (node (lf 8560262142083443769480) (lf 3375385) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 118209782210711) (lf 9224371956933029675162) (lf 92369177608216) (lf 118209782210711)) (node (lf 1044936280432255112) (lf 1908841) (lf 109964048269376) (lf 1044936280432255112)) (node (lf 1564735) (lf 16577781975) (lf 1564735) (lf 1564735)) (node (lf 14832738501) (lf 3391797) (lf 14832738501) (lf 14832738501))) (node (node (lf 50029859676187) (lf 139103053717709) (lf 109961632350236) (lf 50029859676187)) (node (lf 11363446580124630417428) (lf 132506789404873) (lf 139652339056726) (lf 11363446580124630417428)) (node (lf 55531042054213) (lf 1139548161054572732) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506252353743) (lf 3293515) (lf 132506252353743) (lf 132506252353743))))))
set_option maxRecDepth 65536 in
private def p1885664 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c228ac20f0461 0xd041c044318896 0xdc07e43818706 0x51c082438381e2) (w 0xa8411a410582aa 0x113420a451786b6 0xf921fac3f50a33 0x146e1df83e5889a)) (q (w 0x5b228ec05500d1 0x147e1c6839306ba 0x14861a383490719 0xdec113830d031d) (w 0x148e109834f06e2 0xefa047c08f010d 0xcec11845258a32 0x164078810c8463))) (q (q (w 0xd3c1b7837a8a4f 0x14ae107821c8a53 0x8ea296c35b0471 0x67c11bc237068e) (w 0xcc07e423b852a 0x139c05e8494868f 0x51c25b452f8a0a 0xdbc1bf45318292)) (q (w 0x105422684088a67 0x33405b8492882b 0x55c1a88532889b 0x8bc20a821e8a6b) (w 0x10fc19e4537841e 0x5ac08943b7876e 0x102e225840a887f 0x12de25b8143099d)))) (q (q (q (w 0x12dc0a0814b0969 0x117c09f8464896f 0x3fa22fc4b708c6 0x68416d44b78242) (w 0x13a421f84ce8a73 0xf3c222840c887f 0x89a110c08d0442 0x11241e543cf830a)) (q (w 0x1036076817a8797 0x12da222c207056d 0x52c25944b781e2 0xffa274c531098a) (w 0x3940e283db0852 0xd440ab837e87b7 0x2dc0b4817887ff 0x10a61ae8116816f))) (q (q (w 0xdfa052c1690149 0x130a29dc15b06a2 0x12d2259c4b30286 0x12ce2598149027a) (w 0x103a25ac44b07bd 0xb0410f8433087a 0x14ee1b7853a8867 0x1312208c42d0821)) (q (w 0x97a29ec4c9019a 0xc24256453f86e2 0x9e4156454181ba 0x15161ae81188a87) (w 0x7ac12c81df0399 0x5e22a3c2b5056e 0xa74052454981da 0xecc1f340a5817a))))) (q (q (q (q (w 0x48407883df021a 0xd8c08c43b3896e 0x3b406f44b7893a 0x5640bd40df8612) (w 0x624165454b817e 0x153e1b7838c8a9b 0xeba1fdc44307f5 0x10b420d43af8762)) (q (w 0x106e1b8834a8763 0xf1a221c11f0a4d 0x5fc10d43c7876a 0x11e601a84788a4f) (w 0x3fa1f5c3b507d5 0x154601b811f01e2 0xf021dac3b507c5 0x3fa1efc3df0896))) (q (q (w 0x10f41fb43e3806e 0x11e21e1c3c307ef 0xf0c0374479806e 0xf0e20583c080df) (w 0x1a22a9c3b507c5 0x8722aac21d0786 0xdbc1c745578786 0xf2622383c8871f)) (q (w 0x87203cc01900f1 0x1fc1ed444784ce 0xa4411a407d80fa 0xa5c1c8407f842a) (w 0x8721edc36302ce 0x19a2acc515082a 0x10fc24845578aae 0xc9221fc04900a2)))) (q (q (q (w 0xfd40d8432583da 0x14ac20a823287eb 0xada20ac20f0332 0xad2295c2790402) (w 0x17425b455b8532 0x7fc14a82b480bb 0x8e011807c8abb 0xd7403ec1670229)) (q (w 0xbdc17484ee8abf 0xdf6186837c8ac3 0x22b1c3970a19 0xd6416b43af875e) (w 0x159e1af82da8acb 0xbbc284456985f2 0xe84272456b85ea 0x14b614b852c8adb))) (q (q (w 0x111a214c1670851 0x42c02e456f841e 0x15c61cb84ae80bb 0x15ce2af84b102ae) (w 0x15cc08183510ae1 0x12722b9c55f0962 0x127c08e8573024e 0x9d411441338266)) (q (w 0x111e01d84468ae7 0xf522acc20f0ab1 0x4bc24d43d587e2 0xfec1f941338266) (w 0x13c20c1c183038a 0xe521f9c2f705ea 0x9a1c9c393068a 0x90c11d402783e2)))))) (q (q (q (q (q (w 0x8ee09c842883e3 0xe0a082c03f0209 0xd4c2a64383823e 0xb361a682cc872b) (w 0x21fdc055087d 0xef40164001875a 0x3961ec80e4805b 0x7121d6c3f90389)) (q (w 0x10040e243bd87fa 0x75e20181d6838b 0xcf215cc42f0571 0x75a19ec44b0882) (w 0x10b41e241d7887a 0xf4e21683d2878b 0xf42016c42d0059 0x112400043d187e2))) (q (q (w 0xeb622483ac8003 0x3921ecc4390809 0x10e41de40e58872 0xf361f783cc877b) (w 0xf5a1ddc3ef0775 0x72429143d787de 0xfc61b082da87df 0x6fa1fcc12b06cd)) (q (w 0x13b20dfc2070612 0xdea1fec2eb05e6 0x7fc1564401862a 0x7411044038536) (w 0x8c04f401d8302 0x8e04f8025013a 0x6ca012c31b05ad 0xf0c111406f80de)))) (q (q (q (w 0x6ce1b78390813b 0x12e02580f50219 0x4e402f8165022d 0x5a4247405f86c6) (w 0x59c24b411789ba 0x145a08bc11702ca 0x9fc1e74221833e 0x58c07283ec8787)) (q (w 0x55c08440e5829a 0x55c257414d86a2 0x55c0aa848682c7 0xd440ab810287db) (w 0x4e4214c4af080b 0x10be1d184ae885b 0xcca21cc1a10acd 0x4e4202443d8636))) (q (q (w 0x74c0ea82c2887f 0x110618d839283ab 0xc6c17f81a105a9 0x112e1ce84b08893) (w 0x20a243c42d0939 0x20e04d809f029e 0x27e1d583a309cd 0x44224bc31f0a9d)) (q (w 0x5ea036c06d0a36 0x106c0e640ef81de 0xc4413f852882f7 0x106e14f823484ff) (w 0x92224c35b0891 0x7ec15a40258602 0x13b6186837a89bb 0x130228dc30f0669))))) (q (q (q (q (w 0xbac25f45238746 0xb9c25e454d8976 0xbcc25f44bd8972 0x13402983ae8acf) (w 0x9240c48226809b 0x6261ae811480a7 0xab22bac2070669 0xad20fdc29503f6)) (q (w 0x15e61218577840e 0x94e12982570439 0x103212bc0550465 0x274034440d828a) (w 0x81c12182ac813b 0x15f610582b28af7 0x15fe1ac831b0719 0x160618f829b0725))) (q (q (w 0xe0226ec29509b9 0x3b42a5458382b2 0x161607680b68a97 0x4022c3c33f0a65) (w 0xc2406c4589828a 0x163607681450b17 0xa9618f82a50725 0x10d22b9c34f0ae5)) (q (w 0x47c0864435876a 0x584078804f0b1f 0x164e06382b28b23 0xe322cac30d058d) (w 0xd3c1e145978646 0xd9a1e1c2110482 0xd34276459985ee 0x166e06682b089db)))) (q (q (q (w 0xaca2cec1550b11 0xbbc1b3459f853a 0x14fa093c1270b43 0xd341be453f8522) (w 0x7f60fe833286fb 0xf6a2d1c2150471 0xd3c11343db86de 0x9d429445a584ea)) (q (w 0x1041ab81068a53 0x169e1aa81068083 0x1de126801900ed 0x125a2d4c12f06cd) (w 0xd7c0d244978536 0x11f22d5c2d705b2 0xf41d745ad82b6 0x85429f45af8062))) (q (q (w 0xbcc285453f84da 0x4c41b345b185ce 0xd6c10a841a8b67 0xfc617e83f08837) (w 0x6ca1e7c273079d 0xe3a2dac35b052e 0x16aa2dbc31b06b2 0xada16cc2d903ce)) (q (w 0x81c1248277018e 0x7f618f81fc8b73 0x11122ddc12106cd 0x78c18a4445849a) (w 0x1e6126807883c7 0x166c0f4c1e9056d 0x81419a45bd819a 0x82c15a43118622))))))) (q (q (q (q (q (q (w 0x961ac80248b7f 0xfba029c35300a5 0x90c0fd43ef84e2 0x170619f810283f7) (w 0x12f200ec0390039 0x78c04940398ac2 0x7841c041e38702 0x3fc21a82c0897b)) (q (w 0xacc103824e81ff 0x149428a42c18562 0x154035443580d2 0xd741a545258252) (w 0x924156456186de 0xe8c28945c3840e 0xeb4212828e8b8b 0x171e0cc8232875b))) (q (q (w 0x15e02b80f5021d 0x14422e4c3970961 0xbb427845cb874e 0x172a1fec3fd0a12) (w 0xe7428945098746 0x17360a380408b97 0x141a2e5c3a30b95 0xe5c2824507872e)) (q (w 0x7a60f482b08b9f 0x44e0b2813f0225 0x157a2d2c23f0b49 0x68403f45d1827e) (w 0xb8426b407f86be 0x50c26d44d589aa 0xbf416b44d788e2 0x4be097859885fb)))) (q (q (q (w 0xada25ec1df0979 0xae22e9c0cd048a 0x17560cc819b0b5e 0x175e1d483a109cd) (w 0x4322ecc3610231 0x436078811f00aa 0x4422edc2f905ad 0x1aa088c0d5009e)) (q (w 0xcec12b45dd878e 0x4cc24c45df821e 0x169610885a48bc3 0x9dc14c823f055d) (w 0x2c00485de855f 0x53c040400980aa 0x20613e85828017 0x8ca0a7c34d058d))) (q (q (w 0x13602683af033a 0xef61de842104d1 0x11f2210c1570b59 0x11ee244847b0476) (w 0x11ea244c13706cd 0x122424c447b80c6 0x2b4005802c8913 0x5c02580f5015e)) (q (w 0x7141e683bb075e 0x74c0bf81810012 0x87c28e852504a6 0x83c12b81e5043a) (w 0x78a004c0550a2a 0x2e063827d0582 0x124a00bc39f093d 0x5da016c0b3018e))))) (q (q (q (q (w 0x5c423d404b82ce 0x140d681828167 0x94c119806b03ca 0x87410f81d30a2a) (w 0xc341664005841e 0x2e0ac800a81eb 0x126a08dc35d0235 0x8240104181806e)) (q (w 0x24c1588313049e 0x9f404081590566 0x122422e4021818e 0xbfc10381ba8103) (w 0x126c0a384288127 0xfc0aa81008307 0x40614981cc807f 0x127a0d6c13d0a89))) (q (q (w 0xe7425341bb874a 0x4ce099836683a7 0xdb41c5839b0631 0x5940bb41e38386) (w 0xb3606682b684a7 0x46e08d8167093d 0x15da18cc55f09b5 0x59c0d9438b849a)) (q (w 0x5040c443bb86ba 0x11c426d83cd82ce 0xb2a23dc51309ce 0x59c24e4493869a) (w 0xd6418d85da89cf 0xd740b383908a27 0x130c1dd84c48a3b 0x14d424f4577899a)))) (q (q (q (w 0x5de0b181768b07 0x144c25645ad82d2 0x176e25884a90956 0x176a079c0f3076d) (w 0x3ca1dbc3970742 0x2f422d40f386d6 0x12021b5c44d08d6 0xd9a05fc0bf019a)) (q (w 0xe8c253444d8bc2 0x177e1e6849c88b7 0xac22bbc5770995 0x41c0d6807100e6) (w 0x153a0d6c13d06a2 0x11c2190c3590642 0x5940c445e38746 0x4741d1809f09b6))) (q (q (w 0xe8c24a409f86ce 0xd9a0c4c5c5013e 0x6242f185e58252 0x136405e85488313) (w 0x136608b855f091e 0xd740b5c16b0229 0x136424884cf0bc7 0x13662538367023a)) (q (w 0x175c297811702ed 0x13641b3811d0742 0x5de0c480810962 0x6260bc80ed0959) (w 0x5dc26cc5e508b9 0x6f40f0831682ef 0x3b41038309066a 0x14be031823a866b)))))) (q (q (q (q (q (w 0x10360aa80c70819 0x4422980cf0b7d 0x65419a84d1049e 0x102400685190466) (w 0xd4054821d0aae 0x12b4297840d0166 0x83c1168219094e 0x136a127c051012a)) (q (w 0x8b4127852f0742 0x20422e80950576 0xa0c22e85e5093e 0x5de2588177050e) (w 0xcd626285b308c9 0x114e26685b308e5 0xd9c261811d0abd 0x114c22e85e50b66))) (q (q (w 0x148a0bbc177066a 0x161428844538266 0x4cc29883a3092a 0x114e0bb8453074e) (w 0x119607680b70915 0x16b424a4473895a 0xdac24c84730742 0x4cc298845300ca)) (q (w 0x52c2c2445382ee 0xe8c26084950a12 0x45a239c1770266 0x2dc0bc848d0b76) (w 0x11ea246c4ad01da 0xd9a23dc4cb0b76 0x123424c44c1823a 0x9c052448d8266)))) (q (q (q (w 0x136c1c980eb00b6 0x14142dd8169016e 0x12341d084cb092a 0x11cc1b584c10932) (w 0x194141813308a6 0x9e258849f02ee 0x12aa052c0cd094d 0x102418085190b8e)) (q (w 0x127429380d900b2 0x12b41e684a101da 0xe8405284a700f2 0x4cc298844d041e) (w 0x12aa052c4af005e 0x128402c8301082a 0x3b41c5849d01b2 0x129c06684ad079a))) (q (q (w 0x3ae1d084ae816f 0x14c422680a5016e 0x67428040a58266 0x8cc0e283af004a) (w 0x23404c807b003e 0x140c1e885190112 0x115c2098409003a 0xec22381530742)) (q (w 0x14f406680bf0192 0xa2c143820f014e 0x16ec24d401d8512 0x3b40bc8167093a) (w 0x11ec00e83a1095a 0xa0c052844d00ca 0x52c0bb8027050e 0x127c2588177089a))))) (q (q (q (q (w 0xd40aa8484803b 0x7e017846f0b12 0x11c42c4803507d9 0xd9c094809e804f) (w 0xa1c1d18471092a 0x2f423a407b8b8a 0x1202016c02d0902 0xbc23580350b3a)) (q (w 0xd42d384828113 0xe8400f840d08ba 0x204044802f028a 0x20400e802f004e) (w 0x14bc247401f80f6 0x51408b8179017a 0x3840068556804f 0x93c05983070152))) (q (q (w 0x1034013809500a2 0x4a425384ad01da 0x514107822d08ba 0x11c40948318804f) (w 0x12c40a280270742 0xa0c03d801f06ce 0x16cc24d401f8102 0x7e00f845d004f)) (q (w 0x36203dc5a70951 0x12b407684a9060e 0x7400f844d0296 0x16ec2ef401d81d6) (w 0x7600e849e803f 0x2262d985bb08c5 0x864264800b08f1 0x10142bb400b805e)))) (q (q (q (w 0x4741bb845d0252 0xdbc28e808906ce 0x226258801d0506 0x52c202801f0935) (w 0x2360a58404803f 0x74044801f0899 0x7e13e8532803b 0x7624f801d0961)) (q (w 0x22609e813b0101 0x7404cc3a5095d 0x93400c81be813f 0x2ce09a8366814b) (w 0x2fe00e80b788ba 0x326183830d0591 0x41a070c12306cd 0x38424e411786a2))) (q (q (w 0x85c2b0413b803a 0x86425381ad04da 0xeac2588351045a 0x7414180bf0276) (w 0xec230409f813e 0x117205fc47908b2 0xfe424d413b806e 0x5de1848574827b)) (q (w 0x7600e809f0279 0x27e29a853b08f9 0x127209ec2ab0039 0xfc24f419d89b2) (w 0x45e08b84ae837f 0x7160708583095d 0x11f2119c13d094d 0x5240df424d874a)))))))) (q (q (q (q (q (q (q (w 0x11dc0ce844d074a 0x12ba0a4c01d04ce 0x71424e419d8a6a 0x52600e82610292) (w 0x9320dfc3a50921 0x99c01681bf016a 0x554025402d803a 0x12c0b581be8097)) (q (w 0x12e044802d06ba 0xb0402583a10909 0x99c1168219005a 0xb6141801d04c2) (w 0x127a025c0630231 0xe941198119818e 0x5ac160856c82d7 0xb404a852f049a))) (q (q (w 0x8cc133813d0292 0x8b4141801d04c2 0x6ea016c3a50432 0xb423b8089007e) (w 0xb60a4801d04ce 0xd7411685e30095 0x6b425740958112 0x984119802d012a)) (q (w 0x126c0a48283003a 0x2402a8004803b 0xb62d9845c8013 0x25606680c108f9) (w 0x126409ec5d1093d 0x741fc8133093a 0x76258801d0b76 0x2260448145099d)))) (q (q (q (w 0x224261813f0669 0x108408140898102 0xfea0a4c4af06a2 0xd42ac80490476) (w 0x117424d849d0292 0x2261d583a30112 0x98c130809f095d 0xeac044849b04ca)) (q (w 0x22626c802d003a 0xa9a04fc5df093d 0x5260d9838f03de 0x10bc0b5c4050935) (w 0x6ce0a583670242 0x27a0dfc5350935 0x127c22680890366 0x4f404040898756))) (q (q (w 0xd422e4081893a 0x1364040413d88ee 0x1ec0bf84a08103 0x127c25380cd00f2) (w 0x105c017840b0436 0x1ee10785150ab2 0x1194256808d01d5 0x1ee03d8059093e)) (q (w 0xfc0ce826708ed 0x13a403d849f04c2 0x20404f844d0266 0xfe24d801d0112) (w 0xfa03dc5450939 0xbc08b408d816e 0x2de1b38559023a 0x12409984b300f5))))) (q (q (q (q (w 0x2341d280e1016e 0x7624d801d007e 0x2de09984b3022d 0xd441bd81dd0399) (w 0xadc14984af06de 0x1c403981e90562 0x4cc259807b016e 0xe9400e84a704c2)) (q (w 0x76044803f011a 0x72038c3a90959 0x7624d803f01c2 0xfe00e83f90101) (w 0xfc00e85bb013d 0x135c03b84f2807f 0xfe401f407380ca 0xd42b7401d803a))) (q (q (w 0x7600e84b0807f 0x72004c1290011 0x1794243807b872e 0x2a040c49f08ba) (w 0x86401780bf0042 0x126a005c4610992 0x1ec21440218102 0x127c099802109d2)) (q (w 0xc9417e40218936 0x82040c36107e2 0x12aa010c01d073e 0x2360a180898bb2) (w 0x127a04fc1990111 0xa34245805b0226 0xd9c09585b308ba 0x2de24e801d0042)))) (q (q (q (w 0x1262089c1ff0565 0x12ba05bc133016e 0x32625484ad0192 0x45e0be817f0736) (w 0x67622e85b30041 0x27c0d9c3f5045d 0x137c0ac8252838b 0x340e2807308fe)) (q (w 0x25403c805b00ea 0x62400b405b8286 0xc2c07181e302be 0xdb419e82b90586) (w 0x16bc1de84370876 0x83c0cd81970332 0x3ec01d801d0736 0x10c4010836701f2))) (q (q (w 0x14541d8844f082e 0xac014809a80e7 0xee4134801504aa 0xc42d780010846) (w 0x20a000c03d0076 0x108c1e483d70162 0x2c200ac269083e 0x7dc04d840707ae)) (q (w 0x1c00a81c304aa 0x6c40d78001001e 0xe6c1cf813300e6 0x8401d8031003a) (w 0x10641fb841d07aa 0x13b428540018a2a 0xcf41f883690a1a 0x175425481950332)))))) (q (q (q (q (q (w 0x40e881d5035e 0xe6c130807b041e 0xd9c07c80fb003a 0xfdc20b84310042) (w 0x128405b85150832 0x25403c80650092 0x8401d805b0916 0x50c10780b7005e)) (q (w 0xaa400e807b073e 0x12840cc81b28003 0x403a800d0112 0xbc01d809500f2) (w 0x50c05b8021041e 0x27a000c01d073e 0x1282003c0490286 0x1392007c14300ee))) (q (q (w 0x3c06684df014a 0x14540248007001f 0x14dc20481950a32 0xe7c1cd8001043e) (w 0x74c05b801d041e 0x60ce849d003a 0x1502003c17f0191 0xe6c08b84a10032)) (q (w 0x403d801d0286 0x56076858a8003 0x11fa000c0010339 0x137c27984f10a96) (w 0x6000849c8053 0xe6c0468199001d 0xd9c02481950256 0x102428c8515045e)))) (q (q (q (w 0x2dc010801d041e 0x1e40038028801f 0xec1cf839b012a 0x86c10e817d005e) (w 0x403d801d001e 0x74c0a1820f0042 0x162c2334007803a 0x8bc2ec846d0332)) (q (w 0x156420480490a32 0x11bc076813b043a 0xe7c1cd833508be 0x3dc00e8133000e) (w 0x8400085b3016e 0x4cc24c849d041e 0x12000c0210b76 0xfa420583c50762))) (q (q (w 0xc1c163400787ce 0x177420e400f861a 0x86216849e803b 0xa618781870591) (w 0x14641e284110009 0xe0c002c3dd07c2 0xcfc165402b80aa 0xc610282b6805f)) (q (w 0x104c04b83eb0885 0x83c10e85590aaa 0xaa01dc051006e 0x39c072402b806e) (w 0x12b201ec10f01d2 0x4b424c405b801e 0x7600e851480e7 0x14414680a90869))))) (q (q (q (q (w 0x154415f821e80eb 0x107420b83b50816 0xdc10780550a2a 0x1ae1ef806a80ef) (w 0xb1a03cc31d0665 0xd34186807b85f2 0x2261a685948107 0xb7c24c82ef0952)) (q (w 0x153204ac001011b 0xfcc25c40978ad6 0x2541cd84ac8137 0x27e07680d8812b) (w 0x52c16f801901b9 0x422e80950942 0x37400c84a0812b 0x126417a85da814b))) (q (q (w 0x2c604680970576 0x2c4052c14b0149 0x422e809505be 0x2c60ab849a812b) (w 0x2de22e814b01b1 0x12ea052c0a508b9 0xe601c84bf0106 0x2da064c34d001d)) (q (w 0xe416f84ad01da 0x6ac17b82f305da 0x126201cc001012a 0x416f8095814a) (w 0x29601c800105d2 0xe405282e70001 0x35c04684ac8073 0x296000808d85ea)))) (q (q (q (w 0x127401b80550039 0x51409f800d0936 0x3b406c80db023a 0x416f8499095a) (w 0x12a200ec39b014a 0xdf424d849d00ee 0x3641b78145027e 0xb7c24c80ed0962)) (q (w 0x85a05bc4ad0002 0xd341bf834b04b6 0x12ac254836f06b2 0x2dc17282eb0962) (w 0x41168219003a 0xdc005401d814a 0xaf419e400b80ca 0xe1c08683b307ce))) (q (q (w 0x83c07880550712 0x59408a40b78002 0x12741b0813f01c7 0xb8405b80e58956) (w 0x2de146848b0002 0x12a41a6839b00b5 0x8b424d800b016e 0x40a005c2850506)) (q (w 0x2c1a880b7828a 0x3a600e80a50932 0xac2a8803d0219 0x1540948005000e) (w 0x161c1c8400581e2 0x43401d815f04c2 0x16003800506de 0xbac255857f0959))))))) (q (q (q (q (q (q (w 0x127402a800505c2 0xdbc1dd8131006e 0xa0c00084b10936 0x1601c80e9003a) (w 0x141a880b70931 0x1dc0724005814a 0x12aa00ec00105c2 0x127400782e50102)) (q (w 0x12a4015834d00b6 0x4c403a848b003a 0x126424d84770016 0x5440528001070a) (w 0x2e0ab815908f2 0x14641e284110011 0xe0c1ee83e107ca 0x3e2e8849c8013))) (q (q (w 0x12c424c849b0012 0x5640ab84790016 0xe4052800502a2 0xbb417385da800b) (w 0x2e0a284048013 0x1002002c005093d 0x1fa00ec37b03ba 0xc14014402b8486)) (q (w 0xe605a82ae8053 0x8a01dc1250221 0xd3402d40238156 0x16e0bf821e807b) (w 0x26a03ac1470809 0x126203bc3f30ace 0x7640c6407f811a 0x1fc0004081836a)))) (q (q (q (w 0x26e1d584a6811b 0x9604680250961 0x4052c2e10955 0x29425440ab8952) (w 0xe7c01280aa814b 0xca4046803d000a 0x12c418d8564804b 0x140128070811b)) (q (w 0x12b417584a8800b 0x13c417284ee804b 0x3960228228816b 0x12a074c1d9031d) (w 0x3142be404b81c6 0x3e60c581cc81c7 0x7a41f782050399 0x92c13a8445056e))) (q (q (w 0x436109856081f7 0x292087c3a70959 0x16ca088c07f007a 0x2941b3411585d2) (w 0x496194803d022f 0x494095c07f06cd 0x18c08d41258242 0x4942ef822d093a)) (q (w 0x127408681cc8267 0xd3c0998169054a 0x43624f812504fe 0xb7417f81eb0349) (w 0x49618d857f011a 0xdbc1d5810d06b2 0x436087822d070a 0x660a5801901bd))))) (q (q (q (q (w 0x12d428c823101f9 0x37e03483c1077e 0x732086c10d0895 0xe14092410f83fa) (w 0x1262092c35906de 0x12a40058133824e 0xdbc058837d0936 0x135426085c08277)) (q (w 0x8b4092835d0986 0x522092c36f06fa 0x9c409d812509ce 0xd3c11680b10a66) (w 0xe9c08684ad0552 0xeac24f839d0962 0x14cc13881cc824b 0xd3c13f82a50162))) (q (q (w 0x43425884ad02d2 0x127c09283a7073a 0x84c1a540b18756 0xc4c0e6410d839a) (w 0x3ee06680fa824b 0x4aa058c0b1094d 0xa4c2bf412b8bc2 0x52600b84b08277)) (q (w 0x12a424c85e10b41 0xd7424b810c82a3 0x59613f836f069e 0x9242dc821301c9) (w 0xbb418884a1039a 0xd3c24d85b305be 0x117425480ed04ea 0x55c05b40e581f6)))) (q (q (q (w 0xb7c03c80a4816f 0x126c07281ff0b66 0x3b41a7845d016e 0x1e605880fb0256) (w 0x12741ac8123022d 0xdbc13f8165021a 0x5c1a7849f0962 0x39620184b0816f)) (q (w 0x44c05181a903e5 0xa6c1c983590a3e 0x12c41b78497063e 0x28e0ff8275045a) (w 0x9d4051824901c9 0x2c403c80b7002e 0x1e6194812b007a 0xd9a051c24b0599))) (q (q (w 0x127a04bc5e1012e 0x1e404b40b78752 0x92c080859a812f 0x396294831304ea) (w 0x84c02980770899 0x1de13a8529024a 0x25a07dc0b70959 0x1de058807900ee)) (q (w 0x12b404bc39b0961 0x1de03c80770203 0x12aa089c24b0b79 0x117424c849b022a) (w 0xc8413a85350226 0xb941b3412b8536 0x12b41d484e302af 0x1e414d83210256)))))) (q (q (q (q (q (w 0x40403b80b10bc2 0x39400e407780f2 0xdbc13a834f0146 0x3e2f2800e81cb) (w 0x2d2012c02508ba 0xd6408640b58b62 0x14c22e800f016a 0x9418981250426)) (q (w 0xd3c1b7852901ca 0x2c403c810104ea 0xb942d9400f80ee 0x117425584ad0936) (w 0x44c14d85350642 0x1e4007810104ea 0x128c03c80fb0162 0x40c24d400f800a))) (q (q (w 0x12a417684a0804b 0x68418182da80ef 0x3fc19d843280f3 0x2c606982f102fe) (w 0x2d6108823f0469 0x8d2072c31d05a9 0x24404340fb8686 0xfbc10640ff8142)) (q (w 0x72081c1c90396 0xdc4081820700a6 0x14e1a7821304da 0x168a081c3a909f9) (w 0x8dc0da81b9005e 0x44e08184e0821b 0x3c103801d021a 0xac405e80a1055a)))) (q (q (q (w 0xd9a00ec37104da 0x13ec09a810d85da 0x69a092c46909d6 0x72c2d1823706be) (w 0x4ac09284e08257 0x28400e820d09da 0x2e400781c90396 0xab415880bb017a)) (q (w 0x129200ec37104da 0x76007801d0a7e 0x138409282070205 0xd3412f80a10472) (w 0x3c00e833f0686 0xab41b880bd0172 0xe0200ec26d0562 0x97c04880a1862a))) (q (q (w 0xdc40e484010686 0x24429f81028177 0xdc405d834d06fe 0x8240688207000a) (w 0x9b41588171055a 0x21c29f40bb803a 0x304095c01d024b 0x40c060c26d0562)) (q (w 0xab410380050176 0x1425240bb84da 0x14fc08c80868207 0x7415880bb0206) (w 0x38426940bb84da 0xe7c27f40e1835a 0xbb41fc84c701c2 0x30427084eb09f6))))) (q (q (q (q (w 0x166c065820d09da 0xab41b881c90396 0x2ec002826d0562 0x8d416c81a68183) (w 0xe0419f832d0656 0x85429f809106fe 0xdc415682b10396 0x344081809184da)) (q (w 0x30405d801d0562 0x32e13682ad0416 0x4aa068c0c108b9 0x38613682b1018e) (w 0x44176817f00dd 0x13ec263813109d6 0x2fc06880e108aa 0x82c06583ff018e))) (q (q (w 0xac4053837109da 0x1413682ad03ea 0x44a037c0bb0182 0x33c0628125000a) (w 0x72c05d806f041a 0x9b415882ad0392 0x244106406f803a 0x7240e5812b018a)) (q (w 0x24613682ad0562 0x97a05dc00f09e9 0xdc41098573011e 0xac400e80bb04da) (w 0x76037809104da 0x13e2047c0450ae5 0x3c1cd84f50a5a 0x13dc158825f01fe)))) (q (q (q (w 0x81c037820900a6 0x9b41bf82ad003a 0x85405d409186e2 0x7410480530122) (w 0x246037826d055a 0xac407f85a30175 0xdc41a1825f067e 0x7410480530122)) (q (w 0x284037826d055a 0x741038091069a 0x7613681c9055a 0x128c007823f0949) (w 0x3c2524053803a 0x7412284a480df 0x14a048c053000a 0x1dc01340538206))) (q (q (w 0x11740bd834d06a2 0x14c121821506c6 0x24400e81c90396 0xa4c28e40278522) (w 0x9e013806e80a7 0x23a048c19f0469 0x732047c211047e 0x56406384bd03d2)) (q (w 0x8fc2d2808f04ea 0x9c21f84a50946 0xb7c2d94027801e 0x3b4080408f81b2) (w 0xddc010849b011e 0x117409f83db02e2 0x860138005094a 0x9e14a82430121))))))))) (q (q (q (q (q (q (q (q (w 0x1372047c0210899 0x14ac0e680918486 0x23c010807e8143 0x3c02e84a48043) (w 0x153a010c0210282 0x79c0d3408f86b6 0x127403f85ba8177 0x1d603a849b0042)) (q (w 0x40200ec2910039 0x174c1588205052e 0x734066824504f2 0xff203fc245003a) (w 0x3ea05fc2df0926 0x2fc2dd40c1867e 0x9d40c6849d0936 0x1fc0e381e90aba))) (q (q (w 0x33401080750016 0x91400e80a1048a 0x2f40304075819a 0x840e6809103e2) (w 0x1fe121801d00ea 0xf8c1c180e70045 0xf9c1f484b507a6 0x126c08f80f10b22)) (q (w 0x11dc0278161029a 0x12c4251848b08a2 0xa0c023845d093a 0xab405e80cf018e) (w 0x9e41e1852b0402 0x1d4010807f039e 0xe7c25840238486 0x2c419b805a80ff)))) (q (q (q (w 0x28621c84a480b7 0x17205fc26f0399 0xd3c1a540c58286 0x17424e40cb8422) (w 0x1c618d807081a3 0x34205fc27b017d 0x262068c11d0246 0x127c25280e1801e)) (q (w 0x32e1b780ca81cf 0x26404d8297011d 0x127c07380170962 0x127c03881488137) (w 0x129a038c4ab0136 0x38424f409b8b6a 0x32e1ad80ca81c3 0xe7c1d284b1095e))) (q (q (w 0xa7c15081cc81f7 0x40e174836681ff 0x1c406281138932 0x31624f84a501a2) (w 0xeac258809b095d 0xac204dc39f074a 0x129c12280b904f2 0xa8c1d283ab095e)) (q (w 0x127c252816f02da 0x2e622e80e1018a 0x29425080290959 0x31616782e705ca) (w 0x127c25280b90135 0x125c0e6409b81c2 0x12b41ad8245003a 0xea425884af094e))))) (q (q (q (q (w 0x26c1cf83a50756 0x117424f80e1094a 0x2e617383668137 0xb7c1b340d18942) (w 0x466182839481c3 0xb7c17382e90129 0x12b204ac09b0002 0x44a091c12102ae)) (q (w 0x26c22e81230032 0x69c11e40198242 0xe441c98349063e 0x64068411386b6) (w 0x9741c640198242 0x1722068c323039a 0x129400784af0bbe 0x15c202ec14100ba))) (q (q (w 0x17424e4123801e 0x6604d845d0032 0x106c06081050501 0xad415881db0176) (w 0x10412280cd052e 0x116c22e809b028e 0x176257849b0356 0x24415881db01a1)) (q (w 0x33414b82b50af2 0x1284123842f094e 0xe5c258835b00ba 0x25425282cf095e) (w 0x26c0a380410946 0x5ac00c849b08ba 0x117400c849b028e 0x16ec24e40198136)))) (q (q (q (w 0x17600780ea8083 0x1ba048c00f095d 0xdc02d40958196 0x4c40b5849e80b7) (w 0x5aa060c11d026a 0x156a068c49b028e 0x18405d8105817a 0x57205dc239046a)) (q (w 0x126c01281070086 0x11c0658100804b 0x127c0b180d10212 0xddc07b83290752) (w 0x3ac00784a506a2 0x56c00f81008087 0xca41d084af06a2 0x7e02183a7094e))) (q (q (w 0x128424c835f00f1 0xb9417982f50956 0x9cc13581cc8087 0x3ac1ed8040808f) (w 0x7c24d83a7094e 0x2dc02e84a50086 0x7b40b38392803f 0xa5c1ad81a70176)) (q (w 0x7e00f80968083 0x392021c0f10b1d 0x9cc018405d8346 0x1e614885a28063) (w 0x24a04bc145013d 0x30c07740938342 0x2ee193832e816f 0x172061c2030a35)))))) (q (q (q (q (q (w 0x148428b405d86be 0xc7c150808e81a3 0x17617c805c811f 0x39600f80830959) (w 0x12ba075c5c9095d 0x7c25640e581ca 0x234180813281df 0xe1400c84ab0bb6)) (q (w 0x232080c01f095a 0x7c256838501c2 0x41c05c84aa820f 0x163424c41078252) (w 0x12b4021803b0936 0x116a01dc04f003e 0xf40b984af0af2 0x29424c809f01fe))) (q (q (w 0xd9c08182df018a 0x41c25084490956 0x7c25681010252 0x23201ec167093a) (w 0x10e00f84ad05fe 0x41c2508119022e 0x7c25683850252 0x23409080e081ff)) (q (w 0x642e684ab0936 0xe1425180ff08ba 0x59c24e801f095a 0x25c0c0800681ff) (w 0x4a425084990076 0x6417382e105d2 0x416f808d0956 0x3fc01e84a500b2)))) (q (q (q (w 0x7c256815f070a 0x59c24e81690916 0xc7c0cf80d0800f 0xa5c12182ad017e) (w 0xee00f84ad040e 0x53a01ec01f0221 0x7c256830d060a 0xb7c046803c80b3)) (q (w 0x7c25683850166 0x2600f8008807b 0x26c24f803d0131 0x23604680ee803f) (w 0x3ba059c0f501dd 0x27c07740bf8232 0x34612483ce813f 0x30a029c37300a5))) (q (q (w 0x90c04940c3860a 0x16e096805a8127 0x2020c0410351 0x142b840f586ca) (w 0x406066838a81ff 0x10a083c005095d 0xdcc09d410981fe 0x3fe07f84b08223)) (q (w 0xeb208bc26f0b25 0x7e4045837903ae 0xf2c1ec8003010a 0x1094213842b009a) (w 0xa3c02b80f302fa 0x79416982d1037a 0x149412b800d032a 0xfac1e383d10a32))))) (q (q (q (q (w 0x102420780af0152 0xd42ac85550826 0xaa423b8267007e 0x3d400082df041e) (w 0x3bc10383290356 0x45c2558055070a 0x3bc1288109040e 0xe9424f80ff0526)) (q (w 0xa4c080845c8007 0x3fc07780030376 0xe24e8005095e 0xc07f8053003d) (w 0x416f80c3021e 0x6ea001c4b101de 0xc077810701da 0xe08383970932))) (q (q (w 0x400182e90955 0x1c00f40038212 0x10c00180aa807f 0x1282001c0050ae2) (w 0x41cb80098012 0x10e00284af0006 0x136078811f01f9 0x14e202bc153068d)) (q (w 0x154a042c35f05f6 0x16c05884130672 0xc5a01bc03701a6 0x16e1988333058a) (w 0xde06b8073006d 0x10f2039c35300f5 0x178203dc0ed0602 0xac2045c11d0a92)))) (q (q (q (w 0x126a055c0c704ee 0x96415b40b18272 0xc25240c3856a 0x10c25140038946) (w 0x14c2c081cc81a7 0x8407540d782ce 0xc5c0bb40d781ae 0x35c07740f381da)) (q (w 0x30e06181cc81af 0x172203cc0790399 0xa442bd40f5852e 0x84401381cd008e) (w 0xa6014815081fb 0x5207fc2ff0141 0x3bc06b8029027e 0x10ba014c4a1002b))) (q (q (w 0xe742e74005800a 0x171425340d78052 0x4e406b855f0052 0x126c09c816b0936) (w 0x1a41ef804c8053 0x1ac02b404d823e 0x55424d40578066 0x88414b859680d3)) (q (w 0x8aa035c3430682 0x11206bc3410692 0xd5c24d404581ee 0x4061aa849a81ef) (w 0x126a084c1450935 0x173424d405f80be 0x2e005849a821f 0x3ba04bc0970935))))))) (q (q (q (q (q (q (w 0x38a08bc2970af2 0x882071c29304de 0x170a08cc2110482 0xf0c257411f852e) (w 0x5600a849f074a 0x541b180fd01dd 0xae01584aa802b 0x1aa07ec3c30ac5)) (q (w 0xcfc07e850f023e 0x1ae108824301a2 0xae0fd802b0399 0x24c077406b80d6) (w 0xae015818500d6 0x3bc08f83c301d5 0x346032801880d7 0x1e207ec5c301dd))) (q (q (w 0x9e121802700c2 0x21c0e6829104bd 0x9c1a2806103e2 0x21e03580150422) (w 0x21e043829901f9 0x5a015c0d10055 0xd6c07784b10b72 0xe200bc02b010e)) (q (w 0x5c01380ef040e 0x54108802b010e 0x3b40bb401580d6 0x5413a8570802f) (w 0x5402381190962 0x90c1038104802b 0xae09b8498804f 0xe62e585070a09)))) (q (q (q (w 0x132035c2130399 0x3c217404d80aa 0x23c2a181cc801f 0x7410384b1052e) (w 0x7603780ef0486 0x1bc00e83850045 0x8e0a58498803b 0x1da02ac01d0941)) (q (w 0x12ac077801d0106 0x2c2dd805505ce 0x126417b844c8017 0x2e00e84a10016) (w 0xb7c17b80970931 0x64255401d81de 0xa5c003844100ab 0x12bc2e480ef00ca))) (q (q (w 0xe8c25284a700ea 0xbbc000406f8306 0x1282000c4a90946 0x43c2514075803a) (w 0x41c021845a8107 0x1be041806f010f 0x12a2041c2090941 0xa540e6408f824e)) (q (w 0x40c25540d18522 0x126411680ef01fe 0x166425040fd8bc2 0x178424c80fd0207) (w 0x41615d83b681fb 0x40e2f081030931 0x126400180bf011d 0x7c403c40038206))))) (q (q (q (q (w 0xa5c05d40798486 0x127c04c81c70a86 0x81c1218309002e 0x3fc00a819303c2) (w 0x127200bc22d01de 0x5c07e40298052 0xac0db80dc802f 0xa0404e841b023a)) (q (w 0x29c09e804904c2 0x45c01d8079055a 0x90c00a817d06b6 0x1540688065040e) (w 0x127a01dc22d01fe 0x4740158135013e 0x12bc01d85c88057 0x5c02c8187060a))) (q (q (w 0x5e07780150946 0x1284173802b06cd 0x3aa015c4ab002e 0xaa01dc0ef0112) (w 0xae01d80ef0a26 0x151c040832b00e5 0x3341af856905ae 0x117404d8055048a)) (q (w 0x382015c0ef0056 0x3bc01583070bc2 0xee07d849e8057 0x2e010800b0939) (w 0x9cc11f80f50559 0xac0748191031e 0x2c01d4021802e 0xac0c88021095e)))) (q (q (q (w 0x48c2524017802e 0x5c0734021802e 0x12ac17185e48057 0x5c077800300f6) (w 0x16605e859e8077 0xec24e811b00c6 0xac0b880a308ba 0x128425480210962)) (q (w 0x77c0c281d90316 0x38c23b4021802e 0x3400d80f900ae 0x36c08e80f1063e) (w 0xc1c04f80970666 0x14401081ab031e 0xc07684a50916 0x164031811b093a))) (q (q (w 0x2c257801702e2 0xae07780a308ba 0xac25080bf01e5 0x18c08d849d0006) (w 0x5c07780590146 0xae00581710042 0xc7c15a817500b5 0x894023829b0b02)) (q (w 0x2c07780210056 0x3b418380da8057 0x127403280030036 0x63c088805300aa) (w 0x7fc103820b039a 0x3bc01080170056 0x12c400585708007 0xe6424f40038006)))))) (q (q (q (q (q (w 0xc00f401b8006 0x12c400d80908007 0x34c00b84a50006 0x129a001c017094a) (w 0x162518003000a 0x12c425785b3037d 0xeac1ce83a3093e 0x1407f8055014a)) (q (w 0x3bc0c8819303be 0x112a002c003094e 0x129c25280050196 0x292002c4af0006) (w 0x5e16f80770142 0xd8c2af83750695 0x4c424e80f7004a 0x6e108811d0252))) (q (q (w 0xc25383a30009 0xc00784a6800b 0xc22d4005800a 0x140778089095e) (w 0x122402a400f85be 0x3bc25780e50192 0x129c1d18005001e 0xf403f40038006)) (q (w 0x16257809b093e 0x2cc00b80c106cd 0x2c0e9400f8006 0x16da005c4af000a) (w 0x7e0778055000e 0x12c400f8107001d 0x1625780050016 0x12c400280950945)))) (q (q (q (w 0x1262002c4af0016 0xc1c24c400b81da 0x7e1808498801f 0x1262010c1090931) (w 0xe8c002402581b2 0xee1d280048057 0xb2a01ec3970009 0x1bc0dd40478202)) (q (w 0x4a4014849e80a7 0x92014c1350262 0x1c402a8023003e 0x127a00cc0650032) (w 0x9603780238076 0x6202bc02b094d 0x66032809b0016 0x3ba02cc1670b91))) (q (q (w 0x2fc250405b8032 0x18e17782f70952 0x14029805b0b52 0x11e007804680a7) (w 0x16ac187832b0185 0xbe402e80cd0592 0x91402a809b010a 0xac2538043094a)) (q (w 0x19400180ef0952 0x1282021c0530946 0x3bc02a8093025e 0x129401280650006) (w 0x14c02182bb0002 0x3bc00c800508b6 0x408a845c8003 0x9608280048033))))) (q (q (q (q (w 0x128404984490071 0xddc00180ef006e 0x117400c84ab000a 0x9425440378002) (w 0xe4200cc019006e 0x129c25880d1000e 0xe941d18397093e 0xb241a0830f000a)) (q (w 0x3bc007802f0596 0x5a007c0190006 0x40164017845a 0x232007c00f002e) (w 0x35a00cc0ef003e 0xa5c2bf80ab008a 0x4001803d0962 0x127c00784a3047e))) (q (q (w 0x3bc01584a70076 0xa5c02080b4803f 0x8fc00a821106b6 0xec24f801f0b92) (w 0x3c251802b094e 0x12a2007c0050002 0x89c1a98131021a 0xc40f484a100d6)) (q (w 0xc13b80c70b72 0x56077800108ba 0x122c02880a901bd 0x12941cb84b1053a) (w 0x11740198283001e 0x4c400281530002 0x422e801508ee 0xad40418450802b)))) (q (q (q (w 0x16cc05380af05ce 0x1474255849d009a 0x54c1cb84b10afe 0x11423b80d70066) (w 0x3bc00280150156 0x1294000845d0006 0x16ca00ac023001e 0x117400283970012)) (q (w 0x15c00a82490002 0x5604384a48013 0x2600484a3001e 0x1842d180c50399) (w 0x24c01382430956 0x1d41ad82970b02 0xe941cb849f0962 0x400180ef06ce))) (q (q (w 0x57c08580050012 0x5a42208112801f 0xec24f80270b92 0x124027848b0532) (w 0x422e80ef00da 0xe4a007c00f000a 0x2e4255831b007e 0x3bc01e84b1052e)) (q (w 0x11c00b8366803f 0x128404984ab01aa 0xc077800f003e 0x2c403e400f8012) (w 0xe5c25883a5093e 0x12741b18009000a 0x3840e0400f801e 0x3bc25082070486)))))))) (q (q (q (q (w 0x36007800d0006 0x1144067800702f1 0x4c00880210016 0xe5c24f84b1001a) (w 0x3bc002800f074a 0x1e004800108ba 0xd2c113825d0035 0xc07b8211047e)) (q (w 0x12741b1800506ee 0x24000845d0252 0x19c02484b68017 0x99c1118413078e) (w 0x114423b8011006a 0x47400280cf018e 0x5fc09a849f0252 0x12a4014800b0946))) (q (q (w 0x11740038137008e 0x3bc00180090002 0x2c02c808a8017 0x4a409a849d093e) (w 0x11740778005000e 0x1a405b40078002 0x2a4056847708a2 0x24000845d01de)) (q (w 0x17c2f2849c8017 0x422e800b0916 0x2e004801d000e 0x474004801d06cd) (w 0x45c2e4400b8016 0x29c002800b0942 0x116c00281bb000e 0x2e00a8007800a)))) (q (q (w 0xb84255803d0031 0xd9c00584a300c6 0x3e1ae804a801b 0x12c2006c00d0951) (w 0x127424f8397001e 0x3408e8129026a 0x1c000845d000a 0x128c0318366800b)) (w 0x1402381370016 0x117407780030012 0x2 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885664 : (runProg 5 (evenMask 217) (s1885664,get4 s1885664 0) p1885664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h60 h64 h81 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1885664 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2048,Z3670,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z642 u5 5),Z2380,Z3952,(R Z642 u5 5)⟩,⟨(R (R Z1335 u82 82) u89 89),Z2680,Z4134,(R (R Z1335 u82 82) u89 89)⟩,⟨Z1732,(R Z3208 u128 128),Z1732,Z1732⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R Z2142 u58 58),Z3746,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z751,Z2425,(R u81 Z3994 81),Z751⟩,⟨(R u60 Z1398 60),Z2849,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z1799,(R u64 (R u60 Z3275 60) 64),Z1799,Z1799⟩⟩,⟨⟨Z501,Z2251,Z3835,Z501⟩,⟨Z816,(R Z2565 u58 58),Z4032,Z816⟩,⟨Z1426,(R u121 Z2931 121),Z1426,Z1426⟩,⟨Z1870,Z3433,Z1870,Z1870⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z2329,Z3923,(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1041 u82 82),(R u60 Z2649 60),Z4069,(R Z1041 u82 82)⟩,⟨Z1572,(R u121 Z3040 121),Z1572,Z1572⟩,⟨(R u101 Z1937 101),Z3569,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2055,Z3707,(R u1 Z91 1)⟩,⟨Z694,Z2395,Z3960,Z694⟩,⟨(R (R Z1339 u82 82) u89 89),Z2692,Z4144,(R (R Z1339 u82 82) u89 89)⟩,⟨Z1752,(R u64 Z3221 64),Z1752,Z1752⟩⟩,⟨⟨Z360,Z2166,Z3756,Z360⟩,⟨Z778,Z2435,(R u81 Z4002 81),Z778⟩,⟨(R u60 Z1404 60),Z2859,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R (R Z1815 u67 67) u97 97),(R u64 (R u60 Z3282 60) 64),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨Z512,Z2260,Z3868,Z512⟩,⟨Z820,(R (R Z2590 u82 82) u113 113),Z4041,Z820⟩,⟨Z1434,(R u121 Z2940 121),Z1434,Z1434⟩,⟨(R u101 Z1891 101),Z3441,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R Z588 u44 44),Z2353,Z3930,(R Z588 u44 44)⟩,⟨(R u21 Z1140 21),(R u60 Z2656 60),Z4078,(R u21 Z1140 21)⟩,⟨Z1589,Z3105,Z1589,Z1589⟩,⟨(R u101 Z1986 101),Z3578,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨Z159,(R u121 Z2093 121),Z3713,Z159⟩,⟨Z700,Z2409,Z3966,Z700⟩,⟨(R Z1366 u59 59),Z2793,Z4163,(R Z1366 u59 59)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z3260 u128 128),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩⟩,⟨⟨Z469,(R (R Z2193 u44 44) u59 59),Z3776,Z469⟩,⟨Z803,(R Z2484 u128 128),(R u81 Z4016 81),Z803⟩,⟨(R u60 Z1410 60),(R Z2909 u128 128),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R Z1842 u44 44),Z3328,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩,⟨⟨Z519,Z2276,(R u81 Z3899 81),Z519⟩,⟨Z824,Z2597,Z4053,Z824⟩,⟨Z1500,(R u121 Z2979 121),Z1500,Z1500⟩,⟨(R u37 Z1907 37),Z3458,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z592,Z2361,Z3938,Z592⟩,⟨(R u57 Z1239 57),Z2663,Z4110,(R u57 Z1239 57)⟩,⟨Z1606,(R u121 Z3137 121),Z1606,Z1606⟩,⟨(R u101 Z2000 101),Z3620,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩,⟨⟨⟨Z187,Z2117,Z3721,Z187⟩,⟨Z737,Z2415,(R u81 Z3982 81),Z737⟩,⟨(R (R Z1391 u83 83) u89 89),(R Z2829 u53 53),(R (R Z1391 u83 83) u89 89),(R (R Z1391 u83 83) u89 89)⟩,⟨Z1773,(R u64 Z3268 64),Z1773,Z1773⟩⟩,⟨⟨Z477,Z2219,Z3823,Z477⟩,⟨Z810,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4022,Z810⟩,⟨Z1421,(R u57 Z2927 57),Z1421,Z1421⟩,⟨Z1850,Z3352,Z1850,Z1850⟩⟩,⟨⟨Z531,(R u101 Z2304 101),Z3918,Z531⟩,⟨(R (R Z1037 u82 82) u83 83),(R (R Z2643 u83 83) u113 113),Z4061,(R (R Z1037 u82 82) u83 83)⟩,⟨Z1542,(R u121 Z3036 121),Z1542,Z1542⟩,⟨(R u101 Z1932 101),Z3522,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z617,Z2369,Z3944,Z617⟩,⟨Z1291,Z2674,Z4123,Z1291⟩,⟨(R Z1657 u128 128),(R u64 Z3173 64),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2036,Z3663,Z2036,Z2036⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2049,Z3675,(R u1 Z36 1)⟩,⟨(R Z643 u5 5),Z2382,Z3953,(R Z643 u5 5)⟩,⟨(R (R Z1336 u82 82) u89 89),Z2683,Z4137,(R (R Z1336 u82 82) u89 89)⟩,⟨(R Z1735 u33 33),(R Z3210 u128 128),(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨Z308,(R (R Z2143 u44 44) u58 58),Z3749,Z308⟩,⟨Z758,Z2427,(R u81 Z3996 81),Z758⟩,⟨(R u60 Z1401 60),(R (R Z2855 u87 87) u117 117),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z1808,(R u64 (R u60 Z3276 60) 64),Z1808,Z1808⟩⟩,⟨⟨Z504,Z2254,Z3854,Z504⟩,⟨Z817,(R Z2567 u58 58),Z4034,Z817⟩,⟨Z1428,(R u121 Z2933 121),Z1428,Z1428⟩,⟨(R u37 Z1879 37),Z3436,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2341,Z3924,(R (R Z560 u67 67) u73 73)⟩,⟨(R u21 Z1044 21),Z2650,Z4072,(R u21 Z1044 21)⟩,⟨Z1577,(R u121 Z3041 121),Z1577,Z1577⟩,⟨(R u101 Z1941 101),Z3570,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2057,Z3708,(R u1 Z92 1)⟩,⟨Z696,Z2400,(R u81 Z3962 81),Z696⟩,⟨Z1341,(R Z2777 u53 53),Z4150,Z1341⟩,⟨Z1755,(R Z3237 u59 59),Z1755,Z1755⟩⟩,⟨⟨Z371,Z2167,Z3757,Z371⟩,⟨Z779,(R u64 Z2438 64),(R u81 Z4004 81),Z779⟩,⟨(R u60 Z1407 60),Z2888,(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨Z1818,(R u64 (R u60 Z3283 60) 64),Z1818,Z1818⟩⟩,⟨⟨Z515,Z2262,Z3875,Z515⟩,⟨Z821,(R (R Z2591 u82 82) u113 113),Z4048,Z821⟩,⟨Z1437,(R u121 (R (R Z2945 u89 89) u113 113) 121),Z1437,Z1437⟩,⟨(R u101 Z1895 101),Z3443,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R Z589 u44 44),Z2356,Z3931,(R Z589 u44 44)⟩,⟨Z1225,(R u60 Z2658 60),Z4104,Z1225⟩,⟨Z1598,(R u57 Z3112 57),Z1598,Z1598⟩,⟨(R u101 Z1995 101),Z3579,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩,⟨⟨⟨Z161,(R u121 Z2096 121),Z3715,Z161⟩,⟨Z723,Z2411,Z3972,Z723⟩,⟨(R (R Z1388 u83 83) u89 89),Z2796,Z4167,(R (R Z1388 u83 83) u89 89)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z3261 u128 128),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨Z471,(R (R Z2194 u44 44) u59 59),Z3780,Z471⟩,⟨Z806,(R Z2485 u128 128),Z4017,Z806⟩,⟨(R u60 Z1412 60),(R Z2910 u128 128),(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨(R Z1844 u44 44),Z3331,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨Z521,(R u37 Z2278 37),Z3902,Z521⟩,⟨Z898,Z2604,Z4055,Z898⟩,⟨Z1519,(R u121 Z2980 121),Z1519,Z1519⟩,⟨(R u37 Z1910 37),Z3465,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z595,Z2366,Z3939,Z595⟩,⟨(R u57 Z1248 57),(R u60 Z2664 60),Z4112,(R u57 Z1248 57)⟩,⟨Z1638,(R u121 Z3143 121),Z1638,Z1638⟩,⟨Z2009,Z3635,Z2009,Z2009⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z2138 u44 44) u58 58),Z3722,(R (R Z189 u66 66) u67 67)⟩,⟨Z746,Z2416,(R u81 Z3984 81),Z746⟩,⟨(R (R Z1393 u83 83) u89 89),Z2837,(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨Z1774,(R u64 (R u60 Z3269 60) 64),Z1774,Z1774⟩⟩,⟨⟨Z478,Z2221,Z3825,Z478⟩,⟨Z812,Z2541,Z4026,Z812⟩,⟨Z1422,(R u57 Z2928 57),Z1422,Z1422⟩,⟨Z1865,Z3359,Z1865,Z1865⟩⟩,⟨⟨Z544,(R u101 Z2307 101),Z3919,Z544⟩,⟨(R (R Z1038 u82 82) u83 83),(R (R Z2644 u83 83) u113 113),Z4063,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1545,(R u121 Z3037 121),Z1545,Z1545⟩,⟨(R u101 Z1933 101),Z3524,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z619,Z2370,Z3945,Z619⟩,⟨Z1302,Z2676,Z4125,Z1302⟩,⟨(R Z1658 u128 128),(R Z3205 u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2042,Z3665,Z2042,Z2042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2051,Z3692,(R u1 Z39 1)⟩,⟨(R Z644 u5 5),Z2388,Z3957,(R Z644 u5 5)⟩,⟨(R Z1337 u89 89),Z2685,Z4139,(R Z1337 u89 89)⟩,⟨Z1749,Z3211,Z1749,Z1749⟩⟩,⟨⟨Z309,Z2154,Z3752,Z309⟩,⟨Z775,Z2428,(R u81 Z3998 81),Z775⟩,⟨Z1402,(R (R Z2856 u87 87) u117 117),Z1402,Z1402⟩,⟨(R (R Z1813 u67 67) u97 97),(R u64 (R u60 Z3277 60) 64),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2256,Z3861,(R (R Z506 u66 66) u73 73)⟩,⟨Z818,Z2579,Z4035,Z818⟩,⟨Z1431,(R u121 Z2935 121),Z1431,Z1431⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3437,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z565,Z2342,Z3925,Z565⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u60 Z2652 60),Z4075,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1585,(R u64 (R u60 Z3070 60) 64),Z1585,Z1585⟩,⟨(R u37 Z1969 37),Z3572,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨Z141,Z2060,Z3710,Z141⟩,⟨Z697,Z2401,Z3964,Z697⟩,⟨(R Z1364 u59 59),Z2790,Z4152,(R Z1364 u59 59)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z3258 u128 128),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨Z429,Z2170,Z3763,Z429⟩,⟨Z782,(R Z2482 u128 128),(R u81 Z4010 81),Z782⟩,⟨Z1408,Z2897,Z1408,Z1408⟩,⟨Z1822,Z3319,Z1822,Z1822⟩⟩,⟨⟨Z516,Z2267,Z3881,Z516⟩,⟨Z822,(R (R Z2592 u82 82) u113 113),Z4049,Z822⟩,⟨(R u21 Z1449 21),(R u121 Z2977 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3449,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R Z590 u44 44),Z2358,Z3933,(R Z590 u44 44)⟩,⟨Z1226,(R u60 Z2661 60),Z4106,Z1226⟩,⟨(R (R Z1600 u87 87) u93 93),(R u57 Z3117 57),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u101 Z1996 101),Z3610,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩,⟨⟨⟨Z162,(R u121 Z2102 121),Z3716,Z162⟩,⟨Z724,Z2413,Z3979,Z724⟩,⟨(R (R Z1389 u83 83) u89 89),(R (R Z2802 u86 86) u117 117),(R (R Z1389 u83 83) u89 89),(R (R Z1389 u83 83) u89 89)⟩,⟨Z1765,(R Z3262 u128 128),Z1765,Z1765⟩⟩,⟨⟨Z472,Z2217,Z3783,Z472⟩,⟨Z807,(R Z2486 u128 128),Z4018,Z807⟩,⟨(R u60 Z1413 60),(R Z2911 u128 128),(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨Z1845,Z3339,Z1845,Z1845⟩⟩,⟨⟨Z522,(R u37 Z2285 37),Z3908,Z522⟩,⟨Z945,(R Z2641 u113 113),Z4057,Z945⟩,⟨Z1538,(R u121 Z2981 121),Z1538,Z1538⟩,⟨(R u37 Z1913 37),Z3467,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z612,Z2367,Z3940,Z612⟩,⟨(R u57 Z1251 57),(R u60 Z2665 60),Z4114,(R u57 Z1251 57)⟩,⟨Z1640,(R (R Z3155 u93 93) u117 117),Z1640,Z1640⟩,⟨Z2011,Z3652,Z2011,Z2011⟩⟩⟩,⟨⟨⟨Z258,(R (R Z2140 u44 44) u58 58),Z3724,Z258⟩,⟨Z747,Z2418,(R u81 Z3986 81),Z747⟩,⟨Z1394,Z2838,Z1394,Z1394⟩,⟨Z1785,(R u64 (R u60 Z3270 60) 64),Z1785,Z1785⟩⟩,⟨⟨Z479,Z2222,Z3830,Z479⟩,⟨Z813,Z2545,Z4027,Z813⟩,⟨Z1423,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1423,Z1423⟩,⟨Z1867,Z3408,Z1867,Z1867⟩⟩,⟨⟨Z548,(R u101 Z2310 101),(R u81 Z3921 81),Z548⟩,⟨(R (R Z1039 u82 82) u83 83),(R (R Z2646 u83 83) u113 113),Z4064,(R (R Z1039 u82 82) u83 83)⟩,⟨(R (R Z1550 u86 86) u93 93),(R u121 Z3038 121),(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨(R u101 Z1934 101),Z3563,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z621,Z2371,Z3946,Z621⟩,⟨(R Z1311 u58 58),Z2677,Z4129,(R Z1311 u58 58)⟩,⟨Z1712,(R Z3206 u128 128),Z1712,Z1712⟩,⟨Z2043,Z3666,Z2043,Z2043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z2054,Z3696,(R u1 Z89 1)⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z2389,Z3959,(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R (R Z1338 u82 82) u89 89),Z2686,Z4140,(R (R Z1338 u82 82) u89 89)⟩,⟨Z1750,(R u64 Z3214 64),Z1750,Z1750⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z2164,Z3754,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z777,Z2430,(R u81 Z4000 81),Z777⟩,⟨(R u60 Z1403 60),(R (R Z2858 u87 87) u117 117),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u64 (R u60 Z3281 60) 64),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z2258,Z3866,(R (R Z507 u66 66) u73 73)⟩,⟨Z819,(R (R Z2589 u82 82) u113 113),Z4040,Z819⟩,⟨Z1432,(R u121 Z2937 121),Z1432,Z1432⟩,⟨(R u101 Z1889 101),Z3439,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R Z587 u44 44),Z2348,Z3928,(R Z587 u44 44)⟩,⟨(R u21 Z1081 21),(R u60 Z2655 60),Z4077,(R u21 Z1081 21)⟩,⟨Z1586,(R (R u60 (R (R (R Z3076 u44 44) u58 58) u59 59) 60) u188 188),Z1586,Z1586⟩,⟨(R u101 Z1985 101),Z3574,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩⟩,⟨⟨⟨Z148,(R u57 Z2067 57),Z3712,Z148⟩,⟨Z698,Z2406,Z3965,Z698⟩,⟨(R Z1365 u59 59),Z2791,Z4153,(R Z1365 u59 59)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z3259 u128 128),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨Z459,(R (R Z2191 u44 44) u59 59),Z3774,Z459⟩,⟨Z788,Z2483,(R u81 Z4014 81),Z788⟩,⟨(R u60 Z1409 60),(R Z2906 u128 128),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R Z1839 u44 44),Z3327,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z518,(R Z2273 u124 124),Z3885,Z518⟩,⟨Z823,Z2594,Z4050,Z823⟩,⟨(R u21 Z1461 21),(R u121 Z2978 121),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z1905,Z3454,Z1905,Z1905⟩⟩,⟨⟨(R Z591 u44 44),Z2359,Z3936,(R Z591 u44 44)⟩,⟨Z1228,(R u60 Z2662 60),Z4107,Z1228⟩,⟨(R (R Z1601 u87 87) u93 93),(R u121 Z3132 121),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u101 Z1998 101),Z3613,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z2112 u73 73) u97 97),Z3718,Z164⟩,⟨Z734,Z2414,Z3980,Z734⟩,⟨(R Z1390 u89 89),(R (R Z2804 u86 86) u117 117),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z1770,(R u64 (R u60 Z3265 60) 64),Z1770,Z1770⟩⟩,⟨⟨Z475,Z2218,Z3817,Z475⟩,⟨Z809,(R Z2487 u128 128),Z4019,Z809⟩,⟨(R u60 Z1414 60),(R u57 Z2926 57),(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨Z1848,Z3341,Z1848,Z1848⟩⟩,⟨⟨Z528,(R u37 Z2287 37),Z3909,Z528⟩,⟨Z989,(R (R Z2642 u83 83) u113 113),Z4058,Z989⟩,⟨Z1539,(R u121 Z2982 121),Z1539,Z1539⟩,⟨Z1931,Z3475,Z1931,Z1931⟩⟩,⟨⟨Z616,Z2368,(R u81 Z3942 81),Z616⟩,⟨Z1288,(R u60 Z2667 60),Z4120,Z1288⟩,⟨(R Z1655 u128 128),Z3158,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2035,Z3656,Z2035,Z2035⟩⟩⟩,⟨⟨⟨Z262,(R (R Z2141 u44 44) u58 58),Z3742,Z262⟩,⟨Z749,Z2420,(R u81 Z3988 81),Z749⟩,⟨Z1397,Z2840,Z1397,Z1397⟩,⟨Z1796,(R u64 (R u60 Z3271 60) 64),Z1796,Z1796⟩⟩,⟨⟨Z497,Z2250,Z3833,Z497⟩,⟨Z815,Z2557,Z4030,Z815⟩,⟨Z1425,(R u121 Z2930 121),Z1425,Z1425⟩,⟨Z1869,Z3432,Z1869,Z1869⟩⟩,⟨⟨Z557,Z2325,Z3922,Z557⟩,⟨(R Z1040 u83 83),Z2647,Z4067,(R Z1040 u83 83)⟩,⟨Z1553,(R u121 Z3039 121),Z1553,Z1553⟩,⟨(R u101 Z1936 101),Z3564,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z622,Z2372,Z3949,Z622⟩,⟨(R Z1312 u58 58),Z2679,Z4132,(R Z1312 u58 58)⟩,⟨Z1726,(R Z3207 u128 128),Z1726,Z1726⟩,⟨Z2045,Z3668,Z2045,Z2045⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885664 ok1885664)
