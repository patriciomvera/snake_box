import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2611882 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 93091568025196665124454420) (lf 925737) (lf 139648446742556)) (node (lf 46731190542357) (lf 106115557187741) (lf 2056371) (lf 12214599734)) (node (lf 53330676293663) (lf 1728707) (lf 141304359002353) (lf 53330676293663)) (node (lf 1053944579064430754) (lf 1080978823360118928) (lf 3318163) (lf 1053944579064430754))) (node (node (lf 10000343173) (lf 105015642742935) (lf 132507057627309) (lf 12080930868)) (node (lf 100615985488019) (lf 1564735) (lf 974951) (lf 1597524)) (node (lf 1335331) (lf 13356277897) (lf 3449251) (lf 1335331)) (node (lf 7449600047) (lf 14832853147) (lf 3441021) (lf 7449600047))) (node (node (lf 22541666164743) (lf 3825639465) (lf 9372026984762365821102) (lf 16912449571)) (node (lf 120407060603027) (lf 106115691307167) (lf 16980599003) (lf 876640)) (node (lf 99517413499013) (lf 5436448837) (lf 3309867) (lf 99517413499013)) (node (lf 35737416572945) (lf 138553297830044) (lf 126453501706256) (lf 35737416572945))) (node (node (lf 113810124972175) (lf 16845856923) (lf 1007735) (lf 139649252048936)) (node (lf 1302559) (lf 106115691389089) (lf 9335178535360133824700) (lf 138554572243056)) (node (lf 8486322024707295297670) (lf 16040730831) (lf 3522881) (lf 8486322024707295297670)) (node (lf 132504104607889) (lf 134156258132164) (lf 1925144) (lf 132504104607889)))) (node (node (node (lf 1597573) (lf 9002857885867424759972) (lf 1941739) (lf 100066161770526)) (node (lf 46732801187861) (lf 139100906021021) (lf 9224480056518695862450) (lf 138550679928886)) (node (lf 35736342732817) (lf 1679557) (lf 141304291885296) (lf 35736342732817)) (node (lf 7315365933) (lf 1728659) (lf 3490145) (lf 7315365933))) (node (node (lf 11074183301) (lf 9076626847213796245654) (lf 1957999) (lf 12886237248)) (node (lf 12282224791) (lf 69823350956087) (lf 2089207) (lf 1597547)) (node (lf 1368227) (lf 14027366537) (lf 3522833) (lf 1368227)) (node (lf 12819226791) (lf 68725718605909) (lf 3408255) (lf 12819226791))) (node (node (lf 9731907719) (lf 3825541145) (lf 7584194641) (lf 98967321215016)) (node (lf 85837127537679366701088780) (lf 140200551866551) (lf 16846119099) (lf 17046683744)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 3506485) (lf 6641602578041397330052)) (node (lf 132503030849705) (lf 69825498701855) (lf 10603446296) (lf 132503030849705))) (node (node (lf 6493974569610265067656) (lf 68723839311931) (lf 1007667) (lf 13087703092)) (node (lf 52231030431767) (lf 141300197744801) (lf 14093884496544902529086) (lf 52231030431767)) (node (lf 97318121808009) (lf 16040714383) (lf 3162443) (lf 97318121808009)) (node (lf 3959857203) (lf 134156257886372) (lf 86871887822876) (lf 3959857203)))) (node (node (node (lf 1335443) (lf 9002857885867424645268) (lf 1941613) (lf 10603986974)) (node (lf 98966516703378) (lf 106115557073053) (lf 8389566549) (lf 12885590080)) (node (lf 53328528744465) (lf 15503843527) (lf 3162371) (lf 53328528744465)) (node (lf 15906250925) (lf 12544308438262509879316) (lf 3309933) (lf 15906250925))) (node (node (lf 1543577607) (lf 3825655861) (lf 140203907735759) (lf 786467)) (node (lf 10330428900450345598984) (lf 96111964126363120197550110) (lf 2023607) (lf 786516)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 3490073) (lf 29139809902597)) (node (lf 16040452239) (lf 68725987057693) (lf 9663873040) (lf 16040452239))) (node (node (lf 11342520453) (lf 106115288703145) (lf 1153054011731837104) (lf 13087604776)) (node (lf 103914654638235) (lf 140200551833759) (lf 14020088513050675347516) (lf 138553901154406)) (node (lf 127005338443943) (lf 14832738501) (lf 3522871) (lf 127005338443943)) (node (lf 97318390276241) (lf 140202699612319) (lf 12080021528) (lf 97318390276241))) (node (node (lf 7674638256168252833928) (lf 68723839311925) (lf 2007267) (lf 12080472116)) (node (lf 8191210140627843072142) (lf 9445602264933595545760) (lf 140204578824383) (lf 8191210140627843072142)) (node (lf 828759099802173576) (lf 53331750395921) (lf 3342667) (lf 828759099802173576)) (node (lf 12550856883) (lf 1108016365720846502) (lf 98966515908636) (lf 12550856883)))) (node (node (node (lf 872488965) (lf 105015777091751) (lf 16175177933) (lf 139648580960286)) (node (lf 30238247673875) (lf 139100905971885) (lf 16980549813) (lf 15772155968)) (node (lf 106113677910173) (lf 15503843527) (lf 3293443) (lf 106113677910173)) (node (lf 15906349229) (lf 1108007568218308758) (lf 3187075) (lf 15906349229))) (node (node (lf 11208351879) (lf 3825655833) (lf 140203773452463) (lf 1925155)) (node (lf 87421711769747) (lf 140200686117051) (lf 8523849851) (lf 16107044948)) (node (lf 11611218085) (lf 1695939) (lf 3162411) (lf 11611218085)) (node (lf 62126769446959) (lf 139103053652125) (lf 98965710602256) (lf 62126769446959))) (node (node (lf 95118293049477) (lf 12819341499) (lf 1153054011597390000) (lf 11275165736)) (node (lf 121506840682637) (lf 11806208975238779502624) (lf 9445872513900345131228) (lf 16912449643)) (node (lf 127005875364007) (lf 1695823) (lf 3375425) (lf 127005875364007)) (node (lf 132503030833297) (lf 1585320401457348688) (lf 688152) (lf 132503030833297))) (node (node (lf 7748434236364146507923) (lf 68723570810909) (lf 2023651) (lf 139650057355316)) (node (lf 35736342749209) (lf 565315) (lf 9445881521099733975230) (lf 35736342749209)) (node (lf 1433773) (lf 14027448465) (lf 3424597) (lf 1433773)) (node (lf 93089501971846011145191444) (lf 9076870067985174806694) (lf 10469769244) (lf 93089501971846011145191444))))) (node (node (node (node (lf 1106053) (lf 93091568025198314593222676) (lf 893035) (lf 10940039198)) (node (lf 29138736029701) (lf 139101174472891) (lf 1859795) (lf 126456051843126)) (node (lf 18143888220177) (lf 1859779) (lf 141304359002305) (lf 18143888220177)) (node (lf 4094042157) (lf 6107603027) (lf 3375457) (lf 4094042157))) (node (node (lf 11074084997) (lf 7010591510958326464662) (lf 16980484301) (lf 12214255651)) (node (lf 10671546515) (lf 35738356244535) (lf 974903) (lf 1597536)) (node (lf 303139) (lf 1712327) (lf 3514795) (lf 303139)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 3539325) (lf 11879702695))) (node (node (lf 22541666164741) (lf 3825639449) (lf 9372022478413690945710) (lf 16912769148)) (node (lf 981871590655615122) (lf 140200686117039) (lf 16980598971) (lf 1925216)) (node (lf 12148121765) (lf 7315529805) (lf 3211569) (lf 12148121765)) (node (lf 62126769446929) (lf 1826911) (lf 131951059927056) (lf 62126769446929))) (node (node (lf 1187857) (lf 9224227824150620029082) (lf 974931) (lf 100067638165556)) (node (lf 34636696870935) (lf 141300197744825) (lf 9445872510601273245884) (lf 139654083887216)) (node (lf 1384489) (lf 16040714439) (lf 3547567) (lf 1384489)) (node (lf 8855234388183685070992) (lf 134156258132132) (lf 16107044888) (lf 8855234388183685070992)))) (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 1958123) (lf 105563719991326)) (node (lf 99516339626131) (lf 106115557138605) (lf 1024117) (lf 139650191573046)) (node (lf 53328528777233) (lf 1613957) (lf 141304291885248) (lf 53328528777233)) (node (lf 11879686309) (lf 14698569875) (lf 3514795) (lf 11879686309))) (node (node (lf 13221666949) (lf 9076653869361651826838) (lf 140203907735783) (lf 1597475)) (node (lf 12282159239) (lf 35738356146207) (lf 17114783927) (lf 16107724912)) (node (lf 1466531) (lf 1613961) (lf 3375385) (lf 1466531)) (node (lf 11745419407) (lf 53332555767885) (lf 3441023) (lf 11745419407))) (node (node (lf 11342520455) (lf 106115288719541) (lf 132507192107185) (lf 100066832859176)) (node (lf 85837127663781805736280084) (lf 140200551866527) (lf 9372081034554964132026) (lf 15435915366)) (node (lf 1368103) (lf 7315496973) (lf 3522869) (lf 1368103)) (node (lf 106114751783057) (lf 12913288357382577569822) (lf 286744) (lf 106114751783057))) (node (node (lf 7674566190327676371080) (lf 68723570860061) (lf 679987) (lf 12080283700)) (node (lf 122606352326807) (lf 141300197728433) (lf 14093884496544902398014) (lf 122606352326807)) (node (lf 828759099802173604) (lf 8781650092566125265038) (lf 3195211) (lf 828759099802173604)) (node (lf 12282405043) (lf 7449927719) (lf 10469269532) (lf 12282405043)))) (node (node (node (lf 1597587) (lf 1499191) (lf 68727060930605) (lf 126454441230366)) (node (lf 98966516703364) (lf 139101174472877) (lf 8389566517) (lf 12885688384)) (node (lf 53330676293657) (lf 1892551) (lf 3187075) (lf 53330676293657)) (node (lf 12684992677) (lf 12544308434414017740820) (lf 3285391) (lf 12684992677))) (node (node (lf 10134560903) (lf 35737953558553) (lf 140203907735727) (lf 1335392)) (node (lf 10330428900450345582600) (lf 96114251522628260181950494) (lf 974905) (lf 15435874388)) (node (lf 10773096719422698307588) (lf 1695949) (lf 3522841) (lf 10773096719422698307588)) (node (lf 1450033) (lf 68725718556749) (lf 85771570872336) (lf 1450033))) (node (node (lf 11342585993) (lf 105565532881064) (lf 1085498367919390896) (lf 11274977320)) (node (lf 121506840682651) (lf 1581121) (lf 14020088513050675216444) (lf 139653412798566)) (node (lf 100616656707719) (lf 15906480325) (lf 3178813) (lf 100616656707719)) (node (lf 132503030833321) (lf 17114587343) (lf 12214255640) (lf 132503030833321))) (node (node (lf 10134659219) (lf 68723839311917) (lf 2007251) (lf 15772057652)) (node (lf 8191210140077751713934) (lf 9445602264933595480224) (lf 140203773386943) (lf 8191210140077751713934)) (node (lf 828759099802157192) (lf 62128917192721) (lf 3178833) (lf 828759099802157192)) (node (lf 12282388627) (lf 1071983720075411622) (lf 100066027552796) (lf 12282388627)))) (node (node (node (lf 2483101701) (lf 105015777091735) (lf 16175177901) (lf 11274616867)) (node (lf 17044108140551) (lf 139100905971869) (lf 2007221) (lf 131954281152576)) (node (lf 106113677910161) (lf 127007486173319) (lf 3326211) (lf 106113677910161)) (node (lf 15906218125) (lf 14967087323) (lf 3219847) (lf 15906218125))) (node (node (lf 11208417415) (lf 35737953542169) (lf 140203773255855) (lf 1335403)) (node (lf 102815008792731) (lf 106115691372719) (lf 8389615707) (lf 16912449620)) (node (lf 99517145063557) (lf 1794255) (lf 3195179) (lf 99517145063557)) (node (lf 35737416605737) (lf 138553297944780) (lf 100065222246416) (lf 35737416605737))) (node (node (lf 918828892453707908) (lf 16845873339) (lf 974965) (lf 15771959336)) (node (lf 121506572181645) (lf 11806208975238511067168) (lf 9445872513900345131196) (lf 16913358972)) (node (lf 127005875298439) (lf 6376005711) (lf 3408193) (lf 127005875298439)) (node (lf 106114751733905) (lf 1585320401457348640) (lf 786456) (lf 106114751733905))) (node (node (lf 1220629) (lf 68723570745373) (lf 2023603) (lf 105565330604086)) (node (lf 53328528793625) (lf 680003) (lf 9445881521099197104318) (lf 53328528793625)) (node (lf 1532077) (lf 16174948557) (lf 3490133) (lf 1532077)) (node (lf 93091568025198314593337380) (lf 925799) (lf 126454307012636) (lf 93091568025198314593337380))))) (node (node (node (node (lf 1204357) (lf 101716973625493) (lf 909419) (lf 92369580261406)) (node (lf 46730922074117) (lf 103916399665309) (lf 1859763) (lf 12214689846)) (node (lf 35736342732825) (lf 1613893) (lf 141304358904001) (lf 35736342732825)) (node (lf 7315267629) (lf 5704933395) (lf 3408225) (lf 7315267629))) (node (node (lf 13221568645) (lf 9076653869361651925158) (lf 16980484269) (lf 12215148598)) (node (lf 12282159251) (lf 35738356244511) (lf 8523800631) (lf 15435874371)) (node (lf 417827) (lf 1630345) (lf 3547567) (lf 417827)) (node (lf 12819243183) (lf 1810525) (lf 3359103) (lf 12819243183))) (node (node (lf 22541666230281) (lf 4362543145) (lf 1974385) (lf 17046683683)) (node (lf 981886983952621714) (lf 140200686117023) (lf 17114816731) (lf 16107044960)) (node (lf 11611185285) (lf 5436448781) (lf 3391797) (lf 11611185285)) (node (lf 91882494649641645491191848) (lf 53332690034719) (lf 139647641436176) (lf 91882494649641645491191848))) (node (node (lf 44531361882121) (lf 1548349) (lf 974899) (lf 105565196386356)) (node (lf 52228882915351) (lf 106115691323553) (lf 2089087) (lf 139654889193596)) (node (lf 2751766537) (lf 13893165199) (lf 3178821) (lf 2751766537)) (node (lf 1466419) (lf 129757540286628) (lf 16912449560) (lf 1466419)))) (node (node (node (lf 1335431) (lf 9002839869819446395028) (lf 1925347) (lf 13087522846)) (node (lf 99516339626117) (lf 106115557138589) (lf 958549) (lf 12885450816)) (node (lf 53330676293661) (lf 13758931077) (lf 141304291786944) (lf 53330676293661)) (node (lf 12685025453) (lf 51132995510293) (lf 3539297) (lf 12685025453))) (node (node (lf 13221798021) (lf 9076653868811560468630) (lf 132507192058063) (lf 688163)) (node (lf 10330320810210796666888) (lf 69823350956063) (lf 2023655) (lf 16913031292)) (node (lf 1859747) (lf 114362498449544) (lf 3408153) (lf 1859747)) (node (lf 16040452263) (lf 68725987057749) (lf 3506559) (lf 16040452263))) (node (node (lf 92918464454789) (lf 101717107974313) (lf 141303419347121) (lf 105564391079976)) (node (lf 85837127663781805736230924) (lf 105015642808479) (lf 2072701) (lf 15772467302)) (node (lf 100617059377319) (lf 14832771277) (lf 3359031) (lf 100617059377319)) (node (lf 132504104607919) (lf 17114587355) (lf 1335320) (lf 132504104607919))) (node (node (lf 7674638256168252850316) (lf 35738221977645) (lf 2023669) (lf 12080382004)) (node (lf 8191210140627843104918) (lf 7121298999747529801888) (lf 14093884496544365527102) (lf 8191210140627843104918)) (node (lf 792726454291169416) (lf 1712209) (lf 3244363) (lf 792726454291169416)) (node (lf 12550840499) (lf 131407143297191) (lf 10940022812) (lf 12550840499)))) (node (node (node (lf 873787397950718084) (lf 93696104730989123407855654) (lf 13429734148749316948012) (lf 10604077086)) (node (lf 1237015) (lf 139101174472861) (lf 7852433461) (lf 126456722931776)) (node (lf 53330676293649) (lf 1630343) (lf 3227907) (lf 53330676293649)) (node (lf 11611185293) (lf 12544308438262509764628) (lf 3252619) (lf 11611185293))) (node (node (lf 11208302727) (lf 4362543159) (lf 132507191861423) (lf 15435874339)) (node (lf 1269787) (lf 106115691405495) (lf 7919796280) (lf 876628)) (node (lf 99517413531813) (lf 1679555) (lf 3522845) (lf 99517413531813)) (node (lf 35737416622121) (lf 68725718556701) (lf 86871082516496) (lf 35737416622121))) (node (node (lf 86321394720901) (lf 4228358203) (lf 9445818464107209818288) (lf 11275075624)) (node (lf 121506572230797) (lf 11806208975238779568176) (lf 14020088509751603462204) (lf 16107044971)) (node (lf 127005875314855) (lf 15906611405) (lf 3211583) (lf 127005875314855)) (node (lf 106114751766673) (lf 17114587295) (lf 12885426200) (lf 106114751766673))) (node (node (lf 10403094675) (lf 68723839311901) (lf 2007219) (lf 131953475846196)) (node (lf 1318945) (lf 9445602264933327044768) (lf 9445881521099734106334) (lf 1318945)) (node (lf 876591) (lf 12396716465226540220432) (lf 3293521) (lf 876591)) (node (lf 12550824083) (lf 1108012517094375590) (lf 105563585773596) (lf 12550824083)))) (node (node (node (lf 4630585349) (lf 101717107859607) (lf 139104396091597) (lf 11275624488)) (node (lf 30238650343447) (lf 139100905906333) (lf 2023543) (lf 138551351017536)) (node (lf 106113677893777) (lf 15503777927) (lf 3350935) (lf 106113677893777)) (node (lf 8707709976289488437388) (lf 14832853203) (lf 3391869) (lf 8707709976289488437388))) (node (node (lf 13355901063) (lf 4362543157) (lf 9372026984762366017742) (lf 16107044899)) (node (lf 120407194837147) (lf 106115691372703) (lf 8389615675) (lf 17046683732)) (node (lf 12148088997) (lf 1794243) (lf 3244331) (lf 12148088997)) (node (lf 35737416605713) (lf 121510666272924) (lf 9664364560) (lf 35737416605713))) (node (node (lf 87420906365063) (lf 16845889723) (lf 1007733) (lf 131952670539816)) (node (lf 6936696433977169445004) (lf 11806208974138999439392) (lf 9445872513900345000124) (lf 17046683755)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 3440961) (lf 6715398561535624495238)) (node (lf 132504104607913) (lf 1585320401323032608) (lf 15435874328) (lf 132504104607913))) (node (node (lf 46730922074131) (lf 95507501207548606221221916) (lf 2056419) (lf 13087719478)) (node (lf 35736342749201) (lf 1614019) (lf 9445881518900173848766) (lf 35736342749201)) (node (lf 1925293) (lf 14027432081) (lf 3539285) (lf 1925293)) (node (lf 93091568025198314593337364) (lf 7584145449) (lf 10469859356) (lf 93091568025198314593337364))))) (node (node (node (node (lf 1335429) (lf 6936804533563976614036) (lf 1007723) (lf 98966650126366)) (node (lf 46732801155093) (lf 139100906021045) (lf 1728691) (lf 131953610063926)) (node (lf 53328528777241) (lf 1459208065340948484) (lf 141304224686273) (lf 53328528777241)) (node (lf 4094009381) (lf 1794259) (lf 3440993) (lf 4094009381))) (node (node (lf 10000375941) (lf 9076653869361651925142) (lf 9298240007368015970476) (lf 12885426211)) (node (lf 100615985488007) (lf 35738356211759) (lf 17114783975) (lf 15436636262)) (node (lf 1351843) (lf 1712325) (lf 3178761) (lf 1351843)) (node (lf 16040468655) (lf 68725987057755) (lf 3383707) (lf 16040468655))) (node (node (lf 9740061023700435124228) (lf 4362543129) (lf 7584211053) (lf 17046986878)) (node (lf 1286173) (lf 105015911309471) (lf 17114816699) (lf 16912449632)) (node (lf 12148056197) (lf 6241755205) (lf 3424565) (lf 12148056197)) (node (lf 106114751783081) (lf 53332689936415) (lf 10469212184) (lf 106114751783081))) (node (node (lf 82209907429036952849072140) (lf 35738222026805) (lf 1007699) (lf 12080144436)) (node (lf 34636696870927) (lf 141300197744817) (lf 14093884496544902529118) (lf 34636696870927)) (node (lf 3825606697) (lf 16040845519) (lf 3293509) (lf 3825606697)) (node (lf 3691421747) (lf 134155586797732) (lf 17046683672) (lf 3691421747)))) (node (node (node (lf 1597575) (lf 9002857884217955877012) (lf 2056427) (lf 10603888670)) (node (lf 85771907383428) (lf 139101174472885) (lf 958517) (lf 13087801408)) (node (lf 35736342700049) (lf 1695943) (lf 141304157569216) (lf 35736342700049)) (node (lf 11879686285) (lf 12544308438262509879364) (lf 3178861) (lf 11879686285))) (node (node (lf 7231862348606289805445) (lf 1515577) (lf 132507192058031) (lf 1335380)) (node (lf 10330428900450345598996) (lf 69823216672799) (lf 16577781943) (lf 17047249022)) (node (lf 1351717) (lf 745549) (lf 3424537) (lf 1351717)) (node (lf 16040583343) (lf 53332555767837) (lf 3539327) (lf 16040583343))) (node (node (lf 9731907717) (lf 106115288719529) (lf 1153054011731837136) (lf 11274838056)) (node (lf 88521223397525) (lf 140200551833775) (lf 14020088513050675347548) (lf 131956831289446)) (node (lf 96218610196615) (lf 15906513101) (lf 3424567) (lf 96218610196615)) (node (lf 106114751766697) (lf 14967070879) (lf 11274616856) (lf 106114751766697))) (node (node (lf 7674638256168252850312) (lf 35738221977629) (lf 2056437) (lf 126455917625396)) (node (lf 8191210140627843104910) (lf 9445602264933595545776) (lf 14093884494345342271550) (lf 8191210140627843104910)) (node (lf 828755251310133384) (lf 62128917192781) (lf 3293515) (lf 828755251310133384)) (node (lf 12148170899) (lf 1108016365720846534) (lf 92369446043676) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 93696104730989123407855638) (lf 16980517101) (lf 131951999451166)) (node (lf 17044108140563) (lf 103915996946589) (lf 2072821) (lf 12885778496)) (node (lf 88521357631633) (lf 15503777927) (lf 3252619) (lf 88521357631633)) (node (lf 15906218149) (lf 1827015) (lf 3449251) (lf 15906218149))) (node (node (lf 13355786375) (lf 3825655849) (lf 140203773452495) (lf 15436374118)) (node (lf 50029859676187) (lf 106115691405471) (lf 2056315) (lf 1925204)) (node (lf 95119098552453) (lf 1794253) (lf 3309861) (lf 95119098552453)) (node (lf 35737416622097) (lf 139103053766813) (lf 92368640737296) (lf 35737416622097))) (node (node (lf 95118293082253) (lf 4228341787) (lf 1153054011731607728) (lf 126455112319016)) (node (lf 121506840682645) (lf 11806208975238779568160) (lf 141304224768221) (lf 16108052592)) (node (lf 127004935774343) (lf 14832738445) (lf 3277119) (lf 127004935774343)) (node (lf 132504104607917) (lf 140202699514015) (lf 1597464) (lf 132504104607917))) (node (node (lf 14161191059) (lf 68723570810925) (lf 2056439) (lf 138550545711156)) (node (lf 53328528793629) (lf 9445602263833815416992) (lf 9445881521099734106302) (lf 53328528793629)) (node (lf 10994736881380318609442) (lf 16174948559) (lf 3391829) (lf 10994736881380318609442)) (node (lf 1482805) (lf 1108016365720617126) (lf 10469670940) (lf 1482805)))) (node (node (node (lf 4630814725) (lf 100617327796375) (lf 139104396091565) (lf 12080021539)) (node (lf 30238247673863) (lf 9298023808194401632412) (lf 1040503) (lf 139650862661696)) (node (lf 88521290514576) (lf 1630405) (lf 3416479) (lf 88521290514576)) (node (lf 1433647) (lf 16846135515) (lf 3416479) (lf 1433647))) (node (node (lf 13356032135) (lf 31339638497305) (lf 8855513644349823500462) (lf 16107462768)) (node (lf 102814874558611) (lf 140200686117047) (lf 17114833147) (lf 15435874400)) (node (lf 11342749829) (lf 1053962173398220994) (lf 3260715) (lf 11342749829)) (node (lf 62126769446957) (lf 138553297944732) (lf 9664462864) (lf 62126769446957))) (node (node (lf 96217938927759) (lf 12550824091) (lf 958515) (lf 138549740404776)) (node (lf 8117414157133615890572) (lf 106115691421873) (lf 9445872513899808129212) (lf 17047576702)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 3506497) (lf 8486285992611741450374)) (node (lf 132503030800529) (lf 1892579) (lf 876568) (lf 132503030800529))) (node (node (lf 29139004497941) (lf 106115557187765) (lf 2056403) (lf 12214501430)) (node (lf 53328528793617) (lf 1630403) (lf 9408965512754617893054) (lf 53328528793617)) (node (lf 1532079) (lf 16174948497) (lf 3211615) (lf 1532079)) (node (lf 93091568007182266614972436) (lf 843817) (lf 131951865233436) (lf 93091568007182266614972436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b9e34183fb0d0d 0x8aa374c48d0969 0x161a111c22308f6 0x842115c52f0b2e) (w 0xa5c103c20708ea 0x89a0a0c08d0282 0x4ec103421183d6 0x12e42754587811a)) (q (w 0x1bb625282af0dd7 0x1bbe0c9819501b9 0x1bc62678467071d 0x1bce15c82c30301) (w 0x1bd6231846709d5 0x11be271846f09bd 0x153226fc08703f9 0xf2437644e38b4e))) (q (q (w 0x1bb62cf859c8a9b 0xf6c26786f78b0a 0xf9423883e88df3 0x11ec24283f087cb) (w 0x1bee2d385a487d3 0x1aea37ec07f03f9 0x60237fc6b9082e 0x12d215bc2b70582)) (q (w 0x140c26e42c18916 0x167c2ad4701897e 0x15ae2cd856a8e07 0x1c1614784990e01) (w 0x1c1e2d285a70b05 0x12d2384c5970a8d 0xb44113470b891e 0x167c2bb470d8956)))) (q (q (q (w 0xf82388c5850e1f 0x93c2ea4713882e 0xfd238ac5d30b9e 0xc4c38bc4ad02aa) (w 0x1c6e18983f48e33 0x174c2ee87190b9d 0x16262c585888e3b 0x1c0c2a2471f8abe)) (q (w 0x1c8e25882268e43 0xf72392c5970af1 0x1c9e2bb851f0b0a 0x1ca62e782510ba9) (w 0x12d2395c4bf09b5 0x8d410a872d88be 0x169e2d385588e5f 0x1af2398c1cf0301))) (q (q (w 0x1cce31786b70de6 0x7e239ac2310969 0x15ba0fcc20308be 0x5dc19885410b02) (w 0x1cde21981808407 0x82a39cc1530451 0x12341ca473b83de 0x1cfe25582268e7b)) (q (w 0x1cd624784a30e69 0x11ba3a0c59f0a89 0x15223a1c3b9083a 0x523a2c57b0b16) (w 0x12bc1fb474783e6 0x8f425a474982aa 0x534111474b891e 0x1d3e16481808e9b))))) (q (q (q (q (w 0xe522d2c5a70b49 0x162c2bd43958e4e 0x1c9e1d685e48b4f 0x1d46093812902dd) (w 0x8a22a0c54102ed 0x55425783170e8e 0xe2c06083a28e8f 0x73c09a81728183)) (q (w 0x1d560ee82f48ea7 0x180e301860d0029 0x1894306c4b10451 0x5c23abc1290256) (w 0x1c242d0475983ba 0xec413c84d303fa 0x1672384c49300fe 0x1d6e16b87038e06))) (q (q (w 0x7f23aec4c90911 0x4042e4475f88d6 0x1d8e25f84f48ec3 0x153e2d585970a9d) (w 0x109a2cac5950a29 0x16ae1f083e7032e 0x109c0c8819702e5 0xa1c14c81808ecb)) (q (w 0x42ca856c8ecf 0x167426945958662 0x1bdc26947698a3e 0x5ca3b5c3dd0def) (w 0xedc1d1404d809a 0x108c1f043a3817a 0x7d426184888edb 0x79e0f382148edf)))) (q (q (q (w 0x856144829d0301 0x146a144c70709d5 0x7bc03c451b8a3a 0x16b42c483d88a3b) (w 0x1cea2a6c54d0792 0x7c40c0473b8116 0x1dce26084888ee3 0x12541d780890721)) (q (w 0x1dde25c84d28eeb 0x134a3bcc71107b5 0x1c8416b477b8eb6 0x108419f472183fa) (w 0xbfc22b845106ba 0x108637b83da86bb 0x14ca37bc4c70301 0xa4415b45338a4a))) (q (q (w 0x1df608c82f705ea 0x16823bfc0810be1 0x133c39e87258e4a 0xf8c1f38411060a) (w 0x119c1c847818922 0x15ec3c2c4d30f07 0x152429085230b42 0x145400045238a8e)) (q (w 0x124429145158a2e 0x14842bc83908a2f 0x134c0fe85a108d6 0x3b2290c4910a2e) (w 0xe1c3ae45238176 0x15e613885208a8f 0x89a2bdc349099d 0x168609481590ee2)))))) (q (q (q (q (q (w 0x15e23b8c1eb0411 0x15422bcc0870476 0x5440c045518a4a 0x1496292854a8f0f) (w 0x7f22a5c1430ee1 0x9c423487898a2e 0x21c24885790476 0x15e624887888477)) (q (w 0xe4229ec53d02ed 0x118c267878b8e4a 0xcc23c6c49108c2 0x9fc0c0456d8ada) (w 0xa5c14281808f1f 0x1c0e38184d48f23 0xe3c3c9c46709a5 0x167628f85770b3a))) (q (q (w 0x14b23cac3890edd 0x7fa2a2c5450b3e 0x1dfa2cfc495010e 0x10941f1477f810e) (w 0x44c08385f48f2f 0x1e6e387852c8f33 0x144628985110001 0xe42289c0b901d9)) (q (w 0xf6a28fc51f0aee 0x103c37b4577875e 0xe443cd80ae8def 0x48c092859e8f3b) (w 0x14be2cb852e8f3f 0x13fa2cbc4bf09ed 0x76403647a185a2 0x1c7e38f83dc80db)))) (q (q (q (w 0x124c13c80890f11 0x9e407b84208f13 0x97c24447a38926 0x15ac2bf425f84c2) (w 0x1e3a130c3cb0662 0x41416e43cb8516 0xed43c4456b84ea 0x7d41c484888aff)) (q (w 0x115c1a784508f13 0x1e9604085f28f1f 0x136c240818b0411 0xed41c847a78322) (w 0x1eae1ef83f48f53 0xa0614082910301 0x8a23c5c78b09a5 0x110201ec03d007e))) (q (q (w 0xf7c1f8403f86c6 0x1ebe0e682f48f5b 0xbd417b82bb0501 0xaec0eb81808f63) (w 0x1ece17882f7056a 0x17723dac1590449 0xad40c047b787fe 0x98a3ddc1430f73)) (q (w 0xafc11240bb8176 0x8c10347bd8956 0x100434347bf8042 0x122c24686ba8f83) (w 0x88401d815c8f87 0x105c26d47c58352 0x1b841fd86d08f8f 0x1f2e03d82068f93))))) (q (q (q (q (w 0x133a01bc03707e9 0x8223e6c38f0e4a 0xfd23e7c471090a 0x121410647d1894e) (w 0x146c00047d388e2 0x1f5625383f08a37 0xf7c3ebc4ad07e9 0x1f6e0ad82288fb3)) (q (w 0x1ba3eec05f01e1 0xb3c3a747df80ba 0x1d3e24d820a859f 0x1f8624d81470419) (w 0x7ac10881a90451 0x1ed625787b48fc7 0x15823f2c4af0421 0xab416c45618ac6))) (q (q (w 0x12ac167821085b3 0xafc25582108fcf 0xdae030836a8fd3 0x1a23f5c6f709ed) (w 0xf82034c0350072 0x6023f6c4190612 0x165a3f7c2930506 0xfba3f8c7ef034e)) (q (w 0x38c06547f387be 0x90412485d08feb 0x13e421986f68fef 0x9d42fd47f989fa) (w 0x75c17b47fb8da2 0x11dc27e47fd8516 0x4a43e244fb89f6 0x103e20784ca89fb)))) (q (q (q (w 0x10f2221c40b0885 0x102c21f443d8816 0x576094815c887f 0x57a0b0c12902c1) (w 0x102c220415f8252 0x109e20484268883 0x1fa20a4c1270291 0x102c01f44cb8496)) (q (w 0x10562018414807f 0x4ca183c2f9060d 0x9443a941338246 0x1e5e24b87968ea7) (w 0x1e9a3d4c4910f51 0x12bc2d047a78532 0x5f60be835c8b43 0x1cba1aec4090ec9))) (q (q (w 0xbfc3a3472f8946 0x1d961d887a28e8f 0x12d2175c2eb0fe1 0x146400047a3893e) (w 0x146629c81768003 0x5da29cc53b02ed 0x15a419841778a7e 0x14fe2b783308a77)) (q (w 0x14c2198c5710661 0x158c29a45318b16 0x14a62b185288a6b 0x14ea28cc5990a31) (w 0x166c29c453b8b32 0x5de2c981768a73 0x15d22b1c5810acd 0x160400045678b02))))))) (q (q (q (q (q (q (w 0x14fe2c0853e8003 0x5219cc3390029 0xbf400a43018602 0x15a6315801485fb) (w 0x522b7c6a90029 0xc0c00a42ff85fe 0xcd619a80148607 0x5219ec33d0029)) (q (w 0x1a8400a45718ca2 0x160634780148aeb 0x522c5c6ad0029 0x1aac00a45938d5e) (w 0x166e33e80148b33 0x52315c6a70029 0x1a8c00a45d78bae 0x5633480148ca3))) (q (q (w 0xcfa009c013067d 0x3c19f40098012 0xcfe0908568801f 0xc0a2b4c63b0add) (w 0x18742b84303825a 0x15c631785748adf 0x162a2bac6290b01 0x191c2c945818c86)) (q (w 0x164e31f85988b17 0x18aa2ccc6250b35 0x17342eb459b8c6e 0x18ae31986508baf) (w 0x1e9a00ac6210029 0x168411146518932 0xb7e16f82ea8b43 0x1cfa175c4af07e9)))) (q (q (q (w 0x5541f84669859e 0xb7c16182f48cfb 0x7543dc42df8fde 0x1a3e17b82f10396) (w 0xbc2350c2bb05e9 0x1a411442df85be 0x822034c4b10156 0xe0c2ca40298052)) (q (w 0x2041ca4385870a 0x11a42bc4595875e 0x12fc27c45218a42 0x7540e581808af3) (w 0x75615082ec8397 0x2ea351c3c507b5 0xe1c1d146a783da 0x1e21d1c4c1079e))) (q (q (w 0x2e40f783890146 0xaf411346a98116 0x12c40f5824b0152 0x1ab625485788d57) (w 0x1abe34582c50c11 0x1abc15e82bf0c31 0x1f404b80ae8d5f 0x1cfe125877080fb)) (q (w 0x1c3c37d86f50721 0x1bd61ed85850b06 0x1ab23d3c4c309b9 0x1ee628183d5058a) (w 0x1f1615783c909dd 0x15d23f4c35509b9 0x1fc6004800f0026 0x1b7c004800f0b15))))) (q (q (q (q (w 0x15402780708fff 0x2006281857880e3 0xbb2024c0490fbd 0x92c11347df8496) (w 0x1f7e15e87de9007 0x2c21b7c36f07b9 0x182a020c0410136 0xeb41ee48058152)) (q (w 0x20262a9827c900f 0xbdc17682bf0a11 0x203620384ce9017 0xe3a25ec4bd09a5) (w 0x1caa407c2fb05f2 0x14ec2b948118a06 0x92c105453b86ea 0x14043b1457383d6))) (q (q (w 0x205628086ac9027 0xafc177828b0ff1 0x203240bc5050496 0x60c26a480d8806) (w 0x12f613484bc8307 0x10e02180850165 0x206624c828f0ae5 0xb4425483d509f1)) (q (w 0xc4c3eb481b897e 0x1264147872a8faf 0x12641478770903b 0x140c34d481f8496) (w 0x141c37148218a02 0x1b92411c8210d3e 0x208c370869d0a0a 0x209618983ee9047)))) (q (q (q (w 0x7ac40148278856 0x20a601682fc9007 0x20ae13482a505ad 0x143a0c1c1850305) (w 0x61627c84ff0856 0xfda287c4b11005 0x20a2416c4a90856 0x2a41164829824e)) (q (w 0x1fc634c87f0905f 0xbfa418c2ab05b5 0xd0c37848338026 0x75c17946f18682) (w 0x141416281190ff2 0x14fc2c88414906b 0x13fc27e83988a7f 0x20e621583f0906f))) (q (q (w 0x20ee217815907e1 0xafc40b81d70ff1 0xaca40bc5050956 0x120c1f742b38aae) (w 0x155e189842b0732 0xfbc27e847d09fd 0x12b4215882d0aae 0x1184276482d8626)) (q (w 0x1fe2276c6fb09de 0x1faa277c5050de6 0x14140eb81cd0de6 0x1d6e3ad87768df7) (w 0x14523bbc4c309b5 0x106020807d0086 0x1fae1e484b90841 0x1dea41ec00f1051)))))) (q (q (q (q (q (w 0x1ffa3bdc3b104ea 0x13a23ffc6df0026 0x13b42c144e9894a 0x160e054870c89db) (w 0x60241fc3ad07b5 0x8220ebc1d7039a 0xfd2420c12b024e 0x1a22421c3990906)) (q (w 0xa344204845875a 0xc5441945ed8bda 0x3c2c94833861e 0xb72423c6d70026) (w 0x104e13984130e06 0xfd41f781ad02b9 0xf6c388839082bb 0xa6014820a8e07))) (q (q (w 0xf6a388c1af087d 0x1c1c27348498b12 0x7ac2c1470787b6 0x20c60db88308b07) (w 0x105418385630b21 0x21360a682249097 0x12d2413c4a9104d 0xcdc1df484f8942)) (q (w 0x4342bb43378782 0xd5c06d805a877f 0x1ac037818f004e 0x16e2558596804f) (w 0x1362035c56105b1 0x12ac16f418f882e 0x75c35042d9857e 0xb7e3d982830fde)))) (q (q (q (w 0x1bea1abc4af0fb5 0xda1e0c4a70856 0x106422c4037806a 0xbbc22588108df7) (w 0x1ece2cb84330fde 0x1d961e484b90ec9 0x1bac25c87690b51 0xb623edc3b104f2)) (q (w 0x140c2cb48518a06 0xb7e28382de90a7 0x21563fe86f305e1 0xc1a42bc3fb0cad) (w 0x17ba2b2c5110aca 0x11e41f34859852a 0x12bc42b485b88da 0x106c0a183e290bb))) (q (q (w 0x21861ef83e290bf 0x173a431c08b0add 0x72c0f14865848e 0x214c17781a70322) (w 0x194a0f1c61d0cb6 0xec0af4867875a 0x21ae052856e90d3 0x10842b782650051)) (q (w 0x1c3c1c88467014a 0x41c2bb80810b0a 0x192c0f5848b045e 0x173c12186490472) (w 0xa4431457790ce 0x15dc2f7828d0ae6 0x7ac3de803b0ca6 0x1924325849b0996))))) (q (q (q (q (w 0x173c11782430472 0x30a2bbc8650c9a 0x98c03980d70736 0x15e43d981e301d6) (w 0x7ac16c88191022 0x1c1415f84ab0996 0x19243258499051e 0x140c25f82430472)) (q (w 0x187432d85770cbe 0x219432685cf045e 0x1cc01d856e8187 0x217406bc227044a) (w 0x2194326881903c7 0x192c0f584990052 0x90c324822f0472 0xa241ed42d98b9e))) (q (q (w 0x136c1d284b70513 0x60407d819708de 0xaf415d82b50c0a 0x15de30e865b0542) (w 0xb6423b87c70cb9 0x198424f857701ae 0x193440f88190186 0x7ac24c802910ca)) (q (w 0x192411782390c96 0x78a16cc5cf0486 0xaec3dd41e383d6 0xb64283865d03c6) (w 0x126440c881f0052 0x1934117861d0cb6 0x8e432581eb10ca 0x78e2e782430c92)))) (q (q (q (w 0x18142d680fb1091 0xb6615082bd0dd6 0xbb42db81e10cb9 0xf6407a81110892) (w 0x1bb42c484cf07b6 0x12e411785a90b5a 0x197c43382d90916 0x127c11c864b03c6)) (q (w 0x219432680c30cc2 0x78428443d98b9e 0x44417882ed0b6e 0x219c16c822f01ea) (w 0x8e432581e30cbe 0x19340618661093e 0x10522bbc5cf10ca 0x3221b8c44706e2))) (q (q (w 0x15cc033807b01ce 0xdc420a849b0696 0x90c32481e10b6e 0x19742e782390c96) (w 0xdfc08f4067888e 0x19c064c2ed08a6 0x384063865d038a 0x163c158827d088e)) (q (w 0x14a42a185550aa6 0x163429c85190a6a 0xf6c208818904aa 0x10a42bb86f90842) (w 0xf6437584e70342 0x12e4245886705b2 0x196430d81e30cbe 0x90c432864d045e)))))))) (q (q (q (q (q (q (q (w 0x192c0618661093e 0x1082033c5cf0472 0x12e42458867020e 0xa3c146865f0bde) (w 0x90c324806704ca 0x1984432864d0b9e 0x91c32640678186 0xf2430240c38b9e)) (q (w 0x39e15f82bd0cc2 0x19841e486ab0c09 0x90c24d8648838b 0x56442b41e38b9e) (w 0x205c32e865b0796 0x7143de83c30c3a 0x7ac061822f00ce 0x90c32482390c96))) (q (q (w 0x35c2b9427d8b9e 0x9f40f181eb0052 0x192c07381c50956 0x30c12182390c92) (w 0x19542e7822f00ce 0x30e0d1815e80cf 0x1f8206bc2970a95 0x23443140e7811a)) (q (w 0x9cc0c182dc83c7 0x9f624587a28307 0x12d216cc2390969 0xdc6246834b8486) (w 0xf661d68491101d 0x111e04083af0e79 0x2243ba874503f9 0x10cc27d44e7891e)))) (q (q (q (w 0x150e25184b48a53 0x1c2a2a5c2310e15 0x128c16045538946 0x15de18883ee8ae7) (w 0x13d22d4c4a7086e 0x12d22d6c4a70856 0x12b441245b7846a 0x7f23a2c3df0dd7)) (q (w 0x10dc1fc47b38112 0x774128816a87f3 0x10c41eb84fa8f77 0x12fc14984da901f) (w 0x1ba240cc425092e 0x209611c881f8946 0xf8a424c10107b5 0x1c4427c4857882e))) (q (q (w 0x1cb410b471189ea 0x217622e84b48e5b 0x63a431c22f0969 0x55c3e8418f892e) (w 0x1f623e8c31707be 0x1dda18ec31d02ae 0x69422a4777882e 0x21b61ef83e690cb)) (q (w 0x109a3e3c4970f8d 0xa6c3e3486f8332 0xddc22b4871897e 0x11641b0845090e7) (w 0x21d61ef83e086c3 0xb5a43bc12f07c9 0x5540b74879821a 0x1c4e24b871290f7))))) (q (q (q (q (w 0x136243ec4b10459 0x125c25f84170a02 0x22060aa822890ff 0x220e0f5849b0419) (w 0x8b23d0c4ab0f41 0x220a442c4ab05a2 0x1c2a443c24d027a 0x92425a48898486)) (q (w 0x1eae18987aa9117 0x1a9a446c3df104d 0x69c22042cb8596 0x4f40f682088d4f) (w 0x1cc60e38730911f 0x1de2448c4af0449 0x1de61d7877501ee 0x1be2449c4a707dd))) (q (q (w 0x225624883ad0972 0x1c5a016c02d0291 0xde41b5489787be 0x1d86089876086d7) (w 0x85e22f845b042d 0x175a22dc3ad0b39 0x1784004800f0026 0x16e167805a88bf)) (q (w 0x167636b8009108d 0x1b3a423c2470969 0x136a3d5c3ff0f56 0x11c6238847d052a) (w 0x6c60d88369087d 0x1ce244cc2bb1099 0x211c31347398156 0x4f424d82090796)))) (q (q (q (w 0x18e4090862d091a 0x18d425087e30b96 0x9340f5822902aa 0x227624d80289137) (w 0x227e09d802102dd 0x88444f80ab067d 0x211a110c073049a 0xfec31e489f8942)) (q (w 0x123444f862703ba 0x4ec010862d02e6 0xec0aa833f0c6a 0x226c0398221044a) (w 0x12c42e5824d03d6 0x5643d64221910e 0x189e18987d8867f 0x19123d6c48d0c59))) (q (q (w 0x12d23ecc49f104e 0xf7c3ec87ad8f5a 0x100431e83ff0c6a 0x172a3ecc2210c36) (w 0x88430d87d90492 0x1f6602280b28443 0x1eb244dc1430f2d 0x1eb611086230946)) (q (w 0x228621584a70b2d 0x88431182390b95 0x11fc1cc42218f5a 0x9fc44747ad89fe) (w 0x2ca447c2510936 0x1bcc3d741038206 0x1ebe42a87fd0796 0x21ca3aac2bf0ea9)))))) (q (q (q (q (q (w 0xc5c1fa47fd8862 0xeac1b7485582ae 0x21ce21987ee86df 0x2ea451c4af067d) (w 0xeb429048a583e2 0x22a61ef8718914f 0x22ae11088890c3d 0x1e7c31648ad8b96)) (q (w 0x22be110861f0486 0x137410a8439067d 0x18d424e86390242 0x21c1c883a50942) (w 0x18b4110861f091e 0x22bc2a485a708c6 0x188c24f8645097e 0x22b424b85cb0946))) (q (q (w 0xcfe20f846e8243 0x18b220fc49f1155 0x18c425a84630eea 0x1fc0ff85490b4e) (w 0x172c12181210bd6 0x187c2478123024a 0x172a090c6410442 0x88430f81238486)) (q (w 0x118c2d38390824b 0x21c3cf84b50a92 0x187c24783ad0b96 0x48609281210442) (w 0x18f420088a90c35 0x18c4090862c824b 0x190428081248243 0x169c31a8391075a)))) (q (q (q (w 0x191431184630942 0x107c39a84b50a92 0x18c431680870f3e 0x88430f848f0b96) (w 0x88430f81230242 0x48e28188188243 0x35a092c5011141 0x125c3bb40d78936)) (q (w 0x107e25887388443 0x1f122e5c50110e1 0x12a42ab45eb894a 0x3f607e88308aaf) (w 0x1dea30dc4010f55 0x14143d7461f821a 0x165608385948c47 0x20da316c4910de1))) (q (q (w 0x6fc20946318952 0x61625381848827 0x24604880050125 0x24e1f9847907ed) (w 0x18b21f9c24500cd 0x124c3ed43f78766 0x18d6009883c8c5b 0x159231cc8050cf5)) (q (w 0x159c2c845658242 0x134c39287a88acf 0x1646248846908d6 0x18f625483870731) (w 0x1c3c1d9857b071d 0x128c34543b38dda 0x42c2f4457b893e 0x3fc2d945b58b6a))))) (q (q (q (q (w 0x134a2d9c5b501ee 0x7a426f45b584e6 0x137e090851083d3 0x146a1c2c1210709) (w 0x48428a45118242 0x609080008a2b 0x14f228dc1210a81 0x48428c453d8242)) (q (w 0x14e609085388a33 0x80a0bbc12102ed 0x48402042038242 0x14ec0de82028083) (w 0x6f61f482288243 0x149a2a0c3df0cf9 0x18aa023c04709be 0x1b0c0098009001e))) (q (q (w 0x10741bd844e89bf 0xee41db845e889f 0x1efc0f785d68a4f 0xe6c22f46418412) (w 0x129c4298579086e 0x204438283550a06 0x1f1a322c28f0932 0x19f614784bf0a06)) (q (w 0x1772361c11d05e5 0x19f42f1864507f6 0x191409186f28c8b 0x1162322c5e10b9a) (w 0x21cc429467d882e 0x1c963fb80668de3 0x1ce624f84a10da5 0x21c3bbc07f0bed)))) (q (q (q (w 0x1e1e09487868ef7 0x1dc23cfc14507c9 0x12b442a47a9849a 0x125413787b28f57) (w 0x1ece25788808f5f 0x196a3e2c3ad1091 0x1baa3edc6d703ba 0x15023fbc40d0816)) (q (w 0xffc3ed4805895e 0x21a411247db87f6 0x13da40cc1eb1006 0x1fdc3664831894e) (w 0xb41f047db8fb6 0x129c429402d87c6 0x102409e83e2906f 0x89241ec49b081a))) (q (q (w 0x9cc101484988ea 0x1ade24686b68407 0x133a42ac11305b5 0x19ca1d4c4bb0752) (w 0xffc32d883d0e96 0x1a643fb86cd0942 0xeb411d44bb8fb6 0x134625c84d08fb7)) (q (w 0x1024205850508a1 0x102c22848698976 0x21c625d84090dae 0x196a439c49f05b1) (w 0x19ca32dc3ff107a 0x1fdc366865b0696 0x20621a5c48b093e 0xd2c36f465b8496))))))) (q (q (q (q (q (q (w 0x1a6428386db10d2 0xd2e2f088710dae 0x163a339c48b113d 0x209c366458f8a32) (w 0xb4c206850b0ce6 0xd2c2f086d7099a 0x12ec204840b08a2 0x1adc25a46738dae)) (q (w 0x140436f849f048e 0x1b5c33986db0696 0x102420584510bc2 0x8421a5c6d70976) (w 0x1bac3664409849a 0xd2c206840b07f6 0xc8619083e48697 0x1c3c3d7846b0ee9))) (q (q (w 0xa443fc440b8a4a 0x19142f3440d906a 0xfd225dc5d10bca 0x4a40c045e182b6) (w 0x89c11482b50576 0xf7c44946458696 0x12ac11646738856 0x1ade20b83e48d33)) (q (w 0x1b3615282ab0a79 0x1fe43b182590e6d 0xf84093819308f2 0x1f1c20b84970d6e) (w 0x200236bc34b097e 0x89236dc4ab057e 0x20e236fc12b0252 0x14da375c4a707be)))) (q (q (q (w 0x1bca183c3070ac6 0xd2c0c045378696 0xade1a582b68303 0x1df22b1c34b0b41) (w 0xd2c10a45a18696 0x1bce1a58790842b 0xf2a2d5c34b0b55 0xd2c14043cb8696)) (q (w 0x1cde1a587b08503 0x1fba167c34b059d 0xd2c3b3477d8696 0x1e461a587e68ecf) (w 0x22334c34b0cd1 0xd2c34740098696 0x72e1a581ca8d1f 0x4a007c34b001d))) (q (q (w 0xd2c27740138696 0x75e1a581d689df 0xf02311c34b0c45 0xd2c16f43c18696) (w 0x1ec61a5885085bf 0x16a3f3c34b1065 0xd2c398405b8696 0x18d61a586348e63)) (q (w 0x1bc23c3c34b0f0d 0x203436c434b8696 0x18fc37586368de3 0x52375c1290c8e) (w 0xa9c28d47ef8012 0x146628c8808854f 0x146e34d81190bfd 0x1fba3fbc14d0795))))) (q (q (q (q (w 0xf8a3f7c013001e 0xf92400c1390836 0x15ba404c1390836 0x1cc2406c0090026) (w 0x206617b82f1056a 0xa0c3be87310d41 0x4fc0b746a19032 0x20d604385d29067)) (q (w 0x135202ac055005d 0x11a40fd44d584e2 0x140436b41fb89a6 0x178c04386748daf) (w 0x171c04485d09073 0x8d42e9483d8efe 0x77c0b84851848e 0x126c09e886c90d3))) (q (q (w 0x2136167884c90e3 0x7260e481d30301 0x74e24d813d0f51 0xb1e16682c70301) (w 0x1d9a166c3b70fe1 0x113c26d8459034e 0x113e24c841d06f6 0x175a3d2c7a50ba5)) (q (w 0x1ea62e3808b011a 0x602406c00f1019 0x121438b4881856a 0x1c5c2cd47b38f66) (w 0x224e0aa88908e2f 0x18aa440c2bb1101 0x1c5a450c0a1014e 0xfc2a047178606)))) (q (q (q (w 0x6022a0c4af112e 0x1eca291c2c70a46 0x71c14047478e8e 0x146239bc8190e6e) (w 0x22641e545198312 0x4e43cb47b383d6 0x21a602988689033 0xb2a44cc42f07e1)) (q (w 0x602165c1810dee 0x47417648ab884a 0x12441d6879c915b 0x22c600e8392915f) (w 0x22ce20c830907c9 0x226245ac39b0779 0x13fa45bc1810f0e 0xf9245cc0f10362))) (q (q (w 0x2ba45dc13f0616 0xbfa0fcc1f90a8a 0x9940ea403d807a 0x163e2c7841483ab) (w 0x22f6088837307b9 0x5aa45fc41b08b1 0xb6a460c1270252 0x1ba0e1c1150386)) (q (w 0x9b4099406f80c2 0xa9a099c1fd03fe 0xee4166426d8546 0x48e09185368547) (w 0xd9c2bc42a789f2 0x1f62166c4bf09ee 0xa0c0e545798222 0xaf408d868f05ea)))))) (q (q (q (q (q (w 0xc2c0a383e68397 0xbd601d83f48507 0x75c18483610c69 0xd861f183e10982) (w 0x215a31ac24100cd 0x49c09687d9892e 0x215e0f88890824f 0x1d463a8873102e1)) (q (w 0x1f1c110847d06c1 0x20da1b0c417092e 0x20de091877d0872 0x178a461c43907e1) (w 0x1922462c5cf0802 0x12d2463c6750802 0x18d425a48c980ce 0x195c20086ce9197))) (q (q (w 0xc2c09f886c919b 0x233e17f889690db 0x49e20081270c7d 0x75a464c48d1191) (w 0x1e1c46142218442 0x1db2461c4a70302 0x8dc25a476d8612 0x10ac21687fe91a3)) (q (w 0x6f625781bc8fff 0x11422bbc42d0aed 0x22940c041a38346 0xa74219805a914b) (w 0x6b40d1405b842a 0x234e08285f88347 0x62e016818b07c5 0x235626083b709c1)))) (q (q (q (w 0x11f4261883b0301 0x23660cd80dc91af 0xb5221fc43f0b2d 0x130c45542d58ab6) (w 0x109416388a49157 0xee426c48a589c2 0x22ac23748db8846 0x10fa26ec21509ba)) (q (w 0x10e4451443f859a 0x18f61e6863c8873 0x20ea141c49b0505 0x125c46d483b895e) (w 0xbee17d83849157 0x7a217cc2f90ac9 0x12b442141e9892a 0x159612887b2870b))) (q (q (w 0x1d52165c6f30595 0x93c39b47558a0a 0x135624984d48e6f 0x16a350c24f0d41) (w 0x125c26e405b8a02 0x116e248845a89bb 0xeca2c8c3b50b21 0xb1420643b38922)) (q (w 0x1ece24b88a4881b 0x10323aac24f0ea9 0x8543d9440d8a0a 0xddc21a84568f67) (w 0xb1c3ee8522886b 0x1cae3f4872a8a47 0x7fa3eec105015d 0x44c2e341318262))))) (q (q (q (q (w 0x1c7c0e1410d821a 0x13ea0e1c11506e6 0x11441de81a50736 0x172c0c78417089e) (w 0x12fc3e387670866 0x2042f7444f8a02 0x2242fd45cb8b9e 0x177404085fa8e3f)) (q (w 0x1fa61ff86be8103 0x1edc2e748438caa 0xfec1ff865c914b 0x19841ff86d291b7) (w 0x49e093861c91bb 0x1b5632c84010da9 0x89a3e0c7c10c95 0xb246fc479090a))) (q (q (w 0x64e1ef88610326 0x602470c2470ba1 0x1e9e24c87670f4e 0x4b4323842b0fa9) (w 0x7c446147d58252 0x5541678891090a 0x15060d7854091c7 0x19ba470c23d11c1)) (q (w 0x239e33a88e587f6 0x2ba474c2bf0599 0x42c2e3422b8456 0x72c17885b1052a) (w 0x72e07a85cd057a 0x171c2d882950d1d 0x72c2e480f701fe 0x1c020e5c5cd01ea)))) (q (q (q (w 0x4a4114468f906e 0x5dc15948eb8256 0x6960d2818082ef 0x2012159c74b0d21) (w 0x138c39645418a82 0x15442d784ea8e5b 0x154602d874289d7 0x23a22d7c49710c1)) (q (w 0x105c0c947438956 0x77412882ee8327 0x94409a820890c3 0xa4c29b834a91d3) (w 0x63e260818e8697 0x1992260c2c5101d 0x232a407c243048e 0x42c2d848cb891e))) (q (q (w 0x2104310410b8b8e 0x23b61ff86ce9083 0xb7416b81bf04d9 0x1be1bc806e837f) (w 0x93414c884d0ecd 0x164a136c4ab03d6 0x178a426c04b00a2 0x17fa477c5dd07f6)) (q (w 0x1a52478c5fb07f6 0x215a479c69b07f6 0x150242bc751056a 0x9b40e948f5859e) (w 0xfa40d3816c84db 0xbf43c38181006e 0xfa623d81ef03da 0x20ec1f7817d0301))))))))) (q (q (q (q (q (q (q (q (w 0x20c423e84c5098e 0xafc282842b0782 0x131e45486d482fb 0x1b6437883ad0d69) (w 0x131e44684c68dab 0x13ce1c284f30125 0x1a1436e84c70d95 0x1bc6246884e898f)) (q (w 0x1b62418c48d0d69 0x17f43b8861f0532 0x35c0a182a1048e 0x1e44108849b0d2e) (w 0x35e203863b0996 0x19c41218831109d 0x1b74258883101ae 0x101e250888881af))) (q (q (w 0x1964376826d0da9 0x18ec05783ff0a5a 0x2a430a80fb012a 0x1f8435a848d00f6) (w 0x294055856903d6 0x19642b2869684db 0xa41368249048e 0x101c33881eb0936)) (q (w 0x2ac2b484b10c76 0x1a1436080d7014a 0x131a06bc4c70dba 0x177c06b822f109e) (w 0x9341ff865884db 0x35c136848f0ce2 0x35e2ef8685098e 0x1fca136c4a10e95)))) (q (q (q (w 0x15940e944c7885a 0x91c32c86970ad3 0x12d4258863b0492 0x17f62ef849f1062) (w 0x177c30ac49f1111 0x1a1406b85fd0ce2 0x177e3af839081af 0x2ea2fec087015d)) (q (w 0x1aca05dc47708f6 0x8c42e9461f87f6 0x8e4331463b8486 0x1d32342c63b0ba2) (w 0x8e433d46b5849e 0x11b442446c1848e 0x1acc1ff865288db 0x1b6620086b88dab))) (q (q (w 0x1aca36ec0a50c89 0x123c335475f87fe 0x7439e4791891a 0x163429980850166) (w 0x1432042c5850e1e 0x1f8623784e1097e 0x4fc1f3802502d9 0x1c8e15e87228fe7)) (q (w 0xc462568311098d 0xe44018801d05f5 0x7605780b30e7a 0xc60db81b90a75) (w 0xe3c0dbc4630969 0x1e217dc5850e1e 0x1e61c481f3014a 0x5642b181af0379))))) (q (q (q (q (w 0x941ae41bd82f2 0x4a409683f4804b 0x131e0ee88c086bb 0x1f1a2b1c4170b5d) (w 0x1eb22d7c4bf0a02 0x3c4254836506d2 0xa3c24c884086cb 0x1e3425a43698c42)) (q (w 0x2a4442478d8916 0xfec3eb86368f5b 0x148a096c12d0252 0x12b42cd45238152) (w 0x15bc38b85988f8f 0x12d420083fb0946 0x4b438bc2ff091a 0x91c22f47d78ae2))) (q (q (w 0xcd419c833d0fae 0x15cc2cc445f825a 0x20c624687a28faf 0xfd41f781ad0881) (w 0x17e02f82809077 0x11141fd883b0b35 0x4b419c82ff0606 0x1f1e27283fb0f8e)) (q (w 0x16642b785690029 0x1fc411c82490486 0xcd419e833908be 0x1f1c2c584a9025a) (w 0x15c409687170bae 0x5e4161829e88bf 0x8c196417984b2 0xf840cb834f0292)))) (q (q (q (w 0xec3de40238b56 0x5260f5824b0996 0x804234846b0f15 0x7ea100c4910a2e) (w 0x1b920fdc7410dda 0x7c40c0429f875a 0xbd40ae434f8c8a 0xbd61ef82ea82bb)) (q (w 0x5543a881f11125 0xe840624469849e 0x15a6147886e8a2f 0x102e2c6840b0b09) (w 0x14f436681b510a9 0x1bb441581830082 0x16342c285610a66 0xf0c1ea883f0c0e))) (q (q (w 0xeb408986710cce 0x12d423084ce8307 0xfdc1ee82fb0692 0x221fbc3ad0922) (w 0x1e1a187c7e7061e 0x206438d80150f2a 0xf7c43687ab095a 0x16ae46388e7092e)) (q (w 0xe6c1af834d0fdd 0xab6156875a8e2f 0x115c0cc81af0301 0x13238dc25908b2) (w 0xd4c012404d83b6 0x9609f83e307ce 0x1c0a3a8c3d50819 0xec441e86f908ce)))))) (q (q (q (q (q (w 0x1bea3adc4910be2 0x1df4110437b86f6 0x11843b44221839a 0x106443a46fb8ab6) (w 0x2a425883988ed3 0xdde1bb85aa8f17 0xb7c08f83230f15 0x8bc11c880f0cc6)) (q (w 0x16ac231837f096a 0xf742c2870f0722 0x17c42e8883d020e 0xe7433587910cda) (w 0x18841bb87ef076e 0xd3438b83a506da 0x2a408c80ec85bf 0xc8e191839881db))) (q (q (w 0xc8c05580a50679 0x104425883e5027e 0xe441828467099e 0x122c38b8621072a) (w 0x1c3c1a683bb073a 0xe941ee85850dda 0x19dc336866b06da 0x1440b9437785be)) (q (w 0x4fc026838103ba 0x1e419180ab067a 0xcec38b86210962 0xd341dd839d0742) (w 0x203c392822f05be 0x1ec2e882390cc6 0x8e4392866306ee 0xb7c33b848b096a)))) (q (q (q (w 0x17c07743778ba2 0x198c0ed82bd05da 0x188411782390e4a 0x3ec30384b50ba2) (w 0x4442dc81130cca 0xe841bb80f50ba2 0x1c5c19b834d0776 0x19b416f86770916)) (q (w 0x604167826280bf 0x10441f0879f08ea 0x133c21c83df04ca 0xbec376830509a6) (w 0xcf407d83dd0b0a 0x2ac05480a50c0e 0x19e433786630646 0x127c25084a30966))) (q (q (w 0x174402f849d08c2 0x1c5c1d2836d0c42 0x19ac33686770916 0xeec1ce83a1073e) (w 0x16b202fc2df069a 0xaa427440ef8a0a 0x141c3be83608223 0xb7c40787a285bf)) (q (w 0x223421786790ba2 0x1e442d586210e8a 0x17c0c787ee85f7 0xb7c1bd8459086a) (w 0x105c31085070442 0x238425a405f8b56 0x88617d866e831f 0x199411084a1031d))))) (q (q (q (q (w 0xb3202fc79100be 0xa9a110c4a90246 0x882153c5030952 0x87c1cc42cd8a06) (w 0x6b41fa42fb890e 0x1104256831307be 0x12a44094323887a 0xcf60f086c2866f)) (q (w 0xcde21883d3066d 0x110a1bbc1170a45 0xe0622984590a0a 0x8a21cac4a909dd) (w 0xe7625881f3014a 0x521cfc0511065 0x239a1cfc39f073a 0x5c43ac82e508d2))) (q (q (w 0x1b721cfc39f0096 0x7cc05f826308ee 0x4e400a88810302 0x5341408153027e) (w 0xca422c40bf8c42 0x89c404841b05d2 0x7cc25880a50c8a 0x2fc0b98051002a)) (q (w 0x54c0aa88e703ba 0x203c392822f073e 0x562e882390cc6 0x1c4205fc48b09a1) (w 0xaac1014263898a 0x44c415885505ba 0xaae0d784408407 0xf92194c3df1031)))) (q (q (q (w 0x8401581730896 0xe7e09d824d110e 0x6921d0c5a505ad 0x14520d2c259031a) (w 0xbe221ac0970136 0xbe61c98391068e 0xd1e25783170bc1 0x10e637084010cbd)) (q (w 0x14721c5c38b0eb9 0x8760f5820b043a 0x56445181af0459 0x15dc00941af895e) (w 0xf9c1f18353084e 0xfc3f68012887b 0x132417583f106c6 0x7ac1c484890dee))) (q (q (w 0x4424d84af07be 0x10f201fc17b02fe 0x87403987e5040a 0x96c264825d007e) (w 0xe24244825f0986 0x7ac1ef84af02f6 0x16a4207403f8936 0x11043a2417f8676)) (q (w 0x12240bf8013098a 0x66420d820f00ee 0x226c1f383e306a6 0x12bc0ac81810286) (w 0x4424d81eb07be 0x106c155417f807e 0x60410284f107c6 0x6bc11682290912))))))) (q (q (q (q (q (q (w 0x126c0f5807300ee 0xbac1b1803f0022 0x12bc1ef817f07e2 0xf8c0cc820e80ef) (w 0x6ba0bfc49b0286 0x1dc0bf8181014a 0x7ac1ef8011007e 0xac1a382fc807f)) (q (w 0xf7c0a1817f07ce 0x1de01f849b03d6 0x164a0bfc49b10bd 0x10b421341af88be) (w 0x83c1f18009050e 0xbf40158829061a 0x175a102c49b07be 0x1604248849f1116))) (q (q (w 0x15bc2c987ff082e 0x51c22f8571066a 0x151c10283e707c2 0xd740ac80770302) (w 0x12bc1fa889707de 0xd1c01f849b03d6 0x18fa01fc31307be 0x1e8c3714077825a)) (q (w 0x8761c38772840b 0x1cfa114c2490bc5 0x126c44083cb0286 0x9761f985d484b7) (w 0x6ba12fc0ab06ad 0x1642046c08b011a 0xfe2044c57f0112 0xa1e0ad84af0636)))) (q (q (q (w 0x40a12ac2550a31 0x7bc22f410380fe 0x81c24d81470416 0x123416c85cc828f) (w 0x82e15f86250946 0xaae09687d50c7d 0x14dc10584e50e65 0x128442386288417)) (q (w 0x173427282ab0c6e 0x184a16cc62f091a 0x4b437542eb807e 0xc3646d88cc825b) (w 0x130218dc5030e85 0x131c03b43358a0a 0xd7615d86b486af 0x23a21b1c4970ed9))) (q (q (w 0x2a439143f38516 0x103e258882e87f3 0xea212dc2bb04b5 0x141c1b043a98922) (w 0x64e24b819286c3 0x5f2216c07711e9 0xf5c1b2417d8956 0xf5e0d2871a86cb)) (q (w 0x222076c2bd01d9 0x100c12a408984f2 0x10f623b88d684ab 0xc20fdc49303f5) (w 0x4ac1f4403182ea 0xc601881208257 0x48630983fb0c2d 0x13540fd841110ed))))) (q (q (q (q (w 0x9c43768305071a 0x223c3c387ba82eb 0x7ee1ef817f027a 0x224a1c6c27d0ced) (w 0x5aa1f4c881049e 0x1da2220c1dd049e 0xb3c3fc44438612 0xb64167444b8956)) (q (w 0x240d742d98416 0x2e605e80b908a7 0x2f612588810449 0x11a624982790df9) (w 0x44223bc30b07cd 0x44608282a90742 0x237c3a688010301 0x124e055887c8743))) (q (q (w 0xe8611381f10741 0x4f4447873102d5 0x11d41d0449d84a2 0x1a2411b87a28743) (w 0x13141e884f88967 0x209c25986e48983 0x1b4435d848d07be 0x12ce21c865f07fe)) (q (w 0x12cc01f88cb0ced 0xf7c41386e5093e 0x197c21c83ff0da2 0x12ce24685b68873) (w 0x15b2263c1eb0c19 0x55442b44c9878e 0x135607d85d089a3 0xeee199833b0775)))) (q (q (q (w 0xe32036c05700d9 0x22a433c872500be 0x21ec0c88320871b 0x225c471813902d6) (w 0xc4c279432182aa 0x9140c185d089d3 0x20b40be866d0cca 0x22a4324838d0c42)) (q (w 0x17c33b87910cd6 0x13fa0c1c8a9118e 0x19da1c6c39907da 0x12340c743ed80be) (w 0x19ac0c1866f0942 0x5600a811e831f 0xf243f581d50511 0x1d541d686790972))) (q (q (w 0x192433b824f03ba 0x12841ff88e700be 0x1e4433581830cde 0x75626a818f0cca) (w 0x21a41ac814d0701 0x784392853f06fe 0x12d40c48349088a 0x1bb4269844711ce)) (q (w 0x119c1c184110e1e 0xf6c381875b0b0a 0x19bc25086670ce2 0x1dfc07a87910306) (w 0x17c41d783ed0ba2 0x199433581d5023a 0xdfc45f4189831e 0x239c0f0850509de)))))) (q (q (q (q (q (w 0x63c33281830c42 0x19e41e185b90962 0x218c0c443598792 0x19bc25085b906b2) (w 0x12d20c4c7910306 0x60c33784a1002a 0x18c0ea879101c2 0xdfc02440158312)) (q (w 0xe841fc404983c2 0x18e15e84b10152 0x239433a827d045e 0x19dc1ff86490c42) (w 0x181c0c1866f00be 0x17e0c78665002a 0xcd4260837b0fdd 0x77433c84ab0a0a))) (q (q (w 0xffc324805f11ce 0x19bc00a8607057a 0x19b40c786650306 0x5440f8662802b) (w 0x5600a86850cd6 0xa2202fc33b04c5 0xae40eb418390ba 0x62621887fd09f6)) (q (w 0x520c7c3cb0029 0xa3c00a41d5911e 0x5fe1ef817e84c7 0xae6251872d0a55) (w 0x233c0f980a50459 0x150219ac4af063a 0xc860aa88910642 0x17a1acc03f0029)))) (q (q (q (w 0xeb41c8405f879a 0xe0e04388a68703 0x40e23485450205 0x16721d0c1a902c1) (w 0xd2442543ed86aa 0x10c611885728693 0x178c11c86e90d71 0xe6c1f644478946)) (q (w 0x12fc15388110442 0x1dc16988210e02 0x117427582168443 0x128c43982af0792) (w 0xc3204ec09d0472 0x1fdc24e4217807e 0x1dc10b839b83a6 0x161c026811e842f))) (q (q (w 0x85c00a404d8276 0x88209dc4470d0e 0x1df41028217892e 0x56603b862702b2) (w 0x1c3c1c084631111 0x4742e185790a5a 0x123c04380890bfe 0x1b8435c86350cba)) (q (w 0x1a1c2f1830d02b2 0x18d424786c5088e 0x118c385411d8276 0x1b3a110c77902b3) (w 0x140528747080e 0x1b3a1f6c24f00ee 0x93c44484a109a2 0x4742f183ed109a))))) (q (q (q (q (w 0x47622386870276 0x167c0aa81650cb9 0x14cc29283850166 0x1c0c2be80950786) (w 0x21c1d68381115e 0x128436783130d72 0x1b84444846508c6 0x90c24784470d0e)) (q (w 0x85a0b2c6c501f6 0x90c2478205052a 0xfb61e48220870b 0x90c1f644679046) (w 0x1dc3be821687db 0x85c0d6861a842f 0x214c03b86a10cba 0x1b8c34382bf0962))) (q (q (w 0xe142ff846707da 0x1334121844705a6 0x47436281650d72 0xc3208ec13b0bc6) (w 0x4ee15e8227095e 0x142406183d50719 0xe0c13282f11016 0x11ec15e82230dc2)) (q (w 0x1b1409d84870902 0x5943dc820482cb 0x56c4764165891a 0x4ec0f5801502ca) (w 0x8a415e82230bc6 0x1b8209dc6b90cba 0x540f281030f72 0xc32081c4cb0e1a)))) (q (q (q (w 0x127c44480150fca 0x170c02281030dc6 0x8a409d851b0236 0x178c15e82d30cba) (w 0x541e581d2808b 0xd74343888900ee 0x88c0aa86cf0942 0x1143438617057a)) (q (w 0x2a434386170bc6 0x1dd2022c6170d0e 0x1c3c44486b908c6 0x1fc2e185790a5a) (w 0x1fe169851b0236 0x11cc18480230f01 0xe642ce8839075a 0x18f41ef86b90dc2))) (q (q (w 0xc4c3dc83d506ca 0x1e8c36784610dc6 0x123c32e83ff1112 0x12c405485e3002a) (w 0x19742f1807f057a 0x8bc1258015049e 0x1b1408e8617008a 0x6ba011c4470d0e)) (q (w 0x1e32022c0ab014a 0x1dfc3bb407f8822 0xffc2cd4103802a 0x4ee1278356823b) (w 0x222423284610e11 0x77406441658486 0x924158806701c2 0x68429c827d0aaa)))))))) (q (q (q (q (q (q (q (w 0x9ec13584110542 0xa24214840504ca 0xb4c38384210df2 0x31c25c848b093e) (w 0x13417640c7820e 0x1aac28780a50c06 0x13612581eb083e 0x1052064c13b0735)) (q (w 0x3861a183750ace 0x3240e2c88b0389 0x92c1098023018e 0x122c24f84e5002a) (w 0x127c27281c4818f 0xc941cc41c58916 0x22041c480a50ea6 0xa342c3804d0c06))) (q (q (w 0x92c2f484b1083e 0x4ec35583c303d6 0x8c1e481c503ba 0xa3408c87de809b) (w 0xa240d08254838b 0x3ec3f587070df2 0x32400a41a18972 0x18141ff82ea8193)) (q (w 0x2ec32d41e5802a 0xa340e281cd03ae 0xffc2f740bb857a 0x126c2f680bb0bf6) (w 0x79400a824b007e 0x31c02681a10192 0x127c00a802305a6 0x74c36a404d8916)))) (q (q (q (w 0xec42fb828d007e 0x13600a804d075a 0x134321839b0871 0xe6c452404d802a) (w 0x2ee00a85cd007e 0x2ea063c25b1005 0x1ed4421404d809a 0x7ac12585650796)) (q (w 0x294315889d0c66 0x92c44080bd0076 0x1d3a05dc63303d6 0x3260f5824b00e6) (w 0x18ac01d825b0449 0x227431981eb0496 0x92c05d828b0192 0xe6c421403b83d6))) (q (q (w 0x12bc00a86330177 0x2ea01dc0150076 0x18cc0638633095e 0xee00a804d0076) (w 0xbbc43083c10185 0x47c1bf8456809b 0x188c40b84cb01d6 0x75c146824b0a0a)) (q (w 0x4a41e581ad04fe 0x22043da814d11ba 0x7ac12581290796 0x12c405e40bb8516) (w 0xa2c05d87bd0c8e 0x237205dc1eb0496 0xfe01f86470736 0x5243de86df0099))))) (q (q (q (q (w 0xfc25582bf0a0a 0x92c011803b0176 0xd8201dc01503d6 0xec1b4803f851e) (w 0xee01180150496 0x13601182bb05bd 0x13405dc13b024d 0x30e1b08022809b)) (q (w 0x31e0fb810303f1 0x18d406385b31085 0xc2c35b812f114a 0x103c24980a50606) (w 0x12141bf822d012a 0xb40d1845908f2 0x7dc24b84170326 0x99402685070076))) (q (q (w 0x1df40e682950526 0x47a016c0230186 0x1a840a6886900c6 0xa543be802d049e) (w 0x2ec01185070186 0xf8c0cc88d8805b 0x99c0f4404d8dde 0x2ee1c5801280c7)) (q (w 0x178c37087db0d71 0x31e28b80dc8187 0xf2415780f70511 0x6440c540c9894a) (w 0x4c007845281d7 0x10dc1e987628207 0x4a627683da824f 0x4ee1db83b90205)))) (q (q (q (w 0x22dc05dc1f50175 0x64e11588068317 0xc4440084190315 0x8cc088418b87be) (w 0x66614680148223 0xe941d7885908dd 0x194c25188c88343 0x62628281888347)) (q (w 0xb141ea80a30a25 0x108c0d040a38232 0x140c1e6880d0ca6 0x197a0d0c31b0db6) (w 0x68632581a110ce 0xe2418082870619 0xf4c1cc81890906 0x12ac30e880d061e))) (q (q (w 0x56c42786568313 0xafc03384870d32 0x118c464415b8916 0x181404380fb0e06) (w 0xe641e183d50b9e 0x122c255831502b6 0x167a0adc4cb002a 0x15f4292830910ee)) (q (w 0x12d423284630702 0x716043848b00ce 0x62426283cd0181 0x21c3c68411038a) (w 0x540ad856f0b9e 0x30632980670996 0x30606080ab10d5 0x122c04381b70f39)))))) (q (q (q (q (q (w 0x92c0a3418981f6 0x5401d828d03c6 0xcc41b7865c836f 0xf1c1e2817d0b0a) (w 0xe0438186570e1e 0x12d428884630942 0x62407d809b012e 0x1964033864f010e)) (q (w 0x2e204bc48b0c3a 0x3b42068365038a 0x104408c83d50152 0x21c04b878d0c0a) (w 0xc00b81b70b9e 0x187403386530182 0x68432582bf0956 0x2e41aa81c48007))) (q (q (w 0xeec2e7815b002a 0x3b420686ab0ca6 0x12ac30e83d50152 0x5f432e4017899a) (w 0xf7425084490cae 0x21c042878d096a 0x122c30e8067012e 0x5240db408581f6)) (q (w 0x173c3298085002a 0x192c00180170c0a 0x22ac40640038342 0x12fc18d86db079a) (w 0x192c001865f0a06 0x207411080148007 0x140c03383550ca6 0x194a00bc7b90c0a)))) (q (q (q (w 0x5c38280150442 0xf0c1e68605101a 0x19c18d86db0f72 0x1e342248192802f) (w 0x2162e780670b96 0xea04bc1070b9d 0x143c04a8653010a 0x197c15f8165002a)) (q (w 0x173c2f78097002e 0xe0d0864b0006 0xa00bc0290029 0xe32a86610346) (w 0x194a014c7cb0029 0xe00180671062 0x13da042c7290029 0x148204bc43310ca))) (q (q (w 0x33c07840b984e2 0x7bc00a40c181e6 0xfe01f8014819f 0x27c04c80190001) (w 0x6fc05780b3019a 0x4142b085330a6a 0x15f42d187848003 0x38c0bb40198922)) (q (w 0xb5c3ee81b904ae 0x158420980010ad6 0x41429a80cb0a66 0x14d4066400184ea) (w 0x5204cc3b50032 0x4d400a409f852e 0x38e1048014819b 0x52076c20d0029))))) (q (q (q (q (w 0x84400a40f18282 0x5061458014826b 0x520a4c20f0029 0x161c00a415b840e) (w 0x22e045801482fb 0x520c4c4990029 0x94400a41938936 0x68e12680148343)) (q (w 0x520dbc1eb0029 0xa1400a41b983da 0x4f609e8014837f 0x94a0a1c1430029) (w 0xa6c00a41c583ee 0x79614c801483c7 0x520f4c7710029 0x1efc00a41eb8de6))) (q (q (w 0x7be328801483db 0x520fac7670029 0x1f3c00a41f98fc6 0x81e3e98014840b) (w 0x52104c6a90029 0x160c00a420d8c46 0x39e0738014841f 0x52108c8870029)) (q (w 0x7dc04842179106 0x8a632080148123 0x20f2115c4090029 0x1ea400a422d83ee) (w 0x92e43880148467 0x52126c2cb0029 0x1cec00a41d383a6 0x94e141801484a3)))) (q (q (q (w 0x5212ac1f7101d 0x1e9c00a4257889e 0x9ae1f9801484cf 0x52095c12b0029) (w 0xe7c00a42758ad2 0x96e12d801484f7 0x520fdc1fb0029 0x51c00a408d811a)) (q (w 0x2f605e8014828f 0x5213fc4c70029 0x5fc00a4283893a 0x3ae0fb80ea802b) (w 0x5fe1c9846b0b3d 0x4c20fbc3df08ed 0x18c404940838106 0x10dc3a4847d0906))) (q (q (w 0x4c618c83d30b52 0x6fe0dc81bf0291 0x5761ef84a702b9 0xf8a142c0230d35) (w 0xd82143c3df0326 0x13d2145c2630c5e 0xa3625484c5079a 0x1ae2147c23904f9)) (q (w 0xc8c3a2429387f6 0xa4406380de852b 0x1c3c2ef40c782f6 0xea20bdc4950e82) (w 0xbba148c32f1096 0x11420e6c505039a 0x116a14bc597034a 0xeb405c827102ea))))))) (q (q (q (q (q (q (w 0x5d639a86888173 0xf9214cc24900cd 0x97214dc41b0286 0x1ec10b425d8532) (w 0x2b605880ad045e 0x522058c2cf09ed 0x1e8c33042b18286 0x194c03386f0858b)) (q (w 0xd642b9864a8597 0x194c1d680670476 0x20342d482c48477 0x173c11d865f06c6) (w 0x194c24683df00ce 0x195c00186550c9a 0x125c0c2423b8596 0x57410f84fd0912))) (q (q (w 0x19841e684c50c7a 0xc4c11d83870f46 0x123400184ad0c4e 0x19c165865707be) (w 0x125c24440038ca6 0xc14097817e80cf 0x57604383e107c6 0x62018c0310405)) (q (w 0x2941cc40018002 0x720bfc4b10712 0x52200ec73d0682 0x8b42ec418580f6) (w 0x108c08142038ef6 0x60419588088207 0x4f412c81a502e6 0x6dc11385cd03a6)))) (q (q (q (w 0x97411e84b103f2 0x7e62ea822f10a2 0x214411e81d304b9 0xcc0b7421f8baa) (w 0x1ac2e4403382a6 0x179405f80a90b46 0x16c435b85e70212 0x11340d981df0162)) (q (w 0xf940b9847d0822 0x8440483e710b6 0x175c119827b0056 0x84409e80730066) (w 0x7e410f82650326 0x974428822f0b9a 0x23ba015c5d5047a 0x8f4015803386b2))) (q (q (w 0xf8a035c5d510a2 0xba423e80df032a 0x109424b846f09c2 0x4e41ef815e8163) (w 0xe241ce819d0912 0x31406a800b03e6 0x2014477400b8962 0x60c09486350852)) (q (w 0x37402b85b101fe 0xba4283849f0016 0xa8426b82e305ce 0xafc2f385db0792) (w 0x125c46a825b0b92 0x1df405883a5084a 0xaf415a88810576 0x364026400b8b9a))))) (q (q (q (q (w 0xff422a85e2809b 0xe642ee835f06ce 0xce401e80ab04be 0x67409c81450006) (w 0x13406382e105ca 0x12c4058852700f2 0x120423f8471057a 0x2204212800b09b6)) (q (w 0xaec2e6877d092e 0x13611787a2807b 0x1cdc02680eb05ed 0x2c238803d01a6) (w 0x179c15d877d0162 0x22042128497057e 0x173412d85d9092a 0xebc07b86f48017))) (q (q (w 0x125400585c7045a 0x176c1e482a10bb2 0xaf42e482bf0bce 0x2312005c5cd04b6) (w 0x231201ec47d1032 0x138406d819d0272 0x1df41738507007a 0x220421284970576)) (q (w 0x72a01ec00b0b9a 0x176c24f8289009a 0x17641d284b7092a 0xa8401e84dd09b6) (w 0x176c1e482bb0efa 0xaf42e482bf0bce 0x2204212849704b6 0x96c00580910b9a)))) (q (q (q (w 0x15c2d8400b8b9a 0x4e407f8281033a 0x18b431a82890b8e 0x75c20d849f1062) (w 0xeb41e484b90b9a 0x1504477403d8bb2 0xf42ec88310c6a 0x172400585e504b6)) (q (w 0x220415f85e7057a 0xa8415d82b50b9a 0x1ac160400b8bb6 0xa01ec49f0016) (w 0xf7c38e407983a6 0x111420083fb11de 0xcac0b940918426 0x864195816c8163))) (q (q (w 0x72409c88090162 0xb3c164888d114a 0x178c01e85e70b9a 0x1ec03f403d8122) (w 0xc2c027805507ca 0x130c3c485d6809f 0xca424b878710da 0xc74256862707be)) (q (w 0x1fe1d6878c80ab 0x18ec017807b0bb6 0x94c02884110336 0x4e40aa830b1176) (w 0x17641ef88190bca 0x33c135402f8c4e 0x12d42a5806b0326 0x142417940918946)))))) (q (q (q (q (q (w 0x175a051c1190146 0x5540ab85d30122 0x1794245802f0c4e 0x19a017c3df1032) (w 0xf421685e5087a 0x17341ef8389066a 0x5542578005005e 0x19e2a985d303e6)) (q (w 0x12b40c58055084d 0x4f4125828706a6 0xbc2e680670326 0x7cc005889080ab) (w 0x9d4071406782aa 0xa1c09581fb06a6 0x18ec0c9813d0496 0x154117806b00ce))) (q (q (w 0x1601783df000a 0x1560ea87870505 0x7c42eb87310fe5 0x2c1f4803708da) (w 0x18ec257815509a2 0xf7c117806b00aa 0xbe002802f0b9a 0x154a01bc49710d9)) (q (w 0x189c0aa85d3005e 0x1418e85d6805f 0x161ef802f04a6 0x94a017c8450cfd) (w 0x22a433f405587be 0x92c12a83ad0ae6 0x1c643444067800a 0x19c1ef88890946)))) (q (q (q (w 0x19e18580050496 0x110419084750049 0x1c1ef8155049e 0x128c4444025827e) (w 0x19c012802f000a 0x9601b83df04a6 0x21c3c684111175 0x1a2433f8025000a)) (q (w 0x22a431d88a9006e 0x118c3e640058e6a 0x152012c48d08c2 0xcec1de4005800a) (w 0x5cc00140378666 0x19e25188d080ab 0x19fa048c13d0005 0x2c623184a30722))) (q (q (w 0xa05fc16f0005 0x1e3c26f40c58eb2 0x11f407740c78622 0x31a06ac3d30b52) (w 0xf04282842b051a 0x5340f540c78c66 0x68c0db86df044a 0x28407385d681b3)) (q (w 0x2860db870d014e 0x43405081a31149 0x210a050c5db0ec2 0x12ac30882d10456) (w 0x29e05080f90226 0x210c0d180d902f9 0x17e430888a105a2 0x3e408280a70956))))) (q (q (q (q (w 0x176a050c0a10226 0x29e3b0861101f2 0x234c2ed40d98152 0xd6405040db821a) (w 0x16c408985be81bb 0x43c08a85da81bf 0x76428681ee81d7 0x175c01e80690bca)) (q (w 0x20c43584069836e 0x1a408982470d92 0x4d416380f100ae 0x12c4054820911d6) (w 0x29c06e80f505a6 0x1a606d80eb01be 0x1764246804d0bcd 0x210a026c06901ba))) (q (q (w 0x68c026811306b2 0x2ec2cc404d80d2 0x1f441b185a91186 0x129c24b83df0652) (w 0x1a631286e70f82 0x1a2053c4bf0e55 0x1637387c1000a 0xa6412383570ae9)) (q (w 0x37625a8069845e 0x15c42e680691061 0x128406e406985fa 0x20a43ec85810916) (w 0x173409681af0606 0x612034c2fd00d2 0x1c3c22d873d04ca 0x128409640dd875a)))) (q (q (q (w 0xc0c38940df893e 0x3ae2c081af00d2 0x122077c47b05f5 0x12a402f40498236) (w 0x3c6253812680bf 0xa9a07bc2c30399 0x6dc05e40f9897e 0x4162488380817b)) (q (w 0x20a084c8eb069d 0x100c2c74083847e 0x43e2808296821b 0xa08ac1cf0005) (w 0x4dc001412783a2 0x33606680028253 0xa095c1c70005 0x774001412d83b6))) (q (q (w 0x4de1278002826b 0xa09ec1a10005 0x14c001414582d2 0x12e025800280a7) (w 0xa0b4c1a30005 0x53c001414d829a 0x5460a88002829f 0xa0abc1570005)) (q (w 0x4e4001415582aa 0x4fe09f80028273 0xa028c0510005 0x5ac001415382a6) (w 0xe0b8800282d7 0x7120afc16302bd 0xe9c351416382c6 0x64c04883e682db)))))))))) (q (q (q (q (w 0x5c6124824302df 0x162c339884f0b35 0x122c0b885711062 0x3ac0d780690606) (w 0xfd20b8c5d705fe 0xec2cc417382aa 0x91c12182390aea 0x12bc0b9417d88be)) (q (w 0x5c406f888882e7 0xbfc1f740df8bae 0xc0c0d7842b0556 0x4dc11141718b16) (w 0xa020c2c2bd02aa 0x88c176818b829a 0x4dc05482bd0eae 0x129c0b841958426))) (q (q (w 0x5f60be85d682e3 0x37c181806902dd 0x1a41ac811c80d3 0x3ac0be87d701be) (w 0x3ae0b8858a80d3 0x1a41ce888902d1 0x1b4425080510bca 0x4dc062411d8c4e)) (q (w 0x5a404880be818b 0xffc08e85e506e2 0x1aec31386d10942 0x86c09480be823b) (w 0x5c602884e905b2 0xbba0bec31f0731 0x14042a8419b827a 0x55409b87bc8343)))) (q (q (q (w 0x6be09f816a8347 0x7160a980ab0445 0x24e18b81570125 0x85a0e3c3590fd1) (w 0x1cd434041c98122 0x7360aa82f48397 0x69611281a502d5 0x1b2434980c70d7d)) (q (w 0xe5c19641cf8d8a 0x74e254834a83a3 0x2f20eac4a90ea1 0x2f60a0818f029a) (w 0x13640fa834d012d 0x62425f841d014e 0x22cc0a281d0812f 0x22d41a8834d06f6))) (w 0x283 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,94295812902629903496966124913933173801009866986430484),(1,828759099600601128),(2,9408979020251206000694),(4,119860593524869),(5,106115691372568),(7,119860593524871),(9,119860593524883),(10,132506654711860),(11,9002857885867223064628),(12,15938549880221713530900),(14,3791507819277113487246078210981318770871705620),(17,16107708528),(18,4612222006162847604804),(19,66800826099900788803485832),(20,846777896021688341),(21,132504036515864),(22,139101174423664),(23,1135007168165814326),(24,1961687838644820449341805604379008460526850393944298348569),(25,131953676681240),(27,14832754844),(29,106115153920052),(30,105015642398744),(31,1139543209829220404),(32,8052809884763821860513723162288153),(33,84627943571740694122012677),(34,131953677492356),(35,19948751844240868136501252),(36,1085473623739867271),(37,9195020328),(38,100609676443681),(39,406091788574179433213881655352),(40,9195003944),(41,9731907624),(42,828759099466383400),(45,77078356138405333248000157),(47,1153061708447400155),(49,93090424349585392206782489),(51,7785078825),(52,9798992004),(53,12885368856),(54,72845455256526777952116878),(55,7637744768021773295752),(56,7674638256169058181253),(59,1966243),(60,103366374359080),(62,84627943571735746252578835),(63,4612172460519162576916),(64,1035913683047981077),(65,93091567993669817861349381),(66,833201118925619224),(68,562996686424023069),(69,86321663205428),(70,1080950232232017972),(72,11073388584),(73,130857386958888),(75,633902378470275652668515172404),(76,37782068079683264107937804),(78,572010482681241625),(79,103915459944500),(80,9408875406115842981921),(81,5111761489676759335294023853383827),(83,9445881522748867059900),(86,693301736406826584179472515080),(88,12544605690683403763732),(92,126035128817739416312676405),(93,74357940935334443680751763),(94,74356059200793091890380840),(95,828753601908244520),(96,67102393467518591308046478),(97,9298239938639344181301),(98,8892199938872541511720),(99,1148550411634352224),(100,38387896215218206508572701),(102,95118829191208),(103,12013690932),(106,1148550411634467009),(107,876598),(108,100615447912481),(109,10469515297),(110,8458368973265167900270615006314548),(111,80273342496821),(112,4132561609405778722832),(113,9002857885867223318580),(115,828760198508224564),(117,1040411787265081470),(118,9002839868169239298100),(119,999907981209788583),(120,1153061709319823567),(123,9408924951217557668015),(124,1148557008100139170),(126,11806208971939372064785),(129,1139542663026655438),(130,12544348973407935283220),(132,74356059178275094559817878),(133,702640713216827416),(134,4132561606655657492524),(135,631425893670518148126872150178),(136,314473646274561299195126587417),(138,106114751766568),(142,1135007722552475772),(144,131956831666206),(145,1148557006153965730),(146,1148557009375518910),(147,97318390079528),(148,95118829854760),(149,106114751782952),(150,106114751537192),(152,140203236384951),(153,51181200588545263619611380445050208260),(154,132504104607784),(155,106115288719400),(156,11611185192),(157,1139542661952815261),(158,106115287646248),(159,11074052136),(160,9445818455859865550888),(161,11611185204),(163,6936804515419081547828),(164,9002857882567748780084),(166,100617059360808),(167,96218475716648),(168,127005338427432),(169,100616522227752),(170,127005875298344),(171,127004801294376),(172,5570494517),(173,846777896022474804),(174,56498437407202923445975998693886042137),(175,1035923583015108649),(176,1035927981531652230),(177,105565531840553),(178,563003283292266521),(180,101717106917416),(181,828759099600830504),(182,12987070831177366765599),(183,124257967702056),(184,77077544256482808983232552),(185,1040455772025577512),(186,138550679928885),(187,311992928758686608703401328670),(188,9408974489714014150812),(189,126033911278573611454472212),(190,1108007568218300566),(191,122059079737491),(192,102266259734690),(193,314472436869256960631353311264),(194,8523265057397880832040),(196,16980549684),(197,58337644489916271792726056),(199,869298643609600052),(201,2007092),(202,58337423097458341394489384),(204,106115556941876),(205,77378373754336014173110312),(208,77078356138414129341022365),(209,9408879915220948369448),(210,4989940759450500810370859561926696),(215,828759099600576552),(216,131957436235919),(219,12282388532),(220,12550823988),(222,1040432681274695830),(223,9002853371271070253108),(225,34155733486830477845659665),(226,855785096552177704),(227,100611756818473),(228,828762946682650664),(229,12214599733),(230,127006882062376),(231,567515132545728576),(233,9408979020801700765858),(234,9408924951215812632733),(241,139100905775156),(242,139100905906228),(243,93696104730989123407880230),(244,9002857885867558862900),(245,851275997957562420),(246,846777894210412596),(250,1139514621251829812),(251,134155922079877),(256,37782326446705681499455508),(257,10469416981),(258,1022420481855488052),(259,1022418281489924148),(260,87421711704116),(261,140200686117036),(262,77077913200372031916605492),(263,1148519072331456564),(266,1139514621251829917),(270,9335160520960953245874),(272,29319919496377373091422237),(273,855785096552431766),(276,604171565473927946511527084056),(281,671110015247155224),(294,77075441242078467832651828),(296,9002857885865813893172),(297,15167692852),(299,1148557009374953524),(304,311992929939422357805041467422),(305,139101174472756),(307,77380587498725151291490356),(310,6912745525),(318,8523849784),(319,828762947891413044),(320,869298643609600157),(322,16107044928),(325,1139543209828581428),(326,140754603065563),(327,69827377422361),(328,940872212921232512895949307908),(329,16106971220),(330,139654084747470),(333,132504305901620),(335,9372080965826292457557),(337,9335047910077265846336),(342,2576175539735826751410799204630559),(344,9002857882568352759860),(345,105561035800629),(347,869299742987010207),(348,1265545583910117398),(352,8389574712),(355,860288145685758111),(358,1148557007093506210),(359,1148522920622260386),(362,15347983837391013478448),(364,140200551833772),(380,841834288699143209873863393284),(387,161083554308100),(391,119860459266210),(392,16175128783),(411,140204713058511),(414,77380144655278989489971345),(415,9445872508950931800237),(419,127008761110663),(420,504463086280081412),(428,15503646772),(433,16980394189),(437,8781650092015765151889),(443,67102135271651103913255057),(445,140753663271088),(449,37782510914146418796437529),(458,9408924967160811716770),(462,101167352037523),(464,1035932929870848134),(465,139102919057565),(473,15385147574503101579341),(479,12986944728738130567197),(491,9445818447611515347106),(492,1531292599292960835),(498,15839297700),(507,940937193163679166728839299104),(508,869295895434641567),(515,6912647193),(517,106691282632183030533759005),(528,309521886338924840862301519904),(531,1135039063399170220),(536,8389058613),(538,14647012049144898576388),(543,633902378470275652120437309614),(545,134156593717453),(549,77380661380303427321823394),(601,64876890824759),(605,869264005636980760),(606,14020088509750529499195),(612,980480551227337207140613373983),(625,3383607),(627,240186060320566859056284057629),(655,15385107025613780828180),(656,37782326446705681700921364),(658,3547445),(660,9445881516150320775343),(663,3449113),(664,3514649),(665,3547417),(666,3547421),(669,277330608654923736974124138512),(670,1783483730447679532),(673,7785087031),(675,9076897086833690108082),(678,38388006895682650443800607),(679,3137847),(683,1148550411634589846),(688,3547457),(689,139104396042404),(697,8389066807),(700,84628386293598462681448465),(701,17047142519),(708,3514721),(714,35062427820024499074736153),(719,93090424309049696622772249),(720,77378373727307818400473245),(723,3514709),(724,140203236540623),(727,140204713058492),(730,114852565098911131373150253),(757,14093884489946423025695),(766,84627943571747291191779350),(778,8523259929),(781,135256037703721),(783,15435964500),(787,1892518),(796,864774145878442014),(797,12214280245),(820,77075810226508334890238102),(830,1153060609002700976),(839,77078356151939224357576866),(851,1144046262788145329),(854,1153061709319749822),(855,869299739899117598),(864,105565330546713),(870,14610298723676822274079),(875,1148557009375445188),(876,16106815529),(883,131956831862838),(884,7919542328),(886,3416445),(888,6912909368),(893,11843372710703680684092),(895,130300450308180),(897,287231409033736142291944603668),(901,7919304757),(903,3416405),(906,833201119059836952),(911,8486204891529061244949),(912,2352920464969264934159934936055828),(915,1134960438653132824),(919,1396151622773956646),(922,450613),(924,17047535735),(926,1531274456545656852),(928,3416373),(930,1949927),(933,7919378485),(943,15435726889),(946,4686035998005518393373),(949,309521886338924839761984585760),(951,76473634987712128386293907),(954,12544222866021097578525),(960,604183049531168873905681768468),(961,12544339976654510792724),(967,1153054011731583152),(969,14020088509750529646652),(971,139103388934308),(972,864776896871931929),(973,2793753),(976,9408965508355497320607),(977,8523776056),(978,819740899793092629),(982,1148518522240155807),(983,93090424349583742737989661),(984,77078355922229802355146912),(985,626473225859519980254772060317),(987,15435374616),(988,140204712665247),(993,2064501),(994,106390084249006641368277023),(996,138554573111420),(1004,139104396001444),(1005,4612122914324849532953),(1006,84627205701971148200394772),(1008,76473561182726933267873980),(1012,15435825193),(1013,314474553190431071832119705631),(1018,5760432127447098322723087904333844),(1021,9298194926832661831741),(1022,1153061708514320560),(1027,12987070831176964505632),(1034,1148557009375445182),(1037,1153061709319430303),(1041,1157494381789184064),(1042,5704704025),(1045,96718677547955176494858271),(1048,8523522104),(1050,819701865049923605),(1051,9408979015304142626978),(1055,12987070831177568526368),(1059,64878971199513),(1063,7785472056),(1064,12214345785),(1066,96717644530288698027540505),(1084,96717644530288698296041501),(1087,140204713058524),(1092,7919280153),(1094,17114734823),(1096,8523251547150365376678),(1098,38388006945224996063715360),(1100,9076883578784056729766),(1103,63778587156505),(1109,1153060609606656157),(1110,58337681405931764137042065),(1111,2535541386516779351824868166516756),(1112,102762974694719630111481861),(1113,16174915748),(1116,42374213577184149730500987348122329238),(1118,12987016787981905371153),(1128,64878971117609),(1130,9335151509363181977757),(1142,131956831289385),(1143,16108011544),(1144,131956831649820),(1145,131956831944768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611882,get4 s2611882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1ab436b832707ad 0x10ac34a83ff0282 0x12a40e982a3021e 0x16bc20b887f066e) (w 0x506066820a821f 0x31602581530189 0x2262049c42b0125 0xcfc225414582a2)) (q (w 0x74e04883e483a3 0x4c007800900d1 0x1c00680de8013 0x49c0ce400f8022) (w 0xf8a009c13900ae 0x15e24b84250272 0x37e0c8819700a9 0x22e2066c0cd03d1))) (q (q (w 0x49e25583d505a2 0x9fa0c8c24300d5 0x2ae0b481530156 0x6240b481e50199) (w 0x54e123806a819b 0x17720cbc169041d 0x1f6c0ebc74b0942 0x5a404681c883b3)) (q (w 0x8f442741db8156 0x776247867b0d06 0x10d402380fd0a79 0x4ca023c07d0136) (w 0xe4c1d5801f060e 0x6c023401f8722 0x158429985fd0166 0x7f40c3801f0afa)))) (q (q (q (w 0x222423284630b3e 0x44c24783fb0d4a 0x1b3a00dc063010e 0xbe200dc01b04da) (w 0x222404d84631162 0x169c2fe80b300fa 0x123c00d85490a62 0x40a00dc0870226)) (q (w 0x3443d987e10876 0x1e8424b83a301a6 0x7200fc4bf07aa 0x5ec1ad857d0a5a) (w 0xefc06583dd0a6a 0x23c4205826f075e 0x6c407980b5003e 0xb4405481270f42))) (q (q (w 0x12fc00d812107aa 0x44c04387db0f92 0x644007848f11de 0xf341db81d08037) (w 0xcdc0d0805b0012 0x1b442fd801d8a02 0x1284023c7af003f 0x16e007874b08ca)) (q (w 0x118c2508775003d 0x3c2a485a71112 0x6c0eb87db00b6 0x6e0ee80d70322) (w 0x123c00d884f0d29 0x9b4349401b8322 0x6e39a801b0d7e 0xaca00fc2930d65))))) (q (q (q (q (w 0x6e00d86b30942 0x7d2009c4250025 0x1141128017029a 0x5a4066866905b2) (w 0x5e0c484a9036e 0x372018c35b0061 0x5340f54045860a 0x6dc0488079034a)) (q (w 0x37c213405b82d2 0x5bc1f183090656 0x1b9a031c1930122 0x111424681db0a86) (w 0x1f243fd800080fb 0xebc41286e7002e 0x54c03e88f10102 0x1afc36586a511de))) (q (q (w 0x11141fd807711e6 0x6246801b09ca 0x1234015884f0bb9 0x227c367402b91de) (w 0x1b4203ec48d11e6 0x26e123848d109e 0x91c246884f0d05 0x2ce123809b0ae6)) (q (w 0x2ca05ac2470de1 0x1f4254825700b6 0x336015801b0002 0x44003800d00d1) (w 0x364128688800f 0x14d443c87f50fb9 0xeb400c85610a66 0x17ec3fd80810c26)))) (q (q (q (w 0x65c04d80b50d7e 0x91c06680db0166 0x4015807d04ae 0x15ca008c01b000e) (w 0x41204dc67b0d82 0xeb438786ed0f26 0x14ec03280ac8167 0x201c1e380e5068a)) (q (w 0x2dc0598585107e 0x6429985350196 0x1e64132807b0132 0x1e40e4860b0bea) (w 0x26c0cb816900b6 0x1a4c34e83ad0122 0x95c008868d0d2e 0x6c000802b00fa))) (q (q (w 0x62548007091a 0x7a008c1530969 0x4434840198002 0x95c3e186b30942) (w 0x400d862f0032 0x463e184b48003 0x13dc09581ad0005 0x140c25f8123087e)) (q (w 0xfec011401980ee 0x1cd4341401b8002 0x22ac004401b8036 0x140c25f82cd00be) (w 0xf34004401f80ee 0x16e09688ac8057 0x14c02d818b0005 0x47a001c137025a)))))) (q (q (q (q (q (w 0x1ee43d8801900a6 0x6609b84ab00ee 0x1c2c2c284630a3d 0x1f242e083ad117a) (w 0x123403b801f0006 0x90c01183fb057e 0x1f2200fc8ef010e 0x7c00c88f10112)) (q (w 0xfec47786bf0486 0x6600d80010046 0x6e096805300a9 0x7e25084a30d05) (w 0x17e373882511dd 0x1dc02f80bd00f1 0x187c25480010032 0xf9200cc0010046))) (q (q (w 0x4e420d80550656 0xdec00483cd072a 0x17e28281350ffa 0x582032c7350ba5) (w 0x1de02a816b0096 0x19203ec13501ee 0x17a04cc01f1112 0x26400c8137001e)) (q (w 0x50403e400f8002 0x4f428281350336 0x47a02fc4450076 0x115c004837f07a2) (w 0x5e421985290f1e 0x14143fe820d031e 0x4f402f819904c6 0x400c800f026a)))) (q (q (q (w 0x1cd43434001800e 0x3ac09f81f6801f 0x240c083870ede 0xf7c1b1849700ae) (w 0x66313815102ae 0x640ba87db0395 0x13941ef85a900ca 0x554313405f894e)) (q (w 0x19ea02fc05f00fb 0x1c02f807d0e6a 0x4ec1de405f8002 0x3e434780a7079a) (w 0x3c40038837092e 0x5cc34440998a06 0x5ca04dc3df0132 0x26a053c1a3090a))) (q (q (w 0x1cd4000805f0626 0x182405180ea8137 0x3ec096804f0d5e 0x22f41ee812f0b76) (w 0x1c3c292858503fe 0x119405884490afa 0x99431381570e16 0x174c2f9807f0a42)) (q (w 0x8c24684e5106a 0x29c31d8089099a 0xeb4000805f0626 0x29c0e5809b0e6a) (w 0x13e02f80010626 0x141414680d50011 0x21c03f409b8856 0x1e3c04d40a38486))))) (q (q (q (q (w 0x26e09a842b0a0a 0x13e02f8001009e 0x13941ef85a90031 0x143404019894e) (w 0x160278007002e 0x1a240aa80ab0239 0x160278001000a 0x104418280250969)) (q (w 0x2440c983e307ce 0x54c017848d07be 0x5e266867b0d02 0x2ac448817101d5) (w 0x6dc0b48155073a 0x42728005002e 0x16000888d009e 0x12d200bc3df02dd))) (q (q (w 0x128c25940258d82 0x17c01285d480bf 0x1410984a3091a 0x60405d80ea800b) (w 0x110c0fb81450b52 0xf7c00a80910326 0x9604984a709ca 0x3202fc1b70345)) (q (w 0x12ec000805f0132 0x3602784e5000a 0x3426683df00c5 0x40278005027a) (w 0x1600080050136 0x19fa006c07d0001 0x13e002800d0e6a 0x4400080070031)))) (q (q (q (w 0x3433f84a3046a 0x264348400d800a 0x440028001001a 0x176433f82390946) (w 0x4006869100be 0x13c0128005009e 0x23b2000c0070002 0x2002c0010802)) (q (w 0xf0c110400d8802 0xf34077821c8023 0xf7c24b83630012 0x129c189861b0262) (w 0x1400086e1001e 0x30c142400f801a 0x34362800f099a 0x64c04f82b0801f))) (q (q (w 0x9604681468033 0x12027c1b90a8d 0x34007868706b2 0x434d82450a86) (w 0x34011800d091a 0x360cc8024800b 0x1600080050db1 0x3e36381250d7d)) (q (w 0x7c38f801d0da1 0x7e2508005000e 0x7440a80110bf5 0x3c44681dd0da2) (w 0xb4c002800707fe 0x1b42007c001048a 0x461ff8257111a 0x140008007001e))))))) (q (q (q (q (q (q (w 0x140440d400f8542 0x223436881dd0c26 0x76002800107fe 0x1c008800f05a6) (w 0x1b42007c0050002 0x1c1ff888d021e 0x111427288230002 0x3e0078011800a)) (q (w 0x8e3a586fb05b9 0x9c42468101075a 0xffc44686be804b 0x41228025000a) (w 0x22340ee4025801e 0x8e138802280bf 0x172400283d50aad 0x1402f87b701b2))) (q (q (w 0x8c3ed802505a6 0x3c0008245075a 0x155c35f4023891a 0x41ea80a907fe) (w 0x8c3088681000a 0x22343414023804a 0x41ac87b6804b 0xb7437d84b480bf)) (q (w 0x5b401883dc80c7 0x157c2c683f70f8a 0x14c4299870f0dda 0x9cc36680410a5a) (w 0x17c1ac86a500c6 0xa9408083ff004a 0x9142468005088a 0xc606b83ad0002)))) (q (q (q (w 0x93401c80c10031 0x2a43d6819f02be 0x184c3fd817707aa 0x18c1ac827304d2) (w 0xffc01281b7009a 0x1c27280d70062 0x1334150848d000a 0xeb40118001048a)) (q (w 0x71c3404019801e 0x6600080230032 0xeb445780e90e05 0x1774043815901f6) (w 0x412083ff111a 0x1322011c48d000a 0x10441f83f702da 0x1a52018c3d901f6))) (q (q (w 0xffc012803b111a 0x111400080230073 0x7542fd4023800a 0xffc44686130d2a) (w 0x400382410112 0x3c00c8023000a 0x1422280010072 0x31c3f4400f8032)) (q (w 0x400c800f0d26 0x25c015400f800a 0x12a42808815066e 0x123446880008033) (w 0xb52007c00f0946 0x1c82011c0b904e2 0x7c08085af04ca 0x14011801d0da2))))) (q (q (q (q (w 0x914169800f091a 0x119400083ff0d7e 0xd6c1488260803b 0xe3c018804307ba) (w 0x14bc2c485b507b6 0xeb438786ed0766 0x1b442ad855d0abe 0x17c00c80a110aa)) (q (w 0x13942308463003a 0x3c2468445000e 0x35c0028025048a 0x41ff86a50d7e) (w 0x4122848d096a 0x7644680048033 0x8c02340198032 0xa6c02286d0803f))) (q (q (w 0x95c0db81930286 0x156c2328741003e 0x184c08082db096a 0x123400280070d7e) (w 0x412283ff001e 0x6416882cf111a 0xffc0028007004a 0x1e6c082400f8002)) (q (w 0x12d42e084630af2 0x21c1c18265067a 0x90404485fb0bba 0x141415f803b0022) (w 0x73c012888d0d2a 0x1234002844509ca 0x3c008c00107fe 0x3e000848d00ce)))) (q (q (q (w 0x1b4038805d00d1 0xdfc104811706ee 0x20ac020853c8033 0x8e280867c803f) (w 0xecc25e810d099d 0x9623184610dda 0x20400f80190c25 0xf0c070807f0bba)) (q (w 0x16141ee83db06b6 0x1114003855b0a5a 0x1a9436581b3000a 0x7042e081bb036a) (w 0x2841d6800f0002 0x123401284b48033 0x76400c401f875a 0xdfc01186d1003e))) (q (q (w 0x7040da81bb0b82 0x59c00886bf0d06 0x14222800107fe 0x4033800f0366) (w 0x1aca007c01d091a 0x1400083ff111a 0x4fc02a4001801e 0x2a42e4400580a2)) (q (w 0x4ac07f8109001f 0x16c17685b1022a 0x1c542e984b10016 0x139a005c5d501ea) (w 0x2224137846508c6 0x6040f882268023 0x57200cc007058e 0x761ef8495082e)))))) (q (q (q (q (q (w 0x105c22188d50011 0x4e14e8012803f 0x1af2011c7270bb1 0x4640ca4025853e) (w 0x1a435381ae8057 0xd1c1ce83f10632 0x12c41ef815502e6 0x45409580188063)) (q (w 0x4dc258802b0152 0x164094819c8033 0x5340f9810900d2 0x12c40e28223044e) (w 0x20c1a4402b826e 0xe4439e84cf08d6 0x12543a0870f0dda 0x12543878783010e))) (q (q (w 0x1c0c04039810e 0x10e00382b68083 0x852022c0070b41 0x1c0c74047800e) (w 0x16e003828080b3 0xc3a02ec00703e9 0x1c133405f800e 0x19e00383d680c7)) (q (w 0xa01fc007007d 0x1c05e4003800e 0x1e00381a480db 0x46408a804305e1) (w 0x4ac02d407d808a 0x22022c04500fa 0x12c034405b86f2 0x2a40c2405180a2)))) (q (q (q (w 0x1fe000868a80fb 0x72040c0010da5 0x4372401d892e 0x22600086188107) (w 0x1b22046c0010d3d 0x437140938002 0x1cd40e6807e812f 0x26630a80810626)) (q (w 0x16a041c7a30105 0xc4400f405b86fa 0x1004016401f892e 0x26e03f80010d3e) (w 0x1c3c200801d012d 0x76121852d0e82 0x7a008c2430021 0x100404b81bd008e))) (q (q (w 0x2bc04a80110c02 0x21c00e82430226 0x4040807f0d7a 0x26c16981630d92) (w 0x1cd400080990c2a 0x101c121848f0106 0x12403880688023 0x180200ec11b03c2)) (q (w 0x435e401f8002 0x761bf801c808f 0x22024c4070131 0x167c1e7812f1166) (w 0x15f400e852502fe 0x41418983110b8a 0x119423187390af2 0x1fc01c88890a5a))))) (q (q (q (q (w 0x1f6c39a8277011a 0x1af401280870706 0x133412180890002 0x7604b8165003e) (w 0x15e440383c701c1 0x118c29685850e06 0x28c13b88890072 0x1af401280870706)) (q (w 0x123c00e80fb0002 0x24c20084cd0486 0x4630a80490022 0x179c24f823d0581) (w 0x14200ec0110002 0x4bc1fc805503e6 0xb04100822f0c76 0x171c1d885d90406))) (q (q (w 0x4400085e7093e 0x10c42e9401f826a 0x176c2f1801f0032 0x7e008801d0baa) (w 0x171c01e80030b61 0x10843b2863b01fe 0xf242ec80231062 0x742ea801f0b92)) (q (w 0x179c25c84cd091e 0xe00885db0002 0x17542e4801900c9 0xc13c85c704e2) (w 0x29403440198022 0x225420880050056 0x18ec005803d018a 0xf24418822f0462)))) (q (q (q (w 0x171c09a85d90032 0x99413882790baa 0x42f385db0006 0x1d2a001c0110bc6) (w 0x4400085e7093e 0x179c24787a28017 0x1754016863b0033 0x400185e50016)) (q (w 0x400c40038022 0x1f4477400b8022 0x4400581910c76 0x174a005c003088a) (w 0x660088313039a 0x52c2f5854f03cd 0x127c3a286270852 0x17242ed8019055e))) (q (q (w 0x4400085e70016 0x44001844511de 0x23bc00080308017 0x1114005822f0c76) (w 0x12d2001c0110006 0x179c24f80030482 0xe24780110002 0x102005c041009e)) (q (w 0x6fc02040118256 0x7610283e28033 0x4428857b0dd1 0xfc2ea401f8bb2) (w 0x3ca015c003004b 0x10842e4802d8786 0x6ac03a80730192 0x3b42e3810b0352)))))))) (q (q (q (q (q (q (w 0x33c132819900b2 0x5ac02580510452 0x175409a801b00aa 0x17943e184b90046) (w 0x2442e981930056 0x42f38003010a 0x8dc16085e48057 0x42bd8003004a)) (q (w 0x1e02012c5d30056 0x1dac1ef82650052 0x1724022810b11de 0x142401184b90a9a) (w 0x123400081930bca 0x6c2d883730bb2 0x8e00185e30122 0x1a4020814f017d))) (q (q (w 0x6e402b825300a2 0x98c0718205019e 0xc04881930046 0x42f385d3010a) (w 0xc00f85d5004a 0x15ec2ec848d11a2 0x7200fc5d30002 0x1540c9818d01be)) (q (w 0x44200ec0030122 0x12d4397845d07d6 0xb5c2fb855909c6 0xaa4089826503c6) (w 0x435e828f0d76 0xae405740238006 0x9404a817c804b 0x1ec1d281830786)))) (q (q (q (w 0x120c011814909c2 0x1acc23c847d090a 0x1bfc2b187d903a6 0x1af414782a90d76) (w 0x111408980010326 0x8e37480030122 0x9633f883100fd 0x2144000857b0046)) (q (w 0xc443af4023803e 0x2c00440298046 0x543a28443085e 0xffc35983df095a) (w 0xc01181930052 0x2144000857b0dd2 0x1e5c0a880628013 0xfec35983df0c4e))) (q (q (w 0x1aec35c82d30a1a 0x24400086bd051e 0x69c00c400b8006 0xdac030806f004e) (w 0x4c08b805f00b6 0x64c1d1813b0772 0x4e00180530122 0x4c01b82950c3d)) (q (w 0x70c0c185bd0786 0x1ae4089800b074a 0x183c14786bb0552 0x100400086bd013a) (w 0x2401286e90d72 0x42bd801f10a2 0x2e2b986ba8013 0xc14540138472))))) (q (q (q (q (w 0x8e437486910026 0x24000857b003e 0x9440f680688027 0x182200ac0030332) (w 0x12e43f58421005a 0x6ac03a8073020e 0xe841328021011e 0xf7c102820700ee)) (q (w 0x542f987a50f02 0x4d40b58055006a 0x7c0c98091027a 0x1a2425c802f0cfe) (w 0x92441840158006 0x1a2c00f80150033 0x1234004867b0002 0x19ec01f80130cfe))) (q (q (w 0x4e00180090026 0xbb408c8005011d 0x56c02180410256 0x24407181b9019e) (w 0x15c001813d0326 0x4f40058263040a 0x27430782390122 0x100400180010d7a)) (q (w 0x4c00486b90d22 0x7c11c86e9003e 0x42002c0010af6 0x12c0dc8055003a) (w 0x64c0cc800d01c6 0x2e001813d0122 0x165418280170dcd 0x16ec1b9800b0be6)))) (q (q (q (w 0x1a1c048813d0036 0x2433d8013003e 0xc002867f091a 0x1433f868b0032) (w 0x176c002c01f0002 0x2e00181b68013 0x172006c00300b1 0xc07340118006)) (q (w 0x5600182328027 0xea00bc00306b1 0xc04540198006 0x7600180908037) (w 0x13200fc0030065 0xc0b440218006 0x9600180788047 0x2aa013c0030391))) (q (q (w 0xc03640298006 0x8e441886c88007 0x1435880090002 0x179a002c0050d02) (w 0x12c400340098002 0x2c2f28011029a 0x140128023003a 0x1e0a680068057)) (q (w 0x1aec3ec801108f2 0x8c00e800b0d72 0x42016c005004a 0x12344234007800e) (w 0x1400b80010e72 0xae016802b0023 0xf411382ad001d 0x8c005800900d6)))))) (q (q (q (q (w 0x84169802504ca 0x541da80050962 0x1401180270052 0x2601585d90922) (w 0xac123827d008d 0x1ce4423400f8012 0x2400280170002 0x26015800f0922)) (q (w 0x2c009801b00d1 0x3e0028023004e 0x4d4006814d02d5 0x8c00e86b90d22) (w 0x360048005004a 0x2c00180070d39 0x140128023003a 0x1e00284b10012))) (q (q (w 0x18e41b68067044d 0x12e43f5850b0ed6 0x2c109808d0002 0x124426682650046) (w 0x1c2fa83b50d36 0x3c3498799001a 0x9425880030baa 0x1e00480050052)) (q (w 0x1c2228011003d 0x5c30f4009800a 0x260048005000e 0x5c258800311e5) (w 0x1c2228005004a 0x1acc1ff80038012 0x12d2003c005002e 0x439c848d048a)))) (w 0x1c0028003002e 0xffc00c86948003 0xc00280170802 0x2))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h60 h64 h100 h107 h108 h114 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u108 (R u107 (R u100 Z2251 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2254 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2257 100) 107) 108)
  have u76 := (R u108 (R u107 (R u100 Z2258 100) 107) 108)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611882 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1313,(R u60 (R u52 Z2665 52) 60),Z3960⟩,⟨Z472,Z1529,(R u121 Z2941 121),(R Z4056 u112 112)⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),Z3292,Z787⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2061 u112 112),Z3756,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1384,Z2795,Z3984⟩,⟨Z550,Z1553,(R u60 (R u57 Z3001 57) 60),(R Z4082 u106 106)⟩,⟨Z830,(R u100 Z1848 100),Z3333,Z830⟩,⟨(R u21 Z1144 21),(R u101 Z2311 101),Z3876,(R u21 Z1144 21)⟩⟩,⟨⟨Z149,(R u60 Z1409 60),Z2856,Z4013⟩,⟨Z651,Z1587,(R u121 Z3137 121),(R Z4135 u112 112)⟩,⟨Z926,(R u37 Z1906 37),Z3524,Z926⟩,⟨Z1199,(R (R Z2381 u106 106) u112 112),Z3911,Z1199⟩⟩,⟨⟨Z335,(R u85 Z1493 85),(R u57 Z2919 57),Z4033⟩,⟨Z724,Z1638,Z3209,Z4163⟩,⟨Z988,(R u101 Z1987 101),Z3619,Z988⟩,⟨Z1228,(R (R u114 Z2588 114) u116 116),(R Z3935 u76 76),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1336,(R u101 (R u85 Z2736 85) 101),Z3965⟩,⟨Z478,Z1536,(R u121 Z2945 121),Z4063⟩,⟨Z791,(R u114 (R u100 Z1750 100) 114),(R (R Z3311 u112 112) u124 124),Z791⟩,⟨(R u21 Z1085 21),(R u121 (R u107 Z2106 107) 121),Z3762,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1391,Z2806,Z3988⟩,⟨(R u107 Z557 107),Z1560,(R u121 (R u107 Z3037 107) 121),Z4093⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1857 100),Z3399,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1166 85),Z2335,Z3882,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u60 Z1414 60),(R u52 Z2871 52),Z4017⟩,⟨Z693,Z1592,(R u121 Z3150 121),(R Z4140 u112 112)⟩,⟨Z930,(R u37 Z1911 37),Z3569,Z930⟩,⟨Z1215,Z2392,(R Z3919 u76 76),Z1215⟩⟩,⟨⟨Z400,Z1504,(R u57 Z2925 57),Z4037⟩,⟨Z743,Z1642,(R Z3233 u64 64),Z743⟩,⟨Z1027,(R u101 Z2000 101),Z3661,Z1027⟩,⟨(R u57 Z1242 57),(R (R u114 Z2593 114) u116 116),Z3940,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1340,Z2753,(R Z3972 u112 112)⟩,⟨(R (R Z508 u76 76) u106 106),Z1540,(R u57 Z2952 57),(R Z4068 u106 106)⟩,⟨Z795,(R u100 Z1797 100),Z3317,Z795⟩,⟨(R u85 Z1106 85),(R Z2140 u44 44),Z3816,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u60 Z1398 60),Z2840,(R Z3999 u112 112)⟩,⟨(R Z590 u44 44),Z1574,(R u121 (R u107 Z3041 107) 121),(R (R Z4115 u106 106) u112 112)⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),Z3437,Z897⟩,⟨(R u85 Z1171 85),Z2345,(R Z3895 u76 76),(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1431,(R Z2907 u116 116),Z4021⟩,⟨Z700,Z1598,(R Z3180 u64 64),Z4152⟩,⟨Z969,(R u101 Z1936 101),Z3579,Z969⟩,⟨Z1220,Z2424,(R Z3923 u76 76),Z1220⟩⟩,⟨⟨Z405,Z1513,(R u121 Z2932 121),Z4044⟩,⟨Z775,Z1655,Z3252,Z775⟩,⟨(R Z1040 u116 116),Z2026,Z3670,(R Z1040 u116 116)⟩,⟨(R u121 Z1274 121),(R Z2642 u116 116),Z3944,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1372,(R u114 Z2791 114),Z3980⟩,⟨Z515,Z1544,(R u121 Z2979 121),Z4074⟩,⟨Z806,(R u107 Z1808 107),Z3325,Z806⟩,⟨(R u85 Z1111 85),(R u107 Z2222 107),Z3866,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u60 Z1404 60),Z2850,Z4006⟩,⟨Z645,Z1583,(R u57 Z3106 57),(R Z4120 u106 106)⟩,⟨(R u114 Z922 114),(R u101 Z1894 101),Z3517,(R u114 Z922 114)⟩,⟨Z1191,Z2375,Z3901,Z1191⟩⟩,⟨⟨Z290,(R u85 Z1475 85),(R Z2911 u116 116),Z4028⟩,⟨Z712,(R Z1630 u64 64),Z3205,Z4158⟩,⟨Z980,Z1958,Z3614,Z980⟩,⟨Z1224,(R (R Z2456 u44 44) u64 64),(R (R Z3929 u76 76) u106 106),Z1224⟩⟩,⟨⟨Z455,Z1519,(R u121 Z2936 121),Z4049⟩,⟨Z783,(R u37 (R u1 Z1666 1) 37),Z3260,Z783⟩,⟨(R u85 Z1060 85),(R u100 Z2044 100),Z3710,(R u85 Z1060 85)⟩,⟨Z1309,Z2646,(R Z3952 u112 112),Z1309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1314,(R u37 (R u21 Z2710 21) 37),Z3962⟩,⟨Z473,Z1530,(R u121 Z2942 121),Z4058⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),Z3294,Z788⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),Z3758,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1388,(R u114 Z2796 114),Z3985⟩,⟨(R u107 Z551 107),Z1554,(R u60 (R u57 Z3003 57) 60),(R Z4086 u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 (R u100 Z1849 100) 108),Z3337,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1156 85),Z2325,Z3879,(R u85 Z1156 85)⟩⟩,⟨⟨Z155,(R u60 Z1410 60),Z2858,Z4014⟩,⟨(R Z666 u69 69),Z1588,(R u121 Z3138 121),(R Z4136 u112 112)⟩,⟨(R u114 Z927 114),(R u37 Z1908 37),Z3546,(R u114 Z927 114)⟩,⟨Z1202,Z2382,Z3914,Z1202⟩⟩,⟨⟨Z353,Z1496,(R u57 Z2921 57),Z4034⟩,⟨Z736,Z1639,Z3210,Z4164⟩,⟨Z989,(R u101 Z1996 101),Z3620,Z989⟩,⟨Z1231,(R (R u114 Z2589 114) u116 116),(R Z3936 u76 76),Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1337,(R u101 (R u85 Z2742 85) 101),Z3966⟩,⟨Z491,Z1537,(R u60 (R u57 Z2947 57) 60),Z4064⟩,⟨Z792,(R u114 (R u100 Z1754 100) 114),(R (R Z3313 u112 112) u124 124),Z792⟩,⟨(R u85 Z1103 85),(R u121 Z2109 121),Z3763,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1392,Z2837,Z3990⟩,⟨(R u107 Z558 107),Z1561,(R u121 Z3038 121),Z4096⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 (R u100 Z1859 100) 108),Z3432,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1167 85),Z2340,Z3883,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1421,Z2889,Z4018⟩,⟨Z694,Z1595,Z3155,Z4148⟩,⟨Z936,(R u37 Z1915 37),Z3570,Z936⟩,⟨Z1216,(R Z2408 u43 43),(R Z3920 u76 76),Z1216⟩⟩,⟨⟨Z401,Z1510,(R u57 Z2928 57),(R Z4039 u106 106)⟩,⟨Z757,Z1647,(R Z3234 u64 64),Z757⟩,⟨(R Z1037 u116 116),Z2009,Z3663,(R Z1037 u116 116)⟩,⟨(R u121 Z1265 121),(R u52 Z2601 52),Z3941,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1341,Z2768,Z3974⟩,⟨(R (R Z511 u76 76) u106 106),Z1541,(R u57 Z2953 57),(R Z4070 u112 112)⟩,⟨Z796,(R u107 (R u100 Z1799 100) 107),Z3318,Z796⟩,⟨(R u85 Z1107 85),(R Z2141 u44 44),Z3823,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1400,Z2841,(R Z4000 u112 112)⟩,⟨(R Z591 u44 44),Z1579,(R u60 (R u52 Z3061 52) 60),(R Z4117 u106 106)⟩,⟨(R Z906 u50 50),(R u101 Z1889 101),Z3439,(R Z906 u50 50)⟩,⟨Z1182,Z2346,Z3896,Z1182⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1446 u76 76) u124 124),(R Z2908 u116 116),(R Z4023 u106 106)⟩,⟨Z701,Z1606,(R Z3181 u64 64),Z4153⟩,⟨Z970,(R u101 Z1937 101),Z3598,Z970⟩,⟨Z1221,(R u107 Z2425 107),(R Z3924 u76 76),Z1221⟩⟩,⟨⟨(R u65 Z434 65),Z1515,(R u121 Z2933 121),Z4045⟩,⟨Z776,Z1656,Z3257,Z776⟩,⟨(R Z1041 u116 116),Z2031,Z3689,(R Z1041 u116 116)⟩,⟨(R u121 Z1277 121),(R Z2643 u116 116),Z3945,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1373,(R u114 Z2792 114),Z3981⟩,⟨Z517,Z1545,(R u121 (R u114 Z2981 114) 121),Z4075⟩,⟨Z811,Z1810,Z3327,Z811⟩,⟨(R u85 Z1112 85),(R u101 Z2304 101),Z3868,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1406,Z2852,Z4007⟩,⟨Z647,Z1584,(R u57 Z3111 57),(R Z4122 u106 106)⟩,⟨Z923,(R u101 Z1895 101),Z3519,Z923⟩,⟨Z1193,(R (R Z2376 u106 106) u112 112),Z3902,Z1193⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1482 85),(R u57 Z2914 57),Z4029⟩,⟨Z715,(R Z1631 u64 64),Z3206,Z4159⟩,⟨Z982,(R u37 Z1960 37),Z3615,Z982⟩,⟨Z1225,(R (R Z2458 u44 44) u64 64),(R (R Z3931 u76 76) u112 112),Z1225⟩⟩,⟨⟨Z459,Z1520,(R u121 Z2938 121),Z4050⟩,⟨Z784,(R u37 (R u1 Z1677 1) 37),Z3261,Z784⟩,⟨(R u85 Z1062 85),(R u100 Z2049 100),Z3713,(R u85 Z1062 85)⟩,⟨Z1310,(R u60 (R u52 Z2652 52) 60),Z3954,Z1310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1328,(R u37 (R u21 Z2716 21) 37),Z3963⟩,⟨Z474,Z1532,(R u121 Z2943 121),Z4059⟩,⟨Z789,Z1712,Z3299,Z789⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),Z3759,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1389,(R u114 Z2797 114),Z3986⟩,⟨(R u107 Z554 107),Z1556,(R u57 Z3012 57),Z4089⟩,⟨(R u21 (R u1 Z847 1) 21),(R u108 (R u100 Z1853 100) 108),Z3339,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1157 85),Z2329,Z3880,(R u85 Z1157 85)⟩⟩,⟨⟨Z158,(R u60 Z1412 60),Z2859,Z4015⟩,⟨(R Z670 u69 69),Z1589,(R u121 Z3143 121),(R Z4137 u112 112)⟩,⟨(R u114 Z928 114),(R u37 Z1909 37),Z3564,(R u114 Z928 114)⟩,⟨Z1204,Z2386,Z3917,Z1204⟩⟩,⟨⟨Z366,Z1500,(R u57 Z2922 57),Z4035⟩,⟨Z737,Z1640,Z3211,Z4167⟩,⟨(R u52 Z1005 52),(R u101 Z1997 101),Z3632,(R u52 Z1005 52)⟩,⟨Z1235,(R (R u114 Z2590 114) u116 116),(R Z3938 u76 76),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1338,(R u101 (R u85 Z2745 85) 101),Z3968⟩,⟨Z502,Z1538,(R u60 (R u57 Z2949 57) 60),Z4065⟩,⟨Z793,(R u114 Z1757 114),(R (R Z3315 u112 112) u124 124),Z793⟩,⟨(R u85 Z1104 85),Z2135,Z3764,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1393,Z2838,(R Z3995 u106 106)⟩,⟨(R Z587 u44 44),Z1563,(R u121 (R u107 Z3039 107) 121),Z4100⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u100 Z1867 100) u116 116),Z3433,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1168 85),Z2341,Z3885,(R u85 Z1168 85)⟩⟩,⟨⟨Z179,Z1422,Z2900,Z4019⟩,⟨Z697,Z1596,Z3158,Z4149⟩,⟨Z967,(R u101 Z1933 101),Z3572,Z967⟩,⟨Z1217,(R u107 Z2420 107),(R Z3921 u76 76),Z1217⟩⟩,⟨⟨Z403,Z1511,(R u121 Z2930 121),(R Z4041 u112 112)⟩,⟨Z773,Z1653,(R Z3235 u64 64),Z773⟩,⟨(R Z1038 u116 116),Z2011,Z3665,(R Z1038 u116 116)⟩,⟨(R u121 Z1268 121),Z2639,Z3942,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1363,(R Z2776 u50 50),Z3975⟩,⟨Z512,Z1542,(R u57 Z2956 57),Z4072⟩,⟨Z797,(R u107 (R u100 Z1800 100) 107),Z3321,Z797⟩,⟨(R u85 Z1108 85),(R Z2143 u44 44),Z3854,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u60 Z1401 60),Z2842,Z4003⟩,⟨Z618,Z1580,(R (R (R u60 (R Z3075 u44 44) 60) u64 64) u188 188),(R Z4118 u106 106)⟩,⟨Z920,(R u101 Z1890 101),Z3458,Z920⟩,⟨Z1187,Z2348,Z3897,Z1187⟩⟩,⟨⟨Z284,(R u21 Z1449 21),Z2909,(R Z4025 u112 112)⟩,⟨Z706,(R Z1628 u64 64),(R Z3184 u64 64),Z4154⟩,⟨Z971,(R u101 Z1939 101),Z3608,Z971⟩,⟨Z1222,(R u107 Z2427 107),(R Z3925 u76 76),Z1222⟩⟩,⟨⟨(R u65 Z437 65),Z1516,(R u121 Z2934 121),Z4046⟩,⟨Z777,Z1657,Z3258,Z777⟩,⟨(R u21 Z1052 21),(R Z2034 u36 36),Z3694,(R u21 Z1052 21)⟩,⟨(R u121 Z1280 121),(R Z2644 u116 116),Z3946,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1375,Z2793,Z3982⟩,⟨Z518,Z1546,Z2999,Z4077⟩,⟨Z817,(R u107 Z1811 107),Z3328,Z817⟩,⟨Z1128,(R u101 Z2307 101),Z3874,Z1128⟩⟩,⟨⟨(R u65 Z129 65),(R u60 Z1407 60),Z2853,Z4009⟩,⟨Z648,Z1585,(R u57 Z3112 57),(R Z4123 u106 106)⟩,⟨(R u114 Z924 114),(R u101 Z1898 101),Z3521,(R u114 Z924 114)⟩,⟨Z1196,(R (R Z2377 u106 106) u112 112),(R Z3907 u106 106),Z1196⟩⟩,⟨⟨Z331,(R u85 Z1488 85),(R u57 Z2915 57),Z4030⟩,⟨Z718,(R Z1632 u64 64),Z3207,Z4160⟩,⟨Z983,(R u101 Z1985 101),Z3616,Z983⟩,⟨Z1226,(R (R Z2461 u44 44) u64 64),(R Z3933 u76 76),Z1226⟩⟩,⟨⟨Z463,Z1521,(R u121 Z2939 121),Z4052⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z3262,Z785⟩,⟨(R u85 Z1064 85),(R u100 Z2050 100),Z3715,(R u85 Z1064 85)⟩,⟨Z1311,(R u52 Z2654 52),Z3955,Z1311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1335,(R u37 (R u21 Z2720 21) 37),Z3964⟩,⟨Z475,Z1533,(R u121 Z2944 121),Z4061⟩,⟨Z790,(R (R Z1735 u36 36) u50 50),Z3305,Z790⟩,⟨(R u21 Z1081 21),(R u121 (R u107 Z2102 107) 121),Z3760,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1390,Z2803,Z3987⟩,⟨Z555,Z1558,(R u121 Z3036 121),Z4090⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 (R u100 Z1855 100) 108),Z3351,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1159 85),Z2332,Z3881,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u60 Z1413 60),(R u52 Z2860 52),Z4016⟩,⟨Z671,Z1591,(R u121 Z3144 121),(R Z4139 u112 112)⟩,⟨(R u114 Z929 114),(R u37 Z1910 37),Z3566,(R u114 Z929 114)⟩,⟨Z1213,Z2391,(R Z3918 u76 76),Z1213⟩⟩,⟨⟨Z377,Z1501,(R u57 Z2924 57),Z4036⟩,⟨Z738,Z1641,(R Z3232 u64 64),Z738⟩,⟨(R u52 Z1007 52),(R u101 Z1998 101),Z3639,(R u52 Z1007 52)⟩,⟨(R u57 Z1239 57),(R (R u114 Z2591 114) u116 116),(R Z3939 u76 76),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1339,(R u101 (R u85 Z2746 85) 101),(R Z3970 u106 106)⟩,⟨(R (R Z507 u76 76) u106 106),Z1539,(R u60 (R u57 Z2950 57) 60),Z4066⟩,⟨Z794,(R u107 (R u100 Z1796 100) 107),(R (R Z3316 u112 112) u124 124),Z794⟩,⟨(R u85 Z1105 85),(R Z2138 u44 44),Z3810,(R u85 Z1105 85)⟩⟩,⟨⟨Z87,Z1394,Z2839,(R Z3996 u106 106)⟩,⟨(R Z588 u44 44),Z1572,(R u121 Z3040 121),Z4102⟩,⟨Z883,(R u37 Z1875 37),Z3434,Z883⟩,⟨(R u85 Z1170 85),Z2342,Z3886,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1425,(R Z2906 u116 116),Z4020⟩,⟨Z698,Z1597,(R Z3179 u64 64),Z4150⟩,⟨Z968,(R u101 Z1934 101),Z3575,Z968⟩,⟨Z1219,(R u107 Z2421 107),(R Z3922 u76 76),Z1219⟩⟩,⟨⟨Z404,Z1512,(R u121 Z2931 121),Z4043⟩,⟨Z774,Z1654,(R Z3236 u64 64),Z774⟩,⟨(R Z1039 u116 116),Z2025,Z3668,(R Z1039 u116 116)⟩,⟨(R u121 Z1271 121),(R Z2641 u116 116),Z3943,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,Z1364,(R u114 Z2790 114),Z3977⟩,⟨Z513,Z1543,(R u121 (R u114 Z2977 114) 121),Z4073⟩,⟨Z805,(R u100 Z1801 100),Z3322,Z805⟩,⟨(R u85 Z1109 85),(R u108 (R u107 Z2201 107) 108),Z3861,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u60 Z1403 60),Z2849,Z4004⟩,⟨Z622,Z1582,Z3105,(R Z4119 u106 106)⟩,⟨Z921,(R u101 Z1891 101),Z3495,Z921⟩,⟨Z1190,Z2365,Z3900,Z1190⟩⟩,⟨⟨Z287,(R u21 Z1461 21),(R Z2910 u116 116),Z4027⟩,⟨Z710,(R Z1629 u64 64),Z3187,Z4155⟩,⟨Z972,(R u101 Z1940 101),Z3610,Z972⟩,⟨Z1223,Z2428,(R Z3927 u76 76),Z1223⟩⟩,⟨⟨(R u65 Z441 65),Z1518,(R u121 Z2935 121),Z4048⟩,⟨Z781,Z1658,Z3259,Z781⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2043 100),Z3708,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1288,(R Z2645 u116 116),(R Z3950 u106 106),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1381,Z2794,Z3983⟩,⟨Z520,Z1550,(R u60 (R u57 Z3000 57) 60),Z4078⟩,⟨(R (R Z825 u76 76) u112 112),(R u108 (R u100 Z1846 100) 108),Z3331,(R (R Z825 u76 76) u112 112)⟩,⟨Z1129,(R u101 Z2310 101),Z3875,Z1129⟩⟩,⟨⟨(R u65 Z130 65),Z1408,Z2855,Z4010⟩,⟨Z650,Z1586,(R u121 Z3132 121),(R Z4134 u112 112)⟩,⟨(R u114 Z925 114),(R u101 (R Z1904 u69 69) 101),Z3522,(R u114 Z925 114)⟩,⟨Z1197,(R (R Z2378 u106 106) u112 112),(R Z3909 u112 112),Z1197⟩⟩,⟨⟨Z334,(R u85 Z1490 85),(R u57 Z2918 57),Z4032⟩,⟨Z723,Z1634,Z3208,Z4161⟩,⟨Z985,(R u101 Z1986 101),Z3618,Z985⟩,⟨Z1227,(R u121 (R u114 Z2516 114) 121),(R Z3934 u76 76),Z1227⟩⟩,⟨⟨Z471,Z1527,(R u121 Z2940 121),(R Z4054 u106 106)⟩,⟨Z786,(R u101 (R u65 Z1698 65) 101),Z3263,Z786⟩,⟨(R u85 Z1066 85),(R u100 Z2056 100),Z3752,(R u85 Z1066 85)⟩,⟨Z1312,(R u60 (R u52 Z2656 52) 60),Z3957,Z1312⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
