import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 7449468967) (lf 16711950553) (lf 8523849851)) (node (node (lf 112710479093893) (lf 15301640259) (lf 112710479093893) (lf 112710479093893)) (lf 4094124061) (lf 140202833862863) (lf 3277083)) (node (node (lf 32437673631771) (lf 136355548954736) (lf 32437673631771) (lf 32437673631771)) (lf 117111747289221) (lf 62129454243941) (lf 3211615)) (node (lf 125906229469349) (lf 1712209) (lf 140203773255855) (lf 92368640737296))) (node (node (node (lf 2483134469) (lf 98967321215016) (lf 2483134469) (lf 2483134469)) (lf 3288702993) (lf 53332555767885) (lf 69826438225983)) (node (node (lf 1812111379) (lf 117661971955796) (lf 1812111379) (lf 1812111379)) (lf 851282596235411612) (lf 53332555800657) (lf 3162411)) (node (lf 8117414157133615939732) (lf 15638143173) (lf 16712016103) (lf 3408231)) (node (lf 127004935774343) (lf 123709085556881) (lf 141303419363537) (lf 92369446043676))) (node (node (node (lf 1122439) (lf 12080144436) (lf 1122439) (lf 1122439)) (lf 3959857203) (lf 123709890928797) (lf 141304358969585)) (node (node (lf 14295474325) (lf 136353804124246) (lf 14295474325) (lf 14295474325)) (lf 140200551866527) (lf 8302034753247350751392) (lf 3375425)) (node (lf 6509830175) (lf 1794243) (lf 1007723) (lf 3359091)) (node (lf 8560081976655523119240) (lf 12544200349672429731908) (lf 1007699) (lf 10603487262))) (node (node (node (lf 1122437) (lf 117659958689846) (lf 1122437) (lf 1122437)) (lf 8120623157) (lf 53332690001951) (lf 3252619)) (node (node (lf 12282224787) (lf 138553766936676) (lf 12282224787) (lf 12282224787)) (lf 581699) (lf 61029942616135) (lf 3178833)) (node (lf 303139) (lf 5436465223) (lf 9298240007368015970476) (lf 3391869)) (node (lf 3288703013) (lf 1777753) (lf 1135043460841767092) (lf 138549069316126)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436374118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 1794139) (lf 8523833403)) (node (node (lf 25840603766799) (lf 876611) (lf 25840603766799) (lf 25840603766799)) (lf 4094074925) (lf 122610245099679) (lf 3522845)) (node (node (lf 102815008792731) (lf 139654620758136) (lf 102815008792731) (lf 102815008792731)) (lf 56630687883271) (lf 62129454243881) (lf 3440993)) (node (lf 8412490009117514285188) (lf 62128917192721) (lf 1974385) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 7583703057) (lf 68725987057693) (lf 14093884496544365527102)) (node (node (lf 1220629) (lf 14227955796) (lf 1220629) (lf 1220629)) (lf 4228341791) (lf 12986944728738332016672) (lf 3326251)) (node (lf 10551960982613844549658) (lf 1044953874094915720) (lf 132506789388457) (lf 3178861)) (node (lf 8486285992611741450374) (lf 132506252353681) (lf 141303419117745) (lf 13087506460))) (node (node (node (lf 1368199) (lf 123157382692916) (lf 1368199) (lf 1368199)) (lf 3557187621) (lf 139103053717661) (lf 141304224751841)) (node (node (lf 99516339626117) (lf 126458870415456) (lf 99516339626117) (lf 99516339626117)) (lf 140200551768223) (lf 9445746396616225063072) (lf 3547567)) (node (lf 6509830161) (lf 5436448837) (lf 68727060930661) (lf 3252619)) (node (lf 876589) (lf 12544200349672429617172) (lf 679987) (lf 100066161770526))) (node (node (node (lf 11342585993) (lf 12214689846) (lf 11342585993) (lf 11342585993)) (lf 991285) (lf 52232909938719) (lf 3416479)) (node (node (lf 14429708423) (lf 131956831289446) (lf 14429708423) (lf 14429708423)) (lf 1630403) (lf 108203214782563297027211302) (lf 3391829)) (node (lf 1351843) (lf 6375989319) (lf 62129856897103) (lf 3506557)) (node (lf 7315234853) (lf 66526963769429) (lf 8121147447) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 16107044899) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 14967087323) (lf 1711436586065690716)) (node (node (lf 82209907429036952849072136) (lf 16107044931) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8389107741) (lf 140202699514015) (lf 3522847)) (node (lf 981886983952621714) (lf 15503909063) (lf 66527500738601) (lf 3539297)) (node (lf 56628540203047) (lf 16174948559) (lf 62129722499121) (lf 126453501706256))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 97318390276241) (lf 105181121517887267174711324) (lf 140754603065566)) (node (node (lf 46732801187861) (lf 138552693194836) (lf 46732801187861) (lf 46732801187861)) (lf 8523341879) (lf 141302345490641) (lf 3424565)) (node (lf 12819095695) (lf 12175328519692063703106) (lf 136905372803241) (lf 3285391)) (node (lf 2751782949) (lf 6107619411) (lf 9445818464107209818288) (lf 125354795368476))) (node (node (node (lf 9731907719) (lf 15772057652) (lf 9731907719) (lf 9731907719)) (lf 103366241058964) (lf 9298167940976811278492) (lf 1157564759124410592)) (node (node (lf 1499283) (lf 136354475212896) (lf 1499283) (lf 1499283)) (lf 4228358193) (lf 59930430971973) (lf 3227975)) (node (lf 10805829777) (lf 5167947789) (lf 68726792429645) (lf 3449251)) (node (lf 1433773) (lf 52232775721031) (lf 2040021) (lf 117658348077086))) (node (node (node (lf 24740957921293) (lf 138550679928886) (lf 24740957921293) (lf 24740957921293)) (lf 1531963) (lf 105785658228184424664121374) (lf 3383707)) (node (node (lf 1319061) (lf 16107044971) (lf 1319061) (lf 1319061)) (lf 11953868503918561476612) (lf 131407143297191) (lf 3539285)) (node (lf 55528894308389) (lf 14966989007) (lf 69826438291535) (lf 3408255)) (node (lf 15906250925) (lf 136904298930391) (lf 7986798679) (lf 1597475)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 7674638247921714299016) (lf 16912449603) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 139100906021021) (lf 9371954918371161129118) (lf 3309861)) (node (lf 51131384602653) (lf 14564335815) (lf 128108608659625) (lf 3457381)) (node (lf 100617059377319) (lf 15101206733) (lf 13577312605488242360368) (lf 138548129792016))) (node (node (node (lf 7231862348606289805445) (lf 136350717116456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 797232803100295312) (lf 121510733455517) (lf 140203706269886)) (node (node (lf 12147925139) (lf 126458199326806) (lf 12147925139) (lf 12147925139)) (lf 69823216705567) (lf 141302345474257) (lf 3359031)) (node (lf 2214846493) (lf 1925325) (lf 1925227) (lf 3441009)) (node (lf 128104984289447) (lf 51133264076869) (lf 974947) (lf 131951865233436))) (node (node (node (lf 9731907717) (lf 139650057355316) (lf 9731907717) (lf 9731907717)) (lf 12819292327) (lf 53332690034775) (lf 3162371)) (node (node (lf 1761439) (lf 15301697636) (lf 1761439) (lf 1761439)) (lf 499745) (lf 13134568224772871192612) (lf 3244363)) (node (lf 123705863938193) (lf 14832738501) (lf 132507057823949) (lf 3187075)) (node (lf 1925295) (lf 12618104419557713788998) (lf 2072757) (lf 10604077086))) (node (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (lf 12819325083) (lf 123710025195679) (lf 3227925)) (node (node (lf 1777801) (lf 16912449643) (lf 1777801) (lf 1777801)) (lf 13758931077) (lf 127558852591782) (lf 3473751)) (node (lf 99517413531813) (lf 13893165199) (lf 140203907735759) (lf 3539327)) (node (lf 12684992653) (lf 15101272277) (lf 1693419988264484952) (lf 14228414548))))) (node (node (node (node (node (lf 548869) (lf 15301640227) (lf 548869) (lf 548869)) (lf 7449600047) (lf 1843417) (lf 8389615707)) (node (node (lf 918828891648401540) (lf 15302418532) (lf 918828891648401540) (lf 918828891648401540)) (lf 8389107771) (lf 123710025097375) (lf 3293467)) (node (node (lf 50029859676187) (lf 138554572243056) (lf 50029859676187) (lf 50029859676187)) (lf 8412670172895966150788) (lf 66527500755045) (lf 3318163)) (node (lf 125905424130181) (lf 62128917192783) (lf 8855513644349823500462) (lf 98965710602256))) (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 7583703085) (lf 68725987057749) (lf 14093884496544902529118)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (lf 1135011022429913260) (lf 12986944728738600517712) (lf 3195179)) (node (lf 8117414155484147122316) (lf 1044953874766020804) (lf 136904835915945) (lf 3424615)) (node (lf 127005875364007) (lf 16175079633) (lf 141303419363505) (lf 98966515908636))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 3959873587) (lf 139103322218701) (lf 141304358969569)) (node (node (lf 12147925125) (lf 138552827412566) (lf 12147925125) (lf 12147925125)) (lf 105015642808479) (lf 9445746397716005191840) (lf 3408193)) (node (lf 2214830097) (lf 1925339) (lf 1941739) (lf 3391859)) (node (lf 1044928033423917192) (lf 12544200349672429731860) (lf 1007667) (lf 10940039198))) (node (node (node (lf 11342520453) (lf 123157516910646) (lf 11342520453) (lf 11342520453)) (lf 450601) (lf 53332689936415) (lf 3293443)) (node (node (lf 14429708435) (lf 139653278580836) (lf 14429708435) (lf 14429708435)) (lf 680003) (lf 108203214782563847118798918) (lf 3211601)) (node (lf 319523) (lf 6376005711) (lf 9298226494919463764140) (lf 3416479)) (node (lf 4094042157) (lf 53332287348821) (lf 8523817079) (lf 139648580960286)))) (node (node (node (node (lf 1106053) (lf 1925155) (lf 1106053) (lf 1106053)) (lf 11879702671) (lf 6376104027) (lf 114248139091603012690067514)) (node (node (lf 43432789811215) (lf 1925187) (lf 43432789811215) (lf 43432789811215)) (lf 4094074909) (lf 140202699612319) (lf 3359007)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 12027736546106338197510) (lf 66527500754985) (lf 3473761)) (node (lf 8412526040113556504708) (lf 12396716473473078771788) (lf 62129856946281) (lf 117657408552976))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 97318524493969) (lf 68725718556749) (lf 14093884494345342271550)) (node (node (lf 46731190509587) (lf 15772319828) (lf 46731190509587) (lf 46731190509587)) (lf 8523341883) (lf 12986944727638820388896) (lf 3277107)) (node (lf 10551960982613844549646) (lf 1044953874766020744) (lf 16712016101) (lf 3309933)) (node (lf 8486322024707295297670) (lf 8855446076609906966672) (lf 9445818464107210014928) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 125356405981236) (lf 1630343) (lf 1630343)) (lf 33538661834773) (lf 139103053652125) (lf 141304224686305)) (node (node (lf 117108525670533) (lf 15033262176) (lf 117108525670533) (lf 117108525670533)) (lf 1144019321196298414) (lf 6913040483) (lf 3178821)) (node (lf 10805829789) (lf 6241787981) (lf 62129722662957) (lf 3375481)) (node (lf 876591) (lf 121510330671253) (lf 13651140118577370775602) (lf 10603749406))) (node (node (node (lf 1384585) (lf 15772074038) (lf 1384585) (lf 1384585)) (lf 8120606761) (lf 69825364418639) (lf 3449251)) (node (node (lf 14429905055) (lf 136354877866086) (lf 14429905055) (lf 14429905055)) (lf 1613893) (lf 131407277777095) (lf 3424597)) (node (lf 1368227) (lf 7449731143) (lf 62129856897071) (lf 3539325)) (node (lf 7315365933) (lf 14564384981) (lf 8523800679) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 14832853147) (lf 1711436586065690684)) (node (node (lf 114910844559501) (lf 16107724912) (lf 114910844559501) (lf 114910844559501)) (lf 68723570810909) (lf 9371954918371161194702) (lf 3178789)) (node (lf 1286173) (lf 14430036103) (lf 66528037642281) (lf 3375461)) (node (lf 56628003266567) (lf 14027448465) (lf 13577312605488510992464) (lf 15771762704))) (node (node (node (lf 11074183301) (lf 11275165736) (lf 11074183301) (lf 11074183301)) (lf 132503030833321) (lf 123709890978005) (lf 140754603065534)) (node (node (lf 46732801122309) (lf 139652204838996) (lf 46732801122309) (lf 46732801122309)) (lf 4228243487) (lf 123710025113761) (lf 3473717)) (node (lf 8191210140627843104910) (lf 1695949) (lf 16175145129) (lf 3342703)) (node (lf 2751766537) (lf 1744981) (lf 9445818464106941382832) (lf 126454307012636))) (node (node (node (lf 11342520455) (lf 131953475846196) (lf 11342520455) (lf 11342520455)) (lf 1499191) (lf 9298154428528259072156) (lf 1157564759124345056)) (node (node (lf 1761427) (lf 138553498501216) (lf 1761427) (lf 1761427)) (lf 4228358177) (lf 13134568226422340206660) (lf 3260743)) (node (lf 15100813471) (lf 7315628109) (lf 68726792429613) (lf 3473785)) (node (lf 1532077) (lf 103367511432038939215151174) (lf 2039989) (lf 123155906297886))) (node (node (node (lf 42333143965709) (lf 139650191573046) (lf 42333143965709) (lf 42333143965709)) (lf 4228358203) (lf 105785658223678075989245982) (lf 3326221)) (node (node (lf 1220745) (lf 16108052592) (lf 1220745) (lf 1220745)) (lf 11953940561512599404548) (lf 130857454854342) (lf 3359063)) (node (lf 55528894341157) (lf 16040730831) (lf 69826438291503) (lf 3441023)) (node (lf 12684992677) (lf 15101272279) (lf 7986798647) (lf 1335363)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 3288719377) (lf 53332555817045) (lf 16980353213)) (node (node (lf 7674638256168252850312) (lf 16913031292) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103915996946589) (lf 9371954918370892693662) (lf 3211559)) (node (lf 85837127663781805736280084) (lf 14564253833) (lf 136905372803303) (lf 3506533)) (node (lf 127005338443943) (lf 16174948557) (lf 13577312604388730732592) (lf 86871887822876))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 1080961229026328744) (lf 139103053766813) (lf 141304359002361)) (node (node (lf 14295408787) (lf 14362173526) (lf 14295408787) (lf 14295408787)) (lf 69823216672799) (lf 141302345474209) (lf 3309881)) (node (lf 53328528793629) (lf 1695939) (lf 893035) (lf 3457393)) (node (lf 128104984289445) (lf 51133264076821) (lf 974931) (lf 136349911810076))) (node (node (node (lf 92918464454789) (lf 12214362166) (lf 92918464454789) (lf 92918464454789)) (lf 12752183462) (lf 69825498701915) (lf 3187075)) (node (node (lf 1499271) (lf 15772450916) (lf 1499271) (lf 1499271)) (lf 1441185969645944864) (lf 15369543845) (lf 3260747)) (node (lf 15100813457) (lf 15906480325) (lf 132507057823917) (lf 3219847)) (node (lf 1925307) (lf 12618104422856315822150) (lf 1876181) (lf 15771877406))) (node (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 104466222637210) (lf 123710025162959) (lf 3293461)) (node (node (lf 118757994430600) (lf 16913358972) (lf 118757994430600) (lf 118757994430600)) (lf 15369674949) (lf 1071984270166769830) (lf 3490135)) (node (lf 95119098552453) (lf 16040845519) (lf 140203907735727) (lf 85771570872336)) (node (lf 15906349229) (lf 15101272277) (lf 17249018089) (lf 14362001443))))) (node (node (node (node (node (lf 155655) (lf 15302156388) (lf 155655) (lf 155655)) (lf 7449468943) (lf 16711950553) (lf 8389615675)) (node (node (lf 918828892453732493) (lf 15435874371) (lf 918828892453732493) (lf 918828892453732493)) (lf 68723570860085) (lf 140202833862815) (lf 3326235)) (node (node (lf 10404368998033204142098) (lf 139654083887216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1630279) (lf 57731273498665) (lf 3375457)) (node (lf 99517413499013) (lf 53331750412305) (lf 9372026984762365821102) (lf 100065222246416))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 3288670225) (lf 53332555767837) (lf 14093884496544902529086)) (node (node (lf 1220755) (lf 125358553464916) (lf 1220755) (lf 1220755)) (lf 1135011022429847708) (lf 12986944728738600517664) (lf 3244331)) (node (lf 8117414157133615890572) (lf 972891882010476680) (lf 15638257833) (lf 3457383)) (node (lf 127005875298439) (lf 15101206673) (lf 132507191877809) (lf 100066027552796))) (node (node (node (lf 1171591) (lf 116560312827956) (lf 1171591) (lf 1171591)) (lf 92484965266054652776169490) (lf 139103322218653) (lf 141304358904033)) (node (node (lf 14295408773) (lf 139652339056726) (lf 14295408773) (lf 14295408773)) (lf 140200551833775) (lf 9445746397716005126304) (lf 3506497)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 1958123) (lf 3506547)) (node (lf 1044931881915957384) (lf 12544182333624451366932) (lf 811091) (lf 92369580261406))) (node (node (node (lf 11342585993) (lf 125356540198966) (lf 11342585993) (lf 11342585993)) (lf 991287) (lf 69825498701855) (lf 3326211)) (node (node (lf 14429905043) (lf 15435915366) (lf 14429905043) (lf 14429905043)) (lf 811075) (lf 108203214782563847118798886) (lf 3293521)) (node (lf 417827) (lf 7449747535) (lf 1957999) (lf 3441021)) (node (lf 4094009381) (lf 66526426882133) (lf 8121147495) (lf 11274616867)))) (node (node (node (node (lf 1204357) (lf 1335403) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 8255168603) (lf 2072701)) (node (node (lf 783713206245908614) (lf 1597547) (lf 783713206245908614) (lf 783713206245908614)) (lf 8389107765) (lf 140202699579599) (lf 3408159)) (node (lf 837756402579759250) (lf 14430101703) (lf 66528037642341) (lf 3490145)) (node (lf 1368103) (lf 12396716465226540220432) (lf 62129856946257) (lf 123154966773776))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 51132995575837) (lf 141304358887647)) (node (node (lf 46732801122323) (lf 131955623329876) (lf 46732801122323) (lf 46732801122323)) (lf 4228309039) (lf 141302345490653) (lf 3309875)) (node (lf 12819112095) (lf 1044953874766004360) (lf 15638241449) (lf 3211631)) (node (lf 1384489) (lf 5839167571) (lf 9445818464107210014896) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 11363464594523139899412) (lf 9298167940976811344076) (lf 141303956250849)) (node (node (lf 7822230220957683957892) (lf 15772418144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1144019321196232862) (lf 1876069) (lf 3227973)) (node (lf 88521357631633) (lf 7315529805) (lf 68727060930637) (lf 3408249)) (node (lf 876603) (lf 990910679573102740) (lf 2072825) (lf 13087522846))) (node (node (node (lf 1155085) (lf 131953610063926) (lf 1155085) (lf 1155085)) (lf 991273) (lf 52232641437727) (lf 3514795)) (node (node (lf 14429905031) (lf 138553901154406) (lf 14429905031) (lf 14429905031)) (lf 55531042086981) (lf 131407277777063) (lf 3473749)) (node (lf 1351717) (lf 7449731087) (lf 69826572574799) (lf 3359103)) (node (lf 11879686309) (lf 136903762043093) (lf 8523800663) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 14967070875) (lf 1711436586065559612)) (node (node (lf 6493974569610265067656) (lf 16643981379) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103916399665309) (lf 8265145767599913156766) (lf 3227941)) (node (lf 51129237069845) (lf 15503777927) (lf 13282196226605860028456) (lf 3391845)) (node (lf 56628540137479) (lf 132506252353743) (lf 13577312605488510992432) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 15771959336) (lf 13221666949) (lf 13221666949)) (lf 132503030833297) (lf 139103322218715) (lf 140754602934462)) (node (node (lf 10182836931262867980292) (lf 123159664394326) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8523341871) (lf 141302345490593) (lf 3506485)) (node (lf 1318945) (lf 1679555) (lf 16712016041) (lf 3375473)) (node (lf 97318121824421) (lf 51133264076883) (lf 9445818463007429755056) (lf 10469859356))) (node (node (node (lf 1122439) (lf 136351522422836) (lf 1122439) (lf 1122439)) (lf 34638307680295) (lf 9298167940976408625308) (lf 1157564758855909600)) (node (node (lf 1302663) (lf 139653010145376) (lf 1302663) (lf 1302663)) (lf 516145) (lf 13134568226422340206628) (lf 3162443)) (node (lf 10805813393) (lf 14027432133) (lf 110016824881924623630434348) (lf 3506553)) (node (lf 1925293) (lf 12617996333166656897094) (lf 2072805) (lf 125354929586206))) (node (node (node (lf 9887797121270329483268) (lf 14227767363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3375377)) (node (node (lf 1777813) (lf 16643981419) (lf 1777813) (lf 1777813)) (lf 14295867589) (lf 130857454854310) (lf 3408215)) (node (lf 88253503491431971867082756) (lf 14966972615) (lf 110620845065368920025317422) (lf 3473791)) (node (lf 11611185293) (lf 16711885015) (lf 7986667575) (lf 1597603)))) (node (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703087) (lf 68725987057755) (lf 1153060608667254972)) (node (node (lf 7674638256168252833928) (lf 17046683715) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139100905971869) (lf 9371950412022486253726) (lf 3260711)) (node (lf 85837127663781805736230924) (lf 14564335813) (lf 16175145191) (lf 3539301)) (node (lf 100616656707719) (lf 14027432081) (lf 132507192107217) (lf 10469269532))) (node (node (node (lf 2617368583) (lf 139649252048936) (lf 2617368583) (lf 2617368583)) (lf 1080961229026328720) (lf 123709890928845) (lf 141304359002353)) (node (node (lf 10537312389) (lf 15772336214) (lf 10537312389) (lf 10537312389)) (lf 105015911309471) (lf 141302345375905) (lf 3522875)) (node (lf 2214846481) (lf 1794255) (lf 909419) (lf 3482023)) (node (lf 792726454291169416) (lf 48933972254741) (lf 974899) (lf 138548935098396))) (node (node (node (lf 9731907717) (lf 13087719478) (lf 9731907717) (lf 9731907717)) (lf 450613) (lf 53332690001999) (lf 3195139)) (node (node (lf 1761415) (lf 131956697071716) (lf 1761415) (lf 1761415)) (lf 1597507) (lf 1062977070777794724) (lf 3293515)) (node (lf 1008894837821505680) (lf 13758931085) (lf 139104396091565) (lf 3309947)) (node (lf 1053944579064430754) (lf 12618104422856248672326) (lf 1876149) (lf 131951999451166))) (node (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 1548349) (lf 140202833862871) (lf 3326229)) (node (node (lf 1269787) (lf 17046683755) (lf 1269787) (lf 1269787)) (lf 14295801989) (lf 130857387475110) (lf 3539287)) (node (lf 125905692598437) (lf 16040714383) (lf 140203773452495) (lf 86871082516496)) (node (lf 15906218125) (lf 1777877) (lf 17249018073) (lf 14362632278))))) (node (node (node (node (node (lf 548883) (lf 15435874339) (lf 548883) (lf 548883)) (lf 11879702695) (lf 2040025) (lf 8523833435)) (node (node (lf 17043571204103) (lf 15436636262) (lf 17043571204103) (lf 17043571204103)) (lf 68723570860061) (lf 140202699612375) (lf 3440925)) (node (node (lf 10404369013426366930962) (lf 138555109113976) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 56630687948871) (lf 66528037642343) (lf 3408225)) (node (lf 125905692565637) (lf 62128917192781) (lf 9372022478413690945710) (lf 13087408144))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (lf 7583703081) (lf 68725987057741) (lf 14093884496544902398014)) (node (node (lf 1269907) (lf 126458065109076) (lf 1269907) (lf 1269907)) (lf 1564735) (lf 12986944728738600452128) (lf 3309867)) (node (lf 1302559) (lf 1044949476048404616) (lf 16175145189) (lf 3260777)) (node (lf 6715398561535624495238) (lf 16174948497) (lf 141303419314353) (lf 10469531676))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 139103053717709) (lf 141304224751857)) (node (node (lf 14295670933) (lf 125359358771296) (lf 14295670933) (lf 14295670933)) (lf 140200551833759) (lf 9445746397715736690848) (lf 3522881)) (node (lf 6509830173) (lf 1679437) (lf 1941613) (lf 3539315)) (node (lf 1044931881915941000) (lf 12544200348022960848916) (lf 811059) (lf 98966650126366))) (node (node (node (lf 1187977) (lf 126456051843126) (lf 1187977) (lf 1187977)) (lf 434217) (lf 69825364451415) (lf 3350935)) (node (node (lf 12282224775) (lf 15772467302) (lf 12282224775) (lf 12282224775)) (lf 1614019) (lf 108203214755541699262988326) (lf 3375445)) (node (lf 811043) (lf 5436465167) (lf 69826572574823) (lf 3473789)) (node (lf 3020201997) (lf 66526963769431) (lf 8121147479) (lf 11275624488)))) (node (node (node (node (lf 1335429) (lf 1925283) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 6376087579) (lf 68726792364093)) (node (node (lf 927837191354310790) (lf 1925315) (lf 927837191354310790) (lf 927837191354310790)) (lf 8389107757) (lf 122609976598687) (lf 3440927)) (node (lf 981871590655615122) (lf 15503843527) (lf 62129454227497) (lf 3514795)) (node (lf 56628540153895) (lf 15101206735) (lf 62129856716849) (lf 125353990062096))) (node (node (node (lf 10000375941) (lf 125355600674856) (lf 10000375941) (lf 10000375941)) (lf 132503030849681) (lf 68725718556701) (lf 141304358887615)) (node (node (lf 46731190509573) (lf 136353669906516) (lf 46731190509573) (lf 46731190509573)) (lf 4228309023) (lf 123710025212065) (lf 3391797)) (node (lf 12819095707) (lf 876623) (lf 16712081641) (lf 3260783)) (node (lf 26940786663461) (lf 6107603027) (lf 8892402629997261095088) (lf 123155772080156))) (node (node (node (lf 9731907719) (lf 12080472116) (lf 9731907719) (lf 9731907719)) (lf 12685058213) (lf 9298167940976811344028) (lf 1157564759124410608)) (node (node (lf 1302675) (lf 131956428636256) (lf 1302675) (lf 1302675)) (lf 516157) (lf 59930162520133) (lf 3211591)) (node (lf 123705863954589) (lf 7315497029) (lf 68727060930605) (lf 3424633)) (node (lf 10994736881380318609442) (lf 1761367) (lf 2040037) (lf 116558836432926))) (node (node (node (lf 15944059559941) (lf 136351656640566) (lf 15944059559941) (lf 15944059559941)) (lf 1405189058061565992) (lf 69825364418591) (lf 3547567)) (node (node (lf 963870386419810438) (lf 139653412798566) (lf 963870386419810438) (lf 963870386419810438)) (lf 55531042021381) (lf 128108608413863) (lf 3490133)) (node (lf 55528357437477) (lf 14027448519) (lf 69826572574767) (lf 3383707)) (node (lf 12685025453) (lf 15101272279) (lf 8523800631) (lf 12215148598)))) (node (node (node (node (lf 1597575) (lf 16644333688) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 122060556427418) (lf 14020088513050138345532)) (node (node (lf 7674566190327676371080) (lf 16644595832) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139100906021045) (lf 9371954918371161194654) (lf 3260709)) (node (lf 51131384569883) (lf 8486466157489704943750) (lf 132506789404901) (lf 3424613)) (node (lf 88858040197222780681601030) (lf 123709085573265) (lf 13577312605488510795824) (lf 136349106503696))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (lf 132503030800529) (lf 139103053766869) (lf 1153061708313116862)) (node (node (lf 10537312403) (lf 125358687682646) (lf 10537312403) (lf 10537312403)) (lf 8523341855) (lf 123709890961617) (lf 3522869)) (node (lf 18144022470673) (lf 1794253) (lf 9150666052579048063144) (lf 3408241)) (node (lf 97318121824393) (lf 48933972369477) (lf 1007735) (lf 15771861020))) (node (node (node (lf 11342520455) (lf 138550545711156) (lf 11342520455) (lf 11342520455)) (lf 11437512784544503578662) (lf 1826911) (lf 1157563659344281824)) (node (node (lf 1499295) (lf 126459138850916) (lf 1499295) (lf 1499295)) (lf 499761) (lf 13134550210374361710628) (lf 3195211)) (node (lf 15100813469) (lf 14832771277) (lf 110016824868412175078228012) (lf 3539321)) (node (lf 1532079) (lf 12618104422856315822162) (lf 2072789) (lf 126454441230366))) (node (node (node (lf 86321394720901) (lf 14228676692) (lf 86321394720901) (lf 86321394720901)) (lf 12819341499) (lf 140202833862875) (lf 3178773)) (node (node (lf 1319049) (lf 16644923512) (lf 1319049) (lf 1319049)) (lf 15369609413) (lf 1071984270166769830) (lf 3424599)) (node (lf 88255274378863047984037892) (lf 16040714439) (lf 140203907735783) (lf 3506559)) (node (lf 15906218149) (lf 1777879) (lf 2039929) (lf 14227767331)))) (node (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 62125695688721) (lf 68725718605909) (lf 2089087)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (lf 139100905906333) (lf 1843297) (lf 3309863)) (node (lf 6936696433977169445004) (lf 15638077637) (lf 132506789404841) (lf 3359079)) (node (lf 127005875314855) (lf 132506252353741) (lf 132507192074449) (lf 10940022812))) (node (node (node (lf 4764852231) (lf 100067638165556) (lf 4764852231) (lf 4764852231)) (lf 3691421747) (lf 139103322218709) (lf 141304359002337)) (node (node (lf 12147990677) (lf 131955757547606) (lf 12147990677) (lf 12147990677)) (lf 140200551866551) (lf 9445746397716005191888) (lf 3350935)) (node (lf 53328528793617) (lf 1925327) (lf 876643) (lf 3506545)) (node (lf 1044931881915957412) (lf 51132995510293) (lf 1007715) (lf 139648446742556))) (node (node (node (lf 11342520453) (lf 116560447045686) (lf 11342520453) (lf 11342520453)) (lf 3691421737) (lf 69825498701911) (lf 3227907)) (node (node (lf 1761463) (lf 136354743648356) (lf 1761463) (lf 1761463)) (lf 565315) (lf 1892455) (lf 3342667)) (node (lf 1335331) (lf 15906480269) (lf 8855504637150434525356) (lf 3375485)) (node (lf 1417261) (lf 122060287959238) (lf 1745077) (lf 136350046027806))) (node (node (node (lf 95118293049477) (lf 15033983072) (lf 95118293049477) (lf 95118293049477)) (lf 4094124085) (lf 123710025162911) (lf 3244315)) (node (node (lf 17044376608787) (lf 17047576702) (lf 17044376608787) (lf 17044376608787)) (lf 15369543813) (lf 1908841) (lf 3178845)) (node (lf 99517145063557) (lf 8781650092566125265038) (lf 140203773452463) (lf 10939924496)) (node (lf 7449485359) (lf 16711885013) (lf 140754200363224) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208a305c5410c15 0xf4a486c26d04ca 0x228a487c30708ba 0x22d2488c8a107ce) (w 0x244648883e907ca 0x13e02780590039 0x3240c2829b04a1 0x3240bf82509227)) (q (w 0x245e3008626922b 0xf5a15dc5ef0576 0x7d408f4919875a 0x17041e0491b83e6) (w 0x1704313491d8c22 0x1494193491f8b76 0x154030801c9243 0x248e3b1871480ab))) (q (q (w 0x16ec1ea49258e6e 0x12341ef43d587b6 0x249e3b786f287b7 0x1d8235cc76f0d71) (w 0x24ae38389298ec6 0x1892496c4a50c22 0x30c00e492f8ace 0x1dbc3b649318172)) (q (w 0x189c49ac75f1267 0x17b423789378c2a 0x35400e49398c02 0x24a439b493b819e) (w 0x1a76398869c927b 0x215449fc5cd10ad 0x174c2ec89069283 0x251626584e29287)))) (q (q (q (w 0x251e20383fd115d 0x2526203840311a1 0x1d2a4a5c3fd1089 0x1b9a4a6c76d0ede) (w 0x1b0a4a7c6f30ede 0x1d6c36b49518ec6 0x25563b7870492a7 0x253c1e249578eda)) (q (w 0x1d042e5495987a6 0x18ec2ff47418ce2 0x25761f384a892b7 0x1be24afc6430bfd) (w 0x17fa4b0c7250e7a 0x1d8c37449638a6a 0x1bca4b3c70712cb 0x25a61e9895592aa))) (q (q (w 0x1c324b5c19f09f1 0x12a4362896d8e1e 0x1d44375496f85b6 0x4741e3868712e3) (w 0x25ce2e086228d0f 0x1f4a4bac40311a9 0xac431349778806 0x25ee3b786c092f3)) (q (w 0x1d7a4bec503118d 0x14bc2ff497f8ede 0x1e8c06387aa9303 0x261620388549307) (w 0x13224c3c2f50799 0x1dbc39a49898746 0x26362e9893e9317 0x17344c7c5d7115d))))) (q (q (q (q (w 0x264e492859a9323 0xcc435387030db9 0x173442a4995839e 0x5e412849978bb2) (w 0x266e2e1824c9333 0x1aa60e786670d51 0x24224cec04d0385 0x255c15d499f8bda)) (q (w 0x30442249a1894e 0xcaa4c1c983017e 0x7721aac32906aa 0x1d8c35749a383da) (w 0x205c44b801c8d5f 0x13a62f584e8934b 0x269e1fb84071181 0x26a638c873d0dd9))) (q (q (w 0x12aa4d5c4d7078a 0xafc0ee49ad92ce 0x25ee4bd876c935f 0x26c612685c9078d) (w 0x1f4a4d9c70f0ddd 0x70a4dac1570296 0x1d3a4dbc16902d6 0x25943a649b98ea2)) (q (w 0x26f63b7871e9377 0x204a4dfc6070c4d 0x73a4e0c9b70a66 0x262c3b646a78d4e) (w 0x7124e1c6251317 0x161a4e2c5250342 0xd6c2d549c786ee 0x10441ac83449393)))) (q (q (q (w 0x272e26384c906ea 0x71a4e6c9bb0bf1 0x8cc2da49cf8466 0x1f3400e49d18aba) (w 0x10a408e47c38f86 0x71c0fb85ac8f9b 0x34400e49d38a66 0x227c43989d581b6)) (q (w 0x27663a8876493af 0x18524edc5490c31 0x190446249dd8852 0x18643008549117e) (w 0x67c41549df8c2a 0x211c12e826710c2 0x166a4f0c3110ba6 0x16dc30a49e38e6e))) (q (q (w 0x2f405b801c93cb 0x25464a8876093cf 0x21144f4c25d10bd 0x3ea4f5c3e30ba6) (w 0x275402a89ed817a 0x99c41449ef81a2 0x27ac4f9c19f13e3 0x27841f185d3108a)) (q (w 0x1d4437b49e18ba2 0x197a4fac77313d7 0x27de00486a50e92 0x15840f881f7038d) (w 0x19a43b0861493f3 0x27f6495861493f7 0x13524ffc7490db1 0x117c1e94a018b7e)))))) (q (q (q (q (q (w 0x772502c5ed1407 0x135a14cc299053e 0x255c3134a0782e2 0xadc23284a91413) (w 0x199633386649417 0x1c541e085c509a5 0x1d7a333c6690dd2 0x1c3c37d4a0d924e)) (q (w 0x18541698916941f 0x1c143af8773094a 0x1bcc37b86710cd6 0x18041d685ed07a6) (w 0x180430842d38846 0x109405883c28ce3 0x284e49584aa9423 0x129250ac9690949))) (q (q (w 0x15244364a1792ce 0x27f42524a1990ca 0x16cc0f885aa93fb 0x184a2b1c5ab0ac6) (w 0x25c43b245b38a9e 0x18542e083c29437 0x19b43b286ef143b 0x19ae35886b50cd6)) (q (w 0x1986330865f0011 0x280a358c5cf116d 0xeb42f683c3129e 0xb4e22f82d29407) (w 0x1842399c6a90e65 0x152441b4a1f869e 0x19be33786b69443 0x73a35bc9f7039d)))) (q (q (q (w 0x286c1e146a58d4a 0xcc2511c61113ef 0xa540ee4a258db2 0x254430c42958536) (w 0x289e2e0861492a3 0x1ba43b08a298782 0x1cf439d46698cd2 0x18e2385c70b0e77)) (q (w 0x83c31c4a2b88ae 0x28be0b68250945b 0x240a518c5c509ae 0x2412519c63b0c82) (w 0x28d6519890b0c8e 0x2251bc5c30c4d 0x129232cc65b0cb2 0x122c31c465b884a))) (q (q (w 0x1ac64ef86b09473 0xeb450249df8ec2 0x15d415587329477 0x28f631186270406) (w 0x184a336c66d0ed1 0xb1c31c4a3f851a 0x290e2e186149483 0x29161ea89550951)) (q (w 0x20ea523c2c10c71 0x99c41e4a4984ce 0x2936133882a9497 0x25a524c5cd1491) (w 0x5043e24a4f80b2 0x26340cf8a4894a3 0x29560a087e094a7 0x208a524ca491319))))) (q (q (q (q (w 0x9744394a5784ba 0x296e12e887094b3 0xeb421289ad1421 0x297612e898c935b) (w 0x101c2ff4a5f90e2 0x17345298a5e94c3 0x297e2e68a5a94a7 0x298e146814113f9)) (q (w 0x2996300842308ca 0x1f2416980d910c1 0x97442f887314ca 0x174452989e1060a) (w 0x299e335824c94cb 0x29a6232860114c5 0x1dcc535c2b70c4d 0x17b41ea86f70ea2))) (q (q (w 0x37c53484231142 0x29a62328601060a 0x29b6149813b13f9 0x29a652585d114d1) (w 0x1f12537c5490c21 0x67c06b8a6904ce 0x299652989e114ca 0x172c2ba81670e65)) (q (w 0xa1412583650406 0x245c29d81eb0b1a 0x184430a84a30c46 0x1d7c38287730e8a) (w 0x1bec3b787510e1e 0x28ec50186f30dee 0x108c30085ed075a 0x67c525424b88be)))) (q (q (q (w 0x1dbc37983d48b1b 0x27ac1e946fb8e0a 0x12942db89688e67 0x1d16230814114c6) (w 0x1d122c6c58d14b1 0x108c4f08305075a 0x5544f7474594a6 0x2c412e87ad10c2)) (q (w 0x1d943a886eb0792 0x19c19682eb0d62 0xe041c489a70f16 0x277c3b187070956) (w 0x1d1445f828d0282 0x13bc17485f702d6 0x108c532864113c2 0x254c380474594a6))) (q (q (w 0xf041d784730662 0xcb43a882eb0dd6 0x1e2c35880670eca 0xd8c1c38389134e) (w 0x17dc25284ab0702 0xebe45d88790846 0x3ea239c2110129 0x4d42fb89a700ce)) (q (w 0x293a358c1490f16 0x279c358495380ee 0x1c1c1d781470f5a 0x22fc14689df0ec6) (w 0x108c02682e902d6 0xb1c12e8784875f 0x1ac07d46b18c72 0x27ba4efc40712d3))))))) (q (q (q (q (q (q (w 0x99c3c049ef880e 0x5ac3bd89e713be 0x51c09a804d05d2 0x279c0904a038292) (w 0x122c20884150f36 0x26c1ce83450c72 0x81c108820f0546 0x5ac0e881d703b2)) (q (w 0x277c0d3412180ce 0xba40b589e713de 0x101c07d420f809a 0x15242e787b08547) (w 0x1bac3a887650c32 0x83c15180a90786 0xba418780670242 0x18344f084f1009a))) (q (q (w 0xa8e5298423048e 0xdbc1bc89531275 0xeb41518a029277 0x187c3208745075e) (w 0xa3427789e114ca 0x254e0a3813514a6 0x83a49dc2e91275 0x1f743ca893b0242)) (q (w 0x51c0a489530f72 0x134174816b026a 0x91c529860d09e2 0x24ee3a28a650c82) (w 0xa8c090820f0f71 0x1834278804d05d2 0x486187824714a6 0x1d9430a85b707b1)))) (q (q (q (w 0x1bac3b187510dea 0xc140908a110dd2 0xeb4529842313c2 0x15242e787d48243) (w 0x1bac3a887650c32 0x5543ee879b1422 0x108c4f0812102a2 0x1d141d783ad14a6)) (q (w 0x2784532861f0c82 0x486529828d09de 0x21b2151c22905b5 0x115c51646eb84ba) (w 0x1ee41e9814b041e 0x1bcc30a8a110b6e 0x1d8c3b787690dd2 0x1c3438387050e1e))) (q (q (w 0x254e1d68423060a 0x115c31c82c70dd5 0x108c3ee8953094a 0x1ac43be4953851a) (w 0x129425584570712 0x1e12358c4230e1a 0xb1c16d825d0452 0x8a43be49e7854e)) (q (w 0x18e415389e705b6 0x18542db8a1508ae 0x1ac438786c50ed2 0xa3449d812112a6) (w 0xeb421184f1060a 0x187c3208745075e 0x13bc4f08a5314ca 0xebe37a83d88243))))) (q (q (q (q (w 0x217a098c1310c71 0x48412e85d113e6 0x174442241218622 0x1d16131883e8d63) (w 0x4840cd81a31042 0x51c10787a29277 0x1da4537420f826a 0x173c387884b12a7)) (q (w 0x285425285b70e1a 0x2162386c3ad0846 0x1c3422b82d30c72 0xc142e88845041e) (w 0x1bcc1ec470f908e 0x12ac38286f38ede 0x7d404a49e78712 0x5441188065038e))) (q (q (w 0x4c42fa89e70f06 0xb1c0ee883f034e 0x11843e3870f148e 0x24ec107870d08ae) (w 0xb4c42c864110a6 0x13c4026830502d6 0x294c211885113c2 0x13bc2e88845075a)) (q (w 0x174c0908311108e 0x4862778a60812b 0x262c2ca4095812a 0x18044bc41318c46) (w 0x17fa0d3c5ed08be 0x163442c420f880a 0x174c42444ef8ba6 0x1c36431825d0b1b)))) (q (q (q (w 0x13bc3218095033e 0x99c2c6470f8242 0x254387882d1277 0x48609084ef0c86) (w 0x29aa277c14b13bd 0x844047470f88de 0x262e4e185948423 0x188a2e2c5c509c5)) (q (w 0x10bc1e149c38ace 0x404081899493c3 0xca41d185368207 0x1dca29bc3ef064a) (w 0x96c41f49e78ea2 0x276438b49f38ba6 0x28b623a83de9407 0x292e48c894f0785))) (q (q (w 0x1394309897f0e3d 0x18524bfc4cb0a92 0x294e21789f793ee 0x13524b0c96107b1) (w 0x1c8438b84e70362 0x1d843b287630ea2 0x2652531c5050996 0x1ce2532c5710ae6)) (q (w 0x139439185950ea2 0x18042b3897e8e73 0x1acc4cd861692ff 0x1ace3a8873d0eca) (w 0x132c2b385490e71 0x29a623782ba9337 0x1354535c9250b29 0xa4c21789b094e3)))))) (q (q (q (q (q (w 0xe6426449b18162 0x286c30b4a738886 0x185e1768551078e 0x134a53ac7510e2d) (w 0x6c453849a99352 0x159c265899b0a92 0x279e4f387229337 0x6a2392c73d0e49)) (q (w 0x96c0b5820701b6 0x29de03089ec94e3 0x40a4cdc5eb1335 0x2c43594a798112) (w 0x1c5c38c8293085e 0x5c44f784d50f7e 0x266c42c889f103e 0x24e20b8c4cb0a92))) (q (q (w 0x1ada359c293085e 0x40407f80870112 0x40609b81290256 0x1f8235bc5490c25) (w 0x1c5e461890b08de 0x17fa4cdc73d0e31 0x94253dc64d0a36 0x68c12d4a7d817e)) (q (w 0x1d943748a288347 0x1d3c3a687510ec6 0x27643a746e98bf2 0x18043a7c5f90c2a) (w 0x28a6493874a93b3 0xf5a4a6c94d0bf1 0xeb4514c5f91452 0x42413d4a7f87ca)))) (q (q (q (w 0x2a0617583248213 0x245a541c9f51231 0xf0a542c5e3129a 0x268a4ddc5f91376) (w 0x2a0c53449a38412 0x1eea543c5f508de 0x2a2605480bf13c2 0x166a53fc5e714fd)) (q (w 0x29fa545c611127a 0x19940044a8d88de 0x47403881028ccb 0x22f2547c1370236) (w 0x35c06f87db151a 0x1c5c53f88c29523 0x3ea549c0d701be 0x36c0688931009e))) (q (q (w 0x2a562f6870e809f 0x2a5454bc0df1181 0xb6c360876f0eda 0x1db63ef8601056e) (w 0x96c2bd85770351 0x21c0484a998c66 0x1b8432f838b0012 0x1b5436c87590e92)) (q (w 0x6cc2a8846d0662 0x135c26981010156 0x1b9c389868f078e 0x1c8c3b787510cea) (w 0x21e21783ad0e3e 0x1bb408083d10781 0x1c643b1873d0d1a 0x13940d884d70e2a))))) (q (q (q (q (w 0x132c204808709c6 0xbe447583450be2 0x16c42b285770af2 0x23dc47a849f0746) (w 0x162440a8895112e 0xbac21783ad003e 0x77c0fd81f90072 0x2a641538277054a)) (q (w 0x6b42ee824f11be 0x1eec306826310de 0xafc54c4087915e 0x23042ef80868123) (w 0x3c406d80df13aa 0x56c3cb87df112e 0x1eec148876d1212 0x21bc09a815302ae))) (q (q (w 0x24e2043c0f704c6 0xb144d741b3856e 0x6cc4848a99049f 0x177c0c288af085e) (w 0x37c4ea82511182 0x225c47b80f101b6 0x10bc30a438b8522 0x6b4043838a8b63)) (q (w 0x54c3ef826310de 0x16d2043c1570f76 0xa940fd865f8746 0xe2c3b689090122) (w 0x1f7c09a860d01b6 0x55c3dd829102a6 0x21bc0d6808709fe 0x75c152408784c6)))) (q (q (q (w 0x21c1c581ef0472 0x1834131886f035a 0x1eec0ad81530fbe 0x10bc30c408782ae) (w 0x237c45785490123 0xa9c2b286328717 0x1b0c39b82db0b2a 0x186448487610ec6)) (q (w 0x177c457842f0366 0x177446f850f0a92 0x1f7c09a80df1182 0x55c3dd829102a6) (w 0x17742ef838a8ceb 0x21c33a89008717 0x3ea043c26310de 0x344498867580aa))) (q (q (w 0x21bc043889701b6 0x454094408784c6 0x1b66109825a822b 0x18aa38ac2c50c66) (w 0x1c662b382db12f6 0x13a043c0871285 0x21c112879702b6 0x13e44b826310de)) (q (w 0x2782043c4cb09c9 0x1c7e1d683e5139a 0x13a39ec74d0bf1 0x2c077404f84da) (w 0x283c1ee497b801a 0xadc38c49af8eee 0x174c0274a9b88de 0x28be13e8a2e809f)))))))) (q (q (q (q (q (q (q (w 0x1db238fc5e70e3d 0x9443cb827d044a 0x3ec01b813502b6 0xc1402a83a3064a) (w 0x1dcc3a886f707ba 0x17644a1864f122e 0x24c44ea80d1075a 0x17b430f889701b6)) (q (w 0x35c3ef82b708de 0x193e2b2863880ab 0x1cdc16d8595054e 0xe2c3b087630d86) (w 0x55c25a87bb0522 0x240431f8907026a 0x143c2a486750c8a 0x19144838901044e))) (q (q (w 0x22bc02a89090c7e 0x24c42ee88df0bbe 0x2a5c44b80db01a2 0x1e52027c04f04da) (w 0x6ca02ac227044a 0x13a33ac291085e 0x98c437404f8ba6 0x13c2e986f784da)) (q (w 0x1b1e36486c6809f 0x1db63bc876185b6 0x96a3cac2b705b5 0x132c2734897854e) (w 0x1c3c4fa83d69263 0x27562f6860108de 0x13c136849f1291 0x2a763008614809f)))) (q (q (q (w 0x205a391c7510e45 0x13c13687518ba6 0x2a7e05889e0809f 0x1cca525c3ad1495) (w 0x2152399c77308de 0x2a86136804f04ce 0x120410984ed0b05 0x96c31a86331532)) (q (w 0x15244a882da89db 0x2544297885292a3 0x6cc42c84ed054e 0x21141488225085e) (w 0x1e8c3c1898d1096 0x13c0d688510f8e 0x99c2e885cf0bfe 0x55c0a9813501b6))) (q (q (w 0x896550840502b6 0xadc300876d0e1d 0x1541488aa38bda 0x1f1c3d1885710b2) (w 0x190c324864d04ce 0x54c0ab815b044a 0x156550804f026a 0xa4421782a712a1)) (q (w 0x5c43d184ed0272 0x13fc0d6884d13de 0x215c42888430bfe 0x21142e7884b0b9a) (w 0x89c55084050ba2 0x14bc290804f10a6 0x15406b80db0f8e 0x13c55084050bfe))))) (q (q (q (q (w 0x1bbc336861882e3 0x5c61338170844b 0x1f1a276c6c90d21 0x10bc0d9866d81ae) (w 0x210c4f787a30522 0x35c4ea87c68d23 0x215c34888588ddf 0x19243218055009e)) (q (w 0x1561338aa102e2 0x154550804f0d61 0x37c423405584ce 0x99c02a804f02e3) (w 0x189202ac04f0e8a 0x99c02a46918c02 0x1ac6200898080ab 0x13c02a82670fd5))) (q (q (w 0x1562f3899e809f 0xc92387c6010e1d 0x1d1607b83d9060a 0x260643882910f49) (w 0x1b324cfc2a70c69 0x1b36179833113fe 0x18d24f7c5490a9a 0x245a4ffc1dd0582)) (q (w 0x7d40c44aa188de 0x11c10841898062 0x6260b48188808f 0xc5a0fac5450b0d) (w 0x15142c1421185d2 0xc0e1738302862f 0x6a20d5c16b0355 0x15142c241a982d6)))) (q (q (q (w 0x157e2a1855e8b07 0x62a2b0c5430ac1 0x15144e3418b82d2 0x161e0b489a28b0b) (w 0x155a358c64d0d61 0x14ec2aa45578a76 0x65e0b181968aab 0xbca122c1650489)) (q (w 0xb8418542f385be 0x5d60b081748617 0x15d2178c2df05e1 0x5840bb45758a7a) (w 0x268e02b89c482ef 0x28ea4e2c81f13ad 0x17ac49749c787c6 0x243e2f8890e93af))) (q (q (w 0x1c3a4bcc5ef12f1 0x178c4ec470f8bda 0x28ee2f68aa093b3 0x272a4e9c23313a5) (w 0x150c4fc49cb85ce 0x26b61f189ac93f3 0x185a4bfc50112fd 0xf8c12546178856)) (q (w 0xb4e1f182d28497 0xe2a536c42914d9 0x17c454d438b8ba6 0x1c662f587189537) (w 0x29924f7c53b13dd 0x198c0044a658a7a 0x2632e80088cc7 0x73a32ec6a1039d)))))) (q (q (q (q (q (w 0x1aac12241cf8d46 0x91635682448d43 0xcc213ac6bd04e9 0x1b5c19846a38daa) (w 0x1ab636d83308d57 0xcc235ec6dd0661 0x1d0c2e543318dbe 0x172e3a385ca8dab)) (q (w 0x1a2a305c75d0c15 0x1d8c36a468b8ede 0x1a2636486888dab 0x197213ac6c904e9) (w 0x1d64351465d8eb2 0x263ad80088d47 0x1aaa0e7c75b039d 0x1d2433c46ab8eb6))) (q (q (w 0x1a563a486948cf3 0x1a5a364c7490da1 0x1cc439746978e62 0x1b5e39887268da3) (w 0x1ab2369c7310da5 0x1c0c33d46ad8e62 0x1a0e38186828cf7 0x198a36dc7030dc9)) (q (w 0x1c0c35e46638e06 0x1a1635f86848d7b 0x19ca33ec6bf0cf9 0x223c00e46738d7e) (w 0xcee19d801c8d7f 0x72173c2e70039 0x223400e46dd8fe2 0xb7616e801c8dbf)))) (q (q (q (w 0x72174c2e90039 0xd0400e4335866a 0x1b96413801c8683 0x72381c8830039) (w 0x226c00e472790ee 0x1cc644f801c8e5f 0x723a1c8930039 0x217400e474790f6)) (q (w 0x1d66443801c8e93 0x723adc87f0039 0x1e1c00e475d9086 0x763d4801c8ec7) (w 0xd1200dc01b0689 0x441a2476f8fea 0x5e00b83448023 0x1afa1a2c80f0edd))) (q (q (w 0x57c36e46bf901e 0x1b7e40686de8dbb 0x1b9216ec7f305b9 0x201438146e58fce) (w 0x1c9e3fc87268e07 0x1cc2397c81b0e5d 0x204c3a14731903e 0x1d1e3fe87468e87)) (q (w 0x1d623a4c7ef0e91 0x20043ad47599012 0x1d763f5875c8eb7 0x723b1c77f0ec5) (w 0x17ac4bf401d8f3e 0x1dfe0a08a0a8edf 0x27ba1c5c38b1285 0xa343de478785be))))) (q (q (q (q (w 0xbec19647a98516 0x26923f7c3a30a4e 0x23dc00880170036 0xe8c17f832c8fe3) (w 0x34417347f58a4e 0x3444d2480581b6 0x7b40c5480981b6 0x14944d1880d8386)) (q (w 0x14cc19541a18342 0x9a441f480f8746 0x11a435e481384ca 0x159c426481f88da) (w 0xabc439482790a6 0xba41944843856e 0x217606880db100a 0x21de429850d1095))) (q (q (w 0x21ee432850d10d9 0x21fe2f383e51231 0x220e281850d11d1 0x221e14682910f45) (w 0x22362408395097d 0x223e177806f0d0d 0x70c12d82bf0b0d 0x161e0cf851f038a)) (q (w 0x22c0948a790255 0x344372408b8256 0x3443ae489381b6 0x67c27a489b81b6) (w 0x14a44bfc577113f 0xbc636582f093df 0x282e12881890249 0x24a426a85bf0c21)))) (q (q (q (w 0x2a45184a799246 0x259449183c90782 0x159c0c784e48793 0x116c4df4a318996) (w 0xe0c1c38330937f 0x1af439585569543 0x1cae4ab84a48aaf 0x116e20d845b137e)) (q (w 0x2a96289850f11bd 0x2594499891f0785 0x2a9e25287070e0a 0x28c2554c567010d) (w 0xc341ed4a318bde 0x4400b873087b7 0x17404e4aab91fe 0x159c2714aad80ee))) (q (q (w 0xe1c2554aaf8996 0xae615c86269563 0x5840b384d51005 0x22642a484d29567) (w 0x2ad616f82e51102 0x229455bc6010d6d 0x108c53c4ab99162 0x181430a4abb8a92)) (q (w 0xf02143c287157b 0x155255fc2e305be 0x155629d86a30e52 0x1b861c686a30dc1) (w 0x18d2394c31107bd 0x14fc26a4ac1858e 0x2b1626586d49587 0x2b1e2a882ed0ccd))))))) (q (q (q (q (q (q (w 0x1d4a55ec2831579 0x132c2694ac99336 0x150429e86229597 0x2b3e1a984d2959b) (w 0x13ca568c5df1161 0x15dc28e8ad38622 0x2b5e1d3832695ab 0x2b0a498c5e51261)) (q (w 0x78c3094ac38a76 0xdc17341e38aa6 0x154c50081e295b3 0x6c00b870283c7) (w 0x15dc32b4a018022 0x21a56dc6350c72 0x17645684add8bca 0xd761ae830295a3))) (q (q (w 0x18c20b4c16915b1 0x1c943a94ad98af2 0x2b8600d82e895bf 0x2b8e28e857709e9) (w 0x6c00880170e8d 0x17ac2ba4ae5917a 0x18d2573c6270c52 0x18245734ae9849e)) (q (w 0x1aac4ca872d0556 0x18ac2db862895cf 0x112c21d87f08c53 0x18ae4f386288897) (w 0x1ca2501ca0309a5 0xc441954aeb87d6 0x1fc2577c51d15db 0x245a578c3910736)))) (q (q (q (w 0x15dc318472b8e56 0x27f257ac64115e7 0x6c5554af78c02 0x10a42524aab91fe) (w 0x151431888fe95f3 0x2bf6211887095f7 0xf261e4827d0cd1 0x199e21185490ccd)) (q (w 0x2b86186831315c1 0x23cc00d80170e85 0x166c38584a695ff 0x2c0617c832c8e17) (w 0xcaa581c6030c21 0xc0c1944b0580a2 0xb41914b0786aa 0xc0c1914b098656))) (q (q (w 0x259e4b383c29617 0x85418b4b0d894a 0xc92587c6350c62 0x255c3114b118082) (w 0xc0c1924b13894a 0x2c5e3008622962b 0x18ca58cc5790ac5 0x5d426b4b1b8592)) (q (w 0x2c7e55f8874963b 0x291c119822d03b9 0x2472590c5770b5e 0x24a44b2855105da) (w 0x2c8628f8b20923b 0xf7a591c19904b5 0x14742794b25890e 0x147c4bf4b278aee))))) (q (q (q (q (w 0x18e42b284e492ff 0x24a44de86150b7e 0x17942fc874d0e96 0x16ec2e0874e9653) (w 0x16dc4dc85f88b77 0x1d3e25289fd0e12 0x187c279812109e9 0x115419b844e9657)) (q (w 0x11564b68754889f 0x208232dc3e90cb5 0x18407d80c304ba 0x35406b86e51046) (w 0xe3c2634b2d819e 0x2cb2241c483165f 0x173441d4b2d880a 0x159c30081309663))) (q (q (w 0xc5c31941318bd6 0x29dc35987a09667 0x37c44988291056 0x24a435b46b38ba2) (w 0xadc3594b358ee2 0x173441d8643107a 0x84c31946b38806 0x1243b781a9107a)) (q (w 0x20c4417825b031a 0x1acc2ff85210a56 0x208c2e6883b051a 0x1ac441b840304ba) (w 0x1652359cb2d0f8a 0x20c62a486b705ae 0x1acc59bc5d31041 0x224c52b88208d67)))) (q (q (q (w 0x19c07d8b39817e 0x4f43d0878114ee 0x29dc59c4b3b8272 0xde41084b3981f6) (w 0xcb419280970a42 0x37c06d8035005e 0xd72017c0671126 0xcac19280970a56)) (q (w 0x30c372804b008a 0x208c12e8821018e 0x19c07d80a5005e 0x20f2017c403074a) (w 0x1924321883b0cea 0x2cf612e8b3686bb 0x25442ff852b105d 0x2084146842f06ba))) (q (q (w 0x314061882b1052 0x2ce43d0889301be 0xa9c358883701f6 0x173441d87c51676) (w 0x2cb43598b3d1046 0x184449435d8806 0x8a459e882306ba 0x1ac441b802f0f02)) (q (w 0xd761ba8210805f 0x1ace2a486011315 0x262e1f283ad1375 0x26ee03080c301f5) (w 0x20844dd88931219 0xbc41c840304d2 0x2cb61348820805f 0x243412e8b371071)))))) (q (q (q (q (q (w 0x13fc2ca4b379046 0x190c31985ff0aca 0xa9c15b873b107a 0x10bc30c89510ece) (w 0x174441788290a92 0x8a441d82910b9e 0x2ce635888370b9a 0x20ac2f383e50bf1)) (q (w 0x18643b289b901be 0x2a6259dc5490a1a 0xadc41e80db0c8a 0x19a259ec7e7054e) (w 0xf943a28b3f85d6 0x1b0449380df1056 0x24a430a85c10b6e 0x10bc14884030d86))) (q (q (w 0x1ba23a2c1570f42 0xe42da82eb09fe 0x61412881f903f6 0x20f43228a99049e) (w 0x20ac2f383e51272 0x224c06f80db01ee 0x1d1416d821901e2 0x2cec41b83a3167a)) (q (w 0x20bc4148291085e 0x17642ee85df1076 0x2ce441c87e7106a 0x55c3d0815b0f02) (w 0x100c09a81530f8a 0x2ce441c82691042 0x1f143d08781166e 0x4d40a9815702b6)))) (q (q (q (w 0x20e2017c403005e 0x37c415418584d2 0x17e43b489e483f7 0x1ba64b2874d1366) (w 0x25e23a2c0d70f89 0x15642da493988ae 0x5b4337824c93cb 0x152450186189533)) (q (w 0x25541eb4a03851a 0x7ea59bc4a512ab 0x27ec3b84b3988c2 0x17440c249fb8c02) (w 0x2cee2e089fc830b 0x2f459ec05901f5 0x4ec09f87a10f02 0x4d444980d70f8a))) (q (q (w 0x18643208a209683 0x1c1c3008929107a 0x7ea510c4a513fa 0x20bc51081fb87c6) (w 0x288621185ff0b9e 0x1da44b681fb0949 0x20bc41b85490c32 0xa34510852b0a5e)) (q (w 0x20e40c288290846 0xbc416814104d2 0x2ce413488391662 0x17fa0c2c02f105a) (w 0x6143a241fb8c82 0x14ae1c4859a830b 0x295a03ac67300e9 0x118459b4185830a))))) (q (q (q (q (w 0x1f141d685e70ce7 0x37c06b8b411056 0x20e4211890d07d2 0x20b42ec85d31076) (w 0x20a40c28821005e 0x20de2b386288e8b 0x3ea510c2b708ca 0x170459b4a578082)) (q (w 0x243259cc9fd1663 0x2d0623087c501ae 0x61441085df0e89 0x1d162bb84f2830b) (w 0x20ac0178b411059 0x614203883907ee 0x2cdc06b8a509683 0xf84017882d121a))) (q (q (w 0x179c1fe8829075a 0x101c41c83f71056 0x20ea415cb41030a 0x20ac211890d8bb2) (w 0xff4414802f105a 0x1b2c179402f830a 0x284c30c42f38cb2 0x20e40178b2c8d97)) (q (w 0x128a017c185080e 0x179c23085f908aa 0x13cc04a84f4830b 0x50423084a89057) (w 0x29463a585f89427 0x245a596c92707ad 0x85436c4b418bda 0x2d0e2f889188db3)))) (q (q (q (w 0x1dfc38285c11659 0x6a23bfc5ed0952 0x8642ca4b2d8092 0x28242524b458aca) (w 0x270e2f589c29413 0x4a25a3c5ed1495 0xa4c49b4117822e 0x166249bc601085e)) (q (w 0x140426a4b498452 0xec459b4b4b8996 0x18625a6c41d08b2 0x2b242fc492b9256) (w 0x22042868ab51593 0x27b602f89ec969f 0x21025a8c5cd1131 0x2d4e42d825d0ba6))) (q (q (w 0x26ba5aac423157d 0x51c25249af88de 0x2d5e1f1845f084a 0x2cda5acc42f157d) (w 0xf325adc4610276 0x2252065c0cb05fa 0x216e42d8b5304ca 0x43e0ab8153021d)) (q (w 0x2d4e2bc84810c6d 0x281a585cb091615 0x18d2503c2e505be 0x174444a463b8c76) (w 0x2d7e0a084a496bb 0x2d86188852106a9 0x25e25b1c5cf1101 0x283c3bb8b658c02))))))))) (q (q (q (q (q (q (q (q (w 0x2da602583de96cf 0x249626989250b25 0xf8c5aa84230449 0x17444208875051a) (w 0x22645b185490ba6 0x174443a42258b9a 0x140c2fc4b6387c6 0x2db62bb85aa96d7)) (q (w 0x15823fac0610fe9 0x56c07d4b6f83fa 0x2dce23b841696e3 0x22422d9c28f0b65) (w 0x14c42ff4b758a62 0xa3430c4b778c9a 0x2725bdc76916f3 0x118450a407d80fa))) (q (q (w 0x27364e683c096fb 0x225413485dd1081 0xe8c1964b7f8b9e 0x2e0e06b87ca9703) (w 0x70a5c2c85b08c2 0xb1c3e54b87833e 0x115c23085650c72 0x28141e984e3113a)) (q (w 0x22623e5c927137a 0xf4a5c4c89d05a6 0x17e43a58927170a 0x22542f383e70a1a) (w 0x220417182e1044a 0x34416e422596fe 0x9a4420817f01b6 0x20940cf806b0386)))) (q (q (q (w 0x1d2c2fc84ff0a22 0x22145c283d3124e 0x179c42d82e305c2 0xb843794b8587ce) (w 0x29441f385e705c6 0x179c1f38b850a06 0x21d45aa8b508de7 0xb843e586e70ba2)) (q (w 0x17c442d82e505c6 0x29463208b888f97 0x21d420389630b9a 0x1f2c28285d1104a) (w 0x17fa3e5cb6305c2 0x21d417085cd14a2 0x101c442851b0ba2 0x224437988950f96))) (q (q (w 0x8965bf8881044a 0x17e2379c0df10b5 0x37c43c47cb95be 0x89642d8225110b) (w 0x281c55a8b751049 0x29da503c4ff1102 0x10bc1e34a5182ae 0x2ad616f82e30162)) (q (w 0xb7455a8a510f4d 0x1c6c4d980db01a2 0x173444c8405140e 0x2dfc42d822510fa) (w 0x174443a85d31082 0x24cc3878b8285bb 0xa3430086b70ebe 0x19343218891113a))))) (q (q (q (q (w 0x174c42082dd0bfe 0x173444c86f310f2 0x2dfc440885b080a 0xcb216ec22510fa) (w 0x20941d186f380d6 0x220428685111122 0x2254112887d16fe 0x9a444a471b85ba)) (q (w 0x13fc38d482585ba 0xf1421780b48e37 0x19ec43a8b1f1132 0x5d434c85df0bb2) (w 0x248c26984d703d2 0x1c00182e312ca 0x2dfc44082e505be 0x2212001c8251082))) (q (q (w 0x216c16e88950bce 0x2254001873c800f 0x2212001c00705ba 0x216c16e889507ca) (w 0xb742ef887485bb 0x1c6a16ec8251082 0xb96112887d0806 0x89443e804f0005)) (q (w 0x2d72001c2dd05ca 0x177c42042e584d2 0x176444c42e585ca 0xf140588b591082) (w 0x1bd40ab89650f4e 0xb401a83d901f6 0xb8406f880510f2 0x216c16f82e30fe6)))) (q (q (q (w 0xb9443a82dd0006 0x89443e8403000e 0x1e23e86308007 0x70a016c48115b1) (w 0xc92112c52500c6 0xe5458c405d80ba 0x1c9a16ec6450666 0x22ac00b80110036)) (q (w 0x426160810885c3 0x8d411781dd052a 0x8d61068582845f 0x712171c307138d) (w 0xc0a172c19b045a 0x285a1e5c0350796 0x19ee2128a110276 0x24b227dc57709f5))) (q (q (w 0x65a34cc4230c02 0x80627184e70402 0x1c6e2a48ac909a5 0x1cf621186011625) (w 0x1e9e0a481410ef9 0x1fce05680b30cc9 0x18ca412c4230cd1 0x4457f4881849e)) (q (w 0xf9c252488591e6 0xc401381bc9123 0x180414989dc804f 0x5ec11881c0913b) (w 0x14644b541c180b6 0x85c1be83168a33 0xdf606f87fa842f 0x27f2396c72d0ae9)))))) (q (q (q (q (q (w 0x96a496c4290522 0x7bc0de49dd833e 0x25864b084e6940f 0x1f92528c5df0fed) (w 0x9b440a4ab584da 0xf941be4ac98ba6 0x2acc491874d0bf2 0x201c40885490bca)) (q (w 0x14b429285331006 0x294427f8ac90fca 0x20621bec5d3102a 0x1b721bec37d0bb2) (w 0x2ca236ec0db01a2 0x20742178a7f08ae 0x140c14a8a8d0f3a 0x9f440382590332))) (q (q (w 0x2e1c0e1881907ca 0x17c2ec87f704a2 0x1f042ef80c302fe 0x37c06b86dd0ff6) (w 0xdf4405815f02c6 0x174c40a85dd1006 0x5fc01481c282bf 0x20540af8ab482c7)) (q (w 0x115c514415f8ba6 0x26a1bec5e70c72 0xf5a36ec3a902b6 0x9943f6480b92e6) (w 0x18ca0afc81502be 0x18ac27249738aee 0x180422f86228c57 0x57e2e9815e9453)))) (q (q (q (w 0x29460af82690fd1 0x99c3f24a8d902a 0x29442e888149567 0x15dc59547f78fee) (w 0x2c42178a66956b 0x1fa40b081650526 0x5945334ac982be 0x5860af87e902c2)) (q (w 0x1fa42ff85351565 0x2054533c40702be 0x1d7c35b4ab394a2 0x207440886010e82) (w 0x59c0b286430c9a 0x52c33987c082cb 0x99c3f289df026a 0x58456480a90f3a))) (q (q (w 0x5943ff842307c6 0x57c3f4828d075a 0x2acc3fb8a51102a 0x5842e7880282c3) (w 0x26220b0ca51102a 0x100c5c041658806 0xd7c0fe855e82cf 0x157e201896883fb)) (q (w 0x2a323cec4211561 0x5860b088190b9a 0x10c23e0c3710991 0x146c55a44318696) (w 0x96c3178a668fef 0x1f9429a819f1656 0x1fb40af87e904ce 0x20742f388150bea))))) (q (q (q (q (w 0x5842f888070bda 0x97406f87ec82c3 0x5843fd815f0fd2 0x586182832882bf) (w 0xf2a1afc35f16dd 0x18f44b943cb86b2 0x1fa61fc87ee8fcb 0x24c23f6c6451119)) (q (w 0x140c56e47ef8a06 0x1ffe1fa8b608ff7 0xb923fac4030fe9 0x142451842e58a3e) (w 0x201e2808aae9007 0xb72408c42b1239 0x2c0d042dd867e 0x155e29d85568343))) (q (q (w 0x1c6a40ac5e71315 0x2bc447471b8a1a 0x78e0f081e29033 0x1dfa405c5ed1015) (w 0xcf424d477f88be 0x9b40174497892e 0x201e2f588068937 0x68240ec5ed1451)) (q (w 0x10ac563405780ae 0xca401a8b068343 0x20e40348796911b 0x18ae2f5862a911f) (w 0x247620d84210661 0x18740fec1fd0249 0xbce0af82f29263 0x13224b4c63f0c61)))) (q (q (q (w 0x286c4f044c9874a 0x25ce2e185c90c2a 0x26262f385f111d5 0x12fa4c5c8db1401) (w 0x1f82500c3a307f2 0x28a64388a1b81ae 0x28c6029819d0385 0x11562fc84550955)) (q (w 0x4e009800b0199 0x11c6355870108e1 0x25942158a1f0781 0x19dc05a47019252) (w 0x2cf232cc15f0cb2 0x118446246778186 0x117c3f14a1f88ca 0x218250fca1f0fa2))) (q (q (w 0x2302528c5e70bd2 0x2946528886f0bea 0x299e3be81450f35 0x299c09d813f0ef5) (w 0x4fe3e084c28277 0x26523e0c28f0c29 0x135c26a834f0a96 0xc44516454b82be)) (q (w 0x17617e805c94cf 0x14600580511629 0x57c233846b1329 0x2abe31f8ac0951b) (w 0x2ac6254834b0949 0x40251ec15f1479 0x57c081410182be 0x2a3e0af8a8e8207))))))) (q (q (q (q (q (q (w 0x22532c15f14c9 0x57c332400982be 0x19860af86608ccb 0x1a9a331c15f0cc5) (w 0x57c04546a782be 0x1aa60af86a88117 0x1972352c15f0d49 0x57c0e7465d82be)) (q (w 0x2ace0af8ae6839f 0x1fca4cac15f1329 0x104424a415f82be 0x16f62de8a368fe7) (w 0x265437182210719 0x163c1b282218d56 0xc29e84a91562 0x247425346e383fe))) (q (q (w 0x88c2c7856d0d52 0x2a5a51bc1ff0a7a 0x6740e24ab587c6 0x2ad44c74ac780a6) (w 0x245c483886f156b 0x23b2564c465056e 0x230a56cc5cd1056 0x22c41f18add81be)) (q (w 0x2b7e2e685d110e2 0x1b0c16d86e31592 0x50435a86af12da 0x18244df89170c52) (w 0x1ad615b84650c4e 0x2b7a371c5d7114d 0xadc2328ae7922e 0x2c4e032879095ff)))) (q (q (q (w 0x2c4c0cf80650f09 0xbc12e82291442 0x159456c4b1384ce 0x2c5623289170c52) (w 0x22b2553c91d154d 0x17fc2e888b10c8e 0x2c542b88aa7128e 0x5040e381bf1626)) (q (w 0xbc0018269122e 0x7fc354821904ce 0x189c30486290a7a 0x2bfc29a82b708ca) (w 0x1ad4126816d03c2 0x9a412e8267005e 0x78615b84650b7a 0x22c2553c71915b1))) (q (q (w 0x2c4e2e88aff8b9a 0x2c5615b8465122e 0xf1a58cc5cd1205 0x1aa44ca891d05da) (w 0x191c2e788e102e6 0x2b642b885731632 0x159448f84070bfe 0x26fc48b86290a7a)) (q (w 0x259431380030c12 0x159455382db0d86 0x2c5429a89170c52 0xbc35a824d03c2) (w 0x504134825d04ce 0x78615b84650b7a 0x15ce38c852511d5 0x15cc38cc5331201))))) (q (q (q (q (w 0x1940cf81bc8ae7 0x8a4510879711d6 0x5b42b982190e32 0x99c01786b5049a) (w 0x97413481e110de 0xadc0a084650b7a 0x71c02f88088ae7 0x269238cc86f0432)) (q (w 0xca205bc0b7017a 0xf8c18288af05fa 0x288642e83d707ba 0x2a5c51083e107ad) (w 0x249c232806b136e 0x15cc38c82db0d82 0x9340b681e110de 0x974133802f0d6a))) (q (q (w 0x16f448f814104d2 0x219a0f0c2b708ca 0x4a22b9c8650a06 0x10c405686b5820e) (w 0x1a8c34286ff022a 0x12a455883650662 0x1a2c29e8115894a 0x10c6362896d0d82)) (q (w 0x21bc55a83d7152d 0x27ac134825d120e 0xadc2328917123e 0x97456481148d8b) (w 0x1b14347870904d2 0x18a429e81410006 0x189c30489bf122e 0x4560f082b708ca)))) (q (q (q (w 0x65a347c267005d 0x28401e86630d3e 0x1ad201ec1290256 0x28600186610cfe) (w 0x119412e8ae70229 0xd9448e467f856e 0x1a2c38284a50952 0xc29e815f0142)) (q (w 0x28605980ad0162 0x8862548ab10441 0x1454273803f0255 0x15d41e0803d05da) (w 0x1b4436b86ad123a 0x4a408386810d0a 0x1c142768965137a 0x50411087110e0e))) (q (q (w 0x2b6201ec1ff0a7a 0x16fc050803d0ae2 0x2cc05680b10bee 0x26fc31386090006) (w 0x247c31485650282 0x14d415b8465122e 0x13b434186b4807b 0x28dc11187110d4e)) (q (w 0x50405880ad007a 0x189c30489bf0a7a 0xadc31481ff0006 0x10c416d8b1308ca) (w 0xc12e82670d1e 0x26fc48b86290282 0xadc23286270c12 0xf633f811503c2)))))) (q (q (q (q (q (w 0xfe46080df10dd 0x22e2050c5231055 0x18a42b280a101be 0x119401e85eb0bda) (w 0x2844334107856e 0x17ac3148565020e 0xadc232803d0bde 0x178c2f6803f0d1e)) (q (w 0x71a01ec03d0bde 0x86401fc53500d6 0x41e2e688708143 0x4562e8885f0846) (w 0x6ac0e885cf0315 0x78601b8095009a 0x45623281150949 0xf8419681e10655))) (q (q (w 0x108c56f41e180d6 0x8862e8885e83ff 0x7841c084a703fe 0x14d4123806b038a) (w 0x25b423280a1022a 0x97416d82190eee 0xf43bc86c70d1e 0x6f2050c141056e)) (q (w 0x14d43474115831a 0x129454e8ade83c3 0x16141ad85ae83ff 0x67c0cc80370606) (w 0xcb419585cd0ca6 0x1ac01f85ff038a 0x10c62e884070b9e 0x14562e680d10e5d)))) (q (q (q (w 0x187c25483810861 0xb6c10c868f093e 0x784232877712da 0xadc01e87790d8e) (w 0x22822bac0a10282 0x3f420b458581be 0xb8406f8129092e 0x108c21883910736)) (q (w 0x17fc2e68adf0ca6 0x10642e8857507c2 0x187c05081e103fe 0x13b4232849f024e) (w 0x1ddc4b687711252 0x1a3c12e82db0432 0xadc01e87790d8e 0xbf440440a18282))) (q (q (w 0x22bc06083cd0253 0x2a743dd84190846 0x7861f0886f113a 0xcb41f18129115d) (w 0xf84186836f1182 0x3440b4412980d6 0xf8409481ff8652 0x37c108412980d6)) (q (w 0x67c09481ff0863 0xf8403581c7038a 0x4a610c886f158e 0xc241e2815f0661) (w 0x116c4e383ad05c6 0xcac193894705d6 0xc06f88c10422 0x57e47585eb11ea))))) (q (q (q (q (w 0xff401b84db0605 0x7fe035832b064e 0xc1418683d51181 0x67c0af833303fe) (w 0x2b1c03581c7038a 0x4a42548ab10702 0x27ac3b8896508ca 0x8643bb896d0ee6)) (q (w 0x974437868f05b6 0x1de436382690142 0x4a60a082b7007a 0x23ac48085911695) (w 0x1dc449185250a66 0x2aa20afc52d11be 0x6f448085eb031a 0x1494035853311d6))) (q (q (w 0x57c0b681ff89fe 0x1dcc391852d11be 0xee44c7415f8432 0x7fc265816d09ae) (w 0x14b429288df11d6 0x12a425381e1120e 0x28409484ff02be 0x864134825d0d1e)) (q (w 0x24a4391896d05b6 0x1dcc3bb86c71246 0xadc01e87790ee2 0x18aa01ec14108ca) (w 0x28626585670a02 0x4a622c841b1619 0x6c00880170eb5 0x1994198415f919a)))) (q (q (q (w 0x7fe0a38af883c3 0xae0e2802b037d 0x164a0c3c18709b9 0x24cc2b6862306c6) (w 0xb8e3a9873b0e96 0x75e0e881d70541 0xa8622e84591449 0x2d7a24bc24f0c71)) (q (w 0xff41e644db8846 0xc922bac2fd018a 0xa617e83cd0052 0x164651286c90615) (w 0x1afa33fc0a501f5 0x1a16068868381b6 0x1aca345c601125d 0x37435f469f8ace))) (q (q (w 0x1b162a789948d6b 0x3ea364cb2d04b5 0x31c2af46d1818a 0x1b5e18283d4818f) (w 0x165237fc5d711f5 0x30c35f47098a92 0x13c01747198172 0x1474292823a913b)) (q (w 0x21aa48ec1d903aa 0xe9411e491f84ca 0x974428492f8656 0x21ac4dfc5d3131f) (w 0x19341d485aa938f 0x150c2a2882b119a 0x18e416387da8753 0x28862a2845708c2)))))))) (q (q (q (q (q (q (q (w 0xea451bc49b11ed 0x7640ea823b0472 0xea428d8a368753 0xea60ec81d50476) (w 0x227a553c26910a1 0x26fc47b4aa98a8a 0x247455449bf84ca 0xea61d489bf10d6)) (q (w 0x24ba48ec9bf10d5 0x12c108492f901e 0x16a42cd88f2937f 0x247a55ac2190702) (w 0x17041be4ac781ae 0x18fc47988fb0d6e 0x18e456384950c8a 0xd0c19f85450c66))) (q (q (w 0x17e43a68929117a 0xea447385e50a06 0x23340b1855e958f 0xb1c3ed81410d0a) (w 0xb6c132813510d6 0x214410c8ac7054e 0x17e43ab86c704d2 0xea447385e50a06)) (q (w 0xb3606b82cc82c7 0xb2e0ed81d90596 0x994563c25b10d5 0x236a0b1c1630596) (w 0x245434242cb8bba 0x23ec14887b7123e 0x58c13e88510bb2 0x58e13488510596)))) (q (q (q (w 0x7960f281eb09a9 0x58e0b180df123d 0x203a35ac0d30d69 0x31c0ad823d137e) (w 0xf9c1f288cd1156 0x70c0bf86b5117a 0xcfc0ec81d500d6 0x31e0b183e10752)) (q (w 0x58e28185db11b5 0x1a063c0c7154d 0x176442840078a8a 0x80c4ca46b584d2) (w 0xcb439d8ab49593 0x2b66202895e956b 0x23da56fc5d310a1 0x2ad2573c0c7080e))) (q (q (w 0x1864175876700ca 0xa3426584231406 0x236c45585010a92 0x1744479823d10a2) (w 0x17fc32085d30b9e 0xea447381d903aa 0x173447d8ad9119a 0x2ad606388f715ce)) (q (w 0x21aa34fc5010d3d 0xb3412d4ae784ba 0x70a166c1db03b2 0x271a57cc05f02fe) (w 0x2ad406388f7059a 0xb362e988f6818f 0x271e15382b1158d 0x265255ac0670655))))) (q (q (q (q (w 0xfdc55a4ac7851e 0x35c06f8494956b 0x126a589c343067e 0x99c4284b15818e) (w 0x2c5447b8b198ba6 0x18c2063c0c7106a 0x2c7e2a28b159626 0x127c58f826310d5)) (q (w 0x99458a886a963f 0x23da58ac49f0a8a 0x2c7c41a8b150a6a 0x1ad432b4b15818e) (w 0x18e235ac53511ee 0x1ad411d4b139626 0x75424f8b150b4e 0x1a0a35ac0c703b2))) (q (q (w 0x99443580b90186 0x9a4152885104a2 0x1a0e0ed81d50226 0x214458ac0bf0abd) (w 0x1a0c3db815904d2 0x21420acc1bb119a 0x8ea0ddc2690bba 0x18fc47b823d02b2)) (q (w 0x7640ea86430b4e 0x56635a88cd018e 0x177c22b8a7f1155 0x151413488510c62) (w 0x1c45e80c709fe 0x1e35a88cd02b2 0x23dc0acc5351139 0x31c35a88cd000e)))) (q (q (q (w 0x14d43478ade800f 0x2a4445545a7818e 0x21ac42886838bbe 0x31c27f826504d2) (w 0x1c47f85a711ee 0x31e0248210800f 0xf9c46683a50656 0xf841d4833f079e)) (q (w 0x8ec0db81b9047a 0x169e00381d903aa 0x1ad602480df0355 0x2a4600383a903b2) (w 0x203a2d3c5a7117a 0x22f41f388cd018e 0x169c1f083a9067e 0x1ad4003849b036e))) (q (q (w 0x31e00383a903b2 0x10e02181b70351 0xea447385e50bf1 0x169e3a581b7818e) (w 0x26f43f78305125d 0x7541fc81b70e96 0x58c0ec8043031a 0xea447380070372)) (q (w 0x24be24d85db11b6 0x18dc30782a705b5 0x102c1a984570aaa 0x134c22a84a903d2) (w 0xbac1c085a909ae 0x222c2a283290656 0x132c06380430432 0x1d3449187570d8e)))))) (q (q (q (q (q (w 0x21c1b5875512da 0x26f43f783050bca 0x6e40b181b70e96 0x239c24d85db11b6) (w 0x524003818d0752 0x162449788cd0f26 0xff40ea81d9047a 0x1c6c37f45a991fe)) (q (w 0x10c1fe832905d6 0x26f43f7830503b2 0x6e40b181b70e96 0x23cc2f28007031a) (w 0x132c06385a9046e 0x239c24d85db11b6 0xa0c16d45a98752 0xd4c3108a650aaa))) (q (q (w 0x115425481e90816 0xbac1c084d709a6 0xff40a483290656 0x76402182191116) (w 0x1d5c36384cb018e 0x1d544b6874d1246 0x1e4c3f783050ae2 0x21c2b388f3046e)) (q (w 0x17940db874b137a 0x1c0c681b902c6 0x239c2d485db11b6 0x203a0f4c49b0752) (w 0x23cc0f488cd07f2 0x21c3f78567060a 0x16a40db874b137a 0x126c2ed816311b6)))) (q (q (q (w 0x7640038043031a 0x58e1d488e70bca 0x203c11c80510351 0x75426687ef060a) (w 0x10c0c688e70672 0x58c0ec83a9000e 0x6ec46d40518746 0xcaa0d4c8e70a06)) (q (w 0x8f411d83a50372 0x76402181d500a2 0xea447387ef060a 0x169a028c007031a) (w 0xb2c2818051137a 0xea4473826910a2 0x2652028c8cd0806 0x12435f41e98ad6))) (q (q (w 0x24c06780bf0072 0x51c3c987db0f6e 0x6d419381490282 0x1d2c4de87ef060a) (w 0x236c0288503036e 0x6e40c688e70376 0x7641d480070086 0x2b2416d409385d6)) (q (w 0x186404986030aa6 0x20444128abd0c2a 0x9f42ec88fb0846 0x21440ce871904a2) (w 0x99413481b510d6 0x21c3f7836b0936 0x1d2c3638929137a 0x140c0db87570e9a))))) (q (q (q (q (w 0x22ac02881bb11b6 0x14e42f280c702c6 0xea447382191116 0xb34028c007031a) (w 0x108c1f184a48127 0x58e049898e818f 0x6de02885fd11ed 0x6dc2e7888d01f5)) (q (w 0xea4021833f0422 0x21ac2e8819d03b2 0x23dc00381b902c6 0xea435a813500a2) (w 0x2c4a021c00703b2 0x1f6c55188ff12be 0x23ec14680d704b2 0x6e410c85450b9a))) (q (q (w 0x21ac0498851000e 0x10c02888f702c6 0x23dc2fe8a91117a 0x14447b8a6100a2) (w 0x2b7c34780070372 0x184a003c05111ee 0x5b401f40438c02 0x18643b28a751696)) (q (w 0x23ec14680070a92 0x173c46d40518b9a 0x214434780510127 0x23cc45584230ba6) (w 0x23ec53086410ba2 0x151441588e70b9a 0x97406b886a80a3 0x2144146803d0fb6)))) (q (q (q (w 0x23ec02888ff0ba6 0x2aa457340518b9a 0x1a2c0c689c682c7 0x58c47385eb0ede) (w 0x180435b875f1266 0x2144146864311fe 0x233432688f30ba6 0x29842e688fb00a2)) (q (w 0x24c2e988510d1e 0x24e20e8a6480a3 0x275a0b1c45f0945 0x1dd435b859505a2) (w 0x26f439289290e6a 0x18042b385490e42 0x20d429a8050836f 0x6b434740519632))) (q (q (w 0x12a420e8aa08373 0xa1430941bb894a 0x18044e141d98c0a 0x2bec16384948473) (w 0xd0c19f85450c66 0x288447f423b91fe 0xaac353423d88be 0xeb43804285856a)) (q (w 0x14434188f6856b 0x9440ab82a48597 0x30c02f817f01f6 0x21ac20186850bb2) (w 0x76c0ea889d04ca 0x2a9c466805111ee 0x1e4a0eac05111ee 0xe041d3895d0292))))))) (q (q (q (q (q (q (w 0x16bc0ea805111ee 0x1c2a185450a66 0x2a9c16588fe800f 0x23dc48f805111ee) (w 0x14451b41db80a2 0x1d544b68006854b 0x179c2ec86570bf2 0x8f402888f707ce)) (q (w 0x76c30f83cf0476 0x2a9c15281d5093e 0x1e48e805111ee 0x247c00380df1179) (w 0x6a2003c05111ee 0x23dc00384ff1552 0x23dc48f82a500a2 0x1214557400780a2))) (q (q (w 0xbb456783c080a3 0x73435087408353 0xdac58b41d58a82 0x7520edc46b07a6) (w 0x154c30941d58a7e 0x8f630286128477 0x28fa152c60b0e81 0x2162165c53b0a82)) (q (w 0x1f1c42b884900a2 0x198c12242cd907e 0x180415a833085a3 0x8ea19cc46708d6) (w 0x6bc043423b851e 0xcfe06b87d2835f 0xd0e28e83a30645 0x1f721d4c33f10c5)))) (q (q (q (w 0x69427c448581ae 0xd841b58592834b 0xae630482b886c3 0x9ce30482730c4d) (w 0x289228bc5170e89 0x1a9229cc42b083e 0x233a2a1c2a90566 0x1e6a2a2c63f0c7a)) (q (w 0x5ac12d455582a6 0x169e06d875a82d7 0x23822d4c0db0e5d 0x7722d7c8570bba) (w 0x1c4e541dd800e 0xa6600382988c13 0x158a14ac0070529 0x1c1274563800e))) (q (q (w 0x182e00389fe849f 0x422c3c0070b0d 0x1c00b4011800e 0x6e003801a802f) (w 0x2b82307c0071641 0x1c5744663800e 0x1a1600388808d07 0x125a117c007045d)) (q (w 0x90c3a04007800e 0xcc41a484aa8487 0xc32c8665028e 0x6b424d4497804a) (w 0x169e06885a68cb3 0x90a350c0cf0e5d 0xc36642438c0a 0x443ae46a5804a))))) (q (q (q (q (w 0x1afe06b879a8d6b 0x177446346ff8f4a 0x1c6651786188e03 0x1b64003476f94f2) (w 0x2fc128829b052a 0x212446a88630f5e 0x6c3a447939002 0x6c39747b78022)) (q (w 0xe641c78aaa8fb7 0x6c00b87589023 0xc2433048358022 0x28941ec80af0156) (w 0x25940d089270786 0x179c1d6874d0e96 0x24a43b741a187ca 0x1dbe2a485f90e9a))) (q (q (w 0x214603585331701 0x203c435c30507b1 0x12fa440c40300d6 0x14cc1d18b810796) (w 0xb7c3ce86cc8797 0x1e762fc875512da 0x1ad600d80170d69 0x14a40be855b09b9)) (q (w 0x222e16481dc82fb 0x17544b4859d1261 0x130a262c4c50c3a 0x21ac19340f581ea) (w 0x179c1d6806b0a66 0x21ae01782eb07ca 0x1d2c49386590702 0x17e43a689650782)))) (q (q (q (w 0x195c1f283ad0bce 0x272455c49f0bee 0x1b9402c8077074e 0x1e0411780cf01aa) (w 0x8be3f387c50f42 0x1e06032853315ad 0x1e3a45ec2eb0f0a 0x1e0617582ed0f02)) (q (w 0x1e3e0bf80770071 0x36c3d387c300ca 0x99437f88bd01ae 0xa8433c80b5013e) (w 0x17741ec83050f02 0x4d40a38149045e 0x196412388ab0956 0x1d2c49380a908c2))) (q (q (w 0xbac55f875512da 0x1d344b283c1004a 0xf941d685e70bf2 0x127c2fb8657102a) (w 0x19e6134866c845f 0x8be11784611026 0x21ac436876f0f39 0x2a432c84550702)) (q (w 0xf04012874b124e 0x179c2fc874d12ca 0x21c440a83e5075a 0x1943c787488f03) (w 0x1bfc3c280cf01aa 0x1f243c081470292 0xf0417588150152 0x179c2fc874d12ca)))))) (q (q (q (q (w 0x19923c0c3e5075a 0x9943c046658156 0x126c22c845d08c2 0x1e3e2ee88648f03) (w 0x14cc3418179139d 0x1dbc3ee806b1382 0x35c2ee8a290faa 0x115c24d878104a6)) (q (w 0xf9440a80a908c2 0x204c117c22f0bce 0x8be230822f0cf2 0x1e06117826510e5) (w 0xf3c11780d7143d 0x9a442c422f8f02 0x1dbc440886c8f03 0x196441188630f1e))) (q (q (w 0x1d2c49388150152 0xf941d685e70bf2 0x21c23c7c22f04ca 0x1e3e3c7879d84ca) (w 0x1f6e00880170fb5 0x21ae13f82890d4d 0xd023c7c78f1025 0x1e4c04f817f01b6)) (q (w 0x57c18481a10cc2 0x161c1cd83911192 0x233c0358533064e 0xbac55f82531002) (w 0xeb41f282470782 0x57e182874d12ca 0x14943dc81a111d1 0x157c440832902ae)))) (q (q (w 0x249c2f3840300d6 0xf041758abf0e96 0xf941d6874d12ca 0xc141b48a2502be) (w 0x9455f822f08ae 0x25941d6849b0782 0x2a43b785f90e9a 0x1e3c2f383e5102a)) (w 0xeb43a5892707b2 0x57e2f383e50bf2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,9408911456361258516642),(4,1769950938648330244),(8,119860593524869),(9,954862087519248519),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,792726454290980997),(20,8117540287063663362181),(21,1044931881915957381),(22,1153061708514468047),(23,1376296),(30,572010483016966175),(31,136901010202788),(33,1711437685778645052),(35,113260906135695),(39,1843241),(40,1148557008301383839),(42,139654620700759),(43,1040456870329131143),(46,7969952820925654245509),(58,15089778950056423038980),(62,62871706577752443885592712),(67,108203214782563847118823462),(69,389300641935232441916208542080817074249745),(72,14020088505352013185053),(73,21104030009139818081447655068085469228),(74,1121523314164293729),(80,38387564200851427920691238),(91,1116979029250982008),(99,106390084249006641502658592),(101,990910679572783237),(122,9445746397716004733077),(128,47522051017481406482645614444041871364),(129,2150128559605231334346751075393563),(131,136901412487222),(132,1148521271623147677),(135,1013429773731586194),(138,792726454156722215),(139,708130115659372115452030607389),(144,1121523314164293758),(148,240187873930778823019364352020),(152,314474553079800153585719427120),(157,711654512695975969),(159,9445746396616225054880),(172,16712016097),(175,1563334037005104007358269155460691801741209355599869550668),(176,1044953873960206407),(177,106390158035981836896362576),(178,1153054010859290784),(179,1085495068646211720),(180,108312969494662),(181,12752183459),(184,100617394241588),(186,10773132750418941878276),(187,10773348923201055662084),(190,1085493417432424617),(194,299612925157454736733852270623),(195,8707908163811694452869),(196,125355601207437),(197,1026919682631049348),(203,10846928735012546469894),(209,127006345191599),(210,1044962120432017543),(211,14093884498192760496183),(212,7221379649562506723196548432937037),(213,1035927981531652230),(215,7261394825205866787613916289900581),(217,4686035995259021262879),(219,108505778346419773464436837),(220,434217),(221,67797767502730360792979215978949263392),(224,8560068465856640852101),(231,1769972931565568044),(234,1022659369385599101623331094546),(235,103915929854108),(236,1711436585125765173),(237,7748727257969816292311925057536079),(238,102266259734690),(240,262470492037476332790507159556),(241,114861087508177387602190381),(242,13134550210374361653293),(244,18777597050402363529304283675741339692),(250,1144045712428351662),(253,1148554810352271576),(254,594282856124500891624589729940),(255,12987070831177568550941),(256,59488916131983744046680402108340305926),(263,140754200363233),(264,1035945575865442438),(267,131957436235919),(272,136901412159542),(274,1040424433796546693),(279,41873237750448439985584822679629389909),(282,1144046262788145329),(284,14093884498193834369118),(285,1711436586065633325),(286,1711436585125773371),(289,124826203092707527279206455),(290,14905230450026009223186),(293,314474552673922235021151223861),(295,1148522920622260386),(313,14093884494344268259387),(314,130870721258093759498174490),(322,1819524075560099884),(323,1711436584052023325),(330,851279847053607069),(332,1139514621251829917),(336,119687567288493311217205314),(337,11806425148020893155345),(338,68629589687874528167707200597950677042),(346,126035128930331057741013069),(348,14093884494344268242975),(349,14093884498192558907423),(357,208915598762037),(358,54406311020664021645164574),(360,163425616602537183589726994436),(361,4686035998007800537158),(366,77078319244940828349309135),(368,981901280825409620),(369,933445177517486532621052477519),(370,1085494515534733448),(371,887298196832829572),(372,896305396087570564),(376,1747442840008957956),(377,30225949706249592599789572),(385,1026937276964839556),(389,1468229558850871302),(395,1080995317645164718),(408,15053020595190753755202),(410,923326993851793540),(412,69294284817881582578131094457100705858),(413,932334193106534532),(415,123157584019486),(416,986377388634980484),(417,8892371098751481725124),(418,119860593524899),(426,1044953874564694152),(430,1035950524204638342),(431,138554573168781),(432,13577312604388730724423),(446,631421358132118751379500752978),(453,14020340713530094747677),(468,123151745204254),(471,15348222542466727428166),(484,8458212976799737115084156371116100),(485,5192893614550836934607905838243976),(490,1540282755513507910),(493,140202229817551),(536,1035941177349038214),(549,9335169515514481582200),(551,1135030266232471708),(554,299617156656100325165124681760),(557,314472436869243447634991497248),(568,2555846082366163931527589801771038),(569,53199193175658590463164552),(577,9445746394416597434527),(578,131953677172766),(587,3925075450783719804250242116860150233167970310),(589,1376377),(610,42540468506031909255980938477977182356),(612,9445746396616224669841),(621,106390084249006641569767455),(628,108203546823956623799140390),(630,3547423),(631,1121489226619396244),(637,9408924972660920205478),(650,1121496921522864252),(651,1148550411634647238),(652,1040457421293019305),(661,111225344855152483302244369),(667,5030607103040759261315188863074440),(668,119688268305299409180672066),(673,1783483730783207455),(674,1157565308946219104),(677,3969686470582679748221268326546125840978395172),(682,1013398437313626140),(683,307042076661112988414421516332),(687,123706400833684),(688,1135039063399170220),(689,633901471333153050184327495884),(697,8486529194685113376822),(698,14765695109),(705,1144046262788145326),(706,116560514170964),(707,9408924972107942928520),(710,136904230830132),(712,262474119257666047147430658054),(723,123157584314464),(724,1135007721210282108),(727,138546787418164),(728,14020088513048594579485),(729,1711436586065731629),(733,37783396443447944108728380),(734,1720444882952634419),(738,108203214782563847118676038),(741,15938536383717355175986),(772,77379554463061318557016224),(773,77380661294708645384437919),(775,5172611207365258264337703404585119),(779,309521885785468468857410125844),(788,1720444884026638398),(789,314470019275912684102266372134),(797,1148557009912316094),(807,140202632265839),(812,991273),(813,106389936675054051691593757),(814,1751958533056086060),(815,9445818463007429894320),(816,1787965337157812228),(817,8043748802220791185540),(818,123615801299341883471872004),(819,8458074323888559693652228924153924),(820,126035128795223068785541180),(821,93394131665628081068408852),(822,100617393963038),(823,3547445),(824,1711437685778645084),(825,292183169117072673797705039903),(826,4686035992510107738141),(827,972877036052947077),(828,100617394528286),(829,240188780625134525140777033757),(830,3350805),(831,118757994422408),(833,9445881505702342918306),(834,9445881514498435940514),(835,1866192158128120523177374324523020),(836,3547421),(837,115457101809206640602046526),(839,1376309),(840,14093884498194169970750),(842,3252517),(843,3285285),(844,314474552895283167754157989920),(846,3285287),(847,314474553264290111771061502000),(848,1134994526265442428),(849,14352044320389790793794),(850,32040223973969267557703701),(851,1819512527466643500),(852,1842030525603495980),(853,14499618272979467206722),(854,14794766178158820032578),(855,3416373),(856,16712081633),(857,2576175540341064627155385100779568),(858,981897982156111924),(859,14020088513050473963580),(860,3383607),(862,14942340130748496445506),(863,100615783170076),(866,20771479616327491572077834781940203566),(867,3547457),(868,1035932380182200488),(869,309517654397557393561750044704),(870,262473514794756239832709087236),(872,972894628238917765),(873,3285319),(874,15385134061506068627506),(875,1540340480276627543),(876,16040517807),(877,3318097),(878,8892344050210917433480),(879,80273342496875),(880,277330608654923736974124138512),(881,139103656788052),(882,756685010740740136),(884,103065538353158300222816316),(885,131953610063925),(887,453140460726367831985939431476),(889,1044953874766004393),(891,16644489257),(893,1589822351414583366),(895,85765531090972),(896,123157449834592),(897,1026900988382969956),(900,111225787599531549473415216),(901,2292179711696774801765023678332960),(902,136904231534688),(903,1720444885033213983),(906,140754602614959),(907,9372081014208897974367),(908,114854631251345926030852133),(909,309521584181328974942577557572),(911,37783396443445195127889940),(913,3449191),(914,3481959),(915,954843394345042004),(916,127008492945623),(917,2576175540340474259280834415018016),(918,14462751817976295047214),(919,1134987379439861884),(920,1143994578694602878),(921,948300457841202021045948170271),(924,2393604140929220610521119093817382),(925,3481969),(926,2576175540340953888138649257287712),(928,15237560108916392214578),(929,1080944183911415920),(930,1148550411701772486),(931,963850593599782998),(932,819735405523927094),(935,2535600813381616266739538607964192),(936,12148039800),(940,1035908187637710950),(941,1008886589873487968),(942,810728206269186100),(944,1950092727538810912),(945,657604719426961424),(950,1724912746170286112),(951,30076785510776646253000355524079485016),(959,38386973837479377283317791),(960,139650057355385),(963,37783101318059662709923844),(967,41874373577770178417624422826327597141),(969,554664239033938537583967895580),(970,11806488197315359408159),(974,138550679928953),(979,86871083065377),(980,138548934582325),(987,8043708269823003770934),(992,1711436586065559597),(993,711649014467035166),(997,1616858794599186520),(998,703187724824897537175839735820),(1005,1135026966690889852),(1010,1148557009375518910),(1012,1085493419378909320),(1014,9408924968811891458255),(1015,13208413748962578186278),(1016,1117012568181407864),(1017,8265145769249180598430),(1018,132506520920197),(1019,140204444623079),(1021,13208413752811003355174),(1023,1121523315238346888),(1025,108203546837467422882455593),(1026,108314177585284),(1027,13208440776058035019846),(1028,136351723847800),(1029,115465033918161135642280023),(1030,574473093641759578005508784260),(1031,8892344072204706979976),(1032,1144038015041675390),(1033,12215287929),(1034,4464580490782332067860),(1036,2048751176628746425861783922286597),(1038,14093884498193632993367),(1039,122407650373614628820762655),(1042,126035128817741066922393660),(1043,8855473082259450224692),(1045,1121527164670107745),(1048,940945655644529074519124279397),(1050,1035947774888738918),(1051,14093884491596093440062),(1057,139650191056927),(1064,1085491219751534761),(1069,1491011),(1070,8560262128336930668676),(1077,1819512527668027438),(1083,8855464075059792781364),(1085,8855464076159304409142),(1087,1540297599323136085),(1088,846823832953627895822193188946),(1089,1080990362527146085),(1090,1080983771162443888),(1091,98966516506685),(1093,9408699767386824523935),(1094,70126110225840184721842312),(1095,1116968032187777040),(1096,106389936675054052161806368),(1097,100616589312040),(1099,12282282047),(1101,100617394618420),(1102,1843368),(1103,1071984270166646953),(1158,99517077618728),(1159,103366958043227526810714191),(1160,1008923978503233625),(1161,99517413433477),(1162,846776247090651269),(1163,14093884498194169839678),(1164,12618104422856315822165),(1165,6383316631413488566420),(1168,8523332619641111781512),(1169,3416421),(1170,279807698323500494243930701892),(1171,3383639),(1172,3416445),(1173,1589839395187032124),(1174,37783433305411993647448093),(1177,3383679),(1178,3137917),(1179,314474553264204533479919493149),(1180,1720497661725851703),(1181,136904230830121),(1182,3121521),(1183,136901278269492),(1184,98964368982068),(1185,12147720312),(1186,108203214782563847118823494),(1187,14563606612),(1188,14563606624),(1189,119309091897396),(1190,1724945185656078424),(1191,2810197),(1192,309519165702405850142901403680),(1193,15790975944126590918748),(1194,13023932792477925957714),(1195,3137889),(1196,2393557092557860909359176994029588),(1197,1148557009912398040),(1199,1148554809748234456),(1200,2393581855892524282402704458301478),(1201,140754200232105),(1202,3416405),(1203,13023815695588878073876),(1204,1148557009174143198),(1205,1044962120432017577),(1206,3514721),(1207,240188780625111996147993804832),(1208,3449173),(1209,309512818362206001125778497556),(1210,139652540383328),(1211,119307615600670),(1212,1720444884831944759),(1213,117659959279749),(1214,8412724170455587283040),(1215,1148550411634270377),(1216,1135007172124975158),(1217,81919253839900),(1218,119309092192308),(1219,990910679573176468),(1220,136354877857879),(1221,1026940575633997924),(1222,16711122996),(1224,16979525716),(1225,13171484234767120597040),(1226,262470492037476332793191841836),(1227,16979525684),(1228,846776247359185044),(1229,3481957),(1230,8560185559446818193543),(1231,140754602934335),(1232,2576175533993503016825790451154975),(1233,127005405552775),(1234,1116972980930379896),(1235,14563606614),(1236,12581165904211053658180),(1237,2109620692289638961272484285153300),(1238,29319661241973535297241117),(1239,115759333232568055993253919),(1240,841892318614237775160523653149),(1241,3514709),(1242,88521222914078),(1243,127554691555464),(1244,3449209),(1245,118759403815045),(1246,3383655),(1247,126458200178887),(1249,14093884496544566927454),(1250,139646836129846),(1252,77380144857964063808397509),(1254,299617156656077804967763263556),(1256,77380587593332631719485609),(1257,9445818464102981640328),(1258,4686035993059998187551),(1260,38388007003775639376035900),(1261,14020088508101866258492),(1262,127006345191593),(1263,136900540366996),(1264,102763306749625409193877524),(1265,15348200035464847687728),(1266,77380144830940816776732848),(1267,3137895),(1268,116560447045685),(1269,3449175),(1270,972870438983278725),(1271,9408924972111030050985),(1272,116559507521589),(1273,1121500771960406068),(1274,3137879),(1275,309521885453440587979123294228),(1276,76171182140357687318487176),(1277,1724948484660625468),(1278,309521885637935054162676383776),(1280,9445818456959444811989),(1281,309519165813126866775161995317),(1282,103367843486943064869191750),(1283,6973648475517619568776),(1284,2576168112700238546999185020272672),(1285,564567155771003225575670390932),(1286,3121495),(1287,3514711),(1288,102762273731957281459183645),(1289,12986944725439730024479),(1290,2393564522011669832017055712854048),(1291,12581116359116990382112),(1292,8855464076159572877366),(1293,138550747037726),(1294,940937193163656650380506791956),(1295,1144031963700273247),(1297,309521886043754414385807376404),(1298,14610298737421724516418),(1299,1711436584052219964),(1300,138546787041310),(1301,140203706007647),(1302,1013430327178879174),(1304,1044935730206638215),(1305,1157565308677881968),(1306,1157562001888608368),(1308,1148548761561579679),(1309,14093884498192089202719),(1310,63473212966842433723160157218182643756),(1311,1711436586065690677),(1312,1148548761762848927),(1313,1711436584052031539),(1314,29319919509905216216023072),(1315,1148548761762881695),(1316,16711483516),(1317,35666780080896968118411284),(1318,117659019165749),(1319,7674566190327676371077),(1320,136353804632183),(1321,309521885305853122939820679188),(1322,1134993975838253089),(1323,118757994430599),(1324,139650191573045),(1325,138550679928885),(1326,16711122999),(1327,136901412487221),(1328,17181909224),(1329,115154538236340215728357417),(1330,314470321470415540720478142508),(1331,1040455223679320279),(1332,14093884498192089145375),(1333,13171484235866900856880),(1334,309521885637935051961304080413),(1335,14020088513050473963612),(1336,1035932380182225064),(1337,9445872500154570481824),(1338,3449189),(1339,118757994504325),(1341,1121528813870391512),(1342,103366241058973),(1343,544992735825420373),(1344,972891882009985093),(1345,14130737436900499054677),(1346,38388007003775639510253630),(1347,38388006855147505353941023),(1348,6896633338210444523070281029951570),(1349,309521886228293921513503588400),(1350,2576128491667288936085707345477676),(1351,3166850113202627131669033295454382120826470417),(1353,76776087528769011858604117),(1354,1720444884831887391),(1355,136351723749462),(1356,15975623494759893843988),(1357,314470925933311828438882189343),(1358,1711437685778513980),(1359,102763306749625409194074141),(1360,123314603042287727034376258),(1361,38388006850629059836379167),(1362,1117018059497611305),(1366,7674638256169058181253),(1368,12986944728738331992096),(1369,519972560421519405021911862392804667146284),(1370,1044953325010206865),(1371,14020097521898996146236),(1372,940910600596194861120471334972),(1373,1032479775865302696979031826468),(1374,208915598639163),(1376,1153061707239055519),(1377,1603340298196131876),(1378,126035018231860464250929202),(1379,2535563670948496279326199804018734),(1381,13134568226422474448964),(1382,1720444884563615838),(1384,12147720276),(1385,130857454854359),(1386,140203907670231),(1387,8892375587506359509128),(1388,140204444549345),(1389,77078319276465475716628670),(1390,138550747037782),(1393,140203907670182),(1394,981902380337037398),(1397,127008492937429),(1398,8560329700476840444040),(1399,8892371093803612373128),(1400,1117025213370474616),(1401,1153061708514517214),(1402,1148554810352263390),(1403,314474552489441286234153910304),(1404,1044934630695026821),(1406,9297978721614351212598),(1407,136903425753172),(1408,8560262142083711697029),(1409,1711436585126035547),(1410,8560262142083242008711),(1411,70126110225840184721735812),(1412,1044953874766020741),(1413,70126110225840185393381574),(1414,240188780772721990180549165076),(1415,9445881515601102094542),(1416,972891882010476679),(1418,1013409433303384221),(1419,14093884498194169970782),(1421,1153061708312731807),(1422,59156568533555079796155685157518770180),(1425,104465886994601),(1426,1148538315999994054),(1427,140203907670214),(1428,347124904190207610425597335876238062354470),(1429,1148554810150944999),(1431,9445746397715736682656),(1432,304568916554973918433905401888),(1433,77380661375804227284615342),(1434,14130768977492731273276),(1435,292183169190877665041144496160),(1436,2535593383625649680658447555067936),(1437,309514329740872988889463619616),(1439,126037785274990669888921660),(1440,14093884498192559169598),(1441,12618036868861905264725),(1442,13577880095875534782568),(1443,38386863175029883761500180),(1444,13577312605488242360337),(1445,13134590746619634556964),(1446,37783285731457754704044064),(1447,76170738896019683243917379),(1449,9445881516150522241214),(1451,12987079838376353505309),(1453,292183169117072673797705031709),(1455,12986944728738600517663),(1458,1720444885033271351),(1459,1544804499565822007),(1460,122060287959175),(1461,13872496543862593724504),(1462,77380661380311127192035536),(1464,1013428673347461256),(1465,1148541614803345562),(1467,1121528813467664553),(1468,1711436585126035509),(1469,1927609367239819317),(1470,2393564521407059343750802237030431),(1472,8892375602351109079176),(1475,8560329682331811217544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c46a88811209 0x2a411783ad0ede 0x17e43a58927102a 0x57e24d85e707ca) (w 0x35c3ea846d0d49 0x25941e085dd02be 0xeb42f385f90e9a 0x57e3c7881507ca)) (q (w 0x1ec40d0c1570abd 0xa4438085dd105e 0x57c176834f0c32 0x2054054822f0cb2) (w 0x1d344b283c11252 0xf941d685e70bf2 0x1bfc0d083a882bf 0x1854148849b06d3))) (q (q (w 0x8bc0af8469081a 0x2054054878f04a6 0x179c2fc874d1252 0x221c4ed415f87ca) (w 0x157c440815710a6 0xf942f383ad1092 0x221a206c02f04d2 0xd3c30c855f02ae)) (q (w 0x19b423684690d4a 0xf040af840d1092 0x1d2c49383ad12ca 0xf942fc874d1252) (w 0x8bc40a80a90bce 0x9a43c7849b0cb2 0xccc0cf831682bf 0x21412d86450db2)))) (q (q (q (w 0x7e41278683000e 0x3c0bf803904a2 0x56c0ab80d10e5e 0x216035855f01b6) (w 0xbac04280a91029 0x203a042c6591076 0x27320fcc40300d6 0xf942f383ad010a)) (q (w 0x57c469890b08ae 0x1ef2042c78f045e 0xf0c05480b10342 0x17e442b874d12ca) (w 0x57c41d88d3010a 0xf942f383ad045e 0x54c2af40858cb2 0x8be201885082bf))) (q (q (w 0x19821a7c4cb09ad 0x103c512847101fe 0x103e2ec8084881b 0x1eba238c16107b1) (w 0x204a2aac9b50aaa 0x118433c4661881e 0x52c0a8877a8cf3 0x1e6c0aa877c8d4b)) (q (w 0x19407d46a58d4a 0x20be14c861c8f1f 0x157411985330cbd 0x21243f58853049e) (w 0x9a42a286591042 0x198433c85450c6a 0x151622b8085081e 0xa0440f82450549))))) (q (q (q (q (w 0xb6c1a48557099e 0x2ac11485990b2a 0x55c0ad87a30f06 0x1d2c40a8003026a) (w 0x1d4c39d87570d8e 0x17e43a689650782 0xf941d685e70a8a 0x94c166846908da)) (q (w 0xa9c4b485650c1a 0x18fc31a824f03be 0x115c04286791092 0x157c330840f0fd6) (w 0x19e432c88211092 0x2054054840f0cc2 0xa0610c81c6810b 0x103c3c082690109))) (q (q (w 0x108c2ec879c810b 0x176451442a5810a 0x118421182a504a6 0x176443842a5810a) (w 0xd261328862859b 0x2c54411440f854a 0x9943d281570cb2 0xb34042840f085e)) (q (w 0x5fc2d3440f84ca 0x10bc2ec88d288d3 0x196441684690f26 0x94c152808508ae) (w 0x26ec44942a5881e 0x19643d081570806 0x93c14a899888d3 0x2fc0d04545858a)))) (q (q (q (w 0x169e50382508aaf 0x96c07b824f02f2 0x159412c863881ef 0x6340cf87b3010e) (w 0x179c2ee87b101ee 0x1d2c4de80f10f3e 0x169a078c5e70bf2 0x7207bc17900be)) (q (w 0x157c05c80c301b6 0x10bc234855701e2 0x103c042845707ca 0x196448640f1854a) (w 0x15943e587fa854b 0x6342f3825906fa 0x1cba1bec19f11da 0x96c068824f01ee))) (q (q (w 0x16bc06d837d1036 0x16a207bc3e5075a 0x176407b80b90186 0x3c620780f1054a) (w 0x3de31f82990989 0x20fc152c4610cd9 0x20821bec0f104ca 0x1e8c0ab86590abe)) (q (w 0x2141be8849085e 0x2f444d440f81e2 0x21421787a3081e 0x103e0788265107e) (w 0x12fc42983811691 0x249c39d84031102 0x179c1d6874b0ea6 0x1964410841907ca)))))) (q (q (q (q (q (w 0x179c2fc815b0f06 0x215c31f845707ca 0xb1407a80f688d3 0x130a07ac63f0c6a) (w 0x25a42b284690806 0x212420788570c7e 0x106422b80f106fa 0x772078c269010a)) (q (w 0x77207bc22d0466 0x80215ec2c3057a 0x155c42c42018996 0x108c46a8659107a) (w 0x3c4042842f0f7e 0xb0e4f689c4810b 0x9a4042437d92ea 0x242c2ec8780810b))) (q (q (w 0x21653f80f1010a 0x24179869b0401 0xdd41bb86308013 0xdec24a40f18422) (w 0x20ba100c6350c66 0x72179c59d0af6 0x103e008801b002e 0x15740e381f30c39)) (q (w 0x7ce31e85330466 0x1352234c7011091 0x1494108449582da 0x12cc192832d0096) (w 0x16a443844c58902 0xe3c18b86308b4f 0xca419285250966 0x15dc11985ac8b53)))) (q (q (q (w 0x5c3db45ad8a3e 0x1d64292896a8b5f 0x20604080108cc3 0x244c14a82bd1645) (w 0x28c1224679922a 0x2af433884cf0e82 0x180401283bf0d9a 0x24a42f383ad0d7a)) (q (w 0x91630083e5056a 0xc2a1dfc55f08d1 0x11a600280a3158a 0x4011834f0615) (w 0x248c1df8469016a 0x1b3c300892707b2 0x119c001846b0d56 0x10bc22f846f0aaa))) (q (q (w 0x1d2c1d682450782 0x11ac233849b12ca 0xce433e8601056a 0x2142fc874d0006) (w 0xda2011c3e50bce 0x11bc22f80230e3e 0x2a4a011c49b010a 0x21430f82cd0bb2)) (q (w 0x36c3e140238046 0x3543a440b581ae 0x2e406180b50f92 0x994042846f0046) (w 0x132c0d4402394fe 0x20fa05ac92312ca 0x11bc122c7c701ae 0x99453f8023010a))))) (q (q (q (q (w 0x15bc2ca402384d2 0xad614c8124810b 0x27c26982ef05a1 0x24542ee86df11b2) (w 0x10bc30987b504fa 0x14fc0e685410a76 0x239204fc84f1112 0xc1418488d90a32)) (q (w 0x23920e6c3d91586 0x14f40c6819f09ca 0x139418542cd8a7e 0x65e34e86d3032e) (w 0x176406d809f11f1 0x65c0ea80a3102a 0x1b5449389bd07b2 0x1d343a589231252))) (q (q (w 0xf942f383ad0bf2 0x14f40e5832f0a82 0x21a432c88330a7e 0x73204fc023109e) (w 0x249c0ea869702ea 0x1d2c00280011246 0xeb42fc809f0e9a 0x20cc0e483e50bce)) (q (w 0x99401188690cb2 0x1ed40d088ca8003 0x118406b87d8813f 0x20cc05480b1013e) (w 0x1b5411f88690cb2 0x17e43a6853f0a82 0xeb42f383e50002 0x18fc25f409f8046)))) (q (q (q (w 0x164c237838111fa 0x100c06b88f10fb2 0x115c29e853b045e 0x1f64163825a8147) (w 0x65e22f846111fa 0xbac0cb80a31195 0x27c40a83c50832 0x26f416682cb11f2)) (q (w 0x8fc43486591066 0x1cec29f85410daa 0x2594494874b0ea6 0xf9400085f90e9a) (w 0x29fc01183ad0bce 0x11140ab80f48003 0x1f7c2e987c68047 0x1faa051c0d7013f))) (q (q (w 0x163446841978ea2 0x39c07089a48393 0x7bc03181bc8397 0x4bc48d807f023e) (w 0x3843ae825b057a 0x6dc043407f81ce 0x1ac4097c853104e 0x67c42685cf1096)) (q (w 0x17b40cb807f031a 0x53e0008855029e 0x736000846f0145 0x9ea0eac9431281) (w 0x5e44d281dd014e 0x67414a8251122a 0x24242a2825b0332 0x415ec5d3047f))))))) (q (q (q (q (q (q (w 0x10144f6889a859b 0x10044b142d182ae 0x2154197c6430617 0x21641a7c0010673) (w 0xda60008197059a 0x18c1dfc2eb064d 0x1c84333837706e6 0x15940438853062e)) (q (w 0x18e442586410bf6 0x18ec42b85cf0c6a 0x21342f8800110aa 0xd7e1af8038862f) (w 0x6640cf83170eb9 0x39c12d80e1031a 0x212442c87c7058e 0xaf4424846106d2))) (q (q (w 0x115c000819706d2 0x6f40f7824e857b 0x24a41c5431784b6 0x159427289010e42) (w 0x18d431c84cb0c8a 0x67c12c898911d6 0x5fc1288317031a 0x177446f880900be)) (q (w 0x1764483829108cf 0x2a400089090f76 0x11843ef44698ba6 0x11a42e988d101ae) (w 0x2122235c4570002 0x11ac42c834f054a 0x2a40cb81cd057a 0xeb44ea41cd8002)))) (q (q (q (w 0x11ae1d68b36854b 0x72a29fc4230bda 0x241a0e5c7df0cf2 0x35c3ef85d913aa) (w 0x14522c6c001075a 0x174c2c6451581b6 0x27540a7809e8b1b 0x16340548001075a)) (q (w 0x42c68855131a 0x14fc09a89de8bf7 0x17ec424898d0152 0x42c68855039a) (w 0x250433a80a28a7f 0x42c6853f0f46 0xe6417c83248147 0x67c10889490a7f))) (q (q (w 0x17c0bf8251062e 0x127c1e7880901b6 0x242424084770fe2 0x11a405480010ba6) (w 0x18542db83d688d3 0x249c38389290522 0x250c0a384a50e0a 0xeb43dd88d1084a)) (q (w 0x416684690ba6 0x1fdc42942cd8152 0x16dc2f88a6f109a 0x5043838b371252) (w 0xeb406b87c709b6 0x263421185cf1096 0x2124000885510b2 0x2134182896a88d3))))) (q (q (q (q (w 0x11a22c6cb4307aa 0x28c16688590672 0x28e0008197039a 0x176448389d50395) (w 0x65e0008817075a 0xeb45ab842512cd 0x1f7c33a89428397 0x18041488a52839b)) (q (w 0xbb40398686859b 0xb344a14339885a 0x65c00083ad0f76 0x2fc11f41978146) (w 0x8fe0008197102e 0x21c216c4570c9d 0x262447589bd1496 0x6340cf82590dce))) (q (q (w 0x241c18b842f13c2 0x202402f85d902fe 0x237c0008817075a 0x2022234c0010bba) (w 0x11a412845fb82fe 0x11a600085fb0f76 0x11a431dc0c31011 0x65c484823f0002)) (q (w 0x65e2e980a30002 0x2d1a03fc12d00fd 0x53c424845f0846 0x1d72096c9d50f8e) (w 0x4ca0a7c19d017a 0x1fc3e34133842e 0xeb44c689f313aa 0x65c42a87eb04a6)))) (q (q (q (w 0xcbc424407f8002 0x26342f88a4b0846 0x1c1426d8848842f 0x148c2c6892706d2) (w 0xb1c3e38217109a 0x2154129898d13e6 0x1fc15e88590002 0x4b203fc1970146)) (q (w 0x442a898d075a 0xaf410b8858825b 0x1fc0cf884d025a 0x40cb88550146) (w 0xeb4377898c80ff 0x4b6000819710aa 0x8fe230834f1091 0x25ac02580bd05d1))) (q (q (w 0x8fc10b884d0a46 0x94c4f982c70f8e 0x29400088550fd6 0x65c051812d10b2) (w 0x1fc052814f00fe 0x1ccc387407f832e 0x4be097884c825b 0x53e1d682cd1319)) (q (w 0x14c432089850bfd 0x1da430c854910a6 0x221c21789e11366 0xeb42e7898d1096) (w 0x21543d1814f10b2 0x65c051807f0002 0x1eec06b81cc80ff 0x1fc2051c0010aae)))))) (q (q (q (q (q (w 0x1204262847705f2 0xf3c2af880908ce 0x155c3dd806b102e 0x17ec31d825104fa) (w 0x234400080a31212 0xf8c1f085d30002 0x19d416887a28147 0x35c19787c710b2)) (q (w 0x28c42a88491282 0x1fe000807f07c6 0x1eec16680a902bd 0x2a1c3ef83ad0aae) (w 0x2692051c00110de 0x24620a7c0cf01aa 0x7120afc45f16ce 0x6b410c8229111e))) (q (q (w 0x57c05188d0832f 0x1fc43783cf14a2 0x4240ee40a38002 0x14cc11681c68213) (w 0x84c1068026839b 0x115c17586370072 0x249c4b889190782 0x152430c875f0eca)) (q (w 0xb240e689010cae 0x5fc48a827d052a 0xeb405f806b029e 0x2344211860d102e) (w 0x50459b40278002 0x85e3ef820d88c2 0x234421183ad004e 0x155c1e78a510002)))) (q (q (q (w 0x4051890900fe 0x54c4dd814e804f 0x411fc49f1292 0xc141e483ae857b) (w 0xeb4117880f05d6 0x2a242af42d180d6 0x1d943cb897102b6 0x15244a886190452)) (q (w 0x4e44a482d11202 0xa4415e87df055e 0x43dd842f075a 0xf3c528886f093e) (w 0xaf6000802700fe 0x125c490830911d5 0xf0418280ab05d6 0x25c44b683d913c2))) (q (q (w 0x1d943b48381124e 0xa4430c86cb0ebe 0xeb459b845d169a 0x2c72055c147085e) (w 0x1b8430a88190b7e 0x26cc255899b0ed2 0xf241e087070dda 0xb461488147085e)) (q (w 0x2654156821b05b5 0x1c4438286c70486 0xe041d384ab0f2e 0x139c0c889948437) (w 0x1be44948725050e 0x23ac18283d90dea 0x133c10d860f064e 0x14cc34a82d105d6))))) (q (q (q (q (w 0x154c2a889010542 0x117405585470a92 0xeb459b8b4d08ae 0x51c2178817035a) (w 0xaf4468806b0522 0x294405189090f76 0x21bc013885b079e 0x1f7a051c00100fe)) (q (w 0xeb40a380a30ce6 0x10bc03f83cf14a2 0xaf446880270f76 0x2d2c47540278002) (w 0x2ae00089428147 0x1d8210dca831529 0x9c05542a18452 0x42ee88de804f))) (q (q (w 0xa7453e4027804e 0xa7611489508157 0x8441ad84f10b55 0xb74181804b0386) (w 0x8bc0fc83a30a66 0x1e5c14e89010c8a 0x1ac2af897b02b6 0x21bc15784cd0c1a)) (q (w 0x14cc4ce42ad8fbe 0x6f215ec06b03f2 0x24044a882190092 0x2e406189a5057a) (w 0x4e433a8909055a 0xf3c1d98291055e 0x8fc3ef806b10de 0x23442ab87bb085e)))) (q (q (q (w 0xd6c5b642ad87c6 0xb74181804b0422 0x8bc0fc83a30a66 0x1e5c14e89010c8a) (w 0x1334306855f02b6 0xf1c4a783dc857b 0xf2c175830508ae 0xeb4322822f03f2)) (q (w 0x28a168c0a900d6 0x8643b289a314ea 0x24042a489510c32 0xaf405c89a505a2) (w 0xabc09c86751212 0x10bc1e783b30522 0x5fc26685570f76 0x294443782ad02da))) (q (q (w 0x8fc3ef83e1079e 0x95a051c3e311a2 0x1b0c35c89291486 0xabc09c82db0d82) (w 0x71c0c682190522 0x237c0c0852d0386 0xf3c528842f0146 0x1f7c2ab87bb00d6)) (q (w 0x21bc1f188d1047e 0xdd419b849c8147 0x7e41d184bf0606 0xf7211fc64b045e) (w 0x110c1814257860a 0x2a3a11fc22f047e 0x28c4a142ad877a 0x9e000807f004e)))))))) (q (q (q (q (q (q (q (w 0x17fa051c0cf0e91 0x14c39742bd8c9a 0x33c3ea42d180be 0xd3e3ea80d50e06) (w 0xd6e05f829504a1 0xccc1b783030659 0x6340e14303960e 0x139412a862486d3)) (q (w 0x1c4c4de89330e82 0x152426585671696 0x17b40af42558c02 0xe0c1838a4482bf) (w 0x644272438388ba 0x153436241918ad6 0xc2e324830a875f 0x1d72013c5d3004d))) (q (q (w 0xda21e4c0d5019e 0x2f43d1436982da 0x354054875d059a 0x1f1c0a989df0cfe) (w 0xeb41978859150e 0x26a41e043cb80d6 0x13440681c488cf 0xca41b782110016)) (q (w 0x132c23382eb065a 0x14d41d683cf109a 0x11a6425800110aa 0x119c4d985bf12a5) (w 0x2aea233c5490782 0x164c0e1873702da 0xcb419483810242 0x20ac2b2846705d6)))) (q (q (q (w 0xeb4425854908d2 0x216432088530846 0x442a85350bfe 0xf2c424815f0b9e) (w 0x442a898500d6 0x9c42b807f107e 0x401388550b9a 0x4bc1b482548243)) (q (w 0x1d72097c853109a 0x57e0ab8a770cfe 0xcb410c83811515 0x3340198035007e) (w 0x1f1c0a989df0cfe 0x57c3d1842f0cea 0x212c2a4812f00ae 0x1ac2fa83ad0766))) (q (q (w 0x180429a8b7710a6 0x442a832f10b2 0xf8c42489410b9e 0x215441f812107c2) (w 0x9e03f8001004e 0x1fe2cd83650b29 0x2dda090c5810c71 0xbdc26e412f880a)) (q (w 0x12043f842558ab2 0x101c4b1436988ee 0x10d422186b48797 0x125e12e886e88d3) (w 0x13c63ef84cf81ae 0x3ec33f803505d1 0x1ac0a981f9045e 0x2a522a3c49f1292))))) (q (q (q (q (w 0x12c2a387df135e 0x205c1d681f9060a 0x1914484860100aa 0x202424b45478002) (w 0x127c4a4815713da 0x10bc4d98b7a8aa3 0x15443dd4559953e 0xeb401385490ab2)) (q (w 0x160600089010002 0xcb40cb83810b35 0x1d022c6c19f0a4a 0x23ac2658b4b0492) (w 0x16ae12e886f0b1a 0x2427381930d4d 0x782004c3d1103e 0x241ee83610612))) (q (q (w 0x180c302824d02e6 0x6b42d585c30b7e 0x26f4493828d112a 0x974437858d11d6) (w 0x3fc2a483e105d6 0x1f7c09c811b1312 0x97443780d70b1a 0xf1c17582ef05da)) (q (w 0x1a244b88a750e76 0x1d7c3b287670cde 0x2c42178b790ed6 0xf842a8806b0f76) (w 0x9c14683ad0b02 0x2600089010a92 0x280a07fcb4509e9 0x220c9c3bb077a)))) (q (q (q (w 0x448388df0a8e 0x35c4ea87dc8a8f 0x160648286eb075a 0x163624f855513bd) (w 0x1efc1bec15706f9 0x2a42c68a950b57 0xeb42a48559093e 0xa3435b875f1266)) (q (w 0x14082458d84ba 0x2a342c8824104ea 0x88c10e82d50ace 0x1a041c0859b0b26) (w 0xd8422b86ad0982 0x15541d683d91232 0xc146849f0e1e 0x16ac1d680270ab2))) (q (q (w 0x185c5118419083e 0x101424f825d0b1a 0x1dac1d685490ab2 0x1cec3af8933124e) (w 0x9c14686b70ece 0x21610e8084800b 0x1601380050b01 0x1efc0ab825d0585)) (q (w 0x180448285490ab2 0x9c1d68405000a 0x6fa002c64d0c86 0x1cec26a816d01fe) (w 0x67c3b2876714ea 0x21cc2a486b70a46 0x17c42fa890511de 0x142db85b90bda)))))) (q (q (q (q (q (w 0x9c146864d0c86 0x55c4f68514800b 0x3fe20280b10f7a 0x35c3f087170435) (w 0x21c448585ed079e 0x2e1c476410584ba 0x1ddc126883702da 0x246437e8a0f0cde)) (q (w 0x1ac3f08717056e 0x17b41e7853501ae 0x97443880ff1216 0x3fe01381050b86) (w 0x27b412e851510e1 0x4163d48157080a 0x3fa0dfc0d50d41 0x84207fc027020a))) (q (q (w 0x416194832d06de 0x3fc481421b85d6 0x151c32180050c9a 0x295c0688702800b) (w 0x1ec4202815713da 0xd3a07fc0a90162 0x10144ea815713da 0x3fc1d682cd0f62)) (q (w 0x3fe013864311c6 0x3fc10ec25d10c9 0x151c00288e1004e 0x36c33f8742800b) (w 0x19d43dc815713da 0x3fe06b806b0fba 0x159c4a283d11385 0x8d40e242238bda)))) (q (q (q (w 0x25ac0cf830f09ea 0x35c03587d704eb 0x24cc38782230a6a 0x3fc35b875f137a) (w 0x1efa07fc3e10c02 0x2a405889df02ae 0xbac51881048587 0x1ac5a584d302da)) (q (w 0x127c1be42cd8996 0x12c420b881085ab 0x3f4175832d0972 0x1a244b8811b078e) (w 0x4e45bc876b0eca 0xb0c16a87bf085e 0x14d406b806b0fc6 0x94c07f89050a92))) (q (q (w 0xf843268643075a 0x8642cd40fd851a 0xcc196803f0702 0x277c33f8749006a) (w 0x15c29a806b02a6 0x1c3c11187c910ce 0x1d9c4de89330e76 0x21b450c86b70ebe)) (q (w 0xf84123860104ba 0x190c07e8a59051a 0x5a40b040fd8c9a 0x70c40380db01a2) (w 0x18ac3b9818d0e46 0x1ac2658567106e 0x3fc13a88ec81ff 0x35c3f08717056e))))) (q (q (q (q (w 0x1ac29a89031216 0x190c1e780fd14b6 0x1c0a07ec3e10c9a 0x27b407fc0db0cfe) (w 0x1f5433a87b102ae 0x974035886501ae 0x190c07e88e111c6 0x9c2a3800507c2)) (q (w 0x3f606b87de800b 0x448383ad13aa 0x1a542a182da82c3 0x840e381770432) (w 0x1a24126811d02da 0x25cc335854f0d8e 0x10bc2ac81390de2 0x15443dd80b1153e))) (q (q (w 0x35c3ef806b0a5a 0xa3426681ad075a 0x43228901004e 0x60c17f84dc8447) (w 0x88c48442758a5a 0x4483800502c2 0xbfc1af82748447 0x88c24b42c38306)) (q (w 0x12111c0270002 0x412111c2230b9e 0x36c0c182ff170e 0xb56035852d1012) (w 0xd3e1e783e1092e 0xd3a051c0d50145 0x400282230b9e 0x161c4c44005804e)))) (q (q (q (w 0x20243ef805f041a 0xf8c1d6849701ae 0x5241c642238846 0x23441118650869f) (w 0x9c00089070cae 0x27543e94223800a 0x16dc4fe435f91aa 0xdf6106814106c3)) (q (w 0xe3654e8a0d1231 0x287c1be87e30bda 0xeb41e7835f0846 0x145612e886286bf) (w 0xe36211845f0719 0x21ca2a1c28d14b2 0x14542a185ed0bea 0xa34320835f01ae))) (q (q (w 0xa9c216435f804e 0x1cdc16d89190b2a 0x1c4c49186c7124e 0xb34464442d8e3a) (w 0x2cac317825a859b 0x8a421682cd033e 0x277c09a81550f1a 0x41e789490a6a)) (q (w 0x15242ac87af051a 0x1252216c3ad004e 0x1d942918b8714ea 0x16e42f886b71192) (w 0x1ebc05e842d0b6e 0x233c02f85490ab2 0xa341d688c70eb6 0x249c238442d804e))))))) (q (q (q (q (q (q (w 0xbac3af8535080e 0x1524233805f16f2 0x8343ea87dd0f86 0x119e2118027075a) (w 0x2e1a1bec46106f9 0x29d429a8549092a 0x17c3ea86150eca 0xdf43ee87c30fae)) (q (w 0x119c2db85b90be2 0x36c068842d0846 0x9c14683ad01ae 0x1bac013442d86be) (w 0x1f2427787a488cf 0x25c41e180a904ba 0x15242ac8b790eca 0xa34211837d08ce))) (q (q (w 0x9c10e83ad004e 0xd7c329842d0a2a 0xd7e0138223000a 0x1f5a216c46116bd) (w 0x5544ef446781ae 0xe36146838c88e3 0x18a41b282051329 0x108420d877f0256)) (q (w 0x13b43bb828904fe 0xf41068141056e 0x24643f086fd141e 0x117c44c83ad01ae) (w 0xd9602582e884ff 0x242a0e5c0b10395 0x14469802704fe 0x11c43cc427f86be)))) (q (q (q (w 0x2f438284a90712 0x19ec48c87bd124e 0x1f842d384610282 0x94c1d680d701a2) (w 0x234c013827f1466 0x296c111835f000a 0x9a13fc02706be 0x93c12d447184ba)) (q (w 0x150e5c3817b092b 0x67c06882d10b4e 0x242c47688710a46 0x9fc2f685f10bea) (w 0x173c1af881b0446 0x81c0d5427f8446 0xb460e381c3040f 0x160a1afc25d0f91))) (q (q (w 0xddc36c85a30c5e 0x25ac27a802b04b6 0x92426b4547833e 0x1dc41dc89230daa) (w 0xeb4300870f0366 0xdac0f444d7851a 0x70c0c6808709ce 0x10ac126816d02e6)) (q (w 0x2de411e85c30c06 0x19bc4de87670d6e 0xb3438e87131336 0x190446785490326) (w 0x17c426584d711aa 0x21743e985471192 0x200400183cf01ae 0x231c0358027051a))))) (q (q (q (q (w 0xf8c1f085350b9e 0x9fc1f188d30a2a 0x1601380050446 0x64e215841f1329) (w 0x125a111c3890955 0x586000802702c2 0x14cc0fc82dd0421 0xb5446f80090b0e)) (q (w 0x234448383cf1292 0x17c06d81611212 0x8ba0b0c0011012 0x8f61d181f90c12) (w 0x40138161092d 0xeb41be84f082c3 0x241c2118027051a 0x24d40d3427f8002))) (q (q (w 0x9fc0b042cd953a 0x9fe23b87f082c3 0x8421b5c16d170d 0xd6401d8453067a) (w 0x115c23684bf081a 0x262408d83dd079e 0x1b9c2c38689124e 0x21bc039806f0de2)) (q (w 0x97434383c71212 0x1e5c058842f0cea 0x56c18282eb0f76 0x8bc1d1813502ae) (w 0xeb41d9823d03f2 0xa3403588d1112a 0xb5446f403b920e 0x21bc00083cf0012)))) (q (q (q (w 0x133c3ef803b08e2 0xf844838005004e 0x40b083e311a2 0x712002c0050796) (w 0x260cf896b0636 0x78201dc16d0499 0x237a037c309060e 0xdac2a541618baa)) (q (w 0x181c2b6856f0a4a 0xae431488eb0b7e 0x248c3bb8837152a 0x17b444a86f5141e) (w 0x24640f0c2b708de 0x1ac06b87df08de 0xae600089010bda 0x9c000864b092e))) (q (q (w 0x81455942d5800a 0x1ddc095862906ce 0xd2c37e8a0f09da 0xeb43bf820d1232) (w 0xadc0a0845b08be 0xf4144c2890bda 0x225406b87df0697 0x1624000802711a2)) (q (w 0x125c16a861f0caa 0x256216ac001004e 0xefa1acc30505d6 0x106421d83c115e2) (w 0x1416a816086cf 0x1dc15a42d58002 0x1e5c0aa8aad0456 0x1c1450983810712)))))) (q (q (q (q (q (w 0x83448c8419124e 0x2f42308817075a 0x14940cf8542817b 0x19ec3dd80bd1312) (w 0x35c40487df08c2 0xad60358817075a 0x24240028027092e 0x234431e89010002)) (q (w 0x1400089090c7e 0x11bc07e42d585aa 0x21bc07a890906d7 0x111422b881704ba) (w 0x9c05887bb02ae 0xdf600088d1000a 0x70c48482590c69 0x20243ef803708de))) (q (q (w 0x1ac29980d7045e 0x41b543bf88ae 0x1eec22280f486d7 0x242406b87df0272) (w 0x205c002813506d6 0x43207ac4570002 0xe643f88b73014e 0x10644a484bf071e)) (q (w 0x18d415f80d70786 0x43640b88d10046 0x10364d585c70499 0x202221dc2590379) (w 0x1e5c032843b02f6 0x1b1c16d82190452 0x1eec145810d0de2 0x18d4153824f0046)))) (q (q (q (w 0x240407a836b1212 0x1401383ad077e 0x234422b82d5102e 0x9c24b837d0002) (w 0x110c3f840f58002 0xdcc3f8436b886a 0x29cc26184c7086a 0x1fc21bec8d11292)) (q (w 0x29cc2618483086a 0x2b0424b43bf9292 0x11843ef845f1212 0x9c000845705aa) (w 0x2a42af40f581ea 0x9c05887bb02ae 0xae221ac00111a2 0xf1443782eb045e))) (q (q (w 0x246437a896504ba 0x41d680551212 0xdf44b442b9804e 0x10d415c800505aa) (w 0xdf600080f511a2 0x22c34689650219 0xdf40ad87970672 0x93c145813903be)) (q (w 0x8c31a87bb054e 0x205c44a8027075a 0x1402887df05aa 0x234407a84350572) (w 0x252453940238002 0x14945c3405191a2 0x24640b68989021b 0x1b9c3378927081a))))) (q (q (q (q (w 0xdf61d683c50de2 0xa2c1be82eb0989 0x14403581570f76 0x120423b87f11292) (w 0x1401383cf0046 0x234421a82b905aa 0x9c24b800101ea 0x11e43f840238002)) (q (w 0x78414442b98906 0x20243ef805f007a 0x4013889501ae 0x1f7c1c4834a83c3) (w 0x5540a584a90f2e 0x72c3dd8895026a 0x246449387051212 0x784437428980aa))) (q (q (w 0x154484891904ba 0x25120f0c0270002 0x1a14475856500de 0x205c44a81f30b0e) (w 0x93c204820080df 0x2d41b381f300de 0x1bd437c89650e4a 0x141d683cf1232)) (q (w 0x2cc05682d5102e 0x14cc01380b10f76 0x2624000858711d6 0xad4480858701e2) (w 0x36c06b880900be 0x1424f82d5079e 0x1be000802703c2 0x161c056c2b51201)))) (q (q (q (w 0x1a1417983268167 0x14cc2c381f301e2 0xf3c06d82b51202 0xf14175806b102e) (w 0x292c37a841912ca 0x2d600083ad1232 0x2624404805f0165 0x14aa059c001016a)) (q (w 0x2cc01340b58452 0x1bc00281e105aa 0x10940a38a1680df 0xeb403787bb1422) (w 0x424b80270002 0x8e01180f5004e 0x582037c57f1635 0x8e00280010046))) (q (q (w 0x2ce4688153077d 0xae207ac2b7106d 0x54c4a480b300a2 0x46408b40b391a2) (w 0x8c2e68004822f 0x46605887be800b 0x786319837b0c69 0x231a15cc8970b79)) (q (w 0x217216ac82d0a22 0x118433d42f38306 0x233c28688c686cf 0xdf603589b686f7) (w 0xefe42585111041 0xf1642985131041 0x1ce08e8073151d 0x235a206c41504f5))))))))) (q (q (q (q (q (q (q (q (w 0x16b220ac8dd0a0e 0x15ec34244358aba 0x11a214fc299053e 0x10ee0a981650906) (w 0x20e2160c2c11115 0x110e2e6885504ce 0x226a22dca6b1695 0x2cca236c15514ee)) (q (w 0x15a40f4447183c2 0xcb4275832483d3 0x18cc23b87f10732 0x78631f863503c2) (w 0x132213fc27f0985 0x25243dd8797088a 0x234409a8139027a 0x120e1f78a66888b))) (q (q (w 0x952051c0d70145 0x18fc01642558a4e 0x130e2f5869e805b 0x1a2a0dbc501036d) (w 0xa5408444c58bd6 0x6462f981908213 0x8f2161c0630585 0x18f414f423d8806)) (q (w 0x262928008853f 0x7a21d7c53b075d 0xec409441e98a7a 0x57e201815e8253) (w 0x10ea1d8c5f50419 0x140422d443b8806 0x131e5668a3c88b7 0x8fa045c1370115)))) (q (q (q (w 0x203c2d4423f8806 0x4a61f181288993 0x1dba21dc64b0875 0x18fc26444d78a1a) (w 0x13ae1d68b0c8993 0x29822a1c14b0f85 0x11bc07a45478a5e 0x15462e788c68a97)) (q (w 0x15562e684cf10a9 0x23d444a85890695 0xa240fe45599212 0x18744758057016e) (w 0x156448086550a02 0x2c343dd827d0832 0x23440a081cb007a 0x23d40118855075a))) (q (q (w 0x15543ef890908de 0x72e22185cd099a 0xeb40fc8359045d 0xb6c08b87ba83fb) (w 0x4d40ab86c709da 0x292c1eb855f0dfa 0x2e1c0cb88090066 0x240428088eb033e)) (q (w 0x21bc0e5806b03fa 0x110c01184ff075a 0xadc237805511ea 0x17342aa87df1212) (w 0x173442a825d02c2 0x7cc2bc844a822f 0x8020cbc63d13a6 0x93c34181dd081a))))) (q (q (q (q (w 0x205c14f8715032e 0x109452541978c7a 0x161c4c481970f76 0x234423083cf00d6) (w 0x173443785550fbe 0x21bc05681170886 0x234408b844310aa 0x173442a825d0b9a)) (q (w 0x7e42c389be815b 0x21bc016c02d00d6 0x78601b81e08397 0x7140f6824f0316) (w 0x1404475819f170e 0x58427f8817099a 0x2404437806b0806 0x2b412e81cb8396))) (q (q (w 0x21542218023022e 0x2b62e688f5079e 0x45e1cc838f0021 0x9fa056c5d90159) (w 0x1204597413f827e 0x18fc028813f06d6 0x2274468405191a2 0x4fe2e680ad07c6)) (q (w 0x2a6c05082190229 0x286145810d11d6 0xadc22287bb0066 0x3ec33f80b7019a) (w 0x11bc42a806b01b6 0x125c468823d1202 0x242409f83e10766 0xf8c05987df10aa)))) (q (q (q (w 0x9ea08ac5cd015a 0xdd408784bf0c36 0x84412c81dd067a 0x2c08681c3039a) (w 0x8fc4e88037001a 0x14cc40783a3045e 0xae401d410f80d6 0x67c5c389330d5e)) (q (w 0x23ac36086c30a4a 0xee1148a9b05b6 0x974437810f1202 0x1eec3cb828b056e) (w 0x45409a815702b6 0xf3c05987df08de 0x23441f088170766 0x2b409f806b07c6))) (q (q (w 0x13342e688551212 0xcc09c80a0822b 0x19fc05b80cd0f76 0x215403580db01f6) (w 0x35c3ef82b708de 0x1e5c145803a8143 0x4d40ab815b0f76 0x1f7c23782b70142)) (q (w 0x125c42a806b01ae 0xecc08a864b1202 0x2b41f188d107c2 0x173442a8909027e) (w 0xee2ec85cd02c2 0x7b4404824f03c1 0x14940cf8b87038a 0x70a050c06b102e)))))) (q (q (q (q (q (w 0x12cc0b4863504b2 0x2c078832b0652 0x2de404806b001a 0x138c1e882a70115) (w 0x1b9c2b284ed137a 0x12bc1e3837f0de2 0x7c430e841906d6 0xc7c0b481df037a)) (q (w 0x234127825905d6 0x23d438a84710992 0x26240e5806b112a 0xeb43cb81350672) (w 0x2dc46f88eb0996 0x28400580f1001a 0x21bc0ad83cf005a 0x55c3dd828b04ba))) (q (q (w 0x215431f80b30fbe 0x234409f803b00a2 0x205c05683e107c6 0x5a418b408b8b9a) (w 0x75c23884c904b2 0x3400580f10116 0x205c01680a100d6 0x55c12e886f079e)) (q (w 0xec02888550c7e 0xf841f188d1027e 0x21bc40485cd015a 0x17542e6885504ba) (w 0x1764221400d8bb2 0x12441648120805b 0x1ac06b81968077 0x1eec01683cf092e)))) (q (q (q (w 0x1462e6800d0162 0x144484834b09e1 0x234447a88950b12 0x2342028c5cd10aa) (w 0x1734480802d056a 0x22e2e68855092e 0x35c40480bd0fbd 0x22c02a825d10de)) (q (w 0x2c43dd80511202 0x2344016800d10aa 0x1eea028c5d90b9a 0xb402880b10342) (w 0x173442a800d0152 0x2c44cb40518bb2 0x23442af81570f76 0xb42e6805107c6))) (q (q (w 0x1f52006c00d0152 0x32016c7c50a22 0x10d412740518936 0x1fac42c863d0fca) (w 0x8f2045c81304d2 0x32046c403021e 0x23ba045c0510116 0x2132050c8e30a06)) (q (w 0x9a4056c84b0a06 0x34000808b0167 0x2de4be88c88117 0x249c502830509f1) (w 0x48c13c825a817b 0xcc018829901ee 0xb940e281ed0316 0x1ac3d18419170e))))) (q (q (q (q (w 0x504382865b1122 0x21243e3845f017a 0x427f83ad0fd6 0x22c40980d7033e) (w 0x9a400683e500a2 0x9a40064031801a 0x456018843b021f 0xf3c08787eb0119)) (q (w 0x22c30f80510766 0x204c08a80310c96 0x3400080b3001a 0x15ca018c5d90baa) (w 0x13fc1be405184ca 0x23644184148117 0x4018826910ed 0x1252006c5d9001a))) (q (q (w 0x141c4264031833e 0x175400640b390a6 0x10dc22387f0801b 0x45610481dc821f) (w 0xcb2090c00d1321 0x1b5c27b41238732 0x2f42e086230aca 0x2f6499892708be)) (q (w 0x13f209fc2e912d5 0xf5440583050aca 0x2f20b0c9271266 0x2bca05ec5ed033e) (w 0x19c196419788ee 0xc1c4a241a187fa 0x3041e641cb8ad2 0x75e40283cc839b)))) (q (q (q (w 0xff4035852d0659 0x99443241df85f6 0x7361fe81cc83c3 0xd6c11584730379) (w 0x554007807702fe 0xfbc1ef41f380ca 0xc5c12841fd88fa 0x21a2100c19f02fe)) (q (w 0x2272104c8bb01be 0x1484279422b8a66 0x7ee29881fa847b 0x183438789351571) (w 0x15242878594847f 0x2114006884684f3 0x48609088c084f7 0x231213fc30d07bd))) (q (q (w 0xfbc13f42898bc6 0x198c1a1427f88f6 0x44442883505ce 0xa661f780170036) (w 0xa7e572800d05c1 0x1b943a4825f0eb9 0xb9a12fc0d301ba 0x135215ac0ed01ca)) (q (w 0x1dcc4918723035e 0x8e42b381310ee2 0x1e0a098c5490996 0x33c3b141af80ce) (w 0x295c03380610efa 0xba41ef406781f6 0xb9613388448573 0xb92186c28b0079))))))) (q (q (q (q (q (q (w 0x148c4f842e58ba6 0x20a218fc5d3108a 0x2cac133862f13ba 0x174c422831f0bfe) (w 0x161218fc4071166 0x173c3e7828d047e 0x21142e680d71162 0x29ea19cc31f0ba6)) (q (w 0xa3401e434b880a 0x228c06b87cf06b3 0x22b42e688b10696 0x174c422831f0672) (w 0xce62fb8946863f 0x34439389ed13e1 0x211419c80db0f56 0x7ec4f8436b8ba6))) (q (q (w 0x228c01e88b306ff 0x22c4146836b02ae 0x21143d583390b9a 0xce606b87cf0ba6) (w 0x251c2e9837f1089 0x1ac4451436b8bee 0xa2c1b588b3007a 0x1f3c2e988450672)) (q (w 0x251c53b433981ae 0xf5c2e08a3e86d7 0xaa44948927075e 0x25bc38387050566) (w 0x118411483890952 0xaa60a08b4d051a 0x1eac2148b3114d9 0x22c4154878902aa)))) (q (q (q (w 0x50423088750b9a 0xdae1b587aa8553 0xdfe23085c114da 0xdfc106842906d5) (w 0xe0c1548aff0be2 0xaa60a085f10bee 0x1284491821913c5 0xdc5018acb038e)) (q (w 0x20a429a810505d6 0x1734458854904ce 0x18445284cb0a02 0x211415483e10b9e) (w 0x22b418f88a70ba6 0x1f3c06f88a10672 0x34406d872701ae 0x22cc19788288553))) (q (q (w 0xa342e7823f04ce 0xaa445185cd1162 0x37c06b88a10f9e 0x174c4228339115a) (w 0xaa62918b86847f 0x70c518805f027d 0x228a18fc0d1033e 0x1ad219cc00d0bae)) (q (w 0x9ea1b5c48d090e 0x9743a4437f8bae 0x19042a3438381be 0x1f9c29a837c87ab) (w 0x205c2e9875d04ce 0xdf600c800f002a 0x103606f82650e91 0x177c3f544158e8e))))) (q (q (q (q (w 0x43fc443584d2 0xdf424d84350116 0x3c00c837d082a 0x16ec1e1400f802a) (w 0x6620e8b02802b 0xd12045c4410799 0x1d221bec43d0866 0x107c30a441584c2)) (q (w 0x10d62e9875c883f 0xcec20687f10706 0xe0e0078341066a 0x160a21bc2691349) (w 0x84e27c84f30426 0x10ee28685dd1315 0x105221bc5d1086d 0x269401185070cc2))) (q (q (w 0xba436f898b0b9e 0x2b9439382670dca 0xcd41a08383086e 0x8e1f0800f0676) (w 0xd041c1829f0bc1 0x101c007833b066a 0x10dc1238023099a 0xa7e03583288047)) (q (w 0xba4173800109fe 0xcec1a0838315ca 0x99c372800f066a 0x105601184370e4e) (w 0x10543f88535053d 0xb9c13386e50046 0xcd419d834105d2 0xa7e21a8023801e)))) (q (q (q (w 0x10ec01385df0e4d 0x2b9436f829f134a 0xcd419d83410706 0xa7e011875d001e) (w 0x177c4d280010e4d 0xcec1c18ae50ba6 0x1d740078341066a 0x173c4c540238046)) (q (w 0x8c289850f0fe2 0xcec1a0829f0dca 0x22a011c00f066a 0x11ec5b4408b87f6) (w 0x105623a8b68853f 0x80221ac64515e5 0x36c3a380c300be 0x231445c820181a2))) (q (q (w 0x10de3fe85e30bca 0xab2100c7fd0401 0x1e2c2b4856b05da 0x29d40ad84e509a6) (w 0x1d9407d8689137a 0xf84488876b0ebe 0x22ec2a484d70c32 0x10bc28184cb10f2)) (q (w 0x191407842ad9142 0xafc594443b83f2 0x22d4488874f08ae 0x14cc0e380f70876) (w 0x10bc09c82ad117e 0x6340cc835b0f5a 0x944461827d062e 0x5fc02f85d91142)))))) (q (q (q (q (q (w 0x10dc3fe800b0bbe 0x22dc28180d70fa2 0x211c10088b90bba 0x126c132886104d2) (w 0x34406d874681ef 0x245c4ab84da8403 0x1f4415b85d91186 0x9a44238437143e)) (q (w 0x22d424d826510c2 0x35c30f89111142 0x1d1a156c26510c2 0x3da21bc0b90186) (w 0x3de13488470186 0x3dc21dc0d10e8d 0xab446280f781b6 0x211c2ef826510c2))) (q (q (w 0x5fc10042ad84d2 0x9a4423849b0887 0x10da222c26510c2 0xa0221bc25101b6) (w 0x1b1c45f82db0a66 0x2a743c5876b053a 0x22dc461815b085e 0x8042ee85d91376)) (q (w 0xadc09c843704fa 0x1ac2ab87d10f5a 0x11142ef88a101ae 0x9a4423849b07c2) (w 0x2314156826510c2 0x10bc28189d88503 0x155c08687ad1172 0x10dc13e85df1142)))) (q (q (q (w 0x230c2ee88b700be 0x110c46282010bb2 0x218413488470502 0x3dc156849b04ca) (w 0x2c2a07bc26510c2 0x27da086c521061e 0x19ac12685c30b92 0xab61f1842c8503)) (q (w 0x22ca21bc5110bf1 0x12aa221c9090ba2 0x170c35b4445884e 0x112e0a38454888f) (w 0x110c45985df0f01 0x294053811e8887 0x446209811088e3 0x19bc3b384470499))) (q (q (w 0x15245a5871d1336 0x10ac0f48738849b 0x18640ec85b70c06 0x140426585490d6e) (w 0xd0e188834283b3 0x1260e1804905a1 0x27e2045c0c10115 0xbfc13a832d0732)) (q (w 0xccc19e84508827 0x114622f8af6888f 0x84c19983730219 0xd5c35a423d847a) (w 0x194a208c41106e2 0x1c3c12244918c5a 0x2d92122c60112f2 0x1ad2250c88713f6))))) (q (q (q (q (w 0x1e0a1cbc3a1072e 0xcb416d83a50286 0x20fc3d180350562 0x54c06b8a770abe) (w 0xe8602f870f0f8e 0x4d409c89ed0f45 0x1f1c41f82af05b6 0xe8442380d901be)) (q (w 0x1e0c0198b708743 0x17c10c8229038e 0x1b1c49983a0895f 0x1524309876b0ebe) (w 0x27b21d0c4af0c02 0x20841d0888702ae 0x173c4258405009e 0x257c42c43a1931a))) (q (q (w 0x214a1d0c4050742 0x1aca1a5c3a10696 0x63c113883f112e 0x14040db8087031a) (w 0x10142ff864d10a6 0xe862f585cf1096 0x12bc0e1816d08b5 0x6341d0882100be)) (q (w 0x152428081b7010e 0x17fc3268853104e 0x101456c88590bd6 0xd2c42685cf1096) (w 0x1ac4429434b931a 0xaec49a8a6e8743 0xd2a257c60108b7 0x9c422415982b2)))) (q (q (q (w 0x13fc44e884f0ba2 0x11f4423885915b2 0x1484426434b90b2 0x208429788530262) (w 0x211413d802710ae 0x13fc2f683cf109e 0x115c2e7884b0ba2 0x101425685ff0696)) (q (w 0x97e097825e8263 0x94c12f845b10a5 0x180423f87c702b2 0x115c1a585cf1096) (w 0x11ec23488570832 0x20fa12fc131108e 0x211c12f827b81be 0x226c41f41318262))) (q (q (w 0x128422dc15904bf 0x592234c34b08ae 0x4c60ab81310c9a 0x29bc3af89331271) (w 0x1804234813110a6 0x97c2e7884b0696 0x221c59a413182b2 0x212c0b2c60116ca)) (q (w 0x116c1a584570b9e 0x1e0c0d7807c84bf 0x164c10c82290702 0xa0c0c9856d0b2a) (w 0x1cec35b85b3010a 0xaec3b887751252 0x11fc23a87c70d6a 0x2104013884708f6)))))))) (q (q (q (q (q (w 0x15243008457109e 0x15c0af407d82ae 0x1f4280884d00d6 0x1744422804f1042) (w 0x173c425845b04be 0x26341d081310696 0x10144b1889c80fb 0x374069875c810b)) (q (w 0x57e0db88068263 0x1ac410880308b5 0x192442b884d036e 0x1934429864310b2) (w 0x64e2e7884b010a 0x208410c85350389 0x20fc158818f0986 0x21c0c681931136))) (q (q (w 0x21344138501036e 0x215c09888470bda 0x56432688530c92 0x190c42c85cf1096) (w 0xeb412b418f810a 0x17441c788450426 0x130442c85ed0a42 0x12bc4f581570832)) (q (w 0x29a4237877302ca 0x226c1e4883f0f8e 0x192442b8131108e 0x1934429864310b2) (w 0x212c0ac807d010a 0x1f60c784050b9e 0x212a042c0d90f8d 0x175c42b41598b9e)))) (q (q (q (w 0x98c4104165908a 0xe541cf86b4831f 0x6de21188448327 0x1524109c5011595) (w 0x97e21184ea84af 0x245a141c39b13c9 0xf9c42442bb8eda 0xe860358aee8697)) (q (w 0x104422dc5750261 0x2b41df8aeb0742 0xe861f585db10ee 0x21121f5c26d1041) (w 0xfcc1fd88470002 0x11ee06f881288d3 0x9ec423447f86fe 0xf12250c5e70bd2))) (q (q (w 0x9d2256c5190a2e 0x5f444d80070b3a 0x2134059850b1042 0xc6418e87eb095a) (w 0xefc0cf84fa82fb 0xc640be8877015a 0x25fc1df417d89fe 0xeaa13ac877015a)) (q (w 0x344018813f0382 0x2df209fc9ef033e 0x15dc52087c70f4e 0xc5409f83c5074e) (w 0x10643f584ad060a 0x9d442484ff0822 0xbfc082413f86ae 0x2084035889b0016))))) (q (q (q (q (w 0x9d409f884d0a16 0x37c42383ad02fa 0x21241f484ff0822 0x249c48c413f8942) (w 0x5f622f84a30e0a 0xe0409f885902e2 0x128442483e90832 0xd5c226833d1026)) (q (w 0x20fa09fc84508fe 0x104c42e41c184ca 0xf1443b806b1026 0x12dc27f87eb0746) (w 0x70209fc47f027e 0xe3c35a431981be 0x4fc18ec3570866 0xf162ed8876877f))) (q (q (w 0x204c4bf80bd10b1 0x1e0c0a284ab0e0a 0xf9c20c84390f46 0xf141d384ff1092) (w 0xe8442383bf0702 0x2b205ec49b027e 0x2f609f80bd0bb6 0x2f435a83910789)) (q (w 0x115205ec357027e 0x21243c183e70292 0xe0435a838f0726 0x179c05e83570832) (w 0x4fe2088aeb108e 0x21243d183e70895 0x179c09f84330872 0x10641c08aeb108e)))) (q (w 0xf7a09fc0bd0822 0x4423831107ee 0x2f4208813f108a 0x51618c8846827f) (w 0xefe42283a18002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,67),(2,6235476935654840655957),(3,9408911456361258516642),(4,1040450823216562345),(6,16979255381),(7,163),(8,119860593524869),(9,954862087519248519),(10,6896328786825232669700204274352148),(11,119860593524871),(12,1711436585126076507),(13,119860593524883),(14,702641815212294172),(17,80273342496881),(19,6235476935654773530676),(20,8117540287063663362181),(21,1044931881915957381),(22,8412471989218493407262),(23,1376296),(24,9408879909722651959458),(29,140201625510047),(30,572010483016966175),(31,136901010202788),(33,1711437685778645052),(35,113260906135695),(36,8560325178182428033160),(39,1843241),(40,1035953270835585129),(42,139654620700759),(43,1040456870329131143),(46,7969952820925654245509),(51,972865490374606864),(55,1153061707842969759),(57,3166850113202627106908418604445470220431294481),(58,15089778950056423038980),(62,136904298627124),(63,13577312604388730724400),(64,981897979001675909),(66,118209580007454),(67,108203214782563847118823462),(69,123709353918621),(70,1080990369707925609),(72,14020088505352013185053),(73,21104030009139818081447655068085469228),(74,1121523314164293729),(79,86869472083998),(80,9371981942711529709673),(81,10671390774),(85,139100368961693),(86,8486529193585601749044),(89,8855473082259047522356),(90,13577312604388730871825),(91,8486529217774857560160),(94,8154402231865909780532),(99,106390084249006641502658592),(101,990910679572783237),(120,9445881510102470025350),(122,14093884491596093440031),(123,14362288214),(126,136351723749406),(127,68916741535720407351459940),(128,47522051017481406482645614444041871364),(129,2150128559605231334346751075393563),(130,70126184012817578937352326),(131,136901412487222),(132,77075699505508196780597405),(134,616563963442890313427863593164),(135,9335169515514951745656),(136,995397782834733202),(138,860289795288826018),(139,123709689569413),(140,9371648620261259255829),(144,139104865665144),(145,8560302678878405034120),(148,3579078225700204052500),(150,314474553264177512983009214495),(151,136905372737705),(152,118209580662836),(153,594283460661206683532781674650),(157,711654512695975969),(159,8523391172482507415604),(162,98964167376948),(167,136350113235064),(172,136901278072884),(175,4686036006804967432262),(176,124830114018639879542079575),(177,106390158035981836896362576),(178,98964368687156),(179,1085495068646211720),(180,108312969494662),(181,12752183459),(184,100617394241588),(186,10773132750418941878276),(187,10773348923201055662084),(190,314472436869247951234753273936),(194,299612925157454736733852270623),(195,8707908163811694452869),(196,125355601207437),(197,1026919682631049348),(199,98967321239604),(200,108203030288100962167349295),(201,8892344073304956895284),(203,9445881516150925041883),(208,1044952225498562705),(209,127006345191599),(210,1044962120432017543),(211,14093884498192760496183),(212,7221379649562506723196548432937037),(213,1035927981531652230),(215,98965240840208),(217,4686035995259021262879),(219,7822230203911763632180),(220,434217),(221,67797767502730360792979215978949263392),(223,138549136490620),(224,100067638714420),(228,123153356161076),(229,886400735609443500039659511887),(230,120960574849181),(231,1769972931565568044),(234,8322482228),(235,66498890031611783951843460),(236,4237311747681713644864211030480935110752698406),(237,7748727257969816292311925057536079),(238,102266259734690),(239,125908377272489),(240,125356540371044),(241,114861087508177387602190381),(242,13134550210374361653293),(244,279808000370424893023302664236),(249,815244451823886469),(250,1144045712428351662),(252,132506252263593),(253,1148554810352140457),(254,140202833797318),(255,12987070831177568550941),(256,117660026175574),(259,1035927981732978822),(260,7181353014),(262,35666890761361410375696415),(263,140754200363233),(264,1035945575865442438),(265,13134590746619634556996),(267,5030428807030156902245804433662034),(269,70126184012817574910804037),(270,125356540198965),(272,136901412159542),(273,106389641527147773028466705),(274,1040424433796546693),(277,16175145185),(279,132506252247209),(282,1144046262788145329),(284,14093884498193834369118),(285,1711436586065633325),(286,5152348606011197913644326050234566),(287,136903426236500),(289,124826203092707527279206455),(290,115459057173089500084756532),(293,314474552673922235021151223861),(294,309519165776233357734404456468),(295,1148522920622260386),(298,132506520756388),(299,13134644792563942072388),(303,309514329740854973941332312084),(313,14093884494344268259387),(314,77077433539987917419388980),(316,111225787599531549271654441),(317,118209580023860),(319,15101255887),(320,309512818362206001125912772628),(321,9445818460808205148336),(322,1819524075560099884),(323,1711436584052023325),(324,1144031961217425494),(330,851279847053607069),(332,557138912068617926374031491174),(334,309519165702405850142901272593),(335,1013428677844263047),(336,15975389308679251820561),(337,11806425148020893155345),(338,4686035993059998212127),(340,9187518980837935972488),(342,12986944727638753320991),(346,968382234062241924),(348,67103352950414751847989380),(349,314474553264204520835401515040),(350,1121528813937500376),(352,1148522919883980959),(353,9298240002965606924421),(357,208915598762037),(358,38388006895682650913603639),(360,70126183859670450447646854),(361,4686035998007800537158),(362,8412724196295184293984),(366,77078319244940828349309135),(368,981901280825409620),(369,933445177517486532621052477519),(370,136903425425449),(371,887298196832829572),(372,896305396087570564),(376,1747442840008957956),(377,574473397201407076567587504264),(385,70126110225840185325715588),(389,139104932864169),(390,572010482547023901),(395,631406548532790262012252012680),(396,118209580572724),(398,8302030245798962692148),(399,8560329682331811217570),(407,140204444491945),(408,15053020595190753755202),(410,923326993851793540),(412,139103254085719),(413,932334193106534532),(415,123157584019486),(416,986377388634980484),(417,8892371098751481864388),(418,119860593524899),(420,123157517115488),(421,8264952059481232695348),(423,101553901355195060925857825),(426,1044953874564694152),(428,572025878662783007),(429,815247201072857245),(430,1035950524204638342),(431,100066161762334),(432,309520978943570343190795354144),(434,109412279795844),(435,240186967199511615049595871261),(436,9408956494009484279928),(437,9408843898519966613556),(445,8855464099249048592480),(446,1013431426489106595),(447,139102583685172),(449,118207298977924),(453,14020340713530094747677),(454,314474553264218045929747030069),(459,8302016732799110881332),(464,810714460360187956),(468,123151745204254),(471,309519165997544756919495245870),(472,29319845722928921511911455),(479,954862085170069556),(484,98966717890612),(485,17181909161),(490,17114800369),(493,140202229817551),(501,98967321780276),(518,968354193227153529),(519,981897982155915292),(520,1004424226965717044),(522,1013430327178879111),(527,14020088513048997437500),(534,12986944727638820446239),(536,1035941177349038214),(538,1148550411634614494),(539,13872496543862459400233),(541,963870934564896854),(545,17046683732),(546,106390084249003342497947680),(547,1135030266232430748),(551,1135030266232471708),(552,314474552489432276835808804896),(554,299617156656100325165124681760),(557,990910129817157684),(563,126456118951966),(564,8302012213252605149236),(565,292183169190877665041144520736),(566,7969817697540918878260),(568,846764701413171340),(569,53199193175658590463164552),(573,14429880441),(575,139100301500468),(577,127008694296791),(578,131953677172766),(584,9482761492950243082463),(586,1148518521837502626),(587,136351656640565),(589,1376377),(599,314474553079768622890031177759),(610,14093884498193834369086),(611,7748194942241508022844499318915116),(615,136350113136693),(621,106390084249006641569767455),(628,108203546823956623799140390),(630,3547423),(631,1121489226619396244),(632,136347495342110),(650,123157516910645),(661,111225344855152483302244369),(667,5030607103040759261315188863074440),(668,119688268305299409180672066),(671,8302007723402040770693),(673,5940558737149315285022),(674,631407152995754114171500994708),(675,17181909233),(677,14093884491596093382687),(680,136904230862944),(683,123707206213789),(687,123706400833684),(688,1135039063399170220),(689,633901471333153050184327495884),(697,8486529194685113376822),(698,14765695109),(705,1144046262788145326),(723,1134987379305578550),(727,981897982156128310),(728,14020088513048594579485),(738,108203214782563847118676038),(741,15938536383717355175986),(773,77380661294708645384437919),(788,1720444884026638398),(814,1751958533056086060),(815,9445818463007429894320),(818,123615801299341883471872004),(820,126035128795223068785541180),(822,100617393963038),(823,3547445),(824,1711437685778645084),(826,4686035992510107738141),(827,972877036052947077),(831,118757994422408),(833,9445881505702342918306),(836,3547421),(839,1376309),(840,14093884498194169970750),(842,3252517),(844,314474552895283167754157989920),(849,14352044320389790793794),(850,88512699531280),(852,1842030525603495980),(856,16712081633),(858,981897982156111924),(862,14942340130748496445506),(863,100615783170076),(867,3547457),(868,1035932380182200488),(869,309517654397557393561750044704),(872,972894628238917765),(877,3318097),(878,8892344050210917433480),(881,139103656788052),(884,103065538353158300222816316),(885,131953610063925),(889,1044953874766004393),(891,16644489257),(893,1589822351414583366),(895,85765531090972),(897,1026900988382969956),(900,111225787599531549473415216),(901,2292179711696774801765023678332960),(902,136904231534688),(903,1720444885033213983),(907,9372081014208897974367),(908,114854631251345926030852133),(909,309521584181328974942577557572),(913,3449191),(915,954843394345042004),(916,127008492945623),(917,2576175540340474259280834415018016),(918,14462751817976295047214),(919,1134987379439861884),(920,1143994578694602878),(924,2393604140929220610521119093817382),(925,3481969),(926,2576175540340953888138649257287712),(928,15237560108916392214578),(929,1080944183911415920),(930,1148550411701772486),(931,963850593599782998),(932,819735405523927094),(935,2535600813381616266739538607964192),(940,1035908187637710950),(941,1008886589873487968),(942,810728206269186100),(945,657604719426961424),(963,37783101318059662709923844),(967,972870438983205009),(970,11806488197315359408159),(974,138550679928953),(979,86871083065377),(992,1711436586065559597),(993,711649014467035166),(998,703187724824897537175839735820),(1005,1135026966690889852),(1012,1085493419378909320),(1014,9408924968811891458255),(1015,13208413748962578186278),(1016,1117012568181407864),(1017,8265145769249180598430),(1018,132506520920197),(1019,140204444623079),(1023,1121523315238346888),(1026,108314177585284),(1027,13208440776058035019846),(1028,136351723847800),(1033,12215287929),(1038,14093884498193632993367),(1039,122407650373614628820762655),(1042,126035128817741066922393660),(1043,8855473082259450224692),(1045,1121527164670107745),(1048,940945655644529074519124279397),(1057,139650191056927),(1069,1491011),(1070,8560262128336930668676),(1077,1819512527668027438),(1083,8855464075059792781364),(1085,8855464076159304409142),(1087,1540297599323136085),(1091,98966516506685),(1094,70126110225840184721842312),(1096,106389936675054052161806368),(1101,100617394618420),(1102,1843368),(1103,1071984270166646953),(1159,103366958043227526810714191),(1160,1008923978503233625),(1163,14093884498194169839678),(1164,12618104422856315822165),(1169,3416421),(1170,279807698323500494243930701892),(1171,3383639),(1172,3416445),(1173,1589839395187032124),(1174,37783433305411993647448093),(1177,3383679),(1178,3137917),(1179,314474553264204533479919493149),(1181,136904230830121),(1182,3121521),(1183,136901278269492),(1186,108203214782563847118823494),(1187,14563606612),(1188,14563606624),(1189,119309091897396),(1190,1724945185656078424),(1192,309519165702405850142901403680),(1194,13023932792477925957714),(1197,1148557009912398040),(1200,2393581855892524282402704458301478),(1201,140754200232105),(1202,3416405),(1205,1044962120432017577),(1206,3514721),(1208,3449173),(1211,119307615600670),(1216,1135007172124975158),(1217,81919253839900),(1218,119309092192308),(1219,990910679573176468),(1220,136354877857879),(1222,16711122996),(1224,16979525716),(1225,13171484234767120597040),(1226,262470492037476332793191841836),(1229,3481957),(1231,140754602934335),(1232,2576175533993503016825790451154975),(1234,1116972980930379896),(1235,14563606614),(1238,29319661241973535297241117),(1240,841892318614237775160523653149),(1241,3514709),(1244,3449209),(1245,118759403815045),(1246,3383655),(1247,126458200178887),(1249,14093884496544566927454),(1250,139646836129846),(1252,77380144857964063808397509),(1258,4686035993059998187551),(1260,38388007003775639376035900),(1262,127006345191593),(1263,136900540366996),(1267,3137895),(1268,116560447045685),(1269,3449175),(1270,972870438983278725),(1273,1121500771960406068),(1274,3137879),(1278,309521885637935054162676383776),(1280,9445818456959444811989),(1281,309519165813126866775161995317),(1284,2576168112700238546999185020272672),(1285,564567155771003225575670390932),(1290,2393564522011669832017055712854048),(1292,8855464076159572877366),(1293,138550747037726),(1294,940937193163656650380506791956),(1297,309521886043754414385807376404),(1298,14610298737421724516418),(1299,1711436584052219964),(1301,140203706007647),(1302,1013430327178879174),(1306,1157562001888608368),(1308,1148548761561579679),(1309,14093884498192089202719),(1311,1711436586065690677),(1315,1148548761762881695),(1316,16711483516),(1318,117659019165749),(1319,7674566190327676371077),(1320,136353804632183),(1322,1134993975838253089),(1323,118757994430599),(1325,138550679928885),(1326,16711122999),(1327,136901412487221),(1328,17181909224),(1329,115154538236340215728357417),(1330,314470321470415540720478142508),(1335,14020088513050473963612),(1336,1035932380182225064),(1338,3449189),(1339,118757994504325),(1344,972891882009985093),(1346,38388007003775639510253630),(1350,2576128491667288936085707345477676),(1355,136351723749462),(1356,15975623494759893843988),(1358,1711437685778513980),(1359,102763306749625409194074141),(1360,123314603042287727034376258),(1361,38388006850629059836379167),(1362,1117018059497611305),(1368,12986944728738331992096),(1370,1044953325010206865),(1371,14020097521898996146236),(1372,940910600596194861120471334972),(1373,1032479775865302696979031826468),(1374,208915598639163),(1379,2535563670948496279326199804018734),(1381,13134568226422474448964),(1382,1720444884563615838),(1384,12147720276),(1385,130857454854359),(1386,140203907670231),(1387,8892375587506359509128),(1389,77078319276465475716628670),(1390,138550747037782),(1393,140203907670182),(1394,981902380337037398),(1398,8560329700476840444040),(1399,8892371093803612373128),(1400,1117025213370474616),(1402,1148554810352263390),(1404,1044934630695026821),(1406,9297978721614351212598),(1408,8560262142083711697029),(1410,8560262142083242008711),(1411,70126110225840184721735812),(1412,1044953874766020741),(1413,70126110225840185393381574),(1415,9445881515601102094542),(1416,972891882010476679),(1419,14093884498194169970782),(1426,1148538315999994054),(1427,140203907670214),(1435,292183169190877665041144496160),(1436,2535593383625649680658447555067936),(1437,309514329740872988889463619616),(1439,126037785274990669888921660),(1440,14093884498192559169598),(1441,12618036868861905264725),(1445,13134590746619634556964),(1446,37783285731457754704044064),(1447,76170738896019683243917379),(1449,9445881516150522241214),(1453,292183169117072673797705031709),(1461,13872496543862593724504),(1468,1711436585126035509),(1470,2393564521407059343750802237030431),(1472,8892375602351109079176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5121e2c4651341 0xc74424414587ce 0xc7605e83bf028a 0x19b2099c1330c71) (w 0x18c20c2c419030a 0x12e421986b506e6 0x442283570822 0xdce05e8319108e)) (q (w 0x204c1b981851091 0xc64423831d0702 0x10cc0c94185817a 0x166410f8a8c8327) (w 0xa1c3c189c30a9a 0x1e8c1cb8853104e 0x212422084330326 0x1cec33881eb02c6))) (q (q (w 0x1d4c494893312da 0x17e43a6874b0eaa 0x61442c860113b2 0xc644238001108a) (w 0x4fc42685e5063a 0x210423f8857017a 0x2f620c8381109e 0x2f442a807d1091)) (q (w 0x167c2908b0e827f 0x215419e85ff0c62 0x26120c2c411017a 0x1cb20c2c185017a) (w 0x18443e081cf075e 0x17ac1b68205157a 0x24cc09589170c52 0x1c1c38284ed1252)))) (q (q (q (w 0x119415b84a70e22 0x117c12241938c02 0x73e3828933127e 0x210406c81930f8d) (w 0x7ae204893f109e 0x211c22f81cf094d 0x36442341cf83d6 0x5f2102c3e303d7)) (q (w 0x81406c88470bda 0x1e8c3e38439108a 0x21640e781470282 0x4fc20c8381030a) (w 0xf7a0c2c0bd10aa 0x174422641cf87da 0x18341ab8185040b 0x215449f813f093e))) (q (q (w 0x7b40184185817a 0x81619e8204843f 0x18341ab813f093e 0xa1e05e8855127e) (w 0x11b418cc5d1089d 0x18341ab83ab080e 0x215449f813f093e 0xf8c0be431d817a)) (q (w 0x21642e885ed108a 0x20fc143831d0c82 0x215409f84190702 0x1e8a0bec185017a) (w 0xf8c0a388450872 0x1ddc4b684a3094e 0x69e20c845f034e 0x21542038a770791))))) (q (q (q (q (w 0xeb41d887c7029a 0x106421c884507c6 0x69c42c86410756 0xe0449f817d0d6a) (w 0xd5c0c280bd10aa 0x183418c813f093e 0x215449f813f093e 0x127c1ab8205017a)) (q (w 0x215449f860d027e 0x73c226414d817a 0x5f61ab833d06de 0x7aa042c1410109) (w 0x29dc09841a7829a 0x18342e8844f02aa 0x21541fa893f093e 0x64c42c86410756))) (q (q (w 0x102404281a70f8e 0x534423817d0d6a 0x183409f849f030a 0xd5c05e8855127e) (w 0x213c42084190822 0x176c42540bd8702 0x1e8a09fc8450a92 0x51c175814d839a)) (q (w 0xe0405e84550e36 0xf9c22d884682fb 0x176c42584cb02fa 0x5f628385e5017a) (w 0x186417581cd110d 0x1cdc49189291596 0x212c3c182290b36 0x5f442485db074a)))) (q (q (q (w 0x211405e83810a0e 0x174442a413f827e 0x4fe422813f02fb 0x152456582291325) (w 0x176c1d2884b0f06 0x2ec01141858702 0xf3440980db0aea 0x2f41fc818505d6)) (q (w 0x174442a81858a0e 0xf9c38d41a7908a 0x212c22d84cb108e 0x1e8c0e682eb05f6) (w 0x17940d388490852 0x2f409f85d110aa 0x5209fc165108a 0x14cc37940158dd2))) (q (q (w 0x24fc23f885482cb 0x123c35a41a78c1a 0x38c3ae41cd8912 0x7ae24d8854839f) (w 0x5f2102c5330935 0x10f435a428788f6 0x3a607481ce85f7 0x2c5c1018273158d)) (q (w 0xbea0e7c6010c4e 0x8542c142038866 0x1fb43f48452842b 0x844199833d05ba) (w 0x201a139c3a30656 0x1c9a07ac0f513ce 0x229217dc0db01a2 0x7bc08a431996d6)))))) (q (q (q (q (q (w 0x179418c411584ee 0x15602a828883df 0x69213bc1471259 0x85427a41a5862a) (w 0x8e01187428513 0x1f4a01cc0c90071 0x4ec064c78d027a 0xc6623488548277)) (q (w 0x211442a8001108d 0x22bc00688c0863b 0x2ec062833a86af 0x4862e6812086db) (w 0x80202ac5f700a9 0x149c141420181be 0xd0e1f783428507 0x72a18cc07d0631))) (q (q (w 0x14342fc41cb8be2 0xa661a2829886df 0x97a086c3330219 0x4dc039425f87c6) (w 0x4de0a0819280e7 0x23a0c9cacd039d 0x23e04e80970416 0x25e03584030655)) (q (w 0x427f837506e2 0xbcc13a41cf913a 0x215a105c06b09fe 0xcb2152c00d054a) (w 0x9d435a839905ee 0x1f1c152885908ee 0x100c03584ff07ca 0x227413481cf01ae)))) (q (q (q (w 0x1ac42e42758002 0x441cc8b0085e7 0x100c035847705e6 0x7d42b1808c85e7) (w 0x6640cf84b50966 0x227427f8af91376 0x1ac27f885d0806 0xcdc2ee8403113a)) (q (w 0x35c13a82f3093a 0x227400781cf09fe 0x7d61e78001001a 0x100c0a989bb0145) (w 0xf4c33486f484eb 0xd54196830505d6 0x21cc23b85af0732 0x10bc13a87c90366))) (q (q (w 0x20fc2ab89810f4a 0x1ac20181f510e2 0xf941d6800d0bce 0x994000889d09fe) (w 0x6ce0e7845704d2 0x177443d84350ae5 0x1e943e4867510e6 0x21c441f855704ea)) (q (w 0x22740d9826904ca 0x21da0d9c001001a 0x217457c80371702 0x1ac27f831f033e) (w 0x140c3ea41cf8806 0x140c47041f58fae 0x36c139427591da 0x7d413a812d0142))))) (q (q (q (q (w 0x2342ab81f9060a 0xeb42f381cf015a 0x3c13484ff07ca 0x6cc06b840300d6) (w 0xf3c000800d113a 0x2cc3fa889a815b 0x4b4105831e825b 0x17743e382a510b2)) (q (w 0x100c0d980d7015a 0x3c13484ff07ca 0x21fa056c001113a 0x4b62378a3b13ea) (w 0x93a0cbc645032d 0x27242b141b3801e 0x9ce00880228417 0xa9621183e308d5))) (q (q (w 0x1b8a179c60114dd 0x296a17bc8b9001a 0x3d21a2c98d01be 0x25c3f08717060a) (w 0x240c25e81531216 0x4bc10789df065e 0x14d42e788e1068a 0x37c16840f59076)) (q (w 0x1cbc01a8033020a 0x3cc052888d0096 0x14d42e885cf080a 0x3d607a84df1076) (w 0x2774321864d0511 0xc3c2008963033e 0x14d452e887112d6 0x3d641d80f511da)))) (q (q (q (w 0x1e3a107c3030421 0x13c07a428982b6 0xc3e15b8a1a81eb 0xd1607a80ad120d) (w 0x215c57c836512d5 0x206c0cf80d104d2 0x126c483800109fe 0x177442b4365920e)) (q (w 0x41b2827504d2 0x9d6483879d120e 0xd963de83670fc1 0x4ca1b3ca4904e9) (w 0xc244b0410b8216 0xf8c00241338bea 0xd14469836711f2 0x18bc4ee8a5a800b))) (q (q (w 0x238428088ed1056 0xd1446986530b9e 0x141e584ff0b12 0xd92002c27506ce) (w 0xf8c1d6815502a2 0x27b21b2c34511a6 0x2cdc21287bd080e 0x97443880d10b4e)) (q (w 0xeb451a85ed08be 0xd9c1a288d307c6 0x9d42a3800504ea 0x9d21b3c0051206) (w 0x16002890307aa 0xf4095808910d5 0xe143f0830f0d7a 0x1c143de84a90296))))))) (q (q (q (q (q (q (w 0x1094210887109da 0x97437e89270836 0xd943cc8919166e 0x1448585ed08be) (w 0xeb444c88f906ce 0x161a288d307c6 0x4d453b81bf14a9 0x2240a387bc8113)) (q (w 0x234c0028275080e 0x1613a898d068a 0x2ad2044c51d0421 0x1456e412b8622) (w 0x6fe3ce85df1162 0x2b4a13ac0df10e1 0x6fc483430f8b4a 0xdb407d41bf8ba6))) (q (q (w 0x5f4422434581b6 0xcc4550844482fb 0x6ee0dd845d08b2 0x9943f581d7107d) (w 0x106421485751306 0x69e0d38857108a 0x5f60be806b07d5 0x208421b889d0695)) (q (w 0x154c0f280428697 0x2272021c9291246 0x2b442282f5045e 0x11dc24088470d6a) (w 0x212403e885508fa 0x21140be87e883cb 0x212c0ef889c82fb 0x8be42486190a92)))) (q (q (q (w 0x126c409806b0689 0xe8442287eb0406 0x212403e88550632 0x204c2ba889a868b) (w 0xd9e3228a0086cb 0x108c13c893d14dd 0x174441588450aca 0x2274424893f0a42)) (q (w 0x21342df8227035a 0x25b4216436d8996 0x211c3e3873f07c6 0x108c06f80d704f2) (w 0x174441588450aca 0x2274424893f0a42 0x98c41f81ad044e 0x16dc0f4808684f3))) (q (q (w 0x2af40b781b105da 0x26f4565801914de 0x1cd449189291576 0x108c2a4850f0e6e) (w 0x139c2f8817083d3 0x6c41758325060a 0x26f453a8b4b1596 0x221c30c875f0eca)) (q (w 0xe043c181af08da 0x108c0f4859b0a56 0x24fc2a4850f1082 0x20fc113889d1092) (w 0x9e4426836d04c6 0x2b2a0f4c1ad080e 0x298c53a83051502 0x221c21486190eca))))) (q (q (q (q (w 0x1e0c0d7846d0f46 0x143c2cd852b0702 0x2274424893f0a92 0x101c131883f044e) (w 0x211414388470be2 0x9e442681ad03d2 0x6ec1e8870a835f 0x265435482d9070e)) (q (w 0x5320ddcabd0c32 0x15ac0dd84190852 0x6c4175808709ce 0x2b2c00c81cb02de) (w 0x24a44de896d1696 0x1cdc39a873f1246 0xa1c42385f1035e 0x210442781e9108a))) (q (q (w 0x212449f85490a1e 0xdb40d68227113a 0x2152043c279109a 0x21e043814d84da) (w 0x5be42b80df06fd 0x2c120d6c6a305e1 0x12c01141af862a 0xf320d8ca770cfe)) (q (w 0x148c44f41bb8602 0x7440d581c483d3 0xc4c17c818b03da 0x1ffc195832d0092) (w 0x173c129853500d6 0xa3c23189948357 0x1c2c55e80190322 0x108c49489bd053a)))) (q (q (q (w 0x14ac42287370e6a 0x213426585010ba2 0x1524420884f0622 0x1f44248149127e) (w 0xd52113c2af0452 0x3a43e3822700d6 0xd1c2e7884b0a6a 0x6ac1ce87830702)) (q (w 0x2d2c0b682d0844f 0x140429587371246 0x2c03187ff109a 0xe743c18229044e) (w 0x94c03e88490356 0x173c42585490a6a 0xb5c30c41ab927e 0x266c39b87670b36))) (q (q (w 0x1240b68b4b1576 0x15241c0813f0846 0x212449f884d0a02 0xdc168413f80fa) (w 0x94c188813f065a 0x2c2e7884b0a6a 0x137c168413f80c6 0x15f45928010844f)) (q (w 0x89c426882b047a 0x4fc19482fd006e 0x1f4424800b00c6 0x173c2c4853504a6) (w 0x6dc257413f8356 0x115c1b58859050e 0x6de03e8849127e 0xf7c18980d30705)))))) (q (q (q (q (q (w 0x4fc07487c7036e 0x3a62e7884b0356 0xf7c1e281cd0f8d 0xe041d387830292) (w 0x21142118b0906aa 0x1f4424893f050e 0xf141c08164827f 0x36402487c7006e)) (q (w 0xa1c422842304a6 0xc4403e8849127e 0x3a44298063027e 0x212404281310a6a) (w 0x7ec42c406380fa 0x18e074885300c6 0xadc0a084651411 0x63c031827a810b))) (q (q (w 0xcf4226406384f6 0x18bc4f940e98666 0x258c0f4819f0ca6 0x2234277413184a6) (w 0x21418287a30f8e 0x17b422f82d304ee 0xf8c49f84230c02 0x21240318847108a)) (q (w 0x62a09fc53500fa 0x7140e181ed0066 0x25629a888d012a 0x54436583890f05) (w 0x13bc4ef8887026a 0x20fc1d887c7012a 0x1524280884d0262 0x4fc42c83d510a6)))) (q (q (q (w 0x24fc211860d099a 0xeb403e884907c6 0x21140318847004e 0x562098c159109e) (w 0x21e1ea8853010e 0x1dcc1f189eb1231 0x17b42e88245108a 0x211c03e884908be)) (q (w 0x21c42c893f00c6 0x1ac2e8813080c7 0x10b2031c0631042 0x1cf203ec4610df6) (w 0x17c422f82d309c2 0x4c60bd8224810f 0x131a031c40700c5 0x18c0a6413f8476))) (q (q (w 0x96c1538b40829b 0x1d2c499817108be 0x20840cf85e30bf2 0x21540a28859029a) (w 0x4020acc16f00c6 0x13b4491892903c6 0x221c3bc87710576 0x55c38782b70f46)) (q (w 0x3ec2378783026a 0x3143e3884b0512 0x35c00f805f0bb6 0xdfc18e88571136) (w 0x212418c80df108e 0x178c420884f02b2 0x2084031885510b2 0x252c0d34101829a))))) (q (q (q (q (w 0x21240968145010a 0x215c30081cf056e 0x211c1bf81830f8e 0x178c06f889b01ae) (w 0xc7c031885510b2 0x20843f5810109fe 0x4c444d4101829a 0x67c08087eb0062)) (q (w 0xc403181ea8063 0x2124211820c8063 0x2b41f28005075a 0x179406f884706fe) (w 0x18c42a8031109a 0x5941a541018cda 0xe8c2ed82fd1096 0x1f1c38787731372))) (q (q (w 0x179406b83fb1136 0x215c4238031109a 0x404422828706fe 0x212a098c06310aa) (w 0x24a439d88310586 0x152c3b887750936 0x35c44d87c7018a 0x4c442980b3104e)) (q (w 0x18044238031109a 0x2114143837f10ae 0x4c603188550202 0x1f1c06584190109) (w 0x35c44d87a31296 0x21240a2845f04ee 0xdfc42b86010262 0x21342f28287108e)))) (q (q (q (w 0x211403188550062 0xc1403e41318202 0x18420c80bd064a 0x1f1c4a582fd0aea) (w 0x211c0a280d71136 0x21540808845050e 0xb7205ec84900c6 0x5f41b38203040a)) (q (w 0x5160318855108a 0x215408083651089 0x1594384414d80c6 0xa9c0ef86371096) (w 0x1cec11482db0936 0x1dac3b387830d8e 0x8bc09a84bb02b6 0x11042408887068a))) (q (q (w 0x6140a684190406 0xc442688530166 0x2f424f813110b2 0x2114143837f10ae) (w 0xc603188550202 0xdfc01881e50289 0x21640808845050e 0xc605e849f0262)) (q (w 0x109c251834d0c21 0x215401881c08167 0xcf4587403180c6 0x105414f801680c7) (w 0x40621288b0817b 0x8a098c43d0375 0x22c20a2c0d5019e 0x18a0a6c8c3000a)))))))) (q (q (q (q (q (q (q (w 0x108c1e14063890e 0x117c2f68b3682b3 0x261a0b7c423075a 0x3740114171887a) (w 0x5f64dd817b81a6 0x61628e83111611 0x63e2f385e51171 0x1845c080890a7d)) (q (w 0xbe4199800b0806 0x1eb405687aa80c3 0x2b9405682e08113 0xad41748322834f) (w 0x5c20d5c0ed01ca 0x2b4453417187f2 0x119448b41b79172 0x108c21487aa8377))) (q (q (w 0x73619c88b48383 0xc2049c4270125 0x3d446941cf8d1e 0x8d410f82a883bf) (w 0x13d400483770636 0x67c291800f12d6 0x258c31782148013 0x25ac27a800906ee)) (q (w 0x260cf852304b6 0xf7a0f1c5d30061 0xc441e5882b0922 0x2443184070a46) (w 0x4d411186a483cb 0x25407d8a9f055a 0x1da4035897112da 0x174c0188b790eca)))) (q (q (q (w 0x173c43285490766 0x21841d683e30846 0x101c436887103ca 0x8842e6800910c6) (w 0x50c14e40958012 0xe942cb87850c42 0xcb421782190702 0xcc01a87a5007e)) (q (w 0x28c2af81b107ba 0x1cec38787c902a6 0x1d7c3b389271266 0x218455b85ed075a) (w 0x21cc1828311051a 0xcbc42f823d0062 0x15242e885d300d6 0x219429185cd10e2))) (q (q (w 0x24203886d0b9e 0x99c0184009812a 0x68a04ac5d3007f 0x174c0e741a3858a) (w 0x17b448c40098012 0x47a0e7c3e308be 0x16840b241e58222 0xf2c203816903d2)) (q (w 0x146c02b831f01a2 0x218c00485cf048e 0x78c0dc882d1002 0x15c358800880af) (w 0x59613b87a480af 0x6e61c8839b0b5d 0x2c2c3e48381026d 0x216c20483370912))))) (q (q (q (q (w 0x217c211831110d2 0x1040718748826f 0x2bbc0c2810d0932 0x146c2e781370372) (w 0x1fdc4398057093e 0x1744004886107ea 0x21841fa831107be 0x1da40ed813e81c7)) (q (w 0x1b9c4d989271266 0x108c1d683e30782 0x8842f6845f0c02 0x219426f832305d6) (w 0x2bd443981b90b9e 0x146c02b858901c6 0xb4c11041378012 0x2bd44398137060a))) (q (q (w 0x4de004805701c6 0x2c2c1c0895502c5 0xeb416983e3060a 0x17b422f885f0846) (w 0x4dc19b85d1027f 0x146c57a8873080e 0x38c02b80090b9e 0x1fdc0868492826f)) (q (w 0x15c24f80090b9e 0xf3c00481b9080e 0x4362e8813701c6 0x101c3fb813f10e5) (w 0x38c2e8810d066e 0x15c004851b0b9e 0x146c53040e3820e 0x174411f41078012)))) (q (q (q (w 0x4de2e8814c821b 0x1d7c499881d0875 0x180414684230c2a 0x15942e98031034a) (w 0x3c0d585d1047e 0x17f402b882b0b42 0x2428d80e3020e 0x191c07181ab029a)) (q (w 0x20ac2d085fd0ba2 0x41c007851b00ae 0x35c3e8413f8012 0xc141ac824b02c7) (w 0x4fc0c28b09029a 0x191c07184df047e 0x174c01885fd0ba2 0x146c02b882b0b42))) (q (q (w 0x271209fc1070012 0xfc41e819f0056 0x38c2e9882b0b46 0x190409f80570a36) (w 0xc2004c009020e 0x974004402b84ba 0xeb41f181588013 0x78a01fc00d000a)) (q (w 0x174c01540098012 0x1d7c49381ce8057 0x38e2e681de80af 0x117c16682d90549) (w 0xc2083c4230bea 0x15c179413f8bbe 0x1c6455d40578846 0x61621185491252)))))) (q (q (q (q (q (w 0x9ca08bc1171611 0xe640d2c01b002e 0xa4c2d88ab88357 0x18042e985d10062) (w 0x2de421788b28373 0x174c2a485d10062 0x1bca0dcc1b911c6 0x1524258821305d6)) (q (w 0x2447788e312c6 0x10c20e7c4010a6a 0x1ac195804b06ea 0x8e443389630962) (w 0x1d944998a75039e 0x100429a81b90ebe 0xcbc22b80f50b9e 0xd7408b404b8012))) (q (q (w 0x39c07584790046 0x24dc15b87dd01c2 0x174c2e88031115a 0x23a443689050bd6) (w 0x115c19780090096 0x12e07a84010a6a 0x8e4070c935156d 0x1ec43df85d3110e)) (q (w 0x173c02587b90f66 0x3d422b832f0012 0x12c404b404b8056 0x1ac1e581570362) (w 0x12e02584010a6a 0x12a073c5570061 0x2492025c12f0b9a 0x25c194838105d6)))) (q (q (q (w 0x14040af830500d6 0x25e2b384cb0a92 0x1ec40ab8a7701fd 0x1f5406f88b70cea) (w 0x100443288a501ae 0x14d404b85cf00d6 0x25e01580f50802 0x2174075c25d10cd)) (q (w 0x100429a815714ee 0x41207fc00900d6 0x97401a886701be 0x277c33f8013019a) (w 0x91c03585350012 0x1f5c11487948027 0x4d40ad81530f22 0x2a743b586c70026))) (q (q (w 0xa3407f87b3085e 0x3d404b88a703c6 0x100400485d10b9a 0x37c0244013801e) (w 0x25c401889b102da 0x1dac3b285d30cde 0x19d41758a9d117e 0x1f741968291085e)) (q (w 0x55c0a984bd0f72 0x1ac20085350012 0x4bc2e888ad0796 0xae2024c30b01ea) (w 0x37c06e82d10066 0x19fc4ef85350012 0x2174375409780d6 0x19d43dc80e714ee))))) (q (q (q (q (w 0xc2c07a806b0a6a 0x25c45f85d1115a 0x4bc02584010092 0x51401982d0819b) (w 0x3343ee80d701aa 0x4bc035804913be 0x3c00985350012 0xce1d984428027)) (q (w 0x280a024c02b10e5 0xc4066c4cb0a02 0xbac2e785d311c6 0x12f43df832d085e) (w 0x23bc200853502ae 0x4bc482806b0012 0x22cc18580f50796 0xd408240338066))) (q (q (w 0x14d400480db10ba 0x277c04b804900d6 0xcbc00780130066 0xf02009c4010096) (w 0xce1d683e30846 0x32a01ac2fd0209 0x7c40c340498892 0xf6c23e8b0e8097)) (q (w 0x2fe05f8030812f 0x32e1c3854d0d95 0x27f2073cb3b1429 0x4c207ac603083a) (w 0x1f6a062c3fb018a 0x287207fc40f0522 0x47208bc6f10ed6 0x45e21781170d12)))) (q (q (q (w 0xc2097c29b0061 0x944018413182f2 0x2e605c803082bf 0xc2061c0c30061) (w 0x177401841798bb2 0x5fe0bf8030830f 0xc20d8c2970061 0x91c0c541818302)) (q (w 0x6e614a80308317 0xc20e7c38b0061 0x282c01841db95a2 0x7ae4dd803083d3) (w 0xc2101c6770061 0x151401841098212 0x84e1ad8030840b 0xc2055c0ab0061))) (q (q (w 0xe401841f383e6 0x6fe0df80308073 0xc20bec17d0061 0x244534031830a) (w 0x10bc00a4185915e 0x178c4a68b16802b 0x18fc1f78096842b 0x6ae1c781aa812f)) (q (w 0x2bb210fc20513b9 0x109c065422187de 0x88e2e082768197 0x6aa0f0c1e111bd) (w 0xa61f78029145a 0x26920d5c269027d 0x3b42e881ab0aea 0x16240d240e581ca))))))) (q (q (q (q (q (q (w 0x98409f40ed8532 0x120c43385d111d6 0x394075422581ca 0x8940764227827e) (w 0x10401140ed84fe 0xc4401480a5064a 0xbd40b882270686 0xa61f780ed0732)) (q (w 0xba2020c3131621 0x2962ba80bb001e 0x15d405d800f0669 0xfbc1cc82f50082) (w 0x3cc29b404182e2 0x8c17381f90ba2 0x176c1f780bd014a 0x2ec2ba804109be))) (q (q (w 0x2692014c029001e 0x1744072874904c2 0x2f409f83cd05fa 0xa61f780410052) (w 0x6c23a80a7082d 0xa6020827f0052 0x10f4219827f0035 0x9fc0d240418052)) (q (w 0x296014843d0866 0xba4173822b0645 0x9fc00b837d0022 0x10f402080a50746) (w 0xa61f780290866 0x12020c0c302bd 0x56c1014005801a 0x22604487ba814b)))) (q (q (q (w 0x1312053c1e50249 0x4c44e40bd81c2 0x2302070c8c10027 0xd640b1402b8056) (w 0x33445f81fb118a 0x230c082842305d6 0x78c09080db1142 0x14d42e8806b116e)) (q (w 0x2445c89a70b9e 0xac43080e1116a 0x1734461402b9182 0xac52681e281c3) (w 0x39607b802b9182 0x64a076c0bf01f5 0x17141e940f38166 0x15a41838927137a))) (q (q (w 0x19145a9412188ba 0x5c633a800482c7 0x61a083c1070009 0x24d4387419384d2) (w 0x180c20f41e5956e 0x7ee57e885e83f3 0x4060e081010f79 0x706459800d1189)) (q (w 0x218c42f80ad10c1 0x7f618881fc844b 0xba113c0f71181 0x604017422b838e) (w 0x8be10187968303 0x8d606980dd1349 0x199211cc179037d 0xcc00240af815e))))) (q (q (q (q (w 0x228c23087ce8067 0x916488874e847b 0x22ba0a2c1eb0289 0x14c0174247847e) (w 0x92e49584a680a7 0x94614984290c31 0x6e20e1c1c3005d 0x5ae0b5825b0332)) (q (w 0x43e883f700cd 0x4fc0c387cf03ea 0x1bfc04f80bf01ae 0x5040a4825301ae) (w 0x29a033c135028e 0x74c097807b08e2 0x9c06f87ac80f7 0x1f42053c7ab0f6a))) (q (q (w 0x1f643e7802701be 0x84c27f80a70272 0x8c409881c7027e 0x80a013c06503a2) (w 0x4d409c87c312ee 0x19c06b80d101b6 0x1e6c0f987c2814f 0x1ebc0f18088825f)) (q (w 0x11c36e41c783e6 0x8c3ad833b046e 0x4fc0e3404780ca 0x344053804700cb) (w 0x9c12780df04b6 0x36c06b8067001e 0x5ac044813a804f 0x78c18b80df04b2)))) (q (q (q (w 0x5fc09f805f0082 0x4f43e1404181ae 0x35c02080d10ec6 0x4e43be404181b6) (w 0x3c01380410286 0x2b43ef402781ae 0x1f7a020c7d10f9e 0x101428287cf0002)) (q (w 0x61c10187d507f6 0x36c06887d10f86 0x1f4c233877d01be 0x19c09a81430272) (w 0x11e013802f01ae 0x29e06b889d0fa5 0xbea09dc22f1349 0x36c00e88050116))) (q (q (w 0x4fc3c4408b81a2 0x1d1a0b5c08b0406 0x5ac056878b0406 0x36c06f81e30276) (w 0x9c44e416b81a2 0x96c23986c8838f 0x1ec02c824f14e2 0x1e343ad80bf00ee)) (q (w 0x36c06881c70f5e 0x29c09e80d7001e 0x4d40338027008e 0x11e09f87ce804f) (w 0x9c16389dd1139 0x3c05f820480cf 0x1de013889d13ba 0x4f404483fb02d5)))))) (q (q (q (q (q (w 0x9c00481350272 0xfec101407b80ee 0x50c056877d0f9e 0x1bfc3ef87d10f86) (w 0x3c03d40a7826a 0x1dc06d80d1014e 0x19c013800904a6 0xafc088406781be)) (q (w 0x6243f9811f15b6 0x4fc10981e901d2 0x2fc0d1821f0372 0x35c00780d102f2) (w 0x9c0c38009026a 0x1e6a013c06701be 0x1eba03bc1470282 0x35c03b83a90272))) (q (q (w 0x9e013806704a6 0x2e400e81390f85 0x2b43e840678186 0x4e402040778f9e) (w 0xfec20283f30112 0x50c02c877c8083 0x1dea03dc79b0f86 0x4e409e801d00b2)) (q (w 0x295c07d80d100f6 0x36c033401d826a 0x1e2200ec041003a 0x1063c58797015a) (w 0x4ea00ec0d70039 0x19e09a87df027a 0x1ee10080ad0115 0x4fc020813d00ed)))) (q (q (q (w 0x78c033807b00b2 0x37c06d80d101f2 0x35c00e8113001e 0x16420180fa80b3) (w 0x7600e80bf026a 0xffc4ea83ad1145 0x234446a817903be 0xf8400e80270282)) (q (w 0x37c01580d7013e 0x1d6c0a087c280b3 0x1de3d380c880cf 0xadc16a8a85037d) (w 0x22d403281cd08de 0x9c09c814111aa 0x1641f0818701be 0x34403380770406))) (q (q (w 0x4d400e80d701b6 0xb40008046804f 0x1f4c3e88147025e 0x1dc1018059004e) (w 0x36c0688067030e 0x7409a80df01ae 0x9e00782e6803b 0x1fc2016c533005d)) (q (w 0x1cbc1a082690b9a 0x11e007833b066a 0x1ca202cc5010395 0x31c0024065891a) (w 0x1ee12f800480cf 0x12045c3f702f9 0x2456d405780ae 0x29e0968004813f))))) (q (q (q (q (w 0x6b205cc1950265 0x17c409040c785be 0x21e1f180868193 0x12074c48b0215) (w 0x14c401740f982de 0x446118802e8217 0xba089c233005d 0x14d4017411f8262)) (q (w 0x4b6294802e8243 0xba097c52d005d 0x149401741318a3e 0x4ee11b802e8267) (w 0xba09ec1b5005d 0x1a4017416b845a 0x1ae035802e80d3 0xba02fc05f005d))) (q (q (w 0x5fc017405b80b6 0x5f60cc802e82df 0xba0bfc19b005d 0x60c0174189833e) (w 0x6560ce802e8307 0xba0ccc1bd005d 0x11c0bc402f838a 0x115c26d40478e5e)) (q (w 0xfdc03583288337 0xb40348ad6833b 0x9c016819c80d3 0xca20cfc2e90046) (w 0x2c1a0d1c06b005a 0x66c3e141ad880e 0xfdc06c83df12da 0x42fc87470eaa)))) (q (q (q (w 0x2c9c3ac85e5008e 0x66e1f4802305d2 0x66c28181870e05 0x8c1748b270eb2) (w 0x9ac0d1419b84d2 0x66c39383fd027e 0x66e17480270046 0x49430080850a85)) (q (w 0x66c041873100aa 0x57c08f819f00d2 0x8c13e80ff017e 0x113419d82e9004e) (w 0x18340078341066a 0x1c9c3ad83e9008e 0x52422840558356 0x67c3b187310e8e))) (q (q (w 0x9c01180690336 0xfa400782e9008e 0x1d6c02a81ab0e4e 0x1540cf81a680ab) (w 0xcec1a083350356 0x10340d34055801e 0x1c9c02a84230eb6 0xd0419a80470356)) (q (w 0x9a4136800f0676 0x42c20282bc808f 0x9c17481a280ab 0x26942038023001e) (w 0x26940f18267008e 0x1ac0174023808e 0x11e03581c2804f 0x272034c3a30441))))))))) (q (q (q (q (q (q (q (q (w 0x16e03c811100b6 0x20e089816b03b9 0xd204ec42316f1 0xcaa01ac00b07fa) (w 0x8a07fc06b005a 0x582092c67f01b6 0x34401141498312 0x33c011416181b6)) (q (w 0x37c1a4419b81aa 0x228a0cfc1ab1222 0x37c38641a38356 0x14520dac19f11a2) (w 0x67c0e441bd81be 0xef41dd80cc838b 0x95c0ca821a838f 0x1d9412e8a7510c6))) (q (q (w 0x8ac0c6821903b2 0x9340b681730386 0x4842e888a3038e 0xf8443e826700d6) (w 0x5ce14680091192 0x7140b983d5119d 0x15440cf88d1036a 0x2344071819f11a2)) (q (w 0x1b440924173833e 0x172c54c822a838b 0x71e13882410106 0xc1458380370651) (w 0xbc115818d09d2 0x4ec03b82da8393 0xcfc09381c90432 0x299431287730e46)))) (q (q (q (w 0xeec1da81f9038e 0x233c08585d11146 0x133426585490476 0x17ac1f0880110fa) (w 0x67c46880091192 0xa3412e886304ce 0x23543008a3f06a6 0x154c26c407782e6)) (q (w 0x71c3a08a650492 0x10ac1dd83b9076a 0x29d434886270816 0x1dc3af87651266) (w 0x132c2f5880110fa 0x42c2e888a30c02 0x173c46380bd119e 0x24464817311aa))) (q (q (w 0x67c4688267051a 0x22d4237833e80ef 0x17ac499862701be 0x23240b988d50c02) (w 0x2f612e88630012 0x1b043af80771539 0x23440b988d5017a 0xcfa03bc28d033e)) (q (w 0x5cc46a8077056e 0x234a03bc25d10c6 0x67c46880770b9a 0x30c0b7815e80ef) (w 0x234403b81e2817b 0x9ac09f4077833e 0x6d449d88d11222 0x42c03580768217))))) (q (q (q (q (w 0x42e02f80fa80ef 0x49e11582070385 0x8aa09dc25d0301 0x28ac48c415f8226) (w 0x1c4c39c89270aca 0x233c28082570a92 0x1f4c4ea88d507aa 0x63412c821901ae)) (q (w 0x70c11581270996 0xdc00283ad118e 0x41445182eb05fe 0xf3c03b800b006a) (w 0x1ac00488c90be2 0x6b2005c4070242 0x173c0ca85d1041e 0x101c090806b0012))) (q (q (w 0x1ac2e881ac8303 0x49c02685cf0242 0x1ac00481c30302 0x2c09d81818242) (w 0x62c0f1413b879e 0x844026802f03da 0x1ac0048b070606 0x17440c084070242)) (q (w 0xf3c00588630276 0x484203800b10ba 0x254005c80100d6 0x234400081a2812b) (w 0x64c05b413b812a 0x25446884df0276 0x60609f88a28277 0x35c15387d3014e)))) (q (q (q (w 0x62404a88d104b6 0x2344134813b1192 0x40c040a7812a 0x29c0c388c70a22) (w 0x29c135809511a2 0x23441a4809511a2 0x62457140a7812a 0x2dc1bd85110277)) (q (w 0x228c0c38001118e 0x235404a88d1027e 0x2544688349014e 0x624098802e814f) (w 0x234413480a68303 0x134430c4095812a 0x5c00d8022814f 0x44c2da40118022))) (q (q (w 0x49a00bc12d0ab6 0xc4c5c0816901be 0xfbc01680ff00d6 0x4200dc0d30746) (w 0x17c011412d872a 0x8aa029c05302d3 0x22d20c5c1f103ee 0x3643e44193812a)) (q (w 0x217c0008860832b 0x68e08f8212833f 0x17940d6c0df10cd 0x71e132885e836b) (w 0x5a407d41c981be 0xfcc05f815701ba 0x72e134823882d3 0x5ca084c1a30211)))))) (q (q (q (q (q (w 0x29dc092417387d2 0x496201815700d6 0xa0c12a813d0929 0x1a0c0b18477034e) (w 0xe8c32280170366 0x18640128786802f 0x1e9441281f9002a 0xe243c281551302)) (q (w 0x7ec25284ab06c6 0x25b43a6892910c6 0x37c09a860d0eaa 0x72c2c481730116) (w 0x6d40b985f904d2 0x9606f886c802b 0x34c093816f0045 0x57a09ec06b01ba))) (q (q (w 0x37c09e411f823e 0x9a4012802d02bf 0x407b8265002a 0x2194097813c802b) (w 0x2443d2413d81be 0x5a406f80919302 0x4f42a481a381a6 0x1d344948265037e)) (q (w 0xef4039413d8bf2 0x29d439d825700fe 0x1d943b382b30d12 0x8a40d1829d0ed6) (w 0x1e144328a19085e 0x219c3e489810f4a 0x4d40ad818701be 0x34c04580d902d2)))) (q (q (q (w 0x8240df80030b12 0x25c132813d0002 0x1fe13480150b12 0x1fc2f285e90359) (w 0x28942a6861880ff 0x92045c53903f2 0x5403f82650036 0x6e0ab80ec802b)) (q (w 0x56000801501ed 0x9a400a84ff02bd 0x24a45138158804b 0x23203fc42312ca) (w 0x23600a8269030e 0x14204bc503116d 0x5ac1154051830e 0x344011816f0426))) (q (q (w 0x144007806b01b6 0x23400a84ff04d2 0xbdc2ea8096811b 0xeb4106400d801a) (w 0x63c06b81f501ee 0x1440c380b70202 0x54134808d001a 0x892006c173004a)) (q (w 0x22dc00b805184ca 0x6dc2838503117e 0x94006849f015a 0x71c006c015001e) (w 0x5e00681c8802b 0x2ac45a6801f018d 0x22c411e82fb0e36 0x217c00e817901ae))))) (q (q (q (q (w 0x1d54064896d04ca 0x22940f784cb0e96 0x17944548269030e 0x229c45685071142) (w 0x5c488800d1146 0x100c035801a804b 0x100c0a98144811b 0x2de0b782fa812f)) (q (w 0x31e12c81150331 0x159431984b50c71 0x31c12d818d0e72 0x7ac05280410452) (w 0x152405b82fb017a 0x229426581791162 0x942018015030e 0x1fe413485f700d6))) (q (q (w 0x22b428380170bca 0x49a012c00d114e 0x912026c1c3009a 0x2284451823d0202) (w 0x100c07880fe8193 0x76c06483a30c8a 0x2f4109827d0362 0xbec281816b0106)) (q (w 0x2dc452822b01b6 0x5400e818701ae 0x229c3fc826900d6 0x940168017001a) (w 0x1941aa81a4801b 0x4cc03583f7164a 0x6cc12d40158622 0x1ac023802f03da)))) (q (q (q (w 0x14a00bc1890266 0x32012c0fb019e 0x14e0068ad5002a 0xba032c1310e89) (w 0xbe098816b02fe 0x20e029800501ed 0x9940c3887b033d 0x14c134800d002e)) (q (w 0xc145be87c8816f 0x1864032810905b2 0x24a401984d10122 0xeb4211860d12ca) (w 0x115c0ff87a48067 0xab43e48a470212 0xcc38340658846 0x47c01781dd00ca))) (q (q (w 0x2194098857700d6 0x29440cf8861030e 0x3400785f7002e 0x2dc029817304d2) (w 0x14c0c982650106 0x3dc00681fd0067 0x32019c033015a 0x2940bd400d802e)) (q (w 0x340e3405387e6 0x4aa006c26d0066 0x6ac0064033874e 0x4bc0c1822a80cb) (w 0x1734437408380be 0x246211827501be 0x29606f85cd092d 0x27a205bc0df092d))))))) (q (q (q (q (q (q (w 0x9740fd40c9848e 0x2dc2e88423048e 0x97404840d1814a 0x2dc06885d11162) (w 0x1cdc05a4091814a 0x3643ef40a58f2e 0x3b611f89e881a3 0x2440de40f18ba2)) (q (w 0x37433f802281ef 0x55c080c06b14ee 0x3dc1f88267022b 0x1ebc21780e281ef) (w 0x24407b80f10026 0x108c4564091816e 0x108c45340f79206 0x4842ff412b91da))) (q (q (w 0x51602f8234827b 0x20c26e804b0ac1 0x3c0dc404b825e 0x55e007860a8107) (w 0x84a003c00f000d 0x3c0eb4159801e 0x5a600782c082bf 0x4220b5c00f0d05)) (q (w 0x3c0634109801e 0x31e17580cc801f 0x92a066c46501a1 0x37c4324173851a) (w 0x5b4026819c82f7 0x1ac12b8b4b05d6 0x37c52f416d8a92 0x29d40b680ea82ff)))) (q (q (q (w 0x8742a48b790eca 0x48406f817f0dd6 0x2dc13380090b9e 0xd641af40918122) (w 0x5b602a81bc81d7 0x3aa0bfc5cd04e9 0x9740bf80df01b2 0x3ac06f887281d7)) (q (w 0xf54133816d04ba 0x197a048c0b70122 0x5ac01681130316 0x19fc07740b78c8a) (w 0x36c4d240eb835e 0xff42ba815f0176 0x44e1b08b388177 0x57a0b5c991120d))) (q (q (w 0x12622480c10092 0x241c3dd88af128e 0x5041ac830d01f2 0x24446084cf0fbe) (w 0x30612e886f1212 0x35c3ef835902d5 0x97443780c107c6 0x30604888c11212)) (q (w 0x51c21482231429 0x230423084f081f3 0x1e404c415f8122 0xde41ba80070222) (w 0xe4c404805d06ee 0x1ac1fe80bb021e 0x1c024815c800f 0x1ac1fe81c501ae))))) (q (q (q (q (w 0x6840998210800f 0x15d417e805d088e 0x129c1c0880901b6 0x10a4128876912da) (w 0x57c04887bb02ba 0xff40e2813501ae 0x1c483854900d6 0x240424f80c1092e)) (q (w 0x5ca024c5db11be 0x20241c485750832 0x152402481550f2e 0x71409a8007120e) (w 0x125c060849f00d6 0x237c1fe815f1202 0x44a003c2670bb6 0xa3421183e30282))) (q (q (w 0x22bc07e8049800a 0x244460815f000e 0xd44044007892e 0x244035813b005a) (w 0x99c00380c1092e 0x262406b821680bb 0x1c24b80c10276 0x1421183e3075a)) (q (w 0x244460805d115e 0x10fc05d400784ce 0x1763ef81e5120e 0x106425d899f0539) (w 0x2024062857506d2 0x17448485d7120e 0x4d40ad828b0f2e 0x176c06b81c511be)))) (q (q (q (w 0x100c48080911182 0x234409287bb00d6 0x12a02ec497000e 0x4bc17f81830246) (w 0x23ac0c4825a8097 0xa9c159810300b2 0x23d444a829d00e2 0xde452740598272)) (q (w 0xe94192815b011e 0xd4417580590f2e 0x47408d83c700da 0x1d9434489bd12e2) (w 0x15245bc876b0ebe 0x202406d804b11be 0xa4c06b87df0272 0xeb400280b1085e))) (q (q (w 0x1eec02e88af06ae 0x2404201806b024a 0x1c46880911182 0x58c108404b892e) (w 0x5c40c482591212 0xbf401b88af0386 0x1eec3ef880901b6 0x49406b8b8101fe)) (q (w 0x100c1d1806b005a 0x24446084970096 0x2344027800711a2 0x2440154007800e) (w 0x12e2e88006806f 0x1afa02cc4610909 0xd4051405d88c2 0x99c3e4812100d6)))))) (q (q (q (q (q (w 0x974439885f061a 0xdc00280090122 0x256c09b4035800e 0x251c133806d8242) (w 0xd400280070122 0x140864035806e 0xd601b8035000e 0x2a8401081e700e9)) (q (w 0x45c1408389070e 0xf8c05889ad0252 0x4f2010c4290526 0x17444f44071880e) (w 0x9744344075800e 0x1bac42d80750042 0x1d60a38037006a 0x844d987690595))) (q (q (w 0xc08680b1007e 0x2c402c807a8043 0x1c01085d1115a 0x51c03a8035006e) (w 0x35c024879a8043 0x1e942e8823f00ba 0x2443d6800704ba 0x8604881930042)) (q (w 0x8201ac49f01c5 0x1a010c0070026 0xe4c00840138026 0x960a580248023) (w 0xffc038806d0ca5 0x99c04880070bae 0x38400280ec806f 0xd401b80070122)))) (q (q (q (w 0x153c04e4035800e 0xa044d981770ed2 0xde211828d007e 0x1f5a02cc04b0191) (w 0xfc15680a9004a 0x1d943b4897112da 0x173c46b854916f2 0x99c20384230012)) (q (w 0x1ac2e78b0680bb 0x7c1ec8305080e 0x22c2a48695006e 0x1bd43b4890f013a) (w 0x12c01f807f1366 0x17c41f183ad051a 0x1c010805d0242 0x2440c9802b00b2))) (q (q (w 0x1f5200fc0350006 0x36c2e78105018e 0x101c03580250f92 0x2a409084230012) (w 0xd402e801f04ba 0xac02c80070042 0x12200fc0910326 0x2a4012403788c2)) (q (w 0x15043ec8a23080e 0x84003801f0a76 0xdc21183e3075a 0x2440c9802b00b2) (w 0x121200fc267006a 0x974383886d055a 0xde14683e300fe 0x2a4012820d0fb9))))) (q (q (q (q (w 0x17c40108407006e 0x3dc003800911d2 0x22fc45683e3075a 0xd430688cf0122) (w 0x7e133801f0096 0x7a010c46710cd 0x116407a40138026 0xd61a784a2803f)) (q (w 0xac02c838d0009 0xb3401040378122 0x108c00488ef007a 0x164002828d012a) (w 0x8600380910056 0xac2f880370129 0xab43f140378122 0x108c03f870701ae))) (q (q (w 0x9744398005051a 0x2440158059012a 0x9410687e2807b 0x101c01e80a90232) (w 0x1404a8423075a 0x842f8800700b2 0x8401b80910056 0x1904038402184ce)) (q (w 0x99c00380130042 0x8600980070d62 0x15400583e301e1 0x2440158013000e) (w 0x1e13482670042 0x21ca005c17d04b5 0x19446a401380ca 0x961cf812c8043)))) (q (q (q (w 0x702008c39d0021 0x34459402b801a 0x4c40358068806f 0x1261fb8100807b) (w 0x78a025c007027d 0x1c0c34055800e 0x8c02f812680b3 0x4e132801280bb)) (q (w 0x117c132860102c9 0x14070406987ce 0x1c613288ae80db 0x5d203ac0070185) (w 0x1c1374079800e 0x22e003817880ff 0x20a047c00703a9 0x1c0e74083800e))) (q (q (w 0x26600381da8123 0x56204ec00703d5 0x1c05540b1800e 0xe600380388157) (w 0xc205dc007037d 0x1c05f4031800e 0x306003816e817f 0x2f200ec0070039)) (q (w 0x1c04640bd800e 0x6e003801a811b 0x47a061c0070211 0x1c04b40c5800e) (w 0x1e0038052812f 0x1f7a029c09d0335 0x1b41ab409d812e 0xdc457406d829a)))))))) (q (q (q (q (q (q (w 0x8601088d0806f 0x31e460800d1189 0x6e1f981450035 0x1da064c1430545) (w 0xac036407787d2 0x17bc437402b829a 0x210c0dd406d8bc6 0x147401940db8c3e)) (q (w 0x12c0e388ae8067 0x38e02588ae81c3 0x38611380df01c1 0x36c045c08b0175) (w 0x6542fc874b1266 0x304058815c81b7 0x223407d802f01b2 0xc441fb806b160e))) (q (q (w 0x36c27f85730066 0xecc37b826510da 0x164070807700da 0x21ec06d40338692) (w 0xcc2c4826510c6 0x164070807700da 0x8ac1878aee8067 0x34c11a80c100ba)) (q (w 0xfdc035802d01ba 0x36e0a080d080ef 0x2ac13e82bb0175 0x1e5c06080bd0452) (w 0x1f7c0aa823508ca 0x1dc06c80491202 0x21bc158806d01b6 0x12637b803311a2)))) (q (q (q (w 0x237c43784af011d 0x34402c80771202 0x109437b88d1019a 0xcc46880490f76) (w 0xce11380df01c2 0xca011c0c10045 0x99446f403380aa 0x38a036c0590093)) (q (w 0x23e0198265020e 0x2242013c02d004d 0xa1404986db006a 0x24a4021896d0166) (w 0x1d54155853d0ae2 0x17e454282150e9a 0x117c2f685030996 0x201ac3e70c02))) (q (q (w 0x12c4524043810e 0x219400e8043010f 0xe02c8003006a 0x1f2405880c10145) (w 0x7ec0358085005e 0x180430685ed10ce 0xb3c228403587ce 0x117c2f6812b0e56)) (q (w 0x11a021c3e70c1a 0x1c1403382fb0182 0x10c0a481890262 0x10e1f3845f003a) (w 0xd6021803500d1 0x52400e87051121 0xd4474886d01ee 0xf9c306845f0096))))) (q (q (q (q (w 0xa9445740038006 0x7422f85ed0096 0xcc045800310de 0x1404c4003811e) (w 0xa021c033006b 0x3f4437400380aa 0x108c1f18107010a 0xcc2f6826d115e)) (q (w 0xc021804b0c02 0x64079400380aa 0x24a4499896d156e 0x1d343a5875505c6) (w 0x17b45a7836f0a1a 0x1524300860d08be 0x15c036401980b2 0x2444457404780e2))) (q (q (w 0x1a6202bc3cf07c6 0x1a6457886f003a 0x439e858b0d31 0x237c4528865003a) (w 0x164023845f0bda 0x152400c806880db 0x12c023805700da 0xc019845f0086)) (q (w 0x254019400380aa 0x34c01140038006 0xb40358313009a 0x661f983a301fe) (w 0x5ec02c80550091 0x21a011c059116e 0x1640118003015a 0x8c02a88de8047)))) (q (q (q (w 0xf400c403380b2 0x13c1f981148033 0xc0278018807b 0x10e02a822701be) (w 0x22fc06f826510d9 0x15448040478086 0x14a021c043008e 0x1f7c023c1531292)) (q (w 0x22402888af02e2 0xf3c24f804b011a 0x1540218003009e 0x6343f788a68093) (w 0x86439180270302 0x1f3c3878aa30ee6 0x740218033015a 0x35c1d180ff060a))) (q (q (w 0xc201804f00d6 0x5c43ef40278092 0xd41488027115e 0xf3c092808901ae) (w 0x124001804f0086 0x22b2013c0550096 0xc48080ad0096 0x9e02a80270086)) (q (w 0xce11a80750215 0x1b1c06480070f09 0x1f2455b82b70ed6 0x162443287a51302) (w 0x183400180d9004e 0xa843b5400780b2 0x4e40ad8ab70f2e 0x1eec3ef80330522)))))) (q (q (q (q (w 0x1c13282b111be 0xf41f980d90116 0x164001804f004e 0x1e02a80e501be) (w 0xd632e869300f1 0x26201ec0c1001d 0x10e0038003015a 0xf3c24f804b00a1)) (q (w 0x792024c003000e 0xbec3e780bd04fa 0x124011804b01ae 0x10c00380ad004e) (w 0xa011c003009e 0x5c404e4043811a 0xc45780430112 0x1c1e780270b12))) (q (q (w 0x13c02a804b0046 0x1640f040038006 0x4e0018012800f 0x2fc0aa80310149) (w 0x79c01a40238a92 0xedc1de82430f9a 0x25442c78944804f 0x1f7c19282af060a)) (q (w 0x54400880270d96 0x2d417582ef0f2e 0x1cec0c882571696 0x1d9c34489bd14ea) (w 0x18643b5875f0eca 0x132c01187bb0522 0x1ac43785f311ea 0x1c04585490846)))) (q (q (w 0x240432b80630a02 0xcc025803700ee 0x1c26f89a701b6 0x2304484808b0c1a) (w 0x46001849f0026 0xdc480842f0539 0xabc14880290032 0x3643ef813910de)) (w 0x1e5c001801b0f76 0x841f9803302b6 0x22c00988c10022 0x8c003000e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,127),(2,8322211925),(3,16644489316),(4,2040039),(5,104465886994472),(6,17114497145),(7,7047507517102942650408),(8,1116992770058928168),(9,1491065),(10,1148549861878718504),(11,140203236188200),(14,1499169),(15,37782510941183411803881504),(16,136354475262048),(18,132506252427473),(21,963886876946563157),(22,16175145000),(23,1085494515534463016),(24,1032486727631527872911997935701),(27,136353669955668),(28,7231862353554092130437),(29,140201625510047),(30,7047507517101063577640),(31,1531277205459083284),(32,9150598488138068394000),(35,123705729417312),(37,213),(39,1843241),(41,14496825503),(42,249),(43,9150593983431211425879),(44,229),(45,7674624745369370665000),(46,70126183859667700460601384),(47,9195003944),(48,1085491219617390725),(50,2089081),(51,12986944728738264948768),(53,1122344),(55,1153061707842969759),(57,386578382959305066761281567924922548912145),(58,1220741),(61,3579091736499086163988),(62,3579082729849721765919),(63,171531867439144),(64,981897979001675909),(65,12685000861),(69,124),(70,15100780584),(72,1711433836682248221),(75,16107970719),(78,1117024664083693598),(79,9408974511706595901630),(80,9371981942711529709673),(83,114852565022341691370676284),(87,15089819494548569759750),(91,77077913344508112122478632),(92,257522661627172376928806428679),(94,12617556008),(96,11074052136),(97,1148513573162688552),(98,1085495065156059176),(99,1117010369560166486),(101,37783101264015367602667552),(115,20771580998661322183954002371787849760),(116,631421964071209484638166966429),(117,38552297649235786027377275747335020680),(124,309520676712115437334411395101),(127,1085486271412355112),(147,70126183859667699789512744),(152,132506789404712),(153,15638257704),(167,136350113235064),(171,9445881505701738938527),(176,1499268),(179,1085495068646211720),(180,140200551743647),(194,116556286443604),(196,127005875298344),(203,1148550411634614491),(212,7221379649562506723196548432937037),(261,633901471333153050184327495877),(334,309519165702405850142901272593),(366,77078319244940828349309135),(370,136903425425449),(408,15053020595190753755202),(427,1139547059529613432),(436,9408956494009484279928),(472,29319845722928921511911455),(534,12986944727638820446239),(831,118757994422408),(836,3547421),(869,309517654397557393561750044704),(891,16644489257),(924,2393604140929220610521119093817382),(1028,136351723847800),(1039,122407650373614628820762655),(1042,126035128817741066922393660),(1069,1491011),(1171,3383639),(1172,3416445),(1188,14563606624),(1192,309519165702405850142901403680),(1208,3449173),(1220,136354877857879),(1247,126458200178887),(1308,1148548761561579679),(1338,3449189),(1355,136351723749462),(1362,1117018059497611305),(1381,13134568226422474448964),(1386,140203907670231),(1400,1117025213370474616),(1427,140203907670214),(1435,292183169190877665041144496160),(1439,126037785274990669888921660),(1441,12618036868861905264725),(1453,292183169117072673797705031709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x140c000804b006d 0x660018011000e 0xec07480810071 0x30402e802d0642) (w 0x14c164814f019e 0x24240a580c301aa 0x49a00dc00300d6 0x8e06a814f0182)) (q (w 0x9e22e830701f1 0x15a014c05b02ad 0x4404680210096 0xb744df40338006) (w 0x1641d1802d01fe 0x19fc02280ee806b 0x8640ad83a50136 0x240414e89510f2e))) (q (q (w 0x1f7c1578139006a 0x1ac43789090c1a 0xc01b842f0522 0xf8c0108035808e) (w 0xcc3dd804b006e 0xf3c045800709be 0xc1f080190022 0x24a405388248067)) (q (w 0xc2405c83d90dea 0xe621183ad0996 0x8e035802d0045 0x1d944b880af007d) (w 0x152406586190662 0x7c01c80231202 0x1eec1488027028e 0x108c1d887df0036)))) (q (q (q (w 0x2624003808b10b6 0x6443788f509be 0x12c01b83ad0066 0x1eea00dc0030022) (w 0x844a4808d006a 0x1c26f804b0036 0x6400883cf0116 0x29d456540078006)) (q (w 0x12c06f80c68023 0x28400040198006 0x640258037001a 0xc02c800709be) (w 0x2e162800a8003 0x12c06380df000d 0x15a403940198006 0xacc3b587390d12))) (q (q (w 0x152414e80910452 0x1841b4401b8996 0xc02f8909016e 0x1d941de8010803f) (w 0x14042a480910036 0x56c020801f1202 0xf841f180fb0042 0x237c44a88f5003a)) (q (w 0x35c3ef8989079e 0x20c3dd842f04fa 0x12c01b80050016 0x3c12d818d09be) (w 0x1d405e805f1212 0x400c88090182 0x3e02c8003000e 0x1aec5a181a9103d))))) (q (q (q (q (w 0x1fc493897114ea 0x1404048875f0eca 0x2d6c010801f1202 0x225447a8253001e) (w 0x26241e788df0996 0x9f406b87df075a 0x2f404187bb085e 0x64002800b1012)) (q (w 0x4484804b006e 0x16400184df000e 0x456a88ea8003 0x5400188c11212) (w 0x2424460800111d6 0xc9a003c0130006 0x19c1828707167e 0xa4422b8af101ce))) (q (q (w 0x1eec04f8a39028e 0xbc06280c302d2 0x1f7c1ab85f500d6 0xf3c01584230762) (w 0xeb4437849f00ae 0x4c4003804b030a 0x242400088eb0aee 0x53a005c0030026)) (q (w 0xf5c0a884570052 0xe041c489270f2e 0xa4430c86cb0ebe 0x1bc06187bb028e) (w 0x2c48086570a92 0xeb421183b10fbe 0x614015835700ae 0x447588df0096)))) (q (q (q (w 0x21bc2fa83cf1212 0xc0038013093e 0x1ac0b3400b80b2 0x19140cb80250416) (w 0x242447581310aee 0xd5c000800b11a2 0x4c00383cf0096 0x3aa007c00300b2)) (q (w 0xa743cb815b074a 0x1eec21782910272 0x100c0468097055e 0x237c099806b013a) (w 0x2c46888eb10de 0x402581850056 0x3c4808007079e 0x1e02c80030026))) (q (q (w 0x2e001806511dd 0x58402f803d0179 0x4005818904b6 0x5c475400b800e) (w 0x4003800b1212 0x1bdc000c0550006 0x12c1728036800f 0x235a005c0030002)) (q (w 0x2a9428785090012 0x2422004c0590002 0xe001800104da 0xc0068a97000d) (w 0x2c9c4c4400f8096 0xf8c03e8b37060a 0x11840028423075a 0x3406b87df0016)))))) (q (q (w 0x3c003804b003a 0x12c001800d11a2 0x1c1c05480308023 0x1f7c230842d00f6) (w 0x7400688df01ae 0x24002842307c6 0x240402580590016 0x234400780070022)) (q (w 0x13c0258003001a 0x550002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h32 h64 h75 h76 h100 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1142 21),(R u100 Z2266 100),(R u57 Z3106 57)⟩,⟨⟨Z291,Z4087,Z291,Z291⟩,(R u32 Z1503 32),Z2416,Z3446⟩,⟨⟨Z621,Z4162,Z621,Z621⟩,Z1756,Z2648,Z3752⟩,⟨Z924,Z2011,Z2852,Z3900⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4017,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1196 32),Z2340,Z3231⟩,⟨⟨(R u1 Z411 1),Z4114,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1547 u96 96),Z2446,Z3517⟩,⟨Z720,(R u100 Z1858 100),(R u100 Z2681 100),Z3786⟩,⟨Z972,Z2052,Z2893,Z3943⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4036,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u57 Z1242 57),Z2368,Z3295⟩,⟨⟨(R u76 Z498 76),Z4130,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1595,Z2483,Z3614⟩,⟨(R u32 Z787 32),(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨Z1038,(R Z2138 u58 58),(R u57 Z2924 57),Z3961⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4055,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u28 Z1398 28),Z2389,Z3322⟩,⟨⟨(R u75 Z550 75),Z4146,(R u75 Z550 75),(R u75 Z550 75)⟩,(R u37 (R u1 Z1672 1) 37),Z2600,Z3689⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),Z2803,Z3874⟩,⟨(R u21 Z1077 21),Z2223,(R u122 Z2998 122),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1157 85),Z2276,(R u57 Z3118 57)⟩,⟨⟨Z308,Z4091,Z308,Z308⟩,(R u32 Z1511 32),Z2421,Z3458⟩,⟨⟨Z647,Z4166,Z647,Z647⟩,Z1785,Z2654,Z3760⟩,⟨Z932,Z2031,Z2859,Z3907⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1202 32),Z2345,(R Z3235 u64 64)⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,(R u32 Z1556 32),(R Z2460 u64 64),Z3525⟩,⟨(R Z747 u11 11),(R u100 Z1868 100),Z2686,Z3810⟩,⟨Z985,Z2057,Z2905,Z3948⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4041,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u28 Z1290 28),Z2374,Z3302⟩,⟨⟨Z502,Z4134,Z502,Z502⟩,Z1599,Z2487,Z3620⟩,⟨(R u32 Z797 32),(R u37 Z1906 37),Z2764,Z3854⟩,⟨(R u21 Z1048 21),(R Z2143 u58 58),(R u57 Z2928 57),Z3965⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4059,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u32 (R u28 Z1407 28) 32),Z2395,Z3331⟩,⟨⟨(R u75 Z556 75),Z4150,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u101 (R u65 Z1698 65) 101),Z2620,Z3708⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),Z2812,Z3878⟩,⟨(R u21 Z1083 21),Z2235,(R u57 Z3003 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),(R u101 Z2304 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z378,Z4095,Z378,Z378⟩,(R u32 Z1516 32),Z2428,Z3467⟩,⟨(R Z670 u69 69),(R u100 Z1799 100),Z2662,Z3764⟩,⟨Z954,(R u100 Z2043 100),Z2875,Z3911⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4027,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1220,Z2354,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z478,Z4122,Z478,Z478⟩,(R u32 Z1560 32),Z2469,Z3566⟩,⟨(R u75 Z767 75),(R u37 (R Z1888 u5 5) 37),Z2691,Z3823⟩,⟨(R u28 Z991 28),(R u57 Z2076 57),Z2909,Z3953⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4045,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1335 u89 89) u92 92),Z2379,(R Z3313 u96 96)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z4138,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,(R u32 Z1608 32),Z2553,Z3645⟩,⟨(R u76 Z808 76),(R u37 Z1912 37),Z2770,Z3861⟩,⟨(R u85 Z1060 85),Z2175,(R u122 (R u121 Z2975 121) 122),Z3971⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,Z1447,Z2406,Z3341⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4154,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,(R Z1734 u36 36),Z2639,Z3715⟩,⟨Z898,(R u101 Z1986 101),Z2823,Z3882⟩,⟨(R u85 Z1106 85),Z2255,(R u57 Z3013 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z402,Z4099,Z402,Z402⟩,Z1536,Z2432,Z3495⟩,⟨Z687,(R u100 Z1849 100),Z2677,Z3780⟩,⟨Z967,(R u100 Z2048 100),(R Z2884 u64 64),Z3916⟩⟩,⟨⟨⟨Z87,Z4031,Z87,Z87⟩,(R Z1229 u96 96),Z2362,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u76 Z488 76),Z4126,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1569,Z2475,Z3572⟩,⟨(R u32 Z780 32),(R u101 Z1892 101),Z2700,Z3828⟩,⟨Z1022,Z2128,(R u57 Z2920 57),Z3957⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4049,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u75 Z1384 75),Z2383,Z3317⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z4142,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,(R u32 (R u28 Z1618 28) 32),(R Z2566 u58 58),Z3665⟩,⟨Z818,(R u101 Z1936 101),Z2791,Z3866⟩,⟨(R u85 Z1068 85),(R Z2194 u11 11),(R u122 (R u121 Z2979 121) 122),Z3975⟩⟩,⟨⟨⟨Z285,Z4083,Z285,Z285⟩,(R u85 Z1487 85),Z2412,Z3415⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z4158,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,(R u100 Z1751 100),(R (R Z2644 u113 113) u123 123),Z3721⟩,⟨Z920,(R u101 Z1997 101),Z2840,Z3886⟩,⟨(R u85 Z1110 85),(R u100 Z2260 100),(R (R Z3073 u58 58) u64 64),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4001,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1144 21),(R u100 (R u76 Z2267 76) 100),(R u57 Z3111 57)⟩,⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1504 32),Z2417,Z3447⟩,⟨⟨Z622,Z4163,Z622,Z622⟩,Z1763,Z2649,Z3756⟩,⟨Z925,Z2019,Z2855,Z3901⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1197 32),Z2341,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z414 1),Z4115,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1548 u96 96),(R Z2456 u64 64),Z3519⟩,⟨Z722,(R u100 Z1865 100),Z2682,Z3787⟩,⟨Z980,(R u100 Z2054 100),Z2894,Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1248 57),Z2369,Z3296⟩,⟨⟨(R u76 Z499 76),Z4131,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1596,Z2484,Z3615⟩,⟨(R u32 Z791 32),(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨(R Z1039 u92 92),(R Z2140 u58 58),(R u57 Z2925 57),Z3962⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4056,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u32 (R u28 Z1399 28) 32),Z2391,Z3325⟩,⟨⟨(R u75 Z551 75),Z4147,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u37 (R u1 Z1677 1) 37),Z2615,Z3690⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1960 37),Z2804,Z3875⟩,⟨(R u21 Z1078 21),Z2224,(R u57 Z3000 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1158 85),(R u37 Z2278 37),Z3129⟩,⟨⟨Z309,Z4092,Z309,Z309⟩,(R u32 Z1512 32),Z2424,Z3460⟩,⟨⟨Z648,Z4167,Z648,Z648⟩,(R Z1788 u36 36),Z2656,Z3761⟩,⟨Z934,(R Z2032 u36 36),Z2860,Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1214,Z2346,(R Z3236 u64 64)⟩,⟨⟨Z466,Z4119,Z466,Z466⟩,(R u32 Z1557 32),(R Z2461 u64 64),Z3559⟩,⟨(R Z749 u11 11),(R u100 Z1869 100),(R u100 Z2687 100),Z3816⟩,⟨Z988,Z2061,Z2906,Z3950⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4042,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1294,Z2375,Z3304⟩,⟨⟨Z503,Z4135,Z503,Z503⟩,(R Z1601 u96 96),(R u57 Z2490 57),Z3632⟩,⟨(R u76 Z804 76),(R u37 Z1907 37),Z2766,Z3858⟩,⟨(R u21 Z1052 21),Z2161,(R (R u57 Z2929 57) u58 58),Z3967⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4060,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u28 Z1409 28),Z2399,Z3333⟩,⟨⟨(R u75 Z557 75),Z4151,(R u75 Z557 75),(R u75 Z557 75)⟩,Z1712,Z2626,Z3710⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1970 37),Z2813,Z3879⟩,⟨(R u21 Z1085 21),(R u100 Z2251 100),(R u57 Z3010 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R u101 Z2311 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z395,Z4096,Z395,Z395⟩,Z1519,Z2429,Z3488⟩,⟨Z671,(R u100 Z1800 100),Z2665,Z3775⟩,⟨Z955,(R u100 Z2044 100),(R Z2880 u64 64),Z3913⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1221,Z2356,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z479,Z4123,Z479,Z479⟩,(R u32 Z1561 32),Z2470,Z3568⟩,⟨Z774,(R u101 Z1889 101),(R u100 Z2692 100),Z3825⟩,⟨(R u28 Z1003 28),Z2117,Z2910,Z3954⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4046,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1341,Z2380,(R Z3314 u96 96)⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z4139,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,(R u32 Z1609 32),(R Z2562 u58 58),Z3647⟩,⟨(R u76 Z810 76),(R u37 Z1913 37),Z2771,Z3862⟩,⟨(R u85 Z1062 85),Z2191,(R u122 (R u121 Z2976 121) 122),Z3972⟩⟩,⟨⟨⟨Z262,Z4064,Z262,Z262⟩,(R u21 Z1449 21),Z2408,Z3380⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4155,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,(R Z1735 u36 36),(R (R Z2641 u113 113) u123 123),Z3716⟩,⟨Z901,(R u101 Z1987 101),Z2824,Z3883⟩,⟨(R u85 Z1107 85),(R u76 Z2256 76),(R u57 Z3014 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1190 32),Z2330,(R u122 Z3203 122)⟩,⟨⟨Z404,Z4100,Z404,Z404⟩,Z1543,Z2433,Z3500⟩,⟨Z694,(R u100 Z1853 100),Z2678,Z3782⟩,⟨Z969,(R u100 Z2049 100),(R Z2885 u64 64),Z3940⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,(R Z1230 u96 96),Z2365,Z3291⟩,⟨⟨(R u76 Z489 76),Z4127,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1572,Z2477,Z3586⟩,⟨Z781,(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨Z1028,Z2130,(R u57 Z2921 57),Z3958⟩⟩,⟨⟨⟨Z179,Z4051,Z179,Z179⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2385,Z3318⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z4143,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,(R (R u32 Z1630 32) u64 64),(R u122 Z2587 122),Z3666⟩,⟨(R u76 Z821 76),(R u101 Z1937 101),Z2792,Z3868⟩,⟨(R u85 Z1073 85),(R Z2195 u11 11),(R u122 (R u121 Z2980 121) 122),Z3976⟩⟩,⟨⟨⟨Z287,Z4084,Z287,Z287⟩,(R (R Z1496 u89 89) u125 125),Z2413,Z3418⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4159,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,(R u100 Z1752 100),(R Z2645 u123 123),Z3722⟩,⟨Z921,(R u101 Z1998 101),Z2841,Z3896⟩,⟨(R u85 Z1111 85),(R u76 Z2262 76),(R u122 Z3089 122),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1145 21),(R u76 Z2268 76),(R u57 Z3112 57)⟩,⟨⟨(R Z297 u69 69),Z4089,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1507,Z2418,Z3449⟩,⟨⟨(R Z640 u5 5),Z4164,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1765,Z2651,Z3758⟩,⟨Z926,Z2020,Z2856,Z3902⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1199 32),Z2342,(R Z3233 u64 64)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4116,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R Z1550 u96 96),(R Z2458 u64 64),Z3521⟩,⟨Z723,(R u100 Z1866 100),(R u100 Z2683 100),Z3789⟩,⟨Z982,(R u100 Z2055 100),Z2895,Z3945⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4039,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1256,Z2371,Z3298⟩,⟨⟨(R u76 Z500 76),Z4132,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1597,Z2485,Z3618⟩,⟨Z792,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3840⟩,⟨(R Z1040 u92 92),(R Z2141 u58 58),(R u57 Z2926 57),Z3963⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4057,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 (R u28 Z1401 28) 32),Z2392,Z3327⟩,⟨⟨(R u75 Z554 75),Z4148,(R u75 Z554 75),(R u75 Z554 75)⟩,(R u37 (R u1 Z1678 1) 37),Z2616,Z3694⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1961 37),Z2806,Z3876⟩,⟨(R u21 Z1081 21),Z2226,(R u57 Z3001 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1159 85),(R u37 Z2290 37),Z3158⟩,⟨⟨(R Z347 u69 69),Z4093,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u32 Z1513 32),Z2425,Z3462⟩,⟨(R Z665 u69 69),(R u100 Z1796 100),Z2658,Z3762⟩,⟨Z936,(R Z2034 u36 36),Z2862,Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4025,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,Z2347,Z3245⟩,⟨⟨Z469,Z4120,Z469,Z469⟩,(R u32 Z1558 32),Z2464,Z3560⟩,⟨(R u75 Z756 75),(R u100 Z1870 100),(R u100 Z2689 100),Z3820⟩,⟨Z989,(R u57 Z2067 57),Z2907,Z3951⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1313 u58 58),Z2376,Z3307⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,(R Z1603 u96 96),Z2541,Z3635⟩,⟨Z805,(R u37 Z1908 37),Z2767,Z3859⟩,⟨(R u21 Z1057 21),(R Z2165 u105 105),(R u122 (R u121 Z2973 121) 122),Z3968⟩⟩,⟨⟨⟨Z247,Z4061,Z247,Z247⟩,(R u32 (R u28 Z1412 28) 32),Z2400,Z3337⟩,⟨⟨(R u75 Z558 75),Z4152,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1729,Z2627,Z3712⟩,⟨Z883,(R u37 Z1974 37),Z2814,Z3880⟩,⟨(R u85 Z1103 85),Z2252,(R u57 Z3011 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),(R u101 Z2317 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z400,Z4097,Z400,Z400⟩,Z1532,Z2430,Z3491⟩,⟨Z678,(R u100 Z1801 100),(R Z2673 u36 36),Z3776⟩,⟨Z956,Z2045,(R Z2881 u64 64),Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4029,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1224,Z2358,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z480 u12 12),Z4124,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u32 Z1562 32),Z2471,Z3569⟩,⟨Z777,(R u101 Z1890 101),(R u100 Z2693 100),Z3826⟩,⟨Z1016,Z2118,Z2911,Z3955⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4047,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1352,Z2381,(R Z3315 u96 96)⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z4140,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,(R u32 (R u28 Z1611 28) 32),(R Z2563 u58 58),Z3661⟩,⟨(R u76 Z814 76),(R u101 Z1932 101),Z2777,Z3863⟩,⟨(R u85 Z1064 85),(R Z2192 u11 11),(R u122 (R u121 Z2977 121) 122),Z3973⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4081,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1470,Z2409,Z3392⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z4156,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,(R u100 Z1749 100),(R (R Z2642 u113 113) u123 123),Z3718⟩,⟨Z904,(R u101 Z1995 101),Z2829,Z3884⟩,⟨(R u85 Z1108 85),(R u100 Z2257 100),(R u57 Z3015 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1191 32),Z2332,(R Z3208 u125 125)⟩,⟨⟨Z405,Z4101,Z405,Z405⟩,Z1545,Z2434,Z3503⟩,⟨Z697,(R u100 Z1855 100),(R u100 Z2679 100),Z3783⟩,⟨Z970,(R u100 Z2050 100),Z2888,Z3941⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4033,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1232 u96 96),Z2366,Z3292⟩,⟨⟨(R u76 Z496 76),Z4128,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1591,Z2481,Z3596⟩,⟨(R u32 Z785 32),(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨(R Z1036 u92 92),Z2132,(R u57 Z2922 57),Z3959⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4052,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u32 (R u28 Z1395 28) 32),Z2387,Z3319⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z4144,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,Z1659,(R Z2590 u113 113),Z3668⟩,⟨(R Z827 u96 96),(R u101 Z1938 101),Z2794,Z3871⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2196 u11 11),(R u122 (R u121 Z2981 121) 122),Z3977⟩⟩,⟨⟨⟨Z288,Z4085,Z288,Z288⟩,Z1500,Z2414,Z3420⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,(R u100 Z1753 100),(R (R Z2646 u113 113) u123 123),Z3724⟩,⟨Z922,(R u101 Z2000 101),Z2849,Z3897⟩,⟨(R u85 Z1112 85),(R u100 (R u76 Z2264 76) 100),(R u122 Z3090 122),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4003,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1156 85),(R u100 (R u76 Z2269 76) 100),(R u57 Z3117 57)⟩,⟨⟨Z305,Z4090,Z305,Z305⟩,Z1510,Z2420,Z3454⟩,⟨⟨(R Z643 u5 5),Z4165,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1782,Z2652,Z3759⟩,⟨Z928,Z2025,Z2858,Z3905⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4021,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1200 32),Z2343,(R Z3234 u64 64)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4117,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1553,(R Z2459 u64 64),Z3524⟩,⟨Z724,(R u100 Z1867 100),(R u100 Z2685 100),Z3797⟩,⟨Z983,(R u100 Z2056 100),Z2903,Z3947⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,Z2372,Z3301⟩,⟨⟨(R u76 Z501 76),Z4133,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1598,Z2486,Z3619⟩,⟨(R u32 Z793 32),Z1905,Z2753,Z3841⟩,⟨(R Z1041 u92 92),(R Z2142 u58 58),(R u57 Z2927 57),Z3964⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4058,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u32 (R u28 Z1405 28) 32),Z2394,Z3328⟩,⟨⟨(R u75 Z555 75),Z4149,(R u75 Z555 75),(R u75 Z555 75)⟩,(R u101 (R u65 Z1692 65) 101),Z2618,Z3707⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1962 37),Z2811,Z3877⟩,⟨(R u21 Z1082 21),Z2229,(R u57 Z3002 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1166 85),(R u37 Z2291 37),Z3178⟩,⟨⟨(R Z352 u69 69),Z4094,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1515 32),Z2426,Z3463⟩,⟨(R Z666 u69 69),(R u100 Z1797 100),Z2660,Z3763⟩,⟨Z945,(R u100 Z2042 100),Z2869,Z3910⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4026,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1218,Z2348,Z3246⟩,⟨⟨Z477,Z4121,Z477,Z477⟩,(R u32 Z1559 32),Z2465,Z3564⟩,⟨(R u75 Z762 75),(R u37 Z1880 37),(R u100 Z2690 100),Z3822⟩,⟨Z990,(R u57 Z2070 57),Z2908,Z3952⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4044,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u122 Z1332 122),Z2378,(R Z3312 u96 96)⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z4137,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,(R u32 (R u28 Z1607 28) 32),Z2547,Z3644⟩,⟨Z807,(R u37 Z1911 37),Z2768,Z3860⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2170,(R u122 (R u121 Z2974 121) 122),Z3970⟩⟩,⟨⟨⟨Z258,Z4062,Z258,Z258⟩,(R u28 (R Z1418 u12 12) 28),Z2401,Z3339⟩,⟨⟨(R u75 Z564 75),Z4153,(R u75 Z564 75),(R u75 Z564 75)⟩,Z1732,Z2630,Z3713⟩,⟨Z896,(R u101 Z1985 101),Z2815,Z3881⟩,⟨(R u85 Z1104 85),(R u100 Z2254 100),(R u57 Z3012 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),(R (R Z2325 u105 105) u125 125),(R Z3183 u58 58)⟩,⟨⟨Z401,Z4098,Z401,Z401⟩,Z1533,Z2431,Z3493⟩,⟨Z681,Z1817,Z2674,Z3778⟩,⟨Z957,Z2046,(R Z2883 u64 64),Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1227,Z2361,(R Z3261 u125 125)⟩,⟨⟨(R u76 Z486 76),Z4125,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u32 Z1563 32),Z2472,Z3570⟩,⟨Z779,(R u101 Z1891 101),Z2695,Z3827⟩,⟨Z1021,Z2119,(R u57 Z2919 57),Z3956⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4048,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1367 u11 11),Z2382,(R Z3316 u96 96)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z4141,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,(R u32 (R u28 Z1617 28) 32),(R Z2565 u58 58),Z3663⟩,⟨(R u76 Z816 76),(R u101 Z1933 101),Z2778,Z3864⟩,⟨(R u85 Z1066 85),(R Z2193 u11 11),(R u122 (R u121 Z2978 121) 122),Z3974⟩⟩,⟨⟨⟨Z284,Z4082,Z284,Z284⟩,(R u85 Z1475 85),Z2411,Z3412⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4157,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,(R u100 Z1750 100),(R Z2643 u113 113),Z3719⟩,⟨Z906,(R u101 Z1996 101),Z2837,Z3885⟩,⟨(R u85 Z1109 85),(R u100 (R u76 Z2258 76) 100),Z3052,Z3995⟩⟩⟩,⟨⟨⟨⟨Z35,Z4016,Z35,Z35⟩,Z1192,Z2335,Z3211⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,Z1546,Z2435,Z3505⟩,⟨Z718,(R u100 Z1856 100),Z2680,Z3784⟩,⟨Z971,Z2051,Z2891,Z3942⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4034,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 Z1239 57),Z2367,Z3293⟩,⟨⟨(R u76 Z497 76),Z4129,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1592,Z2482,Z3613⟩,⟨Z786,(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37),Z3831⟩,⟨(R Z1037 u92 92),Z2135,(R u57 Z2923 57),Z3960⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4054,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u28 Z1396 28),Z2388,Z3321⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z4145,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,(R u37 (R u1 Z1666 1) 37),Z2594,Z3670⟩,⟨Z830,(R u101 Z1941 101),Z2802,Z3873⟩,⟨Z1076,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122),Z3978⟩⟩,⟨⟨⟨Z290,Z4086,Z290,Z290⟩,(R u32 Z1501 32),Z2415,Z3445⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,(R u100 Z1754 100),Z2647,Z3742⟩,⟨Z923,Z2009,Z2850,Z3899⟩,⟨(R u21 Z1133 21),(R u76 Z2265 76),(R (R Z3103 u92 92) u123 123),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
