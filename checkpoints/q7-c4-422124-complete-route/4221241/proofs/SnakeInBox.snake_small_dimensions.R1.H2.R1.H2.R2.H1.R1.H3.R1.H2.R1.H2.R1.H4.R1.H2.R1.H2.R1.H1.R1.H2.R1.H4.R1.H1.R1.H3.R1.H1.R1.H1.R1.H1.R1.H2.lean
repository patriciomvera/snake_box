import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2755177 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1597547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7583703087) (lf 104576584825608357357961242) (lf 70927023743073)) (node (lf 927837191354318991) (lf 1564735) (lf 106390194929471084095471648) (lf 3547567)) (node (lf 102815008776339) (lf 8486466157489704943750) (lf 68727060930661) (lf 3473779)) (node (lf 1466531) (lf 53331750363153) (lf 1859763) (lf 16644276252))) (node (node (node (lf 11074084997) (lf 131954818023496) (lf 11074084997) (lf 11074084997)) (lf 12148170899) (lf 139103322218715) (lf 17249018081)) (node (lf 10403094675) (lf 17248542881) (lf 59930430971973) (lf 3391829)) (node (lf 85837127663780156267462668) (lf 8560262142083443753096) (lf 69826572574799) (lf 3473791)) (node (lf 401447) (lf 132506252353681) (lf 1153058410315284696) (lf 1474595))) (node (node (node (lf 13355835527) (lf 15772418144) (lf 13355835527) (lf 13355835527)) (lf 3422871575) (lf 69825364451415) (lf 3326221)) (node (lf 1237015) (lf 1728707) (lf 9076843046387410583718) (lf 3375457)) (node (lf 7010483411371519295630) (lf 7315628109) (lf 111225898279995991998988336) (lf 16644177936)) (node (lf 1532067) (lf 186922480205844) (lf 14020102025499227553884) (lf 16107044899))) (node (node (node (lf 24740957921293) (lf 138553901154406) (lf 24740957921293) (lf 24740957921293)) (lf 68723570745373) (lf 122610245099679) (lf 3408169)) (node (lf 119307280507017) (lf 47833655336967) (lf 136904835915977) (lf 3424615)) (node (lf 10805813401) (lf 14027448519) (lf 811091) (lf 1925272)) (node (lf 8707709976289488437388) (lf 9076798002144061571222) (lf 14093889002892771967038) (lf 1925300)))) (node (node (node (node (lf 1597573) (lf 2031683) (lf 1597573) (lf 1597573)) (lf 11879702673) (lf 14967070931) (lf 17249067261)) (node (lf 82209907429036952849072136) (lf 8523341855) (lf 123710025179297) (lf 3375433)) (node (lf 981886983818403986) (lf 12101532530700077023300) (lf 68726792429645) (lf 3187075)) (node (lf 6778298373) (lf 132505178595529) (lf 16712114357) (lf 10940039198))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 134702859460773) (lf 1008927827197264028) (lf 3187075)) (node (lf 1946329107) (lf 104466222547104) (lf 13134568226422339960868) (lf 3539285)) (node (lf 121508719730837) (lf 1794253) (lf 110620845065368920025317422) (lf 85771570872336)) (node (lf 303113) (lf 8855446076609906933904) (lf 2056315) (lf 13423108168))) (node (node (node (lf 7305658333200028598407) (lf 139653010145376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228358203) (lf 69825364418591) (lf 3473683)) (node (lf 5838725143) (lf 55530505183301) (lf 62129454243941) (lf 3490145)) (node (lf 1318945) (lf 15906513101) (lf 132507192107185) (lf 10604445726)) (node (lf 4094009381) (lf 1540282755446358086) (lf 14020102025498287898684) (lf 16912449571))) (node (node (node (lf 918828892453707908) (lf 2031723) (lf 918828892453707908) (lf 918828892453707908)) (lf 16980091067) (lf 140202699579551) (lf 3326251)) (node (lf 720660063086346376) (lf 98530627489893313900199942) (lf 136355080093896) (lf 3178861)) (node (lf 10805780625) (lf 16040714439) (lf 2023669) (lf 17046896766)) (node (lf 11879702695) (lf 136904298930391) (lf 140204578824415) (lf 17047126142)))) (node (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (lf 16174686381) (lf 8389369947) (lf 17249067249)) (node (lf 7674638256168252850316) (lf 17114325167) (lf 9445746397716005191888) (lf 3490121)) (node (lf 51129237069845) (lf 12101532530700077023240) (lf 132507057627309) (lf 3416479)) (node (lf 319495) (lf 132505178579145) (lf 16712130775) (lf 117658348077086))) (node (node (node (lf 4764917767) (lf 15772336214) (lf 4764917767) (lf 4764917767)) (lf 1098981675319574676) (lf 1826911) (lf 3326211)) (node (lf 99516071190675) (lf 140750240481440) (lf 13208337187768711561254) (lf 3473751)) (node (lf 1302559) (lf 1925327) (lf 140203773452463) (lf 13087408144)) (node (lf 10994736881380318609442) (lf 745555) (lf 8523833435) (lf 15033720928))) (node (node (node (lf 84122371432583) (lf 16107044964) (lf 84122371432583) (lf 84122371432583)) (lf 16845873339) (lf 123710025195679) (lf 3375389)) (node (lf 87421443301511) (lf 6778560517) (lf 7584161895) (lf 3342691)) (node (lf 53328528777233) (lf 15906480269) (lf 9445818464107210014896) (lf 1245251)) (node (lf 12685025453) (lf 12617996332616565440534) (lf 9445872513899808129212) (lf 1474627))) (node (node (node (lf 43432789811215) (lf 17047576702) (lf 43432789811215) (lf 43432789811215)) (lf 12685058205) (lf 9371954918371161129118) (lf 3424567)) (node (lf 972865490711117960) (lf 127007486189767) (lf 909419) (lf 3375473)) (node (lf 8264866511433774596240) (lf 1712209) (lf 2007219) (lf 13087506460)) (node (lf 12819226791) (lf 136903762043033) (lf 9445881521099734106302) (lf 14362894422)))) (node (node (node (node (lf 4630618117) (lf 13422592072) (lf 4630618117) (lf 4630618117)) (lf 1466419) (lf 68725987057741) (lf 17249050865)) (node (lf 1543675923) (lf 12819341473) (lf 6913040483) (lf 3342667)) (node (lf 33537319477261) (lf 8560262142083443769540) (lf 1957999) (lf 3359103)) (node (lf 126455045701766) (lf 132505178579089) (lf 136905775456473) (lf 131951999451166))) (node (node (node (lf 11208302727) (lf 139652339056726) (lf 11208302727) (lf 11208302727)) (lf 417815) (lf 69825498701911) (lf 3482023)) (node (lf 99516071190661) (lf 680003) (lf 127008828350631) (lf 3391835)) (node (lf 86441664369572614550798358) (lf 1679437) (lf 62129856946257) (lf 9664495632)) (node (lf 1925293) (lf 981902380672499858) (lf 17114816731) (lf 15436374118))) (node (node (node (lf 110511187370117) (lf 15435915366) (lf 110511187370117) (lf 110511187370117)) (lf 16845856923) (lf 140202833862863) (lf 3440927)) (node (lf 963857191810515078) (lf 1630279) (lf 7047258185) (lf 3457381)) (node (lf 10805829785) (lf 7449747535) (lf 9445818463007429755056) (lf 15033630816)) (node (lf 15906218149) (lf 122609976631447) (lf 69826438225983) (lf 15033860192))) (node (node (node (lf 113810124972175) (lf 16913465468) (lf 113810124972175) (lf 113810124972175)) (lf 16980091037) (lf 53332689952801) (lf 3359035)) (node (lf 50029859676187) (lf 127008023109831) (lf 1958123) (lf 3482023)) (node (lf 417827) (lf 53331750395977) (lf 2056419) (lf 10469802012)) (node (lf 16040583343) (lf 136903761928345) (lf 9408965512754617893054) (lf 1597540))))) (node (node (node (node (node (lf 1106053) (lf 1925315) (lf 1106053) (lf 1106053)) (lf 3288702993) (lf 14967087323) (lf 70926889525345)) (node (lf 927837191354310790) (lf 8523341883) (lf 12987084341976450596896) (lf 3211591)) (node (lf 837756402579759250) (lf 1646665) (lf 62129722662989) (lf 3506547)) (node (lf 1859747) (lf 62127843385361) (lf 1728691) (lf 138548935098396))) (node (node (node (lf 13221568645) (lf 16644636744) (lf 13221568645) (lf 13221568645)) (lf 103915996995749) (lf 139103322218701) (lf 17248952545)) (node (lf 10403111059) (lf 12685025441) (lf 13134568226422340206660) (lf 3424597)) (node (lf 85837127663781805736230924) (lf 12175328519692063703106) (lf 69826572574767) (lf 3506559)) (node (lf 319497) (lf 8855446076609906966728) (lf 1121531563521933528) (lf 1474723))) (node (node (node (lf 11208417415) (lf 131956428636256) (lf 11208417415) (lf 11208417415)) (lf 4228177943) (lf 69825364451359) (lf 3408145)) (node (lf 2080563219) (lf 1859779) (lf 9076870068535266164902) (lf 3408225)) (node (lf 8191075032088930599054) (lf 100344827939109294114897932) (lf 111225898279995991730552880) (lf 138548129792016)) (node (lf 1925307) (lf 1531274456344330260) (lf 14020102025499227553852) (lf 16107462768))) (node (node (node (lf 9887797121270329483268) (lf 139653412798566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1423171021246398492) (lf 140202699612319) (lf 3162411)) (node (lf 88520954912905) (lf 56629748359175) (lf 136905372803273) (lf 3457383)) (node (lf 123705863938201) (lf 14966989007) (lf 811059) (lf 16107372656)) (node (lf 1433647) (lf 9076770979996205891734) (lf 14093884496544365527102) (lf 16107602032)))) (node (node (node (node (lf 1204359) (lf 2031811) (lf 1204359) (lf 1204359)) (lf 16174686383) (lf 14967070875) (lf 141304358969585)) (node (lf 82209907429036952849055752) (lf 12819325087) (lf 141302345474265) (lf 3408201)) (node (lf 981886983952621714) (lf 12101424440460528091144) (lf 68726792429613) (lf 3219847)) (node (lf 99517413499013) (lf 132506252353743) (lf 16980549813) (lf 12080889886))) (node (node (node (lf 13221798021) (lf 14362116182) (lf 13221798021) (lf 13221798021)) (lf 134702859460757) (lf 1135030266232520860) (lf 3227907)) (node (lf 1946329093) (lf 140750240579760) (lf 1892455) (lf 3359063)) (node (lf 6936696433977169445004) (lf 1925325) (lf 140203907735783) (lf 86871082516496)) (node (lf 401417) (lf 8855446076609772716176) (lf 8523849851) (lf 14362001443))) (node (node (node (lf 1122313) (lf 15435874404) (lf 1122313) (lf 1122313)) (lf 94905178124558541550665754) (lf 69825364353055) (lf 3178773)) (node (lf 5838659591) (lf 6778593349) (lf 57731273498697) (lf 3514795)) (node (lf 18144022470673) (lf 14027432077) (lf 132507192074449) (lf 1245219)) (node (lf 7315365933) (lf 1540282755446358038) (lf 9445872513900345131228) (lf 16912769148))) (node (node (node (lf 1171471) (lf 2031851) (lf 1171471) (lf 1171471)) (lf 103916399665309) (lf 140202699514015) (lf 3391789)) (node (lf 972865490711134356) (lf 98531217785703672605851654) (lf 136355549880520) (lf 3309933)) (node (lf 123705863905425) (lf 13893165199) (lf 2056437) (lf 86871887822876)) (node (lf 12819243183) (lf 123709622509721) (lf 140204310388927) (lf 13422362691)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 132503030833297) (lf 6510321741) (lf 17249067233)) (node (lf 7674638256168252850312) (lf 17114325151) (lf 9445746397716005191840) (lf 3195211)) (node (lf 51131384569883) (lf 12101532530700077006856) (lf 1135039063399415980) (lf 3441021)) (node (lf 843815) (lf 114912724066449) (lf 17114783975) (lf 123155906297886))) (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 1098977826827436180) (lf 53332690034775) (lf 3350935)) (node (lf 99516339626131) (lf 140750106263712) (lf 13208364209916567142438) (lf 3490135)) (node (lf 52231030448159) (lf 1794243) (lf 8855513644349823500462) (lf 109960827043856)) (node (lf 1433773) (lf 679955) (lf 8523833403) (lf 819235))) (node (node (node (lf 110510650499207) (lf 2031716) (lf 110510650499207) (lf 110510650499207)) (lf 12819325083) (lf 123710025162959) (lf 3440925)) (node (lf 118208171548823) (lf 112713432342661) (lf 7047274569) (lf 3375461)) (node (lf 1297054836638056464) (lf 8707854109071898083468) (lf 8892402629997261095088) (lf 1597592)) (node (lf 15906250925) (lf 122610110881991) (lf 9445872510601273245884) (lf 1597620))) (node (node (node (lf 87420906365063) (lf 16644964464) (lf 87420906365063) (lf 87420906365063)) (lf 16980091061) (lf 9371950412022486253726) (lf 3473719)) (node (lf 1269787) (lf 127008023060679) (lf 876643) (lf 3408241)) (node (lf 1335331) (lf 53331750412361) (lf 2056439) (lf 109961632350236)) (node (lf 11745419407) (lf 136904298930377) (lf 9445881521099733975230) (lf 15033172035)))) (node (node (node (node (lf 4630683653) (lf 126457259802696) (lf 4630683653) (lf 4630683653)) (lf 483379) (lf 68725987057693) (lf 17249050849)) (node (lf 1812111379) (lf 17248542909) (lf 106993846205060452603936802) (lf 3490125)) (node (lf 33537050976269) (lf 7969930299079227113608) (lf 69826572574823) (lf 3383707)) (node (lf 3288653861) (lf 132506252353737) (lf 141303956185305) (lf 16644292638))) (node (node (node (lf 13355786375) (lf 15033204832) (lf 13355786375) (lf 13355786375)) (lf 516119) (lf 53332690001951) (lf 3547567)) (node (lf 99516339626117) (lf 811075) (lf 131407143297191) (lf 3440987)) (node (lf 86441664369572614550765582) (lf 5436448837) (lf 111225898279995991999184976) (lf 126453501706256)) (node (lf 1433763) (lf 186923151409220) (lf 17114816699) (lf 1925155))) (node (node (node (lf 110511187435657) (lf 15772467302) (lf 110511187435657) (lf 110511187435657)) (lf 9224227824150620029082) (lf 123710025097375) (lf 3473695)) (node (lf 84122774184073) (lf 47834058006599) (lf 7584161865) (lf 3506533)) (node (lf 123705863954585) (lf 7449731143) (lf 1007715) (lf 1245284)) (node (lf 12684992653) (lf 122609976533143) (lf 14093889002893577404510) (lf 1474660))) (node (node (node (lf 96217938911367) (lf 17047683198) (lf 96217938911367) (lf 96217938911367)) (lf 103915996946589) (lf 12987084341976450695248) (lf 3440955)) (node (lf 10404224882845128286226) (lf 127008023044231) (lf 1925347) (lf 3359091)) (node (lf 811043) (lf 62128917192781) (lf 2056403) (lf 126454307012636)) (node (lf 16040452239) (lf 1117015867454570696) (lf 2105473) (lf 15435874371))))) (node (node (node (node (node (lf 1204357) (lf 16107044931) (lf 1204357) (lf 1204357)) (lf 7583703085) (lf 16846135515) (lf 141304359002361)) (node (lf 1187857) (lf 69823216705567) (lf 12987084341976316379168) (lf 3227975)) (node (lf 981871590655615122) (lf 44535120453701) (lf 68727060930637) (lf 3252619)) (node (lf 1351717) (lf 62128917192721) (lf 9224480056518695862450) (lf 139648446742556))) (node (node (node (lf 11074117765) (lf 138551887888456) (lf 11074117765) (lf 11074117765)) (lf 103915996995733) (lf 123709890863261) (lf 9482770506747171700960)) (node (lf 7748434236364146507923) (lf 17248526513) (lf 13134568226422340206628) (lf 3473749)) (node (lf 88521223397525) (lf 1695949) (lf 69826438291535) (lf 3539327)) (node (lf 401445) (lf 8265082710607389065360) (lf 1153058410315186392) (lf 1335363))) (node (node (node (lf 13355901063) (lf 16644833376) (lf 13355901063) (lf 13355901063)) (lf 1396149972701069334) (lf 69825364418639) (lf 3440913)) (node (lf 5838659603) (lf 1613893) (lf 9076870067985174806694) (lf 3440993)) (node (lf 8191210140627843104910) (lf 14027432133) (lf 111225898279994892218925104) (lf 139647641436176)) (node (lf 1053944579064430754) (lf 186923151294484) (lf 14020102025499227422780) (lf 2031651))) (node (node (node (lf 112711552868493) (lf 16107044971) (lf 112711552868493) (lf 112711552868493)) (lf 12685107381) (lf 140202699579599) (lf 3244331)) (node (lf 119307817394325) (lf 56630687948871) (lf 136355549880550) (lf 3506535)) (node (lf 10805813393) (lf 16040730831) (lf 679987) (lf 2031768)) (node (lf 4228243495) (lf 9076798002144061472918) (lf 141304358985951) (lf 2031796)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 132503030849681) (lf 9224371956933029675162) (lf 141304358969569)) (node (lf 6493974569610265067656) (lf 17114325179) (lf 123709890961569) (lf 3424585)) (node (lf 33537319477275) (lf 99135754491495030974873608) (lf 110016382146554406048989228) (lf 3375485)) (node (lf 94569074278532) (lf 132505178595473) (lf 17114800375) (lf 13087522846))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 846776247694688404) (lf 1135028616763637916) (lf 3252619)) (node (lf 1243008891726479364) (lf 140750240579744) (lf 13208364209916567371846) (lf 3408215)) (node (lf 8117414157133615939732) (lf 1695939) (lf 140203907735759) (lf 10939924496)) (node (lf 860209) (lf 1728595) (lf 8389615707) (lf 14362632278))) (node (node (node (lf 4899020807) (lf 876644) (lf 4899020807) (lf 4899020807)) (lf 12819341499) (lf 123710025195735) (lf 3227925)) (node (lf 87421443301523) (lf 4899512325) (lf 7047274597) (lf 3539297)) (node (lf 53328528793629) (lf 15906480325) (lf 132507192074417) (lf 1335448)) (node (lf 90673421238059478307602444) (lf 1540278906820018198) (lf 9445872513900345131196) (lf 17046683683))) (node (node (node (lf 17043571204103) (lf 16913358972) (lf 17043571204103) (lf 17043571204103)) (lf 139100906021045) (lf 9371954918371161194702) (lf 3359031)) (node (lf 972861642219094152) (lf 98531217821735768159698950) (lf 1925227) (lf 3211631)) (node (lf 15100813465) (lf 16040845519) (lf 2007267) (lf 10940022812)) (node (lf 11879702671) (lf 136903762043081) (lf 140203773386943) (lf 13423370312)))) (node (node (node (node (lf 873787397950718084) (lf 117661166649416) (lf 873787397950718084) (lf 873787397950718084)) (lf 16174686353) (lf 8389402717) (lf 141304224751857)) (node (lf 7674638256168252833928) (lf 1144019321196232862) (lf 9445746397715736690848) (lf 3244363)) (node (lf 18143888187405) (lf 128107132035271) (lf 1080994218401956012) (lf 3473789)) (node (lf 95668720124038) (lf 132506252353741) (lf 17114783959) (lf 10604019742))) (node (node (node (lf 9597689991) (lf 16644751446) (lf 9597689991) (lf 9597689991)) (lf 1098981675319459988) (lf 69825498701915) (lf 3416479)) (node (lf 86321931657349) (lf 565315) (lf 131407277777095) (lf 3539287)) (node (lf 34636696870935) (lf 1925339) (lf 9372026984762365821102) (lf 117657408552976)) (node (lf 1417379) (lf 14698602707) (lf 17114833147) (lf 1335396))) (node (node (node (lf 110511187370119) (lf 16912449636) (lf 110511187370119) (lf 110511187370119)) (lf 16845889723) (lf 140202833862871) (lf 3522845)) (node (lf 118207768879239) (lf 109964384813188) (lf 62129454227529) (lf 3391845)) (node (lf 10805829789) (lf 5436465223) (lf 9445818464107209818288) (lf 13423018056)) (node (lf 12684992677) (lf 122610110881943) (lf 2089087) (lf 13423247432))) (node (node (node (lf 96216999387271) (lf 138554572243056) (lf 96216999387271) (lf 96216999387271)) (lf 12684992669) (lf 1843297) (lf 3506487)) (node (lf 17044376608787) (lf 118210990497927) (lf 1007723) (lf 3441009)) (node (lf 303139) (lf 62128917192783) (lf 2023635) (lf 117658213859356)) (node (lf 16040452263) (lf 123709622395033) (lf 9445881521099197104318) (lf 15033983072)))) (node (node (node (node (lf 9463472261) (lf 13422649416) (lf 9463472261) (lf 9463472261)) (lf 417811) (lf 8389369933) (lf 141303956250849)) (node (lf 82814444134824463330082835) (lf 12819243169) (lf 1053968771877191842) (lf 3359055)) (node (lf 85837127537679366701088780) (lf 8560262138234951729288) (lf 62129856897103) (lf 3408255)) (node (lf 319525) (lf 123709085524113) (lf 9445854497302812360920) (lf 138549069316126))) (node (node (node (lf 10134610055) (lf 126458870415456) (lf 10134610055) (lf 10134610055)) (lf 319511) (lf 69825498701903) (lf 3383707)) (node (lf 702645114753925252) (lf 1614019) (lf 9076870068535266394310) (lf 3490139)) (node (lf 87421577519247) (lf 6241787981) (lf 111225898279995991999184944) (lf 15771762704)) (node (lf 1532079) (lf 1531274456344330260) (lf 2072701) (lf 1335403))) (node (node (node (lf 900799099506311300) (lf 131956831289446) (lf 900799099506311300) (lf 900799099506311300)) (lf 1548349) (lf 140202833862815) (lf 3522847)) (node (lf 119307280507029) (lf 56630151028807) (lf 136905372803303) (lf 3359079)) (node (lf 10805829777) (lf 7449862223) (lf 1007699) (lf 15436284006)) (node (lf 15906349229) (lf 9076798002144061571270) (lf 14093889002893577404478) (lf 15436513382))) (node (node (node (lf 113810124955783) (lf 139654889193596) (lf 113810124955783) (lf 113810124955783)) (lf 139100905971885) (lf 12986944728738600452128) (lf 3178813)) (node (lf 87421711769747) (lf 7896134315035445444742) (lf 2056427) (lf 3391859)) (node (lf 1351843) (lf 53331750395921) (lf 2056371) (lf 15771861020)) (node (lf 8781505959783715618958) (lf 1008925627905540248) (lf 70927023841393) (lf 15436636262))))) (node (node (node (node (node (lf 1335429) (lf 16107724912) (lf 1335429) (lf 1335429)) (lf 7583703057) (lf 14832853147) (lf 141304359002353)) (node (lf 82209907429028706310520840) (lf 8523341871) (lf 141302345490649) (lf 3342663)) (node (lf 981886983952629915) (lf 57729796874309) (lf 68727060930605) (lf 3449251)) (node (lf 6778363941) (lf 123709085573321) (lf 16980582645) (lf 10603487262))) (node (node (node (lf 11074183301) (lf 139651399532616) (lf 11074183301) (lf 11074183301)) (lf 99517816152213) (lf 139103053652125) (lf 3162371)) (node (lf 1220629) (lf 17248526497) (lf 13134550210374361710628) (lf 3490133)) (node (lf 121506840682645) (lf 1679555) (lf 69826438291503) (lf 10201726992)) (node (lf 3288637449) (lf 8855446076609906966672) (lf 1153058410180968664) (lf 13422362659))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 1531963) (lf 52232641437727) (lf 3522833)) (node (lf 2080563207) (lf 5167980613) (lf 1908841) (lf 3473761)) (node (lf 8191210140627843072142) (lf 14832771277) (lf 132507192107241) (lf 10470227996)) (node (lf 1417261) (lf 1761367) (lf 14020088513050138345532) (lf 2031779))) (node (node (node (lf 918820095555379332) (lf 16108052592) (lf 918820095555379332) (lf 918820095555379332)) (lf 12685107357) (lf 122609976598687) (lf 3309867)) (node (lf 119307280490633) (lf 56630687883271) (lf 131957033582792) (lf 3539303)) (node (lf 15100813469) (lf 14966972615) (lf 1666398938913718322) (lf 16912679036)) (node (lf 7449600047) (lf 9076798001593970114710) (lf 141304358887647) (lf 16912908412)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 11879686289) (lf 1810525) (lf 17249067257)) (node (lf 7674566190327676371080) (lf 12819226783) (lf 141302345441489) (lf 3457353)) (node (lf 33537051025429) (lf 12101532526851584983048) (lf 139104396091565) (lf 3391869)) (node (lf 1368103) (lf 123709085556937) (lf 16712130791) (lf 109961766567966))) (node (node (node (lf 4764803079) (lf 14362173526) (lf 4764803079) (lf 4764803079)) (lf 1098981675319574692) (lf 1135030266232406172) (lf 3293443)) (node (lf 86321931657363) (lf 1153025970829394080) (lf 13208364209916567371814) (lf 3424599)) (node (lf 8117414157133615890572) (lf 1794255) (lf 140203907735727) (lf 12080775184)) (node (lf 10920940892388130586632) (lf 712787) (lf 8389615675) (lf 15033172003))) (node (node (node (lf 4899086345) (lf 1925220) (lf 4899086345) (lf 4899086345)) (lf 12685107355) (lf 140202833862875) (lf 3293467)) (node (lf 118207768879251) (lf 6778626117) (lf 62129454243913) (lf 3228003)) (node (lf 53328528793617) (lf 15906611405) (lf 132507057856689) (lf 1474712)) (node (lf 11879686309) (lf 1540282755446259734) (lf 9445872513900345000124) (lf 17046986878))) (node (node (node (lf 25840603766799) (lf 17046683755) (lf 25840603766799) (lf 25840603766799)) (lf 12685058221) (lf 8265145767599913156766) (lf 3408183)) (node (lf 972865490711134344) (lf 118211393167559) (lf 893035) (lf 3342703)) (node (lf 15100813457) (lf 16040714383) (lf 2007251) (lf 12080873500)) (node (lf 16040468655) (lf 119311441666201) (lf 9445881521099734106334) (lf 14362001475)))) (node (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (lf 1080961229026328720) (lf 6510321693) (lf 17249050873)) (node (lf 1204243) (lf 12819341489) (lf 9445746396616225063072) (lf 3293515)) (node (lf 33537319477269) (lf 128106595147913) (lf 1135037413930401964) (lf 3506557)) (node (lf 126455515504802) (lf 123709085556881) (lf 16577781975) (lf 126454441230366))) (node (node (node (lf 10134560903) (lf 138552827412566) (lf 10134560903) (lf 10134560903)) (lf 516147) (lf 53332690001999) (lf 3449251)) (node (lf 99516339658901) (lf 581699) (lf 128108608413863) (lf 3359067)) (node (lf 52231030431771) (lf 1053962173398220994) (lf 1974385) (lf 123154966773776)) (node (lf 1532077) (lf 14430134419) (lf 16980598971) (lf 15435874339))) (node (node (node (lf 84122371432581) (lf 17046683748) (lf 84122371432581) (lf 84122371432581)) (lf 12550824091) (lf 123710025162911) (lf 3408159)) (node (lf 711652314142883974) (lf 112163408068740) (lf 7584161893) (lf 3424613)) (node (lf 88521357598865) (lf 6376005711) (lf 9445818464106941382832) (lf 14362542166)) (node (lf 11611185293) (lf 119311441649815) (lf 70927023825007) (lf 14362771542))) (node (node (node (lf 96217938927759) (lf 139654083887216) (lf 96217938927759) (lf 96217938927759)) (lf 16980091053) (lf 53332690051153) (lf 3522871)) (node (lf 32437673631771) (lf 127007083520135) (lf 1941739) (lf 3457393)) (node (lf 319523) (lf 53331750412305) (lf 2023603) (lf 123155772080156)) (node (lf 12819226767) (lf 136904298930329) (lf 9445881518900173848766) (lf 819267)))) (node (node (node (node (lf 10000343173) (lf 15772221512) (lf 10000343173) (lf 10000343173)) (lf 12550840499) (lf 8389369885) (lf 17249018097)) (node (lf 10134659219) (lf 17248542897) (lf 55531981545509) (lf 3375445)) (node (lf 85837127663781805736280084) (lf 8560262142083443769480) (lf 62129856897071) (lf 3441023)) (node (lf 2617548809) (lf 132505178546321) (lf 1153058410315284712) (lf 139648580960286))) (node (node (node (lf 11208351879) (lf 15033262176) (lf 11208351879) (lf 11208351879)) (lf 4228276247) (lf 69825498701855) (lf 3178765)) (node (lf 810733704834072708) (lf 1630403) (lf 9076870068535266394278) (lf 3318163)) (node (lf 105014032031887) (lf 7315529805) (lf 111225344864161882050265136) (lf 131951059927056)) (node (lf 1925295) (lf 186923151409172) (lf 68726792364093) (lf 1925283))) (node (node (node (lf 1155085) (lf 16644882534) (lf 1155085) (lf 1155085)) (lf 68723570860061) (lf 140202699612375) (lf 3326241)) (node (lf 88520954929289) (lf 56630687899719) (lf 132506789404873) (lf 3408231)) (node (lf 15100813471) (lf 100949364644900102929432590) (lf 1007667) (lf 1245291)) (node (lf 15906218125) (lf 8191327264458147414166) (lf 14093889002893577273406) (lf 1474667))) (node (node (lf 927828394321764486) (lf 139100905971869) (lf 12987084341976450695200) (lf 3350935)) (node (lf 102815008792731) (lf 8486430125394151096454) (lf 1941613) (lf 3424627)) (node (lf 1368227) (lf 62128917192777) (lf 1859795) (lf 131951865233436)) (node (lf 1450033) (lf 1794139) (lf 70927023841377) (lf 1925187))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5243fc2df0791 0x8d2440c05100ae 0x9ec116c22d0ae2 0x177a441c0bb0316) (w 0x221e14488858b56 0xeea444c3af0795 0x1c4c35285c10aba 0x1b5c36c86370c72)) (q (w 0x140416584d50952 0xa3414881c48c73 0x22362ae85de9117 0x223e02a80590029) (w 0x1bcc448c7110da9 0x174c2b585d09127 0x174e13882308ba3 0x22562ca846507b9))) (q (q (w 0x1a2444bc71b0d55 0x10fc2ff88869133 0x2276388870e9137 0x22862e0889f8d86) (w 0x142420c88a388fe 0x15dc2c084be914b 0x22a628d85dc914f 0x22ae2ba857b0bdd)) (q (w 0x28609280a10205 0x49622d8451066d 0x113e22c844f066d 0xf8222dc3af077d) (w 0x22be06988ad8b2a 0x22c605880b90029 0x1c34459c71b0e31 0x22de2e285df116b)))) (q (q (q (w 0x5245cc5ab0892 0xf3245dc0cd01a2 0xf9245ec3af0192 0x1bca1efc3df0aea) (w 0x14ec2e083e5913a 0x161c30b85ca8aeb 0x21e245fc7e50fce 0x211a460c5890b16)) (q (w 0x712461c6170c42 0x3ba462c28b051e 0xfdc40b48c782b2 0xfd441148c987f2) (w 0x1d62465c8c9108a 0x232c3b2875507e6 0x16d430485ce919b 0x234638d869e919f))) (q (q (w 0xf241de88d38d56 0x138c43b43bd875e 0x16842d3858d104e 0x183c30b887c91ab) (w 0x169c2b485a491af 0x236638586928b4f 0x236e0b681590f25 0x2376139858b119d)) (q (w 0x1c6446fc71b0d81 0x18f437d856691c3 0x239617a804891c7 0x235c43c860910f5) (w 0x1b8c37c86b091cf 0x23ae2b084a691d3 0x1b0c476c7110d41 0x23c6360847c91df))))) (q (q (q (q (w 0x11f446fc8df0d55 0x23d646f83c891e7 0xf8a364c6cb0d91 0x1c1c35148f785e6) (w 0x23ee2da85cc91f3 0x1c3247ec2f507bd 0x15dc11848ff8e36 0x1f541fc87e49203)) (q (w 0x16342c888389207 0x241e38d86f0920b 0x161c3f349098dba 0x1c44379490b8b12) (w 0x199c35f8696921b 0x712487c1b10646 0x1682488c4f90a5e 0x208c40a89138b22))) (q (q (w 0x162c2c387e4922b 0x208c2c487d4922f 0x246e11082309233 0x173a48ec2f50029) (w 0xac248fc58b04e6 0x19a2490c1590526 0xf8a334c1b10c66 0xa4c0a349238ade)) (q (w 0x249e2b184a6924b 0x22ba2dbc5b70389 0x238444348af88d2 0xd1418f49298902) (w 0x73c0e24345863a 0x1f1c40580149257 0xfbc1fc8834925b 0x208c1f88814925f)))) (q (q (q (w 0x1be43524931925e 0xf0449ac6d91267 0x23bc2424937894e 0x24ee280875a9273) (w 0x1a9a49cc9390789 0x18142cf493d8d96 0x10543b3493f8b1a 0x250e0b687d89283)) (q (w 0x1b7248ec2bf1239 0x251e36989458e36 0x6c24a4c5b10bbd 0x16342d0494b8cce) (w 0x56c22e8494929b 0x241e4838718929f 0x7e429949518bba 0x113c2dc85ef0be6))) (q (q (w 0xe1e1c3838f066e 0x24960af845d1249 0x254e06a80cf0029 0x25560b080b701e1) (w 0x33c3c4878d0029 0x1e423c4c0d301aa 0x1e243d687f11176 0x58413c82b28f13)) (q (w 0xbe417888148f1b 0x255e383871285e3 0x3ba4acc1510901 0x22d42e1495b80b6) (w 0x7c40f482a892bb 0x258605a80f092bf 0xd9c4b1c40b08d9 0x1bb24b2c1470282)))))) (q (q (q (q (q (w 0x1bb6294832311b2 0x1c7c46cc7070d5d 0x1a324b4c3c912cf 0x25b6362896b8e0e) (w 0x16d42f7496f8622 0x18dc346831092e3 0x25ce39386c5009e 0x18aa4bac04f0e4d)) (q (w 0x433289778e0a 0x9b413e81c492f3 0x44bb869492f7 0x228423d49778646) (w 0x18d438785c49143 0x25fe44f85c492fb 0x156c2524981890a 0x261621c83c89307))) (q (q (w 0x1a7c1dd82cb0eb5 0x10e41e486ab0c7a 0x1a2a4c3c415075e 0x1da24c4c6a10e22) (w 0xb643b389870c1e 0x23842ef49878c2e 0x18c631986309317 0x18ce1dd85610945)) (q (w 0x263631a86a10daa 0xf5e0a383d70b45 0x10fc39186c908f5 0x25cc242498f9136) (w 0x1d241eb814902ba 0x7c43078769131e 0x12dc2c782d903e6 0x1d9c20a87570bf6)))) (q (q (q (w 0x187c3b184db06fe 0x5fc0ca89870c2e 0x16243a743d7808e 0x176a1ebc3d712e7) (w 0x1c7c23d85c10a72 0x18f431b86c10e1a 0x18de1e486ab0d5e 0x1d9c21c85ab082a)) (q (w 0x17ec30786170ed2 0x1b2c359463d875e 0x246a4c8c675130f 0x18f43b1491b8166) (w 0xf5c3aa82f30eae 0x17021ebc61f05b2 0x24ec3b489938b56 0x18d438787670c1e))) (q (q (w 0x1d8c1bf847b0d86 0x17ec1eb84310c3e 0x18f43ab43d78c2e 0xb641eb875505e6) (w 0x1d9a1ebc61f0ec6 0xf5e1eb84150c2e 0x167a31ec5890b3d 0xf5e1eb84b70b1e)) (q (w 0xf5a44fc89f0909 0x7c40ca43d792e6 0x26560bf81949277 0x26660f88997808e) (w 0xf2247ac8f508fd 0x25fc23f499b875e 0x267e46f847e933b 0x169c2b583d30bdd))))) (q (q (q (q (w 0x15ac2ce49a18b3e 0xf4e2fb85f107a6 0x1a424d1c5bb0389 0x9d446249a58d96) (w 0x269e0aa82b30562 0x12124d4c2cb0775 0x23e438949ab86e2 0x26be2e083c5135b)) (q (w 0x18b44d8c62b0001 0xf144c4830a8c5b 0xefc46989848617 0x7a415549b3875e) (w 0xd2428b49b583e2 0xc2a4dbc5510aae 0x140441049b986e2 0xb2c3ed49bb9032))) (q (q (w 0xac16a49bd8faa 0x18ee31d867685ab 0x1f6c280861f0fc5 0xdfc26d8310937f) (w 0x270e4af81949383 0xc224bcc9790361 0x13541bf86350d16 0x187c2e087e30e1e)) (q (w 0x17ec3ea89bf137a 0x25b424249bf882a 0x271e1bf8308938b 0xefa4e4c6650361) (w 0x27362e089cb935a 0x1c341df855d0b81 0x156c25149cf8d3e 0x274e26c885093a3)))) (q (q (q (w 0x7124eac6950645 0x9ac0e249d784ca 0x15742e2426b84f6 0x18d4350870f0776) (w 0x18d637c86f684f7 0x12142a289d98d8e 0x277630f887693b7 0x277e16584d50611)) (q (w 0x19824f0c8910d15 0x75411849e39122 0x279e37c868e93cb 0x27a61bf83850e65) (w 0x2209c4130775 0x268a313c6290c4e 0x267c4c2462989fa 0x16d42f8499f8872))) (q (q (w 0x27ae1d789849347 0x22e24f6c37f1065 0x10c41f049ef8512 0x3f409649f18182) (w 0xbe44f682f0825b 0x1a244ef885485e3 0x235c4f586ab0e36 0xbe616c882506fe)) (q (w 0x20dc17c861f10e9 0x168c1f883f90c2e 0x242c1eb84b70b1e 0x242c25b858f0b3e) (w 0x27b620b878285f3 0x27ce36586db0951 0x17024fac057011d 0xfe417e49f78a02))))))) (q (q (q (q (q (q (w 0x96412b858493f3 0x9661fc85a284af 0x3a24fdc8df08f5 0x270405380c10096) (w 0x1aac346845b079e 0x1c4438d87070d42 0x11ec36186c10d8a 0x26441e649c186fe)) (q (w 0x16242d14991848a 0x16ac4df87da93fb 0x27f416c860f0fd2 0x12dc2c782f307e2) (w 0x4224dfc2f907ae 0x27fe0a38145019a 0x1f8c2d584390c6d 0xebc307861f0fd2))) (q (q (w 0xbe416c87d7082a 0x264a31bc9bf0bf6 0x11ec1bf88271376 0x14dc20a870d0d82) (w 0x1c6c355899a9327 0x26524c9c5fb1326 0x95c084827112be 0x5140a380cd0772)) (q (w 0x1e7c12bc1591332 0xb644c984390876 0xdac1b3832f0b12 0xafc4fe83f905fa) (w 0x9744e143b9808e 0x52438d870d0b8a 0x16ac4c2899f0d56 0xb641d783b913ba)))) (q (q (q (w 0x1054023817f0bf6 0x263c12b87908773 0x162415f80470bf6 0x264e13789d684af) (w 0x20e430f82f104ad 0xd9c19784b90772 0x27f41fc82fd06d6 0xf5c2c784b70c6e)) (q (w 0x105402389bf057e 0x270212bc60f05f2 0x267c48187e30292 0x17fc20a83af0872) (w 0x1fa41f882d90fae 0x176c483853c85e3 0xd9c4fc859c8773 0xf4c2f885f70ad6))) (q (q (w 0x162417843d3857e 0xbf41b085570b3e 0xafc2c783f107f2 0x11c0f883d30b4e) (w 0xf5c12b899703d2 0xbe42c784b70976 0x21241fb85a684af 0xbc449d83d285e3)) (q (w 0x2332178c04702fe 0x17bc1b382fd0606 0x167c2d289a10ad6 0x12dc02382bf0b1e) (w 0xbc43b482570976 0x163c25b84bb04ae 0xbe6310884885e3 0x1b4a1e9c2f104ae))))) (q (q (q (q (w 0x183c1e943d78e36 0x3244c842f185e2 0xd242a843d38512 0x73c0c644b78aae) (w 0x8bc15980bb0973 0x2ee0b382710462 0xacc155815f0529 0x6340e781b3036e)) (q (w 0x14f20b3c231004e 0x67425844bb92a2 0x1b2c36d86e5094e 0x1f6c18784990d22) (w 0x16963ea84d3137a 0x264a31bc5610959 0x24ee15882ad0412 0x222a4a8c41f08b5))) (q (q (w 0x265e15682b3041e 0x8ba489c3e91225 0x74c2e6857d039e 0x26860b3822e9333) (w 0x24a4dfc3830621 0x146c2ed49c180ee 0x275e20f83be9387 0x277607b80f9121d)) (q (w 0x1392483c9070a85 0x27e618d831d0736 0x28062fe89070bb5 0x167a501c7070e3d) (w 0x28162c784dd0c3a 0x85a503c5310389 0xac415681ef03a2 0x282e4c483129413)))) (q (q (q (w 0x1624506c6211225 0x255e4ab86d6941f 0x1f5a508c4a90b86 0x73c1164a13941a) (w 0x16ac43d4a158566 0x285e2fd86130b8a 0x2866139886d1325 0x99e13382750389)) (q (w 0x1b7250dc45d0be5 0x140425785c311fe 0x272c2e248ff8932 0x272e2fe85ab083e) (w 0x287625988e90799 0x6dc10f818d045d 0x288638886de943f 0x18e2511c1850459))) (q (q (w 0x1e04512c853083e 0x28a61b48534944f 0x28ae2928527121d 0x1bd2516c4e10b45) (w 0x1b8429e86f58e0e 0xa1c220890e945f 0xd5c19f85070506 0x150c29e85dd0bb6)) (q (w 0x1c6c38386f10e3e 0x64c25986dd0dc2 0x12ba1abc51b0b56 0xe40774a2f945e) (w 0x146c2fe88fe9463 0x234c1e648ff8b56 0x28ce1d782df08b6 0x146c28085fd145d)))))) (q (q (q (q (q (w 0x841194a358932 0x221a51bc0b901e2 0x28dc45d4a398892 0x15941e84a3b82b6) (w 0x28f633986b1048a 0x178c51fc55f0489 0x1c1c37c871f0ce6 0x14f2520c6e10dc6)) (q (w 0xd5a449c4a51126 0x290e3b383578bfa 0x1d443a689a104e6 0x29163b4874b0ebe) (w 0x2314523c20b0561 0x57c4d0826f1326 0x1b2c37284b09493 0xf4c525c6b30ac6))) (q (q (w 0x1d8c5248749117a 0x1da40c9874f148a 0x18842b485770b1a 0xb7c26987610e9a) (w 0x1d5c1d78475119a 0x167a522c3f707d2 0x169c1fb8a4512e6 0xd5c3b44a458c42)) (q (w 0x82c0f68763124a 0xab413989930ece 0x3243a4815f0562 0x1d7c3a8874d0182) (w 0x1d6a526c74b0ec2 0x1b94527c4b10932 0x29341e686b30d96 0x233416f84c70c42)))) (q (q (q (w 0x1ace0c983af08ea 0x26461e68a4b1321 0x74c3b185cd1485 0x2684159857d0422) (w 0xa4c462876904de 0x2644064874902be 0x64c3a786b30502 0x23343ab82df075e)) (q (w 0x11d44b985a11226 0x1d3452284c70c42 0x1d2c3b0875f0ea2 0x231413789a08d67) (w 0x292e2638a4e92e7 0xa2406484491479 0x9cc5218762949b 0x29343a489a11492))) (q (q (w 0x188452586e30df2 0x1d7c3a8874d098e 0x64c3b4874b0ec2 0x9cc47f87669487) (w 0x138c4d0876304ba 0x290c16f87550eb6 0x1da43ab81930e9e 0x15a42bb858d0b22)) (q (w 0x131c310874d0d66 0x112452046b3948a 0x28ec3ce82891487 0x12bc02a80ef0182) (w 0x215411984991162 0x131c412880f031a 0xfdc2b48577146e 0x28ec4f787949497))))) (q (q (q (q (w 0x22c402a80ef083e 0x1de40c687f90466 0x15a42bb8a371032 0x158c33b8244949f) (w 0x290439284af0d02 0xa2406484491472 0x504228810894a3 0xac405881ed028e)) (q (w 0x28d42fe8a4e88a3 0x5b41fb84c71496 0x28d43da4a538a36 0x9c41378a530f96) (w 0x294e12e84c704e6 0x108e211838f092d 0xac40f6812513fd 0x4960e2816d118a))) (q (q (w 0x1e2c14480c91485 0x145445f8421024a 0x9dc13c82690846 0x126447f84af0fce) (w 0x1f4c3f087d50fb6 0x188412e8a530f46 0x15cc0b683f7098e 0x1452092c51b0a6e)) (q (w 0x1f9c2e6842303a6 0x1f843ea87db146a 0x14dc2b98569098e 0x8bc0be81668847) (w 0x494159842302cf 0x15a40b683f70c42 0x12ba092c58d0aee 0x3dc51544239482)))) (q (q (q (w 0xcdc0a583ff023e 0xe841c583950e66 0x13fc284850b0aaa 0x1fb438686510b8e) (w 0x22fe2d5881d0f4e 0x171a4ffc0f90801 0xb3c28483c3135a 0x294e38386d69487)) (q (w 0x61c2e389570949 0x290c5158a558a16 0x1adc122821b13fe 0x108c45f871b0cda) (w 0x29c0fc83af083e 0x63410582330562 0x264c14480c90892 0x12643b9825d04de))) (q (q (w 0x206405d89a10f1e 0x20744128a490b56 0x188441087a90f4e 0x28dc0c9858d098e) (w 0xfdc2b4857702da 0x640a58062917f 0x1a7c090811f0786 0x1c2438d863f0ca2)) (q (w 0x3e44ff86630d6e 0x19ea00cca2b0362 0x91412586710e0e 0x295400c821b01ee) (w 0x1e6414484490846 0x3bc52180c11476 0x2c444783af083e 0x6340f18233014e)))))))) (q (q (q (q (q (q (q (w 0x1dfc12e826f1326 0x126405d89a10b56 0x201c43287c110ea 0x22fc27188510f86) (w 0x64c2c684c70c42 0x15a42bb816d146e 0x138c433412187ee 0x9cc0b3463f903e)) (q (w 0x15a4310812102cf 0x48631f858d0aee 0x4843ea84e30fc5 0xadc16f81250243) (w 0xe8439a46718326 0x47c27f814b0aaa 0x1c6c38686510b8e 0x86c07b824b0cf2))) (q (q (w 0x14241d88a2a8497 0x1c3434f85c70786 0x278c0d746798b56 0x12c0c48509094a) (w 0xec407780011456 0x9142b380c10186 0x16ac14484990326 0x28ac22180188187)) (q (w 0x1bec06185651486 0x18ac33c871b0cda 0x29540d886650e0a 0x6624c85ab083e) (w 0xf0c28483b10645 0x1c6c386869f0b8e 0x1a5c00c84af0dba 0x92c0d886670d7e)))) (q (q (q (w 0x7e420f82cb14aa 0x16ac11982b1014e 0x20dc0c681e30416 0x264c3ba84990512) (w 0xb8c12e827304de 0x2ec415879105ba 0x138c52489151342 0xadc2c684c70c42)) (q (w 0x1eac41887ad0326 0x5b451b8591105e 0x30e1fb85690aee 0x16442638a351055) (w 0x159613989a08887 0x30c4198443106e 0x188433887ad0fae 0x16442c685770ad2))) (q (q (w 0xb444bc40c38326 0x159c1e1821b043a 0x1c6c38386fb0d46 0x29542e3870d0e26) (w 0xb3c0c3890e8887 0x1a8c36b83c3094a 0x48c03081b08ccb 0x1d1435f814b0cce)) (q (w 0xc6c191839d0d2e 0xb6415b82c5059e 0x128a091c7cd10de 0x48c1e182c5926a) (w 0x16bc33287070ca6 0x28ec3cf84430b5a 0x223c1d7841f01de 0x140411980a70162))))) (q (q (q (q (w 0x1e1443e818d03c6 0x974139826f1326 0x215c4d080bb0932 0xb9c51b882711aa) (w 0x1f3443882e505be 0x1fa440987cf10de 0x131c31080c31072 0x1acc0b683f7148a)) (q (w 0x16442c685770ad2 0x67444940c3856e 0x126451a85fd0a02 0x13fc2e641238a36) (w 0x19c650186e08ccb 0x19e61b884310929 0x176a33dc8d10e31 0x280233cc5430cf2))) (q (q (w 0x1ac41e446b78b56 0x49418184e68df7 0x1f5a449c537024b 0x188444987ad0aca) (w 0x16442c685770ad2 0x224c09288369127 0x21f2092c5370b22 0x18843f487cf0aca)) (q (w 0x15a431081669127 0x23120b3c58d0aee 0x22fe15682b30422 0x9a44628a470389) (w 0x29343c588bf04ee 0x126425886e30df2 0x1f8450987e30fb6 0x131c31081670f46)))) (q (q (q (w 0x1be437148d18ad2 0x126452684b113c7 0x21b452488550f3a 0x20dc3f388750f96) (w 0x1884449812511a2 0x15dc2b4816d098e 0xf4a092c5910b1a 0x1b8c25885630ac2)) (q (w 0x131c449ca4d0df2 0x112c19148d18326 0xf0c2f185090762 0x1a7c38f86970b8e) (w 0x1c6c38386bf0e1a 0x6436e86e10cce 0x92c52a84b10362 0x107c1658499005a))) (q (q (w 0x1dd448a882b1162 0x1eac3f7882f0fe2 0x164426385ab11a2 0x97405d84e30326) (w 0x9bc0c68233014e 0xfdc51b858d1342 0xa040f185770ad2 0x188410582b103f2)) (q (w 0x107c519401982da 0x20e446a87850192 0x20c44c9444b814e 0x8cc22588d10032) (w 0x268405d826f031a 0x28dc2c8858d0c42 0xfdc2b4857702da 0x20cc44988768033)))))) (q (q (q (q (q (w 0x16442c684c70032 0x11444c940198326 0x25cc075827104ca 0x1e64228ca3b1342) (w 0x199e0b68867100e 0x12c4449ca210d41 0x107c24c845b1403 0x280e3c8876b0f2a)) (q (w 0xb2c24984310779 0x1df4427842d083e 0xcac19a8831103e 0x8cc0538a031492) (w 0x268405d826f031a 0x188400c866709c6 0x64c2c8858d098e 0x15dc0b68a370b7a))) (q (q (w 0x21c200cc3f70ad2 0x1eec3ff883106ae 0x1c7c33c43bd89da 0x1b8438d87070de2) (w 0x146c2fe84b30dba 0x5b422844ed8b56 0x8c40ea818c88a3 0x47a0eaca370466)) (q (w 0x9141e88133026e 0x1be432886730d62 0x1b74371855f0e36 0x14040f184b10886) (w 0x215c12e89930932 0xebc20f802d1342 0x29c05b88b10f0a 0x11443cf80c903aa)))) (q (q (q (w 0x21bc3e688111072 0x641de84ed1026 0x5b41fb84c70c42 0x16442c685770ad2) (w 0x126450040198326 0xebc20f87b5077e 0x8cc05380b70eda 0x131c00c817d0f5a)) (q (w 0x64c2c885770ad2 0xebc4de83c08033 0x8e41e641338606 0x1ac438083af0ace) (w 0x126425886e30df2 0x284c3f485ab0fb6 0x30c0c981250032 0x291426385690b1a))) (q (q (w 0x6a42d240198d66 0x1b7438d86d3094e 0x126418189bd0962 0x115c1ee40c38fb6) (w 0x49616c82df0fae 0x494061c1930185 0x18842d085890ade 0x4de0c984b0824b)) (q (w 0x195a0eac26114a9 0x27fc09c86b90e22 0x75451583b101f2 0x71439782470296) (w 0x1dbc1058211042a 0x103c212834f0aaa 0xe5421184970a32 0xcdc2d582890672))))) (q (q (q (q (w 0x114c06081930fd2 0xf8c2188455089a 0xb6416f87d707ba 0x1264092878b0186) (w 0x1f843d087d10fbe 0x242c3ed87a30fa6 0x16842c4856f02da 0x139c26383f70c42)) (q (w 0x6452280c38606 0x138c48c41258d66 0x1f8c1fb86210b42 0xfdc31085a10b12) (w 0xc6c1ed83008473 0xc9419382d30006 0x27c094842d017e 0x125c07780f10806))) (q (q (w 0x2fe1ce805b092a 0x1f6a094c05912c1 0x1fa448582478246 0x2fc10b81ef0be2) (w 0x5b415882ad03a2 0x16842c485870ad6 0xb4e29b83f70c42 0x196438386af0795)) (q (w 0x147c28e89dd0272 0x2772180c0c9075e 0x4e417283bd80de 0x1be432c8a3d0276) (w 0x12bc37086e30e0e 0x3243b7814b0602 0x113c3eb8339084a 0x125c397843108aa)))) (q (q (q (w 0xe1c0e3820f092a 0x1f443ef878b1116 0x1e8c3e987e10f42 0x126414085370326) (w 0x1f6c09187e90526 0x18842d085891216 0x1b403789788247 0x4e409d80f701ea)) (q (w 0x5b4091406f8296 0x168207bc2d307ee 0x18841fb81239216 0x19cc51f85c687a3) (w 0x1b8c38d86f90e1a 0xc0406484af0dba 0x64c28084990296 0xc04149878a8603))) (q (q (w 0x113c20787d70672 0x125c3b7843108aa 0xe1c13381c7092a 0x1f443ef872f1116) (w 0x1e8c3e987e10f42 0x91c3f482910fb6 0xacc12e80bf07a2 0x16242c3816d01ee)) (q (w 0x14dc1fb86210b42 0x14dc27382d30502 0x1acc00c81250472 0x170a00cca45098e) (w 0x212c12e80f78a02 0x1c6438d870d1342 0x1f7422887971472 0x218c41685ab0bfa))))))) (q (q (q (q (q (q (w 0x15a42bb858d0b22 0xfdc3fe885b0f72 0x16243ee41258c42 0xfdc09282398b42) (w 0xfdc11c41258c42 0x234c1dd42398c42 0x107c169c889048f 0x1e5c3bd84490192)) (q (w 0xebc3ee84510176 0x16342c88863105a 0xb2c11c85690aee 0x2174271881b1096) (w 0x1ff442d87b9024a 0x2ee31083f70b4e 0x161c2d081670fb9 0x1d741fb80bb10c2))) (q (q (w 0x131200cc6210032 0x22641e5412585b2 0x1e2c1d780c90626 0x10c422a845d0fae) (w 0xd1c3978493009e 0x1a941dd4167872e 0x1bdc3eb86f9075e 0x146425a853f07ba)) (q (w 0x131c24985ef081e 0xf2c20782468473 0x1e2c1d780c9092e 0x113c22e87d702ce) (w 0x131c11c843108aa 0x22120b3c7e10fa6 0x124c15684310502 0x17042e1840f04ba)))) (q (q (q (w 0x1bdc37c87150e42 0x1fa42d585fd0a8a 0x18ca0b3c4c702ce 0x1c4c38386a30dae) (w 0x14042d585fd0b82 0xebc06482d28473 0x253c22a878b0fae 0x10c420782390fd2)) (q (w 0x59c1b88495092e 0x1f8c48c89bd0a02 0x131c0b6890b0fb6 0x15ac2d384e109ba) (w 0x18842d085890ade 0x28420b3c58f07ee 0x1e7211cc2cb0a02 0x91e41b887d0892))) (q (q (w 0x1a9a169c90d0a89 0x255c2e3430193e6 0x14d426243878952 0xf4637c86d8872f) (w 0x1096077801f01d5 0x1874221c4dd0b4d 0x1c3c1c182d2889f 0x114605b822c85a7)) (q (w 0x3bc07580b11101 0x59c00c416b82d6 0x114e37a868c82cf 0x13c1c183130a8a) (w 0x29c0c2823489db 0x170c1e084a904ba 0x1c5435286d50abf 0x1bdc37986f90e22))))) (q (q (q (q (w 0x1b54387855e8c3b 0x7a4158455f8d42 0x9bc4c988c50c67 0xacc10788c48ca3) (w 0x1dc0fe4657855a 0x264c32888c50412 0x1d22333c65704de 0x1c4438e86671472)) (q (w 0x187429e85190abe 0xebc3b0874d0b56 0x83c159455f8a02 0x24ec148888b1326) (w 0x5bc2af87690c3b 0x1d843a684ed0e4e 0x18722afc5010596 0x9c411a461d82de))) (q (q (w 0x61420f80a70e8e 0x1a9425483bb0782 0x1a3c36586f90db6 0x13c1c183130d22) (w 0x17f43b4861d0e4e 0x1d843a685010abe 0x8c22afc2cb075e 0x29c339c5cf0afa)) (q (w 0x19e61dd83c1081e 0x6142be86650951 0xaca332c2350462 0xd3c246851503a6) (w 0xaca359c5cd0b9e 0x13fc0e785d1091a 0x61401384a9031a 0x1994359857d045e)))) (q (q (q (w 0x19e435386cb0db6 0xb2c2af876704e6 0x131c3b183af0eb6 0x167c50288cd0eae) (w 0x11d42c485a11226 0x18843b0874d0b1e 0x6600c81670e9e 0x22222afc0ff04b5)) (q (w 0x8411646a792ce 0x1404276401f803e 0x1b6600c87648daf 0xebc51c867b077d) (w 0x1e0441a879b083e 0x1b76053887910f6 0x121c05b86e3828e 0xe407780e907d6))) (q (q (w 0x184c0ca8043007e 0x257c15685fb0c36 0x121c37146f582da 0xfc01c80ef07d6) (w 0x5b42fd8613125a 0x2c405c827104e6 0x7a443589928dc7 0x1b8e0b686e30562)) (q (w 0x2c437180431259 0x172371c6f50172 0x28e441a47018122 0x8451d89530f36) (w 0x214a38cc80b0446 0xe0c2a288998a02 0x223c3a0882309b6 0x1c6411982211102)))))) (q (q (q (q (q (w 0x1c3c38886f30e3a 0x5b4078841f142e 0x9cc43c880b04ba 0x21cc2fd82710f02) (w 0x1c66309887b0c46 0x176411982190489 0x6bc4448543030a 0x19bc33086ad0de6)) (q (w 0x13c1c1870f0e22 0x24c20f8741142e 0x384247883509b6 0x30438c83eb119a) (w 0x9740c7816d08ea 0x9c43c0827310f2 0x21ac4c981f303d2 0x21ec31188730bf6))) (q (q (w 0x27bc3cd418f8c26 0x121c41a8147083e 0x9740c780eb07d6 0x9c43c0827310f2) (w 0x184c43d85fb03e6 0x21ac4c981e90562 0x63e37a86e302da 0x6be07480390329)) (q (w 0x13fc194806703c1 0x16ac0a189cd0212 0x21ec36e8093083e 0xa7c247848710f2) (w 0x5b42fd861b0c26 0x20d41d78781014e 0xb2c429406787d6 0x1c44345831303c3)))) (q (q (q (w 0x107c22d86a103e7 0x21e426d804f0706 0x83c2e688730e82 0x19c15981d30422) (w 0x15f410f8227038a 0x2e4053886b1326 0x20d405b87810162 0x19e0b680ef07d6)) (q (w 0x103c20f85cf10f1 0x1aac38d869f08b6 0x95406484491112 0x222c0e2879b10f6) (w 0x21ac15981cf118a 0x21e45128872844f 0x89c2fd861b0c46 0x264c033822f030a))) (q (q (w 0x2dc3c080a710d6 0x5b407783eb106a 0xfc01c80ef119a 0x5b423a81af1162) (w 0x65201fc1f11016 0x20820cac1f10086 0xfa0d7c83305be 0x20d201fc18f032a)) (q (w 0x1aaa0c7c3eb075e 0xb2c1e684a707ae 0xeea113c49905be 0x1aac38d869f03c2) (w 0x21e4224841f1112 0x233443d879b0f02 0x24aa12ac88b118a 0x1a9c51c43d783d6))))) (q (q (q (q (w 0x1e022ecc0c90892 0x198605380b713ae 0x19c03e8041072d 0x202c06e80e71162) (w 0xa3e2c08577051e 0x3a41cbc03b0981 0x62c45d801509d6 0x1604110828f046a)) (q (w 0x202c1fa816d0aee 0x614513428f918a 0xa3c118822f016e 0x21cc43d85d90f36) (w 0x188c309829b10f2 0x21e2353c5fb0c36 0x1c6c34f86610aca 0x32422488890d56))) (q (q (w 0x159643d89730f36 0x71414a8211051d 0x87c11282b303d6 0xa3e353816d0aca) (w 0x104040836f0989 0x73c117858100ce 0xa4c148826f0566 0xa3c2c9861d1116)) (q (w 0x5b406e80e71162 0x8d2033c6a71016 0xa3e13782b3039e 0x8c411a821f07ad) (w 0x9c412a45658566 0x1e6c064856504e6 0x1a9c033828f118a 0x21ac0b68475119a)))) (q (q (q (w 0xa3e2fe85d880cf 0xbf401d804501d1 0x17dc2bc8459098a 0xfd41f585930be2) (w 0x17140f9870e88b3 0x116443d85ab0bfa 0x21cc20f84db0706 0x7bc02788790f02)) (q (w 0x9cc13889930416 0xab4158874104ba 0x7ce405816d1276 0x7140f784eb114d) (w 0x8c411a821f039e 0x4540434235854a 0x1d0402783830112 0xf3208ac06b00ee))) (q (q (w 0x14640608543060a 0xeec08a81fd028e 0x190c35686f30d46 0x1c3c38987110e0e) (w 0x1e0420f89cb142e 0xaa412e82711326 0x136c147879b046a 0x121c43c887310f6)) (q (w 0x17ec30d86230c26 0x63c1fa816d03e6 0x1b7403d8146822b 0x264c2fd8613090e) (w 0x5b415482b104e6 0x22c406e80b707d6 0x10c40a3407b9016 0x1ac445e899b0f36))))))))) (q (q (q (q (q (q (q (q (w 0x136c188868f0df2 0x21cc027838305b2 0x7b410587410092 0x46404341f38412) (w 0x13c1c186430112 0x1cc35087410e22 0x51c33089cb00d6 0x1b7443c887310f6)) (q (w 0x186c3118613090e 0x7cc4c982ad0bf6 0x39c458878100f6 0x45405380b701ba) (w 0x5b423a880b119a 0x63c033886b07d6 0x1264429403f807e 0x1a4436586e50962))) (q (q (w 0x21cc02783830622 0x264c104820b0e82 0x21ea033c85f09a6 0x184c43c887306ae) (w 0x2024434861b0c46 0x19c158406b8f8a 0xd5c43c4067855a 0xacc45f899910e6)) (q (w 0xa4c462887b04de 0xa044c880c90f36 0x134c0c9806b00ce 0x1f14466885f05be) (w 0x21ac01f88691012 0x20d40c7816d08ea 0x287c0e2403f87d6 0xacc05c81eb1332)))) (q (q (q (w 0x21e413982ad0aca 0x19e00c886b02da 0x64033861b10f1 0x17041f2854480cf) (w 0xe0c20f889900d7 0x5ac05b87410f02 0x202c2fd816d01d6 0x21ec2d5862310e6)) (q (w 0x22d451c407b8c26 0x107c3cd88350b82 0x1e0405c88bb12a6 0x16ac405895501e2) (w 0x28e412e895c810f 0x63441a879b045a 0x16406780cd022b 0x36c2d5880b111e))) (q (q (w 0x1d0416985c28233 0x63e00f805704ba 0x63c45d89530229 0x16ac40581191046) (w 0x45606d88530a02 0x73c45d82950551 0x6dc137822d003e 0x21c06d81150366)) (q (w 0x17ec0b688530a02 0x21ec31188731016 0x208a08cc6130032 0x3bc458805500f6) (w 0x202c0b6811901d6 0xa944e0407b8032 0x1e020c7c9930233 0x18e409781f3883e))))) (q (q (q (q (w 0x22ec1168185004a 0x273211ac80b01ba 0x7ce05380b703e6 0x17ec0c7823501d1) (w 0xeec4d685c0831f 0x3f43c0841f046b 0x63c0708881014a 0xb2c276874103e6)) (q (w 0xa3c429879b0a02 0x20d42b78571075e 0xfc245848f119a 0x5b423a807b07d6) (w 0x21cc40585fb10d6 0x6443d85ab0c46 0x135c429407b8c26 0x64439807b05a7))) (q (q (w 0x234c444407b8c46 0x1166224830588b6 0x164c26285790be1 0x27e41a282d6890f) (w 0x13b4519882289db 0x7bc243885f09ca 0x21ec44582b10416 0x202c137899308b2)) (q (w 0x1e0420f84588c87 0x87407a809c88b3 0x1a54382862b0002 0xb3c03784470646) (w 0x196c32483c305a2 0x1bdc1ff86f90d4a 0xdc41c7853f085a 0x14642f684950926)))) (q (q (q (w 0x13b204ec281075e 0x1604117438f89ca 0x164c26244478ada 0x130204ec09d071e) (w 0x13ac519885f0b26 0x135c04e438f9046 0x21cc2808447071e 0x222c0e38211039e)) (q (w 0x214c32182ad0566 0x202440588690b7a 0x1d043c0841f0f8a 0x29c22c887b0c3a) (w 0x222c2988486813b 0x20d2243c26f1326 0x22ec3cd8953013a 0x22c40168043008a))) (q (q (w 0x3bc06080b91016 0x1160b6895501e2 0x1314158854d09d5 0x9bc32888c50982) (w 0x8b40c588c4813b 0x17f443944e5855a 0xac450d820b10f6 0x13941378993118a)) (q (w 0x13b6002800301b2 0x217c43d85310bdd 0x222416f84310892 0x1a8438886ad117a) (w 0x264c3c0841f0776 0x8b229fc3af04e2 0x14fc15984b98972 0xb2c40588bb0f36)))))) (q (q (q (q (q (w 0x21ca315c0c110a6 0x24ec10587410dae 0x9bc4c988c50562 0xc27680d909ca) (w 0x5b406e862b000a 0xb2c26c83eb106a 0x37623a88cd10a6 0x21cc272c3830625)) (q (w 0x17bc3a0852b009e 0x10c4224887b0c3a 0x324519888910be 0x21ec2fe86d689db) (w 0x22fc149874110e6 0x1ab4276879b0cae 0x1a8420f87110d16 0x8ac3308781055a))) (q (q (w 0x37407480a7016e 0xebc42984d90596 0x233441a85690ad6 0x11d402283eb007e) (w 0x6403d886b02da 0x1c1405489b0808b 0xc8c4ee8695023e 0x142c284807100da)) (q (w 0x191432985c70112 0xffc34687070e26 0xdc41ca842d061a 0xb641ed84950926) (w 0xb2c20f814b0b7a 0x15b42c082328113 0x2242cb84c481bb 0x21ec4db85ab09d2)))) (q (q (q (w 0xac40ca888b03f2 0x202443485bd0416 0x78c3c088530f8a 0x7bc15840899046) (w 0x165422a888b0bee 0x4562fe8114823f 0x47c43d808910e6 0x12c0b680d30f36)) (q (w 0x264c137827104ba 0x17d420281088113 0x21ec22e8493028a 0x7bc0f68873022a) (w 0x36446282b10416 0x208c26c80dd0112 0x8402b80590e82 0x36c0b68005002e))) (q (q (w 0x9941388853006e 0x145a044c99304de 0x10162aa8497069e 0x10141d0839b00b9) (w 0x117610582b103f2 0xac4249c1ef0be1 0x135c08a887b1116 0x15a42b5845d10e6)) (q (w 0x540c682210466 0x5b413789930112 0xdc06d880b0b7a 0x7c25c408990a6) (w 0x5b404481158566 0x17f445c408981b6 0x18c400044b98512 0x1ec435808889db))))) (q (q (q (q (w 0xf7a044c0450032 0x282c22d444d889a 0xe5419b844d106a 0x113640583710716) (w 0x82c15881f90aa9 0x11cc2b489228c57 0x8440e2888b143e 0x264c15682b3117e)) (q (w 0x10b4192834f0c56 0x113424a84970806 0x1aa216c8530596 0x28ca226c5ab0bfa) (w 0x121c41a885f0192 0x47e1378993023e 0xe3a243c45507bd 0x111c24388350192))) (q (q (w 0xab4159888b039e 0x21ec492879b023e 0x21cc2808383089a 0x16f442984d9085a) (w 0xd44118781083e 0x1d0444780390076 0x29c05b80b11162 0x224075842502d6)) (q (w 0x202c03d886b02da 0x226022804b0032 0x2743cd80c90a7d 0x217c16c88530596) (w 0x24cc1dd409d85be 0x1e04187841f0d1e 0xb2c1d78271013a 0x214c26c811510a6)))) (q (q (q (w 0x20d42b4856b0ada 0xfd401f88cd01ce 0x114025808907d6 0x64435816d08ea) (w 0x13c189401980f6 0x97414082ac807f 0x644608066808b 0x21dc10387448033)) (q (w 0x1ee409888100cf 0x19d436d89270489 0xb6418686910d96 0xdc441184c50596) (w 0x26dc202805909d2 0x214c4c981f908ba 0x15a42b6858910d6 0xa04159826f04e6))) (q (q (w 0x5b415881950182 0x1a241864089806e 0x131433682d90e36 0x13a41b882cb048a) (w 0x208c2bb821910a6 0x28dc4db840501ba 0x21ac0fc802100b2 0x33c4898295125a)) (q (w 0x654060828101a6 0x117204ec0f1006e 0x264c46280d9000a 0x37601b826f04e6) (w 0xa542d085771475 0x3740df880310d6 0x99413982b1013a 0x5b407882b304de))))))) (q (q (q (q (q (q (w 0x222c4a6886a813b 0xac4044809d01bb 0x5b407882b304de 0x15c4a988348113) (w 0x21ec3cd87410972 0x222c462841f040e 0x21ac405878110e6 0x81c3a0409d8b12)) (q (w 0x24b4439805701cf 0x45601b80cf1226 0x17f420f88b90f35 0x21cc43d8835118a) (w 0x47e140886b0f02 0x20cc0d783af1321 0x12bc2b18244832b 0x1a0438386770dc2))) (q (q (w 0x17f42ee87250e3e 0x6562d581950a36 0x6be28d85fd14a1 0xebc186c2df1321) (w 0x111e41c8827071f 0x15dc51b818d0465 0x27408a811f0b42 0xacc12e827104de)) (q (w 0x6b40d080890562 0x3c40ff81ab034a 0x27406e801902da 0x6940d580f10112) (w 0x97415881a1035a 0x5b4159826f04e2 0x20d2044c01903fe 0x254c43d879b08b2)))) (q (q (q (w 0x21ac405888b118a 0x1b7c257409d8182 0x142436a8a2b0e22 0x80c1258387094e) (w 0x1cd420f82cb0932 0x1fbc41788151056 0x7fc3c887750f56 0x1fac09040dd8b56)) (q (w 0x3741d7830d022b 0xac414082b304ba 0x138c29b81ff02da 0xe8419b83ff023f) (w 0x101400783950716 0x264c46281f901b2 0x9bc13882730562 0x3040ff816d0566))) (q (q (w 0x28ec14a424b8b4e 0x111a1c3c1bf1006 0xac414084e30496 0x169c06081ff02da) (w 0x484419424b8b1a 0x293c41543a1900a 0xc0c1d085fd11fe 0x24a0cac16d032a)) (q (w 0x6540338447073a 0x264c05d81f70496 0x16842c683870b1e 0x8ac04e85a71226) (w 0x2e405880db044a 0x6940608089014e 0x9c412e81a1035a 0xa04159826f04ca))))) (q (q (q (q (w 0x640ff816d0562 0xec216882280cf 0x1e04496888f083e 0x9c4139886b1016) (w 0x2c4053842501de 0x280a044c16d01d6 0x37408a80c905be 0xa04159825d023e)) (q (w 0x14dc0ff816d0562 0x112c3cf409d89c6 0xe2c19b83ff013a 0x10140078051072a) (w 0x264c46281f908ba 0x9bc13882730562 0x169c4898537014e 0xacc11585a10b1a))) (q (q (w 0x26e204ec1ff02da 0x155420f82df0596 0x1df4418863f109e 0x2ec04e84f909ee) (w 0x2242d38913140a 0x6b40d281ab0a6e 0x109407782710342 0x19c075822b014e)) (q (w 0x640ff816d0566 0x21cc0b580e68113 0x81c398409d9016 0xc0c447805b0742) (w 0x1e6203dc58d00f6 0x1ec27340db8192 0x244c2d0858f0176 0x8ac044809d0b4e)))) (q (q (q (w 0x19c07580ef0162 0x640ff816d0566 0x45416f88d080cf 0x12ca03dc53709c6) (w 0x146c5258a4105be 0x2184064807b10ea 0x163c43e879d048e 0x168444588c5106e)) (q (w 0x230443685a71226 0x9bc140806710f2 0x5b415982b104e6 0x640d081ad03fe) (w 0x20d4147879a80cf 0x21c44080cf019a 0x1d0440588530a02 0x21cc04e887b040e))) (q (q (w 0x186c311861310f2 0x5b403385fb0c42 0x32412a40678032 0x9c413788c50f36) (w 0x21ac15982b104e6 0x9c4096407b875e 0x107c0c787811102 0x21ac280863903e6)) (q (w 0x51a043c5fb1016 0x1cc049408980ee 0x1d040438852813b 0x176410385ab0f36) (w 0x123c43c887310f6 0x186c31186130916 0x20d41d7807b0bf6 0x19c1fb83eb119a)))))) (q (q (q (q (q (w 0x6940ff816d08ea 0x107c2e240198032 0xeec088813880cf 0x1c1c34f86590782) (w 0xf2c35586af0e36 0xc4203dc3af0596 0xe0c28d854308a6 0x37624c84ae810f)) (q (w 0x362073c9e50465 0x288a088c0050006 0x14642fc411584ba 0xb7c24c84b0823f) (w 0x1c9c1038762825b 0x146c16f8a1c82d7 0x65631485f0831f 0x7ce3a1820710e9))) (q (q (w 0x8961cd84df063d 0x8ae0af88c50561 0x28143ae82270eb5 0xa3c3b44247875e) (w 0x91c0b587630c3a 0x1d9c23a85a1119a 0x8ac3a480c904e6 0x1d5c0ff876104de)) (q (w 0x92e2c486211226 0xb7c09689e31499 0x95627187550eb6 0x9542d3838f1199) (w 0xa240d7876304ab 0x16342c787690eba 0x8ac3a480c90496 0x11d4139826f0ece)))) (q (q (q (w 0x244c3ab876103fe 0x2332125c5890c42 0x1d5c23a85a1048e 0x9543b442479226) (w 0x28143ae82470b1a 0x5bc3a4816b0192 0xaac159828102be 0x7fc23a87570496)) (q (w 0x1d942c486211226 0x1b640d281ad0342 0x1c1c37040198032 0x48447f87b482df) (w 0xfdc31085a70f4a 0x1ed2090c58d0f9e 0x1a8438886df025a 0x2ec20f812108b6))) (q (q (w 0x1eb42c787cb0eda 0x9741398271014e 0x244c2d081ad0342 0x18840b3822f0466) (w 0x6043e3858907ee 0x643a6801902fa 0x9dc13481c48033 0x81c1c186b68177)) (q (w 0x91e02789be8243 0x92e3ea82df0b49 0x9562d585fd0471 0x1f72134c6810cb9) (w 0x169c22784e30496 0x92e00c87e50c42 0x2fc04981f70175 0xac4270805b073a))))) (q (q (q (q (w 0xfdc31085a70566 0x1f74064818e817f 0x222c2c7878b0fd2 0x161c13b85a10456) (w 0x1f6a0c7c6210fc2 0x9742fe85ab0472 0xc041dd42398566 0x1f6c4de841f0a02)) (q (w 0x1fa444582750ede 0x1f540c787e70472 0x6943f083af017e 0x18840ff82b30562) (w 0x92c3f182070e5e 0x250c0d581ad0342 0x1f940b383f708ea 0x30c3ea418f8032))) (q (q (w 0x169c22784e30fba 0x30e1fb80190c42 0x11541ee84b50bdd 0x1f5427382550fd2) (w 0x1f8c103872f017e 0x15bc48587db0186 0x1f5c50985910ad6 0xacc2d3825d031e)) (q (w 0x7fc0d281ad0c42 0x11d43f081671286 0x1d3c00c87e507ee 0x6600c87a30032) (w 0x18a205fc2f70449 0x30e2fb85f30a5e 0x59e13782110565 0x15942be84f70b99)))) (q (q (q (w 0x63e13982ad0462 0x6b62fa85730bed 0x89641282cb10a9 0x63206cc22101b1) (w 0x8e60be802503ae 0x65a0ccc17f0331 0x13e4299419782fe 0x95615f82fe8497)) (q (w 0xbf2147c2c30939 0xaf416b42fd857e 0xbfe27c853485af 0x144a180c4f70a29) (w 0x13dc28b438389ee 0x6360be818c870f 0xf5a16ac2bd05a9 0x13e4514438b82fa))) (q (q (w 0xe5605b85d2871f 0xba21cdc4ef0a19 0xadc17642e9856e 0xbae15b82ea85db) (w 0x126a1cec4f10a51 0x132c09643a189e6 0xf5e13e8998825b 0x287a1ffc5ff131d)) (q (w 0x57432b41c18382 0x10b62648a34880b 0x28aa223c4c911fd 0x574333444b89e2) (w 0x21e2678086889f 0x19e2229c61b0d65 0x162c33244558b16 0xd5e268835688b3)))))))) (q (q (q (q (q (q (w 0x6c2000c62f0001 0x19ac0e641b18cc6 0x11763498322839b 0xc8a243c6970645) (w 0x1a6c1a143238d32 0xd7e34e835e8687 0x100224ac6b90801 0x1aec200449b8d7a)) (q (w 0x127636783a08803 0x159a1d0c6d10741 0x1bfc2b3450d8dfa 0x145638185668a27) (w 0x7321afc71b06bd 0x1c4424a41cd8e22 0x1436388850c892b 0xd0a289c7070a25))) (q (q (w 0x1b2c24d43438d96 0x145e34086548937 0x6c2294c6810c8d 0x1c2c22e41b18e12) (w 0x14ce382864c88bb 0x127229ac7050d09 0x1afc327449d8e0a 0x635f80008a7f)) (q (w 0x1902243c6bf090d 0x19fc32f45658cfe 0x169640180148acf 0x52196c32d0029) (w 0xaf400a42c18582 0x174e4008014857b 0x5215fc2bf0029 0xc9c00a42c38586)))) (q (q (q (w 0xcce1998014864f 0x522fac7f90029 0x203c00a45f78fda 0x18ae40980148c3b) (w 0x52317c8070029 0x1ff400a46318fe2 0x190e3a980148c83 0x52322c7f50029)) (q (w 0x1cc400a46478fa6 0x563b880148c93 0xcda009c013066d 0x3c19b40098012) (w 0xcde3df85a4801f 0x174a147c183051d 0x60c16145a58f7a 0xe860bd83a08587))) (q (q (w 0x17d224ec17b0939 0x1ea42fb45d38f6a 0x17de3e5861c8beb 0x18ba30ec7cf0c55) (w 0x1eb4318462b8f86 0x18c63dc86408c5f 0x1912320c74d0c85 0x1e8c32346438f62)) (q (w 0x191e39686488c8b 0xf5a00ac76d0029 0x132c11343d78b16 0x2fe02a80be844f) (w 0x8cc07380210319 0x3c009892c8c93 0x173a326c86b0012 0x1702327c30103ba))))) (q (q (q (q (w 0x227409c80f70226 0x28e4392871d04d2 0x14042d584490512 0x1f8c28d87dc8227) (w 0x193e32785ca8ca3 0x1c409c83bd0275 0xa4415843bd8276 0x19561b880948ca7)) (q (w 0x195e0f581f70119 0x87c32cc027045d 0x7ac0e281c18382 0x63c15982ad07ae) (w 0x8b411c812e8cb7 0x12942ad85c08cbb 0x25da32fc891113a 0xc4a1d9c3b30762))) (q (q (w 0x2714189466386fe 0x8b40c284a68ccb 0xf141dd80a70ac2 0x19ae0ec83008ccf) (w 0x19b647688910ccd 0x8bc335c34f0cd5 0x15cc2bb85cd0b9e 0x173c0e985b68cef)) (q (w 0x16d42f945b78ba2 0x9cc2c5865a8cf3 0x9c0ec818c8cff 0x173c2be822f0462) (w 0x70411840278ba2 0x8240e241c1843e 0x64c2574681841e 0x2522342c4990a36)))) (q (q (q (w 0xdec191468d886a 0x140c29d468f86ea 0x1a462bd83e28a07 0x17ba349c19301b9) (w 0x1d0234ac5190862 0x1a5e3e3886b0d02 0xc0234cc5950cf1 0x22341df469b869e)) (q (w 0x1b0c36088ed1166 0x117c326469d88fe 0x268c34c836d0d43 0x73c0c646a38b2a) (w 0xa2421f85e08d4f 0x1abe1a785ce8d57 0x1a8e2da88fb0d46 0xc4a359c2ef1129))) (q (q (w 0x182433c46b78596 0x276029809c8d73 0x126435dc51b0959 0x5ec25287b28d7b) (w 0x140425146bf82ea 0xaec3fb880d0d97 0x19f413146cf856a 0x140420a865e84c7)) (q (w 0x1b4620a85c08cfb 0x171236ac4f50b81 0xeea36bc25f0b5e 0x23ea36cc2b9056a) (w 0x13bc36a46dd8c12 0x1424167898c8dab 0x1b8e24c84a28dc3 0x1bd627a84f10bb5)))))) (q (q (q (q (q (w 0xaf21a0c3410945 0x143c0c642bd8056 0x4c00785d28def 0x1f2c50c46f98012) (w 0x5f415e46fd84e6 0xcec19f898c857b 0x1bfe2d985dc8677 0x162c13e850f11f5)) (q (w 0x1c0e0e081c484fb 0xe6a382c013057d 0xe72375c4870dd6 0x181c13e47078dde) (w 0x24007862e8c0f 0xc4a384c8310026 0x1212241c48312da 0x25ec381470b92de))) (q (q (w 0x1c3e33885e08e07 0x1c46308888b0185 0x844105888b0329 0x255c25141958c22) (w 0x1c6e143894a8e33 0x1932396c41508fd 0x702398c3890722 0x12842e0425184a2)) (q (w 0x143c2e644a18776 0x26723a9c1c512f6 0x18ec37347718b56 0x10f421a84868dcf) (w 0x10f421a89d48f7b 0x1fb630288fa8fa7 0x26323f8c4db13a5 0x1fb42e784ff081e)))) (q (q (q (w 0x7e44c947f58b6a 0x574202844f1276 0x84410581c4889f 0x1fe61c084828423) (w 0x1ff627e85ef10e1 0x20060c0817d045d 0x222a3fec4f90ff9 0x15f4119427d84fa)) (q (w 0x201e09380bc9007 0x1732405c5a90be1 0x11f2407c57d0cd6 0x14044c648138d86) (w 0x9c41164881882a 0x229e44884a2911f 0x207c3c7844f0e65 0x85415948b18f52))) (q (q (w 0x1db413888009177 0xbbc17a87048edb 0x15144ec848085eb 0xd1416b831c8e0b) (w 0x12f40fa8994863b 0x23bc1e248bd8982 0xa3e27d828e91a3 0xefa47fc25d0b91)) (q (w 0x8c2485c47f11de 0x7e412546598cb2 0x1a6634c8971121b 0x14f2357c6af0fd9) (w 0x18d425280dd0336 0x248e1db82c081bb 0x238623f88e10bb5 0x176a492c3710901))))) (q (q (q (w 0x14bc2f849278b56 0x196437b822e9257 0x1bde2b985770b9a 0x128a499c4150c71) (w 0xba2164c2c90a12 0xd5425640338066 0xc243f5435586b2 0x2421acc2b7056a)) (q (w 0x12fa4a1c093003a 0x16342ea84bd05e2 0x12d41b4825485e3 0x16441f885a086d3) (w 0x10bc194842a9293 0x138c30f85a68857 0x24c00e8068885f 0x16ac2ba494f8122))) (q (q (w 0x1c724a9c5fd0a36 0x16ac1dc495d8a1a 0x25321dcc51b0bfa 0x17f4089460d8c1a) (w 0x16ac25d41138192 0x3c225dc5010bfa 0x28524afc0590172 0x2586309888b04de)) (q (w 0x186c0c7c58b031d 0x25be39185e092cf 0x21a4b9c6350a85 0xec12a408785be) (w 0x12ef 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(12,225),(15,103366240837765),(19,9445872510600199241909),(25,12027664488512367419431),(31,12101532530700077006865),(34,140748226289725),(51,14020102025499227160605),(53,2596457951153642108186761668198448),(55,3189150858733221330172583010611119795462086660),(61,2048756128993034444804070723264534),(67,2596462900193347126100833872257032),(68,67102393539577835217404049),(78,62871559003799854343397511),(80,837758051981418645),(93,1139539361270186146),(95,72846304040972138493190279),(97,633902378211998707192077582498),(108,7896021713497137275014),(109,1080950779504418839),(110,578539513939261528579314180530980699021410),(115,1098977826827509908),(123,114852675792889672457035836),(136,117658348609669),(137,314474553079768619037713752093),(138,99515734925349),(140,636364051308962899783836639368),(143,9408965512753543889007),(144,314474553079809160784370016273),(145,1153058410315055228),(146,9076870067985174544455),(148,7969898751339095335045),(150,13208332683068834390054),(153,1531322835191537684),(155,1612345848116297798),(179,1153054007906115744),(181,131951597060145),(183,3449191),(198,11544076420),(199,9445872475961690423444),(202,77078097884015242771832994),(203,15436464295),(204,15436406918),(214,1153061708313116862),(215,314474553079782138636379930655),(216,14352044302795457003554),(224,134153036587189),(230,126034501461787381667758092),(234,309521885896220999690804895773),(240,16643596357),(249,1135039057157390385),(264,1085496165540438178),(274,138551887888453),(275,31133566489237843035324438),(277,77379886544969447977009311),(278,103366241058964),(282,38690238463185095320289348),(284,1351821),(291,12101573076290862891025),(293,1080995317645164718),(296,138005085380789),(298,1035941177416278150),(299,1121523314164293729),(300,9187586568371679338649),(305,1747430194417074204),(307,1053946228331790493),(308,3547423),(309,8633927506343123763357),(317,15385161086951720779836),(318,633902378470253130821148254370),(327,1884387),(350,108312969494662),(351,896305396087570564),(352,950348591616016516),(353,124804368744580),(354,12581165904211053658180),(356,107599010100150317097787465),(361,16643924073),(362,13423386789),(363,13691822212),(372,12027664488512367419398),(373,12027736546106405347334),(374,12027736550504854511622),(376,9408961004756541432034),(378,579421832775745762476176982148),(380,1157564758922084448),(382,963883583378350214),(383,1144046262788145326),(384,131957301805228),(386,423388948346355732),(389,27808245658989524815085576),(390,257522661221316978011508359190),(398,8560262138234951237764),(401,15053020595190753755202),(403,923326993851793540),(406,932334193106534532),(409,986377388634980484),(411,129202415255684),(413,15385052987366524461133),(416,107598235323386772811522116),(417,129661279064764051601522700),(418,8560262140434176327816),(426,13208337187768711651407),(427,21104030014092485154287791127778426914),(428,1477290635920277571),(431,124825649582289029129879566),(436,1076488417469587590),(449,138554573168812),(451,138554371571884),(453,1053947328648847525),(455,1144046262788087982),(458,1098977826827378841),(459,74357498236005665354096775),(461,13429734148748914294828),(462,13503521126143398363182),(464,1837524729771876418),(473,262468376417292007190525165572),(476,314474553079800153585719427120),(478,26125523834744210752942738446213621525698821931025),(488,3481957),(489,38386604875566957466009631),(491,1153060604975915181),(495,999917878962077846),(498,3121521),(511,4686035998008136040479),(512,126941712488478997090025498),(514,9445786911417061073041),(521,1531277205123473476),(529,2576138397908276708165766120521750),(530,972865490711134341),(533,138553499295900),(534,38388006967746293204910118),(535,136905372664009),(545,1153058409979633880),(547,38388006967746293205008422),(549,2576140873485644109582156943425570),(550,314474553079800153584981114928),(551,9445786907568770375825),(552,846776246755106969),(553,626473226745220433961167823036),(554,102768140539723291105574980),(556,7221171720671603667255883295662148),(557,186923151450132),(558,14499618272979467206722),(577,2596405950115504647231148992495624),(579,14942340130748496445506),(585,77380661420849018577494191),(586,126035018123768025208995866),(589,129661795582611912733114394),(590,1787985133870800962),(592,7708157487304587282870333550067794),(603,9445818464106941358256),(604,38388006967740244951531551),(605,314474553079809160784839688240),(626,99136086640974748669059080),(630,15089733908562725355524),(641,911162558709727164258098741325),(646,1878068121400131634),(649,1896082519909613618),(650,1927607717301207090),(651,3547421),(660,3547409),(665,3252501),(666,3252551),(671,3318043),(687,75564874335441879278280861),(690,3350797),(691,3350817),(698,2596457951153642117196160751599696),(722,80273342496875),(723,140754200363224),(731,5192923329947815094563755007525026),(744,1153060608667254972),(745,80273342496868),(748,576530579681107999),(762,900800198816596040),(763,1134987379439861884),(771,1148557009375109293),(774,1148554810553540824),(782,1143994578694602878),(787,14351864145614343290884),(788,1148555905367113890),(789,1080944183911415920),(790,14647012050793696116740),(791,963850593599782998),(792,1035908187637710950),(793,1153025969956905120),(794,3481969),(795,13208364209916567248966),(796,38690238422648850383183908),(797,3547447),(798,1153058410315186357),(799,1121525515468800072),(800,83572682702980),(801,1008886589873487968),(802,98965845491844),(803,657604719426961424),(804,1098977826827305097),(806,136354073264332),(807,77380587633871627583455436),(808,1080990366486749295),(809,1153061704151982240),(810,6493974569610130817105),(811,7047444454062500708488),(812,1098981675319574661),(813,633901773675270379692958695584),(814,8117414168678689382548),(815,1032480683002407281767987511332),(816,102767845067539694981455954),(817,99136086640987943144554504),(818,2596405950115430860254854154289160),(819,881516073602648979636755333188),(820,15089914065743839068194),(821,131957301944485),(822,126037453485805520191979588),(824,3137895),(825,77380587606836832189718676),(827,77380587620360828701081781),(828,9445881522749001416894),(829,3137877),(830,1032480683002429799766124404772),(831,9445872505100023644320),(832,1053944579265675409),(834,13208440776058102145125),(838,14093889002891899527230),(839,123314603042287727034376258),(840,9261373529272213880982),(841,1612349146718330981),(842,9445881521099733065823),(843,136351925542928),(844,5192928284428498142170624588177614),(845,131957301944492),(846,316951037030921854096794451988),(848,9408956492909435797708),(849,633902378470284661517708673212),(851,11879620740),(853,14093889002892771991583),(855,633902378470293671467688763580),(857,9408812373322977894601),(859,12101532542245418901512),(860,1148557009710989502),(861,108203546837467972772839494),(862,108203546837467972772864070),(863,195720318353443),(868,3514721),(869,107599010140684363213062212),(871,1603420013393150019),(872,14020102025499227553889),(874,1711438235534450780),(875,14020102025497213886493),(876,22817767491),(878,1148557009576886460),(880,15385147564608570753101),(881,13134568226422474448964),(883,2941239),(885,2271899778577775274351287710793772),(886,2271904730338006202848682145497134),(890,1720445434923409502),(891,77380587620360828768190645),(892,1053962173398220900),(893,1909577924890738758),(894,103915996954748),(895,14093889002892771704891),(896,4219236426773901261026380756336772),(897,76473561155675095846715554),(898,21269940112270350741262677988163846176),(899,15053047628335000698926),(900,981902380337037398),(901,2596405950115430860254854288506888),(903,13245338775502132592702),(904,77078097884013042943230114),(908,14056905430107817787460),(909,122106193731488467881656354),(918,12987084357369814827040),(920,1117025213370474697),(937,42540427933790804815610302520303665314),(950,134152566628380),(952,316951038063953034124936577056),(964,689133764974657566),(966,1153060604640207001),(990,122408425186410819356295234),(1001,119688342092277903713206338),(1014,9408979025203170214076),(1016,16106987593),(1018,69291202208573168483951569384803967044),(1020,2596405950115504615703200405790728),(1022,1153056760309465214),(1024,134153036538019),(1025,1130537659036631188),(1027,8154186043692512592004),(1029,9445881518900173586555),(1031,633901773675297419433134678181),(1033,15348127970173423058976),(1087,12618036868861838114889),(1088,126035128889807458127323204),(1089,99517413433477),(1090,14093889002893778599998),(1091,14093889002893778599967),(1092,188022797295638),(1093,1148546560659128482),(1094,14093889002891698135102),(1095,99516809453716),(1096,3416421),(1097,2941269),(1098,9408812373322977894598),(1099,3383639),(1100,136347831378029),(1101,1720444885033295903),(1102,3416445),(1103,14056995498251470372896),(1104,316950433490412303613394911312),(1105,316950433490412303613394911264),(1106,316950433490380778416003194912),(1107,15385071003414905503812),(1108,115457138711704186299146302),(1109,1153061708313116883),(1110,9408839395470833500310),(1111,9408812373322977501337),(1112,9445633785175398924304),(1113,3383679),(1114,3137917),(1115,316951038064065624115620855868),(1116,316951038063930512276495761439),(1117,1153054008375771281),(1118,9076843046387410583686),(1119,77380144839925472955728031),(1120,16443154556),(1121,141303955292256),(1122,1053947327709200543),(1123,972864940955320456),(1124,1121515614495309896),(1125,119307280056392),(1126,14563409992),(1127,1148557009576755388),(1128,194069976875028),(1129,2810197),(1130,77380440032882039328735304),(1131,141303955308668),(1132,3449175),(1133,88520954478622),(1134,140204712886453),(1135,2892119),(1136,316951037953331118127237005344),(1137,1860053722890649650),(1138,64987179143083960426365063),(1139,17248010364),(1140,2941271),(1141,13134550210373355077668),(1142,3416405),(1143,2892117),(1144,15200554017583746646048),(1145,12654903335411828523040),(1146,316941969976585269989035524128),(1147,74357461274957479163797654),(1148,3449173),(1149,9445881522748867313852),(1150,8191327264457543041159),(1151,14020376746725965922396),(1152,1112523260997050516),(1153,119309092462664),(1154,136905774579798),(1155,115759370103550851135701040),(1156,3023207),(1157,38689205319407381254504468),(1158,1080995317645164735),(1159,2150158270771006118241827568320546),(1160,9408924976506190790818),(1161,1153058410180911319),(1162,9445831962809047105608),(1163,2072821),(1164,16443310152),(1165,1098981675319402643),(1166,7933005284632488460420),(1167,1153060609606779061),(1168,1153061704151851161),(1169,968389929234120836),(1170,106393183441624262893076512),(1171,14093889002893778731102),(1172,2596462903819903255551481781420063),(1173,77380661420849022000152751),(1174,136349240836228),(1175,119310501748822),(1176,119307279974472),(1177,38690238422648850718728228),(1178,2924885),(1179,31435797993681095894532116),(1180,38689205310393583990472724),(1181,77379886387346209127006353),(1182,3514709),(1183,1148557009912496360),(1184,138548666441821),(1185,7674638256168252850309),(1186,3383655),(1187,2941285),(1188,1153058410180829337),(1189,14905446625006743552034),(1190,1153061709051494616),(1191,515044718053547161499015979150),(1192,1531292598621413396),(1193,314474553079800153585719410768),(1194,972877035851686024),(1195,3121509),(1196,871548476862227120910103715857),(1197,7969898751338826875025),(1198,1724945734069534770),(1199,7969898762884168753285),(1200,631420150497886516220074918036),(1201,9371954918370892693659),(1202,5152286701149998147341654684778638),(1203,9335065910729866739860),(1204,1724930340168548422),(1205,3449161),(1206,2892105),(1207,15790989457674050715710),(1208,9445881522749001547998),(1209,128453091209504457470115888),(1210,83572547985417),(1211,1035941177416278153),(1213,9335106447525834768546),(1214,15385161086953734242364),(1215,13023977845518911635516),(1216,316950433490362761267774980128),(1217,13134635782615975370788),(1218,12618144956902162448454),(1219,3514711),(1220,2793801),(1221,13023977846618423279678),(1222,15385071003414905454660),(1225,1053946228801650850),(1226,11678310534),(1227,77380661348759536823173265),(1230,316950433490362762368091914272),(1231,316951037030912844150103130144),(1233,9445881522749001547966),(1234,3514697),(1235,9445786904819991306397),(1236,1531279404817858633),(1237,12987449150588899262496),(1238,3121493),(1239,38690238463185095320174612),(1241,4685909894469454970900),(1242,140750106255527),(1245,1080973870121197640),(1246,13423247429),(1249,115457138711704186299146334),(1251,99136086640987943144570948),(1252,14610298719827390726178),(1253,38388006967734745581199380),(1254,38690238463185095320289300),(1255,15200693646215699202068),(1256,13134635782615975370820),(1258,14610298737421724516418),(1259,1531292598285869076),(1260,3023201),(1261,2596428236361126799469441429405728),(1262,17613853160286055090968586459025743899),(1263,12101573074642065236038),(1264,2924873),(1265,3481959),(1267,3481929),(1268,900799097895395409),(1269,1540300898059345990),(1270,1134992876326625373),(1272,9076770979996205047831),(1274,62870046267194771252543621),(1275,114852675792889672457035868),(1277,12655042948649678766160),(1278,1121531562716496053),(1283,77077839598069161934553250),(1284,9445813961054250860688),(1285,12581147876616525348872),(1286,136905574064343),(1287,136904298913973),(1302,9187586568371612352713),(1303,2596428236965737314760591606677542),(1304,7969745628951496278151),(1305,3800443658183540654100),(1307,73752444805181622010978437),(1315,1153054008510111904),(1321,3449189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755177,get4 s2755177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25321cbc039072d 0x8f4258494d8c1e 0x25141e483cf0ac2 0x237c1e5423d912e) (w 0x152436e43cf88fe 0x268c29780bb0556 0x237e4be871c8a93 0x3c24bcc6091345)) (q (w 0x185c2d0497d80ae 0x180c33e498f8b0e 0x26461c285448cfb 0x55c4ccc0d101dd) (w 0xb74256499b80a2 0x276424249a18a3a 0x222c15649a38a86 0x35407749b182ce))) (q (q (w 0x32444449b780a2 0x1bde37b86769373 0x26fe075803701e1 0xac07882a70459) (w 0x1a5425649c18046 0x172234ac2df10fe 0x39c0c6489f913e 0x16cc48740e78466)) (q (w 0x17842ef835b0a46 0x271644b88b30792 0x95e25e8257097d 0x21fc28d898712dd) (w 0x21fc46989a892df 0x156c18384b093a7 0x278c36085c508f6 0x1ac444b889d04f6)))) (q (q (q (w 0x10541d7887f0d5a 0x9f42a4430785be 0x11fe4c5847e93b3 0x12b24c5c5210bb5) (w 0x126436549e591d2 0x6b40f782668d97 0x269c0aa8293055a 0x269e1f68a2c82ab)) (q (w 0xaa249bc2cb126d 0x17ca4f7c15d0d02 0x61432f49f38c1e 0x27fe33885dc93f3) (w 0xf12500c2c50781 0x13242524a038596 0x94c1c54a058932 0x1b62508c2b3055a))) (q (q (w 0x88415e46d9882a 0x1fea15ec22d0462 0xdfc40284dd026e 0xad415b84c70612) (w 0x284e4f189e70576 0x203250ac6a50db1 0x14bc0d64a178c2e 0x10ec0a683ce9433)) (q (w 0x9c40844a1b8192 0x165c1f1424f849e 0x287e0ac80ea943b 0x4da47bc59711ed) (w 0x8b2510c2bb056e 0x13843fd4a119422 0xf841b383e29447 0xfdc0b680ea86cf))))) (q (q (q (q (w 0x16762c7859c944b 0x1fec513c4d31441 0x28ae2c486589453 0x8c2516c3f10ea1) (w 0x27f43e84a358b12 0x28ee26b86ce9473 0x28f61fb86210b4d 0x288251fc5890fa1)) (q (w 0x138c40286cf128e 0x290e2fe88869483 0x271a522c1b70319 0x3a4e3c2b5056e) (w 0xf8c1ef8363076a 0x16441f6831f068a 0xf8a524c0390086 0x284c37d4a4b8086))) (q (q (w 0xae415b84e10fd6 0x1b6646986d88df7 0x135418489e10d9d 0x234e15a82b70fee) (w 0x278635889e3144d 0x16342f7890d0be5 0x289e2638a40921b 0x292520c8c50551)) (q (w 0x33c0588221076e 0xd8c1b281ac949b 0x165c17984c2949f 0x56e0ad84728987) (w 0x138c26e8a290fd5 0x288e5138a2288e7 0x20443fd84cf0d75 0xaec15b858d0b1e)))) (q (q (q (w 0x644e387f28d77 0x1fea4e3c9e7098e 0x271c3f584e11442 0x16824e3c4c713c6) (w 0x1bda510c59107da 0xfe4513c5a104e6 0x28a651187d10ea2 0x25c4298897b0fe9)) (q (w 0x224421888110d9e 0x1fbc34586fb130a 0x163c2d08a2d06b2 0x1e9415b87f709ce) (w 0x14dc15a82b90ffe 0xdfc4e386b1098e 0x643f98a290fd6 0xfe42d346cf8fa2))) (q (q (w 0x1b3c3d2c7510df7 0x251435d859e8feb 0xdfc26d83590d12 0x643f987f50fd6) (w 0xf4451d46898d9e 0x285434485870fee 0x643f98587101a 0x1b641e446898d12)) (q (w 0x1fcc21c82b9056e 0x203430788110032 0x1faa35dc6890c2e 0x28e2367c5bd11a6) (w 0x1b6635d87ef0b22 0x1aec3f786cf07da 0x1b3e2de86cf1446 0x1fac1f68a230db1)))))) (q (q (q (q (q (w 0x1fcc2de86cf06fe 0x1aee35d87ef0032 0x164445e8a490981 0x285a367c4e105e6) (w 0x1e92344c6890d76 0x1a2440284e30c3e 0x204421c887e8d77 0x16244a4894d0fde)) (q (w 0x11cc37289870fa2 0x187c2d384dd0ff6 0x201400c87f30572 0x1b6635d87eb0d12) (w 0x1a24402861f0b3d 0x11dc1ac47a5947e 0x1b9443f89a9134a 0x1fec3fb86a50d62))) (q (q (w 0x131c26e8a1308e6 0x643f982b90f4a 0x1aec3f58689100a 0xd6636c83f10fde) (w 0x20443fd89e11309 0x1fbc1ac858d0b1e 0xae415b86d907e2 0x1aec3f580190fe6)) (q (w 0xd8c18d43598ea2 0x11ce06a83df00aa 0x2022344ca4f0aa9 0xed41f0435986b2) (w 0x1b6602a80ee8d77 0x167a1c7c60f071d 0x23da30ac5870c2a 0xca423847518ade)))) (q (q (q (w 0x185626e86148f4b 0xf7c1f082fb1245 0x7bc17f47eb8b2e 0x12f62c984bc8fe7) (w 0x4b416f819f061d 0xa0c143890e833f 0x10542d588a28feb 0x16ac47047f78bfe)) (q (w 0x133c4d047fb882a 0x20162c48a208fff 0x203613c86190ba1 0x1902408c41504f5) (w 0x1d84004800f0026 0x94e12981089147 0x49e11681270565 0x63a0a1c2530285))) (q (q (w 0x16c1fd42538c2e 0x92a469c0e901d6 0x22221b7c1fb06de 0x11ea33ac675130e) (w 0x10e420a88e30d82 0x1e9c3d5837f075e 0x5ec0bc83f907e2 0xebc11348f78b56)) (q (w 0x25ee1f9860c844f 0x12c24d0c37f0e15 0x271e0bd817705be 0x129a306c3f70c19) (w 0x5d444889e18596 0x255c2e04a1382f6 0x1afe3d985010d7e 0x196a50ac56f0149))))) (q (q (q (q (w 0x5cc139861b02da 0x1f0232dc58b0f76 0x271c28d87a709c6 0x131c0bd8177095e) (w 0x288e2c18232942f 0x27aa32dc65b0e95 0xb7c4e386e5130e 0xfe43a54a2989a6)) (q (w 0x1edc51487a7145b 0x16442c787cd0f56 0x28a62d3859f0b1a 0xacc15683d71189) (w 0x9cc3dd817302b2 0x17c40f787029473 0x1f341eb85b50b1a 0x5cc14082890556))) (q (q (w 0x1e1c139858b0f76 0x9120b9c74b1472 0x32421d81730cea 0x5dc3a58a390f0e) (w 0x5ce32d87af02f2 0x1eac2c589490e95 0x1f1430b87c502e6 0x5de38784ae82e7)) (q (w 0x252232dc4150d7d 0x183c3a586758b12 0x1c0e1f8874a8d7f 0x1f342d585ff0cb5) (w 0x131c0b987c90d7e 0x168430f87c10b46 0x1afe2c885890e06 0x162435f8a0d0f5d)))) (q (q (q (w 0x5e41d7850c8d7f 0x28b44a6417982f6 0x1b4c4a28a170f9a 0x1f043d98501094a) (w 0x5d427084e30f6e 0x16240b987c902f6 0x1b4e26386bf0f56 0x1ecc4e38a130dbd)) (q (w 0x1afc3d584dd0f6e 0x1c0e36987a7098e 0x1bcc2a281ab0d6d 0x129436d8891134a) (w 0x131c0bd81750a02 0xdfc0b987c90c06 0x643d787030f82 0x5d63d986d30f4e))) (q (q (w 0x270a0bdc6031265 0x1f343db85ab0872 0x6ae301858d0b1e 0x183c3e685ab02f1) (w 0x5cc3e4871d1452 0x1ebc35f87ab0b12 0x176a0bcc1750032 0x18f235bc5ab0872)) (q (w 0x16ac32d46d38c1e 0x5e40d586d30f9a 0x180c0ba86bf0f56 0x643d781730f92) (w 0x168c47b874a82f3 0x1f2430181750b12 0x5ce00c87af02e6 0x5cc2c784d10f6d))))))) (q (q (q (q (q (q (w 0x1634369417382f2 0x5d40b987cd02f3 0x1f0430f8a2882e7 0x5d400c87af02e6) (w 0x105422d41738b12 0x6ae2c985f282eb 0x29020b9c1730f89 0x222c523445b82b2)) (q (w 0x196e4d881671326 0xc020b9c1730f41 0x1744097835103be 0x77e29780ba825f) (w 0xbc21a8c1d30601 0x1374295859f0ada 0xaec24e42f18c16 0xaee15d83a0893b))) (q (q (w 0xbc21d0c5870fd9 0xfd405f42f18b26 0x95e2c78256817f 0x27ca295c58f134d) (w 0x134434246bf8b1a 0x1af626486bc8d0b 0x1ada357c5b50d5d 0x15a433b46b78bfe)) (q (w 0x1a662ca86988cef 0x9a369c5690ded 0xa44e040278b16 0x196e308865a8053) (w 0x49a13ec61104f9 0x162c3a9412784e2 0x1c0e300896e8def 0x1522387c61113b1)))) (q (q (q (w 0xc941d445498c12 0x133434943a98756 0x1a4e30286ae8757 0xcea20ec41d0dc1) (w 0x10e4381433b867a 0x1abe2c5870e867b 0x1b86001800b100d 0x1272381c9750ea9)) (q (w 0x79c12489c90896 0x170444285db0396 0x143424a87230daa 0x22243568987113a) (w 0xd6410e80c50136 0x272204dc173075e 0x176c0e581e70492 0x1c8c36a85c1110a))) (q (q (w 0xf343568987113a 0x14cc31382e10196 0x8760b983590c96 0x22140e582490e35) (w 0x227439186d50b82 0x12760b986ad130e 0x1bd42e081cb1391 0x1434471871d0e1a)) (q (w 0x5cc11f8249050e 0x2b4087849a8a67 0x1c8c44e86d50646 0xaec29985df0e3a) (w 0x12741e482db05be 0x32c316800109da 0x8760b9821d06b2 0x121c200810f01f5))))) (q (q (q (q (w 0x6c4374839b0a42 0x176c0e58249050e 0x14fc36a85c1110a 0x236424e889d0e46) (w 0x87444486ad130e 0x17641d783590136 0x5cc16382cd0596 0x13b415d88e28137)) (q (w 0xb8416f80c5047e 0x22cc1e483cb110a 0x3ee0b98359112e 0x1a7c2e2809b077d) (w 0xb2c16680fb0e1a 0x14041ce409b875e 0x145433486ef0576 0x8fc12482870396))) (q (q (w 0x17042e282db05be 0xf2c44285db0dea 0x225c45987170792 0x26c1dd869f127a) (w 0xeea04dc173075e 0x3ee1d782cb1416 0x156c2b0849f0469 0x876449812c821f)) (q (w 0xf440cfc19f094d 0x1a7c352894513ce 0x8d624c83af1352 0x6aa11fc2df0959) (w 0x1be20d5c5b50c12 0xb7c1e642bb909e 0x16541da83e685b7 0x189c32580ac85c3)))) (q (q (q (w 0x2e44be40ad82e6 0x33c05880ea873b 0x10fc21d8838876b 0x1e4421c879e879b) (w 0x260c07b43cd879a 0x1cac0a8876a890f 0x5340a787288937 0x13e4503449b8936)) (q (w 0x1cca24ec593098a 0xdfc1c2881f0d02 0xe141c08820893f 0x2400986468a2b) (w 0x25c2299c73d001e 0x32c056453f8c0a 0xb341d94605818a 0x16fc28283bf078a))) (q (q (w 0x15744c545bf82e6 0xdc01d83de8c4f 0x1b5648385e08c97 0x1bbe2d884410bb5) (w 0x243a343c68705d5 0x1bd60b98441088a 0x2772037c17300dd 0x5cc1ab46f982e6)) (q (w 0x112e0b9844a86af 0x13b21d9c1730765 0x5cc31644ed82e6 0x60b980008c5b) (w 0xef2387c1731295 0x5cc33443bd82e6 0x1c6e0b989c88cd3 0x243a0d8c1730361)))))) (q (q (q (q (q (w 0x5cc4e2472982e6 0x5ce0b987f48e97 0x1d0a3a9c40308e1 0x5da3b5c8250702) (w 0x5de24c851b0992 0x218a3c3c499126d 0x190a3d0c58d0b1e 0x21040098009001e)) (q (w 0x26401880ac8f4f 0xf24444801b022e 0x23641df83bb0b8a 0x1c7438f88ed113a) (w 0xd642d587fb0d6e 0xc8a3d5c439075e 0xdb445147af89da 0x1c444bc87b38806))) (q (q (w 0x162c36e88dd069e 0x1d843a6827d04e6 0x9cc30486d30c0e 0x25e43d986788c0f) (w 0x1b7446e834f0c12 0x1d9233cc2730b16 0x10a233cc6790b1a 0x100c15981270912)) (q (w 0x1d942c6853f0b42 0x74c46e834f0c12 0x1d3433c888b03b2 0x9cc2c586dd0ec2) (w 0x49c22984288913 0x49e139858b0b42 0xd3c2da86090eca 0x7640e9860711ba)))) (q (q (q (w 0x222c139858b0dba 0x12242f587610e9a 0x29c11644538cf2 0x10843ac843b060a) (w 0x237420780c908a6 0x9cc2c586dd03b2 0x19e444582930e92 0xb82210c7610e9a)) (q (w 0x88437080d706d2 0x2014159822f045a 0x16d43048179024e 0x162c36e88dd069e) (w 0x10843ab876504e6 0x76424485eb0bda 0x19e4445829303a6 0x162c13986dd0c0e))) (q (q (w 0x25e2093c74d0ec2 0x10cc4ea41df83be 0xb1c3d742e1886e 0xb2c20f89ae86d3) (w 0x228c05380b70efa 0x1404270881f045a 0xcc419583350576 0x173443685fd0b56)) (q (w 0x13dc27e82970b12 0xa7c31e84dd10ce 0x5ec3d344218b1e 0x265426282fd07d2) (w 0x6e40c2818d0006 0x163c27d81bf09f2 0xcc419583350576 0x6423742fd903e))))) (q (q (q (q (w 0x228a229c3350662 0xcd4198832b07e2 0x1ff414984530913 0x219c17e842110e2) (w 0x168426e84e110da 0x13f42c4863d0b9a 0x163c14b829f09ee 0x85443342fd8fc2)) (q (w 0x14d417544218e7a 0xbf443542eb93aa 0xfe4113881e85fb 0x15dc32c445390d6) (w 0x614229453f8ad2 0xcc419583350576 0xa52229c0b9045a 0x1c2406983d50bde))) (q (q (w 0x3c4060853f08a6 0x13f400f80b901d2 0xcac0e181bf09f2 0x17321eac3350662) (w 0x114e27b84fd0b16 0x213a29fc3f110d5 0xebc0c2881f0f0e 0xfe443545eb9062)) (q (w 0x132c15d45eb8bd6 0x17ac43583f9103e 0x15dc118822f014e 0x17ae19a83310656) (w 0x181e2d584390135 0x21c43fe829308dd 0x221233cc3350662 0x27ac4c387230bfe)))) (q (q (q (w 0x1e9c16f86790872 0x21ac1fc83f7103e 0xcd4198832b0bd6 0xa5c229886d0502) (w 0x216c29f8831053e 0x1624435445385fa 0x634117445388a6 0x6e42c485a10aee)) (q (w 0xa5c17e885b07aa 0x21ac229829d053e 0x3bc04f80f08373 0xa5e2c385cc813f) (w 0xcf4438858d0cf1 0x207c3d38831075e 0xcac1fc83f707e2 0xa7614083350662))) (q (q (w 0xbf606280cb0f5d 0x22a20dcc1b90fc1 0x146c25d433d8b56 0x13dc27e829687ab) (w 0xcd40dc88a2852f 0xcda0dcc32b0662 0x114e04f80ef01aa 0x17c225dc5070e51)) (q (w 0x21ac29fc60f0b1a 0x17ae27e84f90372 0xa5a35ec2d90d79 0x10b443646e18c2e) (w 0x1e1e30f861710ce 0x64c3c384890b41 0x21ac2c887e10b12 0xcc419581ff0e12)))))))) (q (q (q (q (q (q (q (w 0x17ac438884f066a 0x4b4474887e8913 0x16841fc881f075e 0x105c16582348f67) (w 0x1ede26683f9103e 0x10b42ff809b0c7d 0x105c2e5886d0b56 0x1df43db85a70852)) (q (w 0x1d843d98577072a 0x13f400c87a70872 0x13dc19a83310656 0x1e1e0c987870b12) (w 0x6fc43686fd052d 0x213c0ff8786837f 0x21ac24485eb10e2 0x17ae13c84288913))) (q (q (w 0xc22244c4890fc1 0x164c2f8478785be 0xcc419a88a28f67 0x13b434347b78656) (w 0x127c1c084208d0f 0x70e40f81c30f7e 0x108651e82570f4d 0x13dc27e85870b95)) (q (w 0x1eee1fb898e893f 0x17f4300886d1082 0x16ac20a88a08f7f 0xcac19a82bb0a02) (w 0x17ac24f47c18662 0x1f0443686170dc2 0x643d381c30872 0x21c427088670f7e)))) (q (q (q (w 0x163c29f842109ba 0xcac27c84fd10d6 0x6e427d83350662 0x1b863db848910b6) (w 0x1e9c0e1841500d5 0x21b400c85010b56 0x138443382bb131e 0x13741f88871098e)) (q (w 0x13f40ff853f0842 0x1edc0dc84fb09f2 0xcc419a87090b2e 0x21ac244885b0656) (w 0x1efc43341c38dc2 0x21c4435842109ba 0x165c0e185fb0f66 0x13e427e86e10e12))) (q (q (w 0x13ec19a83310656 0x1edc244885b0372 0x2d605a80e88373 0x19a0e1c59312f1) (w 0x19e12e86fd0b56 0x17e2021c0431461 0x72c25244898b26 0x34c07441c98392)) (q (w 0x127e24f886c894b 0xc7a1eac4c907a9 0x127a370c3ef00b6 0x1d8224fc40f082a) (w 0xf7a3dbc7e10cea 0x15dc11747bf81a6 0x11c52547c58ad2 0x1f2628f8728808f))))) (q (q (q (q (w 0x267a3e6c4d30469 0x14fc15888710292 0xa7424f83af05be 0x216c4208831103e) (w 0x108451e83f107f2 0xcd4198832b09fa 0x6e42a8886709f6 0x1fb62d384f709f2)) (q (w 0xa74300853f10e1 0x108451e885b1082 0xcd4198832b09fa 0x6e42a8886709f6) (w 0xa762d384f709f2 0x1d82210c7ed0ec1 0x1eaa14ec421053a 0x95c42d851b0bf6))) (q (q (w 0x187c43384fb09f2 0x210420a860f10e2 0xa7430b886d0c42 0x251435e86e08843) (w 0xe14386881f0e7a 0x1704418837106fe 0x132420a84210aea 0x17ec3b0884f0a02)) (q (w 0x146c30b886d0b56 0x1884420825710b6 0x187c43384fb09f2 0xa7614e860f10e2) (w 0xb12210c89705b5 0x5ec16589a9021e 0x2524418849f075e 0x219c3018501098e)))) (q (q (q (w 0xa74270881f09ba 0x13ee0b0877c821f 0xdfc30184390f81 0x1442294551903e) (w 0x5a41da839d066e 0x81c20a844c866f 0xcde19b873d089b 0x251434a89eb10e1)) (q (w 0xebc4d4869f112e 0x20c440f82df093e 0x131c27e894907f2 0x114e2d08499053a) (w 0x13f443886790a7d 0x66c257449f89f2 0x1c7c448816f140a 0x3720cdc3b90e3a))) (q (q (w 0x1c4c38a894514a6 0x1b4406ec4990e1a 0x16ac14e85fb098e 0x187c433851b0a02) (w 0xee642d860f10e2 0x14fc30787b70cf1 0x163c27c84fd10e2 0x6fc3f046798032)) (q (w 0x1a562c487e0837f 0x64420884f021e 0x1f82087c761037e 0x131c2a88831066e) (w 0x207c00c884106fe 0x14042cd867909c2 0x213c087861710da 0x1d8414e84dd10ce)))))) (q (q (q (q (q (w 0xa5c2f585ca821f 0xcac27e886d0b0e 0x6430f84f7066a 0xcd634a8452852f) (w 0x213c087885b0b1a 0xcde30f80191082 0x213c087833510b5 0x219c00c88410c3e)) (q (w 0x2214338812c866b 0x164441881930872 0xcdc43885ff066a 0x216c0b482b10502) (w 0x2104427863f021e 0x13e430f8555074a 0x6419881b909ee 0xa5c14e84e30656))) (q (q (w 0x1f8214bc76110ce 0x21c42c6849f0cea 0x106c27d82b28657 0x37407b85c104ba) (w 0x213c30181b90a02 0x131c195851b0b56 0xa5c087885b053a 0x1d840df80191082)) (q (w 0x21041dc884e8373 0x6e430b886d0c42 0x10e423d410f821e 0x251434241b986fe) (w 0xa5e4d689a8837f 0xb7c1ab429d8b82 0xcc64b489c28657 0x1c7c2b0816f047d)))) (q (q (q (w 0xb7c28d89c30662 0x1060208254847f 0xcc621e85250bb5 0x129a19ac1b10dd1) (w 0x270a19bc18905a2 0x43c43543578b56 0xee62ad84ae821f 0xc42229c51b1386)) (q (w 0x16c0494311809e 0x129e065862c893f 0x23aa27bc2cb0cd9 0xd041dd44f98596) (w 0xd6c4934341859e 0x6aa222c4450792 0x14ec43241ab8526 0x13f602a85f689f7))) (q (q (w 0x154605b82710cb9 0x166e139861b0565 0x1d3c3b381270ed1 0x15460b085508bd7) (w 0x5b42cd463f8f06 0xd6c2d883228b37 0x1222f0c5e10bbe 0x64c259467180e6)) (q (w 0x5b44b082ac8cf3 0x43c4454695821e 0x71608781c48d7b 0x9aa368c10f1189) (w 0x43c4c9426b821e 0x99e08782668dc3 0xe2a374c10f117d 0x43c202438b821e))))) (q (q (q (q (w 0x8ae087822a880b 0x24ea05dc10f0175 0x43c004473d821e 0x19fe087867e8013) (w 0x16da3b0c10f132d 0x43c34045b7821e 0x3e087800e8d03 0x652009c10f0025)) (q (w 0x43c37b4195821e 0x1c4608787108def 0x1522357c10f0d5d 0x43c2274549821e) (w 0x8460878210889f 0x9f232dc10f0cb5 0x43c17a427d821e 0x1df608789ee85eb))) (q (q (w 0x5523d5c10f1421 0x43c3674155821e 0x116e087845a8d9f 0x1f72087c10f03bd) (w 0x6ae3c587e90356 0x236c3ac815f0e91 0x5840b6877683bf 0x1f0600486448f6f)) (q (w 0x1dda08ac1150b91 0x1f863ac87d90aa2 0x1f9a0d8c1b104c5 0x200433f41ab8356) (w 0x1fb613786bc84c7 0x1f06009800f0f81 0x34403e8143028d 0x50e2b4890080fb)))) (q (q (q (w 0x15f410f89110bf1 0x1ff610c850c8feb 0x201e0c0817d0465 0x24009800f0029) (w 0x12562d68494802b 0x150a40fc37d0f5d 0x9cc33948318a3e 0xb341b446738b16)) (q (w 0x210629185dc86d3 0x224447684990681 0xb6c474812c8683 0x216e21d879a909f) (w 0x6c2433c14d0f35 0x1c8c229486b8396 0x114e358898713c6 0x4ce3ed821d0265))) (q (q (w 0x24b207bc3e501ed 0x222210ec0cd01a2 0x8c2436c0c90876 0x88405980fd142a) (w 0x3f6231864c8167 0x1142231c0930e81 0xa5c2e2427f84fe 0x11464e889f6852f)) (q (w 0x8b2303c4150c0d 0x8b2135c0b704d6 0x56c248487184e6 0xc941948349092e) (w 0x11520adc64f0b96 0xe8222cc459126a 0x26a2248c6930602 0x23bc0dc449791de))))))) (q (q (q (q (q (q (w 0x257437f45cb9352 0x218a10dc5b30436 0x141425d464f8c1e 0x222e06686448977) (w 0x1afa162c2c50775 0x22a63c588938526 0x3f245fc587127d 0xb2c22a40fd88d6)) (q (w 0xc14149885a88ab 0x103c13986770d72 0x183443b446b91ba 0x17f442146b99086) (w 0xb2c162485b908e 0x10c421d88a8858b 0x23160538a009153 0xdbe0a3836f0bf1))) (q (q (w 0x274a471c68b13bd 0xcd41cd48e9875e 0xdfc4fd887e866b 0x23ae29086868737) (w 0x16ac35b85391399 0x1b0c23d8415075e 0xefc34f88ed1166 0x279229cc415075e)) (q (w 0x8fc16f887f0ab6 0x14e621c853891ef 0x23be1df88ef08f5 0xaca303c5ff0c0d) (w 0x1eba133c16104ce 0x150a3d7c2e705ca 0x10e44224901870a 0x241e2de88e70c36)))) (q (q (q (w 0x1a3423d837b0e95 0x23de28d88f68e97 0x16da487c6d10559 0xc4475491183d6) (w 0x125e24b847a91d7 0xfa272c04f09c9 0x137442549338702 0x24de2a68194926b)) (q (w 0x100c2f785471219 0x1a4c4678429065e 0x151e2da858711f6 0x151c3c6854f09cd) (w 0x1eec2c3859f11f6 0x1734271866a8a8f 0x28d40a1857d0c7a 0x1d541398673045a))) (q (q (w 0x9122a7c5870e9e 0x18ec40d893b8326 0x222418086b509ba 0xa24064834f03b2) (w 0x8642be878f0b9a 0x8b421c8a3502b2 0x209c139818f0ce6 0xfe448188cb0f52)) (q (w 0x24fe2c3898f0b3e 0xacc15581590529 0xc040d981b703a6 0x240c1a785a709c6) (w 0x28d42e785cd0faa 0x1bbc3d7494b8b0e 0x1f62377c601130a 0x261c39086ef0032))))) (q (q (q (q (w 0x1b7c37289e30682 0x1f6c3f183af0d0a 0x169c27187e90ca2 0x1f5448180a90156) (w 0x9e4139876f0fba 0x15cc2bb858f1296 0xd64053854f127e 0x103c300890a8a9f)) (q (w 0x19fc01387630292 0x167c46684e30872 0x1d342c383af131e 0x9cc36982730eaa) (w 0x252e2de85eb0e9e 0x240c07287a90cfd 0x24fe4c7893f07f2 0x138c34f81bf0fc5))) (q (q (w 0x1f5448185a7077e 0x163c36987db0fba 0x15cc2c385cf081e 0x1b4c3f441bf875e) (w 0x1f620dfc93f037e 0xefc207841702b6 0x194425786df11da 0x169c3ed84e30932)) (q (w 0x1f543f489030326 0x9e4139876f0fba 0x24fc2b9858f037e 0xebc1e3854f1296) (w 0x12341fe415b8b0e 0x63c3398143131e 0x6fe3a6874f04e6 0x153e30083af0b95)))) (q (q (q (w 0x105c3b78161025d 0x1f6c3f1854f081e 0x203c51a412f8fb2 0x161c0978673045a) (w 0x11661658458825f 0x172e26e89350fba 0x22444f389e3033d 0x67e24c86ad0d62)) (q (w 0x1f643ed89bd130a 0x194616f8303075e 0x11643ca819307a5 0x28d433f821902b2) (w 0x172c16f8651100e 0x161c2cf83af025e 0x116442b412f8f76 0x4be1d7812f0fd2))) (q (q (w 0x153c3ee84dd0fc5 0xf4e3ec87db0ca2 0x1dbc3f487d9082e 0x4bc2e5c27904e6) (w 0x4be2c3859f0f76 0xc0c3ed89bd0469 0x203e0608a248ce7 0x173c3ee840f0ce5)) (q (w 0x163c2b985870286 0x203c4274673825e 0x64c1d787db0ca2 0x19cc13987e90fba) (w 0xf1c0df812f0b1e 0x1234013412f8606 0x263c1fe82730cfe 0x1b4c3a68303078e)))))) (q (q (q (q (q (w 0x16da0dfc74f04e6 0x161c3d183d3081e 0x7ac2c382630fd2 0x161c2cf82b3055a) (w 0x167c3dd80e50b96 0x1f721e9c587131e 0x1b4c3ed89bd046a 0x161c2e7840f0606)) (q (w 0x8d61e9858f0ae6 0x9cc3ee81930265 0x6fc1e9858f046a 0x4be0ad812f014e) (w 0x98c0ec80e510e1 0x9cc35788fb0922 0xfe42c389030f52 0x1ea099c58d131e))) (q (q (w 0x1f6c3b7843b0192 0x100c11681ab0fb2 0x10a40a480e50502 0x7643c682b30556) (w 0x12ac178849103a6 0x23ec34988cf0a8e 0xfdc2ea85870b7a 0x4cc2c6898f07f2)) (q (w 0x21fc0a488f280f7 0x1f8c3ee82b106fe 0x17c42a4853103de 0x2ec35e88a9082e) (w 0x9cc3d187d90ede 0x4cc03d827704f2 0x16342f5898f07ee 0xebc09785d50b6a)))) (q (q (q (w 0x222203dc5870b7a 0x10e4377812f818a 0x1c8419b851b075e 0x278c4488341130e) (w 0xebc34286df0dca 0x185c03d41338932 0x56e15a836880f7 0x213422c82cb1189)) (q (w 0x207427984ef075e 0x9cc30b898f07f2 0x1ec3af807b0fbe 0x12bc12185e28357) (w 0x1ab436f871d0796 0x50c05383be837f 0x1f7c139891f081e 0xebc21c81bf11da))) (q (q (w 0x185c27984f109ea 0x21642c6886f0ae6 0x5b413141bf8b1e 0x74e13986170b0e) (w 0x1d7a11ac15f121d 0x6fc41f87df03a6 0x167a03dc07b0356 0x1ec26385870c2e)) (q (w 0xfe426c881a8357 0x163c263875d0b4e 0x6ac03d84cd0c2e 0x74e2c7884a837f) (w 0x134c3ad83f91031 0x74c26386170b4e 0x1ee0df81ab00f6 0x1bdc15581f90aad))))) (q (q (q (q (w 0xe1443984df0422 0x8c423e857d06e2 0xc1444b80a70d82 0x9cc3e380c91112) (w 0x1e6c3a081ab8876 0x5240ac8169081e 0x9cc33f81c1004e 0x1d9441189170fca)) (q (w 0x6fe03d885f0f8e 0x1a943a089e71265 0x9cc33f845502d2 0xebc0df82cb0fca) (w 0x6fe03d87c70eca 0x6fc0e9c0191089 0x2dc0c741bf80f6 0x6fc429418f82c2))) (q (q (w 0x16405a41bf80f6 0x90e0a8890a816b 0x23b445986c30e95 0xad61d783bb0d3e) (w 0xf2c2a1809911d5 0x18d41df82d1130a 0x1b1c476866d112e 0xebc23d86c30d82)) (q (w 0x105c2a887808683 0xe141a04369881e 0xf4e0ff86970683 0x87422ac05501d1) (w 0x2dc48d8883125a 0x16c11c865488b3 0x1b043a0822d08f6 0xc1444b8151014e)))) (q (q (q (w 0x12361d78889079e 0x17821a0c2070681 0x29c4d983bf0cf6 0x32c06288d309da) (w 0xb3c168848d0182 0x71c22c82b50f02 0x1f1c1d783c708b6 0xaa4140884506d2)) (q (w 0x1e0411c827e8197 0x1e6c14a8a1b0cae 0x7041d782a90196 0x16c422836904e6) (w 0xf4c1a0874102d2 0x208c42281c106d2 0x245c3f2885304e6 0x239c2fd876506b2))) (q (q (w 0x21cc48386090b7a 0x1ec0df861b0c32 0x214c1b4854e8197 0x21cc42280cb0fca) (w 0x6fc30c861b11ce 0x32e03d85bd0eca 0x18640dfc2d310e5 0xad60b6884484ff)) (q (w 0x21ca1a0c4d910a5 0x1f1c33f436989b6 0x9cc0e081aa87a7 0x1f1c0c78781082e) (w 0x1d040ac879b0292 0x19fa0d5c3d302d2 0x1f1c0d5884502da 0x1d020d5c8230eca))))))))) (q (q (q (q (q (q (q (q (w 0x9fc0d543d391a6 0x1f9448b885f0196 0x32c03d834100f6 0x6ae29881c28197) (w 0x21a20e1c6c308f5 0x8c2065c0cb00f6 0x175c05386ad0ffa 0x32421183051112)) (q (w 0xa041d781931436 0x21143cd83cd10f6 0x564357840f0556 0x9c108878102da) (w 0x7040c782630da6 0x214c24c89170fca 0x9fe3e38765078e 0xad2125c1ef0495))) (q (q (w 0x21a442982630266 0x1f9448b876506b2 0x11aa15ac27f10e6 0x8b420180c9014e) (w 0x76442284290f36 0x98c180816d02b2 0x23ec1a787c7031e 0x1f9415a887b119e)) (q (w 0x63e3b2827f122e 0x32c0c784cd10a5 0x4cc429418f80f6 0x186c422886906b2) (w 0x21cc268861910e6 0x16f40c7861911ce 0x1f92065c0cb00f6 0x32c139807b80f6)))) (q (q (q (w 0x9dc35e81aa8197 0x3c2fa40bb8176 0x208a099c0130012 0x1220c7c4dd09be) (w 0x14743e441ab80aa 0x9fe06083d284c7 0xeca15ac5fd06ad 0xd6405642b98572)) (q (w 0x6e630081b8815b 0x1242180c2b70d0d 0x136c27243418b0e 0xbae15b82ea86af) (w 0x1fd21d9c6130d29 0x2c03e43d38aee 0x100e27784ba80fb 0x98a15bc2b70f5d))) (q (q (w 0x17fc3fd426389e2 0x26e2d5809a8847 0x23da11fc4cf047d 0xa0c10d4459899e) (w 0x37626880dc8437 0xcf21dec14b0779 0xb2c3e6433d8bfa 0xf4e0c083d288d7)) (q (w 0x16fa03ec32f00f9 0x163c30a448d89de 0xf0616583c08923 0x12ee26d84d310b9) (w 0xd462e683510565 0xc02272c9450cf1 0xef2180c5210a36 0x14641d544ed8502))))) (q (q (q (q (w 0x162c13681c089e7 0x64c269830c84db 0x91e4f38246861b 0x1f6a27ac0d11115) (w 0xd8c049452189b2 0xaca03cc079028e 0x7122a3c2ad1222 0x135c40c454f83d6)) (q (w 0x11ba2dbc7f11042 0x23a2dfc3250652 0x19a4383408f80e6 0x21cc300887a8b97) (w 0x11be344846e8baf 0x178639d83811035 0x1e40a08963028d 0x6dc14a407980ee))) (q (q (w 0x1af408745e38366 0x143c1d0410f84ee 0x43e2c6810f0d7a 0x4b213bc0c90619) (w 0x28c08443a18326 0x206a051c147028a 0x42625d882109a2 0x253a25dc273004d)) (q (w 0x712287c09103b6 0x564157420d841a 0x157422c42af8526 0x20043d1423f847e) (w 0x185602880e888b3 0xf241e5803105d5 0x31606284a685d7 0x129e27784f109f5)))) (q (q (q (w 0x638782e70001 0xe261c483910011 0x177a087c10f0a91 0x22021c8c5b30506) (w 0x129a27dc4d50596 0x2522253c86506fe 0x15bc1ee45498b0e 0xaac12d82108b67)) (q (w 0xf8c23382548c37 0x135c29e465187c2 0x11244dc46558a02 0x19e613282108ce7) (w 0x8ae0b386e90456 0x32c43c860703a5 0x7c60f8863283a7 0x1b8a254c4d70951))) (q (q (w 0x32c38446338596 0x13162bf84c48cf7 0xab22bfc5690b65 0x15cc34845b38716) (w 0x32c2ff88788ae7 0xf8c20484708cff 0x133c3c3440987be 0xad428d819a88e3)) (q (w 0x1f520cdc5010932 0x191a343c72f00b6 0x16c02c872b019a 0x6dc0de82168c8f) (w 0x15dc2c183dc837b 0xafc16083dc8d13 0x140e1bd85028d23 0x1714349c5ad0805)))))) (q (q (q (q (q (w 0x1a4a34ac41b0dae 0x73c15546938b5e 0x119422f87c0839f 0x1bbe27186fa8dc7) (w 0x1c6a05ec2710179 0x1bba174c2e90a6a 0xb74184460b8c16 0x1bde23587b485bb)) (q (w 0x105437b45f58bea 0x1bba37bc0cb0f96 0x13340cd46ef8c3e 0x9cc2c584588df7) (w 0x111c2e947078f46 0x9743e586ef0f86 0x162430687cf08b2 0x1e8c38387c70326))) (q (q (w 0x4400680070e9a 0x188433a87ad0bea 0x107c00680070022 0x1f1c2c487cb0eda) (w 0x17d63a687a30e0e 0x1c4c47c8a030f69 0x107c0dd85ff00ce 0x1eb23a5c0a70f96)) (q (w 0x187430786750dee 0x3400380110e96 0x1624119876d08b2 0x6043a687070f8e) (w 0x17d43d8817d0f46 0x251434285d28303 0x1f3c2fe80670e1a 0xfe4377894d0f86)))) (q (q (q (w 0x1db422c81810f52 0x1c1c3e587c70b12 0x3400380110f46 0x1912033c74d0376) (w 0x1ec20c0c60d0b12 0x13ec0e145f58032 0x14043da41c3882a 0x11ec361889d0b92)) (q (w 0x1f2c12e86030836 0x1624383876d08b2 0x11663e3837f0f46 0x11ea0e1c37f0385) (w 0xa0c37f46f791a2 0x185c2a486408507 0x3400880070c5e 0x146409287b88dff))) (q (q (w 0x1a2c2ba895313be 0x105427d85010b56 0x18bc2c886ff0f96 0x60c0bf86010872) (w 0x174c26a845906fe 0x49600680070022 0x1bcc2a281a70625 0x13ec0bd85010d16)) (q (w 0xb2c26a837f0c06 0xd0437e8644834f 0x4943e781a70f96 0x174c0dd81b50a6e) (w 0x24b400680070022 0x49600680070022 0x169a0dac2870805 0x163c26084bf071e))))) (q (q (q (q (w 0x5fc03387b909c2 0x12b20bfc1bb0306 0x24b2019c4af0066 0x60e0068011000e) (w 0x14dc3a683f902fd 0x49609287a90306 0x17d20bfc4d70ba5 0x3dc29e4125824a)) (q (w 0x1404264851b0b56 0x1d3405b888e81ef 0xfa41ee418382fa 0x10442e241bb8b22) (w 0xfac21f87a6850f 0xccc1f386910f12 0xb04193832d057e 0xfc44964341878e))) (q (q (w 0xf1c1448788871f 0xf8c2c8892c88b3 0x116409282c1057e 0x27dc15d438f871e) (w 0xe3e1c7864088b3 0x35c256c6750c89 0x18841f4845707c6 0x49416082bf0376)) (q (w 0x263c2fb40d78b22 0x105422c41bb910a 0x22744c785f70b56 0x16441c781bb0e3a) (w 0xcb406b87a70c02 0x35e0928333064e 0x35e06b83f10c81 0x6ee156838b0565)))) (q (q (q (w 0x35c21883410c81 0x35e49681250b22 0x228a160c41508f5 0xccc196860f095a) (w 0x35c30e8125064e 0x138445e40d7925a 0x1e9c0c086408683 0x17f4301861d0c9a)) (q (w 0x35c38480cb0bee 0x4941998327065a 0xe3e33d85f68303 0x115e1c282070a89) (w 0xcb409983f90c81 0x25340928333064e 0xc9c19683330c9a 0xfe44a64459824a))) (q (q (w 0x18c42c78340895b 0x27dc38689450d0a 0xafc22c861d0b56 0x4cc32685d30302) (w 0x494193832d0666 0x18842d042c38586 0x4cc20a87a707e6 0x4941998327065a)) (q (w 0x86c0d841338586 0x111c28d8201040a 0x187424c8193085a 0x4cc2c7858d0c62) (w 0xebc2e981810b4a 0xccc20f80d70e12 0xb0c0928327065a 0xccc06b838f125a))))))) (q (q (q (q (q (q (w 0x4ce0928327065a 0x191409985891259 0x6c628082ba8267 0x1e9a10dc5511145) (w 0xebc14e84150032 0x17dc0d881810ba6 0xcb406b87090cf6 0x4cc0928333064e)) (q (w 0x107c10d80148303 0x1b6c49e83bb081e 0xb2c0c0855b0946 0xebc0bf81b10ba6) (w 0x19ec2fb81330e12 0xcb4193833301ae 0x13ec4714015824a 0x5432240d786fe))) (q (q (w 0x606065887882ff 0xebc1dd898908e1 0x15742ad82c48363 0x18ba161c5c10437) (w 0x18ba162c0b10172 0xae2196c05700a2 0xc4c187833b05c6 0x14c04743338596)) (q (w 0x32c20a887c80a7 0x224427c83ba811f 0x101c085433b91da 0x98428385c88217) (w 0xe3e1f889fc8683 0x259403c81e90ce1 0x1ef4387407980e6 0x17fc21c8770880f)))) (q (q (q (w 0xe9e1b183a6888f 0xbd617a82ef0011 0x17f407b804507a9 0x170c45a833c808b) (w 0xacc158825d0502 0x14042fe804503fe 0x66c3ee40458b56 0x66e280829c81ef)) (q (w 0x27da1eac9ff0755 0x16ac2fe8a43116a 0x11c650485f088b3 0x15d4379855b114d) (w 0x712257c5010a76 0x16c44e144c183f2 0x1a0c29a845d0fa6 0x1ee03d87e689f3))) (q (q (w 0x1f9c3a783f1131d 0x1ee03d87d70b22 0x13020b2c1651175 0x9342ac855703ba) (w 0x13ee171830e8983 0xa0413d871d0bb9 0x16ac15982b104ba 0x22744fb87da84f7)) (q (w 0x16ac0dc85358d86 0x20a2abc07b0bfe 0x24404a852d006a 0xa440ee81db0aaa) (w 0x248415982b10d7a 0x1d3c041c21502d2 0x1e8c1b883810e5e 0x24630780190fb2))))) (q (q (q (q (w 0x1b9439789a5007d 0x14642a583ab0106 0x25b401f40838f46 0xe640a6872f08fa) (w 0x144413385550ede 0x10c437186bd0522 0x24dc04185ef0be2 0x15ac2b788af0f16)) (q (w 0x1f5c1f889490b4e 0x1d3c20a89bd08d6 0x1f6c29087dd0122 0xc0c03d87a305e2) (w 0x183c2c680190fb2 0x24606282e08107 0x1ec0edc1a70fb5 0x1f6404187e303bb))) (q (q (w 0x181c03d40838032 0x1e2c0ac827a8a23 0x15343ee83d50512 0x1f8c20a89bd09ba) (w 0x1f5c1f881dd0b4e 0x14643a787db0a22 0x1fa42ff85ab0606 0x1ec00c87d90106)) (q (w 0x6a4198833283bb 0x14344d28721066e 0x278c11b88910676 0xeac1ea86df0dca) (w 0x194211bc49909a6 0x34c46383e30076 0xcdc0d4833284f7 0x224419d896b1352)))) (q (q (q (w 0x226c38e871f11da 0x8dc292827b0f16 0x1f7c1f889490ade 0x20c3f485ff0b56) (w 0x643ec84150b22 0xc0c4de84d300f6 0x6a63ee87db0932 0x1d3a11bc4311339)) (q (w 0x15b412b41a98352 0x1f8c12bc4dd0b3e 0x16440d487db034e 0x77400c87d900f6) (w 0x6a62c78256834f 0x1ec3ed841511d1 0x1f5c04187e90872 0x7740d487dd034e))) (q (q (w 0x155a0d4c0190fb2 0x1f5c0d487e3082a 0x1f6404187e9034e 0x1f8a041c07b0032) (w 0x1f64041861f03b6 0x20e3f2807b0032 0x231c34383850899 0x14aa0d3c4d70a02)) (q (w 0x1e2c21f80f70ea2 0x135c1fc807b034e 0x1f543ed86ef0fc6 0x10fc20a845881ef) (w 0x1f6c07b80d30f16 0x1f5437787e300f6 0xe1429a848081ef 0x5a43b7872f0836)))))) (q (q (q (q (q (w 0x17fc2d5814902c2 0xebc12141a780f6 0x4cc057876f082a 0x3ac3438055014e) (w 0x2be3ea80ef084a 0x1ec2ff85ab0a69 0x1dbc09484f48267 0x12040a781510f16)) (q (w 0x10e41824129870a 0x1a1c07880a70353 0x2bc06081330252 0x3dc3eb8439034e) (w 0x1f541fc86ef0fc6 0x1ec20a807b0bfe 0x10541d7890a815f 0x1f64057874e81ef))) (q (q (w 0x2be3f280830032 0x19434381690129 0xa3435e874f0d02 0xe1428c872f0be2) (w 0x6942a2865506e2 0x1c545298635140a 0x15ac30187a30e26 0x71c35e40658a02)) (q (w 0x25628c82630be2 0x4a62f8824b0555 0x1b7c51781a50cf9 0x16bc04a83ab0326) (w 0xce403289f70b5a 0x1f7448684990dc6 0x131c27084150d66 0x169c2b5856f0a02)))) (q (q (q (w 0x1f441f68a210fb6 0x14dc307858d0f46 0x1f5400c87d90c06 0x1d84397406580f6) (w 0x1dbc0a4814f04ea 0x1e2c0648a1b079e 0x2563d182930d7a 0xdb406e88ff0251)) (q (w 0x2542f885f30a32 0x1f6c2808415075e 0x183c2c6856b1152 0x1f7403d86030a6e) (w 0x2561fc874e80f7 0x643ec807b129a 0x1fa403287d70faa 0x1963f28083015e))) (q (q (w 0x19427080950b4d 0x1fa430780830faa 0x1d3a032c7e5015e 0x1fa403287e30c16) (w 0x1f9404187d5015e 0x1ee4bf847a80cb 0x194c1334083882a 0x86c14e409582c2)) (q (w 0x37630f8442815f 0x22cc019c4f90065 0x9742234129928a 0x136c10285448267) (w 0x69e2b08718834b 0x22520edc43f1251 0x7761b283611156 0x16441f880d30d75))))) (q (q (q (q (w 0x92e1c289588487 0x8240ae80770a1d 0x95e19287a482bb 0xc22133c2c70825) (w 0x10f41b985db06b6 0x9ee2f6855484eb 0xc24189802f05d9 0x10f41b9847a805f)) (q (w 0xcce22484588613 0x28721b0c5950e21 0x242429d436585f6 0xbfe0fc82fe8827) (w 0x1f543b980b70ea9 0x110e06988c6887b 0x93612681d10a9d 0xd9c1f1831712ed))) (q (q (w 0x22241208512862f 0x236421c85ab075e 0x2b2120c4990e3e 0x171404c82d1022e) (w 0x105417383bf0776 0x12c41d7872d1112 0x236438e889d11da 0x1c8c364871f02de)) (q (w 0x105425042d18932 0x16ac12082d1075e 0x227447684390bfe 0x5fc31542418e3a) (w 0x49609287c285a3 0x1d5a173c5bb0939 0x104424a43678196 0x92443544118762)))) (q (q (q (w 0x85c0f680a2889b 0xca423640a3837a 0x56415441ed864a 0xca60688614842f) (w 0x249a12ac25507c5 0x1522236c88503ce 0x16441c7449d8c2e 0x90e2308242871f)) (q (w 0x191a129c70704a5 0x15ac1284037806e 0x77623281dc84a3 0x70a250c587144d) (w 0x93426041c38c06 0xb9e2bc82e68963 0x172a226c4ef0899 0x161c08744c189e2))) (q (q (w 0x8ae311822a821f 0x76a19dc2cb0675 0x180c34a41db8bfe 0x18a40f484be89e3) (w 0x22e20f4c5930af2 0x18f225fc5ff0836 0x44c42544f58c3e 0x16ac2fe89f68227)) (q (w 0x1c4036815a89f3 0x4e409d83bb01f2 0x1ab440b826911da 0xf2c37780a90d6a) (w 0xa24064885b060a 0x5a439b81490bb2 0x211c20f83af107e 0x5840b687770196)))))))) (q (q (q (q (q (q (q (w 0x8b2036c1df0892 0x73c117415b8172 0x14c42be82e70dc2 0x73e0d685f3096a) (w 0x12ca173c2490981 0xf020f2c1e503ce 0x2c42fb43c1875e 0xfe43b344b38172)) (q (w 0x20943778766896b 0x21d442a887909b2 0x143426b88548a1b 0x143e30f86e88a1b) (w 0x137431e861f10f1 0x21e4430858f0fce 0x103c20b863e8a23 0x1d8414886fc8a27))) (q (q (w 0x6e40b4887d0e7a 0x23b402786c30e86 0xdfc28989a901f6 0x13841fe8855104a) (w 0xf1c3e5863d0246 0x143400c8847075e 0x21e4430858f0fce 0x125a091c51110ea)) (q (w 0x7043be43fd86fe 0x138425a85a28a43 0x23041d783fd104a 0x144443a88610b1e) (w 0x10e43f388550bf6 0x211c091887911ce 0x144c3b341238032 0x1f9c00c88470246)))) (q (q (q (w 0x163c27082588247 0xff602c84fc84b3 0x114c0bb823b1111 0x253443a887d0c02) (w 0x11ac41283f90dde 0x6442388550a26 0x48c0c988c10a1a 0x48e3f388790ece)) (q (w 0xab42dc81d10145 0x113c49081550cb6 0x239c0ac82930d7e 0x10ec21c879d10fa) (w 0x1f9c3b381230862 0x21e400c88470f96 0x15c02885f68147 0x35406785f68247))) (q (q (w 0x55e0ab832882ab 0x288a0e8c56b1005 0x102c083423b8ade 0x3541f786d88653) (w 0x12d601085f688a7 0x105c21882250ded 0xff43c1864b0ed6 0x29c05b84b300a2)) (q (w 0x6442380eb01de 0x19d42fd83f1076a 0xff6051883710f2 0x10fc241c2250905) (w 0x17ec00c884711ce 0x12c0a784fd904a 0xe7407887430ed6 0x5543ce84b312be))))) (q (q (q (q (w 0x131c1fe80d301aa 0xe3c33a83f1108e 0x28c41b88790032 0xedc25a823a82ab) (w 0x120a1fec3e10c96 0x6442381490ed6 0x19d42fd838f098e 0xff4218804b104a)) (q (w 0xfc40aa80df01c6 0xff605188370b22 0x15c073c22101cd 0x55407183fd0246) (w 0x1992091c8791182 0x1d0c3b5804f044a 0x2dc3c1841702d2 0xfc40aa814901da))) (q (q (w 0xe3c2638019108e 0x28c41b86750bf6 0x13c27e4225904a 0x6442387430ed6) (w 0x34c3ce8169104a 0x5540a48123044a 0x21e433a838f098e 0x268a091c0a3106e)) (q (w 0x5a4289851b03e6 0x211c0aa814911ce 0x19d42fd84c70032 0x21d4460825910c2) (w 0x20dc1c7812309c6 0x1d0a0f9c8790146 0x21d40f9838502d2 0x211c0aa812309c6)))) (q (q (q (w 0x20dc43c838f0032 0xcdc15c41238146 0x55626c85610592 0x256a0f9c43908d9) (w 0x84c106422582d2 0xb0c4ab8632841b 0x10c416c857e8427 0x100a19bc1c301ae)) (q (w 0xcfc2e043fd8a46 0x27219fc41908f6 0x69204ec215073e 0xdac02041a58a0e) (w 0x46608c86e08083 0x3fe09580ff0ef9 0x266c04f80151065 0x20d449886ef12be))) (q (q (w 0x5602d830302b2 0xd2c1d1836300f9 0x1cc0288093011a 0x8840588a3480fb) (w 0x3a405b807c813f 0xa6c04f832d0c5e 0x187c00a8159053e 0x4c43c487ad089e)) (q (w 0x1e4370852086d7 0x10541ff87910f12 0x48c30788390b12 0x187c419837f0c2e) (w 0x20a40b487ad0e7a 0x1e60288003102a 0x9743c4843f0105 0x18bc058809f01d6)))))) (q (q (q (q (q (w 0xe7e2d58169073a 0x28d2241c41507fd 0xe8a259c77d043e 0x234127834b065e) (w 0x1e2407080cd1286 0x1dc2188145028e 0x97437082a50106 0x16ac24187910966)) (q (w 0x20cc1bf8079073e 0x185c09188150c3e 0x1cf42fd860f1072 0xb1441481690f5a) (w 0xd2c034407980f2 0x7dc034c6570126 0x386370826f049a 0x1a60d9820900d1))) (q (q (w 0x183c41c83cd0d39 0x53420b80a70bf6 0x51605b87750f22 0xf3441986010d39) (w 0xacc3b082151072 0x38414080a7028a 0x1eb40b480b1065a 0xdac3c8814d082e)) (q (w 0x2dc3ba88290172 0x116441540e18032 0x106c00a8791079a 0x20cc091882900f2) (w 0x187c30b86211072 0x5a4070873d0c1e 0x5605b87750f5a 0x1e613986170559)))) (q (q (q (w 0x187c15686790561 0x5160e0821081c3 0x7de2c582730b36 0x516139858b0289) (w 0x11f40c2833b0d85 0xe04269822d1056 0x128440a882d01ca 0x103c41a86ef0922)) (q (w 0x5641e68149004e 0xaac13e81f71052 0x51415981690e6a 0x7de13986190f5a) (w 0x192126c65b00c9 0x1840e6427d8dc2 0x142c0e481870406 0x9cc03241879122))) (q (q (w 0x119c23082ba8393 0x1ca442086ea839b 0x80e44285dd06ba 0x5ce446862702e5) (w 0x209a162c4650d41 0x1e3a196c8770dde 0x1f521a5c7990dde 0xdae3d4815901c2)) (q (w 0x6562c684f30329 0x61c37c8495056d 0x78c24c8355026e 0x1b8423e8733098e) (w 0x5240b480a902f2 0xac415587730faa 0x20641678195012a 0x1b04391889b065a))))) (q (q (q (q (w 0x1ac444b898713c6 0x1ea41ac80c90796 0xeec00d861f103a 0xefc1b5834b0876) (w 0x32c051841511da 0x24c41fc8821075e 0x61c27641959196 0x1ab41348195083a)) (q (w 0x10ec06483cb0d6a 0x584399834b0ee6 0x232c1ac816902b2 0x32c05183af103a) (w 0x206c24c84c71262 0x2064032863d09ba 0x61e1fc88210c3e 0x10e42ff82411109))) (q (q (w 0x38432d8281065a 0x18f426e881b030e 0x1ea4465881900ca 0x187c49880cb0146) (w 0xdaa0c3c3f91042 0x97404183710962 0x17643c781590dd2 0xcb421c85ab0bfe)) (q (w 0x1ea40c3858d0b32 0x28c1fc88210c3e 0x61e46589310196 0x5640a881330a1d) (w 0x1ea42ec878f1162 0x205c2ff84150c3e 0x15dc1ca8773122a 0x246425085a1104a)))) (q (q (q (w 0x4ce30f801900ca 0x187c099891911a9 0x192099c1871042 0x61c4a681958b12) (w 0xade02a89988483 0xb3e15b80cd05a1 0x39e2c480b101cd 0x20cc25f80191085)) (q (w 0x1bbc07382d108a6 0x39e144806512be 0xab40e0838b0f89 0x210c31085a10566) (w 0x26fc41980a70352 0x27c168841f08a6 0xd564af85890dde 0x97413880e70efd))) (q (q (w 0x26fa073c0650dde 0xd54168877f016e 0x257c37780e7013e 0x19da073c0c100ca) (w 0xd564c782730c2e 0x3bc073c0e70695 0x9041968055056e 0x61c032835510ea)) (q (w 0x39a1b5c1330dde 0xb4405880eb059e 0x904196895f06d6 0x61c032835510ea) (w 0x1712073c1330dde 0x16ac1ac83bd04c2 0xdf4144843f0bfe 0x1c94134841b03b6))))))) (q (q (q (w 0xdae44d871d113a 0x1b5c0ea82e9026d 0x21441d584990a4e 0x31c419838f098e) (w 0x22740b7836b01b6 0x76c38e871f06ee 0x1dfc2ff841b1136 0x584421873f0696)) (q (w 0x5240b6816902b2 0xd5443a85ab01ce 0x1942c4825910ba 0x4cc3778865030e) (w 0x20da063c241065a 0x51415940db8146 0x17fc2ec40e784e6 0x1da43ac87570e92))) (w 0xfcc1f680e701b6 0x196c3688755085e 0x4ce30f816701c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17614360247762339142214889415664353284),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,75263528292709869007544406),(12,225),(15,103366240837765),(19,1153060607593250997),(20,9482599339720264851589),(23,6653437518339196800118881595760708),(25,19185017532748789600633554892381428970491161101379034101121090),(27,7416280251396549492752),(31,12101532530700077006865),(32,126457260597391),(33,972869339471618183),(34,77377155985465733974646885),(35,9076770979996205637767),(41,62871558931741709610090631),(50,180),(51,1335399),(52,472945991415284149890908749956),(53,2596457951153642108186761668198448),(54,9187203712368526491735),(55,389300641935207681905832873525591345864708),(60,1139547607674560672),(61,316950433490362762368092078140),(62,39881383628527908515178591336019402887),(65,38690238463179048140537916),(67,2596462900193347126100833872257032),(68,67102393539577835217404049),(71,1143983581094977623),(72,262472608284899501994368229380),(74,9445881480412166070425),(77,38690312263664492459253833),(78,8892235955024707068039),(79,1121499673456222355),(80,837758051981418645),(81,16912449623),(86,126112335646474244),(87,316950432973885457349906939977),(89,6936791010669057196179),(90,7416311779893550694533),(93,1148557008704086178),(94,6973684494967648698500),(95,8892371098750474723463),(97,633902378211998707192077582498),(98,1787976885251268612),(99,136899466231880),(101,2072663),(107,4612194980717128130630),(108,7896021713497137275014),(109,16913186940),(110,136905372786904),(112,9187564020683305664672),(115,9445872508948314341536),(123,38690238350587407718678548),(125,31435797966662247714988040),(126,1148554259388268703),(127,3854123339115988052188070795157644),(132,131956832010345),(133,995397782834733202),(135,9408979025203304472738),(136,117658348609669),(137,4665268683392963970630505136906269),(138,940889139211039346190545813541),(140,5213094308323245444965824214474888),(143,9408965512753543889007),(144,314474553079809160784370016273),(145,138550613057660),(146,1966243),(147,140204712566936),(148,2531778426083681900221251404773470902758985703825022189634),(150,13208332683068834390054),(151,188022797295635),(153,75264524416894797863911496),(155,1612345848116297798),(161,135802303979668),(162,1139543209024037026),(170,881451090814218365713643020294),(171,716156463324733575),(173,846776246755074181),(174,62871669742819338093822097),(178,1153054008375746705),(179,1153054007906115744),(181,131951597060145),(185,519972726879272356978646113895266250145836),(186,1531292599292977172),(187,316951037621258201802096492582),(188,140204444549301),(189,4612194980717128130596),(191,80273342496881),(192,16644014167),(193,12148039837),(198,11544076420),(199,132506789404744),(202,2040053),(203,15436464295),(204,15436406918),(205,316950433490434823810420719689),(207,103669226418648076113223748),(210,111225898334040834915770413),(211,14056905430107817664580),(212,4685909894469454577684),(213,60755828093969965861945479),(214,1153061708313116862),(215,314474553079782138636379930655),(216,34155954847771458196283460),(218,2576175538829759688598220408610874),(220,106390158108042179981795401),(221,1153024871183458464),(222,131953946140816),(223,16644964457),(224,134153036587189),(225,4612194980717128302665),(226,102266259734690),(228,2072765),(230,1004420928095117412),(231,348491517859483578445878984943137941930146),(232,138000857333908),(233,136347965382729),(234,309521885896220999690804895773),(238,9445881502405955821775),(239,10805313566),(240,16643596357),(242,13208337187766832455727),(244,631425288912419899384035377314),(246,1144037465621446861),(248,140749233774752),(249,115457138711705834492715055),(251,9335137986467121537110),(257,285858029665093445140388143360172914603925052773056556),(262,1085469776657268881),(264,132503634845858),(265,316950432973885458450022629449),(267,855787295105867929),(269,4538385488073689104457),(270,1116980129031184516),(274,972888030699503761),(275,3800484190580187103254),(277,8892344052960837501087),(278,103366241058964),(282,9445746379021085851807),(283,552159947759742781653015560224),(284,1351821),(285,116010624778388),(286,15237479035876493942854),(287,38690312209626244867350601),(289,1121516718168203417),(291,15680241426590515904529),(293,871548477452536443168008413201),(294,140203907104928),(295,981888634763567250),(296,16845856949),(297,1139547607070408852),(298,4990042280206309504228332823298182),(299,1144037465621373086),(305,279808000370424893023302664236),(307,1531277205123473481),(308,3547423),(309,6678505071188846551193),(310,16980074677),(314,63477289746030768632359938355274260548),(315,3800421137436625059871),(317,633902378027508749007809142960),(318,12685000866),(319,614085967227374159194388357136),(321,1720445434923434043),(323,14020102025499227414588),(327,1884387),(331,316950433490380775666418786364),(334,316950433490412305812283867209),(343,9445881487010175377561),(346,14093884498193834369118),(347,7969898751339229552775),(348,3911083585281550499844),(349,119860593524836),(350,9002898420463094104198),(351,896305396087570564),(352,12987084357369814827088),(353,940873120095289141425452318793),(354,1148554259388358860),(356,107599010100150317097787465),(359,594276508267553502920076091524),(360,131951194325124),(361,16643924073),(362,13423386789),(363,13691822212),(365,12618036865013211799574),(366,99135754595081671299113028),(368,119687567288493311217205314),(371,277332120254906593983395643436),(373,56826647007791321735487001621160362056),(374,12027736550504854511622),(376,140204444623079),(378,8043748802220925706402),(380,1157564758922084448),(382,262470492369526738817313333252),(383,1144046262788145343),(384,314470926228392185669124931588),(386,423388948346355732),(387,2596457945410654106147172475437094),(388,106390195064580722184020041),(389,27808245658989524815085576),(390,3800421137436625059862),(392,12101532530700077023249),(395,609136927743874817037295599753),(398,8560262138234951237764),(401,15053020595190753755202),(403,923326993851793540),(404,1004404982089482395),(405,2576175538829649066685521579229232),(408,115457138711704185628008527),(409,38388006967745193089622047),(410,277331515939669825596911108140),(411,606655909176758488453719269449),(413,15385052987366524395556),(414,14093884498193834369086),(415,940940820051944596190494703693),(416,114852675792884723244965917),(417,129661279064764051601522700),(418,8560262140434176327816),(424,633901773896676373162593058976),(426,1139547611030290613),(427,1477242805083996177),(428,67),(431,124825649582289029129879566),(432,9408924967162288111778),(434,8523368657784918950023),(435,16980295832),(436,136355548831817),(439,42374213577184149730500987348122329238),(449,138554573168812),(451,138554371571884),(452,1085487370991116421),(453,105015844151461),(455,1121523864993964185),(456,1720445434923302971),(458,1098977826827378841),(459,9076843046387410083975),(461,2596428234849711257023324615229513),(462,7969808679346279424133),(464,1612345298226176073),(467,8855446084306689687696),(468,1080987069898621072),(469,196819964190821),(473,77077322882042025806602388),(474,7969961813278951940243),(476,13208422760010325221414),(478,389300641935232441916208542080267184160785),(480,1531279404482240532),(486,1144031963700273247),(487,316941969976585269989035212822),(488,3481957),(489,77077913330979720920457388),(490,38690312250162490408476734),(491,1153060604975915181),(495,999917878962077846),(498,3121521),(510,2576175538829833561149506041954362),(511,4686035998008136040479),(512,126941712488478997090025498),(513,309519165997544756919495245870),(514,1153024869572796561),(515,2576128492272046993798201285656620),(516,5152341173534668555024111376777366),(520,1878069770399211546),(521,108505815185863076356096080),(528,15237474523479968129046),(529,4686036005155297280032),(530,972865490711134341),(533,138553499295900),(534,38388006967746293204910118),(535,136905372664009),(542,109961162588188),(545,972895727683575944),(546,945889557894546089565005430863),(547,38388006895682650913603616),(549,314470321470415540720478142508),(550,490926998093676572),(551,1153021021282099345),(552,63145550654552837115972674720157630532),(553,968384431541919879),(554,7416311777694326096007),(555,111225898279994892219064337),(557,6936768499818081542297),(558,14499618272979467206722),(561,74961075454363176883257360),(565,463926293131092041),(566,14093889002893778599983),(567,2854842513474000290230970966614326052985897118),(568,633902378359595187675495399568),(569,534855084371945943980223701127),(575,316951037953272569682679283744),(577,572025878663004191),(579,63145550654552837115972674720157368356),(580,9408965508356101619902),(582,56494725401866776042316108800003833862),(584,139104932995303),(585,77380661420849018577494191),(587,316943179013094359008501432393),(589,711654512695975969),(590,139104932782233),(591,62871559003799853940744334),(594,7932820615056929751176),(595,111230030418220847813369929),(596,13134590746619500068900),(598,1148554810553344153),(599,2596457948433448315573355990876228),(603,9445818464106941358256),(604,38388006967740244951531551),(605,140754468700341),(606,9408911461862038323398),(608,33854018585804027250196524),(609,8781695141207319584934),(610,9076870067984168173734),(626,1860047126223708230),(632,63140865380791356107833936900438474781),(634,1121531563320606901),(635,126037453485805520191979593),(636,14020097521898996146268),(637,99135754595077822269685767),(641,911162558709727164258098880589),(647,9187564019582518952095),(650,1080973868241920017),(651,3547421),(660,3547409),(661,1121530463137751241),(665,981897982155816976),(668,38690312263674938155261972),(671,1148555360645005502),(675,77380587606836832189563040),(680,120958427046041),(687,75564874335441879278280861),(690,3350797),(691,3350817),(697,1130522268155822230),(698,2596457951153642117196160751599696),(718,9445854496202495418584),(729,9445579744735697084576),(731,16107765865),(735,1008928926440464542),(744,1153060608667254972),(747,1144050660901134433),(752,8486403073003550941265),(753,139650795937950),(757,10201579644),(770,3210030721795574898692),(771,572025878663061577),(774,1148554810553540761),(781,633900866870027045895014727834),(790,1787965337157812228),(792,1035908187637710950),(793,13134568226422474448969),(794,3481969),(795,13208364209916567248966),(796,38690238422648850383183908),(797,3547447),(798,1153058410315186357),(800,83572682702980),(801,1008886589873487968),(804,1098977826827305097),(805,999917878961578119),(806,136354073264332),(807,1157562008867946598),(811,7047444454062500708488),(812,1098981675319574661),(814,8117414168678689382548),(815,1032480683002407281767987511332),(816,102767845067539694981455954),(817,99136086640987943144554504),(819,881516073602648979636755333188),(820,1842030525603495980),(821,131957301944485),(822,126037453485805520191979588),(825,188025011888159),(826,1153058408234393753),(830,126035128889807458127323172),(831,1116963634611494999),(832,102266460979345),(834,1612358493171146853),(836,999917878962077875),(838,14093889002891899527230),(839,123314603042287727034376258),(840,609133602681357510002217107588),(841,37783470270965980770877486),(843,136351925542928),(844,633902378470248625024578281678),(845,131957301944492),(849,633902378470284661517708673212),(851,11879620740),(853,14093889002892771991583),(855,9408979023553700995234),(859,14093884498193632993367),(860,75264635363066668051726432),(861,9076798003793396162710),(862,140200551743650),(868,3514721),(869,107599010140684363347304516),(871,1121523315976626377),(872,105014904504479),(873,1153060609405190325),(874,2596462900193605457090606491222064),(875,14020102025497213886493),(878,1148557009576886460),(880,103915996954786),(883,2941239),(886,2271904730338006202848682145497134),(887,136905372541081),(890,2576128491667288936085707345477676),(893,4686036006804967432286),(896,4219236426773901261026380756336772),(897,109961364504585),(898,21269940112270350741262677988163846176),(899,2072739),(901,2596405950115430860254854288506888),(903,1819512527466643500),(909,1783483730447679532),(916,262470492037476332793191841836),(918,12987084357369814827040),(920,1117025213370474697),(926,9445588749185166082193),(937,9371954918371362455710),(944,9445881487009235861649),(958,7010609527005029589137),(964,689133764974657566),(966,1153060604640207001),(976,136905774579814),(979,1008926177124515936),(981,9445579741985777082516),(985,9445881521099197178046),(987,88520954478620),(989,1139547611433017497),(990,122408425186410819356295234),(991,8191327264457341788313),(994,135802303979684),(1008,123160067047452),(1013,69823657410009289765077124),(1014,1148522921024987298),(1017,1144046262788145329),(1019,4686036004055785652256),(1020,2596405950115504615703200405790728),(1023,13208377720165357969481),(1024,134153036538019),(1026,1153058408234557621),(1027,134152566628500),(1029,9445881518900173586555),(1030,1139543212715376797),(1032,15385161086952056324156),(1033,15348127970173423058976),(1039,17614238560735380225211535125561524228),(1048,911162558709700142109169156143),(1069,9298240000214143328352),(1075,1116979575516307485),(1078,188022998622239),(1087,12618036868861838114889),(1090,14093889002893778599998),(1091,14093889002893778599967),(1092,188022797295638),(1096,3416421),(1097,1148555360644874399),(1099,3383639),(1100,136347831378029),(1101,1720444885033295903),(1102,3416445),(1103,316950432973853927203907534880),(1104,316950433490412303613394911312),(1106,316950433490380778416003194912),(1110,9408839395470833500310),(1111,9408812373322977501337),(1112,9445633785175398924304),(1113,3383679),(1114,3137917),(1115,316951038064065624115620855868),(1119,140204713124072),(1120,16443154556),(1121,141303955292256),(1124,1121515614495309896),(1126,14563409992),(1129,614085967227374159194523598993),(1131,141303955308668),(1132,3449175),(1133,88520954478622),(1134,140204712886453),(1135,14130782489941484732476),(1136,316951037953331118127237005344),(1138,64987179143083960426365063),(1139,17248010364),(1142,3416405),(1143,38689205319407381254897684),(1144,15200554017583746646048),(1146,316941969976585269989035524128),(1148,3449173),(1150,8191327264457543041159),(1152,911162558709727164257830043665),(1154,136905774579798),(1161,1153058410180911319),(1163,2072821),(1164,16443310152),(1166,7933005284632488460420),(1168,1153061704151851161),(1169,968389929234120836),(1170,106393183441624262893076512),(1171,14093889002893778731102),(1173,77380661420849022000152751),(1174,136349240836228),(1175,119310501748822),(1176,119307279974472),(1177,12101532540045925842961),(1179,9408947495606993428642),(1180,38689205310393583990472724),(1181,1396172513494843414),(1182,3514709),(1184,138548666441821),(1185,7674638256168252850309),(1186,3383655),(1187,2941285),(1190,140204444647640),(1192,1531292598621413396),(1193,314474553079800153585719410768),(1194,972877035851686024),(1199,7969898762884168753285),(1203,9335065910729866739860),(1205,3449161),(1209,128453091209504457470115888),(1213,1148554810553540809),(1216,316950433490362761267774980128),(1222,15385071003414905454660),(1223,139104933036248),(1224,911162558709718157058575302673),(1230,316950433490362762368091914272),(1231,316951037030912844150103130144),(1232,2596428235151942702909336152440840),(1233,2596428236965589709276756016758816),(1236,1531279404817858633),(1237,12987449150588899262496),(1241,4685909894469454970900),(1242,140750106255527),(1243,7969961801733610020999),(1245,1080973870121197640),(1247,972865490711117959),(1253,38388006967734745581199380),(1254,38690238463185095320289300),(1255,15200693646215699202068),(1259,1531292598285869076),(1261,2596428236361126799469441429405728),(1264,13134550210374361751588),(1265,3481959),(1267,3481929),(1268,900799097895395409),(1269,1540300898059345990),(1270,1134992876326625373),(1272,9076770979996205047831),(1274,62870046267194771252543621),(1275,114852675792889672457035868),(1276,1032491865676995744923000807516),(1278,1121531562716496053),(1281,1531279404817784852),(1282,13134590746619634556964),(1285,12581147876616525348872),(1287,136904298913973),(1292,9445881516150320775343),(1293,38689205310397433220685853),(1295,972864940955320468),(1301,1121499673456427141),(1303,2596428236965737314760591606677542),(1305,3800443658183540654100),(1306,1121499673456427156),(1307,73752444805181622010978437),(1314,12550709380),(1318,968373436022988947),(1321,3449189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755177 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c40080bd100d 0x1d8c2c481330022 0x224a003c0c700ca 0x15b4367401188d2) (w 0x17fc21c80f6817b 0x29c12e8a348267 0x28c20a8133088e 0xd9c46687690aee)) (q (w 0x10bc0bc863d0eae 0x187c3aa84e3100a 0x1c0a480c700ca 0x61e063876302df) (w 0x76e2ca845f0d75 0x257c1da845305a1 0x9664df82d08483 0x8b2120c3ef0481))) (q (q (w 0x9cc36e88dd0cd6 0xcb60c3887285d3 0x56a1a5c1230ecd 0x32c416418b8316) (w 0xe7e065882886d7 0x2ba1d1c019108d 0xf72057c50109aa 0xefe16c8431075a)) (q (w 0xf2e3018415015d 0xf2a05ec0bd0a55 0x35e0e180d7077e 0x27d21dfc0cb0ee9) (w 0xc418043dd82d2 0x10e44f586b71112 0x224444e84868603 0x10e424b43f38a02)))) (q (q (q (w 0x1340aa441d875e 0x13644f383d10626 0xb9c2e241558596 0x1c5c44286b708da) (w 0x142c34f893d1166 0xebc1b9829d1352 0x10542d58439083a 0x209c1e582f8853b)) (q (w 0x215c26e84e110ee 0x28c2c785a30b42 0x162441c83af0196 0x21dc1e5885685cf) (w 0x209c1d780cb0146 0xb9c1fb884907f2 0x137427a42e79072 0x1da417382f98b1e))) (q (q (w 0x32c0ba80a285cf 0xb9e17380648627 0x235a20ec065141e 0x137442b887701ae) (w 0x163c33a83f1071e 0x1074424806505ce 0xb9c05e8769104e 0x224444e845085cf)) (q (w 0xa4032441d8a02 0xeec00d83008053 0x225c45988f9025e 0xebc20a870d0e26) (w 0x181c21c86030a72 0xc0626a84f6825f 0x1c7412289f1110d 0x192217c2890cde))))) (q (q (q (q (w 0x674217438f871e 0xa9c07580d30f26 0xf0c053823b045a 0x61403285630ac2) (w 0x23e452984a90946 0x107417384f90e26 0x14042c785fb0c1e 0x67641d80dd1086)) (q (w 0x6741e1c67500c9 0x2f441d88170596 0x107606a82d0833b 0xe3c26380190339) (w 0x107c00c87e0833b 0x1d620cec19d081e 0x1d620cec19d0032 0x6760ce83f107d2))) (q (q (w 0xfa626e84f500c9 0x6ec116442f8b1e 0x1ddc13880b70382 0x5a43b044518f6e) (w 0xd5c2e3873704ba 0x17f4345871705ce 0x2bc4c6821b127a 0x1ec4228841f1352)) (q (w 0x162428082cb09b2 0x107c3f0445180ca 0x17ec22cc0af081e 0x1d64217884308a2) (w 0x23340ce8829075e 0x116441d442f9076 0x13844fe806488a3 0x163c228881708b3)))) (q (q (q (w 0x210c0ce8829075e 0x6762fd842f01ba 0x674228c1950b41 0x67600c858f085e) (w 0x10be29886bd0a7d 0xe7e3dd849d073d 0x1d642c3891306cd 0x6741d188c3073e)) (q (w 0x26dc168419d8b1e 0xe7e20e87ea86cf 0xe7e1cf80cf0fd5 0x1076499833b0d15) (w 0x214440c837f0905 0xb4401a814088c3 0x109422183b5049e 0x13120a0c15901a6))) (q (q (w 0x35c3c740398072 0x11b63338064849f 0x141c36088b302e5 0x228423d83390762) (w 0x29c21881cd11de 0x34c21280eb073e 0x1054230879502b2 0x16ac2ff812506b2)) (q (w 0x214440c837f109a 0xed400f825882e7 0x5844aa80b704e2 0xbec01c8364839b) (w 0xe61da80ef05a2 0x5240b489e90901 0xf1c3c4803884b3 0x27a424d848085f7)))))) (q (q (q (q (q (w 0xbec212839d01a6 0x17fc493851904b2 0x34c2124259839a 0x10c41cf824f02b2) (w 0x22cc364889b04b2 0x49427c870d0e2e 0x1fcc0a08216849f 0xe7c01c846705fe)) (q (w 0x163c0ac8243084a 0xe61f880dd024a 0x10fc144814d08fd 0x1e6406980388283) (w 0x5cc127877f0282 0x16ac0328415039a 0x6742c785d50bfe 0xe61f880dd017a))) (q (q (w 0x163c0b9c60f08a1 0xe61f8803905ce 0xe4091c12300c9 0xe540324039893a) (w 0x109c1a8857d0487 0x1eb40b082790a8e 0x1cd420283cc849f 0x1a2c361835708f6)) (q (w 0xb2c1bf87ad0602 0x1cd212cc6010baa 0xb9c1ab82e9002a 0x105c18082590d16) (w 0x93c1df806504e6 0x24c441588330596 0x185c4c780cb0922 0x6742c780db0b0e)))) (q (q (q (w 0x55438a40db8072 0xf2c25782c306ba 0x105428082cb0386 0x5561bf84db0c06) (w 0xbe4127c8331056 0x1940ce8039105e 0xbc430382e684b3 0x1cf213cc259033a)) (q (w 0x1d8403282e98fda 0x24cc39f816905e3 0xeec30786a513ce 0xebc2db82cb05ce) (w 0x67442884150c0e 0x9e4092825907f2 0xba6174876085f3 0x73c2d48151046d))) (q (q (w 0x7c4148842f0ef2 0x974370826f04e2 0x1ce40bc85890b1e 0x1de20e7c60f05d2) (w 0x1e5413581f19436 0xacc14882930716 0x6740e781c1055a 0x1e520e0c60f0b12)) (q (w 0x7040ac816103e2 0x181c1d782e70796 0x96420a819d0c06 0x36c17c8279024a) (w 0xebc1e541c1833a 0x7060e08064839f 0x7c620a812f09f1 0x564149840508e1))))) (q (q (q (q (w 0x53c3b08732846f 0x10ec06483cf0292 0x16a412e82370f1e 0x14dc3d489f70b92) (w 0x22c43ea42378c06 0x1e3c49081ff1322 0x1c5444b863510da 0xb9c30782370e1a)) (q (w 0x20644dd85b703e2 0x10541d785370c06 0xfe40e081871262 0x70606d819d0b1e) (w 0x7c417389191299 0x205440c8187033a 0x8de2c784590072 0xb9a127c82f049d))) (q (q (w 0x163c127860702e6 0x8dc06e8039033a 0x55201cc0db0382 0xe43b1819d0ebe) (w 0x19430b84ba81b7 0x37601c80db0ece 0x10fc381844f0e91 0x1a2c361847b0cc6)) (q (w 0x136c1bf83030e9a 0x9cc18041558c02 0x103c03285eb02aa 0x1d9c30b82cb01ba) (w 0xe43b1819d01b6 0x163c1f480390eb6 0x16741f6875681b7 0x13842c386170196)))) (q (q (q (w 0x37601c80db0eaa 0x13842c7863d00c9 0x55601c80db0eaa 0x36c0c381f10eb5) (w 0x1d9c0aa860f05ce 0x3760ce803901ba 0x1d5406e80bd0ead 0x19201cc03901b6)) (q (w 0x45433e40bd946a 0x36e20a8501113a 0x1054336825d1021 0x13e40d380ae81bb) (w 0x45616584d50a02 0x1920aac5150e7d 0x29c189417382f2 0x17040da85dc82f3))) (q (q (w 0x16ac1ac87170e46 0x1a7c459893d0506 0x1c341bd8128833b 0x140426489f70aea) (w 0x4a62d584990a36 0x106423b84130065 0x126415a83310252 0x146c28085ab0992)) (q (w 0xebc20a83ba8067 0x32c4a880a28253 0x6d61068942834f 0x157a0e0c27100c9) (w 0x7c6138821f0516 0x13e2106c4c90d95 0xce3018033116a 0x8de1ba843708f5))))))) (q (q (q (q (q (q (w 0x192069c0d3143d 0x1044394424f8cb2 0x9ae26f84c284b3 0x192138c2ef08e5) (w 0x88403240b7816e 0xb6c00d80908443 0x225c094817504ce 0xebc36186c111da)) (q (w 0x5d611780648123 0x192117c23300c9 0x99403242318462 0x99613780648467) (w 0x192116c22d00c9 0x2e403240b18162 0x88e11180648173 0x19210fc21f00c9))) (q (q (w 0x230403242298452 0x9be4aa806484cf 0x1920b3c16700c9 0xf5c032401f803e) (w 0x9e6330806484e7 0x192145ca3700c9 0x19b403242e78e7a 0x36606c806485d3)) (q (w 0x192177c64900c9 0x1abc03242f991ba 0xbfe227806485f7 0x192180c6d300c9) (w 0x9c03243398cba 0xd764af8064804f 0x1921caca2b00c9 0x1eac03242bd857a)))) (q (q (q (w 0xefe52680648777 0x192129c25300c9 0xed403243cb900a 0xe761ce8064876b) (w 0x192093c12700c9 0xecc03243d78f8a 0xfa62a880648767 0x1921e9c3d300c9)) (q (w 0x259c03240b38166 0x50e0a1806487db 0x192136c26d00c9 0x60c032422b8456) (w 0x101650780648307 0x192128c25100c9 0x8ec03241d183a2 0x56e0ad80648477))) (q (q (w 0x192120c24100c9 0x39c032434b8696 0x386070806481cf 0x1920fbc1f700c9) (w 0x4640324015802a 0x1e603c80648233 0x1920c5c18b00c9 0x27c0324145828a)) (q (w 0xd561aa8064813f 0x1920e6c1cd00c9 0x37403240db81b6 0x1960f8806481bb) (w 0x74e43d81d31045 0x146c15a8283080d 0x8b420789f883e3 0x9741f944078672))))) (q (q (q (q (w 0x9f21f9c501080e 0xa8c0fe415d82ba 0xe1423144078522 0x58c422441186e2) (w 0xb4c42983f30cfa 0x1cc418c4163816e 0x17420c7c823031e 0x2ec32683470692)) (q (w 0x180c2eb887903ba 0x77643987c70bf6 0x21e447380bb0ba1 0x140405dc5d50f8e) (w 0xc660a782070e0a 0xe7a1a3c4690f7d 0x1e6c18c843102b6 0x61412e8765068e))) (q (q (w 0x1bcc44e865f0b92 0x1f1c05d85010a8a 0xbcc10384d70a6e 0xbce0b6835c8177) (w 0xa862f782a10bf1 0x17ba1a3c1690499 0x104e2ca85b908be 0x8ba051c0cb0145)) (q (w 0x5da20cc5690aee 0x8ba0bbc43f0512 0xfa43c04427814e 0x113e207841f085f) (w 0x82610481690551 0x84e26785010425 0xcc22cc603082a 0x81c36a4033882a)))) (q (q (q (w 0x134428d8601070a 0x11840fb883288c3 0xe441680191052 0x5a439a4461906a) (w 0x20a421f828908c2 0x24bc27344618032 0x241401c898f117e 0x20dc23088351072)) (q (w 0x118441c8905021e 0x43e41a87ad106e 0x10c4132829907a5 0x29c0ca82e9045e) (w 0x1b1c501818508fa 0x1a2c4f388ed0676 0x134c1c082cb007e 0x20b429b816f1056))) (q (q (w 0x123201fc1490072 0x13c4171808b0236 0x1c2c29488ed113a 0x1b34361851f0a3a) (w 0x12144d189db009e 0xe1430184d11262 0x20cc228822f840e 0x1dd439a8415007e)) (q (w 0x1fbc0b081690c1e 0x644148039105a 0x43c41a858d0292 0xe040b78832807f) (w 0x1cd420d824b0902 0x20d40b081690eea 0x17fc09883cd0292 0x43c44d87230d92)))))) (q (q (q (q (q (w 0x64414803f1072 0xfc0ac8790807f 0x280c0c28426807f 0x20a2087c8ed0676) (w 0x712171c019082a 0xacc13981eb037a 0x1e40fb81c9002a 0xfc3d682530c2e)) (q (w 0xf5c2284079906a 0x20cc0de822f0716 0xb8c01c882d0fde 0x1cd40a88079106e) (w 0xab400c8829002a 0x6f601f88350566 0x20e43c8838107fd 0x14dc126850f02de))) (q (q (w 0x6441487ad037a 0x1e441b82e3007e 0x6f641a80150e6a 0x134410383851345) (w 0x187c41c88330a36 0x5440de85fb0c1e 0xe441680150e6a 0xb8c41a80191052)) (q (w 0x20aa00ac079106e 0x20b43f7882f0066 0xce00c88290072 0x183c41c861f1066) (w 0x6ec03c8837106a 0x5405e822d043e 0x226a00ac835007e 0x1e442d585ff11be)))) (q (q (q (w 0x1eb414886d11072 0x3c20dec25d106e 0x11442bb819505de 0x17141f2854283d7) (w 0x253441c85ab0a36 0x180c0a88385045e 0x20cc0ff873509a2 0x6f407082b105ce)) (q (w 0x20a401c882d0fde 0x20d40ca803f0032 0x97403c883705c6 0x5413287ad04fa) (w 0xdec10281f0837b 0xa0c20189530a7a 0x18d415a8331086a 0x171438687151166))) (q (q (w 0x6441487ef105e 0x1e441b85ab05c6 0x20b426888390a36 0x187c41988350072) (w 0x78c0de85fb0c1e 0x1eb400a825d04fa 0x8441594015906a 0x65412181c1043e)) (q (w 0xfc3d688330c3e 0xcc00a8775106a 0xce03c8837106a 0x20e430785b30129) (w 0x2dc10f822d0066 0x1dd40ca82430382 0x1eb441a803f002a 0x74420c8470802b))))) (q (q (q (q (w 0xfe11082308067 0x8aa03cc0150ead 0x804418415f82be 0x7c6308892a837b) (w 0xf220c0c6030301 0xb9444b89450c6e 0xb020fbc4370a3a 0xb4491422b86fe)) (q (w 0xf1c16c82ed07ce 0x3a2117c5970956 0xbd2121c05101aa 0x212a129c31506a6) (w 0x5a424f42738072 0x208c49888fc8523 0x173a15ac0d5078e 0x28a160c5cd0d36))) (q (q (w 0x16b414342e38c0e 0xb962658632850f 0x1d8c393816b1201 0xbbe20a89ec85db) (w 0xe1417ac1510909 0xc941978428862b 0xf5428d8842864b 0xf0c41e85fb0c3e)) (q (w 0x20ec2d588450072 0x1274422432f8512 0x34c3c9832f0246 0xe2418d432f8172) (w 0xcee30783c28663 0xcbe1978849108a 0x5419783f11089 0xed4496432f8032)))) (q (q (q (w 0x10140b683eb0713 0x245c0e482308793 0x27c15383b487a7 0x190c42283f10786) (w 0xcbe00a832f0792 0x192c39b84310241 0x114c077881700a2 0x13e441d412181aa)) (q (w 0xa2419e871d113a 0x1ddc20f812111b6 0x212442181cd0a36 0xcec41e861f098e) (w 0x12741e1838f0746 0x9c2090c03907e2 0xb5e001827185ae 0x72417c834f0db9))) (q (q (w 0xd341a4831a867b 0x7d40fd80488693 0x9f415382990be2 0x3411d817501c6) (w 0xcf2006c5830ade 0x16041184299922e 0x484422433d8ada 0x48600c832f002a)) (q (w 0xcbe2b785830461 0x60c0b0824d0399 0xd3603387b88307 0xd3e05b81c10459) (w 0x51a0c5c2650315 0xa7e039807d053e 0x12920aac9e902a9 0x186407343a382b2)))))))) (q (q (q (q (q (q (q (w 0x1e640a0887681cf 0x5a414f43c98efe 0x2c411083d2853f 0xa5403a806887ab) (w 0x5a4001805100fa 0x1c1c073824080a3 0x1d620b877280d3 0xe0416582e91025)) (q (w 0x1b9c09b407d89b2 0x30416c8137848a 0x64c07682190d12 0x16412784cd0932) (w 0x9ac348885f0172 0x1f44118931056a 0xc0414a89b503f2 0x5241ea826704da))) (q (q (w 0x1d0420782ab0502 0x9c192875302d2 0x39c0ac879b087e 0x1f1c0a285fb0f1a) (w 0x17fc09181c90bae 0x21ec00a812108ea 0xa7c17f402790a6 0xab410f838a83f3)) (q (w 0x114c1c4424f8566 0x2c401f426b87de 0x5441c08980807f 0x106c1d180570e82) (w 0xa7e44d879a852b 0xa7a180c3ef01a6 0x22cc1808823052a 0x1e0420d85c50e1a)))) (q (q (q (w 0x16ac05c825d0382 0x37438e889a853f 0xef21c4c4d90596 0x17141be828904c2) (w 0x227436484810e82 0x5a43c080c104d2 0x1c9438e87230292 0xc041ae826f01da)) (q (w 0x10fc1c488231262 0x7c1d184150f36 0x541ac85ab053e 0xa7e05c88690242) (w 0x3d407c8071103d 0x4e409d84810322 0x18ec13486c9048a 0x4da07ac7250e46))) (q (q (w 0x1bb416c84c70326 0xdf41c2831b0642 0x22a07cc37106ee 0x1bc0d081a300c2) (w 0x18ec1348529048a 0x156c07c84810d9a 0x3d435585df0d1a 0x1e040608741082e)) (q (w 0x9bc076814902d2 0x21a41ac83ef00d2 0xa2421f83d30432 0x822030c3a30f36) (w 0x1fe2034c1690cae 0x1a43a0814f009e 0x18441184d90596 0xe8c0f1879b087e))))) (q (q (q (q (w 0x56c00f81c50472 0x99c0e4826d057a 0x2e40c5829f0246 0x48400a8003002e) (w 0x24741f140618f8e 0x3543e388231262 0xe0449c4069925a 0x160c0ba408b8596)) (q (w 0x54404580690ade 0x1e0405380b1082e 0x4841a783d7045a 0x165c0cb40f5802a) (w 0xb5c040840911ca 0xad448e844304ae 0x35404588231262 0x1e04496841702a2))) (q (q (w 0x11d405380b70162 0x1d0400a87c70242 0x9c030818d0366 0x24b2045c85310f6) (w 0x1f2067c0cf01aa 0x5844988781082e 0x10fc0a780e901da 0x48404583a30f36)) (q (w 0x1d0407a8015019e 0x9c429887b00c2 0x103c20b842e80fb 0x1364165841c8117) (w 0x34c19483e081f3 0x56405041378286 0x24b41db83bf026e 0x24c4135805502c2)))) (q (q (q (w 0x6dc03e80f91046 0x33c07a8185031a 0x21ec01380610116 0x1d040908853002a) (w 0x1364165893280fb 0x1e6c0ac826b1046 0x1c4c459896b1136 0x48c2d585c50e1a)) (q (w 0x1d0403e825d0392 0x21ec01380610116 0x1f60908853002a 0x51c39484310721) (w 0x1dc13a81d50592 0x15841d88a530da2 0x1c4c3cd868b0e3a 0x17141c48811052e))) (q (q (w 0x48c3c081e30b56 0x7240e0826504fa 0x1f1c434835904ba 0x28616584d902d2) (w 0x1df410a826d0c49 0x3d617f86d108b6 0x4de47c8a5308d9 0x24c05880731259)) (q (w 0xdc4187804b0746 0x1f1c42f802f045e 0x5a41358823019e 0x54c4d5402f802a) (w 0x112c27486d70aa6 0x159c341802f0956 0x13fc284832308ba 0x177421885190586)))))) (q (q (q (q (q (w 0x48c31285ab110a 0x1a2c042886906b2 0x4dc38986c30612 0x1a3410781c705fe) (w 0x3d40db877d0502 0x1c7409887c708ea 0x136406780a105d2 0x9ac41182cb0116)) (q (w 0x184090807d02d2 0x5443d802710a6 0x14405b8242805f 0xbc1ea80e7125a) (w 0x3d40db820f0efa 0x208c05087c708ea 0x22c03e816904d6 0x9c4298061019e))) (q (q (w 0xbe00a812110f6 0x48c1bf80e710e5 0x1e6c21f838908f6 0x28417486c3005e) (w 0x9ac41184d90596 0x33c045807d02d2 0x21ec013885300c2 0x9e09080150f8e)) (q (w 0x5a41da839d06cd 0xbe1e1861f07e2 0x96a028c24109cd 0x160c18b4061843e) (w 0xfc401c80bd01da 0x9c2039c38f0b22 0x24741ef840904ae 0x27c16880d509ce)))) (q (q (q (w 0x11d40288159054e 0xd341c7859107e2 0x1f61e1861f0072 0xf6c12b83a70635) (w 0x1a242068252810b 0xe0c11c8103010a 0x15f42c1821f09ce 0xe540ad801f00e6)) (q (w 0xbc01c834d071e 0x2e4069818b000a 0x73424e80290856 0x161f883c30c3e) (w 0x1f400282a700a1 0xe41e1838f0c3e 0x48423a8015004e 0xa9c1208822800b))) (q (q (w 0x6140e885f30596 0x1c4c529820d140a 0x2e442985010b92 0x724091825d0b2a) (w 0xd84439885f0d7a 0x9e19d82650f8e 0x17cc32582a701dd 0xf7c2bd83b7057e)) (q (w 0x180c01380cf115a 0x1af42ca836110e6 0x1e0420d87c704ca 0x724091833b0382) (w 0x10c01a81fc804f 0xa9415385e701de 0xb640d588228053 0x13c4038835f0ffe))))) (q (q (q (q (w 0x25142e285c90ab6 0x92c36186c1113a 0x106c1ac8603070a 0xbc2978872805f) (w 0x7ec15881690e82 0x78c28c81ef03ea 0xec20380ee805f 0x15cc023891d0082)) (q (w 0xa401785f10af6 0x9742ca80cf064e 0x1e040e4812304fa 0x217c3e382650d7a) (w 0xcec3cd82c50862 0x7042348107077e 0xbe013845f0466 0x8402c823b04a9))) (q (q (w 0xd605c800301da 0x11c415285e703f9 0x6640e8807f049a 0x9f4010805701be) (w 0x2e400182650d7a 0x134410389728083 0x180c1c2824b0d8e 0x17c428c852f10e6)) (q (w 0x101a021c41b03a2 0x66414785850bd2 0x1fc02182290446 0x3c40b482a70e82) (w 0x2e401a83d90082 0x11a4232802f0006 0x165442f80270862 0x1e040e4812304fa)))) (q (q (q (w 0x1f1c13286bd0382 0x77418c40278676 0xd2418d887306e2 0x214c07c8823031e) (w 0x10ac0c2802b098e 0x1ecc2bc81d1097a 0x3c40b482a70e82 0x106c13286bd08ea)) (q (w 0x72409181c10f02 0x1f1c13e80270a62 0x1e6c162845f0862 0xbe05c833b08d2) (w 0x17ec44f84ff06a5 0x93423883810752 0x7443a0842b1046 0x164011801d01be))) (q (q (w 0xf6c017802100ae 0x1af412e859508ea 0x48c20d87c704ca 0x1e6c0a682c50392) (w 0xcec0e0878108d2 0x7443d9401d8172 0x109407682a70042 0x99435e80b9003a)) (q (w 0x1f1c13e80270a62 0x15ec3d9401d8676 0x33c19383650052 0xb1408383bf003a) (w 0x8cc0e0846908be 0x9c29882650d7a 0x7619d87c704fa 0x15ac2be82a70515))))))) (q (q (q (q (q (q (w 0xd841cf85f9035a 0x16540138531003a 0x1f1c13286bd04fa 0xa54433401d8676) (w 0xdfc301841b1302 0x157405788528047 0x1e0420d80b90046 0x8e19d88730c06)) (q (w 0x1b0434989450ffd 0x2604242889f0ab6 0x217c1b7879b029a 0x17cc2fc82a70a62) (w 0x180c20d81e304ba 0x1d02013c87306fe 0x5340a8879b0112 0x9c2d489810292))) (q (q (w 0x180c1bf8023019e 0x16541ac836110e6 0x99435e827d04ba 0x7043c0841b0f8e) (w 0x8e0e481230676 0x11f4361810f10a5 0x12dc3a084c70702 0x180c4398211068e)) (q (w 0x16a42f285e9133a 0x106c3e3856b0afa 0x18b2013c14d0862 0x23bc38d82cd0152) (w 0x15742d785071022 0x8ac4ce889f0d86 0x7c4439860306fe 0x21a41ac802d004e)))) (q (q (q (w 0x534218841b03c6 0xa60e18852804f 0xb60c280f910a5 0xd1c0f8874103a2) (w 0x24b405c802910e6 0x1e6c08383bf004e 0x10c4234845f058a 0x106c00e89310046)) (q (w 0x9f409187810d7a 0x7240e082650466 0x1f1c2ca812104ba 0x7600a80050676) (w 0x41a011c02d0459 0xa61df8027948a 0x3943a084150045 0xbec12683470246))) (q (q (w 0xb619d87c70b2a 0x16d436e81d90581 0x5ec091826711ce 0xd42017c5d5030a) (w 0x99c47385b50532 0xb0a01ac5d50246 0x39401a86030a02 0x4dc389802f045a)) (q (w 0x21cc42983690596 0x1e6c0fc8740805f 0x1214218814d02a2 0xdfc3e384750456) (w 0xd63c088730c06 0x24c4016833b005d 0x540908005003a 0x105417c8122805b))))) (q (q (q (q (w 0x62c1cf402f881e 0xc9416286bd0d32 0xbe414c82fb0d46 0x1754091826711ce) (w 0x60c19d87c70b2a 0x10e06b88528083 0x2ec429404790e6 0x2041c28049032e)) (q (w 0x89448e83490e82 0xb14023882300aa 0x11c15a404988ca 0x11e01f818b125a) (w 0x24b402384690091 0x16540d9818b019e 0x60c2de842b0f8e 0xb402088730c06))) (q (q (w 0x11d4002833b005e 0x7401f8121002a 0x1b0c33e8852808f 0x1d0426381850496) (w 0x24741a2857b001a 0x1a41358055044a 0x1e043e385951046 0x10c423a80410c06)) (q (w 0xbc0168183007e 0xcec1628121003a 0x5406a8003000a 0x10443985950086) (w 0x74017802d08ea 0x54002833b0242 0xd4c3618924801b 0xe0c0c284d70cfa)))) (q (q (q (w 0x56c012802b10a6 0x1e6c0a6800d064e 0x1f1c2188469058a 0x60c2de842b0f02) (w 0xb402088730c06 0x11d4002833b005e 0x7401f8121002a 0x115c3a0400d808e)) (q (w 0x140433e81690de6 0x214c0c280f109ae 0x180c05c815b003e 0x1b0c47682788087) (w 0x247401a80ed008f 0xf7c15a864b075a 0xfc006892d115a 0x10c06781830f8e))) (q (q (w 0xb423a804110e6 0xcec090801d005e 0x8b2006c015000a 0x1a405883bf004e) (w 0x15bc4578853066e 0x10c06781db001a 0x1040c1859510e6 0x7419d802f005a)) (q (w 0x540908475000a 0x24b40ed8028801b 0x9340ac8183019e 0xcc2013c33b0f8e) (w 0x3b4411845f07b6 0x7c015802306c2 0xbc11680270316 0xcec3e383470e82)))))) (q (q (q (q (q (w 0x2e4058892c8047 0x9ea011c33b0046 0xc7c30d8349126e 0x2474398857b058a) (w 0x16544118069056a 0xc00586110f8e 0x11f2013c0d503b6 0xf8c21883ad008e)) (q (w 0x784185402987be 0xe0401482d9009e 0x9a014c0a701aa 0x38c01480690b06) (w 0x52423a80410b2a 0x41400183470e82 0x2c0c180d503b6 0x74017802d0046))) (q (q (w 0x3412681590242 0x54002833b0f8e 0xec19783e28007 0x8c06a800301da) (w 0x74017802d001a 0x5409080050b2a 0x1c5c1a082628007 0x16b42d783b906f6)) (q (w 0x2734477893d128a 0x161d78313139e 0x134428c848910bd 0x24b2005c5450a82) (w 0x17c0318053002e 0xdfc2b2811d1046 0xdc41bd868f08f2 0x18407981010016)))) (q (q (q (w 0x97410b81ff0d2e 0x21a44e685c90b52 0x10cc21883af1012 0x10ec3cd81590526) (w 0x1a9431a86a90a2e 0x1d0449e87170682 0xc4c47686c3062a 0x21ec005c8990006)) (q (w 0x2dc47785390f02 0xc1d78415014e 0x5240a8827e801b 0x105423a81330352) (w 0x79c12c4015878e 0x72c142813506b6 0x111c452879b0d86 0x11fc47083cf11ea))) (q (q (w 0x5240ac872d0fee 0xebc20a880910d2 0x5e43d84390b56 0xd6c0f380010981) (w 0x111c28081cb0492 0x1fdc23f88e111ea 0x10e42d583af082a 0x234c01b81188003)) (q (w 0xbfc1b8882301ea 0x1e6c3a08083052e 0x40a68151022e 0x20243e38869002e) (w 0xebc1e3841508ea 0x2a405584390b56 0x51a00bc87b002a 0x5740da81ed043a))))) (q (q (q (q (w 0x8cc0e08003078e 0xb9c312827d00ee 0x760e481590f8e 0x9740018151088d) (w 0x7043c0841b10f6 0x1ea011c1c910f2 0x8c3a0801d06e2 0x1e0436885ab0836)) (q (w 0x7240e0826510f2 0x10e423a87c704ba 0x7643d80030cfe 0x23b40bc821d11a5) (w 0x62c14085df0e3a 0x21e422d82a90b56 0x56423a8619042a 0xc33f8439078e))) (q (q (w 0x1892011c7c705fe 0x1f1c17f80230196 0x74001887b08ea 0x9e06580028047) (w 0x3a4075805507f5 0xf1c0ac821d125a 0x34422a40298006 0x84412880648057)) (q (w 0xab400b86250f02 0x62c368845b10a6 0x19fc116817d02b2 0x9c091800310f6) (w 0x2ac0004017908a 0x1e044298151002a 0xa410e80970166 0x9c3a08123002e)))) (q (q (q (w 0x21ec422867f0046 0x6001835910d2 0x414986a70551 0xf7200ac22d02b2) (w 0x87c128825b027a 0x15143a0869706e2 0x197c36186f3062a 0x17ec15481ff0836)) (q (w 0x14041698159055a 0x26443a0401790a6 0x1e041f980ff0de6 0xb4c0748501002e) (w 0x5400f802510a6 0x9340c2884510e6 0xaa40ff822d02fa 0xab430481230bf6))) (q (q (w 0x5600081590526 0x5e2b5857d0461 0x28c20a83af1435 0x21b40b186ac8047) (w 0x28c0118781030a 0x21140c080150f36 0xc116817d0766 0xf41484023817a)) (q (w 0x234c411837101b2 0x1d0434b822b08f6 0xf3c44b814f0d82 0x1e6c064886d0876) (w 0x183c4228015082a 0xecc1e381bb0bf6 0xebc051822d02fa 0x9e011821f0006))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c20a81811435 0xebc05188450f02 0x71424982aa8053 0xfe4273402d8d7a) (w 0xbe01c8173129a 0x9c0b081590052 0xecc00180230ae2 0x8e29b822d02fa)) (q (w 0xfa2013c571005d 0x1ba017c12b0216 0xc1435a80ab04d2 0x71c14080c910da) (w 0x21a4108802d0556 0x193201bc6110876 0x17c42df840b06da 0x6dc146825b0186))) (q (q (w 0x5843a08781006e 0x105412683470c22 0x211400a879b10e6 0xd641e980bd0246) (w 0x5c0a18003078e 0x8c116817d0766 0x1e0420d80368077 0xd1c09181610e82)) (q (w 0x1e6c43982fb049a 0xc1ac8845002a 0x5f41d980170286 0xec10f8023045a) (w 0x16fc1b183a4802b 0x3e201bc2a10aaa 0x1e9c15d853305de 0x14b42a5840d06a6)))) (q (q (q (w 0x75c08180370bda 0x254155842b03b2 0xbec1a382d5055e 0x138c49b81bb005a) (w 0x5cc307802702de 0x160c10f8221002a 0xc1e380230076 0xecc0c280170286)) (q (w 0xa00ac22d02fa 0x106c1e440178146 0x210c3bf85ff0b56 0x534089402390ee) (w 0x9e01c87970ef6 0x1e54016c193035d 0x10e401386fb09a2 0x9e00180290006))) (q (q (w 0x864392863b1275 0x11244438289107a 0x1e4c01c80bd0192 0xc2fe8027108a) (w 0xde3018a1a804f 0x1e7c3c2808f075e 0x8c013803b9092 0x5e00b80150006)) (q (w 0x8b41dd82390255 0x8e4017402782c2 0x27c10f8161045a 0x9c00a8625017a) (w 0x5e00180cb002e 0xaa2013c1d30005 0x84353818d0bc6 0x5b400a822d01e2))))) (q (q (q (q (w 0xfdc013402f802e 0x5c00a802f07ea 0x5405e8026802f 0xfd42478700805f) (w 0x29407480eb027e 0x84a01ec2d1019a 0x214c411885f083e 0xe5c19c878110e6)) (q (w 0x26fc07484eb0916 0x17ec01e80d10056 0x50c35382a90566 0xf4c0918159067a) (w 0x5405e80010ade 0x8b41188239002e 0x208c20f8114807b 0x1e04439887b10a6))) (q (q (w 0x17ec1fa848b0672 0x62c00f823501e2 0x2f40918001007a 0x54116817d07a6) (w 0x66a01ec01702b2 0x208c2d583af089e 0xc439887b10a6 0x5f41f681230bf6)) (q (w 0x87c0dd8621002a 0x5c0ac822d007a 0xfd417982d0807f 0x5c0ac803f0056) (w 0xb4201fc03d0442 0xae01583f906ba 0x20ec42b82e31031 0x19f4502883c8083)))) (q (q (q (w 0xcb2021c8910a02 0x10c43b884305c6 0x10e44486ad0082 0x105443b8639104d) (w 0x89c40b40478872 0x1040218047107a 0x61400f80e90182 0x6ec30b81230bf6)) (q (w 0xac01c8109043e 0x40ac803d0442 0x8b400a803f002e 0x81c043401f8006) (w 0x212441e88170e6e 0x19f436140439086 0x11c07d847b018e 0x10c0aa84150082))) (q (q (w 0x3440ab80e90096 0xac084801f05a2 0x401c86170246 0x8840dd85fb007e) (w 0x5c0ac803d043e 0x5411681850006 0x7e00a8026802f 0x7c05e861f049d)) (q (w 0x502015c017045a 0x16ac3cd87810836 0x17fc23f403d8bfe 0x218a020c5ab007f) (w 0x3241d78043861a 0xbbc01f40478f3e 0x11c03685ab079a 0xaac14080cb0246)))))) (q (q (q (q (q (w 0x187c0b7821f0422 0x56400f8039017a 0xf1c015814902c2 0x54116817d0006) (w 0xf200fc0170a6e 0x2ac316402b82c2 0x92422680310e36 0x26427781cb03ce)) (q (w 0x108c223899f079e 0x17fc02081330fee 0x2d201fc415075e 0x85424d86a70222) (w 0x2b2020c003078e 0x26400d81170062 0x4a42e2888913d6 0x23b444e88d90626))) (q (q (w 0xa042ef871d0e3e 0xac01f80410552 0x1bbc0018359082a 0xf3411685ff0b56) (w 0x7c3778001108a 0xc1e38015002e 0x5c00f86ef10f6 0x600180a3002a)) (q (w 0xbc1fa82f30d4d 0x188c0dd82b3043e 0x8b400b800102da 0x225c1c088f08003) (w 0x10ec4368741002b 0xac43cd814902d2 0x17200bc0031242 0x26fc07880330042)))) (q (q (q (w 0x5c151820b0d02 0x208c20a827d0d7a 0x8cc13288450f8e 0xfec00081c90246) (w 0x5e00183c70032 0x1e3c03a80370659 0x7e1d788170ee6 0x5cc01c820b09cd)) (q (w 0x11ac41d402184fa 0xc3db883d083e 0x8f4478402b8072 0x2682017c2df0876) (w 0x1e643958603009e 0x1e5a017c2df005e 0xbc42e877b006e 0xe1c237402f82aa))) (q (q (w 0x14bc0f885bf0b72 0xba018c58d1432 0x48c0e0802b082a 0xc01c83af0392) (w 0x5a40a48173098e 0x24841588031003e 0x70400183c70042 0x9f400c81c90246)) (q (w 0x5c01c834d0d7a 0x12b200bc00104ca 0x7a43d94021832a 0xa442f89210a62) (w 0x70400184c709a2 0xae13286bd04fa 0x2604349835b11e9 0x10c430189db1346))))) (q (q (q (q (w 0x7bc1c28151035a 0xbfc490874103fe 0x21143c08029082a 0x9f435e81e30056) (w 0x9741ac8125065a 0x48c1d782650382 0xc01083030392 0xdc41c385548057)) (q (w 0x21b444b86c108fa 0x52421885bf0f36 0x9342978a191242 0x105413e86bd0422) (w 0xc1e388450f8e 0x724091823304ca 0x400b802b0042 0x52c39b40178032))) (q (q (w 0xae24d87930eee 0x106c2e4823709e1 0x20f419588c8805f 0x7fc422803903d6) (w 0x1e4c0ef86d10562 0x20fc3bb841f0972 0x97400183591092 0x14dc09282650382)) (q (w 0x7240918019002e 0x4bc2e240318002 0x105401bc5ab0067 0x3141e740418c06) (w 0xc4c00d871b086e 0x20442d786930a0e 0x1b0c4c0889f11da 0x1d1418a838502a2)))) (q (q (q (w 0x180c020886f0f0a 0xd641d78031082a 0x48c0e0825d0006 0x9f40f180170392) (w 0x6e0008537024a 0xc63c28a1b0f3d 0xf3401885ab116d 0xebc1e384150c06)) (q (w 0x1e4c20f84b88083 0x10602088490eee 0x102016c4d10059 0x5a417f82e70502) (w 0xc29b81250036 0x72409181c104ba 0x6e00b80190002 0x21ec01c8043000d))) (q (q (w 0x10e1d7879f0192 0x10541e685ff116d 0x20f2023c5ab078e 0x211401c8007061a) (w 0x10c02387930192 0x8c10a82b10502 0x72409181c104ba 0x6c00b80190002)) (q (w 0x10e00183af02d2 0x19c3dc80390f8d 0x10c025c2ff0093 0x7600e88448087) (w 0x38443b82e31085 0xe4003834d0da2 0x994001801d000f 0x6c00b80190002))))))) (q (q (q (q (q (q (w 0xa24023404f82b2 0xc3cd884510f6 0x40e4812304ba 0x11e02780170032) (w 0xfe1e383cd007d 0x1d143cf801510d9 0xf1c1e68415007e 0xebc1448276802b)) (q (w 0x544248793107a 0xac023803902de 0x6c021804f0046 0x7040018359002e) (w 0x6400081c90246 0x187c0208022802f 0x72409181c104ba 0xc3c982890baa))) (q (q (w 0x6400b8001108a 0x212430788448037 0x6e00b80190036 0x1844307802910e5) (w 0x5c00c81c10006 0xdc01840298002 0x70412e8415075e 0x5c2fd81c90246)) (q (w 0xc00d80290002 0x187c01e887a8057 0x48c0e0802b0046 0x5c00c80010392) (w 0x1a00dc0290036 0x17ec132825d0066 0x5c00185ab054e 0x740e48123082a)))) (q (q (q (w 0x400c85d50036 0x7430881be800f 0x6c00080170032 0x10640e8811e8047) (w 0xe4c012853b01fa 0x46410e808d0822 0x1d0403b88d300b6 0x208c36186f3062a)) (q (w 0xf1c0e7850101b6 0xa9c14d82a50bf6 0x21cc3e3827d0f02 0x6400d801d0c22) (w 0x48c20a8023002e 0xc00081c10392 0xd74167401d90a6 0x1082011c3f901d6))) (q (q (w 0xbc170870d018a 0x6c404882c7059a 0x8c413837f060e 0x9f40c983af03c6) (w 0x193c437878510ee 0x183c30f8415069a 0xd64003801d0072 0x48c0e0825d0006)) (q (w 0x5c15385fb0392 0x1c32003c01b0002 0xb7c20f85c509ca 0x146c2d58817099e) (w 0x20f442488430046 0xc01c860f0c3e 0x17ec0e4812304ba 0x1ddc00d8017054e))))) (q (q (q (q (w 0x6400081c1000e 0x600c8007108a 0x1e3cd833310a5 0x5e2fe85390f25) (w 0x5a00dc159056d 0x6c01d80a7005a 0x841fc83550246 0x14dc00c80b70006)) (q (w 0x405c80b102fe 0x2c44c8004802f 0x1e0420a86030326 0x29c0018359108a) (w 0x5c2688019016e 0x1600180a30002 0x28c2fe85391089 0x5c002887b003b))) (q (q (w 0x640018001014e 0x21ec0a88132800b 0x56404e824d0e82 0x1a7c44b886d0f36) (w 0x21143c0892d0626 0x2c405b80b9014e 0xcb406380670002 0xc05180190606)) (q (w 0x129c17e4005800a 0x18d421982c7059a 0xe6c0d88a3303ee 0x10541bf869f0d4a) (w 0x14dc05183af0626 0x91c39b4017899e 0x69c17880238d4a 0x133c00b87771092)))) (q (q (q (w 0x2dc053835905be 0x400c800300ce 0x1ccc3618314802f 0x1d44eb82f111da) (w 0x5c21e8827102e 0x19c00080b7014e 0xc00283af0146 0x133c01140178032)) (q (w 0x205c0d382f105be 0x5c30187771092 0x19c00080b7014e 0x6400180050146) (w 0x22cc1408202802f 0x1a7c2208505055a 0x273412e826104be 0x107c4e581a7047e))) (q (q (w 0x14e441f8777102e 0x5c2d585fd008a 0x405b80a706b2 0xc00280a3075e) (w 0x79410140178032 0x141437a89451166 0x98412f869f0882 0x8fc2678213139a)) (q (w 0x107c4e581a705be 0x14e441f8777102e 0x8e05183af0b56 0x6940de86d70cd1) (w 0x18d438b82c70646 0x24f40d88433086e 0xdfc1cd84cf0d4a 0x1e1404788270626)))))) (q (q (q (q (q (w 0x183c011884910de 0x9605183af0bf6 0x54424885b0045 0x5a4072894d003e) (w 0x9400b814902b2 0x2dc05383590a6e 0x28c00280190002 0x560ca80030196)) (q (w 0x28c00bc4151365 0x3840b386d0803f 0x11243c988db0047 0x69c34f889710fe) (w 0x29c00f87771086 0xebc0338001016e 0x5406382df0032 0x3944a640258006))) (q (q (w 0x435c8849049a 0x540ca801900ce 0x3944a683cc8053 0x400183c702b2) (w 0x554188402b832a 0xbc412684c70e7e 0x279c16f806702e6 0x225c43f802b0d4a)) (q (w 0x405383130d3e 0x141d78015018e 0xb601280290006 0xb43cf802310ed) (w 0x225c43f843b0056 0x9401483130d3e 0xebc0338001014e 0x8e00a80c70006)))) (q (q (q (w 0x183c421801710ed 0x31c16f80230c3e 0x6400080a7002a 0x208a00ac0030146) (w 0x208a00bc01f05be 0x93200fc015000a 0x24b401a879b02b2 0x28cc43f80c10876)) (q (w 0x225c361801710f6 0xc4c20a869f11da 0x2c405b80b9014e 0x28c1d780670002) (w 0x7c00a8003000a 0x1600c8015108a 0x56410e824d0069 0x24b43e3886d0f36))) (q (q (w 0x225c20f80b10172 0x69c47686c30d3e 0x1e0405180a71046 0x560018001016e) (w 0xcfc36b82610669 0x6e414e89cd0b8a 0x16ac21c85ff03e6 0xebc002801510f6)) (q (w 0x1a7c459841f10d2 0x24f438b88ed0d86 0x28c0538823034e 0xc00080b70f02) (w 0x11041fe819c802b 0x1b5c22289cd0136 0x22cc44b841f075e 0x69c49e87170d3e))))) (q (q (q (q (w 0x5e2fe80a30b56 0x21cc3a081e106ad 0x9c309824d05e2 0x279c00a884502da) (w 0x29c41181a70d4a 0x405b87810f8e 0x43420040158006 0x3dc17585ad050e)) (q (w 0x225c38b837b06ea 0x24f447c800d0016 0x211418981810d3e 0x21a41d780a70032) (w 0x28c05b8781083e 0xc0c0018001000a 0x39418e400b802a 0x2c196824d09be))) (q (q (w 0xbdc02a83030f8e 0x2c405c892d002a 0x2e002885f0002 0x5240a8809d0e81) (w 0x2fc4228133007a 0x2dc3c080a3014e 0x2e4496800510be 0x21ec00a80010162)) (q (w 0x1a006c0030016 0x740b683f5056e 0x2c43d800d10e6 0x24b43c0841f002a) (w 0x2e405380030146 0x1e00080b1016e 0x6c3cb83331095 0x841fc818710c6)))) (q (q (q (w 0x2e405886310606 0xf1c1b58123083e 0xe405b877b0006 0x2e0028001000e) (w 0x1e5c0af801710b9 0xd6430688630ce6 0x1a7c44b834d032a 0x29c005881b034e)) (q (w 0x1dec1e3836b0246 0x405b80070072 0x206a006c003000a 0xdac091800b0c0e) (w 0x3441e8003078e 0x560038039000a 0x178439d860305e9 0x39412682f110ba))) (q (q (w 0x193c3d0886308a2 0x1b0c006883d002a 0x107c00581a711da 0xd341b5877b0246) (w 0x2dc00280070072 0xc1e38001014e 0x17aa001c1270003 0x1c1c0a240058002)) (q (w 0x2e3008176800f 0xb6a006c60301b5 0xb2c26583af033e 0x4b44a389e0802b) (w 0x432040178932 0xe4000875c8037 0x7e27f880c803b 0x4c00780090035)))))))) (q (q (q (q (w 0x3e00087588013 0x1d6a004c4130011 0x139c2cf40138002 0x86024827c8037) (w 0x24da011c0490499 0x12407340258092 0xa61b982dc804f 0x1d7a015ca0b0789)) (q (w 0x13427d402d8002 0x814100870e805f 0xce00087648063 0xb94207801f1281) (w 0x24cc345889105d2 0x59426682cb0e4e 0x1d8c3ad875d0c3e 0x70400081870072))) (q (q (w 0x24cc0258726803f 0x3740a0868b0e92 0x1d6c16585ab0bfe 0xae201ac4170002) (w 0x24f44d48a030156 0x155427f82e50db6 0x10fc23e837106f2 0x1c9c28c804b0e92)) (q (w 0xa4499802f0756 0x524362868b0dbe 0x9c003813705d2 0x1d7c01a834b0392) (w 0x43ad82cb099a 0x1d743a3861f082e 0x40c380390ec6 0x1e0078033003e)))) (q (w 0x1bec21687bd0061 0xa0c02586170696 0x1c843a4850305da 0x25144f1800b0de2) (w 0x1334342851b0326 0xd64009801d005a 0xcc00086010a6e 0x3c00f000e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,153),(1,2089213),(2,1032316),(3,1835135),(4,9445881514500583702732),(6,126035977494082992298827873),(7,1835104),(8,1148555360644817055),(9,100),(10,463926292795432982),(11,31435871794170938729480228),(12,225),(13,77380440041904639397642440),(14,2039910),(15,136899734667361),(16,1548462),(17,17114734752),(18,1148553161084838065),(20,99135754595091017147949124),(21,31435465871218028027478024),(22,107),(23,12101532543344460726279),(25,248),(28,2040039),(37,17181171857),(53,2596457951153642108186761668198448),(60,1753174),(81,1015895),(101,2072663),(124,3726679202635618484241),(181,131951597060145),(185,17114800360),(195,16711024712),(202,2040053),(232,16845668500),(269,4538385488073689104457),(313,16710942820),(348,3911083585281550499844),(361,16643924073),(370,1603340847884836937),(372,15385431291385095094340),(386,423388948346355732),(406,16107044936),(417,129661279064764051601522700),(428,67),(464,1612345298226176073),(469,196819964190821),(480,1531279404482240532),(485,140754200223945),(488,3481957),(556,4612194981816908390473),(565,463926293131092041),(770,3210030721795574898692),(897,109961364504585),(1029,9445881518900173586555),(1078,188022998622239),(1142,3416405),(1182,3514709),(1184,138548666441821),(1213,1148554810553540809),(1222,15385071003414905454660),(1236,1531279404817858633),(1281,1531279404817784852),(1303,2596428236965737314760591606677542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755177 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0xf02005c0010e91 0x107c0c488ed0c0a 0x5423580170dbe 0x6400340158742) (w 0x5e0c281d0800f 0x9e00380010ed1 0xb4c26b84d104e5 0xd600087548063)) (q (w 0x6a006c0a70019 0x16440ca80390796 0x1ab400683048037 0x36436843b0192) (w 0x13340c983590029 0x14dc0c38764802b 0x1e201bc0010606 0xdc013860f0036))) (q (q (w 0x202c035401b8066 0x1c9c51783850a32 0x2c149804b02d6 0x64c24c8603001a) (w 0x7400789410a02 0xdc19680310026 0x6c05180cb0606 0x9c4bd860f0b1a)) (q (w 0x2e0008033032a 0xe641c6854b0011 0x8417486de8013 0x3628c852f0756) (w 0x46c15c83790685 0x26a450185c70156 0x24f438a8029005e 0x263436d83d10d16)))) (q (q (w 0x136416582e50436 0x440538016801f 0x1c9c0b8802b01f2 0x15541b880090e06) (w 0x1d1c006800f09fe 0x8c03c801f004a 0x136422c801509ce 0x5cc01c801d0596)) (q (w 0xd44a0858d0c1e 0x1400187650eb2 0x2c009802d004e 0xc80070002) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h42 h44 h58 h59 h96 h106 h114
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u26 := (R u28 (R u27 (R u20 Z1396 20) 27) 28)
  have u12 := (R u28 (R u27 (R u20 Z1402 20) 27) 28)
  have u60 := (R u28 (R u27 (R u20 Z1403 20) 27) 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755177 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4093,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z1189 20),Z2299,Z3272⟩,⟨(R Z350 u69 69),Z1553,Z2459,Z3620⟩,⟨Z656,Z1817,Z2764,Z3839⟩,⟨(R u85 (R u65 Z873 65) 85),Z2029,(R u121 Z2943 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4110,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1271 121),Z2358,(R u96 Z3309 96)⟩,⟨(R u65 Z437 65),(R u96 Z1642 96),Z2553,Z3708⟩,⟨Z696,Z1870,Z2814,Z3884⟩,⟨(R u28 (R u20 Z994 20) 28),Z2057,(R Z3101 u92 92),(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1355 27),Z2394,Z3380⟩,⟨Z512,(R u101 (R u65 Z1703 65) 101),Z2644,Z3758⟩,⟨Z771,(R u37 Z1913 37),Z2883,(R Z3915 u60 60)⟩,⟨(R u85 Z1069 85),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3179 u58 58),Z4009⟩⟩,⟨⟨⟨Z261,Z4152,Z261,Z261⟩,Z1520,Z2421,Z3509⟩,⟨Z600,Z1774,Z2681,Z3787⟩,⟨(R u96 Z815 96),(R u101 Z1985 101),(R u57 Z2926 57),(R Z3935 u12 12)⟩,⟨Z1128,Z2219,(R Z3236 u59 59),(R Z4045 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4097 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1216 96),(R u101 Z2313 101),(R u96 Z3294 96)⟩,⟨Z378,(R u27 Z1572 27),Z2468,Z3652⟩,⟨(R Z669 u69 69),(R Z1839 u44 44),Z2770,Z3866⟩,⟨(R u20 Z899 20),Z2043,(R u121 Z2976 121),Z3962⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1332,(R Z2377 u106 106),Z3318⟩,⟨(R u42 Z466 42),(R u96 (R Z1653 u92 92) 96),(R Z2567 u58 58),Z3715⟩,⟨Z716,(R u101 Z1891 101),Z2829,Z3896⟩,⟨(R u28 (R u20 Z1003 20) 28),Z2062,Z3105,Z3994⟩⟩,⟨⟨⟨Z139,Z4140,Z139,Z139⟩,(R u21 Z1449 21),Z2401,Z3407⟩,⟨(R u27 Z531 27),Z1724,Z2648,Z3762⟩,⟨Z777,(R u101 Z1934 101),Z2889,(R Z3919 u12 12)⟩,⟨(R u21 Z1081 21),(R (R Z2191 u44 44) u59 59),(R Z3184 u58 58),Z4013⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4156 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1530 96),Z2427,Z3525⟩,⟨(R Z612 u92 92),Z1787,(R (R Z2697 u84 84) u114 114),Z3810⟩,⟨(R u96 Z820 96),(R u101 Z1996 101),(R u121 Z2930 121),(R Z3939 u12 12)⟩,⟨(R u85 Z1156 85),Z2255,Z3251,(R Z4049 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1223 96),(R u42 Z2335 42),(R u96 Z3299 96)⟩,⟨Z403,(R u96 Z1588 96),Z2482,Z3658⟩,⟨Z678,(R Z1843 u44 44),Z2795,Z3875⟩,⟨(R u27 (R u20 Z944 20) 27),Z2049,(R u121 Z3028 121),Z3971⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1337 u92 92),Z2382,Z3327⟩,⟨Z488,(R u96 (R Z1657 u92 92) 96),(R Z2618 u59 59),Z3721⟩,⟨Z724,(R u101 Z1896 101),Z2850,Z3905⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 (R u42 Z2070 42) 57),(R u57 Z3117 57),Z4000⟩⟩,⟨⟨⟨Z172,(R Z4144 u114 114),Z172,Z172⟩,(R u85 Z1482 85),Z2412,Z3451⟩,⟨Z543,(R u42 Z1732 42),(R u20 Z2654 20),Z3774⟩,⟨Z792,(R u101 Z1941 101),Z2907,(R Z3926 u12 12)⟩,⟨(R u85 Z1104 85),(R Z2196 u59 59),Z3208,(R Z4036 u26 26)⟩⟩,⟨⟨⟨Z309,Z4161,Z309,Z309⟩,(R u96 Z1538 96),Z2432,Z3575⟩,⟨(R Z617 u92 92),Z1797,(R u37 (R u21 Z2716 21) 37),Z3826⟩,⟨Z825,Z2011,(R u121 Z2934 121),Z3948⟩,⟨(R u85 Z1166 85),Z2259,Z3259,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4106 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1235,Z2343,(R u96 Z3305 96)⟩,⟨(R u1 Z408 1),(R u96 Z1635 96),(R u57 Z2490 57),Z3670⟩,⟨Z685,Z1865,Z2806,Z3880⟩,⟨(R (R Z986 u84 84) u91 91),Z2053,Z3086,Z3977⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 (R u27 Z1344 27) 28),Z2388,Z3335⟩,⟨Z499,(R u37 (R u1 Z1677 1) 37),Z2636,Z3735⟩,⟨Z747,Z1905,Z2862,(R Z3910 u114 114)⟩,⟨(R u85 Z1064 85),(R Z2112 u106 106),(R u121 Z3143 121),Z4004⟩⟩,⟨⟨⟨Z182,Z4148,Z182,Z182⟩,(R u85 Z1493 85),Z2416,Z3463⟩,⟨(R Z564 u91 91),Z1765,(R u20 Z2663 20),Z3780⟩,⟨(R u96 Z809 96),(R u37 Z1961 37),Z2911,(R Z3931 u12 12)⟩,⟨(R u85 Z1109 85),Z2209,Z3231,(R Z4041 u26 26)⟩⟩,⟨⟨⟨Z335,(R Z4165 u60 60),Z335,Z335⟩,(R u96 Z1542 96),Z2444,Z3589⟩,⟨Z622,Z1808,(R u101 (R u85 Z2742 85) 101),Z3830⟩,⟨(R u21 (R u1 Z847 1) 21),Z2022,(R u121 Z2939 121),(R Z3953 u114 114)⟩,⟨(R u85 Z1170 85),Z2269,Z3263,(R Z4088 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z1194 20),(R u101 Z2304 101),Z3278⟩,⟨(R Z352 u69 69),(R u27 Z1566 27),(R Z2460 u44 44),Z3644⟩,⟨(R Z665 u69 69),Z1818,Z2765,Z3840⟩,⟨(R u85 (R u65 Z875 65) 85),Z2030,(R u121 Z2944 121),Z3959⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4111 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1319,Z2369,(R u96 Z3310 96)⟩,⟨(R u65 Z443 65),(R u96 Z1646 96),(R Z2562 u58 58),Z3710⟩,⟨Z697,(R u37 (R Z1888 u5 5) 37),Z2815,Z3885⟩,⟨(R u28 (R u20 Z997 20) 28),Z2058,(R Z3102 u92 92),(R Z3984 u26 26)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4137,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u27 Z1358 27),Z2398,Z3393⟩,⟨(R u27 Z524 27),(R u101 (R u65 Z1704 65) 101),Z2645,Z3759⟩,⟨Z772,Z1931,Z2884,Z3916⟩,⟨(R u85 Z1073 85),(R (R u42 Z2142 42) u58 58),(R Z3180 u58 58),Z4010⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4153,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1521 u26 26) u32 32),Z2424,Z3517⟩,⟨Z602,Z1775,Z2690,Z3789⟩,⟨Z816,(R u101 Z1986 101),(R u57 Z2927 57),(R Z3936 u12 12)⟩,⟨Z1129,Z2220,(R Z3237 u59 59),(R Z4046 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4098 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1217 96),(R u101 Z2317 101),Z3295⟩,⟨Z379,(R u96 Z1582 96),Z2473,Z3653⟩,⟨(R Z670 u69 69),(R Z1840 u44 44),Z2771,Z3868⟩,⟨Z926,Z2045,(R u121 Z2979 121),(R Z3964 u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4125 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1333,(R Z2378 u106 106),Z3321⟩,⟨(R u42 Z477 42),(R u96 (R Z1654 u92 92) 96),Z2594,Z3716⟩,⟨Z718,(R u101 Z1892 101),Z2837,Z3897⟩,⟨(R u28 (R u20 Z1006 20) 28),Z2063,(R u57 Z3106 57),Z3997⟩⟩,⟨⟨⟨Z141,(R Z4141 u114 114),Z141,Z141⟩,Z1470,Z2402,Z3412⟩,⟨(R u27 Z532 27),(R u42 Z1726 42),Z2650,Z3763⟩,⟨Z779,(R u101 Z1935 101),Z2891,(R Z3920 u12 12)⟩,⟨(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3205,Z4014⟩⟩,⟨⟨⟨Z300,(R Z4157 u60 60),Z300,Z300⟩,Z1532,Z2428,Z3528⟩,⟨(R Z614 u92 92),Z1788,(R (R Z2699 u84 84) u114 114),Z3816⟩,⟨Z821,(R u101 Z1997 101),(R u121 Z2931 121),Z3940⟩,⟨(R u85 Z1157 85),Z2256,Z3255,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1224,(R u42 Z2340 42),(R u96 Z3300 96)⟩,⟨Z404,(R u96 Z1589 96),Z2484,Z3663⟩,⟨Z681,(R Z1844 u44 44),(R Z2801 u114 114),Z3876⟩,⟨(R u27 (R u20 Z945 20) 27),Z2050,(R u121 Z3036 121),Z3972⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1338 u92 92),Z2383,Z3328⟩,⟨Z491,(R u96 (R Z1658 u92 92) 96),(R Z2619 u59 59),Z3722⟩,⟨Z734,(R u101 Z1898 101),Z2855,Z3906⟩,⟨(R u85 Z1060 85),(R u57 (R u42 Z2074 42) 57),(R u57 Z3118 57),(R Z4001 u114 114)⟩⟩,⟨⟨⟨Z174,(R (R Z4145 u60 60) u114 114),Z174,Z174⟩,(R u85 Z1487 85),Z2413,Z3454⟩,⟨Z545,Z1751,(R u20 Z2657 20),Z3775⟩,⟨(R (R Z798 u12 12) u32 32),Z1957,Z2908,(R Z3927 u12 12)⟩,⟨(R u85 Z1106 85),Z2201,Z3210,(R Z4037 u26 26)⟩⟩,⟨⟨⟨Z331,(R Z4162 u60 60),Z331,Z331⟩,(R u96 Z1539 96),Z2434,Z3577⟩,⟨Z618,Z1799,(R u37 (R u21 Z2719 21) 37),Z3827⟩,⟨Z830,Z2016,(R u121 Z2935 121),Z3949⟩,⟨(R u85 Z1167 85),Z2266,Z3260,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4107,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2345,(R u96 Z3306 96)⟩,⟨(R u1 Z411 1),(R u96 Z1636 96),Z2511,Z3677⟩,⟨Z688,Z1866,Z2811,Z3881⟩,⟨(R u20 Z990 20),Z2054,Z3095,(R Z3978 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4133 u114 114),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 (R u27 Z1347 27) 28),Z2389,Z3339⟩,⟨Z502,(R u37 (R u1 Z1678 1) 37),Z2639,Z3737⟩,⟨Z749,(R u37 Z1906 37),Z2880,Z3911⟩,⟨(R u85 Z1065 85),(R (R (R u42 Z2138 42) u44 44) u58 58),(R u121 Z3144 121),Z4006⟩⟩,⟨⟨⟨Z185,Z4149,Z185,Z185⟩,Z1496,Z2417,Z3464⟩,⟨Z593,Z1770,(R u20 Z2666 20),Z3782⟩,⟨Z810,(R u37 Z1970 37),(R u57 Z2923 57),(R (R Z3932 u12 12) u114 114)⟩,⟨(R u85 Z1110 85),Z2214,(R Z3232 u59 59),(R (R Z4042 u26 26) u114 114)⟩⟩,⟨⟨⟨Z343,(R Z4166 u60 60),Z343,Z343⟩,Z1543,(R Z2456 u44 44),Z3593⟩,⟨(R Z639 u5 5),Z1811,(R u101 (R u85 Z2745 85) 101),Z3833⟩,⟨(R u21 (R u1 Z849 1) 21),Z2025,(R u121 Z2940 121),Z3954⟩,⟨(R u85 Z1171 85),(R Z2270 u106 106),Z3264,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4095,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1195 20),(R u101 Z2310 101),Z3291⟩,⟨Z353,Z1569,(R Z2461 u44 44),Z3645⟩,⟨(R Z666 u69 69),Z1819,Z2767,Z3854⟩,⟨Z883,Z2031,(R u121 Z2945 121),Z3960⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1320,Z2370,Z3311⟩,⟨Z455,(R u96 Z1647 96),(R Z2563 u58 58),Z3712⟩,⟨Z698,(R u101 Z1889 101),Z2823,Z3886⟩,⟨(R u28 (R u20 Z1000 20) 28),Z2059,(R Z3103 u92 92),Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4138 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u27 Z1367 27) u59 59),Z2399,Z3394⟩,⟨(R u27 Z528 27),Z1712,Z2646,Z3760⟩,⟨Z774,(R u101 Z1932 101),Z2885,Z3917⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R u42 Z2143 42) u44 44) u58 58),(R Z3181 u58 58),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z289,Z4154,Z289,Z289⟩,(R u96 Z1527 96),Z2425,Z3521⟩,⟨Z604,Z1782,(R (R Z2695 u84 84) u114 114),Z3791⟩,⟨(R u96 Z817 96),(R u101 Z1987 101),(R u57 Z2928 57),(R (R Z3937 u12 12) u60 60)⟩,⟨(R u21 Z1140 21),Z2221,Z3240,(R (R Z4047 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1218,Z2325,Z3296⟩,⟨Z400,(R u96 Z1583 96),Z2474,Z3654⟩,⟨Z674,Z1841,Z2776,Z3873⟩,⟨(R (R Z932 u84 84) u114 114),Z2047,(R u121 Z3026 121),Z3968⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R Z1335 u92 92),(R Z2380 u106 106),Z3322⟩,⟨(R (R Z480 u12 12) u26 26),(R u96 (R Z1655 u92 92) 96),(R Z2615 u59 59),Z3718⟩,⟨Z720,(R u101 Z1894 101),Z2840,Z3899⟩,⟨(R u28 (R u20 Z1007 20) 28),Z2064,(R u57 Z3111 57),Z3998⟩⟩,⟨⟨⟨(R u20 Z151 20),(R Z4142 u114 114),(R u20 Z151 20),(R u20 Z151 20)⟩,(R u85 Z1475 85),Z2409,Z3415⟩,⟨Z539,(R u42 Z1727 42),(R u20 Z2651 20),Z3764⟩,⟨Z781,(R u101 Z1937 101),Z2892,(R Z3921 u12 12)⟩,⟨Z1102,(R (R Z2194 u44 44) u59 59),Z3206,Z4015⟩⟩,⟨⟨⟨Z305,Z4159,Z305,Z305⟩,Z1533,Z2429,Z3572⟩,⟨(R Z615 u92 92),Z1791,Z2700,Z3820⟩,⟨(R u96 Z822 96),(R u101 Z1998 101),(R u121 Z2932 121),Z3942⟩,⟨(R u85 Z1158 85),Z2257,Z3257,Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4104,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u96 Z1228 96),(R u42 Z2341 42),Z3301⟩,⟨Z405,(R Z1605 u91 91),Z2486,Z3665⟩,⟨Z682,Z1850,(R Z2802 u114 114),Z3877⟩,⟨(R (R Z983 u84 84) u91 91),Z2051,(R u121 Z3037 121),(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4130 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1340 u92 92),Z2385,Z3331⟩,⟨Z496,(R u37 (R u1 Z1666 1) 37),Z2626,Z3724⟩,⟨Z736,(R u101 Z1901 101),Z2856,Z3908⟩,⟨(R u85 Z1061 85),(R u121 Z2102 121),(R u121 Z3132 121),(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z176,(R Z4146 u114 114),Z176,Z176⟩,(R u85 Z1488 85),Z2414,Z3458⟩,⟨Z547,(R (R Z1762 u106 106) u114 114),Z2659,Z3776⟩,⟨(R u96 Z806 96),(R u37 Z1959 37),Z2909,(R Z3928 u12 12)⟩,⟨(R u85 Z1107 85),Z2203,Z3211,(R Z4038 u26 26)⟩⟩,⟨⟨⟨Z332,Z4163,Z332,Z332⟩,(R u96 Z1540 96),Z2435,Z3578⟩,⟨Z619,Z1800,(R u37 (R u21 Z2720 21) 37),Z3828⟩,⟨(R u21 (R u1 Z836 1) 21),Z2019,(R u121 Z2937 121),Z3951⟩,⟨(R u85 Z1168 85),Z2267,Z3261,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4108,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u42 Z2346 42),Z3307⟩,⟨Z429,(R u96 Z1640 96),(R Z2537 u114 114),Z3680⟩,⟨Z693,Z1868,Z2812,Z3882⟩,⟨(R u28 (R u20 Z991 20) 28),Z2055,Z3099,Z3979⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 (R u27 Z1349 27) 28),Z2390,Z3341⟩,⟨(R Z507 u106 106),(R u101 (R u65 Z1692 65) 101),Z2641,Z3739⟩,⟨Z761,(R u37 Z1907 37),Z2881,Z3913⟩,⟨(R u85 Z1066 85),(R (R u42 Z2139 42) u44 44),Z3158,Z4007⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4150,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1500,Z2418,Z3467⟩,⟨Z595,Z1771,Z2678,Z3784⟩,⟨(R u96 Z811 96),(R u37 Z1972 37),(R u57 Z2924 57),(R Z3933 u12 12)⟩,⟨(R u85 Z1111 85),Z2217,(R Z3233 u59 59),(R Z4043 u26 26)⟩⟩,⟨⟨⟨Z344,Z4167,Z344,Z344⟩,Z1544,(R Z2457 u44 44),Z3598⟩,⟨Z645,Z1813,(R u101 (R u85 Z2746 85) 101),Z3835⟩,⟨(R u85 (R u65 Z862 65) 85),Z2026,(R u121 Z2941 121),Z3956⟩,⟨Z1180,(R Z2271 u106 106),Z3266,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4096,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1201 20),(R u101 Z2311 101),Z3292⟩,⟨Z376,(R u27 Z1571 27),Z2467,Z3651⟩,⟨(R Z668 u69 69),Z1830,Z2768,Z3861⟩,⟨(R u20 Z896 20),Z2042,(R u121 Z2973 121),Z3961⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4113,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1322,Z2375,Z3317⟩,⟨Z459,(R u96 Z1648 96),(R Z2565 u58 58),Z3713⟩,⟨Z710,(R u101 Z1890 101),Z2824,(R Z3895 u12 12)⟩,⟨(R u20 Z1001 20),Z2061,(R Z3104 u92 92),Z3993⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1447,Z2400,Z3399⟩,⟨(R u27 Z529 27),(R u42 Z1723 42),Z2647,Z3761⟩,⟨Z775,(R u101 Z1933 101),Z2886,(R Z3918 u12 12)⟩,⟨Z1076,Z2170,(R Z3183 u58 58),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4155,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1529 96),Z2426,Z3524⟩,⟨Z606,Z1785,(R (R Z2696 u84 84) u114 114),Z3792⟩,⟨(R u96 Z819 96),(R u101 Z1995 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3938 u12 12)⟩,⟨(R u21 Z1144 21),Z2222,Z3245,(R Z4048 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1222 96),Z2329,(R u96 Z3297 96)⟩,⟨Z401,(R u96 Z1587 96),Z2478,Z3656⟩,⟨Z677,(R Z1842 u44 44),Z2794,Z3874⟩,⟨Z936,Z2048,(R u121 Z3027 121),Z3969⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4127,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1336 u92 92),(R Z2381 u106 106),Z3325⟩,⟨Z486,(R u96 Z1656 96),(R Z2616 u59 59),Z3719⟩,⟨Z723,(R u101 Z1895 101),Z2841,(R Z3901 u26 26)⟩,⟨(R u20 Z1012 20),(R u57 (R u42 Z2067 42) 57),(R u57 Z3112 57),Z3999⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4143 u114 114),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1481 85),Z2411,Z3447⟩,⟨Z542,(R u42 Z1729 42),Z2653,Z3769⟩,⟨Z786,(R u101 Z1939 101),Z2898,(R (R Z3923 u12 12) u26 26)⟩,⟨(R u85 Z1103 85),(R (R Z2195 u44 44) u59 59),Z3207,Z4016⟩⟩,⟨⟨⟨Z308,Z4160,Z308,Z308⟩,(R u96 Z1537 96),Z2430,Z3574⟩,⟨(R Z616 u92 92),Z1796,(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨(R u96 Z823 96),(R u101 Z2000 101),(R u121 Z2933 121),(R Z3944 u26 26)⟩,⟨(R u85 Z1159 85),Z2258,Z3258,Z4083⟩⟩⟩,⟨⟨⟨⟨Z35,Z4105,Z35,Z35⟩,(R Z1231 u84 84),(R u42 Z2342 42),(R u96 Z3303 96)⟩,⟨Z406,(R u96 Z1634 96),Z2487,Z3668⟩,⟨Z683,Z1854,(R Z2804 u114 114),Z3878⟩,⟨(R (R Z984 u84 84) u91 91),Z2052,(R u121 Z3039 121),Z3974⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4131,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u28 (R u27 Z1342 27) 28),Z2387,Z3333⟩,⟨Z497,(R u37 (R u1 Z1672 1) 37),Z2630,Z3733⟩,⟨Z740,(R u101 (R Z1904 u69 69) 101),Z2859,Z3909⟩,⟨(R u85 Z1062 85),(R u121 Z2106 121),(R u121 Z3138 121),Z4003⟩⟩,⟨⟨⟨Z178,(R Z4147 u114 114),Z178,Z178⟩,(R u85 Z1490 85),Z2415,Z3462⟩,⟨(R Z559 u91 91),(R (R Z1763 u106 106) u114 114),(R u20 Z2660 20),Z3778⟩,⟨Z808,(R u37 Z1960 37),Z2910,(R Z3930 u12 12)⟩,⟨(R u85 Z1108 85),Z2205,Z3213,(R Z4040 u26 26)⟩⟩,⟨⟨⟨Z334,Z4164,Z334,Z334⟩,(R u96 Z1541 96),Z2437,Z3579⟩,⟨Z621,Z1801,(R u101 (R u85 Z2736 85) 101),Z3829⟩,⟨(R u21 (R u1 Z842 1) 21),Z2020,(R u121 Z2938 121),Z3952⟩,⟨(R u85 Z1169 85),Z2268,Z3262,(R Z4087 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4109,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1268 121),(R u42 Z2348 42),(R u96 Z3308 96)⟩,⟨(R u65 Z434 65),(R u96 Z1641 96),Z2551,Z3707⟩,⟨Z694,Z1869,Z2813,Z3883⟩,⟨(R u20 Z992 20),Z2056,(R Z3100 u92 92),Z3980⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4135,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1353 27),Z2392,Z3372⟩,⟨(R Z510 u106 106),(R u101 (R u65 Z1698 65) 101),Z2642,Z3756⟩,⟨Z764,(R u37 Z1908 37),Z2882,Z3914⟩,⟨(R u85 Z1068 85),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3178,Z4008⟩⟩,⟨⟨⟨Z247,(R Z4151 u60 60),Z247,Z247⟩,Z1510,Z2420,Z3475⟩,⟨Z596,Z1773,Z2679,Z3786⟩,⟨(R u96 Z813 96),Z1983,(R u57 Z2925 57),(R Z3934 u12 12)⟩,⟨(R u85 Z1112 85),Z2218,(R Z3234 u59 59),(R Z4044 u26 26)⟩⟩,⟨⟨(R Z348 u69 69),Z1545,(R Z2458 u44 44),Z3613⟩,⟨Z647,Z1814,Z2753,Z3837⟩,⟨(R u85 (R u65 Z868 65) 85),Z2028,(R u121 Z2942 121),Z3957⟩,⟨Z1182,Z2276,Z3267,Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
