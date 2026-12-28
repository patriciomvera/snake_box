import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 3557187603) (lf 123709958095056) (lf 3514795)) (node (lf 927837191354310790) (lf 1432179320012783646) (lf 136904835899561) (lf 123157516910646)) (node (lf 981871590655615122) (lf 1695949) (lf 2023603) (lf 981871590655615122)) (node (lf 1384489) (lf 1098999269653250196) (lf 141304224751841) (lf 1384489))) (node (node (lf 11074183301) (lf 134702859460757) (lf 9003074085041039229092) (lf 3408241)) (node (lf 29139004465157) (lf 17181409456) (lf 132507057823949) (lf 131955623329876)) (node (lf 18144022470673) (lf 7449731143) (lf 16443416757) (lf 18144022470673)) (node (lf 163831125229612) (lf 8120885321) (lf 3416479) (lf 163831125229612))) (node (node (lf 13356032135) (lf 1107989974220161174) (lf 62129454243941) (lf 3539325)) (node (lf 7822230220957683957892) (lf 125908377182341) (lf 70926084202605) (lf 131956831289446)) (node (lf 99517145063557) (lf 123709085573265) (lf 141303956300009) (lf 99517145063557)) (node (lf 15906218125) (lf 123709890977949) (lf 3260715) (lf 15906218125))) (node (node (lf 11342585993) (lf 68723570810925) (lf 66528037642313) (lf 1294366)) (node (lf 118209782145171) (lf 127008023044231) (lf 974899) (lf 118209782145171)) (node (lf 56628540153895) (lf 14430150867) (lf 14020102025499227553884) (lf 56628540153895)) (node (lf 1450033) (lf 9298167940976408625308) (lf 3547567) (lf 1450033)))) (node (node (node (lf 9798992004) (lf 12550840499) (lf 6913040483) (lf 3424613)) (node (lf 936845489248256140) (lf 12819292319) (lf 132506789159081) (lf 138550679928886)) (node (lf 1286173) (lf 7315497029) (lf 1859795) (lf 1286173)) (node (lf 89464347826477860678582280) (lf 135804653068487) (lf 17249050849) (lf 89464347826477860678582280))) (node (node (lf 1105927) (lf 1098977826827436180) (lf 9003074085041038983332) (lf 3252619)) (node (lf 12147925139) (lf 55530236715013) (lf 1135039063399366828) (lf 125358687682646)) (node (lf 1351717) (lf 14027448463) (lf 8121147447) (lf 1351717)) (node (lf 12483674284) (lf 8120967241) (lf 3375389) (lf 12483674284))) (node (node (lf 40134925950983) (lf 66524279136309) (lf 66528037642343) (lf 116557896908816)) (node (lf 30238650327047) (lf 56630687899719) (lf 111225898279994892218925104) (lf 138554572243056)) (node (lf 125906229502117) (lf 123709085556881) (lf 140754200477928) (lf 125906229502117)) (node (lf 7449485359) (lf 139103322218709) (lf 3178801) (lf 7449485359))) (node (node (lf 24740957921293) (lf 16980091067) (lf 136904835916005) (lf 123156577386536)) (node (lf 7896026205551422750854) (lf 40136939708425) (lf 811091) (lf 7896026205551422750854)) (node (lf 100617059377319) (lf 14430134419) (lf 14020102025498287898684) (lf 100617059377319)) (node (lf 11879702673) (lf 123710025195735) (lf 3408201) (lf 11879702673)))) (node (node (node (lf 2483200005) (lf 1482805) (lf 13134568226422340206660) (lf 3359079)) (node (lf 10134659219) (lf 17248542909) (lf 1941613) (lf 125357748158536)) (node (lf 846763051944411276) (lf 15906513101) (lf 16712114405) (lf 846763051944411276)) (node (lf 128104984289445) (lf 1108007568553951382) (lf 17248952545) (lf 128104984289445))) (node (node (lf 10134560903) (lf 93696104730989123407855654) (lf 108203214755541699262988326) (lf 3473785)) (node (lf 10537312389) (lf 117111747322053) (lf 1957999) (lf 1753174)) (node (lf 55528894308389) (lf 16040845519) (lf 16712130791) (lf 55528894308389)) (node (lf 11879686309) (lf 14967070931) (lf 3522845) (lf 11879686309))) (node (node (lf 110510650499207) (lf 4228358203) (lf 66527500754985) (lf 92369446043676)) (node (lf 12282159251) (lf 118211393167559) (lf 9445818464107210014928) (lf 12282159251)) (node (lf 1026919682631073957) (lf 8855446076609906966728) (lf 8255135803) (lf 1026919682631073957)) (node (lf 11879702695) (lf 139103322218653) (lf 3473717) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 12684992669) (lf 132506789404841) (lf 109963242962996)) (node (lf 1228948) (lf 128106595147913) (lf 2023669) (lf 1228948)) (node (lf 127005875314855) (lf 121510330785941) (lf 9445872513899808129212) (lf 127005875314855)) (node (lf 16174686381) (lf 123710025097375) (lf 3391829) (lf 16174686381)))) (node (node (node (lf 11074084997) (lf 11363446580124630417428) (lf 130307766132933) (lf 3539303)) (node (lf 7748434236364146507923) (lf 140750240579760) (lf 68726792429645) (lf 117661971955796)) (node (lf 52231030431771) (lf 15906611405) (lf 16980549845) (lf 52231030431771)) (node (lf 1044931881915957412) (lf 5839167561) (lf 3252619) (lf 1044931881915957412))) (node (node (lf 11208351879) (lf 93696104730988573316399126) (lf 9076870068535266394278) (lf 3391869)) (node (lf 14295408773) (lf 117111478853765) (lf 131957436235982) (lf 138553498501216)) (node (lf 10773348923201055662084) (lf 123709085573321) (lf 16577781943) (lf 10773348923201055662084)) (node (lf 11611185293) (lf 68725987057693) (lf 3457321) (lf 11611185293))) (node (node (lf 9731907717) (lf 33539064504349) (lf 62129454227497) (lf 123155772080156)) (node (lf 14429708439) (lf 118210990497927) (lf 9445818464106941382832) (lf 14429708439)) (node (lf 1368103) (lf 6107603027) (lf 70926889607229) (lf 1368103)) (node (lf 11745419407) (lf 139103053652125) (lf 3408183) (lf 11745419407))) (node (node (lf 113809185431687) (lf 9298010295745849426076) (lf 136905372803301) (lf 138550545711156)) (node (lf 32437673631771) (lf 1044945627757707400) (lf 2007219) (lf 32437673631771)) (node (lf 127005875298439) (lf 990909030104334484) (lf 70926889590881) (lf 127005875298439)) (node (lf 8855234388183685070992) (lf 1004422578034032798) (lf 3473751) (lf 8855234388183685070992))))) (node (node (node (node (lf 1106053) (lf 3959873587) (lf 140752589668572) (lf 3539297)) (node (lf 1187857) (lf 12819325111) (lf 128108474212521) (lf 125356540198966)) (node (lf 981886983952629915) (lf 1794253) (lf 2056419) (lf 981886983952629915)) (node (lf 89464347826477860678582308) (lf 1761367) (lf 17249050873) (lf 89464347826477860678582308))) (node (node (lf 13221666949) (lf 846776247694688404) (lf 8707908163813707907236) (lf 3482023)) (node (lf 46732801187861) (lf 1613893) (lf 132507057627309) (lf 136353669906516)) (node (lf 53328528793629) (lf 14027448519) (lf 2023543) (lf 53328528793629)) (node (lf 1433773) (lf 6510256201) (lf 3547567) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 1107986125593821334) (lf 66527500755045) (lf 3383707)) (node (lf 1237015) (lf 1026932878649892996) (lf 62129856946225) (lf 138553901154406)) (node (lf 125906229469349) (lf 123709085556937) (lf 1153058410315284712) (lf 125906229469349)) (node (lf 1433647) (lf 139103053766869) (lf 3309867) (lf 1433647))) (node (node (lf 13490069641) (lf 68723570810909) (lf 66528037642281) (lf 98967321215016)) (node (lf 118208171532423) (lf 1035941177416278150) (lf 1007715) (lf 118208171532423)) (node (lf 56627600613383) (lf 14698586323) (lf 14020102025499227553852) (lf 56627600613383)) (node (lf 62125695639569) (lf 1826911) (lf 3178821) (lf 62125695639569)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 15504023779) (lf 3457381)) (node (lf 936845489248256136) (lf 12819226783) (lf 136904835670185) (lf 1490998)) (node (lf 85837127663781805736280084) (lf 5167947789) (lf 1859763) (lf 85837127663781805736280084)) (node (lf 89464347826477860678565896) (lf 122609976533143) (lf 141303956250849) (lf 89464347826477860678565896))) (node (node (lf 4764803079) (lf 1098981675319459988) (lf 1892455) (lf 3375481)) (node (lf 14295408787) (lf 55531042086981) (lf 1080994217999302828) (lf 126458199326806)) (node (lf 29140078370853) (lf 14966972615) (lf 7986798679) (lf 29140078370853)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 3391773) (lf 1417261))) (node (node (lf 40134925950981) (lf 66524279136297) (lf 62129454243913) (lf 136349106503696)) (node (lf 47832447049751) (lf 56629748359175) (lf 132507191877809) (lf 1966192)) (node (lf 125905692565637) (lf 132506252353737) (lf 140754200461544) (lf 125905692565637)) (node (lf 7449468967) (lf 123709890928797) (lf 3375413) (lf 7449468967))) (node (node (lf 42333143965709) (lf 12685058221) (lf 128108608659657) (lf 126455112319016)) (node (lf 10134659209) (lf 99135754491495030974873608) (lf 811059) (lf 10134659209)) (node (lf 96218610196615) (lf 1744981) (lf 9445872513900345131228) (lf 96218610196615)) (node (lf 16174686383) (lf 123710025195679) (lf 3162443) (lf 16174686383)))) (node (node (node (lf 4630683653) (lf 33538930286613) (lf 13134568226422340206628) (lf 3408231)) (node (lf 10403094675) (lf 17248542897) (lf 68727060930661) (lf 136352864600136)) (node (lf 990895282651873428) (lf 14832738501) (lf 16712114389) (lf 990895282651873428)) (node (lf 128104447385737) (lf 1108003719927611542) (lf 3162371) (lf 128104447385737))) (node (node (lf 11208302727) (lf 93696104730989123407855638) (lf 108203214782563847118569510) (lf 3539321)) (node (lf 12147990677) (lf 125907840344261) (lf 62129856897103) (lf 125359358771296)) (node (lf 55528088969221) (lf 1712209) (lf 16712130775) (lf 55528088969221)) (node (lf 11879686285) (lf 9224371956933029675162) (lf 3309861) (lf 11879686285))) (node (node (lf 11342520455) (lf 12819341499) (lf 57731273269289) (lf 100066027552796)) (node (lf 14429642899) (lf 127007486189767) (lf 9445818464107210014896) (lf 14429642899)) (node (lf 1026915284316102788) (lf 8855378520966094717072) (lf 16980599003) (lf 1026915284316102788)) (node (lf 12819243183) (lf 139103053717709) (lf 3506485) (lf 12819243183))) (node (node (lf 918828892453707908) (lf 16980091053) (lf 136904835915977) (lf 116560312827956)) (node (lf 10067542152) (lf 128106595131529) (lf 2056437) (lf 10067542152)) (node (lf 127004935774343) (lf 134705007206597) (lf 9445872510601273245884) (lf 127004935774343)) (node (lf 11879653521) (lf 122610245099679) (lf 3424597) (lf 11879653521)))) (node (node (node (lf 13221568645) (lf 11363464594523139899412) (lf 130307766132901) (lf 3178861)) (node (lf 1220629) (lf 17181425852) (lf 68726792429613) (lf 123159530176596)) (node (lf 105014031999119) (lf 15906480269) (lf 16980549813) (lf 105014031999119)) (node (lf 1044928033423917192) (lf 8120885333) (lf 3260675) (lf 1044928033423917192))) (node (node (lf 13355835527) (lf 105015642742935) (lf 9076843046387410583718) (lf 3416479)) (node (lf 14295670933) (lf 125907571875973) (lf 131957436039342) (lf 1835104)) (node (lf 99517413531813) (lf 132505178595529) (lf 16577650871) (lf 99517413531813)) (node (lf 15906218149) (lf 68725718556701) (lf 3522857) (lf 15906218149))) (node (node (lf 11342520453) (lf 68723570860085) (lf 66527500738633) (lf 126454307012636)) (node (lf 12282159239) (lf 127007083520135) (lf 9445818463007429755056) (lf 12282159239)) (node (lf 30239724216359) (lf 5704933395) (lf 68727732019261) (lf 30239724216359)) (node (lf 16040452263) (lf 9298167940976811344028) (lf 3473719) (lf 16040452263))) (node (node (lf 113811198713999) (lf 1564735) (lf 132506789388489) (lf 1474612)) (node (lf 50029859676187) (lf 1044949476249747592) (lf 2056439) (lf 50029859676187)) (node (lf 819750800968704134) (lf 1098999269653364884) (lf 70926889525345) (lf 819750800968704134)) (node (lf 1466419) (lf 1843297) (lf 3539287) (lf 1466419))))) (node (node (node (node (lf 1204357) (lf 3691405331) (lf 140752589668560) (lf 3375461)) (node (lf 792713258540826760) (lf 12819325087) (lf 136905372803273) (lf 126456051843126)) (node (lf 981886983818403986) (lf 1794255) (lf 2056403) (lf 981886983818403986)) (node (lf 89464347790445215167578120) (lf 5839052823) (lf 141304224686305) (lf 89464347790445215167578120))) (node (node (lf 13221798021) (lf 1098981675319574692) (lf 9003056068993060733092) (lf 3359091)) (node (lf 46732801122309) (lf 55530505183301) (lf 139104127590605) (lf 1736788)) (node (lf 53328528793617) (lf 14966989007) (lf 8121147495) (lf 53328528793617)) (node (lf 1532077) (lf 8120967253) (lf 3383707) (lf 1532077))) (node (node (lf 1122313) (lf 1107989974220062870) (lf 57731273498697) (lf 85771570872336)) (node (lf 30238650327059) (lf 1026937276964839556) (lf 70926084202545) (lf 1884262)) (node (lf 125905424130181) (lf 132505178579145) (lf 140754200477940) (lf 125905424130181)) (node (lf 3288719399) (lf 121510733455517) (lf 3326251) (lf 3288719399))) (node (node (lf 13490266249) (lf 12685107381) (lf 62129453998121) (lf 116559507521576)) (node (lf 118209782210711) (lf 1035945575865442438) (lf 1007699) (lf 118209782210711)) (node (lf 56628540203047) (lf 14295916691) (lf 14020102025499227422780) (lf 56628540203047)) (node (lf 11216124826914795126800) (lf 53332690001951) (lf 3227973) (lf 11216124826914795126800)))) (node (node (node (lf 1409359877) (lf 12550856883) (lf 1876069) (lf 3506533)) (node (lf 936845489248239752) (lf 860289795624386718) (lf 8855486620552901755048) (lf 116561655005256)) (node (lf 85837127663781805736230924) (lf 14027432133) (lf 1728691) (lf 85837127663781805736230924)) (node (lf 92919941079177) (lf 1108007568553951430) (lf 17249018097) (lf 92919941079177))) (node (node (lf 2617434119) (lf 1499191) (lf 108203214782563847118798918) (lf 3408249)) (node (lf 117108525670547) (lf 55531042021381) (lf 1135039063399170220) (lf 136353804124246)) (node (lf 55528357437477) (lf 16040714439) (lf 7986798647) (lf 55528357437477)) (node (lf 4094042157) (lf 14967087323) (lf 3440925) (lf 4094042157))) (node (node (lf 40134926016521) (lf 66524279119913) (lf 62129454243881) (lf 1179664)) (node (lf 10256777031044682629126) (lf 56630687948871) (lf 132507057856689) (lf 2031736)) (node (lf 125906229436549) (lf 123709085524113) (lf 8389615707) (lf 125906229436549)) (node (lf 7449600047) (lf 139103322218701) (lf 3391797) (lf 7449600047))) (node (node (lf 95117487743109) (lf 12685058205) (lf 136905372803303) (lf 131952670539816)) (node (lf 10067542152) (lf 110514274869385) (lf 679987) (lf 10067542152)) (node (lf 127005338443943) (lf 12544200348022960848916) (lf 9445872513900345131196) (lf 127005338443943)) (node (lf 11879686313) (lf 123710025162959) (lf 3244363) (lf 11879686313)))) (node (node (node (lf 9463472261) (lf 11363464596172608782372) (lf 13134550210374361710628) (lf 3424615)) (node (lf 10403111059) (lf 17248526513) (lf 68727060930637) (lf 138551887888456)) (node (lf 990895282651824268) (lf 15906480325) (lf 16712114357) (lf 990895282651824268)) (node (lf 128104984289417) (lf 1108007568553853078) (lf 3187075) (lf 128104984289417))) (node (node (lf 13355786375) (lf 93696104703966975552176150) (lf 128108608413863) (lf 3187075)) (node (lf 14295474325) (lf 112713432342661) (lf 62129856897071) (lf 126458870415456)) (node (lf 55528894341157) (lf 62128917192777) (lf 16712130743) (lf 55528894341157)) (node (lf 15906250925) (lf 1810525) (lf 3375401) (lf 15906250925))) (node (node (lf 13490004103) (lf 9224227824150620029082) (lf 66528037642341) (lf 109961632350236)) (node (lf 10671546503) (lf 113812943986823) (lf 8892402629997261095088) (lf 10671546503)) (node (lf 1026919682362613892) (lf 8855446076609906966672) (lf 16980598971) (lf 1026919682362613892)) (node (lf 11879702671) (lf 121510330736797) (lf 3522869) (lf 11879702671))) (node (node (lf 25840603766799) (lf 16980091037) (lf 136904835915945) (lf 123157382692916)) (node (lf 1228936) (lf 1044949476249747652) (lf 2007267) (lf 1228936)) (node (lf 100617059360903) (lf 121510330671253) (lf 2105473) (lf 100617059360903)) (node (lf 16174686377) (lf 122609976598687) (lf 3473749) (lf 16174686377)))) (node (node (node (lf 11074117765) (lf 11363464596172608667668) (lf 128108474179749) (lf 3285391)) (node (lf 29139004465171) (lf 140750240579760) (lf 13429788193594314162220) (lf 125358553464916)) (node (lf 855771350710796430) (lf 8707854109071898083468) (lf 16443547861) (lf 855771350710796430)) (node (lf 1044931881915957384) (lf 6510272585) (lf 3293443) (lf 1044931881915957384))) (node (node (lf 11208417415) (lf 855784546461073558) (lf 9076870067985174806694) (lf 3441021)) (node (lf 99516339626117) (lf 125908377247941) (lf 131407076245678) (lf 126459138850916)) (node (lf 95119098552453) (lf 114912858284177) (lf 2039929) (lf 95119098552453)) (node (lf 12684992653) (lf 123709890978005) (lf 3162411) (lf 12684992653))) (node (node (lf 13490004101) (lf 68723570860061) (lf 66527500738601) (lf 131951865233436)) (node (lf 14429642887) (lf 127008023109831) (lf 1007735) (lf 14429642887)) (node (lf 56628003282983) (lf 6107619411) (lf 70926889492541) (lf 56628003282983)) (node (lf 12819226767) (lf 9298167940976811278492) (lf 3522871) (lf 12819226767))) (node (node (lf 927828394321764486) (lf 34638576148511) (lf 132506789388457) (lf 116560447045686)) (node (lf 120407194837147) (lf 1044949476249731208) (lf 2023651) (lf 120407194837147)) (node (lf 1035923583082487942) (lf 1098995421161226388) (lf 70926621089889) (lf 1035923583082487942)) (node (lf 3691421747) (lf 106390194929471084095471648) (lf 3359067) (lf 3691421747))))) (node (node (node (node (lf 1204359) (lf 12282405043) (lf 140752589652176) (lf 3391845)) (node (lf 936828446616682632) (lf 12819292335) (lf 136905372803241) (lf 136351656640566)) (node (lf 981886983952621714) (lf 14631420108) (lf 2056371) (lf 981886983952621714)) (node (lf 89464347826474012186542088) (lf 103367511432038389123694614) (lf 17249050865) (lf 89464347826474012186542088))) (node (node (lf 7231862348606289805445) (lf 1098981675319574676) (lf 9003074083391570215076) (lf 3539315)) (node (lf 10537312403) (lf 55531042054213) (lf 139104127590573) (lf 123159664394326)) (node (lf 53328528777233) (lf 16040730831) (lf 8121147479) (lf 53328528777233)) (node (lf 1532079) (lf 8120868937) (lf 3277079) (lf 1532079))) (node (node (lf 22541129293831) (lf 31339772813353) (lf 57731273498665) (lf 86871082516496)) (node (lf 47832446984211) (lf 1630279) (lf 111225344864161882050265136) (lf 136355548954736)) (node (lf 99517413499013) (lf 132506252353741) (lf 136905708437736) (lf 99517413499013)) (node (lf 4228259887) (lf 123709890928845) (lf 3440943) (lf 4228259887))) (node (node (lf 7379454313395251101828) (lf 12685107357) (lf 66527500509225) (lf 117659019165736)) (node (lf 118209782145159) (lf 1646665) (lf 1007667) (lf 118209782145159)) (node (lf 56628540137479) (lf 14698602707) (lf 14020088513050138345532) (lf 56628540137479)) (node (lf 11879702697) (lf 52232909938719) (lf 3293509) (lf 11879702697)))) (node (node (node (lf 4630585349) (lf 12282388627) (lf 59930162274341) (lf 3539301)) (node (lf 1543675923) (lf 12819341489) (lf 9150634525732254580904) (lf 123158724870216)) (node (lf 121508719730837) (lf 14832771277) (lf 16980582645) (lf 121508719730837)) (node (lf 97318121808009) (lf 999917328870719638) (lf 17249018081) (lf 97318121808009))) (node (node (lf 4764917767) (lf 93694038668630720082395158) (lf 108203214782563847118798886) (lf 3449251)) (node (lf 117110136283283) (lf 11953868503918762827780) (lf 1135037413527748780) (lf 138552827412566)) (node (lf 29139809902597) (lf 13893165199) (lf 7986667575) (lf 29139809902597)) (node (lf 7315267629) (lf 14832853147) (lf 3473693) (lf 7315267629))) (node (node (lf 9731907719) (lf 1531963) (lf 66527500755017) (lf 86871887822876)) (node (lf 10671546515) (lf 56630687883271) (lf 141303419347121) (lf 2064508)) (node (lf 810742502202318980) (lf 132506252353681) (lf 8389615675) (lf 810742502202318980)) (node (lf 91277957943850287122137102) (lf 123709890863261) (lf 3424565) (lf 91277957943850287122137102))) (node (node (lf 112711552868493) (lf 16980091061) (lf 132506789404873) (lf 1376296)) (node (lf 10067542152) (lf 128107132035271) (lf 13651140118577370775602) (lf 10067542152)) (node (lf 100616656707719) (lf 121510330785989) (lf 9445872513900345000124) (lf 100616656707719)) (node (lf 11879686289) (lf 123710025162911) (lf 3293515) (lf 11879686289)))) (node (node (node (lf 10000343173) (lf 11363464596172608782356) (lf 13134568226422339960868) (lf 3457383)) (node (lf 14161207443) (lf 12752224432) (lf 68727060930605) (lf 1638472)) (node (lf 52231030448159) (lf 13758931085) (lf 16980549861) (lf 52231030448159)) (node (lf 792726454291169416) (lf 6510272597) (lf 3227907) (lf 792726454291169416))) (node (node (lf 10134610055) (lf 93696104730989123407757334) (lf 9076870068535266394310) (lf 3375485)) (node (lf 12147925125) (lf 125908377215173) (lf 1648379043718479918) (lf 131956428636256)) (node (lf 55528894275589) (lf 62127843385361) (lf 16577781975) (lf 55528894275589)) (node (lf 12684992677) (lf 68725987057749) (lf 3408169) (lf 12684992677))) (node (node (lf 110512261111943) (lf 1548349) (lf 62129454227529) (lf 117658213859356)) (node (lf 12282224791) (lf 127008023060679) (lf 9445818464107209818288) (lf 12282224791)) (node (lf 1026919682631049348) (lf 5839167571) (lf 2072701) (lf 1026919682631049348)) (node (lf 12819226791) (lf 139103053717661) (lf 3359031) (lf 12819226791))) (node (node (lf 96216999387271) (lf 139100905971885) (lf 128108608430249) (lf 136351522422836)) (node (lf 1212552) (lf 936859236700815496) (lf 2007251) (lf 1212552)) (node (lf 127005875364007) (lf 1098999269653364932) (lf 70926889590897) (lf 127005875364007)) (node (lf 16174686353) (lf 1008928926708908190) (lf 3490133) (lf 16174686353)))) (node (node (node (lf 13221601413) (lf 103915996995749) (lf 9003074085041039229124) (lf 3342703)) (node (lf 46732801122323) (lf 17181425840) (lf 139104396091621) (lf 126458065109076)) (node (lf 999903581552427150) (lf 1695823) (lf 16443547829) (lf 999903581552427150)) (node (lf 1044931881915941000) (lf 8120967255) (lf 3350935) (lf 1044931881915941000))) (node (node (lf 13355901063) (lf 1107989974220161190) (lf 1908841) (lf 3473789)) (node (lf 117110136283269) (lf 117111747289221) (lf 1974385) (lf 1867876)) (node (lf 125905692598437) (lf 132506252353743) (lf 13872528070710259417144) (lf 125905692598437)) (node (lf 15906349229) (lf 139103322218715) (lf 3244331) (lf 15906349229))) (node (node (lf 110512261111941) (lf 33538661785629) (lf 57731139051561) (lf 1277980)) (node (lf 14429905047) (lf 118211393151111) (lf 974947) (lf 14429905047)) (node (lf 30239321546759) (lf 6107586579) (lf 68726792364093) (lf 30239321546759)) (node (lf 16040583343) (lf 9298154428528259072156) (lf 3277119) (lf 16040583343))) (node (node (lf 927837190414786694) (lf 34638307647519) (lf 136904835899593) (lf 117659958689846)) (node (lf 837756402579759250) (lf 181425459019852) (lf 2023635) (lf 837756402579759250)) (node (lf 1035927981531652230) (lf 9003002017000365523092) (lf 141304224751857) (lf 1035927981531652230)) (node (lf 3959857203) (lf 1153045214564942032) (lf 3318163) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b461d483a50d19 0x1a6e34c839f0d35 0x1a6c1d2839b0d4d 0x13c02c80088d37) (w 0x8f428082448da7 0x88c27c822a847b 0x91610382408447 0x15436ac05d0011)) (q (w 0x1b6631d86068daf 0x15c2038c31700e1 0x89a2b8c57309e6 0x190c2eb457384da) (w 0x1b7631d86388db7 0x108e21184f50851 0xdec24f80230585 0x14642a9856b06ee))) (q (q (w 0x13dc1bc442986c6 0x7f411943798702 0x2dc00442338196 0x35400443818152) (w 0x13fc1ca46df819e 0xfb4168838f871e 0x2fc15c837c872b 0x160c2c786b8817f)) (q (w 0xa2c0d446e18a96 0x10242164285850a 0x16ae31d85aa8517 0x152a371c0bb06f5) (w 0x1b962c0848b0a1e 0x19c433a86630cf2 0x15b436746638cee 0x1b2a338c54509f6)))) (q (q (q (w 0x152c33ac697090a 0x19e62c186ce8cef 0x15262a584f10a91 0x1b322a5c62f0b9d) (w 0x122c2a445cf8cf2 0x17c631d85f08cf3 0x107a373c2b705f1 0x92410c46e98906)) (q (w 0x1bb616b843a8dd7 0xe4a377c53b0481 0x143c2a246f185ae 0x1bd615883768de7) (w 0xe3a371c5210dc5 0x12142a446f785b2 0x1bee0f681a88df3 0xa8237ec2b106f1))) (q (q (w 0x175c11846ff83ea 0x1c061a584068baf 0x1ac2375c1fd0dd5 0x127c2b847038a66) (w 0x143c28c86a28e0b 0x19ec05d86a48e0f 0x170c2ff85ee8e13 0x1512385c1a105fe)) (q (w 0x5bc121470d8a66 0x1c4629a85448e1f 0x86a389c48b0a8d 0x167c2e2471589ce) (w 0x18ec316459f8342 0xd841bd45c58b9a 0x1c6627584148e2f 0xbea38dc5550351))))) (q (q (q (q (w 0x6a238ec2f9061a 0x18ec2e6471f8362 0x182c31185f48e43 0x1c9610780088e47) (w 0xdb2393c1690479 0x17da10dc21b09da 0x7d40cf44ed8c02 0x18061f486f68bef)) (q (w 0xf1c37bc3bd060d 0x1cae1f7838e8e53 0x1814396c6430c21 0x13fc28682428e5f) (w 0x1cce39784308e63 0x90a049c0930239 0x170c0d0473583f6 0x94c0eb828c8e6f))) (q (q (w 0x11dc0b9819c8e73 0x1cf619684bc8e77 0x14e416d87250485 0xc4c183472582e2) (w 0x1014203832b075a 0x37406980088e7f 0x1d0e05980f68e83 0x1d1606d80d10011)) (q (w 0x1d1e24481f50339 0xa823a4c7450d15 0x152c31e474b84ea 0x1d36317863c8a97) (w 0x222a5c54b0ac9 0x1d4605c874f8156 0x1ac23a9c06301e9 0x144c2a3475585ae)))) (q (q (q (w 0x75c0e882968eaf 0x2c405380088eb3 0x1a941d186968eb7 0x10d43aa87570ebb) (w 0x18ec2db47558a62 0xe5c352475f8b9a 0x2c605880f68ec3 0x1d8e06887450dae)) (q (w 0x3d407880a70dad 0x1d843aa47638ec6 0x1d9618a84ac8eab 0x10d429887570ea9) (w 0x1d9e15b84248eab 0x98c1dc854b0429 0x1dae31485968ed3 0x17b23b6c0010b7e))) (q (q (w 0x1dae17f80010ed6 0x104a3b7c1fd0429 0x129420f477189c6 0x1dd60fe82308ee7) (w 0x10940da84cf0ec9 0x133e0a18421033e 0x6a23b2c1310305 0x117c20a4777841a)) (q (w 0xa0c14d47798262 0x13640da84d08ef7 0x8ce29782328efb 0x1df6268877d095d) (w 0x165e2cc85970001 0xa622ccc5a50bad 0x9022d2c1d703a2 0x8920bbc1770eee)))))) (q (q (q (q (q (w 0x168c2dd45d7840e 0x17762d185dc8b77 0x17520b6c16d0351 0x1db40d045a38b46) (w 0x16fe2df81a08bab 0xbfa3b6c4e30821 0x9940d445ed8bda 0x1e0636c85b68eff)) (q (w 0x89a3c1c021044d 0x164c0004785836e 0x188c2dc45938b2a 0x8dc270822e8b2b) (w 0x8de0fe8234845f 0x222dcc01b0011 0x117c0c34787804a 0x139c2b247898262))) (q (q (w 0x18e43c6c2170f17 0xde22d0c5a10b9a 0x190c2da45cd8582 0x1e3e1eb837a8c73) (w 0x15823c8c09b01e1 0xd841c847938926 0x1fe0ec807e8f2b 0x151a3cbc06501ed)) (q (w 0x9ac3bf47998a2a 0x1e6e21a85488eff 0x1aea3cec2a306f1 0x1e6c3aa879f8b1e) (w 0x1e862dd81828f37 0x104a3d1c36106f9 0x1e9e10c87a589d6 0x54a0ecc1d90101)))) (q (q (q (w 0xa8405e87a98362 0x2f61368227044a 0x840a981b10541 0x106c11247ab844e) (w 0x151427d85010ada 0x8923d6c5150a92 0x6d42b685070362 0x1eac0a482848f5f)) (q (w 0x1c2a3d8c2250536 0x151207cc0f901f6 0x1ed62c787b38a26 0xa0c3dbc2870351) (w 0x1eee2c7870c8f73 0x1d3430447bd8a2a 0x1efe1f6838c8e9b 0x1e0e10387830bad))) (q (q (w 0x1f061b383e90719 0x3843e1c3690725 0xd9400447c58a76 0x99c13881a88f8f) (w 0x8240a9822484cf 0x1eac1124271834a 0xfc02082428f57 0x1f2e19684ba8f93)) (q (w 0x5f23e6c4730a8d 0xcc07a47cf83ae 0x9043e487ce8fa3 0x1f2606f83930486) (w 0x18f42e887150acd 0x8a238ac62f0c46 0x1f3e05b80f70032 0x163c2a447d38dbe))))) (q (q (q (q (w 0x98c1dd821a8fab 0xa1c133421b8146 0x1dea3ebc29f0542 0x7c40f581a904ce) (w 0x13042b3477b8fae 0x9ac3d844c18aca 0xfac08247d9850a 0x2a40ea811f023a)) (q (w 0xd0c2034105853e 0xeaa0eac3cd023b 0x18bc30443ab81f6 0x159c3a684128fb7) (w 0x1eaa3a6c49b025a 0x17523eec26f0f5a 0xdb41018205055a 0x18bc31285f309de))) (q (q (w 0x159c31b863d0c86 0x4b438542038e9a 0x18241b684130556 0x1a40d0412d8be6) (w 0x17fc09085c3021a 0xbfc1a685ef0c9a 0xb1c15182ab05ee 0xdb43918410840b)) (q (w 0x4b431785ad040a 0x1984101854d0a9e 0xd5c1dd80f50fa6 0x26c05487090dae) (w 0x54c0e184930452 0x9ac3bf865f0d9e 0x2f4204825704de 0x19dc23f86bf0f56)))) (q (q (q (w 0xb2416787cf0d2e 0x91c358867b059a 0x1f5421f858f0302 0x14cc291850109e2) (w 0x4b6248856c817b 0x2f629a80bd0d15 0x42c2fe86430b51 0x3ee1ae80fb0756)) (q (w 0x1b3a102c5350d15 0xaae2c7867b0fba 0xaaa167c6230c2d 0x1c22155c50109e2) (w 0xd7635886770732 0x1eac13581530452 0x14cc2c7818108f2 0x1b2c27885010f9e))) (q (q (w 0x994082877e8757 0x1ec43ec80f104da 0xe6435241058fa6 0x11fc20e869706fa) (w 0x8a411381b702a6 0x42a2d6c7cf0302 0x8e41c381170232 0x188c2d485db0bf2)) (q (w 0x184430b84e70c86 0x124c0e184310406 0x1afc12b877f0812 0xe6434b847f0f56) (w 0x197c1ab83bb0052 0x26c05987090702 0x41433080cb0b5a 0x163c0c083ab0d62))))))) (q (q (q (q (q (q (w 0x140427f84f1087e 0x4160b085330a46 0x19ea08bc33f0809 0x81412382ab020a) (w 0x2f63ea8181017a 0x1514082c5150cf5 0x195a0e1c58f0233 0x1012101c6530f92)) (q (w 0xc1c102c33f07da 0xaae3bd867e8473 0xeae1a383cf080d 0x16a61f483c10805) (w 0x80c15583ab0472 0x17d42e8821b0732 0x4c43bc860b0c46 0x1afc1238181054e))) (q (q (w 0x80e0c082e7091a 0x1a243e483990d5d 0x1aa211cc2470302 0x102434187c90732) (w 0x70c12382390406 0x144428784f909ee 0x70e0c0858f0a8a 0x1a92101c6390c21)) (q (w 0x151428987d50386 0xb9211cc58f017a 0xad400182f70716 0x43c1ef80c10602) (w 0x3d407b83ad0122 0xd340318405080e 0xaae02e80b0821f 0x16b634582470cf5)))) (q (q (q (w 0x170e2c785450a2a 0x98c1dd80a30e29 0x104c32f86090c16 0x124c33d81310ec6) (w 0x170c36786bf0812 0x151428a85110a1e 0x12fc24686a50b1e 0x144428982390cea)) (q (w 0x1f5421f80bd0a8a 0x158a05ec58f0302 0x2f436242398926 0x12c4163843c817b) (w 0x61426382eb02b2 0x170a0c2c04d066e 0xe6435842eb8a62 0x37c19bc6a50d2e))) (q (q (w 0xbac28984730482 0x163c2a4854509f2 0x7bc3eb443d8a62 0x61410d864d0cbe) (w 0x17a431085f50ba2 0x182c31d86230b6e 0x124c0d484170c0e 0x1a5c35f8131054e)) (q (w 0x86a0c2c6cb0d4a 0x90a10dc5f50ba2 0x10d606f8393086a 0x1b3c14382830309) (w 0x11cc234846d087e 0x10f4289850f09ea 0x163c2a4854505d6 0x151428a867b0a62))))) (q (q (q (q (w 0x182a0c2c5310b1e 0x5c07842eb8c46 0xed41bc443d81ea 0x131e28885468963) (w 0x15222e1c53108d2 0x17be2c585e988da 0x3d407880a90da5 0x2f60c280bc8be7)) (q (w 0x6a20c2c1d1053d 0xa84141828703e2 0x25c3c345f58536 0x6a204bc37b06f2) (w 0x6411145f98506 0x36c2f945fd802e 0xe022f9c1f902fa 0x89c0d885f302f2))) (q (q (w 0x17ce0c082070bae 0x1b34303c24b0d15 0xa5c14d85910be6 0x5d43bf45f38eb2) (w 0x1b34125868b0702 0x1f3c3a241758be6 0xdf22f9c0f1040e 0x16e6286820b0b72)) (q (w 0x1b3412585f30d15 0xcc0bd417582ea 0x3b611380ed040e 0x75c11d803d02f5) (w 0x175c38f82a08477 0x1f441c045f38efe 0xa0c2f9829101da 0x8ec366824b0d16)))) (q (q (q (w 0x3b60c0817503ae 0x10ea0bac1d30e3d 0x8240ba423b806a 0x5d615082270456) (w 0x1d14121853b0d61 0xe6c352422b840e 0x8ac07880bb0523 0x1f3c3a282070f9e)) (q (w 0x2ec1be422b840e 0x182614682968be7 0x181c305c0bd0d99 0x14841b085f28c23) (w 0x101c18c84ae8c2f 0xd2c033462389ae 0xa7c0ef8623069e 0xc44203462383d6))) (q (q (w 0x11ec1a584d88c4b 0x135c18d80728c73 0x18e4033834f0112 0x7ac14f81dd03be) (w 0x43403480f88637 0xe3a07cc1210216 0x9ec14d410b87d2 0x3b4115434f84ae)) (q (w 0x1ac2076c611017a 0x3c435280df0736 0x90c01983808457 0x81c05b874501ea) (w 0x13c4290822b0c73 0x3b6305861101da 0xa7c132826b0f6d 0x78c326422b8542)))))) (q (q (q (q (q (w 0x1d1402c860b8d96 0x13c431c80f101ee 0x18e6369860a8c23 0x1d1407880f50152) (w 0x164410386110f9e 0x8ae07681e10456 0x1b32308c5150d99 0xc6c311463b8e1a)) (q (w 0x1dfc14280e9000a 0xc4135826d04de 0x3dc150829f0c76 0x78c325431b8c22) (w 0x1c3400486c700b2 0x1a5a311c03101a6 0x11fc19b463b8732 0x14043e7822902a6))) (q (q (w 0x188c36685490a8a 0xc6c150826b0c22 0x3dc0c081e10456 0xd04044462381da) (w 0xf1c1de8073060e 0x1f3c114864b012e 0x1dfc2dc81e303ba 0x9ac136829f0d8e)) (q (w 0x3dc01881e10542 0x16e620e8152812f 0x14041be87cf0452 0x25c2a4854509fe) (w 0x784150826b0302 0x60418d86110c46 0x25e07681e10456 0xc6e2a48485066d)))) (q (q (q (w 0x182c19b834d0115 0x1c343bf81dd0636 0x2ec07582210d9a 0x78414f82a1012e) (w 0x8441ae409781da 0xa84110870d097e 0x25c07886cd03c2 0x3d4054863901da)) (q (w 0x25e076809701e2 0x181c04b858f0d99 0x102421740978456 0x88616d82fa81db) (w 0x3a2115c7850451 0x8f218dc0050006 0x1024218433783a2 0x54a1aec52b0592))) (q (q (w 0x1216114837d056e 0x181e28a858f0e21 0x184632481e30d41 0x188e1a5846f05f5) (w 0x185231cc285053d 0xf241bd46158c5e 0x25c126867a8c5f 0x9cc13481a88c87)) (q (w 0x68c0d382788c97 0x190e32186cc84f3 0xcde1438337053d 0x3dc341c01b06f9) (w 0x13fc27880b90d53 0x1b140e186748d8f 0x182a0e1c4bf0bde 0x143c04b8473021e))))) (q (q (q (q (w 0xa842a485450a26 0x70c31d80bd03c2 0x1a9432185490a6a 0x190c29a85450a26) (w 0x1f2205ec6430b1e 0x152427b84f9086a 0x163c35885350e1a 0x2f60c08643017a)) (q (w 0x16b2087c1dd0c95 0x1a2a04bc097017a 0xb6c31140bd848e 0x15ac28184268387) (w 0x9bc0ba829a8bdf 0x188e2bb86ce82eb 0x190e103820b01d1 0x7600e81b902a5))) (q (q (w 0x762038c01f00e1 0xe403f41d98072 0x1fe28a85d68073 0x1be233ac5330ead) (w 0x2cc2b946d38b16 0x1c5602b873a8ae7 0x17ca38fc51d0ecd 0x11141ae45f38a42)) (q (w 0x17be28b85ee86bb 0x1b8213bc2770f5d 0x14e40bb46e18a2a 0x10d629b843482ef) (w 0x133a07dc3e701f5 0x167400043e78a2a 0x62cd8000899f 0x6822cdc5bd0341)))) (q (q (q (w 0x171c0e741a18b82 0xbfe2f582fe839f 0x16c2277c62709dd 0x18d42cd459d8bc2) (w 0xbfe31a82fe8b37 0x22d8c6290bc9 0x18740d040018c3a 0x16f62ff85e68343)) (q (w 0x1e0a267c5ff099d 0x146c13b45c18a2a 0x5de0bb823c84ef 0xf9a214c3030851) (w 0x14ec3e443e78902 0x178609887a68b8f 0x14242b48491084d 0x14741bc837d076a))) (q (q (w 0x179e09884168bcb 0x17ae09887190429 0x220e1c0550385 0x7fc2ea45ff8572) (w 0x85c097861d8402 0xadc17e4627843a 0x54a314c34b08f6 0x18d6114822b0032)) (q (w 0x17ae39086d90bd5 0x11ec1a582bb05f9 0x1f6c3d282148e33 0x158c320863d0b46) (w 0x18f609884590926 0x1c8e0b885390875 0x1cee25581bf0add 0x1c540cd81b102ad)))))))) (q (q (q (q (q (q (q (w 0x85a38ac17308ee 0x9240fe853f0b8a 0x50c10582288e9b 0x1d9e05c80088eb3) (w 0x10540d783090e15 0xa9c34b47838826 0x115436547858d7e 0x116c35f44558d7e)) (q (w 0x5bc004445b8d2e 0x1cec2b5416f8e62 0x1b8e3e386e28e77 0x1e961bb83150e75) (w 0x138c2e882eb0825 0x4c422c863d042a 0x7bc2fc44598926 0x17e6150829b03d2))) (q (q (w 0x7a43d5c287053d 0x11622fcc5f90c96 0x21222cc63d09ce 0x89231ec1d303ba) (w 0x9c410487af8042 0x9dc0e981a904e3 0x1ec60ba82a10536 0x15822f1c5e3055d)) (q (w 0x1b6436e841309c6 0xd6c1ac876a8ac3 0xc640dd84aa8ed7 0x14042b6856f044a) (w 0x6d438d47b789f6 0x1eca38dc5710ade 0x58c2ea47c78a66 0x146c3d8416382ba)))) (q (q (q (w 0x9c411347b184de 0x7a40d442718412 0x58407647c983de 0xc5e18b80728fa7) (w 0xbda3ecc1610861 0xf4c37a47db85aa 0x1f7e24984108fbb 0x94414081a10bbd)) (q (w 0xa061fa838e8343 0x97612e854f0ac9 0x127205fc521017d 0x172217fc2ff0c36) (w 0xe320f2c1e50b36 0x12722e4c53705ae 0x71c118449d835e 0xbe01784308463))) (q (q (w 0x3b60e481c501d9 0xba0e2c2eb0c61 0x9bc2eb402d805a 0xb5c21b402f8a36) (w 0x158e3b685628393 0x1bc22ebc011030d 0x14ec12245df86c2 0x19340fb86ca848b)) (q (w 0x2bc11584848fc3 0x121605f85210416 0x14ec16c80e70725 0x1f9629687d28fc7) (w 0x58420a8781030d 0x154c18347e78812 0x1f4c19084308fd3 0x5842968409088e))))) (q (q (q (q (w 0x17261b085c88643 0xc1a3e9c2d705f5 0xb0a3f5c33b068a 0x1fb61bd837d0626) (w 0x15b23f7c005015e 0x177430c47f18aaa 0x16662cc85b48fe7 0x6a23fac3d3060d)) (q (w 0xe4a3fbc1f103d6 0xb4418347f985c2 0x1f6629687d88ff7 0xbe23fec2b505f9) (w 0x5ea3ffc71d058a 0x5ee21d843703b6 0x200617d871d06a9 0x200e17d801b05e9))) (q (q (w 0xdf2402c2c505e9 0x1ebc1134807815e 0x202601882f68f5f 0x22096c2570259) (w 0x1264208480b86d2 0x59c11a42a5854a 0x5a60b4823e82cf 0x41a24cc79b0871)) (q (w 0xc0c1ed4107812a 0x5403943db87c2 0x101200ac0890116 0xefc18343e18672) (w 0x1bce2c086f28f37 0xdf2406c32b05c9 0x154004480f8a26 0x17405b80f69023)))) (q (q (q (w 0x162428d81749027 0x205629a86f282eb 0x19a40bc49f0ad5 0x3c407a80c1000e) (w 0x1fdc3d54819887a 0x206e2fa82690c96 0x18fc1b684e50acd 0x104430682eb09da)) (q (w 0x2076276836c8823 0xfb440fc03505c5 0xc1a410c3910726 0xcc11d4823868e) (w 0x20962c185448477 0x1d4410785ff06f9 0x206e2c3881a904f 0x2092414c05901ed))) (q (q (w 0x1cc41c948258a1e 0x11fc263482b81be 0x20be19582e2905b 0x13c06ac0d501e9) (w 0x20ce06e80f49063 0x942dc4835809e 0x3c401880f68b73 0x20e600d80f6906f)) (q (w 0x89a41dc22b02a5 0x11b42a1483d8a42 0xd841c9483f8a62 0x210e01e817c9083) (w 0xdda3efc4090fbd 0x8ac2dc484586c2 0x212615b8376908f 0x2102425c34b09b5)))))) (q (q (q (q (q (w 0x1104209484d81ce 0xd2c202484f8812 0x214e2c7840290a3 0x21561bb802306f5) (w 0x16c05848578a26 0x89c105878690b3 0x13c41bd485b8446 0x50c111485d8722)) (q (w 0x218629b81c890bf 0xe4a3acc51f0eb1 0x18b429f48638a6e 0x219e0dd814e90cb) (w 0x1bc2434c06501e5 0x9d42b746f18a6e 0x21b615b837c90d7 0x18ba402c8031009))) (q (q (w 0x1e84307462f8a32 0x21be2d1860e8f43 0x21c61c8832b0725 0xdf2439c5330721) (w 0x89a43ac37b0626 0xfc1c848778a2a 0x14cc1b08879871a 0xc941b3830690f7)) (q (w 0xbec38e8393071e 0x21f6019803d0a66 0x179243fc03d0725 0x85410b81290136) (w 0x2206029819c8bcb 0x1f72436c51d10d9 0x2d43c747dd8a32 0xb6c17c478f8a32)))) (q (q (q (w 0x205e28b881685b7 0x100a441c6250ae1 0x7f410b48858b12 0x10061a18400910f) (w 0x2ec444c2b706f1 0x82c1b480989117 0xc1a446c0d30152 0xa7a300c3950c02)) (q (w 0x1fc2447c19903ae 0x17438c47f1893e 0x3d401e819a8e33 0x224e1b2886c9123) (w 0xc441bb85050ad5 0xbda44ac519061a 0x11d42a3489780ba 0x226e1b486f09133))) (q (q (w 0x14cc0bd887d0875 0xbd243ec47305ae 0xb4419d847b056e 0x15419282f6913b) (w 0x1c5a44fc0dd071e 0xadc42248a18176 0x228e1b38390908b 0x14242128867083d)) (q (w 0xd2c17e486789ee 0x224e0558892914b 0x36c453c05501e9 0x1c162c287049153) (w 0x22ae1e4851906ed 0x8a2456c1710485 0x20aa457c0bb0a42 0x22c629d8033006a))))) (q (q (q (q (w 0x1d5a459c30307ed 0x14ec3ca48b58a6a 0x22e603280f4916f 0xe3c1c882e11015) (w 0x824112480b8a6e 0x79c37d48bb8286 0x8c1ba82c48df7 0x177e29b85de917b)) (q (w 0x22fe19c8343060d 0x8f401b80d700f9 0x5c0cb40378072 0x187410b40398042) (w 0x187628e884480fb 0x13fc27880ab06f9 0x1bd61e386f4908b 0x104a460c28702d1))) (q (q (w 0x10d42e348c38926 0x1c3e073870e886b 0x3d2462c5610c59 0x12ac2b648c79162) (w 0xd8443648c9879a 0x72620581c89197 0x14fa466c5150e19 0x1e5a462c493118a)) (q (w 0xd9424248cf8176 0x147c13288ba890b 0x4f609e819e9177 0x23462bb84630a7d) (w 0x1e72469c5350a8d 0x168c30c479d8136 0x235e192840691ab 0x236627b84f90b8d)))) (q (q (q (w 0x226a46dc05b01ed 0xf34441489b81a6 0x22f618988bc9107 0x21ca38bc5130e2d) (w 0x1484450487386c2 0x1f3629887cc9143 0x2252424c51d1091 0x145c3f84895861e)) (q (w 0x1ebe28a87ae8fe3 0x1c3a426c53b1099 0xf0c214470f8a76 0x1fbe29087ee8853) (w 0x1c52415c53b1055 0x14a43a647158006 0x1ede27887b68e9b 0x223a46ec0231071))) (q (q (w 0x16242fc488f83ce 0x1f9e22387e68bf3 0x1fba3f2c4470fc9 0x15c38a47ef86ca) (w 0xbe401187fe8e2b 0x114422e86bc8047 0x1f0e04887c28d7b 0x1f1429d816f0725)) (q (w 0x1024098841482df 0x23c01685d491bf 0x86410a81c704a2 0x168c3ba82350306) (w 0x14b40fe85dd0b76 0x6b410a41c782c2 0x16ec2d181c70306 0x60a0e3c16103fa))))))) (q (q (q (q (q (q (w 0x111c07681cd0b32 0x3b63f281610a5a 0x4c016808f099d 0x1b6c10c8415046a) (w 0x16dc2da87210db2 0x4c4296840903fa 0x862009c161088e 0x7f42d181c7001a)) (q (w 0x15341ad84ee811f 0x130c24e84cf055e 0x1e0c00782e90612 0x23c30784150826) (w 0x4c0c381830056 0x1cdc2cd85bd0c36 0x58422384310642 0x7f407684090a5a))) (q (q (w 0x13ba007c7e50262 0x13ba009c55106be 0x16c42a782af0ed6 0x3b618485ed05fe) (w 0x13bc2c983590bc5 0x3c07685510026 0xba418484c3035e 0x23c30784150826)) (q (w 0xac0c187e50642 0x5842238431030e 0x862009c4090a5a 0x211c457402b826e) (w 0x151427f85010be6 0x21bc20a40ed8176 0x107416141378432 0x220d7c875004a)))) (q (q (q (w 0x188c36541c780a6 0xd2c1e58406839b 0x117433742518b22 0x1c00180c085d3) (w 0xd743f98234800f 0x2dc41440c18a5e 0x34c05480f085ff 0x148441d88ae8643)) (q (w 0x2ec46d43598176 0x19841f286b086b7 0xf96294868a86bf 0x127629385290cfd) (w 0x1ab2261c8810011 0x127624e86870a5e 0x65a2a8c3c30fe9 0x1dc411c416b82d6))) (q (q (w 0x166606780088b27 0x21d41be87970585 0x148442f82270a1a 0x64c07b459b8176) (w 0x130a2dac0bb0b63 0x63c07b44c386b6 0x130c03287ee8bab 0x2ec2ea8143033a)) (q (w 0x130c0c680f68987 0x6a2261c0bb0b6a 0x2402986fb02d6 0x99426182290416) (w 0x2ec290859b04d6 0x20dc004416b86b6 0x15e42be86c886b7 0x166e2bc86ce8987))))) (q (q (q (q (w 0x49e32381270c9d 0x49c09181250c89 0x49646b84028247 0x1fba093c6d90bc1) (w 0xe3a057c0af0eb2 0x1f022dac031006a 0xc1a2eac53705ae 0x15aa2f0c3490682)) (q (w 0xdfa253c73b094e 0xfda2f1c4f50a12 0x11ac0e445ed875a 0x186e24588d28393) (w 0x67a165c2cb0861 0x1352322c48b00ca 0x16ca323c1bb0362 0x3d209cc139099e))) (q (q (w 0x14c436245b380a6 0x8d4275842e8c9f 0x862343c5dd0e5a 0x640cc46c98262) (w 0x14943624759833a 0x1dc606f88b68ed7 0x85410b80110271 0x1f2403680848023)) (q (w 0xb8421d406d80b2 0x1e3209cc53702e6 0x1b7439083bb0146 0x14e629c88ac8f07) (w 0x1e3615c80b906f1 0xae41bc801705ed 0x216c28685f28f83 0x148405d8837044e)))) (q (q (q (w 0x3d404880f68fcb 0xeec24984108fdf 0x5843ba441184c6 0x1fce299882c8eeb) (w 0x20a611f88430481 0xd623d0c7a10825 0x2e407b483b817e 0x62c3af82149087)) (q (w 0x1d7e09881fd0317 0x1f4204bc0970cdd 0x2ac07947d1807a 0x37c07a484781a6) (w 0xd66103835890bf 0x2152456c3611155 0x22de1e4851906c2 0x8fa46bc03f05c9))) (q (q (w 0x140411248e189f2 0x10443f422589e2 0x12dc2cf861e90ff 0x167e25a870a896f) (w 0x4c4427872f001d 0x124c22c826104b6 0x187e05a80f0801f 0x852397c04f01e9)) (q (w 0xec17148e38262 0x102409888c28077 0x2396010814e9187 0x1052473c1ff0429) (w 0x165a099c133055a 0xde22cbc5bf02be 0x138c21745bf8036 0x1024047818691d3)))))) (q (q (q (q (q (w 0xd2c17a408f8262 0x162415048eb88de 0x57438548ed84de 0x1ee412048ef859a) (w 0x3600685d691e3 0x19520d6c1ad0305 0x239a2ebc68f07a2 0xf34183465584b6)) (q (w 0x1dec36548e7877e 0x872479c65f0d16 0x10ca47ac12b04be 0x147c2b9443382c2) (w 0x23de23b82f48ae7 0x232247cc05302fd 0x1bec38d88bb0aaa 0x23b437f81e704ee))) (q (q (w 0x1bea2aac51b04de 0xa0e150829b0506 0x9a432586fb0f55 0x102420946ff8506) (w 0x159427382148f57 0x105e24984169177 0x1362053c0a701e1 0x14e2464c34b0912)) (q (w 0x81c29c48fb841e 0x23ee47d800891fb 0x11dc29c850b0e45 0x23fe04880088a73) (w 0x55a2aac5890aa9 0x11f60cb819d08fa 0x1dea1f8c3f1060d 0x1c9429c49018b22)))) (q (q (q (w 0x1f5c0f382668a73 0x77c3e542838506 0xd0c15a82f68e4b 0x1f5e460877e8f97) (w 0x5a2460c39b0d99 0x21dc115877f0f72 0x5a628a8535040e 0x22115c2070fad)) (q (w 0x24406d822b0b82 0x5a6460853502d2 0x8ac478813b00fd 0x81c460853502d2) (w 0x122c3ea407f8cf6 0x5a61a483068277 0x352115c585102d 0x162c2a445c180a6))) (q (q (w 0x1db43c947d7890e 0x205e16282fc8edb 0x744011804102fd 0x122c322819b0452) (w 0x1c4c298850100ca 0xc8c40b46458a2a 0x3d240bc7ff0602 0x205c481c2e5007e)) (q (w 0xf9c32281410ffe 0xf9e27e85310a92 0x189639d86250ad5 0x122c389806507cd) (w 0x14541c1836b0c76 0x19e42c086ba87cf 0xe5c1cc83e70d2e 0x152203fc8c100fe))))) (q (q (q (q (w 0x22621f3c4870afe 0x59421746458a62 0x1fc33d4817896a 0x22660db82a080ff) (w 0xaac482c7ef0011 0x12841598422920f 0x128616a83068847 0xbe417e832305c9)) (q (w 0x242e01f80089213 0x243627884fd0849 0x66c0bfc1d102fd 0x120426341d1833e) (w 0x243e1a38406898f 0x1522488c34509b5 0x14bc342491388ea 0x14442a146858a56))) (q (q (w 0x245633c86968a87 0x1a4248bc7d50d75 0x12042a446918cf2 0x3ca348c6911233) (w 0x155c2e7491b808a 0x103427d8624923b 0x1a442a2868f0bae 0x197a2ebc50f0cf2)) (q (w 0x1cb400946918146 0x1c6e0e9871a923f 0x183c30285bb123d 0x7f420481310826) (w 0x11fc1ec84aa923f 0x15242b784cd036a 0x197c13a874b0ce2 0x155c41284fb0d2e)))) (q (q (q (w 0x11fc2a441b58a1e 0x8fc2d2882887b3 0x15543d687b0847f 0x10ea266c26f0b06) (w 0x93433747ad807a 0x248e37d819c9243 0x5da174c2e90d7d 0x1b020bbc7b901a2)) (q (w 0x4a335c66b08c6 0x1b642ca82cf0266 0x4c420485d90bb6 0x35c19b413383fa) (w 0x43403580f88d83 0x3e63f887f680d7 0x1dca3f8c249110d 0x4cc3ba47738566))) (q (q (w 0x1eae22387aa924b 0x4a3f4c1250fd1 0x4c434586c503fa 0x18940ea87e8924f) (w 0x29a3f4c3d10d2e 0xaac45480090e92 0x166407840a78d16 0x24ae3a280f49253)) (q (w 0x24b62b583110e75 0x167a497c1b7084d 0x4ac10a459f8966 0x3bc01084249263) (w 0x622499c05d0576 0x7c18b40498092 0x24d629986f2862f 0x108a0e4c5370391))))))))) (q (q (q (q (q (q (q (q (w 0x111c46f442388f6 0x3b628980ec91bf 0x10ca3bac52d0ee9 0x110446144338a5a) (w 0x205e29688169187 0x4ca007c247001d 0x28c2084133848e 0x247e223891e8823)) (q (w 0x12aa009c1310025 0xb0c2b781bf0df2 0xc542a4841910ae 0xf242b584ff06ee) (w 0x160428787b309f6 0x10661238774862b 0x4ca255c2630f05 0x91c0094133888e))) (q (q (w 0x1dd62bf86f88027 0x1e0e34b847f0d7d 0x18962a983bf0c49 0x4a49bc64f0de5) (w 0xab4009c72d0b2a 0x86409b85cb0ba2 0x19ec0fe84090262 0x1f5421f89370cde)) (q (w 0x1aec04b88150d16 0x1e0c3ea4815872e 0xe641cb86bb102a 0x8d41c28432902b) (w 0x24de0b085d90c26 0x11fc2a2826f0f6d 0x1a3c3ba86e10b06 0xe5c1cc850f0aae)))) (q (q (q (w 0x1aea266c815099a 0x1b9434b468f872e 0x133626683990d1e 0xbda370c21100fd) (w 0x1b32372c0f7117a 0x18d407b44cd899a 0x143c37985010eeb 0xf4438087e88f6f)) (q (w 0x143c2c083990d2e 0x1fa4348867a8fd3 0x26c3db868f099a 0xf623dbc4cd0d1e) (w 0x1edc1cc86970b02 0x175a2c0c6cd0d1e 0xf9c33180a30b06 0x13342ab83970732))) (q (q (w 0x160437085810302 0x1c6038811487cf 0xf9c1cc87970d25 0xf9e266809b0b02) (w 0x133622484510cd9 0x19bc2c0c4510d89 0x198e1cd83e68baf 0x110e35f84430d89)) (q (w 0x1cea093c721024d 0x841bc466d8aa6 0xa6c38d82a08d1f 0x1d640dd81568d27) (w 0x97c39b46e18332 0xc34161471b84b2 0x1ede23987568e77 0x1d123f4c2bd060d))))) (q (q (q (q (w 0x1dc04248159072 0x494214882280ef 0x208e1e48701080e 0x1e7410e48398b0a) (w 0x28426745eb8bd6 0xb0c455479d813a 0x24e629888249157 0x238a3cec79d0e35)) (q (w 0xe7c366493b83fa 0x24f42988544927b 0x192a49fc5190aea 0x250614f82a103ae) (w 0x165449b84c50ec9 0x7f422685d10e42 0x124448f44c582c2 0x15d433c866e926f))) (q (q (w 0x28449b86709287 0x131447186c904ae 0x19dc0fe82470f06 0x1a14345864f0a92) (w 0x155c3888825036a 0x24fc1ce85190aea 0xe7434b893d1286 0x13fc280883a836b)) (q (w 0x1524076867a898b 0x19c62ba89150aea 0x24f2076c0ed0a91 0x6d61ce81b50ce2) (w 0xdda015c0a10055 0x14641e180a186c6 0x1b342be86ca8ce3 0x1d1e03287468d0b)))) (q (q (q (w 0x1b8241dc0ab038d 0x11c40b684d3093e 0x68c0d2828c82db 0x1b86123866e89a7) (w 0x16ec2d1800d0d91 0x4c448f87ab0c1e 0x1eae0b081fd088e 0x7f43d5812d11c5)) (q (w 0xd741018788825b 0x14641eb886a8407 0x15d441186ba87af 0xa8c2f34823836a) (w 0x21be437821c90d7 0xdfe21388e506fd 0x1aea472c16106b9 0x215445541b5836a))) (q (q (w 0xc1a455c3c90a32 0x14642038625112a 0x208c2ba86258792 0x13c03b4915836a) (w 0x2ac3e480778012 0xc5c134864b06a6 0x129c424885506f6 0xd8c338856f07ae)) (q (w 0x225428c83070aa6 0x15d418bc3c9080e 0xf5e0da8823122a 0x6d41e485750249) (w 0xf2409241b587ae 0xce619c83fe87af 0xffe1e481250c49 0x135a253c5051155)))))) (q (q (q (q (q (w 0x22542534625897a 0x129e1e48519125a 0x6d633181b50d49 0x208e30c85a30259) (w 0x23e2dd8161011d 0x5242ac39f0d75 0x7a414f401580f6 0xb34145407b8f72)) (q (w 0x128417b42cd8966 0x22ae05a83788943 0x22c150810f053d 0x1b7a087c1f300c2) (w 0x3a248ac0f50172 0x120c17e491f812a 0x19ea49bc2b700ca 0x14243b9493d82d6))) (q (q (w 0x1c7e241871e927f 0x1f72230c4610d2d 0xbe41918307127e 0x146403289370ce2) (w 0x1184365493f856e 0x1b14227869688c3 0x250e41c8854889f 0x219a1bfc92f06fd)) (q (w 0x16241ff492f8172 0x25164a1885507ff 0x25142c483d7062d 0x3d218bc94310aa) (w 0xffa42ac43d1076 0x208c47243ff9072 0x250e18b86cc9047 0xc5c48e85490d99)))) (q (q (q (w 0x1b143d586be928b 0x25261ce8668928f 0x1acc41184fb1049 0x15fc4a4839d0d6a) (w 0x14644a2848f091a 0x1a2a359c67b0d2e 0x15fe2bf85190e22 0x15fc35986e10cf5)) (q (w 0xffc4a2848f091a 0xffc076894287ff 0x250a076c317123a 0x1bc2076c0ed1272) (w 0x11dc21d43ff81be 0xd841c6457f85ae 0x20861b488208d67 0x1042411c4f70719))) (q (q (w 0x11cc21b4411854e 0xd1425e8646923b 0x165a323c1a30602 0x24bc1bb459782b6) (w 0x75c0c2492f86f2 0xc142148352830b 0x212449644298606 0xefc2a984290696)) (q (w 0x10a6351870706c6 0x22161f483bf1109 0x1c1a470c4f111c1 0x1ac21f3c6ad07ce) (w 0x1ec325492d910a 0x9cc38884070852 0x24b433187070ade 0x1ee2a983bf0b12))))) (q (q (q (q (w 0x198c03d83170d49 0x1ee414d407b925a 0xbe017826f0292 0xce20a4c2d10719) (w 0x12942b8433987da 0x522214c30711ce 0x200c004414987da 0xf861f683e0894b)) (q (w 0x198c3584571860e 0x15c449cc6a5125b 0x16241e4807b03aa 0x251609283069287) (w 0x1ec2c481d51286 0xcdc06f83f89287 0xd4c441864b0d82 0x16242018125080e))) (q (q (w 0x17e440d894300f6 0x1bfc01787b080f7 0xf2449c402f8b12 0x37c40c433780f6) (w 0x1bfc2fc802f066e 0x250c03d83c907a2 0xe9c34b402f8b12 0xcde35286cd00f7)) (q (w 0x37400443d1926a 0x1bfe19183068bf3 0x1a742f781290315 0x1a8430884650ebe) (w 0xc3402681fd04ae 0x19f444183470622 0xc1c33286490ce6 0x101c04b802f0d1a)))) (q (q (q (w 0x162420183e9024a 0xc36287870c8317 0xf421a3c36b07a1 0x22541a943d18792) (w 0xfa40b4818b1072 0xf442038403024a 0x10a0b4c589068e 0x1f44027807905be)) (q (w 0x7e4214800901ba 0x5d40e983bf016e 0x9dc07c829b0d26 0x23b43d8826f0642) (w 0x10e2c481690a36 0x18f41a4803900e5 0x9cc325810f1282 0xa8414f874b01ee))) (q (q (w 0x13e2c481f300c2 0x3ac171810b060d 0x20e423e816d000e 0x6140d381a30aaa) (w 0x79c14f81df0e96 0x101a030c0430b12 0x13c03083530f36 0x1a92027c5890086)) (q (w 0x225419b406180f6 0xc3402783cd080e 0x1d04078404f8b12 0x236a027c04f01d7) (w 0x79c0c2804f0072 0x220a01cc0430b12 0xe418385890c96 0x13c44114039910a))))))) (q (q (q (q (q (q (w 0xf2418683368087 0xe62c48039024a 0x221401c81d50ae1 0xec41fb40398b12) (w 0x1fea027c38f0726 0x42e3e18795075a 0x39e07380e10011 0x4624b84930021)) (q (w 0x14c42058469086d 0x5a614486ee821f 0xc1c3f483c706ed 0x616130893082db) (w 0x62e280850d0719 0x1dea0d3c4690849 0x8343fb41d38b1a 0x79e414829f03bf))) (q (q (w 0x150a0fcc58d0e21 0xed42b4420d88f2 0x20bc1c9426186f2 0xd8429d80df0ee2) (w 0xa8c207826084e7 0x9de1e7840084c3 0x1be208ec3c70239 0x248422c429b8b1a)) (q (w 0x172c00985d085bf 0xf2c1bc401383fa 0xd1e1de8402866f 0x364395434987d2) (w 0x10dc0ed84ba8763 0x26c25843bf8876 0xf461f68878879b 0xdf21fbc3e910f1)))) (q (q (q (w 0x2ec41e44018172 0x10bc30a81ce881f 0x11cc1698804839f 0x1a2c0fe81368853) (w 0x1b743c588e288b3 0x1b7445d44658e42 0x144c3ba44978e42 0xd6a258c7e5043e)) (q (w 0xe7435d436586ca 0x1c0c2b8c7d50a87 0x21b42dc86970a8e 0x12c40a683650be6) (w 0x12c63f281b70a26 0x17cc43a88cf0585 0x16c4289854709fe 0x1c2425881430282))) (q (q (w 0x1eda0a1c67b0d4a 0x10243d044b18a62 0x6bc1be45b982c2 0x50e0a186cc835f) (w 0x1076012841d02a9 0x1a3a11bc161046d 0xadc43345ef804a 0x23419480848c23)) (q (w 0x8362c6820c810b 0x53c20d81b70ad9 0x10741be80b902aa 0x160c27d84ff0a92) (w 0x226220dc513104a 0x2e420ec14f0362 0x15241ec84ff035e 0x15b610885130f66))))) (q (q (q (q (w 0x23bc345882b0d61 0x10bc163815902c2 0x153424a859f085a 0x15a412e84dd09c6) (w 0x184c2d186410aca 0xee41318497043a 0x2d40a7865f0356 0x844094809b0172)) (q (w 0x19d20d5c66f089a 0x144c1b088cb035e 0x9761ce8696835f 0xd940d786b110da) (w 0xd9600c80f6835f 0x163436581ab035e 0x170c362856d0aea 0x6ae108841b0d9e))) (q (q (w 0x163c3d986c70839 0x22c41ce86b0835f 0x3c407a80ab0012 0x16b445a87830e92) (w 0x55420681ab0dc2 0x8440d786bb0cde 0x6be05c83648357 0x184443641ab8356)) (q (w 0x106e1f988a2881b 0x55a0d5c1ab0d99 0x1ecc15086c7036e 0x1f542c784810322) (w 0x3d441d80f0883b 0x10720d7c1af0dbe 0x2e446d441d8422 0x10b611680f50e92)))) (q (q (q (w 0x68c0d281b70c11 0x3dc05c8157092b 0x15b621684810322 0xfc34b83051001) (w 0x2d4004839d0202 0xa4c12a80f70fde 0x67449181f3052a 0xf448241018d76)) (q (w 0x1404381831b0202 0x15243ab867509f6 0x84407a842d0ada 0xf636681ab083a) (w 0x406243858d0a91 0xf60d586cd007a 0x1d5c34b839d0e05 0x1aec01e819300ca))) (q (q (w 0xf636681ab083a 0xf20c9c91501ed 0x8e201ec1ab035e 0x168c31f821509ce) (w 0x124c427860f05d6 0x8561b0880e8357 0xf6352803d0285 0x14fa0a1c77711e1)) (q (w 0x1dac17c8239887e 0x24378805505b2 0xadc1b088930e82 0x19ba12ac8cb0042) (w 0x113c233840b0272 0x1daa09cc697087e 0x5b2149c5230ff2 0x14741b083ed07d2)))))) (q (q (q (q (q (w 0x19bc0a2800882db 0x4e634b84670272 0x5b429f877107c9 0x1e5214ac3a90d76) (w 0xea435d80d302da 0x1a5c22781390a6e 0x95434b413984aa 0xf43528139052a)) (q (w 0x9563f1868a8273 0x1c2444986eb0012 0x26c1b0803d0252 0xa5635288cb0042) (w 0x197c1e982630d9d 0x2404880ad0216 0x1bac345853b0fc6 0x42e04d8361043a))) (q (q (w 0x4e431985a30529 0x227433887f4852b 0x14f42bc86850d9e 0xe5218dc61d056e) (w 0x1bd41de83070e82 0x92412a441d86c2 0xd8444987090012 0xc6c14a86a51196)) (q (w 0x1874010841d0d76 0x1a9428e803d1196 0xa5601a80f484ab 0xf1c37f431b909a) (w 0xe3c2018405077a 0x15d41d486bb02da 0x1bac390862d0272 0x2418d868b0492)))) (q (q (q (w 0x8405587410e12 0xf409486a50136 0x3aa09cc2550d2e 0x4e41b0837d004a) (w 0xe3209cc6a50a3a 0x5b629b84370662 0xc1a0bdc7ad02f5 0x2161ea83c5010a)) (q (w 0x197c1e281070221 0x14fc316849704c6 0x6940db86cf0af2 0xdf433d81510a32) (w 0x9401083b50c2e 0x37c3a085ef07ca 0x741b0812901b2 0x37c345410785d2))) (q (q (w 0xb743df41118496 0x1ca42f742558a6e 0x1aec12a87410637 0x19bc0888361020e) (w 0x1b2c0e682de820f 0x123c0d881bb09aa 0x5441318323065a 0x197c02181490cf6)) (q (w 0xf2c1f684f10a42 0x17bc18d837d0d9e 0x1d040128021116e 0x19bc35f83610a7a) (w 0x37c4934151820e 0x18cc31585bb0e5a 0x1dac08885790a7e 0x1b3c28c837c8223))))) (q (q (q (q (w 0x1afc1b0867b0222 0x1aec08382e90cde 0x84012800b02a2 0x41e3a080250c2e) (w 0x92c362891b0fcd 0x1fb4151868b0de2 0x1484384861706b2 0xd8409481550422)) (q (w 0x4e4083866f0d7e 0x3ba088c6a5007a 0x41c08880210032 0x41e352803d0272) (w 0x2172088c395060d 0x5461b083e9077a 0x2404c81150205 0x26401a80f28133))) (q (q (w 0xfbc0d281b70372 0xdcc1c9839102ae 0x9427884f90a42 0x1fb201ac15106c2) (w 0x54401a88750222 0x1a5a01ac02506c2 0x1aec43480998752 0xd60128741006a)) (q (w 0x14dc1c982e10e9d 0x1cd409b411186c2 0xb1c21881590e12 0x26c1b0853b0726) (w 0x1dac3528107006a 0x102420a86050e5a 0x1afc15181290d8a 0xd208ac03d0272)))) (q (q (q (w 0xf409c81070e12 0x102422c41518d4a 0x1afc09486c5022a 0x41c01a809b0546) (w 0x544352803d0272 0xd401281110886 0x1a9401e8139020e 0x2ac14a80088223)) (q (w 0x544124868b02de 0x4e40838035004a 0xd608886a5007a 0xd2088c409026d) (w 0x178a012c0250e82 0x242bf83ad0122 0x64018818d060e 0xbd417c833b068a))) (q (q (w 0x14dc2ef82d70b92 0x10fc22d84550886 0x2462908806806b 0x2440ab81b10339) (w 0x197a048c1590012 0xf142de84970e36 0x17bc157867b076a 0x72c048800b0282)) (q (w 0x104c218828b0612 0x18ac36c872d082a 0x1b3c2bc853f0c5a 0x1dac18384090ce2) (w 0xb641a286bb0d8a 0x229416382d105ae 0x122403282f905fa 0xd435f83610252)))))))) (q (q (q (q (q (q (q (w 0xf409c8107004a 0x15fa005c2e70d4a 0x14fc1f2876b02e2 0x73424985610c5a) (w 0x13c427a85190d9e 0x842f7837d076a 0x24636583610252 0x2427a87c306f9)) (q (w 0xbe41928057077e 0xb5c2e4847711ee 0x231202bc3610a6e 0x146408ac6cf039a) (w 0x1b2c1bc837d076a 0x14fc0e2884e826f 0x1b2c36781cd0926 0x168c085870882a3))) (q (q (w 0x1aec342853f0c66 0x54428c88ad06ee 0x15c362876b026e 0x14f4094800b0122) (w 0x9401a86bf06c2 0x1a9401e8139020e 0x22b41d486ba8017 0x1b143b5815100af)) (q (w 0x1d041c940918252 0xf4c18382dd0217 0x45429b83610ce2 0x1da208ac3b50d96) (w 0x197c35d86cf039a 0xc1c05683c707a6 0x19ec16e83ad0012 0x23f41c983910526)))) (q (q (q (w 0x138426e83e501ce 0xdf41bb8021022a 0x24429b83610252 0x8641e687928123) (w 0x183c17585a30c7e 0x138426e84df0826 0x1b643d341158926 0x26c319862d0b46)) (q (w 0x124c08a81370a7e 0x146433d86cf039a 0x4a436580910a42 0x1c3c004409186c2) (w 0x1a2c0fd865f015a 0x874375821904c6 0xc40ce40ad8136 0x11c417081730726))) (q (q (w 0x2b438441158a6e 0x18cc2d181290042 0x41c01280350a7e 0x2b601e81390d4a) (w 0xc9419885b109a9 0xa2c0e584b6826f 0xb7436284090862 0x10a0a8c31f058e)) (q (w 0x7d41838151026e 0x96c32f83d5078a 0x124424d849704c6 0xed429085610cf6) (w 0x1cb4056837906fa 0x4a429f862d0c56 0x1a5c04884bf06c2 0x41c01280350016))))) (q (q (q (q (w 0x1a9401e81390d7e 0x4de1e3890e815b 0x81409b8349060d 0x2b42ba85790d76) (w 0xd400586970122 0x4e435f8107004a 0x1b3a056c6a5007a 0x2c34b80ad00ae)) (q (w 0x15e352803d004a 0x4543ac80e711f5 0x1dac238817103ea 0x1a5c048805707ca) (w 0xd435f83610016 0xf409c8107004a 0x185c33d400b8d4a 0xc1a02bc249006b))) (q (q (w 0x21540784091826e 0x15c34580df015b 0x1a9408380250016 0x874384400b807a) (w 0x18a2012c1290136 0x15e44987191022 0x1d24083c02111b5 0x5ac33d8249015a)) (q (w 0x2b63a480ac822b 0x45601e81150d49 0x1e5c09cc3a10d2d 0x73411c41518d62) (w 0x11820b5c47d1102 0x7d40e6853f0dce 0x41c09f816b0322 0x5be0d8849482d7)))) (q (q (q (w 0x55c390862d02d5 0xfc38480bb0dd6 0x2402987d101ea 0x5bc0a8809b0156) (w 0x6bc08380ad045a 0x149c35283170252 0x45401e800b0d62 0x2c1cf86b0815b)) (q (w 0x52083c6bb007a 0x19c18385e103d2 0x54c44983c7077a 0x9b400c80090dc6) (w 0x3dc41b81b70efe 0x2b433d87090fca 0xa3200ac1070d4a 0xa5c36f8749045a))) (q (q (w 0x15c34b411581e2 0x149c46886cb0742 0x45202bc3170d9e 0x68c0d281b1036e) (w 0x4561b28211029e 0x98c01285c500ad 0x8405a81550cbe 0x25c00a8211022a)) (q (w 0x1b3c056866f020e 0xf400586b1062e 0x11e42a4400b8d4a 0x4c408840158b16) (w 0x961f488a28043 0xf6288840b034d 0x23aa02bc3f30fd1 0x21fc0e840ad85ae)))))) (q (q (q (q (q (w 0xa6c36641078336 0x4461d183a50d2e 0x144c25f858d0ced 0x16343e341158d4a) (w 0x1a9408a839d0d62 0x54615c8400822b 0xffc2e388d9104d 0x1d9a0aac3610fc6)) (q (w 0x5540328869108e 0x5561b087e301be 0x5ae24480650bed 0x5be05c805d01ed) (w 0xddc17b83ad0fd5 0xadc01086be831b 0xe4c278818d0546 0x1c2416c81fd071e))) (q (q (w 0x211c07980090136 0x1bc436281550d16 0x63635283610e82 0x1dbc29f855d0d9d) (w 0xdf439086310a32 0x61c15185b70b2a 0x1afc4a381310fce 0x2ac24288930cf6)) (q (w 0x63402280550012 0x1bc436285d702c2 0x19bc125816f0e82 0x55434583e502d6) (w 0xe7c34b86b106c2 0x2c08a86cd0752 0x197a088c1110d4a 0x5843994115816a)))) (q (q (q (w 0x556223840911be 0x238c0aa82a90025 0xcda0aac52d03fa 0x1264087416b816a) (w 0x1b3a087c40b0c9e 0x128c488416f862a 0x6460698392831b 0x676180830507b9)) (q (w 0x10a20d3c32506a9 0x24741df8301064e 0x6c619f86f6835f 0x12f2050c5130141) (w 0x25a0dcc4d103d6 0x1a1c31b41c58276 0x77c14c41cb8c82 0x6e60dc84da83bf))) (q (q (w 0x15220f4c58d0bd1 0x192c07c41fb88e6 0x2d403840f983d6 0x1c6133816b0796) (w 0x14dc00482e10215 0xdec28e82c28217 0xb40b3420586f2 0x3e62c380f8805b)) (q (w 0x102c23581db0875 0x12e425d853705ae 0x76e02a82f682cf 0x22ca10cc78705f1) (w 0x6f403942398602 0xa2e170886284cf 0x14ec10780e10485 0xa3605c86828487))))) (q (q (q (q (w 0x232149c0b90b7d 0x14dc1c8429583ee 0x21ec47f88728533 0xabe1e383068553) (w 0x1c5a16fc591026d 0xaa61b088570552 0x158a040c1dd0101 0x1ffa0eec6d90dba)) (q (w 0xb8603282d708ee 0x86644d82d70431 0x42174c0d901e9 0x15942b484e3005a) (w 0x17742d186dd0e5a 0x18cc316862b013a 0x14a4224853f0e9a 0x46131824903fa))) (q (q (w 0x21c41c982f1103d 0xbc62338696805b 0xc1a17ac36b0015 0x198c35643098632) (w 0xd1417e43158d46 0x43e234810e8633 0x19aa18dc50f07cd 0x144c388432d899a)) (q (w 0xc362c1830c866f 0x43a19fc5330f31 0xa1c393410f8856 0x1b60d2806c868b) (w 0x1eaa0d2c5170ee5 0x3940b44359848e 0x5a61b383f681cb 0xb320c8c3690321)))) (q (q (q (w 0xb740b642cd8a56 0x36e06d88c682db 0x5521b2c247128d 0x14b40e54155848e) (w 0x8622380208397 0x24ba1b9c52d1249 0x111c2dc438d8a3a 0x4b6123812c8723)) (q (w 0x23a1bfc51d06fd 0x484035408f888e 0x6be29881ae80d7 0x1c021c9c59110a1) (w 0xefe2c88393075a 0x1afa1e2c6630d9d 0xf36362866f11be 0xf4e29985150e25))) (q (q (w 0x1bb20c1c2310305 0x8c629b840b08d6 0xd1a1eac0b70445 0xcac46b434787d6) (w 0x101c07a86e50716 0xf641a68063080a 0x13a440e432b83f6 0xf6639f88a4869b)) (q (w 0xeca13bc2770ff5 0x212207ec0fd0782 0x4f21e0c363077a 0x5140cf413d80be) (w 0xf9e13c85a4828b 0xb92156c2ad0025 0x14343e743f788de 0x1e7437543ff851a))))))) (q (q (q (q (q (q (w 0xffa200c2490ede 0x132c43043ff8a42 0x12240e88803033e 0x105416b81d0882b) (w 0x37445344158912 0x10a623d86e4883b 0x242a216c41d120d 0xaae07a82ab0fde)) (q (w 0x57625a815d085d 0x1ff215fc2bf06f1 0x17c0a2442f80be 0xee197803a80bf) (w 0x155407c82710fed 0x3e628d826f11da 0x1ba417c83110dfd 0x16ec0c141458906))) (q (q (w 0x1fc20adc15b0bba 0x19ea0c1c0a304c6 0x6c4202426f8efe 0x1b3a0d8c1370806) (w 0xf441834271862e 0xa2c004416982d2 0xf4624985e6865f 0x22ba15fc3c7057d)) (q (w 0xa6c34b4207840e 0x15406a44318d96 0x8221bc59901ab 0x860fe86c9055a) (w 0x6842ad815b09dd 0x8d400980cb11c6 0x4cc1b9849b014a 0x102422383590042)))) (q (q (q (w 0x7f41ab813102c2 0x13d443e40138a5e 0x4e3708012855b 0x100a07ec3eb01f9) (w 0x21ac1bc43738796 0x221f5c3b50abe 0x76e44d82d703b6 0x60c13183bb0a95)) (q (w 0x10ee1e386fc8307 0x204c190841d0011 0x226c1b485c68887 0x22e421e8009041e) (w 0x12ba1b4c0df083a 0x212c02f842f027a 0x164401781f50912 0xf9c0a1405f8696))) (q (q (w 0x1ee429d8245047a 0x50e0ef823e827b 0x77e23782d71005 0xfb419c86b307bd) (w 0x12f439e8301060a 0x9162c885f4847f 0xa3c0df823f09ad 0x164401787b9050e)) (q (w 0x79a0dfc53b0696 0x164414f41e783d6 0x14ec2c881bf03ce 0x77c29d81431202) (w 0x17e2c8805f0696 0x240402f81bf0489 0x1aaa02fc34b03be 0x1f2a0a1c5270a4a))))) (q (q (q (q (w 0xc02e88a507ee 0x6fe02f82b50602 0xb9400b846f1149 0xc1c1de87c106f2) (w 0x79e15c80030696 0xe4a11fc2d311d5 0x79c11f8003101a 0xd2c15c88970572)) (q (w 0x10141d6840683cf 0x101c48083de847f 0xbc1a58591077e 0xa1e14886b0848b) (w 0x17c0df81e70489 0xc411e405f8d96 0x1d1407840318066 0x1b2c12288a90ea2))) (q (q (w 0x11bc312403380be 0x68c0f8818d0946 0x16440178901027a 0x4f607383010696) (w 0x14e41a284bd1191 0x636180859103ea 0xc0c18083f90725 0x7c40bb817c837f)) (q (w 0x1b0414f823d0012 0xa240c685911152 0xcc09e8745037e 0xce34b86cb00be) (w 0x1aea02fc14707a9 0x5c004413d8222 0x51e2c684ba802f 0xf421082bd0959)))) (q (q (q (w 0xf6234840b0a22 0x238439187250871 0x5c423a853109ea 0x5c423a88d282e3) (w 0x26c1f541718d16 0x4c436c8561024e 0xe3c284817a824f 0x5de16e83ed04aa)) (q (w 0x1f320bdc58f03f5 0x1ef433d418d855a 0x38e071828a837f 0x1a920f3c5310f69) (w 0x5ee0bd81e70c76 0x13dc27c84350d61 0x5ec2c785450a92 0x5c60b8868b0a62))) (q (q (w 0x5ee09887210bd5 0x5ee0bd83b508c9 0x6ba073c0e7065d 0x1f3427a847305ae) (w 0x6443aa8242835f 0x5e439841918a62 0x64421e80e70012 0x39e34580df0d16)) (q (w 0x5e6073825d0d61 0x197a073c0e70d61 0xe5c0734191814e 0x39e0bc84b10d4a) (w 0x124c36c86dd0b25 0x39c0b886ba82f3 0x174c1a6877881cf 0x28c10d821d05d6)))))) (q (q (q (q (q (w 0x5c61dd813104c6 0x39a0fdc34b07b1 0x39e073858d0bd2 0x1afa10dc58f1225) (w 0xe5c48b423d8b86 0x1ac431d86b108e6 0x16a41d58306848b 0x1b2c236858b02ee)) (q (w 0xe8c17586bb082e 0x39c11685310ba2 0x1e220bbc245054e 0x1b2c02284170f02) (w 0x2942cb81e901ee 0x61432a809b013e 0x5c432f81770d92 0x1a5c22f82a70262))) (q (q (w 0x39c123818103fa 0xc34367409f847a 0x27e122809f014b 0x1a5c0b8c3a30d75) (w 0x27e04f866f0436 0x9120bbc5150c89 0x5c404f867b0f7a 0x86420a409f8d2e)) (q (w 0xb8438a81af09ea 0x39c116864500ca 0x27c0bb847306d6 0x39c116818d048a) (w 0x27c4168245013e 0x12c4352409f8a62 0x79c35240e7813e 0x39c12e4171813e)))) (q (q (q (w 0x20fa0b8c1710d76 0x1f1c35241778b1a 0x68c0a3418d813e 0x11a4087803d02da) (w 0x5dc1b0800b0816 0x160c04f86a50a26 0x8e4071874e807b 0x6342c7803d0586)) (q (w 0xd8438b82a910ae 0x27c35281710d62 0x1b743b6403d81ce 0x232071c4930db2) (w 0x182c042819d06a2 0xcd431084c903c2 0x19bc35d80e30926 0x19142c1858f0b9e))) (q (q (w 0x1fb422b801b003e 0x1a5c289853d0d7e 0xdbc1da82a301ce 0xc4c04f86a506ea) (w 0x15d40f486cb007a 0x144c29885450b86 0x42a00dc09f0d4a 0x8541b080ab0172)) (q (w 0x6e04f86a50036 0x6e00d81710d61 0x7e1e484a7080d 0xa0201ec8350011) (w 0x17f41ad408581b2 0x1d0c059826d0642 0x7741308178811b 0x88204fc6dd0926))))) (q (q (q (q (w 0x21dc33d40e38476 0x20c417f892881cf 0x198c076869c8217 0x51e45f8802821f) (w 0x22c04381b300e5 0x21e09d869680e7 0x1232045c3bd0141 0x6c2a485450a22)) (q (w 0x2424001840c8143 0x203c27f86d70f32 0x224c15b847f0036 0x5b6136867a8277) (w 0x19b20b8c7e906ed 0x11043ef41778606 0x5de1e1817682f3 0x2120c6c0d901e1))) (q (q (w 0xb4444f41af85a2 0x51e2ea81468367 0x19ea0eec2b70719 0x82c33d40b38166) (w 0x7a605c82be83cf 0x19ea105c0dd0bbd 0x89c33d42158452 0x86e132867a8433)) (q (w 0x19ea110c26b0cf5 0x88c33d40bb8176 0x2a6054867a8447 0x19ea05bc0b70cf5) (w 0x147c33d42278a42 0x5060a0867a8453 0x19ea10fc21f0cf5 0x53433d42098412)))) (q (q (q (w 0x53e108814e829b 0x19ea0abc21102ad 0x17cc33d423b8bfa 0x9163e7867a847b) (w 0x19ea130c21104f1 0x18d433d42658c86 0x9b6242867a84d7 0x19ea05fc0bf0cf5)) (q (w 0x222c33d42799026 0xa2e3d7867a8503 0x19ea147c85b0cf5 0x233433d42a7911a) (w 0xab61c0867a8553 0x19ea15ac8af0cf5 0xc8433d42bf9142 0xb4617f867a8587))) (q (q (w 0x1a057c0af0cf5 0x233c33d40078422 0x896112867a85a7 0x19ea170c5730cf5) (w 0x103c33d417582ea 0xbfe262867a85cb 0x19ea181c21106fd 0xf4c33d4305867e)) (q (w 0xcbe303867a8643 0x19ea19ac3d50cf5 0x81c33d433987fe 0xcfe221867a840f) (w 0x19ea07cc0f90cf5 0x23433d405f80be 0x42e085867a811b 0x1a7a0eec21103b9)))))))))) (q (q (q (q (w 0x202108c6a30036 0x10a417d40818236 0x46e1a585910e02 0x1cda003c007106d) (w 0x169c066827d04fe 0x2512000c001099e 0x40a066c5891106 0x14740b84103875e)) (q (w 0x1374474427d86c2 0xb5c44b81da85f7 0x165c02484ce83b7 0xd1605c85cc8093) (w 0xd3616c88091081 0xd3421d878d0e9d 0xac41b086f509e2 0x37430042b18686))) (q (q (w 0xac43c680ab0012 0x5a42ff83788687 0xd841a1837b09e2 0x2541d941698562) (w 0x5a418383e91146 0xdec27884f30292 0x2561b082b10686 0xef418380d30729)) (q (w 0x5a0a4c095078e 0x5e1ba82f70b6a 0x5c1be82b90bf1 0x1fec1ca83ed0086) (w 0xef41b08307117e 0x5e0a48095078e 0x13ec47288d50259 0x1bcc00a868d021e)))) (q (q (w 0x1f5c33285850da6 0x1a6200ac6a30e0e 0x5607c80150072 0x35421b82ad01e1) (w 0x140410a404384f2 0x32411a409589e2 0x23e40cc40c982be 0x25408c40f9833e)) (q (w 0x112c2048410812b 0x12044868546821f 0x11fc03341498a22 0x20dc04a826b0032) (w 0x14042a4810501ee 0x1198232 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212944729368084356829397696516),(3,116558702633013),(5,1351764),(6,89464347826474012186419205),(7,316950433158348394484891820073),(8,21270183533374755887173686760682356765),(9,3407754329556868465531354092052521),(10,626470505961023862774644244535),(11,123709488275657),(13,2040039),(14,125355601207437),(15,77380587588826834210037960),(16,255046176605932330365764313108),(17,70126110207819738898407560),(18,1108009218089869462),(21,93091014604860055328366597),(22,74357535124984168784773257),(23,16980385975),(24,104465886683271),(25,123707339964488),(26,118211795779636),(27,927845989125062799),(28,16980386007),(29,126457260597391),(30,118207299068036),(33,13490184244),(36,4516303814306330282024668053373694130427936772),(39,74357203016031898994720918),(43,69219231389185426411004063),(47,103365703934004),(48,14228717689),(53,5760432131980570209328342092644369),(54,95117487751301),(56,8301994195558983770256),(57,62871669594184056575164548),(59,6494042124154632765572),(61,13422764117),(62,6247130727656345772875136406437892),(63,92914571714612),(64,927846536733384838),(66,118211393142943),(67,136904298537032),(69,1121520016971964612),(70,14429691956),(71,1072164276682479000910326833193),(72,9445818456959176319182),(73,7010478902823754031246),(74,1153058404811571252),(75,15100870713),(76,13422764129),(79,8458292211914460394019342730960956),(80,9445854497302543663272),(82,16711868540),(83,13490167862),(84,10000425012),(86,8892371098751414640836),(87,959376683135295540),(88,10537205893),(89,10537312308),(91,10000310324),(93,14295408692),(94,100059383767081),(95,959382182840803380),(96,2089338279360887753966861708214294),(100,767558489734897463723628421127),(102,1139534415548596412),(106,13490184327),(109,14429905031),(113,74357498236005668173193351),(114,118209782366367),(115,1121499673254854708),(117,14429618308),(118,9335079439123485098071),(124,70126183859674299409703076),(125,2474681780119004701627357191184404),(126,9224385467181551575197),(128,16712081577),(129,995397782834741403),(130,16712114228),(131,4990047236197707014387438311473288),(133,87421107707956),(135,309519165776233371479642120221),(136,1974369),(138,14295408668),(139,1153054010859307215),(140,9445854454415415705652),(141,1085491218744918152),(142,1153045213960839369),(145,711654512695975969),(146,140752589652175),(147,567626381315971077364094575652562817949737),(150,51180470761051022679028470000407453737),(153,93997782959226897801060393),(155,1153054010859233485),(156,13422764119),(157,75264081843683856836001940),(158,1974496),(160,92919806599220),(161,126458199482487),(162,4949474988141352817614555041833096),(163,70126220946838673094656133),(164,1121522214451355812),(166,125905155432500),(167,774711505958502453),(168,1098995421161267333),(170,255046176163273525740431646761),(171,1026915284114505781),(173,8782575543664582236356120462827556),(174,886400735609443500039457857577),(177,31131979875570177766735876),(179,8855513641600037798089),(181,123709353918621),(182,12684861492),(183,136904298897532),(184,73752924596189917716562126),(186,139103321620532),(187,77380587606847829990662357),(188,13134644792563942072388),(189,69290329750484750507209215200580771881),(191,1035927981732978822),(193,316950433490470843808863395869),(194,93091900048575593386975273),(197,122060220711091),(198,14429708436),(200,13489324060),(201,14295490696),(206,1135030266232430748),(208,283760314716356638),(210,9335097462319832735945),(211,8855446084306689687696),(213,2596457948433190047622982770532388),(214,732891937579010106412285345828),(215,118211393167519),(216,1153054010859307221),(217,968387732828618887),(218,16979599447),(220,77380144848956866030076110),(223,136904298913844),(225,1085494518890438791),(226,136904298799161),(227,92918531563652),(228,1071983720276877513),(229,943343559232885840658659852310),(230,138554572284025),(231,19608344260406572436133050232445648910),(232,70126183859670450447646854),(233,136905372393629),(234,1153060607928934601),(236,113260906135695),(237,1040449725382860996),(238,70126147137343280607723573),(239,8892371093253386739845),(242,4132331908230449299472),(243,12013690932),(244,123709353992325),(252,136905574195383),(253,77380144830938617283666056),(257,2089338279360887753965761592606728),(258,66498779337648090234650756),(259,117110270623796),(260,12550823988),(261,1040449725718405255),(262,136905708413157),(264,116556286443604),(268,1098981675118002228),(269,12685107252),(271,103915862663220),(272,12684992564),(273,103365100077108),(274,135802303840308),(275,16443416628),(276,16443547700),(277,9335178533710396661980),(279,11437260579666835849238),(280,1040457422434017446),(281,93694961032856553415680031),(283,767558491468895913001538101270),(284,123160269267102),(285,103363288014900),(286,117112082825268),(287,140752589643984),(289,118209782268051),(290,134152365056052),(296,1085491219550249117),(298,1040455223410835663),(302,13422567511),(304,1135011021691519029),(306,7896012694752540540980),(307,918838238302544004),(310,959377232824000564),(311,12685000756),(312,117106310848599),(313,8486470664937690030214),(315,68010268689594547875405981),(316,13489971252),(318,8449599697538193727694),(320,1031445275242733620),(321,140749770662045),(322,12819202207),(323,14363033721),(325,1121499673254731828),(326,1098995421160743045),(327,9002898420460879396916),(328,14228070487),(329,120960574365829),(330,1085481869137510536),(332,1040453574143393942),(333,16712081609),(338,107599010100150317097787465),(339,118207835955252),(340,140754200223796),(341,110514274541704),(343,1013431426824708302),(346,117109935079476),(351,120960709206068),(353,14429610036),(357,886400735277397600362601693191),(358,108203030288100962368938063),(359,3481959),(360,9731874868),(361,117111478624308),(365,8560329692229227577479),(367,132506252386509),(368,125906028044340),(370,117110606282804),(372,14429708424),(373,3481957),(376,109959283810345),(378,1745061),(381,13208422760010325221414),(383,9113718510239037587508),(385,39216871107069651019518920144668917813),(386,136904768675892),(388,130306960736462),(390,16980582615),(394,1139547059529613432),(395,139102516093015),(396,8892375591354986168456),(397,139104664338552),(400,1121514518205505588),(405,1153058408905646225),(406,1080990365681393769),(407,136904298651700),(410,103365099954228),(411,140754200207543),(412,117107183362100),(415,14430052404),(418,125908847075461),(419,1153045214363558047),(420,1153045214363574485),(423,17180385341),(428,3984960646211910934569),(429,9933308036),(430,13208332683068834390054),(431,117658348167263),(434,8486529153998753538089),(436,14430052535),(441,1153045214564884637),(455,122060220711062),(456,267426182051991750787713015844),(457,132506252460233),(472,123709488152735),(480,1031448024424554697),(482,8322211925),(486,13135117733751096377397),(488,881451091072486303439392251945),(491,1153060607929000143),(493,1135030266232471708),(496,1153045214095073481),(498,12214804599),(504,1013432526336262303),(512,762607636235218156049880293382),(524,11437445230550093045801),(525,1108005919286091926),(526,14430052487),(529,1085493418036633764),(534,118210990153864),(536,16711024712),(537,108202919607636518030991401),(542,1228933),(554,131956697145449),(590,136353804632183),(592,65894131933376791251583111),(594,8560226109437932355718),(597,126035239624304647532355613),(608,114852565098909483380998204),(609,1135039056150732897),(611,136905708314793),(617,105015575683230),(630,3514709),(673,15033098313),(676,17181909224),(680,139103053717710),(696,136904767627337),(704,126451958226985),(714,3481897),(715,17531453724441157293981700),(717,138547123134561),(718,3547421),(719,34156250045217882449068076),(720,1032480683002335199981673553940),(721,3547445),(725,3416349),(728,128104447385748),(729,11342626951),(733,3547433),(736,11342700679),(740,1040453574143418569),(746,1040455223679312073),(750,3547447),(751,1040449725718405270),(752,123709689569425),(754,517280377642863404660492389531777780588594),(758,1008928926910234782),(760,3416405),(773,131951059410985),(781,1121530461124223145),(783,14295474326),(785,138547123134577),(787,6247130727656345772875137815838726),(791,1139534415078768788),(796,140749300924575),(797,13422485589),(803,72846340956972236735357093),(805,16980091054),(817,16979255381),(826,136904768676053),(828,140754200109225),(840,85767611654165),(845,123159665344633),(852,1098995421160833157),(862,1035953266741813289),(867,16577634437),(868,93091014604860055328464916),(872,116561655308385),(874,110510717608070),(875,13490077833),(876,3416421),(877,3383607),(878,3416445),(879,10671546500),(880,92362802389045),(884,73753182891143743537709225),(885,11363739315200122454036),(893,12483698857),(895,119860794851527),(897,16712130646),(898,9335137994716412084412),(900,9999908916),(901,3320765255823988736044),(902,140754200461527),(904,140754200461495),(905,1121531563521679529),(910,1044947826982305928),(911,8449626716386238996644),(918,3383655),(919,10067517575),(923,222105241501740),(924,860291444891771038),(925,1026935627428962436),(928,14429642884),(931,132504641413286),(934,38690090808141321588875284),(935,117107988676740),(936,14295408774),(937,13490110609),(941,10537312390),(942,14228717665),(944,14227873879),(945,13490380957),(946,732891939054749636707565772838),(949,15436030071),(951,11363464596172743024676),(952,122060220833975),(958,633901471333153050184327495884),(961,136904834842696),(962,125357748035653),(966,120960574890117),(967,139102516822173),(968,1228821),(969,114852675792889672457035868),(971,13490266260),(975,17249017952),(977,1098996520874180756),(978,42540427933790804778730348264128422098),(980,1026918033095172228),(985,140754200477909),(989,136905574064343),(994,118210789040275),(996,12483698833),(1000,1368199),(1001,8560329699926614810760),(1002,16712007905),(1003,136905372737705),(1004,108202698242201285109932073),(1005,7674777890300112208007),(1006,1139527817807634633),(1008,11879186448),(1011,255046175978743031858834210824),(1012,1031444175731146949),(1013,132505782591689),(1014,73752887671172173986431108),(1015,1204360),(1017,136904567349449),(1021,981902929958609095),(1029,1040453574142902404),(1032,110510717608068),(1034,108314177495188),(1035,108203030288100962167349295),(1040,609136020865038153478327918729),(1042,16980582646),(1049,14429520007),(1051,1212551),(1052,139104395993301),(1056,1108003720128938134),(1057,14295302277),(1058,135803981824147),(1059,118211795378312),(1060,1031445275242807497),(1061,77380144848956865694474416),(1063,13134590746619634556964),(1065,136904298971356),(1068,11342684293),(1071,14429905032),(1074,15348267596607023546424),(1078,1031441426750709908),(1079,13171245515396144726036),(1080,1108003719927685270),(1091,11363464596172743024660),(1092,1031445275242733716),(1095,1153049059701104804),(1096,1044928033289470087),(1097,125908377215123),(1098,1153060607123661005),(1101,127008023060627),(1108,13490380935),(1109,120960574849181),(1112,118209782030471),(1118,125359158239381),(1119,123709689569481),(1120,16643711061),(1121,107599010140683813456879657),(1128,113643639274794003491913769),(1132,1103508366972870824),(1134,1613957),(1138,108202661339699891323461673),(1139,139103322218702),(1144,1107986125593870486),(1145,140745004990492),(1146,93089354384378223936118804),(1153,1035945575865442440),(1164,140754200338601),(1167,7896026205551691227270),(1168,92367097372725),(1173,12282036356),(1174,16980295765),(1177,73753035317191153860919429),(1179,1031441426616492201),(1180,16980295892),(1181,93091014622876103441031209),(1182,14295572532),(1183,9335097462318960287913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1ce180834100e5 0x9a0afc0b510d9 0x9e0a584270382 0xdac256800b084d) (w 0x9e28e8509004e 0x1b340a5c3170d61 0x241b0802702d3 0xc0417b82d50ea2)) (q (w 0x1b5c17e847f08f6 0x11ac48182b71126 0xd8415b82fd05ee 0x1b32013c8930dae) (w 0xc3c1ee41c188fe 0x8540e081dc842b 0x9ae1b18027117e 0x4fc3f583110959))) (q (q (w 0xadc28e871f0dd2 0x4fe01383630a12 0x9ac05a813b0d99 0x3da09fc13f06c2) (w 0x9ae44983710dae 0x85c31384eb02b9 0x18ac2d1872d11ea 0x196446882630c66)) (q (w 0x248433486b50d6e 0x13ac0ae807c855b 0x87410b812b025e 0x98c1cf865680fb) (w 0x1cb431985a300fa 0x5762bc853f0c56 0xac613183b90b41 0x196c328815d0cb9)))) (q (q (q (w 0x15e429f862d0562 0x1b3c0a18921055a 0x10fc23d846b0052 0x77445580090136) (w 0xadc135878d1112 0xd8c01388bf06c2 0x51209fc13f1126 0xd8c28482b70a3a)) (q (w 0x51601388930dae 0x142417c81a50dfd 0x57423f816882bb 0x1b5c1b082b7027e) (w 0x5144498363004e 0xc5c1708214827f 0x2ec09d86cd0d62 0x22fc0a2813f0502))) (q (q (w 0x14341b18361004e 0xd540a5819c804f 0xac4357413b861e 0x1ae209fc6a70cae) (w 0x4fc1cf8145855a 0xbdc16a815d8aa2 0x14fc31680290276 0x128209dc1431242)) (q (w 0xadc1e083c7117e 0x224c00480551092 0x5a628e802702a2 0x5740d2c33d0fb5) (w 0x50c09d853f0c5a 0x248402a80290136 0x57623582da8277 0xbdc2a883ad0429))))) (q (q (q (q (w 0x37416c81b3071e 0x130c0a241dd80aa 0xcb409d86b1062e 0x7740a180290136) (w 0xfc3a983548053 0xbe40ce830f007f 0xa4241893f126e 0x1540ae886d047a)) (q (w 0x544449800902d2 0x9c0af88490a3a 0xc8c01f4029856e 0x544449800902d2) (w 0x9c424830f0a3a 0xfc0e082f8807f 0x224c004802900aa 0xadc013851d02a2))) (q (q (w 0xfc0e082fc807f 0x224c00480550052 0x9c28e8151056e 0xfe40882fc8053) (w 0x4ee366829b0051 0x11ec17c80410e8d 0x10615b80550052 0x1aac09f845110c9)) (q (w 0x24840a1839f0cce 0xb6402086bb0b36 0xc1c0ae82f90786 0x21b404d815f00aa) (w 0xcec1a58849061e 0x14740a8847b007e 0x8f409d80291126 0x54400482b7004e)))) (q (q (q (w 0x9e28e8893004e 0x692014c363060d 0xc743fd403f80a2 0x5dc183404185de) (w 0x146401381251072 0x75433186a50792 0x1462c480390d62 0xa1a092c58907ad)) (q (w 0xe449c413b8072 0x842092c125027f 0xc0a00ac663002a 0x140c28285530fd2) (w 0x3b424f87050456 0x14435888e7002a 0x20e418a4015824a 0x4ec01c80150fae))) (q (q (w 0x154c06640159072 0x1a942c485190ade 0x49401c892d11ce 0x18bc0558076819b) (w 0xd4c13380290f92 0x7c2038345112a 0x9a413a864b027e 0x49400a88e7019a)) (q (w 0x5d200ac0510b12 0x5401c892d0e12 0x7e0a08222802b 0x1ca014c0490e6d) (w 0x58c165404980f2 0x7fc100812f00fa 0x85c10e84e109d6 0xb64420405188a6)))))) (q (q (q (q (q (w 0x9b405f80090e82 0xd84169802705fe 0x89c35487ec80e7 0x1ac403983610176) (w 0x86c08182a680e7 0x89c147800902da 0x2ec0c68035057e 0x1e605d883680ef)) (q (w 0x1e403b82c100e5 0x19ba039c6b1006a 0xe9c366407d833e 0x9e43528697037e) (w 0x2fe03986b10d76 0x2fc066c2c30011 0xe9c35240bf8d62 0x40e0df86cc81db))) (q (q (w 0x1aec081841d00c1 0x1ce3588073017e 0x1da05fc0790da1 0x2fe05f86d10672) (w 0x2fc02e80550199 0x2205fc0730d62 0x88402f40cd9136 0x1ac413c874080bf)) (q (w 0xe9438480f28207 0x1b4405f80730206 0x2fc07b80730176 0x40e0a68334817f) (w 0x1a92092c3210d99 0x49434b893d0746 0x4963588073017e 0x1b3209dc533098d)))) (q (q (q (w 0x1e403b40bf817e 0xb0c168803c80ef 0x1dc19f875c807b 0x3cc286802c80ef) (w 0xc14299801b01ce 0x8e40d382f680f3 0xecc020413f8716 0x7407f813f0316)) (q (w 0x1434104848d0952 0xcd411d80790a0e 0x6c182828b0206 0x63402f8005007a) (w 0x237401a83db016e 0xaa42c6808d061a 0x8e4171818a800b 0x87c21384ad0602))) (q (q (w 0xcfc122848d0a16 0x17c46e818d000a 0x163403b8003016e 0xc341548305020a) (w 0x1ac409280bf0036 0x3c2002c07307f6 0x3da00ec35b019e 0x1b3200ec01d0476)) (q (w 0xf600280358522 0x1ea40a984d3052d 0x2410c80d10452 0x3dc078801904ca) (w 0x88c0028383106e 0x39c172803c8033 0x2402980f68083 0x6400f804103ce))))) (q (q (q (q (w 0x9b401e4019803a 0x1e5c41b82790012 0x742c78118803b 0x763cb80f700c6) (w 0x163c04a83990015 0x7e00e80050d2e 0xf600582b50d49 0x141c182651182)) (q (w 0x42c0788837003e 0x17e46080048083 0x3dc19c883700cd 0x1400f803480c7) (w 0x7e00e804100c6 0x3dc0578339038d 0x74002858f006a 0x16c404a4035803e))) (q (q (w 0x2bc35240418faa 0xe0c0c7863901d2 0x223c13740738442 0xe0c132803c80ef) (w 0x65414f8285000a 0x3dc078807300ee 0x17c1108005106e 0x7400f80350082)) (q (w 0x7635d80198032 0xad200fc13d0d95 0x20dc07882650016 0x1d84002838306d6) (w 0x18a00ec005003a 0x7600e80430216 0x1449e807f0d49 0xf61cb8004806b)))) (q (q (q (w 0x1401a801d0ec1 0x1aea00cc0190d76 0x81a00ec6a5007a 0x6400e803585ea) (w 0xd601a8018807b 0x6401e832f0d99 0xe6c01a86a48033 0x1c2200cc0050032)) (q (w 0xd600c80050736 0x12cc117834f00d5 0x72c2ee859d096a 0x1a42cf403d8c82) (w 0x4341b682fb0616 0x176c2d585f1059e 0x153c2ac82350bb2 0x159c1dd84e70a9a))) (q (q (w 0x89401e82570ad2 0x198409480c30242 0x354249839101ea 0xe6434b878300aa) (w 0xd5c295809b03c6 0x151405b80a90012 0x197c1dd858f020a 0x58404b83c50166)) (q (w 0x1f5421f807f0cde 0x1b34197868b000a 0xf600c80350e12 0xf4326832b0c75) (w 0xd438486cd0b1e 0x10c201ec0050032 0x1c2436680418732 0xf40028019006a))))))) (q (q (q (q (q (q (w 0xd405d801c806b 0x1c2400c401d8032 0x19ba002c0051182 0x6c362401980a6) (w 0x282002c01d000a 0x1a2c0e985350506 0x97200ec1910cbe 0x163c35d865f014e)) (q (w 0x4c4437401d803a 0x21c0e2866f1186 0x144435f810f0d2e 0x1b14345858f0e22) (w 0x28c131801b0d76 0xe5c0208005003a 0x1e0c009866e803b 0xe6400d86c5010e))) (q (q (w 0x7400286bb0faa 0xaac17c4013872e 0x84c1b6865f0546 0x1e4c2b484e504c6) (w 0x183417584ed0c7e 0xedc2498129109e 0x13dc35d86bf020e 0x19438985750d8a)) (q (w 0x1400d848b0cf2 0x4c358813b0a66 0x1437080870d2e 0x197a00ec22d0862) (w 0x4a40d58263085a 0x1b1427b86bf020e 0x19e403287130aea 0x1409d86970916)))) (q (q (q (w 0x4c35885330036 0x7600e822d0862 0x1b1435f857b001d 0x6c00287f30d76) (w 0x10c434b80130d62 0x1fba007c01d0cde 0xd9200ec0d3005a 0x144433787830926)) (q (w 0x3c3dd87d5010e 0x4c35880050036 0xda4345400f8862 0x4c358800f0d2e) (w 0x106201ac3a3001f 0x19bc35f827b0266 0x404106829f11e6 0x1b1436587e10b1a))) (q (q (w 0x1ac4299801b000a 0x20201ec0830026 0x16403682950652 0x6a40de8009087a) (w 0x9841298007003a 0xa8414f810909ee 0x7dc01e870d0a92 0x6c00284bf0b1a)) (q (w 0x1ac4299855706d6 0x1d042d940078026 0x7432f88590012 0x1b1436586bf021e) (w 0x13dc2a4801b000a 0x14cc050870d0a22 0x4c35880350f3e 0x1f9a00ec00f05ce))))) (q (q (q (q (w 0x19343458131009a 0x1b1435f8785017a 0x404003866f11b2 0x1e7c3868511003a) (w 0x1ac4002801b006a 0x1e00782e70026 0x1c1e280a50d61 0x5bc2a18696800f)) (q (w 0x15aa007c0a50d62 0xcdc34540138f4a 0x1e0a00ec6cf0b06 0xff430185a3025a) (w 0xd7c17b81230666 0x15406a82d5007e 0x6d400288450012 0x5442a4878f0d62))) (q (q (w 0x5dc3ee830705ce 0xa6c0138013076a 0xc6c41284fb09fe 0x19bc00e80a50a7a) (w 0x1b3c2c1800f0cf2 0x176436c83cc806b 0xbcc07980c3046a 0x6c01a82a3117a)) (q (w 0x9c00985490a46 0x209427d84ff0536 0x7f4052853d0636 0x740b080050dc2) (w 0x160c00786790cde 0x1b140b786bb0d9e 0x1c352400f8036 0xa2007c00f0027)))) (q (q (q (w 0x96c2dd815b03ca 0x1864063804b009a 0x2394060820302aa 0x111429681fd0592) (w 0xd6424d813102c2 0xa604d8886803b 0x1b8423c801d0d7d 0x4042a4868b0cde)) (q (w 0x10c4365858d03f2 0x6c362800f000a 0x3c200ec0130a26 0x187c32f82630052) (w 0x1b840b082350186 0x14ac007800503fa 0x176c009801b0d8a 0x22014c66f0ba2))) (q (q (w 0xe743cf40318062 0x4c3458337006b 0x68c0f680f8807b 0x13f415e8421095a) (w 0xa424084c70292 0x9c34b803d045a 0x2c00785570036 0x12fc00380130a26)) (q (w 0x1d40e7403f803a 0x1ac25a816504fe 0xc7c02481e10c9a 0x1f441838661032e) (w 0x1aec04583c70b82 0x98c02985690af6 0x2e41da865f0012 0xdf41bb809b016a)))))) (q (q (q (q (q (w 0x1c0058005108a 0x10242d7863f0a56 0x1afc220800f0926 0x144c00d86c5007e) (w 0x10627f801d0026 0x1fb439d8375080d 0x13fc00985130d8e 0xfc2a080410a86)) (q (w 0x15a2020c57105ce 0x1eca021c2630772 0x4c0208049806a 0x19444881d08083) (w 0x104025c6970916 0x1c005801b045a 0xf430d86968083 0x4c28980410d16))) (q (q (w 0x1d8c021865e8083 0xcdc34b85750f3e 0x104014868b007a 0x18fc01f86bf0926) (w 0x74009800f000a 0x9c01e86968053 0x1400788c30d7e 0x1b1400e802905d6)) (q (w 0x14201ec0130036 0x30c06581a10f22 0x168c20c8235030a 0x1b840fe852b0bba) (w 0xf421984b502c2 0x1a5c164844d059e 0x3c46186bf004e 0x19bc01482eb000a)))) (q (q (q (w 0x4c00d86c5003a 0x24397860a807f 0x3c402280ab0312 0x165425f80f5087a) (w 0x1b8400e844d0052 0x1b1401e8161000a 0x10633780130036 0x10436f86c70091)) (q (w 0x230c35f80270d2e 0x14007801b0d8a 0x4c00e802905d6 0x98c26040418cde) (w 0x214c1b983b50cbe 0xe741f1879f0d76 0x10433080cb070e 0x13a401f85fb0c82))) (q (q (w 0xf43ec843309c6 0x1afc01386970592 0x3c337844d1186 0x6c362852b000a) (w 0xb3c175801d0026 0x153407d403d8052 0x193412781210e16 0x14c0cb81f30df6)) (q (w 0xed432f800904c6 0xddc04d80b50172 0x56409a884506fa 0xa9440b84130546) (w 0x124c0bc835d059a 0x246427f86bf0812 0x2c002800f0f66 0xa416782eb000e))))) (q (q (q (q (w 0x1b1400e844b007a 0xd400985130036 0x6c116804b0cc2 0x1e01e80070016) (w 0xcdc30d825d0f3d 0xf400985130d16 0x760c98012801f 0x1b7c014c0ab01e1)) (q (w 0x74029805b0012 0x4c01e800f000e 0xb41468740800f 0x1d0407a400f86c2) (w 0x19d40078842803b 0x144c00386b10e06 0x3c00e801b0026 0x1c35887030cea))) (q (q (w 0x1e00d80130a26 0x3e42388330011 0x19ba003c0070d99 0x122433740138336) (w 0x76123893a8037 0x5ea010c2470041 0x7d4337402d824e 0xf6238866e806b)) (q (w 0x19ba01fc4770cdd 0x16c337404180ca 0x1260b9866e808b 0x5f2025c1990cdd) (w 0x6040a7404d8302 0x14e0c0806680a3 0x109420f81bb00a1 0x16602082f880ab)))) (q (q (q (w 0xa202dc0451085 0xc4495402981a2 0x2d440a861e8063 0x64004405f82d6) (w 0x124c01640639256 0x19600c800e805b 0x59c19380e30949 0x14dc0e4846b0816)) (q (w 0x95c089406785ae 0xb431688d080d3 0x1ae22e824d0aee 0x1cb411a83850fb1) (w 0x172c0b0852b0db6 0x111c20481fd003a 0x26c04f862c80db 0x15dc124874d0a7e))) (q (q (w 0x1d616087a280e7 0x1de00188b1001d 0xee1c7803b023d 0x142032c00300c9) (w 0x11ec18c40518c8e 0x226c03340798566 0x1fe421892a80cf 0x90c12081d70099)) (q (w 0x4a026c20f01c2 0x792009c07d02fe 0x165c3b28187008e 0x97c12c8401013a) (w 0x7409886c902b6 0x7f42d1802b0b76 0x11e0db81568057 0xd840208151001d)))))))) (q (q (q (q (q (q (q (w 0x1aec2be801e801f 0x54017868a803f 0x734017c01f002b 0xfb41f4809080fb) (w 0x7c2ba81b08103 0x1ac2041c06100fa 0x7c2ba81390102 0x186041806100fa)) (q (w 0x18e014805b00c5 0xa7a03ec34707e1 0xa84031804b0e72 0x4dc03e803d006a) (w 0xef445f403d8362 0x101a025c4050806 0x2061f0823f0612 0x12c11f8331060d))) (q (q (w 0x212c0408287023a 0x15d400d803509b2 0x7c01781cd0696 0x84362408380c2) (w 0x6e423d86910d7e 0xc1c1e78313015a 0xf84040823f080e 0xd2c2ba82870d4a)) (q (w 0x188c019868b039a 0x184173801f005e 0x98c03640218106 0x1b3c32f86bf0d8a) (w 0xc1c198877d08de 0x94401386b1047e 0x8400b811d0096 0xcc34582490106)))) (q (q (q (w 0x15d40e686230696 0x184173802f003e 0x114004401f800a 0x124c02140218032) (w 0x1040fd811a805f 0xaec06640338036 0x12416b803f00b2 0x33c01040438462)) (q (w 0x34375404581ee 0x5840628001025e 0x168c2dd8419046e 0x7f4294824b0192) (w 0x10f401840018bba 0xc60fe8184801b 0x2024c51d00e9 0xfd402b404b8062))) (q (q (w 0x9427d80fc80af 0xfb413e406186ce 0x643ad406d87d2 0x19402d874e8033) (w 0x20e20d830680eb 0x5c2043c2d7028d 0xd84438841b0aa2 0x154402b83768117)) (q (w 0x3641b08085071e 0x12605c804880af 0x2160fe82470d91 0x1e4211805d00a1) (w 0x77c004405188f6 0x6407840798386 0x84058401981ea 0x23600c80d30e82))))) (q (q (q (q (w 0x1b61f682af00d9 0x32019c5910065 0xa2407880370126 0x11400c403781ae) (w 0x1f408b83068033 0x1afa022c137068e 0x6203ec697004e 0x9c41434019816a)) (q (w 0x1b4435d40918706 0x83c4784093800e 0x1a04ac53b01c2 0x5435d40978742) (w 0x22fc3e940158d9e 0x1aec00b86a4813b 0x9da04fc6b10d2e 0x5c33e406180c2))) (q (q (w 0x7c2f240a18cfe 0x11c01e40a3800e 0xd42c8805b0542 0xf601c8688806b) (w 0x1754020803f0139 0x1d402d80ea808f 0x11c34b80ed00b7 0x1aec00386b10d8a)) (q (w 0x1162c88044808f 0x1c1cd80630d49 0x1a9203ac68b008e 0xd6003839b006a) (w 0x1a204ec455000d 0x6430f8837123e 0x98c32f81150796 0x1afc365809100e6)))) (q (q (q (w 0x27411685270706 0x1aec003839b0d4a 0x1aec03a80350033 0x9c09c4035808e) (w 0x1a9401a8007008e 0x1b1400380470736 0x16415c80cc806b 0x16601f82d70416)) (q (w 0xd2034c3610531 0x1c34b842b0752 0x1cc02c86b080e7 0x1ce1cf800680b3) (w 0xd4003839f00b1 0x1a6c00340598856 0x164215803507f6 0xb5c01180f680eb))) (q (q (w 0x1b440218041007e 0x164215803500ea 0x6bc0414023800e 0x25c34b403581b2) (w 0xcc00c403f8d62 0xe7c01f80270d76 0x7c0174019800e 0x64358402f800e)) (q (w 0x1c14880630d16 0x146400740198d62 0x23400c400f8032 0x10e1d286a4807f) (w 0xbc3654059800e 0x4c35f86cf0036 0x194013800f0016 0xfc32f805906d6)))))) (q (q (q (q (q (w 0x14fc31686dd0082 0x8c00c876b0492 0x1c04c8007003e 0x112408886ca8017) (w 0x1c01186c50016 0x1a5c01986ca8017 0x197c1dd83a70022 0x1aec02d803f0d4a)) (q (w 0x7c0058047002a 0x1a2c00380190706 0x8c41080208017 0x6400580df0a76) (w 0x46020885e801f 0x4e368806504e5 0x6442f8041001d 0x44005400f8016))) (q (q (w 0x3c35d80130032 0x2c00380190046 0xbdc19285ec8017 0xb5c2e482b90f1a) (w 0x4602e80cc801f 0x1dba009c0870199 0x40b0812b035a 0x16ec1c186610d16)) (q (w 0xf9429f86330b46 0x1c00f800b049a 0x72416240198d8a 0x13c11c83310366) (w 0xc06e820b1016 0x1aea001c2d70a6e 0x2400786a5074a 0x6444d80030022)))) (q (q (q (w 0x12c345400f800e 0xe0c36786610d8a 0xf9429f86330b46 0x1c00f800b049a) (w 0x1e200cc00f0072 0x6e2ea88bf1136 0x76c35f82a307a1 0x5400d86cb00ce)) (q (w 0xfec00c85d5117e 0x14fc31686d9001e 0x2c126801f07ca 0x1604007c369000e) (w 0x1afa00cc0070016 0x2400882f90576 0x6444d82d70006 0x2c007845d087e))) (q (q (w 0x70c0094003800e 0xd2c1f680810372 0x1b2c00183930b22 0x2c007843f08c6) (w 0xbb41744003800e 0xfcc499838f00aa 0xd418384f109fa 0x364005805108f6)) (q (w 0x10a007c003035e 0x1a2c04786bf004e 0x1cb431986bb0d8a 0x2c126853f0c56) (w 0x46003801f07ca 0x168c00580850d7d 0x11ac077809b0c66 0x226c06c86d70e3a))))) (q (q (q (q (w 0xc29b803505ae 0x1a041d2867c8027 0x36400885df0026 0x2c126853f0006) (w 0x46003801f07ca 0x196a009c3ef00c1 0x7c361869f0956 0x66003800b049a)) (q (w 0x5404f81830cbd 0xb9c1c187d909c6 0x93429f862b0e5a 0x6e003801f0016) (w 0x194c01e84ab0141 0xb5c00980190036 0xe41d88017058e 0x14fc316801107f6))) (q (q (w 0xe0c005824d003e 0x1c1f2800301b2 0x1b2c00786bc8023 0x3e003800b08c6) (w 0xb5c01a86d70e39 0x10fc00785371136 0x1d4c01b400f8006 0x3640d7800f0022)) (q (w 0x98c08a40038006 0x1fa428e80a30f46 0xfbc1fa83f30126 0x1c005824d0076) (w 0x1b7431985a30006 0xea400a400f8c5a 0xe0c12680010062 0xc00386970b46)))) (q (q (q (w 0xe2404540018016 0x1d7428b80570076 0x3c00180150d9e 0x9ec35f80010cc2) (w 0x8dc20c808f0186 0x18cc2ee81fd0d8a 0xf9429f862b0e5a 0x1c00f800b049a)) (q (w 0xc04c40018d16 0x4600a800f800e 0x1afc16f806b0d95 0x1a4012806d060e) (w 0x95429b80070016 0x1644365401386c2 0x1afc183806b0692 0x4c3a0804903d2))) (q (q (w 0x2c00886bb04aa 0xd84000800707ca 0x1ea000c6a5001e 0x600380010006) (w 0x1d44102829301e5 0x1dc43882390bda 0x37c29d83610ee2 0x400183fb0eba)) (q (w 0x394107800c801f 0x3c35d400d8512 0xc1c0378088801f 0x90c16e81ef03b2) (w 0x17843e2804d012a 0x3d406d80530012 0x2c0078025087a 0x406f853b0006))))))) (q (q (q (q (w 0xbc400080df001a 0x6003800b0006 0x1c000814b0d9d 0x2600086b08007) (w 0xe84004400d80e6 0x1c432f400f800e 0xa740fb81f103d6 0x164400e802b04ae)) (q (w 0x9ec00786cb00fa 0x18cc2d185dd0466 0x7c005824d0a7e 0x1274004800d0d76) (w 0x3e00080070a7a 0x3c36580450cc1 0x1f2007c00d0d76 0x3c01680090742))) (q (q (w 0x7c126853f0c5a 0x1c29e849d0016 0x634580030002 0x4001c2910011) (w 0x3435d4001800e 0x1fc45486d4801b 0x17c000400f8052 0x1a52006c65f001a)) (q (w 0x2418b8001001e 0x5ec03e4001800e 0x14fc316800104c6 0x2c12680090a4e) (w 0xe840068007003e 0xe6c3528009000e 0x1f2000c0070012 0x1c000845d08ce)))) (w 0x1400380030016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h32 h44 h58 h63 h80 h92 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3939 u12 12) u63 63) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u96 := (R (R (R Z4078 u32 32) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1245 57),(R (R Z2483 u80 80) u108 108),Z3763⟩,⟨(R Z352 u69 69),(R (R Z1577 u32 32) u63 63),Z2688,Z4056⟩,⟨(R Z666 u69 69),(R u101 Z1889 101),(R u121 Z2938 121),(R Z666 u69 69)⟩,⟨Z989,(R Z2169 u108 108),Z3302,Z989⟩⟩,⟨⟨(R u65 Z69 65),Z1333,Z2589,Z3827⟩,⟨Z476,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2791,Z4120⟩,⟨Z779,(R u37 Z1970 37),(R u121 Z2982 121),Z779⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u44 Z2231 44),Z3331,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1390 u92 92),Z2648,Z3879⟩,⟨Z510,Z1758,Z2861,Z4150⟩,⟨Z923,Z2046,Z3083,Z923⟩,⟨(R u85 Z1112 85),Z2359,Z3522,(R u85 Z1112 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1518,Z2664,(R (R Z3980 u63 63) u127 127)⟩,⟨Z554,Z1811,(R u57 Z2922 57),Z554⟩,⟨Z945,(R u121 Z2093 121),(R Z3179 u58 58),Z945⟩,⟨Z1182,Z2381,Z3620,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1268 121),(R u57 Z2490 57),Z3778⟩,⟨(R Z403 u80 80),(R u96 Z1585 96),Z2692,Z4063⟩,⟨Z671,(R u37 Z1911 37),(R u121 Z2942 121),Z671⟩,⟨Z1014,Z2213,(R u96 Z3306 96),Z1014⟩⟩,⟨⟨Z88,(R Z1338 u92 92),Z2593,Z3854⟩,⟨(R u76 Z488 76),Z1728,(R Z2801 u117 117),Z4125⟩,⟨Z883,(R u101 Z1988 101),(R u57 Z3003 57),Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u44 Z2240 44),Z3451,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z151,Z1398,Z2652,Z3907⟩,⟨Z529,Z1773,Z2885,Z4163⟩,⟨Z927,Z2052,(R (R Z3103 u92 92) u108 108),Z927⟩,⟨(R u21 Z1133 21),Z2367,Z3545,(R u21 Z1133 21)⟩⟩,⟨⟨Z261,(R u96 Z1530 96),Z2675,Z4025⟩,⟨Z564,Z1822,(R u57 Z2926 57),Z564⟩,⟨Z967,(R u121 Z2106 121),(R Z3184 u58 58),Z967⟩,⟨(R u96 Z1216 96),Z2409,Z3653,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1288,(R Z2562 u58 58),Z3784⟩,⟨(R u65 Z434 65),(R u96 Z1636 96),Z2753,Z4106⟩,⟨(R Z718 u80 80),(R u101 Z1934 101),(R u121 Z2974 121),(R Z718 u80 80)⟩,⟨Z1028,(R Z2219 u108 108),(R u96 Z3310 96),Z1028⟩⟩,⟨⟨(R u65 Z116 65),Z1363,Z2618,Z3862⟩,⟨(R u76 Z496 76),Z1749,Z2806,(R (R Z4132 u63 63) u127 127)⟩,⟨Z898,(R u101 Z1998 101),(R u121 Z3027 121),Z898⟩,⟨(R u85 Z1103 85),(R u101 Z2313 101),Z3458,(R u85 Z1103 85)⟩⟩,⟨⟨Z174,(R u21 Z1449 21),Z2656,Z3943⟩,⟨(R u76 Z541 76),Z1796,Z2906,(R u76 Z541 76)⟩,⟨(R Z931 u81 81),Z2058,(R u57 Z3124 57),(R Z931 u81 81)⟩,⟨(R u85 Z1156 85),Z2371,Z3568,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1540 96),Z2680,Z4038⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z1854,(R u121 Z2930 121),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,⟨Z971,Z2150,Z3208,Z971⟩,⟨(R u96 Z1223 96),Z2417,Z3708,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1312 u58 58),Z2579,Z3792⟩,⟨Z455,(R u96 (R Z1654 u92 92) 96),Z2770,Z4114⟩,⟨Z740,(R u101 Z1939 101),(R u121 Z2978 121),Z740⟩,⟨(R Z1037 u92 92),(R u44 Z2225 44),Z3322,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z126 65),Z1367,Z2642,Z3874⟩,⟨(R u76 Z500 76),Z1753,(R (R Z2853 u117 117) u127 127),Z4139⟩,⟨(R Z906 u17 17),Z2042,(R u121 Z3040 121),(R Z906 u17 17)⟩,⟨(R u85 Z1108 85),Z2345,Z3512,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1506,Z2660,Z3952⟩,⟨(R u76 Z545 76),Z1800,Z2910,(R u76 Z545 76)⟩,⟨Z936,(R u57 Z2070 57),Z3162,Z936⟩,⟨(R u85 Z1167 85),Z2375,Z3574,(R u85 Z1167 85)⟩⟩,⟨⟨Z333,Z1551,Z2684,Z4048⟩,⟨Z621,(R Z1868 u108 108),(R u121 Z2934 121),Z621⟩,⟨Z982,(R Z2165 u108 108),Z3276,Z982⟩,⟨Z1231,(R Z2434 u127 127),Z3721,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1248 57),(R (R Z2484 u80 80) u108 108),Z3764⟩,⟨Z353,(R u96 Z1580 96),Z2689,Z4057⟩,⟨(R Z668 u69 69),(R u101 Z1891 101),(R u121 Z2939 121),(R Z668 u69 69)⟩,⟨Z1011,Z2170,(R u96 Z3303 96),Z1011⟩⟩,⟨⟨(R u65 Z70 65),(R Z1335 u92 92),Z2590,Z3830⟩,⟨Z478,Z1712,Z2795,Z4121⟩,⟨Z781,(R u101 Z1985 101),Z2999,Z781⟩,⟨(R u85 Z1060 85),(R u44 Z2234 44),Z3339,(R u85 Z1060 85)⟩⟩,⟨⟨Z139,(R Z1391 u92 92),Z2649,Z3881⟩,⟨Z512,(R Z1761 u97 97),Z2863,Z4152⟩,⟨Z924,Z2048,(R Z3100 u92 92),Z924⟩,⟨Z1129,Z2361,Z3524,Z1129⟩⟩,⟨⟨(R u76 Z185 76),Z1519,Z2665,Z4017⟩,⟨Z556,(R Z1814 u97 97),(R u57 Z2923 57),Z556⟩,⟨Z946,(R u121 Z2096 121),(R Z3180 u58 58),Z946⟩,⟨Z1201,Z2382,Z3632,Z1201⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),(R u121 Z2516 121),Z3780⟩,⟨(R Z404 u80 80),(R u96 Z1587 96),Z2693,(R (R Z4064 u63 63) u127 127)⟩,⟨Z694,(R u37 Z1912 37),(R u121 Z2943 121),Z694⟩,⟨Z1015,Z2214,Z3307,Z1015⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u92 92),Z2594,Z3858⟩,⟨(R u76 Z489 76),Z1729,(R Z2802 u117 117),Z4126⟩,⟨Z894,(R u101 Z1995 101),(R u57 Z3013 57),Z894⟩,⟨Z1076,Z2299,Z3452,Z1076⟩⟩,⟨⟨Z157,Z1403,Z2653,Z3915⟩,⟨Z531,Z1775,Z2895,(R (R Z4164 u63 63) u127 127)⟩,⟨Z928,Z2054,(R (R Z3104 u92 92) u108 108),Z928⟩,⟨(R u21 Z1142 21),Z2368,Z3563,(R u21 Z1142 21)⟩⟩,⟨⟨Z262,(R u96 Z1537 96),Z2676,Z4027⟩,⟨(R u76 Z593 76),Z1841,(R u57 Z2927 57),(R u76 Z593 76)⟩,⟨Z968,Z2117,Z3205,Z968⟩,⟨(R u96 Z1217 96),Z2412,Z3661,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1300,(R Z2563 u58 58),Z3786⟩,⟨(R u65 Z437 65),(R u96 Z1641 96),Z2764,Z4111⟩,⟨(R Z720 u80 80),(R u101 Z1936 101),(R u121 Z2975 121),(R Z720 u80 80)⟩,⟨Z1031,(R Z2220 u108 108),Z3317,Z1031⟩⟩,⟨⟨(R u65 Z117 65),Z1364,Z2619,Z3864⟩,⟨(R u76 Z497 76),Z1750,Z2812,Z4133⟩,⟨Z899,Z2011,(R u121 Z3028 121),Z899⟩,⟨(R u85 Z1105 85),Z2325,Z3495,(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1475 85),Z2657,Z3945⟩,⟨(R u76 Z542 76),Z1797,Z2907,(R u76 Z542 76)⟩,⟨(R Z932 u81 81),Z2060,(R u121 Z3137 121),(R Z932 u81 81)⟩,⟨(R u85 Z1157 85),Z2372,Z3569,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1541 96),Z2681,Z4039⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1860,(R u121 Z2931 121),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z972,Z2160,Z3210,Z972⟩,⟨(R u96 Z1225 96),Z2421,Z3710,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1313 u58 58),Z2580,Z3810⟩,⟨Z459,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2771,Z4115⟩,⟨Z767,(R u101 Z1941 101),(R u121 Z2979 121),Z767⟩,⟨(R Z1039 u92 92),(R u44 Z2226 44),Z3323,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z127 65),Z1384,Z2644,Z3875⟩,⟨(R u76 Z501 76),Z1754,(R (R Z2856 u117 117) u127 127),(R (R Z4140 u63 63) u127 127)⟩,⟨Z920,Z2043,(R u121 Z3041 121),Z920⟩,⟨(R u85 Z1109 85),Z2348,Z3515,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1507,Z2661,Z3954⟩,⟨(R u76 Z546 76),Z1801,Z2911,(R u76 Z546 76)⟩,⟨Z941,(R u57 Z2074 57),Z3167,Z941⟩,⟨(R u85 Z1168 85),Z2378,Z3577,(R u85 Z1168 85)⟩⟩,⟨⟨Z336,Z1553,Z2685,(R (R Z4049 u63 63) u127 127)⟩,⟨Z622,(R Z1869 u108 108),(R u121 Z2935 121),Z622⟩,⟨(R Z983 u81 81),(R Z2166 u108 108),Z3278,(R Z983 u81 81)⟩,⟨Z1235,Z2435,Z3724,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1251 57),(R (R Z2486 u80 80) u108 108),Z3775⟩,⟨(R Z400 u80 80),(R u96 Z1582 96),Z2690,Z4058⟩,⟨(R Z669 u69 69),(R u101 Z1895 101),(R u121 Z2940 121),(R Z669 u69 69)⟩,⟨Z1012,(R u44 Z2179 44),Z3304,Z1012⟩⟩,⟨⟨(R u65 Z71 65),(R Z1336 u92 92),Z2591,Z3833⟩,⟨Z479,Z1724,Z2796,(R (R Z4123 u63 63) u127 127)⟩,⟨Z786,(R u101 Z1986 101),(R u57 Z3001 57),Z786⟩,⟨(R u85 Z1062 85),(R u44 Z2235 44),Z3341,(R u85 Z1062 85)⟩⟩,⟨⟨Z141,(R Z1392 u92 92),Z2650,Z3896⟩,⟨Z524,(R Z1763 u97 97),Z2868,(R (R Z4153 u63 63) u127 127)⟩,⟨Z925,Z2049,(R (R Z3101 u92 92) u108 108),Z925⟩,⟨(R u21 Z1130 21),Z2362,Z3525,(R u21 Z1130 21)⟩⟩,⟨⟨(R u76 Z187 76),(R u96 Z1527 96),Z2666,Z4023⟩,⟨Z557,(R Z1817 u97 97),(R u57 Z2924 57),Z557⟩,⟨Z954,(R u121 Z2100 121),(R Z3181 u58 58),Z954⟩,⟨(R Z1206 u32 32),Z2389,Z3635,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1274 121),Z2541,Z3782⟩,⟨(R Z405 u80 80),(R Z1605 u127 127),Z2696,Z4103⟩,⟨Z697,(R u101 Z1932 101),(R u121 Z2944 121),Z697⟩,⟨Z1018,(R Z2217 u108 108),(R u96 Z3308 96),Z1018⟩⟩,⟨⟨(R u1 Z102 1),Z1341,Z2615,Z3859⟩,⟨Z492,Z1732,(R Z2803 u117 117),Z4130⟩,⟨Z896,(R u101 Z1996 101),(R u57 Z3014 57),Z896⟩,⟨(R u21 Z1078 21),(R u101 Z2304 101),Z3454,(R u21 Z1078 21)⟩⟩,⟨⟨Z160,Z1409,Z2654,(R (R Z3917 u63 63) u127 127)⟩,⟨(R Z534 u12 12),Z1782,Z2898,(R (R Z4166 u63 63) u127 127)⟩,⟨Z929,Z2055,(R u57 Z3111 57),Z929⟩,⟨(R u21 Z1144 21),Z2369,Z3564,(R u21 Z1144 21)⟩⟩,⟨⟨Z285,(R u96 Z1538 96),Z2678,Z4030⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1848,(R u57 Z2928 57),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z969,(R Z2142 u58 58),Z3206,Z969⟩,⟨(R u96 Z1219 96),Z2413,Z3665,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1310 u58 58),(R Z2565 u58 58),Z3787⟩,⟨(R u65 Z443 65),(R u96 Z1647 96),Z2767,Z4112⟩,⟨(R Z723 u80 80),(R u101 Z1937 101),(R u121 Z2976 121),(R Z723 u80 80)⟩,⟨Z1034,(R Z2221 u108 108),Z3318,Z1034⟩⟩,⟨⟨(R u65 Z118 65),Z1365,Z2630,Z3866⟩,⟨(R u76 Z498 76),Z1751,Z2813,Z4134⟩,⟨Z901,Z2028,(R u121 Z3029 121),Z901⟩,⟨(R u85 Z1106 85),Z2329,Z3508,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z176 76),Z1496,Z2658,Z3949⟩,⟨(R u76 Z543 76),Z1798,Z2908,(R u76 Z543 76)⟩,⟨(R Z933 u81 81),Z2061,(R u121 Z3138 121),(R Z933 u81 81)⟩,⟨(R u85 Z1158 85),Z2373,Z3570,(R u85 Z1158 85)⟩⟩,⟨⟨Z308,(R u96 Z1542 96),Z2682,Z4041⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R Z1865 u108 108),(R u121 Z2932 121),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,⟨Z979,Z2161,Z3264,Z979⟩,⟨(R u96 Z1226 96),Z2426,Z3712,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1314 u58 58),Z2583,Z3823⟩,⟨Z465,(R u96 (R Z1656 u80 80) 96),(R Z2777 u53 53),Z4116⟩,⟨(R Z771 u80 80),Z1957,(R u121 Z2980 121),(R Z771 u80 80)⟩,⟨(R Z1040 u92 92),(R u44 Z2228 44),Z3325,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1388 u92 92),Z2646,Z3876⟩,⟨Z502,Z1755,(R (R Z2858 u117 117) u127 127),Z4141⟩,⟨Z921,Z2044,Z3052,Z921⟩,⟨(R u85 Z1110 85),Z2356,Z3517,(R u85 Z1110 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1510,Z2662,Z3957⟩,⟨(R u76 Z547 76),Z1808,(R u57 Z2919 57),(R u76 Z547 76)⟩,⟨Z943,(R u57 Z2076 57),Z3173,Z943⟩,⟨(R u85 Z1169 85),Z2379,Z3579,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z348 u69 69),Z1565,Z2686,Z4054⟩,⟨Z648,(R Z1870 u108 108),(R u121 Z2936 121),Z648⟩,⟨(R Z985 u81 81),(R Z2167 u108 108),Z3281,(R Z985 u81 81)⟩,⟨(R u57 Z1239 57),Z2459,Z3733,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),(R (R Z2487 u80 80) u108 108),Z3776⟩,⟨(R Z401 u80 80),(R u96 Z1584 96),Z2691,Z4062⟩,⟨(R Z670 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2941 121),(R Z670 u69 69)⟩,⟨Z1013,Z2196,(R u96 Z3305 96),Z1013⟩⟩,⟨⟨Z87,(R Z1337 u92 92),Z2592,Z3841⟩,⟨(R u76 Z486 76),Z1726,Z2797,Z4124⟩,⟨Z792,(R u101 Z1987 101),(R u57 Z3002 57),Z792⟩,⟨(R u85 Z1066 85),(R u44 Z2237 44),Z3427,(R u85 Z1066 85)⟩⟩,⟨⟨Z147,Z1396,Z2651,Z3897⟩,⟨Z528,Z1765,Z2882,Z4162⟩,⟨Z926,Z2051,(R (R Z3102 u92 92) u108 108),Z926⟩,⟨(R u21 Z1131 21),Z2366,Z3539,(R u21 Z1131 21)⟩⟩,⟨⟨Z190,(R u96 Z1529 96),Z2667,Z4024⟩,⟨Z558,Z1818,(R u57 Z2925 57),Z558⟩,⟨Z956,(R u121 Z2102 121),(R Z3183 u58 58),Z956⟩,⟨(R u96 Z1213 96),Z2395,Z3639,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1277 121),Z2560,Z3783⟩,⟨(R u1 Z408 1),(R u96 Z1634 96),Z2697,Z4105⟩,⟨Z716,(R u101 Z1933 101),(R u121 Z2973 121),Z716⟩,⟨Z1027,(R Z2218 u108 108),(R u96 Z3309 96),Z1027⟩⟩,⟨⟨(R u1 Z103 1),Z1362,Z2616,Z3861⟩,⟨Z495,(R Z1734 u33 33),(R Z2804 u117 117),Z4131⟩,⟨Z897,(R u101 Z1997 101),(R u57 Z3015 57),Z897⟩,⟨(R u21 Z1080 21),(R u101 Z2311 101),Z3455,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1447,Z2655,Z3940⟩,⟨(R u76 Z539 76),Z1785,Z2900,(R (R Z4167 u63 63) u127 127)⟩,⟨(R Z930 u81 81),Z2057,(R u57 Z3112 57),(R Z930 u81 81)⟩,⟨Z1154,Z2370,Z3566,Z1154⟩⟩,⟨⟨Z289,(R u96 Z1539 96),Z2679,(R (R Z4033 u63 63) u127 127)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1850,(R (R u57 Z2929 57) u58 58),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z970,Z2148,Z3207,Z970⟩,⟨(R u96 Z1222 96),Z2415,Z3668,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1311 u58 58),(R Z2567 u58 58),Z3789⟩,⟨(R u65 Z447 65),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2768,(R (R Z4113 u63 63) u127 127)⟩,⟨Z734,(R u101 Z1938 101),(R u121 Z2977 121),Z734⟩,⟨(R Z1036 u92 92),(R u44 Z2224 44),Z3321,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z125 65),Z1366,Z2641,Z3873⟩,⟨(R u76 Z499 76),Z1752,(R (R Z2830 u53 53) u63 63),Z4137⟩,⟨Z903,Z2030,(R u121 Z3039 121),Z903⟩,⟨(R u85 Z1107 85),Z2341,Z3509,(R u85 Z1107 85)⟩⟩,⟨⟨Z177,Z1500,Z2659,Z3951⟩,⟨(R u76 Z544 76),Z1799,Z2909,(R u76 Z544 76)⟩,⟨(R Z934 u81 81),(R u57 Z2067 57),Z3158,(R Z934 u81 81)⟩,⟨(R u85 Z1166 85),Z2374,Z3572,(R u85 Z1166 85)⟩⟩,⟨⟨Z332,Z1544,Z2683,Z4047⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R Z1866 u108 108),(R u121 Z2933 121),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,⟨Z980,(R Z2164 u108 108),Z3275,Z980⟩,⟨(R u96 Z1228 96),(R Z2432 u127 127),Z3713,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1319,Z2588,Z3825⟩,⟨Z469,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2790,Z4117⟩,⟨(R Z775 u80 80),Z1958,(R u121 Z2981 121),(R Z775 u80 80)⟩,⟨(R Z1041 u92 92),(R u44 Z2229 44),Z3328,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1389 u92 92),Z2647,Z3877⟩,⟨Z505,Z1756,Z2859,(R (R Z4147 u63 63) u127 127)⟩,⟨Z922,Z2045,(R Z3074 u58 58),Z922⟩,⟨(R u85 Z1111 85),Z2358,Z3521,(R u85 Z1111 85)⟩⟩,⟨⟨Z183,Z1517,Z2663,(R (R Z3960 u63 63) u127 127)⟩,⟨(R u76 Z548 76),Z1809,(R u57 Z2920 57),(R u76 Z548 76)⟩,⟨Z944,(R u57 Z2083 57),Z3178,Z944⟩,⟨(R u85 Z1170 85),Z2380,Z3610,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1570,Z2687,Z4055⟩,⟨(R Z665 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2937 121),(R Z665 u69 69)⟩,⟨(R Z988 u81 81),Z2168,Z3301,(R Z988 u81 81)⟩,⟨(R u57 Z1242 57),(R Z2482 u108 108),Z3756,(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
