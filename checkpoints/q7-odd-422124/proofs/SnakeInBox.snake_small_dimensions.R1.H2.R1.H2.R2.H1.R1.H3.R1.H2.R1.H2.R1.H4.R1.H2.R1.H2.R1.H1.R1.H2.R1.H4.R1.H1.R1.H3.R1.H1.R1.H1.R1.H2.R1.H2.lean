import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2754297 : Store4 := (node (node (node (node (node (lf 286727) (lf 11363446580124630417428) (lf 55531981545509) (lf 3473789)) (node (lf 7674566190327676371080) (lf 1144019321196232862) (lf 69826572574767) (lf 131951999451166)) (node (lf 1286173) (lf 15906480269) (lf 1711436585126035516) (lf 123158724870216)) (node (lf 6912598055) (lf 598041) (lf 3178813) (lf 6912598055))) (node (node (lf 4630683653) (lf 3825639449) (lf 9076870067985174806694) (lf 109960827043856)) (node (lf 86321931657363) (lf 6778593349) (lf 13577312604388730732592) (lf 1335396)) (node (lf 7010483411371519295630) (lf 62128917192783) (lf 2072825) (lf 139652339056726)) (node (lf 1925293) (lf 8389402717) (lf 3318163) (lf 1925293))) (node (node (lf 10134560903) (lf 12685107355) (lf 8121032777) (lf 123155503644696)) (node (lf 84023517438318590189256710) (lf 8486430125394151096454) (lf 2023635) (lf 109963242962996)) (node (lf 10805829777) (lf 8855446076609906966672) (lf 3514795) (lf 15772467302)) (node (lf 1433647) (lf 69825498701911) (lf 3408231) (lf 1433647))) (node (node (lf 110510650499205) (lf 16980091061) (lf 62129722662989) (lf 123155772080156)) (node (lf 828750302635278484) (lf 1794255) (lf 1121531563521933496) (lf 15033983072)) (node (lf 1368227) (lf 122609976533143) (lf 3244331) (lf 138555109113976)) (node (lf 7583703057) (lf 140202699612375) (lf 3391859) (lf 7583703057)))) (node (node (node (lf 1335429) (lf 9002857885867424759972) (lf 13134568226422339960868) (lf 3383707)) (node (lf 10134659219) (lf 1548449) (lf 110621361578709332567638062) (lf 12080021539)) (node (lf 103914386186389) (lf 6375989319) (lf 1720444884832075838) (lf 131954818023496)) (node (lf 3288653861) (lf 8120770585) (lf 3211591) (lf 3288653861))) (node (node (lf 13221568645) (lf 8120639513) (lf 7047274597) (lf 131951059927056)) (node (lf 99516339658901) (lf 109964384813188) (lf 1007667) (lf 1925155)) (node (lf 1318945) (lf 62128917192777) (lf 2040049) (lf 15772418144)) (node (lf 1532067) (lf 8389369933) (lf 3490145) (lf 1532067))) (node (node (lf 11208417415) (lf 68723570860061) (lf 136905372803273) (lf 15771828248)) (node (lf 118208171548823) (lf 128106595147913) (lf 1859795) (lf 126455917625396)) (node (lf 123705863938201) (lf 679955) (lf 3277079) (lf 139653412798566)) (node (lf 7449600047) (lf 69825364451359) (lf 3178861) (lf 7449600047))) (node (node (lf 86321394720901) (lf 1564735) (lf 68726792429645) (lf 136349911810076)) (node (lf 17044376608787) (lf 1053962173398220994) (lf 8523833435) (lf 15436636262)) (node (lf 3557138469) (lf 1108003719927611542) (lf 3375413) (lf 3557138469)) (node (lf 1080961229026328720) (lf 140202699579551) (lf 3375481) (lf 1080961229026328720)))) (node (node (node (lf 1597575) (lf 9002857885867424645268) (lf 13208337187768711561254) (lf 3506559)) (node (lf 1220629) (lf 581699) (lf 140203773452463) (lf 1597603)) (node (lf 8117414157133615939732) (lf 14966989007) (lf 17114718431) (lf 123159664394326)) (node (lf 10920940896786848202788) (lf 14967070931) (lf 3195211) (lf 10920940896786848202788))) (node (node (lf 13221666949) (lf 16711622837) (lf 8121032807) (lf 86871619387416)) (node (lf 810733704834072708) (lf 98530627489893313900199942) (lf 1666398938913718322) (lf 16643981347)) (node (lf 18143888220177) (lf 123709085573321) (lf 3227907) (lf 139653010145376)) (node (lf 7315267629) (lf 139103053766813) (lf 3309923) (lf 7315267629))) (node (node (lf 4899020807) (lf 68723570745373) (lf 893035) (lf 139648178307096)) (node (lf 711652314142883974) (lf 1044949476249747592) (lf 16980549813) (lf 136351522422836)) (node (lf 123705863905425) (lf 761939) (lf 3522847) (lf 16644923512)) (node (lf 16040452263) (lf 105784551419033653416149022) (lf 3285391) (lf 16040452263))) (node (node (lf 25840603766799) (lf 4228243487) (lf 110016824868412175078228012) (lf 98966650126366)) (node (lf 102815008792731) (lf 6241755205) (lf 16980598971) (lf 16107724912)) (node (lf 6778298373) (lf 712777) (lf 3506485) (lf 6778298373)) (node (lf 483379) (lf 1843297) (lf 3473785) (lf 483379)))) (node (node (node (lf 1089541) (lf 1396149973103722518) (lf 9076870068535266394278) (lf 9663963152)) (node (lf 3556974613) (lf 1630403) (lf 62129856946225) (lf 14362632278)) (node (lf 34636696870935) (lf 13893165199) (lf 17114800369) (lf 15772336214)) (node (lf 385059) (lf 68725987057755) (lf 3424597) (lf 385059))) (node (node (lf 2617434119) (lf 4094124083) (lf 8121032805) (lf 10201096216)) (node (lf 1677910023) (lf 118210990497927) (lf 2007251) (lf 17046683683)) (node (lf 88521357631633) (lf 114912724066449) (lf 3326211) (lf 16643981412)) (node (lf 12684992677) (lf 1135028616763637916) (lf 3424613) (lf 12684992677))) (node (node (lf 84122371432583) (lf 12685107357) (lf 1941739) (lf 98966515908636)) (node (lf 84122774184073) (lf 1679555) (lf 17114783959) (lf 13423370312)) (node (lf 319523) (lf 6241689621) (lf 3424553) (lf 17047576702)) (node (lf 8781505959783715618958) (lf 123710025162959) (lf 3457393) (lf 8781505959783715618958))) (node (node (lf 927837190414786694) (lf 12819325087) (lf 69826572574823) (lf 123155906297886)) (node (lf 837756402579759250) (lf 15906513101) (lf 1711436586065690716) (lf 16913031292)) (node (lf 1368103) (lf 794697) (lf 3424567) (lf 1368103)) (node (lf 1482805) (lf 1013431976714698912) (lf 3375485) (lf 1482805))))) (node (node (node (node (lf 9518817198302440767492) (lf 11363464594523139899412) (lf 13134568226422340206660) (lf 3506557)) (node (lf 7674638256168252850312) (lf 1564857) (lf 69826438291535) (lf 136350046027806)) (node (lf 51131384569883) (lf 8707854109071898083468) (lf 9335178535360133824700) (lf 13422592072)) (node (lf 127005338427527) (lf 991257) (lf 3277117) (lf 127005338427527))) (node (node (lf 9463472261) (lf 8120639541) (lf 1908841) (lf 117657408552976)) (node (lf 99516071190675) (lf 6778626117) (lf 16175145169) (lf 15435874339)) (node (lf 8191075032088930599054) (lf 53331750412305) (lf 2072817) (lf 15033204832)) (node (lf 1433763) (lf 6510321693) (lf 3375457) (lf 1433763))) (node (node (lf 11208302727) (lf 1548349) (lf 136905372803303) (lf 10201366552)) (node (lf 87421443301523) (lf 1646665) (lf 2023603) (lf 117659824472116)) (node (lf 15100813471) (lf 1728595) (lf 3547567) (lf 131956831289446)) (node (lf 3288719399) (lf 69825498701903) (lf 3424615) (lf 3288719399))) (node (node (lf 110511187370117) (lf 12684992669) (lf 62129722662957) (lf 10469802012)) (node (lf 828746454143238280) (lf 1925327) (lf 8523849851) (lf 819267)) (node (lf 1466531) (lf 1108007568553951430) (lf 3260715) (lf 139654620758136)) (node (lf 11879702673) (lf 122610245099679) (lf 3473779) (lf 11879702673)))) (node (node (node (lf 1597573) (lf 9002857885867424759956) (lf 1892455) (lf 3408255)) (node (lf 10403094675) (lf 1515681) (lf 140203907735783) (lf 12080930868)) (node (lf 121506572230805) (lf 7449731143) (lf 1720444884831944766) (lf 136352864600136)) (node (lf 3825524773) (lf 1794139) (lf 3227975) (lf 3825524773))) (node (node (lf 11074117765) (lf 3825639449) (lf 66528037642343) (lf 136349106503696)) (node (lf 99516071190661) (lf 112163408068740) (lf 811091) (lf 1925283)) (node (lf 18144022470673) (lf 53331750363153) (lf 2040033) (lf 131956428636256)) (node (lf 1925307) (lf 8389369885) (lf 3514795) (lf 1925307))) (node (node (lf 13356032135) (lf 33538661785629) (lf 136355549880550) (lf 131951596797976)) (node (lf 118207768879239) (lf 1044949476249747652) (lf 1728691) (lf 12080472116)) (node (lf 123705863938193) (lf 14698602707) (lf 3326231) (lf 16107044971)) (node (lf 16040468655) (lf 69825364418639) (lf 3309933) (lf 16040468655))) (node (node (lf 112710479126669) (lf 4228341791) (lf 68726792429613) (lf 138548935098396)) (node (lf 32437673631771) (lf 1679437) (lf 8523833403) (lf 1925187)) (node (lf 6778363941) (lf 1108007568553853078) (lf 3391797) (lf 6778363941)) (node (lf 1466419) (lf 9371954918371161194654) (lf 3408249) (lf 1466419)))) (node (node (node (lf 1335443) (lf 1396149973103820838) (lf 13208364209916567142438) (lf 3539327)) (node (lf 29139004465171) (lf 680003) (lf 9372026984762365821102) (lf 13422362659)) (node (lf 8117414157133615939724) (lf 16040730831) (lf 9408965512754617893054) (lf 14362116182)) (node (lf 10920940896786177097736) (lf 14967070875) (lf 3244363) (lf 10920940896786177097736))) (node (node (lf 13221798021) (lf 136901614280857) (lf 7047274569) (lf 10200834072)) (node (lf 1237015) (lf 118211393167559) (lf 2023669) (lf 16644333688)) (node (lf 53328528777233) (lf 132505178595529) (lf 3252619) (lf 15435874404)) (node (lf 4094009381) (lf 123709890863261) (lf 3342691) (lf 4094009381))) (node (node (lf 1677860873) (lf 11658617006051033448476) (lf 909419) (lf 86871887822876)) (node (lf 1253401) (lf 1044949476249731208) (lf 16712130791) (lf 138550545711156)) (node (lf 15100813465) (lf 761925) (lf 3293473) (lf 16912449643)) (node (lf 12819226767) (lf 105785658228184424664121374) (lf 3375473) (lf 12819226767))) (node (node (lf 43432789811215) (lf 8523341871) (lf 1135039063399415980) (lf 13087522846)) (node (lf 120407194837147) (lf 7315497029) (lf 2072701) (lf 16643981379)) (node (lf 55528894275589) (lf 991319) (lf 3522869) (lf 55528894275589)) (node (lf 417811) (lf 53332690051153) (lf 3539321) (lf 417811)))) (node (node (node (lf 1409359877) (lf 1396149972701069334) (lf 8781695141208057757862) (lf 10939924496)) (node (lf 29139004465157) (lf 1728707) (lf 13577312605488510992464) (lf 15033172003)) (node (lf 86441664369572614550798358) (lf 16040845519) (lf 2089209) (lf 131955757547606)) (node (lf 10994736881380318609442) (lf 8389369947) (lf 3473749) (lf 10994736881380318609442))) (node (node (lf 4764917767) (lf 8254890043) (lf 7047258185) (lf 13087473688)) (node (lf 2080563219) (lf 127007083520135) (lf 2007219) (lf 17046986878)) (node (lf 88521357598865) (lf 132506252353737) (lf 3350935) (lf 16912449636)) (node (lf 11611185293) (lf 1135030266232406172) (lf 3457381) (lf 11611185293))) (node (node (lf 110510650499207) (lf 139100906021045) (lf 1958123) (lf 13087506460)) (node (lf 101715094462613) (lf 1794253) (lf 16577781975) (lf 14362001475)) (node (lf 417827) (lf 1531274456344330260) (lf 3457321) (lf 136355548954736)) (node (lf 1450033) (lf 140202833862871) (lf 3482023) (lf 1450033))) (node (node (lf 927837191354318991) (lf 17114325179) (lf 62129856897103) (lf 10604019742)) (node (lf 981886983952629915) (lf 14832738501) (lf 1711436586065690684) (lf 17046683715)) (node (lf 385063) (lf 991329) (lf 3473719) (lf 385063)) (node (lf 33538661720085) (lf 1859683) (lf 3391869) (lf 33538661720085))))) (node (node (node (node (lf 1106053) (lf 11363464596172608667668) (lf 13134568226422340206628) (lf 3539325)) (node (lf 7674638256168252833928) (lf 1548473) (lf 69826438291503) (lf 138549069316126)) (node (lf 85837127663781805736280084) (lf 1695823) (lf 2089087) (lf 126457259802696)) (node (lf 95668720124038) (lf 6510157849) (lf 3277119) (lf 95668720124038))) (node (node (lf 10000343173) (lf 466969) (lf 62129454243941) (lf 123154966773776)) (node (lf 99516339626131) (lf 6778560517) (lf 8892402629997261095088) (lf 15436374118)) (node (lf 8191210140627843104918) (lf 62128917192781) (lf 2072801) (lf 126458870415456)) (node (lf 1532079) (lf 68725987057741) (lf 3408225) (lf 1532079))) (node (node (lf 13355786375) (lf 33539064504349) (lf 132506789404873) (lf 126454038577176)) (node (lf 118207768879251) (lf 128107132035271) (lf 2056403) (lf 123157382692916)) (node (lf 88521223381137) (lf 712787) (lf 3383707) (lf 136354877866086)) (node (lf 4228259887) (lf 69825498701855) (lf 3457383) (lf 4228259887))) (node (node (lf 110511187435657) (lf 16980091037) (lf 68727060930637) (lf 126454307012636)) (node (lf 828750302635278472) (lf 1794243) (lf 8389615707) (lf 1597540)) (node (lf 1859747) (lf 999917328870719638) (lf 3309867) (lf 139654889193596)) (node (lf 11879686289) (lf 140202699579599) (lf 3539315) (lf 11879686289)))) (node (node (node (lf 1204359) (lf 9002839869819446395028) (lf 13208364209916567371846) (lf 3441023)) (node (lf 10403111059) (lf 855787295642878112) (lf 132507192058063) (lf 548899)) (node (lf 6936696433977169445004) (lf 7449862223) (lf 1720444884026638398) (lf 138551887888456)) (node (lf 3825606695) (lf 6376104027) (lf 3293511) (lf 3825606695))) (node (node (lf 13221601413) (lf 8120639541) (lf 62129454243913) (lf 138548129792016)) (node (lf 99516339626117) (lf 1630279) (lf 811059) (lf 16107044899)) (node (lf 53328528793629) (lf 62127843385361) (lf 1974497) (lf 136354475212896)) (node (lf 1053944579064430754) (lf 68725718491165) (lf 3539297) (lf 1053944579064430754))) (node (node (lf 7305658333200028598407) (lf 68723570810925) (lf 131957033582792) (lf 136349643374616)) (node (lf 118208171532435) (lf 936859236700815496) (lf 16980582645) (lf 15772057652)) (node (lf 15100813469) (lf 14430134419) (lf 3522841) (lf 16108052592)) (node (lf 12819226791) (lf 69825364418591) (lf 3342701) (lf 12819226791))) (node (node (lf 112710479093893) (lf 8523341883) (lf 110016382146554406048989228) (lf 139648446742556)) (node (lf 50029859676187) (lf 6241787981) (lf 8255135803) (lf 1925315)) (node (lf 3557072901) (lf 9076798001593970114710) (lf 3424565) (lf 3557072901)) (node (lf 434227) (lf 9371954918371161129118) (lf 3424633) (lf 434227)))) (node (node (node (lf 1597587) (lf 1396149973103820822) (lf 128108608413863) (lf 85771570872336)) (node (lf 3556941843) (lf 811075) (lf 1974385) (lf 13423108168)) (node (lf 8117414157133615890572) (lf 14966972615) (lf 17114833145) (lf 126458199326806)) (node (lf 10920940896786848202760) (lf 9224371956933029675162) (lf 3293515) (lf 10920940896786848202760))) (node (node (lf 1543577607) (lf 16711622809) (lf 66528037642341) (lf 10939990040)) (node (lf 1677910035) (lf 127007486189767) (lf 2056437) (lf 16912449571)) (node (lf 10625473221738958618640) (lf 123709085556937) (lf 3260675) (lf 1925220)) (node (lf 7315365933) (lf 139103053652125) (lf 3375461) (lf 7315365933))) (node (node (lf 4899086345) (lf 11658900734477227884572) (lf 876643) (lf 10469269532)) (node (lf 13745439023113) (lf 12175328519692063703106) (lf 16712130775) (lf 139650057355316)) (node (lf 1335331) (lf 761877) (lf 3375401) (lf 16913358972)) (node (lf 16040583343) (lf 123710025195735) (lf 3408241) (lf 16040583343))) (node (node (lf 87420906365063) (lf 8523341855) (lf 1080994218401956012) (lf 109961766567966)) (node (lf 120407060603027) (lf 7315628109) (lf 68727732019261) (lf 16644595832)) (node (lf 99517413499013) (lf 712729) (lf 3359031) (lf 99517413499013)) (node (lf 12550840499) (lf 12986944728738600452128) (lf 3187075) (lf 12550840499)))) (node (node (node (lf 4630585349) (lf 1515577) (lf 9076843046387410583718) (lf 98965710602256)) (node (lf 3557007381) (lf 1859779) (lf 13577312605488510992432) (lf 15033720928)) (node (lf 86441664369572614550765582) (lf 8781650092566125265038) (lf 2089201) (lf 136353804124246)) (node (lf 1433773) (lf 68725718605853) (lf 3490133) (lf 1433773))) (node (node (lf 4765048839) (lf 94905178124558541550665754) (lf 8121098345) (lf 109961363914776)) (node (lf 2080563207) (lf 127008023109831) (lf 2056439) (lf 12080144436)) (node (lf 10805829785) (lf 123709085524113) (lf 3416479) (lf 17046683748)) (node (lf 12684992653) (lf 1826911) (lf 3539301) (lf 12684992653))) (node (node (lf 110511187370119) (lf 12685058221) (lf 1925347) (lf 109961632350236)) (node (lf 6789122479188201341064) (lf 1925325) (lf 2039929) (lf 14362894422)) (node (lf 811043) (lf 1761367) (lf 3522857) (lf 138554572243056)) (node (lf 7583703087) (lf 123710025162911) (lf 3539313) (lf 7583703087))) (node (node (lf 82209907429036952849055752) (lf 12819226783) (lf 62129856897071) (lf 126454441230366)) (node (lf 981886983818403986) (lf 15906480325) (lf 1711436586065559612) (lf 17047249022)) (node (lf 319495) (lf 794649) (lf 3522871) (lf 319495)) (node (lf 11363464596172608782372) (lf 6913040483) (lf 3416479) (lf 11363464596172608782372))))) (node (node (node (node (lf 1204357) (lf 6936804533563976614036) (lf 13134550210374361710628) (lf 3359103)) (node (lf 1543675923) (lf 1548465) (lf 110620845065368920025317422) (lf 139648580960286)) (node (lf 88521223397525) (lf 6376005711) (lf 1720444884832075870) (lf 15772221512)) (node (lf 126455515504802) (lf 8120967193) (lf 3547567) (lf 126455515504802))) (node (node (lf 11074084997) (lf 991289) (lf 66527500755045) (lf 15771762704)) (node (lf 86321931657349) (lf 112713432342661) (lf 1007715) (lf 876579)) (node (lf 8191210140627843072142) (lf 53331750395921) (lf 16712081633) (lf 15033262176)) (node (lf 1925295) (lf 68725987057693) (lf 3473761) (lf 1925295))) (node (node (lf 13355835527) (lf 68723570860085) (lf 136904835915977) (lf 10201423896)) (node (lf 87421443301511) (lf 114912455614601) (lf 2056371) (lf 12080414772)) (node (lf 10805813401) (lf 745555) (lf 3522833) (lf 138553901154406)) (node (lf 7449485359) (lf 69825364451415) (lf 3539303) (lf 7449485359))) (node (node (lf 24740957921293) (lf 9298010295745849426076) (lf 68727060930605) (lf 131951865233436)) (node (lf 828750302635262088) (lf 1925339) (lf 8389615675) (lf 15435874371)) (node (lf 1351717) (lf 1108007568553951382) (lf 3326251) (lf 1351717)) (node (lf 16174686353) (lf 122609976598687) (lf 3252619) (lf 16174686353)))) (node (node (node (lf 1335431) (lf 9002857884217955877012) (lf 13208364209916567371814) (lf 3473791)) (node (lf 7748434236364146507923) (lf 565315) (lf 140203773452495) (lf 1597475)) (node (lf 8117288054694580748428) (lf 14027448519) (lf 14093884496544365527102) (lf 139651399532616)) (node (lf 3825524745) (lf 14832853147) (lf 3162443) (lf 3825524745))) (node (node (lf 11074183301) (lf 12416622745) (lf 7584161895) (lf 85772107743256)) (node (lf 702645114753925252) (lf 56630687899719) (lf 679987) (lf 16107462768)) (node (lf 53328528793617) (lf 62128917192721) (lf 1144052860462170336) (lf 138553498501216)) (node (lf 4094042157) (lf 123709890977949) (lf 3228003) (lf 4094042157))) (node (node (lf 1122313) (lf 68723570810909) (lf 1925227) (lf 138548666662936)) (node (lf 118208171532423) (lf 1044945627757707400) (lf 16712114357) (lf 131953475846196)) (node (lf 10805780625) (lf 14698569875) (lf 3490077) (lf 16643981419)) (node (lf 11745419407) (lf 69825364353055) (lf 3211631) (lf 11745419407))) (node (node (lf 17043571204103) (lf 69823216705567) (lf 110016824881924623630434348) (lf 10940039198)) (node (lf 87421711769747) (lf 7315529805) (lf 16980599003) (lf 16107044931)) (node (lf 6778429477) (lf 794711) (lf 3473717) (lf 6778429477)) (node (lf 3959857203) (lf 9371954918370892693662) (lf 3449251) (lf 3959857203)))) (node (node (node (lf 873787397950718084) (lf 1396146674166186006) (lf 9076870068535266394310) (lf 86871082516496)) (node (lf 1946361877) (lf 1614019) (lf 62129856946257) (lf 14362001443)) (node (lf 1302559) (lf 16040714439) (lf 2089213) (lf 14362173526)) (node (lf 10920940896786848186376) (lf 1810525) (lf 3342667) (lf 10920940896786848186376))) (node (node (lf 4764803079) (lf 4228358203) (lf 7584161893) (lf 98966247473176)) (node (lf 2080579607) (lf 127008023060679) (lf 2007267) (lf 16912769148)) (node (lf 88521357631641) (lf 132505178579145) (lf 3293443) (lf 16107044964)) (node (lf 11879686309) (lf 1135030266232520860) (lf 3391845) (lf 11879686309))) (node (node (lf 4899151881) (lf 12685107381) (lf 1007723) (lf 10940022812)) (node (lf 84626873552489231146975240) (lf 1695949) (lf 17114783975) (lf 13422362691)) (node (lf 303139) (lf 565269) (lf 3408169) (lf 17046683755)) (node (lf 16040452239) (lf 123710025195679) (lf 3441009) (lf 16040452239))) (node (node (lf 113810124955783) (lf 11732696719070832476190) (lf 1957999) (lf 117658348077086)) (node (lf 102815008776339) (lf 14027432133) (lf 68726792364093) (lf 16912449603)) (node (lf 94569074278532) (lf 6510272585) (lf 3408183) (lf 94569074278532)) (node (lf 12148170899) (lf 15101321425) (lf 3219847) (lf 12148170899)))) (node (node (node (lf 2483200005) (lf 466997) (lf 9076870068535266164902) (lf 13087408144)) (node (lf 3556941829) (lf 1613893) (lf 13577312605488242360368) (lf 819235)) (node (lf 122606218076311) (lf 1712209) (lf 2089185) (lf 138552827412566)) (node (lf 1532077) (lf 6510321741) (lf 3211615) (lf 1532077))) (node (node (lf 9597689991) (lf 12819341499) (lf 7584161865) (lf 117657945423896)) (node (lf 5838725143) (lf 127008023044231) (lf 2023651) (lf 13087703092)) (node (lf 123705863954585) (lf 8855378520966094717072) (lf 3449251) (lf 15435915366)) (node (lf 15906218125) (lf 69825498701915) (lf 3359079) (lf 15906218125))) (node (node (lf 84122371432581) (lf 12685058205) (lf 68727060930661) (lf 117658213859356)) (node (lf 720660063086346376) (lf 1695939) (lf 206716307046456) (lf 15033172035)) (node (lf 1351843) (lf 5839052823) (lf 3162411) (lf 139654083887216)) (node (lf 7583703085) (lf 123710025097375) (lf 3359091) (lf 7583703085))) (node (node (lf 97316511015049) (lf 17114325167) (lf 69826572574799) (lf 15771877406)) (node (lf 981886983952621714) (lf 13758931085) (lf 14020088513050138345532) (lf 117661166649416)) (node (lf 843815) (lf 991305) (lf 3391803) (lf 843815)) (node (lf 11363464596172608782356) (lf 106993846205060452603936802) (lf 3441021) (lf 11363464596172608782356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9e1bd83730e21 0x1da602c805f002d 0x81e10384bb0421 0x9d4108c4e30a15) (w 0x9ec13f81ac8977 0x174031801684f7 0x16de2fe85b684ff 0x2640ff476b8baa)) (q (w 0x8bc105476d83da 0x12b410b476f84be 0x18242ba47718822 0x1dd61e284ba8ee7) (w 0x84a3bbc5fd0bf5 0x15840cd827302f6 0x1de600185310a66 0x3e23bdc4790a11))) (q (q (w 0x3fa045c1070116 0x41e08781150482 0x1df628584a90429 0xd9a3bfc1ed0429) (w 0x5a3c0c0c909b2 0x181a3c1c0a30156 0x1e1e2fc87858c12 0x138c1e684fd0a16)) (q (w 0x30c06380168f13 0xd94260836a8f17 0xdae1ec82b306cb 0x13e4260c7770ba9) (w 0x13443b0478d8936 0x14ac397478f899e 0x6b23c9c5210f23 0x39213cc27904fa)))) (q (q (q (w 0x18242f4427d827a 0x50c34147958c0e 0x14843b241438e5a 0x16423ccc51b0f2f) (w 0x4f433c479b8bee 0x18242d1479d82a6 0x177c258479f8c0e 0x17bc2b645df8a8a)) (q (w 0x1e8e15c804c8f43 0x1e643b085170ec5 0x84c3b985688f4b 0x1ea611182008f4f) (w 0xda22d4c5ab0b51 0x17bc2cc47ab856e 0x1eb615c83648b33 0x82a3d7c1470ca5))) (q (q (w 0x4dc09147b18986 0x1ed62ba82128f67 0x174a3d4c1ed0f51 0x1ee62df87b78c12) (w 0x17522a0c5410a9d 0x16842ca454f8bfa 0x1eee0cd82d50aca 0x159a3dec2b9002d)) (q (w 0x1ea22b3c19b0a76 0x17aa3d3c2230f4e 0x1e9a3dfc56b0bfa 0xfa43c047a783da) (w 0xfd43cf84ba8f03 0xb3c17b82d08f3f 0x152e29d854a85ef 0x5a3e0c5fd0ad5))))) (q (q (q (q (w 0xfb23e1c6b30dea 0x12bc1ad47c58726 0x16ac2ce47c78406 0x16ae1d0864e8b3b) (w 0x1ef23e4c1530d89 0x17bc2f647bd8532 0x1f361ee83648f97 0x16d43e7c6090b7d)) (q (w 0x1f4e274850a8fa3 0x37a2b2c5650335 0x1edc30347d58142 0xd3c07a83948f6f) (w 0x32c062801681eb 0x51c05480e6869f 0x19bc33980168faf 0x32406580c50ce7))) (q (q (w 0x1b743c586768fb3 0x1bfa3edc7d90d32 0x17fa3eec2bd056a 0x17bc2ff47a18f42) (w 0x1f863d084fc8fbf 0x13823f1c06501bd 0x105426987e5846a 0x1f9e15b837d0c7e)) (q (w 0x3923f4c13307e9 0x87c10047eb80ca 0x101420484ad06ae 0x15b42dc816f086e) (w 0x117c27c85ff0a7e 0x14a4390871b09c6 0x1b0c38983a10a36 0x1f9c26684cf0e3e)))) (q (q (q (w 0xde438647e7856e 0x1fbe1bc86c08fdb 0x18f23f8c78709f5 0xe8427e47f386f2) (w 0x1fde0f681fc8feb 0x102425683570401 0x14fc2b685b9080a 0x117c21b84f90bfe)) (q (w 0x1c0c0b785290e12 0x13343f683790742 0x1c3a29fc4cf0fde 0x14fa2b6c3790a36) (w 0x1fb43f784e3043e 0x1f942b684cd099e 0xdf43f384d30fe6 0x17f42ab4415882a))) (q (q (w 0x39a266c1910ad6 0xdbc20a453f814e 0xe9c3f081fc882b 0x1e6c2e7456b849e) (w 0x121e243856d85aa 0x15e630685ef0af1 0x14c22e7c50b0426 0xc2b087e58bce)) (q (w 0x175c2f785588fcf 0xc3f285928ab3 0x17ec27e47e585aa 0xec41ca453d8a7a) (w 0x7b410947f981e6 0x1ff60b784068ff7 0x64229cc53b0a71 0x1ffe21b853b82de)))))) (q (q (q (q (q (w 0x138c1e282750b9d 0x5bc21d84069003 0x20160b081849007 0x19622a6c5430a99) (w 0x16642ff4807812e 0x14cc29880029013 0x14ce2a287b48a63 0x8043dac16f0e25)) (q (w 0x15762a1855c9017 0x1b3a406c5430af9 0x203e363845f0a52 0x802078c0f10225) (w 0x44e04c822103da 0x66a2a1c5430ae5 0x15840cd47e78fce 0x204625682128ac3))) (q (q (w 0x1cda409c4a70805 0x164c16a48158876 0x205e12b81ac8b27 0x169c2ecc5db0bb1) (w 0x20662db85568b4f 0x8020dcc1b90415 0x264403481b8132 0xca41978620900f)) (q (w 0x207e0348114903b 0x142a410c0b70431 0x3bc09248238952 0x208613a8820904b) (w 0x85a2adc5db0ab5 0xca4360482783da 0x20ae13a86809053 0x20b60b7843b0325)))) (q (q (q (w 0x15162a28575042d 0x15d605983bd06cd 0x20be0ff84a909f9 0x19aa418c6030ae2) (w 0x117c27c48338746 0x20de0f68800906b 0x20e6233824d09f5 0x1e6e16a879b0b3d)) (q (w 0x20ee11984cf09c1 0x127240bc25d102d 0xfe241ec5070f6e 0x18242da483f87ba) (w 0x210e25684049083 0x15cc2dc88458402 0x18142ff85870bde 0x12b41ac82008ae7))) (q (q (w 0x16d427c84050812 0x10dc0b785f90ad2 0x11e4283484788be 0x3ac07687ba9093) (w 0x181e42086069097 0x141c3dbc7b7093d 0x21362f7860c9083 0xd8a427c7df0b71)) (q (w 0xf541b1485187b2 0xd341b448538696 0x215e0a6811490ab 0x147c27e84e30ec5) (w 0x9843aa881690b3 0x96413181ac90b7 0x7d40bb820884b3 0xc5c2494263833e))))) (q (q (q (q (w 0x217622384e0862f 0x170c24e85ef0bad 0x9cc1e387ba90bf 0xc1c177846704da) (w 0x127c24e85090a0e 0x18242f785d30c1a 0x5fc20985bf0b86 0x103a177c47909c6)) (q (w 0x10c07245bf90be 0x11e422f85be8c13 0x9c10645bf87fa 0x12ea42fc0ab01ce) (w 0x12a410d4861879a 0x176c306857b0a1e 0x143e2e185c50bde 0x27412783ab0f8d))) (q (q (w 0x12b42be821a8f8f 0x143c309840f0b0e 0x9d405f83cd10c2 0xd6c40484fe8a1f) (w 0x16e62f785b88afb 0x5ac27f884f0809 0x21342e1480988d6 0x21062718840909b)) (q (w 0x10422e2c5db0b89 0x944404486382fe 0x2196031853e9013 0x1e22425c0711095) (w 0x1f9a433c24f0756 0x3ac074806f00e2 0x1be095811b023a 0x1282038c45f09f5)))) (q (q (q (w 0x15bc3e3454f8a9e 0x176c2dd47c78b36 0x39401280e08b77 0x17ec196854e8bb7) (w 0x38405187688a9f 0x17b22fdc15101ca 0x9c10345ed8fbe 0x89c3264025804a)) (q (w 0x1ce23efc52b044a 0x1240c2486988be 0x89c3b04185839a 0x12820e6c52b0a4a) (w 0x1c72260c4f90982 0x21a4260486b86e2 0x18ac334832d0756 0x54c07085fb0152))) (q (q (w 0x138c296875b0dea 0xfe2434c51f0ec6 0x1e1c430486d8772 0xeac341871d09f2) (w 0x19a4055878b069e 0x138c37a87d701ce 0x218412187f090df 0x5dc38e8683040e)) (q (w 0x18c06280c30fe3 0x36427186f504fe 0x18ac2a784fa84ff 0x153e012805f0486) (w 0x153c3c5834f0fe1 0x138c37a827f0e16 0x9fe06c873908be 0x6dc3c582810519))))))) (q (q (q (q (q (q (w 0x67c12e8207004a 0x21bc06c827f033a 0x54c10e873908be 0x1d8c296875b0dea) (w 0x1c2a06cc51f0a56 0x3943c1805d10d2 0x54c10e80d901c2 0x1ce206cc52b0dea)) (q (w 0x1d6c06c827f886e 0x366113852d0a56 0x10821a7c86b0e15 0x9d43c4454f89b6) (w 0x14e629c80028f07 0x13023c5c3d506c9 0x3640e644c189c6 0x10f421c873681b3))) (q (q (w 0x1fc60f0862a839b 0x1fc2287c4790a1d 0x17ee37a875b0bf6 0xd3a3f8c0bf0d01) (w 0x21bc3b48065018a 0x18ac37a873908be 0x1d6c2fd876303c2 0x1494296851f0ec2)) (q (w 0x3640a9821d0a56 0x20e03a808281b3 0x13f206cc22701b1 0xff420745fb8756) (w 0x6e60dc820c8deb 0x1da631681e10eb9 0x21a619d844505a1 0x21ae38481e10c41)))) (q (q (q (w 0x170a06cc0d90fbd 0x14ac35945c38bde 0x99a06cc0d9044e 0x10820d2c19d034a) (w 0xcb4420426788ee 0x161c2a845ef83c2 0x87c11386d08aa3 0x36606c852b0fbf)) (q (w 0x1932437c4e30a11 0x21a2438c22d0456 0x10f438448738576 0x6ec0bb48758882) (w 0x5840c241bb8056 0x6ee0af81ba830b 0xb020c3c161030d 0xa5c15542c18532))) (q (q (w 0xaa614b82a88557 0x11d2249c45b0925 0x1164239447588b2 0x5de0af817688e7) (w 0x1dba18bc45b062d 0x1144238476f8152 0x11be228846e88e3 0xac2236c45108d9)) (q (w 0x114c24442b18522 0xffe22a83fe8913 0x1f5a3b6c2210ed9 0x134c42e47d7845e) (w 0x6a60d4826290bb 0x2162131c4250b7d 0x10bc17745bf8a56 0x1de60ab877885df))))) (q (q (q (q (w 0xa29bc5370005 0x157c0cd40038a6a 0x66e2b1819a8a6b 0xb5211ec57f0479) (w 0x164416a455f8b1e 0x15fe2ca82d48ac7 0xffa16ac59705a9 0x16cc1ff458f8b5e)) (q (w 0xffe2d883fe8b23 0x12c22cac5e10961 0x178c25845978bca 0x8f62fe823c8963) (w 0x151a2cac5fd0b29 0x17d429a45478b0e 0x157e2fa855e8a6b 0x162a2b1c5f70ac5))) (q (q (w 0x179c2c745878bce 0xe2e880028b17 0x154a0cdc5d10335 0x16842c645538b42) (w 0x14de2d085368b1b 0x5a2bfc5a10afd 0xb7c00b458f8dda 0xa6e14d801685bf)) (q (w 0x5a14bc297002d 0xa6400b45a18d1e 0xa7614e80168533 0x5a16cc2d9002d) (w 0x1b9400b42e585ca 0x16c636c80168b5f 0x5a2d9c6f9002d 0x1bc400b45d18dfa)))) (q (q (q (w 0x178e36e80168bc3 0x5a2f2c6e9002d 0x1b8400b45e78c76 0x17de35f80168beb) (w 0x5a2fec61f002d 0x5417440178cb6 0x187e34882e8802b 0xba2005c00b05d1)) (q (w 0x1aac30f40118022 0x163e355858e85d3 0xa722d0c1550b41 0x5742c8429d82ca) (w 0xffe0ae83fe8b23 0x16ba2c5c15d0b15 0x1a542d845af8d42 0x16ce35b85b28b63))) (q (q (w 0x17822e8c6bb0ba1 0x1a642f145e18d5e 0x179635285e48bc7 0x17d22f3c6350bcd) (w 0x1a2c2fb45f58d3a 0x17f630d85fc8bef 0x211200bc657002d 0x5bc204461b82de)) (q (w 0x18ee02e88728c3f 0x196e22084390e05 0x2c00880150f85 0x210c0fe468f8ea2) (w 0x18142ff85430b72 0x5bc21b845f09f6 0x184c40682148d23 0x1c408184f88d43)))))) (q (q (q (q (q (w 0x182c2a887770236 0xf3413a88610c26 0x7fa081c45f09c6 0x88c0f684df0f7e) (w 0x6c417987ba8d7f 0x1b66202840708a2 0x1b7636784790d91 0x1b8621384350e85)) (q (w 0x1cc08d884b0239 0x156425046e5823a 0x15bc2dd84048ab3 0x1a440fe86e9894e) (w 0x12a422f816f086e 0x2cc1b446918d22 0xbe01782088ddb 0x4520d4c1a903ea))) (q (q (w 0x13e2378c2070376 0x16dc3bb8405094e 0xd241a387e48df3 0x7d40d4820a8dfb) (w 0x7940f181ac8353 0x1efe05a853083cb 0xff423c817f081d 0x210e1df87d28fcb)) (q (w 0x2116190832505a9 0xda2230c4610935 0x5fc37a484b898a 0xf8c1a587f890b3) (w 0x172c23847f989de 0x7cc10a48738afe 0x156c2f840b5816a 0x9fe21e827e90ef)))) (q (q (q (w 0x5da43cc3e10d1d 0xf1428641b7836e 0xf8c347487b84ea 0x12a4109487d87ce) (w 0x1a403080848953 0x20e02d808280d3 0x21fe1fe84790819 0x1a7a137c26f0a15)) (q (w 0x22060ab815d080a 0x199205cc0b90f7d 0x8523dfc65d056e 0x33c3d64883816e) (w 0x20343c2877c910b 0x100a443c5ad0b46 0x1b8c37b888988be 0x94a445c28f052a))) (q (q (w 0x8ec29a82538b02 0x117c1d086f88477 0x22361d084f88b03 0x8dc13b819b0b09) (w 0x13e422b823a84ef 0xf9c1b2423b8a02 0x223e27384fc8b0b 0x20c3e148918492)) (q (w 0x71c284408380d2 0x17242374893838a 0x224a2afc4510abe 0x12a60e281c30952) (w 0x225626d82b706c5 0x1012237c1b108dd 0x714109489788aa 0x5640ab81929133))))) (q (q (q (q (w 0x227601d84109137 0x70e0e381c30de9 0x22720e3c5bb0be1 0xff4201489d8072) (w 0x115c2298506913f 0x111415b84169143 0x114444b48a38916 0x11ac0d784fa912f)) (q (w 0x229e0198296914b 0x16ba00fc01f0325 0x22a600580150022 0x216a43bc877032d) (w 0x229a42dc2610d6e 0xef41b248a782be 0x22b605988ab855a 0x101a457c4eb0a11))) (q (q (w 0x17142f848b187f6 0x22d600a82989167 0x172e2bf85cb08d9 0x5400580110bc5) (w 0x4e404148b78e32 0xed41d8868e8107 0x101c40c81929173 0x104245dc3fd02fe)) (q (w 0xff421488590616 0xadc16848bd82fe 0xcdc34748bf888a 0xf143b248c18666) (w 0x20342e348c38d0a 0xf0c1df857e918b 0xf0c1df8592918f 0x14ce29985548b27)))) (q (q (q (w 0x57444d8819080d 0x10fc40a48c982ae 0x58c0af8208902b 0x23361d087469197) (w 0x232a467c25f040d 0x22d232bc65704be 0x178245ac2b30572 0x23463a680150022)) (q (w 0x234e25085a707e9 0xb3a46ac2b706c9 0x201246bc2f70556 0x236620e841703a2) (w 0x236e16880290595 0x82a46ec2ab0595 0xce4166402f805e 0x1272030c061054e))) (q (q (w 0x176420286f50312 0x237e1a6829a854f 0xfd2470c2ab0599 0x138c28348e3863e) (w 0xf601e82b091cb 0x105a473c3e106c5 0x228a474c48b088a 0x23407f48a389b2)) (q (w 0xeec16d83b6811b 0x11e4271878c876f 0x11e4271883c8777 0x40e05f8102907b) (w 0x23ae03180ab01cd 0x15f625384ab0af9 0xb022cec59d06b5 0x99c28648ed808a)))))))) (q (q (q (q (q (q (q (w 0x14f629e860a91df 0xa6a478c05f01cd 0xc5416048f380ba 0x13541a6836906ce) (w 0x23de06380e491eb 0x143247cc0590276 0x32c07248fb88f2 0x10407348fd80b2)) (q (w 0xa2410348ff81c2 0xa6014803301ce 0x6e610681b902ed 0x105620b84150831) (w 0x1422444c3fd1111 0x10942024901909a 0x1dcc2f4490387fa 0x82c0fb88a6920b))) (q (q (w 0xdbc36f48a7840e 0x137c0e38402920f 0xa5414784351213 0xad420b428f88be) (w 0x1b603681069217 0x41e1ec833107f1 0x7fa486c5250ded 0x97c07e490f813a)) (q (w 0xdec36f40fd8482 0x244626d83688483 0x1eaa489c13d01c1 0xa4443147ab89b6) (w 0x236c46e4291852a 0x1b9e22386e691bb 0x29c08a802301bd 0xbe118802e8047)))) (q (q (q (w 0xda248ac5430b79 0x1f8a48bc367062a 0x8c4105413b8276 0x18e61be86389233) (w 0x7b405b82210429 0xbe267802e816f 0x236a36bc3790dad 0x51c070491b8846)) (q (w 0x14ac379491d846a 0x24860f68594923f 0xa4205bc275016d 0x1124377888b0fa2) (w 0x222e0cf81768523 0x105c0c1831b0925 0xd2c0084183883a 0xbdc1b483650622))) (q (q (w 0x10c02484d505a2 0x249602483689247 0x1dae201876b0935 0xa4248cc4cf1231) (w 0xa2c07142918846 0x9e4146428b81be 0x22161ee888484f3 0x2c2493c1ed03fd)) (q (w 0x24a607280df045e 0x23a495c33507f1 0x31405181f7069a 0x24b62f484de811f) (w 0x2432497c3df07f1 0x14b43778227051e 0x18c166428f8dc6 0xa3e147891e921b))))) (q (q (q (q (w 0x241a148c2910dcd 0xd343d546e7851e 0x2364491841c920f 0x236622382b709aa) (w 0x1b8a48fc0b30429 0xe842ef85f9106a 0x148437d86f709c6 0xa5414981ed0a36)) (q (w 0xa42149c28f0dbe 0x1b7c31c883b0a42 0x1b9c36d84d5051e 0x1b7c36b82930d7a) (w 0x8c42704291851e 0x1bba31cc4cf0527 0xb32148c2910a52 0x32c1b2805d0622))) (q (q (w 0x1b8e05982168daf 0xa44379828f0481 0xa3e1a583668483 0xc5a148c05d01c9) (w 0x12e43d546e78a36 0x1bde16d83ec8ddf 0xd941b382bf11bd 0x72c24946fb89b6)) (q (w 0x122c26b841e91bf 0x9b413987ba8917 0x4400a85e69247 0x42498c6490016) (w 0x6b2499c331066a 0x2c468423f847e 0xd2c47348d18e9a 0x93427e48e789b2)))) (q (q (q (w 0x5641578410926b 0x213c27c493782ba 0x24e634f845f1102 0x22ce26f88b3081d) (w 0x24ee05180ab0b41 0x129249ec6f90bd5 0x10e434f44a58676 0x1a4c22486ac927f)) (q (w 0x564207893708f2 0x83249bc42302ba 0x241426f49418996 0x25161bd869a9287) (w 0x1a6c290837b0d61 0xe8449c49478a4a 0x252e2bc85089293 0x146c35c84e31291))) (q (q (w 0x108c4a4c9470d6a 0x8c429486ad09c2 0x1a6a4a6c4d5099e 0x16524a6c94d0a56) (w 0x253e0ae815b068a 0x1f3c49b851b0d71 0x1a7c22f84050b6a 0x111c22486a30d5a)) (q (w 0x251c35a815d02ae 0x24de211894d0d2e 0x1a6c4a683770d2d 0x24de49b86930a56) (w 0x253627183c10a0d 0x252629589490d35 0x1a8a31cc9370c71 0x252431c84d3085e)))))) (q (q (q (q (q (w 0x18e429486ac8c73 0x3740a786188c73 0x226c059804f00aa 0x564406855d042e) (w 0x1ac4113822f02b6 0x17cc26f40558c72 0x24ec49f822700aa 0x1ac415b82bf0d26)) (q (w 0x89c26f40558c72 0x18e435884410c33 0x20343768216926f 0x56411389370be6) (w 0x136c31c86b102b6 0x54c4a2405580aa 0x32c06285a111d6 0x1ac402a86930f56))) (q (q (w 0x4202ac22f0c72 0x1741b282f70636 0x205c105893b0196 0x55420b841d03a2) (w 0x12e411784db0d52 0x1541a584c90996 0x24f426f4155856e 0x1a7c11385a188be)) (q (w 0x55421184450d5a 0xeac31c86b102ae 0x12e4265876f0caa 0x1564a386b500aa) (w 0x1ac402a837f0d25 0xe2431940558c72 0x55631c86b100aa 0x117c26f81c71101)))) (q (q (q (w 0x251c35a869f086a 0x8a435686390d62 0x18e435880550c66 0xa7c02788c8838f) (w 0x1a6c19d82cb10d2 0x111434f837d0872 0x55434982b7038e 0x1ac402a86330452)) (q (w 0xdcc35840558c72 0x15602a86970c72 0x1ac20aac13d04f1 0x109c26f41c78706) (w 0x1ac402a86a30d3e 0x18e435882270c72 0x13941a3859484f3 0xa8415885890ac6))) (q (q (w 0x1a34000815b06ba 0x101c44084690d4e 0x1ad40ab85eb0b6e 0x1044207830b128e) (w 0x57413c85e90f9e 0x154351869f084e 0x60ac86390d62 0x138c272856d0911)) (q (w 0x11a4353868d0332 0x17ac2db888108be 0x103c18589470d6a 0x9e42f487cf0822) (w 0x1a8c34f842702ba 0x56431c86b100aa 0x17ac0008697129e 0x10f426f400184f2))))) (q (q (q (q (w 0xc040df847480ab 0x150c2e3415d822a 0x138c21b89388333 0x146c1d0869f0d72) (w 0x148429586b50d36 0x241a0dfc5290d5a 0x13c0c94279818a 0x56c0ac86e28603)) (q (w 0x18cc0df81c682b3 0x20340ac828a838f 0x2442ae889b009e 0x137c2f985430402) (w 0x56c0df86b1045a 0x71c0ab80010d12 0x60df86b1127e 0x162a0abc29507fd))) (q (q (w 0xa542c84159852a 0x6fe21386f482b7 0x1f920e3c4d30829 0x109443f4295885e) (w 0xe2600688f48617 0xa21ffc45110e5 0x10a445d40298062 0xfac17083ee882b)) (q (w 0x106c25f841e85c3 0xfbe214885887d7 0x1cca014c22f0051 0x215220dc4310872) (w 0xff43fe441f8112 0x21c44e87e688eb 0x8040fe81c5046e 0x150c3fd82170322)))) (q (q (q (w 0x5fc0f6880d0aba 0x6bc0fe44898002 0x15742a184890322 0x642244c17f03da) (w 0x10a40e181c90a66 0x14da0e1c3ef02fe 0x85c010889d010e 0x16dc3b98201080e)) (q (w 0x7b42ab85550f82 0x10a40b783fd0482 0x802010c00102fe 0x7b42a184890036) (w 0xd242cb40878482 0x1264237853709ca 0x101436c801d05e6 0xdc04385bd080e))) (q (q (w 0x172401081930322 0x22f412085650a6a 0xff40bf84290822 0x114c0b781ed0386) (w 0x165a010c00107de 0xbcc2af84e70dfa 0xd1c2cb41c38002 0x6c401081c309da)) (q (w 0x16f420384050932 0x114c45e8241010e 0x64c01b819107de 0xff40bf84290822) (w 0x80448a8406806f 0x726408840e8387 0x1f12208c7351151 0xc561b48367062a))))))) (q (q (q (q (q (q (w 0xf4e2b1859f07a5 0x23c2237c4790939 0x28c07044898156 0x4cc3294499818a) (w 0x4bc30a41338c2e 0x1882099c133025a 0xca4197870703ca 0xcbc1958708897f)) (q (w 0x13b62db861a8657 0x1be430d83590c3d 0x17cc2f585430b6e 0x8b421c845f00aa) (w 0x6c41ff453382de 0x8fa1ffc49b093e 0x43c08881d3037a 0x302087c1250f66))) (q (q (w 0x6f610a82130072 0x106020804506c9 0x12ec022c79509bd 0x143211fc22303a7) (w 0x118c3dd455f8f6e 0x4203840505e6 0x136c15b885285e7 0x1402d88e08adb)) (q (w 0xf1c1e587ba8b17 0x403743c78002 0xbbe00082ee80df 0x14e2001c0010005) (w 0x429843cb8002 0x14de00085368a63 0x1b9229cc0010ac9 0x42b345658002)))) (q (q (q (w 0x158600085608acf 0x66a29ac0010a69 0x411d419b8002 0x164600087ba8477) (w 0x2e213bc00104ed 0x449140b98002 0x28405387c28003 0x171e29b85388b3f)) (q (w 0x5400580110be9 0xf2c16a46158e52 0x18861b9863e8c37 0x1fea319c36f0c81) (w 0x60424282731296 0x19560b782008c73 0x10406f468983da 0xb041b2468d8196))) (q (q (w 0x8bc47546938df6 0x1a6e183849a8d2f 0x17a43c2847f0a0e 0x20ba34fc5f10bb2) (w 0x1ddc3e083ab013a 0xdcc1bf86fe8d47 0x1aa61bd86148d4f 0x105a356c16f0e69)) (q (w 0x117422d84190096 0x1ad61b987188d63 0x226072808901cd 0x87c0bf84cd0401) (w 0x1fea266c16f03da 0x138c3bd46b982fe 0x13b63e084ec8db3 0x22407280cb0b1d))))) (q (q (q (q (w 0x1b8e23385908113 0x146c3a8851f0d51 0x1b9617382e305ba 0x652376c0c501c1) (w 0xc2a37ec22702fe 0x112c168877b855a 0x1c1c0f3833d0e9a 0x13c02980570c4e)) (q (w 0x1b943ac87350816 0x79e21486fc80af 0x10a402b87cf1259 0x15e06c873509ba) (w 0x24405584cd0d99 0x19240a980e70112 0x10a40ed804f00ae 0x17c426f40578e6a))) (q (q (w 0x15c0f384cd8ab6 0x76c1bd872901b2 0xb8c17388b70852 0x64202bc73505ba) (w 0x1b340bf816f099a 0x8741c18649045e 0x1cd421481db00ae 0x9b40da802080af)) (q (w 0x1f040f686b903fa 0x10142aa87cf0ee6 0xff40b785570b6e 0x98c3aa41e78852) (w 0x5fc29485210e9a 0x1b943ac873503b6 0xdcc02b87510aab 0x64202bc5550ea2)))) (q (q (q (w 0x111c383455583ce 0x14ac30a81c7070a 0xb9c17182dd08b6 0xe0c3a8438588ba) (w 0xe1602b8741070a 0x12fc372c52b0e51 0x76c2ae85dd0942 0x117c21181ab0d56)) (q (w 0x1d0420884430e9a 0xb8c16e82e700ae 0xb9c1c28930897f 0x6521c2c2dd05c6) (w 0x11140f4419580a6 0x177627184f883d3 0x3823cac0d90e51 0x1b943a847b38186))) (q (q (w 0x1eee1b9836f0f6f 0xde43db47c58e32 0x1f1415b870706fe 0x3923dbc0570e82) (w 0x10840f48049029e 0x69c22d81a10d62 0x1edc02b874108ba 0x17ea358c38500ba)) (q (w 0x1f16121885b09c6 0x1d42024c0490c11 0x182626984db0d6a 0x7a40a984890b1d) (w 0x1c1c39482790d62 0xdcc1bf837b0e32 0x182420b81a70342 0x15c3a087b708b6)))))) (q (q (q (q (q (w 0xe161c2822f08ba 0x111c38383790dc9 0x182420b83850ea2 0x15c3a087b708b6) (w 0x1e543ff438588ba 0x1cd43a68379097e 0x148422187070eaa 0x10840bc81db088e)) (q (w 0x1edc22d8609082e 0x1b3422e80570e82 0x162c4024385870a 0x1c1c39481e9067a) (w 0xe143a8837f06f6 0x1edc3048421082e 0x116c0d080570e82 0x15e22e82dd034e))) (q (q (w 0x37c05380a10531 0x208c10941a1828a 0x17cc2f4880d0f0a 0x6cc0da840483d3) (w 0x37606480dc870b 0x10a40bf816f0aa9 0xb4603282d08887 0x13e225fc2a108e9)) (q (w 0xd922aac4e50736 0x130c104458b8192 0x12c49246098966 0x11f623e85908097) (w 0x5bc48187d10041 0x117c348824d048e 0x1f3c3bd82d08043 0xcbc2fc87070c4e)))) (q (q (q (w 0x1e3427c831f0652 0x1cd422f84250742 0x14843aa84e30c92 0x1ca40e3874108f2) (w 0x1d3422e845b0a56 0xdf428d87590a52 0x1c1a168c52b0e52 0x1176168844706f2)) (q (w 0x12242c780590111 0x1302044c14f0932 0x103a313c1e10742 0x16dc2e189030312) (w 0x1ac641e860b0c1a 0x18043e785b9054d 0xa9e1fe85f90bfe 0x138c1688423111a))) (q (q (w 0x14a43a6847908be 0x11743a0851b0eb2 0xb4637285210eaa 0x14e413488c70b9d) (w 0x11761218247051a 0x1bea168c2d10e69 0x4fe09f80c90bb6 0x7f2300c05901c9)) (q (w 0x11c16046b582de 0x2e605c8560808f 0x141a0f7c1ef03f9 0x1722283c3c30906) (w 0xa9420345c98a6a 0xcf41fc417182e2 0x1d441c186488dcb 0x5f4298464985a2))))) (q (q (q (q (w 0xe3427c47358ac2 0x91c27d438d89ca 0x138c42444fb89ce 0x1dee02282108e83) (w 0x1e5624f81b10935 0x19fa3dbc5250ea9 0x1f461de83dd0976 0x3942ed80410b1d)) (q (w 0xcfc43647e58c92 0xa3434b852d04be 0x32406582810b1e 0x22424c87d10fca) (w 0x54c11787bb0e32 0x13cc26f85e90f0a 0xb740d581a70f6e 0x192402b82e705c6))) (q (q (w 0x22616887510a0a 0x13c29c84a9032d 0x25404f80df0a6e 0x1bac227809103f6) (w 0x17cc2ae880d0c92 0x1d4426f85e90f0a 0x9d433f41a785a2 0x192405980c9042a)) (q (w 0xcfc02f86928357 0x1a3429680df058e 0x1afc1cb809107f2 0xb8c16e86ab09fa) (w 0xd940a982d10ea2 0x5f418042dd8c92 0x2440fd81a701be 0x137c2f9855d0c92)))) (q (q (q (w 0x1ab43d482d10ea2 0x20340f681ab0a86 0x22436684df0be6 0x93412382d10ea2) (w 0x1c643e881ab05ba 0x1ddc3c281ed0f76 0x17cc2f585e9101a 0x14943aa84e309be)) (q (w 0x192404486cd02a6 0x36416887510e52 0x147c3ac40898e52 0x1c1a044c7290112) (w 0x10f4220874d094a 0x1d4402b845908b6 0x224211872905a2 0x226253840e80af))) (q (q (w 0x1d420d3c4791092 0x15e02b82d106f6 0x64a0d5c9430429 0x21e0b783fd010e) (w 0x65a0fdc09f0a61 0x66c2c1405380a6 0xcec165419b84aa 0x1742d94255888a)) (q (w 0x2a412f86f085a3 0x19ac16ec147045e 0x7e00d801e85c7 0xb9e22b84550bbd) (w 0x9ba227c4450915 0x5a43bc426f89d6 0x8dc285445783da 0x6bc0c8445989d6))))))))) (q (q (q (q (q (q (q (q (w 0x55e2bf815688b7 0x122e0ef81dd0ac1 0x81a0f7c24703dd 0x5fc20944a5845e) (w 0x9ee02b827a8827 0x205a0d6c0570359 0x15c12c44a980ae 0x2e02b800a84b3)) (q (w 0x420f2c05703c9 0x15c00a401180ae 0x14c602b88b4802b 0x24ca2bfc05711b1) (w 0x15c087458380ae 0x15e02b8154821f 0x5560a381530cc1 0x190436282dd0cc1))) (q (q (w 0x94e29a82528b1f 0x42c8826b07a5 0x14d628e872a87a7 0x4f43d746498a3e) (w 0x1a4e1fe84048cff 0x101a355c4b30f61 0x27431b46ad87fa 0x1022366c8070c5e)) (q (w 0x29c2fa46eb88be 0x28407046f18142 0x5400880168e0f 0x3bc08740178016) (w 0x186e193861a821f 0x1422087c0c3021d 0x4c08747198902 0x1ca6240849c821f)))) (q (q (q (w 0x171e04a809f0b8d 0x25e33480970c99 0x1f0a2d3c5a7093d 0x1a3a063c0c3018e) (w 0xf7c347474d875e 0x1d46409883487bf 0x1b8a394c8930e51 0xecc00a46e388ca)) (q (w 0x129c1794755875e 0x1d361d9874c85e7 0x164237ac9010de9 0x11b23acc3a90736) (w 0x9d443345c98b92 0x14ac391477982aa 0x8dc0d9819a8f5f 0x1ec63e78036846f))) (q (q (w 0x8040e18569054a 0x7b40b783fd03ce 0x5b422b47b7843e 0x16d42ae87b088af) (w 0xff40b784050b7a 0x5fc10d47b183da 0x1f4624683ea8f77 0xbca3f2c4570401)) (q (w 0x1434285848108fe 0x10ec39c42f384de 0x1ff621f875a8fcf 0x1c8a3ffc05d0f85) (w 0x10d439148078872 0x5c401b48118e56 0x15ec2db855b0b8a 0x7b40b783fd0aee))))) (q (q (q (q (w 0x1f3c3c281a69027 0x1cdc2158732902f 0x1f4615a87d09047 0x1ffa417c223124d) (w 0x123448547ff80c6 0x214e40986b8907b 0x140a349c4290d25 0x1eda277c4ef0762)) (q (w 0x175424e47b78852 0x2284303889690ab 0x1ae42bc88fa8c0f 0x11ee23d847c8af3) (w 0x207a23ec16903f9 0x11143e8481f814e 0x11d621484748fa3 0x20f242cc1510dc9))) (q (q (w 0x10ac237483d888a 0x1bf621886fc88df 0x110a25fc43b097d 0x87c0104443843e) (w 0x79e10f81e68043 0x1b8a09fc3dd027d 0x87c40946e388a2 0x11ee229847a9027)) (q (w 0xda3d8c4290f61 0x10bc153403782de 0x4ae0958564854f 0x1ae222bc21f08ad) (w 0x93c3514565843e 0x43e050810e8d47 0xda35cc4291025 0x87c2bc4037843e)))) (q (q (q (w 0x10fc21987428af3 0x204e1348564887f 0x156e3e7855b006d 0x170410b835f0825) (w 0x104a1afc17f0aee 0xf5c1ef45c18f9e 0xcd4198800a87bf 0x21a6079812490cf)) (q (w 0x14841b785250e59 0x18ce1ba863290db 0x21ce1b783710e01 0x6a243fc36f0e59) (w 0x198a0d4c4d104b6 0x10c4392425b813a 0x224e198892e9103 0x21b2370c6e11045))) (q (q (w 0x13b442a482386e6 0x10e42764855886e 0x914125853889db 0x1c2421b87028497) (w 0x3d400a4815902a 0x9cc0bd87fa81eb 0x1d603a80809137 0x92c049809b0a6d)) (q (w 0x24e0f686b48103 0xa0204dc2350ca1 0x1952125c19d033e 0x16f42ae8543003e) (w 0x10a40b787b10d26 0xa6a140c17f03da 0x10bc38247b185d2 0x21a21fc43f0e12)))))) (q (q (q (q (q (w 0x225c043c55d02fe 0x6240df489d82de 0x11bc23c81898d26 0x17a43e785eb0b6e) (w 0x205a0dfc5f10bb2 0x232c345446f82fe 0x7a60f484de8d27 0x2a40bc0910ca9)) (q (w 0x1b92450c333066e 0x784029414b8296 0xbce3e982f280a7 0x1b96275826d0a15) (w 0x22ca2f6c5ed09bd 0x114e22a84530862 0xa5a22ac4b906c5 0x111c20b47d391b6))) (q (q (w 0x1cd60bd87349153 0x1272075c0eb0479 0x1bd211ec45f086e 0x13fa0c0c2730302) (w 0x2741d581ff0f42 0x10dc20444ff849e 0xe0c1bf863c8deb 0x21b6436871c9167)) (q (w 0x1c2a44fc5b7113d 0x22ee1c188b58702 0xd8c45ec4c90841 0x1edc39c48c989b6) (w 0x137c48287fa9197 0x5bc20a48d982fe 0x1156259845491c3 0x342478c4771191)))) (q (q (q (w 0xe0c2f340d187ba 0x1d8c1c1865091eb 0x212e25e884a920f 0xd941b4839107d9) (w 0x1d0423c86b087db 0x1b02358c45f07fa 0x11f2485c61d00ca 0xe6416a447d849a)) (q (w 0x130c26583628733 0xa6414d83629247 0x249e3e584de924b 0x11c62b385cd08e1) (w 0x1302230c32508c1 0x59420e492f874e 0x1a6426d82b702c2 0xb2c02587d29263))) (q (q (w 0x12e15b84db04f2 0x1582174c3af05d1 0x153a3e9c2b10b0e 0xba22a7c16502c2) (w 0x11428442e98766 0x1e6c1e8493389c6 0x153e15b854e87a3 0x7ea3cdc3b31255)) (q (w 0x42c05841fb812a 0x1e4160813b10b2 0x49c09283650632 0x3c004801307ba) (w 0xdec34e40798346 0x102c40980788163 0xd7400487db03f2 0x20343378635027a))))) (q (q (q (q (w 0x10c426f40798be6 0xdec34e822300f2 0x88c21888d880f3 0xb0203cc07904ea) (w 0x147c0584125861e 0x4c03c82c18ba2 0x1a6203cc00f0012 0xc0203cc07906e6)) (q (w 0x39421481e702de 0x2400987d90b5e 0x1a62180c17f001e 0x19bc09e830106de) (w 0x5fc10f81ed1002 0x8d435d852b0d3a 0x148435b43018c6a 0x1e4359851b0602))) (q (q (w 0xc0621486b080f3 0x1782187c37f0b61 0x1b6434e866f8a5a 0xdcc3ed82750eea) (w 0x4c00780090c6a 0x18343e586188d33 0x1bf40f0866e8fb3 0x137c2fe85f30aba)) (q (w 0x39406c804f00ca 0x24117843102a6 0x2c431a800f0026 0x1a2c21887d90d32) (w 0x4c0078009061e 0x2403c86b70582 0x1a4a058c00f0026 0xb06345826109a2)))) (q (q (q (w 0x17e43e782950b5d 0x146c35786bb0f8a 0x133c32b86930a52 0x8bc16080b10d66) (w 0x2400980790d16 0x1e631a81a3001e 0x1f0a058c24f0d21 0x9b445745fd86e6)) (q (w 0x19be111877e8caf 0x134c20e86e70831 0x58403c86a5088e 0x5961be81a302ca) (w 0x12540b2837b0f85 0x1a5400780090026 0xf4206416586f2 0x8bc160403d881e))) (q (q (w 0x156c2b742c18d16 0x64a207c1ed0ad2 0x14ac34e441983ce 0x9d42bc455b82ca) (w 0xb04057820e8af3 0x68c0af816310b6 0x2426884f303f2 0xe0c3e140af8026)) (q (w 0x4c007855b02c7 0x147c24942c18012 0x68c2a781070d27 0x1e4352863502a6) (w 0xee416b86928d33 0x1a542a7856d0d32 0xb0403c86a506fe 0x59434e81a3092a))))))) (q (q (q (q (q (q (w 0x4c007855b0f86 0x17f2057c0af0012 0x3c00980090ab6 0x68c05785e28347) (w 0x2be00780130012 0x18d411780a9119d 0x2be05782c102be 0x156c3e185330b5d)) (q (w 0x4c00480af0bee 0x1a7429286b7001e 0x9d40d540af82ca 0xf7411f867282bf) (w 0x3243e64165877a 0xb0626d85e48347 0xd8c1b480d10c29 0x1f6a068c0d3070e))) (q (q (w 0x1aa21c3c35d04ea 0x1f0c13a86730346 0xa6c14c836909aa 0x2bc16c82e505be) (w 0x20d42084387870e 0x23d22a7c7770a67 0x156e26a87c3070e 0x107420b81d10925)) (q (w 0x15fc1c085b083a3 0x3443e145fd853a 0xa6c16c82e50bfa 0xb7c2ad83870bce) (w 0x179a068c0af0532 0x23921c3c38706fa 0x16cc1b18785077a 0x1f0c26f85250bd2)))) (q (q (q (w 0x2bc14d82990a56 0x10bc06c84790ab6 0x1a3a068c0d10bca 0xe1c30a455b8a56) (w 0xb9416c82df01a2 0x10bc23740d1815e 0x171430981a6870f 0x16ca0d3c57b101a)) (q (w 0x14ca2fec2110a42 0x14842d984e30742 0x3442fe860b0eee 0xb6416f852b0c2a) (w 0x2492299c0af05ca 0x2bc26a8533077a 0x17f606c877a8a67 0x11542d783bd086a))) (q (q (w 0x14cc3e180d10532 0x10d42084635815e 0x11e411489328823 0x136c3b785e50bce) (w 0x17f41de83631246 0xeac00b86350822 0xb9416f829b0532 0x1f0c06880af05b2)) (q (w 0x24ca00bc5b30a66 0x10442f2847901b2 0xa64172836309b6 0x2bc14d82d905be) (w 0x16cc29987c301a2 0x8442a7860a8453 0xb9400b8229077a 0x34405782d905be))))) (q (q (q (q (w 0x1f0c35485b309c6 0xb9416f82d90a66 0x1f0c3548525015e 0xb9416f82d90a66) (w 0x7442f24017815e 0xa7424a84230856 0xb0405782df0532 0x14cc3e185050856)) (q (w 0x5c2b285f68453 0x8a426f85f3101a 0x1f0c06884db0bca 0x99c2f242c18a66) (w 0xdb41de88fb0a1a 0x1fec10a81790166 0x1e1400b85f703da 0x137c2f985e9101a))) (q (q (w 0x2bc14d8299053a 0x8a429987c301a2 0x8b42fb40d18582 0x14cc3e180d1002e) (w 0x5c28d85d0802f 0x17441ed86a881a3 0xb9416c82df002e 0xd8c06887c3015e)) (q (w 0xa6400b85d109b2 0x22da00bc0af0536 0xb6416f801706e6 0xb942ad80af05ca) (w 0x34605782d905be 0x8a619781e10941 0x185400b836f116d 0xb9416c82df01a2)))) (q (q (q (w 0xa8c23d4017815e 0x944394859081a3 0x1c41d6839d0492 0x117c27185dd0d3e) (w 0x17a43c285eb0eee 0x178a124c5f10bb2 0x5a133c0a30156 0x5414dc8d10016)) (q (w 0x1d214ec3350b06 0xad446e405b80b6 0x5fc4134075888e 0xad61f1828e8547) (w 0x136c20b831b06c5 0x136c15e88508583 0xb961fe81c285bf 0x1cd207fc38f01fd))) (q (q (w 0x21dc26f431b848e 0x43e09b810e866b 0xa3a172c16f05c9 0xadc12a436d87aa) (w 0xd06188834084ab 0xe3e29882b30015 0x74416b831300e9 0x1ac436440759152)) (q (w 0xb6c1d9806c83a3 0xb6e05380de80db 0x20d2189c90107dd 0xe7627184bb0f0e) (w 0x1d62208c2750ce1 0x3142fb441788fe 0xf141ce442b8196 0x14361be863688f7)))))) (q (q (q (q (q (w 0x2122298c5210da5 0x161c2b1859309d2 0x33449244e98b12 0x1fba066c6fb019e) (w 0x170c0e445338586 0x117c0df41c9901a 0x36429986c48a9f 0x156e1b786c28a67)) (q (w 0x189a2b1c6b10d8d 0x117c13e890b065e 0x1bbc42e4583886e 0x160c33883c503a2) (w 0x14a436784370a62 0xe720e8c6c10d8e 0x32433883c50742 0x1b3c29886c703a2))) (q (q (w 0x1b14286855b0a52 0x1b4410e853301b2 0xadc18586c883a3 0x1b74153430b855a) (w 0xc2c22a885d0d92 0x1b3c22f85f90f9e 0x1b52185c5310d8e 0x74636881d10a36)) (q (w 0x1cd2299c4370d8d 0x146c368455b83e2 0x143611a850c8b07 0x1fba0cac1e10329) (w 0x9cc1294587888e 0x1434368425384da 0x16261d085308a1b 0x142430981c90c19)))) (q (q (q (w 0xc2e18588288393 0xf0c37184f90776 0x9b435e83bd077e 0x14c427181c904e6) (w 0x5fc29885630d9e 0x164e29883a10d9e 0x164c36183c10ac5 0x1b4429881d10d9e)) (q (w 0x14a42c186d50a1a 0x14a436e41d18da2 0x1b54368840b03a2 0x12dc27041d18b06) (w 0x161c0e3c4d3038e 0x744364850d08ee 0x203c29841d18da2 0x182c3bb888c8ac7))) (q (q (w 0x14c42c186d509c6 0x1e322c3c6d10ac6 0x1b3c2c488350616 0x239436183bd0a52) (w 0x7442b18587129a 0x160c36a84e30d8e 0x74628686d10a62 0x74429485330d9d)) (q (w 0x13a401e41d18da2 0xc2e3e78785007b 0x1b440e8852b0d89 0x1b12274c37303a3) (w 0x14ce1bd850d8a3e 0x1b122b1c3730d85 0xf143cf458386f6 0x1354064828e8b0f))))) (q (q (q (q (w 0x164e19787e88b13 0x7a63ef817f03d1 0xb32206c2ad0819 0x18c47945f780ba) (w 0x14c41bd86d08bfb 0x1494362453189e6 0xb5c37b45318a62 0x18d61e6839c8c4f)) (q (w 0x1752338c2bf1221 0x1ee424d4693913e 0x11bc45584128d2b 0x6ce0d9840888df) (w 0x78c0f2825901e1 0x78e0ea849281e3 0x96621286930939 0x52400380a700d9))) (q (q (w 0x1974054863c80db 0x32413e449d8d82 0xda416488ec84fb 0xce402d42c9922e) (w 0xce600b85e080b7 0x1c2a057c0af0d5d 0x1b422f0c8750ffa 0x241410c45638ac6)) (q (w 0x212349c27509be 0x135441d408581e2 0x16261f1858881e3 0xa020a2c145103d) (w 0x8b42764281843e 0x1a6610f889a89db 0xb02238c45108e1 0x136c06642c1857a)))) (q (q (q (w 0xde0f68036819b 0xb92025c1610095 0x10a444e41618852 0x21e214808685cb) (w 0x1d2124c4350491 0x10c40f4407589a6 0xbce44b82f283d3 0x55e17381570b29)) (q (w 0x1c2173c3a70f11 0x40c399407189c6 0x10d627188348207 0x1bea0c8c8990321) (w 0x32c2fa4595877a 0x2ac25246a9818a 0x16e035805a8d5f 0x103c00e801b0385))) (q (q (w 0x5fc0f387f70326 0x6e0b783fd03da 0x1d1a00ec13710d1 0x167209bc73b0f6e) (w 0x18c16d459d8956 0x1ac61f8879285b7 0xbee16582fb11b9 0x1ade0bf84790391)) (q (w 0x1dc235dc5c5006d 0x17cc2f4880d0f9e 0x1b763cd838e8d83 0x1b9e07983af0729) (w 0x1bbe35883730ec1 0x1bde05580a30b65 0x1bbe377836f0e5d 0xb8a394c2a5081d)))))))) (q (q (q (q (q (q (q (w 0xb42171c3970746 0x5b41e542d180c6 0x1fdc04087a88797 0x3142d940818446) (w 0x12e44a0476f8196 0xe4e1c980fa8ee3 0xa42386c37f0e19 0x1c7c38682918196)) (q (w 0x1c323bfc22f0dde 0x1c7c073849905a2 0x8bc3bf86f70dde 0x1df613a877c8def) (w 0x1fb23bfc37b0e5d 0x1ac439780e505a2 0x1bdc3b082330932 0x1fb2168c6ef0e3e))) (q (q (w 0x1cbc168876f11d6 0x1bdc3b086b10466 0x6e2168c6ef0e3e 0x169c2c941b983ee) (w 0x1da43358479065e 0xb8c3d288c30c5a 0x146c09e814f028e 0x217422487470eba)) (q (w 0x8cc3c782d10fda 0x3c421186b10e5e 0x8ce377871f0ec2 0xb4411981530efd) (w 0x109c1fe89088467 0x42a581bc85a3 0x12bc1a3834905aa 0x6f626e81d08003)))) (q (q (q (w 0x1f7a171c14f0fd5 0x14c43694349837a 0x18dc1c181d08893 0x14c61cb85dc895f) (w 0xfe43bd83dd0821 0x554362850d0daa 0x10dc1cb83ab0742 0x13a436181d10692)) (q (w 0x1b52208c449095e 0x74420884350a66 0x152208c31f0892 0xd2420885ff0f96) (w 0x249c2eb441183a2 0x1540e844e9886e 0x1ddc21a86d48a67 0x1f2428683f9072e))) (q (q (w 0x14cc2f5837b0d8a 0x128418f8411077a 0x117c1a4843709d2 0x1046257844903a2) (w 0x51422c842b0b29 0x1c41cb87590486 0x1ddc3c286590476 0x17ac2f4869f0492)) (q (w 0x147c36a84e300aa 0xd2435e86cb0d16 0x77422486c908be 0x10440f0861d03be) (w 0x74426e8563095e 0x8ee0e88583086e 0x1b5428f83a10d89 0xd240e880550a9e))))) (q (q (q (q (w 0x8f2208c4490476 0x3420c4c45f0312 0x104441a84e509ce 0x5ac3bb82d10d7a) (w 0x17640c4845f1206 0x16dc2f487cf0be2 0x7441a480550bd6 0x682068c4490476)) (q (w 0x5ae1b282b900ca 0x173416a846d0aa9 0x6f42c186d08313 0x34436741a18a5a) (w 0x37a068c6c70342 0x14c41fc41a18192 0x11a0dec31f092e 0x28c48c40478632))) (q (q (w 0x36426f41d183ee 0x1c5c12487128477 0x2a432f823b0db6 0x8f6296871b0477) (w 0x8ca11dc43d0475 0x1bfa11dc23b0a4a 0x10c422087150c76 0x1c6c2928233047a)) (q (w 0x28c05585e30476 0x8f606c80548477 0x5ec406855d0321 0x274127882e8323) (w 0xc6625480d085a3 0x172a130c26101a1 0x142418685910e32 0xf9443c430d8422)))) (q (q (q (w 0x10463c288e48693 0x19c2215c45f0c3d 0x7cc2ad44418196 0x1126294875e83e7) (w 0x1c2222cc5290d01 0x11a422e446d8a52 0x6c31c81db0362 0x110c214817f0502)) (q (w 0x6c610f84e303da 0x12dc2bf836f0e35 0x51c0d8874310ba 0x5bc10f856b0cce) (w 0x7b43a58241046a 0x1d74271852b0e56 0x146c22485290a42 0x17447b41b188da))) (q (q (w 0x14a40d8873688bb 0x117406183388363 0x8d405181b8892f 0x14ac39541b9899e) (w 0xa4438d82e70953 0x23ac29481b90672 0x6e613a823501a2 0xa4438d836f0951)) (q (w 0x23ac29481d10672 0x6e433342e7846a 0x344294824304be 0x6e622c80d105ce) (w 0x1d7428d844908ba 0x14a411a81b10a42 0x125c0dc42e788da 0xb9c19c80a301c2)))))) (q (q (q (q (q (w 0x1d7428d844911d6 0x8d40d880d10a42 0x13f20dcc46d0a52 0x138c120812b04a2) (w 0x161c1938275078a 0x1ddc3098551074e 0x218a173c7750c16 0x121444888090fa6)) (q (w 0x108c39b83ef07fa 0x1fc405e871b01e2 0xc8c3bb85c305ce 0x1dd42c3860b0c1a) (w 0x18a422c8667074e 0x53c09e81470e56 0x138c0dc812902a6 0x21743a185210eba))) (q (q (w 0x8d40d880d1099e 0x112423685290e96 0x1bbc38f41b18a36 0xb9e1ba871a8373) (w 0x192c295837d0e55 0x582224c1b10a52 0x5860f686550e52 0x24d222cc57309f1)) (q (w 0x165a236c47d0f42 0x1ad413b84f50322 0x27c10b840f017e 0x58435c885308d6) (w 0x5fc1fe84290502 0x9de0f6834502de 0x9da207c4b70afd 0xe0c3ad4277843e)))) (q (q (q (w 0x12a61eb86e688d7 0x1c6a235c44908d5 0xdec3ad44af86e6 0x17dc19c44e58892) (w 0x177a273c279056e 0x17419c40018002 0x19ba274c2db01be 0x13d605980c91056)) (q (w 0xa3e26c83e1051d 0x1f8227cc51f0e55 0xebc33382d1049e 0xeac3f0450d872e) (w 0xce2168c2d1049e 0x2cc14582db0142 0x1b840bf84df0d82 0x199a145c743055a))) (q (q (w 0xfe4163828b05a2 0x54c11183d50a1a 0x14943ae82b9056e 0xb1e27182d08517) (w 0xf7434086e1047d 0xb1c333879b077a 0x1d7c271828b071e 0x149415b875d09f2)) (q (w 0x12bc3958153015e 0x17a437084de8517 0x1d7c13a82150ee6 0x1e2c47386810166) (w 0xdcc38d81a30ada 0xb1e32581ed0446 0x17a4198891b09bd 0xce43b9806d0016))))) (q (q (q (q (w 0x88c06580c509ea 0x73411f43d58346 0x199c1ea8365077a 0x1d743af84e305a2) (w 0x149432481a30d02 0xa2c16383730e36 0x11ac272872b0c96 0x73638484490eb6)) (q (w 0x23ac24c82910671 0xb1e47f83388517 0x8bc0a9828b095d 0x5fc34943d581a2) (w 0x12be1c1864a88d7 0x12ba272c0270599 0x1d6c38481cd07aa 0x8bc14541cd8892))) (q (q (w 0x7341bd872a8517 0x236a0e6c4490eb6 0xc721eac445056e 0x177218ec2b307b2) (w 0x1c7c39084af8bda 0x13e61b9872089eb 0x24c2286c3730cbd 0x8cc3274531888a)) (q (w 0x5d60ba86ae8a67 0x124a2a5c8230e29 0x14a249c5290a36 0x2172029c1e10ab2) (w 0x33c338440f881e 0x155622f892e8a9f 0xc5e223831700e9 0x15661d983af0015)))) (q (q (q (w 0x16ec2b8859d1005 0x93c04e87c7040a 0x1942102c3ab02de 0xfaa2adc70f0702) (w 0x1cc21f5c48d057a 0x1c841b7848d8a56 0x1bac293875e8ac7 0x15bc1bc85bb0e62)) (q (w 0x206441645278542 0x39c3af804f0dd6 0x1cd404d8529028e 0x7bc0488095013e) (w 0x19b4293865508fa 0x5bc1c0855b040a 0x1d5c120843b0542 0x1cf410f81ed0e1e))) (q (q (w 0xde439845278f2e 0x26a2adc70f0a56 0x103c295873106fa 0x1baa04dc5630ab6) (w 0x156e0b78655122a 0x117c2db87770ea1 0xa601480d08ac7 0x177c10184010af9)) (q (w 0x13f430285f90a86 0x80e1d5809d049e 0x182c10d85750975 0x10d2200c2750aee) (w 0xa8422f8409109e 0x146c0b785270876 0x1ebc06887010e56 0x14a420780f10a56))))))) (q (q (q (q (q (q (w 0x62c10a4409846a 0x32433c82750802 0x129414480e10166 0x12ac1ad80910ee2) (w 0x100c0b380d1095a 0x16642dc86f50c3e 0x26c2bb84350bfe 0x117c269851b0ac6)) (q (w 0x8d439185290e56 0x103c39187010542 0x32c19c418b846a 0x108c295818a8957) (w 0xd542ad418b8812 0x10ec15081ed043e 0x1c8c380872b0b1e 0x62c1cb83ab0a56))) (q (q (w 0x62e11a840f0a52 0x14ec02881fb0915 0x11f40f78735105a 0x27c2de855d0a86) (w 0x117c2ad86f5012a 0x5bc15081ed0482 0x14ac32040518876 0x1420c5c18b0813)) (q (w 0x30c33c4051843e 0x1bc443085f5123a 0x554330878510ca 0x87c10188470576) (w 0x12dc068807503da 0x21cc223885d1076 0x134c28d809b09c6 0x117c0c58711068a)))) (q (q (q (w 0x8d439185290e56 0x1d63c9852b0c82 0x90410a81f30431 0x62e0be85c68187) (w 0x1bea0f9c8fd0671 0x7bc0c542038956 0x1a643fd865508fa 0x7b4120880d0a86)) (q (w 0x16ec179418b82de 0x904126831a8433 0x1bea0fec1fd0577 0x1c0a101c203018a) (w 0x181c0c5431b86f2 0x184c18d881502de 0x62e3ba83c504ea 0x4840d2810901c1))) (q (q (w 0x67409e80570192 0x4261bc867480af 0x237c0eb818b00ae 0x12e4160849303c6) (w 0x13840e380d1096e 0x148403a84d301e2 0x8d429480af081e 0x19fc14640578a0a)) (q (w 0x62e3488243049e 0x19fc30b81e10aa9 0xafc1f641a5829e 0x185c24487db0ce6) (w 0x97c329855503c2 0x3440d28499051a 0x1a0433a83290316 0x696282835d07e2))))) (q (q (q (q (w 0x3f419c803f0241 0x3242ed827d0932 0x18143fa40fd827a 0x3440f681ff0a86) (w 0x384121809101fa 0x4f42c480c9051a 0x14a420784d3034a 0x108c2718075046a)) (q (w 0x150c34440fd80ae 0x22f20d2c2110c26 0xafc2a780438086 0x69406884990672) (w 0x3841018091077a 0x4f4064827d0bb6 0x9a40f18109015e 0x8d4294840f09a6))) (q (q (w 0x4820d2c0750a0a 0x79403f801701ee 0xe84260881d11f2 0x4f42ed81db08be) (w 0x3de1bc844880ff 0x424064827d00fe 0x2bc20781a501fa 0x108c03a82350a52)) (q (w 0x3242c2405780ae 0x15c15e810900ff 0x15e11a840f00ea 0x3da07ec3a100e9) (w 0x15c1e280fd073a 0x103c03a831b00ea 0x941634057846a 0x1f5c054825f0932)))) (q (q (q (w 0x10c33840fd828e 0x12640728339057e 0x53c40e83f48087 0x1f6c02141218252) (w 0x4cc1fa404386ba 0x176c24480c9103a 0x239423b81210086 0x3242ed404381fa)) (q (w 0xef41018109027a 0x1e142d487750086 0x2bc21a85f90c06 0x3441d0831b01ee) (w 0x1d42698057043e 0x10e11a8529081e 0x26a02bc37900e9 0x103c3f680430a36))) (q (q (w 0x10e11a80750a42 0x10c084c5210371 0x4ce1b780748243 0x62a0d2c0430dfe) (w 0xe841b7871308f6 0x26c10f81cb03aa 0x12dc28d80d1062e 0x111c42e883b038e)) (q (w 0x1d42698449034a 0x15c11a85290086 0x27c15d40438242 0x117c22c4121812a) (w 0x190c068843702de 0x18f4207821d0462 0x26c27180570892 0x148432783a10a36)))))) (q (q (q (q (q (w 0x18fa0c5c0750086 0x1d41f8818b0c66 0x4842a240758086 0x1a4405981ed108e) (w 0x190c264836901a2 0x15fc15b821d0462 0x1d4099863f081e 0x112431e864709a6)) (q (w 0x146c04d84e300ae 0x10e02185210c9e 0x15e2ac87550531 0x1ec203ac86711b5) (w 0x111c14941338016 0x62e06884cf09a6 0xebc0d2c0110535 0x6920e3c3b30eaa))) (q (q (w 0x16ec25841a5802a 0xe0438041cb8806 0x62c295804306fa 0x75619586288317) (w 0x692099c0110265 0x10a0ebc3b1076a 0x15cc21a41e386fa 0x117c04d843703cb)) (q (w 0xe84224851b0f6a 0x88438887130132 0x14840dc80430316 0x26e161804306ea) (w 0x1e42149c4370ab5 0x26a14dc52103c6 0x16ec20283fb0afe 0x117c21b81130ade)))) (q (q (q (w 0x10c391816f0892 0x78c0c5829b0586 0x7f410b409b8a56 0x44e0f6880d0a86) (w 0x13f20c5c45f09fd 0x14ac38041fd848e 0x10a04dc09b0537 0x10e0f1809b0702)) (q (w 0x1b6204dc30907a1 0x2dc13a880d0c26 0x78e3bc879c816f 0x1e342fc83250615) (w 0x11e422f8425106a 0xf215dc4e307fa 0xaec1d283f30d2a 0x10941fe87410a0e))) (q (q (w 0xf623c845f09c6 0x34212fc25f01a1 0x109444442318462 0xf43c384348577) (w 0xa940b981c2807b 0x70e064891282e7 0x1b5a152c2b300fd 0x2a406842b38566)) (q (w 0x7de0fb80d08153 0x342117c22f01a1 0x83406842098412 0x82e10580d0841b) (w 0x34212bc25701a1 0x83c068425d84ba 0x81e10380d0841f 0x342056c0ad01a1))))) (q (q (q (q (w 0x28c06840a5814a 0x2ae05580d08147 0x342160c4cf01a1 0x7d406842c789a2) (w 0xc263c780d083eb 0x342185c7d701a1 0x217c0684025804a 0xc6e47580d0862f)) (q (w 0x342192c91901a1 0x229c068402f805e 0x23e04780d08653 0x342195c49901a1) (w 0x1a5c06843458912 0xec630480d0875f 0x1b3216ec2dd01a1 0x1aac06843b583f2))) (q (q (w 0x6a60d480d087a3 0x3421fdc4a501a1 0x7e40f440f181e2 0x7e611980d083d3) (w 0x342119c77101a1 0xa2c06844038d5e 0x8ee11d80d08517 0x342202c53301a1)) (q (w 0x5d4068426784ce 0x7460e880d082eb 0x243a068c0fd01a1 0x17413340fd83da) (w 0xc32133c0e101ca 0x7c4233846508be 0xf240de82150942 0x1ddc3c285d9077a)))) (q (q (q (w 0x7843bd8933101a 0x17cc2f585e90be2 0x8f42718623087a 0x39c0dc806501b2) (w 0x1c5c11d82750a4a 0xc6c3ed80b30db6 0x18fc0a9822f04ce 0x13e20dec6a70706)) (q (w 0x1c6c0de823b8a3e 0x28402e85e2837b 0x8f643280e101ca 0x10f40f6815f09f1) (w 0x2cc38d81bd0a3e 0x1a9c432823d0fb6 0x3641c1863f02a6 0x149438f415f8a5a))) (q (q (w 0x1c6c21e86bf049e 0x6f40af850d013a 0xec158415f8a5a 0x11e40bf8413042e) (w 0x16341a385df02b2 0x91c29c85610b22 0x1a6421a846509fa 0x147c27c84f509c6)) (q (w 0x1c5c1cb81c7060a 0x1ddc406837f0db6 0x11f42f487cf0bd6 0x137c2f985430372) (w 0x874296871b087a 0x18fc0af822f03da 0xef411f41bd8706 0x224c198867707f2)))))))))) (q (q (q (w 0xbac0ad8000847b 0xf5c3ac88b7086a 0x23942b3867708fe 0xef41c386e50976) (w 0x138c3c286db0e2e 0x1b8c1a881fc8003 0x11e422f846502ae 0x78424f84a108fe)) (q (w 0x69418f86230716 0x43cd83f90296 0x1b6c2718699047a 0x1ddc40685e90706) (w 0x11f42f885d90bd6 0x10f426f85f30a86 0x6f411d81ed0e36 0x8740a986a70372))) (w 0xe0c31f815f045e 0xc5250a5a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1013427574439616598),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(13,38387232159458098867011637),(14,67103463518287554891948182),(15,10920940896786176974853),(16,563012082741321781),(17,66497856775238581711192197),(18,846777894210412596),(20,108312164081716),(23,1121499673254731828),(27,13209201878897367883780),(30,172884213875445638384442215364310881337410),(32,122060220211335),(33,2040039),(34,210564597743672),(35,126457260597391),(36,828754151395762311),(37,574474001627545014367587459225),(40,4612194983466175635509),(41,279807093712908623205437218833),(42,206716307120184),(43,68010231742054406217244806),(45,61964864567030738534408327),(48,923348437818286213),(52,62871559003799854209179781),(54,8301958157964865118341),(55,389300641935207681905832873525591345864708),(56,14020097521898996146236),(58,8560302679977648242821),(60,10939588632),(63,968387732626989209),(64,6247281771453190981323753208913926),(65,5030552625516973389041000359534712),(66,4462645144827109580117484097339528),(67,130879428319478576329457717),(68,13208422760010325221414),(69,837758051981418645),(70,981886983952621719),(71,968358592548855860),(73,1387164214594306101),(75,1116978479696379925),(77,2150173131189928875083254047719454),(81,84122639949876),(82,86321663205428),(84,86321931657268),(85,84122639835188),(86,86321663090740),(87,1966243),(88,4612194980714376503325),(90,1396149973103616019),(91,38388006967746289983545369),(92,262463237744553761984097738756),(97,93695662009131353640189956),(99,9150301217023463555192),(102,8523395679379462021252),(104,8855405530466076532788),(108,1843257),(110,64986551926768805078007944),(117,1032478867289171909012273487901),(120,1121523864993734708),(122,75566055071188231870718099),(123,16711024737),(126,1387141674337476637),(127,995397782834733202),(129,4665268683392963970630505136906269),(131,8302025743298712903840),(132,16711860348),(135,8191345248066774179987),(137,8782592875429595132472386123874308),(144,4612163433526550913045),(146,1035942826683719814),(149,389300641935232441916208542080267184160785),(153,981900731069595794),(155,9298194910891219525652),(157,7416307274094698725521),(159,69823768085953089964859545),(161,1116981226327769118),(162,8117414155484079988869),(165,8302034753246343700625),(170,88520954478620),(172,218259904036963),(174,72544293924463971663061140),(175,1013427576251555926),(176,463926290714894356),(177,1116972980930379801),(178,306291186820306705427460282050743223779381),(181,549710364621833915466157047953),(184,1603338648727339013),(185,257522057164118435732297777157),(186,846771847970201652),(187,11544076420),(192,38387896273771601955954735),(193,5152341178370962201361577613508743),(194,12819161239),(195,15436464295),(196,67798335410198960808309684846675378220),(197,309521886228262369925215436829),(200,15975348772983399637028),(202,89464680084048367409373201),(204,2941237),(205,37480611392548597035008028),(208,7932820615056929751176),(209,1013428126947205273),(210,131956026753228),(211,93998668456996079970009126),(212,139100771778612),(213,4464580474287576989718),(214,102266259734690),(216,136899466231880),(217,107598382910851808959635501),(219,11879620740),(221,1351821),(223,113945944516671206509568101),(225,968375085625974932),(227,1080987620459790493),(228,314473646274736963220564017190),(229,302090014420140066838627778610),(230,16107044936),(232,1121499671577124916),(233,38388007003775639509991455),(234,8855337954478413062225),(235,1139542661952815261),(241,48664909515201258000670773),(242,172884213875450590446830789251276210470932),(243,1337638915230441525),(244,74958086834093917127295029),(247,11363757331797856657444),(249,594276205408909297457652965508),(250,12550823988),(251,12013690932),(252,138548733771828),(253,1787965339506745350),(257,72544072572557129944342660),(258,37782658434060210990915613),(259,846777896022474804),(260,9002857885867223318580),(261,9002857885867223187508),(262,9002839868169239298100),(263,9002857882567748780084),(264,1720444885033271358),(268,578543496978539943169106604862463350702111),(276,13577312604388730871825),(279,12416393268),(280,16711622708),(281,950360687451996212),(283,37480611401557445557133340),(287,38388007003775639509966879),(288,67),(292,7646782895130054720405976321114141),(293,139650795937950),(297,38387305766268417840873500),(298,8892371098751414640836),(299,12685107252),(300,34156213174254881670201392),(301,85768618287125),(302,12684992564),(303,12684861492),(304,16980090932),(305,38388006967746293204910118),(311,1720444882952609823),(315,38085775481317438519959605),(316,1040449724912705683),(317,140200551743650),(318,968375085625974920),(319,16643924073),(320,59380540940341),(325,8855405539812126695476),(327,140202431144086),(328,7933005276386017091719),(329,309519165702297760452839882772),(330,1612358493171146853),(331,887298196832829572),(332,896305396087570564),(333,136902620217416),(334,8855450585157538005193),(337,1396172513092214806),(338,968387732828315801),(339,14056927951404959326309),(340,13423386756),(341,13691822212),(344,12027664488512367419398),(345,7933032307332046069895),(346,1108005919286091926),(349,13134644792563942072388),(352,16712114228),(355,16980549684),(356,74357535124984168784773257),(360,563017031751213085),(362,15053020595190753755202),(364,923326993851793540),(365,7416311779893550694533),(366,120956816400436),(367,1040455223410835663),(368,1144037465621446814),(369,905324690440110225),(370,130879429445378483172081717),(371,131955757547545),(372,1013431426018992285),(375,2576175538829649066685521377902640),(377,520010609877152226476819235011253307211807),(379,1044947826982305928),(381,1044956623545114822),(384,4686036006804967432286),(388,134698496884788),(389,86321931550772),(391,900800198816596089),(393,4686022494356817879102),(394,628947897159989213744088703126),(395,73751264200040209642987572),(396,103915527094324),(397,7416419867933874888756),(398,71939388270291888180371598),(402,1121499673254854708),(404,73751743860435316169031732),(405,7932928701997742448692),(410,4464580470988505120776),(412,131951194325124),(416,8855446084306689687696),(418,6789122479187865673780),(420,9408956492909435781240),(423,136353804779640),(431,125732343992048642205089842),(434,122060220711062),(437,1013428127551529110),(438,1108009218089869462),(450,13134550210374361653293),(451,1860056472676524126),(452,9187514494832574906515),(454,1711436585126060123),(455,8043748802220925706402),(457,1004404982089482395),(460,1010196854899879905402200621122),(462,38388006967745193223880735),(471,905311496300437556),(472,1112492474402897972),(474,85772107948053),(475,138553499295900),(477,314474553079800153585719410768),(483,2576128491667288936085707345477676),(485,15089733919009360986118),(488,1112492474402766900),(489,17614218290707897049534109230584676396),(490,8892371093253386739845),(495,9150598493085333971064),(501,8892375605649576943782),(502,628947897159989211547749826710),(503,196819964190821),(509,846766900167999540),(511,500916249433740747871160036878566971506754),(512,8438091526605934312280458564780063),(513,846766900167876660),(514,138546787024920),(516,136899398991896),(518,13208765033582005379170),(520,1860056473481887838),(521,1612349146718330950),(522,3800484180133685788680),(523,21104030014093996422269793254708199468),(524,2576123542325499852548789250588680),(525,15436030057),(527,1108003719121903763),(533,107599010140684363212816437),(538,14020097521898996146268),(543,131956832010345),(544,1040449725516685447),(545,572013784303312944),(548,16711024712),(551,9408924972109151125670),(553,544994385696587814),(554,134705074331846),(555,6287861445940965769256792995545094),(556,20771662155537440301522491463220625428),(557,89464347849000257130381348),(558,7416419867934277705863),(560,111225344864159682825822285),(565,38387859353261303862124566),(566,37783433282873102441005101),(567,8377521596361565616894756025860199),(568,37480722248663321169739820),(569,138554573168812),(570,1603338098971279413),(574,11363757330148387864621),(579,2271904730338006202848682145497134),(582,139654687866976),(587,594271974168540649554546188420),(590,7379368705414207340568),(596,9224385467181551575197),(599,38388007003777839204630584),(605,1720444885033271327),(607,1603338098971320373),(614,163285597749304),(626,7674750867053080780933),(627,594281042256102087718092349572),(628,594271973283083419918869364882),(630,15385129552409084207124),(631,9335151509363181977757),(637,1711436585125765173),(643,14093884496543895789647),(646,117658214146076),(647,314474553079782138636379930655),(664,1085494517279514710),(666,140202765844576),(667,1823994134176776196),(668,1819512527466643500),(669,89464348029144242762154022),(670,1724947384947671100),(671,6789122481387425824901),(672,3514653),(673,3547445),(675,3547409),(677,139103657705574),(678,3547417),(680,3547423),(681,3318049),(684,1013431426018943109),(686,3547433),(687,314470926191642825358326612016),(688,1783483730447679532),(690,170431215026229),(691,1842030525603495980),(694,1040455223679312073),(700,4685981958111276474399),(704,126035128889807458127323172),(708,1121516718168203417),(709,999917328065093785),(710,3318087),(713,106389641527148872808505361),(716,3449173),(719,9150292209824074612856),(720,309521583996821001808432791588),(724,3514721),(725,1134990675491397656),(727,80273342496868),(728,900800198816596040),(729,1134987379439861884),(731,3416421),(732,3449189),(733,3481957),(735,14020538874662948143164),(736,1860047126223708230),(738,3481959),(740,277331515939669825596911108140),(743,38387896201690915019309094),(744,1143994578694602878),(748,3481969),(749,828750302635278469),(752,136355549610089),(753,963850593599782998),(754,1035908187637710950),(755,684627416702812184),(759,314474553079809160784370016273),(762,1008886589873487968),(765,1711436586065297437),(766,7785431311701242953865),(768,6789122479188201316487),(778,1008926177124515936),(780,25233924200),(781,17614238560735380225211535125561524228),(784,117657945710616),(787,1144037465621373086),(793,15033630807),(794,38388006967745193089622047),(796,4686022490505372672047),(797,8892371098750474723463),(810,11363649243757330972692),(811,210015244632123),(813,13422764137),(823,1396182409099517974),(824,1040449725516660871),(825,711649014467035166),(838,8191322730618124664967),(839,1117012568181407864),(840,4612194980714644963381),(841,38387859353235464130912278),(844,170432825565231),(845,111225344864161882050388047),(848,1724912745901867030),(849,1878069767848763421),(852,8265109703064537825376),(854,13134550211474074664996),(859,38387896287282400837746744),(860,170980971159605),(861,15681065584774447800324),(876,14093884498193834369086),(878,4564091872093458728512109260570781),(881,309519165997544756919495245870),(884,11400641839687277518884),(885,107599010140684363212816420),(886,7932928701997742456979),(887,16912449623),(888,8264848494286016135264),(892,126035128867289459990429732),(893,8523395679379461947524),(894,1333132017067753480),(899,6789122481387425939603),(902,138551887888505),(908,14093884496544566591535),(922,32038969451238373051219972),(928,14093884498193834369118),(934,9150598491985956544632),(940,309517049787010571166598676524),(947,15034138745),(949,279807698323500494243930701892),(950,169328817643545),(953,3383607),(954,1720444885033295903),(955,3416445),(957,38388007003775639510040632),(958,115463853326531619587350550),(960,1148536116573626521),(961,4686035995259021262879),(962,3383679),(965,1013430327111630998),(968,138555176222816),(969,16711123040),(970,13577312605488242360365),(972,16711139452),(973,8302034745000006516893),(974,88520954478622),(976,3121461),(977,64987179143083960426365063),(978,8456732792),(979,4464391318154217029652),(980,1387175209240657940),(981,1040449725517078678),(982,999917328266346631),(983,16710926432),(985,6789122482486937550995),(987,572013784303312916),(989,1396172513494843414),(990,7933005284632488460420),(991,7932996253789706584092),(992,3416373),(993,1116972980930379896),(997,3449209),(999,3383655),(1000,1085494517682479270),(1002,5903665252851260743816),(1006,1040445326731427912),(1009,7416311777694326096017),(1010,3457034754751937715054166445518390397021339654),(1011,136347495768137),(1017,109961364119576),(1019,1387141674337476644),(1020,1139531116677685405),(1021,1396149973103845414),(1023,9150490368207477612664),(1024,38388006895662857221095455),(1026,11678310534),(1027,123153423343712),(1028,309521885896220999690804895773),(1029,93095183704130351977086996),(1030,3547447),(1032,1080987063992262752),(1035,11363865441278657732658),(1037,11363446580124630417433),(1038,900799097895395409),(1040,11437553313641474023449),(1041,2072663),(1042,67102393472023290916814995),(1045,1080950780511256639),(1048,129359674799147903906914324),(1049,1134992876326625373),(1050,14020088513050473963612),(1051,38388006895662857422422047),(1052,14020088513050473570349),(1054,9076883578784056991945),(1055,8302025743298779676831),(1056,314474553079809160784370073648),(1057,1720444883154198590),(1058,123314603042287727034376258),(1059,124523971655826516107264053),(1061,138003139313814),(1062,3137895),(1063,3121509),(1065,3837386693622704308277),(1066,279807698323486958703016804372),(1067,8302025728451950051468),(1072,1720444885033213983),(1073,1612345848116297798),(1074,7416419867934143488133),(1077,1080973871395962929),(1078,139104865665144),(1079,1720444885033402430),(1080,136349642858549),(1081,15034024023),(1085,1720444884026662943),(1086,9150589481488032718968),(1087,136354475212887),(1088,1035951067718557792),(1089,11437260579666500247577),(1090,1013428127148531847),(1091,13023973324872827207702),(1093,12550709380),(1095,1711436584052031547),(1098,1040453574143393993),(1104,1085487370991116421),(1105,9408924972110828986569),(1106,14020088513049668231213),(1110,118203875909655),(1112,13135104154777997049892),(1113,13423018105),(1114,136352864600089),(1116,9335169515514481582200),(1117,16644636697),(1119,8892371093253386739848),(1120,9150670547930928717944),(1122,2941239),(1123,122408425186410819356295234),(1124,8781690632659889864870),(1125,9150157083690223968276),(1126,1135033556780458077),(1129,2292179711696774801765023678332960),(1130,1040453574143320214),(1131,1044945627757215876),(1133,1044949476249747589),(1134,1044949476451098822),(1136,3800484180133685927944),(1137,12987449133546267705376),(1138,1720444885033402462),(1139,140202431144134),(1140,77078097884011393944461510),(1143,7748489604918071411913246125047870),(1144,8523395679381877997679),(1146,684627416702812281),(1148,828749752879423623),(1149,14093884491596093440062),(1151,828750302635262087),(1155,139654620971134),(1158,7674750867053080682629),(1167,1396198901773959218),(1168,1878068121400131637),(1169,122060220711091),(1170,74357129229031411410845828),(1172,48362788857869380527128708),(1174,226507516346424),(1177,38388007003778938716012600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754297,get4 s2754297 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754297 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4286809d1015 0x10f426f85f30a86 0x8bc0f6852d0e36 0xe0c31f815f043a) (w 0x9ac13885388003 0xc29b85490182 0x85c34c80b88007 0x8843fd826d03da)) (q (w 0xa7205cc16d02d2 0x1c439c40c18662 0x55e108860b0eee 0x56e15b890d09cd) (w 0x117c0afc5050f49 0x4be09781e111a6 0x80a0dcc3e90b15 0x1a0c09783bd0806))) (q (q (w 0x90c1be864d0372 0x1be4280816702de 0x117c25085d50eee 0x10dc24a86b302be) (w 0x144a097c2b703c2 0xd9424788c9030a 0xadc26d8363098a 0x6f60a983ae830b)) (q (w 0xae41b5878b0021 0x11602288fa83fb 0x8460f68223042d 0x832110c8230ddd) (w 0x17ea11dc4b30986 0x1434334423d849e 0x9c616e866884cf 0x85a08cc1190ff5)))) (q (q (q (w 0x85a05ec17d017a 0x37a08cc1ed0232 0xb6214ec05d0196 0x1d9a182c0a70142) (w 0x14ac38e430d8002 0x7242e28088868f 0xde401e40898af6 0x148438e403d8742)) (q (w 0x1c5c01e87128393 0x1c4402187150db6 0x1c84294871b068e 0x72438f871d0a36) (w 0x5fc0448564807b 0x726186803c8113 0xbba0fbc1f70415 0x1d14315876103c2))) (q (q (w 0x9ba177c74f0e3a 0xc0c1c7426f878a 0xe433742c5858a 0x6d40d940398ff6) (w 0x22cc45d864c8367 0x32c3d6870a836b 0xd1e1d08832861b 0x121a1b1c27505e5)) (q (w 0x117c23483cf0792 0xe3e14482068717 0x24cc0bf817b0715 0x89c34984af03a6) (w 0x9d43918727100e 0xc4c23c872a8717 0x1cb402187250a52 0x9041d584e30716))))) (q (q (q (q (w 0x6aa189c2750e46 0x1cb40f58807044e 0xb1c13085210416 0x19e413a831303f2) (w 0x2cc07381550386 0x6ae055822f01c6 0x14d2189c37f0e01 0x1c8c40382270b42)) (q (w 0x146c396838f02ce 0x1cc428b81f90756 0x8bc07381550356 0x1ddc20041ab8156) (w 0x8340bf84fd03d6 0x1cb402182c10e4a 0x8ec11984e306fe 0x146c1bf872c841b))) (q (q (w 0x19841d5820d0e62 0x98412f870103f2 0x9c01280630486 0x8bc0e186790356) (w 0x1ce20d5c1c90156 0x85406184ad1012 0x16fa061c74f0032 0x1f9c06185770eee)) (q (w 0x19a427182750756 0x14ac1bf87630d06 0x9412f824301b2 0x196c26f40c38a3e) (w 0x138c27e85ff0f96 0x1c2c32e870f0756 0x90c06c852b0186 0x2cc28f802504be)))) (q (q (q (w 0x38407381f90386 0x6ac0a98525037a 0x30e0e4822f0156 0x54c195852d0671) (w 0x98410541ab845e 0xcac2fa420b858e 0x72406181ab045e 0xd342828314841b)) (q (w 0x83409e828907a2 0x17d405186a9011e 0x72406181ab045e 0x8ee0bb83fa8467) (w 0x8ec0cf828f01f5 0x4f414482330e62 0x23c354820d028e 0x7240d585f50146))) (q (q (w 0xef42f740c38186 0x1c0402c80410c4a 0x6ae065829101ca 0x182c3bb84350e45) (w 0x1e7413a86d9041b 0x11e433083ab0356 0x108c398872b01a2 0x1e4428d87250a52)) (q (w 0x8bc021852101e2 0xef410687408357 0xdfc38082b906ca 0x1cb40aa83ab0196) (w 0x89c3bd420d8356 0x13240c182750846 0x1bec33882bf077a 0x1254106872509b6)))))) (q (q (q (q (q (w 0x1cb40658005001e 0x60e282879d0356 0xfb4264883d0625 0x141426d8671057e) (w 0x8ce15582b2841b 0x89c0e9423b800a 0x1e741b283bd1102 0x4f40c1872b041a)) (q (w 0x60e06581ab0e5a 0x60c106c2b90625 0x1cb20c1c1ab0e5a 0x8cc1f642b38626) (w 0x1447d872509b6 0xae41b28627077a 0x1862163c5050196 0xb1c30687cb1022))) (q (q (w 0xacc291872b04ea 0x6ac396818303f2 0xb320c1c79d027a 0x1c8a163c2fd05f2) (w 0xcdc39582270b42 0x108c0d5872d059a 0x1caa17cc05d05ee 0x1ab437587251146)) (q (w 0xd6c391859b0b76 0xd0c0b382f9053e 0x24428b81f90992 0xbdc211822f01c6) (w 0xd941f2813300ba 0x13641b4828f001a 0xa24104400d8196 0x132c117800d0267)))) (q (q (q (w 0x12e428b81f90756 0x1cc406584d906d2 0x4ca006c1550306 0x4ce26584b9045e) (w 0x6ac396800d0625 0x30c0d5872d041a 0x59c104400d8392 0x89c0cb84b90996)) (q (w 0x556065804f0ce2 0x1cb411782910625 0x13241b441838356 0x32c26d82bf0842) (w 0x30c0068182832f 0x14f425d400d8392 0x1c3c24e83ab09c6 0x1d6a0c1c37f0cea))) (q (q (w 0x9d40ab81ab8a5a 0x90c0c186830ec6 0x65c3a241578a56 0xcb42af847708f2) (w 0x1c2c3ad85e103c2 0x1a0c3b182750a5a 0x164024852b0c56 0x1041de83dd07b6)) (q (w 0x54c14880cb01ca 0xdfc3874183845e 0x9d43a441978ef6 0x5540cb86fd0cfa) (w 0xdfc4354155809e 0x137c2f9855d02aa 0x55c0c1852d0bc2 0xef41ee83db01b2))))) (q (q (q (q (w 0x23fc072804100b2 0x54c292829103f2 0x30c065800d0a56 0x360e4822f01a6) (w 0x166117851d01a1 0x3203cc0790d49 0x9740ba40c386f6 0x55e40e81d482ab)) (q (w 0xa2a06ec13d01b9 0x231443141758a46 0x1f0a0cbc21b0307 0x7da0eac2910656) (w 0x1dd434141f78146 0x17e43c2820d8386 0x97c33483a709fa 0x138c055822f0486))) (q (q (w 0x9d4128812a857f 0xfd431584fd064e 0x2cc2a887770b52 0x1844094814f0cd2) (w 0xc2c07186130c16 0xde4385820d075e 0x3741d08683078a 0x90427182bf004a)) (q (w 0x1d3c00681c9045e 0x186a095c0ab0186 0x5f407480ed00e6 0x86c08d811d07ea) (w 0x184440685510b52 0x5fc0cb40738c26 0xb4c24382ad0846 0xc8c193832f059a)))) (q (q (q (w 0x19c03e40e9863e 0x86c037818d031e 0x221c40685510a8e 0x129c07483f50b5a) (w 0x1cc43d850b1086 0x19a4059862b0746 0xc2c0718129029e 0x7ac3a7824102ea)) (q (w 0x1a0c13a83c50416 0x1c2a033c22f01ba 0x704033806f86f2 0x6a41948025035a) (w 0x4ac0fc830904c2 0x1400c80ab02aa 0x1acc00681c9045e 0x1ef41b440678186))) (q (q (w 0x1f0c06586b30e16 0x12e4265820880e7 0x81c051837900e6 0x724006822f0762) (w 0x136c0c3407d8186 0x8ec03d83ed0f46 0xc343de827d0c4e 0x1f0c06583790e16)) (q (w 0x341f8822f0146 0x5dc0ce81c90d66 0x376061876300ce 0x3a606280cb0f85) (w 0x3a411780dd01c5 0x1d8c033807d0392 0xe8c13840dd8186 0xe4c1b340ed872e))))))) (q (q (q (q (q (q (w 0x46e11783d10386 0x23c08d813d0115 0x1740a387c3069a 0x3741bc870b03aa) (w 0x8bc03e8177033e 0x7243b1806701d2 0x1ba03ec0c3001a 0x1a0c09e808b83aa)) (q (w 0x13f42fc87850eea 0x90c13081f909c6 0x19c076822f00fa 0x3406181c90ec6) (w 0x1f40a7808a80fb 0x724117876300ce 0x7ca033c0c3001a 0x8bc0a7832b068a))) (q (q (w 0xa2c226407d8a52 0x38c26582c88117 0x1354021822f064a 0x189c11940dd81e2) (w 0x1ef41b280e387da 0x74419c80cb089a 0xfc4045813d0512 0x10c03c80f109aa)) (q (w 0xb32076c52901a6 0x46e1b086270682 0x46c49183950589 0x113423981bb01f2) (w 0x37426384cb03ea 0x3c40178403004a 0x1f4069804300f2 0x2ac0e18155000e)))) (q (q (q (w 0x3442908029076e 0x22a003c22f0a52 0x14a407680070512 0x724033804301e2) (w 0x1c2a003c00d07e2 0xaec15082890516 0x117c28085ff0b72 0x9840fc82430e72)) (q (w 0x146c28e875b0e8a 0x146c12f8669074e 0x762014c26103f2 0x14440728049007e) (w 0x3a416c82870512 0x8bc14480e6805f 0x18c037403f8156 0x23c017851b007e))) (q (q (w 0xfa41f0834901f6 0x9ec12b825f045e 0x146c359831904ba 0x131c1448316805f) (w 0x14741018513096a 0x8bc0148491005e 0x97413d831909b2 0x1c006851b0d66)) (q (w 0x3ea014c0c30392 0x145c0fc402f9116 0x4bc39c403f8742 0x1ec197804d030e) (w 0x17417187bd0c56 0x1261f283790e16 0x1363e183790619 0x19e11781f702aa))))) (q (q (q (q (w 0x1f0c03383e90091 0x1acc0ce815501d2 0x1c28d803f0eb6 0x7dc00681c90186) (w 0x1ce2024c22f0052 0x59c2c985a50b02 0xbdc099862b0846 0x75402e82e30f7a)) (q (w 0x1acc26c870b00e6 0x7dc1de815f0cd2 0xa401f8059045e 0x146c0618349001a) (w 0x7240658005000e 0x1ee0a7860080cf 0x343ad837900cd 0x19e06180070a36))) (q (q (w 0x160418185a511c5 0x1ce42398167086e 0xb64201802b0066 0xd24341812d00ce) (w 0x19a435983bd07d2 0x1d6c02c84f3076e 0x1c28d803f02be 0x340e483f10186)) (q (w 0x124117802903ee 0x1754114862a8057 0x10dc22f8581029e 0x9439c816701ce) (w 0xfe11780ab0806 0x8bc0fb802b0099 0xa40af875b007e 0x30c003851b001a)))) (q (q (q (w 0xbc1fd402b8392 0xde403980a3011e 0xa3c01584b90f02 0x13643ad803f01d2) (w 0xa428d815f00b2 0x72400680c3000e 0xdbc003c0070a3a 0xa61b98006801b)) (q (w 0xae014800d0e59 0x1d9a012c02501cd 0xfe003802f86ba 0x21fa024c51f10fd) (w 0x13628f80070a36 0x16608680ff05b9 0xfe026851f007d 0x732026c221000d))) (q (q (w 0x40a033c72b06ee 0x10c33e8665025a 0x1f60bf850e80e7 0x1cc180842f0cf6) (w 0x1c43f80070782 0x184c40687ba80e7 0x12ec13a872503d6 0x10c19280bf079a)) (q (w 0x1c039872d0cf2 0x22e1b7873080e7 0xfc003806700e6 0x136003802f009a) (w 0x51c1fd81bb00b1 0x14bc19281d103ea 0x1c411804d007e 0xd741b9834e809b)))))) (q (q (q (q (q (w 0x92c1464059800e 0x39c01381b702ee 0x54c01f83fb045e 0x1ecc19c4027809a) (w 0x8bc013813d11fe 0x9c09e822f004a 0x9e3b3872c804b 0x14b401285290055)) (q (w 0x147c3b14025804a 0xdcc34183ab0f06 0x90c003835d04ce 0x125c13081f904be) (w 0x6f401280e10a5a 0x164295822f02a6 0xdcc43f403f8a56 0x19e41d58782809b))) (q (q (w 0x19e1b787310cc2 0x19a039c42f00f9 0x9840fc825f0486 0xfc01280070a0a) (w 0x146c017872c80cf 0xfc00380670e62 0x125a017c00706de 0x17e2033c0e10636)) (q (w 0xabc1d584fd0b82 0x11e42718701085a 0x1c94398872b00ce 0x1c021851b0a52) (w 0x9840fc8243045e 0x34330802f0512 0x9c01f802504be 0x1c1ae803f001a)))) (q (q (q (w 0x147c2958762801b 0xdc422440258052 0xa40d58007004f 0x1a0c31a8738805f) (w 0xeac0178025007f 0xd74133886d03f2 0xa400680a9000e 0x1c2c15782ee80cf)) (q (w 0xd74120845d11f2 0x54c11780670816 0x21b405580a3002e 0x1c1ae800d0052) (w 0x962958025005e 0x1172014c36f0cf1 0x1cc014402f827a 0x14840fc802f0116))) (q (q (w 0x9411780070a36 0x3405580a3002e 0xa4012802a8053 0xb0c0d8887e8053) (w 0x1c1b98007004a 0x9400388730052 0x1c1b98048804b 0x1d1431d887e8053)) (q (w 0x28c05587c3004a 0x1c1b98059001a 0x54c22e803e8057 0x1d8c015875b009a) (w 0x19a41d580590052 0x1c11083730f86 0x28c05480ab045e 0x18d43994029801a))))) (q (q (q (q (w 0x11243a4802f0cfa 0x179411782c30a36 0x7e41d580ab0146 0x1994003835d0a96) (w 0x3401480430152 0xdc4382400d804a 0x940148043001a 0x9dc39e4007800e)) (q (w 0x1c3ab80430e92 0x125c070400d8a36 0x1c0401788650de2 0x1c92012c2350a52) (w 0xa61b780430a56 0x19e435180250cc1 0x14ac217807306be 0x1c1b781e303da))) (q (q (w 0x6c4006802908f2 0x36003821f06e2 0x1cf2012c21f000d 0x1bb2014c7490042) (w 0x21941488339060a 0x10c03c8235028e 0x464082402b81a6 0x1a8c41885770a82)) (q (w 0x198c12d824f025a 0x84391867b0742 0x2c4399403f82fe 0xa201fc03f0cca) (w 0x6c402180070a36 0x21ac1de88408053 0x16c403d804102ae 0x32413e83890bb6)))) (q (q (q (w 0x5fc41b8675027a 0x1c04382843f08f2 0x125411a8043000e 0x213420940418362) (w 0x12623c842f0e82 0x1243df818b0e65 0x107c1b382ad077a 0x69419c802b069a)) (q (w 0x16240e182a50bb6 0x10c09e802f0192 0x7b40d8849509aa 0xa402084e3000e) (w 0x3401e8235004a 0x314383402b89ba 0x51c43282910672 0xa4020802b007e))) (q (q (w 0xf411a8043000e 0x6c424a84dd001a 0x138c11e400d804a 0x36295800c804b) (w 0x87c0b0402986f2 0x14ac28d87308057 0x1f3c01b403f8052 0x1edc0f385b5013e)) (q (w 0xde43924037897e 0x10c003852b006e 0x1eba006c03f001a 0x4da006c00d0052) (w 0x1a140e180910086 0xf42908235000e 0xa600684dd0442 0x10c3a38579000d)))))))) (q (q (q (q (q (q (q (w 0x14843c88029078a 0xa60068799001a 0x148401485290eb9 0xbdc30a400d801a) (w 0x13241c885fd107a 0x1852014c4450d3a 0x1f9201fc3e707c6 0x167a020c1210176)) (q (w 0x13600681470522 0x16623283a50775 0xac2033c0430e29 0x148c19c40738642) (w 0xe0c22486b280f7 0xaa414b80170586 0xd7419c853100f2 0x112203ec2a9052e))) (q (q (w 0xdcc35982a90586 0xa5c00b807d0bc6 0x1f61c08448802f 0x30203dc07b0b65) (w 0xdf43f9408b8676 0xfe1ee803e811f 0xc7202dc13900b5 0xba402b40a38662)) (q (w 0x24e10f809280af 0x80a055c3e50309 0x11442e440af815e 0x30e10f88528183) (w 0x5ca062c4850301 0x87c043409f813e 0x2160a08084810f 0x22200dc4290035)))) (q (q (q (w 0x9040014089843e 0x1ee0b2807a8007 0xb82068c21f0225 0x135c47440dd8236) (w 0x1e412a830e81cb 0x178c06980170672 0xf6c2e8401786e6 0x11ac2f2407980f6)) (q (w 0x136426d80b30ba2 0x19cc03c892506ca 0x8b400b82990346 0xdcc2f18439000e) (w 0xdec2fa40178b5e 0x9d43374017802e 0x5c00687c280f3 0x179c04c802a802f))) (q (q (w 0x58a03dc5af002e 0x179c03d85e50086 0x14ac2fa407b802e 0x5c2f387c306fa) (w 0x3b400b88f481db 0x10c0068644802f 0x129c206836481db 0x11428480b3077a)) (q (w 0x17cc40682750cde 0x137c2f487850f9e 0xdfc32e404588f2 0xef413a850a81e3) (w 0x1e207cc2b706ca 0x88c49640798166 0x3e207dc0790ee6 0x16dc3c28407094e))))) (q (q (q (q (w 0x5bc26f85eb0bd2 0xc440ad829f045a 0x1c8c07d836507da 0x45c282872b087a) (w 0x3ea07cc2b709b6 0xccc1f687230872 0x136c08b850507aa 0x1bea07dc0f9056e)) (q (w 0x3ec35487ab0052 0x136c15b827901f2 0x13740f440298d3a 0xef4014872501f3) (w 0x51c08840fb84ea 0x17ac02a40ff8486 0x7ec0d985608207 0x1c8c32a809306ae))) (q (q (w 0x19bc05e817b04d6 0x20342a185b7042e 0x1c9c36f85f30bd6 0x2cc26f822303da) (w 0x190400388110446 0x133437e41058706 0x9e4312872503c2 0x37c27487e3009e)) (q (w 0x19e2086c2230e56 0x51c08680c9020a 0x19043b380071022 0x1f0408141058706) (w 0x1cac0f687230caa 0x41404880a9045a 0xc4c28e83830c82 0x40e28d872c8153)))) (q (q (q (w 0x201c39640a98152 0x1a8c00341058086 0x1cb411384df0bd6 0x1cba082c1050086) (w 0x2a433081050a2e 0x2740158722820b 0x2a43308725000e 0xa8410240a9820a)) (q (w 0x19041c18102820b 0xac39240a98152 0x26c20941038086 0x1c9c36f87cf070e) (w 0x69a04dc42f08f2 0x13dc05c849b060e 0x20e43b6881b0eb2 0x26c2fc85690ba6))) (q (q (w 0x1c9c36f83a90736 0x18e405b81ed02fe 0x224136822b09c6 0x1c8a04dc42f08f2) (w 0xe0c39680b78206 0x8e43ac40b98132 0x72c0ef81dd060e 0xd4c1a882590ed6)) (q (w 0xff4153843500e2 0x1c8c271830108be 0x8c427087930846 0x1c9423c80b90582) (w 0x1c44021844909aa 0xe0c31983810e5a 0x2a439887270dbe 0x3415940b981a6)))))) (q (q (q (q (q (w 0x37a081c0b90c82 0x1c8c3d585fd102e 0x9e433c879d0192 0x150c0f6869d0052) (w 0x10f411184df0be6 0x1cc439580070206 0x1904006872d0152 0x324237410d8172)) (q (w 0x1c9423c80450cf2 0x137c2f487cf021a 0x10f439880070446 0x1904006872d0e56) (w 0x19e2022c0a90172 0x11c093407980f2 0x244015404786ca 0x1c8c07d879d053a))) (q (q (w 0x1cb400380a90e62 0x40c15c8365001a 0x3ee05c86410196 0x235c07d84450e49) (w 0x1904002805d0572 0x3ee08180450172 0x236c06482b51141 0x136c2228679002e)) (q (w 0x1cc40148279056e 0x3439680070152 0x40c02280b90c82 0x1e740d0402981f6) (w 0x9d406140fb8cf2 0xc4391888101f6 0x2a43988063059e 0x1904006872d000e)))) (q (q (q (w 0xa439281030172 0x1cc413a80f88063 0x3439680070152 0xd941de80290e4a) (w 0x2e432080310d52 0x1c8c14f88e081f3 0xcdc17b82cb009e 0xd9407c8679007e)) (q (w 0x88c02280310d52 0x1904006872d000e 0xa439281030172 0x11604887b68063) (w 0x1e9c2bd801f0d75 0x11407d82750aca 0x5bc0f38193009e 0x1cc4211817f0e46))) (q (q (w 0x1cb400382230152 0x1c9405c8641001a 0x60c2b240f98052 0x1c8c003842707fa) (w 0x2e4320800d0e5a 0xc415680290e4a 0x13c07d403181f2 0x5bc0f380450326)) (q (w 0x9d4218817f0e46 0x88c01487250062 0x1cb400380a90e62 0x1d9c05c8641001a) (w 0x2e4320800d0e5a 0x7bc1e582d48053 0xa2018c6e308ca 0x1f3c043404586f6))))) (q (q (q (q (w 0x5a043c5f30bd2 0x2e60058011002a 0x2c00a801100f5 0x4613a85648017) (w 0x563b287470d0a 0x5a03dc24f01f9 0x260098009001e 0x2a2007c1470a7d)) (q (w 0x22c41f401386f6 0x3e617287228153 0x140a009c51f0025 0x64404040fb83ae) (w 0x137c2f9854303da 0x7c3d44081844e 0x5fc05d800302da 0x150c2ae85650546))) (q (q (w 0x20340f68227017a 0xd406a8002803f 0xd60f6847c8007 0x223a06ac0070c85) (w 0xd400f40fd848e 0x436009873c8207 0x44e0ff82370401 0x167a08bc4b90a05)) (q (w 0xac39c405b80b6 0xdb425e84a88233 0xe04321411b8696 0xe0401b8644823b) (w 0x1254224811d0086 0x10c1408644823b 0xe843ae41278c86 0x1d4c04c81128253)))) (q (q (q (w 0xe1c2b483a10257 0x7b411583470202 0x11e4217808904e6 0x17643db83fe825b) (w 0x4ac1cf80990ade 0xefc1f983c30742 0x7b40448273025a 0xd1c080822b0482)) (q (w 0x10c466842f08f2 0x26a094c1290b56 0x1cac021872506ba 0x148409486410f22) (w 0x145c39e409b823a 0xac28b8748823b 0x4760218099023a 0x47608e85170ca1))) (q (q (w 0x2641d0802b0e75 0x4742d58043119a 0x26405b409b8136 0x193204dc09b0c82) (w 0x26c05bc72d06fa 0x47634887388137 0x1d6c4388669049e 0x4a604d85250ec2)) (q (w 0x14a095c481082d 0x52c1fc862b063e 0x5341cb83810e16 0x1d6c292876108be) (w 0x4ac208405382de 0x93402983bd108e 0x1ce413f8691048e 0x1d3c3b184e30252))))))) (q (q (q (q (q (q (w 0x14943b0864d0de6 0x147c438875b0136 0x14ac04d852d0136 0xf142bc40538136) (w 0x118c00184148137 0x27c151809506b2 0xac06182810d72 0xd741fe821f03da)) (q (w 0x45a001c16f0e9e 0x1eac2fe82c71096 0xde43858279056e 0x32401180af10fa) (w 0x19a40a38265072e 0x27e00480530746 0x2ba08bc3790e59 0x29c2cf80db01c6))) (q (q (w 0x13615b84db009a 0x140c27784f10119 0x134088815d09d2 0x9e40a382650a2e) (w 0xb428b80dc811b 0x167c0a28063022a 0x11541b4844101d2 0x1c2c15b808d0972)) (q (w 0x1d1426d809f022e 0x51c39c827f0006 0x1d6c1d1866904ca 0x1d843968053072e) (w 0x1cb41d087610a46 0x14941d587608007 0xfdc0ad402d8006 0x1d14385830d053e)))) (q (q (q (w 0x1ce401580510526 0x1d843a780910b3e 0x1d6c0f680d90a4a 0xc01686690a5a) (w 0x1a34092402b80a6 0x1a0c1ee81a307f2 0x1d8c23c808904ea 0xac0a983970a3e)) (q (w 0x14b43ad8745085e 0x2a2015c0530006 0x9d434180c90236 0x147c3b184790112) (w 0xe5c3a2842f0056 0x19a4296875b02a6 0xae0298003005a 0x4fc05782850045))) (q (q (w 0x14b40a983dd0192 0x4ac43740238012 0x1a443c28247049a 0x1a0c13a8739108e) (w 0x147c3b184e30046 0x19a4296875b0056 0x14943b080d9005a 0x9041cb874f0006)) (q (w 0xe029800d00a6 0xae123824d0ac1 0x792016c2b50171 0x1a3a029c16f08be) (w 0x2e2046c36b0236 0x1bea04fc36b06da 0x2406640b98012 0x2160048084819b))))) (q (q (q (q (w 0x1b7206dc0090bf9 0x240b540dd8012 0x2600487bc81d3 0x14e39c827f00a5) (w 0x264438851f0ec6 0x14943b0875b0c9a 0x2dc2968003016e 0x1be037872c8133)) (q (w 0x1a0a08ac1990ca9 0x45e04c80c90136 0x19a404e81190e89 0xf142c586828233) (w 0x1843474125877a 0x32415282b51252 0x1a0a094c065029e 0x164c315812906c6))) (q (q (w 0x15c43c285bb0b52 0x7b432a85690ade 0x19a43798003043a 0x4a604c812502de) (w 0x4f401785db002d 0x87c32a412d8192 0x1e1410c412f83da 0x9d409785690ade)) (q (w 0x494094812d0d06 0x1bcc39c827f02de 0x19a4396809d0eb6 0x46413c82b709b6) (w 0x13cc3d2809900de 0x1ce410f80b08253 0x472058c75b0cd2 0x2c43b0412d843e)))) (q (q (q (w 0x36408e40b18252 0x1d6c2928761049e 0x1ea058c0b10cd2 0x94302854301b2) (w 0x3640828738823b 0x19a403785250ec2 0x36c45f41058e16 0x32415a87ab1182)) (q (w 0xfb2094c27909b6 0x8540bc80b307d6 0x4bc2b487730426 0x7b413a809d0e72) (w 0x136c2228669043e 0xadc3b181290d06 0x26405881050232 0x1324460804a8267))) (q (q (w 0x12e072844f11ce 0x46422282b70266 0x39604c81050162 0x9e431d83d50f85) (w 0x414072833b0232 0x22058c0990162 0x3961de8125021e 0x18ac032806b0109)) (q (w 0x11c2035c31f065e 0x1e5424d835708ea 0x16d42e9811300d6 0xbac07283870ad2) (w 0x1d843fc88b90d1e 0x87c0f681010e9e 0x9b40a3811705b6 0x11e4217808904e6)))))) (q (q (q (q (q (w 0x2c404d8683054a 0x164463406b8132 0x11e40f0832f1082 0x16c43e4085885e) (w 0x21431580e90276 0x1ac271846d0a72 0x224341826d04e6 0x10bc08b821f0136)) (q (w 0x1d3c379800303da 0x1d8c23c80990162 0x1ce202dc72d0eb6 0x16c0af875b0042) (w 0x66a02dc74500de 0x6c0e281af04da 0x1ce422184290186 0x2c410f81010e9e))) (q (q (w 0x1d8c04888ca80d7 0x10a420c40c38e8a 0x37c027873902de 0x200434180c90186) (w 0x51c396876300d6 0x2c40bf81ed043e 0x16c28e87450132 0x3241ee804680b7)) (q (w 0x22413482750d06 0x14b43b1875b08f2 0x2c402d81490a3e 0x1c2c3a284330132) (w 0xf743cd808c80d7 0x222046c1490192 0x1d6c23c8275085e 0x1d1428f852d0ec6)))) (q (q (q (w 0x16c035808d0d06 0x1d3202dc0990162 0x1ae0d18023057a 0x13f40ac87190055) (w 0x20343bb89210c26 0xd9405982150aee 0xb7c15e83d90686 0xae0f684e30816)) (q (w 0x85407e804109f9 0x5f440685430eee 0x12ec2e786130c16 0x10613a81ed09c6) (w 0x51402f8285001d 0x2bc1fc806d067e 0xac3a68041077a 0x1d8c341827500a2))) (q (q (w 0x147c03580d90ec2 0x1d3c37980030a4a 0x1bc0a4870b00b6 0x14b43ad80990162) (w 0x99407d400f80de 0x24416380530ec2 0x1a3c3b184b901b6 0x6e43d5884b09d2)) (q (w 0xc06482a5056a 0x16c15b827909b6 0x2c40a3821f0eb6 0xbca015c099001e) (w 0x15dc40685b70c26 0x13a40b780b3042a 0x49413a873904fe 0x9e43798763009a))))) (q (q (q (q (w 0x1cb43ad805b056e 0x2c40a381ed043e 0xac3418099001e 0x4ba020c5170057) (w 0x1360b784590dd2 0x1f0c0f080610c55 0x244090829d0a76 0x1a442c08557009a)) (q (w 0x1ce413f816f08be 0xac05588e70d1e 0x51c10f80410ec2 0x9e4058874f0006) (w 0x16c00782b70132 0x1baa015c72d0eb6 0x9fc41a816f109e 0x1d843b184e30e72))) (q (q (w 0x1d6c00185250a3e 0x15b4045815b053e 0x3c04c805b0056 0x203448f83ec8057) (w 0x1dd40bc86130fa2 0x9d415b84db1002 0xb5c19988dc8083 0x148c3b0404d888a)) (q (w 0x1d8c10f81ed0082 0x16c01581290d06 0x1063968099001e 0x12e22282b70095) (w 0x15b431d80750f85 0xac222804b0082 0x16c0078279056e 0xdc321400f8132)))) (q (q (q (w 0x11a015c0430c8a 0x102201bc3dd04d2 0xa6c007808f0702 0x3c006800f011e) (w 0x943d0807a8083 0x7b408a83ee804b 0x2740cd404b843e 0x49c00d84630096)) (q (w 0x224321826d04e6 0x1914328842f08f2 0x3c021837d0c8e 0x87c02082c3039a) (w 0x16200dc00f0f26 0x12e1df88c7108a 0xa8c1fa803b00e5 0xe1c02481a70b46))) (q (q (w 0x21401281350096 0x14e42b385530b1a 0x224236863904da 0x10bc04d847909c6) (w 0x191c322865102fe 0x10c001835d06fa 0x10416181cd001e 0x6c120821f03da)) (q (w 0xc29580288007 0x14543274003801e 0x10c32286430042 0x1c8a00dc2c3039a) (w 0x147c39240258a3e 0x1e44012845f0502 0xb0c0e680430a2a 0x104001801b06fa))))))))) (q (q (q (q (q (q (q (w 0xe007800d001e 0x194200dc49500f9 0x3c224801b0056 0x3a00dc003092a) (w 0x3400d80030a32 0x88438e4003801e 0x1daa00dc003001f 0x35a012c2f105da)) (q (w 0xbd4012402b8262 0xc1ba871c804b 0xdbc38e403b8c9a 0x87c35040418006) (w 0x7b405f886104ea 0x42c03b81228093 0x146001834e8097 0x1cb2025c04b0b3d))) (q (q (w 0xc0078041023a 0x72007c6690ec6 0x167c063802f0506 0xa14088401d814e) (w 0x1ffc079801d01ce 0x5241fc810f0116 0x29c063804a803b 0x13a41418824805f)) (q (w 0x344302404b81c2 0x14c0b78435012a 0x2cc06380190e72 0xe5c0e3802f0096) (w 0x1d3c2928761003a 0x1d6c3b1805101b2 0xec020872d0292 0x117c09588548033)))) (q (q (q (w 0x91c126873900a6 0x1d3c3798091025a 0x76020872d01b2 0x3fc077811f09d1) (w 0xecc00e87390d22 0x124341801907be 0x1d8c02880d90036 0x5243ad80030e3a)) (q (w 0x6601d80410e5a 0x18ac3ad81e1001e 0x76020872d0a5a 0x1a404180c70fa9) (w 0x19419e801903b6 0x1cb400e815100a2 0x3e007803b0082 0x6c00780490d05))) (q (q (w 0x14b4001871d0ec6 0x1cb2007c0410e5a 0x3e00780410a3e 0x191a00cc00d0c95) (w 0x34321401b801a 0x1c540108712801b 0x7600780430006 0xdd407680210019)) (q (w 0x422006c00f003a 0x36006800f0006 0x3400c800305ce 0x1254013400d801e) (w 0x3c001803d001a 0x193a006c37b0007 0x4c3b2400f8a4a 0x7600986868033))))) (q (q (q (q (w 0x622010c0130e61 0xdfc00140278906 0x4c2928730805f 0xe0c00140198032) (w 0xf6009870e8077 0xe62020c0130cd9 0x46c06e4043874a 0x10d41aa84ec8093)) (q (w 0x137c2f5877708be 0x12e001822d087a 0x237417d82ff10ad 0x95404883b50486) (w 0x4bc04982b7088a 0x17cc04385430c8a 0x191c321843909be 0x18f419d8003045a))) (q (q (w 0x3a017c02f0076 0x104a007c03b0096 0x12e1c382a3115a 0xbc325800f0c85) (w 0x190400180130ca2 0xc01d86210076 0x3d2007c00306f6 0x32403c402f80ae)) (q (w 0xb201dc00f0006 0x19d2016c0c9054a 0x914075405186fe 0x20405d845709d6) (w 0x7b413a80bd042a 0x17cc40685eb0482 0x14e001822d09be 0x15e0318279002d)))) (q (q (q (w 0x8439280110cf1 0x128c16640118006 0x17400288d70556 0xae406583650c4e) (w 0x860018013001e 0x235a02cc2e50219 0x17415c80210896 0xc00784dd000a)) (q (w 0xb9413a867a8043 0x2034001822d0aca 0x1f3c2f585b70be6 0xc11684df0bd2) (w 0x17cc406804a80b7 0x8b426f85e90f9e 0x1fda025c4790006 0x7c0bf816908b6))) (q (q (w 0x34c02d8757003a 0x150c2ae835d001e 0x8b400984df0be6 0x13c19a401f8006) (w 0x2840cd80df035e 0xb6c22b80170fee 0xe405980bb028e 0x9d434c877d0cca)) (q (w 0xf14137877500a6 0x7c33e87490e7e 0x3c12080110042 0x1e142f98543101a) (w 0x8b400984df0bd2 0x38c05c401f8006 0xadc26d80050196 0x10740b788b0800b)))))) (q (q (q (q (q (w 0x84413a81790cf6 0xfb414f80b30cde 0x2034222804d059e 0x136c2f585b70be6) (w 0x4c0028057056e 0xbca002c00f0006 0x5bc13a88d5077a 0x3439186790076)) (q (w 0xb0c1208005039a 0x17ac2db85f3101a 0x8b426f85e90f0a 0x1cc2002c01f0006) (w 0xc009800506f6 0xba00fc52d000b 0x27c0fe8009097a 0x1e6c1b282db06d6))) (q (q (w 0x199433783bd0166 0x1cfc02982750976 0x17a43c2804b0cfa 0x5400f81cd02a6) (w 0x8b426f85f3101a 0x1429280030026 0x1d22004c2c3001e 0x243ab801d0206)) (q (w 0x20341ae80d3002a 0x4c26f85f30a86 0x142928003045a 0x13244774009801e) (w 0x2cc46a87ab077a 0x8b43fd866f02f2 0x7615b84db0006 0x9d433d842b0d09)))) (q (q (q (w 0x7340ad829f003a 0x17cc40682c30a5a 0x17a43c285eb0b6e 0x1494001822d09be) (w 0x242b6808b001e 0xa7c215401d800a 0x14b40e6815b021a 0x15b4045801d0032)) (q (w 0x16dc00283f10012 0xc11684df0bd6 0x1c8a002c00f0586 0x1421c800986f6) (w 0x10f40e6852d0006 0x161618003000a 0x17cc00680f90e49 0x17a43e785eb0b6e))) (q (q (w 0x76001822d09be 0x2200fc0590e91 0xc2f98543025e 0x36c09e80df0122) (w 0x1413c80c90f56 0x8b426f801d001e 0xf7402440098006 0x1d1c3518664803b)) (q (w 0x102010c003045a 0x12c253801905a2 0x137c2f487cf10c6 0x740108003045a) (w 0x14b415682b7039a 0x241f885250346 0xb0c11684df0bd6 0x3c002813d0192))))) (q (q (q (q (w 0x106c00140098006 0xb406d82f68033 0x136c13c82b70f56 0x1406484230032) (w 0x42002c009001e 0x203400a8525001a 0x8b400984df0be6 0xdc2b240098006)) (q (w 0x1400687470e5e 0x56007813d0192 0x16dc172800d0e45 0x14942f487cf0bd6) (w 0x137c2f9880d002a 0x1c9200cc003045a 0x149400c801d801a 0x137c2f9880d002a))) (q (q (w 0x260048003045a 0x2034006852d0021 0xc11684df0be6 0x12bc17580c08023) (w 0xf9c1f180430016 0x9a413680470ace 0x1594172850708a6 0x16dc002824102fe)) (q (w 0x17a43c287cf0bd6 0x150c001822d006a 0x138c2f9880d0d32 0x56007813d0192) (w 0xfc47282eb004d 0x9b40238567077a 0x1594172845304d2 0x16dc002824102fe)))) (q (q (q (w 0x1e143e785eb0eee 0xc11680350bd2 0x17cc40686990a86 0x66007813d0192) (w 0x3400c852d0e49 0x137c0048011092a 0x17cc00f8003045a 0x17a43e785eb0b6e)) (q (w 0xc116801309be 0x1594025882a8013 0x8b426f85f3101a 0x12c39b40118006) (w 0x17ac2db85f305ca 0x8b426f85e90f9e 0x149400e40218006 0x7600480210e8e))) (q (q (w 0xc425784fb0eb1 0x19bc1e783c90176 0x1d0c13a84bb017a 0x904008867d0e7e) (w 0x17a43c285eb0eee 0x203434c800903da 0x137c2f98543006a 0x2600e8003045a)) (q (w 0x137c02580150031 0x1c12008c003045a 0x74004801106fe 0x17cc00f8003000a) (w 0x17a43e785eb0b6e 0xc116801309be 0x4615e807e8013 0xc01485250e19))))))) (q (q (q (q (q (q (w 0x71c0114013800a 0x4e0068012802b 0xc1bf852d0399 0x2a00cc00d0052) (w 0x23241b6806d0fba 0x5e40598477015e 0x1fec337886f077a 0xdfc01e8275047e)) (q (w 0x141ae805101e2 0x17a43c285f3101a 0x34014800909b6 0x1a8c00c8495001e) (w 0x8b426f85eb0026 0x34014400b8006 0x4400a80f0801b 0x6424a86a3001a))) (q (q (w 0x1400780130016 0xc11684df0bd6 0xc002865b0012 0xc000800c800b) (w 0xe0018373000a 0x1600180070c7d 0x94a004c003041d 0xc202400b8006)) (q (w 0x3e00180a4801b 0x2b2008c00304bd 0xc00340138006 0xe00180d4800f) (w 0x5a00ac3bd03a5 0x1e443b040138026 0x77c0ee8538802f 0x7629587448033)))) (q (q (q (w 0x18aa00fc0670e39 0x3c0094021832a 0x1c02280b6801f 0x22011c0f70027) (w 0xd9449180cf001e 0x3e01180288013 0xc0413188c70031 0x118432b8521001a)) (q (w 0x1f3c2e285d30c1e 0x10a414a847902fe 0x90400180ed0036 0x3e007801306fa) (w 0x1adc13181df0015 0x138c214817f044a 0x11e422f82a700e2 0x3e00780288017))) (q (q (w 0x1ce200cc3830005 0x14b4325401b8a56 0x8e1c18007001e 0x5a000c001001d) (w 0x14b400740178a4a 0xa601984e4804f 0x3c011852b0eb5 0x1c3184023804e)) (q (w 0xb6003862e804f 0x1932017c0070c8d 0x14940064031800e 0xfc400b8383001e) (w 0x54013400d801e 0x15b40d280a90f36 0x1c0a68645020e 0x340118495001e))))) (q (q (q (q (w 0x1c0da4015805a 0x9040178249002a 0x10f422f81bf09ba 0x1ddc00c8435072e) (w 0x8c00680550bd6 0x1a6c1e940158706 0x10d445285d3075a 0xa9c131838d0f9e)) (q (w 0xc0414a80c50016 0xfc423c86b702fe 0x10dc22f84e3001e 0x5c439a400b8046) (w 0x1c425681f1070a 0x1ddc4108883016a 0x184c305880d0b6e 0x1a0c1de82750976))) (q (q (w 0x19a40a680a907f2 0x8c21b83970756 0x3c045852b0e9e 0x20140e780a2802f) (w 0x20fc44288c90ab2 0x1a0c23b83dd019a 0x22c15b839d11ca 0x17e43c2800f0ada)) (q (w 0x23c200cc023086a 0x9d4410886f02f2 0x3340148008804f 0xef422a80270d06) (w 0x14ac008814d0032 0x3c2b6808b056e 0x17e43c28605101a 0x82004c023086a)))) (q (q (q (w 0x23241dc817900c2 0x11dc1ee80cd107e 0xe7447286830286 0xc421b84f307e2) (w 0x15742b6808b056e 0x10d42fc87850c0a 0x46011800f0036 0x184027802b0c55)) (q (w 0x20fc14f83b9059a 0x1a0c0a1835b019a 0xd9401383430166 0x25c00883bd112a) (w 0x1e142cc80090cd2 0x17e42ff880d0a9a 0x22c00b84350c0a 0x8c1f8856d056e))) (q (q (w 0x2c00e800709e6 0x6c29580310e9e 0xc445a800f0482 0x3400780150a56) (w 0x7a000c0010013 0x1c5c00280010016 0x3400486db0e26 0xdcc000c00f01b2)) (q (w 0x41ba8030800b 0x941e34005800a 0x98c1368435114a 0x1adc1fe80c5054e) (w 0x117c23c817f0602 0xc01780ed086e 0x3c06c82410002 0x14011800d09c6)))))) (q (w 0xc1ba80008007 0x400386508003 0x1c00089068007 0x1428f8012800b) (w 0xc1be848c800b 0x2851b0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  intro h20 h27 h32 h42 h44 h58 h59 h96 h106 h114 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2754297 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z1312 u58 58),Z2551,Z3877⟩,⟨Z401,(R Z1605 u91 91),Z2815,Z3977⟩,⟨Z671,(R u101 Z1941 101),(R (R Z3184 u58 58) u64 64),Z4105⟩,⟨(R u27 Z954 27),(R u44 (R u42 Z2238 42) 44),Z3598,(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z44 1),(R u27 Z1397 27),Z2646,Z3906⟩,⟨Z486,(R u42 Z1726 42),(R Z2885 u64 64),(R Z4002 u114 114)⟩,⟨Z771,Z2019,(R u128 (R u96 Z3303 96) 128),Z4132⟩,⟨(R u85 Z1064 85),(R u42 Z2341 42),Z3756,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1481 85),(R u20 Z2667 20),Z3931⟩,⟨Z534,Z1814,(R u121 Z2937 121),Z4038⟩,⟨(R u96 Z811 96),Z2061,Z3337,Z4149⟩,⟨Z1129,Z2388,Z3786,Z1129⟩⟩,⟨⟨Z180,(R u96 Z1539 96),Z2765,Z3952⟩,⟨(R Z614 u108 108),(R u101 Z1895 101),(R Z3102 u108 108),Z4086⟩,⟨(R u85 (R u65 Z868 65) 85),Z2214,Z3521,Z4165⟩,⟨(R u20 Z1201 20),Z2420,Z3835,(R u20 Z1201 20)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1336,(R Z2567 u58 58),Z3881⟩,⟨(R u65 Z434 65),(R u128 (R u96 Z1648 96) 128),Z2830,Z3983⟩,⟨Z703,(R u37 Z1969 37),(R (R Z3233 u59 59) u64 64),Z4110⟩,⟨(R u20 Z990 20),(R u44 Z2243 44),Z3644,(R u20 Z990 20)⟩⟩,⟨⟨(R u65 Z65 65),(R u27 Z1404 27),(R u20 Z2651 20),Z3914⟩,⟨Z497,(R (R Z1762 u106 106) u114 114),(R u57 Z2925 57),Z4006⟩,⟨Z777,Z2028,(R u128 (R u96 Z3308 96) 128),Z4136⟩,⟨(R u85 Z1069 85),(R u42 Z2346 42),Z3762,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1510,Z2690,Z3935⟩,⟨Z545,Z1854,(R u121 Z2942 121),Z4043⟩,⟨Z816,(R u57 (R u42 Z2074 42) 57),Z3427,Z4153⟩,⟨(R u21 Z1144 21),Z2398,Z3810,(R u21 Z1144 21)⟩⟩,⟨⟨Z284,Z1553,Z2770,Z3958⟩,⟨Z619,(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57),Z4090⟩,⟨(R u20 Z894 20),(R Z2220 u108 108),Z3563,(R u20 Z894 20)⟩,⟨(R Z1231 u84 84),Z2427,Z3858,(R Z1231 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1340,(R Z2618 u59 59),Z3885⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),Z2850,Z3992⟩,⟨Z720,(R u101 Z1986 101),(R u128 Z3245 128),Z4124⟩,⟨(R u20 Z1011 20),(R u101 Z2313 101),Z3663,(R u20 Z1011 20)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1433 96),(R u20 Z2656 20),Z3919⟩,⟨(R Z510 u106 106),Z1787,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4011⟩,⟨Z788,Z2042,Z3321,Z4140⟩,⟨(R u21 Z1080 21),Z2365,Z3773,(R u21 Z1080 21)⟩⟩,⟨⟨(R u20 Z151 20),Z1520,(R u37 (R u21 Z2710 21) 37),Z3939⟩,⟨(R Z559 u91 91),(R Z1869 u108 108),(R u121 Z2979 121),Z4047⟩,⟨Z821,(R u44 (R u42 Z2118 42) 44),Z3467,Z4157⟩,⟨(R u85 Z1168 85),Z2404,Z3823,(R u85 Z1168 85)⟩⟩,⟨⟨Z308,(R u27 Z1570 27),Z2778,Z3964⟩,⟨Z647,(R u37 Z1910 37),(R u121 Z3138 121),Z4096⟩,⟨(R u20 Z899 20),(R u44 (R u42 Z2225 42) 44),Z3569,(R u20 Z899 20)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2435,Z3862,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R u27 Z1366 27) u59 59),Z2642,Z3898⟩,⟨(R u42 Z475 42),(R u101 (R u65 Z1698 65) 101),Z2863,Z3998⟩,⟨Z736,(R u101 Z1997 101),(R u128 Z3295 128),Z4128⟩,⟨(R u21 Z1049 21),Z2332,Z3710,(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1452 21),(R u20 Z2662 20),Z3926⟩,⟨(R u27 Z520 27),Z1800,(R u121 Z2933 121),Z4015⟩,⟨Z805,Z2050,Z3327,(R Z4145 u114 114)⟩,⟨(R u85 Z1107 85),(R Z2380 u106 106),Z3778,(R u85 Z1107 85)⟩⟩,⟨⟨Z172,(R u96 Z1529 96),(R u101 (R u85 Z2736 85) 101),Z3944⟩,⟨Z593,(R u101 Z1890 101),(R u121 Z3037 121),Z4080⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 Z2135 42),Z3510,Z4161⟩,⟨Z1180,Z2413,Z3829,Z1180⟩⟩,⟨⟨(R Z349 u69 69),(R u96 Z1582 96),Z2811,Z3972⟩,⟨(R Z665 u69 69),(R u101 Z1934 101),(R (R Z3179 u58 58) u64 64),Z4100⟩,⟨Z936,(R u44 (R u42 Z2234 42) 44),Z3575,Z936⟩,⟨Z1288,(R Z2483 u108 108),Z3873,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1313 u58 58),(R Z2562 u58 58),Z3878⟩,⟨Z404,(R u128 (R u96 Z1639 96) 128),Z2823,Z3978⟩,⟨Z681,Z1957,Z3209,(R Z4106 u114 114)⟩,⟨Z981,(R u44 (R u42 Z2239 42) 44),Z3602,Z981⟩⟩,⟨⟨(R u65 Z62 65),(R u27 Z1398 27),Z2647,Z3908⟩,⟨Z488,(R u42 Z1729 42),(R u128 Z2902 128),Z4003⟩,⟨Z772,Z2020,(R u128 (R u96 Z3305 96) 128),(R Z4133 u114 114)⟩,⟨(R u85 Z1065 85),(R u42 Z2342 42),Z3758,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,Z2678,(R Z3932 u114 114)⟩,⟨Z539,Z1818,(R u121 Z2938 121),Z4040⟩,⟨(R u96 Z813 96),Z2064,Z3339,Z4150⟩,⟨(R u21 Z1130 21),Z2390,Z3787,(R u21 Z1130 21)⟩⟩,⟨⟨Z182,(R u96 Z1540 96),Z2766,(R Z3953 u114 114)⟩,⟨(R Z615 u108 108),(R u101 Z1896 101),(R u57 Z3106 57),(R Z4087 u114 114)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2217 u108 108),Z3522,Z4166⟩,⟨(R u96 Z1216 96),Z2421,Z3839,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1337,Z2594,Z3882⟩,⟨(R u65 Z437 65),(R u128 (R u96 Z1651 96) 128),Z2837,Z3984⟩,⟨Z704,(R u37 Z1970 37),(R (R Z3234 u59 59) u64 64),Z4111⟩,⟨(R u20 Z991 20),Z2276,Z3645,(R u20 Z991 20)⟩⟩,⟨⟨(R u65 Z67 65),(R u20 Z1408 20),Z2652,Z3915⟩,⟨Z499,(R (R Z1763 u106 106) u114 114),(R u57 Z2926 57),Z4008⟩,⟨Z779,Z2029,(R u128 (R u96 Z3309 96) 128),Z4137⟩,⟨(R u85 Z1073 85),(R u42 Z2348 42),Z3763,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1517,(R (R Z2695 u84 84) u114 114),Z3936⟩,⟨Z547,(R Z1865 u108 108),(R u121 Z2944 121),Z4044⟩,⟨Z818,(R u121 Z2102 121),Z3430,Z4154⟩,⟨(R u85 Z1159 85),Z2399,Z3816,(R u85 Z1159 85)⟩⟩,⟨⟨Z288,(R u27 Z1565 27),Z2771,Z3959⟩,⟨Z621,Z1905,(R u57 Z3118 57),Z4092⟩,⟨(R u20 Z896 20),(R Z2221 u108 108),Z3564,(R u20 Z896 20)⟩,⟨Z1235,Z2431,Z3859,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u27 Z1363 27) u59 59),(R Z2619 u59 59),Z3886⟩,⟨Z465,(R u37 (R u1 Z1677 1) 37),Z2856,Z3993⟩,⟨Z721,(R u101 Z1987 101),Z3263,(R Z4125 u114 114)⟩,⟨(R u20 Z1013 20),(R u101 Z2317 101),Z3665,(R u20 Z1013 20)⟩⟩,⟨⟨(R u65 Z71 65),Z1436,(R u20 Z2657 20),Z3920⟩,⟨Z512,Z1796,(R u121 Z2930 121),Z4012⟩,⟨Z792,Z2043,Z3322,(R Z4141 u114 114)⟩,⟨(R u21 Z1081 21),Z2370,Z3774,(R u21 Z1081 21)⟩⟩,⟨⟨(R u20 Z158 20),(R Z1521 u32 32),(R u37 (R u21 Z2716 21) 37),Z3940⟩,⟨Z565,(R Z1870 u108 108),(R u121 Z3027 121),Z4048⟩,⟨(R u96 Z822 96),(R u44 (R u42 Z2128 42) 44),Z3473,Z4158⟩,⟨(R u85 Z1169 85),Z2406,Z3826,(R u85 Z1169 85)⟩⟩,⟨⟨Z309,(R u27 Z1571 27),(R Z2801 u114 114),Z3968⟩,⟨Z648,(R u37 Z1911 37),Z3158,Z4097⟩,⟨Z903,(R u44 (R u42 Z2226 42) 44),Z3570,Z903⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2437,Z3864,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u27 Z1367 27) u59 59),Z2643,Z3899⟩,⟨Z476,(R u101 (R u65 Z1703 65) 101),(R Z2880 u64 64),Z3999⟩,⟨Z747,(R u101 Z1998 101),(R u128 (R u96 Z3297 96) 128),Z4129⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u42 Z2335 42),Z3712,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1456 21),(R u20 Z2663 20),Z3927⟩,⟨(R u27 Z524 27),Z1801,(R u121 Z2934 121),Z4016⟩,⟨Z808,Z2054,Z3328,(R Z4146 u114 114)⟩,⟨(R u85 Z1108 85),(R Z2381 u106 106),Z3780,(R u85 Z1108 85)⟩⟩,⟨⟨Z174,Z1533,(R u101 (R u85 Z2742 85) 101),Z3948⟩,⟨Z594,(R u101 Z1891 101),(R u121 Z3039 121),Z4083⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u42 Z2142 42) u58 58),Z3512,Z4162⟩,⟨Z1182,Z2414,Z3830,Z1182⟩⟩,⟨⟨(R Z350 u69 69),(R u96 Z1583 96),Z2812,(R Z3973 u114 114)⟩,⟨(R Z668 u69 69),(R u101 Z1936 101),(R (R Z3180 u58 58) u64 64),Z4101⟩,⟨(R u27 (R u20 Z941 20) 27),(R u44 (R u42 Z2235 42) 44),Z3577,(R u27 (R u20 Z941 20) 27)⟩,⟨Z1305,Z2488,Z3874,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1314 u58 58),(R Z2563 u58 58),Z3879⟩,⟨Z405,(R u128 (R u96 Z1645 96) 128),Z2824,Z3979⟩,⟨Z694,Z1958,Z3211,Z4107⟩,⟨(R (R Z983 u84 84) u91 91),(R u44 Z2241 44),Z3610,(R (R Z983 u84 84) u91 91)⟩⟩,⟨⟨(R u65 Z63 65),(R u27 (R u20 Z1402 20) 27),Z2648,Z3909⟩,⟨Z491,(R u42 Z1732 42),Z2908,Z4004⟩,⟨Z773,Z2025,(R u128 (R u96 Z3306 96) 128),Z4134⟩,⟨(R u85 Z1066 85),Z2343,Z3759,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1506,Z2679,Z3933⟩,⟨Z542,Z1850,(R u121 Z2940 121),Z4041⟩,⟨Z814,(R u57 (R u42 Z2067 42) 57),Z3341,Z4151⟩,⟨(R u21 Z1131 21),Z2392,Z3789,(R u21 Z1131 21)⟩⟩,⟨⟨Z185,(R u96 Z1542 96),Z2767,Z3954⟩,⟨(R Z616 u108 108),(R u101 Z1898 101),(R u57 Z3111 57),(R Z4088 u114 114)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2218 u108 108),Z3524,Z4167⟩,⟨(R u96 Z1222 96),Z2425,Z3841,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1338,(R Z2615 u59 59),Z3883⟩,⟨(R u65 Z443 65),(R u96 Z1653 96),Z2838,Z3989⟩,⟨Z718,(R u37 Z1972 37),(R (R Z3236 u59 59) u64 64),Z4112⟩,⟨(R u20 Z994 20),(R u37 Z2278 37),Z3649,(R u20 Z994 20)⟩⟩,⟨⟨(R u65 Z68 65),(R u20 Z1409 20),Z2653,Z3916⟩,⟨Z502,Z1765,(R u57 Z2927 57),Z4009⟩,⟨Z781,Z2030,(R u128 (R u96 Z3310 96) 128),Z4138⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2349,Z3764,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z139,Z1518,(R (R Z2696 u84 84) u114 114),Z3937⟩,⟨Z551,(R Z1866 u108 108),(R u121 Z2973 121),Z4045⟩,⟨(R u96 Z819 96),(R u121 Z2106 121),Z3439,Z4155⟩,⟨(R u85 Z1166 85),Z2401,Z3817,(R u85 Z1166 85)⟩⟩,⟨⟨Z291,(R u27 Z1566 27),Z2776,Z3960⟩,⟨Z622,(R u37 Z1907 37),(R u57 Z3124 57),Z4094⟩,⟨(R u20 Z897 20),Z2222,Z3566,(R u20 Z897 20)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2432,Z3860,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u27 Z1364 27) u59 59),Z2630,Z3896⟩,⟨(R u42 Z469 42),(R u37 (R u1 Z1678 1) 37),Z2859,Z3994⟩,⟨Z723,(R u101 Z1995 101),(R u128 Z3291 128),Z4126⟩,⟨(R u20 Z1014 20),Z2325,Z3668,(R u20 Z1014 20)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1439 96),Z2658,Z3921⟩,⟨(R u27 Z515 27),Z1797,(R u121 Z2931 121),Z4013⟩,⟨(R Z798 u32 32),Z2048,Z3323,(R Z4143 u114 114)⟩,⟨(R u21 Z1085 21),Z2375,Z3775,(R u21 Z1085 21)⟩⟩,⟨⟨(R u20 Z160 20),(R Z1524 u32 32),(R u37 (R u21 Z2719 21) 37),Z3941⟩,⟨Z567,(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121),Z4049⟩,⟨Z830,(R u44 (R u42 Z2130 42) 44),Z3508,Z4159⟩,⟨(R u85 Z1170 85),Z2409,Z3827,(R u85 Z1170 85)⟩⟩,⟨⟨Z331,(R u27 Z1572 27),(R Z2802 u114 114),Z3969⟩,⟨Z651,(R u37 Z1913 37),Z3167,Z4098⟩,⟨Z926,(R u44 (R u42 Z2227 42) 44),Z3572,Z926⟩,⟨(R u121 Z1268 121),(R Z2459 u64 64),Z3866,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1394,Z2644,Z3901⟩,⟨(R u42 Z478 42),(R u101 (R u65 Z1704 65) 101),(R Z2881 u64 64),Z4000⟩,⟨Z749,Z2009,(R u128 (R u96 Z3299 96) 128),Z4130⟩,⟨(R u85 Z1060 85),Z2339,Z3713,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1470,(R u20 Z2665 20),Z3928⟩,⟨(R u27 Z529 27),Z1808,(R u121 Z2935 121),Z4036⟩,⟨(R u96 Z809 96),Z2055,Z3331,(R Z4147 u114 114)⟩,⟨(R u85 Z1110 85),Z2382,Z3783,(R u85 Z1110 85)⟩⟩,⟨⟨Z176,(R u96 Z1537 96),(R u101 (R u85 Z2745 85) 101),Z3949⟩,⟨Z612,(R u101 Z1892 101),Z3052,Z4084⟩,⟨(R u21 (R u1 Z849 1) 21),Z2170,Z3515,Z4163⟩,⟨(R u20 Z1189 20),Z2415,Z3832,(R u20 Z1189 20)⟩⟩,⟨⟨Z379,(R u96 Z1587 96),Z2813,Z3974⟩,⟨(R Z669 u69 69),(R u101 Z1937 101),(R (R Z3181 u58 58) u64 64),Z4102⟩,⟨(R u27 (R u20 Z944 20) 27),(R u44 (R u42 Z2236 42) 44),Z3579,(R u27 (R u20 Z944 20) 27)⟩,⟨(R Z1310 u58 58),(R u57 Z2490 57),Z3875,(R Z1310 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1335,(R Z2565 u58 58),Z3880⟩,⟨(R u1 Z408 1),(R u128 (R u96 Z1647 96) 128),Z2829,Z3980⟩,⟨Z698,(R u37 Z1960 37),(R (R Z3232 u59 59) u64 64),Z4109⟩,⟨(R (R Z984 u84 84) u91 91),(R u44 Z2242 44),Z3620,(R (R Z984 u84 84) u91 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u27 (R u20 Z1403 20) 27),Z2649,Z3913⟩,⟨Z496,Z1751,(R u57 Z2923 57),Z4005⟩,⟨Z775,Z2026,(R u128 Z3307 128),Z4135⟩,⟨(R u85 Z1068 85),Z2345,Z3761,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1507,Z2681,Z3934⟩,⟨Z543,Z1851,(R u121 Z2941 121),(R Z4042 u114 114)⟩,⟨(R u96 Z815 96),(R u57 (R u42 Z2070 42) 57),Z3399,Z4152⟩,⟨(R u21 Z1133 21),Z2394,Z3792,(R u21 Z1133 21)⟩⟩,⟨⟨Z261,Z1551,Z2768,Z3957⟩,⟨(R Z617 u108 108),(R u101 Z1901 101),(R u57 Z3112 57),Z4089⟩,⟨Z883,(R Z2219 u108 108),Z3525,Z883⟩,⟨(R u96 Z1228 96),Z2426,Z3854,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1339,(R Z2616 u59 59),Z3884⟩,⟨Z455,(R u37 (R u1 Z1666 1) 37),Z2849,Z3990⟩,⟨Z719,(R u101 Z1985 101),(R Z3237 u59 59),Z4113⟩,⟨(R u20 Z997 20),(R u101 Z2311 101),Z3661,(R u20 Z997 20)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1432 96),(R u20 Z2654 20),Z3918⟩,⟨(R Z507 u106 106),Z1773,(R u57 Z2928 57),Z4010⟩,⟨Z786,Z2031,(R u128 Z3311 128),Z4139⟩,⟨(R u21 Z1078 21),Z2359,Z3769,(R u21 Z1078 21)⟩⟩,⟨⟨Z141,Z1519,Z2700,Z3938⟩,⟨Z556,(R Z1868 u108 108),(R u121 Z2976 121),Z4046⟩,⟨(R u96 Z820 96),(R u121 Z2109 121),Z3456,Z4156⟩,⟨(R u85 Z1167 85),Z2402,Z3820,(R u85 Z1167 85)⟩⟩,⟨⟨Z305,Z1569,Z2777,Z3962⟩,⟨Z645,(R u37 Z1908 37),(R u121 Z3137 121),Z4095⟩,⟨(R u20 Z898 20),(R u44 (R u42 Z2224 42) 44),Z3568,(R u20 Z898 20)⟩,⟨(R u57 Z1242 57),Z2433,Z3861,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u27 Z1365 27) u59 59),Z2641,Z3897⟩,⟨(R u42 Z472 42),(R u101 (R u65 Z1692 65) 101),Z2862,Z3997⟩,⟨Z724,(R u101 Z1996 101),(R u128 (R u96 Z3294 96) 128),Z4127⟩,⟨(R u20 Z1015 20),Z2329,Z3670,(R u20 Z1015 20)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1449 21),(R u20 Z2660 20),Z3923⟩,⟨(R u27 Z518 27),Z1799,(R u121 Z2932 121),Z4014⟩,⟨Z804,Z2049,Z3325,(R Z4144 u114 114)⟩,⟨(R u85 Z1103 85),(R Z2378 u106 106),Z3776,(R u85 Z1103 85)⟩⟩,⟨⟨(R u20 Z161 20),(R u96 Z1527 96),(R u37 (R u21 Z2720 21) 37),Z3942⟩,⟨Z586,(R u101 Z1889 101),(R u121 Z3036 121),Z4079⟩,⟨(R u21 (R u1 Z836 1) 21),(R u44 (R u42 Z2132 42) 44),Z3509,Z4160⟩,⟨(R u85 Z1171 85),Z2412,Z3828,(R u85 Z1171 85)⟩⟩,⟨⟨Z344,(R Z1577 u32 32),Z2806,Z3971⟩,⟨Z656,(R u101 Z1932 101),Z3178,Z4099⟩,⟨(R (R Z932 u84 84) u114 114),(R u44 Z2228 44),Z3574,(R (R Z932 u84 84) u114 114)⟩,⟨(R u121 Z1271 121),(R u128 Z2469 128),Z3868,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u27 (R u20 Z1396 20) 27),Z2645,Z3905⟩,⟨(R u42 Z479 42),Z1712,(R Z2884 u64 64),(R Z4001 u114 114)⟩,⟨Z763,Z2011,(R u128 (R u96 Z3300 96) 128),Z4131⟩,⟨(R u85 Z1062 85),(R u42 Z2340 42),Z3752,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1475 85),(R u20 Z2666 20),Z3930⟩,⟨(R u27 Z531 27),Z1811,(R u121 Z2936 121),Z4037⟩,⟨Z810,Z2060,Z3333,Z4148⟩,⟨(R u85 Z1112 85),Z2385,Z3784,(R u85 Z1112 85)⟩⟩,⟨⟨Z178,(R u96 Z1538 96),Z2764,Z3951⟩,⟨(R Z613 u108 108),(R u101 Z1894 101),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4085⟩,⟨(R u85 (R u65 Z862 65) 85),(R u44 Z2179 44),Z3517,Z4164⟩,⟨(R u20 Z1195 20),Z2417,Z3833,(R u20 Z1195 20)⟩⟩,⟨⟨Z385,(R u96 Z1588 96),Z2814,Z3976⟩,⟨(R Z670 u69 69),(R u101 Z1938 101),(R Z3183 u58 58),Z4104⟩,⟨(R u27 (R u20 Z945 20) 27),(R u44 (R u42 Z2237 42) 44),Z3591,(R u27 (R u20 Z945 20) 27)⟩,⟨(R Z1311 u58 58),Z2511,Z3876,(R Z1311 u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
