import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 35736342749201) (lf 139654620758136) (lf 35736342749201) (lf 35736342749201)) (lf 97926681115943859833552900) (lf 125909316706469)) (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (lf 10920940888539839889416) (lf 1925327) (lf 130307497500845)) (node (node (lf 46731190542357) (lf 116558836432926) (lf 46731190542357) (lf 46731190542357)) (lf 11879702673) (lf 121510599237829) (lf 2072701)) (node (node (lf 119309428007049) (lf 123158187999296) (lf 119309428007049) (lf 119309428007049)) (lf 68723570860061) (lf 105181121517887267174711324) (lf 3375385))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 98530627489893313900199942) (lf 1044962122311188646)) (node (node (lf 95118293082253) (lf 105562780467216) (lf 95118293082253) (lf 95118293082253)) (lf 483373) (lf 15906480325) (lf 16040730801)) (node (node (lf 99516339658901) (lf 13422362659) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 999917878962176150) (lf 17114833089)) (node (node (lf 120409073885339) (lf 16644595832) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971869) (lf 53332690034775) (lf 3260711))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (lf 88255274414894044026257412) (lf 44535120437257) (lf 128108608659625)) (node (node (lf 44533509398541) (lf 116558433779736) (lf 44533509398541) (lf 44533509398541)) (lf 3288702989) (lf 16040714383) (lf 1126034062429536434)) (node (node (lf 30238247673863) (lf 136350717116456) (lf 30238247673863) (lf 30238247673863)) (lf 3691307031) (lf 119311307448473) (lf 3227907)) (node (node (lf 121508719730829) (lf 126458065109076) (lf 121508719730829) (lf 121508719730829)) (lf 96114251527134608856891422) (lf 140202699579599) (lf 3260721))) (node (node (node (lf 40133852209159) (lf 3195245) (lf 40133852209159) (lf 40133852209159)) (lf 30239321546759) (lf 8560262138234951729288) (lf 893035)) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (lf 91277957943850287122137102) (lf 14027399313) (lf 1040439)) (node (node (lf 1253401) (lf 13422362678) (lf 1253401) (lf 1253401)) (lf 4094124059) (lf 14698569883) (lf 3260685)) (node (node (lf 88521357582479) (lf 139653010145376) (lf 88521357582479) (lf 88521357582479)) (lf 1597507) (lf 1585320401323032608) (lf 3277117)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (lf 35736342732825) (lf 125908377215173) (lf 9003074085041039229092)) (node (node (lf 110511187370117) (lf 3391869) (lf 110511187370117) (lf 110511187370117)) (lf 101716168335525) (lf 1679437) (lf 13503584176538449985582)) (node (node (lf 29139004465157) (lf 126454441230366) (lf 29139004465157) (lf 29139004465157)) (lf 11879686289) (lf 8117540287063797563540) (lf 208915598639164)) (node (node (lf 7969822186296669536392) (lf 15772155968) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738221912093) (lf 139103053766813) (lf 3490073))) (node (node (node (lf 78582687194285503361908741) (lf 3391829) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 319523) (lf 113812943986823) (lf 57731273498665)) (node (node (lf 1171471) (lf 125353990062096) (lf 1171471) (lf 1171471)) (lf 876591) (lf 7449747535) (lf 1908913)) (node (node (lf 117110136316053) (lf 15301640227) (lf 117110136316053) (lf 117110136316053)) (lf 101716973740181) (lf 123709622509781) (lf 2089153)) (node (node (lf 981886983952621714) (lf 17047249022) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298023808193998979228) (lf 69825498701911) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (lf 125906229469349) (lf 12101532530700077023240) (lf 136904835915977)) (node (node (lf 82209907429036952849072136) (lf 126454038577176) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685025453) (lf 53331750395977) (lf 16980549861)) (node (node (lf 30238650327047) (lf 109963242962996) (lf 30238650327047) (lf 30238650327047)) (lf 136902151184565) (lf 9150593986187843141784) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 138552693194836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200551768223) (lf 9371954918371161194702) (lf 3424565))) (node (node (node (lf 40133852209157) (lf 3162479) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 745549) (lf 1925347)) (node (node (lf 12013723795) (lf 125354795368476) (lf 12013723795) (lf 12013723795)) (lf 11745419407) (lf 14698602707) (lf 2039929)) (node (node (lf 1261021641035644936) (lf 15301640246) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685107355) (lf 53332555817045) (lf 3244303)) (node (node (lf 105014032031887) (lf 138553766936676) (lf 105014032031887) (lf 105014032031887)) (lf 1630403) (lf 15101305041) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 117111747289221) (lf 9003074085041038983332)) (node (node (lf 110512261177481) (lf 3539325) (lf 110512261177481) (lf 110512261177481)) (lf 97318121808009) (lf 5436448781) (lf 17114718383)) (node (node (lf 83418980840616371454885892) (lf 138549069316126) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550840499) (lf 9003002018649834291348) (lf 16980353213)) (node (node (lf 10404368998033204142098) (lf 13422362691) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570745373) (lf 139103053717709) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (lf 1859747) (lf 127008023109831) (lf 66527500738633)) (node (node (lf 87420906365063) (lf 139647641436176) (lf 87420906365063) (lf 87420906365063)) (lf 1532077) (lf 14027448519) (lf 2007251)) (node (node (lf 117110136283269) (lf 1925283) (lf 117110136283269) (lf 117110136283269)) (lf 103915996881045) (lf 123709622509769) (lf 2072769)) (node (node (lf 85837127537679366701088780) (lf 125357748158536) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 69823350956091) (lf 105785658223678075989245982) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3391845) (lf 13355835527) (lf 13355835527)) (lf 125905692565637) (lf 110514274869385) (lf 15638241481)) (node (node (lf 7674638247921714299016) (lf 86871887822876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906349229) (lf 123709085573321) (lf 16443547829)) (node (node (lf 87421443301511) (lf 125356405981236) (lf 87421443301511) (lf 87421443301511)) (lf 136902151184553) (lf 6376087579) (lf 3449251)) (node (node (lf 52231030431767) (lf 15772336214) (lf 52231030431767) (lf 52231030431767)) (lf 1144019871287591070) (lf 53332690051153) (lf 3359031))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 745539) (lf 68726792429613)) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (lf 35737416622097) (lf 1744981) (lf 16712016057)) (node (node (lf 101715094462613) (lf 16643981366) (lf 101715094462613) (lf 101715094462613)) (lf 16845889723) (lf 53332555767885) (lf 3195157)) (node (node (lf 8191210140627843104910) (lf 138553901154406) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 46734412161093) (lf 1876069) (lf 3506497)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (lf 88521357631633) (lf 8412634141899923931268) (lf 127008828350631)) (node (node (lf 9887797121270329483268) (lf 83572547584016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118005452542083208) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 99516339626131) (lf 12885426211) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 119311441649815) (lf 17114816735)) (node (node (lf 102815008792731) (lf 15301640259) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021045) (lf 9298167940976811344028) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3178845) (lf 13221666949) (lf 13221666949)) (lf 55528894308389) (lf 8486466157489704943750) (lf 13282196222757368004648)) (node (node (lf 113811198828687) (lf 10200989720) (lf 113811198828687) (lf 113811198828687)) (lf 1053944579064430754) (lf 16040714439) (lf 2056371)) (node (node (lf 30238247673875) (lf 17046683683) (lf 30238247673875) (lf 30238247673875)) (lf 9002839869819446395028) (lf 119311441666201) (lf 1843393)) (node (node (lf 88521223397525) (lf 136352864600136) (lf 88521223397525) (lf 88521223397525)) (lf 35738356146207) (lf 123710025162911) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 3539301) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8412526037914533249156) (lf 128106595131529) (lf 128108474212521)) (node (node (lf 1204243) (lf 10469425180) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 14027432137) (lf 991319)) (node (node (lf 118208171532423) (lf 139650057355316) (lf 118208171532423) (lf 118208171532423)) (lf 1116998273120764072) (lf 14832853147) (lf 3383707)) (node (node (lf 86441664369572614550765582) (lf 126458870415456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1441187619047702560) (lf 12986944728738600452128) (lf 3359035))) (node (node (node (lf 110510650499207) (lf 3424633) (lf 110510650499207) (lf 110510650499207)) (lf 26940786647049) (lf 1794253) (lf 15906676941)) (node (node (lf 29139004465171) (lf 10603642910) (lf 29139004465171) (lf 29139004465171)) (lf 11215841098488869093392) (lf 186923151433748) (lf 17114816731)) (node (node (lf 101715631349909) (lf 13087801408) (lf 101715631349909) (lf 101715631349909)) (lf 1548349) (lf 53332555702301) (lf 3162391)) (node (node (lf 35736342749213) (lf 16912449643) (lf 35736342749213) (lf 35736342749213)) (lf 55531042086981) (lf 1603340847951945796) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 53328528793617) (lf 139654889193596) (lf 53328528793617) (lf 53328528793617)) (lf 117111747322053) (lf 128108474179749)) (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929608) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 29138736029701) (lf 117658348077086) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 119311307415701) (lf 68726792364093)) (node (node (lf 6789122479188201341064) (lf 125357211287616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738221977645) (lf 123709890978005) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3260753) (lf 4630585349) (lf 4630585349)) (lf 8265006124671624773784) (lf 98531217821735768159698950) (lf 1071984270166769830)) (node (node (lf 112710479126669) (lf 109960827043856) (lf 112710479126669) (lf 112710479126669)) (lf 876589) (lf 13758931085) (lf 1941713)) (node (node (lf 117108525703317) (lf 14227767331) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136010772) (lf 972895731106496662) (lf 2089209)) (node (node (lf 102815008776339) (lf 16912449603) (lf 102815008776339) (lf 102815008776339)) (lf 9298023808194401697964) (lf 69825498701915) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3342687) (lf 1543626759) (lf 1543626759)) (lf 99517413531813) (lf 12101532530700077023300) (lf 16712016103)) (node (node (lf 44533509398537) (lf 117657945423896) (lf 44533509398537) (lf 44533509398537)) (lf 7315267629) (lf 1712209) (lf 16712114405)) (node (node (lf 47830433718279) (lf 139649252048936) (lf 47830433718279) (lf 47830433718279)) (lf 1396149973036613654) (lf 136903762026649) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 14227955796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 96114251527134608588390430) (lf 122609976598687) (lf 3309873))) (node (node (node (lf 40134925950983) (lf 3244397) (lf 40134925950983) (lf 40134925950983)) (lf 56628540153895) (lf 8560262142083443769480) (lf 909419)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 14430150867) (lf 843863)) (node (node (lf 18143619751945) (lf 14227767350) (lf 18143619751945) (lf 18143619751945)) (lf 4228341787) (lf 16846119067) (lf 3326221)) (node (node (lf 105014166282391) (lf 126459138850916) (lf 105014166282391) (lf 105014166282391)) (lf 565315) (lf 15101321437) (lf 3162431)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (lf 53328528777241) (lf 117111478853765) (lf 8707908163813707907236)) (node (node (lf 110512261111941) (lf 3416479) (lf 110512261111941) (lf 110512261111941)) (lf 101716705222823) (lf 5436448837) (lf 17114718439)) (node (node (lf 46732801187861) (lf 10604077086) (lf 46732801187861) (lf 46732801187861)) (lf 12953460905) (lf 9003002018649834406036) (lf 1711436585126035516)) (node (node (lf 7969822190145161576584) (lf 136352327729216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723839311917) (lf 123709890928845) (lf 3522841))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (lf 1351843) (lf 127008023060679) (lf 66527500755017)) (node (node (lf 9961593097067841052678) (lf 15771762704) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 876603) (lf 5436465167) (lf 1071986469257216176)) (node (node (lf 99516339626117) (lf 15302156388) (lf 99516339626117) (lf 99516339626117)) (lf 103915996995749) (lf 119311441764553) (lf 2072825)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 69825498701903) (lf 3506473))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (lf 125905424130181) (lf 12101532530700077006856) (lf 136904835915945)) (node (node (lf 97317584773257) (lf 136349643374616) (lf 97317584773257) (lf 97317584773257)) (lf 12684992677) (lf 53331750395921) (lf 16980549845)) (node (node (lf 84023517546408279781031942) (lf 116560312827956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101716973658265) (lf 9150593986187708924056) (lf 3326211)) (node (node (lf 8117414157133615890572) (lf 139652204838996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 864796144299262110) (lf 9371954918371161129118) (lf 3473717))) (node (node (node (lf 40134925950981) (lf 3211631) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774343) (lf 876621) (lf 2056427)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 14430134419) (lf 25233924200)) (node (node (lf 1261025489527685128) (lf 15435874358) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16845873339) (lf 68725987057755) (lf 3293455)) (node (node (lf 7010483411371519295630) (lf 139653278580836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1728707) (lf 8302034753247350751392) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (lf 53330676293657) (lf 125908377182341) (lf 1892455)) (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (lf 101716168319113) (lf 6241755205) (lf 140203773452495)) (node (node (lf 86321931657363) (lf 139648580960286) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 1761367) (lf 9335178535360133824700)) (node (node (lf 10404369013426366930962) (lf 14227767363) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 95507501207548606221221916) (lf 121510330736797) (lf 3391773))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 127008023044231) (lf 66527500738601)) (node (node (lf 96217938927759) (lf 85772107743256) (lf 96217938927759) (lf 96217938927759)) (lf 1532079) (lf 14966989007) (lf 2007219)) (node (node (lf 6641530511650192507012) (lf 16643981347) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 6936804533563976614036) (lf 136904298930391) (lf 2040033)) (node (node (lf 85837127663781805736280084) (lf 126457259802696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356211759) (lf 123710025195735) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3424613) (lf 11208417415) (lf 11208417415)) (lf 125906229436549) (lf 114912455614601) (lf 15638241449)) (node (node (lf 7674638256168252850316) (lf 10469269532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8707709976289488437388) (lf 14027448521) (lf 16443416757)) (node (node (lf 118208171548823) (lf 15772057652) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184537) (lf 1558297154291458074) (lf 3457285)) (node (node (lf 86440483642843358226989070) (lf 136353804124246) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1581121) (lf 53332689952801) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 12175328519692063703106) (lf 13429720636300764741676)) (node (node (lf 15944596496403) (lf 138548935098396) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605737) (lf 51132995510293) (lf 16711884985)) (node (node (lf 101715631349911) (lf 16912449590) (lf 101715631349911) (lf 101715631349911)) (lf 12550824091) (lf 68725987057749) (lf 3277077)) (node (node (lf 8191210140627843072142) (lf 139653412798566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 55531042054213) (lf 59930430971973) (lf 3522881)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863954589) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 9887797121271134814221) (lf 85771570872336) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8560118009301034123400) (lf 14832771277) (lf 1958125)) (node (node (lf 117108525670547) (lf 12886237248) (lf 117108525670547) (lf 117108525670547)) (lf 169328817643556) (lf 122609976631495) (lf 1148555359906676926)) (node (node (lf 120407194837147) (lf 15302418532) (lf 120407194837147) (lf 120407194837147)) (lf 106115557138589) (lf 9298167940976811278492) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3162463) (lf 13221798021) (lf 13221798021)) (lf 55528088969221) (lf 1646665) (lf 15638257893)) (node (node (lf 927837191354310790) (lf 105563317338136) (lf 927837191354310790) (lf 927837191354310790)) (lf 1417261) (lf 13893165199) (lf 1859795)) (node (node (lf 17044108140551) (lf 17046986878) (lf 17044108140551) (lf 17044108140551)) (lf 9002857884217955877012) (lf 136903762043033) (lf 3162371)) (node (node (lf 121506572230797) (lf 138551887888456) (lf 121506572230797) (lf 121506572230797)) (lf 69823350956079) (lf 140202699612375) (lf 3440943))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (lf 8412526040113556504708) (lf 8560262142083443769540) (lf 16712016073)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (lf 3288719375) (lf 114912724066449) (lf 991287)) (node (node (lf 711652314142883974) (lf 12885426230) (lf 711652314142883974) (lf 711652314142883974)) (lf 1116998273120764056) (lf 14967070931) (lf 3178765)) (node (node (lf 88521357615255) (lf 15772418144) (lf 88521357615255) (lf 88521357615255)) (lf 1441187619047604256) (lf 1585320401457348640) (lf 3522875))) (node (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (lf 57727649128457) (lf 1925325) (lf 15906676909)) (node (node (lf 46732801122323) (lf 105563719991326) (lf 46732801122323) (lf 46732801122323)) (lf 11215908654132681342992) (lf 186922681532436) (lf 17114816699)) (node (node (lf 101715094446217) (lf 109964048269376) (lf 101715094446217) (lf 101715094446217)) (lf 35738222026805) (lf 68725987057693) (lf 3211543)) (node (node (lf 53328528793629) (lf 17046683755) (lf 53328528793629) (lf 53328528793629)) (lf 55531042021381) (lf 1603340847951945764) (lf 3227973))))) (node (node (node (node (node (lf 286727) (lf 3293511) (lf 286727) (lf 286727)) (lf 53330676293663) (lf 125907840344261) (lf 130307497435301)) (node (node (lf 110510650499205) (lf 3219847) (lf 110510650499205) (lf 110510650499205)) (lf 10920940892388331913224) (lf 1925339) (lf 13503584176538450182222)) (node (node (lf 46730922074117) (lf 123155906297886) (lf 46730922074117) (lf 46730922074117)) (lf 11879686313) (lf 121510330671253) (lf 208915598770268)) (node (node (lf 7969714099905612644488) (lf 126456722931776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738221977629) (lf 139103053766869) (lf 3424537))) (node (node (node (lf 2483200005) (lf 3293521) (lf 2483200005) (lf 2483200005)) (lf 8265006124671624773776) (lf 118211393167559) (lf 1908841)) (node (node (lf 95118293049477) (lf 116557896908816) (lf 95118293049477) (lf 95118293049477)) (lf 385059) (lf 15906611405) (lf 1941681)) (node (node (lf 99516071190661) (lf 14228414548) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447603) (lf 999917878962077846) (lf 17114800321)) (node (node (lf 120409073901723) (lf 16913031292) (lf 120409073901723) (lf 120409073901723)) (lf 9298023808194401697948) (lf 53332690034719) (lf 3408169))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (lf 125905692598437) (lf 12101424440460528091144) (lf 15638257865)) (node (node (lf 82208726765350394861289480) (lf 123155503644696) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315365933) (lf 53331750412361) (lf 16712114389)) (node (node (lf 47832447000599) (lf 12080037940) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703145) (lf 136903761928345) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 15772319828) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 96114251522628260181950494) (lf 140202699579551) (lf 3375413))) (node (node (node (lf 13745036271621) (lf 3309933) (lf 13745036271621) (lf 13745036271621)) (lf 88859811120685952352403462) (lf 8560262142083443753096) (lf 1941739)) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (lf 11879702671) (lf 14698586323) (lf 843831)) (node (node (lf 10330320810210796666888) (lf 14362001462) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1414164371881811994) (lf 9224371956933029675162) (lf 3162383)) (node (node (lf 105014032031895) (lf 15301697636) (lf 105014032031895) (lf 105014032031895)) (lf 581699) (lf 15101321425) (lf 3211583)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (lf 53330676293661) (lf 125907571875973) (lf 9003056068993060733092)) (node (node (lf 92919001391241) (lf 3441021) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824393) (lf 6241787981) (lf 16040911055)) (node (node (lf 46732801122309) (lf 15771877406) (lf 46732801122309) (lf 46732801122309)) (lf 11879653521) (lf 9002984002601856041108) (lf 1711436585126035516)) (node (node (lf 7969822190145161560200) (lf 138551351017536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311901) (lf 139103322218709) (lf 3277083))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (lf 1368227) (lf 118210990497927) (lf 66527500754985)) (node (node (lf 9961593105863934074886) (lf 136349106503696) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10994736881380318609442) (lf 6375989319) (lf 2056437)) (node (node (lf 117108525670533) (lf 15435874339) (lf 117108525670533) (lf 117108525670533)) (lf 103916265447589) (lf 136903762043093) (lf 16980582625)) (node (node (lf 51129237069845) (lf 117661166649416) (lf 51129237069845) (lf 51129237069845)) (lf 35738356244535) (lf 53332689936415) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 114912455614661) (lf 128108608430249)) (node (node (lf 6493974569610265067656) (lf 138548666662936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611185293) (lf 53331750363153) (lf 16980549813)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 136901614280873) (lf 1794139) (lf 3350935)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 1144019871287689390) (lf 9371954918370892693662) (lf 3506485))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (lf 783718705347707014) (lf 745551) (lf 1941613)) (node (node (lf 14161240211) (lf 10469859356) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 14698569875) (lf 16712114393)) (node (node (lf 1261025489527668744) (lf 876598) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12819325107) (lf 53332555816989) (lf 3522833)) (node (node (lf 8191075032088930599054) (lf 15772467302) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1859779) (lf 15504023779) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (lf 53330676293649) (lf 8412670172896167502018) (lf 13208364209916567142438)) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123428) (lf 7315497029) (lf 140203773452463)) (node (node (lf 99516071190675) (lf 442403) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 10404369013426501148690) (lf 14228676692) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 95509714816837451367415836) (lf 139103053717661) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (lf 29140078370853) (lf 7896134315035445444742) (lf 57731139051561)) (node (node (lf 113810124972175) (lf 86871619387416) (lf 113810124972175) (lf 113810124972175)) (lf 1925295) (lf 16040730831) (lf 2056419)) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (lf 9002857885867424759972) (lf 123709622509721) (lf 2040001)) (node (node (lf 85837127663781805736280076) (lf 13422649416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738356211743) (lf 123710025162959) (lf 3260715))) (node (node (node (lf 13355901063) (lf 3457381) (lf 13355901063) (lf 13355901063)) (lf 6641602578041397330052) (lf 128107132035269) (lf 136904835899593)) (node (node (lf 7674638256168252850312) (lf 10940022812) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433647) (lf 14027448465) (lf 1040505)) (node (node (lf 118207768879239) (lf 136351522422836) (lf 118207768879239) (lf 118207768879239)) (lf 136901614182553) (lf 14967087323) (lf 3514795)) (node (node (lf 86441664369572614550798358) (lf 138552827412566) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221944865) (lf 53332555735073) (lf 3506487))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 84122371432583) (lf 84122371432583)) (lf 22542605918217) (lf 1695949) (lf 13429788191944845393964)) (node (node (lf 29138736029715) (lf 139648446742556) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605713) (lf 186923151433796) (lf 1121530463204868280)) (node (node (lf 119307817394327) (lf 17046683702) (lf 119307817394327) (lf 119307817394327)) (lf 16845856923) (lf 53332555767837) (lf 3293461)) (node (node (lf 8191210140077751713934) (lf 16643981419) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 46734143692805) (lf 59930430971941) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (lf 88521357598865) (lf 1630279) (lf 1071984270166999238)) (node (node (lf 9887797121271134789636) (lf 86871082516496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560118009301034107016) (lf 15906513101) (lf 1958097)) (node (node (lf 117110136283283) (lf 1335363) (lf 117110136283283) (lf 117110136283283)) (lf 169328817643540) (lf 122609976533143) (lf 17114833145)) (node (node (lf 102814874558611) (lf 15436636262) (lf 102814874558611) (lf 102814874558611)) (lf 103915996946589) (lf 9298167940976408625308) (lf 3522847))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894341157) (lf 44535120453641) (lf 136904835916005)) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 16040845519) (lf 1859763)) (node (node (lf 30238650343447) (lf 98967321215016) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424645268) (lf 123709622493385) (lf 3187075)) (node (node (lf 121508719730843) (lf 139651399532616) (lf 121508719730843) (lf 121508719730843)) (lf 69823350956063) (lf 122610245099679) (lf 3178801))) (node (node (node (lf 13745036271623) (lf 3342697) (lf 13745036271623) (lf 13745036271623)) (lf 1368103) (lf 7969930299079227113608) (lf 16712016041)) (node (node (lf 1812111379) (lf 10469531676) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 14027432081) (lf 1040487)) (node (node (lf 963853893275631750) (lf 548918) (lf 963853893275631750) (lf 963853893275631750)) (lf 1116998273120665752) (lf 16846151899) (lf 3195149)) (node (node (lf 105014166282395) (lf 136354475212896) (lf 105014166282395) (lf 105014166282395)) (lf 1441187618913386528) (lf 12986944728738600452128) (lf 3178813))) (node (node (node (lf 110511187370119) (lf 3473785) (lf 110511187370119) (lf 110511187370119)) (lf 10920688686960707141640) (lf 1695939) (lf 15906480301)) (node (node (lf 15944596496389) (lf 10603749406) (lf 15944596496389) (lf 15944596496389)) (lf 11879702697) (lf 1531274456545656852) (lf 16846119099)) (node (node (lf 101715631349897) (lf 116561118134336) (lf 101715631349897) (lf 101715631349897)) (lf 68723839311931) (lf 68725718556749) (lf 3277079)) (node (node (lf 35736342749209) (lf 17047576702) (lf 35736342749209) (lf 35736342749209)) (lf 97926090784102505085681668) (lf 1603338648727093284) (lf 3293509))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 18143888220177) (lf 112713432342661) (lf 9003074085041039229124)) (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824421) (lf 1053962173398220994) (lf 13503516619794991923246)) (node (node (lf 46732801155093) (lf 125354929586206) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 9003002018649834406084) (lf 208915598770236)) (node (node (lf 7969822190145161576596) (lf 12885778496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723839311925) (lf 121510733455517) (lf 3473689))) (node (node (node (lf 4630683653) (lf 3342673) (lf 4630683653) (lf 4630683653)) (lf 303139) (lf 127007486189767) (lf 66527500755045)) (node (node (lf 112711552966797) (lf 123154966773776) (lf 112711552966797) (lf 112711552966797)) (lf 483375) (lf 6376005711) (lf 1908945)) (node (node (lf 117108257235077) (lf 14362632278) (lf 117108257235077) (lf 117108257235077)) (lf 101716973740197) (lf 999917328870719638) (lf 2089185)) (node (node (lf 981886983818403986) (lf 17046683715) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808194401632412) (lf 53332690001999) (lf 3424553))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (lf 99517145063557) (lf 12101532526851584983048) (lf 15638257833)) (node (node (lf 82209907356971112272592904) (lf 125354526933016) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686309) (lf 53331750412305) (lf 16712114357)) (node (node (lf 30238650327059) (lf 105565196386356) (lf 30238650327059) (lf 30238650327059)) (lf 106115288703129) (lf 8265118743802991411352) (lf 3293443)) (node (node (lf 8117414157133615939732) (lf 136353669906516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866527) (lf 140202699514015) (lf 3391797))) (node (node (node (lf 22541666164741) (lf 3342701) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196615) (lf 630851) (lf 1958123)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 14295916691) (lf 712759)) (node (node (lf 1261025489527685140) (lf 15033172022) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12819341499) (lf 1810525) (lf 3211535)) (node (node (lf 122606218076311) (lf 136354743648356) (lf 122606218076311) (lf 122606218076311)) (lf 1614019) (lf 123709890961617) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (lf 35736342700049) (lf 125908377247941) (lf 9003074083391570215076)) (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (lf 101716168335497) (lf 7315529805) (lf 16040911023)) (node (node (lf 83417800140907063963435012) (lf 136350046027806) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460881) (lf 9003002017000365523092) (lf 16980599005)) (node (node (lf 10404224882845128286226) (lf 139650862661696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570810909) (lf 123709890928797) (lf 3293467))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (lf 1466531) (lf 127007083520135) (lf 57731273269289)) (node (node (lf 9961593105864873598982) (lf 138548129792016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433773) (lf 7449731087) (lf 2007267)) (node (node (lf 117110136348821) (lf 15436374118) (lf 117110136348821) (lf 117110136348821)) (lf 101716973625493) (lf 119311441764505) (lf 16980582593)) (node (node (lf 33537050976269) (lf 123158724870216) (lf 33537050976269) (lf 33537050976269)) (lf 35738356244511) (lf 69825498701855) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 119310502125765) (lf 16712016101)) (node (node (lf 7674566190327676371080) (lf 139648178307096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218149) (lf 12396576851988690042896) (lf 16443547861)) (node (node (lf 118207768879251) (lf 123157382692916) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280857) (lf 6376104027) (lf 3416479)) (node (node (lf 52231030431771) (lf 126458199326806) (lf 52231030431771) (lf 52231030431771)) (lf 1144019871287689374) (lf 1843297) (lf 3522869))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 40133852274697) (lf 40133852274697)) (lf 1035923583015338118) (lf 876623) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 15771861020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622121) (lf 8043744303020015894674) (lf 16712114361)) (node (node (lf 84122774184073) (lf 1925174) (lf 84122774184073) (lf 84122774184073)) (lf 12819325083) (lf 68725718605909) (lf 3178773)) (node (node (lf 8191210140627843104918) (lf 136354877866086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1613893) (lf 8634112179769926238370) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (lf 88521357631641) (lf 7822338331541218279556) (lf 128108608413863)) (node (node (lf 7379454317793297612932) (lf 3539327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560081976655523119240) (lf 7315628109) (lf 131407143362735)) (node (node (lf 117108257235091) (lf 1335350) (lf 117108257235091) (lf 117108257235091)) (lf 837768498751226002) (lf 119311441748167) (lf 1720444884026638398)) (node (node (lf 87421711769747) (lf 14362894422) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 8486430125394151096454) (lf 66527500509225)) (node (node (lf 96217938911367) (lf 10939990040) (lf 96217938911367) (lf 96217938911367)) (lf 1532067) (lf 14966972615) (lf 2056403)) (node (node (lf 17044108140563) (lf 16912769148) (lf 17044108140563) (lf 17044108140563)) (lf 9002857885867424759956) (lf 136903762043081) (lf 16711950529)) (node (node (lf 85837127663781805736230924) (lf 15772221512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956087) (lf 140202833862871) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3506533) (lf 13356032135) (lf 13356032135)) (lf 8412490009117514285188) (lf 114912455598217) (lf 136904835899561)) (node (node (lf 7674638256168252833928) (lf 98966515908636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 123709085556937) (lf 991335)) (node (node (lf 118208171532435) (lf 138550545711156) (lf 118208171532435) (lf 118208171532435)) (lf 864792845361676440) (lf 16846135515) (lf 3547567)) (node (node (lf 86441664369572614550798350) (lf 139652339056726) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3522871))) (node (node (node (lf 92918464454791) (lf 3408249) (lf 92918464454791) (lf 92918464454791)) (lf 57727649128487) (lf 1679555) (lf 16980484325)) (node (node (lf 46730922074131) (lf 98966650126366) (lf 46730922074131) (lf 46730922074131)) (lf 35737416572945) (lf 1531274456545656852) (lf 16980599003)) (node (node (lf 101715094462601) (lf 12885450816) (lf 101715094462601) (lf 101715094462601)) (lf 9224227824150620029082) (lf 68725987057741) (lf 3326229)) (node (node (lf 1318945) (lf 16644923512) (lf 1318945) (lf 1318945)) (lf 55530236715013) (lf 59930162274341) (lf 3178821)))) (node (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (lf 88521223381137) (lf 43435608825863) (lf 1071984270166999206)) (node (node (lf 86321394720901) (lf 9664118800) (lf 86321394720901) (lf 86321394720901)) (lf 385069) (lf 14832738501) (lf 1958065)) (node (node (lf 86321931657349) (lf 1597603) (lf 86321931657349) (lf 86321931657349)) (lf 169328347742228) (lf 999917878962176198) (lf 2089213)) (node (node (lf 120407060603027) (lf 16643981379) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 1826911) (lf 3326245))) (node (node (node (lf 1105927) (lf 3293535) (lf 1105927) (lf 1105927)) (lf 55528894275589) (lf 57729796874309) (lf 128108608659657)) (node (node (lf 26939175837705) (lf 109961363914776) (lf 26939175837705) (lf 26939175837705)) (lf 4094042157) (lf 14966972559) (lf 1728691)) (node (node (lf 47830836387863) (lf 11274731560) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 136903762026697) (lf 3195139)) (node (node (lf 121508719763613) (lf 125358553464916) (lf 121508719763613) (lf 121508719763613)) (lf 69823216672815) (lf 140202699612319) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 3178861) (lf 22541666164743) (lf 22541666164743)) (lf 30239724216359) (lf 8560226109437932765320) (lf 15638012073)) (node (node (lf 1812127763) (lf 13087506460) (lf 1812127763) (lf 1812127763)) (lf 7449468943) (lf 15101206729) (lf 1040471)) (node (node (lf 963857191810515078) (lf 1597494) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228358203) (lf 14967070875) (lf 3244301)) (node (node (lf 122606352326811) (lf 138553498501216) (lf 122606352326811) (lf 122606352326811)) (lf 12953559225) (lf 1585320401457250336) (lf 3195197))) (node (node (node (lf 110512261111943) (lf 3506553) (lf 110512261111943) (lf 110512261111943)) (lf 10920940892388331929636) (lf 1794255) (lf 139104127590573)) (node (node (lf 29139004497941) (lf 109961766567966) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 117112149942421) (lf 9372081034554964132026)) (node (node (lf 119309428072601) (lf 117660629778496) (lf 119309428072601) (lf 119309428072601)) (lf 68723570860085) (lf 68725718556701) (lf 3293463)) (node (node (lf 53328528793625) (lf 138555109113976) (lf 53328528793625) (lf 53328528793625)) (lf 97926681079912863791333380) (lf 13134568226422339960868) (lf 3342661))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28160fc83b507b1 0x1e14503c87b1091 0x59c505c5db1413 0xccc359833c941b) (w 0x4ac126839d0667 0x4ac1238332941f 0x1f4044801a9423 0x214644588509427)) (q (w 0x147a50ac1070639 0x22543e84a178b82 0x222250dc7811433 0x287e4238a1d9116) (w 0x2886251849f0391 0x288e02f8067000d 0x182e30586af0c21 0x7140e583690351))) (q (q (w 0x22b417b89408c23 0x6a512c07500f6 0x141c28580390236 0x14443588508944f) (w 0x14460a985208a13 0x6a449c8951125 0x1492514c14d02a2 0x1432515c5b5084a)) (q (w 0xc72516c1310816 0x21b43d04a2f81fe 0x150c2a289aa8f43 0x26e42a089c69463) (w 0x14fc4604a319462 0x28c651888cb117e 0x142a3c9c88b0f25 0x21ec3ca4a338252)))) (q (q (q (w 0x222c3f647958f92 0x28de4428814946b 0x28e61a5834f1281 0x148251dc87b0f91) (w 0x10b402c4a3d8b8a 0x28fe445882880b3 0x13de27b8a41908e 0x1882521c6590c0d)) (q (w 0x21344254a458856 0x1f1a524c7f1148f 0x1f1c18f4a4b946a 0x293e2158522949b) (w 0x141a528c87b1055 0xd544aa4a538806 0x149249eca39127a 0x1b4c5194a39885a))) (q (q (w 0x295650c87ea9467 0xae252bc21703d5 0x4a44714a598486 0x100c2844a5b91ae) (w 0x1d263a4877e94bb 0x1dfe4ac81291395 0x11cc3db88411031 0x1a4415c4a5f855a)) (q (w 0xc4c19b46918cce 0x298e08e801a94c3 0x1ee2532c42d0035 0x142a3dcc2ad0e9a) (w 0x1b7c5004a6789c6 0x14462e2851094d3 0x296c09081231295 0x1654365850a94b7))))) (q (q (q (q (w 0x161c2c9848694d7 0x118424c846294db 0x29c644587c694df 0x268649a89a10035) (w 0x20bc539c84d0f99 0x274a53ac4fb063e 0x26b253bc5390a8a 0x29de53b89b90a76)) (q (w 0x148a53cca410bc1 0x46c2844a7b885a 0xf7253ec4030b26 0x29e427e4a7f9496) (w 0x20be426882e94f3 0x21e2532c3e914c9 0x2a0e3f78a8190f6 0xab242dc89510b5))) (q (q (w 0x9ac14d47b78f6e 0x1a62543c64d150b 0x127c2434a898972 0x67c2b24a8b8aaa) (w 0x53c00d4a8d89da 0xacc18b4a8f82aa 0x8b41a8834904da 0x1c6c37089bc9523)) (q (w 0x258418b836d1527 0x9b41738a92952b 0x1b040748a95069a 0x143424f84870aae) (w 0x1b144db822d0a16 0x1c744dd4a9392c2 0xd0c1db89bd0e12 0x1d643a887d1111a)))) (q (q (q (w 0xe1418e87c50f92 0xacc2ab86fe8eb3 0x1cbc548826d0d82 0x1d644bd83510e4a) (w 0x238428389490ace 0x6c09680390262 0x258454980f101c2 0x9741168521026a)) (q (w 0x1b1437a84e3136e 0x1d6651d888c8e5f 0xe3c3e2c709063a 0x289a3e4c0ff0af6) (w 0x21ec44647d194da 0x28ee3ac8708944f 0x2524531c13114c5 0x127c4dd850d0f92))) (q (q (w 0x23842aa84870b22 0x26dc27186c50fa2 0x1cac4dd4a6d845a 0x6c08e89490f92) (w 0x29b428585070072 0x1b1439787d111c2 0x26dc21a89ab09c6 0x185c02b822d07d2)) (q (w 0x1c22397c6190c36 0xbc19d49b78af6 0x164424d83a708ca 0x121c00d84030a12) (w 0x29b635f84e509ce 0xc4c549c5570d81 0x102c201801b090e 0x298c536850d0a16)))))) (q (q (q (q (q (w 0x100c096850894db 0x139c243801b0b26 0x297254ac7d109ca 0x13942438a5d8b26) (w 0x119424d8508952f 0x139c2438a130806 0x1a0c3554a1389ca 0x113424385851533)) (q (w 0x143428584030812 0x6a509c3e91426 0x284c54dc127022e 0x23c0c24a1387d2) (w 0x2a7e33686aa953b 0x1f4420885570b35 0x1b04550c50d0a16 0x5c40a78a8f062e))) (q (q (w 0x1434545850a9547 0x1bfa54dca9b1517 0xad4159855d0e32 0x104c2088a98954b) (w 0x55c00d81310a1a 0xd0a553c4e307d2 0x2a6c2904a5594aa 0x2a845474aa989c6)) (q (w 0x233a547c4e302e2 0xd3c4a24aa18e46 0xacc5514aab9172 0x8b44b7826d1552) (w 0x44c00d4aad89c6 0x2a2c2904113823e 0x22e43708aa0955f 0x28d651a88889543)))) (q (q (q (w 0x21ec3f74ab187b2 0x1c3c2854ab38f4e 0x109c509470f8d82 0x186c30b8057045a) (w 0x2ad6204860c9427 0x119255bc6fd0d81 0x2a5a55cc40309b2 0xacc53687d1025e)) (q (w 0xc6a536c26d055e 0x2a5e1c7857b1476 0x8b41a4834d14d9 0x29b6362853f0dea) (w 0x148401c80e10035 0x155c2ae85070a16 0x3945574abb89c6 0x1b141ab8a9101d2))) (q (q (w 0xacc37f4a9189c6 0x8b41ab826d0e4a 0x2abe10288b48e4b 0xfa421a84e30fa1) (w 0xd5a55ec057045a 0x21ec4054abf8e6a 0x1d02560c8491017 0x1c3d98ac390e6)) (q (w 0x2b1e37f86c0958b 0x1e9a1cfc39f0571 0xe641cf4ac990f6 0x1c5618816873f) (w 0x19b43834ac388e6 0x2b3637088b89597 0x2b3e3a788890e11 0x178450fca1f0e11))))) (q (q (q (q (w 0x296652c833895a3 0x1592569ca4109e9 0xae256ac19b0b12 0xdbc1e64ad78622) (w 0x1d2a1e6c1f303da 0xc4c077474b8e9a 0x1824352829c8e9b 0xcd256cc34d0492)) (q (w 0xae418886c106d6 0x13d256dc29d060a 0x202456ec74f1052 0x2b86116826c95bf) (w 0x4645304ae380ae 0x2b9611c827e94c3 0x1b022b0c5610d81 0x1b845554ae78dee))) (q (q (w 0x1d4441584f495d3 0x2bb63848aeb911a 0x2bbe11c86350bf9 0x2bc62ed8a4907b1) (w 0x2bce4c183f312f5 0xf62558cab10e11 0x2bd618e8a4b9496 0x9b257bca1f0bb5)) (q (w 0xae2145c2e30516 0x28d43834af98df6 0x2bf6171826c95f7 0x1eac407c84d101d) (w 0x2bfe37089628f57 0x5b43c5c7570f15 0x2c0e09a816a9603 0x2512582c3f309e9)))) (q (q (q (w 0x29444464b078dc2 0xfbc38284fd1613 0x2c2e304860d0cda 0x2c361c38a3b1429) (w 0x223c587c82f09f1 0x15cc1c38b118e12 0x1d040034b13820e 0xe1c3e24b158e86)) (q (w 0x2c663618606962f 0x5b2587cb0f0f99 0x158c0774a0b9416 0x94c360801b0dfe) (w 0xad41598327065e 0x2c7631a84469637 0x1cc31a8adf088d 0x2c7e336870495bf))) (q (q (w 0x1c22590c19903dd 0x126420b4b2386f2 0x19b430486ab04a6 0x1e0c5814b258e0a) (w 0x2224274874f1636 0x19b433c8705090e 0x1c5438086070c1a 0x2bac5924b1b856a)) (q (w 0x25840398b1b07de 0x9b41ab86e1127e 0xf4c2b984f1045a 0x13a455b4aeb8426) (w 0x8b457e8aea9637 0x1cc58e4aeb8dde 0x25241f9895095fb 0x1c142618a9e9293))))))) (q (q (q (q (q (q (w 0x211c44689518bc2 0x20a4415874f0ea2 0x15cc27a4a9f8ae6 0x2582592c213153e) (w 0x2ca64b48b2787e6 0x9b41718b250dc2 0x15c11683e915d6 0x10ac30c861b0c2e)) (q (w 0x2c1a575caa10862 0x15cc5868aeb069a 0x12543824aeb9542 0x217c5938672964b) (w 0x16ac23988130e7a 0xe2c33084950b46 0x212c38487050bb6 0x1fc43a787551112))) (q (q (w 0xf8c2b983db0fda 0x2cae26186aa964f 0x1d54444884b12a1 0x15cc3f687f10e9e) (w 0x6c53088d88eab 0x18344a286c304a6 0xde41c68b290d86 0x2c9c176875507b2)) (q (w 0xfbc109822d0dc2 0x24fa4a8c573161a 0x92421f84410502 0x211c2f0894512c2) (w 0x1c14444874f0f4a 0x2c64306866d0466 0x186430b825d0d86 0x2ca41f785730856)))) (q (q (q (w 0xfa45868951076e 0x186430d861700ae 0x10fe10985730856 0x1e9a220c0f109f9) (w 0xdc436047a7940e 0x1eb63ab87ac86e3 0x2c1a3ebc7570fad 0x2b6a4a8c573161a)) (q (w 0xa1e1168287051a 0xa362f08ac10889 0x2844503c3130035 0x1c241bc8adb866e) (w 0x2364423874f1112 0x130c07881010bc2 0xa1c54f86ab09fa 0x1b842b9822d12de))) (q (q (w 0x13d2143c21304d2 0x9b41718b07953e 0x1b1c37a8517050e 0x15c11683e912a2) (w 0x15cc30c861b0c2e 0xae2143c43f0426 0x1a94583451784d2 0x84c575843f050e)) (q (w 0x15cc550861b0c2e 0x10fe39a8946850f 0xc7a352c73512b5 0x1d5c3e74951820e) (w 0x1f3e56282ac8eaf 0xa1e14386e10d49 0x183401884a1082d 0x1b1c1248ad90c12))))) (q (q (q (q (w 0x2bae159826c958b 0xc4c23c86c10dfe 0xec00d841709d6 0x8b41f48b190c12) (w 0x256a583c6c300ae 0x2b042f04b278dc2 0x11ec3918b06965b 0x182401d8249082e)) (q (w 0x2c1e36183e91632 0x5ac078813501dd 0x121c109856302da 0x1cc39a8679131e) (w 0x1e0c39189bd1286 0x1b0438288890e9e 0x94c00d84eb0626 0x1b0c02b822d07d2))) (q (q (w 0xa32597c66d0cca 0x84c03988b1099a 0x263c4de894301a2 0xb8c39a87230d46) (w 0xc401a826d05d2 0x18341f784a1082e 0xfa45838ac5165e 0x1c0402b822d083a)) (q (w 0x1cd44c7428d8d86 0x2c1e391898e958b 0x2562597c573161a 0x1cd45978b318e46) (w 0x186430b8287051a 0x10c421584f11542 0x1cd4583428d8ae6 0x2a845868287165f)))) (q (q (q (w 0x1ecc1564b0d8ae6 0x250c1868a9e8f67 0x22c43c1816d00e6 0x29e441484cd0e9e) (w 0x26f44f583f309fa 0x185c59782130e46 0x2a7e2b9842b0c36 0x2a7a40bc81708e5)) (q (w 0x2a7e1468aa1050e 0x2cce1ce83970571 0x281a56dc34d15b6 0xcf619e8337048e) (w 0x281e4c48b3311b5 0x23d259ac72313f9 0x2cd45998b378e46 0x1ae41b58a589673))) (q (q (w 0x2ce419e436b8cd6 0x8b41f48269069a 0x2b7a52cc6c700ae 0x26f44f5894307e6) (w 0x10ac20e8a590e46 0x2cc408080f10ae6 0xa345868a9f050e 0x1cac50142879542)) (q (w 0x159252cc723051b 0x2a7e37c85bf0336 0x1822586c57514f1 0x222c3c14b398cee) (w 0x25a59ec7c71677 0xb2c19b4b3f805e 0x2036438880c9683 0x3ac18b4b438f0e)))))) (q (q (q (q (q (w 0x2d0e5a1816c81d7 0x288a5a2ca090bc1 0x236a5a3c7430e82 0x5aa5a4c2130416) (w 0x28fc3c14b4b9436 0x2d3e2b884f4969b 0x1cee39e873b000d 0x293239ec6e112e5)) (q (w 0x293611c816d1676 0x7ba39ec73d14b1 0x1cac39e4b3b832e 0x13e2143c28716a3) (w 0x25ca414c74f1052 0x21c43d44b538dce 0x26325aac7870f53 0x82c2ed4b578e6a))) (q (q (w 0x19ae3358af896b3 0x1b9c57cc72312e9 0x13e45a6816696b7 0x2d7e5a684f896bb) (w 0x2d6a5b0c6e712e9 0x1b844eb4b5b8dbe 0x25945b2c72316c7 0xa1c5b4cb5b16cf)) (q (w 0x8b456d826c850f 0x2dae56787ec95b7 0x5aa5b6c3ef09e9 0x288c0038b6f8282) (w 0x1e123a0c7430e82 0x288e3f7874390f6 0x2592145c22d0515 0x2dce36f8b718dc2)))) (q (q (q (w 0x259209fc13f11f1 0x1b844e54b758dbe 0xfa42138a6c96ef 0x29b630c861700ae) (w 0x6a5bcc53f0de9 0x1afc189850f0062 0x90c1648339053a 0x6a164ca63067a)) (q (w 0xce4360824709ce 0x166c1648ad714c6 0x11d423f848115b6 0xdac296853f086a) (w 0x9a41a6833d0dea 0x298c36386190c2e 0xb261f4822d00ae 0x24fc37087231285))) (q (q (w 0x173c39582c9067b 0x2b5e39186fe86d7 0xfa421a847f0e56 0x104c3064adb80ae) (w 0x2df600d8a9916f7 0xcb456d86c109ce 0x186430d8617064a 0xabc395822d0d8e)) (q (w 0x12c423a82e30566 0xad453683e9086a 0xc4c5be432580ae 0x11d4531833915b7) (w 0x1b1c1f484350962 0x2a661298a9896fb 0x1b042738b7f8036 0xfa421a84b108ea))))) (q (q (q (q (w 0xc945be832b0d8e 0xabc15a82e314da 0x185c30d86190e56 0x1cac56b822d00ae) (w 0xfa421a847f0566 0xc9602b82b514da 0x1f4437a8349074d 0xc94218852d09c6)) (q (w 0x185c02b822d07d2 0xacc15786c70e56 0x130c5534325856a 0xc4c424815b0bc2) (w 0x155c3c286c10ea2 0x4d45a4848702d6 0xd240398567093e 0x1cbc285850d0a42))) (q (q (w 0x138c3e88a8b0dea 0x186c30b84310a5a 0x1cac1438aa10c32 0x8b402b8a630d8e) (w 0xb8c157836b07d2 0x2dfa1b5c2b514da 0x1b1c19b83330626 0x1d461938ada8e5f)) (q (w 0x139c28686050d55 0xcec54c801b04ae 0x185c39786f30ea2 0x298c36386190c36) (w 0x173c39582c9045a 0x11d419282e3055e 0xfa41b584350962 0xc9602b82b514da)))) (q (q (q (w 0xdae1ee8a2302d5 0x9b2302c07302d5 0x8b42e782c9064a 0x2ac2164c72b00ae) (w 0x1c8c5bb4325876e 0xa1c4b182870e5f 0x5b2164c2c9050f 0x18d414047518206)) (q (w 0x1f4446d47858472 0x8b41f487351312 0x2d5a511c6c500ae 0x1c92511ca230f92) (w 0xd4454886c11576 0x138c2968a228e4b 0x4d42cf85209447 0x1e0c42381670bb6))) (q (q (w 0x15ec38488890e9e 0xe1c3e888d901fe 0x84c271897312de 0x8b41f48a230dc2) (w 0x10c429686c500ae 0x1f46143872b1542 0xfa421a853f1529 0x288e3628057045a)) (q (w 0x34a3e8c7d116e5 0x1f1c18e4a638142 0x1fb41ec474f8e9e 0x10ac2968abc8f8f) (w 0x1f4457c4a239446 0x288e3628a2294db 0x1b9c4eb4a8b966a 0x2a2c21887231523)))))))) (q (q (q (q (q (q (q (w 0x29b653687d1050e 0x1f2453687d1166d 0x29cc18e4a6d9542 0x29b452c4a738f12) (w 0xc2406947d18fa2 0x2a2e209850894db 0x12dc38c855d0b91 0x2a5603987848e33)) (q (w 0x253439186df12b1 0x10c44a6c2c90fa2 0x2a9e1e3871a9533 0x176c0788b01109d) (w 0x2b5e1928b30957b 0x255c2bd820b071a 0x2b6c392894695b7 0x254c51188d7128a))) (q (q (w 0x138c29686f50fa2 0x18641f4822d086a 0x1b14164872b1542 0x15c30b82871532) (w 0xa1c215894c850f 0xb263e6831c850f 0x1782392c6e112b1 0x1b8452c47d19492)) (q (w 0x254e04080ce929b 0x1bd2511c4ef0d81 0x2b6e2a18a998d8a 0x1b02580c5950a15) (w 0x61a076c1a701da 0x1f12089c113042e 0x2d8a598c38f0216 0x1b145bb4b358dce)))) (q (q (q (w 0x1b8459888f4966f 0x1bbc37681130ae6 0x54c11683e900ae 0x1b845974b57966e) (w 0xed410287c6965f 0x1b8444489131116 0x2d5c59783870e12 0xa1c59a8b370ae6)) (q (w 0x81457b47c796a2 0x15cc2d786a5070e 0x236408584fc965f 0x21ec59481131056) (w 0x2594446842b02a6 0x1a941c386df0e12 0x25d42b98b2f11f2 0xfa411687c712c6))) (q (q (w 0x1b0c5a8828700ae 0x1bb637686ef0d8a 0x814377ca4b0635 0x2d8c4b247c7870e) (w 0x69a43dc53b1057 0x20ac29084e909d6 0xb9c0f981f5042e 0xd5413682b305d2)) (q (w 0x15c116887b0dea 0x20ae37088f8834f 0x2cc452b86e111b1 0x146c55286c101d6) (w 0xba4173882b034e 0x1bd41aa826d0566 0x1c0402b822d0a76 0x1b7c5b885730632))))) (q (q (q (q (w 0x1bb414386190c2e 0x2b6c57f41a796a2 0x3b637f80ec90f7 0x3b607685630ac1) (w 0x7d40f980eb042e 0xacc15a82e905ce 0x21ec1aa826d1056 0x158618c8057045a)) (q (w 0x8b429d8aa915fd 0x151454d8afe8ac7 0x158c2e484350ab6 0x173c02b83e9045a) (w 0xd5456d4563896e 0xad44e2826d10f7 0x15c11685610ac6 0x1c0414386190c2e))) (q (q (w 0x69e0d38b510dda 0x2aa22b0c4e30a41 0x2b1a2b1c3e90862 0x159c38249c5862e) (w 0x225420988870a12 0x145441588331452 0xfa420e822d0b52 0x19b43418b71026a)) (q (w 0x10d423a84b10d56 0x15c145870107d2 0x138c551451582e2 0xacc50985150862) (w 0xd54145826d055e 0xfa4116854315b6 0x186c30c861700ae 0x2d4438082870b9e)))) (q (q (q (w 0x14560d386ed0632 0x3b40cd86ff1445 0x54c0a681f1062e 0xacc17482e71056) (w 0x8b41aa817304da 0x1b02076c3190e02 0xdc21b9c37506e6 0x27141b981f106da)) (q (w 0x1b7c481814d09de 0x5d421a847f0976 0x3b437a853b0a8a 0x15c1f4822d0a2a) (w 0x1c0414386190c2e 0x69c376831916a2 0xc5c1aa8aea81db 0x15140a686c10dea))) (q (q (w 0x172421a85cd0ab6 0x8b428e84b70e32 0x1bd20bac05707d2 0x9b421a83550a8a) (w 0xad4240890d02a6 0x8b40d3817501da 0x186430b805707d2 0x1bb418c82870b9e)) (q (w 0x258c3aa83d881db 0x2ab41c383bd040a 0xd4c14586e112b6 0x14ec21886f506aa) (w 0x15c1f480ed16e6 0x173c30d86190c2e 0xc645a88701050e 0x222456540ed8dda)))))) (q (q (q (q (q (w 0x1fb44f5888b0c12 0x1f1c1ec82330472 0x5d61c383b5040a 0x2134266884b0bc1) (w 0xf7450987f1137a 0x15ec59882f71396 0x85c10e88f51162 0x69e4c7838713fa)) (q (w 0x3ac28d8aa50d81 0xacc0a981eb03e6 0xc6430c822d1522 0x3ae17382e912ea) (w 0x244c07581f7034d 0x250c4c782af02ea 0xa2c379897504da 0x15c116835506a6))) (q (q (w 0x1c0414386190c2e 0x3ae07686ed16a2 0x14ec0baca9112e9 0x1bb407680eb0dea) (w 0x20f2075c2870c2e 0x3b62d88473146e 0xe8a0d3c09f12a5 0x1bec55341eb86d2)) (q (w 0xc5e17b83dc85d3 0x158c54d8a8f0e35 0xd5413682b505ce 0x8b43628adb09c6) (w 0x186c30b805707d2 0x14ec5a887010b9e 0x3aa15ac431050e 0x1b1c37a40eb8e46)))) (q (q (q (w 0x5845744369869e 0x83457b436d92b2 0x44c2cf88d7071a 0x176a089c1530a42) (w 0x23dc2d7820515a6 0x1ac436189490226 0xfa4116836d0dea 0xda44ac857300ae)) (q (w 0xda4391843f0a76 0x1c9455541138a76 0x44c4a58adb056a 0x185c215853b06d2) (w 0x3ac5a8828702c2 0xac41d440eb96d2 0x29541ed4113874a 0xad637389cc850f))) (q (q (w 0x2a421b6c6e712cd 0x1eac22343718856 0xdd603983f30506 0x3ac1d2c73313c1) (w 0x10fe271850c8753 0x12061c6820907b9 0xea2277c57f1661 0x1b145bc43a98e46)) (q (w 0x1b1429686f48a2b 0x151632d86f48a37 0x11722adc0b301a9 0x18822b1c53109be) (w 0x72a2e4c63d0bda 0x289c42945cd8142 0x18662da851e8c2f 0x186e27485b30a3d))))) (q (q (q (q (w 0x1fe2376c4eb0a45 0x1bfe40f86f3910a 0xac418882570669 0x1d5611983328e33) (w 0x62a3d5c6490de9 0xe3c19047c7809a 0x17fc30b870a8643 0x1c2e43888548c2f)) (q (w 0x1fe60c5802d030d 0x18f4415c6c30de9 0x1c2451388789067 0x212e0cc8376907b) (w 0xcca2b0c5290ac1 0x1d52429c02d005e 0x18b44d9475581e2 0x14c13648558c6e))) (q (q (w 0x13c310426d85ce 0x221e094850c90f3 0x222627a8b090e09 0x23de35786bd0669) (w 0x243635786bd0671 0x252636984e3110d 0x18823a5c74b000d 0x3524a5c5ed0c76)) (q (w 0x94c19c49538162 0x2d0419c49c58da2 0x1fce3fa87f29427 0x1432511c5ed0c39) (w 0x1fd43ce4a278062 0x28a654183da8f3b 0x28de4b9838d11b1 0x292e01982cd04ad)))) (q (q (q (w 0x292a136c22d04d9 0x199c34c4a4b8456 0x10e61f484388d33 0x17ba21bc3e9086d) (w 0xfa421a45ef87da 0x10561f38414886b 0x105a20dc3e70835 0xf9c20c441787ce)) (q (w 0x28ae2988a2a8833 0x1a0a137c22d04dd 0x8ac12b46658cca 0x956115825484af) (w 0x96a12cc22b04b1 0x199c544425b8456 0x252629789488d07 0x19ca33ac6610ce9))) (q (q (w 0x8a413246738cc2 0x10061f1840084cb 0x10821ffc3e307fd 0xf94211442187ca) (w 0x1a2633186888847 0x1a121fec3e307f9 0x198c34346858cc6 0x90611382408d0f)) (q (w 0x281a52ac07f150d 0x1b3c55a4a079236 0x69e10f81a694af 0x221a543c6cf16f5) (w 0xadc38c48878da6 0x1c662418aba856f 0xdd2387c6cb0e1d 0x1b1c56c43758c6a))))))) (q (q (q (q (q (q (w 0x1d1e3a380069513 0x1a39fc73f000d 0x1d4c01440078e8a 0x1d163d782ac8053) (w 0xab23a9c7b10559 0x1eec17042ad8f6a 0x1ebe3ec836485c3 0x11ca1b2c7db06c9)) (q (w 0x205423947b19026 0x1eee40c84728f6b 0x154a239c81b08e5 0x20dc2a947d9906a) (w 0x1e6644a87988aa7 0x1f623d7c8950f5d 0x222c2a947d9912a 0xa643880288aa7))) (q (q (w 0x1e6a3c4c84d0f11 0x1fd43cb479b909a 0x1db63fa876c8f2f 0x1f8a1b2c7f506c9) (w 0x220c3b247db9106 0x1de644187788ecb 0x20ea3f1c8831001 0x220c43447f59106)) (q (w 0x1d1644187449003 0x1d723d8c8830f61 0x22143b8475d910a 0x1f7e44287de8ee3) (w 0x1cfa409c88510c1 0x22143a9473f910a 0x1ed644287b48ea7 0x1d823fdc8730ff5)))) (q (q (q (w 0x21b43e0476190da 0x205643688228f83 0xab2003c86d000d 0x21043b542ad90da) (w 0x1dd642087748ed7 0x1ff23c7c8410f1d 0x210440247fd9082 0x20664208824900b)) (q (w 0x1d1a40dc841107d 0x21043dd47479082 0x1e7e3f4879e8f77 0x1e8a3c8c7e90f21) (w 0x1fa43bb47a38fd2 0x1d8e3f487628eef 0x6a23ec47d0035 0xf9c00d43eb87d6))) (q (q (w 0xf861f0801a87cf 0x6a1f4c3e90035 0x11dc00d43ed87da 0x120e241801a88ef) (w 0x6a3f4c99b0035 0x25e400d4823932a 0x20d64d2801a904b 0x6a41bc9a90035)) (q (w 0x257c00d483b932e 0x21064ce801a907f 0x6a426c8bd0035 0x64243401b91be) (w 0x218648f84868033 0x121a007c00f090d 0x24c44304015802a 0x17be11885ee890f))))) (q (q (q (q (w 0xfb21f0c91d07c1 0x24ac3f443ed8462 0x208e49288228fd3 0x20d2412c91b1049) (w 0x24ec41b4835926e 0x20ee493883a906f 0x210241fc917107d 0x22dc4264841925e)) (q (w 0x6e46a801a909b 0xc7a430c6571511 0x8e418d48698472 0xe141c388f290db) (w 0x18dc31989b090e3 0x1944204846490e7 0x21b2442c4df1107 0x644d0488b94e2))) (q (q (w 0x22564fb800f002a 0x295414c82c704b5 0xcda45bc26b0c9a 0xf621d3ca13074e) (w 0xfcc4de48bd9506 0xed44ba48df93d6 0x18c44b0491d877a 0xed44b0491f92d2)) (q (w 0x29fc18d492591fe 0x24de1f7850e9263 0xc444afc0370669 0x292c0e542b7856e) (w 0x26563708a0092f3 0x13f24cbc10109f9 0x4044cdc16d169a 0x2cb4225499d8aea)))) (q (q (q (w 0x26a65af816c934b 0xade18882b7066d 0xbfe18382ff0571 0x292c142805b01ad) (w 0x2c52183c2710466 0x3f40b64a558272 0x2a262d285da94ff 0xa0a425c3111095)) (q (w 0x9fa547c16b067e 0x2b5254dc229044e 0x2a8e37b85bd09d2 0x2a96275815701dd) (w 0x2a9e08c81970626 0x2a3e3d6878b151d 0x1df60a580070ef9 0x41407b8aa9808a))) (q (q (w 0x1e2c0b6816b0506 0x13e2556c7ad1536 0x2aee2ba8ab58202 0x41407b81410e95) (w 0x59a563c16d02d6 0x1d2a565c13901ee 0x2b2c563806700be 0x2b663d4887c95ab)) (q (w 0x2bae4998a9b0dd6 0x13d257fc25f0f65 0x168c2ed4b098ad2 0xf0a597c569165b) (w 0x2a221e0c3c1054e 0x4dc0b343c38ad2 0x211a59ac0f71663 0x225259bc5db1052)))))) (q (q (q (q (q (w 0x1d542fe4b418b76 0x1d561f1899909f6 0x2d361ca82ad0fc1 0x1dca5abc0b107cd) (w 0x15b45964b5f800e 0x14840ac83e68adb 0xb1c12b4b2d8626 0x167c596833b060e)) (q (w 0x14342b3840b0bb6 0x1eb427182710a16 0x14ac43f8a471102 0x10b408e83e6860f) (w 0x3cc07e8aa8965b 0x1e2c0b6816b0506 0x8ec1fe4aa98f5a 0x6c25b1c5f90bf6))) (q (q (w 0x86446d4b6981e6 0x3cc0b34b719142 0x2d1c3d94b738272 0xf6c1d683b3151e) (w 0x2a6c3f983dd0712 0x2d1e3c58b730f5a 0x26e25bbc2c51699 0x285a5bcca8f00e6)) (q (w 0x16445294b7b884a 0x2df6098850a94a7 0x2dfe2e185bd1129 0x3c00a80191049) (w 0x2e0e2b88a5e9703 0x112a5c2c1350a41 0x20da5c3c07307e6 0x2e264fe800f002a)))) (q (q (q (w 0x2e2e04f808501ad 0x1624a9c07912a5 0x236202cc0790162 0xfec0144b8d8416) (w 0xa611d8067020a 0xfee02f813b02d5 0x2e3e11385fb1251 0x29525c8ca4b01ad)) (q (w 0x10ac4754a558282 0x4d451c4b9391c2 0x474098816707ce 0x2e56285850701e2) (w 0x178251cc1591471 0x1c1c4fc4b978ae6 0x1b5c4f84b998cc2 0x10625cec42b1737))) (q (q (w 0x72c28784a3006a 0x142a5cfc6d3025e 0x2e8e0978ba18a56 0x138c36988db12f6) (w 0x29ee0ac8a7a974b 0xa142ff806707f9 0x2ea62e18524974f 0x26821c0c3810e11)) (q (w 0x28b25d5cb8b12a6 0x164c44a4a2d8da6 0x142c5bd8587175b 0x1b4c09784e30a56) (w 0x55c0ac89a0975f 0x2ece1f184f49763 0x20d25c6c6db1719 0x2a9c2708b8b12a6))))) (q (q (q (q (w 0x23ce4798911115e 0xa8e15182a905f5 0xcca5dac13b1585 0x1141404bb786ba) (w 0x1eb43c5805f02d6 0x7fc10888f29773 0x280a479c1f70416 0x1b6c4b04bbb8e52)) (q (w 0x1ec442f8674977b 0x1ef25dfc2c30cc2 0x17fa5e0c2fb0e8a 0x1b6c4b94bc3804e) (w 0x133c3d8881c978b 0x207c3798b62978f 0x10ac28f46f3899e 0x2f2e24785f89793))) (q (q (w 0x2f36271852b0a41 0x5b25e7c71f12e9 0xf8c57e4bd1804e 0x13344bd43e587ca) (w 0xbac1cf4bd385ee 0x2f3a5eac22d0cce 0x3b25ebc6db0daa 0x2f5c5e24bb5976a)) (q (w 0x2f66394897497af 0xd0a5edc21312b6 0x2f6a5eec2d905ae 0xa025efc6d50db6) (w 0x19843824be18476 0x8a4113828097c7 0x19bc58284ce97cb 0xbec3e188190e0a)))) (q (q (q (w 0xafc3864be7894e 0x133a5f5c67117d3 0x13d43f083f3102a 0x28743848abb0726) (w 0x21fc52385e1094e 0x2fb63758877147e 0x2fb21fcc3f915b9 0x2fac51f8be7054e)) (q (w 0x21fc52385e1143a 0x2f9e375887707f2 0x133a5f6c3f315b9 0x13d43db83f31032) (w 0x129c5f1870906fa 0x2fc61be870897df 0x1aaa5f7cbef0bc1 0x1854496868b0c8a))) (q (q (w 0x1f8c40084210d12 0x1cc2678921103a 0x24e45c78be50cda 0xbbc5f78229000a) (w 0x22043d682ed17ce 0x21d442d8851147e 0x129c2618a1d17d6 0xfe443f8a470bc2)) (q (w 0x1df2002c6eb10ee 0x13d42fb8bb90db6 0x3dc5da87050786 0x5b40b58be50052) (w 0xfe4002806d0182 0x1eb43c5887d1766 0x28745f18a3f1102 0x291c2f084a710ee))))))))) (q (q (q (q (q (q (q (q (w 0x52a002c6eb10fe 0x1694060c0010db6 0x5ac3da80db0222 0x133c03983e502da) (w 0x1de440c87050cde 0x1ef43e183810ee2 0x1e2c17d8bc10f7e 0x2fac5f1880f1102)) (q (w 0x17842538877143a 0x1086375887f148e 0x18564b08bcd12c5 0x17dc3be804715fa) (w 0xa0406d81350476 0x1eb43c5816d02d6 0x1a2643f880f1102 0x1cfc04c8b690725))) (q (q (w 0x133c40f875d0fbe 0x1d76039806700be 0x1c143ae86db0d11 0xc6407687090aa2) (w 0x28745f188810f2e 0x129c2cf86eb10ee 0x1dc639489a68d13 0x1a26344877992ee)) (q (w 0x4dc09d823b1629 0x133c039816b0502 0x16943d88817103a 0x22043d6878b0d12) (w 0x129c43b8a1d17c6 0x21fc52385e10ef2 0x19bc38246898dd6 0xa9c16b86888ef3)))) (q (q (q (w 0x1de45f583190842 0x1bac43b8a1d17be 0xff43fe87c28843 0x2f942fe82fb00e6) (w 0x10840018227054a 0x1de45f588810f5a 0x1bac43b8851143a 0xe340608110854b)) (q (w 0x297c06d85a50e12 0x1cc1f2816d02d6 0x1dd43a48819099e 0x203c440878b0f6e) (w 0x17843bc84a717c6 0x28745f8887f148e 0x133a060c6eb10ee 0x1cc1fe82fb8dfe))) (q (q (w 0xc1138be50bfa 0xc6415282ef0182 0x129c5f588810f5a 0x291c5ef85e10ef2) (w 0x21dc4288a1d10fe 0x2d7c08840038dd6 0x108639489ca854b 0x10843948bcd1379)) (q (w 0x25f45e68bd28843 0x167c210468985ee 0x5ac09a8689026a 0x14001806d099a) (w 0x167c5ef85e10daa 0x291c440878b0632 0xe3758bd710fe 0x1647d85c5131d))))) (q (q (q (q (w 0x176a210c233176d 0x21fc523800317be 0x2f3c4b940038dd6 0x19c082816c8d13) (w 0x1d260338bd08dff 0xff23e1c78b1101 0x191452243fd8916 0x216e11d8bc28fc7)) (q (w 0x133a43ac4c5102d 0x256a236c46d08d2 0x17fa43ec9730e62 0x2e82490c493092e) (w 0x125c5df492d89c6 0x2d7e3dc8866948b 0x2da638f8731131d 0x2da65b48bbb1319))) (q (q (w 0x1baa5c7cba512f9 0x1b4c4e447c38f86 0x24b6369892c974b 0x2da25ddc9bb1392) (w 0x10ac30e4bbf8daa 0x2f0e34586451783 0x1b4c5e7c4e30a1d 0x2f4e2e288f897a3)) (q (w 0x75a5f3c96d08e5 0x1ecc1d783d906c2 0x9925f5c3fb162a 0x138422f4bef8dae) (w 0x27cc45886450856 0x1d242fe4bf3937a 0x2fde33085fa97eb 0xafe33882bf0e0d)))) (q (q (q (w 0x2e8a5fcc3b107b1 0x2fee3698ba389c6 0xf944c988dd1322 0x138c097893697fb) (w 0x234c2fe89378da6 0x1ec2469c2271246 0x31e06384c712da 0x18545e9cbd312e9)) (q (w 0x2ffc262844897ff 0x27406382a30f62 0x11c02187610f82 0x1dbc3b981410276) (w 0x4d406d8111054a 0xc645ef816b02da 0x1db43c5856b0aee 0x214446986d51102))) (q (q (w 0x21fc4078bfd10ee 0x159c2b9857b0dd6 0x31e11d8279057a 0x270a151c57317fd) (w 0x13141f787b117a2 0x11c151844915fa 0xa943b781410276 0x4d407880db0222)) (q (w 0x31c109816b02da 0x15dc18c82790476 0x1b54440878b0ad6 0x2ff443b885111a6) (w 0x15ec375887f101e 0xa92023c5670ae6 0x12ac2ef40c781b6 0x11cc2d68beb04f3)))))) (q (q (q (q (q (w 0xa8e109874b0efa 0x2342255c03b07cd 0x1d8647f890117f6 0x15dc151813717fd) (w 0x1e743c587f30ad6 0x21fc4078bfd148e 0x159c2b9857b11a6 0x2ee443b885117ee)) (q (w 0x4d437588810426 0x1dce039816c8547 0xc645fa80c70546 0x21fc4078bfd0f16) (w 0x15ec43b885111a6 0x84c5dc85670ae6 0x2582151c6eb1102 0xf623e0c963125a))) (q (q (w 0x1f02496c37d075e 0x5ac0b3807301e2 0x15cc3c582a317a3 0x1bac44082130ace) (w 0xcfc38183d88547 0xbcc36d82a297bf 0x2f5c02386d505de 0x2f645c742a38006)) (q (w 0x31c0b68beb80e6 0x234e5fa88d30632 0x74e16c82db03a5 0x2ee44698beb02d5) (w 0xa8c36d878b17b6 0x203c5fe86d5008e 0x220443b887f10a2 0x2f5c2b9857b0dd6)))) (q (q (q (w 0x27aa001c0030ace 0x4743f440478daa 0x148c516850b085a 0x26c2151c4e30a56) (w 0x59c03980f11742 0x25a216dc4e302d6 0x17c5b748d38db6 0xe00188d296df)) (q (w 0x2fa25d0c0f709f1 0x7441e24bd78586 0x13145b14bdb8b56 0x1fdc3f28bdb0bbe) (w 0x214452f87450ea6 0x2a6c43f8a4710ee 0xf741ed835f0f5a 0x1fde37588810fe6))) (q (q (w 0x18525b1c68b0e35 0x4bc5db4bdb8b8a 0x2f6c5f4c8f51396 0xa0c11980730ec2) (w 0xeec1dc82dd04fe 0x9c40b081350fee 0xf741bc87ad07a6 0x1bac44087f307b6)) (q (w 0xf741c5878b17a2 0x1fde37588810fe6 0x270c47689370bf1 0x15ac2bd87030fee) (w 0x21dc42885670aee 0x1bac44087f307ba 0x9fc5dc8bee8e07 0x1f9c3a987a1046e))))) (q (q (q (q (w 0x1e863d68a9b0fca 0xd7c3d086d50789 0x22043f983db07ba 0x1e8c3ff47a18dd6) (w 0xa12132cba704ca 0x1c0a3d1c23b00ce 0x203c2b3857b17fa 0x2cc2381c6eb10fe)) (q (w 0x1f743a3839501e6 0x9923f2c7450f6e 0xa1449086d700e6 0x1f9411b82c504fe) (w 0x21443c587a107f6 0xf6c1af8a9b10ee 0x1eb43d187f307ba 0x26d2132c6eb1102))) (q (q (w 0x2edc29580f10ee6 0x138c11983ef0a0e 0x270c5fb85f90d9a 0x9c40b0866113f2) (w 0x138c2958a4e8f43 0xf6c1dd86888fcb 0x1a2637588810fe6 0x17e41c48b5f0ce9)) (q (w 0x9941f1846717fa 0xc6438187a10d12 0x21443c583d30ace 0x2a6c43f880f10ee) (w 0xf6c1af83790f5a 0x1bac44087f307ba 0xb142fd42658db6 0x21dc4288b4d046e)))) (q (q (q (w 0x22043d6835f1536 0x25b42ba85730dd6 0x191422f43e38632 0x22bc4f88b9d09c2) (w 0xfbc5f9871f1376 0x1b439d80f709f6 0x1f7402d807300be 0xee41ca8aad0dae)) (q (w 0x25741f1829f0776 0x2a6c43b8a3f0632 0x1fcc1ee83db06be 0x1bac44087ad0f46) (w 0xc13285750ae6 0xcfc2798166853f 0x8dc162827f0bfe 0x1d5400387e1072a))) (q (q (w 0xa7c5658b6f06ba 0x1e8c13285730aea 0xf6c54d837906be 0x1eb451f885107ba) (w 0x220443b87f30f16 0xc640b083d30dd6 0x31a132c00304e2 0xa0c0b5816d008a)) (q (w 0x4bc3e0429f9536 0x26f2162c8d912c6 0xf8e47a89cb17f6 0x2ff414f80730589) (w 0x1e2c3d6880f0f46 0x15ec375888110fe 0x2e92279c5670632 0x1e240b344fb8d9a))))))) (q (q (q (q (q (q (w 0x141c59685228bf7 0x138c2958a2d0a16 0x1a2648d897d12f6 0xa12366c7c302cd) (w 0x2edc11986eb15b2 0x25f446d83a1025e 0xa12381c271131a 0x203c43f475596aa)) (q (w 0xc279887c8fef 0x8845cf44f384ca 0x138c285852b1146 0x1a2c31148ed8736) (w 0x2a9c05888229243 0x23b609788ec95b3 0x1082279c6db09e5 0x10860b6828501e2))) (q (q (w 0x17f2596c573177d 0x2d7e3d28b3190a2 0x9945964b9d850a 0x24dc225426589e6) (w 0x2d245c7897d00e6 0x352279c2130416 0x13841878b8b15b2 0x23b445289379356)) (q (w 0x35408e8b56965b 0x138c516850b0a0e 0x238c29584e1061e 0x2cb447088d51136) (w 0x229449b88e2965b 0x1d8449bcb2d0da6 0x208a596c05b00e6 0x22944d58079010a)))) (q (q (q (w 0x6a411c8ed154e 0x1e4271850b023a 0x226c471852b010a 0x2702411c82311c2) (w 0x1abc36989ab0fc6 0x24dc16282631046 0x143a3f1c25d0ec2 0x258a411c4e3025e)) (q (w 0xfbc41188ed8db6 0x21fc40787e30896 0x2cb41418b8d0dd6 0x175443f880f09e6) (w 0x7dc10581ff0422 0x1bac44087ad0ace 0x3c40e349378006 0x147c09a81e702d2))) (q (q (w 0x24042a5839b0a46 0x24dc35886d311c6 0x1f8c21d8449083a 0x5842798b2d0506) (w 0x82c0fb85670b9e 0x1e2c2ea821103fe 0x22043d6887f101e 0x71e00182650dd6)) (q (w 0x117a0f3c979176d 0x354051841b0d52 0x1e421684e1019e 0x79c09588250162) (w 0x26344bd8aa70742 0x5845a488fb1142 0x8440ff821303ee 0x1f8e39889ba89e7))))) (q (q (q (q (w 0x844457830f11e5 0x13cc479c7e30e62 0x71c2788573170e 0x1754375887f101e) (w 0x71e138856704ca 0x9964528ba31145 0xb12255c22b0955 0x99410c8761076a)) (q (w 0xa7c03687f307b6 0x1e2c43f880f17fa 0x1bac44087ad0f46 0xf9a2eac319171e) (w 0x142c283811d1472 0x88c29584e3145a 0x175447088d511c6 0x176c2cf85cf02c2))) (q (q (w 0x88e375887f148e 0x7443b08ad903e5 0x4bc0958167026a 0x5840f3826501e2) (w 0x2e52132c59f0756 0x2354471852b09c6 0x1b4111826511c2 0x176c1bc829f0b3e)) (q (w 0xf741ed87a317fa 0x1e2c3d6880f148e 0x1bac440887f0fe6 0xc1388319171e) (w 0x2a0c3754223838e 0x1eb414f426587ba 0x25dc37588810f16 0x8ec5db837904ca)))) (q (q (q (w 0x208c1f78b9d0466 0x9c418c8161025e 0x1d863d1829e8bab 0x1bac440878b0f5a) (w 0x228a46ac9931147 0x1cc46a85d511ba 0x88e00183190446 0x17564c88b4712c1)) (q (w 0x228e271850b0a56 0x59c09a8bcd0ba9 0x176c2cf88a301e2 0x1e2c4288a470f42) (w 0xe34440887710fe 0x1a222eac2650dd6 0x142c07886cd026a 0x138c2ea897b0a56))) (q (q (w 0x1a262cf85248bab 0x291c0b385db026a 0x1bac440887f0f16 0x47441287a1885a) (w 0x14ac516850b01e2 0x17541bc826512f6 0x2d1c4b145d589c6 0x270c4be86eb1102)) (q (w 0x2aa22eac5d51326 0xf942ed8a8f03a2 0x291c1ed816b1536 0x1fcc3c587ad101e) (w 0x1cc375888110fe 0x1e2c3d684209147 0x1baa210c27102c2 0x6d246ec4211102)))))) (q (q (q (q (q (w 0x11cc3af85510132 0x13142668b150e96 0x11406d82370992 0xa1414185e10bb6) (w 0x291c0b5816d0f46 0x21fc3c587ad0f2e 0x24de03986eb1102 0x24da4bcc9891701)) (q (w 0x24644c388dd06f2 0x175403988a312ee 0x88e0e380030446 0x1b5c1f18b631381) (w 0x133c40f87530776 0xeac3bc859f094e 0x1b41ed85e10bb6 0x1fcc50e8a4700e6))) (q (q (w 0x220443b887f11aa 0x1bac1c6838b06fa 0x248c4e1897d04ca 0x88c35686d309f6) (w 0x88e0e380030632 0x1cc2eac6db0589 0x203c3d18bfd053e 0x220443f878b0f5a)) (q (w 0x2c5246ac3190dd6 0x1f042958b731322 0x185246ec4e30a16 0x4d42cf873f0272) (w 0xf8429587a09233 0x4740b389191322 0x208446e80f10262 0x17c03684cf103e)))) (q (q (q (w 0x176c25388810f16 0x1bac43f8a470bc2 0x1f0446e8afe87c3 0xa0c02280f1046e) (w 0xf840b5816d050a 0x1e2c5f187790702 0x1e8c54d8877143a 0xf8637588810f5a)) (q (w 0x1f8a3d0c7311775 0x3c40b38135179a 0x167c440878b0f42 0x1bac43f8a470bb6) (w 0xe4457f43e187c2 0x133c03687090506 0x2dbc5b98b151042 0x129c44087ad0f16))) (q (q (w 0x21fc52385e10bb6 0x1bac43b8a1d0702 0x248c3bc89630f43 0x21dc50e89c31326) (w 0x1bac44087ad0f46 0x1c8436a89ca8f83 0xf861f087c11392 0x111c390c41d0a4d)) (q (w 0x4d42cf8bcf07de 0x5b40b585db01e2 0x21fc3c5880f148e 0x138c03986eb1102) (w 0x71c11188d507c2 0x1afc29047c18006 0x4d4119859f0676 0x5ac14285db01e2))))) (q (q (q (q (w 0x1e2c3d68a4702da 0x24dc440887f06f2 0x270c2a580730dd6 0x10ec3e089231326) (w 0x173c0b088d507c2 0xf8611181c70006 0x207c59685a50f69 0x1b445284cf0442)) (q (w 0x264c18c88e3053e 0x248c3d084a71386 0x1eb43c589c31326 0x291c2ed85e11102) (w 0x5aa3e0c6eb10fe 0x10ec039854b170a 0x1de42cf89630f82 0x287452387a30bb6))) (q (q (w 0x21dc43f878b0f5a 0x1b4c27d86eb1102 0x58411183e10d62 0x88e0e380030b9e) (w 0x133c07b8b151041 0x2ecc02f806d09f2 0x13ee591842087c3 0x1bfc50e83f907c2)) (q (w 0x21dc51f88810f16 0x2b723e0c4a70dd6 0xe844c647e38916 0x10841bc826511b6) (w 0x2ad43c586ff07c2 0x176c25387c10fc6 0x21fc51f8a470bc2 0x1bac575888110ee)))) (q (q (q (w 0x4d420e86888f83 0x152c0b584470bb6 0xfcc3c5880f148e 0x220443f843b00e6) (w 0x173c0b086eb0f82 0x1a2627881c70006 0x17dc38247c18446 0xf84452c28509ea)) (q (w 0x31246ac4a70dfe 0x27426788dd815e 0x1da4410813d04be 0x40458a887d0ebe) (w 0x5b45d08237008a 0xf4c0b582850506 0x23541f08bb30dfe 0x17842ed87e3094e))) (q (q (w 0x28fc50e8a470dfe 0x21fc3c587ad0eda 0x1bac575888110ee 0x1f0411181c70006) (w 0x1bac56e88768ebf 0x88c3af876987e6 0xde441e4223838e 0x1c0c09781e70dd6)) (q (w 0x9c40b08b4912fa 0x82c10985d500e6 0x1b6c5ec45d583ee 0x17543afc6d50e07) (w 0x175600181c70446 0x5a4412813500b1 0x16655380f10256 0x1c320b1c16309f1)))))))) (q (q (q (q (q (q (q (w 0x2edc1bc8add0bee 0xa0c119825d00b2 0x28fc50e8163050a 0x220443b878b0f5a) (w 0x5844bd84f30dd6 0x23ec5a484f104e2 0x84410988a103fe 0x58c45240598ed2)) (q (w 0x287451f88810f5a 0x16447986eb10ee 0xc11185d50ed2 0x2f6c4804059838e) (w 0x2eda0b1c961179a 0x58c09a816701e2 0xb7413f823317d2 0xe2c3a983bb0766))) (q (q (w 0x9941ed8bf106f2 0x1e2c3f9827102c2 0x167c44087ad1536 0x2f8c43f8a470bb6) (w 0x58e3758877143a 0x8640978379060d 0x23ec46d86d30e12 0x25f448d897b1142)) (q (w 0x207c261800302c6 0x21dc50e8779099e 0x291c2f085db094e 0x58e0e386eb10fe) (w 0x1d720b4c38d04c9 0x1c243da83910aa2 0x58c1c0816912ee 0x1eb454d87970632)))) (q (q (q (w 0x207c5f180031102 0x28743bc806d099e 0x17842ed84a710ee 0x71c375887f148e) (w 0x5a61dc83da82c7 0x1ec433889770182 0x20740b185a50de6 0x1fcc18c806d099e)) (q (w 0xc44087ad1536 0x1de45f185db094e 0x287443f8a470bc2 0x71c375887710a2) (w 0x287427d88808183 0x3020b1c6eb10ee 0x71c001816300e6 0xff424582fa8183))) (q (q (w 0x17fc16e8b7682c7 0x21dc428827f17ee 0xd7c44087ad1536 0x11ac1dd8b4c8447) (w 0x205423684cf0b62 0xe543ee87e10fea 0x1eb454d8223046e 0x88e1af84a71102)) (q (w 0x2642678763104d 0x119c26740998922 0x6543c68815000e 0x2640d880df0aa2) (w 0x8cc5db80f102ce 0x58c11183890bfa 0xd7c210805f00da 0x58413283db06f2))))) (q (q (q (q (w 0x1e2c3f982710632 0x2a6c43b88510f2e 0x129c44087ad0f46 0x21fc52385e10bb6) (w 0x56423e40078dd6 0x28b4212852502ae 0x16442c2852b12f2 0x25ec47d898d09c6)) (q (w 0x167c003897d1236 0x1bac43f8a470bb6 0x2edc11985fc800f 0x59c03680f102c6) (w 0xf6c1bc81d10842 0x1fcc138816104ca 0x1eb43d1887710a2 0x1bac440878b094e))) (q (q (w 0x6c636d895a832b 0x1640018007032a 0x21fc52385db0bc2 0x1e06081c70dd6) (w 0xde44518987126d 0x1cc1f28421053e 0x1e2c0e38319000e 0x1e8c54d887f101e)) (q (w 0xc37588810f5a 0x168c1a18bd8800f 0x257202cc7b51232 0xe4c1af80590db6) (w 0xc64598823704ea 0x1eb43d18a9b0fae 0x28745f183d31102 0x1f7c02f86eb10ee)))) (q (q (q (w 0xefc23885b080b3 0x22043d68a9b0f42 0x291c2f085db094e 0x21dc50e8be310fe) (w 0x15b43da40c18dd6 0x1d4c06083c112ba 0x22043d68a9b0702 0x129c384839117c6)) (q (w 0x21fc52385db0bc2 0x3063758877143a 0x1ec40cac6e112b9 0x30417086850ada) (w 0x1d4c59882750dae 0x1c2402c83810722 0x1d943fa88010156 0x133c40f881d0fb6))) (q (q (w 0x2a0402f806d02c6 0x22043d687a31536 0x2f8c1e985db094e 0x21fc52385e10ef2) (w 0x1663758877143a 0xa7c4c98bcd1321 0x2ae0b581350632 0x1cfc3a9825f12b9)) (q (w 0x133c12f88dc8183 0x1d9c3bd881f0296 0xe0438481af0182 0x11406d82370156) (w 0x5ac0b682850506 0x2a6c3b6878b00b2 0x167c44087ad0f46 0x1de45f185db094e)))))) (q (q (q (q (q (w 0x287443f8a470bc2 0x1ed202cc6eb10ee 0x1b4267881f0ee2 0x4f44ae8bb48157) (w 0x1694055816b026e 0x2f8c3bc80590b5e 0x2a6c43b8a1d0f16 0x129c44087ad0f46)) (q (w 0x21fc52385e10bb6 0x168c5b440598dd6 0x129c267881f0f6a 0x19842fc40ab9796) (w 0x3041e980aa8183 0x1e8c253806d02c6 0x22043d6887710a2 0x204c33a40ab8dd6))) (q (q (w 0x17f42678237103e 0x58c05584670bf2 0x1e8c43b885100da 0x129c37588810f5a) (w 0x4d436d86148157 0x1bac440878b02d6 0x176c02c859f0156 0x1bac43f8a470bc2)) (q (w 0xf9436d8aa880b3 0x1cc43f8a9b101e 0x2ae37588810f5a 0x2ac2d2813d17cd) (w 0xa7c02280db0e96 0x13240b5816d0506 0x1c02c807307ca 0x1e8c2f085db094e)))) (q (q (q (w 0x1eb44078a471536 0x1bac440887f0f16 0x1e0e380030632 0x166286849f0b35) (w 0x2da2055c689000d 0x274062414b87a6 0x40411b825f015e 0x5b41428283027a)) (q (w 0x1d9c3ad806d02d6 0x209c39f873b099e 0x1bfc56a8b6f1596 0x16bc1f08aac813b) (w 0x129c46a809d0296 0x2ecc2f085db0fc6 0x28fc50e8a470dfe 0x21fc3c587ad0eda))) (q (q (w 0x1da4575888110ee 0x1c0e380030dd6 0x84c0d840038156 0xc0415b82b8800f) (w 0x1c001409d8612 0x6ec06940038e06 0x542e184d503da 0x34a003c1590162)) (q (w 0xa055c0b509aa 0x4d415140038daa 0xfa2057c6d305b6 0x123c38240c58032) (w 0xfec59a8ac28297 0x1a1a0b1c6ff0786 0x254c3f441af90de 0x234a0ddc4e11716))))) (q (q (q (q (w 0x130c23140038006 0x21242cf804b0bbe 0x142c28f80e107ce 0xa8c2838743145a) (w 0x1b4c27180af0a56 0x2cd43e740af9256 0x1e2c49686ff07f6 0x71e17982ef0fe6)) (q (w 0x2fc40a584a714bd 0x22442f085db0786 0xbcc17781c7109e 0x9b429341c78ae6) (w 0x241c2e282238e36 0x1ad435d89e9038e 0x2484345861d0e3e 0x266449489e504e2))) (q (q (w 0x2bc13ac9bf008e 0x18b44f1842b1306 0xa8e319862510e6 0x2cd41dc838b0f9d) (w 0xf7449686ff07f6 0x213c3f9878b07b6 0x27a215bc5730bb6 0x171448382b70e3e)) (q (w 0x1ad435d82230b3e 0x9c4490868b0c3a 0x11c4cc892913ca 0x2bc4df82a30447) (w 0x18b44f1842b0c4a 0xc319898310e6 0xa8e504816a815f 0x148c2cf81350bb6)))) (q (q (q (w 0x138c29582db8a3e 0x189413d827505c3 0x18cc31689e30856 0x1384454427590e6) (w 0xb8402d806d08c6 0x88c4df427b8a56 0x2bc2b3827504f6 0x278c21586251306)) (q (w 0xc43986330c5a 0x2bc3948046815f 0x6ea023c0030c66 0x241c4548aa7061e) (w 0x7fc10888e91306 0x11c0fb820b0426 0xe00188730c66 0x187a023c6d7139d))) (q (q (w 0xdf45fc40af8d16 0xbbc17987b68377 0x9d636d89648447 0x5441d40038006) (w 0x9ee4e88019001e 0xb862ef8ac10895 0x1fbc3a18ac90ec1 0x1b7434342fb87ba)) (q (w 0x8645d543078e2e 0x71c4878aa706bf 0x24cc2708baf138e 0x22b4176899f13ea) (w 0x36c088438185ee 0x26940b5816d0e92 0xe044dc8073170e 0x213c3c583190356))))))) (q (q (q (w 0x88c3ba88491016 0x17844238a1d17e2 0x1c221c8c93313ea 0x28741c888f1071a) (w 0x24b21c8c5e1108e 0x297c0768bf1146a 0x16c440d82228727 0xf640da81cf06c6)) (q (w 0x1c3444887f30f2e 0x129c234866f0922 0xee41c941b5871a 0x1fbc1ee83db0716) (w 0x58e07681630e86 0x207c4468bf10ea5 0x1b41f084cf14a2 0x1f9c1e241cf80ce))) (q (q (w 0x149c35d861c872b 0xefe322842b0d16 0x154a1e0cb6b07b9 0x28d40dd43c5831e) (w 0x2acc14141bb97e2 0xc4b843e187b6 0x216c5ef828087fb 0x5ac0b680c70476)) (q (w 0x1e2c3d6885116de 0x112c40888090fe6 0x208c4dc83ef00e6 0x271c47886d3175e) (w 0x159c2b9857b0ba2 0x8ee4cf89330632 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,614087174935532993782779027481),(2,8228216236355917185054),(3,318541019783479629577375241088278457360519),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,128452094959185749134639109),(35,126458199482454),(44,41875631329832079799190747713813840020),(76,24483625863555102978187268),(78,40546200519844672831317679896287002769),(85,7637744768021773295756),(87,1148545463832297638),(96,1603340298196131908),(98,579421832443704368047410167940),(99,1703885830509216145508482672541700),(117,1121523314164293729),(118,2555846082063747991168796903096350),(137,1135012671898681500),(159,711616573504430103),(165,1711436584052203597),(177,9718083526868462428523564682446909519446936550994171599650413477410111513),(180,11806208967541325561887),(186,17047404670),(202,1040451),(211,7674552683927042113669),(215,1837529677708247086),(216,12885893184),(218,772471298384771826671716863477047364424203924120170397725),(221,4686035995257544859680),(227,1393940870750352041390638252023289298980954137),(231,766327097454387958530427992097476807886726525986837569545),(233,86440004095051986280595478),(243,337597995446056364462690448302451536887956),(245,9298023808193998979227),(273,122105418783587037975224354),(285,12806807936664002588590528705017083737040511932483745903542297),(288,10773348927599370608644),(298,810742502202318980),(299,1026915284316102788),(300,1026919682362613892),(301,1026919682631049348),(306,4464580475937112850464),(310,105014636109975),(311,126455515504774),(314,14362288214),(316,12986944728737727643663),(317,981902380337037398),(323,19647332212727234408218646),(325,101716705206406),(326,139654687867004),(335,27040902536520921145841920936957273349279398821892),(337,1589788262325731336),(338,1703885830509216145507382959587332),(342,14794766160564486242338),(346,123159664394295),(347,11419163613188379689935629776353675937587967287321),(351,1711436584655921197),(354,66498852993954016590741532),(356,235299515310100),(365,4381532852081564402411777093214216),(368,257520848090832965900827885576),(372,1148548761762881695),(381,9500886944629237499698341005953483151334449553416),(383,8633945523490613641361),(387,115465919361867876533780526),(395,11806208974137992675345),(400,11363757328497979400212),(402,38388006873149807557795872),(409,846777897163456660),(414,16711483432),(431,5030552625516973389041000359534712),(434,1950092727538901018),(436,1121523865061073049),(437,19647258394216945212899336),(438,15033172055),(440,9371986431472649093175),(441,1099002567986733211),(442,250089580302853539526126911513),(448,190836309442905039937919723576835392526970496835911705),(456,12806807936664002588590528705017083736133337952423559039287321),(457,772471298384704920352400561549987024310463101273582616608),(458,120897230824728158263427102),(463,9335106447525834768546),(466,139654687866976),(467,5111771392894694571468327620935828),(468,1121523314164293758),(479,9408879931166014644374),(480,4612100385331260817440),(481,12986944727088862855199),(482,8458463031318054892973848996839442),(486,628940642424295230179183345806),(496,257511175503540295367743766536),(497,628940038809967156755895484444),(498,12101519016052501323801),(499,887298196832829572),(500,896305396087570564),(501,950348591616016516),(502,124804368744580),(508,1878056576125411405),(509,10330361346456337719303),(510,614087174935424901342260699161),(511,11953940561512800755716),(512,11953940565911115702276),(522,1026937276964864197),(523,954875284611965060),(524,1026932878649892996),(525,1026937276964839556),(529,12027736550504854511622),(538,963883583378350214),(539,1035941177416278150),(540,1035945575865442438),(543,9002984003701568995476),(544,1531305793096949828),(569,15053020595190753755202),(571,923326993851793540),(574,932334193106534532),(576,11806479192864883712025),(577,986377388634980484),(579,119860593524899),(597,108312969494662),(631,68725181423645),(635,1589821251701473300),(644,990910679573102740),(648,9408812373322977501337),(650,1121523864859910328),(651,70730683680981960566825122),(653,1121523864994226360),(674,1121530462131003576),(681,1878052727834763290),(685,62870636662092569238446216),(688,1013431976379195542),(689,8302003217603390636168),(694,12987079838376621506589),(740,1121523316177813670),(742,66497856833787026402869393),(759,128658297356515),(765,1932061834005889044),(770,10330505466592283009046),(773,1062977070777794724),(776,544759509646406076895413289100),(779,309517654655852345188548050980),(780,8302007728900404797638),(781,1013430327178879174),(818,1135037413527748780),(821,1148555905367113890),(825,1639370194458083372),(833,1144045712428294318),(840,1148549309102653602),(844,1144045712428351662),(850,16710631478),(870,4464580457792821968916),(886,972895730300797075),(887,2398355985748044578848),(895,10330559509787811454981),(901,3481957),(903,76472896991841243612201108),(908,621519652276904190395108573318),(912,999917328870326343),(914,139650056773684),(919,136903425425463),(925,14351864145614343290884),(926,16913473660),(927,14499438098204019703812),(928,65968618528940182089046182059986534404),(929,3449113),(930,14352044302795457003554),(931,14942159955973048942596),(933,15089733908562725355524),(934,7748447747163028619411),(935,229252201357332),(936,10330415389651463372805),(937,14499618255385133416482),(938,10367538570177045364744),(939,3547445),(940,3121461),(943,1581177),(945,3350797),(949,3318031),(950,3547409),(953,10330505466592283009044),(955,3350805),(956,1711436584656273485),(958,1744450650320982405170890815881220),(959,9371635122109512581172),(962,89464237222577360865640456),(964,3514649),(965,3547417),(967,3318043),(968,3350811),(969,3416349),(970,2531613),(971,3547421),(972,3383583),(973,3514655),(974,3547423),(975,3350821),(977,89464348029139843910148101),(979,2892073),(980,3481897),(981,9187577554024525275320),(982,3547433),(983,1860020734991491098),(984,14352044320389790793794),(985,14610298719827390726178),(986,14499618272979467206722),(987,14905446625006743552034),(988,15089914065743839068194),(989,14942340130748496445506),(993,18858582120),(994,563000534983155732),(995,65288783413198209519108231),(996,563003283292266521),(1000,1445708812874547232),(1003,3547447),(1004,1860038329325281306),(1010,1040449725718405270),(1017,3547457),(1019,3088713),(1020,7969822190145161576581),(1021,3252549),(1022,3318085),(1026,3318087),(1029,3449161),(1030,3481929),(1031,3514697),(1035,14610298737421724516418),(1036,3318097),(1041,73752592532275842887622813),(1042,864771401797632064),(1044,229254349103124),(1045,1121523865933775032),(1047,3514709),(1049,1121523316177961144),(1050,1134987379439861884),(1051,1143994578694602878),(1055,80273342496822),(1056,1035908187637710950),(1061,75564874335441879479607453),(1062,684627416702812184),(1064,3416421),(1065,846777897163235461),(1066,1035937873579024425),(1072,9187509997278986576008),(1076,1387164214124421140),(1078,1387164214594281513),(1080,1134992872366907445),(1081,1026930674324283433),(1082,980480551227314684194674253890),(1084,8560329705971109666951),(1085,1121523864859648153),(1089,8449581680390435315848),(1090,8449622214436684636296),(1091,7969952822025031950489),(1092,563009333223923780),(1093,1878056573977665577),(1097,3383679),(1098,1117012568181407864),(1115,4685801179856761649532260978843780),(1118,1697892797807820832),(1130,1280737349442921090707301909435853281693585733261452676063395884302361),(1135,9371972920119111884869),(1142,14228070484),(1147,1022420481855627428),(1158,1022418282630906004),(1166,139642339319839),(1167,1026930674324283446),(1168,1148545463832068262),(1170,900806791725064255),(1174,11806479192865621934111),(1176,2398346974700163596320),(1182,833250051756556328),(1188,968391031027835033),(1189,127008962560166),(1190,16711122999),(1192,1387155418031357977),(1199,73751411801025943633567877),(1226,139654620708919),(1227,12544200348022021005337),(1229,27808430103891370167140360),(1230,29319587378409656903999496),(1232,1116972980930379896),(1234,257520848017045989605989679112),(1236,3394583733124747919368),(1243,1711436584387575837),(1250,8449437547608159715461),(1282,11806208974138932191261),(1283,7084401004151520624668),(1284,2892057),(1285,29319919527889374464344072),(1286,29319919527889374464360468),(1287,828761848849604741),(1288,6936804533563372576901),(1289,9002839869819446468756),(1290,1387155418501259289),(1291,9408812373322977894598),(1292,3383607),(1293,2547993),(1294,3416445),(1295,194072191664188),(1296,7564052382712138514580),(1297,1071984270167023814),(1298,74959046136860937992806449),(1299,73752444949314401467441285),(1300,1697892797807722528),(1301,1013428127551529110),(1302,7969952822025367494789),(1303,1387141674135953433),(1304,977347095474798616),(1305,8117540287063797440665),(1307,1134992872366907446),(1308,8191327264457543114887),(1309,169882935853116),(1310,9408812373322977501334),(1311,3416405),(1312,2892117),(1313,73753182891143743537709225),(1314,37480722217145821701881905),(1315,3514721),(1316,2892097),(1317,125355601207437),(1318,30527332484806378459922440),(1319,8523368657784919367830),(1320,3449173),(1321,76473561074627897156280521),(1322,119988322814686348131360772),(1323,8560320698775009566884),(1324,16711139452),(1325,689132662241525788),(1326,7969952819276588228756),(1327,2150158270771006118241827568320546),(1328,9002857885867424587923),(1329,62870636653085369849487502),(1330,7933005284632488460420),(1331,9003002018649968648340),(1332,139654620708951),(1333,9335025395928627650708),(1334,7674624745369370738828),(1335,8560262140434176327816),(1336,3416373),(1337,154485410668564),(1338,382843355278901268),(1339,977365239832690760),(1340,29319845709414273399390228),(1341,7969961829224622055559),(1342,7969952819276588228755),(1343,10330320812410021150725),(1344,3449209),(1346,70126220762169645747732615),(1347,8560320698775009263749),(1348,12986944727639021322271),(1349,8449599696438547349637),(1350,9224371956933029240979),(1352,139652339056695),(1353,9003029042996780351666),(1354,89464237222577360865640473),(1355,563003283292323869),(1356,1121523865061335224),(1358,65289410570967669760229521),(1359,9408830389920510238877),(1360,16711352344),(1361,1139531116677685405),(1362,7932901679850289528979),(1363,968373436358566035),(1365,1121498015665127448),(1366,4828252907237444143471847250874113331575332872),(1367,5829855727766254919704),(1368,4612100385331395133472),(1369,2629929),(1371,9003029041896664555698),(1372,8560262144832491298952),(1373,1531277205324406809),(1374,45036065872384181066211336),(1375,1121498024121794712),(1378,139654687866944),(1379,8296198800007641901093642259603464),(1380,3449129),(1381,10330559517484392849427),(1382,10201587736),(1383,229256563753020),(1384,4612122918174146920480),(1385,194069977014340),(1386,8296198800007641901097490684575769),(1387,5050765687505735029095518341333024),(1389,1121523864859771033),(1390,229254349103172),(1391,250091696365773245791533867033),(1392,95668787273862),(1393,109413085282471),(1394,89464348029142593159110694),(1395,9335151503865624019122),(1396,1121498020564074520),(1398,563000536661000252),(1399,13134536684180303421481),(1400,29319919527907518889558048),(1401,8412616123095850721344),(1402,2398355985748044546068),(1403,4612122919274463854624),(1404,16711139382),(1405,176480005750844),(1406,99135643779503741924089881),(1408,76473561074627897155887252),(1409,1261090910939324424),(1410,1531279404817883209),(1411,136902083592256),(1412,1531277205727518788),(1413,4949482416688577839808584016896020),(1414,29319587432472643843104788),(1415,169880721203220),(1416,563000536660934676),(1417,4612122914324849532953),(1418,14647012050793696116740),(1419,563000535318700052),(1420,9187541525778134745284),(1421,9003029041897000100018),(1422,99135643779503741924089864),(1423,208923115102300),(1424,67102393593621030745907350),(1426,1711436584052170821),(1427,12885942336),(1428,1026930671908069430),(1429,1071986469256953937),(1431,12987079838376621940768),(1433,8633927506343123763357),(1434,10330559504839942021139),(1435,3579091739247865233428),(1436,9335151507164830122148),(1437,67102393472023290916814995),(1438,2531609),(1439,7379454324941129851014),(1440,77078171589914098054824056),(1441,1481701871268823048),(1442,1265564827779727392),(1443,589386673887543595365914116583328464478233),(1444,864776896871931929),(1445,1400637077976170504),(1446,2515281252579394438835855339831324),(1447,1531277205324800068),(1448,2039932),(1449,16912449623),(1450,2433305),(1452,12986944728738600034329),(1453,2039895),(1454,3394583733124747935764),(1455,1337626270712234020),(1456,17046683735),(1457,1148555359436914878),(1458,136903559659575),(1459,16711860310),(1461,176480005619772),(1462,186930197921877),(1463,10330424401798990340103),(1464,7084274891259944075280),(1466,14362337334),(1468,589410269631713808884783261604133761974297),(1469,9408812373322977894601),(1470,73752592536779443454517381),(1471,9150589481488032718968),(1473,144295842350413748652658166244084816379938),(1475,812120101569144593535388164121),(1476,9371927887426608054398),(1477,62871559003799854209179781),(1480,564563528550763975474693677192),(1481,7932996253789706584092),(1483,12987070831176964505632),(1484,208924121587772),(1485,138553901154425),(1488,1531274456545304595),(1492,7969961827575153287318),(1494,74961555258889419034435704),(1495,631424381369419376136188829816),(1496,9150553421901131186296),(1497,186923151433795),(1499,614076294861681134167680811156),(1502,13422764104),(1504,8781695141208057897161),(1505,1148544913740849353),(1506,16912449657),(1507,262470492148165809933201719312),(1508,8523395679932775022793),(1510,999917329072070806),(1511,9003002018100078477460),(1513,1004420922859765790),(1514,1139542110049312935),(1515,1711436584051941421),(1518,1396146124343336982),(1520,89464348029135995417985029),(1521,208915598762076),(1522,1333122667058061320),(1526,1878056576125411401),(1528,1711436584052072507),(1531,1603340298196131876),(1533,8117535783463566090397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd92140c38d143d 0x1c243a98891075a 0xe4c2678551103e 0xa042f084a7036a) (w 0x26e41c088f1071a 0x274c4cf89f51266 0xbcc17782f71402 0x1ecc5f08b14836b)) (q (w 0x5ac1d68139067e 0x1e2c3d683d916de 0xd9638488910fe6 0x1c5258b3f01ad) (w 0x4bc0f38bb70b26 0x1e0c3a040078432 0x266c56e810501ee 0x1c0f3c9c707e6))) (q (q (w 0xdf41c687b311e2 0x1694487836506f2 0x129c26483930a9a 0x10ec03983910986) (w 0xbbc17988ad036a 0x27d449982ed05ee 0x584138899f13ee 0x262c1fe8a010476)) (q (w 0x6d600189e713a6 0x1edc4e38acb0e8d 0x2fc41d9838b175e 0xf745b787a311e2) (w 0x1eb45a38a1d07b6 0x213c42387f30f16 0x10864cf89f51266 0x2b541da88430b61)))) (q (q (q (w 0xfe43f6878307b6 0x58e2f084a702c6 0x2c54119875516dd 0x3c407b81050666) (w 0x73e3d981cf1352 0x28743a18ac911a9 0xf6c3f687ef147e 0x58c23481cf0766)) (q (w 0xe2c4788baf138e 0xf041bc837d071a 0x26e421085e1094e 0x8ec4cf89f51266) (w 0xa7a0e7c9d31402 0xfcc3c587ad168e 0x17844d2884f07ee 0xecc1f0429f80e6))) (q (q (w 0x27400343f784be 0x169448781e70da6 0xfdc3d983930a9a 0xdf41c6838b11e2) (w 0x13341e088ad06f2 0xa7c26184a70992 0x6d40e7843b00e6 0x24cc49a83190476)) (q (w 0x274c4cf89f713ea 0xff41ae898b13ce 0xc500816104e2 0x4f409c8190800f) (w 0x1fbc3d7874302d6 0xdf41d683d90fd6 0xbec1c587b6813b 0x1e4404e822307ee))))) (q (q (q (q (w 0xb8426287bb08e6 0x2f3c4dc83ef00e6 0x23c4369812f175e 0x15ec2bb856b138e) (w 0x24cc18c85670ae6 0xf1204ec99f13ea 0x5ac3dd813d0272 0xe044dc8073098a)) (q (w 0xa043bc878f11e2 0x27d449983910446 0x2fc4427878b133e 0x2742ed8847143a) (w 0x10845bc83da8323 0x176c42787f30322 0x279c5008007013a 0xff4001898b13a6))) (q (q (w 0x23c2003c3fd0dc2 0x15cc2bd89c717f6 0x1ad438d409d8ace 0xefc30e826d0323) (w 0x6d6215868b1242 0xed409e87d70685 0x17142ed890f109e 0x24840da825d0b3e)) (q (w 0x2744b889950856 0x18a431a89ef1372 0x274c13880070c4a 0x1e001898b13ce) (w 0x225426c840308b9 0x147c29185bb0096 0x27621684e316f6 0x149a0dac7f307b1)))) (q (q (q (w 0x1b744f741cf89c6 0x21ac1d8830683cf 0x27fa11dc7b514be 0x1fbc1ec426d8e3e) (w 0x3c45a142818e86 0xbee1368994853f 0x1e001800707fa 0xc1e5d88b7f0a49)) (q (w 0x28021c0c6e513dd 0x1e00380030e52 0xc1c8c6e112e1 0x2d2c1a14007800e) (w 0x1c142f984f48727 0x2f221e0ca3f143a 0x3421e2c52b09c6 0x2ea068c0d703c2))) (q (q (w 0x10ac23141e18022 0x136444a43f98c8a 0x1ca44ca43fd89a6 0x119e4c5842192e2) (w 0xe00180070426 0x16bc003c1c7056d 0x11ae51f8aba856f 0x142c286849f0831)) (q (w 0x11c6005811d08db 0x1b84248c7231379 0x2584001807309e7 0x1a3c31144fb80e6) (w 0x190c37a85190b63 0x147c02a815a8ba3 0x138c29684710a42 0xadc4ba45d58d8e)))))) (q (q (q (q (q (w 0x2454395872312e6 0x2c522f9c96d12ba 0xfee1fd8b350dfe 0x258a2fcc6dd12d5) (w 0x23e42ea85f38be6 0x111a30ac00302c2 0x4c4406850d07de 0x10740b583e90f0e)) (q (w 0x148428f813502b2 0x1b1c271852d08e2 0xe2c33886168cdf 0x1f644224617846e) (w 0x1e3c2d18b2f031e 0x131426487b714be 0x266c4d2861701ee 0x63e4ce86350ae6))) (q (q (w 0xbbc556883109e9 0x25cc2b981bb031e 0x25b44ae89150e56 0x1c8c4ba818f8c6a) (w 0x73433789631652 0x25a448b86350c2a 0x256c00184fb12c2 0x14342b38abc8377)) (q (w 0x15ec57b46158a0e 0x106233ac8d9146e 0x28dc57b4685801e 0x141c2868567025e) (w 0x19d44b9468792e6 0x240ad85228ceb 0x127c2e58419096e 0x19d4097850b0aaa)))) (q (q (q (w 0x11c42cf85cf0d0e 0x584391872b09c6 0x1a26296895b0d8e 0x1a14097849f0a15) (w 0x19d64b786870cea 0x142c286849f0d09 0x170c39586748d0f 0x138c29686890b7a)) (q (w 0x19d64ad859f0d8e 0x1c344c72b12e5 0x25b44ae89150b3e 0x1bcc0c78bd28de7) (w 0x256c33a89631652 0xc4b081bb12d2 0x18d4337418f89f6 0x175437089bd1276))) (q (q (w 0x9dc1ed41bb82c2 0x27ac33783b70686 0x17540dd892b1362 0x1fbc3c08a1902c2) (w 0x148409a816b0e86 0x6ee39184e30a5a 0x19d62bd838d1561 0x1eea379cafb07b1)) (q (w 0xfda381c5ab0b46 0x286c1a143f785de 0x16ac2d188168e83 0xc0dd872e8e93) (w 0x18d433785d48377 0x260c48d897b12fa 0x13ec00181610376 0x9e40ec41bb831e))))) (q (q (q (q (w 0x1e043a187991092 0x1eda13cc13d02d6 0x3dc08287470c2e 0xfcc31a85731336) (w 0xeb41db8a590bab 0x2c243dd46178766 0x2e1c11184c50992 0x28fc3d4880d0506)) (q (w 0xfcc31a87830f0e 0x19bc5b786168cdf 0x1c8c4fd4617875a 0x1c8c49c472f876e) (w 0x1d6e39189a68eab 0xedc39787550c2e 0x17541be83648c2f 0xd9631a83f70ae6))) (q (q (w 0x18d41f082f314b2 0x185c37083930282 0x15cc39589a287ef 0xf944048a3f1766) (w 0x201c37284228e5f 0x1e2c4078ac7088e 0x11bc060885910ae 0x5041f9863507ee)) (q (w 0xfde39786170726 0x89e1138b5f17c9 0x1d4c11182370509 0x13142118803100a) (w 0x1ea44068b87088e 0xeb419f816b0f0e 0x98c31a83f3044e 0xd9211bc26104be)))) (q (q (q (w 0xfcc11385d50542 0x645c4433f8c6a 0xcfc4a6436593fa 0x89c1fb826104be) (w 0x17f2237c63507e6 0x1fcc42883db04e6 0x11bc1f288111012 0xfcc11383f7046e)) (q (w 0x1b844fd43e58c6a 0xf9627983e50e46 0x1b841fbc72313d5 0x13ce09e839288df) (w 0x11ba2eac6e113d5 0x263a1f2c00307ca 0x2632237c7230dc2 0x11ba30bc5730e56))) (q (q (w 0x13ec00181bb07ca 0x14b430a41bb831e 0x171448043e589c6 0xed41f286159396) (w 0x18523aec59f076e 0xe4c09e83e50dc2 0xfbc2cf86c70eba 0x24942e289bc8ebb)) (q (w 0x203420e8b1c8ec3 0x5b40ac87870a46 0x1a14078813108ee 0x244c2de85c30d0e) (w 0x1d84391893b13fa 0x138c29683e508e2 0x1b1c1db83b50c2a 0xa7c34347618b3e))))))) (q (q (q (q (q (q (w 0x107425b85bd15fa 0x148c4de89fd1226 0x1854271852d0e46 0x14b4285429f8d8e) (w 0x1b8414f476589c6 0x1d841c98135027a 0x23fa3aec0030eba 0x241a3b3c9bd0b8a)) (q (w 0xedc1da89eb0b8a 0x241c2e285d48ed3 0x1d743b48393027a 0xf941f787608bab) (w 0x18543b4859f0d8e 0x272a30ac3b7076a 0x4c4343475d8e46 0x5642de85c3106e))) (q (q (w 0x14b4238829f1226 0x167c1f283ef09c6 0x88a14fc9fd0d8e 0xf6c49680ad0ed6) (w 0x1d0c3cc87ef03b2 0xa7c09e816b0f02 0x131439189fb14b2 0x185431a82e1099a)) (q (w 0x1b1c2cf83e507de 0x1b843ae83f70922 0x1754130825f0452 0x13ec001846f0006) (w 0x302056c1bb031e 0x88c40480c190a2 0x201c211837515fa 0x2b2c37f8ac70e8e)))) (q (q (q (w 0xfcc31a822716de 0x1e0c060866e853f 0xfcc31a8227053e 0x108c2b48ade8183) (w 0xa7e1f9880708e6 0x1d2c04d80290f0d 0x50414f8763158e 0xaac1d683930272)) (q (w 0x89c4ce80c10542 0x242a014c3f30c6a 0xa204dc9fb0b8a 0x133426284c90dca) (w 0xfcc397863505c2 0x13ca014c59f0ece 0xa601480c1876a 0x89e4d385c511f9))) (q (q (w 0x17fa14fc34102d5 0x176c1398569148a 0x21443f7884907b6 0xcfc14f87830e86) (w 0x8dc17084c5044e 0x1d9c04d83f30c6a 0x26e130825f0b3e 0x15cc2ba8bf71699)) (q (w 0xbcc13b827306c2 0x7541ed83d90bb6 0x21443cc87ef1092 0x5ac3c187810e86) (w 0x97c04d83b5027a 0x167c18c80290452 0xbcc1b08b828053 0xf6c1ec85db0786))))) (q (q (q (q (w 0x1e643f7884903aa 0xe4c3c0874304be 0x241c09e827902d6 0x26643b489eb0b8a) (w 0xc01489e51252 0x2b72014c6e10b3e 0x4f40b587830c2e 0xa457986e1000a)) (q (w 0xc0c781bb015a 0x2d540b5402989f6 0x2b62b985da8137 0xa600187350051) (w 0x1c820c7c57b0bb5 0x15cc4b941bb826a 0x8a62198522844f 0x84c3918b27131d))) (q (q (w 0x4bc098801a846f 0x9cc0ac88d084e7 0x1cd411b4277825e 0x256a014c0290006) (w 0x10b406242378dca 0xb3c33240c5884a 0x6fc06586ab0676 0x1c8c37089128197)) (q (w 0xa7e1db867484f3 0x70a13cc27911f1 0x34a155c33b1496 0xaac59981c10602) (w 0x32e18980e70196 0x12f425f8079106e 0x31428f852308c6 0x143424f858706ca)))) (q (q (q (w 0x138c516812f07c6 0x24ec47a843b09e2 0x58a0e0c4e113fa 0x16941ed87f1148e) (w 0x272c2b98007038e 0x24e44f583b50382 0x25d445889a713f6 0x1b1c138898f14b2)) (q (w 0x1cac37880290a6e 0x20fa003c0030e46 0x12f425f80790196 0x147c29184630b96) (w 0x4bc2c38593018a 0x23644b782c5122e 0x138c51684f10876 0x9c42e786e109c2))) (q (q (w 0x227a065c5370d8e 0xada065c0cb0dc2 0x25cc4ae896d122a 0x32c370895b12c6) (w 0x1bc43958723000e 0x1e001802904f2 0x143400c801507cd 0x245c09785870b26)) (q (w 0x13c446c896f058a 0xed433a40cb89c6 0x1c8c4c7897514b2 0x25cc48e867482c7) (w 0x58c37081c192b6 0xfa20b1c72b0e46 0x58c13c41c7823a 0x28b2003c003000e)))))) (q (q (q (q (q (w 0x101c232416389c6 0x1c8c001427989b6 0x10942e1851e8557 0x157c20180c4856f) (w 0x3bc2868bcd0a46 0x138c189811d02ae 0x29ec41f42e182c6 0x25bc271816305c2)) (q (w 0xc4419d433f922e 0x12ac15c8b330683 0x2e2c23283090602 0x25bc41f80850256) (w 0x118a1b0c4e1122e 0x13841b0842d00f2 0x29bc20d846086c3 0x864553836086eb))) (q (q (w 0x25cc51b8b1086c3 0x1cac46c81010aea 0x227c19f896306c2 0xa429b86c712b6) (w 0xd8600380030de2 0x1434201848707cd 0x148c2de815704ee 0xadc0b181cd0a3e)) (q (w 0x474139427789c6 0xfa42c3848684e7 0x23bc170401b8036 0x6a1f2c017154e) (w 0x9cc28687650806 0x138c15b816304ee 0x9de363853707ca 0x55c1f2c6e1106d)))) (q (q (q (w 0xa7c41a43f78a46 0x166a211c825106e 0x1d945e6855f08f6 0x4740ab80ef05c2) (w 0x173c21180170626 0x9dc0d581630d8e 0x9de29b84e314f6 0xfa41178ae7090d)) (q (w 0x19a4387446f87da 0x5c189811d05c2 0xfdc13b8a5308de 0x138c0b182b714f6) (w 0x22c213bc5370d8e 0x21423142e18dc2 0xbac570446f89c2 0xb82175c6210c3a))) (q (q (w 0x70a23dc3e508de 0x2e2c0cd83011666 0x23d44fe8b890432 0x27b225fc4e1001a) (w 0x1b8425f44f38dca 0x11942038039006a 0xb8617084e1010a 0xec50383410571)) (q (w 0x35c23280b30612 0x214095809f019e 0x228446d8b7109c2 0x3a1a0c00d1312) (w 0xb841f2440789e6 0x23d2170c47b084a 0xb861708aa70dc2 0xb8213cc08504f1))))) (q (q (q (q (w 0x29ba170c6f10a6e 0x444588b8900f2 0x1e4270846287cb 0x170c37083e4897f) (w 0x56453d852509d2 0xfda1f2c537085a 0x14dc23d800b09d6 0xa7c4e543f787ca)) (q (w 0x6223dc97d1392 0x119427084d91156 0x5b427e805b07de 0x213c423878b147e) (w 0x14842cf85bd0bb6 0x101a279c4eb02ae 0x4d42cf852109d2 0x1e2c42381670bb6))) (q (q (w 0xfbc27e8831147e 0x1384042827908ca 0x22c414f88ae84f3 0x13cc21182791142) (w 0x109423d85750202 0x14dc39583f70856 0x9dc1f282e107ca 0xa400382ab06c2)) (q (w 0x252003c0030de2 0x134c29184630096 0x9c40b080cb084a 0x58c271843b0d8e) (w 0x1cac0e040cb8a6e 0x23e415585f30196 0xc378802912b6 0x172a065c007017a)))) (q (q (q (w 0x147c231855509a6 0x27b42c380188383 0x109400d86e511d6 0x1d9420181c10856) (w 0x58413980950a1a 0x2f436382710b9e 0x6e29b816309c6 0x12c0e086e107c5)) (q (w 0x173c00d842d0a46 0x138c27885370876 0x9e62f786c08037 0x166c21584850e32) (w 0x14343b284030382 0x108c00b8313023a 0x138c36385cf012a 0xa7e0d5853702c6))) (q (q (w 0xca4242855d04f1 0x1a743b285cb0c46 0x14c23181c109a6 0x10b428f85230096) (w 0x584395801b053e 0x14dc36382710b9e 0x1bc439184e3017a 0x70633485ee8037)) (q (w 0x116a13cc09506e9 0x134c14fc4630062 0x148c29284e90b96 0xb8613c800b02b6) (w 0x1b94194c6e113e5 0x116a1f1c42b06c3 0x11d426983e58836 0x148c29284e90b96)))))))) (q (q (q (q (q (q (q (w 0xb8400483750096 0x173c0b0872307c6 0x6c05e853704e2 0xc37880290196) (w 0x1c8c13b401b800e 0x32e29b86c7067e 0x1884004804d06e9 0x1aec36e896b05d6)) (q (w 0xa429b827105b6 0x9de4b185730006 0x25d413b842b0bf1 0xc395872312e6) (w 0x1c378806d0052 0xc014801b0196 0x272c2b982da84ef 0xd9216dc6e11406))) (q (q (w 0x1b416d84e90dc2 0x9e414f84d309b2 0x2f605e827102c2 0xd8213cc6e513e5) (w 0xdd435d804d0c42 0xf8c05e800914f6 0x2f629b872b0e46 0x9da141c7a70505)) (q (w 0x1c00d80cb017a 0x1e00180290de2 0xcda00dc11d0a19 0x1c2a240bd92be) (w 0xc01485370d8e 0x32e025845c800f 0x1a13bc4eb07d5 0x2092003c0030e6a)))) (q (q (q (w 0x2a9c450846f097e 0x10b41a083e885b7 0x246c29b86c705b6 0x2d2447d865b154e) (w 0x8440ff82130416 0xc01480070e6a 0x1e05181ca8007 0xa60978b33066d)) (q (w 0x275c370800312c9 0x2bda001c0030556 0x4f448142ab8b3e 0x110c25685de85b7) (w 0xbc40b442e1898a 0xffc3fe8864867f 0x28743bc43418ce6 0x35401580d286c3))) (q (q (w 0xf8e34586aa8057 0x177a1fbc2f507b9 0x16ec28f43ff8b5a 0x1a2c322861c880f) (w 0x2a041e086ea8837 0x108e3f687ef0783 0xf0642383c11091 0x11be09e83b50685)) (q (w 0x18741d4c3a90c3d 0xe1c383447b8e2a 0x167423c8598890b 0x84426685de895b) (w 0xf3c15983d089e7 0xf46362850c879f 0x10da27dc3f315d9 0x13443c4545809e))))) (q (q (q (q (w 0x15ec1c78af68ad3 0x1676040818c8b33 0xfaa2eac6430de9 0x195441545ef80fa) (w 0x148425b84368be7 0x95a2fcc4eb0a46 0x2b6a2ffc03b0c06 0x12c0c646158c9e)) (q (w 0x284c12b4617830e 0x28406b466f8672 0x1c8636983368e33 0x1cbe33d824f0c11) (w 0x1d8630e80eb0c3d 0x17f23b1c5ed0c11 0x60a3b4c82d0e16 0x2c623b5c11f0102))) (q (q (w 0x148a3b8c63d0bda 0xfcc4cb477589c6 0x18f42f687608ef3 0x14dc215845a8ef7) (w 0x1e3e29b87aa8f1b 0x1e8629e84090a0d 0xf723d1c12b1389 0x1ea61c587a797ae)) (q (w 0x1f323d5c5ed0d81 0xe428545fb8bf6 0x1f0636287b58a0e 0x17823e7c20b1339) (w 0x6543ad47d98416 0x1f6e2b98bb2832b 0x14223eec21302cd 0x17aa3efc12d0816)))) (q (q (q (w 0x1b6c4cf47e189be 0x18720cac95d032a 0x1f9e34987e3884e 0x1fa61a582490665) (w 0x1fd6271852f0a21 0xc723fbc7f7088d 0x13344d2410b8216 0x200616782548ffb)) (q (w 0x1182401c4090a19 0xa7c1f248058856 0x201e373800287cb 0x148a408c75710b1) (w 0x1482409c521096e 0x87454e48158a5a 0xc743ca81b29037 0x142c24f850c8f2b))) (q (q (w 0x16602c850a903b 0x8e457788110635 0x2244384481f870e 0x209e2188a169043) (w 0x176a416c5c11029 0xbdc1ed4835840a 0x10ac3248a6e9077 0x8e431485fc907b)) (q (w 0x147c02a85208c53 0xed410283da9087 0x138c29688429093 0x12cc274801490af) (w 0x118c53785230a4a 0x216e02680530a6e 0x148a432c1590a4d 0x1a0412a486b80a6)))))) (q (q (q (q (q (w 0x11ee345847a90df 0x7ca43cc06f02d5 0x200a43ec3ab0152 0x1ef417c48038d9e) (w 0x14ac3658a529147 0x48c58048a589c6 0x138c29788a98d96 0x22be26984649157)) (q (w 0x1182469c1ff0bb5 0x16e451c48d5885e 0xed40fe83d891bb 0x4a4204850891df) (w 0xc4c27580ee91e7 0x9ba47ec14f022a 0x240e14e829905fa 0x200a48cc4e70a15))) (q (q (w 0x17b4306491b89ce 0x249604984629247 0x210a494c42b0c45 0x192c37a492b89d2) (w 0x24e61c3831a926f 0x18824a6c4eb149d 0x192421582eb10b6 0x35a4a9c5ed10b7)) (q (w 0x257e26e895d8146 0x134c328840908b5 0x8341ec4977884a 0x25f621b851e92f3) (w 0x299a479c54111e5 0x14824c4c1290a5e 0x1aec303499789d2 0x183440086069333)))) (q (q (q (w 0x246a4cec6b10d76 0xe40c4491b822e 0x11e42e549a38062 0x26a634d8608934f) (w 0x18224dfc2cd04a9 0xe1c1ec49c58cf6 0x212e1e3884a9393 0xc0415c866b1666)) (q (w 0x10cc13b49d18612 0xa6a13bc5250a42 0x9524f2c26905fa 0x81444e4a078076) (w 0x84c5574a1b842a 0x3ec086874a946b 0x29162b98adc9473 0x26da203c4e9080d))) (q (q (w 0x80c2ef49b7871e 0x1a043074203899a 0xabc15983a28c1f 0x1d5437089148747) (w 0x15ec1c68af68d03 0xa0614081668eab 0x221a529c5af166d 0x14ac0b14a678a86)) (q (w 0xe3421183d882c7 0xf62211c57f0412 0x13842324a8383f2 0x252e215894a951f) (w 0xce254dc5ed1785 0x14ac4014a9d8d7e 0x128420b4aa989c6 0x1c6c35b8526955b))))) (q (q (q (q (w 0x2ad632e86f4955f 0x13e255dc0f11615 0x13342f04abd8ae6 0x16c613485b09583) (w 0x143a561c64315b5 0x12342c046b78d6e 0x11ee321847a8b03 0x1a0449986db1229)) (q (w 0x24560a7894c8d03 0x20523b2c6c50ec9 0x14c446e481589c6 0x246e2a0891a91bb) (w 0x2452499c6d31311 0x14f444249158a72 0x208e36988228a7b 0x1e82416c4e31059))) (q (q (w 0x14dc41e47a18d9e 0x22163698b7c907b 0x25da4a6c64713c9 0xd3c56d49778a56) (w 0x16c632385b09313 0xd82238c6d308e1 0x442fc43618afa 0xcfe100833e8bf3)) (q (w 0x19d245bc009116d 0x14ac04e4675841a 0xa63698028813b 0x22da238c4e708e1) (w 0x15f40a548b780fe 0x18b431989e28297 0x250404888ac8afb 0x1bb607086ec8c5b)))) (q (q (q (w 0x17f211fc23f063d 0xc7e18f89e39022 0x180e01d86030831 0x279636c86e313dd) (w 0x20da563c64508c1 0x71a565c155029e 0x113c28541c78262 0x149a227c1c70a1e)) (q (w 0x15bc27a4ad589d2 0x1cec3b7810e95b3 0x4942ce410f8d02 0x53c08a81868b3b) (w 0x1dbe37289d8830f 0x27de4fb86db12dd 0x1b5456fc6db12e9 0x2bae4ca897095cf))) (q (q (w 0x1c6a579c6d904e9 0x1b9c4e946958d2a 0x2bf65798afb92e2 0x1c2257fc6d91399) (w 0x83c1fb4b018716 0x12c027852487ef 0x16e40ab82769617 0x186a588c0170016)) (q (w 0x1aec287461b8856 0x7f40b54b1d8d5e 0x177c24685da9647 0x1cee340873a891b) (w 0x1d2a39fc6810e7d 0x1a0458a474b8d02 0x1d1e3408746962b 0x1ee23dbc6810f6d))))))) (q (q (q (q (q (q (w 0x1a043d947b98d02 0x1d1634087448f67 0xab23a9c6810ea5 0x1a043be42ad8d02) (w 0x8ee340823a8efb 0x88a52fc68114bd 0x1a041fd42238d02 0xa9634082a487f7)) (q (w 0x2952063c681018d 0x1a0451c4a558d02 0x28e62628a5e8d03 0x2cb6465852f13a5) (w 0x2cb429685431185 0x75c021874a965b 0x4240d680f903aa 0x75402181d69663))) (q (q (w 0x160407d86810326 0x1ec43c888391662 0x177c24684a908e6 0x1fac3cc86630bb6) (w 0x172a021c7f1148e 0x194452b41938aaa 0x75e3a387b683ab 0xbd65e382f514bd)) (q (w 0x159c4b2876512c5 0xf643f88a470bb6 0x16bc1de820501e2 0x1b544b886e10dbe) (w 0xef41028af50dc2 0xa84153823a8b03 0x12342b984a90086 0x291c1e185db0bbe)))) (q (q (q (w 0x198c1ec8af50fe2 0x16bc2c081950e2e 0x225a021c3bd040a 0x8141de8043036a) (w 0xb3c16386aa8087 0x63e106818e8477 0x77e0e481df0395 0xa9e14d802f0529)) (q (w 0x188c254c22d0a2d 0x9ac21986208a2f 0x198e06d810e8b03 0x16862d385a1102d) (w 0x20d2085c3850215 0x150428447918ae6 0xdda3ccc40b024e 0x10d21bbc6b50d7a))) (q (q (w 0x18ec30f4435809e 0x20e611c8284906b 0x25ba432c43310c9 0x25f244bc9ed0dca) (w 0x6ba4b7c85709c6 0x8cc30441af8f72 0x1824503860692fb 0x1f1e02987c6940f)) (q (w 0x38e01c80e307d1 0x1ee2514ca290dd5 0x27b2598c37b0706 0x1ccc4ed49ed8dba) (w 0x1fb4538831a93b7 0x2d0e10983da967f 0x14925a3c56f0e09 0x15140c24b4b82a6))))) (q (q (q (q (w 0x2a0437545458a46 0x21ae02b886a9503 0x19a4333876113d9 0x190c4ed872313fa) (w 0x2acc1424667912e 0x14421b466987ba 0x276e09c8166912f 0x27b63a587ff0801)) (q (w 0x14a62dc85290bd5 0x14a215fc2bf03ad 0xfcc56c45298b1e 0x17ae3a2885e8b1f) (w 0xf724fec7470445 0x124c2f04ab38446 0x1efa225c4c90896 0xbe403480610e7e))) (q (q (w 0x1cfe5d0877c8927 0x2b663d982611629 0x1c1a5a6c54f0e09 0x84c4e4470786fe) (w 0x2d5e2bd8b5896ab 0x1eda2b8c5710bc1 0x2a2a5acc3bb0762 0xe345024a8b825a)) (q (w 0x22f645e86ea940b 0x2144577c3f315dd 0x2d7e2b98bec90a3 0x7b241dc2151075) (w 0x199c4fb405180a2 0x1984242898683db 0x199e58086728cc3 0x261e32284df08b5)))) (q (q (q (w 0x9fa4fbc64508b5 0x191449042418482 0x18ec3458a2284ff 0x19dc328860a96d3) (w 0xdfe1bf831a96e3 0x2dce1d783b90f65 0x19ca019c033137d 0x20d24dfc70d092a)) (q (w 0x181a41ac5ed0d16 0x19fc12a4b778c76 0x2dde2f68b768cff 0x2cca15cc1ed0571) (w 0x7b41cf4b3383da 0x3e0f6800e873f 0x5217fc1ed05fd 0x7b400c401583da))) (q (q (w 0x1a1e0f686868033 0xa2342c1ed0d09 0x7b4062402983da 0x216e0f6885a818b) (w 0x27424a9c1ed12a5 0x7b428b49d183da 0x7b60f684a88a2f 0x1eda254cbe313f1)) (q (w 0x6441f4b798766 0x13441b24b7d801e 0x5442044d189ae 0x271226bc00f0032) (w 0xae24e2c653048a 0x1a4438d4b818792 0xf2348c6b90622 0xe1c386403d813e)))))) (q (q (q (q (q (w 0x248e32089229707 0x2e161bd83830f6d 0x2e1e117822b0671 0x248a34ac3c90d29) (w 0xae2491c6d10492 0x197c14b82fd060a 0x464095884c9713 0x8f418d4b8b9166)) (q (w 0x545be423d8706 0x3dc082874a96fb 0x23c408088ca971b 0x2e5634f8622971f) (w 0x70a5cec6e313e5 0xbf41534b9f814a 0x1a3c30f42a78cba 0xae4335884a9747))) (q (q (w 0x2b0610a8ac09097 0x2be25d2c51315f9 0x1da45824ba78dbe 0x2eae371896a8ed3) (w 0xcca5d7caad0c11 0x16825d9c1211666 0x290458245a1962a 0x182401c8aac9483)) (q (w 0x90c15c4aad8c1a 0x2ccc19b83330622 0x20fc08c88d8976b 0x2ee636f8974976f) (w 0x182a028c05500a1 0x2e8a02ac679080a 0x25c25ddc2b903da 0x12c421c4bbf8dce)))) (q (q (q (w 0x29a25e4c46108ca 0x53441b4a698e4e 0x29241ee414d82a2 0xb8c1374a498bc2) (w 0x20ae32b882a84df 0x2c822f5c5eb0ce5 0x2c545b94b21878e 0x2d760a28b5c9797)) (q (w 0x2f3637186e712d5 0x13ea5e8c19b0389 0x1cc44c54bd7870e 0xeb41d981d68e63) (w 0x2de61d68b7883af 0x2e92085cb0f0215 0xfcc53a4b0f8e56 0x13041e64a758472))) (q (q (w 0x175a1e6c697097a 0x1a3431146979482 0x2f6e05b82b897b3 0x1b24303867f0c19) (w 0x1034129860c8cff 0x2f86029862097bf 0x21a2364c6c91671 0x2cf41914b3994e2)) (q (w 0x2f662138bd897cb 0x2f9e345868d06c9 0x15922adc3010ab5 0x68635886ad0342) (w 0x239a3f1c68d0fc5 0xf1c5c04be98412 0x1d8e31d8762878f 0x268202fc05f02d5))))) (q (q (q (q (w 0x14c430d4b8180ea 0x2b562dd8ad48c37 0x2f6202ac65100a9 0x86c2944bd98c8a) (w 0x14a63688bde8437 0x43a3f1c6450fc5 0x14b44b7410f832a 0x198e0ca866292df)) (q (w 0x2ed2425cb331095 0x1b4c2274b87970e 0xf3634983cc889f 0x2962117c22f0d21) (w 0x87c0c646918e02 0x2f7e1aa88b8976b 0x2fae107806f02d9 0x118a389c6b50e25))) (q (q (w 0x8240b34bef80fa 0x2fd60cd81ee97e7 0x2fde10682131165 0x6125fcc2631191) (w 0x126420b4bfd8102 0xb2c503444d889a 0x15925ffc5ed0ec6 0x189c47441a5834a)) (q (w 0x8c4057893a9803 0x10d428b40af845a 0xace159868f129a 0x5400c800f07d9) (w 0x253659c87828a2f 0x1422526c0731499 0x104c5438b39806e 0x1f0e3e1816c9807)))) (q (q (q (w 0x88a602c0730c6e 0x2d40f94c0786f6 0x17b431f8a569813 0xab615683949817) (w 0x2a1a1cac78b0ea1 0x2682606c5ed0496 0xaf41ee4c0f8236 0x145215ec3830646)) (q (w 0x641f34c118c92 0x104c2078487002a 0x641f5850e9827 0x121c00a800f0d0a) (w 0x1a1610988bc8a1f 0x17a60acb591685 0x121c1f441438286 0x102c20184e709ca))) (q (q (w 0x11942858427085e 0x305e324853f08c6 0x18842b4822d07d5 0xc422886bb09ce) (w 0x14fc60b850b0a12 0x83c43c4c178c92 0xf641d882229833 0x51409f4c1b87ba)) (q (w 0x177c2b68874827f 0x1b64465456d891a 0x126425a801490eb 0x30761aa8936896b) (w 0x307e4678353131d 0x102432889991005 0x141a4ccc6cb0cee 0x3086365858509ca))))))))) (q (q (q (q (q (q (q (q (w 0x308e0398a7302d9 0xf2a5ffc63b17fd 0x21a2612c2af0562 0x17ee07f820b0bf6) (w 0x3fc434cbe502d9 0x133444f4be5870a 0x3fc53987dc984f 0x11ec4974c29870a)) (q (w 0x20441914c2b8462 0x204632689248647 0x2762492c0e10265 0x121c1f54c2d84c6) (w 0x13242628472985f 0x13242bc85e09863 0x30ce17783da8af3 0x15045f74c358766))) (q (q (w 0xeee1dd8c3297df 0x141a180c3010571 0x200a619c4090a82 0x1d40c14c378a82) (w 0x29fe0338a7e8307 0xf7261cc0670ea1 0x117a1c4c38905e6 0x20da22fc6590812)) (q (w 0x18ac45f4c3b8162 0x49c4ce4c3d9192 0x2a7e2728a9e987f 0x3106232804f08b5) (w 0x2a0a621c77f119d 0x4c44264a83870a 0x134c26c800e909b 0x311e0138446988b)))) (q (q (q (w 0x1bba624c29308c9 0x1ef2625c385041a 0x313617c87bd8e8a 0x226e10682151135) (w 0x126c2f385590b2d 0x179e06b81cb0386 0x313e215864d0c41 0x288a628c4071889)) (q (w 0x1ac428f4a238d1a 0x315614f83e698a7 0x8ea62bc10702cd 0xabc23a84d90d32) (w 0x316637089e08d33 0x296448888710085 0x15ec56b4911931a 0x251c555838d041a))) (q (q (w 0x251e1a7816106a6 0x255c4a38733129d 0x2b6246bc34f11ae 0x5241a1494784be) (w 0x1ebc42f89470e76 0x1c2424b81ad0ce6 0x286407c8109090a 0x8d411c8a830fd6)) (q (w 0x2bd45cc81f90dde 0x2a0c3f68a1d03f2 0x1ccc3918c5881f3 0x142461f85068213) (w 0x6b639989668293 0x10c57c41098212 0x3e20fcc87111f2 0xc944898943076a))))) (q (q (q (q (w 0x23d207cc20d0af6 0x244407c88d10086 0xd4c0ca81f90e46 0x42446b887106aa) (w 0x7e610a85de81f3 0xd4e30f8ae30c39 0x203c0b581bb0891 0x6ee440887f0f16)) (q (w 0x11cc09b813b0e95 0x1ebe212851e8e77 0x1cc3c282d70509 0x14c43d742858472) (w 0x1b5446747af8b6a 0xf9c062898690e3 0x5400c800f09ae 0x1b9442048d78a62))) (q (q (w 0xfac28f4841907e 0x1b8441f491187d2 0x255e5738a00929f 0x255c4c6c6d50721) (w 0x2b5e004815a9507 0x13f256cc0730545 0x1e2c082816d0046 0x8e4238a3f109e)) (q (w 0x182a54fc587153d 0x1872571c4090cb2 0x28ba349c6930862 0x840b34a2f871e) (w 0xe2c334402182d6 0x1eca334c21305e6 0x18725ccc7a917e2 0x20d261fc5ed0c7a)))) (q (q (q (w 0x2f1a62ccb6900ae 0x1b6c41f4c5b85e2 0x317e1c2804298bb 0x10a630c63d0c19) (w 0xe1c18e4c63870e 0x319e33286aa98cb 0x10ac11682310c41 0x21ac62a4927924e)) (q (w 0x10ac48a853908b6 0x18344008b1898ab 0x253a400c64f0d86 0x24ec00b800d0026) (w 0x20fc3728c2a929f 0x253c009800d002e 0x30ae372883e929f 0x317249ac94f1269))) (q (q (w 0x4e009800d002e 0x249a4a7c2051179 0x207420c49278c8a 0x31ae1da8af498d3) (w 0x7cc25d84c1155d 0x4e00989348983 0x756118822b03a9 0x10da118c759136d)) (q (w 0x16b42eb47598962 0x26de3818b58926b 0x1d1a27bc4f70bad 0xf4207bc0f7020a) (w 0x1b4c28341058a5a 0x2d6605081c2955f 0x210a636c53f0a0d 0x16cc42145b58b6a)))))) (q (q (q (q (q (w 0x88c5bc83da98df 0x31ce093850c98e3 0x1c32390c1290e41 0xf9263ac7ed143a) (w 0xf4263bc649084e 0x1b1c199881d0c06 0xc5e10a83168c07 0x1afc37a865b0c05)) (q (w 0x150c1a786c50e42 0x275c5618b9c8e43 0x1b14337803b1292 0xcae390832b069e) (w 0xcaa337c5ff0de9 0x299a195c34f0c2a 0x18562a186c518d2 0x1dfc195865d1311))) (q (q (w 0x2ad2195c9591396 0x275a390c6c5069a 0x2ad6296877f8dc6 0x2a42542c0771509) (w 0x28043908ac38a5a 0x1c864ac89cb12ea 0x201c5008ac31065 0x28041d28943065a)) (q (w 0x1dfa561c8cf12ea 0x19bc362850d09c6 0xb2c19683310d8a 0x280456189f3156a) (w 0x1dfe29681748cdf 0x2ad626485770bc1 0x27cc511c4311445 0xe4c2ab82631826)))) (q (q (q (w 0x17fc30080730d82 0x93c554850d137a 0x275c001876509c6 0x1b1409e891d0dce) (w 0x250c19588cf1396 0xd244c7832f064e 0x20da1c9c95912ea 0x304c55385c310ae)) (q (w 0x1b04387855700b2 0x138c129850d0c02 0x1b144eb80030eca 0xcbc5b085cf1286) (w 0x233c1c98913064e 0x272c4ac832b0efe 0xe4e2ea89f2864f 0x275c001864f0a35))) (q (q (w 0xc9c4a188cf16c2 0x28044ac832b0e42 0x11645c843279396 0x143440182ff08aa) (w 0x1bd435f83110c06 0x22c41a4812f066e 0x82c108898f11ea 0x24ec19381f70426)) (q (w 0x19bc3bf88cf0d8a 0x28044ac832b0e42 0x138c54842ff9396 0x280417f83a4864f) (w 0xcae1048be485ff 0xf4c32d83570a29 0xd921a4c319158a 0x164c2918815096e))))) (q (q (q (q (w 0x5ac47a81350b0e 0x115627182130656 0x280c22cc387159d 0x159c19588f50b2a) (w 0x5ac0a289d68657 0x84c195878308aa 0x26f40398975158a 0x233c4a182330692)) (q (w 0xcae500873313c2 0x26721a4c03b1671 0xc6455f44558812 0x84c1c388688bab) (w 0x193c2ea8a988bff 0xc64195834904b2 0x2cf40b5432b9402 0xcaa2eac1450636))) (q (q (w 0xe4a195ca010efe 0x143427189d70dc6 0x150c36281270076 0x115622a88028727) (w 0xc641c9864f04b1 0x45c61d439395b6 0x180610e8185019a 0x10d4301c5bd132d)) (q (w 0x15a41e682eb1826 0x5f620485ed02fa 0x48c47a8a9714b1 0xc5a1e6c543030a) (w 0x85c47a8385167e 0x5f430088b1079a 0x1bc44c785431286 0xe1c377417d8ef6)))) (q (q (q (w 0x81448e8a59079b 0x244c0a6817c886b 0x1b944f98771086a 0x95416382cf059a) (w 0x263c18c823304b2 0x5361c989750e6a 0x5f626687d1062d 0x143212ccc4508c9)) (q (w 0x534093803b064e 0xe942a186c512ea 0xf320a6ca010656 0x197443d42cd923a) (w 0x2802193c14d1402 0x84c1d2432b958a 0x10d627181048727 0x18060ab8159106d))) (q (q (w 0x293c2cf84f31379 0x1efc17c8601102a 0x27ec12d82bb0ea6 0x412337c4e30a5a) (w 0xee271803b006e 0x167c3418b2b0bbd 0xabc16788150a46 0xec12d86010cde)) (q (w 0x14b42718975075a 0x1974138831902ea 0x2d541ee82d905da 0x291c3f68a59070e) (w 0x233c1c987cd14e2 0x534193832b074a 0x4164e58a0105fe 0x8cc34889391405))))))) (q (q (q (q (q (q (w 0x280417f832b020a 0x96e3008a90820b 0x20742aa85c306c9 0x14b42718765102a) (w 0x1dc42fc432b8d8a 0x126c252813308ca 0xd9460985070b26 0xcac14985c30b7a)) (q (w 0x14b4271851b102a 0x1b1412d86e713ae 0x25d432b83270632 0xbfc0a681050496) (w 0x2802082ca011396 0x7f4166414d8e56 0x5345018735131e 0xc9c4678a010466))) (q (q (w 0x272c17f81051226 0x12dc609410595be 0x138c13b85230aaa 0x187425e851e829b) (w 0xb362c388f484b7 0xbfe030804502d5 0xbaa193c0730375 0x26c3c242eb97c2)) (q (w 0x161c007409b80e6 0x10c430c432b8b26 0x6e369801a8727 0x6a190c0ff0641) (w 0xeb43de401b89ce 0x129c26742f985f2 0x72a252c5e10bb6 0x10020f5c1c503d6)))) (q (q (q (w 0x8e418f44b78916 0x133e2d98996863f 0x17e636185ed18c1 0x304a30cc53b06d1) (w 0x10ac4c346578b7a 0x1a0e2058c728cdf 0x142a371c12311e9 0x22a450146f18b0e)) (q (w 0x1c3e1c3838511ea 0x1b4c273811d0a15 0x17b41d48c3e8e43 0xdc07283e88753) (w 0x297c11181688ea7 0xf0c26484c50f76 0x213c5f887a90bc2 0x1e243c58a1d0fe2))) (q (q (w 0x1c120b4c5730f06 0x131440b858f0cce 0x28fc43185730992 0x2dcc1ed4667943a) (w 0x178442787f30f52 0x28745f882230cce 0xf0c61846678ae6 0x1d2c33388470bc2)) (q (w 0x1bfc302813b0e8e 0x84c0b483fb166a 0x2c9456941698ae6 0xfee2b9814b0bc2) (w 0x199e23a847f0b35 0x3160628425001d 0x142a3bdcad90bbd 0x13c42b3857b14b6))))) (q (q (q (q (w 0x69e25d81a68eff 0x11123dec0730f9d 0x2faa3c3c787101a 0x30723dfc4cd168a) (w 0x55c48847d18a76 0x4ca406c27702b2 0x54c1ab48638012 0x22a6391895490d3)) (q (w 0x1c92488ca3f0b1d 0x2512392c9451152 0x131c2eb48a98db6 0x175e18a80ee898f) (w 0x394290855d0d81 0x3a4360455d81c2 0x142c2868557029a 0x17b436784e30aba))) (q (q (w 0x53633c8b7681d3 0x2c074455d9826 0x101c49584369273 0x1a40308b14886f) (w 0x115c36784189257 0x1066284850b0932 0x2516271852f0a3d 0xb7c5f88b01035d)) (q (w 0x76438b86dd095e 0x21143ce8a1d1126 0xef42ee884f108e 0x54c4cb41af8b5e) (w 0x138c28f41d98a76 0x54c40d42df8a5a 0x12be2558460877b 0x269a2eec0890bdd)))) (q (q (q (w 0xfc45a745ef88ea 0x1c5e31d8a2287e3 0x117e03f842908bd 0x148a3cec127144d) (w 0x297a40dc4e3009e 0x3841f448458b4a 0x215e16f8857102a 0x218a2d7c5af11a5)) (q (w 0x38c2b248638022 0x161c5e840e38a0e 0x234e35685649127 0x15b243cc21110f1) (w 0x22a4392456d8e92 0x1b3c2098bce8e4b 0x22a600586108e93 0x1d924acc6c518d9))) (q (q (w 0x138c29687c110ae 0xffe26283fe934f 0x105a511cb2d0a15 0xdd2251c0350946) (w 0xdd6049842b0c9a 0xa4c31084510bf1 0x18862f68655051e 0x14e448a842b095d)) (q (w 0x195631b86ea895f 0x319a3aac20d0ea9 0x16c415984750962 0x1d8435e802905fa) (w 0xd34608865d0a36 0x4dc09d8bca8053 0x4dc09d8b148567 0x296e2768a92944f)))))) (q (q (q (q (q (w 0x20da276c4ed156d 0x1b443974a938daa 0x18dc3fb86548e5f 0x93c30747f780e6) (w 0x804482460f8da2 0x304c3034a97914e 0x27fc27788f09533 0x2a624aac9c712aa)) (q (w 0x161c4314a998d9e 0x1436272850d0a0e 0x304c54c886f0bf1 0x154a437c63d0bda) (w 0x47442645538ade 0xfa41f38ac68adf 0xb642478a5e909b 0x2fc41ee83d90e1a))) (q (q (w 0x18f41d4448f8f52 0x5460a881828753 0x28e20c1c6cf0f55 0x12342ed85df0ad6) (w 0x1eae55a8a5e891b 0x28e62c1858b1129 0x1d4a55bc6411819 0x16f40ec422b8456)) (q (w 0x15be094856e83b3 0x31ba3a9c6cf1865 0x14c43374ac389d2 0x2b1e3628c168cdf) (w 0x96a260c5c70981 0x121c46b425b8862 0x8b61168c5491af 0x31da30ac1290c29)))) (q (q (q (w 0x1b3c0a44ad388ea 0xaa61548c5a8293 0x15123dfc2110f7d 0x8540be45459026) (w 0xaa615482f482fb 0x6ba17acbe31731 0x2f8c24741af840a 0x33c17280ba891f)) (q (w 0x18ac4f840bb81ae 0x189c4f442e59376 0x18ac4b5462793e2 0x10140a6462b92c2) (w 0x3c1f48b6893d3 0x2b661b28019002a 0x1aac30f82e306a5 0xd4e1c583f685c7))) (q (q (w 0x1b444918249175d 0x153c38443f78bda 0x5ac0a08b8c8a9f 0x13242b84adb82da) (w 0x1d2c5c689da8ae3 0x276e56d806900c2 0x2b6e31f840d0c19 0xb8a48cc11b1231)) (q (w 0x18741298249089a 0x18ec5bb87630bda 0xd3449b42e38da2 0x27bc36d896a889b) (w 0x67c0a780ee95bf 0x112425b844681df 0x16fc10b8bf4833f 0x112631a8838888f))))) (q (q (q (q (w 0x12de27285830f41 0xf821dec5390779 0xbc54e43e185ee 0x1e8636981290f3a) (w 0x1d340d18aa7074d 0x5420d1c31309d6 0x16b43dd4151843a 0xa743508bc0874f)) (q (w 0x1a8632f8903053e 0x197c350842b1205 0x1d363588a9c8d43 0x20e65e2873d13fd) (w 0x282a481c27513a5 0x31d41ee4a0b80e6 0x19c6179838b0ce2 0x2a063848a811119))) (q (q (w 0x2e5a3c6c6490f19 0x10442844b258426 0xc0618483009657 0x2ce6271885708d9) (w 0x295a520ca410f21 0x295e35d899d005e 0x8341c6857b1491 0x2cfe1db89789493)) (q (w 0x2d161b088470ae1 0x219c2398673168d 0x1d8e3678762968f 0x1f62536c0a114d9) (w 0x4ec5c647d98af6 0x205c495816d02d6 0x15c41ff8b3508e6 0x47c5fe4b358786)))) (q (q (q (w 0x2d3e24785e0823f 0x2cd25b0c57b071a 0x8345b04b3583fe 0x1bf44e28bba96d3) (w 0x225a5c6c5ed0d5a 0x121c06244bb8976 0x2b0c2da8014890f 0x17b431d872e8b6b)) (q (w 0x225e2e08b408c77 0x216a561c1550451 0x8c41904b418d5e 0x16ec5468a648463) (w 0x12541a04a8d8df2 0x12562dd89968683 0x2af2214c42908b5 0x10ac14f4abd947e))) (q (q (w 0x1b5c4754b918c8a 0x2e7636b88c89733 0x261a023c6d9008d 0x1b3c5e74987884e) (w 0x2f062d28472975f 0x238e2b9857b11c5 0x13344b9857309ed 0x167c39989670e56)) (q (w 0x5c406b8277113e 0x1cd41ab817902f6 0x2c641f784170932 0xcc12a82c7059e) (w 0x254c4b08aad006e 0x18f42f686c301e2 0x2712019c963122e 0x2dd2163c5ed0d86)))))))) (q (q (q (q (q (q (q (w 0x1b0418a883f0866 0xa245c684e50b92 0x258c3048a99156e 0x1d84589869b0d1a) (w 0x2eec4ba897312ce 0xb1c391872b0e66 0xd445ef872512b6 0x18f42f686c3069a)) (q (w 0x2592163c833122e 0xbac11442cf974e 0x6c43744f78866 0x20fc0748b7d1826) (w 0x138c27b825b122e 0x3a62f6863d058e 0x17b4074803b150d 0x1d844b340e98c7a))) (q (q (w 0x18f42f687330d36 0x18f4361860904b7 0x96c50344f78bda 0x1b0c27b825304a2) (w 0x946163863d0bda 0x18f42f687610359 0x77e0ef880c84b7 0x23e446c832f065a)) (q (w 0x5840b487bd06ae 0x24fc4b68917032a 0x77c46c432d92b6 0x13bc0198bff11f2) (w 0xcb4555831918c6 0xfbc2518417093e 0x25d44b38b190c12 0x1c8c399869b12b6)))) (q (q (q (w 0x258c128825b0e6a 0xb3c4a9896101d2 0x18f42f686c312e6 0x1cac1638833122e) (w 0x17b423d8bb88067 0x14cc0efc96501d3 0x2dd2128c03312ce 0x1c9458988b90fa2)) (q (w 0x1a6c4ad86090492 0x1b0c23d89750e6a 0x9443b0872b12e6 0x22e212dc63d0bda) (w 0x96c4b142c79626 0xb3e29681de84b7 0x1a9212dc03304b6 0x14b445c89631626))) (q (q (w 0x1c9407489650a76 0x94439589730066 0xcb60cc8a2081d3 0x266c46c80f1072e) (w 0x2df40a683ef0f7a 0x1cbc15c83111636 0x5a447c868d0d1e 0x1cc39a895b0426)) (q (w 0x14b445c896112c6 0x654361853b0a6e 0x25cc019896d122e 0x17b412887610e56) (w 0x3a412d893f0c7a 0xb3c4b140e983be 0x25cc01980e90ae6 0x2852019c2510e56))))) (q (q (q (q (w 0x2e1460d40e986f6 0x13b400c41df8776 0x96e29b880484a3 0x20fa167cb410f1d) (w 0x105e271846d022e 0x1ee223dc1590451 0x15cc58244ed8716 0x14ce3e6882f09ef)) (q (w 0x1c922e4c0eb0a45 0xc45c47618006 0x1b7c3c7c9650c32 0x223c38483870e4a) (w 0x1cd44ad84f5105e 0xfcc0d685730c86 0x2be4019896912c6 0x1a1c09384168f7b))) (q (q (w 0x21a40ec82291026 0x256c1ab8c6311f2 0x138c391873512ea 0x2e9c4b2851b0a5a) (w 0x6b432180330632 0x1ef436282710876 0x2e9c3c7872483b3 0xcc0d6864303b2)) (q (w 0x105e2b98bd683b3 0x105c392861916e9 0x2be4352887b12c6 0x25a40d686431172) (w 0x105e0ec893f0066 0x2c4c4b1851b16e9 0x146c27b89628d4b 0x223452886df12ca)))) (q (q (q (w 0x309c53c44f795f2 0xcdc34f80f1150a 0x160421986bd0c46 0x2844530883f04d6) (w 0xfcc3848379146e 0x1c0428d89630ae6 0x1a9439286c70426 0x1cd44ad84f715f2)) (q (w 0x25a40ec893f082e 0x13de32181ad0066 0x2e1c157868f0051 0x16a43aa88d9025e) (w 0x24dc27b89650a8e 0x2be435287250d8e 0x1c0448b85cf0c86 0x76449f843b0066))) (q (q (w 0x256c0d6841702c2 0x1d5446c40298e6a 0x11b441f859f0236 0x138c23d8917101a) (w 0xc34041829689ef 0x133416f889f01d6 0x159c57b8ad10b3e 0x23e427b87b50076)) (q (w 0x138c391897518c6 0x1b145d389650a5a 0x1c941c38b1312c6 0x256c1098029069a) (w 0x76449f84170e6a 0xcc0d686430876 0x134c26c8b7c8053 0x24fc3c783568077)))))) (q (q (q (q (q (w 0x5dc5be8bd9051e 0xec3c683f90806 0x14dc39a81ad0066 0x25843f286430a2a) (w 0xb1439240eb92ca 0x23e448e8c630cea 0xf1407585550b7a 0x1cd44ad81ad09e2)) (q (w 0x25844b2872312ea 0x4d40d740eb8052 0xf9452788f90986 0x25b423c84e90b7a) (w 0x6be4b185730856 0x7660258157107d 0x1aec2758569107d 0x2b4c2e581d90a46))) (q (q (w 0x6bc01d83f91722 0x6b42e786430066 0x25d4215873512b6 0x25844b285370e46) (w 0xfe2019c0eb0052 0xbac627803b051e 0x147c37a86bb09d2 0x10ac019852518a6)) (q (w 0x258432189650a6e 0xd5a014cba70052 0xce02781c702f6 0x1ed2014c0290d11) (w 0x10c4311403b8656 0x2c4c3b040eb8d1a 0x275c373802882f7 0x6be34e8462835b)))) (q (q (q (w 0x237c0a68be70751 0x1eec63841d987de 0x6542b887a9058b 0xe1c56242df97e2) (w 0x14cc1d242eb90da 0x26a2175c9bd05d6 0x307c1c3831b0466 0x6b4467853b1066)) (q (w 0xea431e85ed0d86 0x70a1f2c2eb13d6 0x15cc1b9899b03ee 0x19ec4f084e90572) (w 0x1284399868f17ce 0x182455683ef0946 0xde411988f50bf2 0x1cc50a8951145e))) (q (q (w 0x13c449d83e5020e 0x17b436189bd035a 0xbac4f583a90c7a 0x1a6c5b6877086e7) (w 0x1ccc4f085730752 0x1f3441782eb13d6 0x237a146c28d06e6 0x2962175c3ef0ee2)) (q (w 0xdce39a898f1626 0x2b04458808d1769 0x291447a80f1108e 0xe1c2b984ef0f8a) (w 0x1cac4198a0311be 0xdcc46783550a76 0x26f40d68735131e 0xa361d2828d1286))))) (q (q (q (q (w 0x18621f2c6c70899 0xa3439281ad0c86 0x244c078832c882f 0x15cc0b4814d1336) (w 0x2c6c5018ad903b2 0x2ccc15c872b0622 0x84c39787170d1e 0x1b1c4fd893b032a)) (q (w 0x18f42f689bd00e6 0x105c46780030752 0xa3439281ad0a26 0x766562873313c2) (w 0x3c414d805b1335 0x1af431183370d3e 0x20dc13585810866 0x244a196ca1114c2))) (q (q (w 0x23bc41b83310346 0x17443f68433052a 0x7b42d882a705fa 0xe745998397148a) (w 0x6b449d832d06f2 0x84c01483d30d8e 0x1cac20b88cf158a 0x1c9452c8573069a)) (q (w 0x7644a1864b051a 0x237a0d1c73313c2 0x250c0d183ef1246 0x68e146872503b2) (w 0xfdc491803110c1 0xea20ecc63d0bda 0x1cc3e782eb0d36 0x1c9427881d91286)))) (q (q (q (w 0x68c47a89bd051a 0x105c467873313c2 0xe342a78b6083b3 0x29642628735131e) (w 0x211c44785e10bb6 0x20c451f882f0fe6 0x15d40ec89eb0ef2 0x233c0d188f50416)) (q (w 0x26f439989e1082e 0xdcc39241a3832a 0x68c29b83e503b3 0x12bc35041ed835a) (w 0x24c1ba88b70d5e 0x7b446783550fa2 0x14dc1f2864909e2 0x5920f6c1ad0346))) (q (q (w 0x83c3c48913027a 0x20dc45887cd1622 0x1fc0488a15020e 0x118c1c388cf00b6) (w 0x263c5018811053e 0x186c39b872d09a2 0xf9439281ed13c2 0x10ac29b86490052)) (q (w 0x762048c1ad0346 0x72a0ecc9430006 0x23d450183790b12 0x312c1e686ef06ca) (w 0xed410284b3006a 0x17bc14f825b0472 0x5cc0bb87251226 0xd3c0a98acb02e2))))))) (q (q (q (q (q (w 0x27840ec88cf183e 0x1aec527851f0e66 0x2444a182cf10b6 0x1924289802913d6) (w 0x6b40d1842b0a6e 0x254c31081ae8123 0x10ac04883a90be6 0x6b40d186490a6e)) (q (w 0x16041bb8b888123 0x2bd4426837904d6 0xed43b280f10dda 0x244c51a85550abe) (w 0x18041b289e1079e 0x118c20584b30bca 0x21ec49d825b107a 0x192428a8351131e))) (q (q (w 0x14fc1f287250052 0x272c3f283c5020a 0xd920b8c42b0122 0x12f4285881d0aaa) (w 0xa3c41b86230dda 0x10ac0b8807f0116 0x145436283c509c6 0x2444e5853f0c92)) (q (w 0x2afa0b8c0291522 0x1b14390850b022e 0x2454548417389ce 0xbdc1b5417786ae) (w 0xb4433241a380da 0x5140d188b0835f 0x2784109800309c2 0x118a0ecc98f0bd2)))) (q (q (q (w 0xcec1bc81d906e2 0xda4189811d119e 0x5cc362873502ee 0x41460581711286) (w 0x272c32485150a7e 0x2e520bbc0290122 0x169c5b441d98516 0x28743f8884f16ae)) (q (w 0x23d43c187890f16 0x2ccc2a6814502d6 0x1a3c5f382130006 0x76439986ab13c2) (w 0x207422b8451035e 0xda408e801b119e 0x44362893b032a 0x263c0bb805b09ce))) (q (q (w 0x5cc3888a0307be 0x145429f81711286 0x41460580290c92 0xd92001c0911396) (w 0x2b842c3859317b2 0x1c4400183a30226 0x5c40b9801107be 0x272c32485150a7e)) (q (w 0x47419d40038122 0xc5c1d241138626 0x21b44588a710fda 0x263c1ab870f011e) (w 0x27ac32485150a7e 0x139c0b889431816 0xc089872502ee 0x2444e581050d8a))))) (q (q (q (q (w 0x1e441b40038e6a 0x10bc25f4079810a 0x2444e586490a7e 0x21342058a8e810b) (w 0x14fc324893b010a 0x21600180911396 0x1e64284813106ad 0x130c52489e0811f)) (q (w 0x308450185e90227 0xcac24d88f506ca 0x10bc213884d011e 0xbdc49d846508c2) (w 0x5ce4c789431162 0x134c1b281130599 0x1a442f4898f1406 0x250c45882f702ef))) (q (q (w 0x10bc2318403131e 0x2140b9840b109a 0xc28a81710e6a 0x272c29f86491276) (w 0x4bc1ab41af8122 0x139447a850b0246 0x280c26983650226 0x22c417b86c50e56)) (q (w 0x118c201898f1286 0x5cc205884d085e 0x14540b88735010a 0x14fc324893b0006) (w 0x1ccc0d780911396 0x1aec2b483ea810b 0x192428a8959011e 0x126c0bb408f8a7e)))) (q (q (q (w 0x272c49d8457011e 0x1e445882f70122 0x5c44a18003010a 0x68a047c735131e) (w 0x83c089c33b06f2 0x1afc4678357028a 0xcc41b83d10112 0x1e3422d89d7085e)) (q (w 0x1b14082893b0052 0x272c29f86490a2a 0x263c0b889430122 0x21403c88b10e6a) (w 0x44a019c08f0006 0x250c36281050a0a 0x1af428a817106ae 0x22c410786490ad2))) (q (q (w 0x51439a898f00f2 0x233c02587e513ae 0xcc205883700fa 0x21400180911396) (w 0x120452c40898052 0x59447a87890fe2 0x22456380f1025e 0x1f9410789d7028a)) (q (w 0x1f402588cf06ae 0x23c019840b106e 0x16c03c88b105ee 0xc39a898f010a) (w 0x192428a81711286 0xe04889cb0052 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144051210053558398),(2,8228216236355917185054),(3,66498484090639526938181777),(7,119860593524869),(9,163),(10,119860593524871),(12,119860593524883),(13,972894630655205523),(16,1261025489527685125),(17,13023815693936053395461),(20,16711999542),(21,7674638256168252850309),(29,73752444949314405359919237),(30,59243416400319521383055493),(33,4685909879624235917343),(35,15436791929),(40,8191250673024489439367),(42,125907840344228),(44,5111771402567281864138860839272596),(47,10330361346455935041543),(72,1144051210052943957),(76,24483625863555102978187268),(77,250085952787394322802864758806),(78,77078171553884201188122744),(85,7637744768021773295756),(86,12987070831177568526368),(87,127558852305022),(93,515045321926098099812703469702),(94,9002857885867424759941),(96,19647073881740212246355976),(98,8043748802220925706402),(99,207993875794555024665588318212),(101,65289669010057028514799751),(104,62870636590030026458628232),(113,2787925302296982284059550938786404027631575174),(116,11363577191111498047513),(117,1044962121573064870),(118,2555846082063747991168796903096350),(119,542282724718235084737572143251),(123,14942245541958624911366),(124,76171513947523148315566145),(130,139649050722388),(132,2039904),(133,3394583751268568899604),(135,15717068780756244143063044),(143,65287897924442826694860933),(159,86867257270295),(161,10330568516987066195975),(164,4706086071084070274140598082797721),(165,1711436583582441549),(166,1099005318041018564),(168,6789117975588439728263),(177,968391031363379333),(180,20771337609743357579739415999789916185),(186,17047404670),(189,564538440425052069116923682841),(190,29319845655362830996938769),(193,9224412494277075681458),(195,65289927187903518518485139),(199,12987070831177568362525),(200,1148548762098712766),(201,9371954918371362455710),(202,67),(207,6653432566578965862610439078215684),(208,9039904516195933970589),(210,75566055071195379099197599),(211,62871780468309880617443461),(214,1144051210053664894),(216,12885893184),(218,1950094376940568608),(221,62644372528673860516952405679890702344),(224,15436906723),(227,7859209291242790887558),(231,999917329072046230),(233,86440004095051986280595478),(234,125908377215139),(235,2150098845719631841347876782391300),(239,1000352270494106844472881258528),(240,927837191354343567),(243,136354877923448),(245,5111711971772587458231506138464396),(252,12986944728737795022865),(257,12986944728737324982289),(269,8302003224201131188381),(273,14905446628855839596585),(275,1134960438653132854),(276,8523368657784918950023),(277,896314743211597958),(278,574474001627545014367587459225),(279,9408839381174900383916),(280,4612122896730717134873),(283,12885745728),(285,1071984268623061157),(286,1387164214929825837),(287,1387164214124249093),(288,49187358565167906820731697376048496644),(296,73752813852667382349578387),(298,810742502202318980),(299,1026915284316102788),(300,70125741290952663082532997),(306,4464580475937112850464),(310,140204376555640),(311,126455716831366),(313,959366236432547868),(314,14362288214),(315,69823657410009289765077124),(316,139653412798519),(317,981902380337037398),(319,1148544912062988454),(320,19647332235236435579551764),(321,13023869716791220813832),(322,732891939054826197901163962393),(323,19647332212727234408218646),(335,8560262142083443769477),(337,1589788262325731336),(338,207993875794555023565875363844),(340,17614096561584327188257083269163991089),(341,8227810860160369786912),(342,311992928758686608703401328670),(345,2150098845719631791801134525636612),(346,123159664394295),(347,7969961829225025052831),(348,102266259734690),(350,96725429056282854917668884),(351,517249969057446105599272303691146228449284),(354,3568263526443871349270447440657597990634332192),(355,45943793268270233488375861),(356,235299515310100),(365,7895918079571503816727),(367,2329656649018664076841026680315143104215646201402326589472),(368,871608923411475773052359835680),(369,8781713155606768681141),(370,9298194951023394496617),(372,1148548761762881695),(378,980563370873363775201135149088),(380,2150096369234795185854336536477712),(381,136347764326455),(383,10330505465492771381255),(384,102266460979345),(387,614083549412826601206813065336),(395,11806353092076122742801),(399,3837377668280903606292),(400,11363757328497979400217),(401,1607818055877165076),(402,38388006873149807557795872),(403,62644372528673860516952405680494739481),(404,139653412601911),(405,995412629462950021),(409,846777897163456660),(414,16711483432),(415,1441187618040832017),(416,4021840607618468773892),(420,990910679572848773),(425,11806479192864682352657),(431,5030552625516973389041000359534712),(432,1878069770868924493),(434,1144034165945630846),(438,15033172055),(447,1387177408666705956),(448,136354877866039),(452,11806208965891655467037),(456,16644038776),(457,8523409190731657134287),(458,15975119076206586167301),(463,1139514621721690274),(467,1002763471934474052088797610015),(468,1121527164602982526),(477,11806488200064071442464),(478,7933005262641651941521),(479,9408879931166014644374),(480,13023964332519596982357),(481,12986944727088862855199),(482,1040453574143418569),(483,1148522919883980959),(486,4611978786491584512032),(496,257511175503508768520681955336),(497,9408902454662783434928),(498,1121523315305259177),(499,887298196832829572),(500,896305396087570564),(501,950348591616016516),(502,124804368744580),(504,1531277205324800073),(508,8523368657784785150088),(509,14020088499304699371552),(510,1117012568382709880),(511,12986944720490987782175),(512,11953940565911115702276),(515,1148538315999994054),(522,1026937276964864197),(524,544758907139085357161963921540),(525,1148544913740734662),(528,16644579448),(529,309521583554013555853260726297),(532,70125667467950870096281735),(538,1121514519011033236),(539,631418941461512557183219908808),(540,1035945575865442438),(543,9002984003701568995476),(544,1531305793096949828),(547,77077101530108245583274134),(548,89464237222577361335427080),(549,871608923411475771952847912968),(551,544758000333999643855835906182),(554,4706086069875033720009534223843460),(556,1878069770264780853),(559,69218862422775455957721223),(563,16643981376),(565,1878054376631935001),(566,604183655912936430039030988932),(567,11437274089914821238809),(568,8412688192242479177875),(569,15053020595190753755202),(571,923326993851793540),(573,8523368657784919023751),(574,932334193106534532),(576,11806479192864883712025),(577,986377388634980484),(578,1711436585125814325),(579,8043748803320638677191),(582,479138343962291102634094280808997119688736),(583,517282369375186869726752533728843304239136),(584,136902620463176),(585,12130544221903226470881691335905116169),(586,1148538315999994006),(594,871611341004838065631303827472),(596,208924121587804),(597,108312969494662),(598,1135030266232471708),(602,1076480171736342663),(603,1031448024424554697),(605,126457260597391),(607,8560262138234951311495),(608,77076954032733892203765910),(611,12986944728738600443921),(615,1013430327178879126),(619,1035947774888738918),(630,123617277219031559224901678),(631,68725181423645),(633,12986944728737324933137),(637,4612140932572992053308),(644,990910679573102740),(646,604180935829842289425464361095),(647,4949472510447885535449209307201684),(648,9408812373322977501337),(651,124809201172684),(653,1121523864994226360),(660,8560320698774204096645),(670,1031448024021803144),(674,4665489063924366819391797042790548),(679,1711436584253612092),(681,15385147559110341468186),(685,7674633752569565028488),(686,73752998423698609201070285),(688,1013431976379195542),(689,8302003217603390636168),(694,65803925514002631188444720421774032925),(695,959366236432547864),(696,12986944723789791436832),(700,12986944719391476154397),(702,1035953266741813289),(711,12544348975607361216585),(716,4612122919271846379549),(718,65288783476248604302254213),(720,2150175607069896720337864199553028),(727,12987079838376688607257),(730,8302007728900404772999),(740,616563963000163950956943425633),(742,66497856833787026402869393),(746,215419702752330945951726510088),(747,7748474768760792842387),(750,7785431311701242953865),(755,343040685466027991641699281211697637982344),(757,32947139744644019507281964),(761,1121522215793795256),(764,1121523316177797284),(765,30528955852333008499712022),(767,309514328670786163637647212552),(768,9371914350785645805694),(769,986407080079646870),(770,10330505466592283009046),(773,1062977070777794724),(775,8449626711987857039533),(776,544759509646406076895413289100),(778,616563056195096252048049643652),(779,7969822190145161560199),(780,1121523864993964185),(781,1040455223679312073),(787,9298194966416557285481),(788,13134545706772720951337),(789,1035937873579024438),(790,9150490359409638965264),(797,127008962420909),(810,206716306792489),(811,69219231389185426411004063),(816,1711473419906539573),(817,15717068780757343856017412),(819,1135030266232430748),(820,2535558721303479567159450793091080),(821,1148555905367113890),(823,1040455223410761924),(824,37782658519626953905217568),(825,1639370194458083372),(826,563003284097843229),(831,626467786025566774630070681732),(832,15089819494550180372486),(833,73752444949314405024342149),(834,36573843402994766265679897),(835,4949472509843348838667799039115412),(841,9408884439714182652111),(842,9408965504507206557855),(843,30528956037008634526957641),(844,76775349870719781553152165),(859,9261364524271848161428),(868,1139538264443338916),(870,4464580457792821968916),(881,9371905340287721914396),(888,73752555643291296035217556),(889,4612172442925433061408),(895,10330559509787811454981),(897,122408425186410819356295234),(899,1711436585125765173),(901,3481957),(905,9335151509363719110844),(907,127008962699471),(908,62870636653085369849487496),(914,1474612),(920,139104864895040),(925,2150158270771006118226982751887364),(926,16913473660),(927,462799306878925532512718438117670727499780),(928,1265545583842869270),(929,3449113),(930,1751958533056086060),(931,1823994134176776196),(932,8449599695888791535749),(933,1842008532686258180),(934,950360688592978068),(935,229252201357332),(936,10330415389651463372805),(937,8449599694789079015577),(938,563003286044024861),(939,3547445),(940,1035942826683719814),(941,16711139395),(942,136903425769556),(943,1581177),(944,8412152194057900466201),(945,1062976521022120100),(946,1121517267924459668),(947,8228216240753963761694),(948,31435797966661147733557284),(949,55616491367525793297211525),(950,3547409),(951,126458870366263),(953,10330505466592283009044),(954,972895731307823254),(955,3350805),(957,240188780329932554224498057238),(958,212945636025492529259076435972),(959,4949442797771027083831316274978868),(962,89464237222577360865640456),(963,10367430497531830239240),(964,3514649),(965,3547417),(968,106390084249006641368277023),(969,3416349),(970,27807507699133690547486740),(971,3547421),(972,990909029500002437),(973,3514655),(974,73752444949314401802985605),(975,3350821),(976,65289853400927223210385541),(977,8449437547608159789189),(979,940931148534558564588571697184),(980,114859759342597481028755488),(981,3925101313739088702876491449669232917922283552),(982,3547433),(983,1013428127752904905),(984,14352044320389790793794),(985,1783483730447679532),(986,9003002018649834406021),(987,1819512527466643500),(988,1842030525603495980),(989,14942340130748496445506),(991,29319845655362828647956497),(992,9187469459386929922181),(993,4464580457792821952520),(994,563000534983155732),(995,7969822193993922060423),(996,563003283292266521),(1003,3547447),(1004,12987070831176628543513),(1005,1531292599292960835),(1006,10330613566177009647636),(1007,8117540287063193264261),(1008,8302034753247350694048),(1009,127008761307337),(1010,1040449725718405270),(1011,9408884439714182586569),(1012,8449455562006065258644),(1017,3547457),(1018,1148536116774953113),(1019,4464440867097980248089),(1020,7969822190145161576581),(1021,3252549),(1022,257520848017014461657402974216),(1024,75264081897717705106325636),(1025,8449581680390569533588),(1027,8412530502474114867225),(1029,3449161),(1030,69823657410009289765150852),(1031,3514697),(1033,972895731106570390),(1034,1121518367436087446),(1035,14610298737421724516418),(1036,3318097),(1037,7969961830870466764935),(1038,9002984002601856114836),(1039,37782658434060211594895401),(1040,237502900961340),(1041,8117535783463230546077),(1042,864771401797632064),(1043,9408879927867479834831),(1044,229254349103124),(1045,1121522215793655977),(1046,9408960992110882447510),(1050,140203236565158),(1051,1143994578694602878),(1052,2064508),(1053,11806353092076256960529),(1056,126453636186244),(1057,999917878962176135),(1058,17614238573113873849913672600012554271),(1060,11806353092075787255839),(1061,77075699505508196780597405),(1062,571993587560425658023180025988),(1064,15385039467770274029609),(1065,846777897163235461),(1066,1035937873579024425),(1067,75263823593770421912248452),(1073,810733705035423879),(1074,8523395679382683246727),(1077,972895731106242695),(1078,1387164214594281513),(1080,139648178266136),(1081,1026930674324283433),(1082,136349643104280),(1084,10330613570575056158737),(1085,1121523864859648153),(1086,8191075032088661450767),(1089,8449581680390435315848),(1090,8117540287063797440645),(1091,7969952822025031950489),(1092,563009333223923780),(1093,1878056573977665577),(1097,66196547657539709675143308),(1098,1117012568181407864),(1099,9408956492909435781240),(1101,702640713217089569),(1105,14314894102872073764880),(1106,1139528917520589001),(1108,544759509646406076895413239941),(1109,1139528917520195737),(1111,8560262141533687939208),(1118,4464580475937247166496),(1129,9039904516195934159002),(1130,70126220906298579530875015),(1131,68010121102126211715899494),(1134,1013428127148531847),(1137,954848891298914397),(1142,14228070484),(1143,11806208974138932191257),(1145,8449599694788474871961),(1147,1022420481855627428),(1150,968373436022988947),(1153,16644751446),(1158,1022418282630906004),(1160,15385147562958632165449),(1162,1040449724912705683),(1164,9003002018649833971859),(1165,1031441426146336915),(1167,1026930674324283446),(1168,1148545463832068262),(1170,6641530511650326749316),(1171,127007083225174),(1172,8781695141207319584934),(1173,14647043593583743614985),(1174,11806479192865621934111),(1176,2398346974700163596320),(1177,990910129817165977),(1178,12986944727638283509791),(1179,9187577554024525136041),(1180,571997517233665424539738456211),(1182,833250051756556328),(1186,999917329072046233),(1187,2150098843603716459575852614696964),(1188,968391031027835033),(1189,1040457422434017446),(1190,1265567024185417748),(1191,36573843402994766265679903),(1194,9298276022417515315320),(1195,17047683198),(1196,9187469457737461080260),(1198,62871706577752443885592712),(1199,7563957791726800871560),(1207,75264118773201901591314632),(1211,1031442526463713481),(1212,11806353092076257116189),(1214,9003074085041039228965),(1219,8523409190731120189636),(1220,1121523864859746457),(1222,2031743),(1226,139654620708919),(1227,999919528296767638),(1228,9335083944373252595860),(1230,70126147096801536703266948),(1232,1116972980930379896),(1233,7969880750134456926341),(1234,257520848017045989605989679112),(1235,9187478468785342161058),(1236,9003087595839921340580),(1243,2576128492272046993798201755557932),(1247,940944446718610369150523506732),(1252,11806479192865823432736),(1256,77075699519013497903227025),(1261,1012719580079089380500709834777),(1265,1391669466240679972),(1266,16644882519),(1268,1099005318041018569),(1270,247613398103503846055725809668),(1275,8523368653936024666308),(1278,2150098845719447346883892655210500),(1282,11806479192865353490461),(1284,2892057),(1285,240188780772654411993527296020),(1286,29319919527889374464360468),(1287,828761848849604741),(1289,9002839869819446468756),(1291,9408812373322977894598),(1292,3383607),(1293,711647912471830561),(1294,3416445),(1295,194072191664188),(1297,604181237950603191449312477208),(1298,74959046136860937992806449),(1299,14647012049144898576388),(1300,4464580475937247068192),(1301,1013428127551529110),(1302,7969952822025367494789),(1303,1387177408263856153),(1304,977347095474798616),(1305,8117540287063797440665),(1306,711652310518341665),(1307,1134992872366907446),(1308,9150598491986426708088),(1309,169882935853116),(1310,9408812373322977501334),(1311,3416405),(1312,2535551293664313977727450777919519),(1313,73753182891143743537709225),(1314,1878069770600489028),(1315,3514721),(1316,4612122911576070422557),(1317,125355601207437),(1318,30528070408617470642561044),(1320,3449173),(1321,38386973855492673059938324),(1322,14647012062339038109700),(1323,4706086068968265568331064403099785),(1324,16711139452),(1325,9003029042996780089491),(1326,7969952819276588228756),(1327,262470492037476332793191841836),(1328,9002857885867424587923),(1329,62870636653085369849487502),(1330,7933005284632488460420),(1331,9187437930889862357145),(1332,136354542321751),(1333,9335025395928627650708),(1334,7674624745370176069774),(1335,8560262140434176327816),(1336,3416373),(1337,154485410668564),(1338,3726625148993387438100),(1339,977365239832690760),(1341,7969961829224622055559),(1342,7969952819276588228755),(1343,10330361346456203501573),(1344,563016480854868028),(1345,2081016),(1347,8560320698775009263749),(1348,12986944727639021322271),(1349,8449599696438547423365),(1350,5172559208745083154613084496306308),(1352,139652339056695),(1353,1143994578694602873),(1354,89464237222577360865640473),(1355,8264852992934283845665),(1356,71335183677961896652873934),(1357,1148544913942175945),(1358,9002961468658854166676),(1359,1148538315798208669),(1360,16711352344),(1361,1139531116677685405),(1362,7932901679850289528979),(1363,968373436358566035),(1364,1031442526463664276),(1366,604184865318429938479321612437),(1367,8117540287063797563573),(1368,4612100385331395133472),(1369,1000352269719158943043914375200),(1370,12987070831176427577376),(1372,8560262144832491298952),(1373,4949482416688577839821780371079253),(1374,1878069770600488980),(1376,12986944727637813633041),(1377,8523368657784918974599),(1380,3449129),(1381,9371914347487110922366),(1382,10201587736),(1383,229256563753020),(1384,4612122918174146920480),(1386,1148538315932745878),(1387,711652314142883973),(1389,73752998423703006441930885),(1390,229254349103172),(1391,16644882534),(1392,95668787273862),(1393,8707894644217054830756),(1394,89464348029142593159110694),(1395,2080889),(1396,1121498020564074520),(1397,17047683192),(1398,563000536661000252),(1399,13134536690777708732457),(1400,29319919527907518889558048),(1401,1753209),(1402,2398355985748044546068),(1403,4612122919274463854624),(1405,16644751480),(1406,2031830),(1407,123159664599136),(1408,1711436584052072493),(1409,1261090910939324424),(1411,136902083592256),(1412,1531277205727518788),(1413,999917878961578119),(1414,29319587432472643843104788),(1415,2072663),(1417,4612122914324849532953),(1418,1787965337157812228),(1419,563000535318700052),(1421,9003029041897000100018),(1422,1022438075987951764),(1423,208923115102300),(1424,77077212197062438848536726),(1425,10330469432297236119560),(1426,106390084249001693230407705),(1427,12885942336),(1428,1026930671908069430),(1429,8117540287063461625989),(1430,977398225181523992),(1431,12987079838376621940768),(1432,15089914069593136472110),(1433,851279847053607069),(1434,7140101458947501073167453675315225),(1435,3579091739247865233428),(1436,41377170841316558818798286027558764676),(1437,67102393472023290916814995),(1438,2531609),(1439,96718751479049958212427805),(1441,11806353092076257017881),(1442,37782658542155949306093600),(1443,67798335410197147198151780023988142124),(1444,864776896871931929),(1445,8191327264457341788313),(1446,1711436585126060123),(1447,4237620758465098451033610514185888561751359520),(1448,2039932),(1449,16912449623),(1450,96718677692073663508422681),(1451,12987070831177568067609),(1452,56825896815999337094086801),(1453,2039895),(1454,27808503967441503524167700),(1455,15385147562959034818633),(1457,1148555359436914878),(1458,136903559659575),(1459,16711860310),(1461,176480005619772),(1463,10330424401798990340103),(1464,1139536613296603300),(1465,14610298723676822274079),(1467,1099008066954502340),(1468,14905446628856175190060),(1469,9408812373322977894601),(1471,9150589481488032718968),(1472,74959046177398833338679416),(1473,14020088505352482988085),(1477,6678405983748827086872),(1479,9150287705672744869909),(1481,7932996253789706584092),(1483,12987070831176964505632),(1484,126454307168284),(1485,138553901154425),(1486,126454038732824),(1487,56825896815999337094086789),(1488,1531274456545304595),(1489,1044962122311000230),(1490,2031703),(1492,7969961827575153287318),(1493,15435751478),(1494,74961555258889419034435704),(1495,8449599695888791928980),(1496,9150553421901131186296),(1497,55617266207344130883035289),(1499,6678392464703473762332),(1502,13422764104),(1503,16643981399),(1504,1010191112170186327141122588703),(1505,1148544913740849353),(1506,16912449657),(1507,262470492148165809933201719312),(1508,574473699433001609407595872390),(1510,1884247),(1511,9003002018100078477460),(1513,1004420922859765790),(1514,1139542110049312935),(1515,37782658519637950900740149),(1516,127007486189734),(1517,6862963503626974257287),(1518,1396146124343336982),(1524,8264843959344669401113),(1525,10330505479785952739345),(1526,1878056576125411401),(1527,70125556787483129102409863),(1528,1711436584052072507),(1529,10330469431197724491796),(1531,702645111263600673),(1532,8486186851289075605528),(1533,8117535783463566090397),(1536,8412417925680926089244),(1537,70126147164368727669645445),(1538,4464440851152645595156),(1539,122105418783588687511167017),(1540,67103020796430335752716433),(1541,1040457422299799716),(1543,74961259836229473207877752),(1545,1031444175731146949),(1546,8194885799887723414043628885344281),(1548,10330505479785952755729),(1552,1139531116745236676),(1553,22065110055969149971275796),(1554,105565935476894),(1556,3578961113414436593686),(1557,80273342496871),(1558,8486511133003174191143),(1559,65894242622850078675615876),(1562,11806208971389616332832),(1563,8449568167941815607444),(1564,10330415394599735599109),(1566,8486403077402872586264),(1568,8560262142083443753095),(1569,9371617095063800545304),(1571,99135754459968181027012613),(1572,574469467897426503481458761893),(1574,32038674262801896899411984),(1576,77076990962261284754079877),(1579,10330559516384881221654),(1580,140203236565127),(1582,80273342496889),(1583,4685909879623765975069),(1585,4686035998006323879967),(1586,1387177409069359124),(1589,19647258425753687946420244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129c2a8836314bd 0x6cc4bc82ef0bc2 0xe34240857b16ae 0x213c1c4857914b2) (w 0x1e243c587930fe2 0x2d24039816d0f06 0xc640978c4311ea 0x2444e589fb032a)) (q (w 0x3c44f08003137a 0x18d418f4033931e 0xea203cc003137a 0x17b431e80859352) (w 0xcc392807913d6 0x2444e586c5020a 0x172414b403381e2 0x4d40a282ed13ae))) (q (q (w 0x5b40b383dd00b6 0x1f3453887890fda 0xa40828387063a 0x233c10983e50e4a) (w 0x2444e5864b10f6 0x13fc019894314b2 0x2444e580f10a06 0xce4f0898f07de)) (q (w 0xa401987651521 0xce39980911396 0xca03cc351126d 0x17b404240338e6a) (w 0x2444e586c5020a 0x201c46740858c86 0x27ac40f8725069e 0x23e1c387088113)))) (q (q (q (w 0x8f456083b305f1 0x1d5c5238b5507ba 0x23c448888f0fe6 0x233c3928213070e) (w 0x2244a1887b07ca 0x29644c7808513d6 0x1ccc39a86f513c2 0x1b144fd80290c86)) (q (w 0x159c1f78003137a 0x2444e580330a02 0x138c29685068067 0x88c5a140858d8a) (w 0x2b2c11488368113 0x23e2718117024e 0x4d448981ff1419 0x3c4271822908f6))) (q (q (w 0x178c4f0859f0ace 0x10d404788cf010a 0x2444e5852d0066 0x213c3ab8a2e8227) (w 0x82c2c885db1406 0x1c9440988f506ca 0x20dc23880e10236 0x15542f189e10226)) (q (w 0x1b1449d8b390b3e 0x138c08285f90006 0x23c46780850ace 0x272c2968033086a) (w 0x291c16440038122 0x82c50185db071e 0x178c1b289e10b22 0x204c40a859f0aaa))))) (q (q (q (q (w 0x44e2b3852d09c6 0x17ec4c780791285 0x17e44f586c51852 0x23d40898135020a) (w 0xc0988725025a 0x3c4296808f119e 0x272c0198085086a 0x162c1b240038122)) (q (w 0xc4f083930b06 0x272c271852d010a 0xe0d680330122 0x2caa019c03b08d9) (w 0x72203cc00f0656 0x164c05381cb03ba 0x28743f887a6811f 0x2461c587830f12))) (q (q (w 0x118431184b508c5 0x44e2e2880c814f 0xa014c6e10051 0x2ea2001c0290e46) (w 0x1394378402982a6 0x5ce11c83cc82e3 0x7c20bbc20d1619 0x2d620d1c0b30792)) (q (w 0x65c0d1884b1666 0x28442541ad8232 0xb6a0d7c1a30386 0x3c61741b3828a) (w 0x12c02980a68387 0x4c41a48a9c80a7 0x4f459140a7910a 0x70e00a81c28397)))) (q (q (q (w 0x1a43a88b3d047d 0x98404d41d98206 0xc54128409b8282 0x3d433481d68283) (w 0x293411c81730136 0x7640ca80730c6a 0x3d4495409b8426 0x19b44be417382d6)) (q (w 0x75e1c386f3079a 0x1c920eec92b02d5 0x1b744de41ed869a 0xe1c55841f19366) (w 0x8a60018278841f 0x8f627581570a41 0x209211fc3b715e9 0x1520abc15702b2))) (q (q (w 0x56626c84051892 0x161436580e30a15 0x16f40d240e38dee 0xe6c39241a589d2) (w 0x146028843884a3 0x297212dc4e30f5d 0xc3c4ae42618246 0x1b6c4a042218442)) (q (w 0x2f43924279867a 0xa2e2e38c08817b 0x1ada13cc279127d 0x1094014428d8d5a) (w 0xa3e32289288053 0x298c066804f0eb1 0x35a153c4bb0142 0x224c28742c989ba)))))) (q (q (q (q (q (w 0x27c5e787490822 0x123a166c2190656 0x10240a442cf8a9e 0x4bc39241498a82) (w 0xb6e4958750825f 0x1162175c38714e5 0x48439242f98ae6 0x7d40dc81f28243)) (q (w 0xc5651f83f08373 0xc7e23f85bb086d 0x2bda189c3130e49 0x1b3c2ae432d8ad6) (w 0xcf61a387248663 0xd1e10480ff0579 0x15fc4108797036d 0xd261ce8724836f))) (q (q (w 0x1c92126c24d0e49 0xd3c39242438486 0xcd619a8724869b 0x1c9219cc3390e49) (w 0xcdc392434f941e 0x4a60948724866f 0x1c9219dc33b0e49 0xc6409943338666)) (q (w 0x4ae09587248267 0x1c9208cc1190e49 0x4743924115822a 0x4960928724823b) (w 0x1c92098c1310e49 0x1b4c392432f865e 0xd5e368872486a3 0x1c921a2c3450e49)))) (q (q (q (w 0x91c392434b8696 0xc461888724848f 0x1c921b1c3970e49 0x92439243658732) (w 0x93e12787248493 0xd6a129c2530e49 0xc641ac435b8632 0x95618c825486b3)) (q (w 0x1c921b4c3a10e49 0x2ccc392436b9466 0xdce429872486e3 0x1c921bac8870e49) (w 0x284c39243779292 0xe4e1cf87248713 0x1c921cbc8f70e49 0x2a9c3924399921a))) (q (q (w 0xe7641187248737 0x1c921cfc4710e49 0x2f5439243a1945a 0x9ce13987248747) (w 0x1c921d2cbfb0e49 0x1fa439243a991e6 0xf2647e8724876f 0x26721e7c7a30e49)) (q (w 0x58c39243d18632 0xf7e499872482c7 0x1c921f2c9d10e49 0x262439243f7889e) (w 0x61e0c387248823 0x1c9220bc59d0e49 0x8bc39241c7838e 0x10d65c58724845f))))) (q (q (q (q (w 0x1c9221bc84b0e49 0x2edc392444d9766 0x11465308724889f 0x1c9222bc3190cfd) (w 0xc6440044598a52 0x11e618c892488e3 0x1c9223dc6190e49 0xc640f5447f8c2a)) (q (w 0x123e557872483d7 0x1c92251ca670e49 0xc644aa401b8036 0x12ce3078724895f) (w 0x1c9225ac3190a19 0xc6443144bd8ade 0xb8e171872489a3 0x1c9227bc31914ad))) (q (q (w 0x1e8439244ff8e9a 0x115618c84548a03 0x1c92281c63b0e49 0x6bc39241ad835a) (w 0x29e0538724835f 0x27020a4c3190291 0x2b6a18cc9c70006 0xc4436045058bda)) (q (w 0x8cc199450d8df6 0xdc42e684368a1f 0x14a61da83da8a2b 0xd8e18883630675) (w 0x13b2299c7731371 0x17145a544ed86fa 0x6bc0d183708a77 0x32443e83da8347)))) (q (q (q (w 0x151e3ef8c0e835f 0x1536271852b16f5 0x15463ef811b08ed 0x24bc4d386db13dd) (w 0x235c30d896b0b66 0x256456f455d84b6 0x19bc271855d0806 0x1dd22aec55d0806)) (q (w 0x4c1f440cb8196 0x15722afc799022e 0x1c9c4ac8aeb0dae 0x3a2b4c40309c6) (w 0x11e40ed87b511a6 0x138c29887af0ac2 0x148a0edc7e10ad2 0x16d40ad84cf090e))) (q (q (w 0x138c0adc5310f5e 0x133c00c44878ad2 0x15a429880e11456 0x15740b18c2a81c3) (w 0x121c2dc81db11ba 0x158a070c53101c2 0x157c1f3877502de 0x15a427185310b6a)) (q (w 0x45e00981170f32 0x46c0ad84df0435 0x15a4271811701c2 0x26843938a9281c3) (w 0x16d4284840b0eca 0x14c42b484e301c2 0x265c0738564822f 0x1ebc08b80190b66))))))) (q (q (q (q (q (q (w 0x15a4070850b0d5a 0x235a070c4e30a62 0x1ccc12d8a390dae 0x38607085830b16) (w 0x181a073cb0f16a5 0x45e20286790ca2 0x1eea0adc4970ce5 0x17842ed84c90b4a)) (q (w 0x76e328825882df 0x88a10dcb6713a5 0x2bcc10d425982de 0x1c1c11c815a84b7) (w 0x22043ab82a106fe 0x30da0adc877143a 0x150444142a18246 0xf9e48d81d50bba))) (q (q (w 0x522202c49b0b35 0x134c0e141498ca2 0x13941f3840b8936 0xe3c3a744879236) (w 0x5262438148892f 0x118424e84b10385 0x102436786591486 0x177427286bb0a82)) (q (w 0x5241f3891b03aa 0x52420583a88293 0x52648d84e507ce 0xfa21d4c63f11a9) (w 0xf9e232845b00fa 0xfb4230809308e1 0x246c0ea83e91342 0x524341840906ea)))) (q (q (q (w 0x102e32886cf0a82 0x14408280f9164d 0x1bd435181790c16 0xa8427887350e46) (w 0x15642aa83a91006 0x134c24d80150b0a 0x246c367868307ce 0x10b40a4875303aa)) (q (w 0x19442a0807d08c2 0x279410d40518812 0xea4230842d00a2 0x1504328840b00fa) (w 0x10b402340518812 0x194403e83a908c2 0x146204854100a2 0x11842cd809308ad))) (q (q (w 0x1441f4848307da 0x19441f3849b09be 0xdd415087530d06 0x75448d85410292) (w 0x2a62028c4090d9e 0x3e62cd85170cee 0x23944ea87c91185 0x5e636786c08293)) (q (w 0x25c4105838f0ba9 0x17cc46589ff11e2 0x1a8c57182330526 0x259a149c05b00a2) (w 0x81c4c089e1064a 0x231439a8723071e 0x27744ef88e7114e 0x137c028821b0526))))) (q (q (q (q (w 0x5e42f6804709c2 0x25423c80e50a4a 0x155c401802d0266 0x3e427285550b0a) (w 0x126c26f84e109a6 0x144204846108b6 0x60a04ac5670ca2 0x13942ab88030456)) (q (w 0x302c4f4859b01cb 0x2e720bcc6670872 0x8ae02882078f92 0x10244528c2101f1) (w 0x2e6c149c9770ca2 0x173c2158b990456 0x19dc5bb80468457 0x1b3c36c822b0292))) (q (q (w 0x52604a80510812 0x5e2115c58d15fd 0x52411580950d9e 0x9ec4c3804682f3) (w 0x162c36c84b70812 0x13dc401404782f2 0x5e6204808b005a 0x10ac115c6d713b1)) (q (w 0x2540a4804701c2 0x1194351860a808f 0x1944204802d006e 0x1f2447840379552) (w 0x215c46589ff13ba 0x2aa402881d5006e 0x8cc118403781c2 0xa4c2aa859b00aa)))) (q (q (q (w 0x56412a414981c2 0x194439186f50d32 0x5244ee415980aa 0x56446589ff11e2) (w 0x101402a8465005e 0xa4c01b85550b36 0x102436780e10856 0x11c04a865100a2)) (q (w 0x11d44f48438805f 0x22443368b82806f 0xc8414887570d56 0x1ce411d898b04aa) (w 0x114c0bc86670972 0x19442048bc90872 0x232c01780950ace 0x27fc11988f100a2))) (q (q (w 0x39407c4149808e 0x19440a484271472 0x11c3678095006e 0x11c4e98b0f005e) (w 0x29a43334037805e 0xdc6058b710872 0x11c04a840913a6 0x1cac3334037805e)) (q (w 0xdc00184390e66 0x166a017c095005e 0x1aec03f81170a7a 0x12d4401899908aa) (w 0x1b3c017800909a2 0xbe32880510812 0x1aec2738c030265 0x1b3c01785070a12)))))) (q (q (q (q (q (w 0xbe32880510812 0x45c03f88af0029 0x1aec27283d107d6 0x7542838a8b1232) (w 0xbc32884090d9e 0xfac269845e806f 0x75427381c307a2 0x10a2023c6510812)) (q (w 0x181a028c01509a6 0xfa41f6845b0d46 0x75402388030236 0x164c2c380510d9e) (w 0x1024328802f006e 0x11c0bc81da808f 0x102401780370b0e 0x116423e402f8ca2))) (q (q (w 0x5c435d81c300a2 0x7540978a5d1006 0xbc00d86510d9e 0x137c07c40378812) (w 0x11f41f5845b091e 0x19440ea83e908ee 0xdc204802f0036 0x14426c8c40806f)) (q (w 0x116435d83a0808f 0x1024023803680a3 0xde328802f00a2 0x144241884315f9) (w 0x155400d81d50ca2 0x1394204802f091e 0x1b5c4b54047806e 0x4fc0d98964812b)))) (q (q (q (w 0x1a8c197860a81cb 0x120c62080470dea 0x200c00d81d500a2 0x1944017803709ca) (w 0x2592017c6cf0812 0x14ac57e40378db2 0x27ba017c02f0a7e 0x11e12e8263106a)) (q (w 0x27bc028c6e512e1 0xd24126833a81f3 0x4fe26681f88267 0x5261f2809f0155) (w 0xe1c1ee82c30909 0x5e633682e282b3 0x6ce2538387059d 0x2d720eac4410675))) (q (q (w 0x39c2bf81010412 0x40655088ca81cf 0xc62005c00b15ad 0xc26b41db8dca) (w 0x1b9c12d41f9912a 0x30e43a381de8463 0x20c03b89a083bf 0x4b4166423b84f2)) (q (w 0x231c31888be849b 0x12341ff884484ab 0xa4603883e084f7 0x258a149c1971549) (w 0x1a0442e4227844e 0x27fc2b983188543 0x262a161c6130006 0xb361c7838d067a))))) (q (q (q (q (w 0x15e40348a550ad9 0x1e24523816d02ce 0x22043f98b4e859f 0x21fc5238877143a) (w 0xcf62d584c6865f 0x259a14ec29d04f1 0x1af419b43758db6 0xc2c13c43a18d5e)) (q (w 0x92612482788617 0xea635886bf066d 0xf4608a83130671 0x2521f0c9271099) (w 0x1d7c57543e78db6 0x53c0aa89a087d7 0x1ca439a83ea8813 0x13c1d4852287d7))) (q (q (w 0x21220c4c1550312 0x13342ec884f0fe6 0x26e410a890f0753 0x2894456853b0b3e) (w 0x1d40278b0b00fa 0xbdc1d4404f92e2 0x7dc4b8893d1316 0xe34578407d921e)) (q (w 0x22b410f88f08753 0xed40fb807d0752 0x1f64b8898b121e 0x7243f98a0511e1) (w 0xac42fe81a910b2 0x95c31283ef093e 0x29bc22e89e71496 0x1f44dc83fd022e)))) (q (q (q (w 0x14ec2cf8897121e 0x125400480110a4a 0x6140c489710696 0x262c1198155009e) (w 0x23c41c6817c8023 0x1f610e8217115a 0x4408bc4330701 0x1aec19d871f1072)) (q (w 0x22b2008c9710d62 0x23c43f9821f1076 0x7dc3c883a9109e 0x72638f88388353) (w 0x420d4c3b50351 0x6a448740118d7e 0x4429085110b3e 0x262c02781850392))) (q (q (w 0x25c449e815507d6 0x1482008c21b0312 0xd44271881d112e 0x16dc13b8380809f) (w 0x25c40aa80090026 0x442b981c88313 0x13c4e3818913ba 0x22b2008c21b02aa)) (q (w 0x20ec1768a2512be 0x213c47887f31092 0x15cc0d487910752 0x25c410283b50392) (w 0x243c44b859f1316 0x15cc520404f8b8a 0x9e41db89e70392 0x167c2e2890f009e)))))))) (q (q (q (q (q (q (q (w 0x2fb44f3404f9316 0x316407c4189876e 0x211c2b98bed13ce 0x149a0d4c98b0f22) (w 0x9de3588117822e 0x9dc19b86bf022d 0x1fac16f411782aa 0x1f5450c8a1d148e)) (q (w 0x9f213bc5730fa6 0x51c58a806b004a 0x19c44f340258686 0x97c4f787b718b2) (w 0x1fbc564802504c6 0x5bc16f88170446 0x81413b83b50ae2 0xfc4fa8a3f09f2))) (q (q (w 0x962b98a1d17e2 0x212411183f10f75 0x2fc4012884f0fe6 0x15cc0ca8a3f143a) (w 0x964424402593ea 0x943f68847125a 0x16b42d28117127a 0x27d40ca82050352)) (q (w 0x262c0e4857312e2 0x213c16681b4804b 0x130c05085e111e2 0x7cc06a80cd078e) (w 0xbb417b88ad0162 0x15c407685da80d7 0x2fc418a82c4819b 0x211c3f98a1d0f52)))) (q (q (q (w 0x27d40ca80cd109e 0x43a066c5730e2a 0x154c58480dd07ea 0x1d5459b8847147e) (w 0xa1a087c5730bb6 0x198c17783b304be 0x2c041fa85eb071a 0x163c2a78b4d17e2)) (q (w 0x28fc50e84f91612 0x43e08784690ae6 0x7cc06a8309078d 0x2b0426188ad0162) (w 0x43c06641178bc2 0xf6a01fc03f13ea 0x1c4064406b80d6 0x2a405888ad05ee))) (q (q (w 0x131403583ab03e6 0x211c3f9876d007e 0x5840098117109e 0x262c2b9821b02aa) (w 0xfe49e890f07d6 0x3540cd84d51129 0xf944af81a30162 0x83410a88f1115a)) (q (w 0x4c0bf8181007e 0x14d44ee8a771316 0x86c4b8852f138e 0x6ba01fc90f07d6) (w 0x9e403e82f700e2 0x211c3f9876d0312 0x8542668ac1109e 0x243c01f8151115a))))) (q (q (q (q (w 0x262c0e48573004a 0x14bc4e3804f02aa 0x4453b853513ba 0x10da008c3eb0436) (w 0x962ad83e50e32 0x9e201fc76f12cd 0x1ec13c404f9056 0x1ee194896a80d7)) (q (w 0x25ca03ec65d04f1 0x2b9c4b840a98e3e 0x33636d83808193 0xf82087c29904f1) (w 0x45e29c8513122a 0x3120a3c68f051d 0x10b427188a501c6 0xec417987b881c7))) (q (q (w 0xeec59883d907ba 0x24140fe88c482df 0x814468417f946a 0x2fa44624181841a) (w 0x286c54b418997ee 0x243c0fe88ca8353 0x23c410488ca835f 0x82601b8970836b)) (q (w 0x210212cc54f0659 0x197c13c425f8006 0x317461581f884ef 0x4c23e84770906) (w 0x70e00c81c283f3 0x692014c5390051 0xc4b741a58dfa 0x47e10f811e84fb)))) (q (q (q (w 0x1e2143c21f0ed5 0x11d41984079825a 0x29e1a880a6825b 0xa12110c4dd0441) (w 0x7f429442858c6a 0xa661a8877e83fb 0x68a00bc0170359 0x340a441a38432)) (q (w 0x52610c8514801b 0x9e20d6c35504f1 0xc1413c42b18606 0x90e1218278858b) (w 0x9e2166c65304f1 0x191c13c42df8c82 0xc1632682788607 0x9e2184c34504f1))) (q (q (w 0xbf413c430d861a 0x236046827885fb 0x9e2049c09304f1 0x20c13c4087810e) (w 0x1de03b82788107 0x9e203fc07f04f1 0x99c13c4247848e 0x9a6134827884cf)) (q (w 0x9e2135c26b04f1 0x92c13c4245848a 0x22e04582788497 0x9e2144c28904f1) (w 0x7b413c43158696 0xa5614a827883db 0x9e214dc29b04f1 0x9c45704279852e)))))) (q (q (q (q (q (w 0x95e1388256852f 0x25a194c27106b9 0x9c41ac409784e2 0xcb62b58a8884e3) (w 0xcc61ab82490c19 0xd1629c809308c1 0x27f2173c2e7052d 0x18c43b4406380c6)) (q (w 0xb34198434b87e6 0x2bc1f4861c8663 0x2be41b83ed0d16 0xc9212fc25f1341) (w 0x11415f4325870e 0x2a54142844906fe 0x2ba022c0730472 0x153c19740af8606))) (q (q (w 0x17842538877143a 0x992142c87f148e 0xd4419d42bf8426 0xb2618682c8865f) (w 0x1ae4356812b0265 0x7941a48b9e8267 0x78e09581e3078e 0x1fb20f2c2cd0d55)) (q (w 0x1cd44c2435588d6 0xb1414e43598006 0xb1417e82b886bb 0x1e140318ae4858b) (w 0x251c4b840638c6a 0xdec1c187a500c6 0x29d408689f501f6 0x1f2c3858aee80c7)))) (q (q (q (w 0x65403182390636 0x9dc231406390a2 0x103c30540fb8126 0x124069410d8cf2) (w 0xb404b404981ae 0x34e03581f8805b 0x2a32195c32b0fbd 0x153419584070b0e)) (q (w 0x6760ce85d686ff 0xc0c0ce82c50d55 0x1c543458ac3015e 0x2774001803e8753) (w 0x164c2078508807f 0xbb617682788763 0xede217826b0c45 0x2a1a1f0c30d0539))) (q (q (w 0x92e16f85ed0496 0xcca16fc413087d 0x206a1f4c125048e 0x92419c43ed8096) (w 0xd4418a839f0626 0xfd6043818c87e3 0x9be14e826f021d 0x65c0cc8bdb04bd)) (q (w 0x10020ccc1ef03e6 0x20c1f041ef8ff6 0xc7607a831c87c3 0xede13b868b076d) (w 0x13415c82430539 0x164c5d7404d84ce 0xbc17242679826 0x9a45d142e58c4e))))) (q (q (q (q (w 0x640fc44018606 0x182a007c00f002a 0x19e400ac2cd0492 0x13414a40199826) (w 0x91433d8762809b 0x102e04381f8848b 0xa9c1e3440f80d6 0x104e33089f8854f)) (q (w 0x2912214c2131171 0x102c14e442d87de 0x11341b182fd009a 0xd5c1e882cd0242) (w 0x24d2205c249062a 0x2d4007442f898a 0x111c145800e816b 0x90c1ae421d843a))) (q (q (w 0xfbc35e81d48517 0x7561ab860b0c12 0x15e087805704dd 0x24c1a2840d022d) (w 0x252c135842b060a 0x7e435980ee860b 0x3c01e860d09d2 0x13d44af823307de)) (q (w 0x234186821f0636 0x223444f875714a2 0x1c240788ac11122 0x89c17c8b17108e) (w 0x13bc4b0896711b2 0xc0c5e286db070e 0x1c7c2f6871718b2 0x1b6c45c403d87ce)))) (q (q (q (w 0x2a201ec03d01df 0x89c576431b8db6 0xd1638089671652 0xf418d83870db6) (w 0x2f145898374807b 0xf60d8803d0e3e 0x14e41168c51022d 0xa3c1db83030126)) (q (w 0x2f0c35d842b0d16 0x1b6c1638966822f 0xf9c01e81170636 0x1ca43938af30362) (w 0x19b41f78888807b 0x9241ab86090c1a 0xc4419c42c78bda 0xd5c2008aad0572))) (q (q (w 0x4c2f685030492 0x484287435d8606 0x25a41bc8a370696 0x2584113835d068a) (w 0xc5408b895b12ce 0xf9c01e871f12e6 0x1bac5228876868b 0x89c163891f1652)) (q (w 0x2f422742c792ce 0x4ac22740bd866e 0xdc405e82890676 0x2d8c1d5842311b2) (w 0x25a41e080ad0b3e 0x9a435a86af0d7a 0xedc1478bc31536 0x22e41638213044e))))))) (q (q (q (q (q (q (w 0x25cc1a2895b12ce 0x4c34583030e3e 0x35a01ec03d07ce 0x2f610c80a10562) (w 0x35e20086b50d29 0xc0c17e82690535 0x2bcc36d803c8563 0xae40a080ae807b)) (q (w 0x27a428284010fce 0x17b4281824906ae 0x2be1db83030e2a 0x23b439387290079) (w 0x28a460388bc807b 0x1e10f80068283 0x1d1c15e8b730281 0x19c3f98757162a))) (q (q (w 0x1f0c44081370276 0x19e0ff86eb0d9a 0x22ea0a0c50d0571 0x2f4a163c00503fe) (w 0x25c05d4345840a 0x2ee1888b1a812f 0x68a1a5cab504f5 0x1eea0cdc5bf0336)) (q (w 0xf061e1857107fe 0x2a02206c71f1375 0x25a2211c3870ae6 0x18cc04a89611536) (w 0xf421184398c6e 0x108e4b38af30152 0xfec3c8832d074d 0x287452387b70fb6)))) (q (q (q (w 0x21dc43f838b147e 0x10e410286eb04ca 0x25b401e83af0772 0x1c140bc8968874f) (w 0x1a2c1df896116be 0x287445c815307ce 0x23e42b986eb10ee 0x9020bcc71517a6)) (q (w 0xab45a382dd0f3e 0x17c41c583fb094e 0x84c37f8b97015a 0x1e2c4b6817b057e) (w 0x21fc52388810f5a 0x28745f88a3f0fb6 0x5e42b986eb10ee 0xe9c289803d0e2a))) (q (q (w 0xf421c80a90846 0x256a056c967006e 0xfac4ad41798e52 0x2b6056817882f7) (w 0x15cc50e89bf1489 0x1c3401383408483 0x15cc50e8abd148a 0x1c9c36d80ac804f)) (q (w 0x2c404081f8815b 0x5c0f9821d12be 0x227c47c815307ca 0x20ec10283450852) (w 0xe1c1c688d912ce 0xf6c1eb81f70152 0x1c5437588810fe6 0x256c056803d0026))))) (q (q (q (q (w 0x23e2058c6db0e52 0x126c53642ad878e 0xabc0a4859703d2 0x23e4090819b0346) (w 0x10a41a2889f055a 0x23644b3883b040a 0xf5c0fb8387071a 0x1bac44087f307b6)) (q (w 0x1c0401e80130e2a 0x2c405680a902f6 0x20d462c82e68153 0x96c36d80a8815b) (w 0xf421c87270db2 0x10e401e40a9806e 0x52609083bc8163 0x2d1a054c6db0151))) (q (q (w 0xfec2f084a5098a 0x206442f824107aa 0x2fc43db87450f72 0x287451f87db0ae6) (w 0x25840a488f8855b 0x81421488d9113e 0x88c40c84a5041a 0x2fc417c836116be)) (q (w 0xbdc4b68573055a 0x21dc50e82f305de 0x526375887f148e 0x1d1c07b81390fb9) (w 0x52401b40f7832a 0x1be40a6800e8293 0x5240bc414d8d5a 0x1b6c01e80a90636)))) (q (q (q (w 0x1be42dd8b62807b 0x2b41718679001e 0xdd2054c68b0e2e 0x1b6c01b80b1007a) (w 0x1ca40d840378e4e 0x2c61d7827a807b 0xde36d803712c5 0x18141ff8ab50e75)) (q (w 0x7fc19688810f16 0x1cc1ca887f148e 0x73a0a4c1ff1102 0x5e620e843d1606) (w 0x3a037c06f0925 0x65c0fc41cf8b0a 0x28c03b8083038a 0x1de186895f0b26))) (q (q (w 0xe340c7857b0509 0x1ba0cbc87f148e 0x22043ab81bb063a 0x5e462341c5898a) (w 0x5ac3e181bb018e 0x1e2c01b84e309e2 0x31e43f880f1102 0xd2a0cbc20d032d)) (q (w 0x28c16441bb82b2 0x299453e80c4850b 0x1534295832b06fe 0x291c0dd40c58026) (w 0xebc1dc87f3143a 0x253c440887710fe 0x23e41c382050dd6 0x6544b6896112b6)))))) (q (q (q (q (q (w 0x1c7c5e286db0377 0xdc1e28729055b 0x228a164c3e706ea 0x71407687b1027e) (w 0xafc12c8ab505b2 0x22e41c3821316aa 0x1c54289896112b6 0x22043f9819509c6)) (q (w 0x2874209887f148e 0xdc38f86eb10ee 0xf14394831b0db6 0xaec01b87f5039a) (w 0x35c34582e90572 0xdd400983e70592 0xc4c52d8058827f 0x29940e380c507ee))) (q (q (w 0x58c421851f0382 0x8940c641c5805e 0x12ac0b8808707c2 0x20741f8800f03f2) (w 0xddc0948315104e 0xd44271852f1586 0x19aa0e3c7290606 0x1a2c5b181910802)) (q (w 0x146423641918026 0x248421981f9033a 0x60c19b82470512 0x19ac15c831106c6) (w 0xf641bc84ed05aa 0xd4427181910756 0x4c09783c50606 0xcbc35c8b628307)))) (q (q (q (w 0x60c1218c250692 0xcb455a812f08e6 0x1fcc52388d907fe 0x1bac440887f032e) (w 0x25844ad88f90852 0x1ca45e2819512da 0xf1409f81c70e3e 0xdd436d803707ce)) (q (w 0x1a4c047800e8307 0xcbc09986bd16c6 0xe6c54f837103f2 0x1bac0cb88d904e6) (w 0x138c432819512b6 0x2f1436d8013006e 0x1a2c17482b90486 0xc0c394818301ae))) (q (q (w 0x4c38f813f07ce 0x3004475408f86ea 0x247a09fc0c50f92 0x7e412581838db6) (w 0x14bc5618521029e 0x71e01b83c509c6 0x2d8c37c8c130299 0x17b438b81d70756)) (q (w 0x23c312891f0d9e 0x1b6c01b83e7078a 0xf9c18d81c702fe 0x53639481b1011e) (w 0xba415c82450305 0x23c0a680d70d16 0x4c01b83e7078a 0x140c1348140829b))))) (q (q (q (q (w 0x60c00988350bda 0xf9c1e2814d06a2 0x1c9c01b84e3011e 0x53636782de811f) (w 0x1fd404786370559 0x2ef40778729006e 0x205c02281ee838f 0x96407a84c50fee)) (q (w 0x30e41938179156a 0xe1c1098605180a 0x18dc01b84e309e2 0x22043ab87ad0f16) (w 0x21fc5238877143a 0x19840d8808f0caa 0x23c32a8877143a 0xf20d8cbbd032a))) (q (q (w 0xc6c0e381b107a6 0xf41e283e6807b 0x17c58a403d806e 0x40c07a878b144e) (w 0x19c44082f316e6 0x84c37582bf0d0a 0x81c36b8b9280bf 0xf601e837480cf)) (q (w 0x31c3fb8a7f13d9 0x112c5b781790272 0x138c27883270c0a 0x1d842f88073006e) (w 0x203c440878b0a26 0x23c375887f148e 0x17b425981408363 0x12ec0598c13001e)))) (q (q (q (w 0x138c29381f30982 0x69a059c01306a2 0x110c44f803b0986 0x2b0446c814f03f2) (w 0x1484421841d07de 0x25141bb8299032e 0x138c45c817b0a5e 0x291c407819506a2)) (q (w 0x34126403b90fe 0xea006c21906a2 0xf401b86eb0db6 0xee04786370392) (w 0x67c08887770ffd 0x31c06d81790002 0x65c60283270c0a 0x138c278895b0852))) (q (q (w 0x1cc0b08195006e 0x1e2c28987610be2 0x1bac43f880f1102 0xa9a000c08f0c6e) (w 0x7e4059852710ca 0x341cd8a9f02ae 0x7fc45088fb07ca 0x7dc10982111692)) (q (w 0xdc27180010362 0x144c3b08637032a 0xec3948013011e 0x65de81c9007a) (w 0x138c29583c50389 0x13b2006c01306a2 0x88c13283db0772 0x24b41ff84730f76))))))))) (q (q (q (q (q (q (q (q (w 0x22043f98637065a 0x195443f8a47156a 0x1c0400680008077 0xdd401e80370392) (w 0x48c00340018e4e 0x366098bae800f 0x6ec48f812d0c55 0xdc01ec6db12ce)) (q (w 0x16ec00785c50b6e 0xc6c21d80010b82 0x56413d408f8e52 0xebc3f98a1d148e) (w 0x220443b887f0772 0x2ce1c386eb129e 0x31e61e812d04a9 0x2ce059859911b5))) (q (q (w 0x138c29781291039 0xc0c1f1411186a2 0xc342508b9d0283 0x164c44c84c3179e) (w 0x22cc10185df025e 0x1bac43f8197148e 0x22ec45a80c7040a 0x10ec2e2859f032a)) (q (w 0x23c08883510636 0x42e085bb001e 0x50404a40c7806e 0x2364186839d0942) (w 0x16ec00786db113e 0x130c5ab80370b82 0x291c2ed85670bbe 0x167c0ff86eb10fe)))) (q (q (q (w 0x21fc52384f30002 0x23c18d859f0dd6 0x60a04ac0c70002 0x17042dd800f0032) (w 0x2f4a00cc0370002 0x1c5400c80950db6 0xdd4000808f0876 0x6639480010b6e)) (q (w 0x260a047c213058d 0x1c00683791116 0xec05988a10246 0x159c2ef84cd0912) (w 0x167c43f8a470bb6 0x1bac43b8a1d0826 0x3c38f80190c6e 0xdc00085c10b76))) (q (q (w 0xe1c1118264800f 0x23ec00388ba8077 0x1eec42f815b0076 0x12242e284130f62) (w 0x17042dd800f0e3e 0x131443b8a1d032a 0x291c2ed856b0bbe 0x6431b86eb10fe)) (q (w 0x1ca418d80010b3e 0xabc0f08a6c800f 0x164c09181eb0c22 0x228446d84dd0146) (w 0x3c10181fb040a 0x34483403b83ee 0x60444585930246 0x167c01d8005070e))))) (q (q (q (q (w 0x5fc45d4005801e 0x1c39480050077 0x21dc43f8a470636 0x17142db87150dd6) (w 0x16ec38f80190c6e 0x1601b80010b82 0x3c002811101dd 0xdc00085c10b76)) (q (w 0x1e0228906800b 0x1160a4813d12d9 0xc6c022890b000d 0x3c407a8567001a) (w 0x30143028c390bb6 0x16ec2e0859f006e 0x1e2c0ca80010b8a 0x287444087570f5a))) (q (q (w 0x1bac43f8a4710ee 0x1e00c8637000a 0x12404b802d1151 0xc3c11080a30b26) (w 0x23c44e88d109ba 0x3c0fb820b03fe 0x343b0404582c2 0x176c00380f10ace)) (q (w 0x291c2798045180a 0x144c00286eb10fe 0x17042cf80370e2a 0x10ec00085c50b76) (w 0x16dc1ba80190c6e 0x229445f40058002 0x24c55c4007919a 0x26ec297800d84ee)))) (q (q (q (w 0x147430e4007800e 0x1abc24c84a10752 0x1e4091881d0a12 0x16ec00784e30b26) (w 0x1a2c181852f0b82 0x16dc01e40198026 0x3c297800d0b8a 0xdc00085c10b76)) (q (w 0x116c2158b9c801b 0x9dc295840309b2 0x1c7c003800d117e 0x17042dd800f006e) (w 0x1e39480050002 0xfbc11c89e310d9 0x48c1d885091362 0x2382006c3870b26))) (q (q (w 0x3c2cf800d0b32 0x1400085c10b76 0x21ca006c0370a5e 0x3401ec855025a) (w 0x16ec007803712f6 0xc6c00280010b82 0x11621589f6801b 0x3420184d907ce)) (q (w 0x17042dd800f0a5e 0x2e72006c0370002 0x100c29584d9008a 0x16ec0078005117e) (w 0x3401b80010b82 0x23ea003c729000e 0x360c088db03f6 0x23e3b3820512f5)))))) (q (q (q (q (q (w 0x23c29582610075 0x12c0fc400d801a 0x3201dc77508ba 0xdc38a80070e52) (w 0x16ec00785c50b6e 0x1e00280010b82 0x12f453284050195 0x207400d848f025e)) (q (w 0x14ac0b188a50806 0x1c1a88111117e 0x3c2db803709c6 0x1400085c10b76) (w 0x145de40078026 0x16c13b8464801b 0x130c28480f10f86 0x291c2ed85df0ace))) (q (q (w 0x1c2cf86eb10fe 0x16ec00784030a56 0x23e01b80010b82 0x126c20c855108f1) (w 0x118422d80530116 0x14ac271842b0fca 0x116a029c0130806 0x136401782e5027e)) (q (w 0x100c047862500a6 0xdc006852b114a 0x42e085bb001e 0x1032029c00702c2) (w 0x26d44c8805f070e 0x1c543b3897b007a 0x142e085bb001e 0xf601b8001000e)))) (q (q (q (w 0x148c06280671789 0x3c436681350fca 0x291c2ed85670a12 0x167c27186eb10fe) (w 0x14ac0038161000a 0x14c01e8403114a 0x42e085bb001e 0x1142be405f806e)) (q (w 0x100c02f84d9005e 0xdc029803d0a56 0x42e085bb001e 0x136c065403d8e52) (w 0x164c0628a5d0aa2 0x234444e852b0806 0x82c10881ff0ece 0x16ec00785c50e2a))) (q (q (w 0xea029c0130b82 0x6c097840514ca 0x2294201881d091e 0xd44006852b02c6) (w 0x138c0038053007a 0x16ec00785b7006e 0x4c00280010b82 0x1364022822a800f)) (q (w 0x1c4d784030a56 0x16ec00785b7000a 0x601b80010b82 0x2d406a400595ce) (w 0xc34003c21912be 0x6e26a800e801b 0xee186895f000e 0x1b2201ec00112e9))))) (q (q (q (q (w 0x5bc23940458e26 0x14e2d184c90ba6 0x1fc43a18a471669 0xf1c0cc405f8fde) (w 0x19e009809f0142 0x22e3f987570579 0x23e02d82190075 0x29cc5f5816d113e)) (q (w 0x25ac36e8974812b 0x1b8438f8a00812f 0x1cac050c971013f 0x5b404788ac8147) (w 0x34456408f97d6 0x1f72006c3fd0c5a 0xb3c3f840b38e82 0x79205ac20d167e))) (q (q (w 0x8fc4b840c58cee 0x2dfc0718306818f 0x32e29588a50f6a 0x35607f838518d5) (w 0xf2c20481a100f1 0x2d8c41384010a42 0x1ab43fa8b2d0032 0x232c0918a230d5e)) (q (w 0xf4c07c851309c6 0x23a00cc9c711e2 0xa02071cc65167a 0xb6c513413f82e6) (w 0xffc40b813f026e 0x1fbc3f88743148e 0x4fe109838716aa 0xdfc2a38a5d1129)))) (q (q (q (w 0x138c295809d16f6 0xed44b841418026 0x267c4fa813f0293 0x17dc170414f9372) (w 0x295437988170bea 0x291c14a825d0686 0x1fc41198a191016 0x27241e687eb0fde)) (q (w 0x55e10981d9070e 0x107c1f7878702d5 0xa3452a892b098a 0x2d8c3d98a5f0e8e) (w 0xeac1d983ad16f2 0x76407880f502ae 0xf4c4b8835b01c6 0x5844ff899f13ea))) (q (q (w 0x279c54f83030426 0xb1415c82bb048a 0x243c2e282e901ae 0x26e407c868b029e) (w 0x159c50080190282 0x15cc4e3856b0aee 0x28c4ff857b11e2 0x85c2a240198026)) (q (w 0x232c596812302a6 0x7e2071c4e30a26 0x180c03c86b30526 0x54c561850b1026) (w 0x144c4658b2d0246 0xe4400c414f89c6 0x3c463589708033 0x2dec1bf889514ba))))))) (q (q (q (q (q (q (w 0x138c02182051402 0xf72021c0130a56 0x1fb41f6886b05da 0x46c1098a7103f2) (w 0x23d408288cf18ca 0x146c39180f1035a 0x138c29687650f82 0x89a0abc38700fa)) (q (w 0x15ec0ab81598dca 0x55c18c85730ace 0x15cc00c80a30ace 0x16f404a41578af6) (w 0x8fc46c896111f2 0x6b456680f10426 0x1f44d387650a36 0x1f60098c63070e))) (q (q (w 0x1f404ac6dd0631 0x15cc00c856702ae 0x56418c407d8af6 0x46c53d81f882b3) (w 0x138c29b88d911f2 0x138c3b287c10dc2 0x55c63180950a6e 0x159c2b9857b00fa)) (q (w 0x28c00c873d0032 0x1dec61c82b28033 0x213c26285ad0f16 0xee410980b114be) (w 0x24c203ec13f075e 0xe1c03e82f3046a 0x256109899f13ea 0x28e38b812d1129)))) (q (q (q (w 0xe02058c2350cd1 0x25c404d89e70146 0x27d404a890f153e 0xf6204ac9b915d6) (w 0x46e1c382050292 0x46c487814f01c5 0x1b3c4f3888b0fda 0x232c59681230a16)) (q (w 0x138c1c38513012a 0x2ec43f280f8812b 0x14ac3ef8043121e 0xe1c4e388f1012a) (w 0x8d43ad807c8087 0x25663180730bfe 0x38e11c83230c51 0xc7c2e08c131362))) (q (q (w 0x25b404a89b3137a 0xc1c38c6318d6 0x2561f7852d0426 0x23fc03982eb02d9) (w 0x2143b280f1012a 0x2560098213134e 0x18bc03980b100f9 0x270c4c989ab1202)) (q (w 0x308a03ec0950632 0x171407881f10426 0xc1c389a70eca 0x15cc3ae40958026) (w 0xc6436e8567012a 0x15ac021807d012a 0x642b9857b0aee 0x31ac4ba407d8ace))))) (q (q (q (q (w 0x256078838718c6 0x2c648986dd1211 0x2c415b85bd001d 0x1d942018723012a) (w 0xc27189a7010a 0x272a04ac0130a6e 0x25418c87230dba 0x15ac021821300fa)) (q (w 0x642b9857b0aee 0x48c464407d8ace 0x48c474409591d6 0x1b8c46740b1918e) (w 0x5262e18656825b 0x52445a812311a1 0x2c4391812d18c6 0xfbc078809501c6))) (q (q (w 0xe1c4d380850eca 0x1f40ac80130006 0x15ec2bb856b0086 0x642b387010ae6) (w 0x6405089fe8033 0x1fcc3c581de8087 0xc38e807a80fb 0x10c001801913e2)) (q (w 0x21436e8a58810b 0x278200cc0190086 0x6408440438e46 0x280204ac391010b) (w 0x277404a80b18e4e 0x2baa00cc019010a 0x23414240858e4e 0x12ec3ac80ce812b)))) (q (q (q (w 0x1b2c27180ca819f 0x29540b540cb8026 0x6423340e39256 0xd6439a82368213) (w 0x6600c81090247 0x4262c98587001d 0x15341bf8593001d 0x4b6009852b0282)) (q (w 0x211c0118a3f0e7d 0x1c7c3e289fe8283 0x27d400c80b51402 0x3fc4c58385133e) (w 0x26da05ac8cb11e2 0xd1c4bc85db0af2 0x1e2c53887f1109e 0xe1410987830f12))) (q (q (w 0x1df406f87948293 0x5b4020806901bf 0x84c62f814917e6 0x9b20abc0ff070a) (w 0x37a0acc783092e 0x37e4cf80190a26 0x176c2bc842f1781 0x22c159897882b7)) (q (w 0x1d2c0ad884f0fe6 0x10403480df026e 0x28040ac8bf302da 0x27d400c851302ae) (w 0x3fc1c28213133e 0x108447880b51316 0x2d64dc89dd1196 0x1e0c4878a9f011d)))))) (q (q (q (q (q (w 0x23e1c3874f18d6 0x213c2ed81b30bc1 0x1e243c58a1d0fe2 0x19c05540df8f06) (w 0x1dc041800f1762 0xc3454f8219000e 0xed42d2813e800f 0x167c2618007121e)) (q (w 0x176c2f08ab5115a 0x267c4fa80191582 0x287c38f89ff0426 0x27fc1c3808f01e2) (w 0x643708a010e3e 0x1e4ee898b0426 0x1c4e38b1305f5 0x1e4dc89dd1316))) (q (q (w 0x4fc40b81d103b9 0x176c55a842f065a 0x25c203bc21301be 0x232c21080b5000e) (w 0x4d451e8a00800f 0x138c2958c29047e 0x35448780ff070a 0x42c4e340838426)) (q (w 0x3fc4c580190106 0x4b4575408392e2 0x2d604188f1011f 0x122c38182a91829) (w 0x176c2f08b2f067a 0x213c15e80e909fa 0x1e2c5388a3f0fe2 0x41c10987830f12)))) (q (q (q (w 0x22c3818c1481ab 0x20c426580c30fe6 0x5045d085db0bc2 0x5b402e80650efa) (w 0x2a8c00680d518ae 0x27d400c8513039a 0x41c21d8213133e 0x363708b1313fe)) (q (w 0x28040068a53121d 0x41c58989ff0e3e 0x84c00c80b5138e 0x1c04188f11316) (w 0x1e21089dd1196 0x28044ff81490e61 0x5b43c18159092e 0x27d400c89b900e6))) (q (q (w 0x27741058007133e 0x79a006c8cb01fe 0x1764528b7f078a 0x196017894d13cd) (w 0x20e465813d12e1 0x22b427083f901f1 0x1940b2805b00da 0x1c02e890f0106)) (q (w 0x232c07f89dd0416 0x2804478800d0a56 0x28ec190405d8e3e 0x8e402e89ff071e) (w 0x23c4006802f13ce 0x3600388cb0032 0x1c7c26280531401 0x1fc442789ff0bc2))))) (q (q (q (q (w 0x5b43c4878b01be 0x644dc80731416 0x176109899f13ea 0xc944ff85950195) (w 0x172032c01912e2 0x27744658467011e 0x16ba02ec00d000e 0x14a041c1ff0546)) (q (w 0x2bdc44884c50fe6 0x14e1c3870915a2 0x2ac4f38267001d 0x2c844b883010136) (w 0x280454f85c500ce 0x4d4456821900a6 0x37c1c3860502fa 0x27d400c80a113fe))) (q (q (w 0x4c4dc8213133e 0x213c09d807c80a7 0x1f610985af0106 0x1d1c041c92d1565) (w 0x1814427813b0fe6 0x27fc06f838700ee 0x243c03e8a010e3e 0x644dc807300a6)) (q (w 0x14e109899f13ea 0x27fc0328c63121d 0x14ac0968a6b1402 0x3d4233821300a6) (w 0x3402e80f10206 0x1c4ee88cb09c6 0x14e301800e801b 0x17638f80c71401)))) (q (q (q (w 0x19608380191051 0x315c3d98a5512e1 0x1fb43c183bb0dfe 0x1c7c500899f13ea) (w 0x27fc02e837b0706 0x19408382131626 0x232c00689c708ce 0xae2003c00713ba)) (q (w 0x4c1b8400d8026 0x196009839280bb 0x10da03bc01307c9 0x4c49c407d8026) (w 0x23e00983c68117 0x44a04dc013134d 0x4c0d140ab8026 0x960098024816b))) (q (q (w 0xb12061c0130815 0x4c02640c78026 0x32e00981e2809b 0x66a057c013015d) (w 0x21400340138026 0x22e045825e800f 0x28c04581270299 0x144c0b08b2d1586)) (q (w 0xed433a408b89c6 0x1c3fa890f01ab 0x27744ff86e11402 0x119c04f84af11e2) (w 0x8b204fc08512e2 0x9fc20386bb07fa 0x85456840df8836 0xa1c4d040e9899a)))))))) (q (q (q (q (q (q (w 0x1fb404140f582a2 0x20e1c38205159e 0x27fc0c280f1162d 0x171411e871f081e) (w 0x1c00c821702a6 0x109407d40ff813e 0x3a207dc53909a6 0x10415040e9870e)) (q (w 0xd0c22184450c72 0x10b42f887d31012 0x107412e83ef082a 0xb2c26188350c16) (w 0x2f44f38ad505a2 0x2f5c046803b0bce 0x254033821d0756 0x2c5c07880e9115a))) (q (q (w 0x1c7c063800d13fe 0x2bac2e28b2101ae 0x27c4cf8019042e 0x277423383030c26) (w 0x271c07c89711372 0x272201dc0070a5e 0x1c7c4ff82f90fda 0x243c10283b5132a)) (q (w 0x119c29789c70076 0xee003897113ba 0xe1c10283b51561 0x1c7c07f89ff121e) (w 0x119c00c803b15d6 0x27fa01dc97113ba 0xed44ca871f041e 0xec0a9890f040a)))) (q (q (q (w 0x1c00c897108ce 0x204c5d6403b93ba 0x10630184e3029e 0x18e4dc80630075) (w 0x54c0b0852f0081 0x17140568b3a8083 0x1b841388a0101ea 0x54c04f821701f2)) (q (w 0x3c44568971000e 0x18c58b817d13ce 0x27fc1c38041138e 0x64210898b0142) (w 0x26e407c809f000e 0x46a020c03b13ba 0x279c1c3888b0fda 0x1c455808b13fe))) (q (q (w 0x243c4ee80f9013e 0x18e01d84670082 0x20c17c88470781 0xe44500871f13fe) (w 0x8144dc89f5133e 0x277400c8063138e 0x119c020890f0076 0x14e406f4019810a)) (q (w 0x2bac01dc6450856 0x1e00380f90032 0x1ea00cc3ef1349 0x25aa020c6e50006) (w 0xc04b40638006 0x1ee00380418082 0x11b4343800b1059 0x14b418f86c509c6))))) (q (q (q (q (w 0x1b74031400b8006 0x1c391807a80c7 0x18e3708062800f 0x13ca03dc7230081) (w 0x2bf2041c8791412 0x2045c04085800e 0x2140038b648103 0xc5e6800712ca)) (q (w 0x160028007810a 0x2592003c6d9000d 0x1412d403d807a 0x44bf4005800e) (w 0x44f04007931e 0x44384085939a 0x16440e7408b9186 0x25e01b89ca812b))) (q (q (w 0x14a04fc03715cd 0xa629c81530052 0x7e205ec4310385 0x1cac4dc407580ea) (w 0x3400280ba81bf 0x1c5c20083311826 0x141ab85ed0a06 0x140f6804e8177)) (q (w 0x4c40a6404f8a5a 0xc4c08e833881d3 0x3a600280e881eb 0xe4205dc0bb0701) (w 0x2ec4e940f98db6 0x3d205dc6e70db6 0x16ec38d40f5800a 0x28c34580ad0df2)))) (q (q (q (w 0x1b944f780f91402 0x1b9c36d89d30176 0x28c36a803c8147 0x28e05189710db2) (w 0x193c0028ae90a35 0x11ec46740ad8146 0x2b4002864f0e46 0x2b605186e90436)) (q (w 0x14a05dc0630145 0x30448986011026 0x84c0398263021a 0x26f44ba89f3020a) (w 0x1ccc32787230086 0xbc271800309e2 0x28c29680e9009e 0xbe056825b0176))) (q (q (w 0x2f3401781230145 0x232a017c0a30006 0x1418a804381de 0x10d42618176809f) (w 0xe8c08a80c51182 0xbf4026829503f2 0x1941b280f10072 0x541cb839907de)) (q (w 0x92401786770d92 0x89200ac005059a 0x12fc06387c7034a 0xa74087826f001e) (w 0xc14049805500ae 0x30c166824901f6 0x149a01cc539000a 0xde455686bb0556)))))) (q (q (q (q (q (w 0x226c18883350672 0xa7402b830d018e 0x238c1ab806b02aa 0xe4166824906ba) (w 0x173c1e980c3095a 0x9ba026c005005e 0xd7402681f9010e 0x30c1e884ad0072)) (q (w 0xb34124802f06ae 0x10c00285cf07a6 0x96c02780151072 0xbdc1418ac0802b) (w 0x2a41c0403980e2 0xbc541803712e2 0x27a00ac005002a 0x2a6c1c04043805e))) (q (q (w 0x5600a8902809b 0x5436a83eb000d 0x1e5d2801508ce 0x944228837303f1) (w 0xda40224015800a 0x159c2b989ff0cee 0x92401789c706ae 0x752022c005059a)) (q (w 0x1451f8a1d163e 0xccc1cb8aba809f 0x26e4057838080a7 0x15600286e11402) (w 0x9600282190049 0x24b450c8bdd14bd 0xf0c1ed87810122 0x4f41da8b3500be)))) (q (q (q (w 0x2ad42ed8b25094e 0x5c11d40578426 0x15c48780250432 0x167c02a8ac1115a) (w 0x271c59285db0986 0x280402289f5005e 0x15600282130dc2 0x9c027c379009d)) (q (w 0x271c16682490be2 0x902013c005005e 0x9c4ed8867009e 0x1fcc3c58a1d0f52) (w 0x84c02a884f108e 0x11416682490be2 0x9e002802f138e 0xa7400a807f1559))) (q (q (w 0xc2c1848333072e 0x924017835704a2 0xbea00ac005059a 0x5600a898b004e) (w 0xbc4e3857305f5 0x141ab8052804f 0x2dc0dc8336808b 0x23c0fc8bb1045e)) (q (w 0x114127825300fa 0x167c500802f138e 0x141ab8451121e 0xde45b58316808b) (w 0x1b40608afb008a 0x84c2ed8a01008e 0x5841e98329004e 0x116003804312e2))))) (w 0x1f4c5e38a1d0295 0x2c94109846f0786 0x9f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114521721),(1,2040039),(2,53),(3,136354810568728),(5,5172631011987444854845689304383636),(6,12483674284),(7,14631420108),(8,5172628524015820398903995317010484),(9,77077101390495557019115572),(10,5030604605698373044642158947401753),(11,631416521322206814367086944308),(12,487779811128832534119532724232),(13,119860794851473),(16,1261025489527685125),(17,13023815693936053395461),(18,9408776313736076075144),(19,9150616450851813433399),(20,968386083560874137),(21,7674638256168252850309),(22,7379382258549992243241),(23,1876181),(25,4949472509238775234883043886080148),(27,17114497145),(28,257520848017014460008739684369),(29,77078171625942894737825912),(30,69277353426998),(31,15033368672),(32,2081017),(33,1876089),(34,479158783398636740988659270188518441558033),(35,77078171616883458881953831),(36,7674638256168252833927),(38,77078171616935695482814519),(39,263409090249937834414507373651563156032475856965410832),(40,16643981415),(43,3925101313739088707830367226995083467469086745),(44,5111771402567281864138860839272596),(46,103915527053364),(47,794789545334485120562950823961),(49,2039935),(51,5172564142671518223296825515942008),(55,1480779323962796200058800211902473),(58,689131017068421252),(59,9408636702147627589684),(60,8043753310768690602117),(61,249),(62,9408623198495705374772),(64,9150274191577006022776),(65,3579091728798478155793),(66,1008875593884500054),(68,8194885793540530675556662273974297),(69,83571004588056),(70,84122371432488),(71,140200551743647),(74,139103053717710),(75,116556689252436),(76,24483625863555102978187268),(77,1121518367771648213),(78,77078171553884201188122744),(79,1736825),(80,16980574328),(83,8117540287062052216884),(85,9408879927867479416964),(88,136354542370936),(89,240180014953576495066407682068),(90,631416521285304317371212767284),(94,8523377664984241242311),(96,19647073881740212246355976),(99,12483698728),(100,17047683126),(101,77076068372827429485453364),(102,16644882487),(103,569512871704780454913102643334),(104,62870636590030026458628232),(105,689131016531509288),(106,4612122903329061986333),(107,9408879931163329945640),(111,139101643669576),(112,123709488275657),(113,8052809881137044397161287738605572),(114,117658347577367),(115,3210116310531607601177),(117,1044962121573064870),(118,2555846082063747991168796903096350),(122,1098995419416133779),(123,8215069165220513699564082417418244),(125,968387732828266536),(128,10201530392),(130,139649050722388),(132,121510330744989),(136,968391031631585332),(138,84122639949876),(139,9408879927316784029736),(140,86321663205428),(142,117107988783156),(143,7969700589106730508421),(144,86321931657268),(146,84122639835188),(148,117108257234996),(149,86321663090740),(151,117108525670452),(152,117107988668468),(153,1130498624762978356),(161,10330568516987066195975),(163,1040449724912885926),(177,968391031362986036),(180,20771337609743357579739415999789916185),(184,9002997515050206601364),(186,17047404670),(191,1008893188150665249),(195,65289927187891973176582196),(196,1008892088639037473),(199,12987070831177568362525),(200,9408879931164336685096),(201,9371954918371362455710),(202,67),(206,7748474770410060284051),(212,1008893187613794337),(215,9150296712871999447073),(218,9150287705672744706081),(219,37782068079683264107937804),(224,15436906723),(229,10330469445491778330632),(233,86440004095051986280595478),(237,116556286296119),(246,136901613223976),(252,9798992004),(254,11806208971389683359769),(260,16644751414),(269,14362280022),(276,139654687866935),(279,9408839381174766108724),(280,1753143),(289,95118829191208),(291,90718635196456),(299,1026915284114505769),(300,14020088499305101885472),(308,127005338427432),(309,127004801294376),(310,140204376555640),(314,14362288214),(316,8560081975006121230376),(318,9187478466036428816584),(324,101716034101288),(325,8560118007649551155240),(327,1071983719337238694),(328,257513593465923039463133675537),(331,95668719894569),(332,534854480019500388186961190964),(333,8560118009300832550952),(335,8560262142083443769477),(338,207993875794555023565875363844),(344,1040432680737505320),(346,123159664394295),(353,9298199461219823001693),(372,1148548761762881695),(378,980563370873363775201135149088),(381,136347764326455),(383,10330505465492771381255),(385,15638257704),(390,11879456808),(393,12013690932),(394,101715093651496),(396,116556286443604),(404,1116998273120534569),(407,7859159749997756579892),(409,846777896022474804),(411,9002857885867223187508),(412,9002839868169239298100),(413,9002857882567748780084),(415,1441187618040832017),(421,479138343962291096286975437379767795712031),(422,136901614051380),(423,828757449729155124),(424,16443416628),(425,11806479192864682352657),(426,1445708812404367385),(431,5030552625516973389041000359534712),(437,8117540287063797211188),(438,15033172055),(443,968391031027605556),(448,136354877866039),(452,9002839868169843277876),(456,16644038776),(461,968361341596360756),(463,8412688192242478899252),(464,1022420481855356980),(466,8117535783463565893684),(475,1148544912062472232),(484,968358592548855860),(487,8449437545957482864692),(495,990910129816936500),(496,8560118002702353473576),(499,1884281),(500,6936804518167793008680),(501,193),(504,534854479650565519360508985384),(506,65288783381669163501133864),(512,127008761045032),(515,1148538315999994054),(516,9150553418602596302968),(520,1121523864859516980),(523,65288783381669163299807284),(549,871608923411475771952847912968),(563,16643981376),(566,604183655912936430039030988932),(575,616563056195096252046170423348),(576,11806479192864883712025),(584,136902620463176),(586,1148538315999994006),(593,9187437930889862127668),(596,208924121587804),(597,108312969494662),(637,4612140932572992053308),(639,950360687451996212),(640,65289853400911828973822004),(644,990910679573102740),(665,693321382779867144933582512148),(678,1148536116775346377),(700,12986944719391476154397),(720,2150175607069896720337864199553028),(770,10330505466592283009046),(779,7969822190145161560199),(810,206716306792489),(819,1135030266232430748),(824,37782658519626953905217568),(826,563003284097843229),(841,9408884439714182652111),(843,30528956037008634526957641),(929,3449113),(944,8412152194057900466201),(964,3514649),(965,3547417),(973,3514655),(974,73752444949314401802985605),(980,114859759342597481028755488),(981,3925101313739088702876491449669232917922283552),(991,29319845655362828647956497),(993,4464580457792821952520),(1003,3547447),(1004,12987070831176628543513),(1006,10330613566177009647636),(1009,127008761307337),(1017,3547457),(1018,1148536116774953113),(1020,7969822190145161576581),(1022,257520848017014461657402974216),(1031,3514697),(1043,9408879927867479834831),(1052,2064508),(1074,8523395679382683246727),(1081,1026930674324283433),(1082,136349643104280),(1143,11806208974138932191257),(1160,15385147562958632165449),(1168,1148545463832068262),(1174,11806479192865621934111),(1195,17047683198),(1199,7563957791726800871560),(1212,11806353092076257116189),(1222,2031743),(1233,7969880750134456926341),(1266,16644882519),(1291,9408812373322977894598),(1292,3383607),(1294,3416445),(1304,977347095474798616),(1315,3514721),(1316,4612122911576070422557),(1325,9003029042996780089491),(1327,262470492037476332793191841836),(1345,2081016),(1359,1148538315798208669),(1374,1878069770600488980),(1376,12986944727637813633041),(1377,8523368657784918974599),(1390,229254349103172),(1395,2080889),(1405,16644751480),(1406,2031830),(1411,136902083592256),(1422,1022438075987951764),(1426,106390084249001693230407705),(1430,977398225181523992),(1442,37782658542155949306093600),(1448,2039932),(1453,2039895),(1457,1148555359436914878),(1463,10330424401798990340103),(1468,14905446628856175190060),(1479,9150287705672744869909),(1490,2031703),(1493,15435751478),(1503,16643981399),(1505,1148544913740849353),(1516,127007486189734),(1518,1396146124343336982),(1526,1878056576125411401),(1527,70125556787483129102409863),(1528,1711436584052072507),(1532,8486186851289075605528),(1548,10330505479785952755729),(1558,8486511133003174191143),(1562,11806208971389616332832),(1569,9371617095063800545304),(1574,32038674262801896899411984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1dc10c801706bd 0x114456804f121e 0x176c261859f094e 0x28040238213164a) (w 0x271c4fa80270dc2 0x6540038015005e 0x10c328843b12e2 0x2de40444045800a)) (q (w 0x2dbc07b8bf10f52 0x8c3f9878b143a 0x8e109884f108e 0x86402580670091) (w 0xd3c0f4822e808f 0x7e405a802b079e 0x86400b8047005a 0x243c4568077004a))) (q (q (w 0x167c4dc81691582 0x2c942ed80450986 0x271c3708a010046 0x9c10989f5005e) (w 0x540b083d30652 0x1c0218971032a 0x10c4b882fb000a 0x5e0218390802b)) (q (w 0x56021801508cd 0x271c073804d13a5 0x14cc0374023805e 0x5b41d982c10272) (w 0x1e0c4bc848102ce 0xe3455e81b70fda 0x280401189b904da 0x82c01789c70dc2)))) (q (q (q (w 0x9e394898a8047 0x23c40b08b8f0046 0x6540038971002a 0x10c4e380171402) (w 0x105c0fc4007805e 0x14090821f0c2e 0x1e03d8006802b 0xce200bc05f11dd)) (q (w 0x141a74023800a 0xb600283368057 0xcca022c0050675 0x140974047800a) (w 0x12e00281148093 0x492026c0050239 0x14098404f800a 0x156002831280a7))) (q (q (w 0xdaa032c00506a1 0x1402e4067800a 0x1ae002837680bb 0xe6a036c0050711) (w 0x141cf406f800a 0x1fe00282a480f7 0xe92043c0050ec1 0x141e44089800a)) (q (w 0x24e00281628123 0x1da051c00507bd 0x142084077800a 0x2b600281868153) (w 0x1f2057c005045d 0x14621407d800a 0x2de002847e816b 0x128a05dc0050531))))) (q (q (q (q (w 0x1427f40c3800a 0x39e0028500818b 0xd32074c0050231 0x1409040ef800a) (w 0x3e6002812881ef 0x4aa053c005014d 0x140f640ff800a 0x41e00283148207)) (q (w 0x91a085c0050741 0x14008410d800a 0x43e00282428023 0xa2a089c00507d1) (w 0x141974115800a 0x46e00283f08233 0x4ca065c0050195 0x14009411d800a))) (q (q (w 0x1600281108027 0x3dc0c2811f00e9 0x446100829080eb 0x2764001809f13b9) (w 0x27e3728007005e 0x584482817f0181 0x3fe07f81f8823f 0x58448781af0181)) (q (w 0x1b8402180b08183 0x322021c09f0e66 0x1c02189670e66 0x1ccc4b8409f8e2a) (w 0x259c04f8975006e 0x1e003802f0086 0x2772017c097138d 0x27e1b68043810a)))) (q (q (q (w 0x39c08981bf0319 0x138c03280fb08da 0x28c084852f01f2 0x1f8c00740b1800e) (w 0x268c014846c8193 0x1ac002852f02a6 0x1c271806501f2 0x13402981f8800b)) (q (w 0xdbc087800c8053 0x7e40258091008e 0x9a40a3404b8226 0x14e07480fe809b) (w 0x9f2048c38d09f5 0x64a04dc09b0cce 0x28e00280a30cce 0x26a031c0631319))) (q (q (w 0x95a051c0ef0146 0x1c4414b8119055e 0x100c06440e797de 0x19c28486bb09ca) (w 0x1af414f80e680cf 0x2f6421387e309a6 0x19e0038067012a 0x2a2036c06d04ad)) (q (w 0x1afc23640958cb6 0x62c3fc80d28193 0x1c036802281a7 0x102402783f48047) (w 0x232a027c0ad01a6 0xf9a036c103020e 0x222028c0510c26 0x15452d40898212)))))) (q (q (q (q (q (w 0xa40fc850b00b2 0xeb41ec405580ca 0x129c04c40ad86fa 0x176c16080bf003e) (w 0x211c240816d0fb2 0x2af40db83550f06 0xe340b08b8f036a 0x18c01788f10afe)) (q (w 0x26630989e4803f 0x2fe573800115f9 0x1004275819d0019 0x42c20481f9021e) (w 0x28040088113008e 0x232c07b806d13a6 0x2b04456401180c6 0x2b741588847011a))) (q (q (w 0xb0c1f9801100ba 0x1b44f380b10632 0x1c7c46581171372 0x28044e98727013e) (w 0x1c031805113de 0x12ac1f082248023 0x46c2368ac3009e 0x138c596806b01f2)) (q (w 0xc0c0368065000a 0x274c50081170e4e 0x1603180071196 0x64413583670095) (w 0xac408a829b001a 0x22b42cf808d061a 0x2b744238ac10bb6 0x15ec002831907e6)))) (q (q (q (w 0x27fc00888f1041a 0x45c04f89b90e3e 0x279c1e983030e4e 0x274c500805113de) (w 0x1c03188cb00da 0x15340444005817e 0x2b41a987aa8023 0x1e2c3f8884f067e)) (q (w 0x30642d285ad0f12 0x11e09e82130106 0x1840e980dd00fd 0x304059879b00d2) (w 0x31345ee82d70faa 0xf6405681fd0716 0x11c1da813d0426 0x2fc4fa8971121e))) (q (q (w 0x364255404b832a 0x1fc0848b1d0866 0x3ac30f892104f2 0x8412e82ff00b6) (w 0x1d0c1a187dd0396 0x12c3f587ef1432 0xed402388ad061a 0x27d40ca890f027a)) (q (w 0x27fc109830312e2 0x6ac278868b0e3e 0x10c00889b90092 0x27bc50089d30e4e) (w 0x18c0028051017e 0x19f4349800e8043 0x29408c82d30d7a 0x1f402e80c7021a))))) (q (q (q (q (w 0x219406b82e903f2 0x842e28a9f00de 0x27bc34583030092 0x274c2718a0100a2) (w 0x162007c063017e 0x10ac04e84070052 0x194500871f0a56 0xbd2010c06309c6)) (q (w 0x1fcc3c58a1d01c6 0x3cc427884705e2 0x1efc5608a4901fa 0xa62bd8213099a) (w 0x2b41ee83b31899 0x3b2025c38d12f2 0x63c2bc85e1098a 0x1fc450e8a4704b2))) (q (q (w 0xaec014804b0fda 0x171406b82e9001a 0x844dc80d5121e 0x3c478857b071a) (w 0x84c4b889f5032a 0x1a2c38f89ff000a 0x28044e987270086 0x18c02880bf13de)) (q (w 0xb41448044801b 0x1abc35e805d00a6 0x2f0c02683b7051e 0x2f74626400f8d16) (w 0xe2c42781fd0fae 0x15c02f804706fa 0x2f200bc13d002e 0x19f42928521092a)))) (q (q (q (w 0x2945b182d30196 0x17403e80c7023a 0x2ac06b82e9021a 0x152c00b890f0b8a) (w 0x27d40ca800f1372 0xc644ff816112e2 0x10c00682c3000a 0x27bc345871f0e4e)) (q (w 0x2fc50089d300a2 0xb04025400f80c6 0xd5401481b707ba 0x23c400f8b8f071a) (w 0x27fc0068319001e 0x1c9c021871f0426 0x1444b889f5032a 0x140b080bf1402))) (q (q (w 0x1605f8bbf00c6 0x18c4ba80630452 0x9a002c0050e46 0x365418005017e) (w 0x160318005160e 0x1600287350019 0x26f44e5809512ad 0x282006c063119e)) (q (w 0x1914033400f8002 0x26b407c8541002f 0x7e00288c3139e 0x37c4f780f9002d) (w 0x7c36c88751462 0x3441c800f0dca 0x2d440078209000a 0xba007c839001a))))))) (q (q (q (q (q (q (w 0x26e200bc0630e46 0x5c57e80010022 0x24c0e080548023 0x274c01d84e3013a) (w 0x1c0436d8a311372 0x7e003800d002e 0x1b9c00f808b1195 0x3400b800f0022)) (q (w 0x25c436c803c801f 0x343918063001e 0x38404a8afc801b 0x18c00688cf137a) (w 0x1b640008274801f 0x3c393800c8023 0x3e00b89ca801b 0x21a006c063001a))) (q (q (w 0x1400680178dce 0x18c4ba800d800e 0x27840708174803f 0x7e03189bd003e) (w 0x1c04340218022 0x144c1184027800a 0x344b84027804e 0x36010801f0e46)) (q (w 0x84006872313b9 0x257c00d400d803e 0x6e10c8077004a 0x7c39180e115f9) (w 0x12444dc400d801a 0x18c006801f0022 0x12006c063001e 0x28c0af400f986a)))) (q (q (q (w 0x268c45880d1002a 0xe401880350012 0x2dc05d86a70d52 0x3d441c82630186) (w 0x1cac2a189f3018a 0x280400180ef0152 0x10ec46780b515ce 0x18d44f0810500ca)) (q (w 0x14031897513d6 0x25d44f08017000e 0x56003800500c6 0x18c00a83eb131d) (w 0x5e0088015801a 0x138c03580bb0031 0x1334038821b165a 0x6a44f78099000a))) (q (q (w 0x1c7c41c809f115a 0x1439189e70c6a 0xca00cc063000e 0x86c59684e3104e) (w 0x1c8c4b880190dce 0x1c02480650876 0x4440018bf88033 0x232c44c8635076a)) (q (w 0x6446388b9116a 0x33a00cc007000a 0xd40aa8a17104e 0x1d423680330f3a) (w 0x2cb4271806b00f6 0x87c4b886e70436 0x124032843b0e46 0x8c200cc0070032))))) (q (q (q (q (w 0x6445c88cb0016 0x2e003843b0092 0xed405086751071 0x27c4b8890f11e2) (w 0x2e031800b0e46 0x6639187f515f5 0x40200fc5c50135 0x3400b800b0032)) (q (w 0x5fc302400b802a 0x22043c5816101ca 0x8a00bc0050caa 0x1400380650192) (w 0x2e40de81f48033 0x23c057807d005a 0x1e4015815d0b8e 0x5c400c8009014e))) (q (q (w 0x1c03d80650092 0x176c0a185a08013 0x2874043844b0952 0x21fc523880f10ee) (w 0x10ec43987c301b6 0x1954440878b02d6 0x86003800500e6 0x844b381450109)) (q (w 0x6400e80a70ace 0x6243e1816b01e2 0x1e2c00b80090e3e 0x19542a483291102) (w 0x10ec374800110e6 0x654039816107a6 0x6003800500c6 0x1c0028bbf010d)))) (q (q (q (w 0xc0138baa802f 0x140038087002e 0x47c0018c2c802f 0x1cc00b896713ba) (w 0x22001c005001a 0x2d6c00285490652 0xf4c21d80870a26 0xfc003800502c2)) (q (w 0x5400580010006 0x40014009801a 0xe005800d002a 0x1c0028ba5010d) (w 0x14003808716b6 0x277400f82b4802f 0xc38f801712ce 0x3421d80010012))) (q (q (w 0x119a000c00b002a 0x400a80110e46 0x18c04b81da8003 0x255a000c00112c6) (w 0x1c9c00080630e66 0x21c02140018002 0xe002800700c6 0xe02004c4f10001)) (q (w 0x232c4dc89710076 0x274c0048a83006e 0xc0048a83006e 0x2a0c01b89710dce) (w 0x2444423400b8012 0x24b4007834b14be 0x42b982050ce2 0x1c43fe400d800a)))))) (q (q (q (w 0x131434b400f800a 0x8145a2800d0b5a 0x2fb43f6400d8002 0x1c7c4ff82c3001a) (w 0x267c4fa898b019a 0x4541803713ce 0x6a006c0070012 0x3dc01b80130102)) (q (w 0x85400740118012 0x27fc2b98011115a 0x34487871f00de 0x279c31a83f31316) (w 0x454180371196 0x1600280070012 0x15d438f809113fd 0x25c44c5800511e2))) (q (q (w 0x4541803713ce 0xdc4e98009000e 0x277400180091506 0x240058a83006e) (w 0x2a0c01b89710dce 0x654187270012 0x1c8c00040038082 0x3eb0006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h91 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z785,Z4166,Z785,Z785⟩,Z1737,Z2577⟩,⟨⟨Z178,Z3864,Z178,Z178⟩,(R Z1013 u28 28),(R u101 Z1896 101),Z2798⟩,⟨⟨Z472,Z3970,Z472,Z472⟩,(R u120 Z1218 120),Z2154,Z3158⟩,⟨⟨Z611,Z4070,Z611,Z611⟩,Z1510,Z2354,Z3432⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,Z817,Z1787,(R Z2644 u123 123)⟩,⟨⟨Z287,Z3903,Z287,Z287⟩,(R u21 Z1046 21),(R u101 Z1937 101),(R u120 Z2895 120)⟩,⟨⟨Z497,Z3993,Z497,Z497⟩,(R (R Z1313 u25 25) u58 58),(R Z2219 u123 123),(R u128 Z3294 128)⟩,⟨⟨Z654,Z4098,Z654,Z654⟩,Z1545,Z2383,Z3503⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,Z908,Z1831,Z2677⟩,⟨⟨Z369,Z3929,Z369,Z369⟩,(R u21 Z1079 21),(R u101 Z2000 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z520,Z4031,Z520,Z520⟩,(R u59 Z1361 59),Z2264,Z3321⟩,⟨⟨Z717,Z4117,Z717,Z717⟩,Z1576,Z2425,Z3548⟩⟩,⟨⟨⟨Z150,Z3811,Z150,Z150⟩,Z944,Z1868,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3949,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1154,(R u120 Z2056 120),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z565,(R Z4053 u91 91),Z565,Z565⟩,(R u21 Z1455 21),(R u101 Z2320 101),Z3376⟩,⟨⟨Z755,Z4140,Z755,Z755⟩,Z1659,(R (R Z2461 u44 44) u64 64),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,Z789,Z1752,Z2589⟩,⟨⟨Z182,Z3874,Z182,Z182⟩,Z1017,Z1905,(R Z2830 u56 56)⟩,⟨⟨Z476,Z3974,Z476,Z476⟩,(R u120 Z1224 120),Z2165,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z615,Z4074,Z615,Z615⟩,Z1514,Z2365,Z3437⟩⟩,⟨⟨⟨Z61,Z3708,Z61,Z61⟩,(R u21 (R u1 Z842 1) 21),Z1798,Z2651⟩,⟨⟨Z300,Z3910,Z300,Z300⟩,(R u21 Z1052 21),(R u37 Z1961 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z501,Z4001,Z501,Z501⟩,Z1317,Z2250,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R Z670 u69 69),Z4102,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1552,Z2388,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,(R Z1843 u44 44),Z2681⟩,⟨⟨Z378,Z3933,Z378,Z378⟩,(R u85 Z1104 85),Z2022,(R u121 Z2977 121)⟩,⟨⟨Z529,Z4038,Z529,Z529⟩,Z1433,Z2274,Z3326⟩,⟨⟨Z722,Z4122,Z722,Z722⟩,Z1599,Z2429,Z3566⟩⟩,⟨⟨⟨Z156,Z3818,Z156,Z156⟩,Z969,(R u37 Z1875 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3953,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1167 85),(R u121 Z2102 121),Z3052⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4057 u91 91),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1481 85),Z2330,Z3385⟩,⟨⟨Z764,Z4146,Z764,Z764⟩,(R u101 (R u65 Z1698 65) 101),(R u128 Z2475 128),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1756,Z2593⟩,⟨⟨Z186,Z3879,Z186,Z186⟩,Z1027,(R u37 Z1909 37),(R u120 Z2841 120)⟩,⟨⟨Z484,Z3979,Z484,Z484⟩,(R u121 Z1268 121),Z2169,(R u128 Z3200 128)⟩,⟨⟨(R Z640 u5 5),Z4079,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1520,Z2372,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z875 65) 85),Z1808,Z2661⟩,⟨⟨Z331,Z3917,Z331,Z331⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R u121 Z2933 121)⟩,⟨⟨Z505,Z4008,Z505,Z505⟩,Z1331,Z2254,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z693,Z4106,Z693,Z693⟩,Z1557,Z2408,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3776,(R u65 Z127 65),(R u65 Z127 65)⟩,Z928,Z1848,(R u120 Z2685 120)⟩,⟨⟨Z402,Z3940,Z402,Z402⟩,(R u85 Z1111 85),Z2042,(R u121 Z2981 121)⟩,⟨⟨Z543,Z4042,Z543,Z543⟩,Z1438,(R u37 Z2291 37),Z3333⟩,⟨⟨Z743,Z4128,Z743,Z743⟩,(R Z1604 u91 91),Z2437,Z3572⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,Z989,(R u37 Z1882 37),Z2771⟩,⟨⟨Z459,Z3958,Z459,Z459⟩,Z1190,Z2117,(R u128 Z3096 128)⟩,⟨⟨Z594,(R Z4062 u91 91),Z594,Z594⟩,(R u85 Z1488 85),Z2340,Z3413⟩,⟨⟨Z774,Z4152,Z774,Z774⟩,Z1723,Z2541,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,Z805,Z1761,Z2636⟩,⟨⟨(R Z270 u5 5),Z3895,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1039,(R u101 Z1932 101),Z2858⟩,⟨⟨Z491,Z3987,Z491,Z491⟩,Z1288,Z2205,(R u128 Z3240 128)⟩,⟨⟨Z647,Z4087,Z647,Z647⟩,Z1533,Z2378,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R u65 Z70 65),(R u65 Z70 65)⟩,Z898,Z1817,(R Z2669 u56 56)⟩,⟨⟨Z346,(R Z3924 u91 91),Z346,Z346⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨⟨Z515,Z4015,Z515,Z515⟩,Z1338,Z2258,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z698,Z4111,Z698,Z698⟩,Z1561,Z2415,Z3525⟩⟩,⟨⟨⟨Z139,Z3783,Z139,Z139⟩,Z933,Z1860,Z2689⟩,⟨⟨Z406,(R Z3945 u91 91),Z406,Z406⟩,(R u21 Z1131 21),(R u120 Z2049 120),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z556,Z4049,Z556,Z556⟩,(R Z1442 u91 91),(R u101 Z2311 101),Z3341⟩,⟨⟨Z749,Z4134,Z749,Z749⟩,(R (R Z1629 u28 28) u64 64),(R Z2457 u44 44),Z3589⟩⟩,⟨⟨⟨Z174,Z3860,Z174,Z174⟩,Z1001,(R u101 Z1891 101),(R u120 Z2791 120)⟩,⟨⟨Z465,(R Z3965 u91 91),Z465,Z465⟩,(R Z1205 u56 56),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z603,Z4066,Z603,Z603⟩,Z1500,Z2344,Z3422⟩,⟨⟨Z780,Z4158,Z780,Z780⟩,Z1729,(R (R Z2562 u49 49) u58 58),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z786,Z4167,Z786,Z786⟩,Z1749,Z2583⟩,⟨⟨Z179,Z3866,Z179,Z179⟩,(R Z1014 u28 28),(R u101 Z1898 101),Z2804⟩,⟨⟨Z473,Z3971,Z473,Z473⟩,Z1220,Z2158,Z3178⟩,⟨⟨Z612,Z4071,Z612,Z612⟩,Z1511,Z2356,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R u1 Z39 1),(R u1 Z39 1)⟩,Z826,Z1791,(R Z2645 u123 123)⟩,⟨⟨Z288,Z3906,Z288,Z288⟩,(R u21 Z1048 21),(R u101 Z1938 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z498,Z3995,Z498,Z498⟩,(R (R Z1314 u28 28) u58 58),(R Z2220 u123 123),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z656,Z4099,Z656,Z656⟩,Z1548,Z2385,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3757,(R u1 Z99 1),(R u1 Z99 1)⟩,Z920,(R Z1839 u44 44),(R u120 Z2678 120)⟩,⟨⟨Z372,Z3930,Z372,Z372⟩,(R u21 Z1080 21),Z2011,(R u121 Z2974 121)⟩,⟨⟨Z521,Z4033,Z521,Z521⟩,(R (R Z1362 u25 25) u28 28),Z2265,Z3322⟩,⟨⟨Z718,Z4118,Z718,Z718⟩,Z1578,Z2426,Z3550⟩⟩,⟨⟨⟨Z151,Z3813,Z151,Z151⟩,Z945,Z1869,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3950,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),(R u121 Z2093 121),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z576,(R Z4054 u91 91),Z576,Z576⟩,(R u21 Z1461 21),(R u101 Z2322 101),Z3380⟩,⟨⟨Z756,Z4141,Z756,Z756⟩,(R u37 (R u1 Z1666 1) 37),(R u128 Z2464 128),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,Z790,Z1753,Z2590⟩,⟨⟨Z183,Z3875,Z183,Z183⟩,Z1020,(R u37 Z1906 37),(R u120 Z2837 120)⟩,⟨⟨Z478,Z3975,Z478,Z478⟩,(R u120 Z1226 120),Z2166,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,Z1515,Z2366,Z3439⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z862 65) 85),Z1799,Z2655⟩,⟨⟨(R Z322 u5 5),Z3913,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u21 Z1057 21),(R u37 Z1962 37),(R u120 Z2908 120)⟩,⟨⟨Z502,Z4002,Z502,Z502⟩,Z1319,Z2251,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z671,Z4103,Z671,Z671⟩,Z1553,Z2390,Z3514⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,Z925,(R Z1844 u44 44),Z2682⟩,⟨⟨Z396,Z3937,Z396,Z396⟩,(R u85 Z1107 85),Z2026,(R u121 Z2978 121)⟩,⟨⟨Z538,Z4039,Z538,Z538⟩,Z1434,Z2275,Z3327⟩,⟨⟨Z723,Z4123,Z723,Z723⟩,(R Z1600 u91 91),Z2432,Z3568⟩⟩,⟨⟨⟨Z157,Z3820,Z157,Z157⟩,Z972,(R u37 Z1876 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z449 65),Z3954,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4058 u91 91),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1482 85),Z2332,Z3388⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,(R u101 (R u65 Z1703 65) 101),Z2483,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,Z1758,Z2594⟩,⟨⟨Z187,Z3880,Z187,Z187⟩,Z1029,(R u37 Z1910 37),Z2849⟩,⟨⟨Z486,Z3980,Z486,Z486⟩,(R u121 Z1271 121),Z2170,Z3209⟩,⟨⟨(R Z643 u5 5),Z4081,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1521,Z2373,Z3452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,Z1811,Z2662⟩,⟨⟨Z334,Z3918,Z334,Z334⟩,(R u85 Z1066 85),(R u101 Z1986 101),(R u121 Z2934 121)⟩,⟨⟨Z506,Z4011,Z506,Z506⟩,Z1335,Z2255,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z694,Z4107,Z694,Z694⟩,Z1558,Z2409,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3778,(R u65 Z128 65),(R u65 Z128 65)⟩,Z929,Z1851,(R u120 Z2686 120)⟩,⟨⟨Z403,Z3941,Z403,Z403⟩,Z1128,(R u120 Z2043 120),(R u121 Z2982 121)⟩,⟨⟨Z545,Z4045,Z545,Z545⟩,Z1439,(R (R Z2299 u41 41) u61 61),Z3334⟩,⟨⟨Z745,Z4130,Z745,Z745⟩,Z1606,Z2444,Z3574⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,Z990,(R u37 (R Z1888 u5 5) 37),(R Z2776 u56 56)⟩,⟨⟨Z460,Z3959,Z460,Z460⟩,Z1193,Z2135,(R u128 Z3097 128)⟩,⟨⟨Z597,(R Z4063 u91 91),Z597,Z597⟩,(R u85 Z1490 85),Z2341,Z3417⟩,⟨⟨Z775,Z4153,Z775,Z775⟩,Z1726,Z2553,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z807,Z1763,Z2639⟩,⟨⟨(R Z271 u5 5),Z3896,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1040,(R u101 Z1933 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z492,Z3988,Z492,Z492⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2207,(R Z3263 u123 123)⟩,⟨⟨Z648,Z4088,Z648,Z648⟩,Z1538,Z2379,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,Z1818,(R u120 Z2674 120)⟩,⟨⟨(R Z352 u69 69),Z3925,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1076,(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨⟨Z517,Z4016,Z517,Z517⟩,Z1339,Z2259,Z3317⟩,⟨⟨Z706,Z4112,Z706,Z706⟩,Z1562,Z2420,Z3539⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,Z934,Z1865,(R u120 Z2690 120)⟩,⟨⟨(R u1 Z408 1),Z3946,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1132 21),Z2050,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R Z559 u91 91),(R Z4050 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1443 u91 91),(R u101 Z2313 101),Z3372⟩,⟨⟨Z751,Z4136,Z751,Z751⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3596⟩⟩,⟨⟨⟨Z175,Z3861,Z175,Z175⟩,Z1008,(R u101 Z1892 101),(R u120 Z2792 120)⟩,⟨⟨Z469,Z3966,Z469,Z469⟩,(R Z1206 u56 56),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z605,Z4067,Z605,Z605⟩,Z1501,Z2345,Z3424⟩,⟨⟨Z781,Z4160,Z781,Z781⟩,Z1732,(R (R Z2563 u49 49) u58 58),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R u1 Z10 1),(R u1 Z10 1)⟩,Z787,Z1750,Z2586⟩,⟨⟨Z180,Z3868,Z180,Z180⟩,(R Z1015 u28 28),(R u101 Z1901 101),(R Z2827 u56 56)⟩,⟨⟨Z474,Z3972,Z474,Z474⟩,(R u120 Z1221 120),Z2161,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z613,Z4072,Z613,Z613⟩,Z1512,Z2361,Z3434⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R u1 Z43 1),(R u1 Z43 1)⟩,Z827,Z1796,Z2647⟩,⟨⟨Z290,Z3907,Z290,Z290⟩,(R u21 Z1049 21),(R u101 Z1939 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z499,Z3996,Z499,Z499⟩,Z1315,(R Z2221 u123 123),(R u128 Z3297 128)⟩,⟨⟨Z660,Z4100,Z660,Z660⟩,Z1549,Z2386,Z3509⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,Z922,(R Z1840 u44 44),(R u120 Z2679 120)⟩,⟨⟨Z374,Z3931,Z374,Z374⟩,(R u21 Z1085 21),Z2016,(R u121 Z2975 121)⟩,⟨⟨Z522,(R Z4034 u91 91),Z522,Z522⟩,Z1431,Z2269,Z3323⟩,⟨⟨Z719,Z4119,Z719,Z719⟩,Z1579,Z2427,Z3563⟩⟩,⟨⟨⟨Z152,Z3816,Z152,Z152⟩,Z962,Z1870,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z440 65),Z3951,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1158 85),(R u121 Z2096 121),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z586 u28 28),(R Z4055 u91 91),(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1470 u25 25) u61 61),Z2325,Z3382⟩,⟨⟨Z762,Z4142,Z762,Z762⟩,(R u37 (R u1 Z1672 1) 37),(R u128 Z2469 128),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,Z793,Z1754,Z2591⟩,⟨⟨Z184,Z3876,Z184,Z184⟩,Z1021,(R u37 Z1907 37),(R u120 Z2838 120)⟩,⟨⟨Z479,Z3976,Z479,Z479⟩,(R u120 Z1227 120),Z2167,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z617,Z4077,Z617,Z617⟩,Z1516,Z2367,Z3446⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z868 65) 85),Z1800,Z2656⟩,⟨⟨(R Z323 u5 5),Z3915,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R u121 Z2931 121)⟩,⟨⟨Z503,Z4003,Z503,Z503⟩,Z1325,Z2252,(R u128 Z3302 128)⟩,⟨⟨Z678,Z4104,Z678,Z678⟩,Z1554,Z2391,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1845,Z2683⟩,⟨⟨Z400,Z3938,Z400,Z400⟩,(R u85 Z1108 85),Z2029,(R u121 Z2979 121)⟩,⟨⟨Z539,Z4040,Z539,Z539⟩,Z1435,Z2276,Z3328⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,(R Z1601 u91 91),Z2433,Z3569⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,(R Z983 u91 91),(R u37 Z1879 37),Z2753⟩,⟨⟨(R u65 Z450 65),Z3955,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,(R u121 Z2109 121),(R u128 Z3090 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4059 u91 91),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u85 Z1484 85),Z2333,Z3399⟩,⟨⟨Z772,Z4149,Z772,Z772⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,Z797,Z1759,(R Z2617 u49 49)⟩,⟨⟨Z188,Z3881,Z188,Z188⟩,Z1037,(R u37 Z1911 37),Z2850⟩,⟨⟨Z488,(R Z3985 u91 91),Z488,Z488⟩,(R u121 Z1280 121),(R (R Z2192 u41 41) u44 44),Z3211⟩,⟨⟨(R Z644 u5 5),Z4082,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1525,Z2374,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,Z1813,Z2663⟩,⟨⟨Z335,Z3919,Z335,Z335⟩,(R u85 Z1068 85),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨⟨Z512,Z4012,Z512,Z512⟩,Z1336,Z2256,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z695,Z4108,Z695,Z695⟩,Z1559,Z2413,Z3522⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3780,(R u65 Z129 65),(R u65 Z129 65)⟩,Z930,Z1856,Z2687⟩,⟨⟨Z404,Z3942,Z404,Z404⟩,Z1129,(R u120 Z2047 120),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z547,Z4047,Z547,Z547⟩,Z1440,(R u101 Z2304 101),Z3337⟩,⟨⟨Z747,Z4131,Z747,Z747⟩,Z1620,Z2450,Z3578⟩⟩,⟨⟨⟨Z172,Z3858,Z172,Z172⟩,Z992,(R u101 Z1889 101),(R Z2777 u56 56)⟩,⟨⟨Z462,Z3960,Z462,Z462⟩,Z1196,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3102 u123 123)⟩,⟨⟨Z598,(R Z4064 u91 91),Z598,Z598⟩,(R u85 Z1493 85),Z2342,Z3418⟩,⟨⟨Z776,Z4156,Z776,Z776⟩,Z1727,Z2554,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,Z808,Z1765,(R Z2641 u123 123)⟩,⟨⟨(R Z272 u5 5),Z3897,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1041,(R u101 Z1934 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z495,Z3991,Z495,Z495⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2214,(R u128 Z3291 128)⟩,⟨⟨Z650,Z4090,Z650,Z650⟩,Z1543,Z2381,Z3467⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,Z901,Z1825,Z2675⟩,⟨⟨Z353,Z3927,Z353,Z353⟩,(R u21 Z1077 21),(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨⟨Z518,Z4017,Z518,Z518⟩,Z1340,Z2260,Z3318⟩,⟨⟨Z707,Z4113,Z707,Z707⟩,Z1563,Z2421,Z3545⟩⟩,⟨⟨⟨Z146,Z3800,Z146,Z146⟩,Z936,Z1866,(R u120 Z2691 120)⟩,⟨⟨(R u1 Z411 1),Z3947,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1140 21),(R u120 Z2053 120),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R Z562 u91 91),(R Z4051 u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,(R Z1445 u91 91),(R u101 Z2316 101),Z3373⟩,⟨⟨Z753,Z4138,Z753,Z753⟩,(R (R Z1632 u28 28) u64 64),(R Z2459 u64 64),Z3598⟩⟩,⟨⟨⟨Z176,Z3862,Z176,Z176⟩,(R Z1010 u28 28),(R u101 Z1894 101),(R u120 Z2795 120)⟩,⟨⟨Z470,Z3967,Z470,Z470⟩,(R u120 Z1215 120),(R (R Z2143 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z608,Z4068,Z608,Z608⟩,Z1504,Z2346,Z3427⟩,⟨⟨Z783,Z4161,Z783,Z783⟩,Z1734,(R (R Z2565 u49 49) u58 58),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z788,Z1751,Z2588⟩,⟨⟨Z181,Z3873,Z181,Z181⟩,Z1016,(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56)⟩,⟨⟨Z475,Z3973,Z475,Z475⟩,Z1222,Z2164,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z614,Z4073,Z614,Z614⟩,Z1513,Z2362,Z3436⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z836 1) 21),Z1797,Z2649⟩,⟨⟨Z293,Z3909,Z293,Z293⟩,(R u21 Z1050 21),(R u37 Z1960 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z500,Z3998,Z500,Z500⟩,Z1316,(R Z2222 u123 123),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R Z669 u69 69),Z4101,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1550,Z2387,Z3510⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,Z923,(R Z1842 u44 44),(R u120 Z2680 120)⟩,⟨⟨Z375,Z3932,Z375,Z375⟩,(R u85 Z1103 85),Z2020,(R u121 Z2976 121)⟩,⟨⟨Z524,Z4035,Z524,Z524⟩,Z1432,Z2271,Z3325⟩,⟨⟨Z720,Z4121,Z720,Z720⟩,Z1595,Z2428,Z3564⟩⟩,⟨⟨⟨Z155,Z3817,Z155,Z155⟩,Z968,(R u37 Z1874 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3952,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),(R u121 Z2100 121),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4056 u91 91),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1475 85),Z2329,Z3384⟩,⟨⟨Z763,Z4145,Z763,Z763⟩,(R u101 (R u65 Z1692 65) 101),Z2472,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,Z794,Z1755,Z2592⟩,⟨⟨Z185,Z3878,Z185,Z185⟩,Z1023,(R u37 Z1908 37),(R u120 Z2839 120)⟩,⟨⟨Z480,Z3978,Z480,Z480⟩,(R u120 Z1228 120),Z2168,(R u128 Z3187 128)⟩,⟨⟨(R Z639 u5 5),Z4078,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1519,Z2368,Z3447⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z873 65) 85),Z1801,Z2657⟩,⟨⟨(R Z326 u5 5),Z3916,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1060 85),(R u37 Z1974 37),(R u121 Z2932 121)⟩,⟨⟨Z504,Z4004,Z504,Z504⟩,Z1328,Z2253,(R u128 Z3303 128)⟩,⟨⟨Z688,Z4105,Z688,Z688⟩,Z1556,Z2392,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,Z1846,(R u120 Z2684 120)⟩,⟨⟨Z401,Z3939,Z401,Z401⟩,(R u85 Z1109 85),(R Z2034 u56 56),(R u121 Z2980 121)⟩,⟨⟨Z542,Z4041,Z542,Z542⟩,Z1436,(R u37 Z2278 37),Z3331⟩,⟨⟨Z740,Z4126,Z740,Z740⟩,(R Z1602 u91 91),Z2435,Z3570⟩⟩,⟨⟨⟨Z159,Z3825,Z159,Z159⟩,(R Z988 u91 91),(R u37 Z1880 37),Z2770⟩,⟨⟨Z455,Z3956,Z455,Z455⟩,Z1187,Z2112,(R u128 Z3091 128)⟩,⟨⟨Z593,(R Z4060 u91 91),Z593,Z593⟩,(R u85 Z1487 85),Z2335,Z3412⟩,⟨⟨Z773,Z4151,Z773,Z773⟩,Z1712,Z2537,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,Z1760,Z2630⟩,⟨⟨Z191,Z3886,Z191,Z191⟩,Z1038,(R u37 Z1913 37),Z2851⟩,⟨⟨Z489,(R Z3986 u91 91),Z489,Z489⟩,(R Z1282 u91 91),Z2198,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z645,Z4084,Z645,Z645⟩,Z1532,Z2376,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,Z896,Z1814,Z2667⟩,⟨⟨Z343,Z3921,Z343,Z343⟩,(R u85 Z1069 85),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨⟨Z513,Z4014,Z513,Z513⟩,Z1337,Z2257,(R u128 Z3309 128)⟩,⟨⟨Z697,Z4109,Z697,Z697⟩,Z1560,Z2414,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3782,(R u65 Z130 65),(R u65 Z130 65)⟩,Z932,Z1857,Z2688⟩,⟨⟨Z405,Z3944,Z405,Z405⟩,(R u21 Z1130 21),Z2048,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z551,Z4048,Z551,Z551⟩,(R Z1441 u91 91),(R u101 Z2310 101),Z3339⟩,⟨⟨Z748,Z4132,Z748,Z748⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3579⟩⟩,⟨⟨⟨Z173,Z3859,Z173,Z173⟩,Z996,(R u101 Z1890 101),(R u120 Z2790 120)⟩,⟨⟨Z463,Z3964,Z463,Z463⟩,Z1199,(R (R Z2139 u41 41) u44 44),(R u121 Z3137 121)⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,Z1496,Z2343,Z3420⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,Z1728,Z2560,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,Z814,Z1772,(R Z2642 u123 123)⟩,⟨⟨Z284,(R Z3902 u91 91),Z284,Z284⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z496,Z3992,Z496,Z496⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2217 u123 123),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z651,Z4097,Z651,Z651⟩,Z1544,Z2382,Z3496⟩⟩,⟨⟨⟨Z88,Z3755,Z88,Z88⟩,Z903,Z1830,Z2676⟩,⟨⟨Z365,Z3928,Z365,Z365⟩,(R u21 Z1078 21),(R u101 Z1999 101),(R u121 Z2944 121)⟩,⟨⟨Z519,(R Z4018 u91 91),Z519,Z519⟩,Z1358,Z2263,Z3319⟩,⟨⟨Z713,Z4116,Z713,Z713⟩,Z1571,Z2424,Z3546⟩⟩,⟨⟨⟨Z149,Z3810,Z149,Z149⟩,Z941,Z1867,(R u120 Z2692 120)⟩,⟨⟨(R u1 Z417 1),Z3948,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1145 21),(R u120 Z2054 120),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R Z564 u91 91),(R Z4052 u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,(R u21 Z1449 21),(R u101 Z2317 101),Z3375⟩,⟨⟨Z754,Z4139,Z754,Z754⟩,(R u128 Z1645 128),(R (R Z2460 u44 44) u64 64),Z3599⟩⟩,⟨⟨⟨Z177,Z3863,Z177,Z177⟩,(R Z1011 u28 28),(R u101 Z1895 101),Z2797⟩,⟨⟨Z471,Z3969,Z471,Z471⟩,Z1216,Z2152,Z3155⟩,⟨⟨Z610,Z4069,Z610,Z610⟩,Z1507,Z2348,Z3428⟩,⟨⟨Z784,Z4165,Z784,Z784⟩,Z1735,(R Z2567 u58 58),Z3641⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
