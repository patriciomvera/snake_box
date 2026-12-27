import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (lf 22542538801160) (lf 12027664488512367419398) (lf 141302345490593)) (node (node (lf 110510650499205) (lf 117657945423896) (lf 110510650499205) (lf 110510650499205)) (lf 62125695672361) (lf 13758931085) (lf 1049465172316979368)) (node (node (lf 14295408773) (lf 139652204838996) (lf 14295408773) (lf 14295408773)) (lf 12819292327) (lf 1728595) (lf 9445818464106941382832)) (node (lf 12953329817) (lf 11732696719620923899950) (lf 8255152219) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3227987) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 1035945575462789254) (lf 15436906723)) (node (node (lf 13758734477) (lf 1966192) (lf 13758734477) (lf 13758734477)) (lf 132503030849681) (lf 14027448519) (lf 130307430383788)) (node (lf 118207768879251) (lf 105565331554456) (lf 50583239802948) (lf 2056315)) (node (lf 55528088969221) (lf 35738289143840) (lf 6510321755) (lf 3326231))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 119310502125705) (lf 1044961022799544484)) (node (node (lf 97317584773257) (lf 117659824472116) (lf 97317584773257) (lf 97317584773257)) (lf 3959857203) (lf 53331750395977) (lf 132507192058031)) (node (lf 10805780629) (lf 16845889723) (lf 52232641470487) (lf 8188035132)) (node (lf 1026915284316102788) (lf 46734143692805) (lf 53332690034775) (lf 3211559))) (node (node (node (lf 22541666164741) (lf 98965710602256) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 1794253) (lf 1071984270166999238)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 4026966066) (lf 123709085573265) (lf 62129789829168)) (node (lf 14832279693) (lf 12953559221) (lf 119311441764505) (lf 1153061709118554302)) (node (lf 100616656707719) (lf 125907840311429) (lf 140202699579599) (lf 3227955)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (lf 11879653543) (lf 118211393167559) (lf 141302345441489)) (node (node (lf 110512261177481) (lf 131951596797976) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446953) (lf 8707854109071898083468) (lf 7584194661)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 6107619411) (lf 1007667)) (node (lf 15101075617) (lf 106115691372719) (lf 14967087323) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3342685) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 40136939708425) (lf 55531981545509)) (node (node (lf 113809185431687) (lf 105564391079976) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 14966972615) (lf 62129856897071)) (node (lf 118209782145171) (lf 1531963) (lf 121510599237843) (lf 8523833435)) (node (lf 10773348923201055662084) (lf 17248559295) (lf 6510321741) (lf 3326235))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 119311039013001) (lf 61029808365639)) (node (node (lf 7674638256168252850316) (lf 105565330604086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959840787) (lf 53331750395921) (lf 140203773452463)) (node (lf 7969714099905612644488) (lf 1548349) (lf 51682885648406) (lf 69827243532351)) (node (lf 56628003282983) (lf 55531042021381) (lf 69825498701903) (lf 3326247))) (node (node (node (lf 40133852274697) (lf 117657408552976) (lf 40133852274697) (lf 40133852274697)) (lf 12819226767) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 10268876947) (lf 139650862661696) (lf 10268876947) (lf 10268876947)) (lf 12685058213) (lf 114912724066449) (lf 62129655382064)) (node (lf 990895282853200012) (lf 1564735) (lf 123709622493385) (lf 141304358904033)) (node (lf 127005875364007) (lf 1026937276696404100) (lf 53332690051153) (lf 3244349)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (lf 15637749897) (lf 118210990497927) (lf 9445746397716005191840)) (node (node (lf 7379454317793767399556) (lf 1490998) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 91882494649641645491191848) (lf 7449747535) (lf 7315693645)) (node (node (lf 47830433718279) (lf 131956428636256) (lf 47830433718279) (lf 47830433718279)) (lf 12953510057) (lf 14430150867) (lf 67076786634802)) (node (lf 123708011454609) (lf 140200551833775) (lf 14967070931) (lf 3326217))) (node (node (node (lf 1105927) (lf 3293535) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 360328107062231048) (lf 55531914428452)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 14966972559) (lf 69826438291535)) (node (lf 963870385950048390) (lf 4228341811) (lf 121510599237781) (lf 17114816699)) (node (lf 99517145063557) (lf 17248559281) (lf 15101305051) (lf 3293473))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 8560262138234951729288) (lf 60480052543558)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 62128917192721) (lf 1080995317645164718)) (node (lf 155037179789339) (lf 35738221977645) (lf 119311441649815) (lf 69827176415294)) (node (lf 30239724199943) (lf 117111747322053) (lf 12913288357932669026382) (lf 3260715))) (node (node (node (lf 79791760605864921497911300) (lf 131951059927056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 7315497029) (lf 132506789404873)) (node (node (lf 117110136283283) (lf 125357748158536) (lf 117110136283283) (lf 117110136283283)) (lf 34638307680295) (lf 132506252353737) (lf 141303419347153)) (node (lf 35736342700049) (lf 69823350956087) (lf 1008925627905638600) (lf 141304291786976)) (node (lf 1035923583082487942) (lf 56630151028807) (lf 53332622934096) (lf 3211583)))) (node (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 127007486173319) (lf 1859683)) (node (node (lf 95117487743109) (lf 1753174) (lf 95117487743109) (lf 95117487743109)) (lf 97318524493969) (lf 7449862223) (lf 132507057823917)) (node (node (lf 10256632912558071889926) (lf 139653278580836) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12953493657) (lf 14430134419) (lf 1859795)) (node (lf 24741763391493) (lf 35738356260897) (lf 16846119067) (lf 3162391))) (node (node (node (lf 2617434119) (lf 3195235) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 114912455614661) (lf 128108474179749)) (node (node (lf 2951695242168969052172) (lf 100067638165556) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 8855301943827497287824) (lf 53331750412361) (lf 13503584177088541343790)) (node (lf 1677901832) (lf 12819341499) (lf 990909030104334484) (lf 8255152189)) (node (lf 125906229502117) (lf 46734412161093) (lf 15101305037) (lf 3227941))) (node (node (node (lf 40133852209159) (lf 3219847) (lf 40133852209159) (lf 40133852209159)) (lf 4058562945784431820814) (lf 745549) (lf 131407277777095)) (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (lf 837769598330101906) (lf 123709085573321) (lf 62129856946257)) (node (lf 119859250946194) (lf 11658630518499585720364) (lf 999917878962077846) (lf 140204578824415)) (node (lf 10847144907794660253702) (lf 117111478853765) (lf 123710025162959) (lf 3211569))) (node (node (node (lf 110511187370119) (lf 100065759117336) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446959) (lf 15906513101) (lf 132506789388457)) (node (node (lf 99516071190661) (lf 117661971955796) (lf 99516071190661) (lf 99516071190661)) (lf 34088551858214) (lf 8855446076609906966728) (lf 9445818464107210014928)) (node (lf 1297071879269580816) (lf 11732417495893935570990) (lf 1008925627771322520) (lf 3162371)) (node (lf 22542605918217) (lf 56629748359175) (lf 141302345490653) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (lf 26391030841352) (lf 12027736546106405347334) (lf 123709890961617)) (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605713) (lf 15906611405) (lf 1080992019110232232)) (node (node (lf 14295670933) (lf 123159664394326) (lf 14295670933) (lf 14295670933)) (lf 12819292311) (lf 5839167571) (lf 9445818463007429755056)) (node (lf 15100813465) (lf 11732696719070832541742) (lf 6241869851) (lf 3260675))) (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (lf 12483674284) (lf 1035945575865442438) (lf 1876069)) (node (node (lf 918828891648401540) (lf 2080894) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766697) (lf 14966989007) (lf 1957999)) (node (lf 100615582834823) (lf 100067639099544) (lf 6174711890) (lf 1040507)) (node (lf 55528894341157) (lf 35738289045536) (lf 6241869909) (lf 3162395))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 128106595147913) (lf 1062975421309026468)) (node (node (lf 6493974569610265067656) (lf 123157382692916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3557187603) (lf 62127843418185) (lf 140203907735759)) (node (lf 14563877013) (lf 12550824091) (lf 47834326425623) (lf 7248511036)) (node (lf 1368103) (lf 55530236715013) (lf 69825498701915) (lf 3227943))) (node (node (node (lf 40133852209157) (lf 100065222246416) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 1794255) (lf 1071984270166999206)) (node (node (lf 12013756563) (lf 125357211287616) (lf 12013756563) (lf 12013756563)) (lf 3557179428) (lf 132505178595473) (lf 508967238280806448)) (node (lf 846764701211852940) (lf 12953559213) (lf 123709622509769) (lf 1153061709118423230)) (node (lf 127005875314855) (lf 125908377182341) (lf 1008928926708973774) (lf 3309875)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (lf 11342766217) (lf 127007486189767) (lf 123709622460577)) (node (node (lf 110512261243017) (lf 139648178307096) (lf 110512261243017) (lf 110512261243017)) (lf 62125695639569) (lf 1695823) (lf 7584194637)) (node (node (lf 30238247673875) (lf 139652339056726) (lf 30238247673875) (lf 30238247673875)) (lf 12953510069) (lf 5839151123) (lf 811091)) (node (lf 106113677861009) (lf 140200686117047) (lf 14832853203) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3162463) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 44535120453641) (lf 59930162274341)) (node (node (lf 113811198713999) (lf 109962437656616) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607917) (lf 16040714439) (lf 69826572574799)) (node (lf 118209782145159) (lf 4228358203) (lf 119311307530389) (lf 8523833403)) (node (lf 10773348927599370608644) (lf 141300197744801) (lf 6241820749) (lf 3178785))) (node (node (node (lf 13355835527) (lf 3162479) (lf 13355835527) (lf 13355835527)) (lf 3288719375) (lf 8560262142083443769540) (lf 61029808365607)) (node (node (lf 7674638256168252850312) (lf 109963377180726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11289668611578937106450) (lf 62128917192777) (lf 131407143362735)) (node (lf 1269787) (lf 35738222026805) (lf 47834259308566) (lf 69826438225983)) (node (lf 30239321546759) (lf 11953868503918762827780) (lf 69825364451415) (lf 3162411))) (node (node (node (lf 40134926016521) (lf 123154966773776) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 6241787981) (lf 132506789404901)) (node (node (lf 117108257235091) (lf 116561655005256) (lf 117108257235091) (lf 117108257235091)) (lf 12148056213) (lf 132506252353741) (lf 141303419363565)) (node (lf 990895282450497676) (lf 35738356244535) (lf 123709622493337) (lf 141304358904001)) (node (lf 127005338427527) (lf 1026937276964839556) (lf 53332690051105) (lf 3277117)))) (node (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 127007083520135) (lf 9445746397716005126304)) (node (node (lf 1207006484530069517) (lf 1572928) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 91882494582086001678942224) (lf 6375989319) (lf 7315693613)) (node (node (lf 47832447000599) (lf 139653010145376) (lf 47832447000599) (lf 47832447000599)) (lf 12953510041) (lf 14698586323) (lf 2056419)) (node (lf 1008911880453030032) (lf 864796144299327662) (lf 16846151899) (lf 3195149))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 40136872591368) (lf 59380406452260)) (node (node (lf 26940249612297) (lf 126455112319016) (lf 26940249612297) (lf 26940249612297)) (lf 132503030800529) (lf 16040714383) (lf 69826438291503)) (node (lf 1253401) (lf 4228341787) (lf 990910679573217476) (lf 16846119099)) (node (lf 125906229469349) (lf 17248559265) (lf 14832853205) (lf 3326241))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 8560262142083443769480) (lf 60480052543526)) (node (node (lf 3422740499) (lf 125356540198966) (lf 3422740499) (lf 3422740499)) (lf 12550856883) (lf 101553310987325458780586000) (lf 1144046262788145326)) (node (lf 12550627475) (lf 4362575925) (lf 999917878962176198) (lf 69826371108926)) (node (lf 56628540203047) (lf 125907840344261) (lf 12913288357382577635406) (lf 3309867))) (node (node (node (lf 84122371432583) (lf 139647641436176) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622121) (lf 7315628109) (lf 132506789404841)) (node (node (lf 10268876933) (lf 126457259802696) (lf 10268876933) (lf 10268876933)) (lf 34638307680279) (lf 123709085524113) (lf 132507057660081)) (node (lf 53328528744465) (lf 69823350956079) (lf 1008925627905638552) (lf 141304291786944)) (node (lf 1035927981531652230) (lf 43435608825863) (lf 53332622934048) (lf 3277119)))) (node (node (node (node (lf 306264566675865605) (lf 3260753) (lf 306264566675865605) (lf 306264566675865605)) (lf 163831125229612) (lf 127008023044231) (lf 6913040483)) (node (node (lf 11611021453) (lf 1835104) (lf 11611021453) (lf 11611021453)) (lf 132503030849705) (lf 6375989263) (lf 132507057627309)) (node (node (lf 10256777027746147745798) (lf 131956831289446) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12148088985) (lf 14698569875) (lf 1859763)) (node (lf 55528357437477) (lf 35738356162593) (lf 9224371956933029675162) (lf 3211543))) (node (node (node (lf 4764917767) (lf 3228003) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 88520417992841) (lf 105565196386356) (lf 88520417992841) (lf 88520417992841)) (lf 8855301943827363070096) (lf 62127843434569) (lf 13503584176538181550126)) (node (lf 17593863946248) (lf 12685107355) (lf 990910679573102740) (lf 7315628093)) (node (lf 125905692565637) (lf 55530505183301) (lf 14832804045) (lf 3309861))) (node (node (node (lf 40134925950983) (lf 83572547584016) (lf 40134925950983) (lf 40134925950983)) (lf 11879702695) (lf 745551) (lf 131407277777063)) (node (node (lf 12013707411) (lf 109964048269376) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 132505178595529) (lf 62129856946225)) (node (lf 10403094669) (lf 12953559227) (lf 999917328870719638) (lf 140204578824383)) (node (lf 10847144912193109417990) (lf 125907571875973) (lf 140202833862871) (lf 3244337))) (node (node (node (lf 110512261111943) (lf 105563317338136) (lf 110512261111943) (lf 110512261111943)) (lf 62125695688721) (lf 14027432077) (lf 128108474212521)) (node (node (lf 117108257235077) (lf 123159530176596) (lf 117108257235077) (lf 117108257235077)) (lf 34088551858198) (lf 8855378520966094717072) (lf 9445818464107210014896)) (node (lf 1297089471455625232) (lf 96114251527134608856891438) (lf 1794139) (lf 3187075)) (node (lf 26940786663433) (lf 56630687948871) (lf 141302345490649) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (lf 26391030824968) (lf 12027736550504451858438) (lf 141302345474265)) (node (node (lf 110512261111941) (lf 125354526933016) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446957) (lf 14832738445) (lf 1080992018976014504)) (node (node (lf 117110136283269) (lf 125358687682646) (lf 117110136283269) (lf 117110136283269)) (lf 12282290327) (lf 6107603027) (lf 1007715)) (node (lf 12953329809) (lf 106115691405495) (lf 6376087635) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 1646665) (lf 59930162520133)) (node (node (lf 1216014783430647814) (lf 98967321215016) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 97318390276241) (lf 16040730831) (lf 69826572574823)) (node (lf 118207768879239) (lf 105565331456152) (lf 5704925252) (lf 1007707)) (node (lf 55528894275589) (lf 35738154827808) (lf 53332555767885) (lf 3277083))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 119311039013061) (lf 1062977070777794724)) (node (node (lf 7674566190327676371080) (lf 131953475846196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959873587) (lf 44535388905489) (lf 140203907735727)) (node (lf 14563942553) (lf 16845856923) (lf 52232641372183) (lf 2089087)) (node (lf 30239724216359) (lf 55531042086981) (lf 53332690001999) (lf 3260711))) (node (node (node (lf 40134925950981) (lf 105562780467216) (lf 40134925950981) (lf 40134925950981)) (lf 11745419407) (lf 14631420108) (lf 1044962122311188646)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 4026966052) (lf 123709085556937) (lf 508967238280806448)) (node (lf 990879889287708812) (lf 12685058221) (lf 123709622509721) (lf 1153061708313116862)) (node (lf 127004935774343) (lf 954875284611965060) (lf 1144037465621479630) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (lf 11879653541) (lf 113812943986823) (lf 9445746397716005191888)) (node (node (lf 7379454317793297612932) (lf 1376296) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62126769446929) (lf 5436465223) (lf 7584194605)) (node (node (lf 47830433718291) (lf 125359358771296) (lf 47830433718291) (lf 47830433718291)) (lf 12282405033) (lf 6107586579) (lf 811059)) (node (lf 123705863905425) (lf 140200686117039) (lf 16846135515) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 44535120437257) (lf 59380406698052)) (node (node (lf 113261375783055) (lf 116559507521576) (lf 113261375783055) (lf 113261375783055)) (lf 132503030833297) (lf 13893165199) (lf 69826572574767)) (node (lf 819738705199775878) (lf 4094124083) (lf 121510330785941) (lf 8255135803)) (node (lf 99517413531813) (lf 17248559293) (lf 12839366271999406669900) (lf 3211553))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 7674638256168252833928) (lf 116560447045686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 53331750363153) (lf 140203773255855)) (node (lf 155035032051730) (lf 4362575931) (lf 51682885550102) (lf 69827176546398)) (node (lf 56628540153895) (lf 11953940561512800755716) (lf 69825364418639) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 125353990062096) (lf 40134926082057) (lf 40134926082057)) (lf 16040452239) (lf 7315529805) (lf 128108608659657)) (node (node (lf 12147925139) (lf 117661166649416) (lf 12147925139) (lf 12147925139)) (lf 846776247694688404) (lf 123709085556881) (lf 132507192107217)) (node (lf 990895282853150860) (lf 69823350956091) (lf 119311307448473) (lf 141304358772929)) (node (lf 127005875298439) (lf 1630279) (lf 53332689952801) (lf 3326269)))) (node (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 127008023109831) (lf 9445746397715736690848)) (node (node (lf 1207006484530044932) (lf 1638472) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 91882494649641645491191824) (lf 7449731143) (lf 13429734148748914294828)) (node (node (lf 47832446984211) (lf 126459138850916) (lf 47832446984211) (lf 47832446984211)) (lf 12282306713) (lf 14295916691) (lf 2056403)) (node (lf 1351717) (lf 1581121) (lf 14967070875) (lf 3293453))) (node (node (node (lf 2617319431) (lf 3342687) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 43985364631560) (lf 130307497681061)) (node (node (lf 44533509529617) (lf 131952670539816) (lf 44533509529617) (lf 44533509529617)) (lf 132504104607889) (lf 8781650092566125265038) (lf 69826438094895)) (node (lf 18143619768329) (lf 8254906427) (lf 990910679573217428) (lf 139654822838458)) (node (lf 125905424130181) (lf 9445602264933595480224) (lf 123709890928845) (lf 3178789))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 4228243471) (lf 8560262142083443753096) (lf 56631426072614)) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 101553901283135817486237712) (lf 1144045712428351662)) (node (lf 14698111123) (lf 4362575917) (lf 999917878962176150) (lf 141304358887647)) (node (lf 56628540137479) (lf 112713432342661) (lf 123710025195735) (lf 3326251))) (node (node (node (lf 92918464454791) (lf 1245208) (lf 92918464454791) (lf 92918464454791)) (lf 26941189333009) (lf 14027432133) (lf 128108608430249)) (node (node (lf 12147957909) (lf 131954818023496) (lf 12147957909) (lf 12147957909)) (lf 30239992635415) (lf 132505178546321) (lf 141303419314385)) (node (lf 53330676293657) (lf 69823216705591) (lf 977398781112287384) (lf 141304291655872)) (node (lf 1384489) (lf 56630687899719) (lf 53332622835744) (lf 3309887)))) (node (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 963883583378350214) (lf 194620404039779)) (node (node (lf 13758505101) (lf 1867876) (lf 13758505101) (lf 13758505101)) (lf 106114751783057) (lf 7449731087) (lf 130307497500845)) (node (node (lf 10256777044238822162438) (lf 139653412798566) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12953395353) (lf 981902380739747986) (lf 1728691)) (node (lf 29139809902597) (lf 35738221944865) (lf 1810525) (lf 3227927))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 119311039013063) (lf 1062977070778040516)) (node (node (lf 114909770817679) (lf 109963242962996) (lf 114909770817679) (lf 114909770817679)) (lf 1466419) (lf 62128917192783) (lf 140203907735783)) (node (lf 2147688456) (lf 16845873339) (lf 1761367) (lf 8188166236)) (node (lf 125906229436549) (lf 42336097181701) (lf 1008927827197329612) (lf 3326245))) (node (node (node (lf 13745036271621) (lf 1179664) (lf 13745036271621) (lf 13745036271621)) (lf 12819243183) (lf 181425459019852) (lf 128108608413863)) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (lf 33538661834789) (lf 114912858284177) (lf 62129722499121)) (node (lf 12684894349) (lf 12685107381) (lf 123709622509781) (lf 140203773386943)) (node (lf 100617059377319) (lf 125908377247941) (lf 140202833862863) (lf 3309873))) (node (node (node (lf 84122371432581) (lf 109961363914776) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605737) (lf 14832738501) (lf 132506789159081)) (node (node (lf 117110136316053) (lf 126458065109076) (lf 117110136316053) (lf 117110136316053)) (lf 30239925518358) (lf 8855446076609906933904) (lf 8892402629997261095088)) (node (lf 1297089473536073744) (lf 11732696719620923932726) (lf 6376104027) (lf 3195139)) (node (lf 26940786647049) (lf 56630151012359) (lf 123710025179297) (lf 3195205))))) (node (node (node (node (node (lf 141838207991812) (lf 3227975) (lf 141838207991812) (lf 141838207991812)) (lf 11342766245) (lf 12027736550504854511622) (lf 141302345474257)) (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 35737416572945) (lf 15906480269) (lf 1941613)) (node (node (lf 7822230218758660702340) (lf 126458199326806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015642742935) (lf 5704933395) (lf 1007699)) (node (lf 15100813457) (lf 140200686117051) (lf 4501428942933745877018) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3293533) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 44535120453701) (lf 59930162520101)) (node (node (lf 96216999387271) (lf 100066832859176) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833321) (lf 14027448463) (lf 62129856897103)) (node (lf 118209782161559) (lf 105565197238424) (lf 6174711876) (lf 1007675)) (node (lf 10773132750418941878276) (lf 12953575585) (lf 6510321749) (lf 3293467))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (lf 3288719399) (lf 119310502109321) (lf 1892455)) (node (node (lf 7674638247921714299016) (lf 139650057355316) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 62128917192781) (lf 140203773452495)) (node (lf 14563877001) (lf 9224227824150620029082) (lf 51682885648454) (lf 69827243663423)) (node (lf 25841275035655) (lf 46734412128261) (lf 69825498701911) (lf 3309863))) (node (node (node (lf 22541666230281) (lf 109960827043856) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170917) (lf 132505178579145) (lf 62129789599792)) (node (lf 990895282853200020) (lf 864795044787683500) (lf 119311441666201) (lf 1148555359906676926)) (node (lf 100617059360903) (lf 1026932878649892996) (lf 1843297) (lf 3195197)))) (node (node (node (node (lf 9798992004) (lf 3195211) (lf 9798992004) (lf 9798992004)) (lf 97318121808009) (lf 127008023060679) (lf 8302034753247350751392)) (node (node (lf 7379454317793767399558) (lf 1474612) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 91880723694654925561987088) (lf 6376005711) (lf 62129722466349)) (node (node (lf 30238247673863) (lf 126458870415456) (lf 30238247673863) (lf 30238247673863)) (lf 12282405017) (lf 12470404365078758055954) (lf 679987)) (node (lf 123708011454617) (lf 140200551866551) (lf 14832853147) (lf 3293449))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 43985364631620) (lf 59380406698020)) (node (node (lf 113261375774854) (lf 117659019165736) (lf 113261375774854) (lf 113261375774854)) (lf 106114751733905) (lf 16040845519) (lf 62129856700463)) (node (lf 963853893275631750) (lf 8254890043) (lf 117112149942421) (lf 17114816731)) (node (lf 125905692598437) (lf 12953460897) (lf 123709890978005) (lf 3244321))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 62127843385361) (lf 1144046262788341966)) (node (lf 155037179535378) (lf 4094124085) (lf 423386199232135190) (lf 69827176546366)) (node (lf 56627600613383) (lf 11953940565911115702276) (lf 12913153249393756520526) (lf 3244331))) (node (node (node (lf 79791760533807327459983364) (lf 126453501706256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8781505959783715618958) (lf 6241755205) (lf 128108608659625)) (node (node (lf 14295408787) (lf 123158724870216) (lf 14295408787) (lf 14295408787)) (lf 1499191) (lf 132505178579089) (lf 132507192074449)) (node (lf 1318945) (lf 35738356211759) (lf 123709622395033) (lf 141303419248833)) (node (lf 819750800968704134) (lf 47834058006599) (lf 53332555735073) (lf 3162431)))) (node (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (lf 483373) (lf 118211393151111) (lf 9445746396616225063072)) (node (node (lf 9731940485) (lf 1736788) (lf 9731940485) (lf 9731940485)) (lf 106114751783081) (lf 5302181903) (lf 132507057823949)) (node (node (lf 47832446984199) (lf 131956697071716) (lf 47832446984199) (lf 47832446984199)) (lf 12953493673) (lf 14698602707) (lf 2056371)) (node (lf 29140078370853) (lf 35738356260913) (lf 14698569883) (lf 3293455))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 43985364615176) (lf 130307766132901)) (node (node (lf 2951695233922430500872) (lf 139649252048936) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8855301943827497320616) (lf 1712209) (lf 13503521126143398363182)) (node (lf 2147688470) (lf 4501284810151336230938) (lf 972894631594852500) (lf 8255283293)) (node (lf 99517413499013) (lf 1613893) (lf 15101305045) (lf 3195173))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 22541666164743) (lf 22541666164743)) (lf 7449600047) (lf 647245) (lf 60480052314150)) (node (node (lf 369322658980085779) (lf 131953610063926) (lf 369322658980085779) (lf 369322658980085779)) (lf 12550824083) (lf 101553901350691461298487312) (lf 1974385)) (node (lf 14698373275) (lf 4094074925) (lf 972895731106496662) (lf 141304358756543)) (node (lf 10846928735012546469894) (lf 125908377215173) (lf 140202833862875) (lf 3178801))) (node (node (node (lf 110510650499207) (lf 92369177608216) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688745) (lf 14832771277) (lf 132506789388489)) (node (node (lf 14295441557) (lf 139651399532616) (lf 14295441557) (lf 14295441557)) (lf 34638307581975) (lf 132506252353681) (lf 132506789224625)) (node (lf 53330676293649) (lf 69823216672815) (lf 1008925627905540248) (lf 141303352131776)) (node (lf 26940786663461) (lf 47833655336967) (lf 53332488618016) (lf 3326271)))) (node (node (node (node (lf 10000343173) (lf 3162451) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 1035941177416278150) (lf 15504023779)) (node (node (lf 13758472325) (lf 1884262) (lf 13758472325) (lf 13758472325)) (lf 132504104607919) (lf 4058707078566841466894) (lf 131957301805228)) (node (node (lf 100615582834835) (lf 139654083887216) (lf 100615582834835) (lf 100615582834835)) (lf 105565331554472) (lf 1744981) (lf 137454121795762)) (node (lf 55528894308389) (lf 35738289143856) (lf 53332555817045) (lf 3277079))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 128107668906183) (lf 1062977070778040484)) (node (node (lf 114910844559501) (lf 116560312827956) (lf 114910844559501) (lf 114910844559501)) (lf 3691421747) (lf 53331750412305) (lf 132507192058063)) (node (lf 10805780631) (lf 12819325083) (lf 52232641470535) (lf 8188166204)) (node (lf 810742502202318980) (lf 55531042054213) (lf 1826911) (lf 3162407))) (node (node (node (lf 40133315338245) (lf 92368640737296) (lf 40133315338245) (lf 40133315338245)) (lf 11879702671) (lf 1695949) (lf 131407143297191)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 32988906012708) (lf 132506252353743) (lf 62129789829200)) (node (lf 12684796045) (lf 106115557138605) (lf 119311441764553) (lf 1153061709118554334)) (node (lf 127005338443943) (lf 117111747289221) (lf 140202699612375) (lf 3326257))) (node (node (node (lf 92918464454789) (lf 116558433779736) (lf 92918464454789) (lf 92918464454789)) (lf 26941055115281) (lf 15906480325) (lf 1080992019110461608)) (node (node (lf 12147925125) (lf 131955623329876) (lf 12147925125) (lf 12147925125)) (lf 34088551759894) (lf 8855446076609772716176) (lf 9445818464107209818288)) (node (lf 10805780625) (lf 11732696719620923932718) (lf 6241869907) (lf 3227907)) (node (lf 26391030841380) (lf 56630687883271) (lf 141302345490641) (lf 3227973))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x151a490c3f50a8d 0x1192491c3fb0b8a 0x1c8c3a849258bbe 0x24a62818548924f) (w 0x24ae39e87070a41 0xe1e1c3838d0445 0x28a496c7070ea1 0xafc170492f8902)) (q (w 0x24ce2f085529263 0x24d632a870d05f9 0x1a49bc3f50a99 0xbe249cc05700c2) (w 0x6a410d8377038a 0x1dec3c087b50f9e 0x24ee00387790efe 0x1d3a49ec113026d))) (q (q (w 0x1c543af493f8d4a 0x5b419d81589283 0x1c2417d494382ca 0x251e3878548928b) (w 0x148a4a4c2bf05f5 0x1c8c3a0494b8a06 0x17642048558929b 0x4141ec8536929f)) (q (w 0x1f1642787c492a3 0x254e18d83191151 0x14d24aac61b0ca1 0x2164407495781fa) (w 0x256e0c7889a92b3 0x23ea4aec76d0c21 0x23aa4afc8ef0ada 0x257e4af856f0ad6)))) (q (q (q (w 0x258647785671205 0x25842b2856f11d9 0x258e385863092c3 0x22a446d867b11c5) (w 0x259e33d863c92cb 0x25a645483151191 0x25a4189831d114d 0x21dc188887a92d3)) (q (w 0x19924b5c96910f2 0x103c2ab496d881e 0x25c6391874c92df 0x1d324b9c2bf05c5) (w 0x25de2a389758e0e 0x254c43b831710f5 0x25e61e8853292a7 0x25ee47b856f1225))) (q (q (w 0x15624bec7230e9d 0x15b4466497f8822 0xdc43a849819196 0x26162ed897e9307) (w 0x46a4c3c1811125 0xc7444649898f36 0x25ca4c6c8931317 0x94417c498f8026)) (q (w 0xf4429d425184aa 0x264e27886169323 0x24024cac3690745 0x1b9a463c8c701fa) (w 0x20cc40a49978d4a 0x266610d845d0fa6 0x25da4cdc6c50445 0x3a24bc497093a))))) (q (q (q (q (w 0x1e243ea49778822 0x144429a47d58436 0x267e2818524933b 0x1e724d0c70d0c61) (w 0x3dc45f479d90aa 0xc5445c49a381ea 0xc3c45349a5914a 0x114a453c9a50636)) (q (w 0x1e824d2c45108ea 0x269e08c87a18f12 0x14ea4d4c2330445 0x26ae1e885bb01de) (w 0x3a4d6c3710745 0xe3c11149af85aa 0x26ce34488849363 0xf5c176871d0a71))) (q (q (w 0x186c31849b58366 0x25fe2ea897e936f 0x1d424dcc1830291 0x1c3c29249bb8e52) (w 0x1f4e3e9821a937b 0x1b524dfc6a50ea5 0x11f423249c18956 0x146c0aa859a9387)) (q (w 0x494090800e938b 0x48c08f800e938f 0x272e2dd89909393 0x30a4e6c0870291) (w 0xdc417c49cf812e 0x274e14683a493a3 0x1c7a4eac3d70c81 0x1c3c17049d78e66)))) (q (q (q (w 0x11744ac884c93b3 0x7fa4eec6b713b7 0x1c244c149df832a 0x278e035885a93c3) (w 0x1f3c4f2c8550efd 0x8f434f49e7800e 0x20424f4c63d0c82 0x279622e800713ca)) (q (w 0x20424f5c2bf05bd 0x1c1431749ed90aa 0x27c62e3854693df 0x3124f9c2bf05f1) (w 0x67c31849f5813a 0x1e1e3c4878693ef 0x18b23c4c2d101cd 0x27ee29089f98e16))) (q (q (w 0x7fa4fec2d30e3d 0x140c2a349ff833e 0x280e391873c9403 0x1492502c37113e5) (w 0xefc46d4a078e16 0xd241da4a0991c6 0x234c34488d69417 0x283e26585f6941b)) (q (w 0x1bec250869b08c9 0x8dc37c4a118e02 0x1be43508a138e02 0x285e3988222942b) (w 0x153250cc3530749 0x1a3439f4a1b8226 0x287e36d873e943b 0x17d2510c1090275)))))) (q (q (q (q (q (w 0xefc2904a2389a2 0x289e343873c944b 0x1a514c7070a45 0x148a515c7810efe) (w 0xed2516c2e30e1e 0x1d02517c26304b6 0x1a2447a4a318692 0x19c09d4a3391e2)) (q (w 0x275e28b89d6946b 0x1d0251bc06d0865 0x1f544294a3986a6 0x28f608481369477) (w 0x28fe46983bf1195 0x88a520c4710e79 0xda43a74a4383be 0x291e2658434948b))) (q (q (w 0x279c10d4a4980da 0x292e26685f693cf 0xd4c526c70905c1 0x132c2174a399472) (w 0x1f3e3e7821a949f 0x1cf2528c70d05f1 0x18b2529c5230e0e 0x5bc09e4a558e0a)) (q (w 0x2046408845c94af 0x29661b2835d0445 0x148452dc7070e81 0x297e4de82e294bb) (w 0x217a071c0e305b1 0x24e216cc06d00d2 0x14923bfc7810efe 0x1c243a84781876e)))) (q (q (q (w 0x1dec3bc80069273 0x1dee084854c8ef3 0x1902530c10f0275 0xdb451d49df93be) (w 0x1d343a882570d6e 0x299615f82fc94c7 0x299e2a5870f05f9 0x152a534c3e30c81)) (q (w 0x1a2439e4a6b8e1e 0x29be0cf820094db 0x1d02538c09b0191 0x1e8a539c2e10e12) (w 0xab406447a390ae 0x29de1f1853a94eb 0x1c7a537c06d14dd 0x13e253cc51505aa))) (q (q (w 0x13e606180cb013a 0x1f40624a7b82fe 0x29fe288855494fb 0x2a061a283430e3d) (w 0x2a0e34683570e7d 0x256622e89591059 0x25c53e4a858ba6 0xcee19d836694fb)) (q (w 0x1cc40f7838f0ecd 0xa1c1d243678442 0x2a26344889c950f 0x2a2e2ce816f0c25) (w 0x14da546c6870c7d 0x1c343174a8f8a22 0x1bea549c2e31523 0x2ba54ac70108f2))))) (q (q (q (q (w 0x1b41014a9784ca 0x2a6e38586509533 0x133c21a4a9d8a96 0x2a86352874c953f) (w 0x2a8e1c283890445 0x2a960058009025d 0x154a553c6c90445 0x17542a94aa98bb2)) (q (w 0x14642ab4aab8a2e 0x176c3b14aad8252 0x19c4334aaf8716 0xd8c1114ab180da) (w 0x186c3294ab386b6 0x1ff642c87fc956b 0x266255bc4ab0da5 0x195255cc6b10d66))) (q (q (w 0x187c3314abb8e16 0x2afe3828650957b 0x1852560c4e50c2d 0x176430a4ac389be) (w 0x16c43084ac589be 0x1a2439f4ac78baa 0x2b2e1f686689593 0x1952566c4cf086d)) (q (w 0x1942567c61b07ea 0x2aec2a54ad18d46 0x2b562ce894c95a7 0x2aba56bc55d14fd) (w 0x2aec2a34aaf8eda 0x1340f74abb87ea 0x152a183c263060e 0x9744d44ad987ea)))) (q (q (q (w 0x2b6e02286649353 0x25c256ec0fd0a6d 0x1c4c3b04adf8d4a 0x2b72571c66915c3) (w 0x1e1c0034add8a22 0x2b962ea85588f0f 0x190a573c5db0ab1 0x1ac21b4ae9846e)) (q (w 0x2bb626786e895d7 0x195a577c4f30195 0xe444d84af187ea 0x2bce20984529363) (w 0x4c257ac5db0aa9 0x1b8257bc00b0012 0x1a8c3b34af98d4a 0xa24143887095f7))) (q (q (w 0x2bfe19e871e95fb 0x1952580c02502d9 0x285c3b04b038c36 0x13c43388452960b) (w 0x10c02480c2960f 0x23d414588669613 0x1a5c1e9863c9617 0x2c3e30f8660961b)) (q (w 0x2194588c28b11cd 0x2c1e2098b069627 0x1d943b186c5142d 0x11744f687fe962b) (w 0x1a2c58bc3cd13db 0x1c4c3214b198d12 0x9411d81c09637 0x24be013892e963b))))))) (q (q (q (q (q (q (w 0x253a54bc049152d 0xd0c071494f8ac6 0xd0e2b08adc81c7 0x29f24c2c5631309) (w 0x173424b4a7d82fe 0x1e163c28006892f 0x1a3bec77d000d 0x1f2c10d40078f06)) (q (w 0x1f2e3e6821a8f07 0xb2a10dc7d10435 0x1f8c16547cd8fc2 0x1f46406845c8597) (w 0x11723f0c80f08b9 0x205422e47e39026 0x117640b845c901b 0x143a407c8210a1d))) (q (q (w 0x207c28748139046 0x205641d861c8a1f 0x187240bc83f0c39 0x20f430e481f9072) (w 0x187641b861c9043 0x1e623f7c8570fdd 0x215c3df479990ae 0x208e42b882a8f7f)) (q (w 0x1e0a415c8571095 0x215c3e8478390ae 0x143e42b850e8fa3 0x1e4a30ec8570c39) (w 0x21643db479390b2 0x1f9e42c87e68f6f 0x1df241bc8591085 0x21643e5477d90b2)))) (q (q (q (w 0x1f8642c87e08f97 0x1e3240fc859103d 0x21543dc478d90aa 0x1f0e42a87c28f73) (w 0x201a3ffc8550ffd 0x21543e6480790aa 0x203e42a880e8f9b 0x206a40ac8551029)) (q (w 0x213c003481b909e 0x86e427821a800f 0x1e3a3f1c84f0fc5 0x20cc3ca478f9066) (w 0x1e5e41987968f2b 0x1ec23d3c8330f4d 0x20cc40047b19066 0x202641988089003))) (q (q (w 0x209a40ec8331039 0x20cc41848279066 0x1e1641987849063 0x1fda406c8331019) (w 0x1fe43de47f78ff2 0x1ea63fc87a88f7b 0x1e423e4c7f90f91 0x1fe43f647918ff2)) (q (w 0x1ece3fc87b28fdb 0xb8a3efc7f90fbd 0x67c54947f98e1a 0x20e60cf86329067) (w 0x2c1a41dc5dd08c9 0xb044f3483d80f2 0xb840ce883f8586 0xf6c22a484385ca))))) (q (q (q (q (w 0x1992425c67709e2 0x13ac37c484f83c6 0x175c41d48558d2e 0x3ac07d800e90af) (w 0xa343448aec90b3 0x2b7623889989527 0x2c7e31786310456 0x153428583f71455)) (q (w 0xefc47b4b218a92 0x137c3064b239232 0x19c1024b258bba 0x67c16f4b278516) (w 0x2cae1db85389653 0x2cb656487091651 0x30a597c175141d 0xf2a12ec25d04d2))) (q (q (w 0x1c1439e4b318ff6 0x14144f24b338c5e 0x132c21b4b358a0e 0x2ce626385f6966f) (w 0x279a59dc9bd05c1 0x88a59ec1c9039e 0x33214ec2a9053a 0x65458e820500aa)) (q (w 0x42c5154b3f83ea 0x1a940e686529683 0x170c4dd4b438c36 0x12f4263845c9377) (w 0x2d1e17b8138968b 0x53a5a4c0ed001d 0x7ec17f4b4b81a2 0x73455a4b4d8272)))) (q (q (q (w 0x1c3cf811c969f 0x1f2c3f8838296a3 0x4ec17b820296a7 0x2d5e14483a496ab) (w 0x11925acc30b1121 0x11c42934b5b8152 0x2d7e085813696bb 0x2d8603080570f0d)) (q (w 0x1e1c162810b05f5 0x66c0e581c50faa 0x2d8e10282030342 0x42c5b2c2c705f5) (w 0x2d9c5b08b6296cf 0x2d8e312871096c3 0x14825b4c1c50f9d 0x170c2f94b6b8b3e))) (q (q (w 0x8641c04b6d8b3e 0x64293437d86fa 0x22441c588a28703 0x2dc60ac816296df) (w 0x224a5b9c70f05f5 0x6841e54b7582ea 0x1d425bbc62d0c5e 0x4140074b798b7e)) (q (w 0x2df60e6865496f7 0x24ca5bfc1030a69 0x18ac3744b818812 0x1b42658437040a) (w 0x2e1638482f89707 0xbfc5c3c1cb0f0d 0x1b41df84369713 0x2e360e582fc9717)))))) (q (q (q (q (q (w 0x2e3e04b80810199 0x3325c8c6870dbd 0x25c040846509ba 0x2e560c2885c9727) (w 0x2d025cbc4990dbd 0x2e6617e8b41821e 0x6845cc82f30271 0x1b409d4b998402)) (q (w 0x2e76036813c9737 0x18b25cfc6a50dbd 0x169c2fb4ba18d12 0x2e963918ac89747) (w 0x1e0c3f2c7e506b1 0x1d0c39e832f174f 0xcbc3ea8b449753 0x1d0c39e85f70e4a))) (q (q (w 0x1a242d38b329757 0x169c3448a52975b 0x1d041958ba6975f 0x22725a6cb4d1452) (w 0x2e6417c4bb1975e 0x18bc0fe81f70f9e 0x2e6638487050e4e 0x1f925d9cbb1112d)) (q (w 0x131c392832f0fa2 0x1ba43a1873d097a 0x169c5d686890336 0x1f9610d87f2865f) (w 0x2ede1958bb586fe 0x2ee60e282c50fa5 0x117437384990be9 0x27b45bb4bbb968a)))) (q (q (q (w 0x2eaa4f6c7050e4a 0x66c37083a304ae 0x169c5d68689065e 0x232c16682ec977b) (w 0x7f456484370692 0x18b43198705032a 0x14d429c855f076e 0x2efe34485110206)) (q (w 0x2dfa5e0c3690769 0x9c1f34bc38a22 0x40c0b685390902 0x14445e1855f178b) (w 0x2e64564834902de 0x2ea42ce85ef177e 0xa2413b82810d12 0x6145854bbf85b6))) (q (q (w 0x40c29a855f178a 0x27b456483490a22 0x1a2428f86d71617 0x40c2af85349787) (w 0x2f2628888db178f 0x17d436f84991615 0x2f242d4851f0dae 0xa043448bab0b3a)) (q (w 0x2f22585c28904ee 0x2c2c25e82891786 0x2e745d5859d0b52 0xa0413b8689177e) (w 0x1d043928a849617 0x2c2c44e4bab929a 0x1841e54b0b9766 0x249a5dfc2050c66))))) (q (q (q (q (w 0x1aec3ea8bc38656 0x95c1d183589793 0x2efc0cd8bc90432 0x1fec4268b770c36) (w 0x2eec3e887e10fda 0x1cf42d085ef0bd2 0x12f426389ed1592 0x1a245c186e90dc2)) (q (w 0x27b616287108fdb 0x1eea5bbc7270e81 0x1fb444e4b838f0a 0xb6c5d9851f1616) (w 0x111c05380ca9617 0x14e4111800f088a 0xb3c1688bc50a6a 0x25c04d82ed0e3a))) (q (q (w 0xd840c2816d163a 0x16742d388f90206 0xa0443488df1752 0x9c4145828904ee) (w 0x241434481f505b6 0x2ef40ba832e888b 0x2c2c48284450fda 0x724329432f85b6)) (q (w 0x9343a744458d52 0x9343a944478492 0x19c09e47ed8492 0x2ece3f088189617) (w 0x2eee17682cd0649 0x15c09d80390401 0x2efe5d984d4977b 0x111a5e4c3bf1129)))) (q (q (q (w 0x2e161248247170a 0xa545e5c7830fad 0x2f3e1ba82f8979b 0x11925e8c40f0aa5) (w 0xb145e74bd38812 0x14442af8554979f 0x2f5e030813c97ab 0x1df25ecc7871015)) (q (w 0x1c3432a4bdb8786 0x4ac094800e97bb 0x1f7e3ef845c97bf 0x111c1148691052a) (w 0x25342e185c90e7a 0x2d644494be18e46 0xbfa5f2c17517c7 0x2d345f3c249048e))) (q (q (w 0x1f641238294969b 0xf24315877d0402 0x4d4085810f0a4e 0x2f94529822b169a) (w 0x2d360b9817505b6 0x4d4087801b1455 0xbec04986250c4e 0x1f6c19687930e22)) (q (w 0xa545e68b670fb2 0x8025f4c22b176e 0x4d408780070342 0xd645b382ff0fd6) (w 0x2fa410c8249048e 0x2a145d587250b0a 0xbe25f5c22b0d22 0x2e640fb8bed8492)))))))) (q (q (q (q (q (q (q (w 0x1cf459982290e12 0x2d9c2874b338e86 0x1c9c3a08be9176e 0x8ac14a8bcd0fae) (w 0x28ac3f4450f8d22 0x8043a081a106b2 0xbe409a810f0e12 0x9241238b6705fe)) (q (w 0x116c2878b998432 0x2f94599822b17d6 0x5d40b98b4d17c2 0xd344cc4b3385b6) (w 0x2534114844717c2 0x1a442e185f7091e 0x2f8658587230e7a 0x1c425f5c7cd0e21))) (q (q (w 0xcbc5f04bef8c36 0x141451284d497c3 0x207439e85d30d22 0x1f5c3ee87271046) (w 0x174e2478295179a 0x1a4c411c2290e85 0xefc40d84d497e3 0x14141ac85210fd6)) (q (w 0x17dc2478a851756 0x1a441e289fa9037 0x174c10c881a97e7 0x174e5f985f717e2) (w 0x1f4c1df881d09a9 0x2eac282834d0a42 0x2dda40dc48f150a 0x206c2fb4bf5869a)))) (q (q (q (w 0x2fcc5f885d304e6 0x2e7426a45d39616 0x207439e86911037 0xa545e687dd0e4e) (w 0x2fde2fb848f17e2 0x135440c87e706b1 0xb6c5d5813d00da 0x1cf23f3c5f7091e)) (q (w 0x2eae348846914aa 0x2fc45fb82190fcd 0x1f9e59985f71756 0x123c3e9881d1035) (w 0x9cc5fa85f71756 0x1f9e5998bf10fce 0x2252313c6270e21 0x16fc40dc89717aa))) (q (q (w 0x19c266813b0212 0x17dc5f085d30fce 0x174e19782db1666 0x249c3f6832b1799) (w 0x116c28747e7929a 0x2ea43ee881d09aa 0x2e62287cbf1052a 0x2f6c31847dd97e2)) (q (w 0x143417c81f70396 0x2fa43f08bb70e16 0x1c9c16284b90e82 0x2ea45e6850f0fb2) (w 0x5d45f887dd052a 0x2d345f28bab02e6 0x17c40ba81730fce 0xb6c5f885d30be6))))) (q (q (q (q (w 0xec32a450f865e 0x9341238ab48ba7 0x1f9e30d862e8fbb 0x148c29383c51669) (w 0x2cce24c86508fdb 0x1b41e54b4d8926 0x2e663c38803027a 0x1f6a2e9c0390ba5)) (q (w 0xda417c47db9456 0x2f8635e870097b7 0x18ca5f4c61b0c59 0x224a5f8c46f08e6) (w 0x42c3be4bf78616 0x7ec09c4bf9821e 0x1cac3a84bfb85fa 0x2fe417e4bfd86da))) (q (q (w 0x2f3414a82c50fb2 0x2ffe239862c97f3 0x1982600c6bd0ec9 0x1af43388c03881e) (w 0x301e30d85d2980b 0x4f2604c5110a71 0x1b421a4c0b83f6 0x303e3498632981b)) (q (w 0x1f5c3fd82950796 0x17d4248874c9823 0x8a439f4c138b92 0xdd44934c158d26) (w 0x30661b683a0982f 0x10da5e3c511178d 0x127c39f84050c56 0x1fac405845d06b2)))) (q (q (q (w 0x43c00387870e12 0x2f9c3ee8b6705f2 0x864124824d0496 0x17bc2f58be517f2) (w 0x16842d482db02e6 0x6840fb81fd044e 0x92e39b86268433 0x10d2202ca550e7d)) (q (w 0x86409e46278972 0x5d409e421983fa 0x3a10cc1fd0432 0x1cec31947eb805a) (w 0x22545e3889697f3 0x2e742ce85a7178f 0x307628781751837 0x4f460fc06d178d))) (q (q (w 0x3042611cbe51843 0x1b40fd870d17da 0x2e643bc813d0c62 0x10da5cccbd70216) (w 0x2c2c5cc4c11899a 0x169c2d48bbd026e 0x1a4c4f78c149733 0x6c1e18bc6977b)) (q (w 0x1f643c9877d0126 0x43c1008247052a 0x2fea00dc1350216 0x6c5f38bcd058a) (w 0x308c5cc8173177a 0x169c2d48219183a 0x6e197850f0b3a 0x2982049c1e90611)))))) (q (q (q (q (q (w 0x6c44e421980ae 0xa5611588228037 0x1d8c3b386bd0eed 0x68403082048a1f) (w 0x14442af896e8f27 0x2e6635e86669047 0x88a5f3c76b0769 0x40c29c4bfb853e)) (q (w 0xedc44b8c158a22 0x17bc60f8bc7086e 0x306e2d38c1b0b3a 0x1fb260ec5bf0ab1) (w 0x123c5eb813d00ae 0x30723f6c5f70be6 0x307e0848c1d87da 0x30843f6cc1b0fd9))) (q (q (w 0x1cb45db87409843 0x202c3f087cb16c2 0x10dc25c8407100a 0x2ea431586910866) (w 0x5d40e681c50396 0x1b4102819b0406 0x2d8616d8b590e5b 0x193c35b832b1475)) (q (w 0x12e43a6875104ae 0x18ac21984370bda 0x2d844a687230e7a 0x1b4102819b0406) (w 0x30845ba8bc716c3 0x2f1e197801b1836 0x2f92611c5c90ea1 0x1fa41ac832b05f6)))) (q (q (q (w 0x1cf43a08a2b0462 0x148c38787070a0e 0x5d416d8057026a 0x18ac2934c258f26) (w 0x80c0e28ba9184f 0x30945f282050336 0x2f1c0ba82db1753 0x2f1e60d801b1842)) (q (w 0x17cc2df8a3d1035 0x206e09e806d1836 0x11925f2c72b0e9d 0x18643184c219702) (w 0x1fb63f6881a9853 0x88a40dc48308c9 0x2dd43f642a18542 0x22542af8c209857))) (q (q (w 0x16cc2dd88a30a22 0xb6c5ac872d112e 0x2f1c60d82db1752 0x6c61587ed02ea) (w 0x119405480ca8e5b 0xbb4168800f00ee 0xec427a8b93167e 0x16cc2dd889510ba)) (q (w 0x29123b8c7710206 0xad437f83b50d46 0x228444a885d09ea 0x1c8c39e86870ee2) (w 0x5cc0b785e70e8a 0x309461382048ee3 0x1dc4391873d112e 0x30ac3968b6106c2))))) (q (q (q (q (w 0xcbc60d8bc70fda 0x24aa00dc89d0036 0x1a52197c46908da 0x8c4396c80d108e) (w 0x1fb642986b68ee3 0x17ca522c6870e05 0x1c943a04b3f8b4e 0x19c435e866296b3)) (q (w 0x2e4e1a68c1896c3 0x2ea6139827d0fa5 0x198a5e3c3730745 0x226260cc6c103d2) (w 0x1c64330401b8036 0x19c420786bd0ab6 0x30862bc85549837 0xc1c612c7130ecd))) (q (q (w 0x1af45cc8c1b0cc2 0x4ac2ab4c2b881e 0x26c43b14c2d8822 0x30c6288855a985f) (w 0x1482619cbfd1331 0x278417d4c358a0a 0x1dac1c38b1493c3 0xa7c1c38b04986f)) (q (w 0x10ca582c76b0556 0x7341004c398786 0x30ae3388c2a9877 0x186c5a784950ca9) (w 0x1af454a4c3d839a 0x1dac35e8b050ce2 0x157c2888bd0987f 0x19c4207845297a3)))) (q (q (q (w 0x14dc23e83e69883 0x2c0788c438a6a 0x311e0e38202988b 0x270e29a89c30a6d) (w 0x31262e485c31019 0x312e2e485c31021 0x1b825b5c50516d5 0x1a243744c4d8d76)) (q (w 0x31462558766989f 0x2fea264c4c90bed 0x13342fa4bfb8556 0x31561f6855a98a7) (w 0x1c643324c578212 0x1a244fd4c598ab6 0x2c740b149fb8b4e 0x14444a84c5b85da))) (q (q (w 0x3176392873c92a3 0x114262fc3550749 0x2dea630c9a507d6 0xdc44f04b7b81e2) (w 0x114c011844a93c3 0x31961f5844a98c7 0x14da588c2871621 0x7340ff4c6781e2)) (q (w 0x31ae13586d098d3 0xbfa636c0410899 0x1cd2637c5590212 0x4ac2ac4c718b1a) (w 0x14640074c738822 0x28563618a1498eb 0x1d8263bc09d02d9 0x1c741764c798d8a))))))) (q (q (q (q (q (q (w 0x122c2324b1d963a 0x1f7e3ef829298f7 0x17d2608c0691821 0x31f625c842f0926) (w 0xe8a518c7211461 0x1a443164c7f8fba 0x2d342fa4c818776 0x320e01e8400969b)) (q (w 0xf34642c801108d 0x74c17c4c878d2a 0x75417e4c8986de 0x1f3c3c28b411917) (w 0x12343284c8d8fa6 0x2d365a68c8f8922 0x322648c84d0d71 0x1bf200ec0cb003a))) (q (q (w 0xa0c1d24c938d7a 0x32562ef85528507 0x149a64bc22f034d 0x1a8c3294c998792) (w 0x1d0439087050ece 0x32761a9873e9937 0x119264fc4ab083d 0x14cc2da8ca18b5e)) (q (w 0x329606f81589947 0x329e3c188410d29 0x1e7e003879f0231 0xe82654c17318a5) (w 0x136430a4cab86e2 0x5860b080c4995b 0x3a657c4a90845 0x16fc2a34cb180f2)))) (q (q (q (w 0x32d61df85269967 0x32de1df86890809 0x10ca65cc6bd1609 0x11420f4cbb877e) (w 0x2b6e0218ada997b 0x155265fc6970e05 0x197c0f84cc1824e 0x17d2661c05104ce)) (q (w 0x12a420f4cc58996 0x1a9c1f88650998f 0x332e1fa842e9993 0x33363bc87fb0799) (w 0x2532667c5130a71 0x6e431f4cd18692 0x169c4a64cd38d32 0x335e26585f099ab))) (q (q (w 0x155a66cc61f0c7d 0x1aac3a64cdb8a22 0x434088878699bb 0x204422e8b2119bf) (w 0x125e24b849e99c3 0x204224fc6ab07de 0xefc3184ce38f72 0x15a41eb853299cb)) (q (w 0x33a62ae899c99cf 0x7c2675c0691599 0x13c43814ced84b6 0x33c60348a9e99df) (w 0xe925a4c0ff1691 0x1852679c355052a 0x33de2b18cf589e2 0x33e62be85850a45))))) (q (q (q (q (w 0x25f267dc1130a95 0x1c7a67ec6a306d2 0xd4c5964cff8c3e 0x14cc01585349a03) (w 0x34160ba81369a07 0x255a50fca1f0e9d 0x158c30649578ad6 0xf6429d4d0789e2)) (q (w 0x13dc3094d098202 0x343620586609a17 0x1af43af4d0f8d8e 0x344e04f89429a23) (w 0x34562ec84d90c1d 0x1d9268bc4df08c9 0x346e3618d198bba 0x14da68ec23d037d))) (q (q (w 0x318c6324d1f87ae 0x348630f89d498cb 0x1852691c3d70c89 0x12a42ab4d2589c2) (w 0x5d42f94d278aaa 0x14d423e85369a53 0x34b620a89329a57 0x1d8a697c2870745)) (q (w 0x260a1a2c345067e 0x6243094d318e46 0x34d62da853a9a67 0x34de2a9804f0aa9) (w 0x155a69cc3531261 0x1a409d4d3b809a 0x1d7c63587629a7b 0x34fe159870098d7)))) (q (q (q (w 0xbfa6a0c5c71a61 0xecc0a44d438386 0x351e26d84549a8b 0x34da6a4c09d1285) (w 0x13943074d4b8e2a 0x13941e9844c9a9b 0x3546352897c9a9f 0x3f46a9c3d70a75)) (q (w 0x253c4bf84649aab 0x355e2ed860c92ff 0x212a6acc5150a69 0x353c4bf4d5b8106) (w 0x353e03c81250822 0x347a6aec2410d3d 0x187c3204d5f8a2a 0x358e02a81489ac3))) (q (q (w 0xdc41cf4d658212 0x175c397859a9acf 0x35ae041844c9ad3 0x28726b6c40f0ccd) (w 0xdc417d4a1d86aa 0xa3426786e69adf 0x35ce11f869e9ae3 0x1b9a6bac5171a6d)) (q (w 0xd4c16f4d778512 0x35ee28c896e9af3 0x13bc6bec09d0199 0x360626d87009aff) (w 0x1a026c1c1950c89 0x102c2294d8583ea 0x1e4251844c9b0f 0x1c026c4c1250ab2)))))) (q (q (q (q (q (w 0x107c2a94d8b8d86 0x35562b68d549b1b 0x267607e85611339 0x18f26c7c5170aa9) (w 0x347638c86411a3a 0x357a6c8c4f108a9 0x94c35c4d5f81d6 0x365623085e49b27)) (q (w 0x6fa6cbc7c303b5 0xd4c1d04d998476 0x117c26f8a149b37 0x251c17e4a158ed2) (w 0x155420d8c749b3b 0x2740b24c758ab2 0x140c2a54d9f8b72 0x11cc2be845c9b43))) (q (q (w 0xdd41bb89989b47 0x369e01681be9b4b 0x194432a825303ad 0x213e30f884e9b53) (w 0x21d26d5c17710b9 0x169c52e4dad82ea 0x145407887889b5f 0x136427284649b63)) (q (w 0x44c4a382fa89cb 0x36d62d984649b67 0x20fc1704db78b76 0x325628b8c94907f) (w 0x1e7a6dcc3570e81 0xb9415f82c30032 0x15942ac4dbb85c2 0x1a743214dbd824e)))) (q (q (q (w 0x213e337884e9b7f 0x1c644bcc5b512f1 0x45c5c681a89b83 0x1f4c3e787850f72) (w 0x371611787429b87 0x371e13684b30da1 0x37261ab8dc505bd 0x45c17e803d0a95)) (q (w 0x373624684029b97 0x25426e7c4750df9 0x176c6de49518abe 0x374e0b985f49ba3) (w 0x152255ec1e91579 0x19c100497592ea 0x14442af8d1e9bab 0x376630f8c029baf))) (q (q (w 0x24fa6edc471085d 0x16fc3b24ddd86e2 0x11fc1f24ddf8d46 0x378e38a855a9bc3) (w 0x171c3a64de58ece 0x169c4a54de78e46 0x37ae34a873e9bd3 0x36026f6c3d70a71)) (q (w 0x11e431e4d818d86 0x264e2b789929bdf 0x1c426f8c4a30c2d 0x171c6944df38e52) (w 0x123438389f09a53 0x5d41d24df59826 0x37e62d38a729bef 0x25ba6bdc1211af5))))) (q (q (q (q (w 0x13dc30a4dfb8ace 0x1c843b14dfd831a 0x35762438d5c9bff 0x37026afc56d1abd) (w 0x159c6bd4dc18ad2 0x20f62b7883c9af7 0x3452592c7691649 0x15bc6ad4d158ac6)) (q (w 0x367e0c38d9e9ab7 0x353a5f9c5ab17e5 0x89c5de4d4f8ace 0x127e2e6849e977b) (w 0x23e04780090121 0x24615c821d0575 0xae627f845f09f9 0x2eaa15dc5151889))) (q (q (w 0x16ac19744fd88d6 0x127e25d849e865f 0x5a227fc19f12e5 0x11725d5c47d0902) (w 0x27da2cfc59f0b4a 0x278c43e4c458c36 0x1f740ff49e39562 0x1e1c40b87108fbb)) (q (w 0xfdc1fa811505e6 0xbce2a38549124e 0x802558c1a505c5 0x342a700c1cf00ae) (w 0x73417e4d0b8ed2 0x381627986169c07 0x381e285810d0a95 0x13c42ba4e0987ea)))) (q (q (q (w 0xa4a705c6110c26 0xcb417c4e0d8fb6 0x29443294e0f8656 0x3846126824914a3) (w 0x34ac016863907cd 0x384e1fa8650805b 0x14045954e158c36 0x4e2595c547085e)) (q (w 0x15a43064e178226 0x15946fe4e1989e2 0x1c2c2914dfd8bb6 0x387608685489c37) (w 0x16dc70fc1890c2d 0x38863b784f10ad2 0x434711c3fb13c9 0x1742712c9290a8e))) (q (q (w 0x14d2713c7e1105a 0x2dec29c8e298876 0x38b628b855a9c57 0x38be08a82c705f9) (w 0x38c62d58a410a41 0x10d2719c2530d75 0x38d61f78a01091e 0x6aa71bc2270355)) (q (w 0x44c6ce4e398f6a 0x22642e388a29c77 0x38fe66288a09c7b 0x19a24f7c9ef1591) (w 0x37c43084aa7954e 0x39062d385f09be3 0x148c29383c11669 0x156a721c73b0d16))))))))) (q (q (q (q (q (q (q (q (w 0x16e43094e458bb6 0x16142f84e4789d6 0x94c3734e498afe 0x1c1c66e4e4b848e) (w 0x204e2c2881299bb 0xa0a726c3550e81 0xe408d428382e2 0x1562727c2fb05f2)) (q (w 0x1562728c04d00a2 0x2aaa729c041008a 0x172c3a64e55881e 0x25143a74e578e52) (w 0x39664058402928b 0x26621e3c3c70a49 0xb8272dc5cb0b9a 0x13842324e5d8582))) (q (q (w 0x1c6429c4e5f89da 0x17d423585f29cc3 0x399625c89989cc7 0x762733c0ef001d) (w 0x1792734c7850f8e 0x34844834e6b8b12 0x3762690c8ed120a 0xfe432a4dd98cda)) (q (w 0x78c33786629cdb 0x5640b54e6f8c3e 0x8f411986fc82d7 0x39ce3bc878a9ce3) (w 0x75a5c1cb830351 0x1b9a0ebc7cf0f86 0x171c3a94e758996 0xe941b58ba89cef)))) (q (q (q (w 0xfbc2174e798742 0x6141da4e7b8972 0x39fe38686529cfb 0x3a0e0e68e8185fa) (w 0x3a160e9837713e5 0x3a1e28c81290aa9 0x185a744c19f05c5 0x522745c18f0aca)) (q (w 0x29fa729c1251ca6 0x20942d64e8d824e 0x160e2c18e8f8fa2 0x1f414e80990185) (w 0x107c35e84fa9d23 0x6ec3224e938942 0x25f412989f29d2b 0x16ac2d18da51332))) (q (q (w 0x1b7a74bc357069e 0x3a66355874d091e 0x273274dc3bf0a49 0x17044084e9d8ace) (w 0x93435b4e9f8b8a 0x3a8e4d887669d43 0x14ea752c3b913c9 0xf6407d8ea78ada)) (q (w 0x2b2e0e18aca9d53 0x3aae15f811305f5 0x249a756c5a70a45 0x11420e4eaf8b8e) (w 0x3ace03582049d63 0x81275ac66b0cc5 0x1443304eb7833e 0x1b470b4eb98cc6))))) (q (q (q (q (w 0x204440384029d77 0x3afe0e68ace9d7b 0xbe2760c64b05f1 0x7341014ec3839a) (w 0x3b0e15f8ec29d8b 0x2662269cbb309a5 0x19c1014ec78d1a 0x3b2e3a582fe9d93)) (q (w 0x2662766c34f1261 0xfb43334ecf8afa 0x39663c38e589da3 0x1dea769c3491749) (w 0x1dee334830907da 0x3b5617e870f19f5 0x369c31e4ed78226 0x142c3884da78c7e))) (q (q (w 0x3b6e40a87109db3 0x152276ec7490e21 0x44c4f04edf822a 0x1e7c2a549e18b8e) (w 0x3b8e2db86129dc3 0x33ea772c93905f1 0xbfa773c11316e6 0x8c43174ee98a8a)) (q (w 0x21c2294eeb845a 0xb041618b3c9ddb 0x7345ee89d09ddf 0x2f665ec840097bb) (w 0xd34778c3551331 0x3bb62b38eec9de7 0xb1c4c4c77d1311 0x39ce739806e9deb)))) (q (q (q (w 0x2b4e1ff811715a5 0x1f3a77bc1750745 0x3bee0d38ef98f72 0x3bf639285a30e79) (w 0xbfa77fc5bf1dc9 0x1b41024f01839a 0x2f747748ee49e07 0x34ea774c1cd06e2)) (q (w 0x28ec35c4d3b80a2 0x3c1e028841e9e0b 0x28e2784c6a91331 0x67c3f34f0b8b4e) (w 0x1c8c39f4f0d8d12 0x3c462e38cc49e1f 0x1f1a789c3711aa1 0x2ae278acda90f0a))) (q (q (w 0xfb45244f178b42 0x171c2f84f198aa6 0x1ba278ec4cb1e37 0x14042914f1f8986) (w 0x3c8e025841e9e43 0x1f3a792c0631681 0xa40df4f279682 0x286e2e38a1a9e53)) (q (w 0x32d2795c5a10be1 0x3543884f2d8b4e 0x18c464b862c9e5f 0x3cc616082de992f) (w 0x2f32799c807080d 0x1ac43a64bcf979e 0xefc59d4f358b92 0x3ce62e589e49e6f)))))) (q (q (q (q (q (w 0xefc79dc5a31869 0x3cfe1618b509e7b 0x8127a0c64f0401 0x135a7a1c19b04fa) (w 0x43409c4bb39766 0x6841e486309e8b 0x73c1ff8b028c63 0x3d265a081369e8f)) (q (w 0xa4c03180590fb5 0x3d2e1b68be48fb7 0x25f27a6c6d912f9 0xd3c72e4f4f8656) (w 0x3d4e1278ec89ea3 0x1c427aac06d0271 0x16ac39e4f57858e 0x3d6e35586e69eb3))) (q (q (w 0x183a7aec06d086d 0x93c1014f5f89e6 0x1f3c0e58a2a9ec3 0x3d96144839e9ec7) (w 0x36727b3c1131251 0x15f439e4f69839a 0x16845a24f6b8e4a 0x1cfa7b6c5f30bea)) (q (w 0x1f3a7b7c727069e 0x8a44cc4f718d5a 0x186c1df8ba09ee7 0x3dde142839e9eeb) (w 0x8ac36f4f7986aa 0x5d46cd4f7b8dce 0x3df62d285f69b37 0x44c01b80351da9)))) (q (q (q (w 0x35c19981509eff 0x3e063e587c08667 0x1a2c39e846b0dbd 0x123c249842e9f07) (w 0x1b7a7c3c3b71f0b 0x3e040ec4f898d12 0xdcc1b687d29f03 0x1a9455f893e9f17)) (q (w 0x3e3e2818e309f1b 0x29da7c8c4cf1c95 0x1c143294a778202 0x3e563528aa11f27) (w 0x13227cbc06b0869 0x170422e44c98b52 0x3e6e08b8a2a9f33 0x194a569c1d515a5))) (q (q (w 0x39b27cec24f04ae 0x1fe44fb41cf839e 0x1ba23fcc19f077e 0xefc4b149f78462) (w 0x34be0bb8d2e92c7 0x1b9a7cfc19512e5 0x20146e68403092a 0x151c08681110efa)) (q (w 0x4e26e6c5031252 0x80a7d0c0570222 0x152c2018037007a 0x1f8422e880519be) (w 0x126424786e69f47 0x3e8e67c8fa31f4b 0x37327d3cf6b1c4d 0x148c292846f1f46))))) (q (q (q (q (w 0x3af42a54dcd8a06 0x3ea600c82049f47 0x337c3c383ff0a95 0x3eb634586e89f57) (w 0xe7a61ac57d1869 0x3ebe1658331065a 0x2ffe1e28bff0a41 0x2ad458184950d71)) (q (w 0x3ece2c087109f63 0x117471283fb1665 0x1f9a599c5031f56 0x7240fc89990d26) (w 0x7fc0cd8ab89c4b 0x1c441648e25156a 0x124c713861b0e46 0x4347a289290a96))) (q (q (w 0x186c28185a31666 0xf24291846f1e8e 0x25c2712c5030a4a 0x17342a38fb5892a) (w 0x1cdc16487109f6f 0x7f424987e7163e 0x4347a289290a96 0x186c7a385a31666)) (q (w 0x14941e4852308de 0x227a599c2730a06 0x2ccc44f4e259c4a 0x13c42b94b339c4a) (w 0xe7a2b9c451089e 0x76c388824f0e72 0x1df43c287c11f5e 0x80c10281110c52)))) (q (q (q (w 0xf242818f450272 0x1f4c12781fe9c4b 0x1ce41aa87110c52 0xe8c1d28faf0656) (w 0x152c08681350f0a 0x15402b857307da 0x14f428f86711c4a 0xf241db85230266)) (q (w 0x389632385030a4a 0xb6c7128dcd1141 0x140c29283c9077e 0x18ac39f4dcd8c8e) (w 0x1f4c0ed87270402 0xe743be87850f82 0x3d1409c813d0222 0x3896139827d0792))) (q (q (w 0xe8431283310e21 0x1f4c393834d0e7e 0x152c08681350f0a 0x15402b857307da) (w 0x14f428f86711c4a 0x14941e483b70266 0x9cc13e86470a06 0x2ccc6e682891142)) (q (w 0x140c5e485248ae7 0x15ce4468de90ae6 0x1cfa599c5a316b1 0x38bc4f24bc98d26) (w 0xf247bf8ebd039a 0x385c67c846f077e 0x33ec24985230a4a 0x373608989290a06))))))) (q (q (q (q (q (q (w 0xb2a2b9c573111a 0x15cc5f14e258662 0x81412381da8ae7 0x16e42324f458402) (w 0x5f27dcc5b11f5f 0x167a7ddc45d0f66 0xf41004fbd99be 0x22346e685729f7f)) (q (w 0x2d9c16383328ae7 0x3dfc22e87a90f0e 0x385c67c846f0792 0x33ec24985230a4a) (w 0xcce08989290a06 0x1c440d582170595 0x1f043dd85811e8a 0x205c03683ef19c2))) (q (q (w 0x337c666877d0f0a 0x151c088810d0226 0x1c9c6f54dcd88de 0x1f444cc88411f83) (w 0xa2413e8fc38b46 0x804102839d0392 0x333400a801917ae 0x3f1623783f507f6)) (q (w 0x1f2c7e3c7270e7d 0x9f441b8fc98d2a 0xe7412387c10512 0x2f5c1008f45040a) (w 0x3f146e680150032 0x148c292846f1126 0x44c281854705b6 0x3f164948111021a)))) (q (q (q (w 0x6ac101821503b5 0x3f127e5cf451c6e 0xfd46664fc58ae6 0x151c088810d1b9a) (w 0xc2c4684dcd88de 0xd841da88a30eda 0x169c4b88fcd96de 0x3f463e48f449f9f)) (q (w 0x3f3c327849508ba 0x8140b782710b46 0x5400c8bd70402 0x148c292846f1b9a) (w 0x24a4088811305b6 0x15cc7e285030a8e 0x3034247845c9b9b 0x15140868cdf199a))) (q (q (w 0x192e32587109f8b 0x1e8c3c18b4b066d 0x1c1439f86951082 0x3f0c24c86510e1a) (w 0xe74144827d0736 0x80412385451126 0x2f5c00a8019040a 0x33e47d0846f1f8a)) (q (w 0x140c29185730a4a 0x9f47e447a39b9a 0x20dc449839d0512 0x44c3d18f450f82) (w 0x814100824717ae 0x11bc7e280150032 0x373467c8fa10a46 0x1e8e28185250ae6))))) (q (q (q (q (w 0xcac196864b12f9 0x9fc39189991f86 0x3d140be85d10516 0x1f8c3e487b3105e) (w 0x91c2f5850308ba 0x3f342e682050402 0x81413885eb02de 0x645eb87a3072a)) (q (w 0x15cc0898fc5002a 0x11bc7d08dcd19f2 0x192e28185230a4a 0x124c0368061162d) (w 0x11bc325854b0272 0x140c291852519f2 0x3f022b9cdcd0ae6 0x62444d464b869a))) (q (q (w 0x1f043dd8fca8f47 0x39623f1c77d0f0a 0xbfc0e5845d0772 0x124c2e583711dd2) (w 0x1172417c5030a96 0x38dc1014b4b8b96 0x10a46664dcd8402 0x10a458b4e37802a)) (q (w 0x152c09c8493002a 0x15ce2b9888c9f83 0x11bc4948cf91f81 0x3f0628185230a4a) (w 0xb927e4c64f05fd 0x20cc0cf8fcd8e76 0x140c2918fcf911e 0xfbc2d18ce09fa7)))) (q (q (q (w 0x4440868fd3199a 0x149423785471252 0x223a7e9c5030a46 0x814449839d05ca) (w 0x3f4c00a801917ae 0x3f562b985030a4a 0x3f5e4b884951331 0x3f5c5b783090645)) (q (w 0xb9415e82c106ae 0x91c2d1888f05c6 0x6410082050386 0x184291852508de) (w 0x4240898fd51fa6 0x15cc28189290a8e 0x3e847e24fd38266 0x148c292846f19f2))) (q (q (w 0x3e927e2cfc10a06 0x3f3c7e24fd584ee 0x3f4c2b985030a46 0xb2e3c282ca9f8b) (w 0x17343918f8f08b9 0x15cc4474fcf8b96 0x1f043288f448ae7 0x91c4cc87cb0932)) (q (w 0x8a47ebc201040a 0xb8c172870d0582 0x642a282050ae6 0x33e470b813908de) (w 0x403085230a4a 0x15ce2818fd31f8a 0x3f161a881a305c9 0x2f227e9c5731119)))))) (q (q (q (q (q (w 0x2fbc2014bc986aa 0x20443c3880701a6 0x25c4391849508ba 0x148c23785a30076) (w 0xefc1e489290a8e 0x1d825f7c5030a4a 0x3f4c43a4fd99362 0x19c4278844a9fb7)) (q (w 0x112c338889e9fbb 0x2254450856f09e2 0x72412b8ab49fbf 0x1ce45d4839f0706) (w 0x34c38888930e4e 0x117440687f70f0e 0x3f8601d861b07f6 0x247a7f1c30f1191))) (q (q (w 0x25ec591891d1fba 0x25ee1df8623076e 0x232a4c9c1831325 0x1da44c94b23861e) (w 0x264c18788d69327 0x12546bb897b1646 0x3f847f18ebd091a 0xfb4237859d0a06)) (q (w 0x25ee1df83c90076 0x12541fd8f891fbd 0x4543c3845d091a 0xfb423783b712f6) (w 0x24a428185470076 0x168c44783bf0792 0x148c5f78fdb1136 0x11924bdc5030a4a)))) (q (q (q (w 0xc6444749938bae 0x25ec591c8750633 0x1ef440b497b9fa6 0x1ed43e18fca97df) (w 0x3f2a7f0c7d11022 0x2c5c21483f505e6 0x11743e487bd0e46 0x647a08ebc85e7)) (q (w 0x125417983c1002a 0x3f2a179c5a312e2 0x187440b87b50f92 0xec23782f29e83) (w 0xbce49485030a8e 0x3d0438885811fc1 0x2e622c0c7e301a6 0x244c48789110cda))) (q (q (w 0x22ea3f1c90d11de 0x6ac0ff4fe19fc6 0xe7c1c18215049e 0x1c4439387391752) (w 0x20043f7861d0f7a 0xfec06987fb1006 0x11bc58b8ccd079a 0xd347e14fe38076)) (q (w 0x3f1a7f2c5a31332 0x192c3e54fe7869a 0x3d143e0864b906e 0x9f41448fe507f6) (w 0x641028201048e 0x16027f4c46f002a 0x3f8c1f7842907ea 0x11bc2818fe11fd2))))) (q (q (q (q (w 0x8022c0c5a30076 0xfd40e68ccd0032 0xfbc4f24fe19c6e 0x3f7c3f14fe38782) (w 0x8040e188931aee 0x3af400c848d092a 0x38dc7f08fe3199a 0xbcc2d18581022a)) (q (w 0x148c292846f076e 0x140c2a3803b07da 0x3f4c4bd88751252 0x160630f866485e7) (w 0x3f4c43a831905e5 0xfec0e4899885e7 0x25ee6cb87ce8fc7 0xbca6cbc0151f51))) (q (q (w 0xbce28185230b4e 0x2e627d4c1ed0cc9 0x63442e4fdf8ce2 0x3fae3e08f449fc3) (w 0x3fb624684950dbd 0xb927f7c2750f9d 0xb927f8c19706a2 0x11727f9c1970452)) (q (w 0x1d4424a8ff58e52 0x8ac1024ff78ea6 0x10a41fa8f449ff3 0xafc0cb893a9ff7) (w 0x12544064ffd833e 0x1c2449c874d1c4a 0x3ffe3e18f449c4b 0x400610087cf0fc6)))) (q (q (q (w 0x9dc10182530dc5 0x19ac35e8b0e8dc7 0x33342d18fe2a007 0x4016237819d033e) (w 0x3fec666873b1065 0x1494237877d0f82 0x140c2a3803b0a46 0x40027fdc2e51252)) (q (w 0x8147f982470b46 0xb047fd80150402 0x1494237900505c6 0x140c2a3803b0a46) (w 0x20344104ff39252 0x40161f783f51ff7 0x2c5c3fd83fb0c39 0x1ce43889005079a))) (q (q (w 0x140c2d1900788de 0xb0c17182e1033e 0x148c2928ff30006 0x3fce17985030a8e) (w 0x402614082770f9d 0x402e2d585a31021 0x80213fc27f1fdd 0x1f3c13f82471ce6)) (q (w 0xd3c798427f9456 0x11743e481da9e63 0x3eca7f7c3ef07ea 0x67c2378fe31042) (w 0xafc4b985230a4a 0x7fa806c3f50a06 0x11bc6664b6996d2 0x25ca807c5230a4a)))))))) (q (q (q (q (q (q (q (w 0x40348075011833a 0x40443c2850309fe 0x29612a80a4a01b 0x4032809c4710e85) (w 0x1c42806c117022a 0x1cf219ac2f9066a 0x403417950158e12 0x140c7f989290a8e)) (q (w 0xee41fb8fe285e7 0x33d62b78cf49fe7 0x8027dfc0371f7d 0x3efc2a580390066) (w 0x36660128d989f7f 0x2cf4329500d8c86 0x368c1618786a02f 0x149441982e30792))) (q (q (w 0x3b826d1c19f0a46 0x368c1e482c30926 0x67c281852505c6 0x1d826d1c19f1f7e) (w 0x3e9434a50198d7a 0x1e1c139884108ba 0x6747f888430ef2 0x406e17082c305ca)) (q (w 0x266402d8ba9188d 0x1e0a623cb17101a 0x1a54101884104e6 0x152c6bb80330072) (w 0x311c249848f0932 0x1c24160873f2036 0x3fc417282e1033a 0x3f8c7704c4786a6)))) (q (q (q (w 0x3b8628182c3199a 0x7242e88ab90cad 0x1f844cc8815105a 0x7e421a4fe39022) (w 0x200c40b83cd0cae 0x7f40fc8258a037 0x407e0e48656a03b 0x10d41e687fb0c3a)) (q (w 0x1fdc3ea837d203a 0x126c24c85cd2036 0x401c3888fe3091e 0xb840cb834f0e72) (w 0x311c2d38ee105c6 0x149467c85230b56 0x9d426b4c478a06 0x71c21a820304ee))) (q (q (w 0x26641fb805b1032 0x37aa0e3cb170fc2 0x20043ff88472012 0xe421a8203079a) (w 0x124c247854b0066 0x1c2416082dd038e 0x208226bcfbf032e 0x10d432b83cd1002)) (q (w 0x123c24c80330072 0x401c0e387110a96 0x135c170834f0e72 0x169c6238fbf032e) (w 0x149467c85230b56 0x40047eb41c78a06 0x1c341608357048e 0xb8c1728201040a))))) (q (q (q (q (w 0x71c000819d002a 0x148c2928cf90b56 0x1af475a41c78a06 0xe2c3b144d78c3e) (w 0x9cc1448fc29033 0x3e2c2e84c478b56 0x1f844168c47073e 0x16ac2be85a7101a)) (q (w 0x5ec1c183a0988f 0x1f4c10d87b10fe6 0x1a5440a88449bd7 0x71a75ac7110e7e) (w 0x140c6d182f31fa6 0x406a0e3c2f31fa6 0x45424784990f0e 0x401c388854b1fc6))) (q (q (w 0x16ac0cb834f0e72 0x25cc67c82e10b4e 0x372c80885230a4a 0x195a6d1c503057e) (w 0x368c1794ee1839a 0x71e0e384ff038e 0x152c56c84291f95 0x10a61e6878701a6)) (q (w 0x368e4418e0b1111 0xf34705c8010f75 0xcc01c84351b9a 0x4249848f0a96) (w 0x373401c854a9f87 0x2c5c3dd83f700b6 0x3f0e0008fc3101a 0x2d927e5c66b0c79)))) (q (q (q (w 0xb1c76e8b65822a 0x100c17a854a9dbb 0x641e080150402 0x208476e87110f0e) (w 0x80276ec5cd0a06 0x38bc3c38019002a 0x152c01b8dcc9fa7 0x1edc3be81170396)) (q (w 0x400614486e89faf 0x1d92803c1cd0805 0x1954351870d17b6 0x20ba80dc1cd1dc2) (w 0x20be1b88b651712 0xcd25c4c61f1f95 0x8bc0d54335858a 0x1aec13b86e89f97))) (q (q (w 0x1c9c4f6501d8dbe 0x33d63b48cf493db 0x3f4c40381cd1db9 0x3f3c805880d1f86) (w 0x17342e581c70a06 0x16ac39181f505e6 0x71c2b98b229dbb 0x389a7e9c1f51126)) (q (w 0x1e6a810c54b0926 0x1f3a08cc1190c96 0x192e1a687391db6 0x1c9c0bd87b11751) (w 0xbdc3258eb50742 0x5ec1d1502385ea 0x7fc035824f204b 0x1ecc40081ab079a)))))) (q (q (q (q (q (w 0x205c41082730f7a 0x1c441aa8f410c96 0x7ec812464b8e72 0xf341c1843500d6) (w 0x86c40187b10fe6 0x195c0e487d50fa6 0x152c3cf80d30c96 0x389c249848f0932)) (q (w 0x192e1aa834d1f86 0x37ae13982871bd5 0x20040bd806b0799 0x80c0d587bb0f62) (w 0x93c4bd4f4183fe 0x37ac1cf83a51e82 0xe9275aceb50e4e 0x10d403581fb02f6))) (q (q (w 0x211c3d98801079a 0x1c1439f86951092 0x3ad675a86510cae 0x1ec41e68f9702f5) (w 0xe0c3f887f50ffa 0x85413e839f074a 0x1e7c0698eb5042e 0x123c24c854b1aee)) (q (w 0x192c7e18e270926 0x33e42928573038e 0x148c2d58de905e6 0xe0e0fa8fd30a06) (w 0x9cc13e82890231 0x547f482050a96 0x14947e180030032 0x3f4c67c85230b56)))) (q (q (q (w 0x7d42b982f3038e 0xd547f141198a06 0x1ac0bd464b869a 0x9f411783a5040a) (w 0x40143258c470e7e 0x1ecc3ff84290e22 0x204458b87bd0f92 0xe0c2e687231f9e)) (q (w 0x15cc0e38fc30232 0x37a41798cf90a4a 0x3f4c28185230b56 0xdbc3e9411983ea) (w 0x39e41d183550707 0x1ac4f6817b1752 0x1e1471a87ad1042 0x71c7e1900f1fae))) (q (q (w 0x152c08a84991dc2 0x149476e8e270926 0x148c2d58de919f2 0x7d47e982f30ae6) (w 0x408a214c1190a06 0x804139827d050e 0x10a400c8015040a 0x12642a58ee11aee)) (q (w 0x3b747138493091e 0x16ac6f48cf90a4a 0x3f4c08c85030a46 0x4660fa857305e6) (w 0x389a214c7e30fb9 0xcc101464b8afa 0x94c127897c8fbb 0x1c8c22381ff0fc7))))) (q (q (q (q (w 0xb2421487d28ffb 0x18bc39b86930e22 0x1cdc5b144298c36 0x2d8e5f1888e8e6f) (w 0x232a5f1c1f5038e 0x3d40a4830f0ade 0x311e0b7888f10ea 0x7fc02a824f0746)) (q (w 0x1f1c5d487d31e8a 0x1bc62380b89c6b 0x3ffa05cc20500aa 0x9cc14387cf00de) (w 0x1e3c3ca80950172 0x1cfc1a683551c6a 0xefc1e4862f0e0a 0x232c67a88d6812b))) (q (q (w 0x368a05cc87911b2 0x1e3e44588890ed2 0x1e3c3cac30f111d 0x37ac1d2816f0172) (w 0x18a438887270e72 0x1cdc4aa80950336 0x3e2444d810901a6 0x123c24d84990a96)) (q (w 0x147c002864b0926 0x71c2b985030a7a 0x7d45f982f30b7e 0x2f8c4a5859d1bd2) (w 0x37aa04ac119077e 0x2fac3e740b99f8e 0x9cc05c834d0e72 0x3d0c10186290c56)))) (q (q (q (w 0x1e7c01c80331f7e 0x25471384930a96 0x15cc0e385030792 0x15f46f4811917e6) (w 0x7d41798be31296 0x3af204ac5030a4a 0x2e6002880d0852 0x34c39b8ef30e7d)) (q (w 0x1c8c3fe80b90a96 0x34c55c8fa28173 0x3e2c388874f0592 0xefc05c819b0c52) (w 0x173440687230a06 0xbcc2be811917e6 0x140c292800503ea 0x2e65f180951296))) (q (q (w 0x1c4439f834d0f99 0x28ac7df86290c56 0x204405c85250792 0x15f404a85cd0e46) (w 0x71c17985031296 0x7d45f1811917e6 0x2e66d28e26812b 0xefc05c819b181d)) (q (w 0x152c0e684931d7a 0x1408a8e2f16ca 0x46404a8bf30a06 0x7d4179857d0b4e) (w 0x9fe13f8b68838f 0x28ac312869313da 0x9fe515827e8593 0xb263158fbf0591))))))) (q (q (q (q (q (q (w 0x1cfc1a6835504fd 0x9fe7df862f0e0a 0x12640e2836f04b1 0x402c3e78ba90936) (w 0x4082214ca2b0f0a 0x27b42148117105e 0xb2413f819b0c52 0x15cc28183c9077e)) (q (w 0x3f4c08c809517e6 0x7d4179857d0b4e 0x140c292894b038e 0x372a08cc88d012b) (w 0x123c5cb41c7857e 0x9fe3448f6b1c4e 0x19e40d786990c89 0xbce01984348593))) (q (q (w 0x223a214c9b11629 0x266c3b34573862e 0x36a2325c717059e 0x1a4c3a1478f8ba6) (w 0x1ff631581a88f3f 0xb7a417c3530e85 0xc347ed499b8e12 0x5dc4394b69861e)) (q (w 0x2f8e3378d60972f 0x1f4a5f5c64d03b1 0x1d02607c34b06a2 0x33d63158c479336) (w 0x21726b0c6a30ec9 0x140c67d4da382fe 0x124c43a88911bd7 0x252c2d5857d1c4e)))) (q (q (q (w 0x39e623785249c6b 0x389a71acde91c69 0x15f42818eb59cf2 0x46276ecde91296) (w 0x38d671a8ef38636 0x226a7a0c34d0741 0x2da471a4de99bd2 0x37ac2498edc9c6b)) (q (w 0x38d671a888e9bd7 0x3b7614d82a70445 0xcce19981131f81 0x224a75ac57d1d69) (w 0xc444494f438312 0x6a27c4c8911fb6 0x18ac1178f978f6a 0x1c2400c873f0ef2))) (q (q (w 0x43459d82e105ca 0x368443a80950222 0x389c2498f8906a6 0x37a42f38e350afa) (w 0x25a26d0c94b0b56 0x19124b4cda1012a 0x235446588d30cda 0x194421a86870c56)) (q (w 0x1c340ca80330e7e 0xb941db8dbb0e12 0x12642a5852505c2 0x140c7138493091e) (w 0x368409985e70afa 0xd4c4a585ab1bd2 0x3ad24b4c9691c6a 0xc544464eb59f0a))))) (q (q (q (q (w 0x25a46d080951f47 0x6413f8ccc92d3 0x1da44b9852511ce 0x10942b78611063a) (w 0x3e5a13fc5e70b7e 0x36ec4b9877906ae 0x225475a83bf0782 0x124c2a5811504fe)) (q (w 0x15f42ce80951c4e 0x16ac28181c70bce 0x25a46f588750306 0x4646f4894b1c6a) (w 0x9fc1a982e084ff 0x9fe71a8969057e 0x228a18ecbeb0e21 0xc5c464427f84fe))) (q (q (w 0xc4445d431796d2 0x21d218bc3171172 0x12ac3af48b99ece 0x288a45dc4230952) (w 0xda44f9496982ee 0x2fae50989b09447 0x113a6d0cbf7111d 0x1c942c34de988f2)) (q (w 0x38d65b488909bd7 0x3ad613f88b9111e 0x223a4cac2711329 0x403a75aceb51de6) (w 0x18ac8074f678032 0xb0c00c8ff30e7e 0xb8417285250e12 0xec1a98b330a06)))) (q (q (q (w 0x9fc45c8f889f2f 0x3e5e7cb85469f13 0x3ad47c489290a06 0x2544c64f8984fe) (w 0x3e5c494498d9f12 0x9fc2818eb5131a 0xdbc13c83a284ff 0x3ad612781d8931b)) (q (w 0x254a7c4c3c10865 0xc5c44780950666 0xddc18e43178232 0xc7617d82fd0e92) (w 0x1cdc38886491041 0x1d345e18fc70662 0x1f247e743318e46 0x193c129803d03b2))) (q (q (w 0x140c2a5894505fe 0x1cde1e085248667 0x1df2752c3c11d49 0x7643e087e1078e) (w 0x1ca424a864f04a6 0x260c08a87531dca 0x151c01d809506e2 0xf1e13f89290a06)) (q (w 0xcca4c1c2270749 0xcce13f8371012a 0x21d2772ca5905d9 0x38d418b83330226) (w 0x38d6356874e8667 0xcca7cbcea50a49 0x10da08cc1190636 0x2da443c433388d6)))))) (q (q (q (q (q (w 0xb2c40b8df296d3 0xf041df8ff319be 0xfd45b4899f021a 0x140c2a3803b17fa) (w 0x9fc18b81191252 0x186c5ff42cb9de6 0x1c440698e2496d3 0x252c2d18ebd0c92)) (q (w 0x1c8c4b88f8f092a 0x24a428185470076 0xf1c08c82cb04fe 0x46644783170232) (w 0xe7a165c22f05bd 0x2a0c7c5874f0db6 0xc5e39183530e7e 0xf1e3a78ea1073d))) (q (q (w 0xe7a4a5c4df0c25 0x643fe4bff888e 0xd4c39f82e5045e 0x37ce35686e08ffb) (w 0x46404a87fd1125 0x9fc3918fcf0f7a 0x22344488311133e 0x1ff41bc4e25812a)) (q (w 0x20343dc87f10662 0x3e3c2d1900b0fc2 0x125429282570e46 0x148c281854712e2) (w 0x9fc04a8503124e 0xde2198ce250232 0xb8a3fec7cb0fe2 0x8b40d44e258352)))) (q (q (q (w 0x3e3e17182e11de7 0x1d243888e9b102d 0xfd418e82fb0f92 0x3efe15f85030a8a) (w 0x11747e0c46b085d 0x1cdc08a87871d4a 0x71c04a8fbf0a96 0x172c08c83310a06)) (q (w 0x100a39bc27f0b9a 0x1d2440487110c9a 0xc7417e82fb0f8e 0x279218ec5cd0a8a) (w 0x1494171846f0032 0x1cdc18e854b022a 0xafc04a85cb0b9a 0x46413f8503038e))) (q (q (w 0xddc7fb40958662 0x8b43c38a2b0f9e 0x36ec1718bc30032 0x24a408a852508de) (w 0xafc09980951402 0x46413f8503038e 0x25445c41198662 0x140c29183310232)) (q (w 0x46655b8662812b 0x95c0e3c231174d 0xc76360866284ff 0x10ba198c1771495) (w 0x2954536473788da 0x1f1e2238df28e93 0x378245cc15101ad 0x24a6320863f0056))))) (q (q (q (q (w 0x194a500c2450445 0x3b1a525c6a903a6 0x1a8c5c84a558d16 0x36ee7258e689723) (w 0x378637484910dc1 0x34f2734c36505d9 0xf4c3224d3d82e2 0xdcc5ff4ec78d2e)) (q (w 0x37ce13c8df297ff 0x199a7dfc0590271 0x1b1c20e4fc38d46 0x3f3e00c8b3a9f8f) (w 0x5b27e9c17709a9 0x168c4cc4fd79aba 0x18a42924fdb8b56 0x3fa61278bb69fc7))) (q (q (w 0x3fde7558ff385fa 0x274a7ffc7b10fa5 0x13ac30b49d382e2 0x40862738702a00b) (w 0x408e02a83ed089d 0x279a711c3ff1c45 0xfb47e149e783aa 0x409626886e69f87)) (q (w 0x3ef2813cef90351 0x140c29285230792 0xe0e1b583829f7b 0x1192814c34902d9) (w 0x40b626f902b89d6 0x3d9e59d8f6705c9 0x1ba2817c4cd0869 0x6747fe5031873a)))) (q (q (q (w 0x40ce26084369ffb 0x2baa012c02502c5 0x1ac5235035899a 0x28d60b98a34a06f) (w 0x199a585c1731615 0x8e40df50398d7e 0xf6c0de8640a077 0x40fe3648662a07b)) (q (w 0x403a08cc1190cc9 0x44c44850418586 0x25cc7798930a087 0x40e620590389de7) (w 0x290e1118a43207d 0x34322cdc1570b35 0x5dc0374d0d8d7e 0x3f0e0e18fc280df))) (q (q (w 0x1d443a6836d1571 0xca61948ba8a07f 0x17d266cc66b19b1 0x5c409e5045897e) (w 0x20347c5504780ce 0x412e02b813aa093 0x72826c1870195 0x1d2c373504f9cbe)) (q (w 0x414e02d8a46a0a3 0x2af282ac279181d 0x1a9c78450578d92 0x41660cb82de9e13) (w 0x147282dc59502b1 0x27f41a380e50b2e 0x16c101505d85a6 0x39562b18e54a0bf)))))))))) (q (q (q (q (q (q (w 0x3a32716c5df1c59 0x19dc7634e8d8ac2 0x40e633890389d8f 0x34326fec7691bf9) (w 0x74c7084d0d8ce2 0x3fbe1fb8fee9c23 0x3a4271bc0371c6d 0x1944f24e918316)) (q (w 0xf9432249e58986 0x418e206844ea0c3 0x5c4832c0690279 0x41a638b8308a0cf) (w 0x3962835c07908a5 0x1b82836c6ab0d4a 0x72c75e506f8462 0x10bc4f28432a0e3))) (q (q (w 0x41ce51d86ba93cb 0x113a83ac19d05c5 0x15422750778086 0x1f40a450798276) (w 0x41f62ca8164a0f7 0x41fe14282790fa9 0x1192840c3991499 0x11d41f250839a1a)) (q (w 0x284452144398872 0x12347de4edd9dba 0x4f44f885f51c6e 0x4dc2f9810d0b4a) (w 0x171c2818175133e 0x267e1a582e08a07 0x20fa7dec2c305c5 0x3f167e282e5034a)))) (q (q (q (w 0x1c02842c03503b5 0x25444b50878d82 0x37d66fa85f4a113 0x2f1a845c1e90445) (w 0x41541d1508d84e6 0x423e7c590558742 0x38127a2c19d1e89 0x4040b64e058ad2)) (q (w 0x19b44ea5091812e 0x89c37450938c3e 0x19c42e5095845e 0x3e2a84bc13d111a) (w 0x5d47885099850a 0xe8484c83a49e23 0x2ac41e189a0a133 0x85460749a1834a))) (q (q (w 0xc22847d08f2132 0x3b9a84cc9b105a6 0x44c4a286a31da2 0x3e026a1c1131a86) (w 0x93c7bf822d0656 0x3aac17e8e171262 0x3b4608982bf12e6 0xb927bfcfc312e9)) (q (w 0x354a4c1c3511306 0x3d7444a4d538ad2 0x119284dc4b7111a 0x5d41d0509d87ba) (w 0x396601b8e58a13f 0xf3a7f5c77d1fd5 0x44482550a18ff6 0x67c0cb8dc2a097))))) (q (q (q (q (w 0xe841b68ba89b87 0xafc6e150a3874a 0x42964e284649b87 0x15242a585c51cb1) (w 0x117c23085e29cb3 0x9c01180c4a14f 0x42ae2848548a153 0x1a3c7b850ad8b96)) (q (w 0x402426186e90dce 0x142c76f468f9022 0xddc0e289f29dbf 0x42be01389429ee3) (w 0x42c6144828d10bd 0x106433484b300a5 0x11d425284648833 0x2e3608b8b8ca167))) (q (q (w 0x1fb285ac19f05c9 0xafc59447ed8faa 0x42e600b81a8a16f 0x2272701c2bf1c05) (w 0x133444a50bb89fe 0x73455d50bd90ba 0x28d60898a349577 0xe4a85fc5130e3d)) (q (w 0x27c2860c21d043e 0x91c5e650c38e1e 0x431e034902ea18b 0xb82864c5d71a21) (w 0x73476b50cb8692 0x7341fa8ed6a19b 0x2a741b48d609daf 0x27fa6b0c1131dce)))) (q (q (q (w 0x1b5437f50cf8386 0x35842df854ca1a3 0xdd43e94d618226 0x377e1b48ddea1a7) (w 0x41aa85ed0bd0be9 0x42140ff506b8ada 0x1c1c49050d5840a 0x9c45e04aa19542)) (q (w 0x3e560e68f949783 0x2d4a86bc56d1a3d 0x3f429c50d984ae 0x3b2e7658e3aa1b7) (w 0x2c765e28b1d02d9 0x337a86ec0fd111d 0xfec4aa50df80c2 0x171c6fa50e18d4e))) (q (q (w 0x438e0ba8b9c9beb 0x43963a682570d6d 0x14ea873c707125a 0x1a0a874c56d01ee) (w 0x65432186450c3e 0x1ba410283b70d0e 0x1094145806b15d6 0x43ae38c864295d7)) (q (w 0xfd4385878f0a99 0x32c4226478f9242 0x43be039800ea1db 0x41e2878ccc51129) (w 0x3a9a83cc3ed0a8a 0x144c2324ea787ae 0x43d625b86dea1e7 0x115287bc6a51cad)))))) (q (q (q (w 0xf5c2b6808b0cf6 0x3e6e08a8f9aa1f3 0x2b3c3f082531921 0x541e74c919c2a) (w 0x3a7a87dc435085e 0x19a287ed0fb0ffe 0xfd46b050ff8e26 0x440e0898d04a203)) (q (w 0x441633d83d7089d 0x441e00980150c65 0x3e72884c3f5146d 0x231c445510b8e1a) (w 0x44360218308918f 0x11925b9cb7315b1 0x30e2887c4db09ce 0xffc2a64c3980c6))) (w 0x142c70e43ff8222 0xfd47048f149c3b 0x3d7e0c38f5e9e2b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,8412530502476195242009),(14,7674638256168252850309),(18,6936718953624573739141),(22,576945348160505239364827390100),(55,5354796317494725334120294602817540),(71,900812294652559497),(72,1080969475564830864),(73,8523251546600273993878),(74,712789),(82,1216014784571498502),(92,237713202851774116047855476780),(113,100067639189659),(140,76775645027646455489609894),(176,66800826099900788803485832),(181,66498963705999736433688716),(227,4021678471983831351342),(231,463924642588205063),(235,17531416839961858464342022),(268,247720521641435143),(269,220455974060076),(293,4021845122763840700453),(296,30239925592079),(302,7047444454062500708488),(319,33551713172779043142451252),(321,292766964148019217),(330,6174416941),(334,106115355779217),(336,1085469776657350801),(348,1080987069898621072),(349,8412688192242479177875),(356,1085493417432424617),(357,490925348289396781),(364,756683907134595081),(377,360328107061862407),(387,105014636109975),(395,1819524076029878325),(396,12953264180),(398,8892375605650314879142),(404,1819557058157355049),(407,5704917069),(408,436899746289295377),(409,418877101442629640),(410,441397847418920998),(413,864795044384964763),(417,968391031027835033),(418,1153061707239088283),(435,77077802650513628523192454),(446,1432213955031851062),(448,50583239434245),(449,1819489987813892140),(451,140200686117036),(483,7423676388582859890083266424193084),(511,463922444504342535),(514,59380406452284),(524,69823804943402543954854023),(532,9445881516150320717996),(540,954878033323925636),(546,508963389318750249),(547,69827176046639),(558,224306412503116),(587,38387453479846891496267846),(591,572019280922140745),(612,53331481591825),(617,29017540449518823783596048),(619,1148550411634647206),(626,123709689569481),(636,4868332964281059952614886513688712),(638,6778658893),(639,55529028624425),(641,4685909891720541642777),(647,77078245412924138787963070),(697,12953395252),(704,1044962122512515238),(705,3542193743102302847003),(717,9224371956933029675195),(719,1837521980522930254),(745,56631425687559),(782,213861857525859),(787,436892599463755784),(792,454917444138770437),(805,77077913330979720920457388),(839,980486898678163469707078221865),(881,4169450593401734242312),(918,33853944789827131569438764),(923,490934695480574020),(932,508966138299514948),(952,33853944789827131569438781),(956,213856219611140),(957,4827785482278566801817606686490711),(958,216055242866692),(959,1787951593732325385),(960,13221142610),(961,213858904293420),(962,222652312633348),(963,224851335888900),(964,7748447747163028619411),(966,3252489),(967,88859848194340627136561192),(968,3350793),(969,454889953395154949),(970,12282175540),(971,3318031),(972,3186967),(974,3252503),(975,55531511709741),(976,3350807),(977,12953329760),(979,3318043),(980,3350811),(984,3318049),(985,3350817),(987,3219749),(988,3252517),(990,3350821),(991,3186983),(993,3252519),(994,3285287),(995,572024230469533743),(996,3350823),(997,216057927548972),(998,14646976032994075500562),(999,217707194990636),(1000,213861052039244),(1001,222105241501740),(1002,224854020571180),(1005,18610672678221916912980718385530798089),(1006,216195324652478471),(1007,2271852728392916064217720206721040),(1008,216060075294796),(1009,8523210791),(1010,175375997321260),(1011,59380540940324),(1013,108312969494662),(1014,33854018585804027250196524),(1015,3187007),(1019,3350847),(1020,454910296507981865),(1022,2361467000100808409132),(1023,3252549),(1024,3318085),(1027,3252551),(1028,3318087),(1030,222657145061452),(1031,14647120165776485146642),(1032,217709342736460),(1033,14757823148216879308818),(1034,218259904036963),(1035,224307217989731),(1036,9445881521098123124919),(1037,130306960736462),(1038,3318097),(1039,216060880781411),(1040,222108194734179),(1041,1040449725718405270),(1043,3318109),(1045,3187055),(1047,59379802447925),(1048,3318111),(1049,59380406329385),(1051,3219821),(1052,486444289657053225),(1053,1148541615004664012),(1054,8892371098750474723463),(1055,2213848004917117108228),(1057,2213848004917117394950),(1061,72846230253995843654844549),(1063,1040457421293019305),(1066,77380144857964065217847501),(1067,140202833862860),(1068,117108257235078),(1107,84116263829544),(1116,85232591066091683173285907),(1117,77380661420840224095264902),(1123,9371617095063800545304),(1168,463922444504809545),(1169,463924093772251215),(1170,1148540514956067020),(1171,8523595838),(1172,70126147164364328548991125),(1173,59379802611780),(1174,69825297276990),(1175,108313439240333),(1176,4026982453),(1177,9408812373322977894598),(1178,463909248217432086),(1179,463922444504735766),(1180,69825297104947),(1181,21103522817663573781386730943262277636),(1182,47832447057945),(1183,572024230469492798),(1184,1153061708313116883),(1185,8117549265121833009292),(1186,572017629976780822),(1187,51682885394454),(1188,34088551882774),(1189,77380144799411771899764896),(1190,8523579452),(1191,1013428127551529110),(1192,968391031363379333),(1193,99510097608728),(1194,60480052568134),(1195,8302025742199402438809),(1196,192970331111500),(1197,106113677860960),(1198,77077323035185857238147232),(1199,977365238222061640),(1200,977365238222078024),(1201,454910297179234340),(1202,8597047484457519939624),(1203,8707894651363880632489),(1204,508960090515578897),(1205,35187996295192),(1206,8560329705974398525606),(1207,8523368657784919367830),(1208,8523726942),(1209,3691421732),(1210,572017632124526614),(1211,968384434159108228),(1212,8302007727800893153481),(1213,30829748465705265861550086),(1214,8523726910),(1215,68010047315148817164320903),(1216,8006706667240404090934),(1217,35737685041184),(1218,9408852905719019782279),(1219,10805780544),(1220,3172948079714691497988),(1221,12953264168),(1222,508942495712141344),(1223,30240126607365),(1224,8117540287063462060180),(1225,1148541615004565708),(1226,105015239254048),(1227,572019281995890736),(1228,3320765255823988736044),(1229,67623992074276),(1230,990910129817165977),(1231,35738087759922),(1232,55530236583941),(1233,84122639433780),(1234,8560262140434176327816),(1235,15089679859869974413318),(1236,105015844151461),(1237,972894631259349139),(1238,571992890495336480),(1239,100617327526020),(1240,140200551833772),(1241,1026904285508378648),(1242,567043036772001272800019292308),(1243,56631627382820),(1244,8302007694811517321352),(1245,69825498669118),(1246,5704810547),(1247,572019281996005438),(1248,1144045712428294318),(1249,8043753310768959438996),(1250,1126021967399051411),(1251,118207768879236),(1252,100615582834820),(1253,972894631259349140),(1254,65289410570967669760229521),(1255,6493974569610265034885),(1256,571992890495352870),(1257,508942496047505425),(1258,8560320698775009566884),(1259,1017933926738911410),(1260,5570527285),(1261,201766424133708),(1262,33854018585810625662386222),(1263,70126147164355522254413862),(1264,4685909891719199383577),(1265,900803498021822473),(1266,2292135137996457148764911801876486),(1267,255033179546521786635035754500),(1268,8855482116403384385732),(1269,32989040255012),(1270,53881573171255),(1271,508966138299252772),(1272,572010484829143110),(1273,34088551882790),(1274,7674768860557446594696),(1275,508950742452011053),(1276,59380406575172),(1277,508962289740324932),(1278,1126024165750956215),(1279,454892702644117542),(1280,12483657775),(1281,8523710556),(1282,571992890495377446),(1283,6644473924),(1284,8412616123095850721344),(1285,9445602264932790042685),(1286,1080989267109191734),(1287,508960090381426720),(1288,633898146676441616215547707565),(1289,9445818464106941382829),(1290,9408924972660719100111),(1291,140204578291884),(1292,35737685065760),(1293,4685909891719534927897),(1294,67077793128493),(1295,4686022496003333521457),(1296,83015275585544),(1297,105007051874342),(1298,454914145604223049),(1299,15905800284),(1300,8255144021),(1301,218254266122244),(1302,50583239565348),(1303,9445602263833211363488),(1304,16845873244),(1305,1080989268317151304),(1306,3579060193706555678737),(1307,328801260268757017),(1308,6174548021),(1309,201764276387884),(1310,10133700633),(1311,8412616117598292582454),(1312,67076383940677),(1313,77077581330138582339649705),(1314,9445818460806795624557),(1315,508960089106333704),(1316,4169401049959085973529),(1317,508963389318815791),(1318,8254881845),(1319,508960089106333764),(1320,495452588020785190),(1321,7248511061),(1322,4169455102501000265774),(1323,10804731912),(1324,12685058222),(1325,6174695484),(1326,50583239688252),(1327,46733808017444),(1328,247715573369208839),(1329,314473646348514927369418973228),(1330,30240126844950),(1331,391851654179504150),(1332,8560320698775009263749),(1333,47833453846550),(1334,67077793423452),(1335,3726571094801937383449),(1336,7674638263316085088398),(1337,6174507061),(1338,72845455256526777146785932),(1339,1031445275444158597),(1340,1126024165952250003),(1341,4868332964281059952611038222991496),(1342,936832844864536709),(1343,999917878962200726),(1344,124258908332187),(1345,67077793030189),(1346,4649007398023202455628),(1347,292766963879641105),(1348,15301746797),(1349,9445746397715198877729),(1350,1044961022799282285),(1351,972895731307806868),(1352,59380406312996),(1353,508962288129548305),(1354,9445818464106941358256),(1355,13825794191),(1356,328789163828887577),(1357,60480052420678),(1358,495452589698629654),(1359,508946894765039624),(1360,4685981958111276752969),(1361,106115691372716),(1362,117657945956485),(1363,77077544414117043620905126),(1364,8302007728900404797638),(1365,1013430327178879174),(1366,972895730301067411),(1367,9408965501208202059959),(1368,55528894382085),(1369,12953559214),(1370,60480052568102),(1371,1144046262788087982),(1372,38387490413869084560539692),(1373,3800452665382795665449),(1374,8781695141208258961583),(1375,67627347927110),(1376,77379554481080115515695264),(1377,77380144799411771631329440),(1378,77380144799408473029337248),(1379,9445746396066469306528),(1380,67077793423420),(1381,1071983720074371111),(1382,508946894630821896),(1383,463926292795432998),(1384,131398552535110),(1385,56630687752199),(1386,14832099388),(1387,1013431976379195542),(1388,463918595878494230),(1389,1044962122310688903),(1390,32946549349750620708782124),(1391,69826572509278),(1392,1153061708313157822),(1393,77380661366797577248817318),(1394,8302021240249378193558),(1395,9408852906269715513494),(1396,8449626707038779580580),(1397,594280436058770428981498159121),(1398,508966136420106257),(1399,68009493737162027396350088),(1400,495452589698654246),(1401,70126220906302428157116551),(1402,9408852906269715611798),(1403,117659959222405),(1404,572019282331623472),(1405,1148555358832672879),(1406,1080943079768596521),(1407,1017928977191755954),(1408,8117414159882596286597),(1409,56631627399206),(1410,1148550412104114353),(1411,72846304040972138493051015),(1412,6494006103054195196039),(1413,53329065615377),(1414,8892375604550803497161),(1415,1071984270167023814),(1416,1080969466973855761),(1417,8855301925678172479529),(1418,9445881516150320775340),(1419,30226466255621554296102916),(1420,34156176199688195116933124),(1421,1130533264211607716),(1422,4624934147632545862865663305187476),(1423,250093509938992619872183500836),(1424,14647138180724011745284),(1425,12952436760),(1426,9408924968811891458255),(1427,508929300297359377),(1428,454896551270432809),(1429,544757998046121431976292982854),(1430,508962287257034793),(1431,4169401060404647960601),(1432,14315051745353585434628),(1433,6107603004),(1434,3136320334185749331972),(1435,508960089106317320),(1436,508960090381459488),(1437,46733808074805),(1438,31131979875570177766735876),(1439,53332622876704),(1440,1787959290313760772),(1441,4685981958111746252841),(1442,1837530776884428881),(1443,283757015711555592),(1444,12147925126),(1445,15053115173532311601228),(1446,463924644199129120),(1447,495452590638030889),(1448,3173083187703512612868),(1449,4648863265240792809516),(1450,19042611016973841802141704),(1451,508942496047636512),(1452,6174761020),(1453,981896878684758151),(1454,59929558425677),(1455,30238717452307),(1456,9408924972110828871846),(1457,4295409716),(1458,47832917008403),(1459,34088551653395),(1460,463926292661289037),(1461,53332421550148),(1462,572010485097603104),(1463,106115690905654),(1464,65893393982526506367336588),(1465,3800421132488084480022),(1466,105559626096665),(1467,6174507067),(1468,122604070322238),(1469,117110136283270),(1470,463924642386993193),(1471,990910679573217461),(1472,9408812373322977894601),(1473,30224768984008543076139012),(1474,69822679752751),(1475,15089684372816524361732),(1476,1085497268072390852),(1477,3726625152843020312601),(1478,391843407506776071),(1479,7674750854956036792453),(1480,131407545245776),(1481,69823350923296),(1482,12953329680),(1483,9371594577066536214561),(1484,9408924972660920205478),(1485,328785314934104086),(1486,40134926139417),(1487,572019282331623504),(1488,62129185767492),(1489,53332018855968),(1490,69826572492860),(1491,2361457992901419450412),(1492,1819489987478298665),(1493,923346238124064922),(1494,508962289740324900),(1495,62129185759317),(1496,125351909662805),(1497,33853465129440271045066768),(1498,4648867771589467684908),(1499,4648867771589669011500),(1500,14905216937577322717223),(1501,58035376132517817715196052),(1502,6778396717),(1503,33853243727977340482420752),(1504,9445602263832203878449),(1505,69825297096763),(1506,564567156693471051244407005344),(1507,571992890025566240),(1508,67076987822125),(1509,167679415926828),(1510,33852284393686771224117264),(1511,2576143337577404545406726624821264),(1512,1040453574143418569),(1513,981902929958609095),(1514,999917329072070806),(1515,22542136057861),(1516,25994783138088232987705348),(1517,105007051849766),(1518,4685936903971114770473),(1519,118209782145156),(1520,77380661380308928101482672),(1521,1040457421158686884),(1522,69826370846779),(1523,77077913200375332196450464),(1524,59380540940356),(1525,633902378027517761154866208951),(1526,247725470584791078),(1527,161085299392611),(1528,55531578957860),(1529,6778691661),(1530,6174548027),(1531,12282404928),(1532,454914694219014180),(1533,132504104681649),(1534,69825297129531),(1535,572024227247915055),(1536,9445881516150925017278),(1537,8781695141208057897161),(1538,9408924972110828986569),(1539,56631627014151),(1540,990910129817288852),(1541,220698924347031577),(1542,360328107062009881),(1543,1819489987679658030),(1544,436889300592959505),(1545,572024229395554336),(1546,990910129817288885),(1547,69825297080375),(1548,8892375605650314944687),(1549,77077913371529712034717846),(1550,972895727079120967),(1551,972895723387936791),(1552,554664240915893805352257519766),(1553,572024229395554366),(1554,1148548762098712766),(1555,490947890895298597),(1556,124801348304932),(1557,77077913371529712034717864),(1558,7969961829224622252167),(1559,9445881521098123042988),(1560,999917329072046230),(1561,314465183056012789434441646124),(1562,52232909922372),(1563,1148550411030372524),(1564,454903699236659205),(1565,463901000940683272),(1566,463926292258414633),(1567,9408924972109419585729),(1568,72846304000439192561197192),(1569,68916741670855888258367620),(1570,463926291520200745),(1571,50581561843748),(1572,1824027674583752780),(1573,1783495277937418316),(1574,906210194089666827543604756526),(1575,62129185620016),(1576,9408965499558397796542),(1577,436900845800652817),(1578,999917328870326343),(1579,999917328869679127),(1580,70126220933327874010955926),(1581,564557484106178380711456882836),(1582,7248511067),(1583,35737349496864),(1584,574473094970082794893887996036),(1585,8560262142083443769477),(1586,574473094970082798742581878982),(1587,7969952822025031950483),(1588,463901001410486308),(1589,77380661420845722727334094),(1590,65289669010057028514799751),(1591,67103352950434537419497510),(1592,139654822863034),(1593,8191327264457543311495),(1594,8523395679932774531204),(1595,8117490733720645304465),(1596,9445881521099398168751),(1597,14631403599),(1598,436892599463739424),(1599,3800484178484821090336),(1600,55531914502217),(1601,12027664488512367419431),(1602,2990405),(1603,277331515718200808123054522372),(1604,463906499438460975),(1605,463901001544548359),(1606,2089231806845254059076751080964100),(1607,56631426162767),(1608,2555860939762476901350322098241609),(1609,77077913394053208803508400),(1610,1148538315999994054),(1611,88255311515560969450618884),(1612,55531511914501),(1613,77077212210541897152167974),(1614,67077457584181),(1615,1076486768202145926),(1616,1013431426489106636),(1617,8302007727800893161668),(1618,119859250946199),(1619,33853944789819433645621292),(1620,436900845800595473),(1621,571992890830938144),(1622,77379554490087314904653984),(1623,1035950524204638342),(1624,905307647540011140),(1625,122601385640006),(1626,55531511914569),(1627,508962288934920252),(1628,1148550411634352305),(1629,454910296508121096),(1630,1035941177416278153),(1631,77380144830940816776732848),(1632,8191327264458147291289),(1633,131404995559591),(1634,508960090515644448),(1635,1035950523265114246),(1636,508963389319012425),(1637,463918595744276548),(1638,30225949719762040749342724),(1639,990912328840544404),(1640,12684615772),(1641,8892375604550803300525),(1642,69825498619964),(1643,508960090515800137),(1644,1085497268072390820),(1645,972895731307823254),(1646,572019281391935567),(1647,1842020078028251140),(1648,232759931426677612220204130308),(1649,161084493905996),(1650,454917444139032612),(1651,8449622216635707965641),(1652,1013430876867567764),(1653,508946894630887441),(1654,1035925232349929606),(1655,77380144848956865694474416),(1656,508946894765105169),(1657,50581897322528),(1658,4021845122213212553269),(1659,77380144799411771564171424),(1660,6376087637),(1661,391858252256043033),(1662,16040583295),(1663,1126026915805282482),(1664,508962287592579113),(1665,990910679573217413),(1666,53330676228118),(1667,77380144799411771899830473),(1668,990910679573143685),(1669,77077913344508114605703313),(1670,1085494518957596873),(1671,9408884439714182586569),(1672,9445881521099398504670),(1673,66498963782546636447826053),(1674,8302025743298712903840),(1675,1085491219885859020),(1676,9445881514501254799550),(1677,9445881516150522241214),(1678,70126147096801536703266948),(1679,8449581680390569533588),(1680,574468863618817452035002777672),(1681,8707908163812835532964),(1682,77379554490087314904318097),(1683,972895731106570390),(1684,4685909894469454929945),(1685,972894631594926228),(1686,9408879927867479834831),(1687,436884902143926289),(1688,69825297129527),(1689,9445746397716005126337),(1690,8302007727800557535380),(1691,999917878962176135),(1692,4362526773),(1693,972895731106242695),(1694,328798508603850769),(1695,77380144857964063808102545),(1696,572010484829003831),(1697,70126220505415531538866201),(1698,77681453772958617790742664),(1699,72846340893922941463986312),(1700,66498963782546636447826065),(1701,1130525566757953671),(1702,68010268698602297154412704),(1703,8449622213886123122823),(1704,69826572509246),(1705,8449622216635707891860),(1706,8449599694788474871961),(1707,77380661308244735987212496),(1708,990910679572709523),(1709,8892362091551219982469),(1710,16108069005),(1711,1031441426146336915),(1712,77380660758732454125559833),(1713,7969714099905612644361),(1714,7969714099905477402633),(1715,571992890830938160),(1716,9408852908469007302810),(1717,65289669010057028514816133),(1718,8781695141207319584934),(1719,571992890495352854),(1720,508967235931873297),(1721,131957301805245),(1722,999919528296767623),(1723,508967236401635369),(1724,35737685082148),(1725,1040449724912705683),(1726,7674768869354546274440),(1727,8892253978219376681096),(1728,77380661380308926490812592),(1729,1062977070777794597),(1730,1049465172316979241),(1731,70126220906302428560302216),(1732,534855084371945943980223701127),(1733,77380661380308926557970608),(1734,569519521424225367597751271558),(1735,999919528296767638),(1736,72846340934460285912645768),(1737,13503584177088541343783),(1738,1144037465621381325),(1739,37936372719621),(1740,98967322140813),(1741,436884902144024601),(1742,423386197419933718),(1743,1013422626436186257),(1744,12281446452),(1745,10805780496),(1746,38386715538020300621275180),(1747,71335183677961894102401192),(1748,88859848212345678522023942),(1749,79171347292193),(1750,83569393803297),(1751,53332018757692),(1752,959366236768223379),(1753,423386197889835033),(1754,121510330745036),(1755,14832804046),(1756,67076383744045),(1757,279805279438555332391464910852),(1758,8302034750497363517593),(1759,8449626711987856973988),(1760,1022440824767094985),(1761,1764713253186938012756388855562244),(1762,50581561778213),(1763,131957436235919),(1764,50581092057133),(1765,391858251249369095),(1766,88255274414892394825711620),(1767,72846562344937562689806512),(1768,9408852905718818726041),(1769,436900846270357521),(1770,184668477859242001),(1771,1031442526463664276),(1772,1071983720276877513),(1773,490936345016475718),(1774,4686022496006085025847),(1775,1153061699789250623),(1776,62129655373872),(1777,1130525566690705558),(1778,77077802650529023699435670),(1779,69826371133527),(1780,71637415024765417651994760),(1781,423388948615282714),(1782,8449599694789079015572),(1783,8560320698774741164228),(1784,9445746396616225054880),(1785,572019282331312175),(1786,572010484829118496),(1787,436884902009765913),(1788,53332018692149),(1789,8523364151435908554902),(1790,9408924968811555397777),(1791,1153061707239112827),(1792,463893304023654407),(1793,463901001746030614),(1794,77379554481078465979482257),(1795,47833453633555),(1796,463918595274121235),(1797,2662693),(1798,2271751207637107473949635981131780),(1799,33539064520742),(1800,56628540219439),(1801,495452590436966473),(1802,495452590638293065),(1803,47832447000584),(1804,77380144799411771899814089),(1805,6644531285),(1806,51682885181459),(1807,9445746396616225063105),(1808,1085491219550249153),(1809,31133160660864922755940356),(1810,88255274419400942658322436),(1811,4649011904371877331020),(1812,66498779337646440900501652),(1813,66498779337646440900370566),(1814,1148538315932745878),(1815,47832447107091),(1816,67075914219597),(1817,13503584176538181550119),(1818,572024230469156911),(1819,3689691127350883926025),(1820,14315123789751604518916),(1821,423386197419933721),(1822,139652338819167),(1823,1080917243191697440),(1824,53332622876752),(1825,34156176177170197047123974),(1826,9408852905719624155286),(1827,9445818456959444689056),(1828,53332421533776),(1829,62127776063527),(1830,67076383842349),(1831,84023517582450822507331602),(1832,999917878961823879),(1833,67103352950413652806238343),(1834,1040455223679312073),(1835,69826371084375),(1836,2069045966237253913933491984211972),(1837,38386900045993434027507756),(1838,4027015221),(1839,123709689569425),(1840,1022438075987951764),(1841,53332622811168),(1842,240187571441019956135555612716),(1843,117107988676740),(1844,815249400700108948),(1845,1144037465621504206),(1846,463924642588180487),(1847,1071983720276615337),(1848,8892402627796626940069),(1849,21761550277852453192908804),(1850,508967237542551600),(1851,572017632325853246),(1852,51132995616845),(1853,436896997912944708),(1854,9445602264933595480209),(1855,60480052158502),(1856,495452587550883862),(1857,495452587550908438),(1858,572013781216305199),(1859,999917878961954963),(1860,55528894382121),(1861,77379554481079565961142425),(1862,999917329071923353),(1863,3542193746401240399948),(1864,58337533764408135539343493),(1865,631421661064923781390836826246),(1866,8707908163811694452869),(1867,38386826250011039647588405),(1868,572024230469533775),(1869,55531042127945),(1870,64987179116064012466552977),(1871,1783478785128718412),(1872,13503521126143398363185),(1873,9408965508355497320620),(1874,27203967239142594794635270),(1875,8449599694788474642580),(1876,990909029500002437),(1877,391847256133115929),(1878,6510256210),(1879,69825498636350),(1880,963883583378350217),(1881,328789163828871185),(1882,10847144917140509089798),(1883,454892702644117512),(1884,1071984270166999175),(1885,391853303446970393),(1886,30830929165428868883472390),(1887,3800484190580187258921),(1888,4095641109555126394930),(1889,463904850171043881),(1890,463901001410486280),(1891,1085493418036633764),(1892,216195324652494865),(1893,38387490341792246518718486),(1894,3959873589),(1895,28715419661567709145317420),(1896,3763527634444456624153),(1897,103912372576357),(1898,3210048751038498021398),(1899,3800421132487614603289),(1900,549493036447842323),(1901,14647264289761727758386),(1902,348491517758056674844917771386238482727081),(1903,51682885427219),(1904,495452588557656105),(1905,9445746397715535364256),(1906,815249400767217812),(1907,391851654649405465),(1908,4685936913316963606569),(1909,55531914371117),(1910,70125630574459423940616337),(1911,31131795439656287464644612),(1912,27203708975713965023117358),(1913,10773348929249242054660),(1914,25993934493259411985842180),(1915,436884902143983641),(1916,161082346160172),(1917,17531343052985563626119172),(1918,7248502869),(1919,1004372540053184550),(1920,463904850170945558),(1921,328789163828871193),(1922,38085295888475773427105836),(1923,1035941177416278183),(1924,34156250045217882449068076),(1925,53332018733109),(1926,508963389520125993),(1927,8523710524),(1928,38387564173822132165812249),(1929,572019281995767863),(1930,2089330851720652032669765043535876),(1931,314470321470447075264389660716),(1932,4503229787095153064152411465392153),(1933,572010485164728400),(1934,4685981954812607651913),(1935,508966136688746544),(1936,14160724053),(1937,1035941177416278159),(1938,14647043587536429703177),(1939,17531453733450004876681220),(1940,810742502202318997),(1941,53332622925904),(1942,55531847458889),(1943,549493033964593171),(1944,3959857188),(1945,14647174208971610841094),(1946,572024229798355023),(1947,454910296508039221),(1948,314465485176787228646323568644),(1949,6107603012),(1950,55531444805705),(1951,25993897608793307228454916),(1952,35738289135648),(1953,15100813376),(1954,727939572700690847966047551493),(1955,463926292795170823),(1956,1787959290783539204),(1957,69826370871355),(1958,572019282398552126),(1959,69826370838587),(1960,483381),(1961,2324505951910792208401),(1962,40134926082070),(1963,549493036112338963),(1964,67077457748045),(1965,572019280452378672),(1966,360328106927792153),(1967,8302034753247350694033),(1968,283753167957860360),(1969,143617668984422448746939432964),(1970,508942496182009897),(1971,247613700556333186100230242310),(1972,3800452665381587591190),(1973,7248535643),(1974,1837530776884461600),(1975,7248240693),(1976,571987392802971689),(1977,27203708975711765798461486),(1978,508963389520388169),(1979,508942496182009901),(1980,62126769553453),(1981,62129789599789),(1982,436895898468458528),(1983,574473998380395573308752715798),(1984,30829748429675369062522886),(1985,67077793497165),(1986,52232104517700),(1987,108308271325257),(1988,382846105198592005),(1989,1819524072808636460),(1990,572019281995808830),(1991,10773348928149529100292),(1992,508946893221715985),(1993,67627347927078),(1994,4685981958111276490793),(1995,27203967257159742351622150),(1996,15052980065543490486348),(1997,1787976884513071108),(1998,56631426015279),(1999,11073413173),(2000,47831507476487),(2001,12282175528),(2002,62128782958640),(2003,4649065948117497135180),(2004,8560329705973257527431),(2005,123616465476733266517180420),(2006,62127776309296),(2007,123709890969806),(2008,110621361578704934185320486),(2009,441403896880578610),(2010,69825297244231),(2011,69824827506767),(2012,15101305038),(2013,29017540436006924584230928),(2014,3557064723),(2015,40133852315655),(2016,418877101442646084),(2017,1044962114592628775),(2018,3726535069854014488582),(2019,77077839584549018143350918),(2020,4095641094161963606038),(2021,10773389486384832880644),(2022,59929625272356),(2023,382838957232398341),(2024,123616428434603792144596998),(2025,6815166954715201037145109479039009),(2026,508958989997170729),(2027,8855504629451168415892),(2028,9445881521099196784812),(2029,3431477246563149266988),(2030,72846304040972138493558980),(2031,9408924972109151125670),(2032,123705863905296),(2033,454917993894920229),(2034,2271877491727505767392287643779116),(2035,7248289851),(2036,4648867771589668995111),(2037,252556090025577527100190015492),(2038,62129655373895),(2039,222855504012178968679329153063),(2040,35737685041193),(2041,311980235037594166445973274646),(2042,1837538475210555468),(2043,20937105661722705870220209271324483606),(2044,490917101146767368),(2045,3763586205431351590988),(2046,314454301432251563378183651334),(2047,158883322904620),(2048,508966136890007593),(2049,1148550411634647238),(2050,77380144799410672119685280),(2051,807160482324201356930176049158),(2052,1783487578738401321),(2053,217709544120398),(2054,71335072983970160288530573),(2055,30226281806193013062418436),(2056,30240126869509),(2057,50582702825532),(2058,7248511027),(2059,272377942098461808596523040772),(2060,9445881521099398504638),(2061,77380661294669605875671081),(2062,906210194089666827543739220009),(2063,495452588557590569),(2064,77380144848956864352297136),(2065,8560226109437797523465),(2066,508967237542346769),(2067,30225285519868054475153412),(2068,990879888884990013),(2069,1085491219885859022),(2070,132506252427473),(2071,436889300727111688),(2072,4169450593402942365729),(2073,436891499952111624),(2074,436889300593090577),(2075,4169401049959085973521),(2076,1085494517682479270),(2077,851279296895164548),(2078,8560320698774204096645),(2079,314473646016437503046470606892),(2080,247613700556333182251805229060),(2081,100061396803607),(2082,436900846203306001),(2083,35736879570961),(2084,38386715538020300755558444),(2085,391835709717291015),(2086,8301971678658546483336),(2087,68010120926460533521105029),(2088,4685981953712290521136),(2089,4169401049959085973511),(2090,14905478154053499658272),(2091,9408884439714383716527),(2092,270245118056177705),(2093,122608030015634),(2094,619038331847659695132846284983),(2095,328789163828887559),(2096,584377824689800799288105926788),(2097,70125372315538792245166215),(2098,40134322102289),(2099,40136536694801),(2100,1130507972356915350),(2101,70125556787483129102409863),(2102,314470926228392185669124931588),(2103,508967235126427693),(2104,2069028632356399463574783756935207),(2105,38085258954455229361668140),(2106,29140413915141),(2107,70125372288515545213755527),(2108,4706034071859284243751928628248601),(2109,65287897906426778783719557),(2110,8228238769199743402124),(2111,1842034374364053553),(2112,553978492522766369),(2113,8892371099301371805897),(2114,10847144912193109417993),(2115,77380144830941916288123055),(2116,1736791),(2117,1040433780786299047),(2118,571992889958408224),(2119,14905541230836763238432),(2120,8117526762517664243845),(2121,1040457422299799716),(2122,62127776047141),(2123,92368640671769),(2124,9408681751339047633046),(2125,941362284558057497),(2126,1031444175731146949),(2127,436884902144081945),(2128,14315123807345938309124),(2129,14905541204448148529184),(2130,9224371956932157210771),(2131,123160269340877),(2132,7674732831760427630725),(2133,51683154124822),(2134,69825095983126),(2135,66498963746517839428862085),(2136,756683909819277361),(2137,131406270963909),(2138,55529364168745),(2139,454896551404675113),(2140,10773348923201055662093),(2141,125348016988201),(2142,900799096821628960),(2143,1126024166355148978),(2144,105565935550637),(2145,572010484829044787),(2146,33852284393686771089858576),(2147,436889300727177233),(2148,77380661420846272550281435),(2149,12684009522),(2150,3800421130838347161625),(2151,752156666665238569),(2152,5192925804921273132636621099106478),(2153,14905541203348301398060),(2154,88859811120687052333850660),(2155,8449568167941815607444),(2156,4649079440771954163756),(2157,8117526774614708363417),(2158,117108257234996),(2159,15089828488003660734473),(2160,508963389520404559),(2161,436889300391763993),(2162,906210496653181138927253831743),(2163,110621398472192531379150926),(2164,990909029500354713),(2165,1062975420302393508),(2166,534852968530387177593373868164),(2167,689131017068421252),(2168,900782054391398432),(2169,117112150016204),(2170,114906549305452),(2171,572019281995980887),(2172,8449568166842304110745),(2173,97926681115946059326627910),(2174,2028481149447986733830678185058374),(2175,1130534363857469606),(2176,77380660758732454326886425),(2177,436896996973273113),(2178,69218862422772157221511304),(2179,59380405968901),(2180,3800421132488487018521),(2181,56629077106735),(2182,7010587004608040738951),(2183,132505782591689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x444654e82f70cad 0x1532889c7051c25 0x44c7738a9d0e96 0x267e160899ea22b) (w 0x1df41de80630865 0x12642e88e27105a 0x33ec54e854d0a12 0x38241fa811315a6)) (q (w 0x2a760d9888e905b 0xe7a88bc3711a85 0x1b444a511986e6 0x44761448f02a237) (w 0x447e0de83e30c85 0x314a890cbcb0525 0x12ac3684c5382ee 0x41a42ad82670cbe))) (q (q (w 0x448e3b187650e2a 0x16f2892c3bf13f5 0x58c23b86030b1e 0x37ea2dec0cd02da) (w 0x158c2a94603824e 0x28441114dfb8bb6 0x1cbc3988c190cc2 0x1af465c87610e26)) (q (w 0x37ea893c38b0ed6 0x61c30951298e2a 0x31643ae8666a257 0x44be2d38740a25b) (w 0x44c6288855d0aa5 0x4e2899c177150d 0x44de2ad91358212 0x34ca587c6bf161d)))) (q (q (q (w 0x318c00751398ede 0x44f64ec8522a277 0x117c27386d51ce1 0x4c0ff513f843a) (w 0x3d8e0e28f62a283 0x1a528a1c6871939 0x1c2c2a3514588e2 0x1b82647cc8f091e)) (q (w 0x1440f751478d12 0x22628a4c6630cc2 0x315c21a514b812a 0xafc79f514d8276) (w 0x4f4170803300c6 0xcc09e4f3f826e 0x1c3c1618f66a29f 0x45460b8885c9ecf))) (q (q (w 0x14418451539126 0x455e2048552a2ab 0x11928accaad001d 0x2fa28adc4a108f2) (w 0x8ec6d3515d877e 0x158c8ab4da78c7e 0x3a1c89d51578bb2 0x158c26c840918e6)) (q (w 0x67c51644d98bb2 0x187c8458668a2bf 0x446e88d8138a117 0x176465651618212) (w 0x1c643344cad8ac6 0x1c642a951638aa6 0x11942ec8d24a2cb 0x2b9657284649a4b))))) (q (q (q (q (w 0x17928b3c0090259 0x45a62ac85570b22 0x1982210c5510841 0x396a8b5c6c7082a) (w 0x32a8b6c355069a 0x21c42e516f8322 0x400c02884d6a2e3 0x41661ab9058a2e7)) (q (w 0x7fa8bac6870e85 0x168422e5177845a 0xcc00a8b34a2f3 0x4dc09e85270a46) (w 0xd401b8654a2f7 0x3bc28becc070276 0x33a252eca5d17ea 0x4a40734ef18206))) (q (q (w 0x154a8bfc51905aa 0x25446651818e3a 0x25446f5183919e 0x2bae2678aeaa30b) (w 0x461e393872514a9 0x4ba8c4cf090dbd 0x5c4543518b81b2 0x14242e58920950f)) (q (w 0x1c248a18644a31b 0xd4c17282e1032a 0x24962f08924a287 0x35ec2b38d3b2275) (w 0xcd43e54d3b881e 0x100459a8335900a 0x1f9c11581fea31f 0xb143e551918336)))) (q (q (q (w 0x1ae42e9884d05fa 0x2f628c7c095231e 0xbfc17c803701a6 0x7347088f9d1d8a) (w 0x176c4a08dfa97b3 0x46561a9839ea327 0x183a8cbc5650c29 0x15f42a351998b6e)) (q (w 0x11bc7e0519b8a12 0x46762398e8e9f83 0x25124acc9590b9d 0xa248a3494586e2) (w 0x14ec2ce8742a33f 0x3a346638556a343 0x331e2b08511024e 0x46861db862b2341))) (q (q (w 0x26626a6c5b91a99 0x12cc6f251a38926 0xfe432b51a5895a 0x141c29141d583aa) (w 0x46a620f855aa34f 0x2b028d5c4a1083d 0x296c2914ac18b6a 0x1db42ed919694b7)) (q (w 0x46b66248f8aa32f 0x3c9609b8f250279 0x2f925e5cbcb051d 0x1a2c4954be586ea) (w 0x4b42ad51af8772 0x194c6418650a363 0x31762d08c5c9907 0xb828d9c7770ec1)))))) (q (q (q (q (q (w 0x294a8dac7090e72 0x2a4455851b78b4e 0x16dc29d4a91834a 0x46ee2ed8ad6a373) (w 0xf9424084750199 0x17542d78610a37b 0x47063438a02a37f 0x359a778c5b71de1)) (q (w 0x287e3918371143e 0x1cfa8e1c0350271 0x40a63438d5d2052 0x14da8d7c5ab235d) (w 0x1c8c53651c58aba 0x471e344883294db 0x2a0c1ab81a31335 0x16745bd85389337))) (q (q (w 0x472e166871ea393 0x396a574c23315d1 0x195c6a88f83049e 0x14247b58546a39b) (w 0x132c2e085f0a39f 0x46e62b591b8a3a3 0x34da8e9c5d91a6d 0x63c4ae51d58baa)) (q (w 0x1cc476e866092bb 0x1af433987130e5e 0x152a76ec7691a22 0x166423251d78e0e) (w 0x476630f84150e3e 0x2eec320866b1ae5 0xf8c0de911f0616 0x2a028edc61f061a)))) (q (q (q (w 0x42fa8eecdb10a2a 0x37bc4f451df8e5e 0x6fc010844e9bdf 0x27a431e823d08f2) (w 0x3e943558970847b 0x47863838a2488f3 0x31fe30d8f9d18fd 0x3c524b1c9630a41)) (q (w 0x17da78ac06300b2 0x479626091e38b52 0x39d28f3c415161d 0xb429b51e98512) (w 0x33425380c2805b 0x47b634b863ca3d7 0x46528f7c28903fd 0x1c2456451f18512))) (q (q (w 0x47d615f8d78a3e7 0x47de25584af0ab1 0x4ea61dc06d1875 0x45328fcc0590072) (w 0x2aa28fdc5bf00da 0x94c7824aa9882a 0x3c1630d865512aa 0x1192802c5b52009)) (q (w 0x47f65629005237e 0x47fe118822b0749 0x2522530c05914c1 0x37c0b1520186d2) (w 0x163c0ac520381b2 0x3e667cc85f28b1f 0x3d8a633c51518cd 0x124c75e5205869e))))) (q (q (q (q (w 0x481e1278b529d7b 0x1352904c5b71aa5 0x13562fb85f3091e 0x5b2905c5690c1d) (w 0xbea19dc1650676 0x11a41e7520d9fe6 0x48462ea8d8ea41f 0x14d27eec40f1fb9)) (q (w 0x3dc29a52138b66 0x46e607b91b8a42b 0x14d2905c5b72415 0xb9290bc51501e2) (w 0x3a90cc229044e 0x2f8206dc02901b6 0xcbc2fb521b8ed2 0x1a6c810521d8b4e))) (q (q (w 0x487e0908556a043 0x147c2ce89a30a69 0x34d61ee8d349347 0x344e23085b91a25) (w 0x2ba910c0f30291 0x1aac7ed426d84da 0x48962568a7ca447 0x47f256acad50c25)) (q (w 0xa7c36a51fd8aba 0x276c80e429f8df2 0x489e55983b4a03b 0x1cf2914c2c51ec5) (w 0xa2c76451e1a3c2 0xdd41bb8ba69d93 0xa7e14f8702a457 0x463a916c2810dd1)))) (q (q (q (w 0x139c65f4bd997b2 0x39e16b80e6997f 0x107a16bc6971711 0x9b26bacc951aea) (w 0x164515426d8966 0x25445f522f80c6 0x15942b588bf9182 0x14442b085529183)) (q (w 0x400c8b9841ca463 0x48d63b58d10a467 0x24ca91bc3ad02c5 0xdc491552399282) (w 0x12942509238a457 0x48ee1b8874ea473 0x43ea91ec6991711 0x186c5d0523f8ffe))) (q (q (w 0x322e2e98c8aa483 0x187c33682670cc9 0x1b3e36786d3081e 0xcda921c0831961) (w 0x117c6ca5245858a 0xf5404f84889b2b 0x13d433e8d3e813f 0x34fe15a8e7c87ab)) (q (w 0x1d4273ec66b23cd 0x125421750e5a1ca 0x479e2e484b90e9a 0x10bc21b8037080d) (w 0x492625c85f0a48f 0x9fc4b8524b8b92 0x249c4a6832b0e7a 0x106c2ab427f8e46))))))) (q (q (q (q (q (q (w 0x32ae0ba8caaa49b 0x441603d840d2209 0xf5c28a80ef0a71 0x3bee7758efaa49f) (w 0x399a4dcc0f71371 0x16d423252518202 0x18ce1168632a4a7 0x9fa92acf9d0e9d)) (q (w 0xde292bc5f302ea 0x95c5e1899906aa 0x1fd4391875112e2 0x1dbc8025259901a) (w 0x497611483a2a4b7 0x3022635c72f18d5 0x1dac600525f87c6 0x498615c84889803))) (q (q (w 0x183a931c00b1285 0x9ac3695265830e 0xf645ef8822a4cf 0x2c0798d12a4d3) (w 0x12041f2526b8306 0x27e474d526d804e 0x323a4fcc3bf0d12 0x110c65e4c8f891a)) (q (w 0x2792221cd270aae 0x416265ec5090a16 0x4f2937ca1d0e12 0x40342445271931e) (w 0x21dc5758888a01b 0x4514642920ea4e7 0x321600c822f0c56 0x43945e182571475)))) (q (q (q (w 0x1c8c2e58e57124e 0xf2e00a83ca9787 0x314620e84a918a1 0x38160c385b71c09) (w 0x198a93ac4131f51 0x417418089b124ce 0x49e61828788a4ef 0x2af493dc26b0611)) (q (w 0x2c3493b527d83d2 0x12ac19c8465083a 0xb3430f86650612 0x145438a821f001a) (w 0x49de28d80e10a32 0xf94841d0830d3d 0xba4320863f08fe 0x87c005861f20ba))) (q (q (w 0x146c28c85150e2a 0xc0493b86628a37 0x1072180c61f0a36 0x2adc0948465161a) (w 0x199433183090956 0x285c1a08733001a 0x187c16683010e3e 0x420a28dc21f0442)) (q (w 0x24a4320863f08fe 0x146c93c80f105d6 0xc0438f8a810e66 0xc06166861f043e) (w 0x18fc11f80ed05d9 0x187c0f482230372 0x499a28dc301059a 0xbac3ad863f0d32))))) (q (q (q (q (w 0x49f4184871f0446 0xc0416680d901ba 0x146c33186650956 0x8fc1764b0d8c3e) (w 0x242a82ec1b90c7e 0x226c71e89710a9a 0x10e421d860d2107 0x11842c98e2b13d2)) (q (w 0x1c7c3b9873518e2 0x42409480e1083a 0x415c18e927d0616 0x1a8c586905d0446) (w 0x199433183ed0956 0x2c00683010a36 0x2bfa180c2cd0c3e 0x118c17682230a3a))) (q (q (w 0x18fc20e89290d32 0x10ee00481bd207a 0x226404a897d1201 0xb340f6830906d2) (w 0x24a4772451b8212 0x2bfe00781bd207a 0x420c084927d0a36 0x146e18082cd0c3e)) (q (w 0x19940f481ed15fd 0xb3430f851b07da 0x417434f451b8602 0x190431f892907c2) (w 0x3c0de903d0876 0x198c3308abd03da 0x10ee18082cd0c3e 0x6f43f5927507c9)))) (q (q (q (w 0x118434f89e90c7e 0x187c50b871f0a3a 0x10ec35e8301059a 0x24a493a800e957b) (w 0x6e482e86410056 0x2bfe18082cd0c3e 0x18f437586ed0c19 0x16442c5846107ca)) (q (w 0x146c1a0871f0a3a 0x2adc18783090aea 0x49d40f68665009e 0x1a8c18082cd0c3e) (w 0x88c180800f0876 0x1832586caff157a 0x1c7c23285910b16 0xcf435f86eb0dda))) (q (q (w 0xbb428d85750d3e 0x190431f892907c2 0x2c3418781bd207a 0xb3430f8223157a) (w 0x146e57f843b0d46 0x13c007903d0839 0x7a4365927d0cca 0xc04166861f0a36)) (q (w 0x47b4232443b8876 0xd0438f8513213a 0x197c20e804f0612 0x30646698223059a) (w 0x107635f843b0c3e 0x7b428dc1bd001d 0x1646534800e8b17 0x19942c5c1ed0b16)))))) (q (q (q (q (q (w 0x10ec30f8301083a 0x3c0de8590883b 0x187c2c586628b23 0x19022c5c43b0602) (w 0x1c7c0dc905d0a5e 0xc2455b875b1362 0x7b4332804f24fa 0xc04166861f0b22)) (q (w 0x3a21dc58b0876 0x10ec20e9275207a 0x1076180861f0b16 0x10ee30f83010b21) (w 0x1a7a2c5c41b1f51 0xf8431f84650d7e 0x1bae30f800f0fd6 0x275c375851b0c81))) (q (q (w 0x19840f48aff0446 0x10ec18082cd0cca 0x1bae30f841d0b16 0x88c0f4831d0d3d) (w 0x18fc1f0846513ae 0x2bfc00781bd0c82 0x162c21d8301059a 0x107437584150c3e)) (q (w 0x1a744d887348603 0x45fa1a0c4610682 0x19ac45042eb85d6 0x13b4826441d8602) (w 0x411c18588da8877 0x10d2375c87d1156 0x10d255bc4cf13c6 0x133c55b887705b2)))) (q (q (q (w 0x3fc01746eb8dd6 0xc241a0871e956f 0x2adc00781290a32 0x8140ca86431aba) (w 0x278c1448a37076e 0x219c42f886510b6 0xb3430f808f0dd6 0x106c1f6866f0cda)) (q (w 0xc04335865d0616 0x217e0dc8e688683 0x1c7c0a987351362 0x146407687890612) (w 0x3b6166861f0252 0xe844708cd511d1 0x5644a18d9f02de 0x27423083691362))) (q (q (w 0x2ec060826e8f13 0xd7424187891286 0x190c1a4836514b2 0xf8407f8ab705da) (w 0x274076800f037a 0xb3430f830b0682 0x106c180865d0cb2 0x216a05dc41d08c2)) (q (w 0x2172060c87d24e6 0x15e40b281870dd6 0x22c2076c3030aaa 0x1b421781870996) (w 0x2d5c46d434185b2 0x183444146eb9156 0x10cc25b84cb0682 0x5940b786eb085e))))) (q (q (q (q (w 0x4ec16c86ea8683 0xc242a8834085b3 0x164c1a4877301da 0xbb439785990b1a) (w 0xedc936802b0e3e 0x6f423286430a2e 0x19ac33682cd0c3e 0xc0432e83ed0cde)) (q (w 0x2ec185841d082a 0x4764175864281db 0x3b400783e50a32 0xc0433682cd0c3e) (w 0xbb2076c0bb0836 0x3b431b8d731692 0xc0433582cd0176 0x382c90740bb8836))) (q (q (w 0x303400c822d0356 0xa2451b839f1e06 0xc2c18488dd06d2 0x3b616682db0252) (w 0x38cc0d5822d1e1d 0x1fec401882b0f7a 0x3034370920f0976 0x190c3438a991e06)) (q (w 0x188c1448a37076e 0x4416d861f0c8e 0xc2c46e42eb837a 0x3b400782eb0683) (w 0x2ec45688eb10fe 0x188c20d841d061e 0x19741f6866f0cda 0x14242a540bb8602)))) (q (q (q (w 0x1fec40187d119be 0x6490784c30976 0xa2451b8f03181a 0xfb443f834101db) (w 0x22b4475830f11f2 0xc04337866d0c46 0x3c0c47642eb8176 0xd0604a88af1102)) (q (w 0xbae05d914b05d5 0x22bc4408a3711d9 0x23fc04a89088c6f 0xc0433580bb05d6) (w 0x223407688948177 0x19bc336862310ea 0xc3c05d851f07da 0x4e2076c301083a))) (q (q (w 0x1b8412981db0072 0x190c3fd86870f7e 0x30340ca8019241e 0x1b41db8a991e06) (w 0x220447686370512 0x188c17780ed115e 0x19bc336861f0c8e 0xc3c05d851f07da)) (q (w 0xc2c449841d0602 0x447c2c6881a81db 0x16ec29c41dba4be 0x36c48ec82eb87ba) (w 0x1c7c0ed800f0252 0x106c20a851116f6 0xb3430f80bb01da 0x3b628882ea8177)))))))) (q (q (q (q (q (q (q (w 0x3b423285e10e69 0x36c48ee855b0b32 0x144438f80bb0252 0x35ca076c61f059a) (w 0x6f488f82ed0906 0x1d6493341dba4be 0x156c3348309095e 0x76a175c12b03da)) (q (w 0x3c407641db820a 0x1c7c17581db001e 0x19ac166861f0a22 0x49ea076c0bb0602) (w 0xb34111908b03d2 0x2a1c43841db8176 0x76a175c8b511ce 0x3c416691dd10be))) (q (q (w 0xb64175458d8c3e 0x23d216cc87522a6 0x3b8c25b8d771eba 0x485c1db8577030e) (w 0x31c43b985930a72 0xcf407885150e6a 0x2a9c43a8893111a 0x2ec18286690d46)) (q (w 0x42408f830b05b2 0x19ac33780ed0b1a 0x29e419e83010cda 0x15da175c3650c3e) (w 0x18e401685390b6e 0xb34175802d85da 0x163408f851501da 0xbae07883010cda)))) (q (q (q (w 0xb3417583490059 0x163408f851501da 0xbae07883010cda 0x217a2c6c731154d) (w 0x426c7714637859a 0xd2416c8875030e 0xedc31c857705da 0x4242c985390a6a)) (q (w 0x19b40ed873518e2 0xb3438f80ed0cde 0xc0433587730c3e 0x14e419e802c8a73) (w 0x2ec180866d0b1a 0x187c166871f01da 0xcf428d82ec805b 0xb432d81ed2116))) (q (q (w 0xbac05d83010c6e 0xc3c30f82cd0e3e 0x32946cf82d8805b 0x35cc2dd853b0aee) (w 0xba432183490212 0x225216cc513213a 0x224c4508875223a 0xb641768195111a)) (q (w 0x76c11186cb061e 0x19b4166861f2116 0x2ec180866b0cde 0x3b92016c02d01da) (w 0x1b41448205032a 0x224c4508875112a 0x19ac33682cd111a 0xb411083010cde))))) (q (q (q (q (w 0x3b60dc8dbe805b 0x3b4185830f0059 0x4da016c61f07ba 0x40c01642d9a2a6) (w 0xcf64d89266805b 0x1b1c3ad90bf08c9 0xda4351897d11d2 0x11948ef92668a37)) (q (w 0x5bc77189128a73 0x35dc5ce87730996 0x25f445b891f11ee 0x14e425786c7094a) (w 0xb341b4830b0a36 0x1a8c016866b0cde 0x2ec30f81ed0cd2 0x223228dc3010cda))) (q (q (w 0xc04336866f2236 0x7b428d83090212 0x146e1878875059a 0x3c082830f23b5) (w 0xb6175802d0a36 0x2a042cc8e450e69 0x2ab48bf871f0af2 0x9ac52c41058a32)) (q (w 0x70c17686690612 0x22041a08a99032a 0xa2404a82cd020a 0x4140948898820b) (w 0x19b430f830f012a 0xb405d83010cde 0x4ac44c4105883a 0x42a48a980c084d7)))) (q (q (q (w 0xd245ab816f04da 0x3c0de82ed0c86 0x1b8425b868704d6 0xc1433486a31aee) (w 0x2ec33682cd0c3e 0x19ac14480950616 0xc3c180866f083a 0xcf418440c1820a)) (q (w 0x1540e184190cd2 0x6e410281ff001e 0xb3430f8195037a 0x9ae05d83010cd6) (w 0xbb41ae836503b5 0xb3408280c104d6 0x2252060c41d0512 0x30606083010cda))) (q (q (w 0xd9c3b085db0eed 0x1cc4184865b03da 0x19bc16681db1362 0x41618583010cd6) (w 0xc0433780c11119 0x30401688968183 0xe7c25d8e428183 0x1a8c1b48d770dc2)) (q (w 0xc40f686690612 0x225414482cd1692 0x14043c041db912e 0x1d6c232871f01da) (w 0x22dc71681050d8e 0xc24351836912fa 0x22bc5a481ed0cd2 0x187c0ed88ad012a)))))) (q (q (q (q (q (w 0xb405d866d059a 0x304180866f083a 0x22040958b488177 0x21fa082c09522c2) (w 0x223408288eb1eaa 0x30418780bb0212 0xb4180866f0cda 0x452c44b402d97ee)) (q (w 0x30657e8b128177 0x416334875d0611 0x87c3058ca502d1 0x40ec6cc81bf0912) (w 0x15dc84e85b50c86 0xb4091812b0aea 0x1994336884f08ca 0x14a0edc1ed0c3e))) (q (q (w 0x1224276808f015a 0x61415c408f8b6a 0xc9c1da85bb0912 0x14442ad875d0eaa) (w 0x1994336808f0aee 0x36640f686690d92 0x213c016861f0c86 0x1c7c3ad8308811f)) (q (w 0x9ae2dd8464815b 0x14c0ac80bd02d1 0x9ac24482b900e6 0x87c574808f0ad6) (w 0x190c81d8d99037e 0x213c232802d213a 0x7b430f86650cda 0x15e2039c00f03b6)))) (q (q (q (w 0x1c7418985751c8a 0x237a047c38b0612 0x2f648488af23e2 0x35c443485b91a91) (w 0x37444b0890911be 0x296a15cc0950bce 0x352443542eb86a6 0x35c4175859d0b4e)) (q (w 0xc062d38a5a85d7 0x4512187c09512c2 0xc04488433d9092 0xbae1a9830f05d6) (w 0x22f445291e91185 0x190a175c2eb118a 0x2742de91bd2076 0x39d41388b1110ca))) (q (q (w 0x22a447388db11c2 0x51c0a182b905d6 0xc9c33486a3028a 0x187c332866d011e) (w 0xb400781ed109e 0x11940ed8073112e 0x17f44a14073801e 0x14743b6852b185e)) (q (w 0x48c09583270aee 0x163416989fd0612 0x1a7424182231362 0x19b436480731aba) (w 0x187c332884f0cd2 0x3c23281ed005a 0x23e84e863c80e7 0x1b2411185750d3a))))) (q (q (q (q (w 0xc243b082d30cb2 0x187c1c5876d20d2 0x76e84c82228247 0x19bc5f19057035e) (w 0x15d484e83270573 0x104c0278123005a 0x1cc0f684650836 0x104c20d8577001e)) (q (w 0x4982091c00f00e6 0x8cc34e85bb14f6 0x11940168d99037e 0x1cc02580450826) (w 0x48c2b5909d001e 0x41a418991b285d7 0x190434e86591362 0x42742b582eb0c86))) (q (q (w 0x13c23281ed0c3e 0xbae091800f00e6 0x369c23e903b02d9 0x88c34e863d0c7e) (w 0xc3e016861f05a6 0x230405ed0890179 0xc3c18483690683 0x415c18981450286)) (q (w 0x13c23281ed005a 0x48c20d82eb0ae2 0x50e00780730826 0x41a43b385fb0ec1) (w 0xb41a08570861f 0x196418783690716 0x7b417585710286 0x48c02784130836)))) (q (q (q (w 0x48c18a800f00e6 0x11f40c1816880e7 0x366481d861f0c7a 0x48e18a8159005a) (w 0x1d8c0a1c3690179 0xc22175c8bf0e2e 0x13c85382eb0286 0x7b43bb88bf001e)) (q (w 0x48c18a802d0836 0x87c34e861f011e 0x18fc189800f08ca 0x76c30f84650d3a) (w 0x3c02781ed20ae 0x18042ff89f4811f 0x88c13780910bc6 0xc243b3876105a6))) (q (q (w 0x106c23289b120d2 0xc4c18a804b008a 0x196400781ed009e 0x432c5d54091811e) (w 0x56480683dd117e 0x1ddc30085ff0bf2 0xc243b38761057a 0x106c016861f20d2)) (q (w 0x7b40278313062a 0x1a7410f808f0cb2 0x23e00784650122 0xf7405ec0bd117d) (w 0xc4c18a841b005a 0x2282091c369001e 0x50429d4143a3e2 0x50606380c308ee))))))) (q (q (q (q (q (q (w 0x21940edcb111d65 0x4652175c8a911b6 0xbac0a188b52162 0x22f40ed88a48287) (w 0x36640a0814310c2 0x2f43218ae9032a 0x11420d802d0c3e 0xc4c20983150096)) (q (w 0xda4091869d001e 0x1cc2328091011e 0x2460168326811f 0x24205ec1931285) (w 0x11ec8064091811e 0x48e24284870902 0x1b243b083b104dd 0x18fc81d816a8283))) (q (q (w 0x41c30f87610cb2 0xc24016906905a6 0x3c02781ed0716 0xecc1d6816c8287) (w 0xb409181070286 0x504111869d0c3e 0xc24169804b20d2 0x3c02781ed0716)) (q (w 0x65417188be820f 0x41c30f847d0c86 0xb4c0a082230d3a 0xe2c8348309057a) (w 0x11940f6802d0122 0x3c025804f0836 0x16ec2994091811e 0xe2c19341078e3a)))) (q (q (q (w 0x24484e81070612 0x1cc23281ed005a 0x1ce047800f009e 0x290a047d09d0571) (w 0x11fc169863f035e 0x19bc30f82b9015a 0x1cc047851d1cde 0x11940f6841b009e)) (q (w 0x168c6f54073801e 0x15f44ee408f8a0a 0x1d3c12686db0932 0x3274239839f0ea2) (w 0x2461a9894d0e46 0x1152056c3d72479 0x48e1e8810789ce 0x1d0c124846d1331))) (q (q (w 0x33cc5fa83a50742 0x50e19581c68283 0xd4533416b8e82 0x1c244e84193806e) (w 0xf1c23989da838f 0x15f4391894d0e7e 0x249c24c87230e82 0x364c4aa41db92fa)) (q (w 0x13dc89542b99606 0xc3e0c38d0a85d7 0x226a18acef1111d 0x39921a0c88f1de2) (w 0x398c2f985f50b42 0xbec75a82fc86cf 0x1c145688766875b 0x2e1451d43c78e42))))) (q (q (q (q (w 0xef439b44199d42 0x1f4c7e087851406 0x1cfa1dec6b31572 0x10761aa839f0456) (w 0x15041628ec113d9 0x2d945b985cb077a 0x11ee56983f5124e 0x3b7c49085090779)) (q (w 0x2b4c23d83750e96 0xf0c21743bd87ea 0x203424f84910d2a 0x280c2368dda88f7) (w 0xbcc51544859f82 0x142c4cc847b0922 0x25c42a685470a12 0x1f543e78e5b1092))) (q (q (w 0x95c4b842f38fa6 0x108228dc92708f7 0x87c7484421809e 0x14e62b489788a3b) (w 0x46922a0c18f232d 0x19ac58745718962 0x164e28b91d48aeb 0x487a2dec677197d)) (q (w 0x158c7ee45e38a32 0x17fe28891c48bfb 0x26e2300c5e12471 0x2c689460b8ad6) (w 0x1636389858c8c6f 0x42ba31cc3bf12c5 0x40c58e402b8056 0x19760368f148cb3)))) (q (q (q (w 0x264234ec1f515d5 0x97c05746cb81de 0x486a12fc0cd018a 0x24bc19d46eb89e2) (w 0xc6e18d888e8677 0x452239bc3d305ad 0x1d5637e866304b6 0x1d663b4872f2191)) (q (w 0xa0a3adc5b12271 0x96c331428386aa 0x12d23c0c713142e 0x1db4699478989be) (w 0x20ae7fd87109037 0x3fd44298b4b21c9 0x3c3c11789ea909f 0x16b4501485f86ae))) (q (q (w 0x21863e8882514aa 0x39f472a83d308c9 0x15f43a045fd8bfa 0x13047be48718e4a) (w 0x1645af8786914b 0x1222454c13d00c6 0x89c31748ab8d36 0x8843688ea2915b)) (q (w 0x4a48d448b5843e 0x3404648b7801a 0x461446e48bd8016 0x23065f681fe917f) (w 0xcb6196832b05f5 0x230e30f866d12d9 0x34da462c34d1fb5 0x3bc6ac492f8bb6)))))) (q (q (q (q (q (w 0x6cc21c875492c3 0x336430f8661037a 0x15220d9c66b1712 0x10e60898cfb1d7a) (w 0x3ed23aaccf912b1 0x123c4b849638926 0x5d4037496d8922 0x93c12b865680df)) (q (w 0x10d4907843292f3 0x276e3648a169373 0x342251dc0832441 0xf8c2ff4a438b6e) (w 0x299e0e689348bff 0x339a53dcd4d17a5 0x25d2543c5130b5e 0x44c88a85c70c9e))) (q (q (w 0x44c2e38f68956f 0x330c83b81f0957b 0x199c025826e95a3 0x64a574c66b03d6) (w 0x1dac5f041938066 0x2bfe2078eec95d7 0x3ca2586c5b31bd9 0x8f2587cded1c56)) (q (w 0x8f630f909307ae 0x3954588c4e518c5 0xf4c6f4863c9627 0x144c2d78956963b) (w 0x2f741f68c6e92af 0x14142838ea49697 0x2bd25afc5270a46 0x2d962b281210a32)))) (q (q (q (w 0x29545f0c5a90e79 0xd3461184191332 0x2e14323872312fa 0x26b411483711376) (w 0x106644f8cab02ea 0x2eca5f1c40d08a5 0x28925f6c5a30b56 0x2fde64085ab0e16)) (q (w 0x11746d287a11c9d 0x306638785050a0e 0x30be09b90df0279 0x478a62fc27d18bd) (w 0x17142e0845d168a 0x121c3504c6f9eda 0x3bac78744878482 0x171c28d4c718d26))) (q (q (w 0x2aae20f8aaa9957 0x2cc265fc7691c31 0x10b41014b318fa2 0x33564e38c749987) (w 0x2d1266fc1751745 0x10da685c68918ba 0x189a689c3bb09fa 0x29ac17d462787de)) (q (w 0xf7e1ef853a94d7 0x2752150c2ad0541 0x34ce38c8d1d0042 0x17d219ec7d50679) (w 0x1a5477e4d498972 0x3c3a6acc84908ba 0x5ac5014d71a3fe 0x26c53a416b8e46))))) (q (q (q (q (w 0x10542ec8dbc94eb 0x369e207912c9b27 0x1c542808cb30ecd 0x1da442a84649967) (w 0x27f242ac6bd0eb2 0x1d9a4fec223142e 0x41ea32fc55b0cbe 0x323c22e4db181e6)) (q (w 0x5060a085f69b7b 0x36fe123824d0cad 0x1cf26edc9790746 0x37a62d485f108da) (w 0x35626f5c09d0191 0x315c32a4e198faa 0x1c3c280870b05fa 0x39961b7878298af))) (q (q (w 0x39a639583752489 0x8f2737c68d2459 0x39bc6d2423d8cda 0x2ade55b8d9c9d23) (w 0x1bf2750c0b3051d 0x170c52a4eb38d2e 0x12f42e285f09d7b 0xdc40e68b4a9d83)) (q (w 0x300e8b28c029697 0x10da772cf3d1ab1 0x43c7df4eed80c6 0x3c562db92649de3) (w 0x130c34590310e7d 0x31ae2318c6a9e53 0x2f2a7b4c56314f5 0x2f2e36f86e70456)))) (q (q (q (w 0x3c8a765c1131d95 0x38f44934f23895a 0x259c8ad84509edb 0x71446049678cf6) (w 0x2b0e2ee8ac29183 0x45224a5c5dd1295 0x3df635e861f0cd6 0x3ea62d785d712b9)) (q (w 0x1d3a520c46f1481 0x71e1b881cd038e 0x11927dac10b1919 0x1a3a7dfc59323a6) (w 0x19ac6694fdd9456 0x15748df4ff58c3e 0xd7c15483b49ff7 0x40c63978762a01b))) (q (q (w 0x300e20785631805 0x369281dca411331 0x3902496c92d19ba 0x2040074e418996) (w 0x158c556844d18e6 0x1142823c40f09e6 0x1a2441c504da4d2 0xf7e2da83dea0d3)) (q (w 0x48a283bc1252499 0x177c635507b858e 0x422e8a28526a107 0x1fb284cc26303e5) (w 0x3ff44b9509b9572 0x380c1ba810b021e 0x3692853c1cd13e6 0x1c8c42f89271bd2))))))))) (q (q (q (q (q (q (q (q (w 0x74c7088258a15f 0x42c61bb82510d66 0x96285fd2711681 0x27144bb4259970a) (w 0xdfa4e2c72f0bbe 0x37a440687f51d9a 0x1534383850907f6 0xbf40e98eab0a92)) (q (w 0x2dda864c2bf0226 0x16dc3084b77869e 0x11c464350cb8312 0x1d9a88ec62b21bf) (w 0xc466650ffa1fe 0x141c23880190c56 0x3ab45298527001e 0x169c07480f312e6))) (q (q (w 0x643158c86a257 0x321e4b98a530a4e 0x159c6bd840f21d9 0xbf412789e6a1db) (w 0x26624f3c2bf1292 0x522896d0b11e6a 0x363a658ca3b1962 0x16d44c84d8f8bbe)) (q (w 0x3f62b780fd1323 0x223a2b7c40d0895 0xb0c76c51398616 0x144021844c9db3) (w 0x45267ed852280a3 0x1a82214c5db0851 0x103c631515b8906 0x176425a51618ce2)))) (q (q (q (w 0x3ebc30b51658812 0x1dbc0c48ac7158a 0x465e09c888aa30b 0x461627885632309) (w 0x290a810c2ab2041 0x25448051a58ad2 0x2ea8d9c90b2353 0x46164509185234a)) (q (w 0x1a1c6c1c3b71b05 0x33be33b8ceea37b 0x1a828dfce210175 0x46fc45051c5843a) (w 0x47569088464a3a7 0x4a4556921117a5 0x4ac4bf51d98ac6 0x4764007497f8ac6))) (q (q (w 0x25fe8c291d312fe 0x11fc30b83af0dfd 0x79c02886d508fa 0x117c278876f0612) (w 0x30b438e812b130a 0x1a6c86843af8ac6 0xe14551838917f6 0x4ac4c283af070b)) (q (w 0xe2622f84f10ede 0x1c7a1c2c45f0709 0x16f439a83af8c42 0x11840f88ced0442) (w 0x158c57a83850612 0x4a43b784f10a32 0x191c1c4800f05aa 0x375443742218622))))) (q (q (q (q (w 0x7c4676826522de 0x110c1c283090386 0x3c16a851915ea 0xe244598887033e) (w 0x1dbc33b8671122a 0x223c189856309e2 0x387a185c3110616 0x117c278829f0906)) (q (w 0xc2c81084290ac6 0x4434007429f8ede 0x25bc6208aad0e3a 0x4084551829f081e) (w 0x158c278876f0616 0x2642110c22117be 0x8848df429f8ad2 0x2254450918512fe))) (q (q (w 0x2904282872c8443 0x163c0b6430b8a4e 0xe261b1838582c6 0x2662221cd971679) (w 0x1ad44b846219ede 0x8bc17246b58b92 0x22ce1ab8f0f0dab 0x428a4bfc5a91e2d)) (q (w 0x27f24c8d08d181e 0xf842324bfba0ae 0x31063848c9c87c3 0x47826eac5d72061) (w 0x31248474e1f8d12 0x34244b0800e9e2f 0x43462768616a147 0x27628b7c3550fa9)))) (q (q (q (w 0x310417049d986a6 0x23743fc88da9883 0x30bc63747f991c6 0x6e00d888ea30b) (w 0x2b824f7c68913dd 0x29640b64ae18d7a 0x47168e286fca37f 0xbca8e9d1f91fd5)) (q (w 0x477653191db87de 0x25ba681cdb71a05 0xcbc4cc496f97be 0x27664ec8e9aa3bf) (w 0xb4616880f105d9 0x36c60a48db121dd 0x270a74dc5c12155 0x1a243a450ab9552))) (q (q (w 0x45c1fb854c8e93 0x199c8598452822f 0x2a0c31050b388a2 0xdc41b790728c43) (w 0xbec83d82fea1df 0x34663638d18a0f7 0x1842218c4070861 0x48128f1c1831f72)) (q (w 0x144c90951e986ae 0x10148d089eea3db 0x2b6c57949ef8d12 0x2bce089889895b7) (w 0x42ce020804d2165 0x43428d0cb2710c9 0x2b1c69250d1830e 0x3caa692c18721a2)))))) (q (q (q (q (q (w 0x1aac52a4f2b8b82 0x3d265eb8f48a3f3 0x36948ffcb411291 0x4f40348b94a40b) (w 0x70c5cc521382de 0x42863e890a09733 0x264a90bc4ed0c25 0x37c686886111be2)) (q (w 0xb2e1ab82cb0e7d 0x1b8401e824703ad 0x1ba42358f08a1a3 0xedc8a1521f8dc2) (w 0x48a60c18614a443 0xb8291cc5b712c1 0x274c43151f3a3e6 0x13945f1523d91ae))) (q (q (w 0x7348f74be388ca 0x39961b58e64a3df 0x14ca922c361111d 0x1a2c87d525fa13a) (w 0x98400e52618d12 0x1bfc34c8680a4cb 0x1a0625084151422 0x1d7c37f8721144d)) (q (w 0x289e07b89ca9423 0x35f60c282b51af9 0x1b2e2dd855f0d95 0xd241b08931111d) (w 0x47268e4888e86c3 0x4e229bc7150a6d 0x19c46b6526780c6 0x254e4a9888e9adb)))) (q (q (q (w 0x49a64938da524b1 0x49ce4b685c90be1 0x3e0c2e6837710c1 0x395c4b8897d17ca) (w 0x10246c44e578e46 0x1c2c7f182e28813 0x1148d54d898e1a 0x3c8c04d8a710186)) (q (w 0x44bc3b88a0294e3 0x170c39185a7090a 0x35c47c547718b92 0x174643885d09ae3) (w 0x1baa7f1c7271db1 0x40c44746eb8ce2 0x35262e28d48a4ef 0x35d207ac0f5111d))) (q (q (w 0x17ca6bac4630bbe 0x1c3c16552798b42 0x40e08191be8597 0xf7e2b580fb07bd) (w 0x12142a68e071e71 0x1ab422386e69e73 0x14fc16188b8a37f 0x2c8451587a70b96)) (q (w 0x46fc7a887cf0fa6 0x1c8c5418f390856 0xe8a29fc49f00b2 0xfd488a47a7a0a2) (w 0x3ce62658e6e9173 0x10da828c99910c2 0x152a88aca410986 0x25e465e882b01a6))))) (q (q (q (q (w 0x451c215842d1456 0x38d48df868f1f06 0x127c39186ad088e 0x3b6265ec06500b6) (w 0x2e9c3ea8839102e 0x130c352922d2002 0x41445158a411f06 0x32f452a8f0f0d1e)) (q (w 0x19402d849f0e46 0x400434488148d1f 0x1fcc06983790e22 0x1f3c10d87851f36) (w 0x15242158e6f0fa6 0x151c4938aa10a36 0x1c8c34785090b96 0x1802347c06500b6))) (q (q (w 0x208a41cc5410eda 0x36457a4aa1824a 0xd9444740dd81ba 0x6de0db888e86cb) (w 0x223a0d6c1ad111d 0xbb4447435f86be 0x3fe07f888e85db 0x223a078c0f1111d)) (q (w 0x6c444740f981f2 0xc36186888e8363 0x223a166c2cd111d 0xb3c44742e785ce) (w 0xd761ae888e859f 0x223a0dcc1b9111d 0xb6c19341bd837a 0xc8e16d8322864f)))) (q (q (q (w 0xc7a190c2db0641 0xb6c0df431f85b6 0xba6174888e837f 0x223a4dac9b5111d) (w 0xb6c0714a5994b2 0xd0e1a1888e81c7 0x223a57acc15111d 0x2f144474bbb9776)) (q (w 0xaee15d888e978b 0x223a5bdcb7b111d 0x35544474c1598b6 0x2d265a4888e98b7) (w 0x223a65ec2db1a39 0x2674447495192a2 0x3476715888e933b 0x223a325c64b111d))) (q (q (w 0x19644474d55a07a 0x38ae88f888e8cb3 0x223a81ed1cb111d 0x319c4475051a1b6) (w 0x366616d8d9898cf 0x223a2c8c591111d 0xb6c19d40ed81da 0x417682e888e8677)) (q (w 0x223a669ccd3111d 0x255c447402d805a 0x6ce0d9888e92af 0x34ca11ec2db0479) (w 0x403444742db85b6 0xb46168888e9a67 0x223a07ec0fd111d 0x2dfc4474ff59fea))))))) (q (q (q (q (q (q (w 0x40e081888e96ff 0x223e1e489bd1561 0x403600a801314bd 0x184a86dc5651ae9) (w 0x18820a2c60d028a 0x1a2474c8efd0f8e 0x256288fcbf30e46 0x1c8c3a789270932)) (q (w 0x25b44b18434a397 0x49ee5a08138a45b 0xb9293ecd971631 0x1b5c34e4fcf9f9e) (w 0x80c56584348d3b 0x49fe0cb82e49597 0x4a060ac905b18d5 0xafc17e8f711e4d))) (q (q (w 0x4a0e38586529e4f 0x19127fec3751ff9 0x4a1634b870308ea 0x65c4f983751e4d) (w 0x111c7b94f27833a 0x3a643708f6b0656 0x3e0c4b8897d1e1e 0x2a5423252878e46)) (q (w 0x26641e28748a513 0xf163448efd1fb6 0x4a2e167835d05d9 0x405e784819d202d) (w 0x33dc2728e5518d5 0x497a946c5db0c2a 0x347a92fc55d0a22 0x1145bd85910e32)))) (q (q (q (w 0x112e633844b08aa 0x43b28b7c34d22dd 0x1d9a6b5c40f1ad6 0x1b1c33a9163060e) (w 0x1c6438a85591a1e 0x318a876c40f0aa6 0xc1c00787670cb6 0x146438a85591ca2)) (q (w 0x1e1232dc40f0aa6 0x3f2a631cf6320be 0x3be6344868d1df2 0x3f2e2eb85b1061d) (w 0x2e06288855f1701 0x3a82fcd091ccd 0x158c2888c2d1486 0x290c36591d89487))) (q (q (w 0x290e6368cda8d97 0x251229cc5110a71 0x2f4c2ab4c6d8d4a 0x158c7df812d2422) (w 0x158c4a78ae499b7 0x3ac00781250822 0x336a075c5391d52 0x1b2c28880eb01de)) (q (w 0x14442b185350a72 0x21c48ce40eb8b6e 0x153229cc94d1e1e 0x3a02365cd9d1efe) (w 0x1b2a572c1cd1d96 0x336e0898d430e96 0x2df272bcde71cad 0x3dfe17c8e818e1a))))) (q (q (q (q (w 0x25f2456c22b1159 0x177c3af4fbf9b4a 0x16747af51638e5e 0xbe42008e80a33b) (w 0x1832740c1cd0432 0x105423284eb1f72 0xc1c38986690aa2 0x1d6476e8d110eca)) (q (w 0xc1e2ed86bd0ed2 0x37622a8c02d0035 0x162c0074edd8d9e 0x149c5208c868b17) (w 0x321a8ecc7230b4e 0x2622643ca5316ba 0x1c3c28382fd1916 0x3dfe0e68f7ea51f))) (q (q (w 0x156a1c4c21f0711 0x3fe22fdc5570bf6 0x11dc4ae4ff9832e 0x18e24aec5db0a82) (w 0x18f25fcc3bf17f2 0x4a461e986970cee 0x1e42b381250291 0x149c2388c18a527)) (q (w 0x11cc34a52958a46 0xd4c3a08c9d252f 0xd9e6248366a533 0x81294dcc131331) (w 0x2a74322529d80ae 0x443c22a529f8cf6 0x46fc75e52a18cee 0x4a96385928ea547)))) (q (q (q (w 0x4a9e129825713e5 0x46a954c2770dce 0x274417f803b058e 0x1fb43ce81cd1efe) (w 0x4a5a955c3710f9e 0x85c7988f6f033e 0x4ab63978464a52f 0x1c0443484b71ba5)) (q (w 0x435a1eac67d07aa 0x351418f4dd381ee 0x9040174d4595ee 0x35120ddc1bb0c86) (w 0x3512120c8bb1d46 0x473245dc5110ada 0x1a943918f311b72 0x153e46788d50a9e))) (q (q (w 0x3b8c48389f1121d 0x153c53281cd0302 0x5222a7c5110a02 0x228c2a781090302) (w 0x167434f8643032a 0x223445087190376 0x144412088bb07da 0x3a9c38c81bb0e2a)) (q (w 0x12a42068859001e 0x19b422f844d0956 0x43e42b684550cee 0xc7c1eb8d5f2486) (w 0xd4c46f431fa1f2 0xd4c8dc88e08a9f 0x16744a6854f13e2 0x3a9c1f685011146)))))) (q (q (q (q (q (w 0x3c38c81bb0482 0x12ac20684a910b2 0xf5c22684550cda 0x14446af924321f2) (w 0xc7c189856d0e2a 0x90434f8e2a8483 0x103442c800f0376 0x19dc226871908be)) (q (w 0x357c921856d08aa 0x43a4289826b07ae 0xeac1c4424187ae 0xc4c57b431f8eee) (w 0xe262b681811962 0x1b9c352875f1145 0x259447287770182 0x311c1a983891142))) (q (q (w 0x1a7c3218195084a 0x490c38a86230376 0x1394296859d096e 0x27a425184dd094a) (w 0x128411e83d70e32 0x144c23b846509b6 0x6ee28882411abe 0x224c3af83a90ecd)) (q (w 0x17dc2f881771c7a 0xc7c3b3438990ba 0x228c6cc81bf0ebe 0x1b9c34386a50c86) (w 0x2444435828b0dd2 0x6ec1c488b1121e 0x137425084a3047a 0x11dc23284db094a)))) (q (q (q (w 0x1c541eb859d0a5a 0x139425b85110e32 0x6ee6af85130482 0x6743868445107d) (w 0x8f617282e1032e 0x6ee1eb81bb21d1 0x1c642b683d712cd 0x9046af92430a26)) (q (w 0x265a0ddc1bb063f 0x243c48889130182 0x2e5c47443899162 0xc641c485f71e36) (w 0xe2644c859d096e 0xe243af83190eed 0x128425184510cda 0x119426d84a509ba))) (q (q (w 0xc7c0dd8c5b08ee 0x1444921824109ca 0x357c1eb87150a26 0x347a0ddcdd30ada) (w 0xf5c042801f05b6 0x117c39b84228483 0x1ec6a3846485b7 0x144c65e800f2522)) (q (w 0x14cc53b89610e32 0x441218fc67707ae 0x119465e800f09b6 0xe2633b83d70a2a) (w 0xeae23284db0add 0xeac1c48e671a3d 0x19dc18f85bb0b66 0x904950445587ae))))) (q (q (q (q (w 0xf5c18f85b308aa 0x355400742418cee 0x347c8f687190756 0x319c33b92771396) (w 0x233a120c3d70482 0x217218fd04315e6 0x2c321d5c87502e6 0x1156232851324ee)) (q (w 0xeae27a81bb0755 0x13d41d5909710e9 0x6fc93b43ab8376 0x17dc2ce8ded0052) (w 0x1bb4103866688ef 0x19dc1eb90931712 0x14b61d58241087a 0x21bc2a7c8b312fd))) (q (q (w 0x171c6f385f502e6 0x15be79888991e36 0x221c78d854f1bcd 0x6ec798856f1102) (w 0x14b427a84b70abe 0xeac54e81950482 0x21bc86488628a9f 0x30dc2df85f502e6)) (q (w 0x224c16484b70622 0x6ec43a91431132 0x14b41eb84f50cee 0xeac54e82410abe) (w 0x450a2a7c54f1146 0xc8422a456f87ae 0x6ec3b089b1070e 0x22c693b8dec88ab)))) (q (q (q (w 0x22c42ce8a031145 0x21cc0b9888a9163 0x218a439ca030bee 0xf561ea8e3b02e6) (w 0x1c8c45982bf2259 0xf54443888b10f2 0x25aa1eac5a90bd6 0xf54177831122a6)) (q (w 0x21cc71e91430bea 0x70c22a88b11ede 0x1bb4378857b0426 0x1c4c23286870de6) (w 0x6ec2a789d50c8a 0x139c27a84b70cee 0xb240fa844909b6 0x157c29683d70756))) (q (q (w 0x136c879889b0482 0xeae120856909ce 0xf5612085691135 0x1126007807b20c5) (w 0x12a461b8ea30641 0x16f222ac6c3089e 0xb92273c2b10ed6 0x16fc61b452d86a6)) (q (w 0x10c02083088a9f 0x13c8aa45bd889e 0x1a640dc86448ddb 0x3c0f5831c8de3) (w 0x193c4ee41eb8446 0x38ec50d897512c6 0x280c1bb85a90b42 0x1bce08985c71d5e)))))))) (q (q (q (q (q (q (q (w 0x45da439c6870dae 0x22c60e68ab90452 0x7fc05982291799 0x37d40ca82f70402) (w 0x221c4ee90930d96 0x6ec33b86d71162 0x249c6f385c7182e 0x16a42d08f0f1956)) (q (w 0x21cc43b8d411406 0x6ec34383d50b8e 0x37b44b992768d97 0x27740ca848b21e6) (w 0x1b5c21286231a42 0x21ce120855f0cee 0x25c449383771162 0x1d2c74048b1982e))) (q (q (w 0x22ee10c84011dc2 0x187c23b8d0d21e5 0x109431189071a42 0x1a6434b83d50cee) (w 0x201c45d82410abe 0x17a42e48c4b0bd6 0x16a42d08f0f1162 0x22044578a030b3a)) (q (w 0x157c0dd84250d96 0x1a5c34383d50482 0x217c7b7912c88ef 0x16842d48723057e) (w 0x49dc4da46cb9406 0x17ac93892049163 0x21ca45dc5c91896 0x22ec93489710d6a)))) (q (q (q (w 0xd24458885f0d96 0x16742d485a11e1e 0x157c0dd88811406 0x1a5c34383d50482) (w 0x1bcc43a447788ee 0x11dc34386d70376 0x25cc94f447787aa 0xf5c23b8645032a)) (q (w 0x3e7c32246b58cee 0x1b2e33b83d708ee 0x73410090230ca9 0x21ce45789070de7) (w 0x3982458c11315c9 0x350413f859d24ee 0x1ad436588730b8e 0x2e243228619032a))) (q (q (w 0x19dc1eb84770c7a 0xf541d582410abe 0xf5c379889e84ff 0x11de44683ab0cee) (w 0x3a6c3268be10871 0x1c340898cfb05fa 0x3dca21cc70b0e0a 0x7fc2d485a11c1e)) (q (w 0x248c460873d0e7e 0x10e443b8887039a 0x18646e5863d0d0e 0x11dc38687050e16) (w 0xf5433b83d7084a 0x3f9c3e544398376 0x1ae43b5884d10f6 0x9c470882270e02))))) (q (q (q (q (w 0x1a8c22780550406 0x2df432983ed07f6 0x21dc4458887039a 0x17ac83c44778dae) (w 0xbf4387901519f6 0x227a35ac1131c76 0x1a1c35a888d039a 0x191430c868708ee)) (q (w 0xf5c21c819513aa 0xf541d586770376 0x192c38f443984fe 0x11946bc87210b12) (w 0x1ad480a873d10f6 0x96c131859d15d6 0x135c8798b0f0386 0x343c8b990031efa))) (q (q (w 0x2b40ca88a30d0e 0x187c84987371712 0xeac33b83d70872 0x6ec177827f07aa) (w 0x10e6120855f1132 0x11de0ca91f51539 0x1626120855f1131 0x84a365caf310e9)) (q (w 0x341444980550562 0x21d435a81c30272 0x19dc32286870d96 0xf5421c85890756) (w 0xf5c0dd82410abe 0x224c2a790c88d6b 0x2a7430f889f08ee 0xf540dd86b510ea)))) (q (q (q (w 0x10e41eb82c904fe 0x9fc45144778b12 0x144c1c4427f88ee 0x27547cf8a9c8713) (w 0x9fe13f84390cee 0xd4c0ca91750c89 0x167433b83d70a5a 0x10e60fa827f12d6)) (q (w 0x1bf43518de71131 0x228c1588a030d0e 0xeac120855f0cee 0x36046da447787aa) (w 0x19dc23b876b09ce 0x113a23bc2b10b3a 0x1be4107829b1382 0x2322107c7750e06))) (q (q (w 0x1b0c13544e78a5a 0x83c2d9820d0dfa 0x15a433b8b890c8a 0x90423b83d70756) (w 0x83e390873c841b 0x11246da426b8b3a 0x139c135863514f2 0x1a5c0da827f032a)) (q (w 0xeac23b820d0d0e 0x17ca135c3d70cee 0x22475185bf22a6 0x16cc23284550d86) (w 0x17ca224c7130b3a 0x157c2248e3d16ea 0x20bc46444498b3a 0x1a5c13589d50892)))))) (q (q (q (q (q (w 0x10e423b820d0d0e 0x19dc0dd83d70592 0x9fc1ea83ab0482 0x1dac449420d8b3a) (w 0x1194361876104d7 0x228c38989b10b66 0x22442ce8a03105e 0x275432286870d32)) (q (w 0x9fc33b83d71d8e 0x1be41d887748873 0x113c25591c10dfa 0x19dc1eb81bf0042) (w 0x228c2ce820d0756 0x36dc12085690872 0x12a461b83268893 0xb6c22485b308ca))) (q (q (w 0x6fc0048021089e 0xeac2af867707ae 0x83421c82410376 0x11263b5832685b7) (w 0x11561b48e771131 0xecc0209203001d 0x1dd422784550612 0x1c6c22488a31382)) (q (w 0x2b4431e87030d46 0x3a541198e710472 0xb6c10e80ad0d32 0x15a42af867707ae) (w 0x9040dd83d50756 0x2b610684391b32 0x2242106cde924b1 0x495a056c27f015a)))) (q (q (q (w 0x233c43c88d90b8e 0x9fc1ea855f0376 0x8e605682410b3a 0x1be43518e3d12e1) (w 0x228c2ce8a030d0e 0x157c11c91390eea 0x9041ea83ab0ad2 0x40f211cc677015a)) (q (w 0x904294859d041e 0x1d0a16dc687015a 0xb6c31a8bbb0692 0x2b4298830d2272) (w 0x1a1c0dd82410b3a 0x17cc2df8c2485b7 0x16cc2328dad0d86 0x18f42ce88930b76))) (q (q (w 0x19dc37889b105b6 0x2b489c81bb07ae 0x9fc448823907aa 0x8e613f8890815b) (w 0x9fe65786c31849 0x191411984490e05 0x6ec1eb82c90d32 0x16f2119c3ab0cee)) (q (w 0x12c22742c98dda 0xa6c0ee807b04de 0x275411181bf0d8a 0xf5c164871b05a6) (w 0x8cc4d883ab0cee 0x36c18441dd8472 0x8cc4d881bf040e 0x157c0ee918b0472))))) (q (q (q (q (w 0x108a06dc1bb0482 0x1dac63c420784fe 0x113c105832703e2 0x1c4c38d8309040e) (w 0x7748c580db13aa 0x157c33b81bb07ae 0x8cc4d883ab0482 0x81c22740db8472)) (q (w 0x24014801f13aa 0x157c33b83d701b6 0x8cc4d883ab0482 0x187c5fd40db8472) (w 0x8e433b823301b6 0xb8a06dc2410a56 0xa473341dda186 0x237a103c67713aa))) (q (q (w 0xfb40ee856f0622 0x6fc103807b089e 0x65401488a30d32 0x19dc1eb89d50c7a) (w 0x36c11c83d50756 0x3db20eec2410abe 0x3bc00782c906d2 0x1c6c11c83ab0cee)) (q (w 0x36c1ea88a30052 0x7741eb82410abe 0x2a8c7b688e88053 0xb24733420786d2) (w 0x1a640809143040e 0x77438d80290c8a 0x157c33b83d701b6 0x8e41ea83ab0482)))) (q (q (q (w 0x25fc80f87d48053 0x16842d4835708ba 0x22bc7b78a031e1e 0x3a8c45189f1120e) (w 0x113c1f68caf0956 0x122c68680090042 0xe240da86870d32 0x4a4438a850121e6)) (q (w 0x39846f689d50c7a 0x157c33b83d70052 0x2b41ea83ab0482 0x28c05e40298472) (w 0x3c206844f00ee 0x4a446aa851521e6 0x6ec7308ded199e 0x1bc405683ab0ad2))) (q (q (w 0xa489c83d70cee 0xa493b82410472 0x17d42648e9e8053 0x3c400740a39456) (w 0x2afa056cdd712a2 0x2f63a187410db2 0x1a9c1fd8a9b0a8d 0x171c4ba40db8b8a)) (q (w 0x77667181a881e3 0xe82103c5691ebd 0x1da468d420b9ae2 0x152408983788467) (w 0x277442785090fee 0xd940db82ec8473 0x8ac5c9929a836f 0x2ffc1d285a90b42))))))) (q (q (q (q (q (w 0xd4c4a68c9d02ea 0x170c93c422b8e46 0x312423d89ba8483 0x2104423872d0f06) (w 0x9be39d86952496 0x31da13fd2a70e9d 0x8bc37042c98b76 0xb4e1a8828505be)) (q (w 0x9ba16dc03d03ad 0x280c6f4832b0462 0x1c8c493912f0b4e 0x26647ed8b5884df) (w 0xd4c9108b3a85bf 0xe26917813c86f3 0xeae787868d05bd 0xece04b80ff02d9))) (q (q (w 0x196a211c66b10a9 0x39542ed856309ca 0x11262478d588873 0x1b7a227c4cb0dbd) (w 0x159466044558976 0x11ee7e68a2c88ef 0x3d5a273c41508c9 0x392c7c945158a0e)) (q (w 0xe82294c6a5237e 0x422c501452ba4ba 0x111c1238f928a5b 0x26c45ef91228a63) (w 0x153e0de81b90852 0x156a2b7c6b312f9 0x338a2c4c5190252 0x640d485050772)))) (q (q (q (w 0x16f651685230a4e 0xcb417f81d1174d 0xe44a441d1821e 0x11a48bd463593e6) (w 0x33d46d7465b8a4e 0x1ad62d38353105e 0x201442686b91905 0x37cc74c83c48d97)) (q (w 0x1a243918a1d1fce 0x1bce8f388108de3 0x18ca38fcf852491 0x101c65d46338462) (w 0x201464b80010026 0x141422e87e10f7a 0x32ea203c70b19ca 0x149a246c437091a))) (q (q (w 0x2c8b347378e76 0x1fde0de83e48eeb 0x1f4a42ac0ab0445 0xfd480d487398c6) (w 0x9fe1bb827e90ef 0x22be5eb87851321 0x286245dc15902d1 0x239c444891102ea)) (q (w 0x3d2c1b98e5a9247 0x1a946a88adf1f06 0x48fa4b0c723143a 0x125a4b2c8111766) (w 0x125e4b686b10b9a 0x15624b3c6711805 0x2124296496b94f6 0x47ca296c73b22de))))) (q (q (q (q (w 0x158c7af497586a6 0x265e186888c9323 0x39b24dac59d1421 0xb0c0ce823d167a) (w 0xb84172870d0582 0x27061b88090847b 0x2756085810f0ef1 0x299409c80350759)) (q (w 0x3bcc3da87bf13aa 0xddc42f90d2875b 0x29e62d388cc8f7f 0x29ee3318fc70cc9) (w 0x37ea54dc56523c5 0xafc1d64aa3881e 0x45bc2238bc695a3 0x904406845d0416))) (q (q (w 0x82e39181770992 0x2232572ce311c31 0x3b1444f4a9d953a 0x2c3616f889695e7) (w 0x3062587cd7b001d 0x3cb444e4b59a4e6 0xb3c1a34b97912a 0x2ece64f8766868f)) (q (w 0x22964528a850be5 0x2caa5e3c1bb1129 0x2ba5f0c5cd12da 0xaa428e80cd094e) (w 0x2be03e818b043a 0x62e2dc84eb1d15 0x2792253c6990dfd 0x299425d920f0a86)))) (q (q (q (w 0x1de48f492a90ff6 0x2e340ce819f1b86 0xd3c284850b057e 0x31322a1c93112e6) (w 0x7dc3888723230e 0x1f54717881510a6 0x67415f8dc30f9e 0x10ac10149e5833e)) (q (w 0x32e4250870097f7 0x1dac80186bd2466 0x1c4c91a4c038cd6 0x3b5260cc5e122d6) (w 0x198433183ed0386 0xfb45cc4c4d8226 0xda477382ff1733 0x1af40898c4d184a))) (w 0x18b7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(13,8412152194057900466201),(14,7674638256168252850309),(18,6936718953624573739141),(20,132506520821961),(21,8117549285463603429509),(22,127008962437172),(40,7969930299079092658311),(55,653661659850430338636724617220),(57,42374010715946587046437488984683856004),(71,51683154108442),(72,572013232131653685),(73,8523251546600273993878),(74,712789),(79,8707854109071898124421),(81,240186664709563568393329623044),(82,1216014784571498502),(86,8449577176790337634356),(87,58337054058985828161470597),(92,237713202851774116047855476780),(93,1753300),(94,4169428082002949095484),(96,1080969473349263401),(109,508963389251969103),(110,9408852906269715112083),(113,100067571884085),(115,7748474768760792842387),(117,123709488275657),(118,8449626711987856973876),(120,572017632325853206),(122,10268876852),(124,84122639835188),(126,8301994212603360124980),(127,10000310324),(129,8117526754821082808372),(130,5172586445541862751690318784282774),(131,72846340893921841952358536),(139,423386198628032519),(140,76775645027646455489609894),(145,72846340893926240267346056),(160,29319845731931171823517728),(161,4021678473083544305710),(162,9445746397716005126297),(176,66800826099900788803485832),(181,4685887361076544569390),(197,77380144799407922602320025),(201,47832446869511),(214,95119098552372),(216,92919806599220),(217,596759038729724023150413791284),(219,801735851360952372),(220,125905692565556),(221,125908377215129),(222,125905155432500),(223,774711505958502453),(227,4685968447310448222249),(231,463924642588205063),(232,158475065629483205501621837831),(234,495452588758982663),(235,17531416839961858464342022),(237,4685977453959947206716),(238,247615211566051757398566412292),(245,596757225156504618829234716804),(259,8302034753247149367441),(261,572010484225024017),(262,314473645795076574162090172470),(263,16845209692),(268,247720521641435143),(269,220455974060076),(272,1013416031312281672),(277,572010483352510489),(281,1148550411231813822),(284,11601918239147480104742537701976965884848447537177),(286,34155954762188220057092137),(288,69825498669088),(293,4021845122763840700453),(296,30239925592079),(300,38387453335714109019439118),(302,7047444454062500708488),(303,62871743399174749788635270),(309,141304358903872),(310,16040190086),(311,38387527293850282596409417),(319,572024226576769071),(321,35737148006417),(330,6174416941),(334,106115355779217),(335,1013427027905683604),(336,132503634845841),(348,110621361578704934185582662),(349,8412688192242478899252),(356,7859236316688711581841),(357,67075779764269),(358,12282388532),(359,12550823988),(360,959370085729984564),(361,4169459592355054501933),(363,1085494519158907076),(364,105562780147734),(365,21460573363691889757585447),(367,25692551701192929574240300),(371,12013838388),(372,12684927028),(373,9445818456959444811921),(374,846774597487591476),(377,2576135916889267167259876921819180),(384,6510256188),(387,9408924972110761877655),(389,2474731303161222064594429514727468),(390,12282306612),(391,9408924968812025708689),(394,123709488275508),(395,1819524076029878325),(396,12953264180),(397,11342651444),(398,8892375605650314879142),(399,117659958190103),(400,105565331324981),(401,100066833662005),(403,105564391800885),(404,1819557058157355049),(406,33539064520726),(407,5704917069),(408,436899746289295377),(409,418877101442629640),(410,98833301684659791205859366),(413,544753163966507772853707997237),(414,33853944789815585354924076),(416,118211794960436),(417,968391031027605556),(418,1153061707239088283),(419,9224227824150619832372),(430,12685107252),(431,106115557072948),(432,12953559095),(434,12684992564),(435,8214690355568160367837084209479712),(444,1044961013336121397),(446,1432213955031851062),(448,50583239434245),(449,1819489987813892140),(450,6936813529216345849996),(451,140200686117036),(452,1787969186388189202),(469,314470925269188518185590538286),(470,252569993189088508187565563908),(471,1126026365982359730),(473,8117414157132810461236),(478,38387490413867435091746860),(482,34155881029265016687542316),(483,9408839381171007447110),(485,11953868503918762827785),(490,1085493418573504608),(495,1013427027905290373),(496,1031444175261311109),(511,463922444504342535),(514,59380406452284),(515,138851988951687378464763212895256414945320),(516,65289927291497307480203399),(524,4685932415214894374937),(526,67074571878445),(528,1035947224730230935),(529,9408924972111030395086),(532,77380661380305078736838828),(536,6612318096553315727870111797805062),(540,77077544409622790848970919),(541,8301958167859664371848),(545,255036504203215198506912636946),(546,508963389318750249),(547,69827176046639),(548,1010192925669596217375768281132),(549,574473397201542205999301558324),(551,508967238280945737),(554,508967238280798281),(558,224306412503116),(571,8302034750498168823961),(572,69826572312624),(573,59929088401444),(578,69824156344390),(579,15906668685),(582,3726625152293264719880),(587,572013783364001862),(591,572019280922140745),(595,77380144857962414540718253),(612,53331481591825),(617,29017540449518823783596048),(618,831929559901807477600748306448),(619,1148550411634647206),(620,8560302678328783478967),(626,123709689569481),(627,1040451375120089287),(636,4868332964281059952614886513688712),(638,6778658893),(639,55529028624425),(641,4685909891720541642777),(647,77078245412924138787963070),(650,549493036313665555),(653,8523595823),(654,7121222419309793493125),(660,572019281995890735),(661,35738289020960),(662,2576143351179480385177971786629164),(664,572017632728195119),(667,1130522268021588116),(668,4685905392518893781052),(671,2576145820409470679740899882246148),(672,9408852905719489896601),(673,279800746114499403599894192169),(679,5192928277174168380158711491239988),(680,69822218027972258880102425),(695,69825901084719),(696,9408807865323961368719),(697,12953395252),(698,1085494519158923462),(704,1044962122512515238),(705,3542193743102302847003),(708,999917328065290387),(709,70126220951342271513641092),(710,9408970008105223291046),(711,121508518387858),(712,70126147164364874680680500),(713,1013430327178879111),(717,9224371956933029675195),(719,1837521980522930254),(734,247615816287225004888133304360),(744,12913288357932668928060),(745,56631425687559),(753,972895730300821651),(765,9482639882014462361750),(766,8892371100951109099721),(767,8449622213886928388229),(768,9445881502405955821775),(769,8523364151435908800665),(773,1013427024415604872),(782,213861857525859),(784,302091525724938987123352444974),(787,436896997912944648),(792,454917444138770437),(793,55529901105197),(794,34088551882759),(795,1013422626838839429),(796,454914145604149284),(805,77077913330979720786182196),(812,564567156693426008649721184308),(813,3394583760066339667993),(814,31133455808768451700531209),(815,5172633488774476053746941877870742),(832,348489191548167299690793469059296006611112),(839,314470925343002514428791169033),(846,1031386441974095889),(858,454916894383153205),(869,7951016559375078141905445860212782),(871,76775645059170552631640265),(874,59927410679853),(881,4169450593401734242312),(885,9408924972110761762992),(886,896320791733747847),(888,572019281861713985),(889,980486899010236394828512960580),(911,436899746692014148),(918,33853944789827131569438764),(923,59929088524349),(932,62129185718340),(938,3542202751401538994252),(940,1148550411634614491),(941,8892344075504651468993),(952,314470623591221515579541758022),(954,100065759912069),(956,213856219611140),(957,4827785482278566801817606686490711),(958,216055242866692),(959,1787951593732325385),(960,77078282337941882249027756),(961,213858904293420),(962,222652312633348),(963,224851335888900),(964,72846562295392469364818062),(966,3252489),(967,88859848194340627136561192),(968,3350793),(969,454889953395154949),(970,12282175540),(971,3318031),(972,3186967),(974,3252503),(975,55531511709741),(976,3350807),(977,12953329760),(979,38387564164811084083363872),(980,3350811),(984,3318049),(985,3350817),(987,3219749),(988,3252517),(990,3350821),(991,1819524072674353205),(993,3252519),(994,3285287),(995,572024230469533743),(996,3350823),(997,216057927548972),(998,14646976032994075500562),(999,217707194990636),(1000,213861052039244),(1001,222105241501740),(1002,224854020571180),(1005,18610672678221916912980718385530798089),(1006,216195324652478471),(1007,2271852728392916064217720206721040),(1008,216060075294796),(1009,8523210791),(1010,175375997321260),(1011,59380540940324),(1013,108312969494662),(1014,33854018585804027250196524),(1015,3187007),(1019,69218825511269061469970484),(1020,68916594038346598693904425),(1022,2361467000100808409132),(1023,3252549),(1024,3318085),(1027,3252551),(1028,3318087),(1030,222657145061452),(1031,14647120165776485146642),(1032,217709342736460),(1033,14757823148216879308818),(1034,218259904036963),(1035,224307217989731),(1036,9445881521098123124919),(1037,9408852909568586023105),(1038,3318097),(1039,216060880781411),(1040,222108194734179),(1041,1040449725718405270),(1043,3318109),(1045,302088200883787143912926838834),(1046,38084963779533401053650969),(1047,59379802447925),(1048,3318111),(1049,59380406329385),(1051,3219821),(1052,77077323008161510090875033),(1053,1148541615004664012),(1054,8892371098750474723463),(1055,2213848004917117108228),(1057,2213848004917117394950),(1061,72846230253995843654844549),(1063,123315119578146137243762764),(1066,932347388990988431),(1067,140202833862860),(1068,117108257235078),(1071,69822679785517),(1072,2576145823130181102813050780991534),(1080,6376087612),(1081,1480759518735630159382039777918980),(1083,633902377325933420680554405929),(1095,55531041890309),(1106,2555823798236346489616725262802976),(1107,84116263829544),(1108,1842012383460196377),(1109,72845898136035275568423052),(1110,55531914272813),(1111,314456416978594864540265103366),(1112,4685936913316292403225),(1113,8523259949),(1114,631424986754742959876469121207),(1115,569519521387309359252769267859),(1116,4685936913317500477465),(1117,66498963705999737238995084),(1118,900812294652584073),(1119,117661972824128),(1120,247725470450524196),(1121,1040457422434017446),(1122,28110661603849168092512300),(1123,9371617095063800545304),(1168,463922444504809545),(1169,72543814182997471216967728),(1170,140202699579596),(1171,8523595838),(1172,70126147164364328548991125),(1173,59379802611780),(1174,314470925601283958557255327788),(1175,9408852906269715611783),(1176,4026982453),(1177,9408812373322977894598),(1178,463909248217432086),(1179,463922444504735766),(1180,69825297104947),(1181,21103522817663573781386730943262277636),(1182,47832447057945),(1183,572024230469492798),(1184,1153061708313116883),(1185,8117549265121833009292),(1186,572017630178107414),(1187,51682885394454),(1188,34088551882774),(1189,77380661380305079072579744),(1190,8523579452),(1191,1013428127551529110),(1192,968391031362986036),(1193,35187862077464),(1194,60480052568134),(1195,1013430326977044532),(1196,3542202753600629358668),(1197,106113677860960),(1198,77077323008161509956657305),(1199,977365238222061640),(1200,572019281995948097),(1201,8523472967),(1202,18611220419660878860834362446597111824),(1203,72846562322415717403254985),(1204,508960090515578897),(1205,557140121105163047491668803734),(1206,8523489359),(1207,69823436044574059461533828),(1208,8523726942),(1209,3691421732),(1210,62129185497141),(1211,968384434159108228),(1212,56629546967087),(1213,30829748465705265861550086),(1214,8523726910),(1215,38387490413872933992087596),(1216,8006706667240404090934),(1217,35737685041184),(1218,9408852905719019782279),(1219,10805780544),(1220,3172948079714691497988),(1221,12953264168),(1222,508942495712141344),(1223,30240126607365),(1224,8302034753247283585169),(1225,1148541615004565708),(1226,105015239254048),(1227,12281348136),(1228,3320765255823988736044),(1229,62129185398829),(1230,990910129816936500),(1231,4362559541),(1232,55530236583941),(1233,7969952822022145548340),(1234,8560262140434176327816),(1235,15089679859869974413318),(1236,105015844151461),(1237,972894631259349139),(1238,571992890495336480),(1239,100617327526020),(1240,140200551833772),(1241,1026904285508378648),(1242,633902378027517755658180624560),(1243,56631627382820),(1244,97926681115942210632744964),(1245,69825498669118),(1246,5704810547),(1247,572019281996005438),(1248,572013232131596341),(1249,8043753310768959438996),(1250,77077138554231571474866308),(1251,118207768879236),(1252,100615582834820),(1253,972894631259349140),(1254,65289410570967669760229521),(1255,6493974569610265034885),(1256,571992890495352870),(1257,508942496047505425),(1258,1751930493294796804),(1259,1017933926738911410),(1260,454910296508080181),(1261,1148555909729673388),(1262,33854018585810625662386222),(1263,70126147164355522254413862),(1264,4685909891719199383577),(1265,900803498021822473),(1266,1260130953379701755274498276332429228990865445),(1267,255033179546553311831286497284),(1268,8855482116403384385732),(1269,32989040255012),(1270,53881573171255),(1271,7969952787934600798268),(1272,572010484829143110),(1273,34088551882790),(1274,7674768860557446594696),(1275,508950742452011053),(1276,62129185661001),(1277,508962289740324932),(1278,9408857406568660320428),(1279,454892702644117542),(1280,12483657775),(1281,8523710556),(1282,571992890495377446),(1283,6644473924),(1284,8412616123095850721344),(1285,9445602264932790042685),(1286,1080989267109191734),(1287,508960090381426720),(1288,633902378027517755657307947100),(1289,9445818464106941382829),(1290,9408924972660719100111),(1291,140204578291884),(1292,35737685065760),(1293,4685909891719534927897),(1294,67077793128493),(1295,572019279445590071),(1296,83015275585544),(1297,105007051874342),(1298,454914145604223049),(1299,972894631259349145),(1300,8255144021),(1301,218254266122244),(1302,50583239565348),(1303,9445602263833211363488),(1304,16845873244),(1305,1080989268317151304),(1306,3579060193706555678737),(1307,328801260268757017),(1308,6174548021),(1309,7969898751338826875013),(1310,10133700633),(1311,8412616117598292582454),(1312,8187912261),(1313,534855084593338399711531925639),(1314,9445818460806795624557),(1315,508960089106333704),(1316,4169401049959085973529),(1317,508963389318815791),(1318,8254881845),(1319,508960089106333764),(1320,495452588020785190),(1321,7248511061),(1322,4169455102501000265774),(1323,10804731912),(1324,12685000756),(1325,6174711868),(1326,227808171195749114825434210350),(1327,46733808017444),(1328,328793011515498503),(1329,314473646348514927369418973228),(1330,30240126844950),(1331,463909248217456662),(1332,8560320698775009263749),(1333,391851654649405462),(1334,69826572492892),(1335,3726571094801937383449),(1336,69520614221783755847368849),(1337,6174507061),(1338,8892267487368991350926),(1339,1031445275444158597),(1340,954863183070994486),(1341,631419546256495281921452195974),(1342,936832844864536709),(1343,999917878962200726),(1344,124258908332187),(1345,67077793030189),(1346,4649007398023202455628),(1347,1031448024424554697),(1348,15301746797),(1349,9445746397715198877729),(1350,1044961022799282285),(1351,972895731307806868),(1352,59380406329349),(1353,508962288129548305),(1354,9445818464106941358256),(1355,13825794191),(1356,328789163828887577),(1357,9445746397715669565593),(1358,125905154768936),(1359,508946894765039624),(1360,8523364153085175996551),(1361,9408879932815282159817),(1362,117657945956485),(1363,77077544414117043620905126),(1364,8523409190731657134287),(1365,569520428229275049360296050822),(1366,972895730301067411),(1367,9408965501208202059959),(1368,55528894382085),(1369,12953559214),(1370,60480052568102),(1371,314467903397433403022699077654),(1372,38387490413869084560539692),(1373,3800452665382795665449),(1374,38387195238940656766623769),(1375,67627347927110),(1376,77379554463064067738771616),(1377,77380661380305078804144288),(1378,77380144799408473029337248),(1379,9445746396066469306528),(1380,67077793423420),(1381,589329282504212405109125357576),(1382,508946894630821896),(1383,463926292795432998),(1384,30831297996714905113403396),(1385,56630687752199),(1386,77379554490082913703419964),(1387,1013431976379195542),(1388,463918595878494230),(1389,70126220951342822947627143),(1390,32946549349750620708782124),(1391,69826572509278),(1392,9445881516150925058238),(1393,77380661366797577248817318),(1394,2474731300440585523099456342704172),(1395,9408852906269715513494),(1396,596759038545247553771170816135),(1397,77077913376038258994585776),(1398,508966136420106257),(1399,68009493737162027396350088),(1400,495452589698654246),(1401,1035858154086539272),(1402,990910129817288756),(1403,117659959222405),(1404,572019282331623472),(1405,1148555358832672879),(1406,1080943079768596521),(1407,70126220901798828529885329),(1408,8117414159882596286597),(1409,56631627399206),(1410,1148550412104114353),(1411,72846304040972138493051015),(1412,6494006103054195196039),(1413,53329065615377),(1414,64075946473957405871161388),(1415,8523364146484884848772),(1416,70125999554385140944257157),(1417,574474001996506921287833665669),(1418,9445881516150320775340),(1419,30226466255621554296102916),(1420,34156176199688195116933124),(1421,1130533264211607716),(1422,70126147164360480325681288),(1423,250093509938992619872183500836),(1424,14647138180724011745284),(1425,12952436760),(1426,9408924968811891458255),(1427,508929300297359377),(1428,454896551270432809),(1429,544757998046121431976292982854),(1430,508962287257034793),(1431,4169401060404647960601),(1432,27203930345656096844718084),(1433,6107603004),(1434,3136320334185749331972),(1435,508960089106317320),(1436,508960090381459488),(1437,46733808074805),(1438,31131979875570177766735876),(1439,53332622876704),(1440,1787959290313760772),(1441,4685981958111746252841),(1442,1837530776884428881),(1443,283757015711555592),(1444,10000318516),(1445,549710667369639997507639894057),(1446,463924644199129120),(1447,495452590638030889),(1448,3173083187703512612868),(1449,4648863265240792809516),(1450,19042611016973841802141704),(1451,508942496047636512),(1452,21103462054624055964331078158848983064),(1453,981896878684758151),(1454,59929558425677),(1455,414377900197355526),(1456,9408924972110828871846),(1457,4295409716),(1458,1148541614467260563),(1459,34088551653395),(1460,463926292661289037),(1461,53332421550148),(1462,572010485097603104),(1463,106115690905654),(1464,65893393982526506367336588),(1465,3800421132488084480022),(1466,105559626096665),(1467,6174498869),(1468,122604070322238),(1469,117107988676660),(1470,463924642386993193),(1471,990910679573217332),(1472,1148536116775346377),(1473,30224768984008543076139012),(1474,69822679752751),(1475,15089684372816524361732),(1476,1085497268072390852),(1477,3726625152843020312601),(1478,391843407506776071),(1479,7674750854956036792453),(1480,131407545245776),(1481,69823350923296),(1482,12953329680),(1483,125357748133973),(1484,9408924972660919164967),(1485,328785314934104086),(1486,40134926139417),(1487,572019282331623504),(1488,62129185767492),(1489,53332018855968),(1490,69826572492860),(1491,2361457992901419450412),(1492,1819489987478298665),(1493,923346238124064922),(1494,508962289740324900),(1495,62129185759317),(1496,125351909662805),(1497,631424986385772037510161481862),(1498,4648867771589467684908),(1499,4648867771589669011500),(1500,14905216937577322717223),(1501,58035376073968822730784820),(1502,6778396717),(1503,33853243727977340482420752),(1504,9445602263832203878449),(1505,314470623664981465878099370028),(1506,564567156693471051244406833204),(1507,125908376821832),(1508,67076987822125),(1509,279807697290302658488111005712),(1510,33852284393686771224117264),(1511,2576143337577404545406726624821264),(1512,1040453574143418569),(1513,981902929958609095),(1514,999917329072070806),(1515,22542136057861),(1516,6328005190341552690588798599800251839134675065161369608568836),(1517,105007051849766),(1518,4685936903971114770473),(1519,118209782145156),(1520,544757998046270050763929100358),(1521,574472188349523076264823423111),(1522,69826370822199),(1523,77077913200375332196450464),(1524,59380540940356),(1525,633902378027517761154866208951),(1526,33853465142953269151776784),(1527,161085299392611),(1528,55531578957860),(1529,6778691661),(1530,6174548027),(1531,55531042086985),(1532,454910296508047396),(1533,2988701341749629755430),(1534,69825297129531),(1535,572024227247915055),(1536,9408924972110560370878),(1537,77077913371533560258298049),(1538,9408924972110828986569),(1539,56631627014151),(1540,990910129817288852),(1541,220698924347031577),(1542,360328107062009881),(1543,1819489987679658030),(1544,436889300592959505),(1545,572024229395554336),(1546,564557483995452875874476654644),(1547,69825297080375),(1548,77077913376038259464462529),(1549,77077913371529712034717846),(1550,972895727079120967),(1551,972895723387936791),(1552,554664240915893805352257519766),(1553,572024229395554366),(1554,1148548762098712766),(1555,490947890895298597),(1556,124801348304932),(1557,77077913371529712034717864),(1558,7969961829224622252167),(1559,1842020079102066713),(1560,999917329072046230),(1561,314465183056012789434441646124),(1562,52232909922372),(1563,1148550411030372524),(1564,454903699236659205),(1565,3800358072196287201305),(1566,463926292258414633),(1567,9408924972109419585729),(1568,59377990467637),(1569,68916741670855888258367620),(1570,463926291520200745),(1571,50581561843748),(1572,1824027674583752780),(1573,1783495277937418316),(1574,71939646596776401702412313),(1575,62129185620016),(1576,77078245336349749439611014),(1577,436900845800923153),(1578,999917328870326343),(1579,8191322699277344890918),(1580,70126220933327874010955926),(1581,631422266376505425373113540633),(1582,7248552027),(1583,35737148137504),(1584,574473094970082794893887996036),(1586,574473094970082798742581878982),(1588,463901001410486308),(1589,9445881515601102094555),(1590,4685981958109330333718),(1591,1837530776884404256),(1592,69825767161901),(1593,8191327264457543311495),(1594,8523395679932774531204),(1597,14631403599),(1598,436892599463739424),(1599,463926291318824992),(1600,55531914502217),(1602,4132561611055247695909),(1603,33853317532964733885784108),(1604,463906499438460975),(1605,463924641380319239),(1606,2089231806845254059076751080964100),(1607,56630687965263),(1608,2555860939762476901350322098241609),(1609,77077913394053208803508400),(1610,1148538315999994054),(1612,55531511914501),(1613,77077212210541897152167974),(1614,67077457584181),(1615,1076486768202145926),(1616,1013431426489106636),(1617,8302007727800893161668),(1618,119859250946199),(1619,33853944789819433645621292),(1620,436900845800595473),(1621,69825498636335),(1622,9445746393866841956512),(1624,65289410570967669760229522),(1625,9408911450314413629510),(1626,55531511914569),(1627,508962288934920252),(1628,1148550411634352305),(1631,77077913344508114606137545),(1632,8191327264458147291289),(1633,2988701340650118127654),(1634,508960090515644448),(1635,69521167687169556727668870),(1636,508963389319012425),(1637,463918595744276548),(1638,30225949719762040749342724),(1640,12684615772),(1641,8892375604550803234868),(1642,8523395679932774555780),(1643,508960090515800137),(1644,1085497268072390820),(1645,70126220505428727356121113),(1646,572019281391935567),(1647,436895898468360217),(1648,232759931426677612220204130308),(1651,8449622216635707965641),(1652,1013430876867567764),(1653,508946894630887441),(1654,1035925232349929606),(1655,77380144848955216427032752),(1656,508946894765105169),(1657,50581897322528),(1659,77380144799411771564171424),(1660,6376087637),(1661,391858252256043033),(1662,16040583295),(1663,1126026915805282482),(1664,508962287592579113),(1665,972894631594934405),(1666,53330676228118),(1667,77380144799411771899830473),(1668,990910679573143685),(1669,1837530777152921681),(1670,1085494518957596873),(1672,9445881521099398504670),(1673,55530505183240),(1674,8302025743298712903840),(1675,1085491219885859020),(1676,9445881510652964102334),(1678,66498779337646440899985460),(1680,574468863618817452035002777672),(1681,8707908163812835532964),(1682,9445746396616225120401),(1683,972895731106570390),(1684,4685909894469454929945),(1685,972894631594926228),(1686,9408879927867479834831),(1687,436884902143926289),(1688,69825297129527),(1689,77378373754327766762922036),(1690,8449622214436684669076),(1691,999917878962176135),(1692,4362526773),(1693,574474001627545014367587459225),(1694,328798508603850769),(1695,9445818439365111021713),(1696,572010484829003831),(1697,70126220505415531538866201),(1700,436896997912944672),(1701,1130525566757953671),(1702,8302034751047589240992),(1703,8449622213886123122823),(1704,69826572509246),(1705,8449622216635707891860),(1706,8560320698774203703348),(1707,77380661308244735987212496),(1708,123314566121771383975936044),(1709,8892362091551219982469),(1710,16108069005),(1712,77380660758732454125559833),(1713,7969714099905612644361),(1714,7969714099905477402633),(1715,571992890830938160),(1716,9408852908469007302810),(1717,69823436044572959950012569),(1718,8892402627247341117606),(1719,571992890495352854),(1721,131957301805245),(1722,9408875425917187055816),(1723,508967236401635369),(1725,1040449724912705683),(1726,8892267504963391987848),(1727,8892253978219376681096),(1729,1062977070776754213),(1730,1049465172316979241),(1731,70126220906302428560302216),(1732,55531981676597),(1733,77380661380308926557970608),(1734,569519521424225367597751271558),(1735,1148538315999994006),(1736,72846340934460285912645768),(1737,8523409190181364228249),(1738,139653010940109),(1739,37936372719621),(1741,436884902144024601),(1742,423386197419933718),(1743,1013422626436186257),(1744,12281446452),(1745,10805780496),(1746,38386715538020300621275180),(1747,631419546256445735178121560214),(1748,88859848212345678522023942),(1749,79171347292193),(1750,83569393803297),(1751,53332018757692),(1752,65287897906426778783727761),(1753,423386197889835033),(1755,14832804046),(1756,67076383744045),(1757,279805279438555332391464910852),(1758,15053007084392475664460),(1759,56629546852399),(1760,1022440824767094985),(1761,1764713253186938012756388855562244),(1762,50581561778213),(1763,131957436235919),(1764,50581092057133),(1766,88255274414892394825711620),(1767,72846562344937562689806512),(1768,9408852905718818726041),(1770,1153061707440677054),(1771,1031442526463664276),(1772,1071983720276877513),(1773,463909248888594464),(1774,4686022496006085025847),(1775,1153061699789250623),(1776,62129655373872),(1777,1130525566690705558),(1778,77077802650529023699435670),(1779,69826371133527),(1780,67076719624269),(1781,7674768869354546274446),(1783,8855482116403384426692),(1784,77380661308244735986761873),(1785,572019282331312175),(1787,436884902009765913),(1788,53332018692149),(1789,9408852905719624179910),(1790,9408924968811555397777),(1791,1153061707239112827),(1792,463893304023654407),(1793,463901001746030614),(1794,1153045213960806545),(1795,47833453633555),(1796,463918595274121235),(1797,2662693),(1798,2271751207637107473949635981131780),(1799,33539064520742),(1800,56628540219439),(1801,495452590436966473),(1802,495452590638293065),(1803,47832447000584),(1805,6644531285),(1806,51682885181459),(1807,508962289404780617),(1808,1085491219550249153),(1809,31133160660864922755940356),(1810,88255274419400942658322436),(1811,4649011904371877331020),(1812,66498779337646440900501652),(1814,1148538315932745878),(1815,47832447107091),(1816,67075914219597),(1817,13503584176538181550119),(1818,572024230469156911),(1819,3689691127350883926025),(1820,14315123789751604518916),(1821,423386197419933721),(1823,1080917243191697440),(1824,508960090515742793),(1825,34156176177170197047123974),(1826,9408852905719624155286),(1827,9445818456959444689056),(1828,53332421533776),(1829,62127776063527),(1830,67076383842349),(1831,84023517582450822507331602),(1832,999917878961823879),(1833,67103352950413652806238343),(1834,1040455223679312073),(1835,4685981961959097663543),(1836,2069045966237253913933491984211972),(1837,38386900045993434027507756),(1838,4027015221),(1839,123709689569425),(1840,1022438075987951764),(1841,53332622811168),(1842,1751935993403334700),(1844,571990141984759834),(1845,1144037465621504206),(1847,62127776047145),(1848,8892402627796626940069),(1849,21761550277852453192908804),(1850,508967237542551600),(1852,51132995616845),(1853,436896997912944708),(1854,1085494519158989007),(1855,60480052158502),(1857,495452587550908438),(1858,572013781216305199),(1859,999917878961954963),(1860,55528894382121),(1862,999917329071923353),(1863,3542193746401240399948),(1864,2576145821316423411486934679609385),(1865,631421661064923781390836826246),(1867,38386826250011039647588405),(1868,572024230469533775),(1869,53332421566486),(1870,64987179116064012466552977),(1871,1783478785128718412),(1872,752686888506613150203798364169),(1873,9408965508355497320620),(1874,27203967239142594794635270),(1876,990909029500002437),(1877,391847256133115929),(1878,6510256210),(1879,69825498636350),(1880,963883583378350217),(1881,72846562326921515114274992),(1882,10847144917140509089798),(1883,454892702644117512),(1884,1071984270166999175),(1885,391853303446970393),(1886,314470926154717812563137478702),(1887,3800484190580187258921),(1888,508960090381541455),(1889,463904850171043881),(1890,463901001410486280),(1891,1085493418036633764),(1892,508929300431577105),(1893,4685972942113311342617),(1894,3959873589),(1895,28715419661567709145317420),(1896,3763527634444456624153),(1897,103912372576357),(1899,3800421132487614603289),(1900,549493036447866899),(1901,14647264289761727758386),(1902,76775645023141755612676297),(1903,51682885427219),(1904,495452588557656105),(1905,9445746397715535364256),(1906,1010192925337509784204096380972),(1907,391851654649405465),(1908,4685936913316963606569),(1909,55531914371117),(1910,360328106927661061),(1911,31131795439656287464644612),(1912,40135865606151),(1914,25993934493259411985842180),(1915,436884902143983641),(1916,34156176055558711644823556),(1917,2048766024654777453000669905854468),(1918,7248502869),(1919,1004372540053184550),(1920,463904850170945558),(1921,328789163828871193),(1922,311994743623349224523654709292),(1923,1035941177416278183),(1924,34156250045217882449068076),(1925,53332018733109),(1926,508963389520125993),(1927,8523710524),(1928,38387564173822132165812249),(1929,572019281995767863),(1930,8302034751048126169233),(1931,314470925711986937148620578848),(1932,4503229787095153064152411465392153),(1934,4685981954812607651913),(1935,508966136688746544),(1936,14160724053),(1937,126457260597391),(1938,1787969187931750425),(1939,38385424153325907137044505),(1940,4501514503079120609313),(1941,53332421566544),(1942,55531847458889),(1943,549493033964593171),(1944,3959857188),(1945,14647174208971610841094),(1946,572024229798355023),(1947,454910296508039221),(1948,508960089106128937),(1949,6107603012),(1950,55531444805705),(1951,3173168776439746789401),(1952,35738289135648),(1953,15100813376),(1954,727939572700690847966047551493),(1955,463926292795170823),(1956,1787959291387576345),(1957,69826370871355),(1958,572019282398552126),(1959,69826370838587),(1960,483381),(1961,2324505951910792208401),(1962,40134926082070),(1964,67077457748045),(1965,572019280452378672),(1966,360328106927792153),(1967,8302034753247350694033),(1968,283753167957860360),(1969,17531453724441157293981700),(1970,508942496182009897),(1971,30226281761150422068125702),(1972,68010268689594547875405984),(1973,7248535643),(1975,7248240693),(1976,571987392802971689),(1978,508963389520388169),(1979,508942496182009901),(1980,62126769553453),(1981,62129789599789),(1983,463909248687333417),(1984,30829748429675369062522886),(1985,67077793497165),(1987,108308271325257),(1988,382846105198592005),(1989,1819524072808636460),(1990,572019281995808830),(1991,10773348928149529100292),(1992,508946893221715985),(1993,67627347927078),(1994,4685981958111276490793),(1995,27203967257159742351622150),(1996,123314012683421475182051360),(1997,1787976884513071108),(1998,56631426015279),(1999,11073413173),(2000,47831507476487),(2001,12282175528),(2002,62128782958640),(2003,4649065948117497135180),(2004,77077323021672859131453593),(2005,123616465476733266517180420),(2006,62127776309296),(2007,123709890969806),(2008,110621361578704934185320486),(2009,441403896880578610),(2010,2089231806845254059076751081005060),(2011,69824827506767),(2012,15101305038),(2013,29017540436006924584230928),(2014,3557064723),(2015,38387453461827544915828780),(2016,51132458672198),(2017,1044962114592628775),(2018,3726535069854014488582),(2020,4095641094161963606038),(2021,1148550411231912081),(2023,46733271146501),(2024,123616428434603792144596998),(2025,6815166954715201037145109479039009),(2026,508958989997170729),(2027,8855504629451168415892),(2028,9445881521099196784812),(2029,3431477246563149266988),(2030,21103786568223535939442643953273323524),(2031,9408924972109151125670),(2032,123705863905296),(2033,441400596197974035),(2034,2271877491727505767392287643779116),(2035,7248289851),(2036,4648867771589668995111),(2037,252556090025577527100190015492),(2038,62129655373895),(2039,222855504012178968679329153063),(2040,35737685041193),(2041,311980235037594166445973274646),(2042,1085494519158644788),(2043,20937105661722705870220209271324483606),(2044,490921499461754888),(2045,9445746396066402181280),(2046,314455812589526081664652034054),(2047,158883322904620),(2048,508966136890007593),(2049,1148550411634647238),(2050,77380144799408472895103136),(2051,807160482324201356930176049158),(2052,1783487578738401321),(2053,217709544120398),(2054,46732801024005),(2055,30226281806193013062418436),(2056,30240126869509),(2057,50582702825532),(2058,7248511027),(2059,153824745646608909613974662776849695023122),(2060,9445881521099398504638),(2061,77380661294669605875671081),(2062,2555863417153749640113457493278761),(2064,77380144830927622167339181),(2066,508967237542346769),(2067,30225285519868054475153412),(2068,8855504629449289269370),(2069,1085491219885859022),(2070,132506252427473),(2071,436889300727111688),(2072,1153061707239350462),(2073,436891499952111624),(2074,436889300593090577),(2075,4169401049959085973521),(2076,1085494517682479270),(2077,36875558263498165526577196),(2079,314473646016437503046470606892),(2080,247613700556333182251805229060),(2081,100061396803607),(2082,436900846203306001),(2083,571996308418521763055471616145),(2084,38386715538020300755558444),(2085,391835709717291015),(2086,4706091021635264702561671072637064),(2087,68010120926460533521105029),(2088,8117526774614708133940),(2089,4169401049959085973511),(2090,14905478154053499658272),(2091,9408884439714383716527),(2092,29140413947945),(2093,122608030015634),(2094,70126147164345635039248436),(2095,8117540287063193198726),(2096,584377824689800799288105926788),(2098,40134322102289),(2099,40136536694801),(2100,508962287793905705),(2101,70125556787483129102409863),(2102,314470926228392185669124931588),(2103,508967235126427693),(2104,2069028632356399463574783756935207),(2105,38085258954455229361668140),(2106,29140413915141),(2107,8523368657784918974599),(2109,2287643987311497232388),(2110,8228238769199743402124),(2111,1842034374364053553),(2112,553978492522766369),(2113,9445881515601102069975),(2114,10847144912193109417993),(2115,77380144830941916288123055),(2116,1736791),(2117,110016382146551106977308716),(2118,571992889958408224),(2119,14905541230836763238432),(2120,8117526762517664243845),(2121,1040457422299799716),(2122,62127776047141),(2124,1035932929870848134),(2125,2576143351783574328584661903982636),(2126,1031444175731146949),(2127,436884902144081945),(2128,30226466282644251840389124),(2129,990910679573143686),(2130,9224371956932157210771),(2131,4685936895723972141081),(2132,7674732831760427630725),(2133,571996308270952321763145040020),(2134,69825095983126),(2135,38386973864502624180953141),(2136,572013781216280623),(2137,574474001738252496559116836999),(2138,55529364168745),(2139,454896551404675113),(2140,10773348923201055662093),(2141,125348016988201),(2142,900799096821628960),(2143,14646962521644095184919),(2144,105565935550637),(2146,33852284393686771089858576),(2147,436889300727177233),(2148,2555838655028122767142953408700441),(2149,9445746397715736731841),(2150,3800421130838347161625),(2151,752156666665238569),(2152,2292184664664898370058439830601767),(2154,88859811120687052333850660),(2156,4649079440771954163756),(2157,77077507516136843392909465),(2158,117108257234996),(2159,33853944789817235360546820),(2160,508963389520404559),(2161,436889300391763993),(2162,110621398517234025747955790),(2163,110621398472192531379150926),(2165,1062975420302393508),(2166,77077544396112542662516937),(2167,274853519207739438184538759212),(2168,900782054391398432),(2169,117112150016204),(2170,114906549305452),(2171,572019281995980887),(2173,97926681115946059326627910),(2174,2028481149447986733830678185058374),(2175,77077802691065268636467366),(2176,77380660758732454326886425),(2177,436896996973273113),(2179,59380405968901),(2180,3800421132488487018521),(2181,56629077106735),(2182,7010587004608040738951),(2183,132505782591689),(2184,4058747614811174461495),(2185,554003234219024457),(2186,549501282114150408),(2187,70126220505415531740192793),(2188,571992890830880815),(2189,109953914445846),(2190,33853944663714794848952324),(2191,572019281861713973),(2192,33852062992223840661471248),(2193,633902377990552206066352316566),(2194,508962289740324937),(2195,9408924972660920164535),(2196,9408970004807829496006),(2197,46246910166889429310300213),(2199,67076719550524),(2200,1013431976379195590),(2201,436884902009708561),(2202,10133643272),(2203,8191322758108934250504),(2204,12953509940),(2205,70125667467947571359662214),(2206,50583239622709),(2207,628946386297930151885490462885),(2208,216195324652363781),(2209,1044961020785205301),(2210,13429734148748914237484),(2211,62129789771824),(2212,3136315830584914329644),(2213,1753173),(2214,549710364953505967435875033096),(2215,17593863954439),(2216,79169199546393),(2217,105562780213273),(2219,1013428127752904905),(2220,7969961822626344124548),(2221,130307430523052),(2222,486445391383535689),(2223,454914145603985449),(2224,72846304000439192561197189),(2225,1153061708313092311),(2226,71939388270291888180371598),(2228,76775054659769705311027350),(2229,9408884439714182652111),(2230,38386900045993434497392686),(2231,224854490456110),(2232,110511187370000),(2233,1148550411634647175),(2236,1837521980522872908),(2237,3394583758416938008601),(2238,3800484196624749502471),(2239,968374535534575763),(2240,999917878962077875),(2241,117661972742198),(2242,4169401057653721137177),(2244,279807093676060184251115978796),(2245,963853893275656326),(2246,572013783632502857),(2247,772461571086615318675224158595885870416136884858881622020),(2248,463926289976598566),(2249,77380661366794279854874822),(2250,35738289086512),(2251,1143997876691714056),(2252,8302034751048126169248),(2253,51133398310982),(2254,8302034751047320346717),(2255,508967237810921513),(2256,58033752512737373753475097),(2257,28715308972093318854197292),(2258,123709353959557),(2259,6174711827),(2260,139652204838999),(2261,1035942826683719814),(2262,38386973868998526354579500),(2263,62128111853641),(2264,549710364954037452123342520454),(2265,139652339761278),(2266,8255152181),(2267,7248552021),(2268,123709353918617),(2269,1148541614467752086),(2270,1044961014946766885),(2271,572024230469304367),(2272,15905841244),(2273,21442154643463),(2274,596759038582136548216446255279),(2275,62129185398825),(2276,7859258839083149664308),(2277,4685905389770248912958),(2279,59379735519302),(2280,4169401060405856100425),(2281,138847336004556071919163742092154506379268),(2282,8302007728900136337558),(2283,67625804152854),(2284,314470623480486995295358853164),(2285,2576135916889377861236767328682028),(2286,11602029744235765462314921745657111769399194665004),(2287,27203967252656141717848108),(2288,486444291267928137),(2289,9445746397715736674457),(2290,53331481927712),(2291,4686022487208381456452),(2292,18438148129684525821345796),(2293,7637744768020833730696),(2294,120411020501140),(2295,4169428067157797052452),(2296,508942496181952553),(2298,35737819324452),(2299,1076479072627450006),(2300,38387564236884622717698094),(2301,532377689003484988348226076697),(2302,9445818456958974992544),(2303,14646994047942407692292),(2304,105007051874326),(2305,846764701010518156),(2307,4648863265240792793127),(2308,1031448024021803156),(2309,8302034749398523125920),(2310,38083524775852071021019158),(2312,1013430327178879126),(2313,106113677205529),(2314,990910679573217433),(2315,77379554490089513793355921),(2316,3557171245),(2317,77077913376038260135559344),(2318,53332018831392),(2319,279807093676073700546348187692),(2321,314470926228486768960565788716),(2322,7674777889197714972805),(2323,9445602264932790157472),(2324,9445746397715736690841),(2325,4685756755037546512428),(2326,69824290562056),(2327,1787969185918369801),(2328,999917329072046233),(2329,77077913371533560258347208),(2330,9408965510005369061569),(2331,9482495736586058236044),(2332,123709555384467),(2333,572024230267854903),(2334,72542264440274665255387161),(2336,62129320009796),(2337,110511187443849),(2338,12953559092),(2339,98531217821736868141146180),(2341,572010485164662857),(2342,8523368657784918950023),(2343,1031445275242733715),(2344,14295408774),(2345,1013431426824708302),(2346,4686022494356817854511),(2347,4685909895569301995545),(2349,72846082639509208333557920),(2351,69219305198682468769243342),(2352,97927160843884165750923334),(2353,8117549265121832960133),(2354,72240992355726661814173829),(2355,40133852315653),(2357,123708816695429),(2358,116561655931021),(2359,508942495577907241),(2360,247727118711201797),(2362,8560329705973458854023),(2363,14295408692),(2364,53332622925856),(2365,1787959290313637892),(2366,279807395427845694397916512297),(2367,32988905971753),(2368,77380661375804225942151314),(2369,60480052420646),(2370,77380144830940816575168676),(2371,69826572566636),(2372,77380144857964064479494320),(2373,102815344263220),(2374,77380661308242536896733344),(2375,2089330851418863430236513182613508),(2376,1085493419445952713),(2377,7933005263191407755399),(2378,2576135918400793430707230954848280),(2379,13429734139950069620777),(2380,110016751094943378238251052),(2382,216195324518277127),(2384,72846230222470646263742600),(2385,2576168111189524007851115193942074),(2386,255041643134230372695291396100),(2387,61026586763311),(2388,4169324478868675223593),(2389,1416249785051858071799064795492179242675150872),(2390,140204578554060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d863b089951529 0x11924cacb7b05d9 0xaac12149a5934a 0x20e62b2883898c7) (w 0x48ec633c4990fd9 0x31e6384893918ef 0x472a5cfc68b173d 0x325e2d18c838b56)) (q (w 0x32be4518095129a 0x1d9a65dc4ed1bd5 0x119442b81690b32 0x13842768fb90da2) (w 0x26c58480c5055a 0x119265ec0490086 0x27d611984f713ea 0x11948f6860918d5))) (q (q (w 0x32c42b84e109ee 0x1664751443b8876 0x250c42b821d04c2 0x2fc276810302ca) (w 0x2fe93b85b7001a 0x98425a92ad1d45 0x27442b830f056e 0x10ec05f80c50136)) (q (w 0xe1205fc5b724ee 0x87c1b2809b2406 0xe162b4923884c3 0x2bba21dc79510e9) (w 0x2a64101889500aa 0x1d943b488a10512 0x177465d84648b33 0x99413385990bae)))) (q (q (q (w 0x70c0f88ced0722 0x40c44b4599911a 0x226423280950b72 0x5bc2ed85d70bba) (w 0x45444d8809b0722 0x32ee5a4816c95df 0x3145a488bd16e1 0x250245ec09b06ca)) (q (w 0x12b42ac8e450c0a 0x22644a788bd0966 0x119444b84e1012a 0x32ec2d885b90b6e) (w 0xe3c1b2809b15de 0x5bc2cc83091362 0x10ec16691510266 0x387c322889c8967))) (q (q (w 0x22541f288a10d06 0x1dc4d48237055a 0x138405481610192 0x163c232889702c6) (w 0x16742d885b90b6e 0x26c1b28009001a 0x11402580c48153 0x226469b8e2d0c12)) (q (w 0xc3c6358597012a 0x5a444b905b02b2 0xd9404d80a90206 0x344d8838f0722) (w 0x27d415b80ca8097 0x394471687630c12 0x25450b88990bb6 0x2fc52c8897197a))))) (q (q (q (q (w 0x1bb4021804903ce 0x4544259804b0612 0x10ec0b78395059a 0x10ec0ba889b061a) (w 0x108490590888093 0x2ac366860f096a 0x119452c85dd09c2 0x3846cf81671ad2)) (q (w 0x2a94007918b01be 0x2fc844404b9132 0x12c023804f0082 0x16dc844404b9132) (w 0x2a4186804a8153 0x4992025c3951132 0x35d43b3860904da 0x29641ae92810e5e))) (q (q (w 0x264418781651286 0x25c07f85db0766 0x387c321889c8153 0x31461288950042) (w 0x2ac36691652152 0x26c411988a10bb6 0x9b415b801c817f 0x2fc50b8767061a)) (q (w 0x3ee472f82330d3e 0x26c4054859d0b62 0x3fc04b82610c6e 0x4a40958897001e) (w 0x454402583150bb6 0x4cc0ba80491136 0x761ca816f0876 0x3f9c024d0d9233d)))) (q (q (q (w 0x215c6e086848097 0x1a8c75186670cd2 0x49dc130919f0b1a 0x22644508095112e) (w 0xb40b79151113a 0x13c026888d003a 0x2a63ca812f10ea 0x16e405084eb1155)) (q (w 0xd9465288571756 0x1c4c4d8838f0ebe 0x134027866915c6 0x1d643b48795025e) (w 0x740b780a90d7a 0x353423240a9861a 0x1a1421f840b017f 0x1cbc2c686630ed2))) (q (q (w 0x3863b38c250eca 0x11946cf915310e9 0x1b2407085d70bba 0xc1460a836514b2) (w 0x47c06f830d0606 0xe5416680a901b2 0x2a600e802d02de 0x163c36387310ecd)) (q (w 0x25c1d981631f72 0x1cbc273858c81b3 0x36452c86c90ece 0x18dc13089b1060a) (w 0x21d4007915101fe 0x49c2ed81290256 0x2a600e816f0152 0x2a406ccdad1135)))))) (q (q (q (q (q (w 0x10e444a40a98f2a 0x225c04a91e11132 0x3a070c59d0b6e 0x26c11183b302a6) (w 0x1a24070816702da 0x7b40f48b4914b2 0x386450802d113a 0xfac44c90471129)) (q (w 0x225c005809523c2 0x16e42db858f0d12 0x22740b1816d0b3a 0x261444a4103805a) (w 0x225c04a889913f2 0x26c0818b4924ee 0xe444d88aef14b2 0x22840708309071e))) (q (q (w 0x22748a8830d059a 0x74016816f0152 0x3914340846481c3 0x30ac4a08e47055a) (w 0x1d6435e85db0852 0x24c52c41038ed2 0x3814771865915de 0x226404a88970b6e)) (q (w 0x3843b484f70206 0xc3401682cd22a2 0x21d40b7801d0152 0x36ac44d409381b2) (w 0x24e3ca80928153 0x3863488a4117d1 0x1acc358916d0a71 0x40e391874f124e)))) (q (q (q (w 0x1f3c3c98e1d1455 0xdcc1cd836d1cb6 0x3d1c5e480e10206 0x3bf464141038e46) (w 0x3d34501411f9406 0x184c56a859d0732 0x2252094c16f096e 0x472c2df8f3d1322)) (q (w 0x2fcc04a8899124e 0x7b42079158825f 0x1a8c44f809f1ada 0x17543a6903f08ca) (w 0x22542b189910b7e 0x1a1c245896d1716 0xdb47878b3305be 0x13dc09783730732))) (q (q (w 0x2f2404a889922a2 0x249a04fcbf30e46 0x11941cc848b0eaa 0x16742d885b9129a) (w 0x27e04a8bf3013e 0x14b2097ccf90b9d 0x107408f8caf0d66 0x254451872312fa)) (q (w 0x212c5ef8308823f 0x225402a81c30ac6 0x8bc781820503fe 0x253478785ab194e) (w 0xdcc1cc839b06da 0xb444f811f06d2 0x25444c809f113a 0x36b4186888d059a))))) (q (q (q (q (w 0x36445080931146 0x225204fc43b0f2a 0x329c1ea822f1e06 0x16b208fc8a1113a) (w 0x1f54413884f08b6 0x47c0818bc91f16 0xdb44a68f0f08e6 0x1c8c1b983990736)) (q (w 0x6545dd4103912e 0x22541a4839d1e06 0x16fc2e682070a72 0xc5444c8103124e) (w 0x27c44b85b724ee 0x36b4186888d072a 0x10ec451915101b2 0x227204fc7950126))) (q (q (w 0x65401682ed1da6 0x22544b08f03113e 0x49dc18a8e051132 0x228c8a880d9059a) (w 0x223414487950876 0x27c36b8773061a 0xeaa081c3950126 0xdcc1cc836d0d16)) (q (w 0xb444f8d5115f2 0x40c44b86f1113a 0x223404f828908f2 0x24e04988a3061a) (w 0x225204fc0eb112d 0x48bc21a41038052 0x1514031853e823f 0x2d7c2e98f5482c3)))) (q (q (q (w 0x386c1168cc90b7a 0x79e516913d196a 0x2d7c91785d30271 0x332428383b91022) (w 0x386c291852719f2 0x149c8338bec840f 0xade3b48d56855b 0x30ca181c87124f1)) (q (w 0x149a120cc130482 0x19f444643058b4e 0xd763b4894a861b 0x10221c7c5691581) (w 0x13bc6be43918ace 0xf562f090ec8767 0x2572204c5632519 0x146445b44218aca))) (q (q (w 0x10ee3608ae88873 0x4a82214c7690851 0x159c6b5443f87b6 0x2be00480ae8967) (w 0x14c225ac1871be1 0x1ab48fc44e1849a 0x14b61a98c4089cf 0xaa298c3872061)) (q (w 0x1c8c5ff402b8016 0x14fe0bf8db08a73 0x370a1fdc3fb092d 0x186c8be4497833a) (w 0x165e22d8bc28b1b 0x22322ccd12b01e9 0xa9444642a38546 0xa9e153888c854b))))))) (q (q (q (q (q (q (w 0x22320d6c1ad1119 0xabc4464297852e 0xac6158888c855f 0x2232302c6791119) (w 0x19ec44646598cde 0x19be339888c8ccf 0x2232339c6751119 0x15cc44643118622)) (q (w 0xace159888c8ae7 0x223214dc29b1119 0x82444642998532 0x226044888c8413) (w 0x2232045c08b1119 0x1d4446407f80fe 0x1ee03d888c80eb 0x22320d8c1b11119))) (q (q (w 0x77c44642118422 0x7960f2888c83bf 0x22320f1c1e31119 0x6d444641af835e) (w 0x216042888c836b 0x22320f0c1e11119 0x84c446431b8636 0x7be0fa81ee8427)) (q (w 0x7020f8c1f503e1 0x7d40df41c183ea 0xc960fa8324837f 0x1a0a33ac1f50d09) (w 0x7d433f467983ea 0x2360fa808c8cf7 0xc8a193c1f5064d 0x3445d41f583ea)))) (q (q (q (w 0x19f604a8e568647 0x3c3a33fc2c52555 0x1902340c3571ff2 0x78c3324683953a) (w 0x1b367cf86408d0b 0x2372378c6b324a9 0x1d7e47188db0376 0x1cfa425cc4921c9)) (q (w 0x190c343884f949a 0x7ba321c2e5032a 0x1814341488d84c6 0x457439b8f369157) (w 0x1cdc59d48b7877e 0x431239bc47b0c56 0x22ee1028201177a 0x22ba45ec8b30ff9))) (q (q (w 0x412c42148afa096 0x111c890494b86a6 0xb141298c7892bb 0x5024c2c2fb05fe) (w 0x5062fb848f10e2 0x26a662e8a031509 0x214a0a0c1410be5 0x324415c85091f56)) (q (w 0x8e215cce0907ea 0x286c6f48c17092a 0x35047578cab1bce 0x261211cc7230b8e) (w 0x1c8c1b8923b1792 0x3c0c14090e4930b 0xfd46d28eb50332 0x15346d98b210e0e))))) (q (q (q (q (w 0x1f0c2a481171b3a 0x42b43f0884d1022 0x4c17141178226 0x6bc10949b18272) (w 0x4102552c2a713eb 0x11bc1e64ac18e1e 0x2145ef4ad58a4a 0x2ba660391c295c7)) (q (w 0x19ba577d00d1f11 0x1c4c330866903de 0x6da330cd110d7a 0x1e120dbc71701fe) (w 0x46fc4cc4af9a34e 0x1c8c2d485c90bd2 0xa9c14d82228bd3 0x20be2d3882e9643))) (q (q (w 0x2dc634b83dd0c89 0x32222ac6a708a9 0x1d8a01fc0cd007e 0x29924edc76513b6) (w 0x1c2c0898cfb0c9a 0x2eae00f808c8c9b 0x16b4147868b1e3d 0x1f543c188290fae)) (q (w 0x1c4431188149777 0x1204013850107ce 0xd3c0b685350f9e 0x1a3c32c44818692) (w 0x10dc30f863f1cd2 0x1b6444e81950b06 0x25345d289eb0d16 0x40a444f84811e1e)))) (q (q (q (w 0xedc24f827f0d4a 0x16dc07b885f0cfa 0x2254391856b2372 0x179c04a88a1112e) (w 0x3d443fe4481857e 0x2a0c28d8583924e 0x58488a4bbd8e46 0x396a0b0c723090a)) (q (w 0x5843918a831ea2 0xc425e1c89510ea 0x38d4448824f1532 0x224c5e1827f088e) (w 0x172c0b0880d062e 0x225424f872310ea 0x2f0e7a8899882c3 0x2eea5f6c7231506))) (q (q (w 0x3dbc64e806d00d2 0x1a2c6f491150e7a 0x1c8c541849f17da 0x6421b4bbb8a36) (w 0xd4c64e82e50db2 0x1f3c3fe922f1456 0x2ff45de4bed9506 0x42b408b811117da)) (q (w 0x249c70e8bbb08b2 0x127c0b089710a36 0x25443a88950e46 0x80c1fb897a822f) (w 0xa2434582f30d1e 0x327429c926f06da 0x224c39183530122 0x5861778fa30626)))))) (q (q (q (q (q (w 0x171c78e85a1215d 0x27044c384811136 0x127c08b86d71122 0x225404a811702c2) (w 0xbce189889282c3 0x45e0b0811712c2 0x584352867d1121 0x3d443e54117822e)) (q (w 0x12061a88f7682c3 0x1b3c2528adb2275 0x103c6ec866d0c3e 0x3bbc01c8fea8d1f) (w 0x3a244d081390586 0x1b3e537806d033e 0x25ee01b803b0271 0x27124c3cdb71a11))) (q (q (w 0x2e044c38c950b66 0x27161a990b49343 0x1c7438c81050ab1 0x4160938603081e) (w 0x26961ea8c951349 0x80a073c15301cd 0x299c46841539ac6 0x349c66083ed0212)) (q (w 0x35d423285e11266 0x23ec2888883121e 0x1a9c1e249339206 0x1a243f386530336) (w 0xdac1b781cd0c36 0x16ec1ee853a95b7 0x2eee1b4850e87bb 0x1a8c3868bdb0ecd)))) (q (q (q (w 0x2ef60e68ee116fa 0x27bc5648a4d21b9 0x187c0da8a6897b7 0x103c82641b58cb2) (w 0xf8c5474bed8ce6 0x301e735853497ff 0x41a0dfd13f037d 0x3e32083c3d30cee)) (q (w 0x1a3a1e9c9bf183a 0xf8c1a149bf9af6 0x30761298f80982b 0x2d2e0e68eff1695) (w 0x76a235c46b1c4d 0x88a615c371143e 0x94c4ff4297852e 0x2ba619c277228e))) (q (q (w 0x644b940998132 0x24c41a78496815f 0x124c2a4449792e6 0x41cc36f454b8a96) (w 0x3f0439e4c419cde 0x31e605c8c6b8d16 0x243a641ca171d45 0x32460e181cd09ae)) (q (w 0x1602657c473194d 0x5ea2c0c1e30cb2 0x15ba0bdc34d1ffe 0x1441f456f86e6) (w 0x25c47ce91a2800b 0x186c55c874f12aa 0x68c3174cbd8e46 0x10f471641a38d26))))) (q (q (q (q (w 0xf045c1443d9b1e 0x1b0c30087008c5f 0x19bc0ef831c8c03 0xc760e68a5083bf) (w 0x294603582871d89 0x148c5af870b0ba5 0x40aa5c1c06d0272 0x159486d82b7164a)) (q (w 0x333e26f9228856f 0x338e3028a9d0c89 0x33962ed892f1b19 0x3ee42458b830b79) (w 0x167489e8357116e 0x356c6a7800e99db 0x2f4c361919299eb 0x341c2dc85b108ca))) (q (q (w 0x323c15c4d098bb6 0x19746408c39086a 0x338a15cc61b07ea 0x1e0232ed09d0d2e) (w 0x30e635e921b1426 0x343e841842108c9 0x119427d80990a61 0x15942a0842119aa)) (q (w 0x34ca04cc5db1072 0x20e468744fb8322 0x1d942558ce48a63 0x176c288855d2262) (w 0x14d46958ca08a83 0x37542324ca196f6 0x22dc4694d1b9a32 0x391a68fc8cd11aa)))) (q (q (q (w 0x436c2324d338312 0x2a944424d459072 0x1a8c1f6804512aa 0x458c7168e930dde) (w 0x1bbe2ed8fcb0eb6 0x49b459d834918c5 0x6bc34c8645076e 0x1d6e4668d1f0c0a)) (q (w 0x1d8a4aac4211a89 0x176c552c233255a 0x1c042538d849a8b 0x3912253c4df0d86) (w 0x1a8c0848d479282 0x406c18e82ff07da 0x489a6a7c5db039a 0x3ea42324d578312))) (q (q (w 0x356e2b5818f200a 0x175e2d785d70c25 0xac45758a951a2d 0x345e35e87590cde) (w 0x1984334804d1c89 0x344438986bd1282 0x1a6c37f46618bb6 0x11946b5c4eb1abf)) (q (w 0x3912330c661082a 0x35c6007812b0dda 0x33822c9c5931555 0x2484387850920ea) (w 0x2aae94284649243 0x2b14563818b08c9 0x1a6466c418b831e 0x16bc27241af835e)))))))) (q (q (q (q (q (q (q (w 0x215c2b486150c22 0xe9c6a2438f871e 0xc342ed8c372042 0x16be3c29054874f) (w 0x225445084cb1745 0x224c78588968c2b 0x185242bc31b1136 0x226c44988971b5a)) (q (w 0x41fc22e461590ae 0x27de11489f690af 0x154a2d7cb670b5d 0x1d9438a8d4b193e) (w 0x169c0a04ac78ec6 0x1ee4422414186a6 0xedc6714c9f8352 0x3c2c18d4ce38d0e))) (q (q (w 0x50606c81409a8b 0x5026a5c9831f69 0x338c46941419a8a 0x2a1479e8f3b1dfa) (w 0x17cc247921d012a 0x1d144cb85a70bee 0x24c43c4d79912a 0x35e66bc8d7d82ea)) (q (w 0x2d341db86190d05 0x338c4424d8198fa 0x2a1479e8f3b1dfa 0x3b944524ce3812a) (w 0x25436b8ce31152 0x17cc2478cf3243a 0x21f2452c5a70bee 0x17cc24788a522f6)))) (q (q (q (w 0x22962d3921d0bee 0x2292454c3b70a4d 0x5043a28d7901b2 0x3eca0a0cd450c2a) (w 0x22b41c146158afe 0x20348b783a50742 0x50444b48a588ba 0xa4c0b087d88283)) (q (w 0x366c50c89830492 0x50444948ad82ea 0x46dc8de85268283 0x226a6a2ca2d19c7) (w 0x332494c41418282 0x1ed43de87d11092 0x16ac117870d0352 0x14b48da82e105ca))) (q (q (w 0xd4c5998fcf1472 0x1abc3734d79916e 0x1f443c184bb04f2 0xb9411781a90f6a) (w 0x32dc8d7899f0a5a 0x35e41a98b331236 0x772357c3531f9e 0x1c243868a831992)) (q (w 0x3f3c59982e105ca 0x1f941bd41dda35e 0x115439d8e1a86f7 0x281c32947e59992) (w 0x1b7c1238dbf084e 0x1cec7ed8f09243e 0xd5c3f285bd0b46 0x3dd48d78f5103ba))))) (q (q (q (q (w 0x1abe35788e511ce 0x3d9c78483fd0ca1 0x16ac1178b190e1a 0x2cec29682e105ca) (w 0x25d47e7899f1472 0x23cc1a98b3311ea 0xc6c1fec6af11b6 0x29c03a80c28d5f)) (q (w 0x30e52c8b4902be 0xfc065809d16b5 0x29c111415f9cbe 0x182401f80cb0136) (w 0x57c23190830b26 0x42948d8459380ea 0x11843978517083e 0x17ec309446188c6))) (q (q (w 0x13b400780df01ca 0x119420f86371b3e 0x3964cb889081bf 0x57c3988157068d) (w 0x1d40c380c30b26 0x129406240c39692 0x1d9c0ad8dc70da2 0x29641118a17068e)) (q (w 0x1d406182a50532 0x21745a485db030e 0xcfc28b8d688187 0x55e03a859302be) (w 0x1e9421b83c1000d 0x1b7417d814f026a 0x1c9c7f382c5066e 0x47a003cb671666)))) (q (q (q (w 0x47e70887cf07e2 0x1c42b84bb10de 0x2d9c0b7827102ae 0xda47bc83a1073e) (w 0x296c778859d0186 0x46bc0728b331692 0xa6411140c393a6 0x2a749458593054a)) (q (w 0x21720a7c89d10ba 0x12ec3734157830e 0x46bc5998f0905be 0x1b8432782fc82b7) (w 0x28743468709078e 0xdbc1b5836902b6 0x47e25d811e82bf 0x3e5a14cc9d310b9))) (q (q (w 0x43c085870708aa 0x56c0af8a1d0d1a 0x56e1b7836b1666 0x122c7dc846101bd) (w 0x176c44f815b10ae 0xdac8d782ef1666 0x53c4e981570532 0x274c0ab80c3196e)) (q (w 0x752061c87501ca 0x1e7f380070db6 0x46bc003811f05bd 0x9e45b383a11ef2) (w 0x394061889f073e 0x1482003c8a110ea 0x1b8438584270e76 0x1aa47ce8ddb0dce)))))) (q (q (q (q (q (w 0xd541cc839716a6 0x3c943e740c3869a 0x1f3a06fc36f0732 0x53e4c6811f8712) (w 0x390c5af8efd243d 0x53c1ce8ef10fca 0xd541a680df16ce 0x47a06fc0e5113e)) (q (w 0x47e5b383a31c22 0x21d400380df1141 0x452c1fe81410d5e 0x1e44b88951126) (w 0x436c15b8ccf1f5d 0x37e2ed87690aca 0x347c1db86052285 0x53e1a980071676))) (q (q (w 0xb948da8c9f2531 0xd4c7e78f371472 0x1c36b8429044a 0x24c40a7415b8282) (w 0x437a0a7c35302b6 0x2cec7e7852d0e6e 0x24c44658429044a 0x50400386d7029e)) (q (w 0x53e04a889906a6 0x37e0a080df000d 0x119434d80a10485 0x2c543b181ad0e5e) (w 0x56e2ed87690466 0x35a436283450725 0x1da428b85b122c6 0x137c6c542998bb6)))) (q (q (q (w 0x181454e928508ca 0xd940ad42b78ed2 0x3960a780e485bf 0xcde35086c30dfd) (w 0x119206fc0df10e9 0x391c27b82b7066e 0xe7c0b7915104e2 0x2c541b482990742)) (q (w 0xb7a19bc5db0ed2 0x1c19b82a72182 0x3941778141029e 0x1b0c50842df81be) (w 0xc3c19bc4650b3a 0x454472384f70566 0x227a1a2c76902de 0xda414c8345023e))) (q (q (w 0x56a08fc2ef0bb6 0x1da408f8b15054e 0x26d41ae411f8bb6 0x56e23284df0d86) (w 0xd241aa834d023d 0x50400380df05be 0x452c44a80e5029e 0x94c0eb4007912e)) (q (w 0x21948a9906481bf 0x224a072cced05d6 0x47e4c58007800e 0x39020a0c18510d5) (w 0x22840a7c5a7040e 0x227c43a889b112a 0xc4444841d7823e 0x122c3028aaa84a7))))) (q (q (q (q (w 0x25cc2de889d032a 0xac415f8dc91e5a 0x94c2d3876b1aea 0x1c0eb811f0af2) (w 0x226c44a80070ae6 0x206c78490f4823f 0x16f42ce85a30e76 0x46bc0ee83570fca)) (q (w 0xc447a888b711ae 0xc4446a41d78bb6 0xa5a0ebc57303ae 0x1d8c1da87310546) (w 0x17e02f8acc83bb 0x3dd43f28fdb0b79 0x27cc450889f03a6 0xd3c90981dd06d2))) (q (q (w 0x21d4498834906ae 0xe1c6ff42978eda 0xa8e1a4835f0e82 0x176c0eb82970ae5) (w 0x1c08f876d0a62 0xe2c6ab41d7912a 0x874158876d0eb6 0x47c0eb85db186e)) (q (w 0x1bbc0ad4297800e 0x25244f981090386 0x6246998d5706d2 0x874158876d110e) (w 0x56e4aa85db186e 0x44302869920c1 0x22dc6998c8d113a 0x2d9c4f9889f03a6)))) (q (q (q (w 0x3d4490981dd06d2 0x24c44b98349032a 0x1db414b82bf02b6 0x75c2ed8c37044a) (w 0x1a08fc007023e 0x47c44a40078ae6 0x2cda003c897000e 0x462208fc0af131e)) (q (w 0x56e2d085a90e76 0x452a0ebc7150aa5 0x3a003c897000e 0x3c2c44942978bc6) (w 0x372464342df9136 0x10942d38345857e 0xa3481243478dae 0xe2685f813686bb))) (q (q (w 0xf1e1e68e0b0351 0x2cec2d5822f0c56 0x28e42968fcf05ca 0x3ee21e6c42506a6) (w 0x1da468443fd89b2 0xf361e68006884f 0x455a22ac50701ad 0x16747dc85230a02)) (q (w 0xf361e68892894b 0x1194908810905b1 0x158c6a68f5f1a2a 0xf3444b42d98bb6) (w 0x3d44653852c879b 0x1f6414984c909b3 0x37dc1d0824902c2 0xa4e1a981751306))))))) (q (q (q (q (q (q (w 0x3d44170910b16a5 0x2cfc247865a89db 0x3a290c1751746 0x292c77d41b18362) (w 0x14c630d8ba10032 0x14842c9c31b10e9 0x224c1e6889b0b4e 0x114c2d88f688a43)) (q (w 0x13cc0448f5f030e 0xf342c940898ac6 0x168c39d921e89e7 0x37848ef86e88bf7) (w 0x22a432246099dfa 0x1b8435486088c6f 0xa342fd86370d0e 0x48f44318355069a))) (q (q (w 0x199c36b89970112 0x176c4cb88d5153a 0x1a868ce87428c8b 0x434432946afa47a) (w 0x1abc1aa8f090ca2 0x2fcc30d8efd1fce 0x1b5c46a88d3141a 0x158c2ed8645132e)) (q (w 0x18de34386368c8b 0xa0c1a685fb0c12 0x263442e89d3051a 0x199c044889f22a2) (w 0x1a243504089953a 0x176c4e9889d10ba 0x14c43f342838ac6 0xd3444f889d0d12)))) (q (q (q (w 0x13cc32280890506 0xf3429080070bb6 0x109c45040899126 0x452c29080070112) (w 0x18645464089912e 0xa3653c8d448507 0x1cbc50b80ab08c9 0x169c67189728157)) (q (w 0x226c0038667051a 0x13ce5d888a0879b 0x226a290cbaf1109 0x10221e6c3cd09e6) (w 0x25444c84f38312 0x22400383cd0eda 0x2242b980890622 0xd5c81343cd912e))) (q (q (w 0x14c649889731ea2 0x21d22fdc5a91671 0xd1c44d46199316 0xc441e680071122) (w 0xe9c20443478112 0x1dac00383472296 0x15cc44b8089079a 0x106c13640078112)) (q (w 0x22654b86630cca 0xd1e003865906f1 0x22721d3cd3910f1 0x224c44a834713b2) (w 0x22c2b389a4868f 0xc84045c40f0ce6 0x28f46d383088643 0x1a1438d80d910ea))))) (q (q (q (q (w 0x103c339832103c6 0x1c1a388930116 0x42cc0074321a296 0x2a8c5738b110a32) (w 0xf362b18e55081e 0x1c1a386731132 0x226a190c321012a 0x325488743479e16)) (q (w 0x19bc2b386459a76 0x1c6420786bd1ada 0x45ac8154685980a 0x176c68887131872) (w 0x2212350c7590ed2 0x1abe43e8889224a 0x36ea362c2530641 0x1862368c11f0996))) (q (q (w 0x191c892811f15a2 0x2b42377c321000e 0x22821c0c2e30702 0x226c44a86c50dde) (w 0x46dc1468a0c8ddf 0x1c19086730622 0x1c6e05783ac851b 0x188c15f838110e9)) (q (w 0x1c6a1c0c5a70c8e 0x169c8db85270d12 0xa341c08521057e 0x1bbc04588a10c8e) (w 0xa368a5889b000e 0x1dac8b18c1908c9 0x16fc91a43818d7a 0x169c39e85f10e42)))) (q (q (q (w 0x2bac37d84b70d0e 0x1dac35e866f1136 0xc84003828d0562 0x345c0458098851b) (w 0x19cc1e645218eda 0x1bbe4fc889c879b 0x196437dc8951142 0x452c1e6876d1a2e)) (q (w 0x1c6e0038321051a 0xeb2290c52110e9 0x31644fc83ed15de 0x25240e181091142) (w 0x484c0ee836913e6 0x148449888950692 0x345c2ed86c5057e 0x452c1e686470eda))) (q (q (w 0x1c6c0038321051a 0x1a1c1db892a83bb 0x187c54e863f0c82 0x1ec042800e851b) (w 0xa3632c828c810b 0x487425e8a331351 0x5d466f8b2f167e 0x169c29e831b0d5e)) (q (w 0xefc38f84068643 0x23d448b8bf7144a 0xc862d3853d0642 0x1f443c182791bc1) (w 0x1d0c77581a70f6a 0x1a2431480191dfa 0x22145f98bad13f6 0x196a1d6c5a717ea)))))) (q (q (q (q (q (w 0xeb40ba8cdf097a 0xc8404588a10b4e 0x7740038647051a 0x1ee43f4408b8b4e) (w 0x2ebc471432186b2 0x169c04588e7051a 0x22e44d81dd000e 0xeb62d3828d172d)) (q (w 0xa6c77b8a171775 0x1a1c37e8271054e 0x16fc2478a851dfa 0x337c2f9921d096e) (w 0x19bc35e874502ea 0x1a1443a429b8b4e 0x224c29e829b075a 0x226c003808b03ba))) (q (q (w 0x22e0ee85732296 0x1af43378a950701 0x197a14dc2b10ed6 0x84c45383930eea) (w 0x87c11b872f0a2e 0xf9401183e1043a 0x19048b5847f0d3e 0xb432c8a9d0c7e)) (q (w 0x22c1e685db0c3e 0x234a1d6c00703ba 0x265c46b88cb13f2 0x22c0ee83ad079a) (w 0x42432f43ad800e 0x70c17c82fd06d2 0x84c15e87170e3a 0x8fc1f2802305da)))) (q (q (q (w 0x24a423f869f046e 0x196454e863f0c82 0x1bea011c0070c3e 0xf341d68023079a) (w 0x22c0ee80070bb6 0xada011c0951132 0x8263ac84d70412 0x22fc3b0816f02d1)) (q (w 0x121c19f83390ed2 0x1be4590915b2032 0x13ac54a8a131872 0x1a841048a1508ca) (w 0x1af433787590ed2 0x22c0ee80070046 0x1e44b81dd0ae6 0x260c13c8f510fa9))) (q (q (w 0xd4c0ba8df718de 0x22e23f8d728047 0x4241f68de30ec5 0x3b0c701901b06d2) (w 0xb8c6c1852683bb 0x8fe1fc90528413 0x10f471684410195 0x2044e742b79b1e)) (q (w 0xa746e382b717be 0xe2c39788b50ece 0xec40664339830a 0x16242208e86819b) (w 0x2060408077001e 0x97c066812b2245 0xce4232809d09d2 0x32a066c1850716))))) (q (q (q (q (w 0xe2c89185710762 0x3a8a095c4dd030a 0x3141548dc70156 0x4ac5ef8097171e) (w 0x204066845f09ba 0x390444a4081830a 0xc4c44840ab8b7e 0x22540a78874818b)) (q (w 0x405a066c2df018a 0x1a34345870b0a0a 0x3d447568a2d234e 0x2172095ca79236e) (w 0x31443a8b0b0102 0x12f458c4081800e 0x149c2f8819d0a0a 0x169c8db8a2d1d5a))) (q (q (w 0x109409580810b7e 0x226416f8007019a 0x3ab2040c89f012a 0x73405580c598ae) (w 0x1c541f68bbc819b 0x2172095c5550ab2 0x17c426885991d3a 0x169c0c0812b0b7e)) (q (w 0x42406684250ace 0x15e409540cd9c06 0x3120a7c0070156 0x333429340c5839a) (w 0x119c83a810b021e 0x177c23288750b4e 0x53c21280c50bc2 0x13fc0848893019a)))) (q (q (q (w 0xafc00383471c06 0x4a92066c89f0102 0x7344b98ead033a 0x1a2c666414f812a) (w 0x79c83a810f0a4e 0x380c8d3814f236e 0x33448385a71e1a 0x1c04a8081057e)) (q (w 0x7c2040c89b1142 0x1bb43b3830904ce 0x224c1b491f0819b 0x49c38a871d019a) (w 0x176c4488dd108ee 0x343a066c0070102 0x20406688390eda 0x49bc27691f0819b))) (q (q (w 0x1c449874506a6 0x21f434e885a821f 0x53e4f18139110a 0x6460c8829d209d) (w 0x371c0c884f3029d 0x448c3b2810917be 0x176c557838b0e62 0x3c34040876d2106)) (q (w 0x224400380cd021e 0x43e69c8892819b 0x176c06681dd0eda 0x4aa040c0070102) (w 0x53e70180cd8212 0x452c44f80811141 0x646790855a8103 0x47c43bb83692245))))))))) (q (q (q (q (q (q (q (q (w 0x79e09382f3072a 0x12ec02d83f30869 0x4140f6825e83e3 0x219404e8567010e) (w 0x13440b7831311b6 0x39042f885f3096e 0xc4c47041058b4e 0x177c2328347020a)) (q (w 0x22440f385bf0bc2 0x25ca082c0070102 0x34e408241e783f2 0x38b420d800e83db) (w 0x11943978465214a 0xaa64fb8bb684cf 0xd3c16fc727225d 0x262413b87dc8673))) (q (q (w 0x3d8c4f98a65176a 0x41642d391a70672 0xafc099853d0e8a 0x1c082901103da) (w 0x28ac5bb87ce820b 0x41444d41eda34e 0xeb606c8cc4820b 0x15e40558f191129)) (q (w 0xb7428082090cda 0x28b47568687113a 0x21d46fc91b7238e 0x1c08280810b4e) (w 0x2a6408591e8820b 0x41444d42099eaa 0x102404c41059142 0x119204cc76d031e)))) (q (q (q (w 0x364c0938d8f24d6 0x43c44842dd8aca 0x335404c82dd021f 0x4142ed80810aca) (w 0x93c54c88948103 0x39742ce8b531322 0x2d5c43a91511472 0xa241a9926f23e2)) (q (w 0xb7600385db0e8a 0x179c3d184092235 0x448c43a81090eda 0x2244449876d0716) (w 0x1c08285db05ba 0xec669c82dd8102 0x3d541048b412011 0x236c25282d88413))) (q (q (w 0x24c483a8f510412 0xb6615f887b1e86 0x41d41e6cf510411 0x102443a88951262) (w 0xec416c876d0f46 0x1c04082dd057e 0x226445081050bce 0xcd42004081812a)) (q (w 0x684525928f006e 0x66c30d8c3d1606 0x22748f78ec5039a 0x2bea01bc289113e) (w 0x73417f8e8306d2 0xbf4163900e820b 0x2a640308057026a 0x2a1216cc1cd1d8a))))) (q (q (q (q (w 0x17dc24782dd99f2 0x14f43a2921d0be6 0x31444f43358b4e 0xcd404988910763) (w 0xf9677c860887c3 0x47bc76286a90026 0xfce7bc8289063a 0xf86003808107c1)) (q (w 0x21c07a929304bd 0x364054809d09d2 0xf842f089250156 0x21e040833502de) (w 0x2242055c3191125 0x101e04083e1a272 0x1c1d880871126 0x3ab436c92828763))) (q (q (w 0x17c41f081cd236e 0x16fc449889f0b4e 0x1c04080870762 0x149c36e927c810f) (w 0xec626585a7236e 0xb7221ec0931121 0x40042f884990d16 0xec2220c5a71aee)) (q (w 0xec625e8ead0a0a 0x2ac29e87450882 0x2322220c0070102 0x35f4203887b0aa2) (w 0x21c19a84410a7a 0x21d2203c0070102 0x124c16e44418882 0x121e29e91af1492)))) (q (q (q (w 0x13415b8b1d08c9 0x1b9c0f7827100ee 0x1a8c36386c90112 0x103c4618dd90cda) (w 0x1d1442e8487112a 0x5bc2f8861f000e 0x21c20382ef0b4e 0x110400d833502e6)) (q (w 0xec404080070a7a 0xd341f24077800e 0xa245ab898d06aa 0x3d941a683f2810f) (w 0x21e04391ee8113 0xade07f8b0105d9 0xb6203bc0771135 0xb66144808915b6))) (q (q (w 0xe0c304873b15f1 0x2d5c1d18355069a 0x2f5c10c8289131a 0x236046825e8433) (w 0xb3c22687eb05d9 0x16c4303858f17a6 0x1d9a12fc16d02c6 0x163c3638731067e)) (q (w 0x176c65d81631f72 0x119219ac0970012 0xec638a872f1552 0x2964364825d0ecd) (w 0x176c03e8097066a 0x49ac1d880f916ca 0xf54232407d8aca 0x15454f40f99caa)))))) (q (q (q (q (q (w 0x2043ca88908763 0x4141f6912887cb 0x4ac08485db14ce 0xfb41d843f38bb6) (w 0x14fc0a488f310de 0x57a095c12b0ab2 0xa2404480870732 0x42444f88951126)) (q (w 0x1c1f283190256 0x3d4729800f0022 0x2d942ed85650102 0x1a7444e401180ee) (w 0x225403e885d1526 0x1c18c80111126 0x20407a8e53001e 0x1dc5b285db0aca))) (q (q (w 0x35748758dfa8023 0x6f449a802f07da 0x227c01b81cd07b6 0x224c07c84250a7a) (w 0x353465880830212 0x3d4729800f0022 0xc6409985db000e 0x1dc2b283e516ca)) (q (w 0x4603b81830102 0xbe2ed8d8f12d5 0x176c36384151a8d 0x1f61c389da806f) (w 0x21e2b18d4d01f1 0x22541d180c316ad 0xa244488093113e 0x2d8c00380810e8a)))) (q (q (q (w 0x25c42e40898102 0xd2402a806704be 0x2f7c5a48b570276 0x224463980931d0e) (w 0xbc3b681091126 0x2242b184091a9a 0x176c003808110ea 0x2252017c01100ee)) (q (w 0xbc448802d0dde 0x24c5ab40898102 0xbb419283490187 0x104007801f0042) (w 0x224c307847d089a 0x2b9c28c84e508ca 0x39541ea876d2302 0x158c204840f1546))) (q (q (w 0x204003802f0112 0x7e00880770bb6 0x1a74398829d10b5 0xda44428763076a) (w 0x221c43e8d4f1eea 0x863b680070bb6 0x2bca017c01110e9 0x1c00f828900da)) (q (w 0x315c16c4089805e 0x86404488f3039a 0x1c00f85db0102 0x226449802f00ee) (w 0x7346a78bc11531 0x843b6889f112a 0x440408089248a 0x8603b8007003e))))) (q (q (q (q (w 0x842b183f3113d 0x860038077003e 0xdc7dc921704cd 0x4419240378bb6) (w 0x226003801f05de 0x26ca07cc2cf13ad 0x4ae1458aed0d3a 0x3fe00580ff0669)) (q (w 0x41ec17d83c11379 0x89407f80370212 0x4ac42d84fb06d2 0x57e922876d10fa) (w 0x303437386751f85 0xa2c267869d1532 0x3fc89a803684bf 0x1db4036825f10ba))) (q (q (w 0x1f40af8895248a 0x442ed80890eda 0x1dc0108007003e 0x1dc2ed80870102) (w 0x278c09e401f8042 0x7c43a816f030e 0x4600380770022 0xd540ab8f5316a5)) (q (w 0x1d145ab83a3069a 0x61c0608f4302de 0x1c03b802f003e 0x5bc10c88e48043) (w 0x442b183f3003e 0x840038077005e 0x103c51e85588043 0x5bc2ed802f0042)))) (q (q (q (w 0x1dc0088563003e 0x228403b801f0312 0x7e06681048023 0x406c00f83ed03ad) (w 0x2e2c24682ac803f 0x2e0a010c06d077e 0xbe424a82c51fb6 0x2e741cd831d1efe)) (q (w 0x73454c827304fa 0xde2b183f2805f 0x35da008c0112295 0x1b425d8435092a) (w 0x46008889680ef 0x30cc3448fed0c41 0x392c7958fee80fb 0x3f8c3bc40818996))) (q (q (w 0xf3c3fd87830c3a 0x2a641008277033a 0x39bc036808114de 0x2061fb83f50996) (w 0x1a2c7b786e31881 0x3d7431383f50102 0x206265806d1492 0x332c80084711d3d)) (q (w 0x39cc51584cb1576 0x47bc7628e2f0026 0x21e14481cd15a6 0x4c0bb84d10145) (w 0x47bc76280871c5e 0x21e14481cd15a6 0x1cf2044c1752309 0x388c38485eb0d16))))))) (q (q (q (q (q (q (w 0x38bc17e8061026e 0x73476290cd1c76 0x2ed2051c1131d36 0x30617f82fd058a) (w 0x37843a1846b0a91 0x1a3438387252002 0x3361448355143a 0x3e6c07fd1410405)) (q (w 0x3e942e8410585ee 0x75e0308e1682bf 0x100c1cc806d16a9 0x3b7c7038fa502be) (w 0xa240e681cb1ec6 0xe0c418880906d6 0x1e120afc113019a 0x57c71782030326))) (q (q (w 0x75c08980cd0706 0x3340eb907b0512 0xd5406140cd8226 0x24c1d140c3a4de) (w 0x3594101415fa3e2 0x365c52f421985fe 0x3a7444a4267833a 0x1e7a145c16f0152)) (q (w 0x10b488e429d86aa 0x80c5b58efd0026 0x123c1278a8503fe 0x33cc90e85f316a6) (w 0x2fd444880930bee 0x1c00886d70e8a 0x452c1a3853d0b4e 0x3e741bd42ad9136)))) (q (q (q (w 0x1d046238705032e 0x406451883b485b3 0x1c2c75643359972 0xd5c1bd8f9d068f) (w 0xb662d3833905b2 0xec6464831910f1 0x27fc102824f2109 0xd5c84543d5833e)) (q (w 0xb641ea8df9236e 0x20dc2d380110dae 0xdf43f987c50fe2 0x2d8c0038745055a) (w 0xcf2156c89b055a 0x1ad44178daf20b2 0x38e216cc353057e 0xd546e2433d9cca))) (q (q (w 0x7340ff8013067a 0x45143a1433d9d8a 0x17da1eac5a71b5e 0xe6490e85f30892) (w 0x39943ea884107aa 0xf962d3836f06d6 0x70c44f84d71139 0xd543a1822f03fe)) (q (w 0xb642d3833d07ca 0x1b5c156836b06de 0x463a19ec0070022 0x186c58191910c62) (w 0xf960e68b4f187a 0x17dc2478cf91331 0xdac18083990be6 0xa745f985a706de))))) (q (q (q (q (w 0xa7615685a7067a 0xcc4c4806d0689 0x299410191a72022 0xce48d390591ec6) (w 0xcf62d39011057e 0xfce2d3908b236d 0x3fa40ff83210355 0x149a190c3010656)) (q (w 0x23045da44079b2e 0x1d0c38487270c56 0x10262d387411b5e 0x10b62d38c27236d) (w 0xc842048fe903fe 0xc862d38407067a 0x72c1bf8af90fe9 0x101c3a1822f03fe))) (q (q (w 0x85610a82170b4e 0xc8410a8231236d 0x4436b87450a7a 0x452c14e82ad000e) (w 0x1cfc2d58ca6842b 0x85444d429d8e82 0xe945458740842b 0x51418789e2855b)) (q (w 0x1a5439e859d1a0e 0x4c0d587bd1092 0x2d4c12781ff0406 0x1d141568353069a) (w 0x119c39080070dae 0x1d8c397846509d6 0xda411987690bb6 0x227a0a2c011042a)))) (q (q (q (w 0xd345a9824f156a 0x11940a284eb055a 0x1c8439786a30d7a 0x1d142ed87630eca) (w 0x4410a82330ed2 0x21ea0a2d14b06d2 0x1fbc1be42ad9a66 0x1b5c39f86951082)) (q (w 0x49b4631432188ce 0x23249488b1b067b 0xdf634d871311a6 0xdfe00887690559) (w 0x884471929111b5 0xdf423b837f00da 0x93c0ff8203032a 0xc841a4832b06f6))) (q (q (w 0x1c8438a87130e8a 0x8cc3b1872f08ca 0xda43b485db162a 0x25400886d71132) (w 0xc860038215028a 0x1fe424481b707d1 0x361438182ab046a 0x1a6c275859d1a0e)) (q (w 0x235489c88e4846b 0xdec12789ff156a 0x188c11a87410656 0x1a8c00387450642) (w 0x1d8c39784650e42 0x2c543b286bd0466 0x22641b487690bb6 0x8540a280950022)))))) (q (q (q (q (q (w 0x8d62b28324828b 0x329c39e859d0c1a 0xc8627584670dae 0xbbc1908b4f113d) (w 0x1c843978465072a 0x1d943b186a30d7a 0x4411987690bb6 0xdac1b78899000e)) (q (w 0x3d24156432186d2 0x184c422856502de 0x1cfc2ce86950c1a 0x13ac23386d70e82) (w 0x238c67a8ac6855b 0x1af42108b650aca 0x1d8c39784650eca 0xdee11987690bb6))) (q (q (w 0xcf21bec2ef0649 0x1a6c6c280ed0372 0xdc948891481db 0xaac38181f501da) (w 0xab41a4837b06fa 0x1c84389800705de 0x1a6c27587650d7a 0x8cc3b1872f08ca)) (q (w 0x25444c85db162a 0x239201bc0110ed2 0x1a8c0038b4f1a66 0x1cbc23287650d7a) (w 0x25444c85db0ec6 0xdc00882330ed2 0x2540a28321006f 0x2c520a2c369042a)))) (q (q (q (w 0x2264156c7690bb6 0x85404a8145044a 0x10f20a2c01106d2 0x8561d1839f06a6) (w 0x38dc32a4321828a 0x149c383870b1482 0x2cf44ff82030a46 0x169c8d382670672)) (q (w 0xc861908892867b 0x3004003833d113d 0xc8444d83e10022 0x67c66190de867b) (w 0x28b42938a53167a 0x1b5c44f82670672 0x1c2f891a70022 0x5bc19a85bf0b4e))) (q (q (w 0x443b585bf0be6 0xc8444d83e10b4e 0x6cc5cb4267867a 0x306c390873d0d0e) (w 0x31444f86bd0a1e 0x169c203907b0212 0xd4c1ca82ef0022 0x99c0a28007073e)) (q (w 0xfb40848de48643 0xc747bf82ff0d46 0x3244486433d839a 0xc921bdc1ff17f2) (w 0xdec0ca82ed01ea 0x309438b8c0511de 0xcf448786bd0a1e 0xe5417780110642))))) (q (q (q (q (w 0x1c1cf83530692 0x46da190c267028a 0x23c79684b90e5a 0x58c084814b0516) (w 0x17c407a809d20f6 0xd240b785a7080e 0x364054839f06a6 0x226c054c4670746)) (q (w 0x16fc2f085df08ca 0x51400886d70642 0x3d8a0a5c267000e 0x169c4f98339234e) (w 0x4a440768cd28517 0x1c4c397801b08ca 0x1d943b188870d86 0x1dac61b82a30632))) (q (q (w 0x3b6008800711ca 0x1a1c0d98a090609 0x143c60d87210e7a 0xa2c07686bd1802) (w 0x169c203907b0212 0x254008833d1136 0x99c0a5800705de 0xa2c44d42a3828a)) (q (w 0x10ac5ec4305a022 0xc747bf84910c92 0xc7604a8ec5039a 0x227c449876b0669) (w 0x17cc2f8816f063a 0x1b5c3a285a7080e 0x16fc00381450022 0x177c2f0846508ce)))) (q (q (q (w 0x99c0a582a31136 0x1d145b788928297 0x16e02d8ea484cf 0x8560a2821504cd) (w 0x45cc44642a38296 0x306c5cb831d89ae 0xbbc00880c5113e 0x1192190c109000e)) (q (w 0x16fc2f085df0152 0x169c203907b0642 0x1c0a580110dae 0x2a644d82a3028a) (w 0x1dac18c89411841 0xc8450485268643 0x227c35e831d1836 0x169c1778011018a))) (q (q (w 0x357a062c109000e 0x11941c38b05096e 0x177c3ae88930be2 0x3142df87570bc2) (w 0x169c182840720f6 0x1c0a581450022 0x226444d80a90546 0xd541cf40a9812a)) (q (w 0x311a062c0a9028a 0x1c0cb85a706ae 0x2a4062889b16c6 0xa8e1c388928297) (w 0x1cf2182c2bf20b1 0x3b2118c7410462 0x3b60088c370a1e 0x4444f826b2031)))))))) (q (q (q (q (q (q (w 0x1c8417c81cd0546 0x5142d382310e12 0x1c06280a9044a 0x2a92054c89b0296) (w 0x2b12062c5db0ed2 0x31414c8465046a 0xe8c0b780931c8e 0xe5400380110ed2)) (q (w 0x51405491950bb6 0x176c54d414ba296 0x109c07288da846b 0x1d9435e88e501cb) (w 0xdfc69985db0ed2 0x1da40628233046a 0x35c211ac0110bb6 0x8cc21381b70872))) (q (q (w 0x1c543b286bd055a 0x1da42ed87630e2e 0x25444c82351192 0x34cc054814b0022) (w 0x22642ed8769018a 0x6de00880a9012a 0x1da42b28ccf23c5 0x39443d426b8bb6)) (q (w 0x3962ed876911ca 0x3940fac38b03e9 0x396003801104d6 0x19ac13581f50ff1) (w 0x39435e86a112ce 0x39600380110bb6 0x6da0fac14b1125 0x89401b41b7842a)))) (q (q (q (w 0x4404a8899055a 0x8561358010806f 0xe1c65c838d0cc1 0x227c35e875903ea) (w 0x6dc1778d4f006e 0x2a43b4814b1132 0x5140088007012a 0x2a68938892806f)) (q (w 0x51680a8e31194d 0x73a0a5c3191109 0x267c14e883f0e0a 0xd4c7e7827d04e6) (w 0x135425c8d58836f 0xf541ce921d0bee 0x1e0c3ea881d1082 0x73e2d38bf50fa6))) (q (q (w 0x188c139827d1136 0x1c14380110dae 0x21041f941f5806e 0xa5400886d70f06) (w 0x9ae2d38b77006e 0x93412383470ca5 0x23940c28be6848f 0x37e41a4824710de)) (q (w 0x9c4008826b04ea 0x91e1338007006e 0x226c0fa862316c6 0x207421e84d483eb) (w 0x1ad45f98f2d1752 0xa1c2d381cf17ea 0x226c133c27d04e6 0xdc00886d7000e))))) (q (q (q (q (w 0x1c8af824684d7 0x36841d842478b4e 0x1c12382998036 0x7d4135889b012a) (w 0x92416c8bb483eb 0xa5480883390516 0xf9444f42478b4e 0x9cc0e78bf31e5a)) (q (w 0xdc2d38295050e 0x1d1400380110dae 0x1c3c162814484d7 0x2edc16f41458e12) (w 0x38440a282f9176a 0x5162d38295039a 0xf94318928f1449 0x188c5f9861b0036))) (q (q (w 0x227c0e68e11028a 0x1d142d3824704d6 0x1c01b80110dae 0x5160fa889b012a) (w 0xa541438273039d 0xb5c23241cf8b4e 0x12dc75941f58e5e 0x16fc2ef85f108ca)) (q (w 0x119434c8dce84d7 0x143c3978a1703ea 0x9ac448912720ae 0x1af42d3866b1cfa) (w 0x4401b8271028a 0x7d4054831c83eb 0x1c01b82671132 0x51433580950dae)))) (q (q (q (w 0x457c44e40a98022 0xa6405480070b4e 0x1b5c00382670152 0x2a604a80370022) (w 0x3cb426a839d0601 0x2fd43e98bf3103a 0xa541438273039e 0x83c07641f58b4e)) (q (w 0x3fd40d9826b0d0e 0x9c43358e7d063a 0x169c0a286bd0c8e 0x91c0fa889905de) (w 0x1c01b80a90e8a 0x3b604a80110dae 0x2f320a5c14b11c5 0x1c3c70782f90492))) (q (q (w 0x28946d7903503ee 0x7de2d383bf0c72 0x103c2b387190c89 0x236c3388d6d180a) (w 0xe02107c6bd10f6 0xc6443e8c3f0ce2 0x6c0a581f7041e 0xa540fa889901da)) (q (w 0x1d142d380a9048e 0xdc00886d7000e 0x2a644d8095028a 0x3cf452e81fd0919) (w 0x2fcc13983bf0c72 0x51693d87ce81db 0x19820a5c4f515fd 0x8743b486bd0eb2)))))) (q (q (q (w 0x6dc21388ca83eb 0xdc00886d711aa 0xbaa0fbc0070152 0x219c253820f9f72) (w 0x1da401b8271000e 0x91e05485db0022 0x91c0db820f10dd 0x1da413886d7094e)) (q (w 0x176c01b82870022 0x10a421380070152 0x6de054801103ee 0xbac7e585b9066d) (w 0x176c3b4886309ee 0x26c5ce885a83ef 0x743ca83650486 0x10a434c85db0a9e))) (q (w 0x1da414381b703ee 0x2a4008803704e2 0xa1c123401d800e 0x740dbc037000e) (w 0x10a43b4869919de 0x2a4003828703ee 0x2274008803704e2 0x3b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2213848004917117214724),(3,17114497064),(8,17114726612),(13,8412152194057900466201),(14,631418941203226551173494874166),(15,633902377326442397809204715561),(16,277329097719028159221162385433),(17,4169401057655331921945),(18,6936718953624573739141),(20,132506520821961),(21,990911778010693765),(22,127008962437172),(23,31132976130367742489731097),(27,140201960316976),(31,7674638256168252833927),(36,2555863415036764275117115752939561),(37,2555863417153712634025971930202153),(40,7969930299079092658311),(45,222854899623056136559195734025),(47,508946894630821893),(55,653661659850430338636724617220),(57,42374010715946587046437488984683856004),(58,79723788034088),(59,4169319985165457760281),(61,110510113611816),(62,302091525466684568991571550249),(63,79723788017704),(64,20937633086084302494315055600164479001),(66,110510717607976),(67,279805582297411218033504231448),(68,4169401057655331823641),(69,131957301747901),(70,34564106562010543295006309156171841577),(71,51683154108442),(72,572013232131653685),(73,100609676443681),(74,712789),(76,77077876478043213882990745),(79,123709488177236),(81,279805582297411212535476330521),(82,1216014784571498502),(84,140202766663765),(85,10268180532),(86,8449577176790337634356),(87,37936842579973),(92,237713202851774116047855476780),(93,1753300),(94,4169428082002949095484),(95,68010268689595097966780576),(96,38083524748825525051768854),(97,824220858578214953),(98,9408924968811555815614),(102,311995045596486653606399123481),(108,123155503390753),(109,508963389251969103),(110,9408852906269715112083),(111,33549831559837081724575750),(112,67077122334797),(113,100067571884085),(114,631417430045952082914805547061),(115,945858736152543379),(117,123709488275657),(118,30528771529025054082211881),(120,572017632325853206),(122,10268876852),(124,1017933926738911284),(126,8301994212603360124980),(127,26391030841349),(129,132506520821832),(130,119989097613977787367235607),(131,8892362086603686486152),(135,12886392885),(139,900789752046477365),(140,76775645027646455489609894),(143,4169401049958079438853),(145,72846340893926240267346056),(148,633893310382394411646989115425),(149,5608319145300522631185),(151,12913153249393488076878),(160,1008912430208385040),(161,4021678473083544305710),(162,17531453733450004876558340),(165,72846340961481333920702609),(167,631416523388494322508700753961),(169,534838459649448171789720297510),(171,15100813328),(173,279805582297438247878008455212),(175,6752017273473877803049),(176,216057592004652),(181,4685887361076544569390),(189,237704134838071717271615766544),(197,77380144799408473029222553),(200,8191322751508643807317),(201,47832446869511),(209,55531914305581),(214,95118829191208),(215,1085494519158644776),(216,743174211857973288),(217,596759038729724023150413791284),(218,1040457422299242536),(219,5172583966336832357621612600164417),(220,125905692565556),(221,125908377215129),(222,125905155432500),(223,42207877501359258044382718646785843241),(224,1026915284114505769),(227,4685968447310448222249),(231,33853612734920256263692329),(232,158475065629483205501621837831),(234,495452588758982663),(235,391843406902665221),(237,4685977453959947206716),(238,633902377326437832633704947753),(239,1085494518957334568),(240,100616522227752),(241,127005875298344),(242,127004801294376),(243,247727119315296265),(245,596757225156504618829234716804),(246,27808430036345073612931076),(247,819750800901324841),(248,508950193501446151),(250,631422266339584911786015850669),(251,631422266118178928762882015248),(259,34155954861285006193008665),(260,2292093042896633242588939204894724),(261,572010484225024017),(262,314473645795076574162090172470),(264,15637487656),(265,8560081975006121230376),(266,1148541614467743897),(268,4381396661448205249019374645616678),(269,220455974060076),(272,1013416031312281672),(277,572010483352510489),(280,8188035117),(281,1148550411231813822),(282,631417430045952082365049733173),(284,38387527302857481381142553),(286,34155954762188220057092137),(287,4169428084751191056391),(288,2576168106353267232478300077391904),(293,4021845122763840700453),(296,30239925592079),(297,12952453160),(300,38387453335714109019439118),(302,7047444454062500708488),(303,594281041702271853163058503697),(304,6383294108466945335348),(310,16040190086),(311,38387527293850282596409417),(319,572024226576769071),(321,1044961018638082147),(326,8523427136951720247336),(329,33853612734909260342034457),(331,7969961822624330858628),(333,9408924972110090608680),(334,302091223198313650391756423212),(335,1013427027905683604),(336,132503634845841),(338,97318390079528),(339,132503030833192),(340,38085332642344636151996462),(343,106114751537192),(344,132504104607784),(345,132503030603816),(347,8117414167029421744180),(348,311994743623349229471658328089),(349,8412688192242478899252),(356,7859236316688711581841),(357,67075779764269),(358,12282388532),(359,12550823988),(360,959370085729984564),(361,4169459592355054501933),(363,1085494519158907076),(365,21460573363691889757585447),(366,4649007395824112091212),(371,12013838388),(372,12684927028),(374,846774597487591476),(377,12282175552),(385,53332421345312),(386,30240126902313),(387,9408924972110761877655),(389,2474731303161222064594429514727468),(390,132506789158952),(391,9408924968812025708689),(392,12953509928),(394,123709488275508),(395,1819524076029878325),(396,12953264180),(397,10268082216),(398,77077913371533558714646569),(399,117659958190103),(401,66498963705999737238945927),(402,105565331324969),(403,105563317248041),(404,1819557058157355049),(406,33539064520726),(407,5704917069),(408,436899746289295377),(409,418877101442629640),(412,53332018683957),(413,544753163966507772853707997237),(416,118211794960436),(417,968391031027605556),(418,4132485050410734116917),(430,508967237542486033),(431,106115557072948),(432,12953559095),(434,12684992564),(435,8214690355568160367837084209479712),(444,1044961013336121397),(449,1819489987813892140),(450,123709353959571),(451,140200686117036),(452,1787959292192882713),(455,9445881507353623863456),(456,7933032307332046069895),(467,819738699427651608),(469,314470925269188518185590538286),(470,67705454217577732002881601),(471,1126026365982359730),(472,819690320177823768),(473,1085480223091335304),(478,38387490413867435091746860),(482,34155881029265016687542316),(483,247610980104290652114548727812),(485,11953868503918762827785),(486,279796514025454413221520941060),(489,65289927034751441219412030),(494,1031443076219510932),(495,1013427027905290373),(509,69825901289551),(510,8560302681627855233207),(511,463922444504342535),(514,59380406452284),(515,414377898183827461),(524,4685932415214894374937),(526,67074571878445),(529,9408924972111030395086),(531,1148550411231879369),(532,9408924968811555643564),(534,55531847458853),(536,6612318096553315727870111797805062),(540,69521425950597087592112275),(541,72846304058972241673969799),(543,72846230222470646263251077),(545,255036504203215198506912636946),(546,508963389318750249),(547,69827176046639),(549,574473397201542205999301558324),(551,508967238280945737),(554,382833457862197267),(558,224306412503116),(560,42373807869564909776436292742097862790),(571,8302034750498168823961),(572,69826572312624),(573,59929088401444),(576,508942496181952557),(578,69824156344390),(587,3209981195945112838162),(591,572019280922140745),(601,8523364150336397279385),(602,9445881507354093748369),(612,53331481591825),(617,29017540449518823783596048),(619,1148550411634647206),(620,33853612640333668167303212),(624,69825900978223),(626,123709689569481),(627,4685981962510329921594),(630,38084963630899768668364844),(636,4868332964281059952614886513688712),(638,6778658893),(639,55529028624425),(641,4685909891720541642777),(647,77078245412924138787963070),(650,549493036313665555),(653,8523595823),(654,7121222419309793493125),(660,572019281995890735),(661,35738289020960),(662,7248289845),(664,3689596541861561171972),(667,1130522268021588116),(668,69823350931503),(671,7969682573058819375249),(672,633902377621630835392587038910),(673,279800746114499403599894192169),(677,47834259382294),(695,69825901109295),(697,12952436776),(698,1085494519158923462),(704,1040457421293019176),(705,38386863048910400215433260),(709,70126220951342271513641092),(710,463926289104052231),(711,121508518387858),(712,70126147164364874680680500),(713,3489988632),(715,38387527302854182846308396),(717,9224371956933029675195),(719,1837521980522930254),(727,2292073236158125441925010654543876),(734,247615816287225004888133304360),(745,56631425687559),(747,77380661308244186030014624),(753,972895730300821651),(756,314470925711986946496147177516),(765,62128917159968),(766,8892371100951109099721),(767,8449622213886928388229),(768,633902378027490730761478856880),(769,8523364151435908800665),(770,132506789388328),(773,1013427024415604872),(778,53882311630898),(780,12952338456),(784,302091525724938987123352444974),(787,436896997912944648),(791,2028451432237287613870988656263174),(792,454917444138770437),(793,55529901105197),(794,34088551882759),(795,8560320664683168890965),(796,454914145604149284),(801,1031448572635611189),(805,77077913330979720786182196),(806,3800475183379724541977),(812,128108608659496),(813,3394583760066339667993),(814,596756317982466026143079628840),(819,128108474212392),(823,132506789404712),(825,128108608430120),(826,1080992018976014377),(828,1080992019110232105),(829,1080992019110461481),(830,572019282465710135),(831,1416249785051858071799064684793700401908359192),(832,571986292754423816),(833,8560320698773867495464),(839,628946084029577262529404018834),(846,1031386441974095889),(848,9408924972660920426711),(869,7951016559375078141905445860212782),(870,8560320698773867520053),(871,30528070413127668145135641),(872,18777414486423941722101818540110790662),(874,59927410679853),(885,9408924972110761762992),(888,572024229798363183),(889,980486899010236394828512960580),(918,33853944789827131569438764),(932,62129185718340),(938,3542202751401538994252),(940,1148550411634614491),(943,7084238830028674629696),(952,314470623591221515579541758022),(956,213856219611140),(957,4827785482278566801817606686490711),(958,216055242866692),(959,1787951593732325385),(960,77078282337941882249027756),(961,213858904293420),(962,222652312633348),(963,224851335888900),(964,72846562295392469364818062),(966,3252489),(967,88859848194340627136561192),(968,3350793),(969,454889953395154949),(970,12282175540),(971,3318031),(972,3186967),(974,3252503),(976,3350807),(977,12953329760),(979,38387564164811084083363872),(980,3350811),(984,3318049),(985,3350817),(987,3219749),(988,3252517),(991,1819524072674353205),(993,3252519),(995,572024230469533743),(996,3350823),(997,216057927548972),(998,14646976032994075500562),(999,217707194990636),(1001,222105241501740),(1002,224854020571180),(1005,18610672678221916912980718385530798089),(1007,2271852728392916064217720206721040),(1008,216060075294796),(1009,8523210791),(1011,59380540940324),(1013,108312969494662),(1014,33854018585804027250196524),(1019,69218825511269061469970484),(1022,2361467000100808409132),(1023,3252549),(1024,3318085),(1027,3252551),(1028,3318087),(1030,222657145061452),(1031,14647120165776485146642),(1032,217709342736460),(1033,14757823148216879308818),(1034,218259904036963),(1035,224307217989731),(1036,9445881521098123124919),(1038,3318097),(1039,216060880781411),(1040,222108194734179),(1041,1040449725718405270),(1043,3318109),(1045,302088200883787143912926838834),(1046,38084963779533401053650969),(1048,3318111),(1049,59380406329385),(1053,1148541615004664012),(1054,8892371098750474723463),(1055,2213848004917117108228),(1057,2213848004917117394950),(1061,8215282099975579702837564225994828),(1063,7248248885),(1066,932347388990988431),(1068,117108257235078),(1071,69822679785517),(1072,2576145823130181102813050780991534),(1080,6376087612),(1081,1480759518735630159382039777918980),(1083,633902377325933420680554405929),(1095,55531041890309),(1106,2048766033420227623066517228601376),(1109,8892362092100639424552),(1110,33853501910323032066564112),(1111,314463066513378650913555816466),(1112,4685936913316292403225),(1113,8523259949),(1116,4685936913317500477465),(1117,277329096538314923719679672328),(1118,38385756239764577105387566),(1119,117661972824128),(1120,247725470450524196),(1122,28110661603849168092512300),(1123,9371617095063800545304),(1168,2089320948200522316165638569402393),(1169,72543814182997471216967728),(1171,8523595838),(1172,70126147164364328548991125),(1174,314470925601283958557255327788),(1175,9408852906269715611783),(1176,4026982453),(1177,347126234108030652041529473644747941027864),(1179,463922444504735766),(1180,69825297104947),(1181,21103522817663573781386730943262277636),(1182,47832447057945),(1183,572024230469492798),(1184,1153061708313116883),(1185,8117549265121833009292),(1186,572017630178107414),(1187,51682885394454),(1188,34088551882774),(1189,215421213835786967144615641113),(1190,8523579452),(1191,1013428127551529110),(1192,968391031362986036),(1193,35187862077464),(1195,1013430326977044532),(1196,3542202753600629358668),(1197,106113677860960),(1198,314473646348316744244521140240),(1199,977365238222061640),(1200,572019281995948097),(1201,8523472967),(1202,18611220419660878860834362446597111824),(1204,508960090515578897),(1206,8523489359),(1207,69823436044574059461533828),(1208,8523726942),(1209,3691421732),(1211,968384434159108228),(1212,56629546967087),(1213,4764934151),(1214,8523726910),(1215,38387490413872933992087596),(1216,8006706667240404090934),(1217,35737685041184),(1218,38387527302859678928003094),(1219,972894631326457989),(1221,12953264168),(1222,508942495712141344),(1225,1148541615004565708),(1226,7859159749997756465204),(1227,12281348136),(1228,3320765255823988736044),(1229,62129185398829),(1230,990910129816936500),(1231,4362559541),(1232,9408825884671951413449),(1233,7969952822022145548340),(1235,15089679859869974413318),(1237,972894631259349139),(1238,571992890495336480),(1239,100617327526020),(1240,238718269719232517),(1243,56631627382820),(1244,97926681115942210632744964),(1245,69825498669118),(1247,628946084029577262529404018841),(1248,572013232131596341),(1249,8043753310768959438996),(1250,55529699713065),(1251,118207768879236),(1252,100615582834820),(1253,972894631259349140),(1254,65289410570967669760229521),(1256,571992890495352870),(1257,508942496047505425),(1258,1751930493294796804),(1262,33854018585810625662386222),(1263,70126147164355522254413862),(1264,4685909891719199383577),(1265,900803498021822473),(1266,1260130953379701755274498276332429228990865445),(1267,255033179546553311831286497284),(1268,8855482116403384385732),(1269,32989040255012),(1270,53881573171255),(1271,7969952787934600798268),(1272,572010484829143110),(1273,34088551882790),(1274,70126146939162904421793832),(1275,62127776178221),(1276,62129185661001),(1278,9408857406568660320428),(1279,454892702644117542),(1280,12483657775),(1281,8523710556),(1282,571992890495377446),(1283,6644473924),(1284,8412616123095850721344),(1285,9445602264932790042685),(1286,1080989267109191734),(1287,508960090381426720),(1290,9408924972660719100111),(1291,140204578291884),(1292,35737685065760),(1293,4685909891719534927897),(1294,67077793128493),(1295,572019279445590071),(1296,83015275585544),(1297,105007051874342),(1298,454914145604223049),(1299,972894631259349145),(1300,8255144021),(1301,218254266122244),(1302,50583239565348),(1303,9445602263833211363488),(1305,1080989268317151304),(1306,3579060193706555678737),(1307,328801260268757017),(1308,6174548021),(1309,7969898751338826875013),(1310,10133700633),(1311,8412616117598292582454),(1312,8187912261),(1313,534855084593338399711531925639),(1314,9445818460806795624557),(1315,508960089106333704),(1316,4169401049959085973529),(1317,508963389318815791),(1318,8254881845),(1319,508960089106333764),(1320,3800358077694784905233),(1322,4169455102501000265774),(1323,10804731912),(1324,12685000756),(1328,328793011515498503),(1329,314473646348514927369418973228),(1330,30240126844950),(1331,463909248217456662),(1332,8560320698775009263749),(1333,391851654649405462),(1334,69826572492892),(1335,3726571094801937383449),(1336,69520614221783755847368849),(1337,6174507061),(1338,8892267487368991350926),(1339,1031445275444158597),(1340,954863183070994486),(1341,631419546256495281921452195974),(1342,936832844864536709),(1343,999917878962200726),(1344,124258908332187),(1345,67077793030189),(1346,4649007398023202455628),(1347,1031448024424554697),(1348,15301746797),(1351,972895731307806868),(1352,59380406329349),(1356,328789163828887577),(1358,125905154768936),(1360,8523364153085175996551),(1363,77077544414117043620905126),(1364,8523409190731657134287),(1366,972895730301067411),(1368,55528894382085),(1369,12953559214),(1370,60480052568102),(1371,314467903397433403022699077654),(1372,38387490413869084560539692),(1373,3800452665382795665449),(1374,38387195238940656766623769),(1375,67627347927110),(1376,30226281761146573642842116),(1377,77380661380305078804144288),(1379,633902377621617325143594959038),(1380,67077793423420),(1381,589329282504212405109125357576),(1383,463926292795432998),(1384,30831297996714905113403396),(1385,56630687752199),(1386,97926681156481205154676740),(1387,1013431976379195542),(1388,463918595878494230),(1390,32946549349750620708782124),(1391,69826572509278),(1392,9445881516150925058238),(1393,7933005275835657166888),(1394,2474731300440585523099456342704172),(1396,463926289573814279),(1398,508966136420106257),(1400,495452589698654246),(1402,990910129817288756),(1403,117659959222405),(1404,1824008432324231172),(1406,1080943079768596521),(1409,56631627399206),(1411,72846304040972138493051015),(1412,6494006103054195196039),(1413,53329065615377),(1414,64075946473957405871161388),(1415,8523364146484884848772),(1417,574474001996506921287833665669),(1419,30226466255621554296102916),(1423,250093509938992619872183500836),(1424,132503634845736),(1425,12952436760),(1426,9408924968811891458255),(1427,508929300297359377),(1428,454896551270432809),(1429,544757998046121431976292982854),(1430,508962287257034793),(1431,4169401060404647960601),(1432,27203930345656096844718084),(1434,3136320334185749331972),(1435,508960089106317320),(1437,46733808074805),(1438,31131979875570177766735876),(1439,53332622876704),(1440,1787959290313760772),(1441,4685981958111746252841),(1442,1837530776884428881),(1443,283757015711555592),(1445,534855081420025466296696496169),(1446,463924644199129120),(1448,3173083187703512612868),(1449,4648863265240792809516),(1451,508942496047636512),(1452,21103462054624055964331078158848983064),(1454,59929558425677),(1455,414377900197355526),(1456,9408924972110828871846),(1457,4295409716),(1458,1148541614467260563),(1459,34088551653395),(1460,463926292661289037),(1461,53332421550148),(1462,572010485097603104),(1463,106115690905654),(1464,8892375604549931081892),(1465,3800421132488084480022),(1466,105559626096665),(1467,6174498869),(1468,122604070322238),(1469,117107988676660),(1470,463924642386993193),(1471,990910679573217332),(1472,1148536116775346377),(1474,69822679752751),(1475,15089684372816524361732),(1476,1085497268072390852),(1478,391843407506776071),(1480,131407545245776),(1481,69823350923296),(1482,12953329680),(1484,9408924972660919164967),(1485,328785314934104086),(1486,40134926139417),(1487,572019281995890765),(1488,62129185767492),(1490,69826572492860),(1491,2361457992901419450412),(1493,7379382258549992243241),(1497,631424986385772037510161481862),(1498,4648867771589467684908),(1500,14905216937577322717223),(1503,33853243727977340482420752),(1505,3320765255823653191724),(1506,564567156693471051244406833204),(1507,125908376821832),(1508,67076987822125),(1509,279807697290302658488111005712),(1510,33852284393686771224117264),(1511,2576143337577404545406726624821264),(1512,1040453574143418569),(1513,981902929958609095),(1514,999917329072070806),(1515,22542136057861),(1517,7969952790683379867708),(1518,4685936903971114770473),(1519,118209782145156),(1520,544757998046270050763929100358),(1521,574472188349523076264823423111),(1522,69826370822199),(1524,59380540940356),(1525,633902378027517761154866208951),(1526,571993588077164205907767263272),(1527,161085299392611),(1528,55531578957860),(1529,6778691661),(1530,6174548027),(1531,55531042086985),(1533,2988701341749629755430),(1534,69825297129531),(1535,8449581681490282053765),(1536,9408924972110560370878),(1537,77077913371533560258298049),(1539,628941248031092350388593606804),(1540,990910129817288852),(1541,220698924347031577),(1542,360328107062009881),(1543,1819489987679658030),(1544,436889300592959505),(1545,572024229395554336),(1546,8449577176787116400692),(1547,69825297080375),(1550,33551454891329966674599942),(1551,972895723387936791),(1553,572024229395554366),(1554,1148548762098712766),(1556,124801348304932),(1557,572013232131637303),(1558,7969961829224622252167),(1559,1842020079102066713),(1560,999917329072046230),(1562,52232909922372),(1563,1148550411030372524),(1564,633902378396466153429483135184),(1565,3800358072196287201305),(1569,68916741670855888258367620),(1570,463926291520200745),(1572,1824027674583752780),(1573,1783495277937418316),(1574,71939646596776401702412313),(1575,62129185620016),(1576,77078245336349749439611014),(1577,436900845800923153),(1578,999917328870326343),(1581,631422266376505425373113540633),(1582,7248552027),(1583,35737148137504),(1584,574473094970082794893887996036),(1585,72846488364282292471103628),(1586,574473094970082798742581878982),(1587,33854018585813373099032620),(1588,463901001410486308),(1589,549501282114150470),(1590,4685981958109330333718),(1592,69825767161901),(1594,8523395679932774531204),(1595,21103969164386584899639153138088656940),(1596,166076572350204989868565119858511358386220),(1597,14631403599),(1598,436892599463739424),(1599,463926291318824992),(1600,55531914502217),(1601,9408911456361258533036),(1602,4132561611055247695909),(1604,463906499438460975),(1605,463924641380319239),(1606,2089231806845254059076751080964100),(1607,56630687965263),(1609,77077913394053208803508400),(1611,4685905391419516428350),(1612,55531511914501),(1613,77077212210541897152167974),(1614,67077457584181),(1616,68010047306144916779876404),(1617,8302007727800893161668),(1618,119859250946199),(1619,33853944789819433645621292),(1620,436900845800595473),(1621,69825498636335),(1622,9445746393866841956512),(1623,33853944789828779494457388),(1625,9408911450314413629510),(1626,55531511914569),(1630,38387195256956705952972844),(1631,77077913344508114606137545),(1632,8191327264458147291289),(1634,508960090515644448),(1635,69521167687169556727668870),(1636,508963389319012425),(1637,463918595744276548),(1640,12684615772),(1642,8523395679932774555780),(1643,508960090515800137),(1644,1085497268072390820),(1645,70126220505428727356121113),(1646,572019281391935567),(1647,436895898468360217),(1648,232759931426677612220204130308),(1650,631418941572179510276503748808),(1651,8449622216635707965641),(1652,1013430876867567764),(1653,508946894630887441),(1656,508946894765105169),(1657,50581897322528),(1659,77380144799411771564171424),(1660,6376087637),(1661,391858252256043033),(1662,16040583295),(1663,1126026915805282482),(1664,508962287592579113),(1665,972894631594934405),(1666,53330676228118),(1669,1837530777152921681),(1670,1085494518957596873),(1672,9445881521099398504670),(1673,55530505183240),(1676,9445881510652964102334),(1677,9445881510652964077758),(1678,66498779337646440899985460),(1680,574468863618817452035002777672),(1681,8707908163812835532964),(1682,9445746396616225120401),(1683,972895731106570390),(1684,4685909894469454929945),(1685,972894631594926228),(1686,9408879927867479834831),(1687,436884902143926289),(1688,69825297129527),(1690,8449622214436684669076),(1691,999917878962176135),(1692,4362526773),(1694,328798508603850769),(1695,9445818439365111021713),(1696,572010484829003831),(1697,70126220505415531538866201),(1700,436896997912944672),(1701,140207136325408345824607949597817002188804),(1703,633902377437118297076432035881),(1704,69826572509246),(1705,8449622216635707891860),(1706,8560320698774203703348),(1707,9445746381771072995502),(1709,633902378027459203914215727257),(1710,16108069005),(1712,77380660758732454125559833),(1713,7969714099905612644361),(1715,571992890830938160),(1717,77380144857960215316136109),(1719,571992890495352854),(1722,9408875425917187055816),(1723,508967236401635369),(1725,1040449724912705683),(1726,5608247083309310836769),(1727,8892253978219376681096),(1728,4706086035718599121773173225619488),(1730,1049465172316979241),(1731,70126220906302428560302216),(1732,55531981676597),(1736,72846340934460285912645768),(1738,139653010940109),(1739,37936372719621),(1741,436884902144024601),(1744,12281446452),(1745,10805780496),(1746,38386715538020300621275180),(1748,88859848212345678522023942),(1749,79171347292193),(1752,65287897906426778783727761),(1753,423386197889835033),(1755,14832804046),(1756,67076383744045),(1758,15053007084392475664460),(1764,50581092057133),(1766,88255274414892394825711620),(1770,1153061707440677054),(1771,1031442526463664276),(1772,1071983720276877513),(1774,4686022496006085025847),(1775,1153061699789250623),(1776,62129655373872),(1779,69826371133527),(1780,67076719624269),(1783,8855482116403384426692),(1785,572019282331312175),(1787,436884902009765913),(1790,9408924968811555397777),(1792,463893304023654407),(1793,463901001746030614),(1795,47833453633555),(1796,463918595274121235),(1797,2662693),(1798,2271751207637107473949635981131780),(1799,33539064520742),(1800,56628540219439),(1801,495452590436966473),(1802,495452590638293065),(1803,47832447000584),(1806,51682885181459),(1808,1085491219550249153),(1809,31133160660864922755940356),(1810,88255274419400942658322436),(1811,4649011904371877331020),(1812,66498779337646440900501652),(1815,47832447107091),(1816,67075914219597),(1817,13503584176538181550119),(1818,572024230469156911),(1821,423386197419933721),(1823,1080917243191697440),(1824,508960090515742793),(1827,9445818456959444689056),(1828,53332421533776),(1829,62127776063527),(1830,67076383842349),(1831,84023517582450822507331602),(1834,1040455223679312073),(1836,2069045966237253913933491984211972),(1837,38386900045993434027507756),(1838,4027015221),(1839,123709689569425),(1840,1022438075987951764),(1841,53332622811168),(1842,1751935993403334700),(1844,571990141984759834),(1845,1144037465621504206),(1847,62127776047145),(1848,8892402627796626940069),(1850,508967237542551600),(1852,51132995616845),(1853,436896997912944708),(1854,1085494519158989007),(1855,60480052158502),(1857,495452587550908438),(1858,572013781216305199),(1862,999917329071923353),(1863,3542193746401240399948),(1864,2576145821316423411486934679609385),(1867,38386826250011039647588405),(1868,572024230469533775),(1869,53332421566486),(1872,752686888506613150203798364169),(1876,990909029500002437),(1877,391847256133115929),(1878,6510256210),(1879,69825498636350),(1880,963883583378350217),(1883,454892702644117512),(1884,1071984270166999175),(1885,391853303446970393),(1886,314470926154717812563137478702),(1887,3800484190580187258921),(1888,508960090381541455),(1889,463904850171043881),(1890,463901001410486280),(1891,1085493418036633764),(1892,508929300431577105),(1893,4685972942113311342617),(1894,3959873589),(1895,28715419661567709145317420),(1896,3763527634444456624153),(1899,3800421132487614603289),(1900,549493036447866899),(1901,14647264289761727758386),(1902,76775645023141755612676297),(1903,51682885427219),(1904,495452588557656105),(1907,391851654649405465),(1908,4685936913316963606569),(1910,360328106927661061),(1911,31131795439656287464644612),(1912,40135865606151),(1914,25993934493259411985842180),(1915,436884902143983641),(1918,7248502869),(1920,463904850170945558),(1921,328789163828871193),(1922,311994743623349224523654709292),(1923,1035941177416278183),(1927,8523710524),(1928,38387564173822132165812249),(1929,572019281995767863),(1930,8302034751048126169233),(1931,314470925711986937148620578848),(1936,14160724053),(1937,126457260597391),(1939,38385424153325907137044505),(1940,4501514503079120609313),(1941,53332421566544),(1942,55531847458889),(1943,549493033964593171),(1944,3959857188),(1945,14647174208971610841094),(1946,572024229798355023),(1948,508960089106128937),(1949,6107603012),(1950,55531444805705),(1951,3173168776439746789401),(1952,35738289135648),(1953,15100813376),(1954,727939572700690847966047551493),(1955,463926292795170823),(1956,1787959291387576345),(1957,69826370871355),(1959,69826370838587),(1960,483381),(1962,40134926082070),(1964,67077457748045),(1965,572019280452378672),(1966,360328106927792153),(1968,283753167957860360),(1970,508942496182009897),(1973,7248535643),(1975,7248240693),(1976,571987392802971689),(1980,62126769553453),(1981,62129789599789),(1983,463909248687333417),(1984,30829748429675369062522886),(1985,67077793497165),(1987,108308271325257),(1988,382846105198592005),(1989,1819524072808636460),(1990,572019281995808830),(1991,10773348928149529100292),(1992,508946893221715985),(1993,67627347927078),(1994,4685981958111276490793),(1996,123314012683421475182051360),(1997,1787976884513071108),(1998,56631426015279),(1999,11073413173),(2000,47831507476487),(2001,12282175528),(2003,4649065948117497135180),(2006,62127776309296),(2008,110621361578704934185320486),(2011,69824827506767),(2012,15101305038),(2013,29017540436006924584230928),(2014,3557064723),(2015,38387453461827544915828780),(2016,51132458672198),(2018,3726535069854014488582),(2020,4095641094161963606038),(2023,46733271146501),(2024,123616428434603792144596998),(2025,6815166954715201037145109479039009),(2026,508958989997170729),(2027,8855504629451168415892),(2028,9445881521099196784812),(2029,3431477246563149266988),(2030,21103786568223535939442643953273323524),(2031,9408924972109151125670),(2032,123705863905296),(2034,2271877491727505767392287643779116),(2035,7248289851),(2036,4648867771589668995111),(2038,62129655373895),(2040,35737685041193),(2041,311980235037594166445973274646),(2042,1085494519158644788),(2043,20937105661722705870220209271324483606),(2045,9445746396066402181280),(2046,314455812589526081664652034054),(2048,508966136890007593),(2049,1148550411634647238),(2050,77380144799408472895103136),(2051,807160482324201356930176049158),(2052,1783487578738401321),(2053,217709544120398),(2054,46732801024005),(2056,30240126869509),(2057,50582702825532),(2060,9445881521099398504638),(2061,77380661294669605875671081),(2062,2555863417153749640113457493278761),(2067,30225285519868054475153412),(2070,132506252427473),(2071,436889300727111688),(2073,436891499952111624),(2075,4169401049959085973521),(2076,1085494517682479270),(2077,36875558263498165526577196),(2081,100061396803607),(2082,436900846203306001),(2084,38386715538020300755558444),(2085,391835709717291015),(2088,8117526774614708133940),(2091,9408884439714383716527),(2092,29140413947945),(2093,122608030015634),(2094,70126147164345635039248436),(2095,8117540287063193198726),(2098,40134322102289),(2099,40136536694801),(2100,508962287793905705),(2101,70125556787483129102409863),(2102,314470926228392185669124931588),(2103,508967235126427693),(2104,2069028632356399463574783756935207),(2105,38085258954455229361668140),(2106,29140413915141),(2107,8523368657784918974599),(2109,2287643987311497232388),(2110,8228238769199743402124),(2112,553978492522766369),(2113,9445881515601102069975),(2115,77380144830941916288123055),(2116,1736791),(2118,571992889958408224),(2119,14905541230836763238432),(2120,8117526762517664243845),(2121,1040457422299799716),(2122,62127776047141),(2124,1035932929870848134),(2125,2576143351783574328584661903982636),(2126,1031444175731146949),(2127,436884902144081945),(2128,30226466282644251840389124),(2129,990910679573143686),(2131,4685936895723972141081),(2133,571996308270952321763145040020),(2134,69825095983126),(2136,572013781216280623),(2138,55529364168745),(2139,454896551404675113),(2140,10773348923201055662093),(2141,125348016988201),(2142,900799096821628960),(2144,105565935550637),(2147,436889300727177233),(2148,2555838655028122767142953408700441),(2149,9445746397715736731841),(2151,752156666665238569),(2154,88859811120687052333850660),(2156,4649079440771954163756),(2158,117108257234996),(2159,33853944789817235360546820),(2160,508963389520404559),(2161,436889300391763993),(2162,110621398517234025747955790),(2163,110621398472192531379150926),(2167,274853519207739438184538759212),(2168,900782054391398432),(2169,117112150016204),(2171,572019281995980887),(2173,97926681115946059326627910),(2174,2028481149447986733830678185058374),(2175,77077802691065268636467366),(2176,77380660758732454326886425),(2177,436896996973273113),(2179,59380405968901),(2180,3800421132488487018521),(2182,7010587004608040738951),(2184,4058747614811174461495),(2185,554003234219024457),(2186,549501282114150408),(2187,70126220505415531740192793),(2188,571992890830880815),(2191,572019281861713973),(2199,67076719550524),(2200,1013431976379195590),(2201,436884902009708561),(2202,10133643272),(2203,8191322758108934250504),(2204,12953509940),(2206,50583239622709),(2210,13429734148748914237484),(2211,62129789771824),(2212,3136315830584914329644),(2213,1753173),(2214,549710364953505967435875033096),(2215,17593863954439),(2216,79169199546393),(2219,1013428127752904905),(2224,72846304000439192561197189),(2225,1153061708313092311),(2228,76775054659769705311027350),(2231,224854490456110),(2232,110511187370000),(2233,1148550411634647175),(2236,1837521980522872908),(2239,968374535534575763),(2241,117661972742198),(2242,4169401057653721137177),(2246,572013783632502857),(2248,463926289976598566),(2250,35738289086512),(2251,1143997876691714056),(2252,8302034751048126169248),(2253,51133398310982),(2255,508967237810921513),(2256,58033752512737373753475097),(2258,123709353959557),(2259,6174711827),(2260,139652204838999),(2261,1035942826683719814),(2262,38386973868998526354579500),(2263,62128111853641),(2265,139652339761278),(2266,8255152181),(2267,7248552021),(2268,123709353918617),(2269,1148541614467752086),(2271,572024230469304367),(2272,15905841244),(2274,596759038582136548216446255279),(2275,62129185398825),(2276,7859258839083149664308),(2277,4685905389770248912958),(2279,59379735519302),(2280,4169401060405856100425),(2281,138847336004556071919163742092154506379268),(2282,8302007728900136337558),(2283,67625804152854),(2284,314470623480486995295358853164),(2285,2576135916889377861236767328682028),(2286,11602029744235765462314921745657111769399194665004),(2290,53331481927712),(2291,4686022487208381456452),(2292,18438148129684525821345796),(2293,7637744768020833730696),(2294,120411020501140),(2296,508942496181952553),(2298,35737819324452),(2299,1076479072627450006),(2301,532377689003484988348226076697),(2302,9445818456958974992544),(2303,14646994047942407692292),(2304,105007051874326),(2307,4648863265240792793127),(2308,1031448024021803156),(2309,8302034749398523125920),(2310,38083524775852071021019158),(2312,1013430327178879126),(2314,990910679573217433),(2316,3557171245),(2318,53332018831392),(2321,314470926228486768960565788716),(2322,7674777889197714972805),(2325,4685756755037546512428),(2326,69824290562056),(2327,1787969185918369801),(2328,999917329072046233),(2329,77077913371533560258347208),(2331,9482495736586058236044),(2332,123709555384467),(2333,572024230267854903),(2336,62129320009796),(2337,110511187443849),(2338,12953559092),(2339,98531217821736868141146180),(2341,572010485164662857),(2342,8523368657784918950023),(2343,1031445275242733715),(2344,14295408774),(2345,1013431426824708302),(2347,4685909895569301995545),(2349,72846082639509208333557920),(2351,69219305198682468769243342),(2352,97927160843884165750923334),(2353,8117549265121832960133),(2355,40133852315653),(2358,116561655931021),(2360,247727118711201797),(2362,8560329705973458854023),(2363,14295408692),(2364,53332622925856),(2367,32988905971753),(2371,69826572566636),(2372,77380144857964064479494320),(2373,102815344263220),(2377,7933005263191407755399),(2378,2576135918400793430707230954848280),(2379,13429734139950069620777),(2380,110016751094943378238251052),(2382,216195324518277127),(2385,2576168111189524007851115193942074),(2387,61026586763311),(2388,4169324478868675223593),(2389,1416249785051858071799064795492179242675150872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x842ce830f10b5 0x179c00886d701da 0x1c0548037050e 0x8421381b68043) (w 0x27140fb84290f2a 0x1c143801104e2 0x7405485db006e 0x1e540108894803b)) (q (w 0xa1c44e89c503ee 0xdc13886eb000e 0x2a4350866b0bb6 0x21ba00ec01d0022) (w 0x1da46fe8565003e 0x7e2ed80070022 0xe5c1f88fdb1935 0x353c80d836906d6))) (q (q (w 0x9f41398887039a 0xbc44f40218bb6 0x7c00887690042 0xdc0038287003a) (w 0x4421388950152 0x60c192401f8152 0x13ac37f84830c26 0x98c334841508ca)) (q (w 0x7d43b28713142e 0x7c35e87591a22 0xe54008876904e2 0x2a42ed8037000e) (w 0x768a5801d05de 0x22645b180e50469 0x7e054801d012a 0x391c6a783690189)))) (q (q (q (w 0x176c3b48f43113e 0x7444c8007003e 0x7e05480950022 0x1d941c581f5186d) (w 0x863b485db0d7a 0xc1c43a8c55146d 0x1af44a0800708ee 0x282446d85db0ed2)) (q (w 0xdc13886eb0042 0x25444c86a10cd6 0xbe00e80110152 0x19a443d83ed146d) (w 0x7d450b8263042a 0x8446d8a09005e 0x34443b2866b0e26 0x9c435e86a10dd6))) (q (q (w 0x176c0038769006e 0x254008801d1132 0x1e44b801f0152 0x7662f82731295) (w 0x411200fc1751bee 0x41474d880d0b8a 0xd341b783830f9e 0xa1c8998d2f0992)) (q (w 0x2eca010c17718be 0x158428892311a6e 0x15540849200805f 0xde0038511158e) (w 0xc6a054c3dd1139 0x352c68240c5821e 0x49c40ba82bf1912 0x39649881750696))))) (q (q (q (q (w 0xfb42158a211861 0x41603487da81db 0x5de63e83b715e9 0x1fe03a807f001d) (w 0x1e12062c0c510e9 0xb4c1cb8383000a 0xda43b286a31cea 0x16fc15f85af131a)) (q (w 0x2a120dbc175198a 0x167429e91e502ee 0xd343e741778afa 0x3bdc295922f04f2) (w 0x7d60ba8b67213e 0x124c0fbc80121f5 0x1b7c54283830d12 0x1c8435191e5143a))) (q (q (w 0x7d41b487630eca 0x15f42df914d1122 0x1d1459784cb198a 0x1c288853d0a3e) (w 0x228406281750eee 0x316449889b112a 0x157c2888db70a65 0x1ddc841846507a2)) (q (w 0x31600380c51702 0x1c0face8d10e9 0x22241d6887c841f 0x8d610780c4842b) (w 0x8d42df8fa30429 0x3147d18883018a 0x14f41a98f3e842b 0x3144cb889502ea)))) (q (q (q (w 0x16fc8784215842a 0x226a11ac8a102ea 0x2f7a10ac893042a 0x157c5ea8243930e) (w 0x14ea123c0071702 0x30b42f9859d20be 0x3641e885110abe 0x91c2df88931f46)) (q (w 0x2e043bb908308ca 0x226c00380c5042a 0x26641b58890818b 0xc0c44a824923ca) (w 0xd4c50c89830742 0x85453e8daa842b 0x48420f800f0916 0x155469b8f232356))) (q (q (w 0x1c28885612462 0x226c2c983a7048f 0x1408242639126 0x12e463e914d002a) (w 0x18ac60888ac800b 0x2d4c1498f311ede 0x366c12489831196 0x1d1469c81751432)) (q (w 0x98c062889b0dae 0x3c1c026855a802b 0x2a743028212820b 0x1d454290bc84cf) (w 0x2c8423282670af6 0x18146c0928b16e2 0x49dc44a8745153a 0x3b4782426b800e)))))) (q (q (q (q (q (w 0x16845fa85f719e6 0x31fc30d8b4d114a 0x5d48f280070e8a 0x1184082826a81db) (w 0x144429e84650b66 0x2a74003860516e2 0x1340208266820b 0x2652135c4170ab6)) (q (w 0x192c06380cb02ba 0x426413284e3043a 0x1a4133885d03e6 0x414135813d00aa) (w 0x227454e928b1642 0x22548f2927701da 0x1c09986d70a22 0x314448889f02ea))) (q (q (w 0x5644d801504c6 0x216400785ff11a5 0x235c43c8bdb16ca 0x24c42ae8511125e) (w 0x1c0fa800706a6 0xf8c92088e2818f 0xda43b38537076e 0x216400788c91292)) (q (w 0x239443d8cc716ca 0x42449780c711ce 0x144467284ab2376 0x31e00391310aba) (w 0xb4444483490179 0x2a741f1800f16ca 0x2dec29a859d151e 0x2f6288855d125e)))) (q (q (q (w 0x2fa44db822f1e09 0x2d9443e40eda482 0xf8c05e800f085e 0xedc3a280ed113a) (w 0x14d42ce8bf5151e 0x14442ae892f16f6 0x3394245889f000e 0x2f6003855d0a22)) (q (w 0x2d940078c1511c5 0x2f4473887b0e92 0x14d4547859d076e 0x44c41f680c716f6) (w 0x1444062855d125e 0x3d440ad40bd800e 0x186405e40c79262 0x24c41a98fe8817b))) (q (q (w 0xda43b387211506 0x1d14448894914ca 0x44c425591bb0212 0x3142ae851119ca) (w 0x21b2076c8a1000e 0x3c540808a7713de 0x224c1a98d3d0b6e 0x228444a81090aba)) (q (w 0x46ec05e80ed17be 0x144467291310942 0xc5406280070aba 0xb82076c007018a) (w 0xafc26581058552 0x13e20aeca65049e 0x283a020c0470082 0x1ba409a9219018e))))) (q (q (q (q (w 0x1fec1f69261086a 0x147c08489d50ab6 0x47c26580070a22 0x11c0ae8948808f) (w 0x2f41ca8745113e 0x2284448889b01da 0xdc5b740bd912a 0x2f42ae876d158e)) (q (w 0xc4407680070e8a 0x2f6076857301da 0x268409689ab08c9 0x1c5c0855f1316) (w 0x14442af8d3717aa 0x2f400380eb018a 0x157c5c08bd50486 0x419205ec007017a))) (q (q (w 0x14dc28740c582e6 0x25245278369076e 0x225445080071122 0x238469c88d0818f) (w 0xfb407d8109018e 0x15849188cd50aaa 0x1c05e8bd10a22 0x9e44cf8b52818f)) (q (w 0xd4c0ba8df71306 0x1d1446b88c91b36 0x6da076c0c710ea 0x57608f817514c2) (w 0x2d9c4f986350da1 0x1ddc0ae8892836f 0xdac002899883e7 0x924113830323ca)))) (q (q (q (w 0x5d48fa8d9b06a6 0x14440f988e71246 0x34e446d41f3800e 0x21d407681f3045f) (w 0x31c05e800717a2 0x3b64c580c79136 0x7ce32c909d0d99 0x1f646628ea10869)) (q (w 0x41cc3e584991fda 0x313c7b786df254e 0x43fa121c4cb0d12 0x252453283690386) (w 0x1b1c20a855b0212 0x412131c0070a22 0x1d9c35186e70492 0x132c15f83950e8a))) (q (q (w 0x2272082c1b706d2 0x1c4c05e800703e6 0x1c8454182430e5e 0x98c1ca8745020a) (w 0x2f4444a80bd0c8e 0x21d445080bd000e 0x31e07680c71122 0x3b67478dc91331)) (q (w 0x21ea063c0c71135 0x11d430641059a72 0x1db468d85b51946 0x22444a48369021e) (w 0x2f4288855d1552 0x1c06391bb0212 0x7ce00381f5018f 0x156c184841b135d))))))) (q (q (q (q (q (q (w 0x2272133c1e317be 0x99c39081b51592 0x366c1a983690a1e 0x1c0f980bd0a22) (w 0x226c4508893018e 0x27ba0f9c0c70622 0x22841a9889d0202 0x2f7c1888893036a)) (q (w 0x31c0f9855d2376 0x164c063c007017a 0x2cbc0bb8cc483e7 0x225445080070e8a) (w 0x5de09980d91136 0x7cc06380bd17a2 0x15ca0f9c893000e 0x2a120f9c1f3018e))) (q (q (w 0x2aa465042679f0e 0x7cc288855d125e 0x2f600380bd018e 0x2f4a00ac0151125) (w 0x261c4d089771356 0x154c063cb810abe 0x144400a81f38abe 0x2e545384015800e)) (q (w 0x262c43a90c710ba 0x318a135c3ed0562 0x119434d80a11f3e 0x1d8c3b2872f0d86) (w 0x156c084894906d2 0xd8c448889504d6 0x30dc3b580070a22 0x5444d81f3017a)))) (q (q (q (w 0x198a135c0070a22 0x29941b481c3184a 0x15842aa810905f6 0xa2e15f80070a22) (w 0x8544c1836f0009 0x5d41a98d9b074a 0xa2c43a8893112a 0x1af436b85111122)) (q (w 0x2f4405e829b0cde 0x856135889b000e 0x7ca135cb4114c9 0x15cc00a42938a22) (w 0x47b42324015842a 0x158486e8d2d1a56 0x77c50b42958a22 0xa6635e850f184a))) (q (q (w 0xd9417687170a1d 0x21d20d6c1ad2182 0x6c2151c007052a 0x106c111928b01ce) (w 0x424706855b048a 0x4dc1d1852b16ce 0x1b5c288829906d2 0x1c93b80bd0536)) (q (w 0x49dc0318069035a 0x225406c8a61027a 0xa6c44882a31126 0x85400a8bd1052a) (w 0x21e200ac007017a 0x314c4564069820a 0x1d1429e8005150a 0x2f436b80070a22))))) (q (q (q (q (w 0x260c1d283a10492 0x21d48f283530606 0x36444a80071d1a 0x1600a80071d1a) (w 0x41610b872d1edd 0x140d6c3111125 0x14440f9889b002a 0x1600a8997000e)) (q (w 0x2c9200ac66f0d41 0x157400a8ce50b6e 0x144405e800501d6 0x1ddc01b4005800e) (w 0x5600385611122 0x32940138181246d 0xbc3b287310a6e 0x1554090800f01f6))) (q (q (w 0x34dc20f84ab1aea 0xbe91885110ac2 0x235c465903710c5 0xda41c389490a3a) (w 0x4241f68015005e 0x34dc2aa8121001e 0x3c8c00285110ac2 0x117c49980072462)) (q (w 0x1428f853d083e 0x158469b92310266 0x48c406380070a22 0x5d45ab4015800e) (w 0xbe46b88c906a6 0x246c479815d11c9 0x14034802f03ba 0x23440ee890e805f)))) (q (q (q (w 0x1400a8777005e 0xde1f69136805f 0x21e4034ca4900da 0x2f628888d71196) (w 0x132c95482a91085 0x221c43e8ec3047e 0x22520aec3051112 0x11e0028e03008e)) (q (w 0x1444023806911e5 0x2dda023c005000e 0x38446468845252e 0x1b4101810b1682) (w 0x246c47a81cd1c06 0xc140ae9075008e 0x1c3a280bd057e 0xbc44d8395000a))) (q (q (w 0x1c28881f3002a 0x235c8e388d2802b 0x39d40fd8a46805f 0x1a8c45091c711e2) (w 0xfb40178a650516 0x14442aa81092462 0x335407d8bff0cea 0x545e880050ac2)) (q (w 0x471c488402f800e 0x3ec5ff802f121a 0x14003856119aa 0x14440348875002a) (w 0x2f4444a8005000e 0x226c4508015000e 0xbe01b8a48802b 0x83c44a851100d1)))))) (q (q (q (q (q (w 0x22840028007002a 0x226c003851103e6 0xde3fd89b8802b 0x270a023c24711c9) (w 0x11c131850f0e5e 0x22440a7894906d2 0x3c07d8109000a 0x144469b85550242)) (q (w 0x1802023c0070ac2 0x270a034c41f1b0a 0x1a435e8d2d22c6 0x11c3b58c370556) (w 0x48400780fb17fe 0x158491885551a6e 0x5400280070a22 0xc7427f8884808f))) (q (q (w 0x1dac0ee88871802 0x11c43c8d3910f6 0x12023c015000a 0x232a034c89321c6) (w 0x227a05ec069045e 0x1dac002889103ba 0xc7485d8890829f 0x2f4002814f1802)) (q (w 0x14440f98015008e 0x1a443a4047800e 0x225400380471d1a 0x28452b8168817b) (w 0x87c0ac83630b76 0x2254003887500da 0x1cbc36184650872 0xe2c40c8c010eca)))) (q (q (q (w 0x1405e876b186e 0x11c0038e8d002a 0x226c003851103e6 0x11e5ce8004802b) (w 0x2282050c0931739 0xd0c1f683b7149e 0x5443a80072462 0x4cc19240bd912a)) (q (w 0x545918005017a 0x1c288802e817b 0x2f4450800500da 0x12dc912402f912a) (w 0x3c21788631a06 0xfb41db83310242 0xd0c4d185551a6e 0x21e41d885612462))) (q (q (w 0x10546db40bd8a22 0xfb40848a67113e 0x1584918899d0aaa 0x1400a80070a22) (w 0x5400380bd10ea 0x5cc04d885c817b 0x6e434c8c63008e 0x6c0348c3706be)) (q (w 0x54002853d017a 0x7d4017c895005e 0x12023c0070526 0x11c89c88930142) (w 0x540038293005e 0x226c0038293112a 0x1da486588c8802b 0x471c85a88d706a6))))) (q (q (q (q (w 0x3c07d8bff11a6 0x1444497887916ca 0x7e401b402f8aba 0x27148fa8e65033a) (w 0x44c41f688930a3e 0xbc4a48a65060a 0x5400391bb0212 0x3740964037800a)) (q (w 0x300423280991a56 0x1db42a08dd51a32 0xbc4a48369006e 0x1574288892f01d6) (w 0x1c00a91bb0212 0x4240028f55000a 0xc5400380152376 0x3ac44a8015000e))) (q (q (w 0xbe1078007002a 0x30340b784b72331 0x14017806d0276 0xfb48dd81090aba) (w 0x225400a80072262 0x16003801501d6 0x224200ad09d1811 0x1864087402f9a72)) (q (w 0x90c67f889c806f 0x56c0718731113e 0x3d440b4832306ae 0x14c0538ab31262) (w 0xe543a280751612 0x3232023c2af0996 0x266c12182451ede 0x227455980cf0d12)))) (q (q (q (w 0x1d1400a82c91286 0x5bc6db82bf072a 0x217404e88a1023e 0x2244654810f1c7e) (w 0x119401b85bf000e 0x14e00285e10bbe 0x56c023841b113d 0x24c47a8804106ae)) (q (w 0x2742f8805324a2 0x228442e84cb055e 0x14446db8e3f02de 0x10942f085df08ca) (w 0x176c4488ca9021e 0xdc00285bf000e 0x10600285db1136 0x32413682110e01))) (q (q (w 0x176c44d4047807e 0x11c1d94053800a 0x1dac1588b95013a 0xdc654885d09de) (w 0x16fc087804100a6 0x142f085df08ca 0xdc7d18874806f 0x109411a88928083)) (q (w 0xdc18880050082 0x10600285db1136 0x144443a85612429 0x17842ef84650b76) (w 0x1f7a023c007000a 0x17d493c82490972 0x36484f83a51306 0x119c2ed889306a6)))))))) (q (q (q (q (q (q (q (w 0x1b5c2f085df08ca 0x16fc65481330082 0x176c44d8047000a 0xde01b8311000a) (w 0x14442b090dd1a55 0x21d40bb88928083 0xdc02084250bb6 0x142f085df08ca)) (q (w 0x19bc6494053800e 0x1d6020887480d3 0x227c63f861b1149 0xacc57a847f00d2) (w 0x16742d084b70972 0x3642f985f5217a 0x16fc4498891113a 0x10421284670bb6))) (q (q (w 0x119401b80530cba 0x1c00285e10bbe 0x176c44d8037132e 0xde01b8573000a) (w 0x228468080f70151 0x119400385611126 0xdc00285e10bbe 0x21d45ba8e3e80a7)) (q (w 0x142df805300d3 0x14c020806880a7 0x177c23285bf000e 0x8f2020c0050bc2) (w 0x3d442658e6f02b6 0x5a4540905a80a7 0x227c30f86430692 0x144400a80ef00a6)))) (q (q (q (w 0x2cb439c807c80a7 0xedc2d08053113a 0x2746db8b950be2 0x21742658a49166e) (w 0x11c0368ca91142 0x119423385bf000e 0xdc00285e10bbe 0x119403a80418082)) (q (w 0x1c00285e10bbe 0x42746db8af480a7 0x14f402080530036 0x142f085df000e) (w 0x2eac9314041806e 0x2742dd803f011a 0x217427782b50766 0x4cc232816f16ea))) (q (q (w 0x1040238ca9173a 0x177c2f085bf000e 0x226c01b8425000a 0x225401bc0050bb6) (w 0x4240638556807f 0x157c0238511026e 0x290a01fc007007e 0x31c4e5905f09d2)) (q (w 0x21742af83d10b76 0x177c2328173112a 0x1c023803f0bc2 0x176c44d8037000a) (w 0x36e43964005800a 0x1445140379406 0x2e4c105895c807f 0x1c8c79680368083))))) (q (q (q (q (w 0x16f201bc5c30b92 0x28b489e8cb5045a 0x1445185a72496 0x149c65a862e808f) (w 0x11c44a4053a34e 0x1a62408f80808f 0x39a449f80d10da1 0xe41b8872b0696)) (q (w 0x1d615f8d6f140a 0x6da023c047112d 0x1f65f283750d4a 0x2363a690810ea5) (w 0x1c8c26592a31c81 0xce4501924b1142 0xfc44a85a70133 0x35dc86c91f0813b))) (q (q (w 0x2a63d9845c814f 0x2f60848f5510e9 0x25a4697874b06b9 0x10bc02d8434818f) (w 0x3260cf863880b7 0x3cd435883f1157d 0x16c1f6819081a3 0x16e2e185bf2496)) (q (w 0x1b5c02d84c1006d 0x2244093803f013a 0x9bc02385a7234e 0x1b5c02385a70192) (w 0x155201bc03f013a 0x9bc2df80bd1e42 0xdc2bc85a70192 0x1b5c02385e7007e)))) (q (q (q (w 0xfa01bc895013a 0xec532405b8132 0x9bc3b881ed23d2 0x469c808894d10be) (w 0x1b5c01f8f710192 0xdc02385a700b6 0x2ca46534037912a 0x9dc73a405ba0b2)) (q (w 0x3d4445e40998d5a 0x20041e791e6813b 0x2ca4423819d0e5a 0x3dbc1a792971e62) (w 0x16a439182170582 0x9343f640bd8b42 0x37632c863e8193 0x23fa071c5a711c1))) (q (q (w 0xd5c93f412d8b4e 0x57613d86e6829f 0x5a646c84ff1231 0x5920bbc019079d) (w 0x424404b835b20b6 0x596080800b030a 0x497a0bbc17705c5 0x3bb20c2c5d50bb2)) (q (w 0xfc42e741918782 0x6e635692228363 0x62a0eec76f23f9 0x9620c5c5650ede) (w 0x7ce1bb82511c96 0x7d61a783570f9d 0x1cf428283b90e59 0x437a107c5230a4e)))))) (q (q (q (q (q (w 0x149c39e870f20ea 0x4752108ca290a46 0x2c4a10ac563129e 0x3ec5ff4217881e) (w 0x3b1c04181be81f7 0x3432083c677020e 0x49c30191690e32 0x29520dfc40f0ace)) (q (w 0x136c632422f869e 0x8d6338845f0aea 0x8f60e484e10405 0x8fe0858ff316cd) (w 0x90e2ec92530309 0x170c6248b45173d 0x9367d08842848f 0x1ff2128c17d185d))) (q (q (w 0x9662e589270a36 0x98e08982bf1fed 0x187c06e426d86ae 0x78c32c866281bb) (w 0x3b64646426f8c3e 0x1dbc8438d568517 0xa562db8cbe8527 0x398202ec05d0f09)) (q (w 0x3f7c33187191c52 0xa6618686bd03c6 0xe3a14dcf9b20f5 0x48e429f42a38eda) (w 0x60c231802b1392 0xae07b91b90ad6 0x1724310822f1261 0x3a142658b9f0b86)))) (q (q (q (w 0x388a117cadf0e46 0x44c50d89b11d36 0xaae2e38e1d057e 0x2ada156c4b510b9) (w 0xa448c42af8b8e 0x14e442142b391ee 0x8cc3618bea856b 0x1c8c7f892988583)) (q (w 0xb667e985f085a7 0x1bca16fc377204d 0x1684125862b101e 0x253478787230b52) (w 0xb7a125c9eb057e 0x22840db811f00fa 0x1f615f82e3045a 0x48bc17e803d1371))) (q (q (w 0x1f3c3ff8a2b1682 0x226c03e88a285bf 0x9ae7c0826a80fb 0x1c8c1a7827f03ea) (w 0x3bc41718ab1045a 0xc0603e82eb857e 0xaa495382491ce9 0xc0448f84cb036e)) (q (w 0x9ae13587ce836f 0x1f40db82eb1225 0xafc95381f280fb 0x168474c880c836f) (w 0x29b434487d30b52 0x21d20f9c723069e 0x9aa03ec93100fa 0x9241b582a994c2))))) (q (q (q (q (w 0xe944f583a1044e 0x18d47c04301a4e2 0xdc450289ad170a 0x2634135430382ea) (w 0xd2c181891f14c2 0x5d4938830106a2 0xc044e089128603 0x6dc31a80688603)) (q (w 0x132c1b88075140a 0xc0444488831116 0x8bc450406980fa 0x81c0bb40759146) (w 0x3e0c344873b19d6 0x1c8c56f928702fa 0x1f3c3ff89310712 0x1a945f287d30f62))) (q (q (w 0x41ba03ec2bf2162 0x3c4c03e41778452 0x244c352893102ee 0x1d603480751222) (w 0x222a0bbc24715bd 0x1d44448883045e 0x25ec08e406980d2 0x48bc2e38139086a)) (q (w 0x132c17082c31272 0x39743e787fd0f3a 0x1aac2e4874c80eb 0x1d452691be836f) (w 0x425417242298996 0x10d2114c4cb0452 0x491a117c05912f6 0x201c4dd8eaf2076)))) (q (q (q (w 0x1c8c1a781f50ffa 0x8a44fb86ad0d56 0x46fc3fe42478996 0x91c7a7872312fa) (w 0x2284265822913ee 0x11bc923422980d2 0x423c78b85c91012 0x132c5978f11198a)) (q (w 0x228c11488a102ea 0x3dec29480748453 0x354203ac4cb0d4a 0x3dec03a8f4f0ffa) (w 0x228426586a50a52 0x113c2398f1680eb 0x5d43528b2f198a 0x8a445180751142))) (q (q (w 0x1a643a889b00d2 0x1a408f83cd1261 0x132c8fd8cc480eb 0x1d603a88908453) (w 0x160a01bc037112d 0x91e2658e6f0132 0x258c12385c31785 0xbbc3918e6f222a)) (q (w 0x1b42658a4900ea 0x228445180690132 0x1a644d806921c6 0x1d654c80391085) (w 0x26613b8f611c69 0x5f403b83530755 0x2a0c7a887cb0f5a 0x1b43918099222a))))))) (q (q (q (q (q (q (w 0x1a60348874848f 0x1a4002831f026d 0x9b613689308603 0xc040ba88991122) (w 0xc0603480050e8a 0x6b2181c0051131 0xc0403483030046 0x8fc16f40239142)) (q (w 0x4aa408f82bf1262 0x233a08fc4cb1cde 0x226208fc11f0102 0x3d4408f82ef0102) (w 0x1d148e38b9d02ea 0x1a400280110a3e 0x6747e840238046 0x10d4670845d07ee))) (q (q (w 0x17ac2f785a90b42 0x1a65ce806d0c4e 0x47fa011c0231141 0x2ddc6e487cf176a) (w 0x4749334081857e 0x8c44d411f8006 0xfbc25d8c0c8047 0x14245418c78847f)) (q (w 0x33ec49b91d71992 0xfd40898eab0c9a 0x8e011887485bf 0x43ea180c5a123a1) (w 0x2e4431e430787de 0xc3e30f865904de 0x49c413f8f5104d5 0xc863918a8314c2)))) (q (q (q (w 0x3c42e85b502c9 0x484492680cf08ca 0x18c0848b5115ae 0x419409e813700b2) (w 0x5962ae85111552 0x25c425b85bf2331 0xc8e39186ad237e 0x228c1908165113d)) (q (w 0x16dc692885c82cb 0x1dcc1a989d30aba 0x5f20b2c1651126 0x9ac3d880af00be) (w 0x217c7a88ef10fa6 0x179c451872304fe 0x33c41f691308663 0x1ec4493817d0b7e))) (q (q (w 0x3d442f387d30ffa 0x5bc3918a830646 0x228c2ae81650662 0x3bc41ab826a8647) (w 0x34948a843319262 0x1dcc451894d0b3a 0x1574191839506a6 0x1c420b2c89902ca)) (q (w 0x3ef428381a917de 0x1640318b510586 0x2a0c4fc8137027a 0x59419088970e46) (w 0xc4446c43218046 0x196456883791126 0x27e409e891900c6 0x594190891d1202))))) (q (q (q (q (w 0x3f6c0f643218046 0x6448df822f12c6 0x1c8c54184cf19e2 0x1d544b841ed9ea2) (w 0x58422386ad08f2 0x46bc0f6817d0f5a 0x59444b87231506 0x8be01185e70642)) (q (w 0xe6c1b684791619 0xd4c0488f290a72 0x5943918a83045e 0x2a2117c3210046) (w 0x64479d817d0976 0x236456880af00be 0x19641bc88e90622 0x24048d789f91232))) (q (q (w 0x179c190822f123a 0x51202fc02302ca 0xafc83a80a99ea2 0x3ee40c2889c828b) (w 0x3d540848ad71a4e 0x8c2ae91c70a22 0x7b4123416580be 0x61601185e7112e)) (q (w 0x3d4480882091261 0x1ec48f8817c8323 0x3b6a0f6c7d316a6 0x402c59a91b50586) (w 0xe425d8b5f16a2 0x3c0c54c819d1c96 0x109412f81ed04ee 0x3d440a789f9235e)))) (q (q (q (w 0x247448091970322 0x179c5ce8165030a 0x17e02f806d0046 0x5f4144835300e9) (w 0x3d4409c87d30f62 0x17c44c407580da 0x397481382e480bf 0x3e3439481b082cb)) (q (w 0x61635283712476 0x64632882db0ca5 0x1c141708399127d 0x20c40c281910e1a) (w 0x1a947a5808d0fa6 0x14a42158978811b 0x3cfc1a9807d0ffa 0x2a0c6a88f51027a))) (q (q (w 0x47c0d441858e46 0x1eb43d587b70f32 0x1c341fc817d05c6 0x14a47ce8979099e) (w 0x2a0c6a8807d0ffa 0x1a9494386890e46 0x23203ecf51030a 0x6143918a830ade)) (q (w 0x8c2f388a300fa 0x5c43fe407d80be 0x2645ce8f5100ea 0x354485387231506) (w 0x179c03e88a300da 0x64202fc05f0046 0x13b48ca82790db6 0x1d6170868d0e1a)))))) (q (q (q (q (q (w 0x28aa02fc30300bd 0x228a03ec7c31e8a 0x2a62046c425022e 0x1f3c804817d1f22) (w 0x93c8ca411f8f5e 0x1f3c804811f1532 0x3e8409c810d00fa 0x47e5ce814f1d76)) (q (w 0x354445989790ff9 0x23402f41719ea2 0x6167688252811b 0x37446941b180be) (w 0x419c47241ed91aa 0x419c431420990de 0xedc187422f9192 0x219447184cf19d6))) (q (q (w 0x21b40ca80dc848f 0x14b483382e50d0e 0x41ca123c24706a6 0x2bb436f83ef04f6) (w 0x14b443284cf19e2 0x8bc12386891336 0x8267688f510412 0x1a1c344819503d9)) (q (w 0x23241a9852d05ca 0x27f415289f483db 0x3ac400680730a26 0x160453d90570d8e) (w 0x187c0da865904de 0x14b4449400d83c6 0x7b4006889d0d12 0x3b440d88209113e)))) (q (q (q (w 0x1d1402f853d084a 0x47a006c08d0022 0x17c006806d1ea2 0x2242006c0230bce) (w 0x179c02f800d05be 0x3a3a008c3110046 0x1a2c8cd870d1992 0x2542968a3905c2)) (q (w 0x179c449835307ea 0x3402f80230022 0x2ddc2218af08023 0x466c54186d90dba) (w 0x24847138725239e 0x442411f8c0d0986 0x341fa8e090022 0x179c02f808d0e8a))) (q (q (w 0x512006c8a10046 0x319c4be40119ee2 0x2112011c7fd124e 0x11cc34a810d00fa) (w 0x3fc429681390d9e 0x3aec0368fa11472 0x26644bc897c80bf 0x463424288b31572)) (q (w 0x1ce7a883f507f6 0x3692006c00d10e9 0x24ec727850503e2 0x1e7440a85150e22) (w 0x24c44b98f5103ea 0x3dc415f87231506 0x23680889f9235e 0x2a0c1d581f11085))))) (q (q (q (q (w 0x47e7a891af0e46 0x25cc7a8854313c9 0x6c67b8849f060a 0x11e47d804711f1) (w 0x23620f6c03f1131 0x241a0f8c8cf000a 0x474a104c91d000a 0x3ef4537806d17ae)) (q (w 0x70c3bd422f833e 0x16fc389871714de 0x1adc2e18fbe848f 0x1c8c8f28c1321ca) (w 0x204c22d90e684bf 0xc198427b901e 0x86c40a871104f6 0x2134498834f03ea))) (q (q (w 0x9fc42f82bf02c2 0xbac12541618e46 0xdd4198424b8216 0x92e12592671292) (w 0x147c125851f02c1 0x14a0b0c72304fe 0x11c4b985a71de2 0x11e42f842502c2)) (q (w 0x226a029d2710551 0x11e00686d7008e 0x5861ab86931e1d 0x6b2023c0471121) (w 0x11e023889b0456 0x224403686810021 0x1f8c1014011808e 0x2f2125c723088e)))) (q (q (q (w 0x8ac0118b770672 0xa96036824b0d02 0x1a04154cf510045 0xb6e36b806d0496) (w 0x1b5c17782a51135 0x460238011001a 0x3bc41da8f811445 0x47f2023c3611ea2)) (q (w 0x179c449876f0f46 0x1dbc1588046854b 0x224c391827f10be 0x3400889c11e86) (w 0x1c0467e82928023 0x4444840478ede 0x44d2149c1ad0023 0xaf41618309245e))) (q (q (w 0xdb445982e10f9e 0x227c0f1809106d2 0x10ca16fc3530a72 0x18ac9178fc512f6) (w 0xb943e78ca70586 0x11cc29c88b305c2 0xd4c4a68723193a 0x4416f829285d7)) (q (w 0x1b5c0a282a88023 0x1b4006824b0d02 0xbe01781458022 0x329c75b839b045d) (w 0x2444a6847306da 0xbbc0a28353193a 0x1b4340824b005e 0x1c8c00686d70022))))))))) (q (q (q (q (q (q (q (q (w 0x4476888908023 0x3aec16d402f835a 0x460068011005e 0x226a017cf5105d5) (w 0xdb417541458456 0x3400886d70122 0x23a400288de8023 0x8be00881ec8123)) (q (w 0x366c1b5836f00a5 0xd4c8fa8df7044e 0x14489405382ea 0x61444942939206) (w 0x2d4a154c22f030b 0xb7e12482db9ea2 0x14c6cd8df71306 0x4444d835302ea))) (q (q (w 0x4445140538552 0x31341b48ae08553 0x3f62175c6bd1d56 0x28543899289054e) (w 0x22440f1826f0cc6 0x1af43b4875905d6 0x14c44f866f0552 0x22ea029c22f001a)) (q (w 0x300c44e41e3833e 0x5cc5bb81e31126 0x226c0368b9d00d2 0x14f4212889f1146) (w 0x1b5c008822f1d76 0x4062034c00d00a6 0x2dbc600889d048e 0x1da444888931806)))) (q (q (q (w 0x1a444f88a30d7a 0x4400684251d76 0x17c11780530a7a 0x3436b822f00a6) (w 0x1c442868cbc8023 0x279c298861b1902 0x42c442f872324ce 0x329c5014053857e)) (q (w 0x2ac421b84c10bde 0x14c5a08135015e 0xafc85887cf0712 0x185202fcecd10be) (w 0x3dac50189710c92 0xfc4262880d194e 0x2bc5588433086e 0xe245a0813502fa))) (q (q (w 0x1f4c3e780530f62 0x217c15f90b11ea2 0x3436b825300be 0x1ac409740538022) (w 0x1f4c4be89271062 0x14c449405f8ffa 0x3436b802f03da 0x1644dc402f83da)) (q (w 0x1ed43dd87791002 0x2b6401c80de80a7 0x1c343878e130caa 0xe61fa81a905c6) (w 0x24c4933822d13cd 0x3d44704811312e6 0x384c06f865480b3 0xb9417183570e1a))))) (q (q (q (q (w 0x403184330032 0x213a031cf5107ea 0xe4034c3570daa 0x16415c806300a6) (w 0x382404a83f51ea2 0x3401780730dae 0x193c4be402f8022 0x53c5e687fd0406)) (q (w 0x1b411e90a71ea2 0xe65ce8175018a 0x14e0cb92191e05 0xe460685ed0b05) (w 0x429c0298b9d02ea 0x174a01cc06d047a 0x16642182e10e1a 0x173c22c8ca71ed5))) (q (q (w 0x1d443a788310d62 0xd3c39187d30ffa 0x1b3c01c805906a6 0x1b409c90a7047a) (w 0x3436b81ed00a6 0x94201cc02f0022 0x3d4465387b304ea 0x451464288491e06)) (q (w 0x11a404a86d7239e 0x389c8cd8a3900a6 0x2e7402985ed0d9e 0x442423489211dae) (w 0x1cc1fa8c0d191e 0x34008802f0072 0xeec425400d90ea 0x1c8c817843712c6)))) (q (q (q (w 0x396c8ee4011899a 0x186c0d1402f8e46 0xfec1de8fbe8073 0x14e8c683f5090a) (w 0x13042d49013085d 0x1c8c16589f080b3 0x5e4035801080c7 0x1f4c3d6884d04be)) (q (w 0x67c7988f710f96 0x111c3f189fe8023 0x2f45bb40738e46 0x3464160831c817b) (w 0x1da4919866b09be 0x32ac05e87d281bf 0x8f44cc412f812a 0x12144b2810500d6))) (q (q (w 0x67c7988cbc820b 0x1214406812f020a 0xfd404a918d07f6 0x43ec8e78dbc820b) (w 0x200c1fa8095194e 0x323c0fb412f8faa 0x466c94b872d108e 0x2545bb8f6f1f82)) (q (w 0x1ac4b241a387ea 0x41401c868100c6 0x2548c683fb090a 0x25e41cf403987ea) (w 0x1ae4889406384e6 0x115c7e088530e82 0xfd40d1812f0faa 0xf0c77740398072)))))) (q (q (q (q (q (w 0xe46228acf1652 0x233c6ec88d28073 0x2272082c8cb11aa 0x26c2082c10504de) (w 0x1b6c05b412f823a 0x453c09b41a38db2 0x576268815c83c7 0x1c20fbc0030239)) (q (w 0x17b43c6813d03c6 0x14482422f9896 0xc09742479232 0x6d4927800e825f) (w 0x236c18888ca84a3 0x238418888d084bf 0x2664624904484df 0x17ac4964275981e))) (q (q (w 0x2dac29285270b4a 0xa9e56880af24e2 0x942154caad0d1d 0x2242128c61f24ea) (w 0x157c09c805517da 0x385a160c8230212 0x79e0898a6503ce 0x171c0ba8e1d115d)) (q (w 0xbae5608f8e8597 0x200457c80d515a9 0xbac3da87bb0ef2 0x25ec5748b0285d7) (w 0x36a43588400861f 0x1f043e988090322 0x1720c8c30f0f96 0x4dc09e81e3021a)))) (q (q (q (w 0x403401982ea80bb 0x1d32175c137027a 0x72635981c91f26 0x39244b886d91405) (w 0x1c4440788130b42 0x1ee40d488150006 0x3d440fa821b03e6 0x24c44b982bf1166)) (q (w 0x2992187c72304fe 0x9ac0548b41006a 0xd649881f51ea2 0xc558827b1db5) (w 0x86c187884d006a 0x22cc7a881f50f96 0x1c8c13f8931057e 0x9ac0f982a684d7))) (q (q (w 0x1c8c13f89311166 0x34459826b23b2 0x9ae160889883e7 0x3444a81f3113e) (w 0x139c2f48a0283e7 0xa9e4be89271376 0x78c09b879d03ed 0x5742f68c4b045e)) (q (w 0x1ab48df8f8312e2 0x3d4439182a70ffa 0x172466e415d9166 0x290400c8b1721be) (w 0x11ec2828527085a 0x225c75685a7236e 0x1c8c00688b303e6 0x208c5718bec83c7))))) (q (q (q (q (w 0x227c44c88910abe 0x249a0f9c00d112a 0x3b442e38cab013a 0x23da0f1c22b03c6) (w 0x7b20fbc8ed000a 0x94c449422f83c6 0x6160c2822e84a7 0x2282160c0071201)) (q (w 0x3b4416d42998532 0x366c6fb89830492 0x8bc0c2835302ea 0x1c4054418583c6) (w 0x42c430d8ab11916 0x225a038c85f057e 0x4764038889d0052 0xe240bb81731142))) (q (q (w 0x1f3c3ea87d30f16 0x217c15f90b10f06 0x1c60f688951d9a 0x5720bbc6671a45) (w 0x1bc40c8415d80e2 0x2284014889d0c36 0x1c44598f5102ba 0x340c288950e46)) (q (w 0x11ec216830a80e3 0x225c75685a7236e 0x3cd400688b302ba 0x7b40c280710e46) (w 0x92411582da80e3 0x366c6fb898301ca 0x614038835302ea 0x37a4155809c80e3)))) (q (q (q (w 0x32ac2e3822b124e 0x17ac49e415d8e46 0xafc4d890c90102 0x5740898a6503a6) (w 0x6462d491788103 0x1c942c38e1d0299 0xb820e9c5c10a12 0x17bc0ad8e4b1cfe)) (q (w 0x94a0adc6a91ea2 0x2060c280710102 0xb7a0f1c1911f31 0x366c6fb898301ca) (w 0x574040835302ea 0xd2038c18500e2 0x1a4391803584fe 0x227c13588948103))) (q (q (w 0x49c401a40e5801a 0x3cba01ac0690e46 0x40346c48b510586 0xd4072889705d6) (w 0x1c8c09b813d0066 0x280a01ac00d03da 0x15fc4b880a50346 0x27cc407881308b6)) (q (w 0x1f0c0ec871102fa 0x5c40b87970f62 0x86c00180010026 0x2ac43ea87d30f9e) (w 0xafc4b9827f0102 0x2967a880690e46 0xd40f6851f03e6 0x3b7444c40e580e2))))))) (q (q (q (q (q (q (w 0x122c44a889f113a 0x29455885271d2e 0xafc4988081015e 0x29636b81ed0e8a) (w 0x1b9405b90b908f5 0x95467c85cf12da 0x1ab471a817d12e2 0x1f2c41a87af088e)) (q (w 0x1e6c3d0879d0f6e 0x223c8068139023a 0x1a439180030002 0x1b4c08240af9ea2) (w 0x256404e848b048a 0x6e42d5897d12e2 0x3d4403487450b46 0x1b5c44f81ed223e))) (q (q (w 0x149c34583c6820b 0x447c0828a03145a 0x3940528897015e 0x3403881ed00d2) (w 0x12744b840a5806a 0x3a5c4b680b70936 0x5f4148827b068a 0x205c3d887d70e22)) (q (w 0xc009801710a6 0x1f4c3e787830436 0x9fc0408ab10faa 0x1c8c15f893112e6) (w 0xe0f68f5100d2 0x13c444982b1008d 0x19bc001825f04de 0xd405288a1113e)))) (q (q (q (w 0xe006807103da 0x226200bc2a511d5 0x258c2004035813e 0x26c440482f70cae) (w 0x42c429887bf0002 0x4bc0d44047857e 0x202c17187b70f42 0x3e74200870d100a)) (q (w 0x5c404e896312f6 0x1a246a88069008e 0x11e0f686a5250e 0x5e44d809f002d) (w 0x224c158876f0769 0x472c0b783691136 0xd242d185ab0712 0x42c449883450f9e))) (q (q (w 0x5c7a88069057e 0x20602388a11132 0x183c3b783fd1191 0xc34278856319ee) (w 0xbac0b7889b112a 0x25c412785bf156a 0x20402f86b312fa 0x22640348f51002e)) (q (w 0xc0f680471142 0x942001c071001a 0x19cc448889d0b6e 0x28aa00bced1113e) (w 0x2cc09c8111021a 0x1f5c374828f00ba 0x1f4c3e7878309fa 0x2a4474c87c71d1e))))) (q (q (q (q (w 0x3d44034868914da 0x5c44b40478e46 0x3d447688259008e 0x226c08b809500d2) (w 0x1e8c15188a2802f 0x254160825f1126 0x3b4400b804784de 0x236c11088ca802f)) (q (w 0x206110889080bb 0x2be44d80a59126 0x1c400680171da2 0x26c414540178006) (w 0x1934742885f06ea 0x1c8c15f8eab0226 0x1c344d88e248167 0x1f540b88f9d0a8a))) (q (q (w 0x204422e8f510f72 0x2a0c9438f830d12 0x354487b86a515be 0x2bc05983fb0e46) (w 0x9b402340af8166 0x1744774047815e 0xc0238016815f 0x2332001c071001a)) (q (w 0x237200bc8cf01d6 0x5c11088df01d6 0x11e0c482a2802f 0x100a059c22111b2) (w 0x142485685470222 0x59205bc45b0b96 0x209c05b85ad1f9e 0xc5c541868b1012)))) (q (q (q (w 0x14e44a68ba51e1e 0x2272072c3530e46 0x1a1c344819502ee 0xb041a9852d05ca) (w 0x3960728895012a 0x4162db8d531139 0xd4c296899f00e9 0x1d669c80e512c2)) (q (w 0x202c41480b70b59 0x2544cf80690faa 0x253478784730a72 0xa6445140b786a6) (w 0x39644885b7113e 0x3c4508b07113d 0x39408080ef010a 0xb0476888950ad2))) (q (q (w 0x1d405b889b012a 0x2de00680710006 0x26642e583ff107d 0x1a41728ca7034a) (w 0x11cc1fd856f133e 0x1d41a9894d1e1e 0xa54592899281cb 0xa7c2b485b71146)) (q (w 0x1ccc2cd41019142 0x151c2328b210b7e 0x14bc1f6840d0426 0x48c6c8845303c2) (w 0xc342788085001e 0x15a48d288a101de 0x65444a81011122 0xb84172859d0e1e)))))) (q (q (q (q (q (w 0x2541608d391472 0x2dc072889b06a6 0x34001807100ea 0x2de01a889480eb) (w 0x592072c0eb1131 0x2cec172862b0a72 0xd4c7e780690a5a 0xc0068075016e)) (q (w 0x1d40f680711136 0x1c600388a28007 0x1d600680e51129 0x13647ed828908f1) (w 0x267c1728539033e 0xd4c51c85ab00d2 0xaa2072c897016f 0x3405240eb881e))) (q (q (w 0x3e0c7ea8754814b 0x1c8c3528adf00be 0x227a02fcf5100d2 0x158c3a2889d01d6) (w 0x447c02f88910dae 0x39444c85e7014a 0x17e0018075112e 0x25cc05481f91e4d)) (q (w 0x17c808827f014b 0x17e001872300d2 0x20c467c86ab0b9d 0x1ff43e9892712fa) (w 0x25c47c187548153 0x2a413b86ad08f2 0x3d440348723015e 0x40447b880a48153)))) (q (q (q (w 0x2dc05480a580d2 0x179c03a805f11d6 0x7d202fc003001a 0x42d47de88bb0efe) (w 0x2c2c44e819f00e6 0x51445080291136 0x5c441540759ea2 0x4dc20082c301aa)) (q (w 0x312c2f688071456 0x15c4b88f830b86 0x92c35691bf00c2 0x3d4403482a70ffa) (w 0x15e39181b7238e 0x2940a280751136 0x1f9c4dd8adc80eb 0x8c3fe8f35188a))) (q (q (w 0x67c03981611e62 0x1a410840a98e46 0x8ac05488970b4e 0x1d444d822b00ae) (w 0x29402f800d0006 0x15e00688950006 0x8c12c86911979 0x1cc0b088331e62)) (q (w 0xad2011c19f138a 0x884471405f86a6 0x1ce450802911a6 0x11cc034c06909b1) (w 0xd4c4a68c9d0a72 0x8e391802300e6 0x3b643c2806100f9 0x1f543e78d51102e))))) (q (q (q (q (w 0x17c7a8809d0fa6 0x1ce3918a831f42 0x17340338f8309a5 0x146c04c86ad237e) (w 0x3d4402f825900e6 0x471c3918a831f42 0x8e0f385e70046 0x1ce2e68cdd1f6d)) (q (w 0x15c44a80232111 0x3aba011c00d0006 0x32ac16580a5013a 0xc02b80231136) (w 0x2a0a02bc1ed0047 0x224a03ad0590e12 0x25416082630166 0x2764e290b506ae))) (q (q (w 0x27444e80291141 0x15c44a80950582 0x27600680030046 0x42418483a9064d) (w 0x482c30b85bf0a92 0x224432183531e86 0x140438c805103ce 0x16dc67390a30e3a)) (q (w 0x22741eb8a8709ca 0xb040018569238e 0x2740118057012a 0x2432028c00d112a) (w 0x7200fc353003e 0xa4488892302ea 0xc1ca89c5003e 0x224c00ec05100ae)))) (q (q (q (w 0x226c585885c803f 0x7c3b58b6f1a7e 0x42d41a4835704c6 0x15c01180031146) (w 0x227400e88a100a2 0x46a200ec8a10052 0x7444a401f800e 0x8c02b801f001a)) (q (w 0xc1ca8326803b 0x29cc0ad824c813b 0x424c44f918500ea 0x226c44e82e5032a) (w 0x14400f801d238e 0x29600180570046 0x1e9439e81d314a9 0x11143ea821b0322))) (q (q (w 0x36c03a87090e1a 0x2cf480482028153 0x3e8409c810d1456 0x11745a28fac815f) (w 0x54428580d68167 0x3a6c05987a90f0e 0xb8c05781fd026a 0x2a606d80a920ea)) (q (w 0x1f6102807d2011 0x1f403081351cb1 0x3e847de82e30e1e 0x654849889e80fb) (w 0x1d47d080a900fa 0x98c1a7889d230a 0x27444d80a500ea 0x7c00e800d238e)))))))) (q (q (q (q (q (w 0xc02b802300a2 0xe43a800d112a 0x23c0bc84bf2135 0x31242f985f112e2) (w 0x363c187ab0fa6 0x3b74347851922ad 0x307c770401d8ac6 0xa00fcf951c06)) (q (w 0x30e468840239f46 0x15e0c781dc80a3 0x1f64b1896d085d 0x14626f85dd00a1) (w 0xa011c0231121 0x144211408f85e6 0x34e401140518ed2 0x2762b08a7e8047))) (q (q (w 0xc4c580231125 0x11342518e6a8047 0x103c5e883d91d52 0x15842b38036814b) (w 0x179407b91ec8153 0x144469380050006 0x2be0018e8d024e 0x43a059d13310b9)) (q (w 0x149444b40af815e 0x14048b48391076e 0x146168411016f 0x9d206ac003024e) (w 0x44cc73180d786a2 0x36e011908d10ba 0x36c058c0b11b45 0x3c041814902de)))) (q (q (q (w 0x2ff42bd859522fe 0x330469385bf0bca 0x3540018127000a 0x227206dc10f015e) (w 0xdb421f80d716d2 0x31c69791331142 0x225c44f885d16da 0x5bc0588023211a)) (q (w 0x1464921800f0292 0x35406d85010a2e 0x2bc0878003024e 0x3c05b85568163) (w 0xc07480f312ee 0xc09380b1000a 0x19a2058c0af021e 0x47dc44e8289219e))) (q (q (w 0x6fc8b489bf1142 0x103c09380050046 0x2c400186030e32 0x2bc01b8893021e) (w 0x9cc88c40af9136 0x2bc01f40b18046 0x2bc0548002815f 0x16dc67440a99136)) (q (w 0x1cd408383ae815f 0x39c01180030ee6 0x185c6bd82d50a32 0x28ec27285b9001e) (w 0x4844002821500f2 0x49c0c185650292 0x2de054810f0006 0x225444b811f05a5))))) (q (q (w 0x1e0c42082e5033e 0x8c4cf8ff10162 0x2a405780b706a6 0x3fc402f40a9807e) (w 0x3cc00780310046 0x7b400180a901d2 0x2c3a02fc8930a7a 0x128c8b440838106)) (q (w 0x1403c867708a6 0x159c20881250ab2 0x3e5444840a98006 0x104409285590b7e) (w 0x228401180030ace 0x2a444f853d03da 0x153 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1245237),(2,2089175),(3,2089172),(6,1416249782725830790967569245306764332907053080),(8,1416249783556780859729228779376367945950502936),(10,69219120722232883017269396),(11,557133770333314787083849039926),(13,8412152194057900466201),(14,76775645023141756283838665),(15,4381532826993217757468535107788841),(16,3579060199205053472785),(17,434216),(18,6936718953624573739141),(20,132506520821961),(21,68010194880095855645499537),(22,127008962437172),(23,172882053798812941124602058176411208106028),(26,123708547711060),(27,968390481539768373),(28,2271884917553909947316785295753257),(31,1761406),(32,21103969164385073115175331396954947616),(35,1148541614333436097),(36,2555863415036764275117115752939561),(37,2555863417153712634025971930202153),(40,9408924972660920459489),(41,4685936913317500477484),(43,8892344071655957995673),(44,436891499952128060),(45,2271899769509355743586738420170793),(46,8301935614672255844406),(47,14429978677),(49,3800344566896238387241),(52,4132521074259480977454),(55,653661659850430338636724617220),(56,1736830),(57,69826572378191),(58,62125964107817),(59,4169319985165457760281),(61,110510113611816),(62,69824290562116),(63,80274080735272),(64,1013416026547224630),(65,8523364146484884873350),(66,110510717607976),(67,279805582297411218033504231448),(68,4169401057655331823641),(69,131957301747901),(70,21103786597936515176720419271572004888),(71,12281446453),(72,105561572687936),(73,100609676443681),(74,712789),(76,4686022496002326732808),(78,999917329071677590),(79,123709488177236),(80,6751837129488111837209),(81,279805582297411212535476330521),(82,42207674657451950027732688036114268293),(83,2555863408689903699620115358515241),(84,569521637339557593428746362933),(85,10268180532),(86,8449577176790337634356),(89,648571677017866281),(92,237713202851774116047855476780),(93,1753300),(94,314470623480482492245755732009),(95,68010268689595097966780576),(96,38083524748825525051768854),(97,824220858578214953),(98,53331213099025),(100,33854018585804027250221100),(102,311995045596486653606399123481),(104,572013784035090505),(108,123155503390753),(110,1062976521021718568),(111,631422266339602931684231151657),(112,67077122334797),(113,1008911875889078336),(118,1947334176547951975436590399242286),(120,572017632325853206),(122,10268876852),(124,1017933926738911284),(125,8449581681490282094725),(126,8301994212603360124980),(127,26391030841349),(128,8301994210400779878512),(129,132506520821832),(130,1013427027636813924),(135,12886392885),(140,76775645027646455489609894),(148,633893310382394411646989115425),(149,5608319145300522631185),(150,1080980466318450781),(160,1008912430208385040),(161,4021678473083544305710),(165,72846340961481333920702609),(167,3557138473),(169,534838459649448171789720297510),(171,15100813328),(175,6752017273473877803049),(180,9371972910223506972713),(181,4685887361076544569390),(187,8707894644217054789672),(189,237704134838071717271615766544),(197,1085491219684401305),(200,224306882388046),(201,47832446869511),(214,12281446440),(215,1085494519158644776),(216,2576145824943459151767802097344553),(217,596759038729724023150413791284),(218,1040457422299242536),(219,572024230469443663),(221,125908377215129),(222,125905155432500),(224,1026915284114505769),(227,4685968447310448222249),(228,572013783833501737),(231,33853612734920256263692329),(232,158475065629483205501621837831),(234,495452588758982663),(235,391843406902665221),(237,4685977453959947206716),(239,1085494518957334568),(241,15052980061144839979040),(242,127004801294376),(245,596757225156504618829234716804),(246,1032278),(247,819750800901324841),(248,100064014549046),(251,109959619199048),(259,34155954861285006193008665),(260,126452293746774),(261,572010484225024017),(262,314473645795076574162090172470),(263,302091223198345189334385762348),(265,8560081975006121230376),(267,70126220946839223790018693),(268,4381396661448205249019374645616678),(269,220455974060076),(276,532377689667644336195435233305),(280,8188035117),(281,1148550411231813822),(282,72846304000437543226646726),(284,38387527302857481381142553),(286,572013780679335944),(287,4169356017261548478489),(288,2576168106353267232478300077391904),(289,8449622218285310992597),(291,125352782102614),(297,4295409704),(302,7047444454062500708488),(304,6383294108466945335348),(307,59544245623418510056718409),(321,1044961018638082147),(326,8523427136951720247336),(329,123153758814294),(331,7969961822624330858628),(333,119989097609474187471429636),(334,302091223198313650391756423212),(335,1013427027905683604),(336,132503634845841),(339,4685981954810594148396),(342,9445881507354093748240),(343,38387195238940656766492694),(344,132504104607784),(345,9372031474061093404744),(347,8117414167029421744180),(348,311994743623349229471658328089),(349,8412688192242478899252),(352,14228111444),(356,7859236316688711581841),(358,12282388532),(359,12550823988),(360,959370085729984564),(363,1085494519158907076),(364,55829847693030856421724327859720822817),(366,4649007395824112091212),(371,12013838388),(372,12684927028),(374,846774597487591476),(384,508960090314432585),(385,2089046),(386,30240126902313),(387,802215371812528599043928588361),(390,132506789158952),(394,123709488275508),(396,12953264180),(397,10268082216),(398,77077913371533558714646569),(399,117659958190103),(402,105565331324969),(404,1819557058157355049),(406,33539064520726),(407,5704917069),(409,418877101442629640),(413,544753163966507772853707997237),(416,118211794960436),(417,968391031027605556),(435,8214690355568160367837084209479712),(449,1819489987813892140),(450,123709353959571),(456,7933032307332046069895),(482,34155881029265016687542316),(485,11953868503918762827785),(489,65289927034751441219412030),(495,1013427027905290373),(509,69825901289551),(514,59380406452284),(515,414377898183827461),(524,4685932415214894374937),(526,67074571878445),(536,6612318096553315727870111797805062),(541,72846304058972241673969799),(549,574473397201542205999301558324),(554,382833457862197267),(558,224306412503116),(572,69826572312624),(587,3209981195945112838162),(601,8523364150336397279385),(619,1148550411634647206),(626,123709689569481),(627,4685981962510329921594),(638,6778658893),(639,55529028624425),(641,4685909891720541642777),(647,77078245412924138787963070),(677,47834259382294),(695,69825901109295),(697,12952436776),(698,1085494519158923462),(709,70126220951342271513641092),(710,463926289104052231),(711,121508518387858),(712,70126147164364874680680500),(713,3489988632),(715,38387527302854182846308396),(719,1837521980522930254),(745,56631425687559),(747,77380661308244186030014624),(753,972895730300821651),(765,62128917159968),(766,8892371100951109099721),(770,132506789388328),(773,1013427024415604872),(792,454917444138770437),(793,55529901105197),(795,8560320664683168890965),(805,77077913330979720786182196),(812,128108608659496),(813,3394583760066339667993),(819,128108474212392),(823,132506789404712),(825,128108608430120),(828,1080992019110232105),(829,1080992019110461481),(830,572019282465710135),(831,1416249785051858071799064684793700401908359192),(833,8560320698773867495464),(846,1031386441974095889),(869,7951016559375078141905445860212782),(918,33853944789827131569438764),(938,3542202751401538994252),(940,1148550411634614491),(943,7084238830028674629696),(956,213856219611140),(957,4827785482278566801817606686490711),(958,216055242866692),(960,77078282337941882249027756),(961,213858904293420),(962,222652312633348),(963,224851335888900),(964,72846562295392469364818062),(967,88859848194340627136561192),(968,3350793),(969,454889953395154949),(970,12282175540),(976,3350807),(977,12953329760),(979,38387564164811084083363872),(984,3318049),(985,3350817),(988,3252517),(993,3252519),(995,572024230469533743),(996,3350823),(997,216057927548972),(998,14646976032994075500562),(999,217707194990636),(1001,222105241501740),(1002,224854020571180),(1008,216060075294796),(1011,59380540940324),(1013,108312969494662),(1014,33854018585804027250196524),(1019,69218825511269061469970484),(1023,3252549),(1024,3318085),(1027,3252551),(1030,222657145061452),(1032,217709342736460),(1033,14757823148216879308818),(1034,218259904036963),(1035,224307217989731),(1038,3318097),(1039,216060880781411),(1040,222108194734179),(1046,38084963779533401053650969),(1049,59380406329385),(1053,1148541615004664012),(1054,8892371098750474723463),(1057,2213848004917117394950),(1066,932347388990988431),(1068,117108257235078),(1072,2576145823130181102813050780991534),(1080,6376087612),(1081,1480759518735630159382039777918980),(1083,633902377325933420680554405929),(1109,8892362092100639424552),(1112,4685936913316292403225),(1116,4685936913317500477465),(1119,117661972824128),(1120,247725470450524196),(1122,28110661603849168092512300),(1123,9371617095063800545304),(1171,8523595838),(1172,70126147164364328548991125),(1176,4026982453),(1179,463922444504735766),(1182,47832447057945),(1186,572017630178107414),(1187,51682885394454),(1190,8523579452),(1192,968391031362986036),(1193,35187862077464),(1195,1013430326977044532),(1196,3542202753600629358668),(1197,106113677860960),(1198,314473646348316744244521140240),(1199,977365238222061640),(1200,572019281995948097),(1201,8523472967),(1207,69823436044574059461533828),(1208,8523726942),(1212,56629546967087),(1214,8523726910),(1215,38387490413872933992087596),(1216,8006706667240404090934),(1218,38387527302859678928003094),(1222,508942495712141344),(1227,12281348136),(1228,3320765255823988736044),(1230,990910129816936500),(1231,4362559541),(1235,15089679859869974413318),(1243,56631627382820),(1245,69825498669118),(1247,628946084029577262529404018841),(1250,55529699713065),(1251,118207768879236),(1252,100615582834820),(1253,972894631259349140),(1254,65289410570967669760229521),(1256,571992890495352870),(1262,33854018585810625662386222),(1263,70126147164355522254413862),(1264,4685909891719199383577),(1265,900803498021822473),(1268,8855482116403384385732),(1270,53881573171255),(1271,7969952787934600798268),(1272,572010484829143110),(1273,34088551882790),(1280,12483657775),(1281,8523710556),(1283,6644473924),(1285,9445602264932790042685),(1286,1080989267109191734),(1293,4685909891719534927897),(1294,67077793128493),(1295,572019279445590071),(1298,454914145604223049),(1299,972894631259349145),(1301,218254266122244),(1303,9445602263833211363488),(1305,1080989268317151304),(1306,3579060193706555678737),(1307,328801260268757017),(1309,7969898751338826875013),(1310,10133700633),(1311,8412616117598292582454),(1312,8187912261),(1314,9445818460806795624557),(1316,4169401049959085973529),(1317,508963389318815791),(1319,508960089106333764),(1320,3800358077694784905233),(1322,4169455102501000265774),(1324,12685000756),(1329,314473646348514927369418973228),(1330,30240126844950),(1332,8560320698775009263749),(1333,391851654649405462),(1334,69826572492892),(1338,8892267487368991350926),(1340,954863183070994486),(1342,936832844864536709),(1346,4649007398023202455628),(1347,1031448024424554697),(1348,15301746797),(1351,972895731307806868),(1356,328789163828887577),(1358,125905154768936),(1360,8523364153085175996551),(1363,77077544414117043620905126),(1364,8523409190731657134287),(1366,972895730301067411),(1372,38387490413869084560539692),(1373,3800452665382795665449),(1374,38387195238940656766623769),(1377,77380661380305078804144288),(1380,67077793423420),(1381,589329282504212405109125357576),(1385,56630687752199),(1386,97926681156481205154676740),(1388,463918595878494230),(1391,69826572509278),(1394,2474731300440585523099456342704172),(1398,508966136420106257),(1400,495452589698654246),(1402,990910129817288756),(1403,117659959222405),(1404,1824008432324231172),(1406,1080943079768596521),(1413,53329065615377),(1423,250093509938992619872183500836),(1424,132503634845736),(1425,12952436760),(1426,9408924968811891458255),(1427,508929300297359377),(1429,544757998046121431976292982854),(1431,4169401060404647960601),(1432,27203930345656096844718084),(1434,3136320334185749331972),(1435,508960089106317320),(1439,53332622876704),(1440,1787959290313760772),(1441,4685981958111746252841),(1443,283757015711555592),(1445,534855081420025466296696496169),(1449,4648863265240792809516),(1451,508942496047636512),(1452,21103462054624055964331078158848983064),(1454,59929558425677),(1455,414377900197355526),(1456,9408924972110828871846),(1459,34088551653395),(1462,572010485097603104),(1465,3800421132488084480022),(1468,122604070322238),(1470,463924642386993193),(1471,990910679573217332),(1474,69822679752751),(1475,15089684372816524361732),(1476,1085497268072390852),(1478,391843407506776071),(1481,69823350923296),(1482,12953329680),(1484,9408924972660919164967),(1485,328785314934104086),(1486,40134926139417),(1488,62129185767492),(1490,69826572492860),(1491,2361457992901419450412),(1500,14905216937577322717223),(1503,33853243727977340482420752),(1506,564567156693471051244406833204),(1507,125908376821832),(1508,67076987822125),(1509,279807697290302658488111005712),(1511,2576143337577404545406726624821264),(1515,22542136057861),(1517,7969952790683379867708),(1518,4685936903971114770473),(1520,544757998046270050763929100358),(1521,574472188349523076264823423111),(1522,69826370822199),(1524,59380540940356),(1528,55531578957860),(1529,6778691661),(1530,6174548027),(1531,55531042086985),(1533,2988701341749629755430),(1534,69825297129531),(1537,77077913371533560258298049),(1539,628941248031092350388593606804),(1541,220698924347031577),(1545,572024229395554336),(1546,8449577176787116400692),(1547,69825297080375),(1550,33551454891329966674599942),(1551,972895723387936791),(1553,572024229395554366),(1556,124801348304932),(1557,572013232131637303),(1559,1842020079102066713),(1562,52232909922372),(1565,3800358072196287201305),(1569,68916741670855888258367620),(1570,463926291520200745),(1572,1824027674583752780),(1573,1783495277937418316),(1575,62129185620016),(1576,77078245336349749439611014),(1581,631422266376505425373113540633),(1582,7248552027),(1583,35737148137504),(1584,574473094970082794893887996036),(1587,33854018585813373099032620),(1588,463901001410486308),(1589,549501282114150470),(1590,4685981958109330333718),(1592,69825767161901),(1594,8523395679932774531204),(1595,21103969164386584899639153138088656940),(1597,14631403599),(1599,463926291318824992),(1601,9408911456361258533036),(1605,463924641380319239),(1611,4685905391419516428350),(1612,55531511914501),(1619,33853944789819433645621292),(1621,69825498636335),(1622,9445746393866841956512),(1623,33853944789828779494457388),(1625,9408911450314413629510),(1630,38387195256956705952972844),(1634,508960090515644448),(1637,463918595744276548),(1640,12684615772),(1643,508960090515800137),(1644,1085497268072390820),(1645,70126220505428727356121113),(1647,436895898468360217),(1653,508946894630887441),(1660,6376087637),(1669,1837530777152921681),(1673,55530505183240),(1678,66498779337646440899985460),(1680,574468863618817452035002777672),(1683,972895731106570390),(1684,4685909894469454929945),(1687,436884902143926289),(1688,69825297129527),(1690,8449622214436684669076),(1694,328798508603850769),(1695,9445818439365111021713),(1696,572010484829003831),(1697,70126220505415531538866201),(1700,436896997912944672),(1704,69826572509246),(1706,8560320698774203703348),(1709,633902378027459203914215727257),(1710,16108069005),(1712,77380660758732454125559833),(1713,7969714099905612644361),(1715,571992890830938160),(1717,77380144857960215316136109),(1719,571992890495352854),(1723,508967236401635369),(1725,1040449724912705683),(1726,5608247083309310836769),(1727,8892253978219376681096),(1731,70126220906302428560302216),(1738,139653010940109),(1739,37936372719621),(1744,12281446452),(1745,10805780496),(1746,38386715538020300621275180),(1752,65287897906426778783727761),(1753,423386197889835033),(1755,14832804046),(1766,88255274414892394825711620),(1771,1031442526463664276),(1772,1071983720276877513),(1774,4686022496006085025847),(1775,1153061699789250623),(1776,62129655373872),(1779,69826371133527),(1780,67076719624269),(1783,8855482116403384426692),(1785,572019282331312175),(1792,463893304023654407),(1793,463901001746030614),(1795,47833453633555),(1797,2662693),(1799,33539064520742),(1802,495452590638293065),(1803,47832447000584),(1806,51682885181459),(1808,1085491219550249153),(1815,47832447107091),(1816,67075914219597),(1817,13503584176538181550119),(1818,572024230469156911),(1821,423386197419933721),(1824,508960090515742793),(1827,9445818456959444689056),(1830,67076383842349),(1834,1040455223679312073),(1837,38386900045993434027507756),(1839,123709689569425),(1847,62127776047145),(1848,8892402627796626940069),(1850,508967237542551600),(1852,51132995616845),(1853,436896997912944708),(1854,1085494519158989007),(1857,495452587550908438),(1863,3542193746401240399948),(1864,2576145821316423411486934679609385),(1868,572024230469533775),(1869,53332421566486),(1879,69825498636350),(1884,1071984270166999175),(1885,391853303446970393),(1886,314470926154717812563137478702),(1887,3800484190580187258921),(1888,508960090381541455),(1889,463904850171043881),(1890,463901001410486280),(1892,508929300431577105),(1893,4685972942113311342617),(1895,28715419661567709145317420),(1900,549493036447866899),(1903,51682885427219),(1904,495452588557656105),(1907,391851654649405465),(1908,4685936913316963606569),(1914,25993934493259411985842180),(1915,436884902143983641),(1918,7248502869),(1920,463904850170945558),(1921,328789163828871193),(1927,8523710524),(1929,572019281995767863),(1930,8302034751048126169233),(1941,53332421566544),(1942,55531847458889),(1944,3959857188),(1945,14647174208971610841094),(1946,572024229798355023),(1948,508960089106128937),(1949,6107603012),(1950,55531444805705),(1952,35738289135648),(1953,15100813376),(1955,463926292795170823),(1956,1787959291387576345),(1960,483381),(1964,67077457748045),(1965,572019280452378672),(1966,360328106927792153),(1970,508942496182009897),(1973,7248535643),(1976,571987392802971689),(1980,62126769553453),(1983,463909248687333417),(1984,30829748429675369062522886),(1985,67077793497165),(1988,382846105198592005),(1989,1819524072808636460),(1993,67627347927078),(1994,4685981958111276490793),(1998,56631426015279),(2003,4649065948117497135180),(2008,110621361578704934185320486),(2011,69824827506767),(2013,29017540436006924584230928),(2020,4095641094161963606038),(2027,8855504629451168415892),(2029,3431477246563149266988),(2030,21103786568223535939442643953273323524),(2031,9408924972109151125670),(2032,123705863905296),(2034,2271877491727505767392287643779116),(2035,7248289851),(2042,1085494519158644788),(2045,9445746396066402181280),(2046,314455812589526081664652034054),(2048,508966136890007593),(2049,1148550411634647238),(2050,77380144799408472895103136),(2051,807160482324201356930176049158),(2060,9445881521099398504638),(2062,2555863417153749640113457493278761),(2070,132506252427473),(2073,436891499952111624),(2076,1085494517682479270),(2081,100061396803607),(2084,38386715538020300755558444),(2085,391835709717291015),(2088,8117526774614708133940),(2094,70126147164345635039248436),(2100,508962287793905705),(2101,70125556787483129102409863),(2102,314470926228392185669124931588),(2104,2069028632356399463574783756935207),(2105,38085258954455229361668140),(2107,8523368657784918974599),(2109,2287643987311497232388),(2110,8228238769199743402124),(2116,1736791),(2118,571992889958408224),(2121,1040457422299799716),(2122,62127776047141),(2126,1031444175731146949),(2128,30226466282644251840389124),(2133,571996308270952321763145040020),(2134,69825095983126),(2138,55529364168745),(2139,454896551404675113),(2141,125348016988201),(2144,105565935550637),(2154,88859811120687052333850660),(2158,117108257234996),(2160,508963389520404559),(2162,110621398517234025747955790),(2167,274853519207739438184538759212),(2169,117112150016204),(2174,2028481149447986733830678185058374),(2176,77380660758732454326886425),(2177,436896996973273113),(2179,59380405968901),(2182,7010587004608040738951),(2184,4058747614811174461495),(2186,549501282114150408),(2187,70126220505415531740192793),(2199,67076719550524),(2204,12953509940),(2211,62129789771824),(2212,3136315830584914329644),(2224,72846304000439192561197189),(2228,76775054659769705311027350),(2231,224854490456110),(2232,110511187370000),(2233,1148550411634647175),(2241,117661972742198),(2246,572013783632502857),(2248,463926289976598566),(2255,508967237810921513),(2256,58033752512737373753475097),(2258,123709353959557),(2260,139652204838999),(2262,38386973868998526354579500),(2263,62128111853641),(2265,139652339761278),(2268,123709353918617),(2271,572024230469304367),(2272,15905841244),(2274,596759038582136548216446255279),(2275,62129185398825),(2276,7859258839083149664308),(2277,4685905389770248912958),(2283,67625804152854),(2285,2576135916889377861236767328682028),(2290,53331481927712),(2293,7637744768020833730696),(2294,120411020501140),(2296,508942496181952553),(2302,9445818456958974992544),(2307,4648863265240792793127),(2308,1031448024021803156),(2309,8302034749398523125920),(2310,38083524775852071021019158),(2312,1013430327178879126),(2318,53332018831392),(2325,4685756755037546512428),(2326,69824290562056),(2327,1787969185918369801),(2328,999917329072046233),(2329,77077913371533560258347208),(2332,123709555384467),(2333,572024230267854903),(2336,62129320009796),(2338,12953559092),(2341,572010485164662857),(2347,4685909895569301995545),(2349,72846082639509208333557920),(2358,116561655931021),(2363,14295408692),(2371,69826572566636),(2373,102815344263220),(2377,7933005263191407755399),(2378,2576135918400793430707230954848280),(2382,216195324518277127),(2389,1416249785051858071799064795492179242675150872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c1b48a0b1085 0x113437a86f7124e 0x4a4c07b8c6107d6 0xc4004805f0302) (w 0x15642df8d9500f2 0xc2b38411024a 0x72405480050046 0x4942ac85bf0046)) (q (w 0xc600185670822 0xc412384ff03e1 0x227c05480230a7a 0x31147ca88d28063) (w 0xedc0b4889f0046 0xc4450867b08a2 0x10442ac85bf0152 0xc2b3812500f2))) (q (q (w 0x32018c023000a 0x1d2c2cf85f1065e 0x1c14770814d1e6a 0x225c645803b0f4a) (w 0x65c7fe821b0faa 0x734761820106ea 0xc09982bf1c06 0x8f436b805f072a)) (q (w 0x3a46b1400d8046 0x28ec00780cf001a 0x6044488e030212 0x6ec011856700be) (w 0x42ec011400d8006 0x8a006c00d1122 0x224400fc6a5003e 0xc2b3800d1142)))) (q (q (q (w 0xc444f853d03da 0x37641f5400d9136 0x45a46ca84af0722 0x240928aa118ea) (w 0x30a2004c40f0ace 0x70c44e8665033e 0xedc1ed810914ca 0x19c411a845122d2)) (q (w 0x3c052840f0046 0x159c00480831af6 0x42ea018c003000a 0xc0028567137e) (w 0x3444880310046 0xc02f818b001b 0x159c00f889e8063 0x224400180311142))) (q (q (w 0x3a018c53d03da 0x35ec2b3883d22c2 0x1e672a84e50006 0x12cc1db90691139) (w 0x159c03c88a1137e 0x13940018023000a 0x3600680311caa 0xc018c31300bd)) (q (w 0xde01b800d801a 0x1541db9033194d 0x6440a48a8f1406 0x380c27f87d50212) (w 0x227c07b80d1017a 0x17c0018181112a 0x8c7b88305001a 0x15c44d40558a3e))))) (q (q (q (q (w 0x1b5c02f800300aa 0xdc0c5889a80ab 0x15202bc05f0006 0x7b400180570ac2) (w 0x7c45040558a7a 0x226a00fc055113e 0x7c2b08565006e 0x224429e81ed0006)) (q (w 0x349c603809c803f 0x1584288907710b2 0x22748e3801080ab 0x225402a89c701f6) (w 0xe5400280230266 0x1584323800d00be 0x14f40f685e70006 0x460118305003e))) (q (q (w 0x227492d91c71141 0x226c908824308ca 0x8c693809d12b6 0x1444001856100be) (w 0x1dbc45040578022 0x227423291c71ff6 0x63c55480fb07be 0x15c090889b001e)) (q (w 0x144483b802300be 0x440018561003e 0x228201bc0370023 0xdc44d805f0316) (w 0x4444b40378006 0x4cc04688948023 0x191c006853d0006 0x8c0088037003e)))) (q (q (q (w 0xc4448853d03da 0x3504449400d8006 0xec4d381908023 0xb0c4a389f11f6e) (w 0x1684273805b0e1e 0x25347878de906da 0x1c8c7578de70b8e 0x8c00181331956)) (q (w 0x42d4011401f86a6 0xde00688988063 0x3dc42e38edf092d 0x2f1c001403b8046) (w 0x227a02dc89d00af 0x17e451889516c2 0x1e601184ff00b5 0xafc9068115092d))) (q (q (w 0xec4988023060a 0x47946a481e28077 0x1eac101806b02f2 0x6743c387790492) (w 0x7144608e2f13e6 0x2e3400181330076 0xdc03c8023057e 0x6ec44e403b872a)) (q (w 0x388444a406b912a 0x3b6424b40799142 0x3dc47a887cf102a 0x8c18280530e46) (w 0x1a448ed80ec8107 0x42dc4198f310b2e 0x1e40298083033e 0x226c18282bf0a3e)))))) (q (q (q (q (q (w 0xdc0118f710076 0x1ac02981b080f3 0x8c8e383050a3e 0x14e01b80790006) (w 0x1dbc4518ac31ab5 0x2284001856b031e 0x43c029803b1136 0x1a742db82ac80f3)) (q (w 0xc2b58023113a 0xc03588a30eda 0x8c03c91c700a6 0x2244087803b1136) (w 0xec84480368077 0x14e8f6909c8077 0x2ca015c5b70055 0x1e6011889b06a6))) (q (q (w 0xfd4031805900d1 0x18e011803706a6 0x12a42568a751905 0x135c80184e303d2) (w 0x228c44f86bd2466 0xc0dd817f001a 0x188c02b80631142 0xec177889b003e)) (q (w 0x2272006c079006e 0x361a9800d0062 0x29a018c9c50045 0x7c02d84cb133e) (w 0x1d4018803b05de 0x8c01b889b001a 0xe42ba886e801b 0xa1c1398afd10ce)))) (q (q (q (w 0x8941848369073e 0x182c19d80450086 0x2724007802b0e3a 0x47b41f1909d0a6a) (w 0x60c8dc85b72472 0x8c1ca803b01ee 0x342b58353006e 0x119200fc0030376)) (q (w 0x1da456190050bae 0x271400f889c8057 0x4434305401f8046 0x14d44e4800f0e3a) (w 0x3dc2b583e32472 0x22742db80032372 0xda400689c50076 0xe011801f23e2))) (q (q (w 0xe001808f0075 0x3670a918d1571 0xdc04a8003112d 0x7e1b88b4a8007) (w 0x8e83b8415052d 0x1e6c13e80ff0ef9 0xb14069811b2556 0x1acc4e882ff07f2)) (q (w 0x71c35881cd17ba 0xc07c403186e2 0x22ac84e8223006f 0x187c7fa8e7d03be) (w 0x3f7483640398006 0xbfc355832d007a 0x359c8568ee716ce 0x75c0898371128a))))) (q (q (q (q (w 0x37bc225403b8512 0x187c1eb85690cda 0xc2b9403d8006 0x104403d84508087) (w 0xf5c056855f0cce 0xc4cb40458006 0x16e00180a080af 0x164a031c0030681)) (q (w 0xc18d40698006 0x1e60018b2280eb 0x2a1c2b484e50895 0x1ee00183d70cce) (w 0x249c2df89c70139 0x22641b88003182a 0x258c5f040839126 0x266479c89dc811b))) (q (q (w 0x5ac2ce85a1011a 0x2aec1ba83771bd2 0x35043af8eaf12e2 0x1c8c28f86230b8e) (w 0xbb2046c00321ba 0x27440ff82bd032a 0xd3406487ed038a 0x3ba40ed841d0692)) (q (w 0xc1b8872312fa 0x119424586d7011f 0x15ac86e8d3512ae 0x2954374409d8006) (w 0xe8c6b38129069a 0x16fc2e586ad0512 0x1dcc493897d011e 0x11942458745013a)))) (q (q (q (w 0x15ac86e8d3512ae 0xc1b8808d1136 0x21d403480831126 0x22c320408380f2) (w 0xc54e865901ba 0x1f848b780588117 0xdbc35c884d10a6 0x2bc42e285c11efe)) (q (w 0x2360e68abb07ea 0x1cfc39e916f0321 0x1e0412286fd0d0e 0x128462881ef0e42) (w 0x45cc18e86bd0916 0x3fd4919900309ae 0x227c45180030cd6 0x14f40dd82ef011a))) (q (q (w 0x1cf204ec6d703da 0x1f842d480590286 0x25e438286b9109a 0x17142e08f7f16fa) (w 0x73455d83f515e2 0x18ec17640598006 0x1cfc39e83492392 0x1c843c086fd0d0e)) (q (w 0x12846288cb30c96 0xc7435e83ed0952 0x19ac919900322e6 0x23a402c88e51fea) (w 0x437417786d7013a 0x7b429e81bb0632 0xe0c14d40598006 0x2cdc408880d00ca))))))) (q (q (q (q (q (q (w 0x1674595409d9cf6 0x42842e28ec107de 0x4004345809d1b2e 0xa2426583011cde) (w 0x437428f86231142 0x1d40f68bc700b2 0x2aa02cc0030106 0x16602c80a18006)) (q (w 0x29447f0802b1145 0x227a052c4df0ad6 0x6ec05288a301be 0x15ac69a84650a7a) (w 0x296001895721ba 0x37c3b4887711c9 0xc6405288e90bba 0x34d4232853d0376))) (q (q (w 0xc4ab90dd0ad6 0x217472f8f14814b 0x4240e28152814f 0x3d941d18a6b02f6) (w 0x226c7f082891ef2 0x228434e80a68153 0x34d423288a30bba 0x2944ab90dd0ad6)) (q (w 0x7b402c889b178e 0x166001808300ea 0x20e00181bd14d1 0x290202cc05910e9) (w 0x332c5be90fd0e0a 0x29626583f51576 0x43bc3458801060d 0x39bc6bb90010706)))) (q (q (q (w 0x2ee417d40a786d6 0x3d044ae40ab85fe 0x3bdc0ba841d0416 0x23d2056c72306e2) (w 0x2be0818909008a 0x23bc94381b71d79 0x1a1c94340b18e46 0xdd41bb80b102ee)) (q (w 0x2a746a886a515be 0x10c46d40b18006 0x11447784190167 0x23b43338d20808b) (w 0x2a7431180b1008a 0x1160f68003015e 0x15cc02c80ad1125 0x226c3918f350006))) (q (q (w 0x2be2b988e4815b 0x2b402c80390832 0x10c47340b18006 0x2b402c80b10832) (w 0x243c01c89108163 0x237a01cc0ad0162 0xe448184190ae6 0xe60018059015a)) (q (w 0x107461180411ded 0x106391837102ea 0x2f2a01cc03903d9 0x1a941b88375018a) (w 0x1c8c26591bf1aa2 0x2be00180ae815b 0x1064058c0431125 0xe4022889b015a))))) (q (q (q (q (w 0x99c57a40ad80b2 0x33148f2859d0b42 0x2de0018175165e 0x14ec542848b00a5) (w 0x47942ce85a10aee 0x5d459780b7198a 0xa4c93b80430122 0x1142128039015a)) (q (w 0xe600180590266 0x11608982af0471 0x2c2029c1031141 0x226c02c80392206) (w 0x2b618a88ec8073 0x2de00183151131 0xaf405ed27705d9 0x31e05b8038818b))) (q (q (w 0x29ac17f864f11e5 0x1c8c1b8923b222e 0x1ec47a40cf8226 0xfdc60e40d18206) (w 0x29ac20e82ff058a 0x22e41b8923b1ade 0x227a069c1130e46 0x20b430288a300a2)) (q (w 0x3562f380d101a6 0x35e590843b0445 0x3c06b82cf0179 0xda4787834905a2) (w 0x6d40d78d430d0e 0x2a7445c88e501ba 0x239205ec0030c0a 0x23a402887692202)))) (q (q (q (w 0x181402180d5017a 0x16406388a101a2 0x31438840bd8072 0x45bc10d88171026) (w 0x2d9c71a8349069a 0x287c6988a1d1aa2 0x147c311872306e2 0x3160f68003153a)) (q (w 0xc18a804311bd 0x196447940c5818a 0x44c0698c6d019e 0x3740458fd6818f) (w 0xc93b8a9d0c3e 0x34f42db8157113e 0x31c44a882d0226 0x179c06286d700f6))) (q (q (w 0x33e66d867c818f 0x1a9c05c8e8f0461 0x44448eb8c6b0a12 0xfd449b8b7315b2) (w 0x1fc2b988648173 0x33ac11b81e50426 0xb441db869f0b22 0x374045868308fe)) (q (w 0x1b5c54e861f0cb2 0x2e4057407f8006 0x31c059807f0a3e 0x2f403d80c50226) (w 0xe602c80390bce 0x42345c98c771a61 0x2b4477407b8e46 0xe54192407f8006)))))) (q (q (q (q (q (w 0x164099803905de 0x381c2a590068117 0x201c515850b1c5e 0xec06640ad8226) (w 0x8f41138bce8077 0x1b40e68c3b1d8a 0x2e740b9889f0167 0x382c1e740b980a6)) (q (w 0x3d7400c8a411b9a 0x30ec76280b3016a 0xc391806d039a 0x2cc18a89068167) (w 0x14c5ce80b91136 0x7b400186230a3e 0x2e65ce8052816b 0x59c01b815503d5))) (q (q (w 0x49dc9228db7002a 0x187c33580831fea 0x5bc44980031cfa 0x5605a80b91132) (w 0x2282041c0b31739 0x375c44a4015802a 0x2ce44c800324ee 0x65494382830ca5)) (q (w 0x227c0e68c3b0d4a 0x109436b8679002a 0xe404580150166 0x3ccc62540b580b2) (w 0x253492b816b03a2 0x305c3ea40b98006 0x39bc05c85eb0322 0x48b411484cb1492)))) (q (q (q (w 0x1b439191150132 0x191c00a851100c6 0x22c05980b51132 0x560f680590072) (w 0x18e7478a410665 0x1cb42368a411eb9 0x18c3918a030462 0x14c036922d008a)) (q (w 0x42b4391851f0c46 0x37a483840538226 0x3c450d85c71d96 0x33a059c7230226) (w 0x225205ac8ef0cda 0x227c05a803d807a 0x14c03980b30dae 0x2d64588113215a))) (q (q (w 0x3eec75784cb1d21 0x1b434e813b222a 0x42b40298073016a 0x44c04580390e46) (w 0x38ea029c059002a 0x7347808e831bbe 0x236c601876b11e6 0x188c45080290566)) (q (w 0x14c75d81130a7a 0x16400a80390116 0x28c14080c08053 0x44c0e68e830d52) (w 0x3574241816c80e7 0xf5c336863d13d2 0x28e00192770c3e 0x224c5ca9245112a))))) (q (q (q (q (w 0xe451a8073113e 0xa436b8059002a 0x1ce001808b00a6 0x1840be80ad0f5d) (w 0x2b4c764893d0272 0x243a056c113039a 0x23cc48e88e5008e 0x28c5938140808f)) (q (w 0x23848499245032a 0xf400186d711de 0x1cc36b80ad008e 0x14c02c80150116) (w 0x5475d80390052 0x21e200ac0590072 0x2772014c05700ea 0x6442d087c90f1e))) (q (q (w 0x37a42f98d491956 0xe639185c71bce 0x21d401ec0030f29 0x14e00a8891008f) (w 0x224202cca552001 0x49dc9044073802a 0x331401c408b8006 0x375c48440398b8e)) (q (w 0x17ec8d640a391ea 0x35f46a88adf0186 0x375c481890711be 0x49dc89c802d0116) (w 0x3e0c62440ad8006 0x1a9456f80c31f16 0x23cc03f88db1aa2 0x44e40168723015a)))) (q (q (q (w 0x375c44c40ad8006 0x40c05180ad03ee 0xc93b80570266 0x44e402d88928147) (w 0x1cc00180a300ae 0x2282051c053002a 0x15c05181030112 0x3c3a056c05300e6)) (q (w 0x228205ac94d195e 0x244205cc89f12c2 0x7fa045c8f50116 0xd341768195240e) (w 0xa245ab815f0692 0x2b408180b90116 0xb34016809318be 0x28c00a807300ae))) (q (q (w 0x44e4449800324ee 0x368200ac00300e6 0x5402d802d8006 0x56029807300ae) (w 0x14e00185b716fd 0x4b2039c6371405 0x22e4a68a79143e 0x35ec6aa8009001d)) (q (w 0x2600186770c3e 0x28e33b807303d9 0x2404475803111f9 0x393479a92aa815b) (w 0x2fd439181c70ade 0x1b5c05685a703da 0xd5494a40b9802a 0x23cc6158a032496)))))))) (q (q (q (q (q (q (q (w 0x2b42d380b90412 0x4702056c0150dae 0x1a8c03d81b30bd6 0xdc4698923b083a) (w 0x191c36b80150e46 0x7c44f407b8006 0x46c3d0880a8173 0x192416385d30802)) (q (w 0x2f744e882ff0d62 0xdc40e681c70062 0x654634889e8063 0x188c2d381cf0146) (w 0x179c00488970dae 0x264488015000e 0x1c056807b03d9 0x1a444880150012))) (q (q (w 0x2e2004c8751132 0x540038567137e 0x24034887503da 0x25f45fa84e680f7) (w 0x2262051c5a71406 0x83c47a407b80f6 0xd3415388ff025a 0x1c8c0458c23083a)) (q (w 0x22e00a862306e2 0x39048d7849905b9 0x247c0fb82891cea 0x54003808b1202) (w 0x2b600a88968117 0x24034807b0115 0x1d1c17c40099122 0x28203dc7091f26)))) (q (q (q (w 0x460a004c8750012 0x46a429e80151a82 0x22e0048015000e 0x5429e8319117d) (w 0x22c00488750006 0x1c4f089008013 0x140c46c408b812a 0x22e003808b119a)) (q (w 0x17cc2fb85c90cb5 0x7b405cc1750b4e 0x54004808b015a 0x2f62d380ac8117) (w 0x26ec6118b5d0e59 0x44bc1188a032456 0x2b436b86230e46 0x1c205ec003017a))) (q (q (w 0x224405e8071802a 0x28ac6cb828c817b 0x204447286db0a4e 0x26ec6a8897d03a2) (w 0x1a2c0db922b16ce 0x253450187230d1a 0x179c47480e311ce 0x10c0018015000e)) (q (w 0x2404580bd015a 0x28ac36d8406818b 0x312c5b3897d03a2 0x8c434592572456) (w 0x2284391894d1406 0x2b406285a70006 0x228c004808b017a 0x264488015000e))))) (q (q (q (q (w 0x7a045c3b71e75 0xc6c77488f90aca 0x21fc18c88dd0582 0x2447d8003002a) (w 0xc6c43f40bd802a 0x183a062c003002a 0x23ac4af84f116f2 0x1c8c18c88dd06e2)) (q (w 0x5447d81830582 0x49b44ef40c78006 0x3243f6816d038a 0x12641a4834d06aa) (w 0x10944be81db124e 0x23741608371018e 0x23f4335861f0632 0x2447d818311fe))) (q (q (w 0x31e00180f5002a 0x96c3c485f90e01 0x102c81c81ef04ca 0x32635f84df107a) (w 0x1a1c66c87f71711 0x16c423280c91406 0x23ec063859d0b72 0x23f433582c10012)) (q (w 0x314001801511fe 0x2f600a887f017a 0xbb2062c0032271 0xc93b40c78006) (w 0x33600183588193 0xb32067c003034d 0xc17340d18006 0x35600181aa81a7)))) (q (q (q (w 0x254a06bc00305d1 0xc52c40db8006 0x37e001834281bb 0x2f12071c0030f99) (w 0xc15d40e58006 0x6e001801a81cf 0x2672074c00312a1 0xc68e40eb8006)) (q (w 0x3be0018ba681db 0xc52078c003118d 0xc91540f38006 0x3e6001905081ef) (w 0x495a07dc00320b9 0xc0d940ff8006 0x41e001816a8207 0x3fd207ec00301f9))) (q (q (w 0xc4ab410f8006 0x3d600180f48223 0x491208ac00321b9 0xc94541178006) (w 0x47600186828237 0xc6208fc0031539 0xc13041238006 0x24e0018092824f)) (q (w 0x3f92001c003056d 0x1ac420e80730b56 0x1c8c311897d0d66 0xdc400a80071116) (w 0x1814003888b023e 0x4b605e8075002a 0x1d4096804310f5 0x4be004889a825b)))))) (q (q (q (q (q (w 0x2842b2801f007d 0x50607a8db0826b 0x1ac44e8841d0cfd 0x1c8c1b881c70d66) (w 0x1c04a91b3117e 0x4d400a8123039a 0x4b605e812d025e 0x107438782c515c9)) (q (w 0xdc44e8856f12c6 0x4d639181cd17ba 0xed44f182710405 0x1dbc0c481171a7e) (w 0x4b609688748287 0x51609680751111 0x188c0038135123d 0x222409188e7002a))) (q (q (w 0x4b605e812d028a 0x319a0a2c0371401 0x249c4be834d06aa 0x3d410c414d83b6) (w 0x53413981c50306 0x4bc03a856506e2 0x2f404a81ed025a 0x25444c81231126)) (q (w 0x5144cc40f5817a 0x3bf47f384650b56 0x1a1c34b84991406 0x1a8c081841d1a62) (w 0x187c00a837112fa 0x51673e8723021e 0x198c75c8a2f03dd 0xdc7238464829f)))) (q (q (q (w 0x1b044b882230b7e 0x62408b814f0d46 0x51443d80db0ede 0x25444588811cfa) (w 0x187c087866b00a2 0x4b405e80f5110e 0x148a028c8a1025e 0x3dc05a40bd9cf2)) (q (w 0xb148a440b586ea 0x3ba07ac2f90e1e 0x8041228e0f045a 0x1a1c0e181ef1e1e) (w 0x540818eb90cc6 0x1ca081c66b0c3e 0x2400a8897192e 0x47c29e812d86e2))) (q (q (w 0x48bc7c4414f8c0a 0x1f4c3e783f10f0a 0x53c01f41539fb6 0x51409a889e829f) (w 0x53c00a8623112e 0x5405d403f807e 0x1c3c71887548177 0xfe01f80ba826b)) (q (w 0x307c7bf40b18162 0x73403d875105fe 0x16743d1861680f7 0x13c43b78107028b) (w 0x1ec1bb88930ac6 0x7b42fe889f0ac6 0x14f401f812f0012 0x20c475407b8162))))) (q (q (q (q (w 0x3d2041c0150c46 0x3b1411e8227016a 0x7340368c3b245a 0xbe43588134816b) (w 0x734391897d124e 0x4d41b48142826b 0x73404180b511b6 0xfc09780090c46)) (q (w 0x2c4099807b0a7a 0x22c4ac408380a2 0xdc232846705ae 0x1a8c36089710446) (w 0x1b491680378206 0x236c30f810f1cfa 0x22e29e800911ca 0x72c5af85ab0ea9))) (q (q (w 0x2e1411380f4816b 0x249c05a82030402 0x50a05ac06d245a 0x23cc0368133168e) (w 0x2d647980b506d2 0xda07ac07b1129 0x43c30f853d0012 0x3d4036922d1cfa)) (q (w 0x20c056808b016a 0xfc29e80b100f6 0x7b40048051025e 0xde45080bb0a7a) (w 0x168c4ac89dd12e1 0xdc448403f8b56 0x1c2c05e8958806f 0x3b843298cf90926)))) (q (q (q (w 0x1460e686a51f2a 0x1d44438f1301b5 0x1ab4462407b806e 0x280c7878e99044a) (w 0x1a1c23f869f250e 0x1d431f887f01b6 0x1ec30f8659023a 0xdc36b80150e46)) (q (w 0x3d0c308407b823e 0x1dcc46e80730b3a 0x16fc0218745002a 0xdc36b86a512e2) (w 0x199c096812f0ac6 0x4b4057853d023e 0x1ce333811f0a7a 0x16b2041cf13006d))) (q (q (w 0x3dc083882510e2 0x24943868d0f06 0x1c8c7c1897117ca 0xdc6a883770d4a) (w 0x42c16384548117 0x33e4103815302a2 0x225410d87a503aa 0x25c45f292870d1a)) (q (w 0x22c6a883770d4a 0x1ec03980370106 0x369417c4073913e 0x23742d585a31d32) (w 0x1c8c00a812d1406 0x46415e81c3006e 0x1a7c10e822501f6 0x18fc08e868708fe))))))) (q (q (q (q (q (q (w 0x7432c89290086 0x5408f80730c3e 0x4bc3a280370dae 0x7444a40738a7a) (w 0x1ee25d8f5a803b 0x20e3d8817d1739 0x22e14082770fa5 0x5f438882f50275)) (q (w 0x2cd440887af0e52 0x42540cc84c31456 0x2a640e581c50fa6 0x1b4045807b1e06) (w 0x42c09c407b8106 0x158c65680be815f 0xe543b9801d11e6 0x2c62df80370dae))) (q (q (w 0x40328d970861 0x1c4416380b110e6 0x4004273857b0b0a 0x5bc094880b102e) (w 0x3de41d1834d22de 0x11e435685bf1eca 0x188c4be8773124e 0x4bc29e87450dae)) (q (w 0x37741448371072a 0x19601b872300e6 0x5444b8051113d 0xdc039853d0012) (w 0x20c410807a80a3 0x1d1400e805080f7 0x7601b86d7025e 0x3dac36c86db1595)))) (q (q (q (w 0x25f449391cb0d46 0x80a041c723222a 0x207c045871105e2 0x5f42bf87ad0f62) (w 0xdd43918099020e 0x48b4041837510c2 0x1b45ce8099222a 0x2374091887f0d3a)) (q (w 0x14f400480150c46 0x191c03980650e46 0x7401b80510c3e 0x22e0508874802b) (w 0xdd403680af00f5 0x1a74045806d0106 0x191c30f801d002a 0x14f4004862300a2))) (q (q (w 0x2ec032803700e6 0x15c004c89100e2 0x2e742838ad4802b 0x2200ec78515f2) (w 0x7201bc875007a 0x53200ec0150c46 0x74700929d072e 0x1ee406a87ff0fa6)) (q (w 0x188c14e8bd70f9e 0x42345c98c5f0e46 0x2404980ad006e 0x4a7400e4051802a) (w 0x1ffc06a80510512 0x2f5c3e787d30f72 0xdc62f8b93211a 0x2405680930c46))))) (q (q (q (q (w 0x3144498071002a 0x7c44840098012 0x58a00ac89f1126 0x4fc08d815919a2) (w 0x349c2f187eb004e 0x5483b8023082a 0x45428891ed1b6e 0x167403a856101be)) (q (w 0x5644c887501d6 0x225a00ec6710295 0x1044484015802a 0x5444980090036) (w 0xd9c3e940159136 0x6c02b4023a3ca 0x5401bc009008e 0x3a444a40159136))) (q (q (w 0x1060928121001e 0x22440358b43113d 0x21d403a874500aa 0x10643a8041002a) (w 0x335c1f685bf2461 0x16741db8041149e 0x5443a80eb01be 0x157c1e984188083)) (q (w 0x28f4448889506e2 0x2e4c011405182ea 0x33143d3828504f2 0x1040ba80510996) (w 0x226c44c8897002a 0xdc44d40159126 0x2d645124015802a 0x2fdc39185a71792)))) (q (q (q (w 0x217444f801d112a 0xdc40348d2f0062 0x21d4450889d1122 0x472a00ec0150012) (w 0x226a011cf3d17e6 0x26ec051401d803a 0x224400a801d06e2 0x2e444d401d9136)) (q (w 0x764498015003a 0x2cfa018c0091139 0x3cb45df40378126 0x337c90e820b14da) (w 0xdc2e4889d0b4e 0x11c004809316da 0x224c44d801d002a 0x7602180159132))) (q (q (w 0x7400a801b00f1 0x224200ac89b0012 0x27b4066401d818a 0x30d45a086250fd2) (w 0x249c8e5907b0b0a 0x326439e823101ee 0xde5f98723129a 0x19c76480af170d)) (q (w 0x20443d98f4902fa 0x281c318404188ba 0x4400a40518792 0x207416c85f28023) (w 0x37a47c5897f001a 0x25c41b686b118e2 0x1c8c2e3861b124e 0xa60088028801b)))))) (q (q (q (q (q (w 0xe410585a1177d 0x37a46098d290bea 0x1c8c00a85c702ea 0xa601480111126) (w 0x47b45138c7b14c5 0x21e44c0800d1792 0x147c39185c711a6 0x2421280c91a82)) (q (w 0x32ac62f82408073 0x1562e387231bd2 0x2f2401780391195 0xe644698f0f001a) (w 0x2ff46f480550126 0x171c6a08cab124e 0x360048723002a 0x21ec008803d1191))) (q (q (w 0x52006c029001a 0x224c0ba802f80aa 0x460a006c029001a 0x14f46a0802f0126) (w 0x14f400688bf002a 0x1e4006c029002a 0x3400e8015008a 0x2e9462e820c801b)) (q (w 0x1a2439185c71d32 0x540088031003b 0xf44694011801a 0x42014c009110a) (w 0x1aac059402f8086 0x3aec07f867d0b42 0x70201ccabd0b8e 0xe40174025804a)))) (q (q (q (w 0x54006801100f2 0x2406288d2805f 0x3400a802f003a 0x3f244c2400d8022) (w 0x44c1b8894514d6 0x36006889a8023 0x1e4c3888509163d 0x563c280e30342)) (q (w 0x4ec2a5806d0805 0x412c086850b1c0e 0x45408890aa803b 0x233a017c5650a22) (w 0xcc77a403981e6 0x80c0ff89d10026 0x5344c28273038a 0x4e0188371003e))) (q (q (w 0x1594009803d1121 0x21d444c8075001a 0x3cc43f40138142 0x343488a030b56) (w 0x4e0098874803f 0x342f38bf30ea9 0xc44be89270932 0x3cc44b403386e2)) (q (w 0x32019c00d0066 0x15c4484045813e 0x3cf403e904880ab 0x179c4658a3f0046) (w 0x2fcc3918bc9001a 0x1f44cc40658012 0x8c1df8f3d06e6 0x2f2400685e7112a))))) (q (q (q (q (w 0x24c5c98bf30e46 0xcc02a406580ca 0x32f42d18af880ab 0x162a033cbf30b1a) (w 0x103c4b78aad0e32 0x1ae2b18671042e 0x1f4c0358067113d 0x24c5c9908d17ae)) (q (w 0x2f2400680451122 0x2dc44b40678e46 0x19c032806b801a 0xcc018801300aa) (w 0xac45228a028067 0x342f3876f028a 0x13c42b1830d1126 0x51401b4065801a))) (q (q (w 0x158c2f388930ede 0x114032800d09e2 0xde01880330026 0x179c8e583751979) (w 0x31c439180e1001a 0xfc08340658c36 0x3cf41bb807d00ca 0x179c44a8023077e)) (q (w 0xdc0358031001a 0x109400b40378066 0x47f40b78b9c802f 0x94c449876f112e) (w 0x4c006801700ba 0x224a00bc0370066 0x196021803f8066 0x19e00684250101)))) (q (q (q (w 0x25c4872864f0285 0x2134011895906d2 0x3cf403e8a370fc2 0x194033805d077e) (w 0x5c3918bf3007e 0x4c099800d0bce 0x226401b80330062 0x1a447ac40139142)) (q (w 0x26143278ee6802f 0x22444a283711d96 0x224c00990430062 0xc400880128047) (w 0xe5402b80228023 0x6b402180228067 0x23a019c0690066 0x22440098d310b9a))) (q (q (w 0x11c1ca8325022a 0x4c04a88970066 0x396c70e8014806f 0xc430d80e107f6) (w 0x1f4c3e780130e46 0x745eb8a2a802b 0x1f3c4058015003b 0x56009904b0faa)) (q (w 0x1f543e7880b0039 0x2e4c00a401da096 0x1c8c5e48093211a 0xe5401180110062) (w 0x26da008c033006e 0x1e140d082010796 0x563ea87d31006 0x70201bc0110115))))))))) (q (q (q (q (q (q (q (w 0xe00180c70476 0x38840b680e50e3a 0x1e8c2db80c9022e 0x8c00680090bce) (w 0xfe40680aa8047 0x5b2011c02d0045 0xe00480c90006 0x4401b8023112d)) (q (w 0x460198013012a 0x4e072871d0005 0x8e0048025018d 0x4002008c0111141) (w 0xa241d181291512 0x4449385bf00ea 0x1dcc004800d06e2 0x1d141ca80110dae))) (q (q (w 0xd547ed88cc804b 0xe435686ab069a 0x283450192871e1e 0x2400886d7001a) (w 0xd341aa8ece8067 0x7c49386ad0d56 0x1a2450192871e1e 0xdc40128881110a)) (q (w 0x11c00480110066 0x173c5448f6a803f 0x1aac615916f106a 0x3c4c493897d0d5a) (w 0x4400685e706e2 0xf1446640258012 0x1ab41a6835501e6 0x28349438f0f1d32)))) (q (q (q (w 0x4436b800d11a6 0x9601280090e46 0x3a646f98fdb0069 0x2874018868914da) (w 0x24c008800d1726 0x23aa019c0250e46 0xf1402d803580fe 0xd3484680330062)) (q (w 0xa2423c83a50186 0x4400685e700aa 0x22640128093003e 0x33a012c893003f) (w 0x92019c7830f6a 0x7c04540258086 0x3bf40288040806f 0x7c00685e7002e))) (q (q (w 0x4439186891d32 0x66c1408204802f 0x18c7b5892701ee 0x5c022803500da) (w 0x3a645d2800d0bce 0xdc53687230d12 0x224400880250062 0x5c00f802c802f)) (q (w 0x7e2b480e4802f 0x274200bc0171131 0xcc38680011f02 0x396c5208bf10c5a) (w 0x249c1a683550d5a 0x1a245018f0f12fa 0x447898723002e 0x162000c03106e2))))) (q (q (q (q (w 0x3d941d1834d0252 0x11e435685bf0b96 0x4144897d124e 0x1dcc00b800d06e2) (w 0x1d1400886d7072a 0x9602b80019122 0xf443f80c9018d 0x743e190d5032a)) (q (w 0xd3484689610f9e 0xa2406183a50692 0xbbc0688093004a 0x5c04a80110002) (w 0x3bc52086328003 0x3404a85e710c2 0x1a2439187c71d32 0x42b41968011002e))) (q (q (w 0x1a2478780010226 0x2322012c0170022 0xc404580250086 0x9404540358002) (w 0x14d2012c0010062 0x624001871d003e 0x23248c1801f8192 0x29b41a4859d004a)) (q (w 0x3401a8031174a 0x400b853d0022 0xd602b80258012 0xde01e80c510f5) (w 0x31c0c381952341 0x3406280c90006 0xdc44b80d10022 0xd240128001012a)))) (q (q (q (w 0xc4536859d174a 0x60088017006a 0x2408b85b7003d 0x460648104801b) (w 0x5e44080051115 0x7b200fc0011f61 0x400b40258002 0xd62348b30802f)) (q (w 0xde3e580010d95 0x226a01cc0011145 0x488180c90202 0x1c9427e8e8e8083) (w 0xd5450e90950e86 0x643448fe70066 0x2e843f390e11496 0x25430d80410d12))) (q (q (w 0x440c41688952206 0xb0403488910002 0x40128031012a 0x2f8c007403380ae) (w 0x47b44e591a5010a 0x3b2007c0c9070a 0x1067ef90391b6e 0x15340e183ed1fbd)) (q (w 0x44c62d85bf1c76 0x226c2b4800e808b 0x1c44f86732206 0xe401280331122) (w 0x2e642a6400f80d2 0x19bc62d85bf1c76 0x130c7d340518226 0xe643748de11b66)))))) (q (q (q (q (q (w 0x3a3a02ac001073a 0xeec38387250a96 0x1542028ac90e86 0x22744508689127a) (w 0x440c44a80090226 0x1c28f889f00a2 0x9400780390066 0x224c02b889100d2)) (q (w 0x1c34906400f8086 0x1a242028ba10c66 0x416040338002 0xdbc1b580368087) (w 0x21a40bf89cc806f 0xdc17f8d2f0212 0x23b430d81cd2322 0x96c8e24037801e))) (q (q (w 0x40e4205906b03de 0x1b0c01b82090ce2 0x289c232848b09b6 0x244476856d23da) (w 0x3c00480050192 0x3e7406040378002 0x3c00081cd05fe 0x3248b8814880a3)) (q (w 0x5202acda30ada 0xdbc1b5870901c2 0x15408482ff05fa 0x38bc8c888930042) (w 0x22540078f47039a 0x560218031006e 0x15e4498021001d 0x227c8b886711b0d)))) (q (q (q (w 0x3248f6846509b6 0x15c44a856d144e 0x10c0188037002a 0x226c01c88a110ea) (w 0x21d401e889100f2 0x139441d920a802b 0xde0c1811101fa 0xdc47a902d0055)) (q (w 0x179c4af81110306 0x10c43a80150072 0x3c881801a802b 0x464402840578012) (w 0x35847418649113a 0x19c4028c89f039a 0x24007801b0226 0x164022805080b3))) (q (q (w 0x44c02b88930ed6 0x116004800f0036 0x2242028cb0b001d 0x226c01c8015008a) (w 0x302c77b40459142 0x3440e1830906d2 0x15e007810902ea 0x15c00f8c2f10a5)) (q (w 0x6c44e817518fe 0x10200fc009001e 0x17c7ef87190826 0x88a020c001113e) (w 0x39c43c281ff0652 0x4f40638061032a 0x1040e181e901ba 0x7c44f86bd0ce2))))) (q (q (q (q (w 0x344028885d09ea 0xe406481752096 0x3c00a801b021a 0x540ba81370012) (w 0x1140628893008a 0x5644a889b1142 0x14c14f8b2521e5 0x542b480c90b6e)) (q (w 0xb0444a88a10072 0x1c6455340158002 0x310c026804f0236 0x2bdc09881270382) (w 0x2408a80e70282 0x41f4287401f801e 0x3e439783e7004e 0x4546db846521e6))) (q (q (w 0x26c42a40278012 0x9c27191eb0196 0x3e2020c2a11afe 0xf9c2718db721e6) (w 0x97413480970196 0x51c6bf80410726 0x2408a811b0542 0x12c42718a7c808b)) (q (w 0xb240e0850f004e 0x10406b821f0e62 0x9e004800f022a 0x70419f800b0b1d) (w 0x35c86080230006 0x3c08a802701a6 0x7c02281470012 0x227c0108da310ba)))) (q (q (q (w 0x141ca808d10ea 0x3c44d8303084a 0xe400a88910002 0x3c00480128007) (w 0xe02380028017 0x4cc18f80d91735 0xe400a8005001e 0x2e7400a40138006)) (q (w 0xc009800f0126 0x2242009c08b0007 0x226400fc00f1d76 0xe400a8013000a) (w 0x41608003005a 0x60c01540039142 0x21d4088856b205a 0x1600180390086))) (q (q (w 0x9c415089e30405 0x70c0f482231ad6 0x1c4c39885bf0ef6 0x1d6480c876508ca) (w 0x8cc3b480d10d7a 0x7c0124013801e 0x227200fc005002a 0x4177889f0572)) (q (w 0x9cc00e40238012 0xda462f8f410746 0x9401186470026 0x540028133084a) (w 0xc00f80390126 0xb400f4003801e 0xfa001c8a10006 0x31746f084c721de))))))) (q (q (q (q (q (w 0x467c1aa834d0212 0x2f6c02a8689189e 0xa2443a889d0ada 0x21c0108009001e) (w 0x1ba002c00f1136 0x26341018193220e 0x1e4442886bb1c66 0x37842638d0b101a)) (q (w 0x28cc627919f18ba 0x1b5c043800511e2 0x3c44d80250512 0xc44880090002) (w 0x24044801a800b 0xec1494013801e 0x4e000800f0026 0x4c468808903e1))) (q (q (w 0xd2009c001001e 0x1f9c6278c5d0032 0x5c87086892482 0xc144803d110a) (w 0x41ca00ac00f0012 0xd343708de104ae 0x2d5c62f83a30d12 0xa2444d80150052)) (q (w 0x1404982ef0006 0x4160800f0002 0x1401b8874800b 0x1602188950072) (w 0x3c004801b0525 0x12448640158002 0xcac17780890186 0x24c5ab82890746)))) (q (q (q (w 0x24000800f002a 0x14009c0030026 0x6601d8890802f 0x3c00185e7004a) (w 0x4200dc017000a 0xcac5a98257228e 0xa2462f83a3074a 0xc00b8001001e)) (q (w 0x4600d809305de 0x30c049804b0745 0x28cc0fb803b1196 0x5c2f3801111e2) (w 0x1400182890dae 0xb04004800f0002 0x2412340058002 0xa2462780118002))) (q (q (w 0x5e007889b0996 0x365c39d8ec12141 0x1a2c053809d1eca 0x313c37488d3014a) (w 0x132c1448f2b1cde 0x2400780050006 0x14001889b002e 0xa246278028802f)) (q (w 0x3c00280030996 0x4c44d801705de 0xedc5f4891c8027 0x242c2b58a8f005e) (w 0x44160888b01e2 0x16dc00540178002 0x1a2418180168017 0x5e00180130022))))) (q (q (q (q (w 0x41cc05481c517f5 0x15ac4f7835521de 0x3f9c57685e7022a 0x1a246f086e9233e) (w 0x40078ebf0512 0xd24005401b90ea 0x218c2b5818d17b6 0xa24576801b10f2)) (q (w 0xc40078689084a 0x4c0028003002e 0x467a00bc0010582 0x7147f3807720e6) (w 0x814101819b039a 0x1a24036828903e2 0x46008800f0002 0x4400785e70031))) (q (q (w 0x4c0028003002e 0x216c0c3800a8023 0xe9401e812b0692 0x3c04984250512) (w 0xb0400980050006 0x3a005c0010022 0x440058093173a 0x2e0458005800a)) (q (w 0x2cc2008c0051125 0x313c6f081d7098e 0x4e00780030d12 0x9dc06081fb1c2d) (w 0x1401980130502 0x3c00181131d36 0x5444d800b0002 0x1644880310016)))) (q (q (w 0x14008c0c50021 0x2c75d88d2800b 0x4072004c009001e 0xfd400486891a26) (w 0x1b418084cb1492 0x3c001800b047e 0x385c46840038002 0x1400a806d0006)) (q (w 0xe008800f0016 0xb040068325001d 0x400580030266 0x628f8011001e) (w 0x80070071 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h62 h64 h79 h92 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1787 u33 33),Z2471⟩,⟨⟨Z180,Z3930,Z180,Z180⟩,Z1195,(R u101 Z1938 101),(R Z2697 u124 124)⟩,⟨⟨(R u78 Z503 78),Z4123,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u92 Z1372 92),Z2064,Z2910⟩,⟨(R u78 Z815 78),(R Z1578 u15 15),(R u37 Z2284 37),Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3701,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R Z1815 u97 97),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R u78 Z293 78),(R (R Z3977 u15 15) u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1218,(R u101 Z1985 101),(R (R Z2804 u117 117) u126 126)⟩,⟨Z542,(R (R u92 Z1443 92) u124 124),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨Z899,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u62 Z2332 62),Z3430⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),Z1853,(R Z2591 u122 122)⟩,⟨⟨Z396,Z4040,Z396,Z396⟩,(R u57 Z1242 57),Z2022,Z2839⟩,⟨(R u92 Z603 92),(R u85 Z1488 85),Z2183,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z932 u81 81),Z1727,Z2383,Z3500⟩⟩,⟨⟨⟨Z155,Z3901,Z155,Z155⟩,(R u85 Z1159 85),(R u101 Z1891 101),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2046,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z715 78),(R u78 Z1538 78),Z2253,(R Z3259 u123 123)⟩,⟨Z970,Z1757,Z2425,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1020 92),Z1796,Z2478⟩,⟨⟨Z186,Z3936,Z186,Z186⟩,Z1200,Z1957,(R u62 Z2764 62)⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,(R Z1393 u123 123),(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨(R u78 Z819 78),Z1584,(R u101 Z2304 101),Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3749,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),Z1822,Z2551⟩,⟨⟨Z333,Z4019,Z333,Z333⟩,Z1222,(R u101 Z1995 101),Z2813⟩,⟨Z554,Z1447,Z2144,(R u57 Z3117 57)⟩,⟨(R Z906 u17 17),(R u92 Z1639 92),(R u62 Z2343 62),Z3449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),Z1862,Z2606⟩,⟨⟨Z403,Z4050,Z403,Z403⟩,(R u57 Z1254 57),Z2026,Z2850⟩,⟨Z613,Z1500,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3227⟩,⟨Z943,Z1732,Z2390,Z3506⟩⟩,⟨⟨⟨Z159,Z3908,Z159,Z159⟩,(R u85 Z1169 85),(R u37 Z1906 37),(R Z2646 u123 123)⟩,⟨⟨(R u78 Z486 78),Z4078,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u92 Z1325 92),Z2050,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z721 78),Z1553,Z2260,Z3298⟩,⟨Z980,(R Z1762 u97 97),Z2437,Z3601⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,(R u92 Z1035 92),Z1800,Z2484⟩,⟨⟨Z193,(R (R Z3965 u15 15) u79 79),Z193,Z193⟩,Z1204,(R u37 Z1961 37),(R u62 Z2770 62)⟩,⟨⟨Z521,Z4137,Z521,Z521⟩,(R u92 Z1425 92),(R u121 Z2093 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z823,Z1597,(R u101 Z2313 101),Z3359⟩⟩,⟨⟨⟨Z88,Z3755,Z88,Z88⟩,(R u21 Z1085 21),(R (R Z1841 u52 52) u164 164),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z353,Z4025,Z353,Z353⟩,Z1226,(R u101 Z1999 101),Z2823⟩,⟨(R Z564 u79 79),(R u21 Z1458 21),Z2156,(R u121 Z3144 121)⟩,⟨Z923,(R u92 Z1650 92),(R u78 Z2359 78),Z3473⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),Z1868,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),Z2031,(R Z2855 u117 117)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1511,Z2205,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z953,Z1749,(R Z2406 u15 15),Z3522⟩⟩,⟨⟨⟨Z164,Z3914,Z164,Z164⟩,Z1182,(R u37 Z1911 37),Z2679⟩,⟨⟨Z495,Z4106,Z495,Z495⟩,Z1352,Z2054,Z2899⟩,⟨Z794,Z1560,(R Z2270 u124 124),(R (R Z3311 u124 124) u126 126)⟩,⟨(R Z985 u81 81),Z1771,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),Z1810,Z2488⟩,⟨⟨Z285,(R (R Z3971 u15 15) u79 79),Z285,Z285⟩,Z1214,(R u37 Z1972 37),Z2792⟩,⟨⟨(R Z533 u15 15),Z4147,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u92 Z1432 92),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨Z895,Z1609,(R u101 Z2322 101),Z3422⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),Z1845,Z2583⟩,⟨⟨(R Z377 u136 136),Z4034,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1233,Z2016,(R Z2830 u53 53)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u85 Z1475 85),(R Z2168 u122 122),(R u62 Z3168 62)⟩,⟨Z927,Z1723,(R u78 Z2370 78),Z3491⟩⟩,⟨⟨⟨Z150,Z3868,Z150,Z150⟩,(R Z1154 u151 151),(R u37 Z1875 37),Z2626⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1282 u81 81),Z2042,Z2862⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1521 u14 14),(R Z2221 u123 123),Z3251⟩,⟨(R Z959 u17 17),Z1753,Z2413,Z3546⟩⟩,⟨⟨⟨Z176,Z3924,Z176,Z176⟩,Z1191,(R u101 Z1934 101),Z2686⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2058,Z2906⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1574 u15 15),(R Z2275 u124 124),Z3317⟩,⟨Z992,Z1775,Z2464,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1788 u33 33),Z2472⟩,⟨⟨Z182,Z3931,Z182,Z182⟩,Z1196,(R u101 Z1939 101),(R Z2698 u124 124)⟩,⟨⟨(R u78 Z504 78),Z4124,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u92 Z1373 92),(R u57 Z2067 57),Z2911⟩,⟨(R u78 Z816 78),(R Z1579 u15 15),(R u37 Z2285 37),Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1817 u97 97),Z2541⟩,⟨⟨(R Z296 u69 69),(R (R Z3980 u15 15) u79 79),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1219,(R u101 Z1986 101),Z2806⟩,⟨Z546,(R (R u92 Z1444 92) u124 124),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z901,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u62 Z2335 62),Z3441⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,Z1854,(R Z2592 u122 122)⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,(R u57 Z1245 57),Z2023,Z2840⟩,⟨(R u92 Z607 92),(R u85 Z1490 85),Z2185,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z936,Z1728,Z2385,Z3501⟩⟩,⟨⟨⟨Z156,Z3902,Z156,Z156⟩,(R u85 Z1166 85),(R u101 Z1895 101),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z449 65),Z4071,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2047,(R (R Z2882 u52 52) u184 184)⟩,⟨(R u78 Z718 78),(R u78 Z1540 78),Z2254,(R Z3260 u123 123)⟩,⟨Z971,Z1758,(R Z2430 u79 79),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1023 92),Z1797,Z2479⟩,⟨⟨Z187,Z3939,Z187,Z187⟩,Z1201,Z1958,(R u62 Z2767 62)⟩,⟨⟨Z515,Z4132,Z515,Z515⟩,(R u92 Z1421 92),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨Z820,Z1586,(R u101 Z2307 101),Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3750,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),Z1825,Z2560⟩,⟨⟨Z336,Z4022,Z336,Z336⟩,Z1223,(R u101 Z1996 101),Z2814⟩,⟨Z558,(R u21 Z1449 21),Z2147,(R u57 Z3118 57)⟩,⟨(R Z908 u17 17),Z1642,(R u62 Z2346 62),Z3469⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1132 21),Z1865,Z2607⟩,⟨⟨Z404,Z4053,Z404,Z404⟩,(R Z1256 u17 17),Z2028,Z2851⟩,⟨Z618,Z1501,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231⟩,⟨Z944,(R Z1734 u33 33),Z2394,Z3517⟩⟩,⟨⟨⟨Z160,Z3909,Z160,Z160⟩,(R u85 Z1170 85),(R u37 Z1907 37),Z2674⟩,⟨⟨Z489,Z4103,Z489,Z489⟩,(R u92 Z1328 92),Z2051,Z2887⟩,⟨(R u78 Z722 78),Z1554,Z2262,Z3299⟩,⟨Z981,(R Z1763 u97 97),Z2439,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,Z1801,Z2485⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R (R Z3966 u15 15) u79 79),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1205,(R u37 Z1969 37),(R u62 Z2771 62)⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,(R u92 Z1426 92),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨(R Z828 u79 79),(R Z1600 u79 79),(R u101 Z2316 101),Z3373⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z370,Z4027,Z370,Z370⟩,Z1227,(R u101 Z2000 101),Z2824⟩,⟨Z565,(R u21 Z1461 21),(R Z2164 u122 122),(R u121 Z3150 121)⟩,⟨Z924,(R u92 Z1651 92),(R u78 Z2362 78),Z3475⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,(R u21 Z1142 21),Z1869,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1274 121),Z2033,(R Z2856 u117 117)⟩,⟨(R u78 Z650 78),(R u62 Z1513 62),(R Z2217 u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z954,Z1750,(R Z2408 u15 15),Z3524⟩⟩,⟨⟨⟨Z172,Z3917,Z172,Z172⟩,Z1187,(R u37 Z1913 37),Z2680⟩,⟨⟨(R u78 Z496 78),Z4107,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1353,Z2055,Z2901⟩,⟨Z795,Z1562,(R Z2272 u124 124),(R (R Z3312 u124 124) u126 126)⟩,⟨(R Z988 u81 81),Z1772,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3692,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1811,(R u57 Z2490 57)⟩,⟨⟨(R u78 Z287 78),(R (R Z3972 u15 15) u79 79),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1215,(R u37 Z1973 37),Z2795⟩,⟨⟨(R Z534 u15 15),Z4150,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u92 Z1434 92),(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨Z896,Z1614,Z2325,Z3424⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),Z1846,Z2586⟩,⟨⟨Z384,Z4035,Z384,Z384⟩,Z1234,Z2017,(R Z2832 u53 53)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1481 85),(R Z2169 u122 122),(R u62 Z3178 62)⟩,⟨Z928,Z1724,(R u78 Z2373 78),Z3495⟩⟩,⟨⟨⟨Z151,Z3895,Z151,Z151⟩,(R u85 Z1156 85),(R u37 Z1879 37),Z2627⟩,⟨⟨(R u65 Z440 65),Z4067,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2043,Z2863⟩,⟨(R u78 Z702 78),(R u78 Z1529 78),(R Z2222 u123 123),Z3252⟩,⟨(R Z962 u17 17),Z1754,Z2414,Z3547⟩⟩,⟨⟨⟨Z177,Z3925,Z177,Z177⟩,Z1192,(R u101 Z1935 101),Z2689⟩,⟨⟨Z500,Z4115,Z500,Z500⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2060,Z2907⟩,⟨(R (R Z799 u14 14) u15 15),Z1575,Z2276,Z3318⟩,⟨Z995,Z1782,Z2467,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1789 u33 33),Z2473⟩,⟨⟨Z183,Z3932,Z183,Z183⟩,Z1197,(R u101 Z1940 101),(R Z2699 u124 124)⟩,⟨⟨Z505,Z4125,Z505,Z505⟩,(R u92 Z1375 92),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨(R u78 Z817 78),Z1580,(R u37 Z2287 37),Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,Z1818,Z2547⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4017,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1220,(R u101 Z1987 101),Z2811⟩,⟨Z547,(R (R u92 Z1445 92) u124 124),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z903,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2340,Z3446⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z1855,(R Z2593 u122 122)⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,(R u57 Z1248 57),Z2024,Z2841⟩,⟨(R u92 Z610 92),(R u85 Z1493 85),Z2188,Z3211⟩,⟨Z941,Z1729,Z2387,Z3503⟩⟩,⟨⟨⟨Z157,Z3903,Z157,Z157⟩,(R u85 Z1167 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2048,(R (R Z2883 u64 64) u184 184)⟩,⟨(R u78 Z719 78),(R u78 Z1543 78),Z2256,(R Z3262 u123 123)⟩,⟨Z972,(R Z1760 u97 97),(R Z2432 u79 79),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1026 92),Z1798,Z2482⟩,⟨⟨Z191,(R (R Z3963 u15 15) u79 79),Z191,Z191⟩,Z1202,(R u37 Z1959 37),(R u62 Z2768 62)⟩,⟨⟨Z516,Z4133,Z516,Z516⟩,(R u92 Z1422 92),(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨Z821,Z1588,(R u101 Z2310 101),Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),Z1831,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4023,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1224,(R u101 Z1997 101),Z2815⟩,⟨(R Z559 u79 79),(R u21 Z1452 21),Z2150,(R u57 Z3124 57)⟩,⟨Z920,(R u92 Z1645 92),(R Z2351 u14 14),Z3470⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),Z1866,Z2610⟩,⟨⟨Z405,Z4054,Z405,Z405⟩,(R u121 Z1265 121),Z2029,Z2852⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u62 Z1504 62),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z945,(R Z1735 u33 33),Z2399,Z3519⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,(R u85 Z1171 85),(R u37 Z1908 37),Z2676⟩,⟨⟨(R u78 Z491 78),Z4104,(R u78 Z491 78),(R u78 Z491 78)⟩,(R Z1339 u122 122),Z2052,Z2888⟩,⟨(R u78 Z723 78),Z1557,Z2264,Z3300⟩,⟨Z982,Z1765,Z2444,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),Z1808,Z2486⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R Z3969 u15 15) u79 79),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1206,(R u37 Z1970 37),(R Z2776 u53 53)⟩,⟨⟨Z528,Z4141,Z528,Z528⟩,(R u92 Z1428 92),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨Z883,Z1606,(R u101 Z2317 101),Z3378⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3757,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1105 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2574⟩,⟨⟨Z373,Z4030,Z373,Z373⟩,Z1228,Z2009,Z2826⟩,⟨Z570,(R u21 Z1462 21),(R Z2166 u122 122),(R (R Z3155 u117 117) u126 126)⟩,⟨Z925,Z1656,Z2366,Z3488⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,(R u21 Z1143 21),Z1870,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1277 121),Z2034,(R Z2858 u117 117)⟩,⟨(R u78 Z651 78),(R u62 Z1515 62),(R Z2219 u123 123),Z3245⟩,⟨Z956,Z1751,Z2409,Z3525⟩⟩,⟨⟨⟨Z173,(R (R Z3919 u15 15) u79 79),Z173,Z173⟩,Z1188,(R u101 Z1932 101),Z2683⟩,⟨⟨(R u78 Z497 78),Z4110,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1355,Z2056,Z2902⟩,⟨Z796,Z1566,(R Z2273 u124 124),(R (R Z3313 u124 124) u126 126)⟩,⟨Z989,Z1773,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R Z1813 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R u78 Z288 78),(R (R Z3973 u15 15) u79 79),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1216,(R u37 Z1974 37),Z2798⟩,⟨⟨(R Z538 u15 15),Z4153,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u92 Z1437 92),(R Z2112 u97 97),(R u121 Z2944 121)⟩,⟨Z897,Z1620,Z2329,Z3425⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),Z1849,(R Z2588 u122 122)⟩,⟨⟨Z388,Z4038,Z388,Z388⟩,Z1235,Z2019,Z2837⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2170,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z929,Z1725,(R Z2376 u126 126),Z3496⟩⟩,⟨⟨⟨Z152,(R (R Z3897 u15 15) u79 79),Z152,Z152⟩,(R u85 Z1157 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2630⟩,⟨⟨(R u65 Z441 65),Z4068,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1293,Z2044,Z2875⟩,⟨(R u78 Z711 78),(R u78 Z1532 78),Z2250,Z3257⟩,⟨Z967,Z1755,Z2416,Z3550⟩⟩,⟨⟨⟨Z178,Z3928,Z178,Z178⟩,Z1193,(R u101 Z1936 101),Z2692⟩,⟨⟨Z501,Z4117,Z501,Z501⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2062,Z2908⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1576 u15 15),(R u37 Z2278 37),Z3319⟩,⟨Z1001,Z1784,Z2468,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3645,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u92 Z1017 92),(R Z1791 u33 33),Z2475⟩,⟨⟨Z185,Z3933,Z185,Z185⟩,Z1199,(R u101 Z1941 101),Z2753⟩,⟨⟨Z509,Z4126,Z509,Z509⟩,Z1384,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨(R u78 Z818 78),Z1583,(R Z2299 u173 173),Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3747,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),Z1819,Z2548⟩,⟨⟨Z332,Z4018,Z332,Z332⟩,Z1221,(R u101 Z1988 101),Z2812⟩,⟨Z548,(R (R u92 Z1446 92) u124 124),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z904 u17 17),(R u92 Z1638 92),(R u62 Z2341 62),Z3447⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1130 21),Z1859,Z2594⟩,⟨⟨Z402,Z4049,Z402,Z402⟩,(R u57 Z1251 57),Z2025,Z2849⟩,⟨(R u92 Z611 92),Z1496,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3226⟩,⟨Z942,Z1730,Z2388,Z3505⟩⟩,⟨⟨⟨Z158,Z3906,Z158,Z158⟩,(R u85 Z1168 85),Z1905,(R Z2645 u123 123)⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,(R u92 Z1316 92),Z2049,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z720 78),(R Z1548 u126 126),Z2258,(R Z3263 u123 123)⟩,⟨Z979,(R Z1761 u97 97),Z2435,Z3599⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3663,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1027,Z1799,Z2483⟩,⟨⟨Z192,(R (R Z3964 u15 15) u79 79),Z192,Z192⟩,Z1203,(R u37 Z1960 37),Z2769⟩,⟨⟨Z520,Z4134,Z520,Z520⟩,(R u92 Z1423 92),(R Z2086 u33 33),(R u57 Z2928 57)⟩,⟨Z822,Z1592,(R u101 Z2311 101),Z3357⟩⟩,⟨⟨⟨Z87,Z3754,Z87,Z87⟩,(R u21 Z1083 21),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4024,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1225,(R u101 Z1998 101),Z2816⟩,⟨(R Z560 u79 79),(R u21 Z1456 21),Z2152,(R u121 Z3143 121)⟩,⟨Z922,(R u92 Z1649 92),Z2356,Z3471⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),Z1867,Z2613⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,(R u121 Z1268 121),Z2030,(R Z2853 u117 117)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u62 Z1507 62),(R (R Z2196 u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z946,(R Z1737 u33 33),(R Z2404 u15 15),Z3521⟩⟩,⟨⟨⟨Z163,Z3911,Z163,Z163⟩,Z1180,(R u37 Z1910 37),Z2677⟩,⟨⟨(R u78 Z492 78),Z4105,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1341,Z2053,Z2891⟩,⟨Z777,Z1558,Z2267,Z3310⟩,⟨(R Z983 u81 81),Z1770,Z2450,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1046 21),Z1809,Z2487⟩,⟨⟨(R u78 Z284 78),(R (R Z3970 u15 15) u79 79),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1213,(R u37 Z1971 37),Z2791⟩,⟨⟨Z532,Z4144,Z532,Z532⟩,(R u92 Z1431 92),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨Z894,Z1608,(R u101 Z2320 101),Z3388⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2580⟩,⟨⟨(R Z376 u136 136),Z4033,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1230,Z2011,(R Z2829 u53 53)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1470 u157 157),(R Z2167 u122 122),(R u62 Z3166 62)⟩,⟨Z926,Z1712,(R u78 Z2368 78),Z3489⟩⟩,⟨⟨⟨Z149,Z3866,Z149,Z149⟩,(R u21 Z1144 21),(R u37 Z1873 37),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4061,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,(R u121 Z1280 121),Z2035,Z2859⟩,⟨(R u78 Z654 78),(R u62 Z1518 62),(R Z2220 u123 123),Z3247⟩,⟨(R Z957 u17 17),Z1752,Z2411,Z3545⟩⟩,⟨⟨⟨Z174,Z3922,Z174,Z174⟩,Z1189,(R u101 Z1933 101),Z2685⟩,⟨⟨(R u78 Z498 78),Z4113,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1358,Z2057,Z2904⟩,⟨Z797,Z1571,(R Z2274 u124 124),(R (R Z3316 u124 124) u126 126)⟩,⟨Z990,Z1774,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3697,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R Z1814 u97 97),(R u121 Z2516 121)⟩,⟨⟨(R u78 Z291 78),(R (R Z3974 u15 15) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1217,(R Z1983 u167 167),(R (R Z2803 u117 117) u126 126)⟩,⟨⟨Z541,Z4164,Z541,Z541⟩,(R (R u92 Z1442 92) u124 124),Z2117,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z898,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2330,Z3427⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1111 85),Z1852,(R Z2589 u122 122)⟩,⟨⟨Z395,Z4039,Z395,Z395⟩,(R u57 Z1239 57),Z2020,Z2838⟩,⟨(R u92 Z597 92),(R u85 Z1487 85),Z2181,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z930 u81 81),Z1726,Z2382,Z3498⟩⟩,⟨⟨⟨Z154,Z3900,Z154,Z154⟩,(R u85 Z1158 85),(R u101 Z1889 101),Z2639⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2045,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z714 78),Z1537,Z2251,(R Z3258 u123 123)⟩,⟨Z969,Z1756,Z2420,Z3551⟩⟩,⟨⟨⟨Z179,Z3929,Z179,Z179⟩,Z1194,(R u101 Z1937 101),(R Z2695 u124 124)⟩,⟨⟨(R u78 Z502 78),Z4120,(R u78 Z502 78),(R u78 Z502 78)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2063,Z2909⟩,⟨(R u78 Z814 78),(R Z1577 u15 15),(R u37 Z2281 37),Z3321⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1785,Z2469,Z3635⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
