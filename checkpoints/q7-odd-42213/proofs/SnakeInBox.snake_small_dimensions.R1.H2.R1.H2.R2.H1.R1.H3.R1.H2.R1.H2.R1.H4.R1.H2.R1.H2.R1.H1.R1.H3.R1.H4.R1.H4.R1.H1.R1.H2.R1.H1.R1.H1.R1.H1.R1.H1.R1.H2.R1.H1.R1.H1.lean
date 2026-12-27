import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2696955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244383) (lf 57349) (lf 57349)) (lf 483373) (lf 119311039013061) (lf 128108608413863)) (node (node (lf 110511187370117) (lf 98967321215016) (lf 110511187370117) (lf 110511187370117)) (lf 132503030849681) (lf 62128917192781) (lf 1144046262788145326)) (node (lf 47832446984199) (lf 864792845495992472) (lf 9076798002144061472918) (lf 2089087)) (node (lf 10773132750418941878276) (lf 9445602263833815416992) (lf 12913288357382577635406) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (lf 7315234829) (lf 14631420108) (lf 128108474212521)) (node (node (lf 918828891648401540) (lf 126455917625396) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691405331) (lf 123709085556937) (lf 8892402629997261095088)) (node (lf 1677910025) (lf 1548349) (lf 1008925627771322520) (lf 9408965512754617893054)) (node (lf 30239724216359) (lf 125908377215173) (lf 53332622934096) (lf 3260715))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (lf 495422350444249102) (lf 13758931085) (lf 16175177933)) (node (node (lf 7674638256168252850316) (lf 125357211287616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846777897163571364) (lf 5839151123) (lf 2056403)) (node (lf 12684894363) (lf 12953559213) (lf 9224371956933029675162) (lf 3252619)) (node (lf 127005875314855) (lf 56629748359175) (lf 9445746396616225063072) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 125354526933016) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 14966989007) (lf 13503584177088541540430)) (node (node (lf 5704458259) (lf 139652204838996) (lf 5704458259) (lf 5704458259)) (lf 9076653869361651925158) (lf 120960574963908) (lf 1702429936633724986)) (node (lf 12953329817) (lf 35738221944865) (lf 15101305037) (lf 3277077)) (node (lf 26391030824968) (lf 963883583378350214) (lf 128108474179749) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 7969930299079227113608) (lf 8781695141208057757862)) (node (node (lf 110512261177481) (lf 116559507521576) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766673) (lf 62127843385361) (lf 62129856716849)) (node (lf 100615582834835) (lf 4094124083) (lf 119311441764505) (lf 8523825246)) (node (lf 95119098552453) (lf 42336097181701) (lf 140202833862871) (lf 3227941))) (node (node (node (lf 882795696314450053) (lf 3285391) (lf 882795696314450053) (lf 882795696314450053)) (lf 15906250925) (lf 7315529805) (lf 1049465172316979368)) (node (node (lf 95667176464518) (lf 109963377180726) (lf 95667176464518) (lf 95667176464518)) (lf 12148170899) (lf 132505178579089) (lf 1007715)) (node (lf 119309428007063) (lf 1423171021246464044) (lf 8255152219) (lf 141304358904033)) (node (lf 56628540153895) (lf 117111747289221) (lf 53332488618016) (lf 3211569))) (node (node (node (lf 11208417415) (lf 125353990062096) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 1695823) (lf 15906676909)) (node (node (lf 188435) (lf 116561655005256) (lf 188435) (lf 188435)) (lf 103366442524836) (lf 14295916691) (lf 1728691)) (node (lf 120958896783500) (lf 1548469) (lf 1567305453124927564) (lf 3326211)) (node (lf 127005875298439) (lf 12027736546106405347334) (lf 15504023779) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 1376296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416572945) (lf 16040714439) (lf 140203907735783)) (node (node (lf 5704687641) (lf 131955757547606) (lf 5704687641) (lf 5704687641)) (lf 9076653868811560468630) (lf 52232641470487) (lf 17114816731)) (node (lf 15101075617) (lf 4362469408) (lf 1810645) (lf 3227927)) (node (lf 101716168319113) (lf 1646665) (lf 1044961022799544484) (lf 3293521)))) (node (node (node (node (lf 73733) (lf 3309923) (lf 73733) (lf 73733)) (lf 3288703013) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 7379454317793297612932) (lf 126455112319016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132503030800529) (lf 101553901283135817486237712) (lf 508967238280806448)) (node (lf 118209782161559) (lf 12819341499) (lf 123709622493385) (lf 141304358756543)) (node (lf 125905424130181) (lf 55531042086981) (lf 1008928926708973774) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 7315628109) (lf 62129722662989)) (node (node (lf 44533509398537) (lf 125356540198966) (lf 44533509398537) (lf 44533509398537)) (lf 837769598330101906) (lf 132506252353681) (lf 811059)) (node (lf 972878685320454294) (lf 12953559227) (lf 4501428942933745877018) (lf 17248952513)) (node (lf 56628540137479) (lf 1026932878649892996) (lf 141302345474265) (lf 3309875))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 6375989319) (lf 1957999)) (node (node (lf 1812127763) (lf 126457259802696) (lf 1812127763) (lf 1812127763)) (lf 3691397142) (lf 981902380739747986) (lf 17114783927)) (node (lf 53328528744465) (lf 106115691372719) (lf 15101305051) (lf 3227913)) (node (lf 1384489) (lf 113812943986823) (lf 55531981545509) (lf 3260743))) (node (node (node (lf 84122371432583) (lf 1638472) (lf 84122371432583) (lf 84122371432583)) (lf 91880723694654925561987088) (lf 8781650092566125265038) (lf 140203907735727)) (node (node (lf 1243039680132431876) (lf 131956428636256) (lf 1243039680132431876) (lf 1243039680132431876)) (lf 106115288719529) (lf 51682885648406) (lf 16846266589)) (node (lf 123708011454609) (lf 141300197744801) (lf 69825498701915) (lf 3162395)) (node (lf 128105521160329) (lf 43985364631620) (lf 61029808365639) (lf 3342675)))) (node (node (node (node (lf 565253) (lf 3244397) (lf 565253) (lf 565253)) (lf 3020201997) (lf 181425459019852) (lf 132506789404841)) (node (node (lf 9731940485) (lf 105565196386356) (lf 9731940485) (lf 9731940485)) (lf 3691421747) (lf 114912858284177) (lf 132507192107217)) (node (lf 963853893275631750) (lf 16845889723) (lf 1008925627905638600) (lf 9445881521099734106302)) (node (lf 810742502202318980) (lf 11953940561512800755716) (lf 53332690051153) (lf 3326247))) (node (node (node (lf 4765048839) (lf 83572547584016) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 14832771277) (lf 1639370194458083372)) (node (node (lf 2951695242168969052172) (lf 109964048269376) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3557187621) (lf 5839167571) (lf 2023651)) (node (lf 155035032051730) (lf 106115557138605) (lf 14967070931) (lf 3162371)) (node (lf 100617059377319) (lf 56630151028807) (lf 8302034753247350751392) (lf 3277117))) (node (node (node (lf 13745036271621) (lf 109961363914776) (lf 13745036271621) (lf 13745036271621)) (lf 35737416622121) (lf 6375989263) (lf 69826572574799)) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (lf 105015777091735) (lf 50583239802948) (lf 2056315)) (node (lf 1297089471455625232) (lf 140200551833775) (lf 123709890928845) (lf 3326223)) (node (lf 26940786647049) (lf 127008023109831) (lf 55531914428452) (lf 3195211))) (node (node (node (lf 110512261111943) (lf 1867876) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 62128917192783) (lf 131407143362735)) (node (node (lf 30238247673863) (lf 139653278580836) (lf 30238247673863) (lf 30238247673863)) (lf 106115288703129) (lf 9076798002144061571270) (lf 140754267504828)) (node (lf 29139809902597) (lf 9445602264933595545776) (lf 69825364451415) (lf 3326235)) (node (lf 8560118005452542083208) (lf 43985364615176) (lf 60480052543558) (lf 3277149))))) (node (node (node (node (node (lf 155655) (lf 3277151) (lf 155655) (lf 155655)) (lf 483375) (lf 128107668906181) (lf 131407143297191)) (node (node (lf 110512261111941) (lf 100066832859176) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766697) (lf 53331750395921) (lf 1144045712428351662)) (node (lf 10256632912558071889926) (lf 833265998702641304) (lf 9076798001593970114710) (lf 69827243663455)) (node (lf 10773348923201055662084) (lf 1613893) (lf 123710025195735) (lf 3326241))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 3984766962290204639244) (lf 1679437) (lf 132506789159081)) (node (node (lf 1216014783430647814) (lf 131953475846196) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11289668611578937106450) (lf 114912724066449) (lf 9445818464107209818288)) (node (lf 18143619768329) (lf 35738222026805) (lf 1794139) (lf 17249067249)) (node (lf 25841275035655) (lf 117111478853765) (lf 436900847076114464) (lf 3309867))) (node (node (node (lf 10134610055) (lf 105562780467216) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 15906611405) (lf 16175177901)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103366442524850) (lf 12470404365078758055954) (lf 2056371)) (node (lf 103364831690892) (lf 1581245) (lf 1810525) (lf 3260675)) (node (lf 127004935774343) (lf 56630687948871) (lf 1859683) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 26941055115281) (lf 16040730831) (lf 13503521126143398363182)) (node (node (lf 5704687635) (lf 123159664394326) (lf 5704687635) (lf 5704687635)) (lf 9076653869361651925142) (lf 120960776315076) (lf 2089211)) (node (lf 15100813465) (lf 35738154827808) (lf 1843421) (lf 3326229)) (node (lf 92919941079177) (lf 1035941177416278150) (lf 130307497435301) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 8560226109437932765320) (lf 9076843046387410583718)) (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607917) (lf 62128917192721) (lf 62129722499121)) (node (lf 118207768879251) (lf 8254890043) (lf 123709622509769) (lf 8523726942)) (node (lf 125905692598437) (lf 55531042054213) (lf 140202833862863) (lf 3309861))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 6241755205) (lf 1080992019110232232)) (node (node (lf 113261375774854) (lf 116560447045686) (lf 113261375774854) (lf 113261375774854)) (lf 12550856883) (lf 132506252353737) (lf 1007699)) (node (lf 119307817394313) (lf 1423172670715232300) (lf 6376087635) (lf 141304358904001)) (node (lf 56627600613383) (lf 125907840311429) (lf 123710025212065) (lf 3244337))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 5436465223) (lf 130307497500845)) (node (node (lf 221203) (lf 117661166649416) (lf 221203) (lf 221203)) (lf 1499191) (lf 14698602707) (lf 1126035161941164210)) (node (lf 120958896832652) (lf 1548461) (lf 1567303803656110156) (lf 3350935)) (node (lf 819750800968704134) (lf 12027736550504854511622) (lf 15436906723) (lf 3162439))) (node (node (node (lf 79791760533807327459983364) (lf 1474612) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446953) (lf 16040845519) (lf 132507192058063)) (node (node (lf 5704687621) (lf 139652339056726) (lf 5704687621) (lf 5704687621)) (lf 106115288719541) (lf 47834326425623) (lf 17114816699)) (node (lf 106113677861009) (lf 35738154827808) (lf 1810637) (lf 3277079)) (node (lf 128105521160357) (lf 44535120453701) (lf 1062975421309026468) (lf 3342673)))) (node (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 647245) (lf 128108608659657)) (node (node (lf 1155085) (lf 131952670539816) (lf 1155085) (lf 1155085)) (lf 132504104607889) (lf 101553901350691461298487312) (lf 62129789599792)) (node (lf 118209782145171) (lf 12685107355) (lf 123709622493337) (lf 140204578824415)) (node (lf 99517413499013) (lf 46734412128261) (lf 1144037465621479630) (lf 3227943))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 6241755149) (lf 62129722662957)) (node (node (lf 1771031555610981269512) (lf 126456051843126) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1482805) (lf 8855446076609906966728) (lf 679987)) (node (lf 972878684850667656) (lf 12685107381) (lf 14967087323) (lf 17248821441)) (node (lf 10846928735012546469894) (lf 1026937276964839556) (lf 123709890896033) (lf 3178813))) (node (node (node (lf 22541666164743) (lf 98966247473176) (lf 22541666164743) (lf 22541666164743)) (lf 16040583343) (lf 7449731143) (lf 69826572574823)) (node (node (lf 3422740499) (lf 131954818023496) (lf 3422740499) (lf 3422740499)) (lf 30239925518358) (lf 1744981) (lf 16577781975)) (node (lf 53330676293657) (lf 140200686117047) (lf 14832853205) (lf 3178765)) (node (lf 26940786663461) (lf 127008023060679) (lf 59930162274341) (lf 3293511))) (node (node (node (lf 110510650499207) (lf 1736788) (lf 110510650499207) (lf 110510650499207)) (lf 91882494582086001678942224) (lf 1712209) (lf 132507191861423)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 106115288719513) (lf 47834259308566) (lf 16846266557)) (node (lf 1351717) (lf 141300197728433) (lf 53332690001999) (lf 3195163)) (node (lf 6789194545579406164104) (lf 360328107062231048) (lf 61029808365607) (lf 3178845)))) (node (node (node (node (lf 4630814725) (lf 3260781) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 1695949) (lf 128108608430249)) (node (node (lf 95117487743109) (lf 109963242962996) (lf 95117487743109) (lf 95117487743109)) (lf 3959857203) (lf 132506252353743) (lf 132507192107185)) (node (lf 963870385950048390) (lf 12550824091) (lf 1008925627905638552) (lf 9445881521099733975230)) (node (lf 1026915284316102788) (lf 11953940565911115702276) (lf 53332690051105) (lf 3162411))) (node (node (node (lf 9597689991) (lf 1179664) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 15906513101) (lf 16175177957)) (node (node (lf 6493974569610265067656) (lf 116561118134336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074917) (lf 6107603027) (lf 2023635)) (node (lf 155037179535378) (lf 12953559221) (lf 14967070875) (lf 3187075)) (node (lf 96218610196615) (lf 43435608825863) (lf 9445746397716005191840) (lf 3309885))) (node (node (node (lf 22541666164741) (lf 116558433779736) (lf 22541666164741) (lf 22541666164741)) (lf 26941189333009) (lf 7449731087) (lf 69826572574767)) (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 990910679573217476) (lf 8523833435)) (node (lf 1297089473536073752) (lf 864796144299327662) (lf 15101305045) (lf 3178773)) (node (lf 26391030841380) (lf 118211393151111) (lf 59380406452260) (lf 3244363))) (node (node (node (lf 84122371432581) (lf 1884262) (lf 84122371432581) (lf 84122371432581)) (lf 132503030849705) (lf 53331750412305) (lf 140203773255855)) (node (node (lf 47830433718279) (lf 131956831289446) (lf 47830433718279) (lf 47830433718279)) (lf 101716973658265) (lf 8191327264458147414166) (lf 140754267373756)) (node (lf 55528894308389) (lf 9445602264933595545760) (lf 69825364418639) (lf 3178785)) (node (lf 8560118009301034123400) (lf 114912455614661) (lf 60480052543526) (lf 3293533))))) (node (node (node (node (node (lf 141838207991812) (lf 3293535) (lf 141838207991812) (lf 141838207991812)) (lf 163831125229612) (lf 119310502109321) (lf 9076870068535266394310)) (node (node (lf 92919001391241) (lf 105564391079976) (lf 92919001391241) (lf 92919001391241)) (lf 97318390276241) (lf 62128917192777) (lf 1974385)) (node (lf 10256777027746147745798) (lf 864792845495894168) (lf 123709622509781) (lf 69827176546398)) (node (lf 10773348927599370608644) (lf 46734412161093) (lf 140202833862875) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 5436448837) (lf 1080992019110461640)) (node (node (lf 96216999387271) (lf 139650057355316) (lf 96216999387271) (lf 96216999387271)) (lf 12282405043) (lf 132506252353741) (lf 9445818464106941382832)) (node (lf 2214797321) (lf 35738221977645) (lf 6376104027) (lf 17249067233)) (node (lf 56628003282983) (lf 125907571875973) (lf 53332622934048) (lf 3326251))) (node (node (node (lf 11208351879) (lf 109960827043856) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 15906480269) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 131954281152576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101167217918116) (lf 14430150867) (lf 1859795)) (node (lf 120957017735308) (lf 12685058221) (lf 53332555817045) (lf 3293443)) (node (lf 127005875364007) (lf 56630687883271) (lf 6913040483) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 131951596797976) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672361) (lf 14027448463) (lf 13503584177088541343790)) (node (node (lf 3556974597) (lf 125358687682646) (lf 3556974597) (lf 3556974597)) (lf 9076626847213796245654) (lf 1761367) (lf 2056411)) (node (lf 12953329809) (lf 4362567728) (lf 14832804045) (lf 3162391)) (node (lf 128104447402149) (lf 1035945575462789254) (lf 1062977070778040516) (lf 3211601)))) (node (node (node (node (lf 9798992004) (lf 3195235) (lf 9798992004) (lf 9798992004)) (lf 12483674284) (lf 8560262138234951729288) (lf 9076870068535266164902)) (node (node (lf 7379382255801213173892) (lf 123156577386536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751733905) (lf 101553901350691461298487368) (lf 62129789829200)) (node (lf 100615582834823) (lf 3959840795) (lf 123709622509721) (lf 69827176546398)) (node (lf 99517145063557) (lf 46734143692805) (lf 140202699612375) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 7315497029) (lf 1080992018976014504)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 123709085524113) (lf 1007667)) (node (lf 828750302635278472) (lf 106115557187765) (lf 8255168603) (lf 141304358772929)) (node (lf 56628540203047) (lf 125908377182341) (lf 141302345490649) (lf 3309873))) (node (node (node (lf 13356032135) (lf 139647641436176) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 6376005711) (lf 15906480301)) (node (node (lf 417811) (lf 123158724870216) (lf 417811) (lf 417811)) (lf 30239992635415) (lf 14430134419) (lf 17114783975)) (node (lf 1318945) (lf 106115691405495) (lf 123709890978005) (lf 3178761)) (node (lf 1035923583082487942) (lf 118211393167559) (lf 1876069) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 1490998) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695639569) (lf 14966972559) (lf 132507192058031)) (node (node (lf 1243022086067339268) (lf 125359358771296) (lf 1243022086067339268) (lf 1243022086067339268)) (lf 101717107974313) (lf 52232641372183) (lf 16846119099)) (node (lf 123705863905425) (lf 106115691421873) (lf 1826911) (lf 3293463)) (node (lf 128104447385737) (lf 40136939708425) (lf 1062977070777794724) (lf 3162451)))) (node (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 745549) (lf 128108608659625)) (node (node (lf 1207006482650996740) (lf 139649252048936) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8855301943827497320616) (lf 123709085573321) (lf 62129655382064)) (node (lf 118209782145159) (lf 16845873339) (lf 119311307448473) (lf 140203773386943)) (node (lf 125906229502117) (lf 55531042021381) (lf 1144036915530088654) (lf 3260711))) (node (node (node (lf 2617434119) (lf 3309947) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 3984911095072614285324) (lf 62129722466349)) (node (node (lf 2951623176328392572936) (lf 131953610063926) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 33538661834789) (lf 8855378520966094717072) (lf 67076786634802)) (node (lf 7969822190145161576584) (lf 12685107381) (lf 16846135515) (lf 141303419248833)) (node (lf 10847144907794660253702) (lf 1630279) (lf 141302345441489) (lf 3195197))) (node (node (node (lf 40133852209159) (lf 100065759117336) (lf 40133852209159) (lf 40133852209159)) (lf 16040452239) (lf 5302181903) (lf 62129856897103)) (node (node (lf 10403111059) (lf 139651399532616) (lf 10403111059) (lf 10403111059)) (lf 3691298838) (lf 6241820755) (lf 16577781943)) (node (lf 53330676293649) (lf 140200686117039) (lf 14832853205) (lf 3244301)) (node (lf 22542605918217) (lf 118210990497927) (lf 59380406698052) (lf 3342663))) (node (node (node (lf 92919001325703) (lf 1753174) (lf 92919001325703) (lf 92919001325703)) (lf 91882494649641645491191824) (lf 53331750412361) (lf 140203773452495)) (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 101717107875993) (lf 51682885550102) (lf 17248919741)) (node (lf 29140078370853) (lf 141300197695649) (lf 69825498701911) (lf 3277083)) (node (lf 8560118009301034123428) (lf 40136872591368) (lf 56631493189671) (lf 3195229)))) (node (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (lf 4094009357) (lf 1794253) (lf 132506789388489)) (node (node (lf 11611021453) (lf 123157382692916) (lf 11611021453) (lf 11611021453)) (lf 3557187603) (lf 123709085573265) (lf 9445818464107210014928)) (node (lf 1253401) (lf 16845856923) (lf 977398781112287384) (lf 9445881521099197104318)) (node (lf 1026919682631049348) (lf 117111747322053) (lf 53332689952801) (lf 3195179))) (node (node (node (lf 10134560903) (lf 92368640737296) (lf 10134560903) (lf 10134560903)) (lf 3154436111) (lf 14832738501) (lf 132507057823949)) (node (node (lf 7674566190327676371080) (lf 117660629778496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32988906012708) (lf 5704933395) (lf 2023603)) (node (lf 14698111123) (lf 12953559221) (lf 14698569883) (lf 3195139)) (node (lf 127005338443943) (lf 56630687899719) (lf 9445746397716005126304) (lf 3326269))) (node (node (node (lf 40133852209157) (lf 117657945423896) (lf 40133852209157) (lf 40133852209157)) (lf 62125695688745) (lf 4058707078566841466894) (lf 69826438291535)) (node (node (lf 945853788618670227) (lf 126458065109076) (lf 945853788618670227) (lf 945853788618670227)) (lf 105015642742935) (lf 120960776315090) (lf 8523833403)) (node (lf 1297089473536073744) (lf 1144019871287689390) (lf 15101305045) (lf 3195157)) (node (lf 22542538801160) (lf 127007486173319) (lf 130307766132933) (lf 3260747))) (node (node (node (lf 110510650499205) (lf 1966192) (lf 110510650499205) (lf 110510650499205)) (lf 106114751783057) (lf 53331750395977) (lf 1144046262788341966)) (node (node (lf 47832447000599) (lf 139653412798566) (lf 47832447000599) (lf 47832447000599)) (lf 106115288604825) (lf 9076798002144061571222) (lf 137454792966332)) (node (lf 55528088969221) (lf 9445602264933595480224) (lf 12913153249393756520526) (lf 3211553)) (node (lf 8560118009301034107016) (lf 119310502125765) (lf 56631426072614) (lf 3342685))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 8560262142083443769540) (lf 9076870068535266394278)) (node (node (lf 110511187435657) (lf 109962437656616) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833321) (lf 53331750363153) (lf 62129856946257)) (node (lf 10256777044238822162438) (lf 864792845361676440) (lf 119311441764553) (lf 8523825262)) (node (lf 99517413531813) (lf 55530505183301) (lf 123710025162959) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3260783) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 6241787981) (lf 1080992019110461608)) (node (node (lf 113809185431687) (lf 105565330604086) (lf 113809185431687) (lf 113809185431687)) (lf 12550840499) (lf 123709085556881) (lf 9445818463007429755056)) (node (lf 17593863946248) (lf 1423172670715281452) (lf 6241869907) (lf 17249067201)) (node (lf 30239321546759) (lf 125908377247941) (lf 53332622835744) (lf 3178801))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 8707854109071898083468) (lf 15906676941)) (node (node (lf 1204243) (lf 139650862661696) (lf 1204243) (lf 1204243)) (lf 103366241173668) (lf 14698586323) (lf 1859763)) (node (lf 120958896832666) (lf 12685058221) (lf 53332555767885) (lf 3318163)) (node (lf 127005338427527) (lf 12027664488512367419398) (lf 194620404039779) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 139648178307096) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446957) (lf 14966972615) (lf 13503584176538181550126)) (node (node (lf 5704458245) (lf 126458199326806) (lf 5704458245) (lf 5704458245)) (lf 9076653869361651826838) (lf 52232641470535) (lf 2056379)) (node (lf 15100813457) (lf 4362567712) (lf 14832804045) (lf 3211543)) (node (lf 101716705222821) (lf 1035945575865442438) (lf 1062977070778040484) (lf 3244369)))) (node (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 8560262142083443769480) (lf 9076870067985174806694)) (node (node (lf 7379454313395251101828) (lf 125355600674856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607913) (lf 101553310987325458780586000) (lf 62129789829168)) (node (lf 118207768879239) (lf 549472143847866394) (lf 119311441666201) (lf 141304358887615)) (node (lf 125906229469349) (lf 55530236715013) (lf 140202699579599) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 5167947789) (lf 1941613)) (node (node (lf 44532435656713) (lf 123157516910646) (lf 44532435656713) (lf 44532435656713)) (lf 12550824083) (lf 132505178546321) (lf 811091)) (node (lf 972865490711134344) (lf 12953559227) (lf 6376087579) (lf 17248952545)) (node (lf 56628003266567) (lf 954875284611965060) (lf 123710025179297) (lf 3326257))) (node (node (node (lf 7305658333200028598407) (lf 1245208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 7449747535) (lf 1080994217999302828)) (node (node (lf 679955) (lf 125357748158536) (lf 679955) (lf 679955)) (lf 3691397158) (lf 14698569875) (lf 17114783959)) (node (lf 35736342700049) (lf 140200686117051) (lf 15101305051) (lf 3211529)) (node (lf 1035927981531652230) (lf 127007486189767) (lf 59930162520133) (lf 3227975))) (node (node (node (lf 79791760605869319544422404) (lf 1572928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 62126769446929) (lf 16040714383) (lf 140203907735759)) (node (node (lf 1243039678253383684) (lf 126458870415456) (lf 1243039678253383684) (lf 1243039678253383684)) (lf 101717107974297) (lf 51682885648454) (lf 17249034429)) (node (lf 123708011454617) (lf 106115691421857) (lf 53332690034775) (lf 3326231)) (node (lf 128105521225897) (lf 44535120453641) (lf 1892455) (lf 3277139)))) (node (node (node (node (lf 303109) (lf 3195245) (lf 303109) (lf 303109)) (lf 4094009381) (lf 745551) (lf 132506789404873)) (node (node (lf 1207006484530044932) (lf 100067638165556) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1466419) (lf 132505178595529) (lf 141303419363565)) (node (lf 819738705199775878) (lf 12819325083) (lf 123709622395033) (lf 9445881521099734106334)) (node (lf 125906229436549) (lf 11953868503918762827780) (lf 1843297) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3342715) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 14027432133) (lf 1639371844329504812)) (node (node (lf 2951695233922430500872) (lf 139650191573046) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 4094074931) (lf 1728595) (lf 2056439)) (node (lf 972878685320454280) (lf 1548475) (lf 14832853147) (lf 1157564758318907584)) (node (lf 10847144912193109417990) (lf 47834058006599) (lf 9445746397716005191888) (lf 3244349))) (node (node (node (lf 40134925950983) (lf 105563317338136) (lf 40134925950983) (lf 40134925950983)) (lf 1450033) (lf 7449862223) (lf 62129856897071)) (node (node (lf 12013723795) (lf 117661971955796) (lf 12013723795) (lf 12013723795)) (lf 105015777091751) (lf 6241820741) (lf 16577650871)) (node (lf 1297071879269580816) (lf 140200551866551) (lf 1810651) (lf 3211535)) (node (lf 26940786663433) (lf 127007083520135) (lf 59380406698020) (lf 3162443))) (node (node (node (lf 110511187370119) (lf 1835104) (lf 110511187370119) (lf 110511187370119)) (lf 106114751783081) (lf 62127843434569) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 131956697071716) (lf 47830433718291) (lf 47830433718291)) (lf 106115288703145) (lf 118211661586583) (lf 140754267504860)) (node (lf 55528357437477) (lf 7121298999747529801888) (lf 69825498701903) (lf 3293467)) (node (lf 8560081976655523119240) (lf 43985364631560) (lf 61029808136231) (lf 3244381)))) (node (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 1794255) (lf 132506789388457)) (node (node (lf 13758505101) (lf 125356405981236) (lf 13758505101) (lf 13758505101)) (lf 3959873587) (lf 132505178595473) (lf 9445818464107210014896)) (node (lf 2214797335) (lf 9224227824150620029082) (lf 1008925627905540248) (lf 9445881518900173848766)) (node (lf 1368103) (lf 125907840344261) (lf 53332555735073) (lf 3244331))) (node (node (node (lf 11208302727) (lf 98965710602256) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 15906480325) (lf 132507057823917)) (node (node (lf 7674638247921714299016) (lf 123158187999296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103916265447589) (lf 6107619411) (lf 2056419)) (node (lf 119859250946194) (lf 12953559213) (lf 16846119067) (lf 3227907)) (node (lf 100616656707719) (lf 47833655336967) (lf 9445746397715736690848) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 123155503644696) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446959) (lf 14027448519) (lf 69826438291503)) (node (node (lf 3556974611) (lf 131955623329876) (lf 3556974611) (lf 3556974611)) (lf 7010591510958326464662) (lf 118761551708356) (lf 8255135803)) (node (lf 10805780625) (lf 1581121) (lf 15101305037) (lf 3227925)) (node (lf 26391030841352) (lf 127008023044231) (lf 130307766132901) (lf 3293515))) (node (node (node (lf 92919001325701) (lf 2080894) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607919) (lf 62127843418185) (lf 1080995317645164718)) (node (node (lf 47832446984211) (lf 139654083887216) (lf 47832446984211) (lf 47832446984211)) (lf 864792845495992488) (lf 9076770979996205891734) (lf 140753327849660)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 12913288357932669026382) (lf 3244321)) (node (lf 385069) (lf 119311039013063) (lf 60480052314150) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ba480c3bd09dd 0xb9a481c3c30ae6 0x108216fc2df0d7a 0xea428f82e78b1a) (w 0x241627084dd0746 0x241426284c70b21 0x64c1a282c88b23 0x241e15282e2920b)) (q (w 0x13c2484c18d0591 0xd54106490b8972 0x1aac384490d869e 0x244622080a0921f) (w 0x244e19d82f90585 0x2456367858f09f1 0xb3a48bc3bd09e9 0x1e7c0c182050342))) (q (q (w 0x1cfc39d87410f0a 0x181a48cc0050e72 0x1c1a48dc6bd0d8e 0x61c327491d8ca6) (w 0x1b2421f82c7031e 0x1aec3608716923f 0x248e26384dc9243 0x5140a58313027d)) (q (w 0xc4e35682d0828b 0x1372492c6b309e1 0xb42493c6f70d82 0x1b8c37b49298532) (w 0x24b636784fc9257 0x24be16381e90585 0x13ee27d86bb0a01 0x1e52280c587079a)))) (q (q (q (w 0xbe444247959052 0x17142fc493185f6 0x1b8c39386fa9267 0x24de31d892a926b) (w 0x24e64498895111e 0x206a49dc8330fb1 0x5bc43b481b9052 0x24fe37186fa927b)) (q (w 0x16ea4a0c33d1269 0xd1c37d49438e5a 0x23624a2c7250dc6 0x23224a3c8cd0a2a) (w 0x251e4a385170a26 0x2526466850f11c5 0x252428685171195 0x252e0b7886e9293))) (q (q (w 0x1762027c3d5009d 0xbd4453494d8d5e 0xbf4441494f910a 0x215a4a7c94f05e6) (w 0x253c42a885105e2 0x254e1e9860a92a3 0x1c124aac3d309fd 0x256627789578d56)) (q (w 0x24c442882f710ad 0x25761ce84da92b7 0x257e45c8517117d 0x258646a851711e5) (w 0x258e438851710ed 0x13ea4b2c6e30df1 0x1c9449f496787aa 0x1dce419877292d3))))) (q (q (q (q (w 0x584437496b8ffe 0x25be35e82c292db 0x21a24b8c2830419 0x25d6437897385fa) (w 0xe0211ec23d059d 0x111437e4977851e 0x25ee25585c092f3 0x150c4bec62f0df9)) (q (w 0x260631d86fe92ff 0x1be23a3c7470ed9 0xbf4440476d8d86 0x1f7a498c9311132) (w 0x81420c87a3100e 0x2616338820c9307 0xb0a4c3c1bf05c9 0x116c4ac49898552))) (q (q (w 0xf54006445b88aa 0x263619e86fa9317 0x1e96102874b0f49 0x17624c7c6d105c5) (w 0xd2437d49918d62 0x2656373820c9327 0x13723b4c82f0ed1 0xbd444b49978ad2)) (q (w 0xbbc44149999102 0x103a4ccc99905f6 0x1dba4cdc40d086e 0x894106476f8e96) (w 0x267e32086fe933b 0x159c27149a18ad6 0x1b8c4c949a3873a 0x269e156800c934b)))) (q (q (q (w 0xb7a4d4c3490585 0xd5c10649ab8372 0xb1c36484e086af 0x26be0c783a1135b) (w 0x17624d8c28f03f9 0x58445f49b38b8a 0x58c43b49b582c6 0x26e631786fe936f)) (q (w 0x4ba4b3c58312cd 0x1cc41c049bb82c6 0x1b6c38449bd851e 0x1aec36482e4937f) (w 0x270e37285409383 0xb924e2c55f0b6d 0xa5c17249c78da2 0x1e8e3d182049393))) (q (q (w 0x264a4e5c6530e15 0x4f42a049cd8ac6 0x194c2fc49cf899e 0xa1c35349d18b8a) (w 0x243c27849d38c86 0x275e0b0813693ab 0x2766087810b0019 0x1b5c17249db90ea)) (q (w 0x26a615289a893bb 0x277e08681090019 0x2786311828f03f5 0xe024f1c9df116d) (w 0x232a4f2c1610686 0x4ba4f3c3d9079e 0x5341b549e9810e 0x27b61d085e893d7)))))) (q (q (q (q (q (w 0x208a4f7c6ed0d95 0x198c4f8c4191276 0x27d6356870893e7 0x27e62ba89f7859e) (w 0x20e24fdc6e30e2d 0x20bc39f49fd80ca 0x2806002879f13ff 0x280e19a83470419)) (q (w 0x106400289ff0fb5 0x281614c82bc93ff 0x13ba503c82f0fb5 0x191c2f24a098aea) (w 0x283632385e69417 0x283e15786e70d95 0x832508c299059d 0x1762509c3370696))) (q (q (w 0x1d2c3a44a1582f6 0x1d2e15480dc8e93 0x10643a988310fad 0x1abc2ea4a17812e) (w 0xaac3654a1989b2 0x28760bd81da9437 0x13ba50fc2ab0419 0x32c09c4a218972)) (q (w 0x288e37286ca8273 0x1362512c34d06f5 0xe2c45c4a278d66 0x12142d44a299182) (w 0x1a94114869c9457 0x28be375820c945b 0x77a518c0fd09e9 0x3cc0934a3384d6)))) (q (q (q (w 0x28de1c584d8946b 0x1251cc4730b51 0x49a39fc7410e7e 0x19c1fa474180c2) (w 0x226c1c5889e9477 0x28fe3d2882c947b 0x2906458838b1151 0xb8a521c4730d41)) (q (w 0xb0250fc1c5143e 0x6f41064a45854a 0x292624283f6948f 0xa341bb4a4b80ce) (w 0x28065008204949b 0xfc2527c4870b51 0x1e7c1024a51890a 0x294e35882ce8f3f))) (q (q (w 0x106252ac6a90ba9 0xcb410647db8fb6 0x2966199820c94af 0xb1a52dc38b07e1) (w 0x9ac50e4a5d8d86 0x298611582c294bf 0x298e242848b1089 0xb1a532c0990295)) (q (w 0x18c41e4a67852e 0x19242f34a6980ce 0x29b62a384d894d7 0x1ce639d87390009) (w 0x1c6239dc0f9024d 0xeb42f44a6f8dc6 0x29ce19d82c294e3 0x1dc253ac17b03b9))))) (q (q (q (q (w 0x19c53a47719062 0x222c2ba889494ef 0x132415686ca94f3 0x229c0e0888494f7) (w 0x30c04f84b294fb 0x2f253fc15f0176 0x131427e4a8180f6 0xc7418d86ca9507)) (q (w 0xc76028812c8637 0x24ee20c893b0ffd 0x2645404a858b02 0x2a1e04581369503) (w 0x20ea544c26906d5 0xce452b4a8b84de 0x2a361c184e294af 0xd9a547c4c509bd))) (q (q (w 0x1ac42eb4a91829a 0x1a9421d869e9527 0x2a5e12680aa952b 0x17e254cc06703bd) (w 0x2a762798a9b8d5e 0x1be436182250581 0x194c3824a9f8452 0xd7410482949543)) (q (w 0xd441064aa3848a 0x1c08c4aa5869a 0x19dc1064aa78012 0x2aae2c384f89553) (w 0xdec113832f0419 0x160c27c4aad86fe 0x133427f4aaf8996 0xb22558c6d70226)))) (q (q (q (w 0x13fa559c381044a 0x21122d7c5030b5e 0x83255ac06700c2 0x17aa197c32f067e) (w 0x17142fd4ab78706 0x1f0e41987c29573 0x1341724abb8fca 0x11a43404abd8096)) (q (w 0x2b0635785fc957f 0xcba561c5c90c0d 0x2b161bf838106a2 0x9fc106832f1449) (w 0x17e2512cac50516 0x12842e04ac58d52 0xfbc3494ac78abe 0x126c2c385be9593))) (q (q (w 0x160c2a885ba9597 0x2b3e0408136959b 0x1944568c3b50c1d 0x2b56025860e95a7) (w 0x19456bc48907f1 0x2b6e121837e95b3 0x1bec56ec6c30585 0x2b8626c854315bf)) (q (w 0xb82571c3b50c15 0x12dc2794ae5838a 0x17141de85fc95cf 0x2bae56084f295d3) (w 0x832576c3b50bf9 0xd4c1704aef869a 0x14145414af18da2 0x2bd61c185d895e7))))))) (q (q (q (q (q (q (w 0x13ba57bc01f0591 0x72a560c3bd1582 0x2be612582dd0092 0x234a57dc63b0df1) (w 0x13ca57ec8e9077a 0x1ccc4e64aff877a 0x2676122899c9603 0x2672581c0410c15)) (q (w 0xe0416182c9054e 0x2c1e366860a960b 0xb12584c38307f1 0x92438c4b0b8d8e) (w 0x2c3e486837f161b 0x12588c43b0b81 0x1b4c30547498e92 0xfe2589c5c90c22))) (q (q (w 0x2b6c1704b1580ca 0x7241724adb86a2 0x2c661a88a56962f 0x2c6e47f826d1099) (w 0xd5a1aec31106b9 0x65c162435786b2 0x2c7e12782e0963b 0x1b4437183590e32)) (q (w 0x241c12582e49643 0x1b545724b23854a 0x2c961da84ee95cb 0xd764838b2306b9) (w 0xb12593c3d7081d 0x194c3474a6194c2 0x9ac134884a9653 0x2cb612182de9657)))) (q (q (q (w 0x52a597c357120d 0x17142fe4b318046 0x2cd636c86fc9667 0xd741614b378c5e) (w 0x1b44597435d854a 0x2ce611786fe965f 0x241e1a986d1120d 0x2c861528b211405)) (q (w 0x66a59dca2f0e31 0x9b44224b3d8742 0x156c26e4b3f91a6 0x18f41cf85e49683) (w 0xcbc1248a6e9687 0x2d1e2e48604968b 0x2cb61a88b2d06fd 0x23125a4c6510c1d))) (q (q (w 0x28ba5a5c84304da 0x2d3638f871b0ce2 0xe6420c8a070f89 0xcf4582837a940f) (w 0x1c7435b871e960b 0x8c116819a8e3b 0x1c7e0128910845b 0x1402022c045152d)) (q (w 0xbac48345018a16 0x24462848a8e920f 0x2a0254bc2f913ad 0xd1c54f4a8182be) (w 0x287e36a8a1e953f 0x2d1222dc57b08b5 0x1d14002437386e6 0x1cf639e80048e8b))))) (q (q (q (q (w 0x812002c7430009 0x1e7410247438f36 0x8163d082048f37 0x1062151c7b10545) (w 0x1f6420c479d8fae 0x1ec63ee84188f43 0x10623ebc7df0831 0x1fbc26144198fc2)) (q (w 0x1f763f884c28fb3 0x171a261c7ed0985 0x204c2e347df901e 0x1fb640685c68fc3) (w 0x171a3f7c8110b8d 0x20dc37045c79016 0x1b8641a86e08fe3 0x1e3a3b2c8310ec9))) (q (q (w 0x20c43e5478f9062 0x202e41888208f97 0x1e723a1c8310e85 0x20c4261479d9062) (w 0x171e41885c68987 0x1e1a3aec8330eb9 0x20cc3da47879066 0x1fd641987f48f6b)) (q (w 0x1cf2406c833102d 0x20cc3cd473d9066 0x1e8641987a08f37 0x1d423f6c8330fd9) (w 0x20bc3af4751905e 0x1e2641787888ebf 0x1f123c9c82f0f25 0x20bc3e747c5905e)))) (q (q (q (w 0x1f7e41787de8f9f 0x1f42407c829104d 0x20a400247d19052 0x8164148204800b) (w 0x1dda3d8c8290f61 0x201c3e34777900e 0x1f4e40387d28f8f 0x1fea3f4c8070fd1)) (q (w 0x201c40247fb900e 0x1d164038744900b 0x1d623ebc8070fad 0x1efc3c647598f7e) (w 0x1de63df87788f1b 0x1d8a3ccc7bf0f31 0x1efc3de47638f7e 0x1e0e3df87828f7b))) (q (q (w 0xb7a3d7c7bf0f5d 0xdb41b947bf943e 0x2484337842086db 0x201e0bd85da86e7) (w 0x20460bd89910579 0xdcc409c58b0841 0x137449384c70c82 0xe8c00643738ab6)) (q (w 0x156c26e84e30992 0x298400f819a902f 0xe942084821858a 0x182a413c61d0956) (w 0x20be0e088298daa 0x1bea409c5851025 0x20ce32788318462 0x1374271843f0d82)))))) (q (q (q (q (q (w 0x20de2ad8835924e 0x26460c782a90589 0x103a50fc357131d 0x260a5a2c4ab0c46) (w 0x175c2ec8215085a 0x226c1de88a0969f 0x1c6c129835a96a3 0x1cfa1adc6e313f6)) (q (w 0x13c427a84c1077e 0x228c32988a096a7 0x23e41c588d496ab 0x2d66137836896af) (w 0xa945adc18d0589 0x20ce41986f696bb 0x325afc49b0b6d 0x5ec15e4b618992))) (q (q (w 0xdb41aa837e96c7 0xa24577436d865e 0x2bbe1c0837b04fa 0x9f45b2c35106fd) (w 0x1382577caef065e 0xdb41bd4b678706 0x183c328870686db 0xb425b4c6bf0db2)) (q (w 0x54c5154b6b852e 0x91412880ba96db 0x2dc6116814a96df 0x12ec4ff4b738592) (w 0x12141fc4b75897a 0x2de624085a896ef 0x1abc16481730bb1 0x8bc3274b7b89b2)))) (q (q (q (w 0x26525bfc44316fb 0x265637f86fb0452 0x2e060d281ab1401 0x1a3a5c1c6e30e35) (w 0x2594537862f0ca2 0x2e1e15382c2970b 0x2e26144827d0419 0x26fa5c5c0f50e7d)) (q (w 0x120420c4b8d8ae2 0x2e463a48b8f88f2 0x1bf2068c0d10275 0xb1c3278b938d86) (w 0x52c116809d013e 0x2e5e318868c972b 0x41a5ccc1a91571 0x1a525cdc0050ed6))) (q (q (w 0x27fa4bfc5a912fe 0x1b3c5c24b9d81ea 0x2e7e36c86fa970b 0x5f45d0c29f1401) (w 0xdaa5d1c1dd059e 0x4e42984ba584d6 0x1dd45c784bb0db6 0x1daa09cc2050f4a)) (q (w 0xd45cd4ba7800a 0x49c0ef80e701c2 0x2eae175886c9753 0x21fa5d6c1651081) (w 0x2940064baf8e4e 0x29e0538420814b 0x1ab45d8c11f05a1 0x2dae5b582c69767))))) (q (q (q (q (w 0x207431c4bb5823e 0x5cc5da4bb78fae 0x13625dcc12503c2 0x3e43a44bbb96ea) (w 0x2ef609380e701c2 0x2ef402d80530e91 0x15dc20c4bbf81c2 0x2e3c2d485a70a8e)) (q (w 0x2f0e5c68bbf1783 0x3d45e2c2a105a1 0x2f265dc8bc2978f 0x4e407381770731) (w 0x1b7426c865b0f8a 0x243c38587db03c2 0x11e424081250e12 0x2e342cf859d090a))) (q (q (w 0x166c513830e8273 0x1b7400187090276 0x1ef43d281b70656 0x174c20c87790f32) (w 0x77c10d8b8d0c62 0x196c43c812503c2 0x1a5434986530cb2 0x4e61af82b30272)) (q (w 0x16c02980e10e91 0x4e45c68bc11752 0xc3a09cc8731792 0x6843cf4a278276) (w 0x1c9c09c887e9783 0x2f2e2a284d89793 0x2f362a285710b49 0x26e25e7c6cf1705)))) (q (q (q (w 0x16a434a89b98a86 0x2e165c2887e97a3 0x77c16685d10d69 0x1e8a5e9c12703c2) (w 0x6840ea85d70c66 0xb4416a86b1053e 0x2f4c02981210e8a 0x136429680e70732)) (q (w 0x2e3c2a284bb0b4a 0x2efc24284810f92 0x2ee65e38bb917a2 0x2f46436835310fd) (w 0x29125c2cbb9170a 0x2ee44568bd385d6 0x1bec221864f045e 0x2e1447586e312ca))) (q (q (w 0x2f2443986850272 0x2e16221864e8273 0x21ba5dcc6b305a1 0x5cc1634bc982a6) (w 0x2f5e1b4886e97ab 0x1bea09cc1391792 0x8143dc4bd98dce 0x2de25eec32917b7)) (q (w 0x8cc38f4b798a8e 0x1bf40a584e1172a 0x8b41634bdf8ad2 0x2e525f0c5690296) (w 0x5445f1c83b0ad2 0x2f960e88685029a 0x2f7e5f086c317bd 0x3c407c80050ec1)))))))) (q (q (q (q (q (q (q (w 0x49c0f08bc7002e 0x5942838ab48ec3 0x7442b48bdf09ba 0x1a141598761098a) (w 0x5f41cb476189a6 0xb0a5f0c5d50bae 0x21b25f3c2a505d6 0x4e45f28be70ec2)) (q (w 0x7442628bde8ec3 0x9c1d84bdf8d0a 0x141c21f82c717d3 0x1bfc26e84e10d86) (w 0x2fae26285690df6 0x2faa5f6c56d0e11 0x4e434285970e6e 0x150c2c84bef8ec2))) (q (q (w 0x15b408a85a5001a 0x13e427f89151562 0xa9436585cb07a6 0x47445c88a70a0e) (w 0x164636784c50b2e 0x2fc60b982a5058d 0xb24283843f17d1 0x15a437e84dd09c2)) (q (w 0x1b8c26282cb060a 0x2fcc1b4859097e7 0x25fc24281d1023a 0x2f943b08bef0dc6) (w 0x1bea09cc8750272 0xf3448a45918886 0x25762b2895c8ec3 0x1c1209cc3490271)))) (q (q (q (w 0x2f963468b37966e 0xfe25f7c6ad059d 0xb4a5f9c0670716 0x69c5d04bf5834e) (w 0x2f1c16a82d101ce 0x26403e80c49743 0x21bc393837c97ef 0x1c9c5c14bf990fe)) (q (w 0x97408f8ba097f7 0x18bc3464bfd84ca 0x300617582e297ff 0x21b4601c2eb1351) (w 0x2ff4603c86f180b 0x2ff6439813904d6 0x20ea604c26b180d 0x30361368c0b82ca))) (q (q (w 0x3034607c26b10dd 0x304649a887e981b 0x1082609c5a90a86 0x15ac43d8c158cea) (w 0x1c9c49a8b990e2e 0x21e42b686e30d9e 0x148c2a285a510fe 0x304c3448bbf171e)) (q (w 0x3024135886f1786 0x21d45fe88730272 0x3e45c54bc38692 0x3c25fec2d31717) (w 0x7740be8bfd0542 0x19c0934bfd8ebe 0x172c15486ca9813 0xf5447e81170dc6))))) (q (q (q (q (w 0x141c27c84fd07a6 0x2f7c43a4c13898a 0x141c4cb4bc39786 0x4e46068bc297bf) (w 0x2f0c19e8c0e9787 0x54c1b441398272 0x110401283b09787 0x303e0a584e1181b)) (q (w 0x22e460bc50709b9 0xa7c35a4c19898a 0x30763a2878a9837 0x1b3c3904c1f830a) (w 0x2e82611c90d1843 0x8ec3834ba1842a 0x3843598a26984b 0x1e84195839109b2))) (q (q (w 0x1ea43b987b50f36 0x8541598c2504ea 0x21f2513c15102a6 0x1b6437c8c278e62) (w 0x15c45134c298692 0x18bc2d08c290aee 0x30a611d870a944f 0x207c3d78c2b84ea)) (q (w 0x289c214859d0c6e 0x289e0a88153042a 0x21fc616c72712c9 0x21bc1a4862f144e) (w 0xd439c4a2782a6 0x3842e9812703ba 0x124426c806101ce 0x20743ce87e90976)))) (q (q (q (w 0x10a42268637102a 0x289c617c5a90b4a 0x2ed2513c3e9042a 0x194435186430336) (w 0x12bc5fb8bb30e0e 0x21f4603883b0e62 0x54c1a4814d03a2 0x190c6164bb382a2)) (q (w 0x21f45fc887f121a 0xd240a9814d1766 0x1a8a5d9c15310de 0x10625fcc7070ca2) (w 0x30c65e6886d177e 0x30b4321890d179d 0x21f443f8c338e62 0x15b41c88c031862))) (q (q (w 0x1f92618c349089a 0x2fc40ee4c358f42 0x1d245df8035114e 0x9a409380e10832) (w 0x2fc661a849100c2 0xb2416382a50609 0x49c01a81dc986f 0xc3c3d14c3980a6)) (q (w 0x9a4131825b0656 0x1d143dc87eb0922 0x1ac461c80050e92 0x38461b81730bae) (w 0x30c45f8852f0a5a 0x744159811d0692 0x28641ca839107d2 0x16a42d2844d144e)))))) (q (q (q (q (q (w 0x289e09c82571766 0x21c25f8cc350921 0x20343d44c3197e6 0x10a461dc2750c6e) (w 0xe2c4384c3d842a 0x47c16a4c3f9432 0x301c61f8c3d0472 0x301e0a881531862)) (q (w 0x30c63ce88150c6d 0x28da620c2150852 0x8546208c2f0976 0x30fc2d485a5089a) (w 0x289e09c8a27180e 0x2faa603c05b03b9 0xcf44398be30e62 0x2fae0a8814d17c7))) (q (q (w 0x54c45d85691831 0x2f8a5f5c3e917d6 0x30660a8814d03a2 0x13142b48349181d) (w 0x54c0a68c191176 0x30be10a8c309833 0x30fe11c8bef1849 0x7742e280390795)) (q (w 0x9d41008211169e 0x1e843d487cd187e 0x1c12621c4510ae2 0x311635485c50cc6) (w 0x9d41008211169e 0x311e3d087a91046 0x9d4624c7430f4d 0x313600c85da9897)))) (q (q (q (w 0x289c0e88beb1831 0x1ac40e982ce97d7 0x13e260cc5d50bb6 0x21ec627c6d307a6) (w 0x2fc421285d50b8a 0x21cc26285071882 0xfa4226856d0ae2 0x314e10a863698a3)) (q (w 0x21cc43f86cf1825 0x20346298be10b8a 0x15b424887e50f86 0x4745f383e9089a) (w 0x304c4394c55867a 0x5cc16386bd054a 0x10a42ea85db0b8a 0x4746288c55084a))) (q (q (w 0x1082609c33d0ada 0x13ec2a98c51879a 0x1314283895d09ba 0xa7c1674c559156) (w 0xe5c3a487c898af 0x5f44ff4c598032 0x3e46188c590bb6 0x2f7a62dc5710192)) (q (w 0x30b44708bdf898a 0x3c262ec33d0c5e 0x5f462fc7390eb6 0x316c62e8c590bb6) (w 0x3245f38c5501f2 0x98c241812701e6 0xacc19e8c1300c2 0x16a42d2844d0ada))))) (q (q (q (q (w 0x141c27e4c1387d2 0x31864398c5d898a 0x306462a4c638dae 0x76409380f318c6) (w 0x2fc421284290bb6 0x1b5c62a4c6387d2 0x22ec0798c5b18ba 0x9a41318483024e)) (q (w 0x15b42b88c6300c2 0x27ea62ac3e9089a 0x31963348c638e46 0x22d445988b70da6) (w 0x31a633489fa98cf 0x21fc43e8c6510f5 0x2f842e28c670dae 0x1f943e1880d18a6))) (q (q (w 0xfa4226856d0922 0x1b5c0798c6098cb 0x17140ec8c67024e 0x109421485d50bb6) (w 0xb4a630c56d18ca 0x3132632c12703ae 0x3e439e8c4d82fa 0x2f843588c6501ea)) (q (w 0x1f943e1880d18a6 0x1ffc2c04c678922 0x319407a80f90e7a 0x17542ed86b102fa) (w 0x319c20a84250852 0x31861f4844d18c2 0x231c07986cf18b9 0x18413481271176)))) (q (q (q (w 0x4e46098c5518c2 0x16942b685a9144e 0xe3c51d4c1397d6 0x3e420c8c430e92) (w 0x2fc403381270192 0x21c2621c571089a 0xd7c4368c4308fa 0x22a2621c33d17ce)) (q (w 0x98c241812718b6 0x2f9c6218061090e 0x22d2621c33d089a 0x2f9c62ac8b71866) (w 0x1d2262dc33d0ada 0x8e440f81dd02fa 0xd7c10a8c3d0c6e 0x299e0b98a6698c3))) (q (q (w 0x31b62eb8c6b8d6a 0x1f52637c38f18bd 0x5f41e58c718e92 0x171463785db1476) (w 0x2a14295852d18da 0x49c06480f918c2 0x11341598c6700ce 0x10a460c4c61867a)) (q (w 0x316c6308c6d884a 0x2cfc61988d498b7 0x310c62d80ad090e 0x16942b685a9067a) (w 0x41c3b78418967f 0x8dc13a4c339872 0xd9c3ce820d0f4e 0x30dc1908347066a))))))) (q (q (q (q (q (q (w 0x32461981730422 0x21c4033847d024e 0x113409c81d1023a 0x109460c4c438ae2) (w 0x27fa62dcbf11882 0x32407c8c19071e 0x19c23e81271882 0x113409c8c4318b6)) (q (w 0x121c45c4c198ae2 0x19a42e54c4184d2 0x1c8c4fd82a50d96 0x310e26286e30d9e) (w 0x234c46488d51152 0xdc2e98a3a98b7 0x20543b281071872 0x49c06482150c6e))) (q (q (w 0x1c8c5e74c6180ce 0x229c62188c698e7 0x2e9a621c8bb118a 0x30e42ed8107071e) (w 0x31d603381270192 0x30dc63bc32106cd 0x310c63a8c7982e6 0x47462d847d18c2)) (q (w 0x30642b6813903a2 0x31b46334c439882 0x8dc501896498b7 0x231461e88c70e46) (w 0xe3c39c4c618c5e 0x19945cc83cb1476 0x1f2c4058c6104b2 0x113410a8637102a)))) (q (q (q (w 0x19c09380f90192 0x19a45cc88c29017 0x1c8c36789fb0ca2 0x176a630c8c5118e) (w 0x2e8a636c0c918de 0x9641308c6d03a6 0x32407c880b18c2 0x316c033847d024e)) (q (w 0x2cfc6208c191886 0x289c09c82b31826 0x16a42d2844d0ada 0x198c383480b97d6) (w 0x2cfe35885fc944f 0x2e8e08a81130019 0xb525f5c7af0831 0xc2435a4c138472))) (q (q (w 0x22a462e88aa9833 0x310e3e387ac9883 0x30da55dcabb0921 0xdc2fe4c5b82e6) (w 0x8ec11c8ab898bb 0x31b62e285d698c3 0x1144637c4570bf1 0x49c064874898eb)) (q (w 0x317263dc1d902fa 0x1cfc3d54c5d806a 0x1ac461e85d698fb 0x49c6328c1303b2) (w 0x3206212839698ff 0x176c641c42918a5 0x1d2440c87c91902 0x19a43524c858e7e))))) (q (q (q (q (w 0x32262e285d4990f 0x322e0db806703b9 0x207c39c8c7b180d 0x280c1634c07902a) (w 0x2912647c2a5191b 0x1082648c2eb067a 0x315429984430b1e 0x22dc19e893512ca)) (q (w 0x1cc445a4c55914e 0x151c0784c93914e 0x9d43d4875d0f42 0x323c09382370192) (w 0x5cc10881d902fa 0x10c46184c958566 0x325e5a785d70402 0x326621584310bb5))) (q (q (w 0x1fe464dc0e10a95 0x32763ed87b10e7e 0x1aa44158c25144d 0x30bc63685d70fae) (w 0x14942cd8c951932 0x10cc50b4c958aee 0x5f45cd8033016a 0x326461940338192)) (q (w 0x98c09380c90066 0x14942bb8c9500c2 0x1c22019c59b0b32 0x8446258a178dba) (w 0x85461d4c339852 0x325635487089877 0x326461d8c9f8bae 0x4e40a88c331877)))) (q (q (q (w 0x322c6404ca19852 0x20b42a287c30f32 0x113c3318c471046 0x176c35480190e0a) (w 0x30cc61c8c6d0bae 0x169c2138c29187a 0x305e2628c169867 0xbac623c349186d)) (q (w 0x74408e8c8f1646 0x18409380f30dae 0x1c243548c969917 0x11ec6458173171a) (w 0x30a465085a71866 0x4e44058c930066 0x3e407a873c991f 0x9d409387a9192f))) (q (q (w 0x328e10881d902fa 0x1ac400c8b9d18c9 0x326461785d70bb6 0x10cc04b4b9d9872) (w 0x1d5c3a980a3016a 0x3e407a873d0e72 0x7640be8ca3024e 0x14942bb8b9d0422)) (q (w 0x1752632c59b0b32 0x2ff435884d71742 0x1eac0e981d905a6 0x1ea464b821104ea) (w 0x30ec108817d04ea 0x198a0eccc3f02a2 0x1cfc3828825089e 0x30e407a86a90032)))))) (q (q (q (q (q (w 0x31fc63685d70bb6 0x2e8661f8c3d1946 0x2f865f084d70ba9 0x1f244168c83188a) (w 0x109c0e98c7b180e 0x2ff45c68b9c97fb 0x49c07c80f5173b 0x2e84030848708f6)) (q (w 0x30fc63281d90b4e 0x202c09c82b3191e 0x202c2cd8ca083b3 0xce019886c97fb) (w 0xce0198c3f18c9 0x2e862d38ba11865 0x30ce16386c30df5 0x322c4538c3b867a))) (q (q (w 0x176c26b8c84987b 0x1d940834c45989a 0x30e46228c83102a 0x121c2a18c3d02e6) (w 0x41e03081270192 0x32408380f91739 0x184243847b024e 0xcc61485a71742)) (q (w 0x2ff40ec880b0272 0x41e2188c2e8067 0xd7c0e8811d18f1 0x208c51341d982a6) (w 0x175c63686a90f42 0x15dc08381d91932 0x96440581390a4a 0x1e9440f47658066)))) (q (q (q (w 0x15140784a2798a6 0x327c5c68106973b 0x41c227870a820f 0x4e43b285a703b2) (w 0xce01981531016 0x41e39187271189 0x41c463873111fd 0x1d962928a84820f)) (q (w 0xc3a5d0c4d718b1 0xcec1644bfd8656 0x311621885d4987b 0xe5c3e287f70a95) (w 0xcf46084c6589ae 0x202c019886f0a86 0x31e61e986049823 0x317263dc72310f9))) (q (q (w 0x2e743d04c7f8b8a 0x2e7624887e50eba 0x3042642c4c509c1 0x32643b241d983b2) (w 0xe5c62985da8ecb 0x3843f287c3101a 0x1d942d38b9d0922 0x49c02d80671932)) (q (w 0x301c3fd8c9a872f 0x31942ed8c53103a 0x16c0eb8397082e 0x326461c812700ce) (w 0x314c63681b6872f 0x1d2439e881f0f22 0x30e409081dd0192 0x9a412c83971932))))) (q (q (q (q (w 0x6da3b2c2b302a6 0x314c2e288150f1e 0x640ee85db0bb2 0x30e464c876500b6) (w 0xcc405813903b2 0x766608825902a6 0x1d960b98c770591 0x314c2ed84d718bd)) (q (w 0x1f0e64c8749103e 0xf2c2d38a3b18cd 0x1fec2a584170a4a 0x314c40a881d0f96) (w 0x640ee85db0352 0x3d43e1805b01ce 0x1d9461c8c99072e 0x4740ec82cb060a))) (q (q (w 0x202c09c81d10566 0x9a40a9835f0066 0x18bc37b40339822 0xe5e03383f683b3) (w 0x15dc2d3844f0e09 0x1f0e1528c008ecb 0x202e4388c1710e5 0x32406c0c918bd)) (q (w 0x19c4054b9d804e 0x30063b9813a9017 0x1cea603c48707f1 0xcc43c4c1180a6) (w 0x30e600b81dc8067 0x31960be805b03c1 0x319e262850712a9 0x2032645c03306d1)))) (q (q (q (w 0x20360ef8127006a 0x150c1598c651016 0x323e36b87c29017 0x202a64bc17303c1) (w 0x2694463480b8066 0x94410649a5820e 0x1b9c32180c306fa 0x264c37f84af0526)) (q (w 0x324c4548841175a 0x1845f3833b116a 0x2eb619d805100ce 0xcec6488c931865) (w 0x21bc2a18bad192e 0x2eb664580330272 0x1bf423a862f17c1 0x15dc36c86a90b4e))) (q (q (w 0x26943ed87c10eca 0x150c39f87390692 0x2409f49a59822 0x8b40cd8be18292) (w 0x190c37386e51937 0x1cc437f89931876 0x212c0b28b94993f 0x9fc1064c9f993e)) (q (w 0x1840e88c9e9943 0xc3c3cf4c9f8676 0xcac31b85d50d52 0x5dc0d082cd0276) (w 0x49c0f081df09ae 0x1dd43dc8819193e 0x3844d280050e7e 0x15145d68c1101ce))))))))) (q (q (q (q (q (q (q (q (w 0xacc645880b0a8e 0x1ee62a180330272 0x21fa405cb71186d 0x264c36c89a58e12) (w 0xcec49a887d0e62 0x150c3dc859b1792 0x15b427d47b98272 0x22dc3678c4096e3)) (q (w 0x1e8439e857101ea 0x176a5d6c0f30ada 0x1cfc3f34c4182e6 0x14c030849101c2) (w 0x10942148a188fcf 0x2dc61da8b709917 0x77c26c803516e9 0xfe46458475024e))) (q (q (w 0x327e033838b01ce 0x322c23a803913fd 0x2fcc1fa84bb097a 0xe2c03381df09b2) (w 0x32962bb87089947 0x2aea5ebc03317ad 0x203255dcc81084a 0xacc4064ca780ce)) (q (w 0x3341688c54901b 0x1e845d68571020e 0x113424887e50e7a 0x75409082d2975b) (w 0x10a42ea85db0d62 0x18455d8053175a 0xd7c4368c65089a 0x1c1a55dc33d17ce)))) (q (q (q (w 0x31944064bad8dba 0x329c2d485a51576 0x4e41598c6517ae 0x27ea406c7b90066) (w 0x190c4b24abb8cde 0xa5c1614bd7868e 0x28c04b80b298ab 0x7840ef81770342)) (q (w 0x12443ab875300c2 0x3843f5873d0e72 0x1860738bbf1822 0x113403087e71751) (w 0x39c2d485a51916 0x1ee40198139193e 0x110c2104061901a 0x1f9e5e480608167))) (q (q (w 0x21c441d82931765 0x2f8a406c15110fa 0x1f9c632880d1946 0x1ee4030814d02a2) (w 0xce019813903a2 0x21e2030c723127d 0x20b433140338066 0x1ee63e787da8273)) (q (w 0x1f9e12c82610f45 0x203633681c50c0d 0xde2019c03310e9 0x2ece1758ba986a2) (w 0x1c6a5f1c0ab017d 0x1b8c3918bd706ae 0x328e2628502993f 0x1362653ca171305))))) (q (q (q (q (w 0x1b9c37e4ca98976 0x32b64fa82d09957 0xa2c13f890d1675 0xf643074b3b8e56) (w 0x32c61c783f4995f 0x17f2659c1a903b9 0x6a42e28b9908a6 0x32d625b84d89733)) (q (w 0x313e28384c5189d 0x83265bc3b509f5 0x1b9c3058605049e 0x1bfc37d86430d7e) (w 0x32ee1e9840e9973 0x137426f843d0761 0x1b9c37c4cbd8012 0x3306336860c997f))) (q (q (w 0x1812661c38307e9 0x2bb42814cc58d7e 0x15dc2b887d695db 0x15dc2b887da998f) (w 0x160629285809993 0x30ca5e5c4bb1795 0x19443854ccb8692 0x151c24185a8999b)) (q (w 0xa2e1458ca0999f 0x2432650c4870b4d 0xed42814bd797ae 0x1b143054cd181e6) (w 0xa4c1c04cd38a06 0x33561e984fa8527 0x335e4cd83b30819 0x182c302824f0395)))) (q (q (q (w 0x103c010840699b3 0x33761d9840699b7 0x27ec66fc2530cfd 0x3cc16a4bcf979e) (w 0x45427d4ce189f6 0x13340064ce387aa 0x339e04f814a99cb 0x33a632085651255)) (q (w 0xb1a675ca030585 0xf2a676c22d0d92 0x18c6034cef8faa 0xfc422885a6980f) (w 0x304c1b44cf188ea 0x33d61dc8c6e99e7 0xfca67bc43f0761 0x31d42d343f3876a))) (q (q (w 0x33e601c83c698eb 0xb4a67dc1ad059d 0x1d145c58cfd8362 0x17e267fc7a30f3e) (w 0x31d4680c44f0896 0x340e14b86b498eb 0xb82682c8230cc9 0x163427c4d078372)) (q (w 0x342e10d81809a13 0x1082686c46907c5 0x35409f4d0f8a9a 0x143b581029a23) (w 0x34560a88ca09a27 0xf9a68bc4950b7d 0x1dc0064d1988ce 0x243419c8ab29a37)))))) (q (q (q (q (q (w 0x1ccc5824ab38e5a 0x347e3688a6e9a3b 0x138a690c72f0ded 0x18ec37b4d238ab6) (w 0xd4c368836c9a4b 0x2c5e36a8b1686db 0x2ab2693c1110261 0x2ab63968353165a)) (q (w 0x2cb636686691675 0xf8a694c38b07e9 0x13f427f85870082 0x2c0e01f8b029a57) (w 0x13f2696c62f0ba9 0x3cc2784d2f8222 0xde434d8c2c9a63 0x1a6e5378671065e))) (q (q (w 0x29ba1b6c72706d9 0x1cc45124d338e4e 0x34de24285a69a6b 0xcba69cc48b0d29) (w 0x16a219fc33f161e 0x119c1f14b0f8916 0x34f6486837a9a77 0x34fe01385e10335)) (q (w 0x3506098803d026d 0x17a259ec3a31679 0x3cc4854d439616 0x1ce43e083989a8b) (w 0x3526530819a9a8f 0x260a6a5c6490df9 0x6542f34d4d8dba 0xe2c5bd4d4f8c7e)))) (q (q (q (w 0x354e24285a09aa3 0x13c26aac5c90bcd 0x94c58f4d57896e 0x356626284fe963f) (w 0x1a6a59ecb3d09c5 0x1240e6469b97ae 0xd0c2b4893497af 0x357607e84f09ab7)) (q (w 0x30c26afc6590e09 0x3ec3a44d618436 0x10645a98d6381ee 0x8a41bc4d658fb6) (w 0xedc22d845c9acf 0xe0c26d445b8cb2 0x1c6c58f8a2e88bb 0x17626b4c3570e3a))) (q (q (w 0xe8426d4d6b8716 0x144459e4d6d8a22 0x2b5e0318ad6967b 0x1bfa6b7cb3d0589) (w 0x5c45774d718ab6 0x35ce25585be95df 0x25da6bac0fd09e5 0xc5c4ce497785ee)) (q (w 0x4da6bbc38106f6 0xaa45ce4d7980fe 0x35ee27082c90586 0x144c26e4d7d8676) (w 0x12ac28585b69aff 0x360e1d184e29b03 0x361639784b10b79 0x19d46c3c3cf0c09))))) (q (q (q (q (w 0x63c1644d898d9a 0x19a438b4d8b85f6 0xc2c60d4d8d8d9a 0x161c24a85b89b1f) (w 0x364e3698c789b23 0x3656337858b0e39 0x6626cbc6d309fd 0xd0c37f4d99845e)) (q (w 0x367614789e49b37 0x25526cfc08b0265 0xd0c37d49558da6 0x35de6bb82c89b43) (w 0x368e0c782f70591 0x137a6d2c5e309c1 0x15a437e4da78742 0x337666d8cdc9b53))) (q (q (w 0x192437183410df1 0x36b637189cc9b57 0x36be0a5801d025d 0x13fa6d8c49d0b7d) (w 0x16926d9c4fd08ce 0x10f426f4db582a6 0xf6448a4db789ba 0x36ee13483689b73)) (q (w 0x13f26dec55909c5 0x193a6dfc4f90096 0xf6c27d4dc1887e 0x370e31d85e687b7) (w 0x3716239856d0b6d 0x1c6a6e3c063024d 0x7ea66fc71719be 0x25726e4c07505fa)))) (q (q (q (w 0xb526e5c4c50a0e 0x14244cb4dcd833e 0x1b0437d4dcf898a 0x374e17c8b049ba3) (w 0x375616181eb058d 0x375e35b86c11b7d 0x16ea588cb110dfd 0x16e26ecc73302de)) (q (w 0xe7c2044ddb8942 0xa3c3534ddd8942 0x37861d084e29bbf 0x259e28089670841) (w 0x1a8a65fc63b197d 0x43c1ed4de3848a 0x209a6f2c58707b7 0x37744b348278102))) (q (q (w 0x259e03b810f07aa 0x17a26eec4c91b4d 0x160c4e14de78b92 0x37a6399898c9387) (w 0x10ec26d86c10ded 0x2042044deb886e 0x9bc24486929bdb 0x37c62658dbe9bdf)) (q (w 0x25526f9c26b0d25 0x22c4104df5899a 0x37de1a489809043 0x37e6371834915f5) (w 0x10226fdc6730d3d 0x43c27d807708c2 0x37fe03b812e9bfb 0x51a700c3e309f1))))))) (q (q (q (q (q (q (w 0x14546f04e0382c2 0x381e26584fc9c0b 0x1792704c15516b1 0x36642f24e0b8d8a) (w 0x12ac2084d998bd2 0x383e0e081f89c1b 0x4c2708c0770269 0x18bc34a4e1382c6)) (q (w 0x1cbc4c04e158dfa 0x386636b82e89c2f 0x1bda69ac2f31a69 0x386e371863b0e46) (w 0x136a70ec23f0cc9 0x1c944954e1f8ab6 0x7041724e218ab6 0x389620e85929c47))) (q (q (w 0x16e2541c6d71505 0x359c4b24e278ada 0x38a62a186fc9acf 0x4ca715c2a50589) (w 0x162c55d48219042 0x124c3f487969577 0x38be17682c29c5b 0x38c6176818f1c55)) (q (w 0x3392719c92505a5 0x1b4c27d84fd07be 0x63c15382c099cb 0x25c613b89709c6b) (w 0x284c336827b0d3d 0x1b541704e378dfe 0x38ee25c84f29c73 0x1044234804107cd)))) (q (q (q (w 0x1b3430243e7880e 0x182436983e09c7b 0x149420c4e3f8c0e 0x1b4c6334e418862) (w 0x286e36a8a1a98cf 0x390e33486cd0c19 0x6ca722c0270331 0x391e2fc85fd047e)) (q (w 0x169a724c5c9105d 0x20ea725c3f70246 0x54c4274e4d82aa 0xd0c39886fe9c9f) (w 0x8345098caa9ca3 0x38c07587489ca7 0x395e264874a9cab 0x270e2a784cb1385))) (q (q (w 0x396624a84a10841 0xb4268fc3571a3d 0x83272dc0fd124a 0x1bec37b82310622) (w 0x3a42b488de9cbb 0x159c2aa84209cbf 0x1b3c2658d089cc3 0x4c404385189a13)) (q (w 0x192c2f54e63825a 0x392630a8e488c97 0x399635f83430df1 0x1e240808bf50305) (w 0x2fd63d1879f0e8a 0x399e12a846f0cfd 0xcbc19f86c315b5 0xbcc1a9872d06f6))))) (q (q (q (q (w 0xe4279433f8da2 0xf22734c10105a6 0x15d44ea4e6b8896 0x261e08a89869cdb) (w 0x2d72737ca61165d 0x7145614b5d85da 0x39c63e788249587 0x1be2739c95709e1)) (q (w 0x29aa73ac55f0c9e 0x141c6d34e77832a 0x1b345374e79898a 0xc8437e4e7b8cd2) (w 0x1a541b585430c5e 0x9bc24581550b52 0x31e62e48c789cfb 0xec273fc7b10fb1))) (q (q (w 0xce44864e81800e 0x33060de8cc09d07 0x38fe304845f1c7d 0x38d617b832d1c69) (w 0x1992742c3eb0b41 0x11a41f04e8793e2 0x1d40964e898c0e 0x1a32746c10d1d17)) (q (w 0xe842704e8f8ca2 0x3a26744882e9d23 0x3a4e0e183d70c15 0xdea4bdc51712f5) (w 0x193a74ac34305e6 0x2a1a74bc4450466 0x22c28c4a878a2e 0x1bf274cc131025a)))) (q (q (q (w 0x9422083b30c76 0xe0c26c85430296 0x55c2d34e9b89a6 0x3a7e36084e09d3b) (w 0xcba750c5690df5 0x22c0974ea38ce2 0x3a9e23085c09d4b 0x152a754c6db0d69)) (q (w 0x15d46da4eab884e 0x112c3558a089b6b 0x1b545614ead8eca 0x3abe23985a69587) (w 0x3ac636883531a65 0x1b1c27a8ad31ce5 0x1b5416f82e101e6 0xc844dc4eb38aea))) (q (q (w 0x37d60858df49373 0x1a9a75ac027075d 0x255275bc641094a 0x157c58849558a1e) (w 0x5b425885be9623 0x13142828b409d73 0x3af61a189a09d77 0x320a512c2f31449)) (q (w 0x1c9c6d54c838d16 0x39ee3918e7a9b57 0x37d26eec5151bb9 0x1cc475e4df58a1e) (w 0x37ae21c8dea9d7b 0x209a6c8c50b1b21 0x1b5c4c348278a2e 0x37e63918df8930f)))))) (q (q (q (q (q (w 0x3302701c33b1c05 0xbd47464cc18c32 0x3afe2a989229d1b 0x259a40bc511102d) (w 0x1ca41b949678a1e 0x327e3688c9e86e7 0x2bba5e7c6cf179d 0x58419f4aef8e66)) (q (w 0x2da635b8b68867f 0x116a556c1691559 0x1b446b4445b8af6 0x1a6e395869a9ad3) (w 0x38da6b7ca611add 0x1ae43064e378c32 0x132465e46098c12 0x322e2138c8a8c1b))) (q (q (w 0x106222dc47708b5 0x285265ec5450a8e 0x158c6fb4ec18b8a 0x30cc3608da49d87) (w 0x15a46d2c6fb0dfe 0x19cc2104ec58692 0x7ac0f384010d4a 0x10fc0cd864f0762)) (q (w 0x1384161820d004e 0x1b9c372822f09ba 0x30cc37f86c10d86 0x79e2b483491326) (w 0x100655a89fd10b1 0x204451b89b9100d 0x2ad6222864e93fb 0x1bfc763ce970295)))) (q (q (q (w 0x3b2e0d48a109d93 0x3b360d5805303b9 0xb4a767c72513f5 0x155c4c94ed18352) (w 0x10fc37f4ed38dca 0x3b5e21e8eb49dab 0x13ca76cce551979 0x3b6e1de84c101ee)) (q (w 0x16ec2de84ab0a39 0x3b7e18482ce9dbb 0x8ec529ca530bf5 0x9c2f083b09dc3) (w 0xef42fc4ee39b6e 0x2d9a773c5c51dcb 0x13bc1f88ee9896e 0x1b8c36886ca9dd7))) (q (q (w 0x190c1a386fe9ddb 0x153c2af84209ddf 0x12ac28885b69de3 0x3bd601a85fe9de7) (w 0x1fbc1df865309e6 0x116c20c87d70e92 0xbc0d94ef78d5e 0x3dc1e189fe9df3)) (q (w 0x15fa77dc90b09de 0x16a277ec7a10ffe 0x18c42ea4eff8a86 0x140a780c6af070e) (w 0xb4a781c6cf0996 0x199a782c0ff0542 0x1d6c0764f07847e 0xbec74c4f098e72))))) (q (q (q (q (w 0x288422683f69e17 0x8440c24f0d876e 0x3a40708c1e9e1f 0x77c0ee821101ce) (w 0x42c0984c1f80ce 0x3c4e07e8e329e23 0x30f26a4cd490589 0x21fa78ac2f9031a)) (q (w 0x3c6643a8f178aea 0x182278dcd3710f9 0x37240064f1d8cee 0x9dc17c82c30552) (w 0xaa40dd800c9b93 0x1c8278fc2f90586 0x24342b68f190cee 0x2b52790c5a51e32))) (q (q (w 0x4b41bb811b04a6 0xec421f86fc95ab 0x534790854309c2 0x37240f6862515aa) (w 0x145478a82771e3e 0x1af45f38da30a12 0xaa436486c70d86 0xcec16481870586)) (q (w 0xb0c153820d05f2 0xcec17c82c9030e 0x169256ac73103db 0x5844bb4dc99e32) (w 0x7b619d81ed15aa 0x21da56ac1bb03e5 0x2b5410641ed83da 0xaa4006807512e2)))) (q (q (q (w 0xb241628339065a 0x2a5a56acf1505f2 0x78e0f68ad503c6 0x193c0878c2d1b91) (w 0x1d44f0814d0266 0x341d885431a82 0xaa46db84df09ba 0x3c5417c82c30d92)) (q (w 0x61c0c7887703da 0x78e19d81e315aa 0x7b63668aa90c1d 0x2aa6245848711a5) (w 0x3c2256acea70b75 0x372607e80ff0202 0x140a753c5630df9 0x16f278ac6cf0b12))) (q (q (w 0x168278fc4a50ac2 0x1a4a790c5270a56 0x357a791c239047e 0x141470f4d5f8d56) (w 0x1a4c10a8bb69e4b 0x14ac3ec4f278d1a 0x38be1528e2e8fb3 0xb4416780350209)) (q (w 0xf402084fa9e53 0x10b431989829e57 0x2aba796c5d90bae 0x1c12557c6d307a6) (w 0x1c1a797c6db0af2 0x1f541e443138626 0x15e42bd89829e63 0x3cd624e84209e67)))))))) (q (q (q (q (q (q (q (w 0x1b142704f37894e 0x169c21385a49e73 0x196432e88fa9e77 0x1d143cb81b49e7b) (w 0x1ec63d887f89e7f 0x14cc2c94f419d56 0x31e63098c788a67 0x17240e086150c0d)) (q (w 0x290e12b8a429e87 0x24011813f0291 0x3d1639c874c8293 0x30740c1406d80da) (w 0x1e7c3c981b29e8f 0x3d2e24286929e93 0x15ac7a6c5570841 0x11d41db83f09e9f))) (q (q (w 0x3d4e2428a069ea3 0x6a416986b10bf5 0x1b5c08984fc9eab 0x10f476a4f57899a) (w 0x3a8e7518d329dab 0x3d660fd801f03e9 0x3d6e0b7850d0b81 0x8ce11982310295)) (q (w 0x4ba7aec2ef1645 0x2a0a795c10f1e56 0x5c7a34a838222 0x26c05d4f47857a) (w 0x28427afc07b1712 0xedc2774f61847e 0x39543f04f638af6 0xaf27b2c3bd077e)))) (q (q (q (w 0xbb45224f6782fe 0x3dae28789e89ed3 0x1f6a7b6c0c91e11 0x198a7b7c5730ade) (w 0xbbc58e4f718476 0x3dd61ab87209ee7 0x388a7bbc38513fd 0x14542714e238daa)) (q (w 0x2b427bdc3a31ef3 0x3f41684f7d833e 0x67c3074f7f8532 0x3e0e36a8f429f03) (w 0x181a7c2c04107c1 0x5ec0f04f878c22 0x181c02686049f13 0x1f6c3e783c89f17))) (q (q (w 0x3e3e0d48ae89f1b 0x77a7c8c11105c9 0x5445874f938352 0x2ade0b98ab6961f) (w 0xb8a789c1a91e25 0x18225ebc2e117ae 0x19c5844f95876a 0x3cc63a48f309f2f)) (q (w 0x3e6616986b31ae9 0x39142f24f9b81fa 0x3fc2784e458bce 0x34ce3668d329f3b) (w 0x4d2693c2f31a4d 0x3f465641358222 0xbbc6a44f9f8aea 0x15742de4d49854a))))) (q (q (q (q (w 0x3e8e1da8a5a9f43 0x3e9607e8bb91ae9 0x3d9a792c4c51e49 0x3e9e7a48f67864a) (w 0xb5257acaf509c1 0x3eae5998fa989da 0x6027d6c08b0259 0x87c2eb4faf802e)) (q (w 0xc943d24fb1842e 0x21c2074fb38646 0x6a459f82ce9f6b 0x3ed62878fb4967f) (w 0x1aa7dbc38b1d81 0x4045754f459e8a 0x85c1b54aeb878a 0x6a47d58f129f73))) (q (q (w 0x27e60d489f89e27 0x27da7ddc11105bd 0x6a416a4fbd8ada 0x3f0603381e09f7f) (w 0x344a7e1cb8103b5 0x3ea44fb4fc581c6 0xf8a7d4c1a9167e 0xaec1b54fc7809a)) (q (w 0x3f2e0bd8c6c9f93 0x12141de8e4b09e9 0x3f362ba8d369c97 0x3f3e24285750b41) (w 0x3f4631986311305 0x1e7a7e9c1730bd5 0x15d45184fd59716 0x176468585d49463)))) (q (q (q (w 0x15dc32e87049a17 0x1d243e4839a9faf 0x5dc13081e09fb3 0x30d661a84929fb7) (w 0x3f760be83950bb1 0x3f7e0d583c51665 0x16a27f0c57b0831 0x3f8e23e83f90856)) (q (w 0x11f41c38c450b51 0x17402a8c7c9fcb 0x357c2774c7d84e6 0x19c1fc4d5f8896) (w 0x3fa625685b89fcf 0x3fae3cf81a70e7d 0x242a7f6c26b06c9 0x47c4854fef81fa))) (q (q (w 0x3fce32d879e9fe3 0x1a327fac26706c9 0xfc27fbc693042a 0x151c2d44ff9870e) (w 0xc8c12f89829ff7 0xc40178f989ffb 0x1e6c3c84f9981fa 0x400621386949fff)) (q (w 0x400e226845107e1 0x24727ffcfff0369 0x401e3299005958a 0x2472804cc7f1c75) (w 0x9a41b2500b8dba 0x1ccc2b18d9aa01b 0x40461c58810a01f 0x2a84809c6a90bf5)))))) (q (q (q (q (q (w 0x3cc78550158ca6 0x74c50850179216 0x406e0d88aeaa033 0x407650881d30579) (w 0x3ca280fc29906ca 0x1446614ba7974e 0x367e2878d9e9e53 0x2532810c21f0d29)) (q (w 0x5546dd494d8716 0x40960cf8a10a047 0x77a813c0eb0e7d 0xf2401890298072) (w 0x115c2268692a057 0x40be0a78b58a05b 0x13bc818c0371ed9 0x782819c4b91216))) (q (q (w 0x15fa81ac01102fa 0x4043a450379006 0x40ee3928b82a073 0x61281ec11f06d1) (w 0x76c0928fb99f72 0x351c26c503f83be 0x1a3c2148e412083 0x1e2c81f85f70d26)) (q (w 0x40b41e287450e92 0x12e481e890b09e6 0x40fe13580e101ce 0x358c3a483c509e5) (w 0x41162928ca8a087 0x411e3e484190732 0xf140ef802d1c75 0xc241b250498356)))) (q (q (q (w 0x39042ea504b8546 0x14b43ed839109b2 0x40f448584f308a2 0x1cfc82586b50972) (w 0x39c25c90430e8a 0x41262e2904901c2 0x1362186c30d0a61 0x23ca298c391188a)) (q (w 0x114c3324c45993e 0x31b40e98ab91666 0x318440f882d18a6 0x10642bc8a16a097) (w 0x2ae432e87a3209b 0x412c6298c6d03a6 0x9848218745103e 0x332a825cfdf04b2))) (q (q (w 0x1ad2665c72f0ac6 0x1ec42a4504f8a52 0x3bec1e18c6ea0a3 0x31be25c90430832) (w 0x146a77dc3c52011 0x4026206840b0956 0x414e33486cd13f5 0x152282ac6d518d1)) (q (w 0x31144575057882e 0x4124135904a988b 0x412625c85c50a62 0x412e07080e70566) (w 0x1d2427980532051 0xca41b150299ac6 0x3f6c0ef81b70406 0xf22194c11f0242))))) (q (q (q (q (w 0x40aa1b1c4f308a2 0x12e448584f308a2 0x12e481487d5207a 0x242a82cc0e101ce) (w 0x1edc3c885250652 0xedc39f873d0832 0x28dc6458a3b077e 0x40a482c8bf30716)) (q (w 0x38407382b30972 0x5cc6658876a0b3 0x416e485812103ba 0x15ec82ecf711759) (w 0x31166658c44a0bf 0x311282fd05f0f3d 0xd8c09081dd02e6 0x6dc82d856d20be))) (q (q (w 0x1cf43ea882d0f22 0x39c25c87490e7e 0x964130868501c2 0x209482e879e86c7) (w 0x41763548706a0b7 0x20b420c8f710a62 0x1ac429887a0a0bf 0x1b74331830f1046)) (q (w 0x1de43d2813b175a 0x5cc622857920be 0x114401c836103ba 0x242c27981270ada) (w 0x12e41b180fb00a6 0x964130868501c2 0x1fac2494363a0b2 0x28ec1df83b70e92)))) (q (q (q (w 0xd8c5f9838b1916 0x9a434280e101ce 0x9ac43e4363a0b2 0x3116485903d0ef3) (w 0x1edc3c887790651 0xca607d873f0e7a 0xefc64585251939 0x39c25c8bf3146e)) (q (w 0xd2462d505988a2 0x3cc4029803903ba 0xca4279845120b2 0x39c1af811d0972) (w 0x412c1b18c4501c2 0x39c82443298566 0x15143ed436381c2 0x13bc79d85a50896))) (q (q (w 0x16a2622c4b90b4e 0x15cc7b78cbd1916 0x3ec6b1873f188a 0x19c7984c5b82a6) (w 0x13cc093857300a6 0x54c25c8c5b1216 0x39c159832906c6 0x1362194c86901c2)) (q (w 0x316e20c83638722 0x27fa824c749197a 0x3cc2825c1a91e0a 0x384073845120b2) (w 0x417e0d382d4a0b3 0x12e46ba8f1320b2 0x21a4789c0fd1216 0x31ac2ec43298652))))))) (q (q (q (q (q (q (w 0xa8a635c4d70a52 0x231a151c6ad061a 0xc362b189691602 0x21bc60185a5115d) (w 0x1ad436c86db061a 0xacc1a48c6b0546 0x1d14637811f0972 0x12e42e28fdd0a62)) (q (w 0x242c07d80f70652 0x1bf45ff88c48547 0xc3646386e300c2 0x23f445b86d50f85) (w 0xd241868bd1126a 0x1f0e2a180f30e16 0x7740f08239036d 0x112c22987c298d7))) (q (q (w 0x242c25c84ef197a 0x28dc73585a28f87 0x1b0c58088af0f86 0xd241638c371922) (w 0x47c2778329023a 0x5cc25c8d630faa 0x39c39e879118d6 0x3ec151812101ee)) (q (w 0x1b8c58042a39216 0x21bc5f388b7115e 0x31bc2b785790692 0x3f7c7ee853101c2) (w 0xa8c19484b90b8a 0x31be01c81dc8f87 0x324607d805309e6 0x13cc3c8812118d5)))) (q (q (q (w 0x12e464890590e7a 0x21ba82cc0e101ce 0x1c9c38d43298652 0x22bc2ba8bd1116e) (w 0xb1c35e86c31602 0xca42b68c030692 0xa8c3e1905902e6 0x2b7a151c8691e26)) (q (w 0x3b22194c33d0e66 0x5a439985631dba 0x1bf436c87048f87 0x3b0e3978ec29603) (w 0x3b7647c88f311fe 0x3c4e76e896910ed 0x22c445a8df9116d 0x77c0ff81b6a0b3))) (q (q (w 0x41866358f0f030a 0x1d1450b87e72079 0x3ee2831c0f701f6 0x158c43b4fb99e1e) (w 0x40fc83183491e26 0x41841de886f188a 0x1d1439f87910f16 0x39c08f81210e7a)) (q (w 0x3dc07e82a30566 0x12e4277890b01f6 0x40fe39988769e27 0x22ba831c6b70c15) (w 0x301478950658e5a 0x1062789c90b01fa 0x358c6a38397089a 0x1ad2833c4ed01ee))))) (q (q (q (q (w 0x17ce1848bad0be6 0x1cfc834cf6f0a91 0x39c07087390fe6 0xd9a835c52501f6) (w 0x1f9c0ee86dd0be6 0x15fc437903d1e1e 0x41ac20985470be7 0x1ffc08f8f130a4a)) (q (w 0x1d143c590610972 0x484070873d0f22 0xa8c07e80fb01ce 0x9ac249503d8566) (w 0x21bc7dc81e104d2 0x3dbc6a38417072e 0x1f9439f84ed20ce 0x3ec39e87450f16))) (q (q (w 0x47c2f94fb98566 0x1d143c590610ffe 0x3ec090873d0f22 0x10942d482b301fa) (w 0x13647dc8413082a 0x3c4c15184b9207a 0x48408f80e101ce 0x3ee60b488768be7)) (q (w 0x17ce07e8c050be5 0x40a43a48f0f1921 0x17dc38350298f1a 0x1f9c0ee86dd207b) (w 0xd92833c78b1e1e 0x419c0f08185042e 0x11443a28f310f16 0x9ac3c4905aa0cf)))) (q (q (q (w 0x40ac10882591e1e 0x114483383c51922 0x419e81487d509e6 0x2eb41b385f11831) (w 0x3cc41b487e70dba 0x419c02981250e8a 0x20242bf886f1833 0x40a420c84271fce)) (q (w 0xacc15180e701c2 0x12e42f984f308a2 0x32f426b8f130a4a 0x40a478984f308a2) (w 0xa8c07380e10be6 0x1ad2833c4b90566 0x1e2c830506b8dc2 0x41b639e87450f22))) (q (q (w 0x411c03383bd077e 0x3062837c57f082a 0x11442bc8419070a 0x39c070902909e6) (w 0x13cc228906f0972 0x39c07090291012 0xe147984c198972 0x3ea416a81a70832)) (q (w 0x12e427984510af2 0x7840b982c4a0df 0x1ad414b829f0fce 0xef41df87e10e8a) (w 0x1054296904700ce 0xb2c182906f0afe 0x114408e886f1832 0x40a44048f1309e6)))))) (q (q (q (q (q (w 0xa8c07380e10be6 0x12e483384d90566 0x19c21283989833 0x21bc0a981270b52) (w 0x17cc81487c91832 0xacc15180e701c2 0x306625c906709b2 0x299e7348a671921)) (q (w 0x299e5338fbf1e61 0x13cc2288c050676 0x109c20c4c058972 0x135c2928c051fce) (w 0x38481484f308a2 0x324625c82b301ce 0x2da7dfc5790831 0x1e8c13181e10432))) (q (q (w 0x15fc29686b5053e 0x41840d080a31f7e 0x1df43c8878b02ba 0x1cf43a28c1f0eae) (w 0xfac1df81270fc2 0x301403383bd070a 0x13cc2288c9109b2 0x39c07090291012)) (q (w 0x5761af84b90566 0x8660ee8f0f03bd 0x1c9c82c8e8f0e39 0xcec5e88be7116e) (w 0x10b4279833b14ce 0x40a43e48399084a 0xe1420c4a678566 0x15bc65e84d914ce)))) (q (q (q (w 0x40a460c815d0aea 0x3842f984f308a2 0x12e4789856d01ce 0x57643482a30566) (w 0xa8e18985f705a9 0xc9a2f9c26f0d29 0x2f6e1098a6797b6 0x574602c0e910d5)) (q (w 0x1f0e1a187c282bb 0x147628e84950841 0x16f42dd86470dca 0x158c80783430df6) (w 0x16a260cc1690e66 0x1cbc4bd4c1f82a6 0x219c3928dac9923 0x213a6d6c85310be))) (q (q (w 0x37cc4514e8f82ba 0x25ee0b1897a9e1f 0x2dce17c833b16e5 0x1822789c2ef1351) (w 0xd244b44ccd999a 0xbbc4e34fbf90fe 0x1d1e3a38102938f 0xa9473750298f2e)) (q (w 0xedc4ff4e6f85de 0x9b42475059871a 0xcf43998380a0c3 0x41be17c816f20cf) (w 0x21ac837894111e5 0x2f9c83288b6a0e3 0x26d4701833b1aee 0x2ab26bbc35f05f2))))) (q (q (q (q (w 0x2274452889705e6 0x3a0c1bf4aad9aee 0x17245834d778702 0x3c4c4534e038c26) (w 0xf0c0d289829d07 0x41ce78988b6a0cb 0x41cc83ac7231325 0xc3283bc87d0dc6)) (q (w 0x184c205430d8692 0x23f447f8087095e 0x41e647c88d5109a 0x23ea83dc6e320e9) (w 0x380e47b88d31c06 0xb8a5b9c16116e5 0x21aa83ec2f306a6 0xa94489507f96e6))) (q (q (w 0x18e440d87809227 0x215a840c68d02ae 0x2dcc4274e839d06 0x42160e4860aa107) (w 0xb8a843c6d90e11 0x18bc6205089954a 0x30e2620c6ff1866 0x5c0f04c398022)) (q (w 0x28fc7b8508b8022 0x40cc845826b04c2 0x1c2c4fb8453047e 0x285c25c84ef1f52) (w 0x422c3a387e6a11b 0x423468980370192 0x3240ae886f142e 0x242c25c84ef006e)))) (q (q (q (w 0x273639289cc8e8f 0x271a846c6e3115e 0x36b4839908d054a 0x4400b81dd033e) (w 0x271e48580f32066 0x3102035c0b900d5 0x23fc76e83490e5e 0x1844784edd91e6)) (q (w 0x3b7676e834912d2 0x3b72721c6171c85 0x150c819908b04d6 0x5b441d508f89ae) (w 0x1d1c847886ea123 0x41cc433474782ba 0x1b8c83a8864a0e7 0x9ac839907720eb))) (q (q (w 0x41d683a8866a0ef 0x424e457906f10a9 0x1b1c3858b4911dd 0x2b8416187330d7a) (w 0x424c0d4884f05f2 0x13bc1da833d1806 0x31aa5a4c19f0972 0x95c5a450938f22)) (q (w 0x4400b908b03ba 0x1d1c26b815d2066 0x114c34647478566 0xdc6894b498896) (w 0xbe40b78d1ca12b 0x425e6018855115e 0x21da84cc25b0f3d 0x64818509ba0de)))))))))) (q (q (q (q (q (w 0x12e448584d909de 0xacc84fc15d213b 0x3ac7e247478e8e 0x428e1928364a143) (w 0x1cfc3a2879f0fce 0x429e3a3886aa14b 0x1c2422986db0831 0x8540f050a98e16)) (q (w 0x204410f8326a157 0x19b430750ad8bb6 0x13bc01b8fc4a15f 0x3f16075890b0972) (w 0xe1482c8f651d51 0x3aa607184b90716 0x176c858cc8303c1 0x14a435a8f6502f6))) (q (q (w 0x13641fc84270a92 0x4b44af80511d52 0x1ff425c89b50262 0x42924afce55103e) (w 0x257c50b8a110342 0x1d1c165829905fe 0x12e4277803701e6 0x429c07180eb1216)) (q (w 0x57474790a72142 0x242c25c84ef006e 0x641c5906c8e8f 0x201c4dc881092bf) (w 0x34d447b49b589b2 0x196c38549b99162 0xfb41de8c6aa0db 0x42ce0758d12a14b)))) (q (q (q (w 0x2e60f080b91e89 0x1c3210ec213043a 0x115410e83270dba 0x1edc7358f3108a6) (w 0xe2c4fe470d8e7e 0x3b2c15e870d13fb 0x3cc2386c29902f6 0xe6420990b59d96)) (q (w 0x3ac72a87c91d52 0x2462754c29901c6 0x1ad285bc29902ea 0x76c0d487e1173e) (w 0xaf419083270426 0x13642a18a17216e 0xa640ad870d1d52 0x1f543bf87b71f8a))) (q (q (w 0x3ac0718e550e7e 0x13bc01b815d0e66 0x1d1c1af890b0972 0x4282386c877214e) (w 0x12e42778747806e 0x3a0e7418898973f 0x1e843ca890318d5 0x151c08187670ed6)) (q (w 0x6400b84d91796 0x13bc01b90330022 0x1e5648580c90972 0x1f5c132882b1ee1) (w 0x42a422986dd0f4a 0x6a42a3870b0e12 0x77426c8bcb1852 0x4400c80172116))))) (q (q (q (q (w 0x13bc0ae87952066 0x3cc23cac70d0972 0x114c33185471f9e 0x284438590a90342) (w 0x3ac72a882d1d96 0x5743ca8fc501fe 0x242c25c84ef006e 0x24dc45a470d8e1a)) (q (w 0x38f23cac8b71482 0x3aa630886690b92 0x1fba83ec6d120f9 0xedc1de90a78fae) (w 0x42dc3eb906aa16f 0x1fbc35a506b876e 0x233c64888f6a173 0x21840b188ed10c2))) (q (q (w 0x1b441744c9191da 0x42f61a188a6a177 0x42fe132825d0f3d 0x4262860c4310c71) (w 0x158c476426384c6 0x430e5098afaa133 0x17b2862c5631199 0x23c2863c63b0c3a)) (q (w 0xc8c7e150c98ac6 0x158c45f4fc3864a 0x8e47a281dca197 0x433639f879f04c6) (w 0x241c16f82f310a5 0xfb44af490786ae 0x104c82b495f877a 0x2d605a8274a0af)))) (q (q (w 0x418434650cf891a 0x43340ed5061a19e 0x415c79850cf9702 0x1ff407584d71d82) (w 0x57485950d19caa 0x12e427780370192 0x109c71650b39216 0xfe4635826904d6)) (q (w 0x40cc00880172116 0xedc1de895f09b2 0x324689495f8972 0x434e27780371c5b) (w 0x86ac90b0972 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(25,8412530502476195242009),(34,13825794191),(39,64987179143083960426365063),(48,140203907580092),(53,359351473208921209955036354238706356371460),(54,21762140573662811898560516),(82,788210208870621316),(83,981896878684758151),(89,130306960736462),(90,413801968990553399821884927436806659604488),(92,892127817239097798583506259332183863341400068),(104,155037179535383),(131,141295700803648),(154,65289927187904618030112904),(156,15053047628335000698926),(162,990911775527551116),(164,8117549280517546090629),(174,92364815900697),(236,140754267373677),(241,8265100717857529208985),(243,140752790921397),(246,77077544414117043620905126),(258,220455974060076),(268,88255274414892394825711620),(270,892127819399174433753018773330912479742574596),(278,125355601207437),(281,130306893258912),(286,30239925592079),(305,1783457341564592145),(325,132504104681649),(329,77380144655277889709932689),(337,572013782290063382),(367,855785096552431766),(371,1148540514956067020),(390,66498004443749718245900352),(393,69826370789398),(397,1108009767241474203),(398,828750302635278345),(404,1013430875390935221),(407,12953559214),(415,1148541612991111321),(427,140200551833772),(429,77380661402821426062770358),(430,76775866208405513500532886),(433,454914145604223053),(438,1148524020201087136),(441,1148550411231887573),(459,360328107062009881),(493,8191327264457945718919),(499,591805464962424588981524570308),(505,896260311211343880),(512,900803498021822473),(524,224306412503116),(557,572019280922140745),(558,990910679573217349),(609,14351972260597132320786),(637,999917878962077846),(640,1013428127551529110),(654,557138912142440935867090043032),(664,454917444139106381),(665,1144037465621504206),(704,12913288357382778961998),(712,1153058959466799292),(727,74357239909522245437104278),(739,213861857525859),(761,508966136890007569),(772,1071984270166769830),(774,1026939476592099475),(805,8449626711987856973988),(845,9408947495604309131445),(880,1819523526945357882),(902,6198678017601971068969),(910,1153061708313116862),(911,108313439240333),(924,213856219611140),(925,247715573369208839),(926,216055242866692),(927,218254266122244),(928,184665178586136593),(929,213858904293420),(930,222652312633348),(931,3136266277794537996311),(932,224851335888900),(933,945855437886111891),(936,3252489),(940,3350799),(942,3219733),(943,3252501),(944,9408812373322977894601),(945,3350805),(946,572024229395554336),(948,3252503),(950,140753327587507),(951,3350807),(952,3186971),(953,3219739),(955,3318043),(956,131945757810729),(961,3350817),(963,3219749),(964,3252517),(966,3350821),(967,3186983),(969,3252519),(970,5192841612605119358940872360632374),(972,3350823),(973,216057927548972),(974,213861052039244),(975,217707194990636),(976,216060075294796),(977,222105241501740),(978,224854020571180),(983,3350833),(984,191870819483724),(986,3219773),(988,179776191578188),(990,3350845),(991,8523251547150365327510),(993,68917073752783811505561752),(994,3252549),(995,3318085),(997,3187015),(999,3252551),(1000,3285319),(1001,3318087),(1003,222657145061452),(1004,14757823148216879308818),(1005,217709342736460),(1006,15052948535398095282194),(1007,218259904036963),(1008,224307217989731),(1011,1819489987478298665),(1012,3318097),(1014,216060880781411),(1015,222108194734179),(1016,1837537925454839866),(1018,3219805),(1021,3318109),(1026,3318111),(1027,486444289657053225),(1029,564567155918608710510100873368),(1030,74357830281905344559374511),(1031,3285359),(1032,454900949786730537),(1033,140202833862860),(1035,123709353959558),(1037,3285357),(1040,564565947324812474809859645590),(1043,8892362091551219982469),(1044,8560329705973257527462),(1047,8560329705973257527465),(1048,1153058959466922157),(1049,9445858997602831007948),(1050,9445813955008950632661),(1051,9445813955009286176981),(1152,463922444504809545),(1153,463924093772251215),(1154,101167217877125),(1155,631407757458623387439368405016),(1156,846777897163497605),(1157,51682885672982),(1158,140200686117036),(1159,8523595859),(1160,118211795779737),(1161,106115154485401),(1162,9408812373322977894598),(1163,463922444504735766),(1164,2028384578034299038793861311807492),(1165,1071984270166614182),(1166,69827176570983),(1167,72544293883936524698296489),(1168,1153061708313116883),(1169,120960977666261),(1170,51682885394454),(1171,1153051261744644309),(1172,3691421718),(1173,140754603049180),(1174,9408839395470833500310),(1175,846776247694729353),(1176,833250047998459944),(1177,60480052568134),(1178,140202498072764),(1179,1153061708514500828),(1180,77379369779402713531711528),(1181,192970331111500),(1182,106113677860960),(1183,140754602918076),(1184,140202498072757),(1185,77077323035185857238147232),(1186,1148541614803034285),(1187,977365238222061640),(1188,977365238222078024),(1189,123705863905344),(1190,454910297179234340),(1191,833250047998476328),(1192,833201119059836952),(1193,74357498236005668642955430),(1194,8523364151435908554902),(1195,69826371108947),(1196,572017632124526662),(1197,833265441161150488),(1198,972894631594926281),(1199,8770058077442136665243269390647995181789155049478),(1200,9371923354684687646792),(1201,119307280056392),(1202,140754603049148),(1203,8449622213886123122823),(1204,140202833838268),(1205,2875675),(1206,10805780544),(1207,135802304004277),(1208,106115355779241),(1209,106115288473640),(1210,101715093749800),(1211,77380144655277889508679840),(1212,1126020866880536717),(1213,9445818456959310438553),(1214,137453718962285),(1215,75564800210646127786459168),(1216,1153054011127726268),(1217,3320765255823988736044),(1218,1148550412171165868),(1219,7932928714643804070023),(1220,103366442524819),(1221,968384434159108228),(1222,1153058958325850293),(1223,9408695262688423854230),(1224,1031425481885687955),(1225,140754267373749),(1226,1153042463503818926),(1227,14497259730),(1228,833250047327371304),(1229,8560262140434176327816),(1230,105015844151461),(1231,1153054010523623612),(1232,140753663271100),(1233,118761551667401),(1234,17046650974),(1235,100617327526020),(1236,12349530293),(1237,7010591510958125162646),(1238,8117526766917590098084),(1239,69219120699707186621096105),(1240,72846340790327503502999688),(1241,56631627382820),(1242,77374979080490209377689641),(1243,10805780576),(1244,68915892881906375380992054),(1245,1013428673683046536),(1246,8892199941622528811168),(1247,8523595867),(1248,950360688727212182),(1249,123709756727450),(1250,9445746397715736690893),(1251,30076339225956682244592313142834700312),(1252,9076626847212990808115),(1253,69826572509278),(1254,140204511600821),(1255,1126021967399051411),(1256,572019281996062790),(1257,9445818460806795600041),(1258,69825297309718),(1259,972883634733392008),(1260,118207768879236),(1261,84122774044758),(1262,7932928714643804045462),(1263,100615582834820),(1264,72845197092194933510815880),(1265,9371635123209427206198),(1266,1153027619828400281),(1267,1040445326731427912),(1268,7969898751338826875025),(1269,88515048603696),(1270,8560320698775009566884),(1271,9076816018191502762162),(1272,201766424133708),(1273,33854018585810625662386222),(1274,8523595827),(1275,69825297047590),(1276,4685936918815998140457),(1277,1153061708850118878),(1278,77374979080490209713233961),(1279,3320765255821304053764),(1280,2140029502323630850052),(1281,12685058222),(1282,32989040255012),(1283,30226466255621554296102916),(1284,572010484829143110),(1285,1044961022799618244),(1286,1044961022799618212),(1287,1108009767241474195),(1288,3691421734),(1289,1548462),(1290,454917442998018089),(1291,8523595835),(1292,486444291267928132),(1293,9224412492627606724791),(1294,454892702644117542),(1295,9408668240540568223894),(1296,51682885673030),(1297,1108009767845642418),(1298,9445818439364641030297),(1299,33853944681723146380099628),(1300,8412616123095850721344),(1301,508960090381426720),(1302,9445818464106941382829),(1303,140204578291884),(1304,4685909891719534927897),(1305,508942494772543496),(1306,83015275585544),(1307,454914145604223049),(1308,114905475416096),(1309,328801260268757017),(1310,8412616116498780954676),(1311,201764276387884),(1312,8412616117598292582454),(1313,8892402629997260054577),(1314,846777897297813668),(1315,1040433780048076967),(1316,508960089106333704),(1317,4169401049959085973529),(1318,58337681405931763667304593),(1319,436899746289025041),(1320,508960089106333764),(1321,60480052191270),(1322,67627213692996),(1323,106115557138606),(1324,103915996954796),(1325,454910296977907782),(1326,138001327235236),(1327,4169419059958408093734),(1328,101167217918125),(1329,900799097895395409),(1330,990895282853126277),(1331,288263915149049900),(1332,756683907134595081),(1333,1044961022799356068),(1334,436895898602676292),(1335,1153061708850118846),(1336,8560320698775009263749),(1337,106115221594290),(1338,454892702174330888),(1339,3726571094801937383449),(1340,9371909852130196578344),(1341,9224480046622218576019),(1342,8523260544995784310824),(1343,4868332964281059952611038222991496),(1344,936832844864536709),(1345,8191327264458348617881),(1346,4649007398023202455628),(1347,8301940157860812161177),(1348,292766963879641105),(1349,79172421034033),(1350,120960776314949),(1351,118761685950660),(1352,10805059644),(1353,59380406312996),(1354,9445818464106941358256),(1355,972883634532065416),(1356,328789163828887577),(1357,60480052420678),(1358,495452589698629654),(1359,1153022671824756909),(1360,572024230469492830),(1361,9372026958920956649640),(1362,106115691372716),(1363,117657945956485),(1364,1080973868241920017),(1365,74357239914028594649227462),(1366,544751953601743022588198043700),(1367,8523409192380991725769),(1368,972895730301067411),(1369,77077322904565522978218144),(1370,1080994217999040653),(1371,1062975421307985957),(1372,60480052568102),(1373,9445881518900375199951),(1374,9076694401758298259591),(1375,1144046262788087982),(1376,463922444504735782),(1377,8781695141208258961583),(1378,67627347927110),(1379,9445746394416463552672),(1380,4169459596754308956169),(1381,77380144799408473029337248),(1382,9445746396066469306528),(1383,7969898764533436194949),(1384,9076870067985174544455),(1385,9076838540034976899143),(1386,9445746396616225054880),(1387,508946894630887441),(1388,508946894631018513),(1389,633899656173292975843179880608),(1390,138001327259829),(1391,1153042463503876277),(1392,77378189259869824916013124),(1393,9076843046387410321479),(1394,8523251547150365376687),(1395,116004315774998),(1396,463926292795432998),(1397,463918594066268167),(1398,609133602644441497256705409062),(1399,1013416031379972241),(1400,9408708773487305965734),(1401,9076811516241478590614),(1402,8117526774608332341284),(1403,846777897163235461),(1404,105014636109975),(1405,1153058959735431356),(1406,8855401035659521876039),(1407,463918595878494230),(1408,8707854098071546609758),(1409,9076843046387410083975),(1410,1153027619828441248),(1411,9408884439714182512806),(1412,108307264643080),(1413,124806919266468),(1414,77380661420849018577494191),(1415,508960090381033489),(1416,9445746394416463446176),(1417,8892371100950437871782),(1418,360328106927792145),(1419,8523224525002509566087),(1420,869299744128032949),(1421,9372026932528314458153),(1422,1031425481885761669),(1423,9076874545743393079471),(1424,9445881487560468258997),(1425,9076626847213997645974),(1426,109407715909714),(1427,70126220906302428157116551),(1428,572019282331623472),(1429,1080943079768596521),(1430,1148550411634352305),(1431,9408668240540769550486),(1432,990895283188793477),(1433,56631627399206),(1434,129757137567867),(1435,8117414138988519596126),(1436,1153042463503786149),(1437,9408947495607329104049),(1438,68010194880092556372541605),(1439,56629546901545),(1440,123709555384530),(1441,8892375604550803497161),(1442,72846082639502610793832584),(1443,9076870068535266418886),(1444,62129655373895),(1445,8855301925678172479529),(1446,77380661402831873436532908),(1447,250093509938992619872183500836),(1448,8486403092793753395252),(1449,14647138180724011745284),(1450,8855473082259450224692),(1451,9371972920119111884869),(1452,62126769307665),(1453,828761849185247365),(1454,100617462030469),(1455,77380144799411771899838671),(1456,117112149426308),(1457,454896551270432809),(1458,77378373727311667630825632),(1459,120960574963781),(1460,1130530513351917695),(1461,846776246754271254),(1462,4169401060404647960601),(1463,7047444454062500708488),(1464,972895727079120967),(1465,8412706195644597207193),(1466,3136320334185749331972),(1467,508960089106317320),(1468,508960089911697440),(1469,56826302738913760392159300),(1470,1080994217999302821),(1471,1080994217999442085),(1472,31131979875570177766735876),(1473,1153061708849987774),(1474,1080994217999442092),(1475,103366643876021),(1476,106115355779217),(1477,1787959290313760772),(1478,8523620443),(1479,1837530776884428881),(1480,34155733477832071730741252),(1481,129757137567923),(1482,594280135746114734493764157585),(1483,508967237811044429),(1484,463926292258414633),(1485,3173083187703512612868),(1486,108312969494662),(1487,28412966877248269764984855),(1488,3431436710868706017286),(1489,118209782145156),(1490,508942496047636512),(1491,25993934488755812022927364),(1492,77378373745326616365891759),(1493,106115288703030),(1494,8523726907),(1495,17248559230),(1496,30239925477401),(1497,77378373745326066475860143),(1498,6936791013410990202905),(1499,4021840617514677665836),(1500,5570486294),(1501,27808430148951558582222852),(1502,15089819488501457166344),(1503,15089819488502061203481),(1504,14610082545395875258407),(1505,53330676416537),(1506,3691167763),(1507,3691192339),(1508,105559626096665),(1509,53332421550148),(1510,572010485097603104),(1511,77380661375804228358561998),(1512,106115690905654),(1513,869298094457921700),(1514,103366241173541),(1515,609136019573626447386241253544),(1516,140752253845691),(1517,288263915149074478),(1518,274751466596843564),(1519,14430150857),(1520,8117549280517545885829),(1521,515045322516465967765447049350),(1522,66497856626595601866014800),(1523,106115490046133),(1524,1026932878649893029),(1525,167681563672652),(1526,14966317178),(1527,8254840870),(1528,33853243727977340482420752),(1529,3726625152843020312601),(1530,16617114660564635238629881849370001412),(1531,7674750854956036792453),(1532,77380144848943668266000506),(1533,1148553159809441982),(1534,782414979427307562329570639898),(1535,130299712094288),(1536,216060074876946),(1537,12953510069),(1538,12080291865),(1539,436889300592959505),(1540,328785314934104086),(1541,12953329680),(1542,125357748953229),(1543,68916889244808477935108256),(1544,247720521641435143),(1545,30239858483222),(1546,1148549312122929356),(1547,120960709206217),(1548,69219305207687468799238296),(1549,549493036112371767),(1550,161079661477892),(1551,436899746759057433),(1552,9408965508355497582782),(1553,77078245444448236198174892),(1554,69827176046639),(1555,17248559216),(1556,69825296998447),(1557,752705931412778017678537621520),(1558,140203571814588),(1559,4132561614353581310001),(1560,4132561614353581309996),(1561,1153042463503851684),(1562,33853465129440271045066768),(1563,7084396500551491420312),(1564,2751774725),(1565,1153042463839396004),(1566,106115221594276),(1567,69822679752751),(1568,9445723861023552479300),(1569,2662705),(1570,14610258207224705490976),(1571,864790645533081752),(1572,167679415926828),(1573,33852284393686771224117264),(1574,59380406231045),(1575,1040453574143418569),(1576,981902929958609095),(1577,1639371844329504817),(1578,103366442524723),(1579,3959873574),(1580,3099395317541934088198),(1581,123314160257375714595717198),(1582,56631425687559),(1583,378330957209452548),(1584,56631627227183),(1585,1148553161084879070),(1586,454889953395154949),(1587,1040449725718405270),(1588,9445881518900375249118),(1589,88859811120683203371794438),(1590,59380540940324),(1591,319778115947659271),(1592,179771359150084),(1593,1148550411030552766),(1594,463924644199129120),(1595,12684107808),(1596,9076870067985376272585),(1597,17249067120),(1598,18610672678221916912980718385530798089),(1599,56631627014151),(1600,11953868506667541897220),(1601,200118431785009),(1602,120960709206212),(1603,77380661380308928101482672),(1604,59380540940356),(1605,55531042119757),(1606,99517749117092),(1607,7932969250889076744342),(1608,68916888789884435450888216),(1609,1157525167309062198),(1610,8523636830),(1611,90712930852872),(1612,55531578957860),(1613,564567156877839405092045127845),(1614,28110846071295950085734404),(1615,1148550411030290613),(1616,436900845800652817),(1617,9076798001594171441302),(1618,69827176439887),(1619,38386863166017186210103340),(1620,50583642480708),(1621,129757137567931),(1622,69825297047574),(1623,74357719596934553157623974),(1624,454903699236519941),(1625,463901000940683272),(1626,116004651442244),(1627,999917878961684551),(1628,633899657944396606092508446908),(1629,70126220906306276918108296),(1630,1837521980522930254),(1631,1153054011127464123),(1632,9076883578782177681577),(1633,108306794856456),(1634,9261373541367982907590),(1635,1824027674583752780),(1636,1783495277937418316),(1637,132506252124324),(1638,8560329690577946796126),(1639,436895898266763281),(1640,9076798001593969074199),(1641,609136625549340423124380074134),(1642,8523395679932774949014),(1643,574473094970082794893887996036),(1644,609136625549358428175966994566),(1645,8560262142083443769477),(1646,574473094970082798742581878982),(1647,633902378359595187678180262094),(1648,8191327264457340936230),(1649,8191327264457543311495),(1650,8523395679932774531204),(1651,990904630581133457),(1652,1153061708514369741),(1653,101167217918126),(1654,8412665660499171803277),(1655,15053002578593220976646),(1656,436892599463739424),(1657,292764215503224854),(1658,463924644064911433),(1659,1067478469435760772),(1660,12027664488512367419431),(1661,56628540227631),(1662,463901001544548359),(1663,2089231806845254059076751080964100),(1664,56631426162767),(1665,98414478770258),(1666,14462814868921438027822),(1667,74355948497810652570968233),(1668,1148538315999994054),(1669,88255311515560969450618884),(1670,1076486768202145926),(1671,1013431426489106636),(1672,119859250946199),(1673,1992356458997280194564),(1674,436900845800595473),(1675,77379554490087314904653984),(1676,1035950524204638342),(1677,905307647540011140),(1678,1013416031379955872),(1679,1153061708312797356),(1680,1126032413833306332),(1681,123709555384516),(1682,1153058959735431388),(1683,7969961819877565268121),(1684,454910296508121096),(1685,4990042282926429514369593045598345),(1686,130298906689604),(1687,74357129233564152391721113),(1688,83019436843090),(1689,1148548762366910654),(1690,1085473625350602905),(1691,508960090515644448),(1692,508966138030718993),(1693,1035950523265114246),(1694,77380661164111953577476256),(1695,1049447026616762533),(1696,972878685320454279),(1697,8560320682280388829348),(1698,83019436843093),(1699,30225949719762040749342724),(1700,8412539555860442194052),(1701,1126025815689494701),(1702,38387933077173461364097068),(1703,8892375604550803300525),(1704,56826302738913760392159305),(1705,508960090515800137),(1706,1062977070912282788),(1707,116004785676310),(1708,9076770979996407218326),(1709,17114505409),(1710,423386199232012313),(1711,4685981953163004616783),(1712,4132561614353581309989),(1713,1842020078028251140),(1714,232759931426677612220204130308),(1715,77380661164113053357637805),(1716,77380661294714143680905388),(1717,454917444139032612),(1718,8449622216635707965641),(1719,557139516457718228401803116712),(1720,1153051262080164028),(1721,77380144799411771631280288),(1722,391858252256043033),(1723,77380661164109754352926880),(1724,7969822195093433688197),(1725,66498779337639293068157062),(1726,66498779337642041847226502),(1727,1013430876733325465),(1728,77380144799411771899830473),(1729,990910679573143685),(1730,8892344075504718184593),(1731,74357719601440902302261449),(1732,9408884439714182586569),(1733,1031427680908943513),(1734,9445881521099398504670),(1735,441397847553171511),(1736,8302025743298712903840),(1737,8781695141208057897161),(1738,9445881516150522241214),(1739,8523368657784919343254),(1740,70126147164355531113824388),(1741,140753327849665),(1742,9445818439364708212889),(1743,7933005276386621071510),(1744,140754267373761),(1745,1031430430157873321),(1746,9445764411014533054645),(1747,1031443076219551945),(1748,137454792908988),(1749,140203102052525),(1750,684616419035742232),(1751,66498889919009148279898245),(1752,77379554490087314904318097),(1753,9076770979996205965462),(1754,4685909894469454929945),(1755,118761551708365),(1756,9408879927867479834831),(1757,35736879628305),(1758,1013428677710028996),(1759,9076798002144061571207),(1760,1080994217999245484),(1761,1085495068914892964),(1762,9445746396616224137297),(1763,328780366661992465),(1764,391843407640846340),(1765,118211795853513),(1766,11207630870),(1767,14430150809),(1768,140752254034108),(1769,1153027619626942617),(1770,1049442079418499241),(1771,1130525566757953671),(1772,8302034753247350628505),(1773,68010268698602297154412704),(1774,1031441426146336915),(1775,77380144848956864553558185),(1776,1031445275444158665),(1777,77380144857966262831538351),(1778,8302007728900203028615),(1779,1044962122512498852),(1780,1126023616666280117),(1781,1153040266158547149),(1782,65289669010057028514816133),(1783,508967235931873297),(1784,9076798003793396162695),(1785,508967236401635369),(1786,1040449724912705683),(1787,1153054011127726261),(1788,140203907653813),(1789,77380144848956864486310063),(1790,534855084371945943980223701127),(1791,7969898751338826875015),(1792,4990042282019735149658621567631494),(1793,631421962890379130255658745928),(1794,1031445275242733721),(1795,9076798003793396162710),(1796,62128917061649),(1797,1062977070777917636),(1798,72846340934460285912645768),(1799,70126220762173494038659208),(1800,65289410679057909309161607),(1801,1013428675763445910),(1802,9224362932134474285104),(1803,1085493419378966716),(1804,7932955736241568268438),(1805,140203907653852),(1806,13503584177088541343783),(1807,1013428677710069956),(1808,140203572076757),(1809,8523224525002509721750),(1810,1144037465621381325),(1811,8302025743848535490655),(1812,137454792704093),(1813,101167352160420),(1814,243207575561093124),(1815,103366375415977),(1816,125906363785385),(1817,423386197419933718),(1818,1031430430090764457),(1819,9445818463007362744489),(1820,8523251547150365376678),(1821,47834460635158),(1822,9408911461862038323398),(1823,589329584920792349826102902918),(1824,1837528577726980174),(1825,9408924972109151125670),(1826,71335183677961894102401192),(1827,88859848212345678522023942),(1828,1040457421293019305),(1829,34155954870293305093595161),(1830,79171347292193),(1831,83569393803297),(1832,132506990641345),(1833,129757137453228),(1834,224855832567814),(1835,959366236768223379),(1836,123709689569481),(1837,51682885427225),(1838,1153058958325833902),(1839,1080985414120415257),(1840,14832804046),(1841,554661822953447983371139596433),(1842,140753327907009),(1843,131957436235919),(1844,391858251249369095),(1845,12027736547755672788998),(1846,69825498636310),(1847,1148518522441375894),(1848,3006791),(1849,572017632124526614),(1850,633900866833304714877286711468),(1851,1044961022799421613),(1852,125908511531209),(1853,140203907670206),(1854,1125962035759685649),(1855,27204004159657838140555282),(1856,1026932878649892999),(1857,864726316451528728),(1858,3579091739247060246597),(1859,38085295888482371839295534),(1860,40878466961410820634091620507504132230),(1861,6789163015433339715719),(1862,824251651280019591),(1863,92369177993301),(1864,1031445275242807497),(1865,74357498236005667703169159),(1866,9445602264933259804825),(1867,131957302001805),(1868,554661822953447988319411708054),(1869,75566755943870342846128210),(1870,87046238103985949964959760),(1871,138003474981060),(1872,140754267316412),(1873,9408947495604309180605),(1874,7969898756287098986646),(1875,137454793007292),(1876,1148550411634647238),(1877,1567303803656110161),(1878,4685909891720273322016),(1879,114905475432480),(1880,140203706032311),(1881,571985728915503451014106456151),(1882,954875284611965093),(1883,9445818460807936712880),(1884,77380144799411771630887057),(1885,15101255893),(1886,16174915777),(1887,14698610901),(1888,463926291520200745),(1889,132506520920245),(1890,140752858030261),(1891,8855504633851362640032),(1892,9445813955008950403232),(1893,56628540252201),(1894,463893304023654407),(1895,1148553160883445982),(1896,463901001544704022),(1897,17181663413),(1898,140751247286460),(1899,995412079304810661),(1900,3579087231799477575686),(1901,463918595274121235),(1902,8117382613241506299972),(1903,33539064520742),(1904,463901001477644326),(1905,70427898945374174727151781),(1906,495452590436966473),(1907,495452590638293065),(1908,120960573923397),(1909,66498778815166203975770182),(1910,1148542163887775922),(1911,1153054010523426989),(1912,15101305038),(1913,77380144799411771899814089),(1914,495452588557393927),(1915,21103786592988684213023148394886086660),(1916,10846928735012546469897),(1917,463926292795531271),(1918,4649011904371877331020),(1919,121502545084448),(1920,508962288800735305),(1921,9408839397120100843670),(1922,47832447107091),(1923,13503584176538181550119),(1924,234200375970807812),(1925,554661822953434477520529596566),(1926,391859902127611912),(1927,72542190500184229759320105),(1928,7969961814928219381907),(1929,12282405017),(1930,9408852905719624155286),(1931,139644487065687),(1932,139652338819167),(1933,1080917243191697440),(1934,9408884439712303276198),(1935,9445818456959444689056),(1936,53332421533776),(1937,62127776063527),(1938,123709488275652),(1939,34156213138218936416452684),(1940,108311089848390),(1941,8191327264454791602311),(1942,279804977871408416812245041188),(1943,69826371084375),(1944,30830486416546749686530052),(1945,38386900045993434027507756),(1946,1013429776953213073),(1947,123709689569425),(1948,124809335447748),(1949,53332622811168),(1950,1080990362929848399),(1951,30829305680793252013326340),(1952,3431499767861364768844),(1953,9076870067985376010409),(1954,21761550277852453192908804),(1955,247606143699950350403966746630),(1956,17531416839961858464342022),(1957,508967237542551600),(1958,14832746700),(1959,1810638),(1960,436896997912944708),(1961,2292159902540267738383500297412612),(1962,495452587550908438),(1963,999917878961954963),(1964,8560118009301034123397),(1965,77379554481079565961142425),(1966,9076622342514455814294),(1967,477901076598062975933941399685),(1968,61026586763311),(1969,572004986935435337),(1970,30226798337552225583816757),(1971,454899300049502253),(1972,846777347407683748),(1973,7933005263191407771793),(1974,234200376306352132),(1975,1783478785128718412),(1976,13503521126143398363185),(1977,8449433044008532385925),(1978,77078245480485829779841196),(1979,222854899623056136557652131844),(1980,990909029500354713),(1981,990909029500002437),(1982,9076870067985173766183),(1983,47832447229977),(1984,9076870067985174806567),(1985,1071983720276615337),(1986,963883583378350217),(1987,74357830308926942525276326),(1988,454892702644117512),(1989,9076870068535266394247),(1990,30830929165428868883472390),(1991,3800484190580187258921),(1992,74356870835014338048475289),(1993,463901001410486280),(1994,1071984270166507591),(1995,887253111956381721),(1996,391843405828792327),(1997,391851654179504153),(1998,423386199232012307),(1999,572010484828921881),(2000,9445746397715535364256),(2001,896271856888840265),(2002,47833453879321),(2003,16782821947026167265237107175562993670),(2004,572013783363805225),(2005,3800484194979173294118),(2006,7416419872882147139734),(2007,1315079681447624741),(2008,55531914371117),(2009,1842007985816510510),(2010,70125630574459423940616337),(2011,3800484189480675614761),(2012,12953329760),(2013,7932955736791659626649),(2014,122604069773350),(2015,123709823557758),(2016,328789163828871193),(2017,2089249139819303473292536413569028),(2018,3468379745757845430296),(2019,1035941177416278183),(2020,292763116058746912),(2021,486445391383273513),(2022,4685981954812271992864),(2023,4685981954812607651913),(2024,34156176249234388490338350),(2025,1062975421309026341),(2026,17531453733450004876681220),(2027,572024229798355023),(2028,30226244885681618611650564),(2029,454899299512557576),(2030,454917444138770437),(2031,463926292795170823),(2032,15053115173532513001548),(2033,436891499951816712),(2034,3726683708984293662752),(2035,360328106927792153),(2036,68010268698602296885641361),(2037,143617668984422448746939432964),(2038,62126769537065),(2039,423386199433338905),(2040,423386199433158681),(2041,14610393325660497461292),(2042,62126769537069),(2043,62129789599789),(2044,454907547997511750),(2045,436895898468458528),(2046,2292135137996567806707508437196844),(2047,30829748429675369062522886),(2048,508966137762521136),(2049,52232104517700),(2050,572019282465841222),(2051,69826572509254),(2052,4888635183343634662821144357437576),(2053,69826572509243),(2054,35738154770449),(2055,15839535297),(2056,3726625148993857298473),(2057,67627347927078),(2058,572019281996005414),(2059,37222724842574112684836277900165177429),(2060,247727119852183589),(2061,56630687752199),(2062,2213857015965065551913),(2063,292766964819337257),(2064,508950742452011053),(2065,53330676359185),(2066,11207630901),(2067,1787975784867184646),(2068,10883822211064196644870),(2069,98531217785703672605704233),(2070,62128782958640),(2071,62126769250321),(2072,319784162456428548),(2073,3468379745757710974980),(2074,55528558764037),(2075,14757962765303624187982),(2076,15089828495700107870212),(2077,1148553160011006142),(2078,572024229798141991),(2079,17248559200),(2080,2028468767025094827517420203196420),(2081,123616465476733266517180420),(2082,52232909922372),(2083,1010189298707624892906248667140),(2084,2048763557540407333751741470523396),(2085,2089311044680208033113542966165508),(2086,15053115169133661093947),(2087,441403896880578610),(2088,432396697558696012),(2089,1153061708514517214),(2090,9445881516150925017271),(2091,191321466445903),(2092,1825632291587963895034968969199622),(2093,980486898641324024753576853548),(2094,8523726947),(2095,30239321407495),(2096,138237649400780629894043663766096464013452380879406191558281756680),(2097,9261310487124506099878),(2098,2089311044680134223620899460161575),(2099,8301904129064598634656),(2100,119696495503616688075235404),(2101,20937369397428294398830765387922489394),(2102,69826572435503),(2103,1013416031178588313),(2104,66498041314734712008998964),(2105,1144013819610578968),(2106,8117382627536097116184),(2107,544748325827777153166458822680),(2108,42207005268591343456993108860921774096),(2109,140203907580085),(2110,9408708772937214402710),(2111,8412706195643724668980),(2112,18777576753130527566174610258894454800),(2113,8412706195644597207064),(2114,74357498236005667501957255),(2115,16845365342),(2116,74356059178275094828253334),(2117,3221561349),(2118,1148517972685094966),(2119,246385370939037142761162885283076477624344),(2120,123705863905296),(2121,118478493701241618152095750),(2122,2619680866042317520900),(2123,869294240327712792),(2124,125359157444704),(2125,869294245697232992),(2126,3468402264857574277144),(2127,6198529397714756214836),(2128,3136189716049170718726),(2129,35737685065773),(2130,5963243847105942717211837374693382),(2131,3763586205431351590988),(2132,1837538473264382023),(2133,490917101146767368),(2134,782408632714351059412952883236),(2135,74357830277398994273820838),(2136,13429720622552909643784),(2137,6198529394965842673717),(2138,1582206233910950066548568422924292),(2139,30226798351064124178899015),(2140,14905518706793661481010),(2141,9408695262138332397718),(2142,103916063162422),(2143,1783487578738401321),(2144,1639370194458222636),(2145,1153058959735431342),(2146,121509457428552),(2147,1085493417768157348),(2148,131956227309664),(2149,121508920557632),(2150,11964228463152678199797037170249744388),(2151,17115270922836599037822069738538319876),(2152,16783450788389053093169736400890904582),(2153,28412966863737468936708100),(2154,3468379745757845192708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696955,get4 s2696955 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696955 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fc28b816d13d1 0x271c44e88531136 0x257c86a908b04d2 0x324079870d02ba) (w 0x242c25c84ef006e 0x2ab4427483fa166 0x6426c854310de 0x3cc386815d21aa)) (q (w 0x20fc859890b0972 0x28440ea83f8907f 0x257e2948549084e 0x12e40bd8f650d6a) (w 0x271e26b87fd0532 0x9024f4cbc103b5 0x2fd43f381a1047a 0x1ad41c290590dbe))) (q (q (w 0x19844e38f6509b2 0x1d1425c83b7077a 0x5ec14c8749105a 0x415c82049c782ea) (w 0xc2c3f84aad8826 0x3fb2820c5291783 0x40407589c70576 0x1f9c4f449c781fe)) (q (w 0xa6415e83250646 0x1d1439f89c713d3 0x271e07f810101d6 0x257e3fe84d712bd) (w 0x2fd4859c1a11421 0x13641c284190dbe 0xa6425c817512be 0xfb40f0495f876e)))) (q (q (q (w 0xc9c26c821317eb 0x257c15e830b2082 0x3d9435a82990972 0x257e3db84b90532) (w 0xfe2564cac903c1 0x199c56481d71906 0x42b431b82031dbe 0x40444038c99043e)) (q (w 0x257c0bd838b146e 0x12e41db83bd138e 0x1edc3a4882d103e 0x3fc08080eb0e7e) (w 0x1d243fe8aac92bf 0x2ab604b9060938f 0x2b2625c89c72169 0x320e1098edf2199))) (q (q (w 0x1a3405c81d70169 0x2d618586b50b9e 0x25c19382031dbe 0xe442298455043a) (w 0x13647988e6b02b6 0x434476582bd13d2 0x12e414c8ac902f6 0x1d543a487d50e8a)) (q (w 0x1cfc3db87ab0efe 0xd9c80681588f6f 0x3ac4af87b69593 0x1ede08080ff02ba) (w 0x227249bc93710f9 0x21aa4afc8f31282 0x426c44e501185f2 0x40ca830c85f117e))))) (q (q (q (q (w 0x12e427787b702ba 0x426e386883f1216 0x21aa838d07110dd 0x95c6d69071211e) (w 0x6484584d90a86 0x242c27787b72136 0x1c340ae84b9107e 0x20fe74284d88f6f)) (q (w 0x20fc742c3b71db1 0x12e448584ef006e 0x3b6615d8364907f 0x1d1439f8d1313d2) (w 0x13bc01b80c901d6 0x344a838c90b0972 0xa6c19182bd2032 0x32407587450fce))) (q (q (w 0x41c425c84ef006e 0x2dc74e50199216 0xaf4508809703aa 0x1ad43f890410402) (w 0x11543f78e2d0532 0x1d543a289030896 0xdc064873f0efe 0x410480e445589de)) (q (w 0x1fbc71682990d6a 0x406465e890308aa 0x3240758e550e8a 0x13bc01b85450a8e) (w 0x218222ac90b0972 0x23124dcc8c11372 0x2bea74ec8b9218e 0x10942d050198686)))) (q (q (q (w 0x136406480eb1a8e 0x12e4277803708aa 0x1c343db883f1216 0x386c451445582ba) (w 0xd9a41fc8a5113e 0x42dc2cf86b50616 0x380a80ec3f920d6 0x418c74d4e03a0f6)) (q (w 0x41e41a486130b92 0x23e446a88fd11fe 0x169c0a690751c06 0x6a480e8f8d0896) (w 0xed441f9077059a 0x13bc134826b033e 0x4400b81e103ba 0x12e448590330002))) (q (q (w 0x15142a1870d02ba 0x115426b87b70a8e 0x3a6e4a090729c07 0x225c44f8dab120d) (w 0x241e7418e9b114a 0x213c17c81610701 0x41c41f886f0676 0x4400b81e104ae)) (q (w 0x42042d3483fa066 0x2ddc7c6844b08a6 0x6a441f826504da 0x774277819f120e) (w 0x4008801703c2 0x12e4485903301e6 0x135c2a3854502ba 0x1edc2a18e0308aa)))))) (q (q (q (q (q (w 0x115484f483f8e1a 0x300c45b4455907e 0x27a4689483f914a 0x13bc01b87450e7e) (w 0x55a483c90b0972 0x18dc2d3869304da 0x20442258453043e 0x151c26b8cbd100e)) (q (w 0x1cfc3bf8e55103e 0xdc07580e3120e 0x5ec25c84ef1216 0x23fc0b08a249c07) (w 0x21ea512c867116e 0x3d3c7644e9b9c86 0x76c76f8262a03b 0x21fc74d8870a083))) (q (q (w 0x55c820819f203a 0xc8422485a3029a 0x3b2c15e8f311cd6 0x1c3408390950532) (w 0x39543ea83b50b9a 0x38c483873f0efe 0x13bc485803701d6 0x1edc7018a3702f6)) (q (w 0x168e22a84b902ba 0x39ac7a290b118d9 0x28dc2d185a10916 0x38c075817b1c06) (w 0x115472a881f0faa 0x13bc01b815d0f6e 0x169a2d1c90b0972 0x344187832b06c2)))) (q (q (q (w 0x205440f87710f7a 0x30bc6298a270896 0x2ff2195c2150472 0x1dcc3da879b01a2) (w 0x1a2c2d381570efa 0x1aa4195826b04da 0x77411c82150d62 0x5c81a8fdd189a)) (q (w 0x15142a390330022 0x168c22a87b702ba 0xcae25c84ef1216 0x40ca386c2f90591) (w 0x57419584d9072a 0xcae25c85a308aa 0x192436883571705 0x1b8c69286f7116a))) (q (q (w 0x1c9439188f088ab 0x21e463d84548b47 0x1ed62b685430ee3 0x19c434c8a130dfd) (w 0x1b440b18ecf0b7a 0x218445888f72132 0x416234cc5a311da 0x26123dbc385077e)) (q (w 0x1ae45a689fb0622 0x187486385e50456 0x241e3718afb0c76 0x11cc35186712185) (w 0xb40ef83f704ae 0x1b8c2768d13006a 0xae485249858c76 0x14b439e86b50f22))))) (q (q (q (q (w 0x13cc3db8f65077e 0x12e448390c5130a 0xe0c07180eb0ada 0x168c34c84552192) (w 0x1edc27946998ada 0x1c8c4838871130a 0x21f41c1856d0972 0x1a642b78879130b)) (q (w 0x3ac25c87b509b2 0x145c6b9469981c6 0x57434c832a8f6b 0x289e37284208d33) (w 0x16f46908d738936 0x158c39781631e3e 0x380c78c88f29c07 0x219c47c88ff0c76))) (q (q (w 0x15b40ae84e50d32 0x158c4bd46998656 0x380e438887712f7 0x213a637c03118dd) (w 0x26d443e838b1c06 0x21ea701c4b90b46 0x3a6e391886d20aa 0xe447b7873f1fbe)) (q (w 0x15b425c8723136a 0x38c0758e0310fa 0x407601681dc9c07 0x380e0ae8e030655) (w 0x1cbc4da897b16ad 0xd480e49b58b9a 0x4124637cc6f09e6 0x26d447985730ade)))) (q (q (q (w 0x38c701886711fe 0x12e434c817b01d6 0x124a34cc32b02ba 0x31bc1fb82bb201a) (w 0x39543f287b700ae 0x12e420c87a1140e 0x2b224dac0e301d6 0x35cc2de4ac98576)) (q (w 0x1ed446790c51a4a 0x213c43b81630e5e 0x35ce21183850f6b 0x289c69249b5936a) (w 0x36142de88490936 0x1ed2424c72f2122 0x15b40ae8849162a 0x12e426c85430656))) (q (q (w 0x108c213884f10ee 0x15b44da84d920a2 0xcac2ba85790af6 0x21f425c815d0d32) (w 0x106464c83628f6b 0x3ac07187491093 0x15ec3da817b18de 0xcac25c86990af2)) (q (w 0x259436890bc8f6b 0x2f44512863b1706 0x41c2b6886f10f2 0x231419f88b4936b) (w 0x380e43288ff11e2 0x380a512ca25118d 0x261426c49b5936a 0x12e43b888790a86))))))) (q (q (q (q (q (q (w 0x28944da856f0ada 0x261608380eb01c6 0x26d63978731117d 0x21bc43c83431301) (w 0x380e60c8860944b 0x31bc0b98e650bd5 0x432c31d84191caa 0xe0c25c8a252132)) (q (w 0x28942a184d91ae6 0x15ec43e84b9136a 0x15b44c285750af2 0x15e42bd8848930b) (w 0x5ec6378e550d32 0x57425c87b5130a 0x10b434a46998656 0x414421890008f6b))) (q (q (w 0x261619083649093 0x158c135887f12d2 0x14944244a2590ee 0x1ed420c4849a05a) (w 0x10b45db47b5971e 0xdac2ce86951ae7 0x395463781750576 0x12e4135902d0f6a)) (q (w 0xaec6374e658ade 0x32f42cd8e5506d6 0x9ac8168e6509b2 0x428c5db4e658972) (w 0x9ac8168695085a 0x39545648c6ea003 0x400421284190f06 0x212451284d90af2)))) (q (q (q (w 0x12e4135902d1cca 0x289634c832b02ba 0x3996368835317f5 0x21bc393873311e5) (w 0x42f42b1893ea003 0x3a5280ecbfb0da2 0x407443388b702de 0x3a56437887717a2)) (q (w 0x3a5280ec5630b75 0x21ba74ac56d2002 0x21b2819cf190e4e 0x2f445fd90418da2) (w 0x3a542b68f1910de 0x2894195815d09ca 0x97436e8f329d2b 0x5d415c81df0d6a))) (q (q (w 0x13cc6378057006a 0x3bdc20c87b71caa 0x15ec2bc84b9140e 0x279277bc0e301d6) (w 0x217a799d03f05e6 0x145c6ec4e039c06 0x3ccc45788a90ac6 0x1094216869504ae)) (q (w 0x15d42b68ef7070a 0x95c799886c9def 0x380c77b84d91092 0x12e427284d310de) (w 0x15d4512856d02ba 0x289634c8e950656 0x433a701c29d0e91 0x14b435a86330536))))) (q (q (q (q (w 0x3cc420c85c518da 0xe4468984f308a2 0x395407180eb0716 0x3a5625c817b18de) (w 0x136464c852520d1 0x395439f87fd1d2a 0x5ec63780eb01c6 0x57425c8699144a)) (q (w 0x3fc27946998656 0x1d1456489e8944b 0x38c39c877b0e7e 0x3ac25c82991cd2) (w 0x1ad476587ee9593 0x3a5625c82990a5a 0x1f8415e8bc10d69 0xfdc50881a903aa))) (q (q (w 0x15fc228844d138e 0x3a544e3c8090532 0x12e407187451caa 0x246436e830e9783) (w 0x246614c81750576 0xc9c0ff80a30439 0x3b2c3f086b50616 0x109448c82bd1d2b)) (q (w 0x15ec09d8419070a 0xa640ad8bc10af2 0x1ecc3bd8e550972 0x1d5c00287750e72) (w 0x271a5e0c0e30e7a 0x271e0718e550972 0xb4427683f11d29 0x56c09d8919057a)))) (q (q (q (w 0x152482b8427138e 0x2b245e084d90a4a 0x1ecc3bd8e550ffa 0x1d5c00287750e72) (w 0x3ac19580e30e7a 0x1a6425c82991cd2 0x74c1b2477582ba 0x1d144f482bb1422)) (q (w 0x39a407580e30e7e 0x230248cc4b90532 0x406443e49c79d3a 0x1a4408389c710f2) (w 0xaf4508817303a6 0x1fc4101830b0cce 0xa643f086b50db2 0x10b448c8ecb105a))) (q (q (w 0x13641c18385084a 0x15d42b78f6f197a 0x395439f87750ae6 0x39a4075832b01c6) (w 0x1dd634c84b90532 0x25c05c81d71559 0x1e9c3a9848d043a 0x9b434740b98e72)) (q (w 0x28c05c868d091e 0x5ec76581a11e0e 0xe2c1c8873d0eae 0x2e639c877b02b6) (w 0x1d5e0bd8c831439 0x14b435a85cf0171 0xe4441687eb0832 0x12e414c838b0eae)))))) (q (q (q (q (q (w 0x25c05a83268173 0x113422c8457043a 0x56c3ab81a10172 0x12e414c838b0722) (w 0x1dec3a98e5502f6 0x38c39c87b30f4e 0x32642928548812f 0x25c2bc8fe0816b)) (q (w 0x12e405a84d90722 0x25e72a87fd02f6 0x15cc7b78cbd06c5 0x1d1439f89e9012e) (w 0x5ec15e80e31caa 0xa640758e690eea 0xcac0ae84b90d32 0x17243348f86812f))) (q (q (w 0xd4c38d40b58d9a 0x40c27940b98da2 0x1420c876b08a2 0x38c07584b91caa) (w 0xefc02b83f48207 0xd8e0ac8366843b 0x21f222cc1a90bfd 0x194c85c46998e5e)) (q (w 0x86c0f047538e06 0x1dae3e3878a8eaf 0x1dd637189cd10ed 0x225c44c86e30171) (w 0x1afc2f247f1914a 0x21b4789884e9233 0x425c43749c790d6 0x5744e349e990d6)))) (q (q (q (w 0x1c9c3f849c7812e 0x3b3a3f8c8a51132 0x280c556c6cd0cee 0x21e469288fb1593) (w 0x23c25e0c6e30df6 0x168c5e088ed1a4a 0x18442f24bc18dc6 0x172474ac63b1907)) (q (w 0x2f0447c88fd11fe 0x2f04135902c9783 0x15b4228845708b2 0x2f1607f8bc49d3b) (w 0x25044b48ac91185 0x230431d88c49593 0x77277bc98d0dee 0x3c143a4801b002a))) (q (q (w 0x23c483788c49e67 0x3bde77b89b510ca 0x3e1e135908b1e11 0x229445080b51145) (w 0x1edc798489f913e 0x441fc4fe18032 0x231c0b78dd2a033 0x374e800886711e6)) (q (w 0xbe40b78ab306f5 0xb0c35e8bfa9567 0x36ac19e82f9121a 0x412642f88ed117e) (w 0x862559c33d1565 0x41660d390558062 0x4040d3905509e5 0x21aa82ac7870e7a))))) (q (q (q (q (w 0x9ac34a5063812e 0x1f2c0d483c8a0d3 0x1e343e090591e66 0x3cce20a90470732) (w 0x1a540f0862f1fa5 0x3a5447f4fd384d6 0x23f447c85c91fa6 0xfac57f83ed0eea)) (q (w 0xe0c25c84ed1e66 0x25c6e44e958032 0x3a5400c84b909e6 0xf2274ac0970656) (w 0x13cc0d48efd070a 0x1f4400180ff1e0a 0x15fc3ff880320aa 0x25c19584b91d2a))) (q (q (w 0x3bc443b4e958032 0xe0c74a84491d3a 0x3a56831832b138e 0x150c76e826b1091) (w 0xcac74a84b909b2 0x9843cd4e95a0c6 0x198c78488232116 0xa7c0d381a11f0e)) (q (w 0x3a7616882d50626 0x8145ee878106c5 0x416c3ef86b50dba 0x9641308269059a) (w 0x4400b908b03ba 0x3a740808f871b92 0x12e42bd8bc51f52 0xcac04b89c71d2a)))) (q (q (q (w 0x3054767420582ba 0x2acc46143638d9a 0x41242af836310c6 0x400444f8bc11ba6) (w 0x42fc3ab86908f03 0x684783879f0f02 0x1ad410c829f033e 0x1cfc39c87e10f0a)) (q (w 0xefc1f583ed0e92 0x15fc291852d1e66 0x12e482a87ff1046 0x2292348c3830ada) (w 0x2f1434847579ba6 0x3ccc81b46918032 0xf1457f8f05000a 0x12e427686910352))) (q (q (w 0x372427946918032 0x6425c86910f03 0x21ac7788ac88d23 0x11242288b3f10ee) (w 0x1a462b687570d22 0x312a3efc5c91905 0x1e2460982630422 0x31bc82c902b053e)) (q (w 0x1f347f087b71cd2 0x98e00c84b920aa 0x13b42bd8579178a 0xa7c3c490be913f) (w 0x1f3473490592056 0x41547f087b71567 0x2f145e0c0190972 0x1a442bd8579113e)))))))) (q (q (q (q (q (q (q (w 0x30564a0886a913f 0x13642a1875710de 0x271c0ae832b0d22 0x74404b82050972) (w 0x1d5e21390188d23 0x145c8288dc91136 0x227442988991bb2 0x2ff43d24c838a86)) (q (w 0x1ddc3f080d10f7a 0x99438187530d6a 0xbe446240d18d1a 0x1b0c70b82c310ca) (w 0x41840688ef71922 0x77412b81a1059a 0x4400b908b07e2 0x37241a48431084e))) (q (q (w 0x15b42798c8320a2 0x15e40ae8097040a 0x150c19586910af6 0x12e40e889c709b2) (w 0x1fb436e8c1a81a3 0x9943e687d30f46 0x484583c91826 0x41545598f308eef)) (q (w 0x1d5c78447778eee 0xc4a3abc21d20a2 0x304c3e9882b0cc6 0x1ef6000908b0792) (w 0x1e2460982110f3d 0x31bc82c902b053e 0x415479887cd1cd2 0x15e43ab87770f7a)))) (q (q (q (w 0x12e426c86910af6 0x25c4e380d109da 0x2f140e8815d0656 0x1e02068c1d1138e) (w 0x12e40688019113e 0x8140ae8097138e 0x3c22068c1d10656 0x6a47828aeb1872)) (q (w 0x57404b80d1040b 0x199a068c1d1138e 0x1a4634686950476 0x25c3bbc0191e11) (w 0x98a3c0c1d102ba 0x1e0408084f31782 0x15cc4e380970972 0x74419580d10ade))) (q (q (w 0x98e0e889c7178a 0x5747828aeb1e11 0x271c00c81a9012e 0x23fa131c26303a2) (w 0x21e44a081071bee 0x3b23c0c30d1e4e 0x21aa3decf051872 0x1ef40d48f070f02)) (q (w 0x1f5c3ce882b0eb6 0x13642a185990a8e 0x57404b84b904c6 0x15bc2ba8573138e) (w 0x98e0e8832b01a2 0x1ddc3c0c10120bd 0x7444e3815d012e 0x1f860e889c7178a))))) (q (q (q (q (w 0xd9c6c787e706d1 0x166c2a387d70fde 0x15cc25c87e109b2 0x271c06882630ade) (w 0x271c10281d10656 0x3460e8815d012e 0x2152102c3c909e5 0x1a52131c2eb05f2)) (q (w 0x227e346866704ba 0x1d8c57f80c901d9 0x2ace00c8419140e 0x2f5a575c93d109d) (w 0xa94368835315b6 0x244e489886c95b7 0x244c42a82a514e5 0x574435886f04c6))) (q (q (w 0xdaa489c1d1012e 0x2dcc45f4a7382b2 0xfe25b9c85f113a 0x2c7c7ba4bc18d12) (w 0x25be1a4896e97af 0x3a0c5e88bfb0fe2 0x20fc42787f105f2 0x20fe741856d0aea)) (q (w 0x2ff674190970fe1 0x884246806b03c1 0x5dc6368f2d169e 0x2ae40d290650146) (w 0x56c35a87030dba 0x1d643c187e30b8a 0x10643ce8f8d0ea2 0x20fc5fe85790fb6)))) (q (q (q (w 0x33406484f308a2 0x57404b84b90006 0xe540e8832b0ada 0x1ae06883910716) (w 0x21bc13181731879 0x3dbc39f87f118de 0x1ac4f4856d0aea 0x25c19583950722)) (q (w 0x12e406881d102ba 0x812035c4b909b2 0x28e00180ff2096 0x28c0adc7810e7d) (w 0x15cc2b78f6f0f9e 0x8160d48faa8147 0x2bac17c90011609 0x28c437886b109e))) (q (q (w 0x28dc26c8391072a 0x25c03580d10972 0x8860e8815d0656 0x15e42bd815b0fb5) (w 0xe541c88bc50442 0xcac25c806b09b2 0x22fa035c0d103a2 0x9744bf415b92be)) (q (w 0xd2437186670cc2 0x21ac84188c7061a 0x151c3eb882b040a 0x15cc2ba85990b36) (w 0x150c2e6815d012e 0x744195806b0a4a 0xca2110c0d11226 0x56c0ae884f05f2)))))) (q (q (q (q (q (w 0x25c03585430442 0xd0c764426383a2 0x25c131886a861b 0x3f74825426383a2) (w 0x17145cc8fdf0a62 0x231a246c0d10972 0x56c13188991592 0x8842a1856d012e)) (q (w 0x1ac2928913091a 0x2dca0adc1d10656 0x150c2e6815d012e 0x74411080d100d6) (w 0x1b9421d851c84c7 0xbe42de85bb0dfe 0x98c19487331bd2 0x15b427284d3067a))) (q (q (w 0xcac575806b0a86 0x98e0e8815d0442 0x3c1482881d51931 0x226c51e83f90eae) (w 0x37642de851708e6 0x98c44e88530e66 0x15b40ae809715d6 0x1ac29285430b9a)) (q (w 0x15ec11080d11226 0x21bc0e8832b02b6 0x1114119864e80d7 0x56e0a580610dfa) (w 0x28a110c1d1138d 0x28dc26c83950722 0x744068832b0972 0x314c62640a38442)))) (q (q (q (w 0x2f140764263a06a 0x3c1c6f982630a3b 0x1d8c40e882b0f7a 0x16642a38cbd0fae) (w 0x15bc110848d0146 0x25c19585730aea 0x74403580d102ba 0x12ac250864e8147)) (q (w 0x1b8c4a285b70dee 0x2c7c50142638e4a 0x1b8c53082c31eea 0x23cc15282ef0da2) (w 0x12ac78744a1915e 0x744747466188e6 0x1c944a28d688ea3 0x19842db4757854a))) (q (q (w 0x28c43b46618a2e 0xd24371815a8eb3 0x1e0628b901c82b7 0x3bc44b1826310e1) (w 0x1d4451b85cd0ada 0xe4477e84490eb2 0x28c06884b909b2 0x226a3dec1d10656)) (q (w 0x1c9477887bd0cc2 0x3bf4224845710fe 0x28c195856d012e 0x1ac26c8391146e) (w 0x1d4406884b903a2 0x157c1b146618eb2 0x258c438887b04c6 0x21ac2e6856d040a))))) (q (q (q (q (w 0x25c330852310fe 0x28dc11080a30656 0x12e43ac875101a2 0x1b341ad420583a2) (w 0x1c944b4833510f6 0x1234051887710fe 0xb2c10285430a4a 0x15b4035835f0442)) (q (w 0x25c43581d10656 0x5c64c420583a2 0x136474e90511b92 0x15ec7d48bc50fc2) (w 0x28c11082050af2 0x25c19584b900d6 0x1ae06881d102ba 0x3841c890430831))) (q (q (w 0x25e25c80e709b2 0x25da051c03905a9 0x213a068c33b02d2 0x9dc197415d980a) (w 0xd4c396837f06f6 0x1ac434420585e2 0xcae14c8e688443 0x295c69e43639caa)) (q (w 0x12366bb82770506 0x198604586231c19 0x1d462d48b791ea5 0x1d660c7861f1a85) (w 0xdec1c082831219 0x3d1c10887b48f7b 0xa6419582bd1caa 0x1f86071806b0972)))) (q (q (q (w 0x1fc636883571699 0x1fbc0d686570bfd 0x10542bf481d9eca 0xcf462a44158826) (w 0x25c7f0886b1cd2 0x21b407e84d909e6 0x1c9c37180b90972 0xbdc435409781c2)) (q (w 0x3a3c4278097107f 0xcac72a8c5a812f 0x12e404b80e910aa 0x15bc39386e30172) (w 0x21aa04bc56d0ae6 0x1c9c7dc80b9960a 0x134c3e1889c9227 0x251417b8912928b))) (q (q (w 0x1734747856d09ca 0x3a43e1885e9227 0x15b427284d31226 0x1f0a04bc0970b9a) (w 0x25c78b88f309a6 0x25e2b684e50b9a 0x21ac19e8da310f1 0x25c747884f01d2)) (q (w 0x24344b8837e812f 0xdfe3de83410662 0xbf40b087bd8e4e 0x257e04b89138442) (w 0xdec0a3831712e1 0xbf41a1856313ca 0x271e479816f2002 0x265471a86e71ce9))))))) (q (q (q (q (q (q (w 0x25dc13b8a9f12e2 0x25c24bbc33d20ce 0xd361c0837b069a 0xcc4197897116c9) (w 0x3c5c4e3434d869a 0x1ac04b895f112a 0x2c84717409790de 0x1af4153835a92bf)) (q (w 0xd8e25c8362938f 0x391a4f4ce2f10d9 0x2640144ac998ba 0x1d2401884f28053) (w 0x54c0708d63024e 0xd843f04b058972 0x3a3a3f0c3630f6a 0x10625b2c2ef05da))) (q (q (w 0x6460f8b05084a 0x3c225b9c4b909b2 0x37242798bc50146 0xb1c36385e88147) (w 0x301630a8de697fb 0xd92609c5171d49 0x306e15e8f470422 0x306a60fc4ed05a1)) (q (w 0xc943d14c3d8532 0xc841614c538646 0x145c0458b4498ab 0x175c319879e968b) (w 0xb145018173046e 0x1cfc14b829f0586 0x12e42e28efb0d6a 0x15cc2b78b7298b7)))) (q (q (q (w 0xb1c0f5840c96e7 0x316c35a8297125e 0x24ba0f5c4b90b8a 0x186c734840d052e) (w 0x23341da88ef1e62 0x188c497900898b7 0x7ac35a88f1052e 0x23341a48c5b0b8a)) (q (w 0x12e427284d30a36 0x14b44e683b51d1e 0x42346ba84511dfa 0x3840738a370dc6) (w 0x12e426c83910706 0x21fc04b884f16e6 0x146e323842083d7 0x63c1a4862117f9))) (q (q (w 0x2734497c8ed119a 0x12e426c83830f6e 0x1fbc6814bfd8dc6 0xefc1de82c70e8a) (w 0x23b4497818f0692 0x35d4371852d139a 0x42346ba8bfd0972 0xe0c070801916e6)) (q (w 0x24be25c809709b2 0x3f40c7834916d5 0x213c49788b711f2 0x26a20f5ce8f03d6) (w 0x7ae0f5892f96ca 0x1d7c00c82b30a39 0x12e426c83911ede 0x2dae43681eb023a))))) (q (q (q (q (w 0x2f1416a80390eed 0x4741598dc909e6 0x136400c81eb0eef 0x2ff603588830972) (w 0x22c462dc3491b15 0x136400c87769907 0x2dac5fe8c830972 0x16cc204477783d6)) (q (w 0x21c4131808b150e 0x173443b82fb12c6 0x20844384263876a 0x21dc3928963138e) (w 0x12e413184f301e6 0x21fc17d85cd06be 0xe0c3bb80970ada 0x98e0f5838b0442))) (q (q (w 0x13622d9c5170cc1 0xb12131c4b904c6 0x17aa330c18f138e 0x362c3308b0b0dea) (w 0xd7c43c82fb031e 0xe0c2b6822110fe 0x25c25c826309b2 0x1b445eb426383d6)) (q (w 0x29845018f190dc6 0xa942b684e50586 0x29846b4466196ca 0x1ac44a888d0e4a) (w 0x257a3bbcb65054a 0x2d9416584a10e4a 0x258441044a18eee 0x23e426c8a3716ae)))) (q (q (q (w 0xa945b284b91c62 0x1ddc5ae84a113c6 0x7ac13182cb0cc2 0x1c8c48341eb8ada) (w 0x12860f5815c84c7 0x1bf404e809f0c9d 0x126406146618296 0x1d7c1b1851c8eef)) (q (w 0x15bc2b98f6f0832 0x1d7c1c888788ebf 0x47425c84d90032 0x24a2410c4a110da) (w 0x474051490781e6 0x21c4131887c8147 0x16a405187e104c7 0x15b43af8425070a))) (q (q (w 0x12e426c80190706 0x21b42b78573023a 0x20842e680970942 0x1c940b187808147) (w 0x1e0644e8a3d0ebf 0x1d7e446875f110d 0x304c478905311dd 0x13cc49987e181e6)) (q (w 0x168c2b6845108ae 0x17143f084f29043 0x3bf429686b5183e 0x1f862b685a31042) (w 0x99c0da8c570f3d 0x115c816893304be 0x8fc347482188a2 0xc943cf825f1422)))))) (q (q (q (q (q (w 0x173c2e882bd0646 0x208477e852d0d6a 0x24cc0da48218532 0x80c62b845108ae) (w 0x1ad429686e11dfa 0x431449f42038f2e 0xc8441085a30fc2 0x1d7c10185d1057a)) (q (w 0x1cfc2b6806b146e 0x1e5c1b18809082a 0x136400c832b0e8a 0xa644db84b901c6) (w 0x1284051809710da 0x13642b6878110f2 0x28c25084b903d6 0x1b860f5886a8407))) (q (q (w 0x40b4786826f00d1 0xc943cf478180d6 0x1ad440e8c3d0646 0x1ac3c08efd0a5a) (w 0xd8c40484150e7e 0x1d1439c874d0532 0x14b607184b90656 0x168c43b8563126d)) (q (w 0x202420a8d470a5a 0x1b841b1832b01c6 0x28c43682030b9a 0x12e404b84d90032) (w 0x28e43f84a1023a 0x21e2101ce9b10f9 0xe0c1c8838504c6 0x13cc3288ef484c7)))) (q (q (q (w 0x80c39183c513f6 0x21ac131810310fa 0x15bc36882cb0ada 0x98e5b984b909b2) (w 0x122c20ac15f1075 0x14b60a685a90943 0xed471c86c70c15 0x3cc11284f306ae)) (q (w 0x186c707812d03f6 0x21c443d808b0382 0x1b4425c8a371df6 0x21409b422585ea) (w 0x1d441f48e4d0a32 0x40c3e282250732 0xb2c27284d31ede 0x2dcc2b785730b2e))) (q (q (w 0x14b425c84d90032 0x896035886905ea 0x398c39082dd03f5 0x22c310865104ae) (w 0x21c434686951c9a 0xe142168b7910f2 0xbd41128391084a 0x98c435852d10d2)) (q (w 0x134c2cb84d902ba 0x15b403584b909ca 0x24fa112c6d10dc6 0x1c942b182639426) (w 0x1c945c1835905bb 0x15b411288770da2 0x21fc05181eb012e 0x49c7cc8c9c812f))))) (q (q (q (q (w 0x229c42b80fd01ce 0x7ae0738b048147 0x150c4a080a3109e 0x32f42a3859b0a4a) (w 0x21ba051c0970ae6 0x39f443e42259282 0xd240af80611076 0x89611283998dc6)) (q (w 0xd240ad8d8b10d1 0x150c03580a3044a 0x35d2051c92f012e 0x410c33342258972) (w 0x203c11d80e701c2 0x200c404868d1092 0x1144828857f084e 0x1bf42d182250c5e))) (q (q (w 0x12e41a489931b5a 0x28c04b85250a86 0x2a1a296c86d0dc6 0x316c0ad45a385f6) (w 0x147400883f90ebe 0x109c21587ff0eba 0x15b40358efd0afe 0x47404b85250a86)) (q (w 0x14b405189b710da 0x1b86785888c8a3b 0x4b40288f0d10e1 0x1b8411082fb150e) (w 0x26dc03584e509a6 0x14742288e3b01e6 0x301228ec52d0146 0x28c43b452d831e)))) (q (q (q (w 0x1d461ab8d068147 0x150c0518b650ead 0x21ac28e856d012e 0xdfe396837e8147) (w 0xd64131c72504c5 0x1b4439286e30e36 0x9ec143820c8a3b 0x576159815c8eaf)) (q (w 0xdb4437475d8146 0x80a1b6c94f12da 0x2d64101c7711df6 0x25f23afc15f1076) (w 0x194433b868d1426 0x1dc637186d10e42 0xda41b3820f1ff9 0x21c23b8c77106ae))) (q (q (w 0x13cc1f880f31f5a 0xbd43b8887b078a 0xdb43af88690406 0x166c2cc806b0972) (w 0xd8c72a886d09ae 0x14942b98cbd0a8e 0x25c2a180a30eba 0x2022101c8770ada)) (q (w 0xdb6292857f1caa 0xdb482b83630ff9 0x21ba1b6c4b90656 0x814437475f82d2) (w 0x1dc6732886e840b 0xdfe441837f114d 0xdfc102833f1109 0x1ac4a78597136e))))))))) (q (q (q (q (q (q (q (q (w 0x1a32102c2030eba 0x115c133881b2182 0x152482888490ff2 0x150c21587950716) (w 0x22ca19fc8a90a4a 0xfc41de8263155a 0x145c23988a9067e 0x15b439285bb0b7a)) (q (w 0x8140b185970a86 0x147404b82030eba 0x25c10185430ada 0x165c1b68096840b) (w 0x25e05182050406 0x391a051c18f1ed1 0x25c43f42038b8a 0xbc40b4834c812f))) (q (q (w 0x1b0c0c78660840b 0x98e1a482c30592 0xcfe5b282f7114d 0x6401b8ff11a25) (w 0x32426c84ef0b4a 0x229a1b6c4b91216 0xdfe2a189411352 0xdfc44c83431269)) (q (w 0x22621bfc36d0a86 0xdfc19f889705e2 0x26a442a433f9d1e 0xdfe429885516ca) (w 0x7ac2d3844b1979 0xcfc277837f02a6 0x7ae04b84b906da 0x13bc01b80e92141)))) (q (q (q (w 0x7aa19fc90b0972 0x7ac07480971f8a 0xdb67f7884e83d7 0x80a0f5c09703d6) (w 0x190c49542038f22 0x21bc48981ea86ff 0x5fc13382228a3b 0x1b7c3cf83250c66)) (q (w 0x33ec2e280950d6a 0x106414c87550922 0x1cfc6a387eb1e62 0x109422583eb1f8a) (w 0x55406480191caa 0x16942d084d9213a 0x242c25c84ef006e 0x5fe391837e812b))) (q (q (w 0x21ac2cb83991e15 0x150c269886909ca 0x242c079811d012a 0x1ac0f5851d012e) (w 0xdfe0da8a108447 0x2e7a1ccc69304be 0x9e45094549823a 0x128c04f80c50296)) (q (w 0x21ec8128e428cc3 0x21409746df90fa 0x55436f8519108a 0x32f46228903029a) (w 0x3fc0758e550e7e 0x165c27284d30a92 0xdc74283b501e6 0x88c25c84ef1216))))) (q (q (q (q (w 0x47404b851d012a 0x88a2a4c22103d6 0x25c0f5811d1f8a 0x240c22983988dbf) (w 0x1cf465e8b8f0f22 0x1b7c07f80eb1caa 0xdc2a2806b0a92 0x88c25c84ef1216)) (q (w 0x47404b851d012a 0x8ac37f409583d6 0x88e12b836883d7 0xe0c45a87591481) (w 0x21c451b88788733 0x12ac31186a48a3b 0x1a5412b81f28a93 0x21ac04a87748dbf))) (q (q (w 0x1d6604a88768eab 0x1d767a383230f45 0xdb43aa8097067d 0xab47114775812e) (w 0x2de05b81588f03 0x25a430581bd1425 0x1b342b186150b92 0x1d1e08e874682b3)) (q (w 0x51c76483171cf5 0x3b223caca13041a 0x284c3ca86ff0c86 0x21ec0ac837f046e) (w 0x21c41de85630e4a 0x3ac39e8791076a 0x21a460980e3006e 0x1d1c4db80f300d6)))) (q (q (q (w 0x242c3ac84b909de 0x1dd404a8755012e 0x25e17a886c812b 0x1a4a04ac09510fd) (w 0xa9471141598cae 0x1d1e12f836886ff 0x3cec6b1844b0831 0x47c07385a7179a)) (q (w 0x242c42787558aea 0x12e404a8a090aea 0x1dd631785d68eb3 0x61c05086c312f1) (w 0xb240a582c304c6 0x1ccc4bb42639212 0x22ba3f0c85f0f2b 0x1e5443b47eb9806))) (q (q (w 0x8843ac8fb90ff3 0x30644a2480f90de 0x21aa40dc89d09a6 0xbdc437480f901e) (w 0x207440d8898903b 0x884272856d101e 0x3ee468e480f8eb2 0x1f8240dc7eb05ee)) (q (w 0x1d6440d8fef15d6 0x1d6611082f7101e 0x1f8619e8add1319 0x21ba407c31f0419) (w 0x1ccc10247598eb2 0x1d663ac886a840b 0x7f2068c73501a1 0x63c71a862112e2)))))) (q (q (q (q (q (w 0x88449e87f89037 0x15d403587591262 0x1fe6435886f012a 0x405a40ec1610eb1) (w 0x208627284d30b2e 0x13942698d450dc1 0x2074410879500d6 0x1d6403589310ff2)) (q (w 0x1b86435886f0442 0x7cc0fd861f0339 0x1fe600787488eb3 0x291240ec23f0369) (w 0x99c42448219406 0x20b41c9866309b2 0x1e643d0873d0f36 0xa7c01c81b50f22))) (q (q (w 0xb4416a85f7047e 0x225e25c84f30626 0xfd228bc5171bfd 0x3dda481c38d0022) (w 0x11fc80c4913871a 0x20b41c983c90cc6 0x1e643d0873d0fa6 0x8fc0da87910f2e)) (q (w 0x27dc36d84530bee 0x1ac38480ff0e16 0x242c25c84ef006e 0x39c3a44393812a) (w 0x1cbc570493181c2 0x24de1a4856304c6 0x225a497c92f10d9 0x15ec2bc857500d6)))) (q (q (q (w 0x213a44bc095178a 0x24bc370889701fa 0x24fe32d8706927b 0x25164578a871151) (w 0x14624afca8710e1 0xfe40288137126e 0x12e427284d307d2 0x3c4c4a2451985f6)) (q (w 0x41442138519126f 0xfd228cc2fb136e 0xb61df84f3005a 0x15e42ba84d70a31) (w 0x24f411080950af6 0x3c9c4d483988a33 0x13cc35a83eb0e06 0x1d6c07680c9019a))) (q (q (w 0x1f5c3ce8ab30fde 0x15e41f483850716 0x47411082fb0af6 0x146426c8019127a) (w 0x26dc49b84b9012a 0x24f417d80950aea 0x1aa448e40ed8442 0x26dc4af8f0a8733)) (q (w 0xfae17d84e509a6 0xfaa28cc9031b91 0x1464110857501e6 0x3b4370889709da) (w 0x4242076c095127a 0x88643e814d16b2 0x24ba1f5c5c50a61 0x3b643580ed0726))))) (q (q (q (q (w 0x1b547248abf1e85 0x95c424887c8a33 0x5cc0fc81f30c32 0x70472488791932) (w 0xfe41da805110f6 0x428421384f315fe 0x3b425c802d0206 0xbd404a85790aea)) (q (w 0x5740764103823a 0x14c4081886c8a63 0x257a081c4b909b2 0x40c2ba89b705ea) (w 0x26dc0964103812a 0x15d408188768dc3 0x40e4368531012a 0x14c6397849b0b79))) (q (q (w 0x40e035810310d1 0xed43f7ce4910f5 0x225e07984f315fe 0x16f2497c4d70205) (w 0x20ec23984890d32 0x158c028808507ee 0x3b407186e10f6e 0x2a1c28e8871112e)) (q (w 0x15b425c892f136e 0x40c04a85790aea 0x2542ba887705ea 0x196c347410390da) (w 0x3b4081815c8a3b 0x2802081c06b10d2 0x3b234cc0e301d6 0x2462081c103067e)))) (q (q (q (w 0xcfe692861f0c76 0x16ce45c85b31189 0x6767ac819d03e9 0x234c3dbc7311b39) (w 0xa6460f48979172 0x24be21383f09233 0x3fc3a489130832 0xcac48c84f31206)) (q (w 0x15e407681030972 0xda2481c0950af6 0x2de61f823d016e 0x1d7660d83250eb9) (w 0x1bc05b81b507d6 0x10cc3bf874d0f22 0x1ce439e8745084e 0x284407590510e7e))) (q (q (w 0x3fc2bd85790532 0xcac4818c1f09e6 0x3b403580950532 0x21c21f5c1030972) (w 0x109e2cb89b71826 0x240c60f84f301e6 0x40c07684b90532 0x284440e870a8867)) (q (w 0x1ac075873d0f22 0xcac5108095077a 0x3b448580ff0972 0x242c07984270206) (w 0x30643e140ff8866 0xfac213c85709a6 0x13942b68c1f044a 0x165c07681030532))))))) (q (q (q (q (q (q (w 0x3fe08180ff06da 0x22fc04582fd0dc1 0x13cc1f5885f01e6 0x240c4668c1f044a) (w 0x25425c82990aea 0x3fe07f810301da 0x22fc4db82fd1d31 0x40c07f8392844b)) (q (w 0xa6405b875c81ff 0xdb63a9868c816f 0x304c2d982fd112d 0x217a112c9b7044a) (w 0x2dc1b68225084e 0x109421684f301e6 0x307c0378391085e 0x15e42bd89130832))) (q (q (w 0x1394269856d0aea 0x3a404a829900d6 0x1d141b184d90706 0x1ce43a6873f0efe) (w 0x3fc071832b01d6 0xe4c07681030972 0x1ae03588690206 0x1d12037cabf0c0d)) (q (w 0x645bb409581f6 0x1d5427740b78022 0xd72076c4b91216 0x3fe1528a612112) (w 0x181a081c18b14d5 0x55452742258cda 0x9ec0dd81fa8657 0x1cbc25885c086c7)))) (q (q (q (w 0xe4633986a286db 0x2b121c9c72f1a49 0xd2416443eb8ca6 0x10be324820c884f) (w 0x1652219c43d075d 0x280c16444b1883a 0x10ec2ca85b68973 0x20cc37b841b083a)) (q (w 0x195c0d685fa883b 0x1b861a188988b67 0xb1a3a6cf231e7d 0x97c28e4753868a) (w 0x1d5632886088a3b 0x27fa3aec3bd13a1 0x1cfc40047c3877e 0x3244bc57f103b))) (q (q (w 0x90c0e74903957a 0x24de0cf82d29217 0x3e1249ec2570d25 0x17024a2c6a50936) (w 0x424172495f894a 0x258e3c98f6e92c3 0x1d3a3aac3b50ea9 0x9bc69c47878f0e)) (q (w 0x19862b5866092ef 0x10824bcc3210295 0x278e24d897d894a 0x28866608a131971) (w 0x28f607d83c51539 0x1bea527c2671e91 0x9144ca4a879426 0x1bfc3178806955b))))) (q (q (q (q (w 0x2b762438b149567 0x1c6c570cdab1219 0x2c2e0328a48960b 0x1b8c38c846b1705) (w 0x1d060a8874096af 0x18225b2c22d14b9 0x190c1ab4b6b8cd6 0x19ac3524b739cf6)) (q (w 0xe940cb85e89707 0x108424b86a6973f 0x1794372828b073e 0x25c64b881fa97af) (w 0x2bec65f86bf17ad 0x19dc6994bd78c76 0x304e33b860697fb 0x2ff2037c06f0c15))) (q (q (w 0x2ff61978341121a 0x2325ebc61d17ad 0x3f44364c19807a 0xbc47dc834c9837) (w 0xbc40dc819c869b 0x307e65f828a833b 0x304a1e7c3cf16d5 0x2dae366820d148e)) (q (w 0x2e0a505c39f1415 0x7240064b83892e 0x30f62ab86fa9827 0x1bfc622c6430419) (w 0x1bec35f86e7101a 0x394c35f880c98b7 0x361a641c6d50dfa 0x19042104c918cd6)))) (q (q (q (w 0xd2c3388d1e9973 0x155c37e4cc19426 0x67c3aa45578dca 0x19440cf86088eab) (w 0x350e2b189689a67 0x1afc373880d0419 0x351e3088d549a8b 0x29ba6aac6771a3d)) (q (w 0x11ec2d3467f8cfe 0x10be373842e9ad3 0x35de37b86bf1c89 0x49a6c3c429176d) (w 0x10ec4194d8b80a6 0x368e0b380c29b3b 0x284c37d842f0dfd 0x19fe5ab867e885f))) (q (q (w 0x1bfa6cecd9d0ded 0x1936509820d0c9a 0x7ae32481eb14d5 0x314a535c0571491) (w 0x19dc5614dab84be 0x128c04f84469b93 0xe7e323839f0ad6 0x4fa6e9c2bb1f85)) (q (w 0x14f42684dd98a76 0x286c18f80db81b6 0x15c0ef431f8556 0x14f62858aae89a3) (w 0x31e2557c58d1e05 0x14245414c798da6 0x379e1528f729507 0xf3a1bfc2ed06fd)))))) (q (q (q (q (q (w 0x10ac5d043cf8c2e 0x2aee3928aba9743 0x25ea6fbc72f1d6d 0x1b54406497b8e5e) (w 0x324630b8c90901b 0x334a6ffc6d11ee9 0xbdc40d4cd38da6 0x123617b848c9037)) (q (w 0x33023cac2f70f29 0xa944e34cc18e46 0x2b6e1758ada938f 0x98a706c1ad1dc1) (w 0x22433042638692 0x357e2268d5e8cc3 0x374a510c6191441 0xd244c44dd3a116))) (q (q (w 0x100c1b1864e9c1f 0x137421f83b1080a 0x8bc0cd82a7041a 0x13842f18d7b000e) (w 0xb0c36186fd0d92 0xd8e1a482c90ad2 0x3d7a0f3cec503cd 0x17c4ff4d7b82d6)) (q (w 0x361e6c386929c47 0x311260ecc1d0301 0x311637d86ff0dce 0x19cc3524e2f9426) (w 0x26845134497892e 0xf9c34e4e358df6 0x1b942a7841c87cf 0x1adc36182e8883b)))) (q (q (q (w 0x19643298f308d3b 0x390e10f868e9c77 0x2592723ce710cc5 0x28fc33345918b22) (w 0x2e561a48b94947f 0x326a5c3c335170d 0x1bfc61986e7045e 0xd242b189931da6)) (q (w 0x52c5b28ea69327 0x1cbc1a485631d8e 0x15d407649939326 0x27dc3aa870a81db) (w 0x398e2ba8a0916cb 0xfee1fd8437075d 0xb8a592cb250c15 0x3912171c6b90d8e))) (q (q (w 0x8ae2e48d470456 0x3332722c3d70019 0x39a62ba8a09076a 0x398c504909509e1) (w 0x158c71b4e718aea 0x1a9a71bc72f0c76 0x28e61b582571472 0x153c2af8abb0841)) (q (w 0x280c5ec820c9ceb 0x3a0e35f86fa97b3 0x3d1a28cc2530a31 0x1bda100c2010646) (w 0x14446914e858dca 0x8ac70b4e8f8742 0x265a74ac6110c76 0x15a46cd4e998992))))) (q (q (q (q (w 0x24d65fe89349b37 0x265274dc66d0d49 0x21ca13ec37d04fa 0x185c62d4e9d80d6) (w 0x15d48434c5b8daa 0x1b8c418892a9d4b 0x282425f8b909063 0x15d42d384791e62)) (q (w 0x3ade25f8a089723 0xd0c717827f06f9 0x3b1675685a686fb 0x2c0276ec1c50419) (w 0xda2580c62f0d0e 0x36ac1b4425984b2 0x11447984dab86ce 0x1acc14e892509e6))) (q (q (w 0x172430989ec9dc3 0x191c1d385ea9deb 0x86c10886949def 0xdec55683809df7) (w 0x916122820c86f7 0x2ab60e086d51d11 0x7da744c6e31d41 0x29c2781c22f0452)) (q (w 0x39a2782c5c90322 0x3e0a734c575121e 0x20c46aa45198a32 0x3c2e2ad872505ba) (w 0x1f6a786c1531f99 0x13c45a984bf1e02 0x3cce2ba845b1e1f 0x38527a1c7451b55)))) (q (q (q (w 0x3e9270ac32106c2 0x3f418986511f2a 0x39ca6e6c0fd1b9a 0x28c65188e330eaa) (w 0x156c6b686c11b41 0x3f45184e338e66 0x243c7314a318aea 0xe427a4f538aea)) (q (w 0x1cfa7afc10105a6 0x7ac6bb4f6580be 0x2a1e2b48a869aef 0xd9c1b281251781) (w 0x35c431785db0576 0x3cdc25a4bc18706 0x2da425ac43708be 0xd2c5488a470b7a))) (q (q (w 0x13843838bc10642 0x1b0436c86e70dca 0x16f25e0c3e90ab6 0x20cc190843b1522) (w 0x156c5e086fb0dee 0x2f0643e856d0b9a 0x12d421086790c1d 0x1b0437284e1086e)) (q (w 0x16f45098d9d0d7e 0x29f436a875f1d92 0x15b40e88bc1114e 0x29f61f485cd0ab6) (w 0x37da5e0c1bd1c5d 0x181c33584210eae 0x1adc35f86e70dca 0x19b44a24f698c32)))))))) (q (q (q (q (q (q (w 0x28843ab820d03ee 0x5cc19b886d0daa 0x1bdc1908231057a 0x18645e08f690df6) (w 0xfa42ad84e514fa 0x29f63608af4928b 0x118c3074f738ab6 0x10dc25a8a470842)) (q (w 0x3dd676485bd0696 0x16f40a683670ebd 0x156c2b68f731b3a 0x1dd437b4f738b9a) (w 0xae47b98bc11ed2 0x156c4a286b1056e 0x1b947ba84e0928b 0x367419b86bf0d82))) (q (q (w 0x3dce2ad85bd1d92 0x3dd641b851110e1 0x25147ba8ef310e1 0x25162ad856d0b9a) (w 0x182c7bbc45f0841 0x1b942708a47074e 0x172435b86c10dce 0x1040fd4f858c2a)) (q (w 0x3e0c3048e3f0602 0x1a3434a865104ae 0x18bc19b8a4710fa 0x11cc7c286fb0dee) (w 0x17240f583e90b7a 0x1082180c6150ab6 0xe9c305860708d2 0x1b9c37284e1148e)))) (q (q (q (w 0x18542e486b70d82 0xdac545887c9c7f 0x1bec1908a8b82ce 0xc040a6875f1c7e) (w 0x21e42e4861503d6 0x38dc43c41eb8ab6 0x7ae2b681eb0603 0x21c46f0c5111bc1)) (q (w 0xc0471bc55b1eea 0x20d20f5c94503d6 0x7ac43b43018ad2 0x21f456b883a83d7) (w 0x3dcc27081670706 0x14442ad86b70d82 0x2a2c3af4835906e 0x367419085bd029a))) (q (q (w 0x20d62ad88350df6 0x421c419841b0961 0x156c38084e5106a 0x19444ac44b19c6e) (w 0x20d67248f83076a 0x38fa258c4b110da 0x11cc77549458ab6 0x1d5c33683b50d4a)) (q (w 0x21b436a8a131442 0x1bec43883370c32 0x16524acc55b1ed2 0x3bcc1e78997098e) (w 0x1c044ac855b0a22 0x156c2588bc109ca 0x186c25b8b24879f 0x10fc28f84e11e72))))) (q (q (q (q (w 0x1bdc27288330602 0xf3c43b43018ad2 0x2cac43441eb83d6 0x5343af816706d6) (w 0x1bec6ce83210b7a 0x18bc4038868879f 0x204443444b19ae2 0xe0c43c84b10642)) (q (w 0x156c1e786c109c2 0x52c79a80a0879f 0x2b6441d44b18b7a 0x59c434887d10e2) (w 0x35c432484b092b3 0x3f9c43844b18ab6 0x25642de847310d2 0x156c36084e10706))) (q (q (w 0x21f47f6886e92b3 0x256437d832110d2 0xf3c747856d0ab6 0x59c6c243cf8ada) (w 0x9a613481e092b3 0x21bc41d817b0802 0x3bcc74a886910f2 0x15b41e7855b12b2)) (q (w 0x275408f836a879f 0x5ec7e04a218576 0x21e4438886f04d6 0x20dc288886910fa) (w 0x2c961d384209517 0x9ac0338a2103c1 0x21a443e887110de 0x2752510ca8b1d1e)))) (q (q (q (w 0x285c0f087e7012a 0x21c4437817b00ce 0x37c072886910f2 0x38ba04ac55b1d2a) (w 0x20347174a8b838a 0x185c4cb86c510da 0x28842ad80950a22 0x14c7a14095879e)) (q (w 0xf3e06f80e5024a 0x21cc0f5809510ed 0x1854180409580d6 0x1b540e090871cd2) (w 0x39a20f5c5750b2e 0x54c1b343018382 0x1bec190886f1443 0x2542b48575210e))) (q (q (w 0xc0630c8300812b 0x256035809510e5 0x11cc2da8a8d07f1 0xed479c882e9b0b) (w 0x38de1fc83f70706 0x2ab41fa83831e71 0x10643a4802b077e 0x38de2728e3708fe)) (q (w 0x39407d811f1e85 0xe1c3e14e9581be 0xfd23e1c3f907ee 0x1d241df84f31dd2) (w 0x3ba63e1847f0832 0x49c79ac0551e85 0x3dce06f80e51d2a 0xec41df8ae709c1)))))) (q (q (q (q (w 0x106404c809f0e92 0x7c40f7847f018a 0x38dc6c287c31076 0x3dcc0a68125029e) (w 0x3a5406f80e510f2 0x49479a41ef90e2 0x21c40f786151c6e 0x20ba0f7c0df01ca)) (q (w 0x205c4cb83d70d8a 0x3ba20f8c5110c36 0x39443c8f73024a 0xb7a3e1ce9501be) (w 0x392428c8aad0096 0x7bc3e185c90c2a 0x21f443781f110e2 0x1c0427285790af6))) (q (q (w 0x21e20f7c1c10ac6 0x3a5422d88351e1e 0x21bc072887d10e2 0x1cdc43681ef03e2) (w 0x7820f7c0950e02 0x21f413583cf1db2 0x3a740f7886f10d2 0x7bc397887683df)) (q (w 0xc479841ef812a 0x13d4739845303e3 0x15d406f80e50242 0x39ac75b8eaa879f) (w 0x3ec6b187d50ffa 0x14661f483cf024e 0x165c39b830110d9 0x3cec85447c38e02)))) (q (q (q (w 0x2824278811f1ac6 0x139428f8997096e 0x20be2ba859701ca 0x18bc31d880710f1) (w 0x3a945d086fd10d2 0x54c6da812701f6 0x284c2f783cf01be 0x39a40e2856910de)) (q (w 0x1cdc41783e90c2e 0x3272417c7010b2e 0xe0c25b802d171a 0x22a427184dd08ea) (w 0x165c07284e50a3e 0x15d479d8db50b4e 0x169c6da851902a6 0x20bc453856902a6))) (q (w 0x15d407285ef00d6 0x2540f788730f86 0x19244a2409580d6 0x403c0b486fb1d92) (w 0xd3445790bd0ad2 0x11fc7cb41ef86be 0x12dc25f87db09c2 0x28cc4f116a6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(20,882795696649994373),(22,391858252457476103),(25,8412530502476195242009),(34,13825794191),(39,64987179143083960426365063),(48,140203907580092),(53,712789),(54,21762140573662811898560516),(55,628947897750361596845895303334),(74,4685712041825891718819081932415001),(75,101716168220726),(81,1031427681043259561),(82,788210208870621316),(83,981896878684758151),(89,130306960736462),(90,1148550411634647206),(91,62128917127173),(92,1153027619828269108),(104,1085491218207908009),(109,117661972979867),(118,572010484829167641),(127,9372053976120137523350),(129,1044961022799356073),(131,141295700803648),(154,65289927187904618030112904),(156,15053047628335000698926),(162,990911775527551116),(164,8117549280517546090629),(172,508963388110798895),(173,1148543264070475936),(174,10201243701),(191,140203907580077),(206,4706083587042524787242653369860265),(236,140754267373677),(241,8265100717857529208985),(243,17181614261),(245,42540164215414864535833262162357002327),(246,77077544414117043620905126),(247,633897844186646713387491000374),(248,30830486416546749686554628),(256,247607655078599311672366743558),(257,118478530806414892184436742),(258,123708011634857),(268,88255274414892394825711620),(270,391853304319385607),(272,1080987616432824385),(273,11878801440),(274,74357830281905344559308966),(277,596758434119240263244606505128),(278,125355601207437),(281,130306893258912),(286,30239925592079),(290,105015844151468),(300,35737282355232),(305,8855428048465824129184),(308,292756518183510024),(318,77379369892027893688828049),(325,132504104681649),(329,77380144655277889709932689),(337,572013782290063382),(366,17114603694),(367,855785096552431766),(369,1022421581367271574),(371,1148540514956067020),(384,72846303851795110653861975),(390,9445813955008950444192),(393,69826370789398),(397,1108009767241474203),(398,828750302635278345),(399,5071174397523272421231499501068471),(404,1013430875390935221),(405,436899746289295377),(407,12953559214),(415,9445818459158333653161),(422,1153027619761234016),(427,140200551833772),(429,77380661402821426062770358),(430,76775866208405513500532886),(433,14295695541),(438,8892344074404938121361),(441,1148550411231887573),(445,9445723863772801990816),(446,9445818454208719339680),(447,1040432131384615062),(456,77380144848943670346776751),(457,1126032413363544284),(459,360328107062009881),(460,69826572509283),(463,125907840344209),(487,314467601165946965921542381577),(493,8191327264457945718919),(499,42540184510209612712206304548660781252),(501,572024780225306694),(505,896260311211343880),(509,954878033323925636),(512,900803498021822473),(522,10805780496),(524,224306412503116),(526,633902075759124329506327429334),(531,12349513892),(535,140752858087598),(537,995412079304810628),(554,77380661326260234275913782),(556,495452588557656105),(557,572019280922140745),(558,990910679573217349),(582,9445881489759290073248),(587,77380144830928721678827695),(592,725163660230271057),(600,42539941094056665270598440494115848324),(602,72543851193610550935871685),(604,101167217885348),(609,14351972260597132320786),(616,328789163828887559),(637,999917878962077846),(640,1013428127551529110),(651,8301940144665598804103),(652,299483875877958665469924725279654125158404),(653,130307497607374),(654,572019282331312175),(662,1040457421158785193),(664,8892344075504718569632),(665,1144037465621504206),(670,1040455223679312073),(676,77380144857960215047700649),(683,15839486140),(704,12913288357382778961998),(712,1153061709118283964),(721,8301940156211544719513),(727,74357239909522245437104278),(729,508963389318815791),(739,213861857525859),(761,508966136890007569),(772,1071984270166769830),(774,1026939476592099475),(805,8449626711987856973988),(806,1153042464644743342),(816,923348435872252049),(831,77380661402831324217589934),(840,110621361583211282659147854),(844,3136207730449156767750),(845,9408947495604309131445),(846,1130507972356915350),(879,455613017697956356830343823440),(880,103915928944692),(902,869298094323564697),(910,1153061708313116862),(911,108313439240333),(924,213856219611140),(925,247715573369208839),(926,216055242866692),(927,218254266122244),(928,436871705521209361),(929,213858904293420),(930,222652312633348),(931,62126769430560),(932,224851335888900),(933,945855437886111891),(934,279805279438555332391464910852),(936,631423775762676315618001911977),(937,99517749108900),(938,1044962114592628775),(939,132503634845865),(940,4888516330822665503396764843049092),(942,4685981958111746515017),(943,15100813376),(944,9408812373322977894601),(945,3350805),(946,572024229395554336),(948,3252503),(949,2662693),(950,140753327587507),(951,3350807),(952,140202632208448),(953,3219739),(954,130298906689572),(955,62569327548896196110172296),(956,131945757810729),(960,8523224525001905586323),(961,3350817),(963,2400521),(964,3252517),(966,3350821),(967,3186983),(969,3252519),(970,1013416031178530976),(972,3350823),(973,216057927548972),(974,213861052039244),(975,217707194990636),(976,216060075294796),(977,222105241501740),(978,224854020571180),(983,3350833),(984,191870819483724),(986,123314603001751481291939888),(987,1085473625417785497),(988,179776191578188),(990,1148524020200972448),(991,8523251547150365327510),(994,3252549),(995,3318085),(997,3187015),(999,3252551),(1000,3285319),(1001,3318087),(1003,222657145061452),(1004,14757823148216879308818),(1005,217709342736460),(1006,15052948535398095282194),(1007,1085497268072390852),(1008,1153042463839420597),(1011,1819489987478298665),(1012,3318097),(1013,1008912431550562358),(1014,216060880781411),(1015,1031433178601300070),(1016,9445881516150320717996),(1018,3219805),(1020,224859053506566),(1021,3318109),(1026,3318111),(1027,486444289657053225),(1029,564567155918608710510100873368),(1030,8892375605650314944687),(1031,75564874335436931207626906),(1032,454900949786730537),(1033,140202833862860),(1035,123709353959558),(1037,8449514115399096279176),(1038,192965498683396),(1040,828762948898242724),(1043,8892362091551219982469),(1044,8560329705973257527462),(1048,140754602918061),(1049,9445858997602831007948),(1051,9445813955009286176981),(1055,106115288604724),(1060,508959540827103280),(1099,311989907624873321228211896324),(1103,906210194089666827543739220009),(1152,463922444504809545),(1153,74356280539203979342659716),(1154,101167217877125),(1155,10133889077),(1156,846777897163497605),(1157,1035927981732978822),(1158,140200686117036),(1159,8523595859),(1160,118211795779737),(1161,27203967239142594794635270),(1162,9408812373322977894598),(1163,463922444504735766),(1164,427889798121185333),(1165,1071984270166614182),(1166,69827176570983),(1167,72544293883936524698296489),(1168,1153061708313116883),(1169,120960977666261),(1170,51682885394454),(1171,1153051261744644309),(1172,3691421718),(1173,140754603049180),(1174,9408839395470833500310),(1175,418877101442646084),(1176,224855832338438),(1177,60480052568134),(1178,140203236491457),(1179,91812912316438),(1180,77379369779402713531711528),(1181,192970331111500),(1182,97314363261008),(1183,69827176570927),(1184,140202498072757),(1185,77077323035185857238147232),(1187,977365238222061640),(1188,977365238222078024),(1189,123705863905344),(1190,454910297179234340),(1191,833250047998476328),(1192,833201119059836952),(1193,74357498236005668642955430),(1194,8523364151435908554902),(1195,69826371108947),(1196,1085491220154384529),(1197,833265441161150488),(1198,972894631594926281),(1199,77380144799410672119685280),(1200,74355727132375418844422291),(1201,1328615222764298316),(1202,140754603049148),(1203,8449622213886123122823),(1204,140202833838268),(1205,2875675),(1206,10805780544),(1207,16577396917),(1208,70124818818631641123307656),(1209,106115288473640),(1210,101715093749800),(1211,508966138030858257),(1212,120957017620541),(1213,132506252288153),(1214,1085491219885859022),(1215,75564800210646127786459168),(1216,1153054011127726268),(1217,3320765255823988736044),(1218,12684107824),(1219,7932928714643804070023),(1220,103366442524819),(1221,968384434159108228),(1222,1153058958325850293),(1223,9408695262688423854230),(1224,1031425481885687955),(1225,1026944422246678688),(1226,1153042463503818926),(1227,14497259730),(1228,833250047327371304),(1229,8560262140434176327816),(1230,105015844151461),(1231,1153054010523623612),(1232,140753663271100),(1233,118761551667401),(1234,17046650974),(1235,100617327526020),(1236,12349530293),(1237,7010591510958125162646),(1238,8117526766917590098084),(1239,69219120699707186621096105),(1240,72846340790327503502999688),(1241,56631627382820),(1242,141303418191936),(1243,10805780576),(1244,68914675180595588157063192),(1245,1013428673683046536),(1246,8892199941622528811168),(1247,8523595867),(1248,950360688727212182),(1249,123709756727450),(1250,9445746397715736690893),(1251,9445881505702946971827),(1252,9076626847212990808115),(1253,69826572509278),(1254,140204511600821),(1255,1126021967399051411),(1256,572019281996062790),(1257,9445818460806795600041),(1258,69825297309718),(1259,972883634733392008),(1260,118207768879236),(1261,84122774044758),(1262,7932928714643804045462),(1263,100615582834820),(1264,72845197092194933510815880),(1265,132506252427473),(1266,1153027619828400281),(1267,1040445326731427912),(1268,103366241099830),(1269,88515048603696),(1270,8560320698775009566884),(1271,9076816018191502762162),(1272,201766424133708),(1273,33854018585810625662386222),(1274,8523595827),(1275,69825297047590),(1276,4685936918815998140457),(1277,1153061708850118878),(1278,77374979080490209713233961),(1279,3320765255821304053764),(1280,2140029502323630850052),(1281,12685058222),(1282,32989040255012),(1283,30226466255621554296102916),(1284,572010484829143110),(1285,1044961022799618249),(1286,1044961022799618212),(1287,1108009767241474195),(1288,3691421734),(1289,1548462),(1290,454917442998018089),(1291,8523595835),(1292,486444291267928132),(1293,9224412492627606724791),(1294,454892702644117542),(1295,9408668240540568223894),(1296,53330676514841),(1297,1108009767845642418),(1298,391858252256043027),(1299,16846012620),(1300,8412616123095850721344),(1301,508960090381426720),(1302,9445818464106941382829),(1303,140204578291884),(1304,70126220505421030774726681),(1305,508942494772543496),(1306,83015275585544),(1307,454914145604223049),(1308,5192893616968946265236065999093792),(1309,328801260268757017),(1310,495452589698260999),(1311,38085258954455229361668140),(1312,8412616117598292582454),(1313,8892402629997260054577),(1314,846777897297813668),(1315,1040433780048076967),(1316,508960089106333704),(1317,4169401049959085973529),(1318,58337681405931763667304593),(1319,2292073234949162710815533139550214),(1320,508960089106333764),(1321,60480052191270),(1322,67627213692996),(1323,106115557138606),(1324,103915996954796),(1325,454910296977907782),(1326,138001327235236),(1327,4169419059958408093734),(1328,101167217918125),(1329,900799097895395409),(1330,990895282853126277),(1331,288263915149049900),(1332,756683907134595081),(1333,4169401049959085973511),(1334,436895898602676292),(1335,1153061708850118846),(1336,8560320698775009263749),(1337,87046201079882417162092560),(1338,454892702174330888),(1339,3726571094801937383449),(1340,9371909852130196578344),(1341,9224480046622218576019),(1342,9261256434024983576612),(1343,4868332964281059952611038222991496),(1344,936832844864536709),(1345,999917329071923353),(1346,4649007398023202455628),(1347,140754267316398),(1348,292766963879641105),(1349,9445818460257845174439),(1350,120960776314949),(1351,118761685950660),(1352,10805059644),(1353,59380406312996),(1354,9445818464106941358256),(1355,972883634532065416),(1356,328789163828887577),(1357,60480052420678),(1358,495452589698629654),(1359,1153022671824756909),(1360,572024230469492830),(1361,9372026958920956649640),(1362,106115691372716),(1363,117657945956485),(1364,1080973868241920017),(1365,74357239914028594649227462),(1367,1148538315932745878),(1368,972895730301067411),(1369,77379369869460959230599209),(1370,1080994217999040653),(1371,1062975421307985957),(1372,60480052568102),(1373,1148553161084772559),(1374,9076694401758298259591),(1375,1144046262788087982),(1376,463922444504735782),(1377,8781695141208258961583),(1378,67627347927110),(1379,9445746394416463552672),(1380,88859848212345678522023959),(1381,77380144799408473029337248),(1382,9445746396066469306528),(1383,7969898764533436194949),(1384,9076870067985174544455),(1385,9076838540034976899143),(1386,9445746396616225054880),(1387,508946894630887441),(1388,508946894631018513),(1389,633902377621486702610177392800),(1390,436889300593090577),(1391,1153042463503876277),(1392,140203102052543),(1393,9076843046387410321479),(1394,8523251547150365376687),(1396,463926292795432998),(1397,106113677393944),(1398,609133602644441497256705409062),(1399,1013416031379972241),(1400,9408708773487305965734),(1401,9076811516241478590614),(1402,8117526774608332341284),(1403,846777897163235461),(1404,105014636109975),(1405,1153058959735431356),(1406,8855401035659521876039),(1407,463918595878494230),(1408,66497856626595601798905937),(1409,9076843046387410083975),(1410,77380661420849021195108545),(1411,9408884439714182512806),(1412,108307264643080),(1413,4169401049959085973521),(1414,77380661420849018577494191),(1415,508960090381033489),(1416,9445746394416463446176),(1417,8892371100950437871782),(1418,360328106927792145),(1419,8523224525002509566087),(1420,869299744128032949),(1421,9372026932528314458153),(1422,1031425481885761669),(1423,9076874545743393079471),(1424,9445881487560468258997),(1425,9076626847213997645974),(1426,1031444175731146949),(1427,70126220906302428157116551),(1428,572019282331623472),(1429,1080943079768596521),(1430,1148550411634352305),(1431,9408668240540769550486),(1432,990895283188793477),(1433,56631627399206),(1434,129757137567867),(1435,8117414138988519596126),(1436,1153042463503786149),(1437,9408947495607329104049),(1438,68010194880092556372541605),(1439,56629546901545),(1440,123709555384530),(1441,8892375604550803497161),(1442,8892344063958369771673),(1443,9076870068535266418886),(1444,62129655373895),(1445,8855301925678172479529),(1446,77380661402831873436532908),(1447,250093509938992619872183500836),(1448,8486403092793753395252),(1449,14647138180724011745284),(1450,8855473082259450224692),(1451,1153061708849864894),(1452,62126769307665),(1453,828761849185247365),(1454,100617462030469),(1455,77380144799411771899838671),(1456,117112149426308),(1457,454896551270432809),(1458,8560329651540451713079),(1459,120960574963781),(1460,1130530513351917695),(1461,77077581330138582339649705),(1462,4169401060404647960601),(1463,7047444454062500708488),(1464,972895727079120967),(1465,1148550412037316791),(1466,3136320334185749331972),(1467,508960089106317320),(1468,508960089911697440),(1469,56826302738913760392159300),(1470,1080994217999302821),(1471,1080994217999442085),(1472,31131979875570177766735876),(1473,77380144830941916221218992),(1474,1080994217999442092),(1475,12550865077),(1476,106115355779217),(1477,1787959290313760772),(1478,8523620443),(1479,1837530776884428881),(1480,21103786597939839796506819550280466436),(1481,129757137567923),(1482,72543961883066797137330321),(1483,508967237811044429),(1484,463926292258414633),(1485,3173083187703512612868),(1486,108312969494662),(1487,8560320698774204096645),(1489,118209782145156),(1490,508942496047636512),(1491,25993934488755812022927364),(1492,77378373745326616365891759),(1493,106115288703030),(1494,8523726907),(1495,17248559230),(1496,30239925477401),(1497,77378373745326066475860143),(1498,6936791013410990202905),(1499,4021840617514677665836),(1500,5570486294),(1501,27808430148951558582222852),(1502,15089819488501457166344),(1503,15089819488502061203481),(1504,9445818460257845059751),(1505,53330676416537),(1506,5838921747),(1507,3691192339),(1508,105559626096665),(1509,53332421550148),(1510,572010485097603104),(1511,77380661375804228358561998),(1512,106115690905654),(1513,869298094457921700),(1514,103366241173541),(1515,9445818459157058560188),(1516,1153042463034032300),(1517,288263915149074478),(1518,274751466596843564),(1519,14430150857),(1520,8117549280517545885829),(1521,515045322516465967765447049350),(1522,66497856626595601866014800),(1523,106115490046133),(1524,1026932878649893029),(1525,167681563672652),(1526,14966317178),(1527,8254840870),(1528,33853243727977340482420752),(1529,3726625152843020312601),(1530,2693544428271510560804),(1531,7674750854956036792453),(1532,77380144848943668266000506),(1533,1148553159809441982),(1534,140203236270269),(1535,130299712094288),(1536,216060074876946),(1537,12953510069),(1538,1040457421158686884),(1539,436889300592959505),(1540,328785314934104086),(1541,12953329680),(1542,125357748953229),(1543,68916889244808477935108256),(1544,247720521641435143),(1545,1040432130444902532),(1546,140202498072628),(1547,120960709206217),(1548,7379382259649973657732),(1549,100061396803607),(1550,15717659148632992979664900),(1551,9445818459156521648305),(1552,9408965508355497582782),(1553,77078245444448236198174892),(1554,69827176046639),(1555,17248559216),(1556,69825296998447),(1557,752705931412778017678537621520),(1558,140203571814588),(1559,4132561614353581310001),(1560,4132561614353581309996),(1561,1153042463503851684),(1562,33853465129440271045066768),(1563,7084396500551491420312),(1564,2751774725),(1565,1153042463839396004),(1566,140754267365564),(1567,69822679752751),(1568,9445723861023552479300),(1569,2662705),(1570,1153054010523484334),(1571,864790645533081752),(1572,167679415926828),(1573,33852284393686771224117264),(1574,59380406231045),(1575,1040453574143418569),(1576,981902929958609095),(1577,1819489987679658030),(1578,101167217918013),(1579,3959873574),(1580,3099395317541934088198),(1581,77380144826432268877136055),(1582,56631425687559),(1583,378330957209452548),(1584,56631627227183),(1585,1148553161084879070),(1586,454889953395154949),(1587,1040449725718405270),(1588,9445881518900375249118),(1589,88859811120683203371794438),(1590,59380540940324),(1591,391858250309730311),(1592,179771359150084),(1593,1148550411030552766),(1594,463924644199129120),(1595,12684107808),(1596,1071983720276877513),(1597,17249067120),(1598,18610672678221916912980718385530798089),(1599,56631627014151),(1600,11953868506667541897220),(1601,596758434119240258296737095852),(1602,120960709206212),(1603,77380661380308928101482672),(1604,59380540940356),(1605,55531042119757),(1606,99517749117092),(1607,7932969250889076744342),(1608,9076883578784056991945),(1609,1157525167309062198),(1610,8523636830),(1611,90712930852872),(1612,55531578957860),(1613,564567156877839405092045127845),(1614,28110846071295950085734404),(1615,1148550411030290613),(1616,436900845800652817),(1617,9076798001594171441302),(1618,69827176439887),(1619,38386863166017186210103340),(1620,50583642480708),(1621,129757137567931),(1622,69825297047574),(1623,74357719596934553157623974),(1624,454903699236519941),(1625,463901000940683272),(1626,116004651442244),(1627,999917878961684551),(1628,132507057733838),(1629,70126220906306276918108296),(1630,1837521980522930254),(1631,1153054011127464123),(1632,140203907326135),(1633,108306794856456),(1634,9261373541367982907590),(1635,1824027674583752780),(1636,1783495277937418316),(1637,132506252124324),(1638,8560329690577946796126),(1639,436895898266763281),(1640,9076798001593969074199),(1641,70126220933327874010955926),(1642,8523395679932774949014),(1643,574473094970082794893887996036),(1644,609136625549358428175966994566),(1645,8560262142083443769477),(1646,574473094970082798742581878982),(1647,633902378359595187678180262094),(1648,8191327264457340936230),(1649,8191327264457543311495),(1650,8523395679932774531204),(1651,990904630581133457),(1652,1153061708514369741),(1653,101167217918126),(1654,8412665660499171803277),(1655,15053002578593220976646),(1656,436892599463739424),(1657,292764215503224854),(1658,463924644064911433),(1659,1067478469435760772),(1660,12027664488512367419431),(1661,56628540227631),(1662,463901001544548359),(1663,2089231806845254059076751080964100),(1664,56631426162767),(1665,98414478770258),(1666,14462814868921438027822),(1667,74355948497810652570968233),(1668,1148538315999994054),(1669,88255311515560969450618884),(1670,1076486768202145926),(1671,1013431426489106636),(1672,119859250946199),(1673,1992356458997280194564),(1674,436900845800595473),(1675,77379554490087314904653984),(1676,1035950524204638342),(1677,905307647540011140),(1678,1013416031379955872),(1679,1153061708312797356),(1680,1126032413833306332),(1681,123709555384516),(1682,1153058959735431388),(1683,7969961819877565268121),(1684,454910296508121096),(1685,4990042282926429514369593045598345),(1686,130298906689604),(1687,74357129233564152391721113),(1688,83019436843090),(1689,1044962120431427623),(1690,1085473625350602905),(1691,508960090515644448),(1692,508966138030718993),(1693,1035950523265114246),(1694,77380661164111953577476256),(1695,1049447026616762533),(1696,972878685320454279),(1697,17114603708),(1698,75869172064397314860966060),(1699,1085497268072390820),(1700,8412539555860442194052),(1701,1126025815689494701),(1702,38387933077173461364097068),(1703,8892375604550803300525),(1704,56826302738913760392159305),(1705,508960090515800137),(1706,9445881510650145267884),(1707,116004785676310),(1708,9076770979996407218326),(1709,17114505409),(1710,423386199232012313),(1711,572019280922157135),(1712,4132561614353581309989),(1713,1842020078028251140),(1714,232759931426677612220204130308),(1715,77380661164113053357637805),(1716,436900846203306001),(1717,454917444139032612),(1718,8449622216635707965641),(1719,557139516457718228401803116712),(1720,1153051262080164028),(1721,4021840617514677608492),(1722,391858252256043033),(1723,633896635297792662645138423976),(1724,7969822195093433688197),(1725,58337533764408135539343493),(1726,66498779337642041847226502),(1727,1013430876733325465),(1728,77380144799411771899830473),(1729,990910679573143685),(1731,279807698360375961944183930924),(1732,9408884439714182586569),(1733,184665178586136583),(1734,9445881521099398504670),(1735,441397847553171511),(1736,8302025743298712903840),(1737,8781695141208057897161),(1738,9445881516150522241214),(1739,8523368657784919343254),(1740,70126147164355531113824388),(1741,140753327792321),(1742,9445858997602831007953),(1743,7933005276386621071510),(1744,140754267373761),(1745,8301971678658546483336),(1746,9445764411014533054645),(1747,1031443076219551945),(1748,137454792908988),(1749,1819516376227160096),(1750,684616419035742232),(1751,66498889919009148279898245),(1752,77379554490087314904318097),(1753,9076770979996205965462),(1755,118761551708365),(1756,9408879927867479834831),(1757,35736879628305),(1758,1013428677710028996),(1759,9076798002144061571207),(1760,1080994217999245484),(1761,1085495068914892964),(1762,9445746396616224137297),(1763,328780366661992465),(1764,9408884439714383716527),(1765,118211795853513),(1766,8560329651539981819929),(1767,14430150809),(1768,140752254034108),(1769,31132238206555001039691794),(1770,1049442079418499241),(1771,1130525566757953671),(1772,122608030015634),(1773,68010268698602297154412704),(1774,1031441426146336915),(1775,77380144848956864553558185),(1776,1031448024491663561),(1777,77380144857966262831538351),(1778,8302007728900203028615),(1779,1031424932129742981),(1780,1126023616666280117),(1781,1153040266158547149),(1782,65289669010057028514816133),(1783,508967235931873297),(1784,9076798003793396162695),(1785,508967236401635369),(1786,1040449724912705683),(1787,1085495068646285488),(1788,140203907653813),(1789,77380144848956864486310063),(1790,534855084371945943980223701127),(1791,9408965508355497320620),(1792,4990042282019735149658621567631494),(1793,1842001388075270148),(1794,1031445275242733721),(1795,9076798003793396162710),(1796,62128917061649),(1797,1062977070777917636),(1798,56628540219439),(1799,12349513875),(1800,65289410679057909309161607),(1801,1013428675763445910),(1802,75565980802257498342400033),(1803,1085493419378966716),(1804,7932955736241568268438),(1805,140203907653852),(1806,13503584177088541343783),(1807,1013428677710069956),(1808,140203572076757),(1809,222852783929084819268595425286),(1810,1144037465621381325),(1811,8302025743848535490655),(1812,137454792704093),(1813,101167352160420),(1814,243207575561093124),(1815,140753663393966),(1816,125906363785385),(1817,1031448024021803201),(1818,1153054010523631804),(1820,8523251547150365376678),(1821,314470926228392185669124931588),(1822,9408911461862038323398),(1823,75868618608025309768155305),(1824,1837528577726980174),(1825,508967235126427693),(1826,1040442028197036164),(1827,12064675088394053337134),(1829,34155954870293305093595161),(1830,79171347292193),(1831,83569393803297),(1832,132506990641345),(1833,129757137453228),(1834,224855832567814),(1835,959366236768223379),(1836,123709689569481),(1837,51682885427225),(1838,1153058958325833902),(1839,1080985414120415257),(1840,14832804046),(1841,70126220505421030774947895),(1842,140202632290487),(1843,131957436235919),(1844,8560329672983143260247),(1846,69825498636310),(1847,1148518522441375894),(1848,4706090994732311217015790812413956),(1849,572017632124526614),(1850,1148553161084772573),(1851,1044961022799421613),(1852,125908511531209),(1853,140203907670206),(1854,1125962035759685649),(1855,27204004159657838140555282),(1856,1026932878649892999),(1857,140752723869884),(1858,140753327849691),(1859,38085295888482371839295534),(1860,140754602860732),(1861,6789163015433339715719),(1862,824251651280019591),(1863,125909182619849),(1864,1031445275242807497),(1865,74357498236005667703169159),(1867,131957302001805),(1868,14497259667),(1869,77380144830941916288123055),(1870,1736791),(1871,138003474981060),(1872,140754267316412),(1873,9408947495604309180605),(1875,137454793007292),(1876,1148550411634647238),(1877,1567303803656110161),(1878,4685909891720273322016),(1879,114905475432480),(1880,140203706032311),(1881,571985728915503451014106456151),(1882,954875284611965093),(1884,77380144799411771630887057),(1885,15101255893),(1886,16174915777),(1887,14698610901),(1888,463926291520200745),(1889,132506520920245),(1890,4685909895568966672416),(1891,8855504633851362640032),(1892,9445813955008950403232),(1893,56628540252201),(1894,463893304023654407),(1895,1148553160883445982),(1896,463901001544704022),(1897,17181663413),(1898,140751247286460),(1899,995412079304810661),(1901,463918595274121235),(1902,1040433780786299047),(1903,33539064520742),(1904,252566064807364059697420222468),(1905,70427898945374174727151781),(1906,495452590436966473),(1907,495452590638293065),(1909,66498778815166203975770182),(1910,1148542163887775922),(1911,1153054010523426989),(1912,15101305038),(1913,77380144799411771899814089),(1914,1040457422299799716),(1915,1031448573777649828),(1916,10846928735012546469897),(1917,62127776047141),(1918,4649011904371877331020),(1919,121502545084448),(1920,508962288800735305),(1921,8744801621170975981704),(1922,8560329707623531487365),(1923,13503584176538181550119),(1924,234200375970807812),(1925,1148544913673724087),(1926,38387564173822132165812249),(1927,279804977723820953424692953092),(1928,7969961814928219381907),(1929,12282405017),(1930,9408852905719624155286),(1931,139644487065687),(1932,139652338819167),(1933,1080917243191697440),(1934,9408884439712303276198),(1935,9445818456959444689056),(1936,53332421533776),(1937,62127776063527),(1938,123709488275652),(1939,34156213138218936416452684),(1940,108311089848390),(1941,8191327264454791602311),(1942,279804977871408416812245041188),(1943,69826371084375),(1945,314470925859569902985402302468),(1947,123709689569425),(1948,124809335447748),(1949,53332622811168),(1950,1080990362929848399),(1951,30829305680793252013326340),(1952,3431499767861364768844),(1953,34154552719551230071848964),(1954,21761550277852453192908804),(1955,247606143699950350403966746630),(1956,17531416839961858464342022),(1957,508967237542551600),(1958,14832746700),(1959,1810638),(1960,436896997912944708),(1961,8560329651540653170743),(1962,495452587550908438),(1963,999917878961954963),(1964,8560118009301034123397),(1965,77379554481079565961142425),(1966,9076622342514455814294),(1967,423386197420032007),(1968,61026586763311),(1969,572004986935435337),(1970,14647043579839378432006),(1971,454899300049502253),(1972,9261351019521085087910),(1973,7933005263191407771793),(1974,234200376306352132),(1975,1783478785128718412),(1976,13503521126143398363185),(1979,119860794851527),(1980,990909029500354713),(1981,990909029500002437),(1982,9076870067985173766183),(1983,47832447229977),(1984,9076870067985174806567),(1988,454892702644117512),(1989,9076870068535266394247),(1991,3800484190580187258921),(1992,74356870835014338048475289),(1993,463901001410486280),(1995,887253111956381721),(1996,391843405828792327),(1997,391851654179504153),(1998,423386199232012307),(1999,572010484828921881),(2000,9445746397715535364256),(2001,896271856888840265),(2002,47833453879321),(2003,16782821947026167265237107175562993670),(2004,572013783363805225),(2007,1315079681447624741),(2008,55531914371117),(2009,1842007985816510510),(2010,70125630574459423940616337),(2011,3800484189480675614761),(2013,7932955736791659626649),(2014,122604069773350),(2015,123709823557758),(2016,328789163828871193),(2019,1035941177416278183),(2020,292763116058746912),(2021,486445391383273513),(2023,4685981954812607651913),(2024,34156176249234388490338350),(2026,17531453733450004876681220),(2027,572024229798355023),(2028,30226244885681618611650564),(2029,454899299512557576),(2031,463926292795170823),(2033,436891499951816712),(2034,3726683708984293662752),(2035,360328106927792153),(2036,68010268698602296885641361),(2037,143617668984422448746939432964),(2038,62126769537065),(2041,14610393325660497461292),(2042,62126769537069),(2043,62129789599789),(2044,454907547997511750),(2045,436895898468458528),(2047,30829748429675369062522886),(2048,141295700672576),(2049,52232104517700),(2050,572019282465841222),(2051,69826572509254),(2053,69826572509243),(2054,35738154770449),(2055,15839535297),(2056,106115288473652),(2057,67627347927078),(2058,572019281996005414),(2061,56630687752199),(2063,292766964819337257),(2064,508950742452011053),(2065,53330676359185),(2067,1787975784867184646),(2068,10883822211064196644870),(2070,62128782958640),(2071,62126769250321),(2072,319784162456428548),(2073,1157542758488727616),(2076,15089828495700107870212),(2077,1148553160011006142),(2078,572024229798141991),(2079,17248559200),(2080,17114783798),(2081,123616465476733266517180420),(2082,52232909922372),(2086,15053115169133661093947),(2087,441403896880578610),(2088,432396697558696012),(2094,8523726947),(2098,2089311044680134223620899460161575),(2100,508966136890007593),(2102,69826572435503),(2110,9408708772937214402710),(2111,8412706195643724668980),(2114,74357498236005667501957255),(2115,16845365342),(2116,74356059178275094828253334),(2117,3221561349),(2118,1148517972685094966),(2120,123705863905296),(2121,118478493701241618152095750),(2129,35737685065773),(2131,3763586205431351590988),(2132,1837538473264382023),(2133,490917101146767368),(2135,74357830277398994273820838),(2137,30240126918697),(2141,9408695262138332397718),(2142,103916063162422),(2143,1783487578738401321),(2144,1639370194458222636),(2147,1085493417768157348),(2149,121508920557632),(2153,28412966863737468936708100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696955 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c4233846b0c09 0x3b2459283ad0bba 0x265c76a851f02d2 0x3a0c36086e509c2) (w 0xd0c2b48d9b0df6 0x20da258c6d509ca 0x23b23e1c5111d1e 0x13847488383100e)) (q (w 0x366c37d862f0d82 0x1f0c44683430ad2 0x20d60b4837a905f 0x22bc85e83030ad2) (w 0x7bc41784b1128b 0x3da20f7c09506be 0x42f42b486fb1782 0xd361af834d115e))) (q (q (w 0x14c2258c73d2125 0x265c2b6851f0ebe 0x1bec51386c1210e 0xd0c2b48ebd18b6) (w 0x2540f7835f09ca 0xd7c0f7834d128a 0xff430241ef812a 0x147c328861b069b)) (q (w 0x1b6427089970e0a 0x3a0c37d86b70d82 0x7aa417d0bd0ad2 0xd7c272882f0602) (w 0x14620f5c5750b2e 0x116c7e7811f0a86 0x2e4228cc5751a6e 0x37c07280fb023e)))) (q (q (q (w 0x1944201834c905f 0x13844cb87050a3e 0x3a0c37d86c10db2 0x139436a83430ad2) (w 0x49a4a2c5750b2e 0xdec1e7882f029a 0x220c18185190ad2 0x17bc4a288b5217a)) (q (w 0x7bc0f5835f01ca 0x185c1a641eb812a 0x265c382851f0ca2 0x1adc36086d909c2) (w 0xd0c2b48e830df6 0x7bc2cb857503d6 0x1ac439809509ca 0x1c7c552827c83d7))) (q (q (w 0x7be1a1814b0466 0x9f604a903f03d5 0x36a455283710465 0x70417890871d66) (w 0x8ce2b483430aea 0x146425b882f09e1 0x394272851f132e 0x331437e434d8aea)) (q (w 0x265c7488ec70806 0xed4328814d09c2 0x13d47398127096e 0xfa441783cf09e2) (w 0x15a42ba85ef069a 0x1b54119886910fa 0x21b41a187310e66 0x10ac3e0839a8467))))) (q (q (q (q (w 0x47c7f387391e66 0x34dc2428fcf077e 0x15d406f80e51496 0x9f41198872869b) (w 0x25604a81eb00d6 0x19c5bb851f1519 0x10941fa41eb87d2 0x9f607d8d8a8467)) (q (w 0x3a7a04ac09510d5 0x5a480786fb03de 0x7be2b483430e66 0xdc62b490870df5) (w 0xdee1a187331069 0x2564358f7f0129 0x13ca1e7cfc903c1 0x100e25b86c515c6))) (q (q (w 0x25443b8f0b10fd 0x7bc45b451990da 0x21cc7bf85188e3f 0x3554543451980d6) (w 0x20d637185691062 0x10824a2cc5306d5 0x25443f4aad939e 0x2b9e66089a095c7)) (q (w 0x28ac4118e410d21 0x49439e874909e2 0x2ddc7a8802d0242 0x265c27184b70706) (w 0x13941f484850a3e 0x15a42cb80df01ca 0x25428c85ef10fa 0x1a461358bc2805b)))) (q (q (q (w 0x13c4279857303e1 0x36a4781864e83e3 0xff41ce8f1d1426 0x1b8c27089971d22) (w 0x100c1fec61b0ad2 0x49c02888710c36 0x356c43786cd02a6 0x265c20283fc8807)) (q (w 0x181a1fec56909c2 0x1b2436290bb0e1e 0x3cc438861b07fa 0x100c41a81c10d9a) (w 0x1a4443444058382 0x21f45c8c86f0e1f 0x14646ad802d080a 0x3e64036440595c6))) (q (q (w 0x2e3c4bf4ba19106 0x14c1b587490642 0x54c73e8ba104d6 0x224c50a88f692ff) (w 0xe0c28f8e9112fe 0x1abc25f84e1132e 0x139409381f1096e 0x25fe0a985690b2e)) (q (w 0xff40cf82d310d9 0x49c0f886b3096e 0x24da0f8c1530bde 0x7c445384030532) (w 0x23120f8cc1b1ab6 0x21c40f8897f1722 0x3942f784051836 0x14646ad86e301be)))))) (q (q (q (q (q (w 0x1ac439802d15c6 0x21fc3918834805b 0x21b2016c02d012a 0x1ac439802d1efe) (w 0x434c4ea402d90d6 0x3ba04ac579097e 0x3fca077c7390eb6 0x11fc34a86930c6a)) (q (w 0xaf20f8c7db217e 0x213a1fec0ef002e 0x13047ce402d805a 0x101635982bc8807) (w 0x15c27a80351465 0x13042784519877e 0x41a23adc0ef1c5a 0x1bdc2e0862f08e6))) (q (q (w 0x35e4746800c926f 0x16e24bfc16305ea 0x183c2398b2508d6 0x2c0c02083f90c5a) (w 0x4340e4812f00a2 0x138c1c183e90daa 0x940a24ae38a26 0x1b145718b60828b)) (q (w 0x131c0b1814512fe 0x144c27184dd0992 0x4243c041458ab6 0x51443b478185ea) (w 0x13244bf4145805a 0x25fe03589471682 0x72430786791425 0x18b42ee8b251d4e)))) (q (q (q (w 0x1b5428b8b030082 0x58c097800d02c6 0x132436286c11a46 0x26ea28bcb41098e) (w 0x145e69185170042 0x4340068f7b10e1 0x156c4bf85171377 0x5144a38b410992)) (q (w 0x51643b802d00d6 0x1fc28bc9b7025d 0x1d428b49478a26 0x2d042648947001a) (w 0x51417f802d0a26 0xb42898e1306be 0x4bc010800c8a2f 0x144c5a084c91a46))) (q (q (w 0x4c439982fe928f 0x2c0c31685dd124e 0x4bc4a3807500ee 0x1b1435d8d230ab6) (w 0x145c4a585131682 0x46a28bc145005a 0x144c5a084c909ca 0x118c210411b805a)) (q (w 0x26dc2dc4947886e 0x183c4a384f10ada 0x131c08d804b0092 0x348c35d84b70d8a) (w 0x144c2ad81451682 0x21dc28b80f3005a 0x2b5475f897c8237 0x1cbc289855b0b82))))) (q (q (q (q (w 0x145e1908810828b 0x46c4a3c1630289 0x2a4c5b1411b805a 0x18bc549c17b12ff) (w 0x2b8e69286f711da 0x27fa5b0cb671021 0xe1c04a8f6318de 0x2044359829d0032)) (q (w 0x3b8204ac17b16c6 0xa7400c8c6f1a26 0x2d8c40880950d66 0x1e9409c409582f6) (w 0x27fe55287be8273 0x21da5c8c29907f9 0x2e8603588730236 0x2d8a5e0c57506e1))) (q (q (w 0xc845b14c5b8532 0x18747058da6998b 0x3162689c63b0742 0x131c26d4d55853a) (w 0xa6476845538aa6 0x36166ad886e9af3 0x8ae31d86110455 0x362e41d848710e1)) (q (w 0x2bd26d3cb67100d 0x21aa57ac4b70d5e 0x1adc8574db5867a 0x26347778e8317b2) (w 0x24347514e0b867a 0x131c3654e138682 0x29bc3388a869c6f 0x15a46d04a878dc6)))) (q (q (q (w 0xcfc3728b249c93 0x10fc271433f9a4a 0x39ae371892b1066 0x22344768fcb11dd) (w 0x5bc0a2489d913a 0x2d843608ae2828b 0x1b043178da695c7 0x39ce37d86ff1b4f)) (q (w 0x3482571cae30642 0x2d8c36086b10eea 0x1dd60bd855b16c2 0xc846b88da70df5) (w 0x136a3bac55b0eea 0xa2c1c84d218d82 0x3632198c331065e 0x14445a043918b0a))) (q (q (w 0xcf45b38c408b0b 0xb125b3c98d0d82 0xbbc6a48d23004e 0xb12620c513054a) (w 0x1b243208d6f17d2 0x156c5a089271a46 0x125e311849697d3 0x832622c32f1889)) (q (w 0x1b9c08187571bf6 0x1d5e30f863b0d7e 0x35264318ee710b1 0x1d626b7d0bd1c69) (w 0x26ac3118aa71832 0x2bbc552819d0372 0x1d66103828f05e2 0x144c75f8cb9124d))))))) (q (q (q (q (q (q (w 0x21b2493c84f0ab6 0x21fc2ad89691982 0x144449185949357 0x2bbe3c988249247) (w 0x11c41f28e8109c1 0x1b3438e8e5d04a2 0x2aec337858b0d76 0x126c20d855b0dc6)) (q (w 0xec21f2c4e510fe 0xbec69186c916b6 0x2aee2ad85131afe 0x152413d8a131329) (w 0x156c1f28ef308d6 0x15263ab833e87cb 0x3b923abc51512b9 0x3afa4aec9010d5e))) (q (q (w 0xef47cd49958a26 0x37ac2104b5b8352 0x144c0b785c1083a 0x5a4186441d8ab6) (w 0x144c0b78ad4861b 0x144c0b18ad49833 0x6a457e8f9a9973 0xf743074afd89ca)) (q (w 0x1c7a0e3c679038e 0x1c7e43388a51efe 0x369e45282f70fc1 0x26340c786c30581) (w 0x16da6fdc33d05ee 0x38d62888495892a 0x10762ad8c190839 0x782740c6c11681)))) (q (q (q (w 0x3672200cb2b0802 0x146a740c55b1d02 0x30c22c5ce210b16 0x2d8c63683871f62) (w 0x3a562e2817b1d82 0x1992751ceef17b1 0x240441181a519ea 0x316439e8ae91dce)) (q (w 0x2d8c35980cd0032 0x10b431789650642 0x5ec7ef8ec118da 0x21a42e2870100d6) (w 0x3a82066c8790d0a 0x21a45b18ea18642 0xa6443c86e31d4b 0x3a863718ea09d67))) (q (q (w 0x643f38c6f0e89 0x2044359829b053a 0x21a414ec17b16c6 0x3a866c28ea106ca) (w 0x3a8447a88351161 0x21aa066c0cd1d66 0x336066883583ce 0x29e4750c90f1201)) (q (w 0x22342728887112a 0x18bc6264eb39d96 0x21a443780ef1b36 0x3d7c43d802d023a) (w 0x1ac2728f190806 0x23ba75bc2990566 0xacc7598eb71742 0x3b460b58d349d6f))))) (q (q (q (q (w 0x1acc25f865d1d29 0x21c476cc9011dce 0x139478c886910fe 0x362c2d34ee18d0a) (w 0x21b469a8ed1029a 0x139478c887b005a 0x362e770886f0566 0x15e420c8e031d29)) (q (w 0x3f7c76c842d071e 0x1124477889d1d82 0x2b8c73088f31742 0x3adc6c5888d119a) (w 0x21e415980cd0d0a 0xc842b48e72913b 0x2e8614c889516c6 0x2824229823f0271))) (q (q (w 0x284450b890f0e16 0x3acc7b38ba10aea 0x1acc7d34ba18532 0x245c480865f18fe) (w 0x285c4438ae91dce 0x6406f875a9b17 0x3b64636842d18b2 0x362c0bd8ec11fbe)) (q (w 0x1a14035887f0aea 0x25419083708033 0xacc43d802d023a 0x6443f88690aea) (w 0x227406686851742 0x22342b48ae28033 0x6641a88790032 0x1cf43cd805f1fb5)))) (q (q (q (w 0x3d8c11f86631046 0x404487870b13ee 0x285c7c78cad0806 0x3360328268812b) (w 0x137409784c91a35 0x31642a18ab284d3 0xdc60358f3b0b4a 0x25fa446cd8510fd)) (q (w 0x1bec49583210c5e 0x145a44ec6e302f6 0x31bc064837118b2 0x16942a18af509e2) (w 0xdc60bd806b1e76 0x9a628a8f7b04d1 0x3cc08f814d109e 0x15a40bd8af509e2))) (q (q (w 0x20d41f4857506e2 0x21e400c888d10d2 0x15a444e451790ee 0x25fe41a886910fe) (w 0x74e63681d31571 0x8fc2298e470791 0x27d41678a090bee 0x39b4080890f0e16)) (q (w 0x26ec09743c98aea 0x145404385691d32 0x5347268e4f10da 0x15d41f4886906e2) (w 0xdc634283e90792 0x20d23add08b0eb5 0x145c00c897f06e2 0x2e0a00cc87710f2)))))) (q (q (q (q (q (w 0x421c69243718c2e 0x398228bc88d0aea 0x307c35143318662 0x2bec36c87050ca2) (w 0x11cc437863b0662 0x15d428b85430b42 0x1c22198c019111a 0x1b64272893914f2)) (q (w 0x24040ea84048a2f 0xef41fa8f191582 0x101627288fd11aa 0xdac23982570d45) (w 0x127c41d49398b4e 0x10bc140883a92ff 0x24e40aa897f0d46 0x10142ba87050ca2))) (q (q (w 0xe0c1d08b250a2e 0x1a14159822b09c2 0x1b0431d8e1b0b9a 0xc8469286e50db2) (w 0x15a40f3886b1302 0x6643b80190662 0x74e594865303a5 0x1382115c33d10dd)) (q (w 0x1c22140c64f1daa 0xa7445143318aea 0x23fa14ec26b11ee 0x101647b88a3113a) (w 0x21ba00cc01910f9 0xd2437045178686 0x24e628b8e888dc3 0x23fc58d8d391099)))) (q (q (q (w 0x24e649c887e92ff 0x34c24ddc6d903b1 0x1aac4804ab3896e 0x348437d4ae39542) (w 0x2e0e0e3842095eb 0x24e25d0c1a92029 0x29ba49cc5171782 0x18bc34786512082)) (q (w 0x3fb44344c599256 0x6649c83210032 0x15a437d86e310fd 0x21dc00c8bc10032) (w 0x2a844dd8b288033 0x2a4c36081d89273 0x3cbc79641d996c2 0x26ee32985c5034a))) (q (q (w 0x3032549c6531ea9 0x1b044cb84e10a2a 0x584763814b1b52 0x36a25b0c3430ad2) (w 0x52c763822d14ba 0x1d121bac36306ea 0x56a52ecc5301ca 0x1cc44374bc18ad2)) (q (w 0x31be2cb8019181b 0x303e6078ced0295 0x32643d8c7b10a95 0x1374559826899db) (w 0x35544084ab38a2a 0xa6c5b14d2196c6 0x34e627290329a63 0x355602f838f16ed))))) (q (q (q (q (w 0x362e2b48ec71b51 0x380e6378b6110dd 0x3d7a723c4032071 0x100c3a48e47124a) (w 0x49c0298c9c924b 0xf0c49940539ac6 0x62723c655193b 0x176a736c597175e)) (q (w 0xe3c0be8c65185e 0x16840a88bf11aca 0x2e52739c7b10b4a 0x3cf464e4b958ad2) (w 0x212c5ca802d11f6 0x2194762814d02a2 0x3b042168c6c9d13 0xb445188fb02f6))) (q (q (w 0x5340a8884b172a 0x380c43288691e76 0x2e347394b9598de 0x1ac4328e89172a) (w 0x31bc73688691c06 0xd0c2b48374972b 0x194c59b81d286eb 0xd0c1ba802d10c6)) (q (w 0x3946404b378ad2 0x2c040e988a1100e 0x1ac01685690686 0x16847e787c106ea) (w 0x2cdc03587b10f3a 0x31bc7018e6d172a 0x2c062cb801910d2 0x99436e87430fe5)))) (q (q (q (w 0x1a4c382854b04ba 0x2c0423c86590b42 0x2e54736886900d6 0x2d541a6882e84cb) (w 0x13c4797806b005a 0xdd436d8aa1097e 0x380c7368b95166e 0x165c00c886918de)) (q (w 0xdc07b8e3a869b 0x17543578a0909e2 0x33b4215817d1fce 0x120431885a10d1a) (w 0x2cdc1a682650826 0x380c0358e6d172a 0x31bc2cb801910d2 0x272c47a417d90de))) (q (q (w 0x1c9c1ba88f9005a 0x380c0be88f71182 0x34e42cb801918de 0x1d6a0bec5970032) (w 0x5ec50e81e1005e 0xd242b48c0e84cb 0x2543f3826510d6 0x2fc41f4887f142e)) (q (w 0x16942d0814d02aa 0x5f403587b10fae 0x1c8c342811d10d2 0x21fa1a6c5970032) (w 0x2acc60743758e46 0xd345c683748eb7 0x17521a6c5970032 0x10c4215882f992a)))))))) (q (q (q (q (q (q (q (w 0x10a4212882e9603 0xd341ba8b010b42 0x3baa1a6c5970032 0xd243ad4b37876e) (w 0x2cdc1e4826510d6 0x150c2a587fb0fce 0x474434806b0b42 0x285c20b84130d0a)) (q (w 0x1c8c43f8ec5029a 0x5f41a685970032 0x113c4ab8a088eb7 0xd3443f875b0896) (w 0xd362cb80190e46 0x234c0bd8bf51021 0x2acc19088a3053a 0xa763718d8b1782))) (q (q (w 0xd920adc15b10d5 0x1d6e135844f9c2a 0x1ec425f84ef053a 0x169c0a686e300d6) (w 0x228a3fdc5a10a86 0x41a44abc8071782 0x1fec0a684310856 0xda23fdc5a70b42)) (q (w 0x362a504c26b0b3e 0xbc6908b378642 0x1ac52f817b03c2 0x56e371815b04d6) (w 0x121424584150ad2 0xd7c39b87fb10fa 0x5f41a685970032 0x5344ab4b9590d2)))) (q (q (q (w 0x120479d8429084a 0x1cdc43487fb172a 0x640be835f069a 0x2acc46947fb8b2e) (w 0x1d2214ec29d1dd6 0x14646aa84ef0982 0xa746f9815b08a6 0x5342a1854b0ffa)) (q (w 0x104c03585a70b42 0x14544cb415b882e 0x11e427788d3096e 0x1fec0ad844b08ea) (w 0x165c00c834d0e6e 0x56e0be835f10d2 0xa7627287231e31 0x3c8c7e88c531a61))) (q (q (w 0x21aa1a6d06914be 0x53443e834d1782 0x1ac3d887d70b52 0xd7c39b856f0ae6) (w 0x165c00c815b053a 0x41a220bc86902fa 0x105c43e85198c62 0x5f4434815b053a)) (q (w 0x2cda20bc5970032 0x21f42458ba5082a 0x21a414e87370dc6 0x165c00c817d06be) (w 0x56e0ad84170b3a 0x1242029c0530831 0x16a43a0812700ce 0x106402987e31ac6))))) (q (q (q (q (w 0xd2460740538f3a 0xfa404a826510a6 0x5340aa87e70922 0x16942d08a170ad2) (w 0x1ec43eb88670fc6 0x5f40358e730f3a 0x1c8c342815b10d2 0x21fa04ac5970032)) (q (w 0x1c8c04a8265971a 0x21fa04ac5970032 0x6439185a71d5a 0x202a20bc0950b2e) (w 0x3272248c5690692 0x124401688630cba 0x105c0a6815310ce 0x56c0be835f012a))) (q (q (w 0x2562cb80190e46 0x214c2148425100d 0x219c58084910b42 0x25479d814d02a6) (w 0x56c434817d06be 0x2562cb80190e46 0x14c6328c2f1899 0x5ec62388a480a7)) (q (w 0x10942ed441782e6 0x33b4248c5a90852 0x219c0a98053082e 0x2542ba85730ade) (w 0x6403586850e46 0x21a40be835f0b2e 0x1d0643e809582b6 0x393c2d28a090b4d)))) (q (q (q (w 0x5f4434815b0e82 0x146624085188e83 0x14e432815300a5 0x14c3f1c26b06d1) (w 0x5f404a857302b6 0x1fee3a0856f10d2 0x16741a68bc110a5 0x1f5c3fd814d02a6)) (q (w 0x1cdc434815b00a6 0x640be835f012a 0x1d042b785730b2e 0x5ec62388a280a7) (w 0x3264248434d82e6 0xd7c4328153069a 0x56c04a80530a32 0x14e43c817d10d2))) (q (q (w 0x362a04ac5751d89 0x2034501415b82be 0xfc402f839a82fb 0x2eda1a6c4851492) (w 0xef444f866703fe 0x1e843e08823069a 0xd362428f270f3a 0xd8a248cbaf10dd)) (q (w 0x300c45442f985f2 0x234442c802d01fa 0x1d065c68f408a33 0x16942d384911d8a) (w 0x34e42cb801900d6 0x3cea248c5970032 0x165c00c84911a72 0x17c5a988248923)))))) (q (q (q (q (q (w 0xe0c2188b77113e 0x12fc27584e1069a 0x3bac1de83b7096e 0x1fee24285a10a86) (w 0x55c35a87ed0ef9 0xbcc4ff47ed8532 0x2b404e87ed116e 0x1fb607988fd023a)) (q (w 0x2c543178ab703c1 0x2c6c426897f00ca 0x17c4928e2c900f 0x10ac44f8b77105a) (w 0x14a437e834d0c5e 0x13c440387ed0db2 0xef447e85c90ff6 0x3bac45283b7077e))) (q (q (w 0x1ac1a182f90296 0x150c08e814d0b9a 0x55a17cc4850b42 0x2b6402f873f0efe) (w 0x1ec4215821d16ee 0x18aa1a6c4bf0982 0x5cc2f585ed0b92 0x1a540f083830c5e)) (q (w 0xfa41368065162a 0x17c4fb8e2c8eff 0x10ac34a8b7703ae 0x13bc1df87b10862) (w 0x168422d834d09e2 0x2e34035811d090a 0x12440298c2705f2 0x64398872710d2)))) (q (q (q (w 0x13943938f190b2e 0xbe643785970032 0xef425b845d07e9 0x12dc6ae445d9202) (w 0x300c4cb88b50fdb 0x15a422e88fb005a 0x41c432857500ce 0x139417c851f1126)) (q (w 0x165c00c873107d2 0x265c3f688828ff7 0x392c448802d1806 0x1fb6272885114f2) (w 0x165c27281eb10cd 0x201e24285a10a86 0x12dc1a68f9709b5 0x36a21a6c543090a))) (q (q (w 0x1b0427186050bba 0x2f944cb86510d76 0x7ac43183430b92 0x2b8c1a684ef076a) (w 0x16842a1880708b6 0x1c9c3f6848500d6 0x165c272851f0032 0x15a40f5434d87d2)) (q (w 0x1fb41a6857510ce 0x14c00c87270ff6 0x139417c851f0922 0x324a1a6c3e90b2e) (w 0x28c473b83491906 0x230c30885c9005a 0x23142ba863b08ba 0x7ac2b48857020e))))) (q (q (q (q (w 0x221442b80670ad2 0xfa417c851f069a 0x14c2cb801909ca 0x128c24c842083d7) (w 0x14542b484e285f3 0x124646a834d8742 0x7ac2eec34d10e1 0x15d44e547ed80a6)) (q (w 0x13c425b89968ff7 0x147c2ba87fb0a32 0x1c9c27288d511a6 0x14662cb80190e62) (w 0x201e2cb8c270031 0x13c2405c02d10f5 0x300c27084b71836 0xe843fd884f1016))) (q (q (w 0x7ac28c88071cda 0x3c642b487ed00a6 0x165c00c84e50e4e 0x2b2427a41eb90de) (w 0x146648083bd0d5e 0x623f6cd1b0811 0x26923fdc59718f6 0x1ac23a8f410a52)) (q (w 0x201e2d385a51e76 0x201c24880950e81 0x1ac2d285a71e76 0x1fec78c87fb00a6) (w 0x34dc438409589ca 0x21a23a0c0950923 0x16a43d8843120d2 0x15bc438806b090a)))) (q (q (q (w 0x7ac04a87410ae6 0x31aa04ac053069a 0x358c0b98c7500b6 0x431c35780fb01fa) (w 0x235427784f50742 0x11d4225878f10ce 0x1ec43f987fd1d8a 0x3cec2d3806b1d56)) (q (w 0x14a4198887e80b7 0x179202dc5a500b6 0xcc61d0861d1e72 0x21a443e872300b5) (w 0x25402985970032 0x16c3f1886880b7 0x330c271405b83d6 0x2354033812709da))) (q (q (w 0x219c2cb84e50a3e 0x18ec2b483310aea 0x21a43f1887d0e46 0x165c00c809500b6) (w 0x1ce202dc1eb00a6 0xfdc00a84c100ae 0xedc7a887f309de 0x21fa04ac7b10a96)) (q (w 0x39a2198c723121e 0x31c4368b9d0392 0x351c7388e630bca 0x21fc43d86110b92) (w 0xfe41de805f0662 0x168404a842b07e2 0x7ac02d815300d6 0x1c8c029863b10d2))))))) (q (q (q (q (q (q (w 0x21ea04ac5970032 0x1f9c0f081731a8e 0xef41f7887f142e 0x3d941fa43318c76) (w 0x13042708383043a 0x1f6c19884ef096e 0x25423a847d0fae 0x1c8c029886903d6)) (q (w 0x21fa04ac5970032 0x643918095137e 0x25643885690b2e 0x14c04a85151a25) (w 0x150c227409590fa 0x87613584850b42 0x1b8c10e8e0510e1 0x641af86850e6e))) (q (q (w 0x16c43480950b2e 0x393c2b4805303d6 0x21f2029c1eb00b6 0x1b8c2b488690eb6) (w 0x14c2ce829d0e6e 0x640f5835f00b6 0x356c43f40198b2e 0x6417e87b680a7)) (q (w 0xc0443d405b96c2 0xc841fe409590da 0x1ac37185690df6 0xa647af8403023a) (w 0xdd441a887f0e46 0x6d4577866283d7 0x40411f89011ec6 0x32b44fb870b121e)))) (q (q (q (w 0x7ac342801903a2 0x7ae34281eb0792 0x245c01a84c12051 0x87656089010a32) (w 0x12fc3c887f51d55 0x2a1a14ec9010a32 0xc0643f886d0da2 0xc041ac85691c5d)) (q (w 0x21fc180c72310da 0x1f6a1a6c1eb0663 0x1aac25f87931fae 0x2521bac9010a32) (w 0x640e8834d043a 0x1ec204ac1eb023a 0x3cec2d28ec5171a 0x8761b1886a83d7))) (q (q (w 0x7ae1a6806b03d5 0x15a41a6cab310e1 0x7ac1fec14d0793 0x113e78d81eb812a) (w 0x7ac43e84a10699 0x113c2d285430b4e 0x113e4ef8132869b 0x3ba250c00f1e1d)) (q (w 0x1ac77583bf016e 0x16842a18403023a 0xefe0f5887d090a 0x128204bc0970031) (w 0x1e04096800d01e6 0x21e443d80851d1a 0x25c0a68e4d10da 0x6477583bd076e))))) (q (q (q (q (w 0x21bc24285a10a86 0x7ac02d83bf10fa 0xd340a683c9069a 0x25e3988dde80b7) (w 0x21b20f1c1e310d5 0x3bac1da83bd0fde 0x21f424285a10a86 0x16c00c83bf012a)) (q (w 0x22c3108410812b 0x21c40f5c3a10a2a 0xff400c85a708e6 0xcfa02dc09500b6) (w 0x1a7c23984631dfe 0x187c398828f012e 0x38c445440958c76 0x6b47f28e86812f))) (q (q (w 0xcfe5748ee70b8a 0x21bc02d857500a5 0x363419f887a80a7 0x3c6443c86e30e46) (w 0x15cc2ba856d09ca 0xcfe02d86850ade 0x39f420a8c771b15 0x3c6443e86e3069b)) (q (w 0xcfc029805b09ca 0x1e8411f8d0480a7 0xd8a19fcee715d2 0x28e21dbc86b05f6) (w 0xefe57d85430642 0x18ec3718e1b0e46 0x2544378f190793 0x16c00c84e50c3e)))) (q (q (q (w 0x541cd43fd80a6 0xb4a201c3f707e2 0x100c27683bd1e0e 0x1e843e288231e4e) (w 0x15bc2b985751ede 0x185458344a1890a 0xb4c43d819f0b92 0xfc41da84ed077a)) (q (w 0x128424285a90856 0xfc228cc5cd10fa 0xa64250842b1232 0xff403585188e73) (w 0x6402d80530532 0x121439c85a88a33 0x1ac1fe851911fe 0x14c2e6805b0aea))) (q (q (w 0x21b2029c019076e 0x139478c83fd8ee2 0x3be228cc05b0ada 0x195c1fb8fe512c6) (w 0xef47738ae90b8a 0x5cc36f4739890a 0x7043d88c990c62 0x20ec042873910f6)) (q (w 0xbd42428e7d0b52 0x1ac436887910fa 0xcc42b7857303a2 0x146402d85750032) (w 0x139478c86e300a6 0x187c1e4433180b6 0x100c3e28f6e8793 0x1fba201c3f10856)))))) (q (q (q (q (q (w 0x16a420183b5077a 0xff41e4887d090a 0x15b400c806b10da 0xcc42e6805300b6) (w 0xcc620185a880a7 0x14e02d80531e2d 0x21ec1de8ff9067d 0x1b8c34287231b1a)) (q (w 0x21bc4ba87bc8793 0x404077440383a2 0xaf400b82d1178a 0x21f420185691c2a) (w 0x6403588790792 0x15cc2ba856d023a 0x14c2ce814d0ade 0xedc14c86e300b6))) (q (q (w 0x130451241018032 0xef480d80ef0dbf 0xcdc049814a8e83 0xe0c3178b6b086a) (w 0x185460285e70206 0x5cc3a0887b0b92 0x128470a82bd002e 0x100c2b48e1b10fa)) (q (w 0x53408e801900d6 0x16c029859b0b3a 0xa6408085cd0dc6 0x1d3c36f873c8127) (w 0xfc41fb801500d2 0xeda00ac3bd2036 0x16c78b80190126 0x29fa080c5190127)))) (q (q (q (w 0x37fc13c867b04aa 0x56c042834b1426 0x21b443c83c91c9a 0x15b437183e90b2e) (w 0x16742b785730aea 0xeb40c88028866f 0x2140968109001a 0x21b472682f51d1a)) (q (w 0x640808337029a 0x3c64049805300b6 0x282a029c05b09ca 0x31dc03040938d8a) (w 0xcde1a6887c8203 0x1b8c19b85690201 0x150c70241019b0a 0x4040f584730b52))) (q (q (w 0x406029801910e2 0x38ba19bcc5306cd 0x30c2b48e99014a 0x22c14884af17ee) (w 0x5344388e4d0a2a 0x40400c80530e46 0x1ddc21040a59b0a 0x3426382790086)) (q (w 0x4bc4cb8f7b1426 0x15a474c866102b6 0x21c472685150116 0x2942ee86e3029a) (w 0x361402980190202 0x10e02d84e51e32 0x14e34684310f61 0x16e07280df0e91))))) (q (q (q (q (w 0x15a44cb891f09c5 0x406021884e814b 0x147c052415b9efe 0x14e02985a8814b) (w 0x3e640088bc718bd 0x1ac08080fd024e 0x2946d4434d82b6 0x15a41a489af1c36)) (q (w 0x5340a988531782 0x1b8c6c2815b069a 0x10c00c859709ca 0x3c6472d8100814b) (w 0x672052c0a509ca 0xa3c3118c4513a6 0x42ea04ac0950e62 0x56e0cf85f51a06))) (q (q (w 0x67631083a10815 0x1a1c1b582b518d9 0x1d4450142b58d12 0x1b4415282ed068e) (w 0xef439c8330869b 0x139c2fc4331890a 0xbb41b143b78d5e 0x1304072806c8793)) (q (w 0x13d41e284f1024e 0x22a424b8d6e80db 0x324c1ba8c45051e 0x74445b88a7116a) (w 0x100e2d285431e76 0x640e8837510fd 0x2544384375814a 0x150c239837510de)))) (q (q (q (w 0x100c2d385a51e76 0x21f400c80a51b0a 0x2544e5887e812b 0x10c40540959b0a) (w 0x2944364095812a 0x1841908a2086eb 0x31d47a044038202 0x21f221ac6af097e)) (q (w 0x2542d285430806 0x13bc25f8f408807 0x128660d8100892f 0x2f0c107825f1e91) (w 0xad42fd815b06ae 0x3d0429486b50536 0x2240ce88790b8a 0x11cc0e888711076))) (q (q (w 0x1ac27583b508f2 0x1b8c73e80a50032 0x125c08080fb01e6 0x1b425084791e76) (w 0x169c2d2829d1cfa 0x640e880a50202 0x25420186e300d6 0x9947a0406d90d6)) (q (w 0xf0c2d285a71e76 0x1ac21a84ef00d6 0x1b42d285a71e76 0x1b6021802d10f6) (w 0x2562b785730f61 0x14e2b7857300a5 0x56e07280df2085 0x56c2b78b8f00a5))))))))) (q (q (q (q (q (q (q (q (w 0x2941fe4053876e 0x1b42728f190ada 0x294180887c82b7 0x139478c806d0aea) (w 0x19242f6419d80da 0x37fc31083a10316 0x1b8c436887110f2 0x25421584311912)) (q (w 0x1944198856d0b52 0x404036819d00a6 0x1ac00c81d1014a 0x1a243eb8944812b) (w 0x14c32b80950902 0x1b42b7857300d6 0x3c5c0ce810102b6 0xb443d886b00da))) (q (q (w 0xe0c4d640538086 0x18bc63685d502e6 0x27b2036c5c50dfa 0xf241ba40958c42) (w 0x3612029c01900a6 0x56e080805302a6 0xbc41a189bd10f9 0x54c00c886f029a)) (q (w 0x6761ba810100a6 0x83e4268bd11499 0x99617883431396 0x67413289cb118d) (w 0x534052801902b6 0x404029815102a6 0xbc4107415b86ea 0x15d46c288c70686)))) (q (q (q (w 0x56c43d419d829a 0x10c00c802d033a 0x14c0a88153014a 0xdd41e483750202) (w 0xb443140198032 0xe84722840c8087 0x3c1428a808b1bba 0x18ec1df8e1a80a7)) (q (w 0x10dc2f240a58dc6 0x24c3ab41018876 0x154c206845f0842 0xe8428a808b03d6) (w 0x3a8c13d8e9a8127 0x14c0c7802c82b7 0x51443740539dea 0x218c7c78860828b))) (q (q (w 0x67642c885110aa 0x16120f5c72f03cd 0x156c779856d1aae 0x1cbc3ba8878841f) (w 0x83a132c86910d6 0x28ea107c72f01fa 0x6443b429d877a 0x1b40b98a7c856b)) (q (w 0xad2036c5c5186e 0xa74438430184ca 0x213c270887b0706 0xc041c986c110d2) (w 0xc0615a855b128e 0x34045c087492099 0x3f7c5748fdb071e 0xc02198c4250b8a))))) (q (q (q (q (w 0xc0615a872f03ce 0x18ec1d0861d07cd 0xdd40f3826486eb 0x1cbc18085110956) (w 0x2252132c4e5056a 0x224c4478d5b0eba 0x11cc5ff8d768603 0x231a1bac5bd0b86)) (q (w 0x230444c875d113a 0x1d7443c438f918a 0x156c186838e876f 0x3b2c0f788a8861b) (w 0xc3618688b91136 0x10c7bf81ef1165 0x230c4508d5b083a 0xad413284e5061a))) (q (q (w 0x12dc70f404390d2 0x15b41f889010706 0x144c2e085bb08e6 0x7be1de855b02de) (w 0x15b47728aeb06e9 0x219438f8ae30ca6 0x356c2ad801903de 0x10843178e8483df)) (q (w 0x17042398deb0d1a 0x194c0b78c190a26 0x7bc46a88d310b2 0x36620f7cd5b0ab6) (w 0x170c0d584190ff2 0x109422d8ee50bfe 0xa7476d83970706 0x21c43298f2f077a)))) (q (q (q (w 0x7bc08e871f10fa 0x10c43d886f1ab6 0x21a415a82650c56 0x7be399886e8087) (w 0x221a021c2b50086 0x74c45843018602 0x2352186c8b7116a 0x2bf45ad80fd1526)) (q (w 0xbac0ce8301061a 0x35c4317894115be 0x37a43608d7f067a 0x369413282b50ab6) (w 0xad4021855b067a 0x156c5b388f4833b 0xcf40ce8da5056a 0x21bc02182b50ab6))) (q (q (w 0x194c82e8ee48087 0x230c46288b9033b 0x6402187332002 0x3a92021c2b504ca) (w 0x20c468f88830532 0x3b9c44a86510dc6 0x2204449888f0eba 0xad4132855b110e)) (q (w 0x3a040b185c08603 0x219a186c55b0a26 0x2194429875d113a 0xc362ad830d10c2) (w 0x391c19189bb11a9 0x297c0bd81d9113a 0xc34469889b119e 0xcc4202430d8ab6)))))) (q (q (q (q (q (w 0x5ec435433191ee 0x6c3a487c90736 0x9ac0ef81e10356 0xa741cb84250662) (w 0x1ac1de80671db6 0x76406f8dd28663 0x234c44d88cf04d6 0x994180830d0662)) (q (w 0x79c02182b50ab6 0x24dc19089ea83b3 0xc0613586e312d2 0x170449b8deb144d) (w 0x144c0b1855b15aa 0xc36434884f10fa 0x21ac0d581791fb1 0x21f41358a9903c2))) (q (q (w 0x19c14e8397084a 0x1ac1de8edb10d2 0x10c0ec830d0b9a 0x5e64388265056a) (w 0x5e20eccd630f91 0x274444a417983ce 0x30c20f3c893111e 0x3cf42bc8c2f2146)) (q (w 0x3b9c76c8c6d070e 0x23dc47f817b1d82 0xe0c691430d9146 0x23e445285131d82) (w 0xcc618683b710ce 0x1f241cd875d082d 0x7840d5801b0e92 0xc34212826b1532)))) (q (q (q (w 0x3b6c033829d072e 0xef40f38331023a 0x1c94021835f00d6 0xc3615a826502f2) (w 0x5ec723900b1375 0x233c46a826b143a 0xc3444388d31136 0x5e4392804304ca)) (q (w 0x105c0f0430d856a 0x22dc620886700ce 0x9ac1af88f91f1e 0x79c021830d10fa) (w 0xad40bc8725077a 0x3f04430433184ca 0x10a45db8c410436 0x2ca46f98f2f1162))) (q (q (w 0x3ea4329875d08b6 0x79c43e826b0662 0x1c940218265077a 0x79e18682b502f2) (w 0x3cbc186cbad20c9 0x18cc31889d10bf6 0x74e2e2865303a6 0x221c46988cf11aa)) (q (w 0x5e4392826503ce 0x67444a41e7856a 0x389c48043319126 0x2134357847302da) (w 0xdd66f78ee51be6 0xe0c2f286c51c3d 0xe3e83483f10c5e 0x12fc2608c5d1c45))))) (q (q (q (q (w 0x240448b845d0d5e 0x21340b685b90ada 0xe3c239847f0912 0x156c28983750caa) (w 0x6c7ec4375877a 0x2a640f0847f0356 0x3b6c033829d072e 0xdd4433438f877a)) (q (w 0x1ac47f826b071e 0x87c53943758b9a 0x10a420c8bb70f06 0xe3c6f78f2f1be6) (w 0x9ac22d86531652 0x1ac198837510fa 0xcc62e687250032 0x123c1b580af03c1))) (q (q (w 0x2edc3f2821f0436 0x37cc2148d5f0f42 0x194c1358f2f1652 0x221c46988d5015f) (w 0x1c940f385cd0662 0x994315801902f2 0x10e43d8043056a 0x5e62ad87251cd5)) (q (w 0x1e843f2902f091d 0x79e34786930c62 0x3cbc31986310619 0x1072186c9d11572) (w 0x2194198c7331ab6 0x20da1bac4e5118a 0x74c460438f8a22 0xe3c39981d3a002)))) (q (q (q (w 0xad21bac01906ea 0xede1328043071e 0x228c76083831ef1 0x23fc7d488b51882) (w 0xefe2ad88f710ca 0x1442a98e590821 0x5ec76081e10706 0xc3459443e78a22)) (q (w 0x9ac4528b55061b 0x18bc4c286fc87fb 0x348c36083831912 0x9ac288855b1afe) (w 0x219c329830c8807 0xad439280430806 0x9a2186c86904d6 0x3ea40b188b113be))) (q (q (w 0xc3443088f91ef6 0xdd41db8725077e 0x10c15a855b10d2 0x3714349426984ca) (w 0x2312186c6531272 0x641db873303a6 0x74e15a886904ca 0x9ac180830d10fd)) (q (w 0xc06288855b10fa 0x1b2186c26510f9 0xff41af811d0692 0xc04392855b07ce) (w 0x994021862704d2 0x74c186826b056a 0x2bc47c406d90d2 0xc04392830d00da))))))) (q (q (q (q (q (q (w 0x10c1f4801903a6 0x1b615a886904ca 0x154c2c58e350841 0x1bdc32385110742) (w 0x1b2057cd6d0d82 0x21ec02182b51d1e 0xcbc1b78d068087 0x213a036c6c90d76)) (q (w 0x21ba0a2c2b5028a 0x51415a84e50662 0x1b60368af4828b 0x21b20a2c145109d) (w 0x4742728c450eb2 0x74e7bf82b30ab6 0x21aa132cb511f49 0x51402181d301a2))) (q (q (w 0x21bc00c89b5056a 0x22a43ae88b481a3 0x74e7bf887f040a 0x2d9c44d875d1145) (w 0x1ccc6ad855b1b4e 0x21e415a8d5b03a6 0x74c399838e83a7 0x3440a28043056a)) (q (w 0x13a435a40d190de 0x17147738ea10e06 0x74e5dc8afe828b 0x2ba40e982cd0289) (w 0x8162768312828b 0x21f443f875d10e1 0x2e443608b3684d3 0x406c0358bc5132e)))) (q (q (q (w 0x251c2898019136e 0x3cc7948132859b 0xef40e982fb1a46 0xc0628988d5114a) (w 0x8164e882051395 0xc040a288d30ca6 0x5b45ac884c828b 0x23fc45285a3029a)) (q (w 0x228c5aa820482db 0x81411085a2840b 0x5e4166814502da 0x144c0688043128e) (w 0x249a0a2c879056a 0x30720b6c72f07ca 0x32241b282110036 0x25a4317832118da))) (q (q (w 0x213a102c55b1c42 0x34645a24145828a 0x278c2db42219de6 0x3afc4388ea10ada) (w 0xb36289872f0ab6 0x2d1411083d11245 0x10c27282cd1de6 0x213c380872f0ab6)) (q (w 0x5b615a804302da 0x5e6289817910fd 0x3522110c16d056a 0x20c468f86510f86) (w 0x218442a88670e4a 0x51415a855b0442 0x1c04134422182da 0xb361088b2884d3))))) (q (q (q (q (w 0x9a40458f7b089d 0x156c289886d05ea 0x5b4110884f10f2 0x51615a8043028a) (w 0x5b607e82a31f49 0x3d9c63f80f71401 0x285c4fa89d50cbe 0x992110c0e50e16)) (q (w 0xad41078f7f03d6 0x83e15a89ab028a 0x2d3a132c9591075 0xd9c63083230576) (w 0x992134c5c506d2 0x15ec2bc8269029e 0x8862ad82210ada 0x20d2132c05d1961))) (q (q (w 0xad410782210e5e 0x83e43c814501a2 0x88607d83c509e9 0x20ec68f8e670181) (w 0x95c0a6814f10da 0xc8455a836506ce 0x1c944b488311b3a 0x21fc2ad86e31c42)) (q (w 0x83c15a8f7f04d3 0x812151c0d1028a 0x3fa2102cbc72036 0x1444426830182ce) (w 0x81447f88d5205e 0x3f472d81d30ada 0xad415182690ab6 0x3440a2804303a2)))) (q (q (q (w 0x293a0e9c879041e 0x2eb41e281e718c2 0x27443ae8f2f1572 0x6443e86531c8e) (w 0x74c43c816d03a2 0x10c0688145041e 0x156c2a4839281a3 0x24e3108092828b)) (q (w 0x32e44ca8b251a45 0x213c2ad87250a26 0x74e06882b510fe 0xfc20a2c72f0289) (w 0x15b42dc8473151a 0x144c2ad83bd1d42 0x24c00c89b710e2 0x10c06882b503a6))) (q (q (w 0x1e8431a8b288127 0x6cc7a4879104ce 0x24e049884e8367 0x37ea0e9c19d10f9) (w 0x1b1404a41e78e66 0x74c44640959ada 0x23520e9c2b5028a 0x8166c288c71c66)) (q (w 0xe846b6806d0b75 0x272c2b688710a22 0x156c399886d05e2 0x8147bf887d10de) (w 0x1b615a814503a6 0x156c43781e710d5 0x252036c06d056a 0x1b40494095831e)))))) (q (q (q (q (q (w 0x225a036c04301a2 0x2a7407284bf08ae 0x3f480d8d75122e 0x204a0e9cedb077a) (w 0x388439284550c8e 0x3d1a0f3c55b11fe 0x3b9451e82670d62 0x347c1ab865118b2)) (q (w 0x25a4418832110da 0x3b6c2e6855b0e4a 0x80614d8200840b 0x74c0f3820510fd) (w 0x74415a81450032 0x1c94057887083a7 0xad403681d30ab6 0x21fc06880430126))) (q (q (w 0xe2402e83f4815f 0x6cc1cc85fa83a7 0x14720d9c6530402 0x79e0ff825f1b0e) (w 0xf0c06f81b38366 0x3dfc0e885cd153a 0x7fe3298f2f147a 0x194c79783c30365)) (q (w 0x28f40ff80f7200a 0x2bc7bf887d0ca6 0xad40a285cd03a2 0x24c036804301a2) (w 0x1ffc0e9873c80db 0x12fc22b857f1dfa 0x406c6ba8a9d09ea 0x2be76d83bd01fa)))) (q (q (q (w 0x21ac1e4908d116d 0x21aa057c019015e 0x25c44d40f7831e 0x25443840979bc2) (w 0xad42ad80af10d6 0x21f40ce8096812b 0x156c036809502da 0x10c06882b5028a)) (q (w 0xd92021c87b0126 0x6408d406d84ae 0x3a4a049c2b50086 0x25636286bb0c36) (w 0x35fc3608de910dd 0x25e15a80930ab6 0x2be15a81eb0125 0x16e2068c2b502f2))) (q (q (w 0x12d423383211522 0x9c66c8421058e 0x1aec28980070752 0x35fc26386c50d92) (w 0x2d94277411b8c5a 0xd9c0a685b90ada 0xec437e84370642 0x10c068811b19ee)) (q (w 0x1b042898d231882 0x24c2ad8d7f096e 0x2bc3168097056a 0xad40498c4110da) (w 0x32441b98594812f 0x144c2ad872f1de6 0x1bf45be82c681a3 0x205c5c18a028237))))) (q (q (q (q (w 0xe74068811b8236 0x1b2436284c7012e 0x35fc69186bb0d82 0x156c02184e50a26) (w 0xa0204bc2b50126 0x37a437f822f0d82 0x156c399833d1876 0x344182836281a3)) (q (w 0x2bc15a80970126 0x2ce45ec41458596 0x21bc5d5832882db 0xad4049855b028a) (w 0x5e61358fc0828b 0x264a0b6ca0302d9 0x30dc0b9840102ce 0x25c04988690692))) (q (q (w 0x5141af80af056a 0x131c1ce811a815f 0x1aec36086c90d8a 0x14442ad8b411a46) (w 0xc140be8c328237 0x2d045f48b3d0d8a 0x156c77786170a22 0x25c04980430e5e)) (q (w 0x5141af82b5015e 0x2bc04980430236 0x252c6a04097856a 0x183469183a9001a) (w 0x256c15a85131576 0x2be04b81d10126 0x2bc42b8aeb0f29 0x25c04982b50032)))) (q (q (q (w 0x2be1058ea28033 0x5c47ac80410119 0x1e5414789711c16 0x2bc523886f05ee) (w 0x10c30c872f1dde 0x25c04982b50ab6 0x21ba00cc019023a 0x6404982b501a2)) (q (w 0x1cbc255815a8033 0x10c00c811b0c36 0x25c04982b50ab6 0x2361908a908033) (w 0xea400682c31a82 0x2aec3068d230d92 0x156c28982fb1afe 0x25c04982b5109e))) (q (q (w 0x156c7df40d18032 0x198a08dc093056a 0xd943cd882d04ce 0x6d419087910f32) (w 0xa5c14f823f1baa 0xb44189857b0072 0x37346568fa505aa 0x10c2f780fd0236)) (q (w 0x6404b81d10126 0xd244f4401981a2 0x6604b80930032 0x14445a08095102d) (w 0xad402180970032 0x25606480ee8033 0x25e37e85e3058d 0x24c2ad822b1b49)))))))) (q (q (q (q (q (q (w 0xad40f78019056a 0x3be1d685ea81a3 0x25c00681c71405 0x132426383ad164a) (w 0x348c35d86c10d92 0x156c2e485131afe 0x3be0cb80ee8237 0x7820a2c3490125)) (q (w 0x21a442780670ef2 0x51470b8c3702e6 0xd7c049811b0ab6 0x10c00c82b501a2) (w 0x9240fb40d190e2 0x291c1068b031236 0x1af415482a7001a 0x38fc1a480968237))) (q (q (w 0x14b408d82b50ab6 0x3c140818093031e 0x642e480d10c2a 0x156c59e40938086) (w 0x17940298649056a 0x24c77a83a10c26 0x6602180190b92 0x782021c1551941)) (q (w 0x9ac5bb90690ba6 0x4444aa4053890a 0x162428584f88127 0x131428284f8812f) (w 0x40e0aa8a8881a3 0x2d1a08dc4cd1a55 0x336c00641458cd6 0x5f6072873e82b7)))) (q (q (q (w 0x3faa0cec01303b5 0x1abc27741b38342 0x72a0e3cd01089a 0x74e3038605009a) (w 0x21d20f5c725179d 0x50437d41ef80d6 0x16ec37281ef1386 0x3afc43941ff8a9e)) (q (w 0x22ec00c88bc8403 0x7fe0ff8200840b 0x8060938cd107ed 0x83e00c850510e9) (w 0x20ea115c01910e5 0x1341744249829e 0x190c1a086fe84d3 0x1ccc3728da08503))) (q (q (w 0x1ac11542a38a9e 0xad61e684f88457 0x111421085870a61 0x403c0b4814b1d8e) (w 0x8e40f042f78686 0xc360bd806714ea 0x125217bc56305ed 0x3aec43a43298b0e)) (q (w 0xd8e11588730663 0x1c1a1b7c38b1911 0xd8a1b9c6532026 0x142c15a437583de) (w 0xa8c17b42b58b0e 0xa8c21042f786ea 0xe3e80786470713 0x117c2818d11028d))))) (q (q (q (q (w 0x1b9c1c785870b7a 0xd0c0b486fb0d82 0xdd436b82a30e66 0x172476e860e8547) (w 0x158c15182f686eb 0x142c2c38d168547 0x13e4362860e85ef 0x1b3c767438f8da6)) (q (w 0xd0c58884208727 0x16ec2c1873315aa 0x158c399816f0a1a 0xe762c384208733) (w 0x7fa1d8c5871b61 0xede21081ff8b06 0xeda04bc6cf012d 0x164a1dbc50b0e66))) (q (q (w 0xefe27d84ff0a72 0xf162bb86590e15 0xf2633a83d91c79 0x40ea1e8c011024d) (w 0x1cda1f2c6cf0b12 0xf9e37f86fd0dc6 0x136754804d0169 0x1b0436c8bed09f9)) (q (w 0xc42fe43fd8d6e 0x100663f8127005e 0x1334156811301b9 0xa7c0178a0081bb) (w 0xb4416a83d1024e 0x22aa017cbc719e6 0x100e45683d180d6 0x814202c06b1179)))) (q (q (q (w 0x1046244877e840b 0x105e3d2881f0c71 0x240220ec481172d 0x2362214c4bf0af2) (w 0xb9a21ac06b0032 0x315c3cd44378b1e 0x25a226c3c70f9a 0x351a04bc5891242)) (q (w 0x14342df44558c76 0x1176215892e88b7 0xe4a23cc93b0af9 0x34ec27f43938b12) (w 0x131436b81111506 0xee41f8448f8a12 0x191c2f544959a02 0x1b8c3918afa892f))) (q (q (w 0x12d62b08dda8943 0x18437e86471d8d 0x3ac5d340618ad6 0x409a260c29901c6) (w 0xf042ff44e381c6 0xf8c28141b18362 0x1cb42c4845a89cf 0x4945848c8488b7)) (q (w 0x13ae624827089d3 0x17e2276c7b9078d 0x2bca278c5fb19f2 0x15342dd44f58b12) (w 0xa9477645118b06 0x11fc23b84788a27 0x38407387448a2b 0x14a63e784f08a33)))))) (q (q (q (q (w 0x704316452d8fb6 0x250a29cc60f0c0a 0x14fc210454982de 0x15362e483d90d96) (w 0x154e72b84c90635 0x1cf22b7c6e91c6d 0x1bbc161457981be 0x253426c457f8d86)) (q (w 0x5161ec81448b0b 0x2ea26fcee309bd 0x179205dc0c508ca 0x9ac0ed458b8c7a) (w 0x11a423584fa8b2b 0x16de0338cb28b47 0x177602a8035024d 0x8020bec0df02f9))) (q (q (w 0xf6455545e380ce 0x15644af45ed8da6 0x156428884208ab3 0x8541b545119596) (w 0x15439d4559843e 0x18362e488288bff 0x4fa06ac0d50285 0x1cc205413f8a6e)) (q (w 0x10941cd453787ae 0x18d62c18e068c4f 0x321a31cc55509b9 0xe9c6de463d8e52) (w 0x95612a80aa8caf 0x14b65bc8c750a59 0x3b7a294c5290f3d 0x59414946619e7e)))) (q (q (w 0xa4e282851082cb 0x31b2288cd2d0d3d 0x198e3198b290422 0xcbe13f832f183d) (w 0xf8a0a2c6d30289 0x9521f1cd091be2 0x15439f425588de 0x142427c446f80ba)) (q (w 0x1b5c697467b898a 0x117c49089148d0f 0x317467e445f88c6 0x1bf434b86fa8d77) (w 0xcbe398832e8d2f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,220453289377796),(10,255041945181172799619350069264),(12,1744983),(20,882795696649994373),(22,127005673848919),(23,2398324451753150586902),(25,8412530502476195242009),(33,436900845800923153),(34,13825794191),(38,1148550411634647175),(39,64987179143083960426365063),(41,34155881083305463906639880),(45,224853684854790),(48,1148555357691805856),(53,712789),(54,11878801468),(55,628947897750361596845895303334),(70,12684894273),(73,8523364151435908800665),(74,378315564382208004),(75,77380661366794279854874822),(81,1031427681043259561),(82,633902378027490737900384428064),(83,981896878684758151),(87,1153054010523476149),(89,130306960736462),(90,1148550411634647206),(91,62128917127173),(92,1153027619828269108),(93,7637744768020833730696),(102,328798509677707281),(104,9076811516241478590662),(106,846764701010518156),(109,117661972979867),(110,118209782169747),(118,572010484829167641),(119,8707894651364685815941),(123,125905424130100),(127,9372053976120137523350),(128,1044961022799651021),(129,436884902009708561),(131,141295700803648),(141,4990042282926429514364092131991689),(154,65289927187904618030112904),(156,33854018585804027250196524),(159,121508518387858),(162,8892375605650516533455),(164,8117549280517546090629),(172,508963388110798895),(173,70125667467947571359662214),(174,10201243701),(178,9445818439364976771217),(182,1153042463034032293),(188,4169292959168036372505),(190,218256615088134),(191,140203907580077),(206,216195324652363781),(216,495452588758982663),(217,17531453724441157293981700),(227,463918595811434566),(233,609138438975003871658447847592),(236,1463717709329129476),(241,8265100717856723771444),(243,314470926191624808760659681327),(245,77077876473539614725562574),(246,77077544414117043620905126),(247,1753173),(248,980486898678163469707078221865),(255,1153045214363582679),(256,4990022472863264430258459691393032),(257,118478530806414892184436742),(258,14362869824),(263,15101272277),(268,88255274414892394825711620),(270,14295695412),(272,463922444504342535),(273,11878801440),(274,74357830281905344559308966),(277,87),(278,125355601207437),(281,364833905914200072),(286,30239925592079),(290,105015844151468),(292,79169199546393),(298,16040190086),(300,35737282355232),(305,8855428048465824129184),(306,454903699236659205),(308,74356280566225577106915463),(318,391835709717291015),(320,1153054010523525293),(325,132504104681649),(329,9445818456958974992544),(334,3800421132488487018521),(337,15101075639),(346,9076811512392852299977),(358,4685981960860659458085),(366,17114603694),(367,855785096552431766),(369,1022421581367271574),(371,1148540514956067020),(379,9445746393866841956512),(380,119860794826897),(384,8302034753247350694033),(390,3726571094802340061209),(393,69826370789398),(397,1108009767241474203),(398,828750302635278345),(399,5071174397523272421231499501068471),(404,77379554481080116186833097),(405,436899746289295377),(407,132506520658097),(408,15101239382),(411,1819489987142729760),(415,2555860939762476901350322098241609),(422,1148521821110706345),(427,140200551833772),(429,77380661402821426062770358),(430,76775866208405513500532886),(433,1843284),(438,8892344074404938121361),(439,486445391383535689),(440,9445818460256972906672),(441,69826572509222),(442,609138438938101360918879723692),(445,123709823656120),(446,9445818454208719339680),(447,1040432131384615062),(452,123708884222145),(455,71939609662750368669941926),(456,77380661420846272550281435),(457,140203706294487),(459,360328107062009881),(460,123709488111769),(462,1013432526336352460),(463,125907840344209),(472,77379554463065167384281233),(475,8302003220352572399809),(479,628947897159993720095716720790),(482,69826572460111),(484,9408884439714182652111),(487,2398315446753523138568),(488,116560447070262),(493,8191327264457945718919),(497,5172623584951930333818784113606856),(498,140202833797310),(499,8855500128052712046780),(501,572024780225306694),(505,896260311211343880),(509,954878033323925636),(510,1130522268155428991),(512,3800484196624749502471),(513,117661972742198),(514,117660629770304),(520,72543998542330374161506321),(522,10805780496),(523,4021840609816753848364),(524,224306412503116),(526,508967237811183693),(531,12349513892),(532,572013783632502857),(535,140752858087598),(537,995412079304810628),(538,15033172055),(539,140202699579596),(550,1744480366323456614227411000934406),(551,7969822202789545181316),(554,132506655170724),(556,495452588557656105),(557,77077323003654061233012889),(558,51132458672198),(559,77380661294731738014687439),(567,1787969185918369801),(572,3542202753600629358668),(582,9445881489759290073248),(583,69521167687169556727668870),(584,900782054391398432),(586,463924642991120452),(587,1031448573240705188),(592,140203907653820),(600,252556090025577527100190015492),(602,8302034751047589240992),(604,101167217885348),(608,3173222816886496100358),(609,14351972260597132320786),(616,328789163828887559),(623,8597155632980245938341),(625,218258762801158),(627,4990042282019698233650276585357446),(628,66498853138067005710278681),(629,19344953156848290564997136),(630,27204004132632391682940934),(632,98531513046213137300832328),(634,9408947486809692741782),(637,999917878962077846),(640,1013428127551529110),(648,633898146676441593119226216516),(649,1148542163887775925),(650,34155696606866874814832713),(651,1548352),(652,222656809082886),(653,130307497607374),(654,572019282331312175),(660,2231320101671632306830276930420780),(662,18777576760563608742955525518922416160),(664,8892344075504718569632),(665,1144037465621504206),(667,70126220870269782511984775),(668,4990067045656777596600438381658295),(670,1040455223679312073),(676,77077323035185857238147225),(678,4990044760015396988735327860834459),(681,74357276793990548076806291),(683,15839486140),(684,59927746158624),(695,9408947487359716991154),(700,1769943792292511748),(703,141304090001589),(704,12913288357382778961998),(706,3726656680789191196708),(709,8892375604550803497156),(712,1153061709118283964),(714,508942494772543524),(721,1076479072627450006),(727,74357239909522245437104278),(729,508963389318815791),(731,3800358072196287201305),(739,213861857525859),(750,328784215422476295),(753,4990022472863264430258460295430169),(758,8523409190731657134287),(761,508966136890007569),(767,328793011515498503),(772,1071984270166769830),(774,8560329707622524969126),(787,11953940565911451246596),(794,9076811514592278274198),(796,120411020501202),(798,77077913376038260135559344),(805,8449626711987856973988),(806,1153042464644743342),(811,1031448024223228109),(816,2068956826090948387987620001529860),(817,572019281996062765),(829,9076798001594171441305),(831,77380661402831324217589934),(835,8191327264458147291289),(840,508960088569225241),(843,1126032414034591932),(844,3136207730449156767750),(845,9408947495604309131445),(846,1130507972356915350),(861,463924641380319239),(880,12684099636),(902,869298094323564697),(903,756666866315304985),(910,1153061708313116862),(926,216055242866692),(927,218254266122244),(929,213858904293420),(930,222652312633348),(931,62126769430560),(932,224851335888900),(933,945855437886111891),(934,279805279438555332391464910852),(937,99517749108900),(938,1044962114592628775),(943,15100813376),(944,9408812373322977894601),(945,3350805),(946,572024229395554336),(948,3252503),(949,2662693),(950,140753327587507),(951,3350807),(953,3219739),(956,131945757810729),(959,594280436058770428981498159121),(963,2400521),(964,3252517),(966,3350821),(967,3186983),(969,3252519),(970,1013416031178530976),(972,3350823),(973,216057927548972),(974,213861052039244),(975,217707194990636),(976,216060075294796),(977,222105241501740),(978,224854020571180),(983,3350833),(984,418884249006489676),(986,123314603001751481291939888),(991,8523251547150365327510),(995,3318085),(997,3187015),(1000,3285319),(1001,3318087),(1003,222657145061452),(1004,14757823148216879308818),(1005,217709342736460),(1006,15052948535398095282194),(1007,1085497268072390852),(1008,1153042463839420597),(1009,62126769381408),(1011,1819489987478298665),(1012,3318097),(1013,1008912431550562358),(1014,534852968530387177593373868164),(1016,9445881516150320717996),(1026,3318111),(1030,8892375605650314944687),(1031,75564874335436931207626906),(1032,454900949786730537),(1037,8449514115399096279176),(1038,192965498683396),(1040,828762948898242724),(1043,8892362091551219982469),(1044,8560329705973257527462),(1047,572016533082718276),(1049,9445858997602831007948),(1050,17181614132),(1055,106115288604724),(1060,508959540827103280),(1152,463922444504809545),(1153,74356280539203979342659716),(1154,101167217877125),(1155,10133889077),(1156,846777897163497605),(1157,1035927981732978822),(1158,140200686117036),(1159,8523595859),(1160,118211795779737),(1161,27203967239142594794635270),(1162,9408812373322977894598),(1163,463922444504735766),(1166,69827176570983),(1168,1153061708313116883),(1172,3691421718),(1173,140754603049180),(1174,9408839395470833500310),(1176,224855832338438),(1177,60480052568134),(1178,140203236491457),(1182,97314363261008),(1183,69827176570927),(1184,140202498072757),(1188,977365238222078024),(1191,833250047998476328),(1192,833201119059836952),(1193,74357498236005668642955430),(1196,1085491220154384529),(1198,495452590168531017),(1200,74355727132375418844422291),(1202,140754603049148),(1203,8449622213886123122823),(1205,2875675),(1206,10805780544),(1207,16577396917),(1209,106115288473640),(1211,508966138030858257),(1212,120957017620541),(1213,132506252288153),(1214,1085491219885859022),(1216,1153054011127726268),(1217,3320765255823988736044),(1219,7932928714643804070023),(1220,103366442524819),(1221,968384434159108228),(1222,1153058958325850293),(1223,9408695262688423854230),(1224,1031425481885687955),(1225,1026944422246678688),(1228,833250047327371304),(1229,8560262140434176327816),(1230,105015844151461),(1231,1153054010523623612),(1232,140753663271100),(1233,118761551667401),(1235,100617327526020),(1236,12349530293),(1240,72846340790327503502999688),(1241,56631627382820),(1242,141303418191936),(1243,10805780576),(1244,68914675180595588157063192),(1247,8523595867),(1248,950360688727212182),(1249,123709756727450),(1250,9445746397715736690893),(1251,9445881505702946971827),(1252,9076626847212990808115),(1253,69826572509278),(1254,140204511600821),(1255,1126021967399051411),(1259,972883634733392008),(1260,118207768879236),(1261,84122774044758),(1262,7932928714643804045462),(1263,100615582834820),(1264,72845197092194933510815880),(1265,132506252427473),(1266,1153027619828400281),(1267,1040445326731427912),(1271,9076816018191502762162),(1272,201766424133708),(1273,33854018585810625662386222),(1274,8523595827),(1275,69825297047590),(1276,4685936918815998140457),(1277,1153061708850118878),(1278,77374979080490209713233961),(1279,8523265057949247438998),(1280,2140029502323630850052),(1281,12685058222),(1282,32989040255012),(1283,30226466255621554296102916),(1285,1044961022799618249),(1286,1044961022799618212),(1287,1108009767241474195),(1288,3691421734),(1289,1548462),(1290,454917442998018089),(1291,8523595835),(1292,486444291267928132),(1293,9224412492627606724791),(1295,9408668240540568223894),(1296,53330676514841),(1297,1108009767845642418),(1299,16846012620),(1300,8412616123095850721344),(1301,508960090381426720),(1302,9445818464106941382829),(1303,140204578291884),(1305,508942494772543496),(1306,83015275585544),(1307,454914145604223049),(1309,328801260268757017),(1311,38085258954455229361668140),(1312,8412616117598292582454),(1313,8892402629997260054577),(1314,846777897297813668),(1316,508960089106333704),(1317,4169401049959085973529),(1320,508960089106333764),(1321,60480052191270),(1322,67627213692996),(1323,106115557138606),(1324,103915996954796),(1325,454910296977907782),(1326,19647295310230787350216710),(1328,101167217918125),(1329,900799097895395409),(1330,990895282853126277),(1331,288263915149049900),(1332,756683907134595081),(1333,4169401049959085973511),(1334,436895898602676292),(1335,1153061708850118846),(1336,8560320698775009263749),(1339,3726571094801937383449),(1341,9224480046622218576019),(1343,4868332964281059952611038222991496),(1344,936832844864536709),(1345,999917329071923353),(1346,4649007398023202455628),(1349,9445818460257845174439),(1351,118761685950660),(1353,4685981958108659130390),(1354,9445818464106941358256),(1355,972883634532065416),(1356,328789163828887577),(1357,60480052420678),(1358,495452589698629654),(1359,1153022671824756909),(1360,572024230469492830),(1361,9372026958920956649640),(1362,106115691372716),(1363,117657945956485),(1364,1080973868241920017),(1366,9224371956932157210771),(1367,1148538315932745878),(1368,972895730301067411),(1372,60480052568102),(1374,9076694401758298259591),(1375,1144046262788087982),(1377,8781695141208258961583),(1378,67627347927110),(1379,9445746394416463552672),(1381,77380144799408473029337248),(1382,9445746396066469306528),(1383,7969898764533436194949),(1384,9076870067985174544455),(1385,9076838540034976899143),(1386,9445746396616225054880),(1387,508946894630887441),(1389,633902377621486702610177392800),(1390,436889300593090577),(1392,140203102052543),(1394,8523251547150365376687),(1395,1153061708514304183),(1398,609133602644441497256705409062),(1400,9408708773487305965734),(1403,846777897163235461),(1404,105014636109975),(1405,1153058959735431356),(1407,463918595878494230),(1409,9076843046387410083975),(1410,77380661420849021195108545),(1413,4169401049959085973521),(1414,77380661420849018577494191),(1415,508960090381033489),(1417,8892371100950437871782),(1419,8523224525002509566087),(1420,869299744128032949),(1422,1031425481885761669),(1423,9076874545743393079471),(1424,9445881487560468258997),(1425,9076626847213997645974),(1426,1031444175731146949),(1427,70126220906302428157116551),(1429,1080943079768596521),(1430,1148550411634352305),(1431,9408668240540769550486),(1432,990895283188793477),(1433,56631627399206),(1434,129757137567867),(1437,9408947495607329104049),(1439,56629546901545),(1441,8892375604550803497161),(1444,62129655373895),(1445,8855301925678172479529),(1446,77380661402831873436532908),(1451,1153061708849864894),(1452,62126769307665),(1454,100617462030469),(1455,77380144799411771899838671),(1457,454896551270432809),(1460,1130530513351917695),(1462,4169401060404647960601),(1463,7047444454062500708488),(1464,972895727079120967),(1465,1148550412037316791),(1466,3136320334185749331972),(1467,508960089106317320),(1468,508960089911697440),(1469,56826302738913760392159300),(1471,1080994217999442085),(1472,31131979875570177766735876),(1474,1080994217999442092),(1475,12550865077),(1476,106115355779217),(1477,1787959290313760772),(1478,8523620443),(1479,1837530776884428881),(1481,129757137567923),(1484,463926292258414633),(1485,3173083187703512612868),(1486,108312969494662),(1487,8560320698774204096645),(1488,4685981958111276490793),(1489,118209782145156),(1490,508942496047636512),(1492,77378373745326616365891759),(1494,8523726907),(1496,30239925477401),(1497,77378373745326066475860143),(1498,6936791013410990202905),(1499,4021840617514677665836),(1501,27808430148951558582222852),(1502,15089819488501457166344),(1503,15089819488502061203481),(1505,53330676416537),(1506,5838921747),(1507,3691192339),(1508,105559626096665),(1509,53332421550148),(1510,572010485097603104),(1511,77380661375804228358561998),(1512,106115690905654),(1513,869298094457921700),(1514,103366241173541),(1515,9445818459157058560188),(1517,288263915149074478),(1518,274751466596843564),(1519,14430150857),(1520,8117549280517545885829),(1521,515045322516465967765447049350),(1523,106115490046133),(1525,167681563672652),(1527,8254840870),(1529,3726625152843020312601),(1531,7674750854956036792453),(1532,77380144848943668266000506),(1533,1148553159809441982),(1534,140203236270269),(1535,130299712094288),(1536,216060074876946),(1537,12953510069),(1539,436889300592959505),(1540,328785314934104086),(1541,12953329680),(1542,17248952384),(1544,247720521641435143),(1545,1040432130444902532),(1546,140202498072628),(1547,120960709206217),(1552,9408965508355497582782),(1553,77078245444448236198174892),(1554,69827176046639),(1556,69825296998447),(1557,752705931412778017678537621520),(1558,140203571814588),(1560,4132561614353581309996),(1562,33853465129440271045066768),(1563,7084396500551491420312),(1564,2751774725),(1565,1153042463839396004),(1566,140754267365564),(1567,69822679752751),(1569,2662705),(1570,1153054010523525294),(1573,33852284393686771224117264),(1575,1040453574143418569),(1576,981902929958609095),(1577,1819489987679658030),(1578,101167217918013),(1579,3959873574),(1581,454896551404675113),(1582,56631425687559),(1585,1148553161084879070),(1587,1040449725718405270),(1588,9445881518900375249118),(1590,59380540940324),(1592,179771359150084),(1593,1148550411030552766),(1594,463924644199129120),(1595,12684107808),(1596,1071983720276877513),(1598,18610672678221916912980718385530798089),(1602,120960709206212),(1605,55531042119757),(1606,99517749117092),(1607,7932969250889076744342),(1611,90712930852872),(1612,55531578957860),(1613,564567156877839405092045127845),(1615,1148550411030290613),(1617,9076798001594171441302),(1618,69827176439887),(1619,38386863166017186210103340),(1620,50583642480708),(1621,129757137567931),(1623,74357719596934553157623974),(1626,116004651442244),(1627,999917878961684551),(1629,70126220906306276918108296),(1630,1837521980522930254),(1631,1153054011127464123),(1632,140203907326135),(1634,851235858467405865),(1635,1824027674583752780),(1636,1783495277937418316),(1637,132506252124324),(1638,8560329690577946796126),(1639,436895898266763281),(1640,9076798001593969074199),(1641,70126220933327874010955926),(1642,8523395679932774949014),(1643,574473094970082794893887996036),(1646,574473094970082798742581878982),(1647,633902378359595187678180262094),(1648,8191327264457340936230),(1649,8191327264457543311495),(1650,8523395679932774531204),(1651,990904630581133457),(1652,1153061708514369741),(1653,101167217918126),(1655,15053002578593220976646),(1656,436892599463739424),(1658,463924644064911433),(1659,1067478469435760772),(1661,56628540227631),(1663,2089231806845254059076751080964100),(1664,56631426162767),(1668,1148538315999994054),(1669,88255311515560969450618884),(1670,1076486768202145926),(1671,1013431426489106636),(1674,436900845800595473),(1677,905307647540011140),(1678,1013416031379955872),(1682,1153058959735431388),(1683,7969961819877565268121),(1684,454910296508121096),(1686,130298906689604),(1689,1044962120431427623),(1690,1085473625350602905),(1691,508960090515644448),(1694,77380661164111953577476256),(1695,1049447026616762533),(1696,972878685320454279),(1697,17114603708),(1698,75869172064397314860966060),(1699,1085497268072390820),(1701,1126025815689494701),(1702,38387933077173461364097068),(1703,8892375604550803300525),(1704,56826302738913760392159305),(1705,508960090515800137),(1708,9076770979996407218326),(1712,4132561614353581309989),(1713,1842020078028251140),(1714,232759931426677612220204130308),(1715,77380661164113053357637805),(1716,436900846203306001),(1717,454917444139032612),(1721,4021840617514677608492),(1724,463901001746030614),(1725,58337533764408135539343493),(1726,66498779337642041847226502),(1728,77380144799411771899830473),(1729,990910679573143685),(1732,9408884439714182586569),(1734,9445881521099398504670),(1735,441397847553171511),(1736,8302025743298712903840),(1737,8781695141208057897161),(1738,9445881516150522241214),(1739,8523368657784919343254),(1741,140753327792321),(1743,7933005276386621071510),(1745,8301971678658546483336),(1748,137454792908988),(1749,1819516376227160096),(1750,684616419035742232),(1751,66498889919009148279898245),(1753,9076770979996205965462),(1754,12953559092),(1755,118761551708365),(1756,9408879927867479834831),(1757,35736879628305),(1759,9076798002144061571207),(1760,1080994217999245484),(1761,1085495068914892964),(1763,328780366661992465),(1764,9408884439714383716527),(1765,118211795853513),(1767,14430150809),(1768,140752254034108),(1771,1130525566757953671),(1772,122608030015634),(1777,77380144857966262831538351),(1778,8302007728900203028615),(1779,1031424932129742981),(1782,65289669010057028514816133),(1783,508967235931873297),(1784,9076798003793396162695),(1786,1040449724912705683),(1787,1085495068646285488),(1788,140203907653813),(1790,534855084371945943980223701127),(1791,9408965508355497320620),(1792,4990042282019735149658621567631494),(1795,9076798003793396162710),(1796,62128917061649),(1798,56628540219439),(1799,12349513875),(1800,65289410679057909309161607),(1801,1148553161084510397),(1802,75565980802257498342400033),(1804,7932955736241568268438),(1805,140203907653852),(1806,13503584177088541343783),(1810,1144037465621381325),(1812,137454792704093),(1813,101167352160420),(1815,140753663393966),(1820,8523251547150365376678),(1824,1837528577726980174),(1825,508967235126427693),(1828,140754267316417),(1830,79171347292193),(1831,83569393803297),(1832,132506990641345),(1833,129757137453228),(1834,224855832567814),(1835,959366236768223379),(1836,123709689569481),(1838,1153058958325833902),(1839,1080985414120415257),(1840,14832804046),(1842,140202632290487),(1847,1148518522441375894),(1850,1148553161084772573),(1851,1044961022799421613),(1852,125908511531209),(1853,140203907670206),(1854,1125962035759685649),(1855,27204004159657838140555282),(1857,140752723869884),(1861,6789163015433339715719),(1864,1031445275242807497),(1867,131957302001805),(1870,1736791),(1871,138003474981060),(1875,137454793007292),(1879,114905475432480),(1880,140203706032311),(1882,954875284611965093),(1884,77380144799411771630887057),(1885,15101255893),(1886,16174915777),(1888,463926291520200745),(1889,132506520920245),(1891,8855504633851362640032),(1892,9445813955008950403232),(1893,56628540252201),(1894,463893304023654407),(1895,1148553160883445982),(1896,1085473625350545553),(1897,17181663413),(1898,140751247286460),(1899,995412079304810661),(1901,463918595274121235),(1903,33539064520742),(1910,1148542163887775922),(1912,15101305038),(1915,1031448573777649828),(1917,62127776047141),(1919,121502545084448),(1920,508962288800735305),(1924,234200375970807812),(1926,38387564173822132165812249),(1928,7969961814928219381907),(1929,12282405017),(1930,9408852905719624155286),(1932,139652338819167),(1933,1080917243191697440),(1935,9445818456959444689056),(1936,53332421533776),(1937,62127776063527),(1938,123709488275652),(1939,34156213138218936416452684),(1941,8191327264454791602311),(1947,123709689569425),(1949,53332622811168),(1951,30829305680793252013326340),(1953,34154552719551230071848964),(1954,21761550277852453192908804),(1955,247606143699950350403966746630),(1957,508967237542551600),(1958,14832746700),(1959,1810638),(1961,8560329651540653170743),(1963,999917878961954963),(1965,77379554481079565961142425),(1966,9076622342514455814294),(1968,61026586763311),(1973,7933005263191407771793),(1974,234200376306352132),(1976,13503521126143398363185),(1979,119860794851527),(1981,990909029500002437),(1982,9076870067985173766183),(1983,47832447229977),(1984,9076870067985174806567),(1988,454892702644117512),(1989,9076870068535266394247),(1992,74356870835014338048475289),(1993,463901001410486280),(1999,572010484828921881),(2000,9445746397715535364256),(2001,896271856888840265),(2004,572013783363805225),(2007,1315079681447624741),(2008,55531914371117),(2009,1842007985816510510),(2010,70125630574459423940616337),(2011,3800484189480675614761),(2013,7932955736791659626649),(2014,122604069773350),(2016,328789163828871193),(2019,1035941177416278183),(2020,292763116058746912),(2026,17531453733450004876681220),(2027,572024229798355023),(2033,436891499951816712),(2034,3726683708984293662752),(2035,360328106927792153),(2038,62126769537065),(2042,62126769537069),(2043,62129789599789),(2045,436895898468458528),(2047,30829748429675369062522886),(2049,52232104517700),(2051,69826572509254),(2054,35738154770449),(2056,106115288473652),(2057,67627347927078),(2063,292766964819337257),(2064,508950742452011053),(2065,53330676359185),(2070,62128782958640),(2071,62126769250321),(2072,319784162456428548),(2078,572024229798141991),(2081,123616465476733266517180420),(2082,52232909922372),(2087,441403896880578610),(2088,432396697558696012),(2100,508966136890007593),(2102,69826572435503),(2110,9408708772937214402710),(2111,8412706195643724668980),(2114,74357498236005667501957255),(2115,16845365342),(2116,74356059178275094828253334),(2117,3221561349),(2120,123705863905296),(2131,3763586205431351590988),(2132,1837538473264382023),(2133,490917101146767368),(2137,30240126918697),(2141,9408695262138332397718),(2144,1639370194458222636),(2147,1085493417768157348),(2149,121508920557632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696955 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af63678ae116ad 0x1b7e39386cf1609 0x182a35ec7270d79 0xf4c2e48613049e) (w 0x19f633e86810da6 0x346a0f5c58903d5 0xa7c18746ef8102 0x14b65e6852c8e07)) (q (w 0x318a38fc41b1c49 0x19bc2c787398d9e 0x1d061c28a6c8e77 0xfc20a2c6110289) (w 0x15dc23a870508a6 0xfe401883ca8ea3 0x11d42d0475787e2 0x39c5dd47598aee))) (q (q (w 0x14ac0678e7e8eb7 0x14ae1ef8d96819f 0x1b5c156811305c9 0x1dc636984fc8ebb) (w 0xda23bac2170bb5 0x84c1b447779852 0x54c0178a210f03 0x1ede0a88dc68f07)) (q (w 0x32123dcc6e919bd 0x84c01743ad875a 0x1f0e3918ce88f7b 0x1c6c72e825313f5) (w 0x1f3e39187c58dc6 0xeba3f2c2530d01 0x15e2220c0250882 0x1b0c170457981ca)))) (q (q (q (w 0x71a3f7c6d10e42 0x89c12241c78896 0xf5c84242458622 0x133c4f747f38daa) (w 0xd5c3f286068feb 0x1b5418f82c305ae 0xb6c3a547f9854a 0xba23a5c2a50586)) (q (w 0x71456187fb84a6 0x2d0c3fc47ff8daa 0x11a4188842107c2 0x172436a882905d2) (w 0x1b04104800b054a 0x133c06c84cd0992 0xc4416b82c2899f 0xcd418f42d7854a))) (q (q (w 0x133426486c10b92 0xb5c26786068623 0xb5e2e486d50622 0x44c2108b4307c1) (w 0x181c1748469157e 0xc64376800b1052 0xa9416b86cb145e 0x82410586d50b92)) (q (w 0x1b2c18d83150e96 0xa942e486d505ae 0x179c11882c685af 0x7141068231832a) (w 0xc4616b82a50b92 0xf843658a0b144d 0x8343ff811301b2 0x20a430384690462))))) (q (q (q (q (w 0x1b5400582d70622 0x182a06cc2a50b92 0x1b5458e89031826 0xb5e06c82a50b92) (w 0x351434b84330bc9 0x1ffc3408a030c76 0x20a4303804b07ba 0xa9436a87f30392)) (q (w 0x36400685c91cee 0x2a9c3ff8c8c8623 0xbbc1528311032e 0x296416342d785ae) (w 0x72400681970462 0x172436a86071586 0x203a188c0d9054a 0x19dc1ab80db1406))) (q (q (w 0x39dc16b8eed0dc6 0x36e18882a50b92 0xb5e15285c90461 0x131c592858b0841) (w 0x12c17483190d96 0x834152860307c2 0x36c2e4880d1a9e 0x32188c66b0daa)) (q (w 0xc7e0e4831b832e 0xc7c1eeca710019 0xc44305831f8392 0x1b5406d85c901b2) (w 0x340cb83dc8623 0x172418f860687bb 0xc7e36a80db01b2 0xba455f823106ad)))) (q (q (q (w 0x724414804b0ffe 0x36415285c907ba 0x36e18f86d501b6 0xc443f98b9f0019) (w 0x3642e4831f01b6 0x1b541ef908481b7 0x2e7419a82c68463 0xc4418d85e88623)) (q (w 0x182c0e282d7041a 0x8c406c82a50daa 0x1b2a16bc5c901b6 0xb1c21084cb0de6) (w 0x65c2f485e70756 0x36415286d5001a 0xb5c1ec85c90462 0x184443e40d981b6))) (q (q (w 0x132c51140db81b2 0x10841d5849685af 0x28ec4274311832e 0x1c2482287da863f) (w 0xc7c428889508de 0xc7e1fa83f108ee 0x40b423c88491951 0x235413587091786)) (q (w 0xc7c42c88871172 0x210a063c0c70706 0x11cc1358447013e 0x368a18fc3971f82) (w 0x104441c43ab894e 0xc7c41e43dd90a2 0xf7453483f70912 0x15ac1f383ab10e2)))))) (q (q (q (q (q (w 0xafc4ce820d04a2 0x31c2f58173032a 0x191c04886d90632 0x38643658eed0846) (w 0x133421082eb05de 0xc44006875d0226 0xa942e486d505ae 0xed430886150c26)) (q (w 0xf641ef80d90c02 0x1d4a048c0db09ca 0x1d7400640c7832a 0xc7e6f382ef0633) (w 0x85c0c2876b0c4d 0xd947e083970036 0xbac45d826b1476 0xc420c2c2b30eba))) (q (q (w 0x11dc3e0879d0a46 0x28ec1cb862708fe 0x3400785c90b9a 0x2224464885b030a) (w 0xf6406d831f0122 0x185430985cd07be 0x24606c8601076a 0xbac55e811905c9)) (q (w 0x13ca08cc2a50daa 0x1f243ce8d63097e 0x189c23f84770f82 0x28ec7e083970036) (w 0x2984552418584d6 0x61445d82eb1c72 0x235c1da82a510b6 0xbbc4ef82e4863f)))) (q (q (q (w 0x2224464831f1bce 0x184c15286d50b9a 0x24406c86010c2a 0xbbc4b08902863f) (w 0xc7a1d5c2a51bce 0x232a18fc09103de 0xf76445885d1476 0xc7c46f806b11d1)) (q (w 0x24606c86110122 0x4644c48b191c71 0x21c208cc2a505d6 0x17344278869030a) (w 0x134c1da86150c26 0x180406d83ab0122 0x3c20c2c6d501b2 0x1a3c11f81b70006))) (q (q (w 0x1f24317878f0ec6 0x6c31385eb0f82 0x2a647e0839702e6 0x232c1ee826b0706) (w 0xb2c0c2888b10ba 0xacc2e485ef0b9a 0x134c1da86150c26 0x180436a83ab0122)) (q (w 0x46443780db01b2 0x1b5406c86010756 0x3bc29a80b28007 0x159c27040b3875a) (w 0x1534078c3a701b7 0x2cc00681131cae 0xf7c1ec84c50d96 0x172436a80910006))))) (q (q (q (q (w 0x13140784003854a 0x300c2b483e68123 0x11ac1ba834b0c92 0x14fc28280910842) (w 0x395c2a98ab10a06 0xc06c86110226 0x172415284c50d96 0x1bc407740918daa)) (q (w 0x1c4c3f240b3875a 0x140c3078e1908d6 0x3c636a81150392 0x3c405980910019) (w 0x172436a84c50d96 0xc06c8611054a 0xdd40e287fa8123 0xc15286d5041a))) (q (q (w 0xa942a980c70167 0xdd2078c5c90daa 0xcb452b8119963e 0x1b541758be714c2) (w 0x8320c2c003054a 0x262453083150232 0x1b5453d8003054a 0x3bdc21041198b92)) (q (w 0x83433c86e5063f 0x3c400182db0c1e 0x172436a8a7b062a 0x4661a28119057e) (w 0x137c270855d0a3d 0xa9408c82c70bc2 0x3c408484c90122 0xb1a078c0d90c26)))) (q (q (q (w 0x36c21041198636 0xdd41068679164a 0xc37286e7018e 0x1b542e482a50d96) (w 0x131c15f831e81b7 0x213c0bc88708637 0x5cc434886f10fa 0x19e4177831b058e)) (q (w 0x1b541ba820d163e 0x185430982a50b92 0x36c00180d90c22 0x7840b98c8c81b7) (w 0x213c438806704d6 0x5e6434886f10fa 0x18543088613054a 0xc6e06d820b01b2))) (q (q (w 0xc7e4458a3311d1 0xc6a196c1950c95 0x1a041ab90bb021a 0xa9436a81c90c1e) (w 0x106c00180d90c22 0xe9c19680db0416 0xc6a1bac1850b92 0x6141ba800d1bce)) (q (w 0x17241d3832d01e2 0x295c0ca8bd28637 0x15bc3f24375954a 0x6447543a78842) (w 0x1e4c0db831e8757 0x23a40f8806703ce 0x1b6c00c888b1196 0x19d41d58bad0e0e))))))) (q (q (q (q (q (q (w 0xdd410283a70892 0x17bc2e682cb04a6 0xc6c3088615054a 0x72430786510056) (w 0x24400185c90daa 0x36a048c0d90c26 0x18440bc82070416 0xbac06c86130c2a)) (q (w 0x1b540e4809105c2 0x2c5a048c84f054a 0x2441778179821a 0xcd406d4091854a) (w 0x3bc0c282c70c92 0x1724048800d032e 0x2c5a048c0f1054a 0x39bc1ae40db822a))) (q (q (w 0xbbc0bc800c81df 0xd72078c2a51bce 0x5e61528a61143e 0x2082077c2ef01dd) (w 0x32320dbc1c505b6 0xc440db860f0cf2 0xb5c08a800d032e 0xc15285c90daa)) (q (w 0x216c035885c836f 0x3f041a48bd483cf 0x1ac47488cb04d6 0x79e0f382a510e6) (w 0x79c444806b1115 0x3c40db81e7840a 0x36430a86110c26 0x79a078c1850122)))) (q (q (q (w 0x184c07881130212 0x24406c86150c22 0x7bc43940f1830a 0x61436a80ee836f) (w 0x3b5419640ef81e2 0x161c0598421068e 0x140c29086e70b5a 0xb5c2668ab10d96)) (q (w 0x24407880ef036e 0xa9406c86130006 0xba2059c6d50b92 0x340e4860f0fca) (w 0x3c40db82d70622 0x36430880030122 0x2cc36a85c9054a 0x1be42d886fc830b))) (q (q (w 0x79c2ef82c683cf 0x1b0415286791406 0x161c27d86d50a06 0x24407881b7030a) (w 0x2d2a0f3c0d90006 0x280c08c41f19656 0x46630781c50392 0x1724152800303ce)) (q (w 0x4620f3c0b30daa 0x6140f385210b46 0x24407880ef036e 0xa9406c86130006) (w 0x46605986d50b92 0x724307871505d1 0xb5c2c78311001a 0xc04880f1036e))))) (q (q (q (q (w 0x2cc36a85c9054a 0x273429040b38232 0x46437180b309f6 0x24407880ef036e) (w 0xe06c86130006 0x2862048c0e910e5 0xaac4ce40b38716 0x3be0b883b081b3)) (q (w 0x18ec3ef8ed708a9 0x18ec30e85e681e3 0x2ccc70e89328233 0x72636784f4830b) (w 0x35ea0f3c5c315a1 0x57c53242058412 0xc462b1895885d3 0xca218dc16f08b5))) (q (q (w 0x163c22f431f8a16 0xcb61a883748653 0x2f5a19ac56b0c99 0x1cc462243478e62) (w 0xd762b1837a86a3 0x1612030c6e300c1 0x1cc41be43758716 0xdf636a853886f7)) (q (w 0x2aa1d3c1d10821 0x2f606280bd048e 0x74a17dc2fb10d5 0x74e35086070486) (w 0xe4639486e90721 0x1afc51782430c0d 0x126c23842438d9a 0xeb685386b48757)))) (q (q (q (w 0x3fea1d8c06b11b5 0x15449843dd88fa 0x44c2734411977a 0x52a219c6d70016) (w 0x22ea223c5630692 0xe942f44405880a 0x43c006445b8c26 0xc2618482d088bf)) (q (w 0x1b4c2e4861312a5 0x1b3c2c48dbe892f 0x63c1fd81d2898f 0x17243698605032e) (w 0x63e30887df1a8e 0x74e035801911b9 0xfee24e85870b71 0x1082264c1d311cd))) (q (q (w 0x189c1fa44cf8b06 0x150c4bc44df87ee 0x13ce19485be89cf 0xdca27ac677145d) (w 0x204097451f8352 0x101c21e8cdc8a6b 0x14e62878cd4880f 0x3ed229fcd410019)) (q (w 0xed4670454d87a6 0x143c7084553967e 0xa944ee4567821e 0x161600f800c8adf) (w 0x159c2c5cf110019 0x2da44f384208acf 0x150c22e86fb0dca 0x1a145c787370b52)))))) (q (q (q (q (q (w 0x20b421183cb1ee2 0x1e5c3cc87a10fa6 0x32940cf81b50f22 0x2f741858edf175a) (w 0xc84380835f0b2e 0x29741098b8d1f3e 0xda461f878301f2 0x17bc0a98a21178e)) (q (w 0x32122d6c87b0b47 0xd046b345b18ad2 0x16e64988cee8683 0x1e84237823307ed) (w 0x8ce3328823104a 0x33922dfc3831475 0x1c5428145df93b2 0x1c821bec6d506fa))) (q (q (w 0x28bc50d45eb8d3a 0x1cec7304603841a 0x67c2f546278f9e 0x1b442fc85fd0ca2) (w 0x11f41c28fe68bd7 0x193636e87028c97 0x154a332c6ab0e81 0x1741fc45538352)) (q (w 0x1a5e20f87b88d03 0x1a34349821509d5 0x13ae74f8e48842b 0x1c1a34ec4510bf1) (w 0x7b2376c1a917de 0x1cbc4e246f187be 0xec600c83b08de7 0x1c0e1f88ad30d25)))) (q (q (q (w 0x14aa1f5c3eb1541 0x163434b452b821e 0x1c4e5c58cc88d2f 0x90218fc31f0841) (w 0x8f432f81ad1c1a 0x90661f82408e97 0x1d4e00c806b11bd 0x1ba42c689cf1315)) (q (w 0x37d41e987ec8ec7 0x1634703476b8a1e 0x2b3c2b347838d9e 0x1e3e0858d9e8acf) (w 0x30b44a08b7f0591 0xbac435433d867a 0x1e5e03588e085d7 0x18d4210479991d6))) (q (q (w 0x50c09f814a8f73 0x1f3e601886a8f83 0x18ec67b802517c1 0x13ae27586e70dca) (w 0x323f2c1930e19 0x314428147ed80e6 0x1fe60ae88728fe7 0x238a3fdc01910e9)) (q (w 0x3abc35147ff886a 0xec61d888e4900f 0x108219bc259066d 0x37c7a347f58fea) (w 0x203e6638daa9017 0x21aa1a0c3530681 0x4fc0a140338066 0x12c62ee84b09027))))) (q (q (q (q (w 0x18222eece6109b9 0x1fb240bc66b07b2 0xd4260407d80fa 0x334a3f6c9291422) (w 0x24a450880f3033e 0x58c77885ba903f 0x20865bd886a8b77 0xcec7888af70a7d)) (q (w 0x2c9a19dc161152e 0x14943d8453f9606 0x3f443a48238b4e 0x19d42c789fa81fb) (w 0x20a6554884a904b 0x1702418cedf17b9 0x5c40778f371de2 0x3ffc11b806e81df))) (q (q (w 0x1fd20b8c5ef033e 0x129c2de4237855e 0x129e0d48594855f 0x27ea26dcb2509b5) (w 0x1b3c2c7891508d2 0xb0e161886a8b2b 0x37f23fac4230841 0x30a434943cd879a)) (q (w 0x166438448378cb6 0x1bce25286f29073 0x1c663388de30e31 0xf8e20f858d07c5) (w 0x1a4a154c2a910d5 0xa0241ec65b184a 0x1cb419442818e62 0x43c63343298636)))) (q (q (q (w 0xd161a2886a9093 0x21aa0c9c19310d5 0xacc1584187830e 0xb06160886a8563) (w 0x21aa162c2c510d5 0xce4435484d920a 0xb1e163886a8673 0x21aa164c2c910d5)) (q (w 0x63443548519212 0xbb6176886a831b 0x21aa177c2ef10d5 0xa9c43542a5854a) (w 0xcce199886a854f 0x21aa0cac19510d5 0xacc1834197832e 0xc0e1598302860f))) (q (q (w 0x66217fc2b305fd 0xafc43541998566 0xd261a4886a857f 0x21aa429ca4510d5) (w 0x26a443548819406 0x221657b886a9107 0x21aa443ca9f10d5 0x2cbc43548899642)) (q (w 0x2236591886a9117 0x21aa447cb1d10d5 0x2ed4435489196ba 0x22564c8886a9127) (w 0x21aa44bcc8f10d5 0x2ecc4354899993e 0x227661b886a9137 0x21aa44fcc3b10d5)))))))) (q (q (q (q (q (q (q (w 0x1a6c43548a199d6 0x228e4c6886a8d37 0x21aa452cd7d10d5 0x38ac43548e39bf2) (w 0x2416761886a9207 0x21aa484ced310d5 0x3c4c43549159eba 0x246e665886a9233)) (q (w 0x21aa07fc0ff10d5 0x271c43547eb8fd6 0x248e56d886a923f 0x21aa40dc81b10d5) (w 0x28c435437f86fe 0x1236246886a8147 0x21aa3cac79510d5 0x98c43549259a3a))) (q (q (w 0x1f863f0886a84c7 0x21aa25cc4b910d5 0x26244354427884e 0x24be4c9886a924f) (w 0x21aa49bc96f10d5 0x2e1c43549399c1e 0x25065cf886a9277 0x21aa1a6c34d10d5)) (q (w 0x2bc435416d82da 0x250e62a886a815f 0x21aa016c2b30059 0x15fc43542b38e1a) (w 0x144e289886a8aff 0x21aa196c32d10d5 0x31c435417982f2 0xe001886a818f)))) (q (q (q (w 0x21aa0c7c18f10d5 0x15bc4354447888e 0x1c363f2886a8adf 0x21aa19ec33d10d5) (w 0xcec43547e59aa2 0x116e2e4845a8677 0xfda1d3c685074d 0x3902435c1df1efa)) (q (w 0x1b8c39049459f66 0x94c16e49478d9a 0x32ea129c3e50726 0xccc16342dd8a16) (w 0x131426d494b854e 0x1b3c65144db8a0a 0xf4c6f6876a929b 0xe3c57c87208ed7))) (q (q (w 0x13ec6c486750c36 0x1b4c27c86c50d82 0x13443a2472187a6 0x141c3b041b38366) (w 0x8a45f14761898a 0x142c26e4953840e 0x31422aec55d098a 0x1c5a4aac54f0abe)) (q (w 0x1c5e36786e90b1a 0x1cc457d86c3058d 0x3cec3ed49579b6a 0x2566072811f0e7e) (w 0x45a4adc0030065 0x19f463c495f8012 0x13ce2c484f292c3 0x42aa1a0c7270681))))) (q (q (q (q (w 0x10e42a4496382ea 0x4ba18dc5890636 0x152603b850f021e 0x9fe395827f06f1) (w 0x91653782450d3d 0x7b24b4c3490585 0xa8408241ed854e 0x2cfc16782d5006e)) (q (w 0x1e7c09c87690352 0x1da637484208273 0x9a20acc25d02b1 0x15a474842698096) (w 0xe8431d85e50d8a 0x2e8c44b43a18c3a 0x9f613e805a912f 0x19541e18a9b09dd))) (q (q (w 0x1ca46ca43c38ae6 0x15ce018874889df 0x64e1a28193058d 0xd9205fc257017d) (w 0x99e133868f043e 0x28124b7c72f0b79 0x121434649718422 0x25e623b868c92eb)) (q (w 0x1c6038810f0259 0x404a4bfc0e90fd9 0x2616329883d1e46 0x26261c2847d07e1) (w 0x13c23c0c78106cd 0x1c1c3cd86a90f9a 0x8e480944f1975a 0x44c2814239984a)))) (q (q (q (w 0x24a24c6c6d7099a 0x31c24c8ca11006a 0x1d5c25e803101d6 0xe143a0898916ee) (w 0x39c5034993890a 0x14b24cac4d9084a 0x10c034452d8ca6 0x1cf43ed874f2006)) (q (w 0x3a43a7c0e309c6 0xfc401886311796 0xc43a74631890a 0x2f2c5bb854707e2) (w 0x34b437e474f890a 0x1dd24cbc6d90d52 0xaec1ba4775843e 0x26963548750933b))) (q (q (w 0x26a62ed85d91862 0x1f3435488390ead 0x30c43d0836f0baa 0x138c40c48398a8e) (w 0xfc42ea83bb0c6e 0x20e43a884750d52 0xf2c69445d58a8e 0x1f3468580010026)) (q (w 0x12ec20c87a10f1a 0x34a2000c6af1ad6 0x1bfa25dc3f90896 0x267a31bc72f0692) (w 0x8ac43a478d8abe 0x142c0b48ac69033 0x5a417b48398e66 0x1ccc41c83b705ef)))))) (q (q (q (q (q (w 0x1fea4cfc1b71073 0x2b5241cc99f1072 0x83c399855b02d2 0x83c1cc81b6841f) (w 0x83c439499f909e 0xe24107c99f01d2 0x6419843899d7a 0x191c0b48ec6933f)) (q (w 0xe24399855f0dfe 0x1b9437d455f8686 0xd0c2af84210a9e 0x2492107c20f0e66) (w 0x153e107816f2022 0x1e522afc83f10a1 0x1e8a3cac20f02d2 0x5a449741b38366))) (q (q (w 0x36d437f84210c8e 0x83c2b188a30dca 0x16ba428c7950e66 0x1a9408b862907b2) (w 0xa2c3398009000e 0x193c0cd85310936 0x8bc2c3841b0e66 0x1274050814a8337)) (q (w 0x66c0cb81690b7a 0xb2c44f816d045e 0x36d437f854f1072 0x228c37386c10d6e) (w 0x1e54399820f0ac6 0x7bc42885870836 0x4a4281416d86c6 0x2e1437d412989f2)))) (q (q (q (w 0x1d1419b419b8df2 0xa2e0e8877e841f 0xd36152834d0585 0x21a2180c50b0601) (w 0x442b943638146 0x3c2220dc3f907e2 0xfe41f880110062 0x126e27b90ba8023)) (q (w 0x1ab416780351ed9 0x26c201ac3130e0e 0x14342dd42fd85fa 0x13de01b8b9a893b) (w 0x14c60b682a31159 0xcf22a7c4890be5 0x7f4434433d8d36 0x4dc6da888483fb))) (q (q (w 0x404443b816f0a1a 0x5bc2c5457390ea 0x2e22c5c50d2022 0x36d416445af8e62) (w 0x16f66da82c28b77 0x21d42b9858b10ed 0xcb619688968ae7 0x36d460a84431859)) (q (w 0x10fc21d84088887 0x162e36382c28877 0x21ea07bc0f710d1 0x14346a045f39f26) (w 0x40442b9887702de 0x404419d457390ea 0x36d4159433b8a1e 0x18a66fa800c8567))))) (q (q (q (q (w 0x1c3234dc2a90589 0x298c41443398672 0x22a424288b48d4b 0x1a940b5812d0222) (w 0x41fc11688128dcf 0x24ec0b08939084e 0x282116cdb52022 0x150c37e814b0c8e)) (q (w 0x104281856d0b42 0x1a94006810f025a 0x15fc3648197032a 0x109c49b80b90b5e) (w 0x40440b0893912d2 0x15cc43a822d1b6a 0x404415485bc8143 0xddc5b7820c8173))) (q (q (w 0x2e2444283390046 0x109c03882a7001a 0x4044050816b12d2 0xcec05c8db510ea) (w 0x1a942d4402390ea 0x8b64c58cd68143 0x188c17e881b031a 0x40443c7850f0116)) (q (w 0xbf60c682b28553 0xbf40b089d90259 0xbf643a80232022 0x21e219cd0110fc1) (w 0x5cc438887306ea 0x404400688950566 0x1d42cb81e30552 0x15cc01182fd00fe)))) (q (q (q (w 0x1cc419c41e390ea 0x3a2a0f1c1e30a86 0x40442af800d021e 0x98a154c0b91b6a) (w 0x367a159c5432022 0xbf6808855f08be 0xbf2159c1610565 0x28205cc0b91b6a)) (q (w 0x2e4159814d02d6 0x21d401181e30552 0x1b0c16140238ae6 0x83458683788143) (w 0x87443940b9921a 0x8e011901100d6 0x4de6a08585026d 0x78e396848d1245))) (q (q (w 0x2aa03ac07510d1 0xa2410280c508ca 0x2ae03d816b040e 0x5ae2b084a51eb5) (w 0x21a20fcc1f910d1 0x88c54a420593c2 0xa261798fba8447 0xe2c26a899d1021)) (q (w 0x266c21042a993fa 0x372c31c8c508567 0x3ecc1b342fd898a 0x1434194433984b2) (w 0x25600b80948653 0xd1404e80d50f81 0x393c43b40d58412 0x21da1bbc1110677))))))) (q (q (q (q (q (q (w 0x1b440bc445f9c9a 0x158c321863688cb 0x49464b889c891b 0x246442744d590d2) (w 0x3f040b9889c8abf 0x15fe4d084208ae7 0xc4439785830b0e 0x21f413584d48623)) (q (w 0xd2411588750622 0x21a419d855f0492 0xd7c48c888305da 0x21a4135857289ab) (w 0x3644438888305da 0xd242b1811d06be 0x2a8c061455f82ce 0x11c020826905da))) (q (q (w 0x140c2da8883001a 0x24242658635027a 0xd7c15285831386 0x29945d18d430dae) (w 0x11e1a4856302ce 0x11c210809f088d 0x11e34281670abe 0x13540238b591075)) (q (w 0x22445d1837e808f 0x13944ad813d90d2 0x15bc0cf83728abf 0xd34448887f1746) (w 0x21a44a18ba4869b 0xa942af887b069a 0xbb4387434d89aa 0x20640238877069a)))) (q (q (q (w 0xd3675d8872808f 0xcc0cb8349058d 0x2bc0a4455f8456 0xd242b189091236) (w 0x342af88770e5e 0x21d415281150226 0x326a0a4c8690456 0x1234484891b015e)) (q (w 0x1cbc1a48563120a 0x265425b87f2815f 0x24c420c847d10e2 0x21cc2b685710aee) (w 0x15ac2b485a50b52 0x123611588750a86 0x108c438856d0fe5 0x32f420c8c090b4a))) (q (q (w 0x3844988bcd1736 0x394a070c87501ce 0x11cc12b86a10ce6 0x34fc4388fe71f82) (w 0x16c41d08383164a 0x1b647eb80e110e6 0x3b3424686fd0d82 0x155c44e887f02e6)) (q (w 0x1734434834911c6 0x21d405788770c76 0x31c43d811d0456 0x2bc43b803312b6) (w 0xd7c15282cb0292 0x8ac43a86d709aa 0x11e023887d10d2 0x61c2e58a0f0419))))) (q (q (q (q (w 0xdfc44088530146 0x3408984cd111a 0x11c17689871122 0xa9411588750dae) (w 0x140c16d860e808f 0x1b5c2c3866b07b2 0x2be397878c8147 0x98a070c6e30b21)) (q (w 0x21a44cc884102be 0xf9c317906912ee 0x1a140118349114e 0x398427041498b2e) (w 0xb6e311886884c7 0x1a5a1bfc023109d 0x1b3441243a18d9e 0xf3628783cc891b))) (q (q (w 0x1c821f1c6cf07c5 0x1ec014455f8b1e 0x1ee286831a8053 0x18da13fc35504fd) (w 0x1b8c36f431b8ac6 0x10ce26684328ae7 0x1daa2b3c50f0acd 0x1c05545858a1e)) (q (w 0x3be0ff80ee8157 0x91211cc23b0471 0x3a4260423b8e46 0x10062e28400848b) (w 0x21a2141c28310d1 0xa1c4344285850a 0x6260c48868850f 0x21a20c3c18710d1)))) (q (q (q (w 0xa34434427784ee 0xa3e1478868851b 0x21a2260c61f10d1 0x188443445918c2a) (w 0x16f630c88688b6b 0x21a230ac61b10d1 0x20fc43442f185e2 0xa4614888688c33)) (q (w 0x21a213dc27b10d1 0x214434427984f2 0x2260448868810b 0x21a2045c08b10d1) (w 0x1e4434407f80fe 0x6360c6886880f3 0x21a217ac2f510d1 0x6e443442ed85da))) (q (q (w 0x6ee0dd88688373 0x21a20dec1bd10d1 0x70443441c38386 0x62e0c588688383) (w 0x21a20c8c19110d1 0x7a443440838106 0x7960f2886883d3 0x21a20dfc1bf10d1)) (q (w 0x7d443442fb85f6 0x7ce0f9886883eb 0x21a20fdc1fb10d1 0x7440e541f783ee) (w 0x7360e881cc8397 0xc120ccc1d10331 0x74414a430583a2 0x186e0e8862c852b)))))) (q (q (q (q (q (w 0x23a30fc1d10c55 0x744183408f83a2 0xc0e0e88302860f 0xa2a0e8c1d105fd) (w 0x1ef41b3428b8d0a 0x5cc16342ff86d2 0x188e07b85e88c43 0x17a42f2822f0331)) (q (w 0x18ae14781fa8333 0x1032316c1c10c15 0x32206c50f0116 0x92c0e54637837e) (w 0x18b636a862c8c73 0x61425f90431059 0x61676d83bd067e 0x7e00f81e90631))) (q (q (w 0x7a617a807f0631 0xb7218cc2f10c55 0xbd47c8433f8956 0x72c2de462b8dae) (w 0x19a435f86050c1e 0x1b0c0c946479b1a 0x1b941a18c3c8327 0xde630c83788d2f)) (q (w 0x832350c65d1265 0x2042143c28704f6 0x5ec1c5837509ce 0x1b7e3918ae689cf) (w 0x1bee0e082f115e1 0xbc41f0804b0f7d 0x25e2025c62d154a 0xec060462d8caa)))) (q (q (q (w 0x13d438d403b818a 0x3946b240c18e3a 0x13d600c885a818b 0xb6272802d0991) (w 0x3fd2264c1611a4d 0x14fc0ad4655864a 0x184c2e4867d08c6 0x56e1e986d318f2)) (q (w 0x1d8a29fce611b05 0x1d8429f8d090aaa 0x263c1ac81cc8a7f 0x346fa82ad0eba) (w 0x4cc040808b00ee 0x3dac22f41cd8222 0xaca1acc111029a 0x1822159c55f1a12))) (q (q (w 0x4ca1ebc3d70386 0x644538455580fe 0x1372304c5910b92 0xa4422f467d8a66) (w 0x24c0e089c08523 0xa1a049c2f50222 0xbd431581fb0556 0x272c5b890068e1b)) (q (w 0x1c866fa815a8e1f 0x1d860d48fbd0aa5 0xb22233c4671f8d 0x1046ac4763831a) (w 0x7040f4403d807a 0x1dae17780fe8083 0x1dfe0fe890b03f1 0xb7c17280d903f5))))) (q (q (q (q (w 0xb7c0dc820c81b3 0x1e3650f83570556 0x240a3c7c4251869 0x26c055479581ee) (w 0x424156907c8137 0x1ef662b87e68157 0x1efe0e085910c19 0x8823e0c0d903f1)) (q (w 0x25cc4f242218aea 0x1b3c70947e1851e 0x220421c87188fe7 0x1b8c32080e10dee) (w 0x1c6625085ca8def 0x204e39d8f4f1c35 0x1084320823b0dfd 0x1b3c33485bd0e2e))) (q (q (w 0xffc557481b8e76 0x12546b043ff8f06 0x12562e2836f1366 0x15ac4d08cc51035) (w 0x230436f88a70532 0x24323c1c6cf0dee 0x61c0fe481b830e 0xfe0dd803f041a)) (q (w 0x24b2412c7170841 0x3d5a414c50913b2 0x7a40068ab108ce 0x4ae03a807f0256) (w 0xd0c6cd856909d5 0x6f411241e99c92 0x36d437c42258b7a 0x61c30c82c088cf)))) (q (q (q (w 0x165448680330d92 0x36d43678b570d7a 0x163428d892a89d7 0x146e35e85731cc2) (w 0x20cc495843f09c1 0x6a452944e18dc6 0x370c6fb8eb48b2b 0xc5435f82870bca)) (q (w 0x130431d89811a4a 0xc562c38b5e850f 0x89413d85c30a21 0x2a2288c5bd0cda) (w 0x3ae41ed838f049a 0x161c1ec83ab0a1a 0x5b415188aa8153 0x3bc43e2424d9176))) (q (q (w 0x1624367848d071f 0x18ec001818e8757 0x16242638e008007 0x19bc04b418f8d9e) (w 0x15842a8842118a2 0x90a04bc5891b02 0x90e334863d145a 0xca41d0807b0841)) (q (w 0x13746db8d0e80f7 0xf6e0b48f1e8653 0x131e27787690e35 0x3cc2a8c9211e29) (w 0x165416a83b50ca2 0x15862c481a9167e 0x3c5201fc03f03e9 0x1b34323860f0092))))))))) (q (q (q (q (q (q (q (q (w 0x363435f86691242 0x191435140498b12 0x1241ec8421094a 0x4541348f148093) (w 0x12fc0624269801a 0x5ac21040c59202 0x5ae0b78acb159a 0x12960c5863f1a8d)) (q (w 0x62c04e82850469 0x1c440cf8aec846b 0x1b142e182e30c56 0x44417a86cf0d8e) (w 0x19240c585e685c7 0xab42668eec8317 0x18fe03f800c8c7b 0x8bc0fe464780ea))) (q (q (w 0x191c096422f8452 0xbd4088863d0cdf 0x1be643d886d05c6 0x1a942d4834b1c51) (w 0x1b8c0af8649029a 0xd2e17a81110f1a 0x23c40af8b59108d 0x534312834b117e)) (q (w 0x3640c486368697 0x1bf43528efe81b3 0x3640fe8227050a 0x8bc36786e30c7a) (w 0xb8c17a81110f1a 0x7f412b8fc881b3 0x23b41c589b302e6 0x36446c88cd117e)))) (q (q (q (w 0x1e34171834b0316 0x4ac0a682f50222 0x36643686f910f6 0x6da113c2ad0c8d) (w 0x1f9445840d981b2 0x109c0a480f70a86 0x22ac45a84850692 0x52617d88af1152)) (q (w 0x2204117c18710a5 0x1b3c08889151116 0x4240bc42e385f6 0xd2e17d84648213) (w 0x434006818d0589 0xa9436881090696 0x364084c2fb0292 0x11743d840d98ff2))) (q (q (w 0x6fc08a856e8293 0xd14117411585da 0x6e445041bf85da 0xa940df835705c2) (w 0x1b4406c81b985da 0x11242c040d990da 0xcd42d488050842 0x21f42428d371b56)) (q (w 0x8241d084e50e02 0x1082117c871040e 0x214142809d0176 0x81c0a6845f066a) (w 0x1e34437822f0412 0xe8443682f50222 0x2ee0db887701b2 0x22240df83630335))))) (q (q (q (q (w 0x1fe405d81088337 0xbb4371819a8177 0x2ee06c886d0176 0x21cc06cc4e512fd) (w 0x38c26b841a8213 0x6fe10990208337 0x8be272811d0fd9 0x25fa170c0bb10e6)) (q (w 0x25141b5433580d6 0x9bc021854f0656 0x33ec242801502aa 0x237446f88d70786) (w 0xa6408e83351192 0x2ec1708877080a 0x18bc63b83e6802b 0x150c54284570d1a))) (q (q (w 0xf7469b85a90a4a 0xf9a021c48500d6 0x1d8c006426f8692 0x20ec1a4893900e2) (w 0x39f4021814d05f6 0x21d443e86e30e02 0x54439887100d6 0x3d0a00ac87710de)) (q (w 0x1c040214071978e 0x21c443e80150676 0x18b422e8a8485c3 0x1bf427d862f076a) (w 0x1e04017832101e6 0x150c38084e51442 0x54c69b85250ada 0xf0c0a4402f8dc6)))) (q (q (q (w 0x149401788d7077a 0x237c5b681531a6e 0xb84464885b11ba 0x21bc00a85210176) (w 0x375c68684f8802b 0x1b3c38d871d0d82 0x5600a8876805f 0xd6c36583330e31)) (q (w 0x10842c684cb123e 0x1cec17187230dee 0x125205dc6cf0dc6 0x22c452081499796) (w 0x1a144598f4f1c36 0x1b7c7a6817e85c3 0x21b417a81110f1a 0x5403588750e76))) (q (q (w 0x1c8c26080a482ff 0x5261c58148814b 0x21d20bfc33502fd 0x1ac00a817f0176) (w 0x1cec36f82e08177 0x1b7c454417f8846 0x1cec1f1842102fe 0x5419a806b10ea)) (q (w 0x10820bfc0bb0a42 0x1b3c39d83e30dee 0x5241d842e18e46 0x232c0a980a507ba) (w 0x5fc170885d11ce 0x1ac29080150d0a 0x149c82740158176 0xfc31f81fc814b)))))) (q (q (q (q (q (w 0x130425c894b04f6 0xfe07b82fb0d36 0x21dc437801510e5 0x541298818802b) (w 0x2ee17a8134802b 0x29a09ac2ed0f29 0xee01d80c3013e 0x1f1204fc2790419)) (q (w 0x3bc437f40a79cea 0x30e394873b0c86 0x108410683171385 0x1cec05780c30ce2) (w 0xc84061c3e50726 0x162439480a68293 0xa0c69e40a78d9e 0x2ac088866e82ff))) (q (q (w 0x2ae436816112e6 0x5405580d90045 0x110c27584208157 0x21dc07484e50e4e) (w 0x148400a83e3109e 0x5fc1c040ab8156 0x186439681691b6a 0x2ac396807b02ba)) (q (w 0x1fcc061407b802a 0x21cc00a80ab00f6 0x73200ac87303de 0x21b400a850f05ea) (w 0x2ae21d83e680f7 0x1ee0ae822f00f5 0x1bfc2c686430fe1 0x1c8c39d8f4f0842)))) (q (q (q (w 0x25a061c6df1982 0x1ec43940978e52 0x192411a407b83de 0x73603d887282ff) (w 0x92c12784371841 0x7dc1cf817f041a 0x22437185b501ee 0x6e636781b8845f)) (q (w 0xb5a11ac1cd10da 0x10842c6824b923e 0x1c8c47186f70b96 0x159a13dc6cf0e76) (w 0x21dc73e82fb082a 0xb5e0e680150dc6 0x14641b38d8f0f45 0x31b41ca863316ea))) (q (q (w 0x10043a385c51366 0x5fc04f822e85c3 0x21e407b894b0692 0x27e3718e7d1076) (w 0x1e2c1b38fb11f5d 0x31d420082e10a32 0x171419d884f16f2 0x73416b8015013e)) (q (w 0x27e43d8877046a 0x73404f827b10f9 0x115c5ff83e6813f 0x5fe2a18545150a) (w 0x27e0f7809f10dd 0x8be2f386c7058d 0x21cc0f78253013d 0xe840708420813f))))) (q (q (q (q (w 0x8d66da87270d7a 0xcf213dc09f00f6 0x1ec30c827b0d9e 0x1ee43981ef013e) (w 0x7f40fa8079039d 0x206c14782db04fe 0x1864395828f06f2 0x1ec0e68db50f9e)) (q (w 0x2ca00ac015013e 0xe2c1fc86310e9e 0x21c443c80eb090a 0x16a203dc87d10de) (w 0x27e5bc85a702fe 0x2ce43b859100f5 0x29fc0b9804503ed 0x38547268a05010a))) (q (q (w 0x1b8c2428f4f0086 0x9520bfc70110e2 0x114303860b07be 0x5fe0bf886e808b) (w 0x393431782791ca5 0x12147a780430d2a 0x21bc12b88710316 0x17241e4870102fe)) (q (w 0x213c00a80b310da 0x3a443b807b10fa 0x1043e0407b83de 0x8c40e0811105ea) (w 0x4b2059c5910b92 0x191c43e8e09082a 0x213c08882f50eba 0x5fe43b80150382)))) (q (q (q (w 0x1b1c4608fa306f9 0x18ac05982df1382 0x215c4a784850222 0x5fc45c88c5117e) (w 0x1ec0e082cb0d9a 0x1b2424d407b802a 0x17240c583570c06 0x7042c8860d1b92)) (q (w 0x7bc074807a82ff 0x73639283aa80f7 0x206403d81cf802a 0x10341d2862880f7) (w 0x125c0e183d30c2a 0x340c8845a84ab 0x108410684cb141e 0x172430a8a0b0316))) (q (q (w 0x62e24b81bd0386 0x1854045850f0565 0x1ec074884f07a6 0x88a03dc1ef002a) (w 0x1c5c2108a950522 0x16f4334873b0e46 0x25920c8c07b002a 0x1b343918b730476)) (q (w 0x1e0c41242238cd2 0x1a1438081070e76 0x644437423b8cd2 0x9e62de82228323) (w 0x22b449480fd0fd9 0x1ec00a806b04f2 0xf244be40fd8322 0x16246c686bf0486))))))) (q (q (q (q (q (q (w 0x3f40f783910e52 0x1ee00a807b0b7a 0x1c9c5fe83410171 0x1bec36182ab0d9a) (w 0x1ec00a886d05e2 0x2dc242874c80f7 0x12347a789348173 0x36403d40fd8e4e)) (q (w 0x1bc4006407b83de 0x162c153818703ca 0x25a449c84270ec6 0x3e2a0c8c2fb0692) (w 0x61c006820d0cee 0x109c3b1858b054e 0x1b341a489691272 0x36240c541e585f6))) (q (q (w 0x62e30a86cd0b92 0x1a3c0228473017d 0xf9c3178e970d1a 0x364c6c486511e9e) (w 0x2241a486150d9a 0x21341ab40458316 0x1d7408a8e39001a 0x21b415282ed0382)) (q (w 0x209205fc07b002a 0x90e39d87230dee 0x220410682a70581 0x6043c3806884f3) (w 0xeec22986331bde 0x11dc0098a5b1692 0x642034c38b0976 0x540f2801500f6)))) (q (q (q (w 0x54c021418180f6 0x64646788f710c2 0x2d2412f89f10ccd 0xf9c31786950d1a) (w 0x20f2c5430a8e 0x28dc1ba8f0100d2 0x792000c38b16da 0x296c5e580010692)) (q (w 0x643884850716 0x16440c884e50bde 0xf7420c40698e02 0x54c5e58cf10822) (w 0x79646988650716 0x1644380819100d2 0x381a034c87710de 0xebc2c68df112be))) (q (q (w 0x17a41e48a0d0842 0x9ee36685c901ee 0x13942f787010001 0x21bc380819103ca) (w 0x1a4165827b10ee 0x1ec05f81810a42 0x70c0fb4001802a 0x193c1148117030e)) (q (w 0xf9c2c683ff139e 0x12642518f4f0842 0x2241a486e30c2a 0xe0c31085d880d3) (w 0x1b1c2e180690816 0x2fc1658089008a 0x62c1e986150302 0x1ec1a480150002))))) (q (q (q (q (w 0x1e4041800c808b 0x21e4022883a80d3 0x540c586e31cfa 0x2c41b440798002) (w 0x54c23d8419177a 0x1e443e40838906 0x544245809e80f3 0x230437080451086)) (q (w 0x1c0403c88c5109e 0x62c03d818109ca 0x643b80150002 0x1b34022c6690485) (w 0x7bc00a800100f6 0x407e80148003 0x1c941c7400183de 0x73c00040158b12))) (q (q (w 0x6439806b10ea 0x11747f2865103cd 0x6ac2684079883a 0x1ec0ac869880f7) (w 0x21ec191826b090a 0x21f44388fed0caa 0x1f8a04fc00110ee 0x27c000886d06b2)) (q (w 0x1ac43a887d02ba 0x2c6765887a813f 0x29aa04fc001013e 0xa240ae40bf8782) (w 0x2f44758867f049e 0x1c04437886d0e4e 0x21d405886cf013e 0x2cfa04fc00100d6)))) (q (q (q (w 0x27a08bc4fb076a 0x7aa04fc1ef04a6 0x28fa0c0c72509e6 0x3d2c81681db047e) (w 0x52c2a185a10576 0x382441d8415013a 0x12147a586511bfe 0x1b8c04f85ef0e02)) (q (w 0xc94190800104d6 0x21b47f688770646 0x399443788710002 0x21b4088853910da) (w 0x57c673418b813e 0x5346738e4c82bf 0x2aa0c8c8771a6e 0xf4c2878df50dde))) (q (q (w 0x3fb4190819110e2 0x404f835f1e9e 0x163c2c684210ada 0x1c9c07040ab8316) (w 0x1084055886f17fa 0x27c0c5858f0b1a 0xc847f640ab81b2 0x2abc1ef800c81c3)) (q (w 0x10843748421155a 0x64615488788317 0x34da07ec0fd10dd 0x2ac0ae41cf8676) (w 0x27427340ab90fa 0x2ac0e6809e813b 0xda204fc06b10ea 0x20c47f640ab89aa)))))) (q (q (q (q (q (w 0x12140ac90690436 0x21ec43884a70352 0x413580ab10da 0xa847a241e5813e) (w 0x2cfc079803105a6 0x108208bc1a9022e 0x45c2c7858d073e 0x20ec2538f930026)) (q (w 0x143c1f4826b10f6 0x2ac436811d03ca 0x1b8c0008e7d04d6 0xc42264013813e) (w 0x17145cc8b330b66 0x129c7c981a902ee 0xfa4135887b10f2 0x21b4272801303ca))) (q (q (w 0x404f826b0156 0x2ac436401390ee 0x2ae04f800104d6 0x17c02b8f6d05a9) (w 0x45e307886b033e 0x45c36281290b15 0x155c210858f07b2 0x534317834900c2)) (q (w 0x3d2c02190690ca2 0x4743678701090a 0x9ba021c26b0046 0x10ec2518585087a) (w 0x157c0438d090842 0x10c43883d30a1e 0x1b8c73e80231076 0x27c00980ab0002)))) (q (q (q (w 0x27c011886f10ee 0x9ac19d83688027 0x18600080130087 0x1394019823510dd) (w 0x27c0008013109e 0x3e4a009c87700c2 0x18407e4087824a 0x8c43740138026)) (q (w 0x3f659882c680c3 0x3082043c26b010d 0x4fc33a86eb062e 0x16240a581431de2) (w 0x157c21040998132 0x7340c041178a7a 0x4fe12382948253 0x4a20a1c5890aa5))) (q (q (w 0x4c0b180130a1a 0x19d41ec85508253 0x243406041778b12 0x142c25a81168183) (w 0x21b40f1886e822f 0x734009809f0156 0x4a442740ab8026 0x9ac03385f28303)) (q (w 0x7360c080010156 0x1f8c0e6808711a1 0x21bc0c080010156 0x1cb42b0887a810f) (w 0x4c00080ab010e 0x142c0a1887a810f 0x400980ab010e 0x3bc4157818a810f))))) (q (q (q (q (w 0xb220a1c58902ee 0x3841358fc102e6 0xc144388001013e 0x405582cb0252) (w 0x262055c86f0302 0x3540a140098012 0x1c046d640098012 0x186c3aa40998b2e)) (q (w 0xe9c54c83970d26 0x20ea070c26d0912 0x36d439680e10012 0x1cb4060809910e2) (w 0x4a42c486cf0156 0x27c00980870002 0x21c0098589022e 0x7c41b4875e8013))) (q (q (w 0x4c004814d02ce 0x2400981690002 0x2643981ef10fa 0x21b2009c19d03bd) (w 0x2443a80878186 0x204c019409980d6 0x21e0438008813f 0xb9a055c2bb03b5)) (q (w 0x1c8c639873b0dee 0x32416940c18d9e 0xf6c42b40c38542 0x2d32070c0090e52) (w 0x45e39486cf0b12 0x2473d80b10181 0x244a094c0870002 0x165443d414380ae)))) (q (q (q (w 0x439c8d8d0ca2 0x59e00487230dc6 0x1cec0b3858d0afd 0x18e20b3c0090e46) (w 0x59a026c0b5009a 0x2d604383650642 0x31a4058c0b10001 0x1a1438081070d9e)) (q (w 0x19442ca41678012 0x27c1bf88c30e72 0x59c02280090002 0x116367806b0012) (w 0x191435184390501 0x13411d890d1676 0xb2c3678ecb10f6 0x1a1438081070002))) (q (q (w 0x1c5421082430012 0x24022858f0b1a 0x21c022c1290d9e 0x1ac43a8877016a) (w 0x1ac0228874809b 0x240a48364808b 0x21e0358875009a 0x16243678729098d)) (q (w 0x2d62c4849c813f 0x13bc05a80e901c1 0x242c48729013e 0x64c2198268816b) (w 0x19a408b84ef012e 0x1c6c36186c10e3a 0x229c36787290b12 0x240358875016a)))))))) (q (q (q (q (q (q (q (w 0x27c1ed804d010e 0x1ac43a85890e52 0x21ba04bc009009a 0x1c045e88087810e) (w 0x16246394097812e 0x27e004806b10ea 0x243459683550091 0x21ec3348391010e)) (q (w 0x25c1658561013e 0x1ac026872910ea 0x92a024c0090002 0x1bdc12184210e2a) (w 0x136391873b0182 0x128412186711101 0x21e00480b10d9e 0x21c2e580b10099))) (q (q (w 0x7bc1af80090d9e 0x11404c404d8132 0x201a026c877009a 0x108480f864106c2) (w 0x90c39c87170ada 0x1b3412b87230e76 0x13402480090cd2 0x1ac43a80010132)) (q (w 0x643b8099008a 0x22022c4af0a99 0x21cc40c8001014e 0x12648384fc8003) (w 0x122026cdcf0001 0x12600084c50d9e 0x17402a80df1e85 0x1b3c00084c50402)))) (q (q (q (w 0x54c69b856d010f 0x229c4548855090a 0x1c204bc8b5115e 0x17dc76f40718bfe) (w 0x1a343d88bdd08ba 0x97c1f3862f0c5a 0xd9c3c083690642 0x34dc2d485430a4a)) (q (w 0x266242800109a6 0x1d1412f86610f45 0x2f1c5108bc30f02 0x264100805500ba) (w 0x426286cf090a 0x28d44a6409982a6 0x31f204fc3b507de 0x13442740a780c6))) (q (q (w 0x1604209854a809b 0x2f1c23787f71002 0x149400084d30e02 0x80443681531a6e) (w 0x2db42428d370ada 0x426286cf09ca 0x21c443e804d02a6 0x13e2058c86f10ee)) (q (w 0x372c21b80b585fa 0x30628384c50d9e 0x213a058c0010162 0x45e00080e19506) (w 0x4a643281cf10b1 0x4ca08bc1170161 0x142417a8111007a 0xf63678001091e))))) (q (q (q (q (w 0x2c408b856d0252 0xf6058803d10be 0x54c4388485010d 0xf4058887d0372) (w 0x54c2b68490810f 0x21dc01e808710fa 0xf600080c110de 0x2882043c6cf0c4d)) (q (w 0x3b3a058c74518a6 0x14140c780d108d2 0x426286cf007a 0x45e3938bce81a3) (w 0x20a4094c07f13ad 0x275a0a4c50912e6 0x13140a441678c8e 0x346068884f0002))) (q (q (w 0xf60008ebb0079 0x526079892910d9 0x1b2c28180d70561 0x27ec2e5834f08d2) (w 0x1b8c35e872717f6 0xfda06bc4c50d9e 0x3cc28183b50242 0x121400084c50d9e)) (q (w 0x21b443b80d11252 0x2f42068c87110fa 0x1414396802f0092 0xf4000870101a2) (w 0xcf2017c03d1cca 0xbc30c86cf046a 0x304000402f807a 0x36e42ee402f805e)))) (q (q (q (w 0x1c201ec4c50a12 0x21b443780b702a6 0x21f40008c4f10e2 0x401e884f005e) (w 0x13f2024c877005e 0x131436785090292 0x264405c40718002 0x177a05ccbc71422)) (q (w 0x428489730252 0x140a024c049005e 0x17bc05c40c1920e 0x46278871005e) (w 0x21b4427887d005e 0x52024c8770092 0x5240e440158d9e 0x1ec2024c0010092))) (q (q (w 0x384024407980f2 0xf7c4d340d18002 0x1b3c5d185032176 0x33dc64240e18382) (w 0x313c510832107ce 0x4730802f02fe 0x33c403c88788253 0x426986cf16da)) (q (w 0xa145f1407982a6 0x5041f38dc1040e 0x150403c8845017a 0x8421084b30a46) (w 0x32141c183a9004a 0xbc0e0817f189e 0x4a400386e31cfa 0x3984262804901a2)))))) (q (q (q (q (q (w 0x1e643b886f0002 0x5041f389531b81 0x12cc4258541017a 0x940108c070842) (w 0x1c64283830752 0x4a4371817f1cc2 0x1e447888c511a6 0x3440178c4f098a)) (q (w 0x7ca012c0010092 0x2f0c093825700a2 0x208c2d4407982a6 0x21dc03c886e817b) (w 0xb640798ba30312 0xf644a3850306ae 0x1b3c06880250cea 0x401781c1098a))) (q (q (w 0x398464240258092 0xa0c0c481f30042 0x1b1c33a86770c06 0xbc437d80e10fde) (w 0x704262802506a6 0x860008049005e 0x8428285ed0029 0x5600084c5005e)) (q (w 0xbc010c03d109d 0x26443640258002 0x21dc4388025002a 0x21f4000802f189e) (w 0xf7c0f6402590de 0x61c161858b0386 0x16ec6da8e61114a 0x308a024c619098a)))) (q (q (q (w 0x1240c380a10cea 0xbc00085bb1b6a 0x9601280150c32 0x131428285ed0651) (w 0xbc00a813d004a 0x268c62840158002 0x141c27c85070a7e 0x40438014804b)) (q (w 0x13143678024802b 0x334459f402f8002 0x218a024c6cf1af2 0x12447d88c30d22) (w 0x1c400084c5012e 0x1244774071802a 0x35c08b4049915e 0x4262804900e2))) (q (q (w 0xed40604049802a 0x9402440719496 0x9600084c50d9e 0x213a01ec001007a) (w 0x426286cf00e2 0xf44368871002a 0x21f40128001189e 0x10c42b402590ee)) (q (w 0xf600a80011506 0x10e2428bc90bc5 0x1314367803d10e2 0x399400a8001004a) (w 0x16fc642403d804a 0x54c2f18e5f013e 0x234c4328e65118a 0x454184c50d9e))))) (q (q (q (q (w 0xf6012803d002a 0x9ac19d8067079d 0x233442f8e65117e 0x54017803d11e2) (w 0x21c00080251506 0x3d410740258002 0x3940a98c091822 0x22d42a988fa805f)) (q (w 0x24441da838314a2 0x1b3c00085090cf6 0x87201ec84f002a 0x1c608e8049860a) (w 0x540128001007a 0x1c40108000807b 0x540128001007a 0x864388001010e))) (q (q (w 0x3cc06383570bd5 0x170c2f18127013e 0x231447d851309aa 0xcc033895b0086) (w 0x131436784e5109e 0x5415280011506 0x234a01ec001010e 0x22e444c84d50fc6)) (q (w 0x9400a8021007a 0xdfc2b980328043 0x94010801509ca 0x5428380b4802b) (w 0x21dc00084c50d9e 0xcec78d401584a6 0x15b4437811d10ee 0x10843e180150b12)))) (q (q (q (w 0x54026858f0b1a 0x146c27040218002 0x13143e185650e4e 0x163421080010042) (w 0x21c2010c0150b1e 0x163421080011b96 0x5601080150b1e 0x21cc012c19b1979)) (q (w 0x12142d4887f0aee 0xf643e80151a6e 0x2632021c01510fd 0x14432383f7076a) (w 0xf601e8870809b 0x704386875d0c8d 0x1062038c2f50b7a 0x16a41ee8bcd0336))) (q (q (w 0x21bc39887e080f3 0x1e62bb8078810f 0x25e17a81110259 0x20ea04cc41510da) (w 0x13943f68099010a 0x10c4278079090e 0x2663bb8ca680f3 0xdac10889f50579)) (q (w 0x169c23a8099064a 0x20ba04cc3dd179a 0x260431788610716 0x215c39883431ca2) (w 0x16942a18099010e 0xf6021803d00f2 0x21ca03cc0c90e7d 0xf64388091007a))))))) (q (q (q (q (q (w 0x20ec4368085012d 0x5540a684e50fda 0x27e01e85970676 0x66c65e83c510f9) (w 0x3d8438540a18b3e 0xf40508042816b 0x28404f80868143 0x21b402680968143)) (q (w 0x1360a6856d0b3a 0x1a9446280850dcd 0x1342d08485010e 0x13943f6404d92a2) (w 0x27c01e80a1009a 0x21cc0748871109e 0x2eb432980b8807b 0x10640cd84d8809b))) (q (q (w 0x108c1dc805f16ea 0xebc5e583f107f2 0x179c2f280270706 0xe145d68416804f) (w 0x170c2fd81d707f2 0x25d47fb862f004e 0x2fc32981591e96 0x57a013c4850b9a)) (q (w 0x2160cc83af0ad6 0x21f401e802710f5 0x21c4021803d0c3e 0x23f47db88f8804f) (w 0x2904760408791aa 0x21e204bc8b31162 0x58418e409f9f6e 0x1cdc5bb811105e6)))) (q (q (q (w 0x3a4154838b10c6 0x542cb809f11ea 0x23ec7db88f6813f 0x2eb45c0409f813e) (w 0x198c0758ab901c6 0x234c46888cf0ca6 0x9c0438097013e 0x1c0a013c015007a)) (q (w 0x21bc2e4826b09ae 0x1b4c2a1842f038a 0x9ac4354087890a 0x19443bd805702ae) (w 0x3324793879d09c6 0x16a42d089930ae2 0x17242e685ef0eb2 0x1cdc0434097890a))) (q (q (w 0x212043c597002a 0x20ec04d85030c02 0x1b0c84382e50ada 0xbcc4ff8d4b0d82) (w 0x25c2a180870686 0x1b4c272811d0222 0x10c242828b10da 0x57401385c9007a)) (q (w 0x32f2042c87110fa 0xdd40cd86a90ea2 0x22c4520817b142a 0x5439b8190810f) (w 0x27443c40978b2e 0x77a04dc1611076 0x1947a583b51a66 0x27fa032c26d1616))))) (q (w 0x57408882f30136 0x10c2428087012e 0x9c042861b00ca 0x87c4d44027807a) (w 0x32642ed8bcb1022 0x23dc0bd838b06ea 0x214021803d004e 0x2790e2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089172),(1,72846562322417915956723764),(2,220453289377796),(4,17114726612),(8,2951807851953211506706),(9,26391030841349),(10,2089175),(12,1744983),(15,64986515060305552884154408),(16,17114521673),(17,12953264180),(18,29319882602902421489918005),(19,594276206442107078780062711861),(20,882795697186939013),(22,83569729527861),(23,29319144643053734987112473),(25,8412152194057900466201),(26,4685968420921296486404),(29,65894131807253458274287751),(30,7933054824773782511656),(31,1085493414545752104),(32,69823399006939383589814312),(33,1761406),(34,72846340961481333920702609),(35,100609676443673),(36,7859177766594483224617),(37,38552297673994586739378987887391768616),(38,2576145823431785255815565338279961),(39,64987179143083960426365063),(41,34155881083305463906639880),(45,224853684854790),(48,10268180532),(52,110510717607976),(53,712789),(54,11878801468),(55,628947897750361596845895303334),(56,8892371093251708624936),(58,84121834545192),(60,218254601666564),(61,463910897015136263),(62,110510717673609),(63,84121834528808),(65,240187571588616422325120868369),(68,110510650499112),(69,110511187370024),(70,12684894273),(71,7379346223155702169641),(72,14227513369),(73,8523364146486898270248),(74,378322711275036678),(76,314466089897982976544123297824),(81,4888632711090813229307391123071159),(82,53882311630898),(83,2271810629665761341916591599796233),(84,633898146676437116465285030041),(85,274748717549297702),(87,132506252320956),(88,240180014621494562195693944836),(89,74357461333504272507281448),(90,572008833413980207),(91,62128917127173),(92,279805280065893258483735003161),(93,65289927183388373549121576),(94,3579046696654052360224),(97,3691298835),(98,255044061059634071797563301913),(99,125906028175412),(102,328798509677707281),(103,3505268729757827711052),(106,779210706599944244),(108,118203204689973),(109,8523364137141049639047),(110,118209782169747),(118,572010484829167641),(119,9445746394417134575761),(120,8892371100950840639688),(123,125905154768936),(126,8117414167029421744180),(127,9372053976120137269300),(128,1044961022799651021),(129,436884902009708561),(131,141295700803648),(132,118211727515701),(138,968374534258720808),(140,1085493419445919908),(141,4990042282926429514364092131991689),(149,569517405213601089508321861672),(154,125906362728488),(155,7969822192894410432658),(156,18611443501404090506708285361907638296),(159,8855301943827362865193),(161,222854899623056136559195734025),(162,1085494519158989007),(164,12215050293),(172,508963388110790697),(173,628946084029577262529404018834),(174,10201243701),(175,990904630581076113),(178,9445818439364976771217),(179,7969862735735947411496),(181,77380144799408473029222553),(182,15101075511),(184,345767763420896643920313983711795510304774),(188,9076662876560906436660),(190,218256615088134),(194,20937612818534210665140840690178269188),(195,95118829191208),(198,90718635196456),(202,125905692565556),(203,125905155432500),(205,15089855533794372165685),(216,495452588758982663),(217,1480759518735630159382039777918980),(219,1753300),(221,96218475716648),(222,127005338427432),(223,62127776178221),(224,127005875298344),(225,127004801294376),(227,56630687965263),(229,819750800901324841),(232,864792845494951977),(233,15435874391),(236,1463717709329129476),(244,1153054010053820609),(250,8560118009300832780328),(252,8560118003803140194344),(253,8560118009300832550952),(254,8560118009300698333224),(255,1153045214363582679),(256,4990022472863264430258459691393032),(257,118478530806414892184436742),(258,72845197092194933309243432),(266,279807697290302658488111005712),(268,88255274414892394825711620),(270,14295695412),(272,4685936918815997894663),(273,1148550411701772471),(274,9076883578784056729640),(275,824257148368265256),(277,87),(278,4706083593995028985776418560475268),(279,8707908163811157508148),(280,8560329705974398378119),(281,20937612838337926415639070233078210578),(283,9076816011044274528403),(284,69825900978223),(286,30239925592079),(288,4685968420920961056782),(290,387356300889464838),(292,79169199546393),(294,123709285892160),(298,8523427204579470811176),(300,35737282355232),(305,117112082907332),(306,454903699236659205),(307,62129789476909),(315,106114751782952),(316,828758000491855924),(318,15089828494601804316697),(320,132505916678317),(323,633898146344368698791768424488),(326,106114751537192),(327,132504104607784),(329,9445818456958974992544),(334,3800421132488487018521),(337,15101075639),(338,12282388532),(346,9076811512392852299977),(351,103916265316404),(354,101167016476724),(355,103366039732276),(356,103366442385460),(358,4685981960860659458085),(365,132506789158952),(366,70126220946838673564442760),(372,990895282383364229),(373,106115288719412),(374,101717106917416),(375,101717107744820),(376,106115288719400),(378,101717107744808),(379,9445746393866841956545),(380,119860794826897),(381,101715093651496),(383,292764214496534550),(384,8302034753247283585169),(385,833265996822650921),(386,864792845495762985),(387,864792843481686057),(388,33539064520726),(390,3726571094802340061209),(392,1085491219684360337),(393,69826370789398),(394,77380144799410672119767247),(396,72846340790326953545629736),(397,132506990682164),(399,77379554481081215698436297),(406,8449577165794013380660),(407,132506520658097),(408,15101239382),(409,12685107252),(411,1819489987142688800),(412,1842007985279541280),(413,123155503390753),(415,72846340961486832418758792),(419,1085493417768132796),(420,1548340),(422,15101255764),(424,132505916678318),(430,15101075640),(438,8892344074404938121361),(439,486445391383535689),(440,9445818460256972906672),(441,69826572509222),(442,454914145604149284),(443,8265109719557211693089),(445,1085488469428912288),(447,12952436760),(452,132506252222517),(459,360328107062009881),(460,123709488111769),(462,1013432526336352460),(467,1031386441974095889),(470,302088200883787143912926838834),(475,8302003220352572399809),(479,628947897159993720095716720790),(482,69826572460111),(486,7933032307332046069895),(488,116560447070262),(491,8781695141206379520040),(494,436895898267099168),(501,572019281996005446),(505,896260311211343880),(509,68010194893611054184792209),(510,1130522268155428991),(512,463926289104052231),(513,117661972742198),(514,117661972824128),(515,574473095154568256077478568134),(520,15089819498398605377561),(522,10805780496),(524,224306412503116),(525,1842016232959148050),(526,508967237811183693),(531,12349374516),(532,572013783632502857),(538,15033172055),(544,116561655931021),(547,123705796689972),(551,7969822202789545181316),(554,132506655170724),(556,495452588557656105),(558,51132458672198),(563,1153058959399591988),(567,1787969185918369801),(572,3542202753600629358668),(587,1040457422434017446),(594,1085494519158644776),(600,138847336004556071919163742092154506379268),(602,8302034751047589240992),(605,3726625152293264719880),(608,132506789388328),(609,14351972260597132320786),(612,972895729965523097),(615,1013432526134952140),(616,328789163828887559),(621,69219305198682468769243342),(623,97926681115942210632744964),(625,218258762801158),(628,66498853138067005710278681),(630,27204004132632391682940934),(632,314470019238942623764589166636),(634,83568722870296),(635,3173159765939943784452),(640,1013428127551529110),(648,633899657944392071698568478760),(650,34155696606866874814832713),(651,1548352),(652,222656809082886),(654,572019282331312175),(655,572019281995685929),(660,2231320101671632306830276930420780),(661,8523368657784918974599),(662,2576145825246096493595024995975200),(664,123709421002838),(665,1144037465621504206),(666,7969898751338826875013),(667,70126220870269782511984775),(670,1040455223679312073),(676,968384431541919879),(682,7969822186296669413416),(683,15839486140),(684,59927746158624),(686,123709488275657),(700,216057591832582),(712,128108608659496),(721,69820151992624458739548185),(726,38387158345440414719606809),(727,1085473625417711668),(728,14430150852),(729,508963389318815791),(730,128108474212392),(731,3800358072196287201305),(732,30830781623002576042795014),(734,132506789404712),(739,213861857525859),(746,1416249783390546220719318120823874477978198060),(751,8523395679932774555780),(767,328793011515498503),(772,1040457422299242536),(778,128108608430120),(780,106115287646248),(785,8560320698773867495464),(788,8523364146484884848772),(794,9076811514592278274198),(803,84122438541352),(805,3579051198604076458009),(806,571990141984759834),(810,62126769479725),(811,1031448024223228109),(817,572019281996062765),(818,553996086185402441),(830,76775054691295452928295118),(832,360328106927661061),(835,8191327264458147291289),(840,508960088569225241),(843,17181663425),(845,101166076813364),(846,495452590437032015),(848,572013784303525958),(861,463924641380319239),(880,12684099636),(886,572017632728244265),(887,110511187443849),(889,1085491220154351821),(897,4990044759106894406187790411268144),(903,7969961796234306789479),(905,314466089934835922396606816260),(911,139653010940109),(912,628946084029577262529404018841),(926,216055242866692),(927,218254266122244),(928,436895898602676297),(929,213858904293420),(930,222652312633348),(932,224851335888900),(933,572013781216280623),(937,16107044951),(939,98531217821736868141146180),(940,572010485164662857),(941,27808430148951558582378502),(942,968375087236694163),(944,7969961783588311982121),(945,846777893941313576),(946,572024229395554336),(949,9372053975568368189492),(950,140753327587507),(951,3350807),(952,8523395679932775022742),(953,3219739),(954,55529901105197),(956,131945757810729),(959,574473698252265853157117050920),(960,4362444832),(964,3252517),(967,33853465129440271045009424),(969,3252519),(971,139652204838999),(972,139652339761278),(973,216057927548972),(974,213861052039244),(975,217707194990636),(976,216060075294796),(977,222105241501740),(978,224854020571180),(983,3350833),(984,418884249006489676),(986,123314603001751481291939888),(987,436889297707253777),(988,74357239914028594380767382),(990,14905261975772955222054),(991,1040457421293019176),(992,609136623815170812868958421032),(995,3318085),(997,3187015),(1000,3285319),(1001,3318087),(1003,222657145061452),(1004,14757823148216879308818),(1005,217709342736460),(1006,15052948535398095282194),(1007,1085497268072390852),(1011,1819489987478298665),(1012,3318097),(1013,1008912425845964852),(1014,387356300889464856),(1018,14631419981),(1021,1753301),(1023,15034138720),(1029,247606143699950350403966803974),(1030,8892375605650314944687),(1031,314470925711986937148620578848),(1032,454900949786730537),(1035,8892375605649576943782),(1036,214),(1038,192965498683396),(1039,70126220933327874010046517),(1040,56826302378620841930293300),(1043,8892362091551219982469),(1050,17181614132),(1051,572019281391910959),(1054,572024230469304367),(1060,8523364153085175996551),(1088,12685000756),(1091,1153022671556288564),(1095,1031425481684066356),(1097,6936714392293739864089),(1101,77378373745326066140307508),(1154,132506520920116),(1156,17181663284),(1159,8523595859),(1161,27203967239142594794635270),(1163,463922444504735766),(1164,12282175540),(1166,69827176570983),(1171,103366442246196),(1172,3691421718),(1176,224855832338438),(1180,12349235252),(1182,97314363261008),(1183,69827176570927),(1184,8560320698774203703348),(1188,977365238222078024),(1194,1013431426623283399),(1195,1085493417231024180),(1196,1967626491485306554723745220673542),(1198,495452590168531017),(1200,76775645023141755612676297),(1201,490921499461754888),(1203,8449622213886123122823),(1204,12349489204),(1205,2875675),(1206,10805780544),(1207,8892344075504718577824),(1208,270246217769164845),(1209,106115288473640),(1210,508967238280945737),(1213,132506252288153),(1216,1153054011127726268),(1217,3320765255823988736044),(1218,572019281995890735),(1220,436895898267099206),(1221,968384434159108228),(1222,999917328065290387),(1224,3691421703),(1226,2028468768536362809526698522509337),(1227,990895280369737796),(1231,1843413),(1232,140753663271100),(1234,4685918904416951935044),(1242,141303418191936),(1243,10805780576),(1244,68914675180595588157063192),(1247,8523595867),(1252,9076626847212990808115),(1253,69826572509278),(1260,118207768879236),(1261,84122774044758),(1263,100615582834820),(1265,132506252427473),(1273,33854018585810625662386222),(1275,69825297047590),(1276,4685936918815998140457),(1280,2140029502323630850052),(1282,32989040255012),(1286,1044961022799618212),(1288,3691421734),(1289,1548462),(1291,8523595835),(1296,53330676514841),(1300,8412616123095850721344),(1301,508960090381426720),(1307,454914145604223049),(1309,328801260268757017),(1313,8892402629997260054577),(1316,508960089106333704),(1317,4169401049959085973529),(1322,67627213692996),(1331,288263915149049900),(1339,3726571094801937383449),(1344,936832844864536709),(1345,999917329071923353),(1349,9445818460257845174439),(1351,118761685950660),(1353,4685981958108659130390),(1358,495452589698629654),(1360,572024230469492830),(1362,106115691372716),(1368,972895730301067411),(1372,60480052568102),(1378,67627347927110),(1379,9445746394416463552672),(1387,508946894630887441),(1390,436889300593090577),(1394,8523251547150365376687),(1405,1153058959735431356),(1407,463918595878494230),(1415,508960090381033489),(1417,8892371100950437871782),(1426,1031444175731146949),(1433,56631627399206),(1434,129757137567867),(1439,56629546901545),(1457,454896551270432809),(1462,4169401060404647960601),(1466,3136320334185749331972),(1467,508960089106317320),(1468,508960089911697440),(1472,31131979875570177766735876),(1477,1787959290313760772),(1478,8523620443),(1479,1837530776884428881),(1481,129757137567923),(1485,3173083187703512612868),(1488,4685981958111276490793),(1492,77378373745326616365891759),(1494,8523726907),(1496,30239925477401),(1499,4021840617514677665836),(1502,15089819488501457166344),(1503,15089819488502061203481),(1505,53330676416537),(1506,5838921747),(1507,3691192339),(1510,572010485097603104),(1517,288263915149074478),(1518,274751466596843564),(1519,14430150857),(1525,167681563672652),(1527,8254840870),(1529,3726625152843020312601),(1531,7674750854956036792453),(1532,77380144848943668266000506),(1536,216060074876946),(1540,328785314934104086),(1541,12953329680),(1542,17248952384),(1544,247720521641435143),(1547,120960709206217),(1557,752705931412778017678537621520),(1562,33853465129440271045066768),(1564,2751774725),(1567,69822679752751),(1569,2662705),(1573,33852284393686771224117264),(1575,1040453574143418569),(1577,1819489987679658030),(1581,454896551404675113),(1582,56631425687559),(1590,59380540940324),(1594,463924644199129120),(1596,1071983720276877513),(1602,120960709206212),(1605,55531042119757),(1619,38386863166017186210103340),(1620,50583642480708),(1621,129757137567931),(1623,74357719596934553157623974),(1626,116004651442244),(1627,999917878961684551),(1630,1837521980522930254),(1631,1153054011127464123),(1635,1824027674583752780),(1636,1783495277937418316),(1638,8560329690577946796126),(1639,436895898266763281),(1646,574473094970082798742581878982),(1649,8191327264457543311495),(1650,8523395679932774531204),(1656,436892599463739424),(1658,463924644064911433),(1661,56628540227631),(1663,2089231806845254059076751080964100),(1664,56631426162767),(1674,436900845800595473),(1682,1153058959735431388),(1684,454910296508121096),(1690,1085473625350602905),(1691,508960090515644448),(1702,38387933077173461364097068),(1705,508960090515800137),(1716,436900846203306001),(1717,454917444139032612),(1721,4021840617514677608492),(1728,77380144799411771899830473),(1735,441397847553171511),(1748,137454792908988),(1749,1819516376227160096),(1751,66498889919009148279898245),(1753,9076770979996205965462),(1754,12953559092),(1757,35736879628305),(1761,1085495068914892964),(1767,14430150809),(1768,140752254034108),(1772,122608030015634),(1778,8302007728900203028615),(1786,1040449724912705683),(1787,1085495068646285488),(1796,62128917061649),(1798,56628540219439),(1815,140753663393966),(1825,508967235126427693),(1833,129757137453228),(1834,224855832567814),(1836,123709689569481),(1840,14832804046),(1852,125908511531209),(1857,140752723869884),(1870,1736791),(1875,137454793007292),(1882,954875284611965093),(1885,15101255893),(1886,16174915777),(1891,8855504633851362640032),(1892,9445813955008950403232),(1893,56628540252201),(1894,463893304023654407),(1896,1085473625350545553),(1901,463918595274121235),(1903,33539064520742),(1912,15101305038),(1917,62127776047141),(1926,38387564173822132165812249),(1932,139652338819167),(1936,53332421533776),(1937,62127776063527),(1938,123709488275652),(1939,34156213138218936416452684),(1941,8191327264454791602311),(1949,53332622811168),(1951,30829305680793252013326340),(1957,508967237542551600),(1961,8560329651540653170743),(1968,61026586763311),(1973,7933005263191407771793),(1976,13503521126143398363185),(1979,119860794851527),(1981,990909029500002437),(1983,47832447229977),(1984,9076870067985174806567),(1988,454892702644117512),(1999,572010484828921881),(2000,9445746397715535364256),(2004,572013783363805225),(2016,328789163828871193),(2026,17531453733450004876681220),(2027,572024229798355023),(2033,436891499951816712),(2034,3726683708984293662752),(2035,360328106927792153),(2038,62126769537065),(2043,62129789599789),(2047,30829748429675369062522886),(2049,52232104517700),(2051,69826572509254),(2054,35738154770449),(2057,67627347927078),(2063,292766964819337257),(2065,53330676359185),(2071,62126769250321),(2072,319784162456428548),(2078,572024229798141991),(2082,52232909922372),(2088,432396697558696012),(2100,508966136890007593),(2102,69826572435503),(2116,74356059178275094828253334),(2117,3221561349),(2120,123705863905296),(2132,1837538473264382023),(2137,30240126918697),(2144,1639370194458222636),(2147,1085493417768157348),(2149,121508920557632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696955 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19608182bb0199 0x15dc2cd83391979 0x167419c8418810b 0xfda043c57108fa) (w 0x32d204bc3f10286 0x284c0a5409b9226 0x18443ef880d0882 0x35aa04ec6410b92)) (q (w 0x27e0bd838b134a 0x20ea050c17b06e9 0x1f7a032c03d00ca 0x115431d809d1d6a) (w 0x9404f8878813b 0xfc2012c543013a 0x167c26b819b2152 0x2162a380850132))) (q (q (w 0x340ee81730051 0x244c1f6802b0072 0x263425b84d90706 0x21c04b83b50a06) (w 0x44436b856d0ae2 0x21e078809c8053 0x68c0f08175194d 0x1f9c27184d100ae)) (q (w 0x2e3450b87d70fb6 0x1d6401485a108fa 0xf4032808501c6 0x210a014c86d0086) (w 0xee456240659a6a 0x192042cfd70cba 0x77204cc84302c2 0x66a04ec0570356)))) (q (q (q (w 0x3b44437409f890e 0x9c65e809f0132 0x10c042802910da 0xf0404d8502813f) (w 0x8e413a409b876a 0x138c03d809d0422 0x331c66484870f5a 0x15c404d8989012e)) (q (w 0x26e07180850ada 0x55c3be8b8d0f41 0x16842d2848708fa 0xf4042809f0136) (w 0x1b5c02180270d0a 0xa44368111023a 0x25b4012887a8137 0x5d461540258b32))) (q (q (w 0xe456e81dd03be 0x135c72a805707ea 0x1a1465e87af004a 0x21c76888c2804b) (w 0x17543ba881080af 0x2b72043c5450716 0x26e402b806509ae 0x11d42d3814d010e)) (q (w 0x139401e80250aee 0x21b402180270d0a 0x9604d8029023a 0xae412d8d4d0759) (w 0x55c0ee81df02ea 0x244c1f6877b0072 0x12dc3a084d90f3a 0x16a404b83b50a06))))) (q (q (q (q (w 0x15c42b680a10eb2 0x26e402b80988073 0x25b401c848700af 0x1b5c02180270d0a) (w 0xa44368111023a 0x9405080e30136 0x53402b4039807a 0xe42d085a5090e)) (q (w 0xa404d80250142 0x9c342803d023a 0x364438815d10da 0x196c12e8f4a804b) (w 0x19cc0808420804f 0xa6353869f0d7e 0xe61e585790f99 0x108202bc5910bcd))) (q (q (w 0x1cbc37981ff062a 0x349431d802880cb 0x9dc1788ba88053 0xa63728028810f) (w 0x136a04bc0e50735 0x1a0204cc5830b0e 0x1cd40b5409b871a 0x3c8c120409d8a1a)) (q (w 0x16cc294409f847a 0x2fe62581de8143 0x30628585010f71 0x14142ad809900c9) (w 0x3264aa84068133 0x2a2066c6470265 0x14346f240a98cd6 0x69411c81de81a3)))) (q (q (q (w 0x38607488d881af 0x12a071c0e91155 0x1bc30382070cf2 0x17242c886d50382) (w 0x15e2e480568097 0x17240e085910c0d 0x15a40438e2e80df 0x6fc53340878686)) (q (w 0xb9411387c081d7 0xbd436a85bd0382 0x406146883a81eb 0x17f2014c0291a49) (w 0x2e443e4117847e 0x3d8404f40b990ee 0x2e4427409f8532 0x4a67cf88e08173))) (q (q (w 0x33fa096c9911ffd 0x121402686531fee 0x37c50280170e96 0x3aa09ec87d0532) (w 0xa643a58485009a 0x2e2c7f18cc8809b 0x4f4026887c81d7 0x4f601e8874809b)) (q (w 0x5067b08e0d1e95 0x2c2026c04d10fd 0x54c07280df0bfe 0x13614c804d19f6) (w 0x37c67f821b0599 0x2c614c8a05002e 0xa643a5817d0f3d 0x50e3298bad0362)))))) (q (q (q (q (q (w 0x2c40a182131c85 0x23cc329874b175a 0x2e414c804d11e2 0x1e7c03c82d0809b) (w 0x5047fb81b1175a 0x219c24280b70ca6 0x2e4026886510be 0x9c43da404d8532)) (q (w 0x11bc7f18b7702a2 0x2e341e287d701be 0x1e8c3d287430f4e 0x9c434a40798f3e) (w 0x1d5c5cd85d30f6e 0x1cf43e687a9090a 0x37c15e80171016 0x1ad479084c28163))) (q (q (w 0x2e60c187850b8e 0x1ad41388f2117d5 0xe1c2e985d10d2a 0x2ddc1fb80370f6e) (w 0x37c05c80b100aa 0xa6c07482bd002e 0x2c624280790dba 0x2e632c85770e09)) (q (w 0x1b7405c802d0161 0x107420c40b180f2 0xaf400b87491016 0x174c6b9401781be) (w 0xaf400b805516ee 0x25d42b885770d5a 0x2c432d8837107a 0x117451540b1890a)))) (q (q (q (w 0x2e341fb8419024a 0x1cf43a487cd0796 0x1b5403740b9890a 0x5062b484e880df) (w 0x239c456804b11c9 0x50401e404b917a 0x175a025c3e90096 0xdc093804b0c66)) (q (w 0xb405c805507ee 0x37c15e86b101ca 0x2c47fb86591df6 0x6c5bb40b1890a) (w 0x1eac138401b80ba 0x10c4031846f0d2a 0x121451580bd1fc6 0x9c42e7869480bb))) (q (q (w 0x1f5c06787ad0d6a 0x5440258b77070e 0x285c5c6805d024a 0x6fc0168a670dba) (w 0xadc06f80e9090a 0x12e32c865b0162 0x331c3e5842d0ead 0x20dc3d987bb0aee)) (q (w 0x6fc0168a67064e 0x12c4ba8bad090a 0x12e026887d0162 0x15dc3e9842b0ead) (w 0x3c3469b8dab101e 0x1360a9848516da 0x17668a856d0401 0x21fc025804d10f9))))) (q (q (q (q (w 0xf0402a83f68097 0x3f5c2b88016809b 0x1e436e829b1542 0x1343298ff7130a) (w 0x2eb45334017890a 0x194c4c28ff7002e 0x203a00bc87d090a 0x2db469b89750862)) (q (w 0x5c43e81530ca6 0x213c43b804b10fe 0x30240758d36802f 0x15dc3d8404b80ce) (w 0x28ac7f180e90ae2 0x50202ac0671a6e 0x21ca02ac055090a 0xfa402a8079804a))) (q (q (w 0x21fc00b802d10ea 0x16944df854a80ab 0x16c5c587fd1992 0x30242ff8fe301d2) (w 0xe2058c0e500ce 0x15443e4039806e 0x3a436d87b080ab 0x292c1dc8aa11aa6)) (q (w 0x2ddc3298975085a 0x2eb44c140b980ce 0x3fdc21680b90ae2 0x5645bb865312ea) (w 0x292c1dc8067090a 0x21f400b805510fe 0x3f9c2258038802f 0x15a464283831476)))) (q (q (q (w 0x19c09380e911b2 0x21da01cc7ff086a 0x1f5200bc84f002e 0x1fea02ac7570836) (w 0x2600b8009002a 0x1ccc15180ef1081 0xe0c56b40178a0a 0x145200bcf25002e)) (q (w 0x24fc04f80b50db6 0x2d629888bc813f 0x2405cc3310121 0x33e14c8bb08013) (w 0x2382075cebb0121 0x932077c0e91d76 0x2205ac0b51d76 0x76426f40098456))) (q (q (w 0xa8c45a41218242 0x24427414182da 0x32c2978c008013 0xc8c3268a170f22) (w 0x264404f8fff036a 0x27e14c82cf0caa 0x15f423f841b1011 0x32e801904508f2)) (q (w 0x1760a8848700b9 0xd0c7178e830449 0x1cc443a86d30ad2 0x21da0a1c00910f6) (w 0x50e0a1886f0b5a 0x55646c803d11ad 0x21b41f4814301d2 0x239a048c091133e))))))) (q (q (q (q (q (q (w 0x21d2010c8fd0042 0x9447541438086 0x55e00088e111e6 0x36a048c0910285) (w 0x7d400f82310d8e 0x16f414782f10632 0xfd200fc86f0382 0x26fa06dc12709ee)) (q (w 0x36c23787db1992 0xe0c678805508fa 0x54c07280df04c6 0x131400f88770596) (w 0x21ec2de81c1102e 0x21da00fc0910012 0x21d41f4801f007a 0x23aa00fc87501d6))) (q (q (w 0x842de80430446 0x23f400a88e68043 0x24400f802080ab 0x10ac1f9401f8012) (w 0x2e2c2b68cc90a06 0x1edc68a85a901e6 0x860318151090e 0x24639780f1050d)) (q (w 0x36a00fc02d003d 0x3ae3e380df0736 0x28ec0cf83b51625 0x1f7c0b9838303ba) (w 0x566033863b08aa 0x1cc441d834302c9 0x47c1848bda82bb 0x230462d81659f12)))) (q (q (q (w 0x2c4017802102ba 0x39485984c500ce 0x5945b1402190da 0x42cc058802f11b6) (w 0x8407180250532 0x2802010c06707d2 0x39408f83090426 0x316c7c481a701be)) (q (w 0x23b44578a77061a 0x2418180210072 0x32ba010c01f00ce 0x3a0c54584210cda) (w 0x1a5c75e834306a2 0x1b4c46085690e62 0x19c07284b0804b 0x2c60bd80df14ee))) (q (q (w 0x38e1bd82811549 0x2c40a6886f0ad2 0xb2c0048159004a 0x3f8c05880ea804b) (w 0x940a9833701ca 0x1e4165806709a6 0x27245b140eb87d2 0xc1c45f836106ee)) (q (w 0x3e240cf856901c6 0x384476814d14ee 0x56401080eb0072 0x7c03380090da6) (w 0x8605c887510f6 0xbc463810703d1 0x92017c3e90d0a 0xbc45b80b102a6))))) (q (q (q (q (w 0x540ac88f311f2 0x840ab80550012 0x7e43a83e9003e 0x7c40c801501dd) (w 0x17200fc02d0042 0xa4341402180c6 0x1a7c35384631cc2 0x1692012c4c10c76)) (q (w 0x1cfc20c8cc9014a 0x31d47f280df00b6 0xa642e286bb01ca 0xf40128879019e) (w 0x21d443b8731051e 0x17bc00483e910de 0x21a012c701003e 0xfa409e886d0e62))) (q (q (w 0x21dc012886f0012 0x941c48008804b 0x14142ad8064804b 0x50c012886e8053) (w 0xb611c8bc2804b 0x11bc1e0840109bd 0xbe3cf87c70e8a 0x3a4510832318a6)) (q (w 0xb40a980df01ca 0x137a016c1530f02 0xe63e387450782 0x1b74187852f0275) (w 0x1dcc3cd829b142e 0x1561b282730f52 0x137c1c386a10925 0x1d141e0804d07ea)))) (q (q (q (w 0x152026c7c70fd2 0xd9c0a783650472 0xbc3d1405581be 0xbc11c8368805f) (w 0x6bc40e857c805f 0x1aa436d901319ea 0x314c32f870b0e0e 0xbc0a78125009a)) (q (w 0x39407480550646 0xba016c02d01be 0xd3419d402f8646 0x3a4016878110ea) (w 0x24342801f004a 0x6412640258286 0x19744ac402d886a 0x15d4110895d122e))) (q (q (w 0xb4026c4291db6 0xbc1b3402d80d6 0x1acc0908afe805f 0xdac10882bd18da) (w 0x3b6c01783250ab2 0xbe1de806b01ca 0xfd41fb857b0f1d 0x53c08f8125122e)) (q (w 0x10a4016804d005e 0x8ca016c3bd0d0a 0x1abc25f8457022e 0xef448b8aff153a) (w 0x15e4101402f9db6 0x3dfc01780fb0242 0xef4342802d01ca 0x7c004802500d6)))))) (q (q (q (q (q (w 0x25c6218274804b 0x36c243807b0802 0x30247f180bd1736 0x214765806701ae) (w 0x1365c080be805b 0x17d438287d90d69 0x1ea413a81df0bee 0x3a41e08579000a)) (q (w 0x35c02686dd0536 0x1603380e501be 0x141cb859d142d 0x3a40168151009a) (w 0x19c06b80df01ca 0x1e8c53b8038800b 0x39407480671702 0x2d443b402d81be))) (q (q (w 0x16342800501d2 0x1f24356903d09bd 0x31b4109805b057a 0x258c7e08ecd03ba) (w 0x394074800502ea 0x25ac09d400580ce 0xc3c32e852f0afa 0x285c36e8bad1442)) (q (w 0x3f0201cc3230536 0xe4016817504c2 0x37c03380d7000a 0x9400f80090286) (w 0x1cbc7d0824c800b 0x9f421a814d029e 0x10a42ba8419186a 0x15b4239806b0d0a)))) (q (q (q (w 0x71c14e8425018a 0x482016c3bd072e 0xb401780e5030a 0x1ac1cb81c7084a) (w 0x9400283bd053a 0x213c0048685003e 0xc944b88364800b 0x44c15690888013)) (q (w 0x1ccc17b401f8dae 0x22a445788ad076e 0x28444c88f3e804b 0xbe0968a10805b) (w 0x35a201cce5905b9 0x1366298983198e 0x156474801511fd 0x333202dc3710841))) (q (q (w 0x284440f819f0ada 0x16002887080bb 0x140748bdf10e5 0x2322002c22b10ea) (w 0x1e62031c8cb00d6 0x1aa434e40658002 0x1ee38384f10e16 0x2fdc00680730075)) (q (w 0x22e415188a88077 0x22b42ae88aa80e7 0x22f42ae88ba810b 0x21fa042c0850546) (w 0xbe401d40878002 0x16002884e8077 0x284c18a80af0841 0x25e39781ff0ac6))))) (q (q (q (q (w 0xad2052c06b09e9 0x1b4c4b0815b099a 0x209c1f040b18a16 0x23a407a89df021a) (w 0x1efc059846910ee 0x1be00286d500de 0x14ac0068657046d 0x182425284c5041a)) (q (w 0x172411281450a1a 0x24600280910da6 0x5c430386511759 0x245088991033e) (w 0x22d41cc88c50167 0x1724002809100aa 0x59a02ac6d3002a 0x2464b981310216))) (q (q (w 0x2d62de808b067d 0x1cbc1c58511012d 0x143445488b11156 0x1403880b50da6) (w 0x37dc190806c80e3 0x25e210806d815e 0x17407983d90c6a 0x143475d80711252)) (q (w 0x10c00285bd0da6 0x21bc04e800480e3 0x185401c407180e2 0x1c443e40398116) (w 0x1c643b887b10ea 0x704088875d0199 0x276002850d05ea 0x21b201cc53d0071)))) (q (q (q (w 0x21d443d809d813a 0x2d404f8870816b 0x14038887b0072 0x244437403990ea) (w 0x1c6002850d02c6 0x21d402188750072 0x95402a403990ee 0xe4002859100de)) (q (w 0x27202ac87b10ea 0x1b4c2c880150166 0x244002406f8b92 0xe403780708123) (w 0x21ec43a80550d0a 0xe643b88750086 0xe403588730032 0x15609880048073))) (q (q (w 0xbd408880410265 0x1424262852b10da 0x10600c800510ea 0xaf2037c0190285) (w 0x1c6002811d012a 0x3c6428484c50ee1 0xbc11f870b0ada 0xb3c4c880710646)) (q (w 0x1449480f30012 0xa6426985ef0072 0xbe03780410e02 0x10643a85090121) (w 0x12017c02f10dd 0xbc00c81610082 0x9140aa402f800a 0x1e647a980419322)))))))) (q (q (q (q (q (q (q (w 0xe42cb80010b7a 0xb2037c02f0bde 0x15d45e280b720da 0x1e6402080390ea6) (w 0x165c000806f00c6 0xb601785ef0072 0x1e647a987ed11ad 0x1408e802d0c2a)) (q (w 0xbc00085ef0072 0x172020c043005b 0xb401e861507a6 0x1042f78039005e) (w 0x10601781b6805b 0x10401e809310d9 0x17bc01c802f005a 0x373c002402d800a))) (q (q (w 0x206201cc819005f 0x10643680390212 0x4ca02ec50d10ed 0x44417a850f0116) (w 0x1be40c80050082 0x1542aa812b089d 0xbd4016803d0a12 0x206400280410222)) (q (w 0xb408d8646807b 0x1402081110dae 0xf443b402d9032 0x26dc05d405580de) (w 0x140208055005a 0x174037803d1032 0x2064002806f007a 0x10242308532805b)))) (q (q (q (w 0xf4c62783a31ef6 0xb4811883a807b 0x1481184148083 0x5240028131005a) (w 0x15601681d110de 0x373c3cf84e311b1 0x42cc0d3901f0646 0x22bc45f80091422)) (q (w 0x1e2004c02d000a 0x15402ec5090a1e 0x19f2004c0050012 0x13146d98a83002a) (w 0x2436b80050222 0xb4055836a80ab 0x13c30e819f0ef2 0xf34236840f0766))) (q (q (w 0x1c7c0a683bf08c2 0x1dc671854907aa 0x1b5c00a802d000e 0x132027c0050222) (w 0x20ec0818f3b064a 0x1052026c02d04b2 0x534026806f815a 0x3740068081025e)) (q (w 0x164c50b85230a76 0x543438db30ada 0x13c00281110dae 0x102026c00900aa) (w 0x1334377812f00de 0x240028111009a 0x21dc02a807910de 0x17400240098086))))) (q (q (q (q (w 0x4c2004c8770012 0x143401681d10292 0x106002800902c6 0x14341fd815f0841) (w 0x394a026c00502c6 0x1084104820b088a 0x2c0688f2b1bb2 0x52c0a3804d011e)) (q (w 0x21f2026c5631b5e 0xed44bd887b07d6 0x342b68ab11bea 0x30403b8535096a) (w 0x4440b1850d025e 0x2402086d7000a 0xb4190804c809f 0x44409786d70c6a))) (q (q (w 0x13600281630a1a 0x21f202ad00d0059 0x15441d836d1fda 0x104027804d0ac6) (w 0x1400481630a1a 0x264378043005a 0xb2020c0810c51 0xb643d886d1d96)) (q (w 0x11ac1e68c790765 0x212467283bf0e3e 0x1b4c2878007021e 0xf4084400787a6) (w 0x1c0208df5001a 0x21b400280150a1e 0xe64002402d805a 0x1322016c02d0012)))) (q (q (q (w 0xb400280090a1e 0x3640178872805b 0x36cc33e402f90da 0x1b5c28484c51506) (w 0x142cb80790222 0x21dc017802d002a 0x5bc2868130805b 0x44400482f3005a)) (q (w 0x3a7443a8005005e 0x4443b540058072 0x984009873c8013 0x34c08281390ece) (w 0xb3c16a83c1053e 0x19740d48b3f0cbe 0x373c3fd40138dda 0xbe39b8834805b))) (q (q (w 0x1afc00283491b51 0x3dc31d84c11b86 0x3cc3874039800a 0x87201ec6530626) (w 0x165c01740418c32 0x3aec002802e8087 0x1361af802f802a 0x14021404f8072)) (q (w 0x5600280150082 0x21dc020c16d10dd 0x13c01c80150087 0xe60028134802b) (w 0x13e23f852308f1 0x1fec00a803910d9 0xe6016884e802b 0x15654987131741)))))) (q (q (q (q (q (w 0x12202ece7910e1 0x1be00282cb06be 0x1c600282cb0091 0x1403887311069) (w 0x11c002804880e3 0xb400a803906be 0x127c4204049800a 0x834339889b0d46)) (q (w 0x398401082c7032a 0x2bec3b686ff0d6e 0x1cc41978db5197e 0x86002863b098a) (w 0x1c4010804910dd 0x17400a8039005a 0xe0c5bb887c8043 0xe401080670b62))) (q (q (w 0xb1a010c01500ba 0x22fc4da8db50eda 0x18ec2db817300de 0x290c7e04049800a) (w 0x19cc0b985e11fce 0x394c1638383164a 0x15a41a485b10aae 0xa9400280c70c76)) (q (w 0x23bc02488af000a 0x84016809902b2 0x12600a805d0072 0x54016806f0085) (w 0x143f540158042 0xb400b8140805b 0xe40108015005e 0x563fd804900ba)))) (q (q (q (w 0x5e0028333197d 0xdfa010c005007d 0x14030402d800a 0xe6002869a805f) (w 0x6e2db801b00a9 0x2600286d70011 0x14117403f909e 0x3dc002863b0692)) (q (w 0x1dfa021c0050982 0x213a024c00d00fe 0x9e202ac00505f6 0x7f40fc88870376) (w 0x220202ec00500ea 0x1fc3b181f9037a 0x1a6c02e800d0092 0x1994793405d800a))) (q (q (w 0x12141e28653123a 0x1c607b842680c3 0x3202ac00500aa 0x17246fa8941000e) (w 0x21ea03ac0050c3a 0x50c28780778ec2 0x1e6436859700ea 0x194415f8b350e0d)) (q (w 0x1fe078800308aa 0xf1c082876f0fa9 0x19742f882a118ba 0x4c59f82cf05aa) (w 0x21ec009c1a90dda 0x5431d807f0d0a 0x32ac106407f800a 0x21b403f81428103))))) (q (q (q (q (w 0x54000805500f2 0x262c08784fe80f3 0x1ae436283a5001a 0x143c34d8119218e) (w 0x144099407f800a 0x143c0d481dd13b2 0x1fc0b9819710f6 0x165c00a800100ea)) (q (w 0x109a028c86d000a 0xa5c1674075800a 0x21ec0d4800512d2 0x19b4440808080ff) (w 0x65403f80f10006 0x14400a863b00ea 0x15403c886d000a 0x1da001c84f10ea))) (q (q (w 0x54000850f0e42 0xc02a884f0286 0x54439405190ea 0x3b7c0cf870280ef) (w 0x2f742e486d3070a 0x41a40df887b176e 0x1841358fed078a 0x21c443e8485004e)) (q (w 0x1860028b8d0b9a 0x2624184908b2061 0x41a40df8bb717ba 0x141358485004e) (w 0x1440308076804f 0x9a030c0550006 0x50a013cfed078a 0x2e34013406180c2)))) (q (q (q (w 0x19403188d711d2 0x1542e6805100c2 0xbc4368003002a 0x16647934003909e) (w 0x9e3298ba10aee 0x1f3461c80c30e79 0x11642bb8037078e 0x194c0d48ba11526)) (q (w 0x3ea47a981d2806f 0x27e40e9861100a3 0x1e5c27280150806 0xc00a80010042) (w 0x1417d80708043 0x12140df8bdc80ab 0x184c0318365142e 0x74c4fb80510342))) (q (q (w 0x543a989cb04d6 0x1e5c002857509ca 0xc010805507a2 0xc05280150002) (w 0x139401184048043 0xc4278005002a 0x409440038042 0x3b445b402180d6)) (q (w 0x8600080211156 0x2eb40d487651ee1 0xd9c3f387bd0616 0x8e415815306d2) (w 0x1dc60885190286 0x84021868502a6 0x1464368003002a 0x6d402c865304e5))))))) (q (q (q (q (q (q (w 0x1e4c39f87ad177a 0x1d946648cc7197a 0xc2c50b8bad1dbe 0x14109854717ba) (w 0x2e3c3d6827280ab 0x16a404189310a32 0x30fc10980f900aa 0x2f3417f8367178e)) (q (w 0x50c02ac15306d2 0x9ac011405980ee 0x23fa011c15306d2 0x304428c80230d22) (w 0x54000807700b2 0x84028886d02a6 0x2602010c0150006 0x842a186e1181a))) (q (q (w 0x844374023800a 0x19cc3fa841880a3 0x1d9423986a31262 0x1665e685a91822) (w 0x15b42548f7709f1 0x1c245fc81b71076 0x1b6436086b702a2 0x1439884670dca)) (q (w 0x83436c86e500b2 0xd1c00b84670a42 0x36d41978731032a 0x8c31d805112ae) (w 0x1dc08e85970086 0x5e00280150006 0x21a011c6190591 0x21b400b8043802a)))) (q (q (q (w 0x15dc5ba8994802f 0x169451585a916f2 0x1460738c11179a 0x3dc370802310dd) (w 0x2efc65e4023800a 0x12c43889610892 0x12e00a800101ce 0x258432884491e4d)) (q (w 0x3f9a02cc5cd18f2 0x167c02c887109ae 0x40db887b0096 0x15142a38027002a) (w 0x1062013c87d0b9a 0xea025cbcd0822 0x1a4c0e582570016 0x125c3288679083e))) (q (q (w 0x21c443d8c7912c2 0x1ac240864b006e 0x21f4587883b036e 0x540008023004e) (w 0xc010801700ee 0x14dc1c1875a8017 0x19e422481cb0056 0x258424b861308c6)) (q (w 0xdc438887b18f2 0x2c3c41d81b700d6 0x540008023004e 0xc010801700ee) (w 0x19447c082188057 0x17243698f270f12 0x26c2b88cc9076a 0x29243ac801b10f6))))) (q (q (q (q (w 0xac03384851aa6 0x1440a681b70016 0x5c011802710fa 0xc00a80770042) (w 0x443f80050b9a 0xb22000c86d002a 0x4dc2134003800a 0x14482400b800a)) (q (w 0x6e00282c4802f 0xb1a010c00505d5 0x141524023800a 0xae0028db4804f) (w 0x208201bc0050691 0x144494051800a 0x1860028bdc80b3 0x223a019c0050065))) (q (q (w 0x144844063800a 0x1c6002891880cb 0x249a03cc00501fd 0x1449c407f800a) (w 0x20e00281788103 0x16ba047c005088d 0x1410e4091800a 0x25600282ee8127)) (q (w 0x188a04cc00512d1 0x1407b409d800a 0x29600282fa813f 0x42055c0050c31) (w 0x140234011800a 0x2b600280d4808f 0xd2059c0050635 0x140c64035800a)))) (q (q (q (w 0x2de00282ec816b 0xcb205cc005030d 0x143b140bb800a 0x2fe0028114817b) (w 0x122002c00501f9 0x29401c85b512ce 0x443b4039813e 0x17437a80028093)) (q (w 0x27c05280570b22 0x57c26785de80af 0x1761fd850d05d2 0x30636d85250e11) (w 0x6da00bc0170091 0x10402440c3802a 0x5e00b887c818b 0x124286803d11b9))) (q (q (w 0x216c02b8015002e 0xf44314057802a 0x12400b80390a16 0x21644a4803c8073) (w 0x430426c40c789ca 0x11fc1c288150d1a 0xee40d689830e86 0x401c1b986ab0db6)) (q (w 0x194c5d68267123a 0x17340638041019b 0x15c00b80390092 0x8a01cc87b0002) (w 0x6f41678a13052e 0xd43288607033e 0x27450683af001e 0x172436980b10b22)))))) (q (q (q (q (q (w 0x5c34280150072 0x8e024809f0e02 0x142c01ac03d10f5 0x6b4066807a8073) (w 0x17341b9826710e6 0xf600b8653002a 0x11442be89311011 0x3e435486db0bf2)) (q (w 0x194c18987071396 0x139401e80c480af 0x13c4fb403d90f6 0xf640cf83f10842) (w 0x19643028607076a 0x13e36984e50ca2 0x99c1898bad1fa9 0x21c4020851d009e))) (q (q (w 0xe0c31780230002 0x179c21f83af001e 0x1c040588015013e 0x27400b86850092) (w 0x601e85c90b22 0x1c04007c0b110e1 0x5600b86850092 0xb4400682970009)) (q (w 0x4bc079810b021e 0x172002c50d0ac6 0x3fb4190850d0ac6 0xf41d390911076) (w 0x213c00080170092 0x24fa00ac03d002a 0x3a011c1a117de 0x162007c0170d0a)))) (q (q (q (w 0xc840078fc102e6 0x1243808fed06d2 0xf400a801704d6 0x606180c50002) (w 0x17c15082170365 0x77c16781db1dbe 0x21b40008042801f 0x5a456380248003)) (q (w 0x56457873307d2 0x11c42780710001 0x1ac03b40178002 0x5e00b886e804b) (w 0x5c01080630175 0x94000802710ea 0x21d46e7884e8003 0x8630b8044802f))) (q (q (w 0x1d2200bc01710e5 0x1f742fb887104ca 0x3b7c6c78bad182e 0x21ec2e280610ad2) (w 0x84c5c68c3f178e 0xbfc07c8bc306ce 0x168c000815310f2 0x21cc000803310da)) (q (w 0x21dc00b886f10ea 0x11c380803e802f 0xf605e800c804b 0x5a00dc0b50035) (w 0x20a012c875004a 0x2fc00d800d0226 0x6e36b8027016e 0x2400d803310ad))))) (q (q (q (q (w 0x5c01288bf117a 0x8b2004c0010e02 0x143c05280bd00fe 0x5e16d80010116) (w 0x5cc5c9862f0bb5 0x14403a80990a86 0x5c438838b004b 0x29443c84d3006e)) (q (w 0x2eb200bc84f0002 0x33c412c806113e6 0xfe1b3878107ba 0x166c021c9970e11) (w 0x167400840458a86 0x11451b84bd121e 0x21e41c58037007e 0x21ec01088710002))) (q (q (w 0x5c81180131076 0x213c43e886d171a 0xdc01240118012 0x322c3e887568027) (w 0x115c2be90511006 0x3044cb87090e0e 0x21da00bc38b0a86 0x1c01a40118022)) (q (w 0x4a003c7010a1e 0x3400388710716 0x21e401b80bd00fe 0x2a02003c001014a) (w 0x34056803b027e 0x15247b58df505f2 0x3c0ea83748027 0x150c009887100a6)))) (q (q (q (w 0x20ec43d80651d92 0xc84704868510f2 0x9ac1b4814d1fda 0x1c011851f0002) (w 0x4438086850e6e 0x21dc436884f0012 0xcc02a886c800f 0x17dc2dc400f8002)) (q (w 0x34a425d8edf175a 0x17fc61f80a700c2 0x2f1c1b483670f02 0x3c43b40118716) (w 0x1e4378009000e 0x15dc2a3859b0095 0x3e038884e8013 0x3a009c00110f1))) (q (q (w 0x21d44378007008e 0x3e0558204800f 0x21cc00380ab0125 0x2d400f800c8043) (w 0x3605f80ab0172 0x1c00fc0330059 0x8643b80010042 0x8e32e84ed1665)) (q (w 0x960508d010429 0x70c328893d03f5 0x1a019c61507ae 0x8c55c402d805a) (w 0x67c5c68401199e 0x244007814d1816 0x2ac040806907d2 0x2eb40a88024801f))))))))) (q (q (q (q (q (w 0x194c29685b30cc6 0xd7c2e2800f10fa 0x3e000887907d2 0x1cc475e806500b5) (w 0x122c0804023851e 0x2ac0e1803303f6 0x8c43e803d0c2a 0x1a4015800f10f6)) (q (w 0xb400380ab0102 0x24021400f8042 0xac1c580510a86 0x4055887910e2) (w 0x1c010802d001e 0x21b400680028013 0x24001c0ab0056 0x7a004c877000e))) (q (q (w 0x2400388770002 0x44403c400790ea 0x21cc00c80068013 0x3602003c00700d6) (w 0x142c25582db0192 0x3600080290e5e 0x278c2e0808d015d 0x22007cef10842)) (q (w 0x2636b8701012a 0x29404081630015 0x2e42780070a1a 0x7fc43d80a9001d) (w 0x1d8443e850d0e5e 0x2c42780070a1a 0x24436400b90ea 0xbc43a800b109e)))) (q (q (q (w 0x160c04b400b909e 0x1c16d800d0b0e 0x3e75d8006801b 0xdc00883110491) (w 0x3c006887310e2 0x36003800b0026 0x185c1e9806d19b9 0x1c255850b0aba)) (q (w 0x142c3b0887b0002 0x36ea008c007001a 0x304654401f829e 0xe2c25d8c8b186a) (w 0x7c438806717e6 0x34008800f10e6 0x4c00580070b2e 0x34023886c801b))) (q (q (w 0x1c020800d8016 0xc00d88a6801f 0x16ac65b8a3a8007 0x3cc54784dd0706) (w 0x1414149814d024e 0x1cd44398067098a 0x214039800310de 0x3c006800b000e)) (q (w 0x21bc055835c8007 0x432c4d0831e8023 0x142c0ff85970a2e 0x28c572401b800e) (w 0x19cc23888c304a2 0x18bc210836f0b0e 0x26847178dd11d06 0x145c86580b300ca))))) (q (q (q (q (w 0x11cc1da80270b2e 0x1cc5148bf31476 0x4439788a70036 0x6e00080070026) (w 0x165c28582a30029 0x3c001801b000e 0x25ba00ac00b001a 0x5a42b18697073a)) (q (w 0x2fcc239802b015e 0x4400d801500e6 0x3c00680070e5e 0x21d400580030026) (w 0x147c001c22b10fa 0x1c241c189968017 0x3603e856d0812 0x7475389db07f9))) (q (q (w 0xdc002808f1d8e 0x1a142cb8563136e 0x1c43a850d0006 0x6436884f0002) (w 0x213c000800910e9 0xf4c30a840e8003 0x142c01c84ad0112 0x40bc41d8003000e)) (q (w 0x1a1402640058006 0x15c43d40098006 0x1c2cb800910e6 0x243a007c0010006) (w 0xc8400b84d90196 0xe2c00180070b2e 0x48c79f82d48023 0x26c1f883f90062)))) (q (q (q (w 0x1c1a00ac38b178e 0x54344868b14aa 0x441b3836504be 0x2443988710716) (w 0x2f1c002800f0bde 0x21b400180010026 0xc04040800c800b 0x1c28585631076)) (q (w 0x1c1e9853d1cb2 0x1bc00888728013 0xc8443d800910e2 0x4c8178fed178e) (w 0x1418280030016 0x21b41af8001023a 0xc02380008007 0x1c020800190ea))) (q (w 0xa8c437400390da 0x8ac00080070006 0x21c00c81430003 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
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
  intro h10 h14 h15 h28 h31 h44 h52 h58 h59 h60 h62 h64 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3753,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),Z1855,Z2630⟩,⟨⟨Z182,Z4017,Z182,Z182⟩,Z1218,Z2025,(R Z2856 u117 117)⟩,⟨Z532,(R Z1443 u124 124),Z2221,Z3211⟩,⟨(R Z904 u17 17),Z1658,(R Z2408 u15 15),Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1086 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2689⟩,⟨⟨(R Z296 u69 69),Z4043,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1251 57),Z2048,Z2908⟩,⟨(R u10 Z567 10),Z1500,(R Z2275 u124 124),Z3263⟩,⟨Z941,Z1752,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3902,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1154 u31 31) u151 151),(R u101 Z1938 101),(R u126 Z2793 126)⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,(R Z1336 u122 122),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨(R u78 Z700 78),(R u126 Z1541 126),Z2325,Z3322⟩,⟨Z971,Z1775,Z2487,Z3632⟩⟩,⟨⟨⟨Z158,Z3932,Z158,Z158⟩,Z1193,(R u101 Z1986 101),(R Z2827 u53 53)⟩,⟨⟨(R u10 Z463 10),Z4123,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1389,(R (R Z2168 u74 74) u122 122),(R (R Z3129 u53 53) u62 62)⟩,⟨(R u78 Z815 78),Z1620,(R u78 Z2370 78),Z3417⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1813 u97 97),Z2583,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),Z1866,Z2643⟩,⟨⟨Z186,Z4023,Z186,Z186⟩,Z1222,Z2030,Z2869⟩,⟨Z541,(R u21 Z1452 21),Z2253,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z921,Z1725,Z2414,Z3491⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3823,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1106 85),(R u37 Z1908 37),(R Z2697 u124 124)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4053,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u121 Z1271 121),Z2053,(R u57 Z2923 57)⟩,⟨Z601,(R (R Z1525 u14 14) u62 62),(R u37 Z2284 37),Z3298⟩,⟨Z945,Z1756,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),Z1958,(R u126 Z2797 126)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4103,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R (R Z1340 u74 74) u122 122),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨(R u78 (R Z722 u74 74) 78),(R u126 (R u78 Z1545 78) 126),(R (R Z2353 u14 14) u62 62),Z3327⟩,⟨Z982,(R Z1788 u33 33),(R u121 Z2516 121),Z3641⟩⟩,⟨⟨⟨Z162,(R (R Z3963 u15 15) u79 79),Z162,Z162⟩,Z1199,(R u101 Z1996 101),Z2837⟩,⟨⟨(R u10 Z475 10),Z4129,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1393,Z2183,(R u121 Z3143 121)⟩,⟨(R u78 Z819 78),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u126 (R u78 Z2374 78) 126),Z3425⟩,⟨Z1029,Z1818,(R Z2591 u122 122),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3773,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1077 21),Z1870,Z2674⟩,⟨⟨Z191,Z4027,Z191,Z191⟩,Z1227,Z2034,(R (R Z2882 u52 52) u184 184)⟩,⟨Z548,(R u85 Z1475 85),Z2260,Z3247⟩,⟨Z925,Z1729,(R Z2430 u79 79),Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R u37 Z1913 37),Z2765⟩,⟨⟨Z372,Z4057,Z372,Z372⟩,(R Z1282 u81 81),Z2057,(R u57 Z2927 57)⟩,⟨(R Z614 u74 74),(R u126 Z1530 126),(R Z2299 u173 173),(R u126 Z3305 126)⟩,⟨Z956,(R Z1761 u97 97),Z2473,Z3560⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,(R u85 Z1169 85),(R u37 Z1969 37),Z2806⟩,⟨⟨(R u1 Z417 1),Z4107,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R Z2112 u97 97),(R u121 Z3038 121)⟩,⟨Z795,Z1584,(R u78 Z2359 78),Z3353⟩,⟨Z989,Z1798,Z2551,Z3647⟩⟩,⟨⟨⟨Z172,(R (R Z3969 u15 15) u79 79),Z172,Z172⟩,Z1203,Z2009,Z2841⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z4137,(R (R u10 Z484 10) u14 14),(R (R u10 Z484 10) u14 14)⟩,Z1425,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u126 Z3192 126)⟩,⟨Z823,Z1642,Z2385,Z3441⟩,⟨Z1035,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2606,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3813,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1082 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2680⟩,⟨⟨(R u78 Z284 78),Z4035,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u57 Z1239 57),Z2044,Z2888⟩,⟨(R Z560 u79 79),(R u85 Z1488 85),(R Z2270 u124 124),Z3259⟩,⟨(R Z930 u81 81),(R Z1735 u33 33),Z2437,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3895,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u101 Z1933 101),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R Z377 u136 136),Z4067,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u10 Z1296 10),(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1537,(R u101 Z2313 101),Z3317⟩,⟨Z967,Z1771,Z2483,Z3602⟩⟩,⟨⟨⟨Z152,Z3928,Z152,Z152⟩,Z1187,(R u37 Z1973 37),Z2814⟩,⟨⟨(R u65 Z447 65),Z4115,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1373,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨(R (R Z799 u14 14) u15 15),Z1597,Z2366,Z3390⟩,⟨Z1001,Z1808,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨Z177,(R (R Z3973 u15 15) u79 79),Z177,Z177⟩,Z1214,Z2019,Z2851⟩,⟨⟨Z520,Z4147,Z520,Z520⟩,Z1432,Z2217,(R u126 (R Z3206 u122 122) 126)⟩,⟨Z897,Z1654,Z2394,Z3449⟩,⟨Z1039,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),Z1858,Z2639⟩,⟨⟨Z183,Z4018,Z183,Z183⟩,Z1219,Z2026,(R Z2858 u117 117)⟩,⟨(R Z533 u15 15),(R Z1444 u124 124),Z2222,Z3225⟩,⟨(R Z906 u17 17),Z1712,Z2409,Z3475⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1102 u150 150),Z1905,Z2692⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4046,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1256 u17 17),Z2050,Z2909⟩,⟨Z570,Z1501,Z2276,(R u126 Z3292 126)⟩,⟨Z942,Z1753,(R (R Z2457 u44 44) u176 176),Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3903,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R u101 Z1939 101),(R u126 Z2794 126)⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,(R (R Z1337 u74 74) u122 122),(R Z2086 u33 33),(R u121 Z2941 121)⟩,⟨(R u78 (R Z718 u74 74) 78),(R u126 (R u78 Z1542 78) 126),Z2329,Z3323⟩,⟨Z972,Z1782,Z2488,Z3633⟩⟩,⟨⟨⟨Z159,Z3933,Z159,Z159⟩,Z1194,(R u101 Z1987 101),(R Z2829 u53 53)⟩,⟨⟨(R u10 Z469 10),Z4124,(R u10 Z469 10),(R u10 Z469 10)⟩,Z1390,(R (R Z2169 u74 74) u122 122),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u78 Z816 78),(R (R (R Z1627 u28 28) u31 31) u160 160),(R u126 (R u78 Z2371 78) 126),Z3420⟩,⟨Z1018,(R Z1814 u97 97),Z2586,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),Z1867,Z2644⟩,⟨⟨Z187,Z4024,Z187,Z187⟩,Z1223,Z2031,Z2875⟩,⟨Z542,(R u21 Z1456 21),Z2254,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z922,Z1726,Z2416,Z3495⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R Z2698 u124 124)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4054,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1274 121),Z2054,(R u57 Z2924 57)⟩,⟨Z609,(R (R Z1526 u14 14) u62 62),(R u37 Z2287 37),Z3299⟩,⟨Z946,Z1757,Z2465,Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R u37 Z1959 37),Z2798⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4104,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1341,(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u78 (R Z723 u74 74) 78),(R u126 (R u78 Z1546 78) 126),(R (R Z2354 u14 14) u62 62),Z3328⟩,⟨(R Z983 u81 81),(R Z1791 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3642⟩⟩,⟨⟨⟨Z163,(R (R Z3964 u15 15) u79 79),Z163,Z163⟩,Z1200,(R u101 Z1998 101),Z2838⟩,⟨⟨(R u10 Z479 10),Z4132,(R u10 Z479 10),(R u10 Z479 10)⟩,Z1421,Z2185,(R u121 Z3144 121)⟩,⟨Z820,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u126 (R u78 Z2375 78) 126),Z3427⟩,⟨Z1030,Z1819,(R Z2592 u122 122),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),(R u37 Z1873 37),Z2676⟩,⟨⟨Z247,Z4030,Z247,Z247⟩,Z1228,Z2035,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z554,(R u85 Z1481 85),Z2262,Z3251⟩,⟨Z926,Z1730,(R Z2432 u79 79),Z3501⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1112 85),(R u37 Z1914 37),Z2766⟩,⟨⟨(R Z374 u136 136),Z4058,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1288,Z2058,(R u57 Z2928 57)⟩,⟨(R Z615 u74 74),(R u78 Z1532 78),(R u101 Z2304 101),(R u126 Z3306 126)⟩,⟨(R Z957 u17 17),(R Z1763 u97 97),Z2476,Z3598⟩⟩,⟨⟨⟨Z149,Z3923,Z149,Z149⟩,(R u85 Z1170 85),(R u37 Z1970 37),Z2811⟩,⟨⟨(R u1 Z420 1),Z4110,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2117,(R u121 Z3039 121)⟩,⟨Z796,Z1586,(R u126 Z2361 126),Z3372⟩,⟨Z990,Z1799,Z2560,Z3649⟩⟩,⟨⟨⟨Z174,(R (R Z3970 u15 15) u79 79),Z174,Z174⟩,Z1205,Z2011,Z2842⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1426,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u126 Z3193 126)⟩,⟨Z883,Z1647,Z2387,Z3443⟩,⟨Z1036,(R (R Z1840 u44 44) u164 164),Z2607,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3814,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),(R u101 Z1889 101),Z2683⟩,⟨⟨Z285,Z4038,Z285,Z285⟩,(R u57 Z1242 57),Z2045,Z2889⟩,⟨(R Z564 u79 79),(R u85 Z1490 85),(R Z2272 u124 124),Z3260⟩,⟨(R Z932 u81 81),(R Z1737 u33 33),Z2439,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3897 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u126 Z2790 126)⟩,⟨⟨Z400,Z4068,Z400,Z400⟩,(R u10 Z1305 10),(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1538 78),(R u101 Z2317 101),Z3318⟩,⟨Z968,Z1772,Z2484,Z3603⟩⟩,⟨⟨⟨Z155,Z3929,Z155,Z155⟩,Z1188,(R u37 Z1974 37),Z2815⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1375,(R Z2164 u122 122),(R u57 Z3117 57)⟩,⟨(R (R Z800 u14 14) u15 15),(R Z1600 u79 79),(R u126 Z2367 126),Z3412⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1809,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨Z178,(R (R Z3974 u15 15) u79 79),Z178,Z178⟩,Z1215,Z2020,Z2852⟩,⟨⟨Z521,Z4150,Z521,Z521⟩,Z1434,Z2218,(R u126 (R Z3207 u122 122) 126)⟩,⟨Z898,Z1655,Z2399,Z3469⟩,⟨Z1040,Z1845,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3755,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1859,Z2641⟩,⟨⟨Z184,Z4019,Z184,Z184⟩,Z1220,Z2028,Z2859⟩,⟨(R Z534 u15 15),(R Z1445 u124 124),Z2250,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z908 u17 17),Z1723,Z2411,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R Z2694 u124 124)⟩,⟨⟨Z332,Z4049,Z332,Z332⟩,(R u121 Z1265 121),Z2051,Z2910⟩,⟨(R u10 Z576 10),Z1511,(R u37 Z2278 37),(R u126 Z3293 126)⟩,⟨Z943,Z1754,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z2795⟩,⟨⟨Z405,Z4075,Z405,Z405⟩,(R (R Z1338 u74 74) u122 122),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨(R u78 (R Z719 u74 74) 78),(R u78 Z1543 78),Z2330,Z3325⟩,⟨Z980,Z1785,(R u57 Z2490 57),Z3635⟩⟩,⟨⟨⟨Z160,Z3936,Z160,Z160⟩,Z1195,(R u101 Z1988 101),(R Z2830 u53 53)⟩,⟨⟨(R u10 Z473 10),Z4125,(R u10 Z473 10),(R u10 Z473 10)⟩,Z1391,Z2170,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u78 Z817 78),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u126 Z2372 126),Z3422⟩,⟨Z1019,(R Z1815 u97 97),(R Z2588 u122 122),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3767,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1868,Z2645⟩,⟨⟨Z189,Z4025,Z189,Z189⟩,Z1225,Z2032,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z546,(R u21 Z1464 21),Z2256,(R (R (R Z3237 u31 31) u59 59) u191 191)⟩,⟨Z923,Z1727,Z2420,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R Z2699 u124 124)⟩,⟨⟨Z353,Z4055,Z353,Z353⟩,(R u121 Z1277 121),Z2055,(R u57 Z2925 57)⟩,⟨(R Z612 u74 74),Z1527,(R u37 Z2290 37),Z3300⟩,⟨Z954,Z1758,Z2467,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3917,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R u37 Z1960 37),(R u126 Z2799 126)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4105,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1355,(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨Z777,Z1580,Z2356,Z3351⟩,⟨(R Z985 u81 81),Z1796,Z2541,Z3644⟩⟩,⟨⟨⟨Z164,(R (R Z3965 u15 15) u79 79),Z164,Z164⟩,Z1201,(R u101 Z1999 101),Z2839⟩,⟨⟨(R (R u10 Z480 10) u14 14),Z4133,(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,Z1422,Z2188,(R u121 Z3150 121)⟩,⟨Z821,Z1634,Z2382,Z3428⟩,⟨Z1031,Z1822,(R Z2593 u122 122),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),(R u37 Z1875 37),Z2677⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z4033,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1230,Z2042,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z558,(R u85 Z1482 85),Z2264,Z3257⟩,⟨Z927,Z1732,(R Z2434 u79 79),Z3503⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3871,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,(R Z1931 u166 166),Z2769⟩,⟨⟨(R Z375 u136 136),Z4061,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1293,Z2060,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z616,(R u126 Z1533 126),(R u101 Z2310 101),Z3310⟩,⟨(R Z959 u17 17),Z1765,Z2478,Z3599⟩⟩,⟨⟨⟨Z150,Z3924,Z150,Z150⟩,(R u85 Z1171 85),(R u37 Z1971 37),Z2812⟩,⟨⟨(R u65 Z443 65),Z4113,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u10 Z2124 10),(R u121 Z3040 121)⟩,⟨Z797,Z1588,(R u78 Z2362 78),Z3375⟩,⟨Z992,Z1800,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨Z175,(R (R Z3971 u15 15) u79 79),Z175,Z175⟩,Z1206,Z2016,Z2849⟩,⟨⟨Z515,Z4141,Z515,Z515⟩,Z1428,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u126 Z3199 126)⟩,⟨Z894,Z1651,Z2388,Z3446⟩,⟨Z1037,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2610,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1084 21),(R u101 Z1891 101),Z2685⟩,⟨⟨(R u78 Z287 78),Z4041,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u57 Z1245 57),Z2046,Z2906⟩,⟨Z565,(R u85 Z1493 85),(R Z2273 u124 124),Z3261⟩,⟨(R Z934 u81 81),Z1749,Z2444,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3900,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1141 21),(R u101 Z1936 101),Z2791⟩,⟨⟨Z401,Z4069,Z401,Z401⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨(R u78 Z651 78),(R u126 Z1539 126),(R u101 Z2320 101),Z3319⟩,⟨Z969,Z1773,Z2485,Z3604⟩⟩,⟨⟨⟨Z156,Z3930,Z156,Z156⟩,Z1189,(R Z1983 u167 167),Z2823⟩,⟨⟨(R Z455 u74 74),Z4117,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1384,(R (R Z2166 u74 74) u122 122),(R u57 Z3118 57)⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1603 u79 79),(R u78 Z2368 78),Z3413⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1810,Z2579,Z3666⟩⟩,⟨⟨⟨Z180,(R (R Z3977 u15 15) u79 79),Z180,Z180⟩,Z1216,Z2022,(R Z2853 u117 117)⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,Z1437,Z2219,(R u126 (R Z3209 u122 122) 126)⟩,⟨Z899,Z1656,(R Z2404 u15 15),Z3470⟩,⟨Z1041,Z1846,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),Z1865,Z2642⟩,⟨⟨Z185,Z4022,Z185,Z185⟩,Z1221,Z2029,Z2862⟩,⟨(R Z538 u15 15),(R Z1446 u124 124),Z2251,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z920,Z1724,Z2413,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R Z2695 u124 124)⟩,⟨⟨Z333,Z4050,Z333,Z333⟩,(R u121 Z1268 121),Z2052,Z2911⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1524 u14 14) u62 62),(R u37 Z2281 37),(R u126 Z3294 126)⟩,⟨Z944,Z1755,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3909,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),Z1957,(R u126 Z2796 126)⟩,⟨⟨Z406,Z4078,Z406,Z406⟩,(R (R Z1339 u74 74) u122 122),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨(R u78 (R Z720 u74 74) 78),(R u126 Z1544 126),Z2340,Z3326⟩,⟨Z981,(R Z1787 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3639⟩⟩,⟨⟨⟨Z161,Z3939,Z161,Z161⟩,Z1197,(R u101 Z1995 101),(R Z2832 u53 53)⟩,⟨⟨(R u10 Z474 10),Z4126,(R u10 Z474 10),(R u10 Z474 10)⟩,Z1392,Z2181,(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u78 Z818 78),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u78 Z2373 78),Z3424⟩,⟨Z1026,(R Z1817 u97 97),(R Z2589 u122 122),Z3691⟩⟩⟩,⟨⟨⟨⟨Z35,Z3769,Z35,Z35⟩,Z1076,Z1869,Z2646⟩,⟨⟨Z190,Z4026,Z190,Z190⟩,Z1226,Z2033,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z547,(R (R Z1470 u31 31) u157 157),Z2258,Z3246⟩,⟨Z924,Z1728,Z2425,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u37 Z1912 37),Z2753⟩,⟨⟨Z371,Z4056,Z371,Z371⟩,(R u121 Z1280 121),Z2056,(R u57 Z2926 57)⟩,⟨(R Z613 u74 74),(R u78 Z1529 78),(R u37 Z2291 37),(R u126 Z3304 126)⟩,⟨Z955,(R Z1760 u97 97),Z2468,Z3551⟩⟩,⟨⟨⟨Z139,(R (R Z3919 u15 15) u79 79),Z139,Z139⟩,(R u85 Z1168 85),(R u37 Z1961 37),(R Z2802 u117 117)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4106,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨Z794,Z1583,(R u126 Z2358 126),Z3352⟩,⟨(R Z988 u81 81),Z1797,Z2547,Z3645⟩⟩,⟨⟨⟨Z165,(R (R Z3966 u15 15) u79 79),Z165,Z165⟩,Z1202,(R u101 Z2000 101),Z2840⟩,⟨⟨(R (R u10 Z481 10) u14 14),Z4134,(R (R u10 Z481 10) u14 14),(R (R u10 Z481 10) u14 14)⟩,Z1423,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u126 Z3188 126)⟩,⟨Z822,Z1635,Z2383,Z3430⟩,⟨Z1033,Z1825,Z2594,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3811,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1081 21),(R u37 Z1879 37),Z2679⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4034,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1235,Z2043,Z2887⟩,⟨(R Z559 u79 79),(R u85 Z1487 85),Z2267,Z3258⟩,⟨Z929,(R Z1734 u33 33),Z2435,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3872,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u101 Z1932 101),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R Z376 u136 136),Z4064,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u10 Z1294 10),Z2064,(R u121 Z2935 121)⟩,⟨(R Z617 u74 74),(R u126 (R u78 Z1536 78) 126),(R u101 Z2311 101),(R Z3315 u124 124)⟩,⟨(R Z962 u17 17),Z1770,Z2482,Z3601⟩⟩,⟨⟨⟨Z151,Z3925,Z151,Z151⟩,Z1182,(R u37 Z1972 37),Z2813⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1372,(R u10 Z2135 10),(R u121 Z3041 121)⟩,⟨(R (R Z798 u14 14) u15 15),Z1592,(R u126 (R u78 Z2365 78) 126),Z3384⟩,⟨Z995,Z1801,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨Z176,(R (R Z3972 u15 15) u79 79),Z176,Z176⟩,Z1213,Z2017,Z2850⟩,⟨⟨Z516,Z4144,Z516,Z516⟩,Z1431,Z2211,(R u126 (R Z3205 u122 122) 126)⟩,⟨Z896,Z1653,Z2390,Z3447⟩,⟨Z1038,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2613,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R u101 Z1895 101),Z2686⟩,⟨⟨(R u78 Z288 78),Z4042,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1248 57),Z2047,Z2907⟩,⟨(R u10 Z566 10),Z1496,(R Z2274 u124 124),Z3262⟩,⟨Z936,Z1750,Z2450,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u101 Z1937 101),Z2792⟩,⟨⟨Z402,Z4070,Z402,Z402⟩,Z1325,(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u78 Z1540 78),(R u101 Z2322 101),Z3321⟩,⟨Z970,Z1774,Z2486,Z3613⟩⟩,⟨⟨⟨Z157,Z3931,Z157,Z157⟩,Z1191,(R u101 Z1985 101),Z2824⟩,⟨⟨(R u10 Z462 10),Z4120,(R u10 Z462 10),(R u10 Z462 10)⟩,Z1388,(R (R Z2167 u74 74) u122 122),(R u57 Z3124 57)⟩,⟨(R u78 Z814 78),Z1606,(R u126 Z2369 126),Z3415⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1811,Z2580,Z3668⟩⟩,⟨⟨⟨Z181,(R (R Z3980 u15 15) u79 79),Z181,Z181⟩,Z1217,Z2023,(R Z2855 u117 117)⟩,⟨⟨Z528,Z4164,Z528,Z528⟩,(R Z1442 u124 124),Z2220,(R u126 (R Z3210 u122 122) 126)⟩,⟨Z901,Z1657,(R Z2406 u15 15),Z3471⟩,⟨(R u21 Z1044 21),Z1849,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
