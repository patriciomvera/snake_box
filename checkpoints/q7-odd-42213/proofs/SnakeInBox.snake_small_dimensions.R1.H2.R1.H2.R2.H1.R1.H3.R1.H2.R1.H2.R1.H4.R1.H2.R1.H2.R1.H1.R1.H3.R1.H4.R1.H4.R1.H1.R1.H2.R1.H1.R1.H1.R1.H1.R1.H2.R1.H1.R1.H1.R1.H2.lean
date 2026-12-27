import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552827412566) (lf 57349) (lf 57349)) (lf 12685025453) (lf 15906480269) (lf 62129856946257)) (node (lf 92919001391241) (lf 11289668611578937106450) (lf 5704925252) (lf 3318163)) (node (lf 963853893275631750) (lf 69823216705591) (lf 139103322218709) (lf 3342685)) (node (lf 125905424130181) (lf 56629748359175) (lf 56631493189671) (lf 1966192))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 4058562945784431820814) (lf 16040714439) (lf 1007667)) (node (lf 26939175837705) (lf 34088551858214) (lf 51682885550102) (lf 3277083)) (node (lf 972861642219094152) (lf 1581121) (lf 123710025195735) (lf 3285391)) (node (lf 10846928735012546469894) (lf 1035945575462789254) (lf 132506789159081) (lf 105565196386356))) (node (node (lf 13355786375) (lf 62125695688721) (lf 53331750363153) (lf 8523833403)) (node (lf 10134659219) (lf 1548349) (lf 1794139) (lf 3309867)) (node (lf 4362346521) (lf 869299194305052832) (lf 53332488618016) (lf 116557896908816)) (node (lf 26940786647049) (lf 128107668971721) (lf 13429788191944442740780) (lf 126456051843126))) (node (node (lf 40134925950981) (lf 106114751766697) (lf 132506252353737) (lf 69827243663455)) (node (lf 1237015) (lf 8389107757) (lf 8389369947) (lf 3342661)) (node (lf 1351717) (lf 117111747322053) (lf 59930162274341) (lf 123155503644696)) (node (lf 385069) (lf 5436448837) (lf 69826572574767) (lf 125357748158536)))) (node (node (node (node (lf 1106053) (lf 131956428636256) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 7449747535) (lf 62129789829200)) (node (lf 6198790635083801870468) (lf 4026966066) (lf 120960776315076) (lf 3211529)) (node (lf 2147688470) (lf 11732696719620923932718) (lf 1135030266232520908) (lf 3318163)) (node (lf 1026915284316102788) (lf 12027736546106405347334) (lf 56631426072614) (lf 100066832859176))) (node (node (lf 13221798021) (lf 16040468655) (lf 8781650092566125265038) (lf 67076786634802)) (node (lf 2951623176328392572936) (lf 105015642742935) (lf 119311441764553) (lf 3309861)) (node (lf 12483518610) (lf 292768064666468384) (lf 140202833862863) (lf 3162491)) (node (lf 96218610196615) (lf 40136939708425) (lf 1080992019110232232) (lf 123157382692916))) (node (node (lf 13356032135) (lf 62126769446957) (lf 101553901283135817486237712) (lf 68726792364093)) (node (lf 99516071190675) (lf 4094124085) (lf 8255168603) (lf 3309873)) (node (lf 6510092321) (lf 46734412161093) (lf 1013431976714764496) (lf 126453501706256)) (node (lf 26391030824968) (lf 8560262138234951729288) (lf 139104396091597) (lf 109964048269376))) (node (node (lf 40134926082057) (lf 132504104607917) (lf 8265082710607389065360) (lf 69827176546398)) (node (lf 47830433718279) (lf 106115557138605) (lf 68725987057741) (lf 3293511)) (node (lf 55528894308389) (lf 117111478853765) (lf 59380406452260) (lf 138548666662936)) (node (lf 1433773) (lf 7315497029) (lf 13503584177088541343790) (lf 139651399532616)))) (node (node (node (node (lf 1089541) (lf 131956697071716) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 7449862223) (lf 132507057660081)) (node (lf 112161729912964) (lf 12617949348) (lf 990910679573102740) (lf 3293453)) (node (lf 88520954929301) (lf 140200686117051) (lf 53332690001999) (lf 3309923)) (node (lf 25841275035655) (lf 113812943986823) (lf 128108608659657) (lf 117659019165736))) (node (node (lf 2617319431) (lf 16040583343) (lf 62128917192783) (lf 1892567)) (node (lf 7674638256168252850316) (lf 8254890043) (lf 119311441666201) (lf 3227943)) (node (lf 6241624091) (lf 35738289045536) (lf 1843297) (lf 3309947)) (node (lf 127004935774343) (lf 40136872591368) (lf 62129722662957) (lf 138550545711156))) (node (node (lf 22541129293831) (lf 62126769446929) (lf 114912858284177) (lf 68726725247036)) (node (lf 117108257235077) (lf 4362575925) (lf 14832853147) (lf 3211583)) (node (lf 53330676293649) (lf 46734143692805) (lf 1013431976446263456) (lf 1245208)) (node (lf 97318121808009) (lf 745549) (lf 1080994217999302828) (lf 125357211287616))) (node (node (lf 110510650499207) (lf 132504104607889) (lf 6107603027) (lf 140203706269886)) (node (lf 10256632912558071889926) (lf 864795044787683500) (lf 6241820749) (lf 3244363)) (node (lf 10773132750418941878276) (lf 954875284611965060) (lf 130307497435301) (lf 1490998)) (node (lf 1417261) (lf 14027432133) (lf 132507192058031) (lf 126458065109076)))) (node (node (node (node (lf 4630814725) (lf 138553901154406) (lf 4630814725) (lf 4630814725)) (lf 3154436111) (lf 14027448519) (lf 1085498367650955440)) (node (lf 113811198713999) (lf 103366241058964) (lf 52232641372183) (lf 3227927)) (node (lf 119307280490633) (lf 140200551866551) (lf 69825364418639) (lf 3309933)) (node (lf 56627600613383) (lf 118211393151111) (lf 128108608430249) (lf 131952670539816))) (node (node (lf 4765048839) (lf 35737416622121) (lf 62127843418185) (lf 8523849851)) (node (lf 1812127763) (lf 4501284810151336230938) (lf 123709622395033) (lf 3162411)) (node (lf 50579682574348) (lf 106115557105825) (lf 53332555735073) (lf 98965710602256)) (node (lf 1384489) (lf 128106595147973) (lf 68726792429645) (lf 116560447045686))) (node (node (lf 13745036271621) (lf 106114751783081) (lf 123709085556937) (lf 16980345020)) (node (lf 954846693886673028) (lf 8389140541) (lf 68725987057755) (lf 3178821)) (node (lf 123708011454609) (lf 55531042021381) (lf 1876069) (lf 105563317338136)) (node (lf 1044931881915957412) (lf 1794253) (lf 69826572574823) (lf 139650862661696))) (node (node (lf 84122371432581) (lf 3959857203) (lf 6107586579) (lf 3227907)) (node (lf 118207768879251) (lf 69823350956091) (lf 123709890978005) (lf 3211601)) (node (lf 95119098552453) (lf 47834058006599) (lf 129757741613220) (lf 1753174)) (node (lf 4094009381) (lf 14832738501) (lf 140203773255855) (lf 123159664394326))))) (node (node (node (node (node (lf 155653) (lf 139652339056726) (lf 155653) (lf 155653)) (lf 15906250925) (lf 1695823) (lf 62129856946225)) (node (lf 110511187435657) (lf 1482805) (lf 6174711876) (lf 3326211)) (node (lf 963870385950048390) (lf 69823216672815) (lf 139103322218701) (lf 3211615)) (node (lf 125906229502117) (lf 56630687948871) (lf 61029808136231) (lf 2064508))) (node (node (lf 13221601413) (lf 11879702695) (lf 16040845519) (lf 811091)) (node (lf 44531361882121) (lf 34088551858198) (lf 14967038103) (lf 3178789)) (node (lf 972865490711134344) (lf 35738356260913) (lf 140202833862875) (lf 3309935)) (node (lf 10847144907794660253702) (lf 1035945575865442438) (lf 1080992019110461640) (lf 109963242962996))) (node (node (lf 10134610055) (lf 35737416605737) (lf 62127843385361) (lf 13946306041455445753914)) (node (lf 10403094675) (lf 35738222026805) (lf 6376104027) (lf 3326251)) (node (lf 6509830169) (lf 106115624206496) (lf 123710025212065) (lf 117657408552976)) (node (lf 26391030841380) (lf 8560262142083443769540) (lf 139104396091621) (lf 131953610063926))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 123709085524113) (lf 69827243663423)) (node (lf 30238247673875) (lf 106115557187765) (lf 53332555767885) (lf 3162439)) (node (lf 29140078370853) (lf 125907840344261) (lf 59380406698052) (lf 125354526933016)) (node (lf 483373) (lf 6241787981) (lf 69826438291535) (lf 126457259802696)))) (node (node (node (node (lf 1204357) (lf 138553498501216) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 6375989319) (lf 62129789829168)) (node (lf 7379382255801213173892) (lf 3557179428) (lf 120960776315028) (lf 3326217)) (node (lf 1677901832) (lf 11732696719620923899950) (lf 1826911) (lf 3342687)) (node (lf 1026919682631049348) (lf 12027736550504854511622) (lf 60480052314150) (lf 105564391079976))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 1712209) (lf 2089191)) (node (lf 114910844690577) (lf 104465886920854) (lf 119311441764505) (lf 3326245)) (node (lf 14631002258) (lf 35738289143856) (lf 1008928926708973774) (lf 3187075)) (node (lf 127005338443943) (lf 44535120453641) (lf 1941613) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 35737416572945) (lf 101553901350691461298487312) (lf 68727664902236)) (node (lf 117108257235091) (lf 68723570860085) (lf 6376087579) (lf 3227955)) (node (lf 35736342700049) (lf 55530505183301) (lf 8302034753247350751392) (lf 131951059927056)) (node (lf 97318121824421) (lf 8560262142083443769480) (lf 139104396091565) (lf 116561118134336))) (node (node (lf 79791760533807327459983364) (lf 106114751733905) (lf 8855378520966094717072) (lf 69827176546366)) (node (lf 47832447000599) (lf 139101174472885) (lf 6510321741) (lf 3342663)) (node (lf 55528088969221) (lf 125907571875973) (lf 130307766132933) (lf 139648178307096)) (node (lf 1532077) (lf 5167947789) (lf 13503584176538181550126) (lf 117661971955796)))) (node (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 6375989263) (lf 1085498367919587536)) (node (lf 1216014783430647814) (lf 12617949332) (lf 1761367) (lf 3211535)) (node (lf 84122774184073) (lf 106115691372719) (lf 69825498701911) (lf 3342691)) (node (lf 56628003282983) (lf 127008023060679) (lf 128108608659625) (lf 123156577386536))) (node (node (lf 4764803079) (lf 16040452239) (lf 53331750412305) (lf 1892535)) (node (lf 7674638256168252850312) (lf 4228341811) (lf 123709622493385) (lf 3260711)) (node (lf 4093911053) (lf 35738154827808) (lf 53332690051153) (lf 3342715)) (node (lf 1035927981531660455) (lf 43985364631560) (lf 68727060930637) (lf 139650057355316))) (node (node (lf 22541666164743) (lf 91880723694654925561987088) (lf 132506252353743) (lf 139104127525053)) (node (lf 117110136316053) (lf 68723839311925) (lf 122060556427418) (lf 3277119)) (node (lf 106113677861009) (lf 55530236715013) (lf 1013430876934635680) (lf 92369177608216)) (node (lf 128104447385737) (lf 745551) (lf 1135039063399170220) (lf 126456722931776))) (node (node (lf 92919001325703) (lf 7084346957107568115856) (lf 5704933395) (lf 3162371)) (node (lf 10256777027746147745798) (lf 1135011022429913260) (lf 8389369941) (lf 3260747)) (node (lf 10773348923201055662084) (lf 1026932878649892996) (lf 129757943210180) (lf 1572928)) (node (lf 3288703013) (lf 14832771277) (lf 140203907735759) (lf 131955623329876)))) (node (node (node (node (lf 9463472261) (lf 139653412798566) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 14966989007) (lf 1085497268139327664)) (node (lf 113811198697607) (lf 1499191) (lf 51682885648454) (lf 3277079)) (node (lf 720660063086346376) (lf 140200551833775) (lf 12913153249393756520526) (lf 3342701)) (node (lf 30239724199943) (lf 1035945575865450695) (lf 132506789388489) (lf 138549740404776))) (node (node (lf 9597689991) (lf 62125695688745) (lf 62128917192781) (lf 8389615707)) (node (lf 3422740499) (lf 12819341499) (lf 1008925627905638600) (lf 3195179)) (node (lf 50581561622540) (lf 869299194305052832) (lf 53332622934096) (lf 100065222246416)) (node (lf 26940786663461) (lf 128107132035271) (lf 68726792429613) (lf 117659958689846))) (node (node (lf 22541129293829) (lf 132503030849705) (lf 132505178579145) (lf 139104060407996)) (node (lf 954862087250813074) (lf 4094074925) (lf 6510321755) (lf 3195205)) (node (lf 105563922038928) (lf 11953868503918762827780) (lf 59930162520133) (lf 109961363914776)) (node (lf 1044928033423917192) (lf 1794255) (lf 62129856897103) (lf 116561655005256))) (node (node (lf 92919001325701) (lf 3557187603) (lf 1744981) (lf 3252619)) (node (lf 100615582834823) (lf 35738356211759) (lf 139103322218715) (lf 3244369)) (node (lf 125905692598437) (lf 56630151028807) (lf 1062977070777794724) (lf 1835104)) (node (lf 3020201997) (lf 15906480325) (lf 1144046262788341934) (lf 125358687682646))))) (node (node (node (node (node (lf 155655) (lf 125359358771296) (lf 155655) (lf 155655)) (lf 12684992677) (lf 5436465223) (lf 62129856716849)) (node (lf 110512261177481) (lf 33538661834789) (lf 121510599237781) (lf 3350935)) (node (lf 1253401) (lf 11732417495893935570990) (lf 139103053717709) (lf 3277151)) (node (lf 125906229436549) (lf 56630687883271) (lf 60480052543558) (lf 2080894))) (node (node (lf 11074183301) (lf 12819243183) (lf 14966972559) (lf 811059)) (node (lf 26940249612297) (lf 30239925518358) (lf 999917878962077846) (lf 3195173)) (node (lf 972865490711117960) (lf 35738356260897) (lf 123710025162959) (lf 3342703)) (node (lf 10847144912193109417990) (lf 1646665) (lf 1080992019110461608) (lf 116560312827956))) (node (node (lf 11208417415) (lf 62125695672361) (lf 62128917192721) (lf 2072701)) (node (lf 10403111059) (lf 4362575931) (lf 8255152219) (lf 3178801)) (node (lf 4362346513) (lf 106115489988768) (lf 123709890961569) (lf 123154966773776)) (node (lf 22542538801160) (lf 7969930299079227113608) (lf 132507057823949) (lf 138550679928886))) (node (node (lf 40133852274697) (lf 132503030833321) (lf 132505178546321) (lf 69827243532351)) (node (lf 47830433718291) (lf 139101174472891) (lf 68725987057749) (lf 3211591)) (node (lf 55528357437477) (lf 112713432342661) (lf 59380406698020) (lf 126454038577176)) (node (lf 483375) (lf 7315529805) (lf 69826438291503) (lf 131954818023496)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 7449731143) (lf 62129789599792)) (node (lf 7379454313395251101828) (lf 4026966052) (lf 118761551593620) (lf 3178765)) (node (lf 17593863946248) (lf 11732696719070832541742) (lf 53332690034775) (lf 3162467)) (node (lf 1368103) (lf 118211393167559) (lf 1071984270166769830) (lf 109962437656616))) (node (node (lf 1105927) (lf 16040452263) (lf 53331750412361) (lf 2089175)) (node (lf 6493974569610265067656) (lf 4228358203) (lf 123709622509769) (lf 3162407)) (node (lf 14631256219) (lf 35738289143840) (lf 1144037465621479630) (lf 3219847)) (node (lf 100616656707719) (lf 44535120437257) (lf 68727060930661) (lf 126455917625396))) (node (node (lf 1122313) (lf 62126769446953) (lf 123709085573321) (lf 68727664902204)) (node (lf 117110136283283) (lf 8389107771) (lf 4501428942933745877018) (lf 3309875)) (node (lf 53328528744465) (lf 42336097181701) (lf 1013431976714764448) (lf 138548129792016)) (node (lf 92919941079177) (lf 8560262142083443753096) (lf 139104127590605) (lf 117660629778496))) (node (node (lf 79791760605864921497911300) (lf 132504104607913) (lf 8855446076609906966672) (lf 69827176415294)) (node (lf 47832446984211) (lf 139101174472877) (lf 8389402717) (lf 3162443)) (node (lf 55528894341157) (lf 125908377247941) (lf 130307766132901) (lf 1376296)) (node (lf 1532079) (lf 7315628109) (lf 140203907735783) (lf 123159530176596)))) (node (node (node (node (lf 4630585349) (lf 139653278580836) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 7449731087) (lf 1085498367919587504)) (node (lf 96216999387271) (lf 12148048020) (lf 52232641470487) (lf 3162391)) (node (lf 119307817394327) (lf 140200686117047) (lf 69825498701903) (lf 3178861)) (node (lf 30239321546759) (lf 118210990497927) (lf 132506789404873) (lf 125355600674856))) (node (node (lf 2617434119) (lf 8781505959783715618958) (lf 62127843434513) (lf 1761463)) (node (lf 7674638256168252833928) (lf 4228341787) (lf 123709622493337) (lf 3309863)) (node (lf 6241624097) (lf 106115691421857) (lf 53332690051105) (lf 83572547584016)) (node (lf 1035923583082487942) (lf 43985364615176) (lf 68727060930605) (lf 105565330604086))) (node (node (lf 40133852209159) (lf 91882494582086001678942224) (lf 123709085573265) (lf 16980476124)) (node (lf 117110136283269) (lf 4362575917) (lf 1810525) (lf 3326271)) (node (lf 123705863905425) (lf 55531042086981) (lf 6913040483) (lf 98966247473176)) (node (lf 128104984289417) (lf 181425459019852) (lf 1135037413527748780) (lf 131954281152576))) (node (node (lf 110511187370119) (lf 8855234388183685070992) (lf 6107619411) (lf 3187075)) (node (lf 10256777044238822162438) (lf 1564735) (lf 8389369933) (lf 3293515)) (node (lf 10773348927599370608644) (lf 1026937276964839556) (lf 129757943210148) (lf 1638472)) (node (lf 4094042157) (lf 15906513101) (lf 140203907735727) (lf 138552693194836)))) (node (node (node (node (lf 10000343173) (lf 138554572243056) (lf 10000343173) (lf 10000343173)) (lf 4228243471) (lf 16040730831) (lf 1007715)) (node (lf 113261375783055) (lf 30239992635415) (lf 51682885648406) (lf 3293463)) (node (lf 7969714099905612644488) (lf 864796144299327662) (lf 12913288357932669026382) (lf 3211631)) (node (lf 56628540203047) (lf 963883583378350214) (lf 132506789388457) (lf 139649252048936))) (node (node (lf 10134560903) (lf 35737416622097) (lf 53331750395921) (lf 8389615675)) (node (lf 5570224147) (lf 12685107355) (lf 1008925627905638552) (lf 3244331)) (node (lf 1318945) (lf 106115624304816) (lf 53332622934048) (lf 105562780467216)) (node (lf 22542605918217) (lf 114912455614601) (lf 13429734148748914294828) (lf 123157516910646))) (node (node (lf 22541666164741) (lf 106114751783057) (lf 132506252353741) (lf 139104060407996)) (node (lf 954862087049461892) (lf 68723570810925) (lf 68725718605909) (lf 3227973)) (node (lf 123156108083344) (lf 11953940561512800755716) (lf 59930162520101) (lf 116558433779736)) (node (lf 1044931881915957384) (lf 14631420108) (lf 62129856897071) (lf 117661166649416))) (node (node (lf 110511187370117) (lf 3959873587) (lf 50583239802948) (lf 3260675)) (node (lf 118207768879239) (lf 69823350956087) (lf 139103053766869) (lf 3293521)) (node (lf 99517145063557) (lf 56630687899719) (lf 1892455) (lf 1867876)) (node (lf 7315234853) (lf 13758931085) (lf 1144045712428351662) (lf 126458199326806))))) (node (node (node (node (node (lf 141838207991812) (lf 126458870415456) (lf 141838207991812) (lf 141838207991812)) (lf 15906218149) (lf 6376005711) (lf 62129722499121)) (node (lf 110512261243017) (lf 32988906012708) (lf 121510330671253) (lf 3178761)) (node (lf 17593863946248) (lf 11732696719620923932726) (lf 1008927827197329612) (lf 3293535)) (node (lf 810742502202318980) (lf 12027664488512367419398) (lf 60480052543526) (lf 98967321215016))) (node (node (lf 13221666949) (lf 11879702671) (lf 16040714383) (lf 679987)) (node (lf 44533509529617) (lf 34088551759894) (lf 123709622509781) (lf 3227941)) (node (lf 1270064576834265106) (lf 35738221944865) (lf 140202833862871) (lf 3252619)) (node (lf 100617059377319) (lf 44535120453701) (lf 1049465172316979368) (lf 117659824472116))) (node (node (lf 13355901063) (lf 35737416605713) (lf 101553310987325458780586000) (lf 68727732019293)) (node (lf 84672462880915) (lf 68723839311931) (lf 6376087635) (lf 3211569)) (node (lf 6509830161) (lf 1613893) (lf 123709890896033) (lf 125353990062096)) (node (lf 26391030841352) (lf 8560226109437932765320) (lf 132507057823917) (lf 139650191573046))) (node (node (lf 40134926016521) (lf 106114751766673) (lf 132506252353681) (lf 69826438225983)) (node (lf 30238247673863) (lf 139100906021045) (lf 6510321749) (lf 3227975)) (node (lf 29139809902597) (lf 125908377215173) (lf 55531914428452) (lf 131951596797976)) (node (lf 163831125229612) (lf 6241755205) (lf 13503521126143398363182) (lf 138551887888456)))) (node (node (node (node (lf 9798992004) (lf 126459138850916) (lf 9798992004) (lf 9798992004)) (lf 1433647) (lf 5302181903) (lf 62129655382064)) (node (lf 9887797121270329483268) (lf 103915996881045) (lf 120960574849172) (lf 3195149)) (node (lf 2147688456) (lf 106115691405495) (lf 69825498701915) (lf 3228003)) (node (lf 30239724216359) (lf 127007486189767) (lf 132506789404901) (lf 116559507521576))) (node (node (lf 1543577607) (lf 12819226767) (lf 62127843434569) (lf 2089143)) (node (lf 7674638247921714299016) (lf 4094124083) (lf 123709622509721) (lf 3211559)) (node (lf 4093911067) (lf 292768064666468384) (lf 1144036915530088654) (lf 3277179)) (node (lf 127005875314855) (lf 43985364631620) (lf 62129722662989) (lf 131953475846196))) (node (node (lf 13745036271623) (lf 62125695639569) (lf 132505178595529) (lf 68727664771132)) (node (lf 99516071190661) (lf 35738221977645) (lf 14967087323) (lf 3162431)) (node (lf 53330676293657) (lf 55531042054213) (lf 1013431976714698912) (lf 139647641436176)) (node (lf 128104447402149) (lf 647245) (lf 139104127590573) (lf 123158187999296))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 5839167571) (lf 69826371108926)) (node (lf 47832446984199) (lf 139100905971885) (lf 68725718556749) (lf 3195211)) (node (lf 55528894275589) (lf 125908377182341) (lf 128108474179749) (lf 1474612)) (node (lf 12483674284) (lf 3984911095072614285324) (lf 132507192058063) (lf 125358553464916)))) (node (node (node (node (lf 4630618117) (lf 131956831289446) (lf 4630618117) (lf 4630618117)) (lf 4228243495) (lf 4058707078566841466894) (lf 1085498367919390896)) (node (lf 113809185431687) (lf 103366241058964) (lf 47834326425623) (lf 3211543)) (node (lf 119307280507017) (lf 140200686117039) (lf 69825364451415) (lf 3244397)) (node (lf 56628540153895) (lf 127007083520135) (lf 132506789404841) (lf 126455112319016))) (node (node (lf 4764917767) (lf 1450033) (lf 53331750395977) (lf 139653413519542)) (node (lf 1204243) (lf 8254906427) (lf 119311307448473) (lf 3326247)) (node (lf 32987496529932) (lf 106115691323553) (lf 53332689952801) (lf 1179664)) (node (lf 1035927981531652230) (lf 114912455614661) (lf 62129722466349) (lf 109963377180726))) (node (node (lf 40134925950983) (lf 91882494649641645491191824) (lf 132505178595473) (lf 16980476092)) (node (lf 810731505810817156) (lf 68723839311917) (lf 53332555817045) (lf 3350935)) (node (lf 123708011454617) (lf 46734412128261) (lf 194620404039779) (lf 100065759117336)) (node (lf 792726454291169416) (lf 1695949) (lf 1957999) (lf 138551351017536))) (node (node (lf 110512261111943) (lf 3691421747) (lf 5839151123) (lf 3195139)) (node (lf 100615582834835) (lf 35738356244535) (lf 105181121531399715726983244) (lf 3342667)) (node (lf 99517413531813) (lf 1630279) (lf 127558718357668) (lf 1736788)) (node (lf 7315267629) (lf 14027432077) (lf 132507191861423) (lf 139652204838996)))) (node (node (node (node (lf 11074084997) (lf 139654083887216) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 14966972615) (lf 1007699)) (node (lf 113261375774854) (lf 34638307581975) (lf 47834259308566) (lf 3326231)) (node (lf 972865490711134356) (lf 1144019321196298414) (lf 12913288357382577635406) (lf 3244399)) (node (lf 56628540137479) (lf 1035941177416278150) (lf 128108474212521) (lf 100067638165556))) (node (node (lf 11208302727) (lf 62126769446959) (lf 62128917192777) (lf 8523833435)) (node (lf 369322658980085779) (lf 104466222637210) (lf 1008925627771322520) (lf 3260715)) (node (lf 2214797329) (lf 106115624304800) (lf 53332622835744) (lf 109960827043856)) (node (lf 26940786663433) (lf 128106595147913) (lf 13429788193594314162220) (lf 125356540198966))) (node (node (lf 40133852209157) (lf 132504104607919) (lf 123709085556881) (lf 2089087)) (node (lf 954862087250813060) (lf 8389107765) (lf 6241869909) (lf 3293509)) (node (lf 123158188531856) (lf 11953940565911115702276) (lf 55531981545509) (lf 117657945423896)) (node (lf 1044931881915941000) (lf 1679437) (lf 69826572574799) (lf 123158724870216))) (node (node (lf 110512261111941) (lf 3691405331) (lf 6174711890) (lf 3293443)) (node (lf 819738705199775878) (lf 69823350956079) (lf 123709890928845) (lf 3342673)) (node (lf 125906229469349) (lf 47833655336967) (lf 61029808365639) (lf 1884262)) (node (lf 7315365933) (lf 15906611405) (lf 1974385) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x126a411c37d0935 0x19b2412c3830a22 0x11bc24e48278c72 0x192c30f847c9053) (w 0xc4418b81ee9057 0x20b630f866c8623 0xa92417c2770511 0x1282418c5890c4a)) (q (w 0x174003483386fa 0x63c150483580a6 0x1af40b981e70606 0x19e433a867b0d46) (w 0x42241bc0070ce6 0x1764335483981d6 0x24404b80ae9077 0x9c1b9409787ba))) (q (q (w 0x1954244848b0b86 0x20f60618128815f 0x127241fc6210545 0x9dc15148418c4e) (w 0x2116237847e9087 0x1292423c6390c9d 0x1232424c525071a 0x213606a884b86d2)) (q (w 0x189c427c2d10511 0x1ace39086b290a3 0x1e92429c5550b09 0x122a42ac7a3096e) (w 0x170c32a485781a6 0x216e3ea87d110b3 0x1cb4377485d8fae 0x24c1ea869310bf)))) (q (q (q (w 0x55c3bd40938002 0x1962430c1230d27 0x1d643b4886385d6 0x219e177865890cb) (w 0x21a63ef84b70fd9 0x21a425c84b50fb5 0x1f7c25887f890d3 0x12bc25c87dc90d7)) (q (w 0x55c3b9486b90d6 0x21be1ca804a90db 0x1dc4438c6330efd 0x21d6311856690e7) (w 0x1e2c3e4859f0fa1 0x1f2425b87ca90ef 0x21ee31c866890f3 0x19a243ec2770515))) (q (q (w 0x220624d887f8c3e 0x1222441c4e70905 0x12e43e7488586c2 0x12e43bd48878f92) (w 0x18e433548898eea 0x22361ca84a49117 0x3ca447c2fd0cd9 0x9840f748918d2e)) (q (w 0x2256009887c9127 0x86610e82190541 0xd1210ec3610921 0x11842a9489784da) (w 0x13542d5865a9133 0x9e4334830c9137 0x34c3d1489d8c42 0x170c32e489f8fb6))))) (q (q (q (q (w 0x1a06340869c9143 0x1a763d980d30fed 0x228e3d780d30fe5 0xf5436087090de9) (w 0x33414948a583ce 0x103c20a8880914f 0x1056136833c881f 0x1b0a440c395001d)) (q (w 0x76a361c1e70d0a 0x6b415548a98092 0x22b623784809157 0x1a62457c6250acd) (w 0xfc41e546998e4e 0x1a1434f48b18792 0x22ce2e4865c8d3f 0xaaa45ac2fd0661))) (q (q (w 0xc640f748b7834e 0x22e627287688633 0x22ee3d481570f41 0x22f63fc81570f99) (w 0x223245fc26d03bd 0x18fc336488d8a42 0x230e2e186129183 0x1202462c5030a91)) (q (w 0x1b040f348c78c4e 0x232628086588d83 0xc7a465c5d90cdd 0xf72466c2bb0456) (w 0x154c20f84cf07f2 0x17642c248cf8aa2 0x99430d48d18aaa 0x20b424e48d38b96)))) (q (q (q (w 0x3f407c800e91ab 0x3ec07b800e91af 0x168413681dc91b3 0x237616f864e91b7) (w 0x5a414648df89da 0x238e09e833291c3 0x2396215804d0799 0x1cda473c0830245)) (q (w 0xbf415048e98496 0x23b61b3857691d7 0x1c72477c6270511 0x179c478c3d510be) (w 0x23d6310888e91e7 0x1cd247bc51311d6 0x1c9c33c48f980ce 0x23f600386bd11f7))) (q (q (w 0x15cc2bb82070ba5 0xb9c17781ee91ff 0x1c47d86f09203 0xb6432748fb87aa) (w 0x241613b82869207 0x1592483c7270de1 0x144c24d49098c3a 0x243613b82a09217)) (q (w 0x1a0a487c1690acd 0x188c2b146838d0a 0x70a488c47d0d0b 0x11bc24d491382d2) (w 0x245e31c864a922b 0x11fa48cc2fd1219 0xd3c3e4491b89ce 0x16b43e1491d8fa2)))))) (q (q (q (q (q (w 0x10fc2a0491f8f7e 0x186410186129243 0x1282491c6130baa 0x16d4326492581d6) (w 0x24a611b8332924f 0x432495c6030c99 0x111429f492d81c2 0x24c61a7847c925f)) (q (w 0x11fa499c42b0a81 0x19e400349358c3e 0x189c23f49378cf6 0xfd42ea49398516) (w 0x186249dc6150c32 0x18c086493d8856 0x250603483b0927f 0x250e3d1834f0f55))) (q (q (w 0x1c924a2c2d30c9d 0x38408449478d86 0x1efc1a787b69293 0x25361f4864a9297) (w 0x19aa4a7c1ab03dd 0x8dc301833b05ea 0x1a421f83b292a3 0xd641a887e092a7)) (q (w 0x23f647e81e692ab 0xb4c4abc6210511 0x1af40f34945928a 0x256631282a08d7b) (w 0x256e23f861f0c95 0xf524aec61d0ac5 0xb8c0f746f18de2 0x258630f864e92bf)))) (q (q (q (w 0x134087496388fa 0x259e102829292cb 0x25a621f84450e7d 0x19e633d86791069) (w 0x1a33dc6210cd9 0x14f2339c6750ce6 0x50c29e467589ce 0x25ae285853c906b)) (q (w 0x43a4b6c0e70219 0x9dc152496f80be 0x127c31382a492e3 0x25d61b7857692e7) (w 0x192a4bbc627093d 0x5a40e249798b5a 0x25f6310864e92f7 0x1a43b6497f8512))) (q (q (w 0x1a44bd49818eea 0x1e44289879c92f7 0x261627388449307 0x19324c3c2df0511) (w 0x1c0a4c4c5b505ba 0x147c42fc3d510be 0x263604381249317 0x257a4c7c43f0f01)) (q (w 0x16ac305495f85d2 0x264e2d585749323 0x265616c81410665 0x15924cbc13d0659) (w 0x266e14589998c4a 0x18524cec4f31089 0x71a4cfc61907ea 0x188c2c249a180d2))))) (q (q (q (q (w 0x9744af49a3893e 0xc424d2c343067e 0x269e19f834504ce 0xeca4d4c2030cad) (w 0x176433449ab8886 0x26be279847e935b 0x26c6187831303dd 0x40600580090201)) (q (w 0x26ce03480630e7d 0x161a48ec91d0901 0x1cb436d49b58aaa 0x62414846db8df2) (w 0x58414c49b783d6 0x178c2f288a49373 0x26f631185889377 0xd0a4dfc03f0245))) (q (q (w 0x18742c249c184be 0x271622c85529387 0x114c2a849c78a06 0x114c29285509393) (w 0x27362d6864c9397 0x273e091801d023d 0xd0a4e8c4430769 0x9a40f749d38446)) (q (w 0xcfc1a2830f0626 0x15541be858893ab 0x27664de849e93af 0x7ba4edc4d5108d) (w 0x7c14c49dd861e 0x26f424d49df803a 0x170c32b49e186fa 0x1fcc2ec87f093c7)))) (q (q (q (w 0x279e1be849e93cb 0x21ea4f4c0d30919 0xfd42a949eb8bb2 0x166c230861893db) (w 0x1a0e341800693df 0xed24f8c5210949 0x97c4af49f380ce 0x27de221860e93eb)) (q (w 0xd141a1831312bd 0x27ee1be858a93f3 0xa5218cc31b0631 0x259c14a431b830a) (w 0x63417a82aa92cf 0x182a4ffc66f13fb 0xb044dc4a018bb2 0x934125874a9373))) (q (q (w 0x281616c88469407 0x1622503c2230555 0xd9c0c44a098aaa 0x283614a848d1417) (w 0x283e3a0824f0fe5 0x284623085950795 0x122a509c4430e69 0xb940f74a158a02)) (q (w 0x281c1a14a1785da 0x842464a078626 0x286e2b586549433 0x1f12508c3971421) (w 0xb6440c4a1d85b2 0x288616c87e6943f 0x241e1ea89070db9 0x27d44ea4a2386ba))))))) (q (q (q (q (q (q (w 0x9a41a249f593f2 0xbac14949f985d2 0x1f9c1a78812944b 0x21262568848944f) (w 0x26a2514c4ab13d1 0x146420749a985de 0x227613b889c881f 0x1a33fc67f000d)) (q (w 0x19f400346778cee 0x19f635c81e6800f 0x79a35cc6bb03cd 0x1b2c14041e78d7e) (w 0xa0636682808d77 0xf5235fc6ed07a9 0x1bcc1ea46cb8dde 0x1bb637a83d48d9b))) (q (q (w 0x155a1eac6f707a9 0x1c4c2ab46ef8e1e 0x1bd638885568de7 0x190a2abc70d0aad) (w 0x1ccc32146f78e5e 0x1c3e39886428e1b 0x1b3a321c7290c85 0x1cac34a46cf8e56)) (q (w 0x1ab639586ac8d2b 0x19f2371c72b0dc5 0x1cac35f467d8e56 0x155e39585568d7f) (w 0x1a3a321c72b0c85 0x1cb4352468f8e5a 0x19de39686768d4b 0x1b2a35cc72d0d71)))) (q (q (q (w 0x1c9c35346cb8e5a 0x1ac639386b08d4f 0x1b9a36ec7270db9 0x1c9c35d46e78e4e) (w 0x1bbe39386ee8d77 0x79a003c721000d 0x1c8436641e78e42 0x1a4638486908d9b)) (q (w 0x1ba236fc7090dbd 0x1c2437e46e98e12 0x1c1e38487068dfb 0x1bb233fc7090cfd) (w 0x1b5c36a46ed8e12 0x1aae36b86aa8dab 0x1a2a35bc6d70d6d 0xf64057468b8dae))) (q (q (w 0x25e0048096815f 0xf7236bc1691335 0x9e447e47098a52 0xa240b3871184f6) (w 0xd9c1e64713851a 0xcca390c4610b36 0x148c384472785a2 0x17644ff89b48e13)) (q (w 0x1cae10586588e53 0x5fc14a472d8ba2 0x1cc6068800e8e5f 0x16841e547338196) (w 0xfa4452499b88c2 0x15942b381f713ff 0x1e8c1be87ac9457 0x11dc1bf8936945b))))) (q (q (q (q (w 0xcc2517c49d0942 0x3ec0074a3184a2 0x28d60be82949467 0x195251bc1ad001d) (w 0x114c2a4472d8e5a 0x1cb251dc5291473 0x140432a848907f6 0x93c03181c8947b)) (q (w 0x29060b48286947f 0xcfc12e826713b9 0xc4c1a149dd868a 0x277450b825d1487) (w 0x291e1a3848e948b 0x2734524c6211481 0x29360a789209497 0x2b6112822f0159))) (q (q (w 0x26dc527c0250521 0x26a411281ef136f 0x29465128345067e 0x192a529c6d906b5) (w 0x23ea52ac5650c3a 0xed252bc47308e2 0x10ec2a04a59887e 0x297610385d094b7)) (q (w 0x297252fc05314ad 0x195c32c829107fe 0x2986463828894bb 0x298e0c9819911f9) (w 0xa4a528c2eb14a1 0x9740f749b7936e 0x38c49b426784ce 0x299e17a833a94cb)))) (q (q (q (w 0x15542ec81970b0d 0x70c0b286c094d3 0x29ae181829f0602 0xf52536c50f1181) (w 0xf52537c4310876 0x14fc30785150b5e 0x19fc5358a6d14de 0x17402980e30d06)) (q (w 0x1332538c10f0212 0x18fc33444cd8c7e 0x29d62d7860894e7 0x1814537850f14e5) (w 0x19ac32086c294e7 0x29de536860514de 0x3d253cc1971369 0x183a53dc0070d36))) (q (q (w 0xc3244dc5411136 0x71a53ec6b90da2 0xcca53fc10d053e 0xb40074a81849a) (w 0x2a16133873a9507 0x14c071867f14d5 0x29ae53f810900ba 0x43c23f805d14bd)) (q (w 0x297e218843b09ce 0x2a1e37687190b81 0x422544c47108fd 0x9fc1514a8b81c6) (w 0x18a2547c0e3151b 0x4f44a44a918ab6 0x2a4e09e833e9293 0x70a54ac50f0a79)))))) (q (q (q (q (q (w 0x2a662af8a97834a 0xc1e18381e50615 0xc2e3b883150f09 0x296a54dc6270545) (w 0x136c54a4a9d89c6 0xff61fe8090952b 0x29c63c28a710ef9 0x158c2b2816b06b5)) (q (w 0x18d45388770953f 0xcca538c62d0286 0xa41b94aa185aa 0x2a9606a800e9547) (w 0xbec53f86790d79 0xccc16a833105ee 0xfec5514aa79516 0x2aa60cb85889547))) (q (q (w 0xf12538ca710ef1 0x2ab61ee8aab8722 0x183a557c5051109 0x10fc1da81c90ac2) (w 0x18841504ab180d2 0xa9c0ca86829567 0x1a41a783b4956b 0x2ae60ca82a4956f)) (q (w 0xc1255dc5ab0c11 0x150255ec6d50c82 0x150252fc4e714be 0x9343b94abf89ce) (w 0x50c52f87769583 0x29960738a6494bf 0x43a561c6350ee1 0x7042b44ac580d2)))) (q (q (q (w 0x12a42448347021e 0x18242ec880f0fc6 0x1354318865b0b56 0x1b0a563cac50a82) (w 0x2b1c5398a770602 0x1962539c2450476 0x2b1e2a08a7789aa 0x18c440a8a791035)) (q (w 0x29cc56386050c5a 0x297c53887791586 0x29dc29e4a5f8286 0x297c1758ac094e7) (w 0x16b42b14a5f94e2 0x2b0631c89cc94e3 0x18ec15886c314dd 0x2b1e328864b0a82))) (q (q (w 0x1df427285ad12b5 0x2b2652f87770f06 0xc2618481e70da5 0x241c54f4acb855a) (w 0x192a483c61d0c76 0x10c421d890709da 0x241e2d68ab10c1e 0x16b40a184ed158d)) (q (w 0x1df43c182450476 0x18f43274a9f94be 0x1aa2563c2cd1563 0x241c3be4acd8cfe) (w 0x2b2423d8a9f0f06 0x64c2c3490794be 0x8543354a5f8bba 0x8543374a9f8426))))) (q (q (q (q (w 0x175c30b4ac98426 0x1b2c37c4acf8cd6 0x43401a81c495a3 0x172c1884ad380a6) (w 0x2b5e568844895ab 0x1dd256cc063021d 0x1c542df4adb869e 0x7dc1f28add8d7e)) (q (w 0x2b860fb8adc95bf 0x84c1088ab3153d 0x2b8e33e86c49567 0xc041504ae584ae) (w 0x2ba6318877e95cf 0x2b5c1f085630aaa 0xe94203850f15be 0x2bb60fb85be95d7))) (q (q (w 0x43a577c62d0f09 0x2bac57741c18382 0x2bc61c683dc95d7 0x1b82573c27d15cd) (w 0x2bd61ad8af38d06 0x150429e8ad915d5 0x18d431887c095d7 0x2be602e810e95ef)) (q (w 0x147e33b87030a3d 0x2bae0a1890715d5 0x1f1a4c0c981021d 0x6e44c04afb8c5a) (w 0x2bae0a18aeb1303 0xa9a57ec6250b11 0xa8257fc2130422 0xb344524b018426)))) (q (q (q (w 0x2a7c2878541080e 0x192c2dc884703ea 0x7d43284b038c72 0x2442583c5bb160b) (w 0x2ac2584c5b906aa 0x23c09c4b0b858e 0x17422486f90d1e 0x262c265810f00d2)) (q (w 0x192a347c541080e 0x262e2dc83e112ba 0x15044c58b070d1d 0x1b6c224468f8286) (w 0x15762ae8628960f 0x50c5818ad90d1d 0x1a3e41a8aeb120e 0x26d2575c0370b11))) (q (q (w 0x1592581c2150422 0xd5452b4b0d8aaa 0xa62587c47f0906 0x10442c2429992be) (w 0x2bae01a8aea9623 0xa82589c3e106b5 0x18c440d4b1585ea 0x2c662f68618962f)) (q (w 0x1bc258dc5550ac5 0xbac1484b1d885a 0xf9c1f68568963f 0x2c8e182866a9643) (w 0x1c6a592c4eb1149 0x19a2576caed0d86 0x19043364b278c3a 0x158a595c2f91653)))))))) (q (q (q (q (q (q (q (w 0x218c3c14b2d87da 0x1a3c3b984d5165f 0x2cce2aa8aea9663 0xbdc59ac2c50659) (w 0x90c11c867f0d82 0x2b4c08480e315f2 0x2cc40a78ac30382 0x2b4e03483b28383)) (q (w 0x145429f84090cd1 0x16ec0fa864c9663 0x2ce617c832c966f 0x3a59dc95d0c99) (w 0x242459b4b3d8052 0x13b40e04b378b76 0x172c0c441c18d1e 0x7060e0877c8d1f))) (q (q (w 0x2c1259fc05d0cfd 0x1740e44b0583ee 0x6f41524b4182d6 0x7045538ac29687) (w 0x2d1631a87b4954f 0x13542768b2f0ee5 0x97c0f74aa7954e 0x2a9e0a18aa6968f)) (q (w 0x2bea5a4c50b0949 0x1b2c33b850f01c6 0xf841f289109697 0x24dc37d84489223) (w 0x43c239805300c6 0x14f4203891108fe 0x1bee4838af90a82 0x3845a4c3771691)))) (q (q (q (w 0x4341d8853d169b 0xe94034834f097e 0x2a9c29881050df6 0xf8458344bf88f6) (w 0x2d2c08446fb9626 0x2c1e20384490df2 0xa840718a6b0a3d 0x15a431281bd054a)) (q (w 0x2c1c1e883e50ac6 0x101c03186fb00a6 0x147e31a87711682 0x43a37dc6410cd5) (w 0x2b142a0853d0a3e 0x70655381c1120e 0x147e24683f90a11 0xbbc483c5cb0cad))) (q (q (w 0x50c25f81c094d7 0xf9441541c18efa 0x1c642de44bf87c2 0x2a9e0ff882b8dda) (w 0x193a583c7250bcd 0xb1c59c4b4b8c76 0x8e412186c09673 0x2d4617f8330969f)) (q (w 0x28320e0c1c10ef1 0x283642680cd12ce 0xa8a5a9c47108f9 0xd4c1d848f591ea) (w 0x2d5e0cb81c496ab 0x16225acc27d0545 0x65c2aa8a79081a 0x2d761bb84a496b7))))) (q (q (q (q (w 0x122c24683f906e5 0x2d8600580cd16bf 0x14f25b1c4070a79 0x13b44814b6589da) (w 0x145428786ec96cf 0x145428786f096d3 0x2db62eb866e96d7 0x15025b7c4d50a79)) (q (w 0x9a45a3443d887a 0x2d1e220874084d3 0xf32535ca6b0621 0xb5c1994b7186ca) (w 0x22c41ba83c896e7 0x2a960668aa496eb 0xf2a47ac2fd11e9 0x11b25bbc07108ca))) (q (q (w 0xf0a5bcc3cb1162 0xf0a5bdc3cb0042 0x3342464b7d86ea 0x293e527829296ff) (w 0xa9a5c0c1970385 0x1dfa5c1c4a501c2 0x17cc4914b858bb2 0x17242828654970f)) (q (w 0x293c34782909713 0xdec588468f8cae 0xd2c2dc85629717 0x2e3e1fd8372971b) (w 0x1c625c8c039070d 0x2e4e2de835d0dbe 0xa825b1cb630a81 0xa925cac2fb033a)))) (q (q (q (w 0x19fc5328b97833e 0x16125ccc6c10d7a 0x17a25cdc409080a 0x91c1994b9d8e3a) (w 0x2e861ac8482973f 0xf725d1c2d30c99 0x16f25d2c4ff09f2 0x3c25d3c67d0e2a)) (q (w 0x2425d4c0070d36 0x6e05880b30036 0xcb25d5c1490ce9 0x3841554bad85fa) (w 0x2d25d8c18d175f 0x15425d9c0830122 0x107c1d14bb5889a 0x2ee603a800e976f))) (q (q (w 0x2eee08f81230192 0x2ef603e80cf0249 0x48c06e800d0119 0x9d24e7c9cf023e) (w 0x2efe1a2865d0406 0xb9450b82691485 0xd3c24149d593aa 0x2f0e1a783b09783)) (q (w 0x10fc29f4bc586fa 0x2f2603c8124978f 0x16125e5c079001d 0xcfa5e6c5db06f6) (w 0x2f464fc8bcf8622 0x29725e9c19d1369 0xf4092468f8d1e 0xda45054bd5823e)))))) (q (q (q (q (q (w 0x19cc36c835c9417 0x259e4b3818897af 0x14f25ecc40d0711 0x19044524bdb827a) (w 0x19bc336840d0bc2 0x26f44114bdd8936 0xbd407082ab031a 0x10fc29d49bd9066)) (q (w 0x282e505849097bf 0x2f862eb82370c15 0x1a0a5f1c5df0cd1 0x28bc5f2c0e501d2) (w 0x105a5f3c6f107aa 0x177c1bc840f881e 0x2fa635386f0882f 0x159a5f5c3470911))) (q (q (w 0xd9c2444bed869e 0x282a5f8c4b317df 0x1944e84a0b8966 0xaac11181b493a3) (w 0x2fce280865c836b 0x26aa5fac4610c35 0x56452249ab80ca 0xb5c5828332948b)) (q (w 0x2fe6230855097ef 0x2fee26184c708fd 0x122a5fec0eb093d 0x15025ffc489004e) (w 0x50c0844c018286 0x30160a781089807 0x2eaa495c92b0cd5 0x17d43384c078a26)))) (q (q (q (w 0x302e25a88569813 0x152a606c4670a9d 0x19c2607c525089a 0x304e2f98c118a52) (w 0x48260ac277109d 0xd9c2464c17810e 0x2df65bd8b7c9833 0x306e2e782ed0cad)) (q (w 0x154260ec3670af5 0xfe42464c1f88aa 0x147c2454c218916 0x308e12583308a3f) (w 0xd0a612c639111d 0x1242613c23705ea 0xfec2e84c2989fe 0x30b61cc84a49857))) (q (q (w 0x15d2617c2d3105d 0x17241b94c318b86 0x1940864c338b86 0x30de2898c24986b) (w 0x2aba61cc07303b9 0x6341534c3b8952 0x2f6e26a8bda987b 0x197261fc3970791)) (q (w 0x55c2a649ed93da 0x310e0a0832c9883 0xd8c1e24c4585b2 0x17644454c4788b2) (w 0x312e136861a9893 0x313606983670921 0x313e07c80c9018d 0x2236424888d07b9))))) (q (q (q (q (w 0x31460ec822b0685 0x30b2629c1450665 0x311c4464c2d81fa 0x223603a80fd072a) (w 0xcaa623c52109a5 0x148c2694c5585fa 0x106c20e867098af 0x31661f88488883b)) (q (w 0xa8a62dc2d7124d 0x317e13b8c5d85fa 0x1832630c20b0ba5 0x23942a04c63849a) (w 0xd9c1e148e5821e 0x31961c6844f0b36 0xcb2633c1b90b4d 0x106c1e24c698292))) (q (q (w 0x3f4252807518d7 0x31be20e861698db 0x122a626c4b71899 0xf32638c0d30956) (w 0xb441964c7388c2 0x31de0658c1898eb 0x3ec63cc0750245 0x31f610d85e898f7)) (q (w 0x195263fc5010911 0x34c14a4c818a02 0x321612587269907 0xcaa643c3d90a59) (w 0x32414a4c89846e 0x21c0914c8b82fe 0x692647c4b9191b 0xfec1ba4c918d62)))) (q (q (q (w 0x2e1a5bdc3c316f6 0xa925c3c3d708a6 0x33c0074c939082 0x5fc1484c958192) (w 0x224e12c8892992f 0x32660d5825b03b9 0xf3421080410745 0x121c1ba4c9b8786)) (q (w 0x130c1ea4c9d804e 0xc0c4524c9f87da 0xa40c34ca18602 0x162410d81a09947) (w 0x53c3a84ca58b0a 0x32a62728962994f 0x1702655c0cd018d 0x311a656c16905a6))) (q (q (w 0x11641ee4c4789f6 0xaec0f74caf889a 0x32c632c86550416 0x32ce012801d03ad) (w 0x237a388c7110511 0xb7432748df8c72 0x21c25b8124996b 0x9ec00c8ba8996f)) (q (w 0x32e6144828d04ee 0x5ca65dc4ff1109 0x19fc35380ef1572 0x127a65ec6c10d7a) (w 0x32fe07782a50072 0x2352660c4050711 0x1c3a46ac2fd0a26 0x276c2474cc38dda))))))) (q (q (q (q (q (q (w 0x331606982930582 0x2132663c0d51469 0x5245b24cc98952 0x333616c832c9997) (w 0x2952667c1410211 0x12dc4264cd18b5a 0x334e373871e909b 0x31c243fc87f0939)) (q (w 0x174432b4cd58a02 0x12a460c4cd78a06 0x336e160865a99b3 0xfa41d74cdd8b56) (w 0x338617e883a99bf 0x338e2eb850b0ce1 0xd0a672c3fb06e1 0xba41884ce782ae))) (q (q (w 0x18e4289866899d3 0x55c0698cb699d7 0x33be1718c9699db 0x2702678c13f021d) (w 0x2f444fc895f0622 0x27e647885e89383 0x18225e8c0730235 0xd9c2474cf38bae)) (q (w 0x5e60bc81de99eb 0x226267bc3f50ae5 0x12e44c648998972 0x46c04384ba931b) (w 0x12d450a44bb823e 0x33ee20d855299f3 0x18a267ec5130a79 0x12cc2a94cff8c7e)))) (q (q (q (w 0x187c4854d0188c2 0x14fa681cb31080a 0x80c2e84d058856 0x342603d81249a0f) (w 0x342e2e4845d0c35 0x16224f6c50313d9 0x119c2a84b5d96ba 0x129c50a4d0d82aa)) (q (w 0x32761fc8c9c9a1f 0x31da5f7c4a917dd 0x12cc3904c77896e 0x31661f98c588e43) (w 0x3262607c4ad181d 0x12a46324c998b2e 0x2be27e80ae98cb 0x2232584c4ef1611))) (q (q (w 0x964628488d8962 0x32b60fc8cac98a3 0x105a59bc1f3166d 0x2c06f44178a32) (w 0xf8c48840db81b6 0x24461f1898a81bf 0x105a25fc4ef097d 0x9c5ba4417885e)) (q (w 0x5a443e498b8792 0x344e0bb8b1e9a23 0x345626b84e307a9 0x1d6a487c555121d) (w 0x18a247cc9b311f2 0x5bc14549b38de6 0x66402981c49a2f 0x346e0cb82a49a33))))) (q (q (q (q (w 0x24f268ec3fb0cb9 0x39424f493d8bae 0x34861be8d1f88ee 0x348e15682af0541) (w 0x85410989590b0d 0xa42b7837292b3 0x15be06989e91842 0x1612692c073001d)) (q (w 0x34a62aa8d2786fa 0x42a523ca47075d 0xbbc32e4d2b81d6 0x140c1ee42ef8b96) (w 0x12cc2a44d2d89f6 0x188c23f4d2f88c2 0x34ce01881a09a63 0x76a69ac0e50939))) (q (q (w 0x174269bc073035a 0x2406e4d3987ea 0xe0c47d4d3b801a 0x20a424d80e51a7b) (w 0x1b2c381851c9a7f 0x350e26a85409a83 0x188c1a585af0ac5 0x3b413f82a49a8b)) (q (w 0x13bc4a6847c9a8f 0x352e10d85ea9a93 0xde448a84070765 0x353e0f981749a9b) (w 0x47a5e4c0cf1791 0x324a6a8c0f90192 0x259c6414d5381d6 0x55c092496781a6)))) (q (q (q (w 0x51c2a04d55896a 0x356627684411aaf 0x1e126adc373091d 0x357e3bc8d5d8a26) (w 0x1df43c084ed19a1 0x211c3c24cd18f06 0xb0427689c11ac3 0xa540b08cd10f06)) (q (w 0x45608a82eb01a6 0x3c022889303ad 0x45c08a8c8b02fe 0x257a08ac2e3198e) (w 0x46c19c81d70352 0x322c0bf800f00e6 0x358e08a8cc701a6 0x357c1758b650f05))) (q (q (w 0x17dc1cd804a9acb 0x133c6ad439b8466 0x35926b3c52b07b2 0x8d404d8d670ce2) (w 0x26e0d485a30736 0x334211acbc70f01 0x6a461c809b1932 0xbac25584b7001e)) (q (w 0x331c449895f02c2 0x4f46b18c8305c6 0x34c08a811b066a 0xf642688d5a8137) (w 0x26c19accab025a 0xb8c25b8cc701a6 0x3a04dcd63022a 0x358c04d8073066a)))))) (q (q (q (q (q (w 0x331c06982e3022a 0x30e4007409b896e 0x34c04d8292822b 0xcd648489cc8137) (w 0x45204dc09b0ef5 0x7440924115998e 0x21c5b0439b8672 0xe6c0bf81dd022a)) (q (w 0x2de208ac0d30136 0x8b40d5893b0746 0x3e428f83db03de 0xbac171800f16c2) (w 0x72c0bb817f198e 0x1140928153039e 0x34c64181cd0242 0x72e06982930136))) (q (q (w 0x1e020e6c0d30525 0x73e2a08737088a 0x73e0e784d510ad 0x1dec0e788db0add) (w 0x74c0928153027a 0x320c0e581cd022a 0x1cda04dc09b01a6 0x11043f24115828e)) (q (w 0x33ec2a641cb888a 0x84410d860c839f 0x147e30f8be28737 0x2a1a2b7c4a718fd) (w 0x168e304860d03ee 0x3ca484c14b173d 0x2de615182a1006a 0x2d86066872f16c1)))) (q (q (q (w 0x2e7e02280490949 0x2f8e01e80410949 0x15941f485b11149 0x145c3344c398ace) (w 0x20fc3354cab8c7e 0x33463758388907f 0x33ee28b85191149 0xf726b1c2790511)) (q (w 0x14f26b2c45f08aa 0x14aa6b3c53f07c6 0x178c40b4d69899e 0x1ad40d14d6b8bbe) (w 0x133c2964d6d8cfe 0x1f7447687fa9adf 0x2b5c12388a49ae3 0x35d629f8d671ae7))) (q (q (w 0x35de3fd81690f21 0x1a1e03686730d0d 0x682566cacd02e5 0x19ba6bcc6bd0d62) (w 0x10fc3064d7b8a32 0x2c3c2628cc29afb 0x15545f64cc38c52 0xccc17b8b4e97db)) (q (w 0xde41d74d7f865a 0x18942c34d81885a 0x36160cb8d83854a 0x361e0ce83031219) (w 0xa2a68ec3f91a39 0x7c0ec4d8982d2 0x284c3ad4d8b83ba 0x12bc2a94a138ece))))) (q (q (q (q (w 0x253c2c64d8d82ae 0x2e7c5f1886e9b1f 0x101c3044d9181fa 0x12026c9c5df0cd2) (w 0xde424d4d95869e 0x5b41434d978a32 0x144428686f09b33 0x367610a85e69b37)) (q (w 0xc6a6cfc4f312fd 0xd2447d4da1819e 0x8401381249b47 0x12dc248402186e2) (w 0xf121b8c36901a2 0x36961b48491003a 0x369e13b80eb0545 0xe726d4c513104d))) (q (q (w 0x1a4695439d8082 0x1bc437383889b57 0x36be0cb89d69b5b 0x4926d8c197038d) (w 0x23ea6d9c1230182 0x51c55f4db581de 0x36e656884469b6f 0x244a6ddc5b51149)) (q (w 0x199c1534dbd832e 0x213642689669b7f 0x4926e0c0d11aa9 0x33b404d4dc381a2) (w 0x37160ac855299db 0x33426e3c3770b19 0x189c5fe4cd18d06 0x372e0758dc9854a)))) (q (q (q (w 0x328e2ba8ca30ae5 0x18a26e6c4770c51 0x3b424e4dcf8cca 0x11602289be9ba3) (w 0x26fe07c80cb0241 0x374e01380c3001d 0x23ea6eacba9093d 0x19ec1504dd7880e)) (q (w 0x3ac54d8bfc9bb3 0x37762808bfe9bb7 0x35e46ccc2cf1b31 0x378624c82a69bbf) (w 0x7fc2b24de39412 0x20c1e54de583f2 0x9e413d8a629bcf 0x65c57e88ea9bd3))) (q (q (w 0x379e2588de695fb 0x2762448c6771121 0xcc24ecc38501de 0x1a9c35e4deb829e) (w 0x192a6f7c1711bdb 0x23da6f8c63b09ba 0x142c6ec48f7832e 0x37d60cb82a69be7)) (q (w 0x2eba6fbc0690391 0x37846ec4baf85ea 0x37860cb82fd15fa 0x2c326fcc9470bd1) (w 0x18e43264dfb82d2 0x37fe2898bc69bfb 0x1ad2700c2fd1891 0x38166528e038cfe))))))))) (q (q (q (q (q (q (q (q (w 0x381e2d885af1149 0x1af2704c06f0245 0x144c4924e0b94ca 0x38362728bc0924b) (w 0xa82707c279050d 0x2b9c5724e1184fa 0x14542f1866895cf 0x1a0c370835e9c27)) (q (w 0x385e1a78a609c2b 0x72270cc27b14f5 0x112a70dc1650486 0x3940854ad195a2) (w 0x5ac1ac85669c3b 0x6641c28a089c3f 0xd2c59685409c43 0xbe437d4e23886e))) (q (q (w 0x389e300888a9c4b 0x43a714c0690215 0x1a41da4b3f967e 0x38b610b81c69c57) (w 0x38be35e8195126d 0x20a2718c24d0655 0x130c3254e3381d6 0x13645374e358c76)) (q (w 0x193271bc53d0a7e 0x19c271cc63d0596 0x178435e4e3b85ea 0x38fe0fa88a49c7b) (w 0x1822720c2490655 0x20d2721c60d03ee 0x138c2a0483589da 0xcc0188dc889c7)))) (q (q (q (w 0x1ae43574dc981d6 0x391e484806c9c8b 0x16cc32583e30c11 0x101c20583ae9c93) (w 0x391672281a29c97 0x393617f82f90d81 0x393e2ec89c31075 0xf52728c46f1a91)) (q (w 0x119c30b4e53881a 0x395e30e85869cab 0x150272cc5d9135a 0x13a421e4e5b8292) (w 0x39760778936887b 0x161a4ecc19f13b1 0x305a72fc217043e 0x5840eb4c178962))) (q (q (w 0x398e0ff860e9cc3 0x308a43ac34f10e9 0x189c48d4c2382a2 0x10343064e65909e) (w 0x1b9466083891ccf 0x126c07280e90cee 0x42a734c46f1052 0x71a735c05301d2)) (q (w 0x39b61c480330072 0x1b94737c4df0d95 0x39c6237849b1cda 0x1b945f28e6d093d) (w 0x399a739c6cb07aa 0x11bc24d8e71080a 0x1044203860c9ce3 0x39ce5fd8e731ceb))))) (q (q (q (q (w 0x393273bc14b1461 0x39ee1998e7985aa 0x182c06f85b119f5 0xbe417f86670c1a) (w 0x39fe71a8d409cfb 0x12041f38e731cd1 0x2a62734c46f08fe 0x18fc65586290bc2)) (q (w 0x19dc36586b70176 0xdc73686e50dd6 0x39ce00c81c89533 0x1bac7368cc11ccd) (w 0x20a424d80370d06 0x20a40768cc188de 0x39b607786829ccf 0x2f943418385093d))) (q (q (w 0xd54596847c9d03 0xf5428b8b2a965b 0x3a1626286289d07 0xf5469f83831621) (w 0x3a1e2378e811623 0x137c0848be51621 0xf9c2aa8e210282 0x11bc240835908fe)) (q (w 0x3a26206887a9623 0x1b2745c5190936 0x2c443bf4e8d8296 0xf1c23084bc9623) (w 0x18ac3c244bd8792 0xccc16a8e4d1d1f 0x3a40a0867f0662 0x12f41bb849f01ca)))) (q (q (q (w 0xd1c082849308f6 0x3a462ca846f0902 0x134749c141021d 0x12041ac8e911d2b) (w 0x39a43c04e9188de 0x12041ac834f1d22 0x12f2734c57d08de 0x41424983771d2a)) (q (w 0xcb415a81369d23 0x1a3404786c1058a 0x3a40a0867f0ce6 0x11ec748849f01ca) (w 0xd6423f83e7068e 0x90c125846f0902 0x9343c085950472 0x120215acb111cd2))) (q (q (w 0x1db415a846f15b6 0x1a360348bc4856b 0x393428c8d9d0df5 0x2c4626e8b4a95b7) (w 0x14f420284d70de1 0x11bc29f849b1ace 0x2f162dd864c9697 0x36b40cb8d4711f5)) (q (w 0xf9c1a783591b92 0x11fc2408d2b17f6 0x20a42378bfd0816 0x16941e34e6981d6) (w 0x11bc26f847e9d23 0x155470f8b2d1d0e 0x20a407480e508de 0x206c31987c69d2b)))))) (q (q (q (q (q (w 0x3a6643187729d2f 0x196274dc2b30501 0xad474c4e9d9202 0x3a7e237847f09aa) (w 0x3a8631786331035 0x1e0c43d8ea38ee2 0xd64668840d1d3e 0x11bc24d8481069e)) (q (w 0x3a5441480e901ca 0x72410881a49d2b 0x118c7484e9f838a 0x247439e87cf181a) (w 0x2c7c01280d8923b 0x118c2a74e91944a 0x11ec748891c9d4b 0x3a94405491d89aa))) (q (q (w 0x24744d787e70e9a 0x18c1bb813d0a6a 0x387424f8109009a 0xd1c74380b701ca) (w 0x11fc2408bfb09aa 0x142c15a8559020a 0x1a34710857d1d2a 0x11bc2aa8b2d1c3e)) (q (w 0x1a36029810a856b 0xe2248ecbe50d06 0x2474372849f000a 0x2cb61ea86cb17ca) (w 0xd6459685191d45 0x12045fd83e7069e 0x712596c46f08fe 0xad45964e1d8072)))) (q (q (q (w 0xad63b68e691d2a 0xa02596c13f00d9 0x18a4734c17503c6 0x1abc35484c51d3e) (w 0x1bcc034837917ce 0x2f945eb86770cfe 0x126c07480e501d6 0x50457c4e8787ce)) (q (w 0x3a561be8bd71d23 0xa0c74a8e911d0d 0x3a4072846f0936 0x18f43264e9187ce) (w 0x120474887729d2b 0x3a46414846f08fe 0x5d40e381e10349 0xca2751ce9f1a9e))) (q (q (w 0x78c0f081f9061a 0x3a420bacd4f02ea 0xbac1a2430d856a 0x72409e82370653) (w 0x3a4600a801915f2 0x3a4072837d17ae 0x12041f3849b1052 0x3a1a752c46f08fe)) (q (w 0x20a41418ea51d22 0x3a1e237847f0902 0x3a1c748c99d0f05 0xf52186c2b5061a) (w 0x2f945eb8ad3080e 0x1dca743c49901ca 0xf9c7438af90282 0xad42408bfb1cd6))))) (q (q (q (q (w 0x3a96186846f08fe 0x3a944d783290f05 0x2be40e4813d046e 0xad474380150032) (w 0xf9c735830d17f6 0x3a96237847f0902 0x102c034805d1445 0xf9c752849f0216)) (q (w 0x11bc23f848117f6 0xd0215ac30d056a 0x160c335430d846e 0x1c3c3144ea58c82) (w 0x1abc3548ea28e1f 0x3342753c6770cfe 0xa9c0ca83d50692 0x102c28b82fd1bc2))) (q (q (w 0x71a754c46f093e 0x19c26a7c1c51a9e 0xea45eb4cf399e6 0xea45114eab802a) (w 0x127c085840b002a 0x3abe00a810e9d5b 0x3ab215ac2b50ed9 0x12041f3882917f6)) (q (w 0xa9a758c46f08fe 0x3ad641f8eb38b06 0x1b5c0b486490519 0x39ec1984eb78ede) (w 0x2cac75ccb4f1cf7 0x5a4168828c9d77 0xde426f8be69d7b 0x3b062c1866e9d7f)))) (q (q (q (w 0x39c2761c1350519 0x1b0426f823b1a7e 0xa340ff82790b7e 0x1dbc36b81690516) (w 0x19fc5f2871b069e 0xf9c41480e901ca 0x39c6237847f0902 0x3947388ebf17ad)) (q (w 0xf9c41480e90936 0x39c6237847f0902 0x3adc5eb837917cd 0x12041f38e7109ba) (w 0x20a407480e508fe 0x1dba738c46f0936 0x10344524ebf9d86 0xe0c4524ec590f6))) (q (q (w 0x120400c8ebe9d8f 0x11bc7388af908fe 0x39ac7434e71856a 0x11fc24083e717f6) (w 0x39d2743ceb108de 0xf542df8ebf8476 0x247433f86c10e36 0xa3413d82791bca)) (q (w 0x1b5c0b4855b0516 0xf9c5fd8e6b0ede 0x3a1c237847f0902 0x11bc23f8e871d6e) (w 0xa022adce71056a 0xad43b7491d8cfe 0x1abc2c28e9e856b 0x84445286b90822))))))) (q (q (q (q (q (q (w 0x9e40fa81c50392 0xad4145828d0c4a 0xf9c00c84990392 0x12045fd8d2b0216) (w 0x156c000805d08fe 0x2f5a15ac46f1ce2 0xde41ea455b87c2 0x3a40728be517ae)) (q (w 0xb3c0b6828c9ce3 0x19bc2628e529d0f 0x394e33f8e4d0cda 0xf9c1ac8e8717ca) (w 0x3b1275bc0e901ca 0x3b1643d8827043e 0x3a32764c2b50ed9 0x127c08581090066))) (q (q (w 0x2cb2746c68b17ca 0x127c08581090066 0x14641ea868b17ca 0xd645fd847f07ce) (w 0x2cb62378481069e 0x1ac1958e1b1c99 0x2d3c75d8145026a 0x2cac1ea86ed0d16)) (q (w 0x2f1616b8bc49d97 0xe0c6bd82fd10e5 0x3b243b98ecb081a 0x11bc24d803707ce) (w 0x137c1a783591052 0x35ee237848108fe 0x1d42765c9c707b9 0x6ec4da4ecd9d92)))) (q (q (q (w 0x2b842f48b0d1d9f 0xb1415b832b049a 0x1dcc3148cc303ca 0x1c7405d83890aaa) (w 0x1bc436586830dce 0xdc23f83e707aa 0x11bc240834f06b2 0x165423083c295c3)) (q (w 0xf0c2ca877e9987 0x1dd43c084b908c2 0x19542d586091da3 0x13543c1834f068e) (w 0xe0c206840506ee 0x120426f8ecd15c2 0x126c4148d7b08fe 0xf0a570c77b08de))) (q (q (w 0x26745704d7b8b2a 0x12e45de8bba95c3 0x289e0ab8863144e 0x38451388631015) (w 0x2a62513c5591052 0x183420685d91cce 0xd64237849b1052 0x148c1ee4a99869e)) (q (w 0x93c54c87b31777 0x73c21584630e72 0x31044e387af0aa6 0x1ec445d84b91132) (w 0x1d4451387a91286 0x267419085591d92 0x11fc1f384d515c2 0x18a2513c46f0902))))) (q (q (q (q (w 0x131465583890afe 0x5140354a9987a6 0x288c1c18ebb1d46 0x1b8c355868b1532) (w 0x1b6437086df0d5a 0xf9c5eb835d0176 0x3a8a570c49b006e 0x1afc37886a30d62)) (q (w 0x170c2cd861a9ccf 0x1a0c0768ea29d77 0xdf41ea86ab0d6e 0x353a769c3790752) (w 0x3a8a76ac629053a 0x155c37986a30d6e 0xea41be86290aaf 0x223c5d48ae10176))) (q (q (w 0x2b8276bc49b006e 0xdc1f38bd701da 0x3b5c2628ed30936 0x1dcc24d803707ce) (w 0x1f4a570c46f1052 0xaac17a86331d82 0x2db42c64ec1831a 0xa7c0cb87d30b22)) (q (w 0x1f443e48ec10f6a 0x11bc24d837701c2 0x2a647634b6d831a 0x1abc35e86bb034a) (w 0x2f643374a998d72 0x1ba454c82fd1bc2 0x2db45958243169e 0x640e481c50422)))) (q (q (q (w 0x2b840018351002a 0x11bc24d803707ce 0x137c5114a999052 0x2a5a570c3e70706) (w 0x514321817503ca 0xf4c03586290496 0x2b841c48ea30dea 0x3b436f80bb08de)) (q (w 0x1ab4367803717ae 0x1a2c35586d90dc6 0x1ae1f3835d0dc2 0x155c31484c51ccd) (w 0x3b520bacea70176 0xf5437986a9098a 0x5d407686830cfe 0x1ac1bc83a906fa))) (q (q (w 0xdc1f3846f0ee6 0x1bc434c80f080d7 0x1ad434080f082eb 0x5d41c18e9f0aaf) (w 0x3b420bac03709be 0x18ac40346cf849a 0x5d40cb86cf101a 0x640e481c50ee6)) (q (w 0x1ac0018351002a 0xddc1f383471052 0x1ae54c846f0936 0x23ea0bac2c71d29) (w 0x1aa367c35106f2 0x11bc23f8481133a 0x1ae7648a270ea2 0x289e26a8b2f0edd)))))) (q (q (q (q (q (w 0x1e0c54bce990edd 0x1ac4ce8a269533 0x394a035c46f08fe 0x64c4524a278d06) (w 0x324435e4ae18706 0x1a7c00180f0965f 0x135c1f38d151446 0x2f6600a8e7296db)) (q (w 0x11bc23f84e700d5 0x39644fe88ca80d7 0x34560aa87369923 0x1822729c6af1d3d) (w 0x2ea2733c405081a 0x20a4237849b006e 0x3a9e0ab83289ce7 0x3b060b182cf0519))) (q (q (w 0x3b1e0b181f50519 0x19b4206863f07a9 0x7dc0e44ed18cde 0x1b3c18088c09da7) (w 0x5a40b18bd7106e 0xdc13b80ed10fa 0x12041f388290936 0x16fa460c46f08fe)) (q (w 0x5a436b828d03fe 0x21f40b388c09dab 0x3b5e16086589183 0x39cc13d8ed98512) (w 0x3b6e237847f09aa 0x3b6c0b38ed70519 0x2304237847f09aa 0x1efc4ea88109db7)))) (q (q (q (w 0xea41be8e9e9dbb 0x9dc0b188369dbf 0x1ac7648eda9dc3 0x3b860b48ee09db7) (w 0x1e0c26e82cb1d89 0xf9c24d827b0512 0x3b16237847f0902 0x1ac474f84df15c1)) (q (w 0x3b1e1088ec70d7a 0xa2c0e281c904f2 0x126c01b8167002a 0x11fc24083e71052) (w 0x58c7624ee388de 0x3b8c739827b0516 0x3b2476d806b1182 0x1904156866c9183))) (q (q (w 0x2f5c26f86ce9ce7 0x3b161f3816702d2 0x137c0e18ae11981 0x19242df86bd0476) (w 0x3b7c5eb86d71bca 0x24dc33b871b0d5e 0x11fc24083e70d06 0x20a4237849b006e)) (q (w 0xa2c13c8625051a 0x71476381c88b7f 0xa2c13c85bf002a 0x11fc24083e71d8a) (w 0x20a4237849b006e 0x192637686f48b7f 0x1c3a570c37906fa 0x1c3e1bc8ae10dda))))) (q (q (q (q (w 0x190c660c6f50c51 0x288c36c86df0706 0x137c164870f06ba 0xa2c1448169135e) (w 0xf9c2df800304f6 0x11bc24d847f0902 0x1af22dfc8c100d6 0x1702321c2450476)) (q (w 0x1374378470f87da 0xb2c70748c189de 0x2a861218aa09c1f 0xf9c36786f51d09) (w 0x21f423f848102d2 0x3a161be846f04ee 0x11fc24083e717ad 0x1314158870c97af))) (q (q (w 0x13160b3887c8563 0x11bc6888e8517ad 0x1942762c4c50cfe 0x3b47624ec787d2) (w 0x21643c04ec581de 0x192a76fc7831db7 0x3b140354ee38c42 0x11bc2df88290936)) (q (w 0x16fe76e87d080d7 0x1eac3d888590f5d 0x216431787c28f63 0x3b7613c8b4e9d8b) (w 0x13543c18ec50ef9 0x207a772c46f08fe 0x3b94410881510b2 0x3b96237847f09aa)))) (q (q (q (w 0x1b3e1a4837f0d9d 0x38725fcc4b917f1 0xbc0e24e1d8066 0x387670e849f006a) (w 0xcaa773cebd1dc9 0x3934168884f1dba 0x3b041f38edd8dda 0x145c28c847f0902)) (q (w 0x3b9e2378ee700d6 0x16fc40281570fa1 0x207a2dfc8590ec6 0x20744088ec59d8a) (w 0x1e0c2df87809dd3 0x3b94289847f09aa 0x24dc38b45bf88de 0x2c841ac827b1daa))) (q (q (w 0x5a423f84810516 0x3b9c2df81691c3a 0x16fe2378ec900d6 0x1c0c2998edd0a39) (w 0xf9c54386cb0c1e 0x11fc2408bfb1d82 0x1ac237824d1cea 0x298c2c347178b7e)) (q (w 0x58c312827b04f2 0xa3414487c102ce 0xb04317862b0bae 0xc2c3c286590ce2) (w 0x13543c1850b0ee6 0x1c5c035846f08fe 0x3b0602b83b29643 0x18a413d86830d9e)))))))) (q (q (q (q (q (q (q (w 0x168c33085d90dde 0x153c444842b06a2 0x142c237877b1882 0x146428b86f107aa) (w 0x1dcc3a885130d26 0x58c16d828c9dab 0x13541f38ed49dbb 0x3b24237847f0902)) (q (w 0x16fc590806b0e2e 0x1c5e13d86828b7f 0x1b5c1458359193e 0x2c860b4847f0902) (w 0xd6413d840b1ba9 0x11bc240828b1642 0x16fc0b48e1d02d2 0x16fe0358ec908de))) (q (q (w 0x1bd205fc0ed017d 0x63c31484110b16 0x32f437b8e8507aa 0x19fc5eb86831dc2) (w 0xb2409880bf000e 0xa245fd8cbf098a 0x11fc24083e704ee 0x1bde43e816308de)) (q (w 0xa8c0cb86651365 0x1bdc03549b3854a 0x16fe2df8d110b7e 0x1bde1bf80570761) (w 0x16fe23789af0b7d 0x3a8a590c1970b15 0x2ec24f89e70752 0x127a1d4c35d0d06)))) (q (q (q (w 0x1a5c078851d1d4a 0x1ad474f86cb0e06 0x95a64fc1c50dda 0xcb405485830b46) (w 0x14cc29a8093093e 0x7941578c9f16da 0x7140e48e9f03c6 0x5400b82811d36)) (q (w 0xea4001801906a2 0x1aa435a86c90db2 0x2fec37686bf07aa 0x11bc23f848107ce) (w 0x543598e9e802f 0x3c45d4869b0032 0x104424f85850176 0x120431280170816))) (q (q (w 0x1aa4734401788de 0x102c2038ec08127 0x24c36f86ed06ba 0x5c00280011c3a) (w 0x11fc2408bfb07ce 0x16fc0358ec908de 0x24e1f38d40802f 0x1df463188591dd1)) (q (w 0x24c20384110f06 0x135476d409389aa 0x39e419840a98efa 0x92c0a28e7a84af) (w 0x160c72686fa8503 0x71424f8243169e 0x540788e9f0392 0xea635a80030032))))) (q (q (q (q (w 0x14d633085d91981 0xeb454381fd0391 0x93429a8c630c16 0x2a43c146618dda) (w 0x1a5c1d48a230cc2 0x24c28c86ed0d96 0x1ac5fd80171d92 0x11bc23f848107ce)) (q (w 0x24e36f86a8802f 0xecc6a780a986ba 0x101c24f802f006a 0x127a1d4c0010816) (w 0xdfc02b8d4f006a 0xea43768a230d52 0x218c3b743a98002 0xea400b8a988cc3))) (q (q (w 0x12045fd84d507ce 0x16fc035846f08fe 0x18bc3cf4017930a 0x4d419846c98f66) (w 0x205a65ecc55193f 0x33063be88590c56 0x207c2e1858f0ae5 0x330666088151036)) (q (w 0x2c84660824d1ce9 0x33066a0840b0822 0x2d3a546c0ed1519 0x724121824d15b6) (w 0x1c8c3418019002a 0x14641d486ed07aa 0x330417e8de1151a 0x18ac3e94adb868e)))) (q (q (q (w 0x2c843c288631983 0x37566a0840b0822 0x373e13f8dcf1519 0x127a42dc86310b5) (w 0x540e28389053a 0x18a4341801906a2 0x146423786f51b9e 0x6400a81c4853b)) (q (w 0x216a70ecd470d06 0x6400a81c9048a 0x373c320868319f6 0x63c0cb86f5053a) (w 0x1b2c1ea86e51c3a 0x146423783a90dda 0x2fec3b78adb1baa 0x11fc24083e709aa))) (q (q (w 0x1f6214ec78308de 0x173c0c343a9944a 0x2b6e126860e90b7 0x175c3128b150ce1) (w 0x2c560cb8b210b12 0x5a6e7c4fb07b9 0x5e03585bf053a 0xa7626184f11a81)) (q (w 0xbf45468ab51d51 0xea61d487b2956b 0x26140dc8645002d 0x17ac11d860e802f) (w 0x245c3c14dd58c12 0x39a634987509c3b 0x1b0200bc0171d21 0x26e43284e7985f6)))))) (q (q (q (q (q (w 0x222a4dcc5ad14aa 0x2a4273dc21b042e 0x32846a046478c8e 0x3a16310864c9523) (w 0x26740dc85bf1531 0x1d422dfc84509aa 0x318a15ac1b9056a 0x18bc74b4a998bb2)) (q (w 0xa74205841110a6 0x261442280170ee2 0xcaa14ec1b900d6 0x1ac1268e7d193e) (w 0x1cfa64fc1b9002e 0xd3c3c08c0d1132 0xa0468a8c9f0902 0xad43bd84f10dda))) (q (q (w 0x261400b850b08de 0x146442284c309aa 0x16fc14e81b900d6 0xa764c2877a8503) (w 0x65c2eb8e3b1bc5 0x1dfa15ac50b14f2 0xad615a8c9f8c56 0x5c140806b0f0a)) (q (w 0x327c3c24de38372 0xd546da8ab49c77 0x146428b801706b2 0x378c17e8a8d00d6) (w 0x120414081b90b7e 0x1ae3b6801788de 0x1fa2140c277197d 0x168463943559262)))) (q (q (q (w 0x98418845bf810e 0x224a498c33f068a 0x29ac20a4ab585ca 0xc44449834294d7) (w 0x24c649882ed05ca 0x335a535c2eb14d5 0x26a4449865919de 0xca61758329112e)) (q (w 0xd1419f830f1125 0x285c4498a42861f 0x329244bc30f05ca 0x15840b94a4395d6) (w 0x102c5fe875099af 0x16040d14db588de 0xb0c16786c09bc7 0x12e4043899a9cfb))) (q (q (w 0x16742e1857a9d23 0x3a6e2e683dc9d2f 0x19c22dfc4b90b7d 0x16845fa4ea38bae) (w 0x13c46da8d409d4b 0x261442284c30ee2 0x1346a687749b6b 0x3b7a6a6c98d0236)) (q (w 0x162c3be829f1462 0x18ac24f877f10a6 0x4f40ab8d150ee6 0x35343b64ea988de) (w 0x11bc205849f01c2 0x315c1ee4d4d802e 0xfd41738ec18252 0x1e0c32a86590a9e))))) (q (q (q (q (w 0x1dec7548d4d0192 0x3504201840b0822 0x142c3b884f309e2 0x261442284c309aa) (w 0x16840ee4d4d9b6a 0xb1c1964db584de 0x21c25c81209d53 0x1dbc3178d4c9dab)) (q (w 0x22ae07d88aa9a9b 0x3b6e12d826503dd 0x1f4a76fc62f0ee1 0x32343e44ee58c66) (w 0x18bc3da4c8d910e 0x1f12774c1571dcf 0x1e22775c7b51262 0x18bc7754eed8c5e))) (q (q (w 0x378e6f186289dd7 0x1a8c314855f02e5 0x2fc34186730e1a 0x64164813105b6) (w 0x13cc43e82890902 0x353476f828104ee 0x2114261801708de 0x8bc04e40bf8f0a)) (q (w 0x12e1e2804b089a 0x16641ac8d3f0fa5 0x4c63e4846f10ee 0x14f2386ce330ea1) (w 0xac43144d3f8292 0xa2468b86830abe 0x3b7a158c4810516 0x18626a6c0bf0e1a)))) (q (q (q (w 0x1f12719c4610b42 0x137c3674eef9466 0xd1c2df8ef18eea 0xf142cf8d389de7) (w 0x3bc404384b90792 0x195424083471de6 0xddc3b6878310ce 0x3b7c41480ed0936)) (q (w 0x267400b846f0ef6 0x135405f89851a9a 0x1b3c2404867908a 0x1dba69cc4df08de) (w 0x1684236486790ce 0x2062778c3c9078a 0x3ba47754ef38c66 0x2b32774c0171dda))) (q (q (w 0x120400c81f90562 0x3b443e828908fe 0x3ba413b82811052 0x2fc00b846f133a) (w 0xa766a6829d10ce 0x414158c2d11971 0x11bc2408ee9806e 0x323e64787e69dd7)) (q (w 0x126a776cef30f89 0x353405f88291dd6 0x1e14433829d08de 0xc3c5038a16817f) (w 0xbec11f8330853b 0x219e1288726861f 0x2a346a6c2170345 0x16ac2b24eeb9a8e))))))) (q (q (q (q (q (q (w 0x3bd641c87709de7 0x38ca77bca250f05 0x1dd413685a11936 0x29742a38545193a) (w 0x1df43bf886317da 0x325c0b086330ef6 0x3bd41758493163e 0x151e09e8e690f06)) (q (w 0x151c3bd83290f05 0x1ac4c2899d1dee 0x378a2a3c76f0ee6 0xa8c15286650606) (w 0x18a42bf86f4930b 0x39cc74a82b30c8e 0x75a323c6390cd2 0x2b8431446f5809a))) (q (q (w 0x167c44981de94bb 0x75a570c17f19de 0x62a5f6c1a900e6 0x378e0eb81dd0b3a) (w 0x31ea008c0110d05 0x34e423e4ef78972 0x19dc37483570712 0x68c35786b50d96)) (q (w 0xa9c2c1821b0072 0x34e6237849f107e 0x368a77cc3510901 0xd5c2404da386a2) (w 0x68c35786cb0cee 0x18fc20685830436 0x223c076866f1bb2 0x126c01b801705fa)))) (q (q (q (w 0xd5e05f882908de 0x5c23783591d19 0xd3c758488f9d5a 0xf9c44783d49d5b) (w 0x146428b8481108a 0xcca447c46f017e 0x3ab44474efb83e6 0x151c23787510902)) (q (w 0x3a340a08eae911f 0x12046d183e707aa 0x1cbc3be4e8d908a 0x3940748e8c9d5b) (w 0x5c237888f0ea2 0x2fc28c85170a8e 0x145c00b8d38911f 0x2fc17e8a8d0a32))) (q (q (w 0x3a362f0866a9a73 0x3b52756c34f1d59 0x28d43bd877511b2 0x12047568771146b) (w 0x223c05f851308de 0x187441d4eaf80d6 0x240411281d69dfb 0x325c03988ab035a)) (q (w 0x1e0c3be800f02fe 0x76a77fc0cf0192 0x6820d8c1b10b26 0x18742c5883b05fe) (w 0x1f041be8ca50bb2 0x1cc74b87c30362 0x1f14007817f005a 0xe941a78eff1296))))) (q (q (q (q (w 0xd1c06780c9002e 0x17020d8c46f0902 0xcbc50088d105aa 0x12c128877f06ee) (w 0x34543c082f50c66 0x6b407d813d02aa 0x21c63d85bf1156 0x1dec3ba8889001e)) (q (w 0x26740d887710097 0xf9c37686b50e32 0x33c4228481068e 0x151c2378eaf0192) (w 0x2fc28c85170a26 0x1202652c88f00d6 0x2a342378e979b46 0x3bc2a380bf05fa))) (q (q (w 0x1f8476a88049d5f 0x4f45188d149dff 0x16fc04381230f02 0xd1c3bd87751112) (w 0x34e40708eaf0902 0x14644478ca505fa 0x151c23785130a2e 0x2972447c06b017e)) (q (w 0x28c6237863909ba 0x1ac2378ead0901 0x6c473786ae94bb 0x21141f38d97133a) (w 0x297405f846f0902 0x3bfa0d8c06b0a8e 0x3b544a5499d8e5e 0x26742ac8a350f7a)))) (q (q (q (w 0x3794197499d81c2 0x19bc2f289bb1aea 0x6844da432f8aaa 0xcba331c2ff0cc6) (w 0x155431486631196 0xf9c0788b6d0176 0x1a643588dad09ae 0x4f429f8b4b080a)) (q (w 0x267429884d70976 0x11ec422848107ce 0x38459580170926 0x20a4237849b006e) (w 0x41405f8547111e 0x1afa078c1b100d6 0x12c38a877f0706 0x13cc26f87710c66))) (q (q (w 0xd1c237849b017e 0x21142408c0707ce 0x6c407880c9019e 0x151c237888f00d6) (w 0x18cc3b2404b817e 0x1bcc67f406b8eae 0xd3c3678be5123a 0x1ac45680e506a2)) (q (w 0x126c01b8b2b06fa 0x151c447882908de 0x2402035c04b017e 0x1d42078c2f5116e) (w 0x3a4a0d8c0151d26 0x2ea434482d51c8e 0x126c01b8677144e 0x12c0d8432f88de)))))) (q (q (q (q (q (w 0x1ac42283e7065e 0x2fc2a3888f1052 0x1d42035c8ad002e 0x12c414806b01ca) (w 0x151c4478357111e 0x7f4143404b8ede 0x19ac6ce832a80d7 0xcbe229854e8363)) (q (w 0x199c1d9860b0895 0x4dc195802f028a 0x7f40f981fb093e 0x5cc6d186cf024e) (w 0x213c146827b04f2 0x12c00b846f05a2 0x1a8436586f90a26 0xf9c1ea86ab0d9a))) (q (q (w 0xd4405f85190a2e 0x279c4384127869e 0x1dcc349829d01c2 0x1e0c289846f024e) (w 0xcaa093c0bf09e6 0x393467d8137953e 0x9e400c8a231d0e 0xb44427828d0c42)) (q (w 0x49c4448c410ee6 0x12c26a83e70dda 0x146428b85130a16 0x1dec42288ad017e) (w 0x28c2093c0bf0a26 0x7ee1a786cf04f6 0x335a093c1270ee1 0x193414681fd0032)))) (q (q (q (w 0x1784305435785a6 0x64761810e8897 0x2cb47588be5002a 0xf9c1ea804b002e) (w 0x1d4405f85190a2e 0x211409384bb915a 0xc12093c0170eda 0x1a9c368864706ae)) (q (w 0x137446086cb0dda 0x120410f86391ca2 0x11bc24d887b081a 0x5c237882708fe) (w 0xd5e093804b017e 0x323226bc1570539 0x151e2988c8f053a 0x191e2378ee90935))) (q (q (w 0xdf477684d70ee5 0x1ca443b44d781c2 0x18cc1e487d50fa6 0x1f2444380871d22) (w 0x191c26b854702ae 0x20a4070849b06ee 0x12c05f801708de 0x22b41a38357024e)) (q (w 0x39c415844d78a62 0xd4401b83e709be 0x20a4237849b069e 0xa322a3c04b024e) (w 0x2f5c0878019064a 0x11bc75b80e51d56 0xac433d803707ce 0x2fc2a38037109e))))) (q (q (q (q (w 0x20a4237849b0096 0x2f9c7344647824e 0x3bb477284df053a 0xf9c1a88d9706fa) (w 0x11bc24d80e10a62 0x43c09f873c8cc7 0x4c425e804d010a 0x11ec3ac87d50f92)) (q (w 0x126c1bb83470926 0x13425e413188de 0x1e0409e85a1021e 0x1d443c1829d0eea) (w 0xd1c249847b0262 0x126c01b837701c2 0x85c55e413188de 0x1ae43688304853b))) (q (q (w 0x2b240fb8641097b 0x399c30686690cde 0x32446d68405081a 0x191c33184df0262) (w 0x20a4070849b006e 0x49c05f801708de 0x135c45683e706ae 0x362c0c581d88263)) (q (w 0x135e0b9828a86af 0x1dc409884e70ef5 0x1834613866e8263 0x2112323c405081a) (w 0x151c24041318262 0x13740fd454788de 0x11bc31c8e510902 0x281c50b8bbe83f7)))) (q (q (q (w 0x7ec3cd8a4513aa 0x2fc2a3878b02ae 0x3843c48ecd0096 0x4c4414846f0936) (w 0x7ee26a8127002e 0x3b2402582b10901 0x20a4237849b006e 0x36b2158c131024e)) (q (w 0x22643cc8c910c8e 0x55c24083e709be 0x7ec3c682b10f16 0x1e2476680bf09aa) (w 0x11bc24d803701c2 0x49c00b81311052 0x5ca093c46f08fe 0x246c3c941fb83f2))) (q (q (w 0x5c098846f024e 0x18a46ca86f2824f 0x261415186b70cca 0x9dc237849906fa) (w 0xac61f183ae8263 0x3b43418da307aa 0x5c098849f1df2 0x12c093846f0502)) (q (w 0x4c605f85190a2e 0x1ba431485810711 0xa9415186b50cca 0x151e28c8499130a) (w 0xa2c1f3801911f5 0x151c24f80ed0902 0x5c28b85190262 0x2fc237828104ee)))))))))) (q (q (q (q (q (w 0x3b4200bc1270096 0x1a0c49b86bd0606 0xa2c739801903f2 0x3b424083e71972) (w 0x41400b89151052 0x2fc237828104ee 0x1c3200bc1270096 0x11fc09380170976)) (q (w 0xd941e2401788de 0x3ec06c404b88b2 0xf1a05fc0c10012 0x2146da40d98746) (w 0x4c62fb8616824f 0x22a2140c5d91385 0x11be0438e910b42 0x325a25dc1570651))) (q (q (w 0x76c0ef82231202 0x5fc043859f0a8f 0x198e4ae89788c8f 0x1522332c07b1a49) (w 0xf5c1ec83f50a5e 0x151a344c72d0caa 0x2a7c225454782fe 0x15d40138ce48d43)) (q (w 0x1b3614a80278aee 0x1b3e2ee819d0b0d 0x168a386c5b31b75 0xe6c6b647298bae) (w 0x183c204860a8f37 0x167433285469053 0xd8c2bd46659916 0x8ac33845c58b8a)))) (q (q (q (w 0x240476d85f503ba 0x4da422c29305ce 0x8fc225413785fe 0x221e02a810a90ef) (w 0x175c2c6488981d2 0x223e1be88d08b1b 0x6da454c01914c1 0x137445248ad8446)) (q (w 0x157c24048c189de 0x24561608a668abf 0x247615282171595 0xf1a4aec45d0aa5) (w 0x28ca4c2c04d06ee 0x2a4a4cec1231b66 0xe1469e49c385ea 0x289e0cf88fc940f))) (q (q (w 0x19b22c6c3770b19 0x37b40b94a318c3a 0x28d633f8e4c9467 0xf7252ec2f71cf1) (w 0x2a4e2298a6788ba 0xa3255ec5cd0ca9 0xe144d14b2d8026 0x9246bc4b4b81d2)) (q (w 0x2efe0b38ee096db 0x301e24e80e11921 0x24fa60dcc1b0621 0x53456c493f829a) (w 0x309e160828c829b 0x1c4a645c5d90f01 0x337436b4c8d9dba 0x17bc30c4c8f851a))))) (q (q (q (w 0x15cc42d85768bdf 0xdac0c2857690b7 0x32462f88a1686d7 0x26c2652c06319e1) (w 0x18744d64cb99a26 0x33762308eba99af 0x22a672c0e91919 0x3ac3b84cff807a)) (q (w 0x349609e81089a27 0x20ba69cc4f108fd 0xd5a0fdc87d03f6 0x83c6464357834e) (w 0x17be22785ee9a7b 0x191e3c586470eb1 0x184a6bac5c907b9 0x6342c64d9d8bee))) (q (q (w 0x19a417c89ba8b1b 0x163c2ba4db58cda 0x37b62188a869b77 0x2a1a723cbbf050d) (w 0x14c0864e5187ca 0x39c61fa872c9cdf 0x195273cc2bb05e1 0xd4433f4e719ce2)) (q (w 0x3aae333860c9d27 0xa1a756c23f1cf9 0x15c0e34eaf82c6 0x8e01183fc9d63) (w 0x1fec4a71bb9 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(8,224859053506566),(11,712789),(13,62871669684270893737582734),(16,65289816597521516652134553),(17,13221855373),(19,8560320691077555454101),(34,972869339471618183),(37,68010047270111171421732997),(53,490925348289396781),(73,2662693),(75,539804728798110070748749037703),(77,8265100717857529208985),(84,10810242428942808555524),(86,7047444454062500708488),(87,9335137989218249908424),(95,954863736451145863),(108,4706088545150464936051577227116678),(109,116560313385109),(111,55531042119757),(120,76471531784143406464417855),(128,117657945956485),(138,9664471073),(147,1085478022457639057),(152,8892393607403165581487),(155,572024227247915055),(166,53329065615377),(186,68726725025851),(188,8560081978854747472005),(216,7423676388582859890083266424193084),(218,69520245214845237038596230),(224,8412530502476195242009),(229,1080973868241920017),(230,117110606307481),(231,1013430876934627488),(243,220455974060076),(253,10773348929249242054660),(268,30239925592079),(270,8117540287063462060180),(282,1080917243191697440),(299,14905541204448215695392),(307,106115355779217),(308,132504104681649),(320,572024780225306694),(332,869294245563105428),(334,123617351082568498106777639),(344,418877101442646084),(346,9408294393386876985385),(375,1139543211641315501),(387,1432213955031851062),(388,4648867771589467684908),(389,106115690905654),(390,869299194304921649),(391,508942495712141344),(392,140200686117036),(396,140200551833772),(397,125906229297285),(404,9335065917328211648672),(407,8892344075504718569632),(410,4612194984565687156772),(426,76774168810667520975085650),(427,574473093752453557095543177385),(437,1044961021121699973),(440,990909029500002437),(461,62127776063527),(462,963883583378350217),(468,9372085481522493653044),(490,224306412503116),(510,1139534415213011077),(519,38387453479846891496267846),(522,1085473625820594345),(523,572019280922140745),(526,140201759989950),(542,563003284902903825),(549,572019282331172911),(567,72846082571931021915398279),(605,9335065917328211648665),(606,2361467000100808409132),(607,68725181653069),(610,30240126869509),(614,4685896383670841393178),(619,88255274419400942658322436),(625,436895898468458528),(655,572019281391935567),(666,1000293939306824141793743487026),(675,9335097462316812542088),(683,10883822211064196644870),(685,30226134187202777844858884),(686,4501496501875354517541),(687,454917993894920229),(695,1139534415213011140),(710,1044962114592628775),(721,307043285955912527111399260236),(735,8892344063958235553945),(738,8892375604549394178212),(759,8892375605649040023728),(801,1783487578738401321),(803,626466878298031264889001279512),(804,3763586205431351590988),(816,139102986444852),(817,4612194984565687418948),(818,9335137994713458876569),(825,213856219611140),(826,53332622876704),(827,216055242866692),(828,1787951593732325385),(829,69825297104947),(830,213858904293420),(831,222652312633348),(832,3318039),(833,224851335888900),(834,59380406575172),(835,21762140573662811898560516),(836,628950013370527904749504364758),(837,3350793),(838,22541666271239),(839,1139536062668251304),(840,3318029),(841,106113677860960),(842,3186967),(844,3252503),(846,9371635122109512581172),(847,3350807),(848,572024230469533743),(850,3219749),(851,3252517),(853,3350821),(854,3186983),(856,3252519),(857,3285287),(859,3350823),(860,216057927548972),(861,14646976032994075500562),(862,217707194990636),(863,213861052039244),(864,222105241501740),(865,224854020571180),(868,98964502659124),(869,216060075294796),(870,8560320691077555593380),(871,508963389318815791),(874,3350847),(875,59380406329385),(877,2761029),(878,3252549),(879,3318085),(881,3187015),(883,3252551),(884,3318087),(886,222657145061452),(887,218259904036963),(888,217709342736460),(889,224307217989731),(890,792726454291169289),(891,391853304319385607),(893,69826370846779),(894,3318097),(899,3318111),(900,140202833862860),(902,37783101318059662709833774),(903,13429788191944442880044),(904,2213848004917117108228),(905,2213848004917117394950),(907,1842001388075270148),(912,8892362091552025682056),(915,35737685065760),(916,591772819648234395010685583436),(917,139104127516845),(918,1139542662422692044),(919,125906229469332),(920,959350843269857414),(921,117108257235078),(973,279805279438555332391464910852),(984,8117378108542367334452),(1041,463922444504809545),(1042,463924093772251215),(1043,69827377741886),(1044,62129655373872),(1045,33853944789827131569438764),(1046,69825297276990),(1047,4026982453),(1048,463909248217432086),(1049,463922444504735766),(1050,68725987065881),(1051,21103522817663573781386730943262277636),(1052,47832447057945),(1053,572024230469492798),(1054,12483518613),(1055,572017629976780822),(1056,51682885394454),(1057,34088551882774),(1058,5172640919437395281455891463962760),(1059,69827377725500),(1060,1013428127551529110),(1061,972894630990479493),(1062,8412674674845252124825),(1063,4362510386),(1064,5570568245),(1065,60480052568134),(1066,8006697660041149349940),(1067,990910679572979865),(1068,139104396026076),(1069,76473118411307575420452996),(1070,8117432151737895780416),(1071,192970331111500),(1072,7969862718693315772512),(1073,139102986444981),(1074,8117382627535962505240),(1075,508942495577800721),(1076,977365238222061640),(1077,977365238222078024),(1078,123705863905344),(1079,64987179143083960426365063),(1080,1499238),(1081,835638),(1082,454910297179234340),(1083,572019282331312175),(1084,8006751703236677795904),(1085,69827377872990),(1086,3691421732),(1087,572017632124526614),(1088,968384434159108228),(1089,6510256196),(1090,990910679573176521),(1091,40133852315655),(1092,47833654960135),(1093,69827377872958),(1094,8449622213886123122823),(1095,4685981958111746515017),(1096,3172948079714691497988),(1097,106115355779241),(1098,30240126607365),(1099,1139516820879122592),(1100,8892344074403931488409),(1101,76471494575357099667488800),(1102,96113661366432238636785710),(1103,7379386762146062336052),(1104,1139543212245614780),(1105,8855126288044705611828),(1106,3320765255823988736044),(1107,117110606307475),(1108,382838957232398341),(1109,855784545856987271),(1110,1035927981732978822),(1111,55529901023268),(1112,8560262140434176327816),(1113,1139543211641512124),(1114,571992890495336480),(1115,855784546259771542),(1116,9297843613625530097688),(1117,6641553030194527731764),(1118,7895931627206777421888),(1119,8892375584755768656008),(1120,37782363340203724858834988),(1121,9335137999664684245200),(1122,9335065933273479381197),(1123,5704810547),(1124,139103322153148),(1125,572019281996005438),(1126,1144019321397624999),(1127,8302007725051375820960),(1128,572019281996062790),(1129,9335137996364538290345),(1130,4685909891719199383574),(1131,118207768879236),(1132,100615582834820),(1133,8892235973167320187016),(1134,68727664771125),(1135,69827377766453),(1136,55529364168745),(1137,88515048603696),(1138,574469467639149514019320365081),(1139,7969898751338826875025),(1140,79169199677481),(1141,571992890495352870),(1142,1044961021927170212),(1143,5570527285),(1144,201766424133708),(1145,33854018585810625662386222),(1146,572008834085085206),(1147,38387195238940657437827113),(1148,900803498021822473),(1149,3320765255821304053764),(1150,2140029502323630850052),(1151,9298240004618901356740),(1152,139100905971886),(1153,68727664771137),(1154,32989040255012),(1155,139104395690157),(1156,292766964148019217),(1157,572010484829143110),(1158,34088551882790),(1159,463926291520200745),(1160,68726255394893),(1161,454892702644117542),(1162,869291495843684413),(1163,69827377856604),(1164,571992890495377446),(1165,6510256210),(1166,311980235037594166445973274646),(1167,8855464076159572877366),(1168,508960090381426720),(1169,76171219038349435975893196),(1170,4685909891719534927897),(1171,563017031214399533),(1172,97311141625888),(1173,38388007008284184792236081),(1174,83015275585544),(1175,508960090515308561),(1176,1148557006153785504),(1177,114905475416096),(1178,8255144021),(1179,218254266122244),(1180,50583239565348),(1181,76171219038349435975631020),(1182,1085495065357181009),(1183,436871705521209361),(1184,328801260268757017),(1185,8412616116498780954676),(1186,68725651284021),(1187,201764276387884),(1188,10805764121),(1189,8412616117598292582454),(1190,563017029805252677),(1191,1040433780048076967),(1192,477901680581208801499799199793),(1193,4169401049959085973529),(1194,1026930671908069381),(1195,8254881845),(1196,463901001477644326),(1197,68726725247061),(1198,8892344074404938490016),(1199,106115557138606),(1200,68725651431484),(1201,563000536661000252),(1202,9194176537),(1203,8412674663849263308932),(1204,900799097895395409),(1205,122602056810528),(1206,247715573369208839),(1207,40134322102277),(1208,30240126844950),(1209,391851654179504150),(1210,1044961021926867077),(1211,47833453846550),(1212,563017031214735452),(1213,3726571094801937383449),(1214,68725651243059),(1215,68725651243061),(1216,109953914503193),(1217,9371909852130196578344),(1218,8560226109437797523465),(1219,8389042226),(1220,563017031214342189),(1221,574473094970082794893888102536),(1222,8301940149613870915732),(1223,131947905556553),(1224,130299712094256),(1225,127558718095469),(1226,68723839205401),(1227,88515048620092),(1228,59380406312996),(1229,72846082639502610793832584),(1230,7969817686545534091396),(1231,1085498367650930864),(1232,328789163828887577),(1233,495452589698629654),(1234,869299193835159697),(1235,1148524020469334161),(1236,139100369068205),(1237,508946894765105169),(1238,572024230469492830),(1239,8389304402),(1240,106115691372716),(1241,8275537585286510760625446454632470),(1242,60480052568102),(1243,1026924081684324520),(1244,6678387956154769383516),(1245,38387490413869084560539692),(1246,55312156700034667538595903),(1247,7969961830870668173448),(1248,1148550409084117152),(1249,106115489062945),(1250,8302025743848334500000),(1251,9335065929974206242976),(1252,8892344075504450134176),(1253,8892344072205848141984),(1254,563017031214735420),(1255,4381525421418350378099866277691536),(1256,508946894630887441),(1257,869299193432563872),(1258,1139543209829392544),(1259,463926292795432998),(1260,56630687752199),(1261,121504558719036),(1262,869298094457749649),(1263,103366240837765),(1264,463922444504735782),(1265,139104396026044),(1266,8855473099851636269140),(1267,463918595878494230),(1268,972894630655205529),(1269,572025879736934494),(1270,9335065929974206136480),(1271,8892402626148500578480),(1272,8302021240249378193558),(1273,360328106927792145),(1274,1085473625350774944),(1275,508966136420106257),(1276,38085295888482371839295534),(1277,495452589698654246),(1278,100615380787239),(1279,32946549349750620708782124),(1280,572019282331623472),(1281,1080943079768596521),(1282,69827377725505),(1283,31133160660864922755940356),(1284,56631627399206),(1285,557139516457718221803860828308),(1286,7969952817076222886035),(1287,8855391997672062066729),(1288,72846304040972138493051015),(1289,8855337958878606925848),(1290,1139534415280119956),(1291,139101174472878),(1292,972894627433619589),(1293,1139538814199103685),(1294,1135007166018068534),(1295,1135033556780195901),(1296,1135017062092513341),(1297,30226466255621554296102916),(1298,139101174407316),(1299,255033179546521786635035754500),(1300,968391031027835033),(1301,250093509938992619872183500836),(1302,8486403092793753395252),(1303,14647138180724011745284),(1304,69825632911422),(1305,30225285519868054475153412),(1306,38385793133245025526792196),(1307,824251651749724292),(1308,8892344075504718643407),(1309,9408924968811891458255),(1310,9335133490567028867285),(1311,508929300297359377),(1312,454896551270432809),(1313,88859848212345678522023959),(1314,1139534413736370321),(1315,8117526740522062389318),(1316,553998283530739753),(1317,4612194980714644938793),(1318,4169401060404647960601),(1319,12617949317),(1320,9335079428127093751968),(1321,14315051745353585434628),(1322,563009333827960868),(1323,3136320334185749331972),(1324,508960089106317320),(1325,508960090381459488),(1326,1819489987813892140),(1327,508963389318750249),(1328,46733808074805),(1329,31131979875570177766735876),(1330,1787959290313760772),(1331,1085491219885859022),(1332,4685981958111746252841),(1333,9408979020801700700329),(1334,69825498669118),(1335,1837530776884428881),(1336,563012082607079492),(1337,1139514066328076320),(1338,508967237811044429),(1339,16980082781),(1340,495452590638030889),(1341,3173083187703512612868),(1342,4648863265240792809516),(1343,19042611016973841802141704),(1344,508942496047636512),(1345,9798975495),(1346,7121280982050014674960),(1347,37480722248671019093557292),(1348,6174761045),(1349,30238717452307),(1350,47832917008403),(1351,34088551653395),(1352,237713202851774116047855476780),(1353,132506252427473),(1354,69825498669088),(1355,139102985388084),(1356,4685981958110337048617),(1357,45633893752854),(1358,508960089911697440),(1359,69827176046639),(1360,35737148137504),(1361,1067478469435760805),(1362,117110136283270),(1363,33853944789827131569438781),(1364,463924642386993193),(1365,65289669037080275546341511),(1366,539807146797449369332682391687),(1367,1139529467276402889),(1368,68725651243067),(1369,69822679752751),(1370,1139516821281841321),(1371,3726625152843020312601),(1372,247725470047715335),(1373,130299712094288),(1374,139103590645965),(1375,53332018855968),(1376,572025879736918076),(1377,1761334),(1378,40134926139417),(1379,8389361723),(1380,69825296998447),(1381,4648867771589669011500),(1382,30224768984008543076139012),(1383,72846488431829686724542526),(1384,33853465129440271045066768),(1385,360328107062009881),(1386,9408979020804653588671),(1387,33853243727977340482420752),(1388,22542136057873),(1389,508966136890007593),(1390,37480832969667857997201452),(1391,37480832969667858198544433),(1392,8449514115399096279176),(1393,167679415926828),(1394,33852284393686771224117264),(1395,2576143337577404545406726624821264),(1396,1761382),(1397,56631425687559),(1398,307042983687456031321362907180),(1399,1761406),(1400,981902929958609095),(1401,178671847522308),(1402,25390246441303524050518020),(1403,14429241398),(1404,22542136057861),(1405,118209714831414),(1406,4685936903971114770473),(1407,30239858483222),(1408,247725470584791078),(1409,56631627227183),(1410,68725651152941),(1411,15053047628335000698926),(1412,68726255427661),(1413,68725651284027),(1414,59380540940324),(1415,3726656680789526233092),(1416,68725584339004),(1417,11953868506667541897220),(1418,9408839333338694475817),(1419,139652406165606),(1420,9408924972660920287408),(1421,59380540940356),(1422,14610258205025279508553),(1423,139101174407332),(1424,495452588557656105),(1425,787368252881775604444546121774),(1426,29319882625419318772744236),(1427,69826371149918),(1428,69825297104955),(1429,69825297129531),(1430,32988905676805),(1431,30829748465705265861550086),(1432,572024229395554336),(1433,56631627014151),(1434,35738289135648),(1435,68726255132717),(1436,572025876515348512),(1437,563009333827764284),(1438,108312969494662),(1439,14942047364883322912774),(1440,454889953395154949),(1441,2029367050631890780169),(1442,118210385412150),(1443,7822068058931142991945),(1444,972895727079120967),(1445,495452589698260999),(1446,972895723387936791),(1447,1819489987478298665),(1448,571992890025566240),(1449,50583642480708),(1450,454903699236519941),(1451,463901000940683272),(1452,34088820334614),(1453,463926292258414633),(1454,67103352950408151892246566),(1455,8412688192242478907524),(1456,7969952816526467080339),(1457,53332488609824),(1458,68725987065888),(1459,68727664812097),(1460,1824027674583752780),(1461,1783495277937418316),(1462,2292073234949162710815533139550214),(1463,121502545199136),(1464,70125667467949770584162437),(1465,562985690770808864),(1466,574473094970082794893887996036),(1467,72846340893919642727358599),(1468,84023517582450822507331602),(1469,586853704731496090487578239174),(1470,574473094970082798742581878982),(1471,972894630655205523),(1472,463901001410486308),(1473,67103352950434537419497510),(1474,126452360945775),(1475,77078319244940828349309135),(1476,139104395894989),(1477,463924644064911433),(1478,563005485335814217),(1479,1067478469435760772),(1480,12027664488512367419431),(1481,277331515718200808123054522372),(1482,463906499438460975),(1483,463901001544548359),(1484,2089231806845254059076751080964100),(1485,56631426162767),(1486,14462814868921438027822),(1487,999917878961823879),(1488,55531511914501),(1489,563017030878896181),(1490,123709890928846),(1491,33853944789819433645621292),(1492,1992356458997280194564),(1493,53332622876737),(1494,571992890830938144),(1495,100616454529047),(1496,104465885880343),(1497,4219246337850592347589356008120452),(1498,8302034751047723458720),(1499,1035950524204638342),(1500,905307647540011140),(1501,1148541615004565708),(1502,7969898762884168753285),(1503,314454301432251563378183651334),(1504,55531511914569),(1505,454910296508121096),(1506,563017030409134125),(1507,508960090515644448),(1508,7969808679346279424133),(1509,689131017068421254),(1510,508963389319012425),(1511,1148524020469432480),(1512,6235720156976914792583),(1513,495452590638030895),(1514,972865490711117959),(1515,30226281806193013062418436),(1516,37936372719621),(1517,121506840191070),(1518,2576145822525718206518734099038252),(1519,508960090515800137),(1520,131403518713964),(1521,999917878961578119),(1522,1842020078028251140),(1523,232759931426677612220204130308),(1524,161084493905996),(1525,120960776314949),(1526,6494042136800291659911),(1527,1031445275377049801),(1528,1031448024491663561),(1529,1139540463198052540),(1530,8892393620598513279152),(1531,563000535318634528),(1532,8892344075503443116185),(1533,6376087637),(1534,391858252256043033),(1535,120960776315013),(1536,53332488618009),(1537,6509764630),(1538,53330676228118),(1539,55313042229327396019560530),(1540,1148550411030347951),(1541,1013430876733087897),(1542,8892344075504718184593),(1543,8302025743298712903840),(1544,1148548761964372158),(1545,1148550411231813822),(1546,4362526773),(1547,7933005268139210096788),(1548,1031443076219478164),(1549,1148557008569901247),(1550,8707908163812835532964),(1551,8302034751047723122833),(1552,118761551667348),(1553,436884902143926289),(1554,572025878461554743),(1555,12684009508),(1556,8302007727800557535380),(1557,1080994217999245484),(1558,8191327264457945718919),(1559,68723839262773),(1560,1139543212447015076),(1561,9335137999112780685444),(1562,328780366661992465),(1563,4686035998007800373303),(1564,279804977871408416812245041188),(1565,1139528917520589001),(1566,91813382119446),(1567,70126220906298579530875015),(1568,8302034753247350628505),(1569,35738289143833),(1570,68723839320089),(1571,1139534415481462938),(1572,572025879736934462),(1573,8892393620597372362921),(1574,8449599694788474871961),(1575,968373436022988947),(1576,8560158541147924627616),(1577,35738154827793),(1578,571992890830938160),(1579,1148541614803345562),(1580,118761551700173),(1581,563017031214440493),(1582,571992890495352854),(1583,571992890495377430),(1584,1135039063399170237),(1585,508967236401635369),(1586,8892362086054467592393),(1587,1049465172316979241),(1588,53330676531260),(1589,67405584369311056089612424),(1590,534855084371945943980223701127),(1591,77077913403062605470744752),(1592,990910129817165977),(1593,72846340934460285912645768),(1594,35738289086496),(1595,1031441426146336915),(1596,7969898751338826875015),(1597,7969898763983680381063),(1598,13503584177088541343783),(1599,1139534415280120004),(1600,139104060448981),(1601,117110136406169),(1602,292763115588943889),(1603,1144037465621381325),(1604,97311141642300),(1605,131949919068263),(1606,270245117787709446),(1607,9335043348743948935204),(1608,9335138000214372655293),(1609,423386197419933718),(1610,99516071190662),(1611,125906699329705),(1612,1085494515534733448),(1613,591805464962424588981524570308),(1614,125359158239381),(1615,2089062),(1616,38386715538020300621275180),(1617,8707908163810620702888),(1618,2751668241),(1619,83569393803297),(1620,563003285440069692),(1621,69826371084375),(1622,901253294632539205489865859109),(1623,123709689569481),(1624,139102986428590),(1625,792726454291046533),(1626,563017029805056045),(1627,7859218291844841676948),(1628,9334921801040758481065),(1629,1013428677710029001),(1630,4685891865225860669488),(1631,391858251249369095),(1632,140200618278976),(1633,72846304040972138493558980),(1634,7859195780443304616061),(1635,117110136447109),(1636,968391031363379333),(1637,68725987065921),(1638,68723839320096),(1639,4362280982),(1640,30830486416546749686530052),(1641,3006791),(1642,9335065929424987136153),(1643,572019281996046430),(1644,1031442526463664276),(1645,139104060407869),(1646,9335137994716411928752),(1647,490936345016475718),(1648,4686022496006085025847),(1649,140200484135007),(1650,26296350424623101465796631),(1651,1013416031782568089),(1652,1148524020670898357),(1653,572025879535558743),(1654,7859218305040390627481),(1655,1031430430090764457),(1656,1677860872),(1657,9408839381170336399440),(1658,1031445275242733716),(1659,1044961021658767556),(1660,1139534415078301844),(1661,38386900045993434027507756),(1662,572010485164728352),(1663,7379382259649973657732),(1664,8892344074404737130656),(1665,4685909891720273322016),(1666,114905475432480),(1667,1080994217999302833),(1668,7969754636150751002757),(1669,9335137996365679403184),(1670,8892344075504449691793),(1671,1139534415213011092),(1672,55529028624425),(1673,100061396803607),(1674,123705863905296),(1675,55528894382085),(1676,463893304023654407),(1677,463901001544704022),(1678,139101979844796),(1679,47833453633555),(1680,463918595274121235),(1681,33539064520742),(1682,10804731926),(1683,495452590436966473),(1684,495452590638293065),(1685,47832447000584),(1686,139103322218702),(1687,8892344075504718618825),(1688,6644531285),(1689,10846928735012546469897),(1690,423386199231766547),(1691,8560113501852780404871),(1692,5704925261),(1693,116560313360519),(1694,788162923695775750),(1695,53332622934081),(1696,4649011904371877331020),(1697,121502545084448),(1698,508962288800735305),(1699,47832447107091),(1700,563017029335531597),(1701,13503584176538181550119),(1702,10847144917140509089798),(1703,88255274414892394825711620),(1704,7969961813278951940243),(1705,423386197419933721),(1706,8301994206003069091976),(1707,53332488618001),(1708,68725986893841),(1709,68916889244805179399897220),(1710,139644487065687),(1711,139652338819167),(1712,139646366089276),(1713,4027015221),(1714,123709689569425),(1715,53332622811168),(1716,1008928926910300366),(1717,1080990362929848399),(1718,30829305680793252013326340),(1719,1144037465621504206),(1720,70125593703468927116034120),(1721,18611017558423014092934938014148599854),(1722,1139543212782469326),(1723,8412679160296561352741),(1724,17531416839961858464342022),(1725,72846304000435343800713412),(1726,508967237542551600),(1727,14905261978522136944672),(1728,436896997912944708),(1729,495452587550883862),(1730,495452587550908438),(1731,572013781216305199),(1732,55528894382121),(1733,1044931881915957381),(1734,8302025743298779947161),(1735,71939646596761015184359593),(1736,67103352950436192794558599),(1737,572024230469533775),(1738,55531042127945),(1739,572004986935435337),(1740,454899300049502253),(1741,1783478785128718412),(1742,8892393620597372477615),(1743,68725181481013),(1744,125906229338245),(1745,27203967239142594794635270),(1746,66498890031625530464845957),(1747,391847256133115929),(1748,572025878663061566),(1749,391853303446970393),(1750,30830929165428868883472390),(1751,3800484190580187258921),(1752,463901001410486280),(1753,972865490711109768),(1754,314473646016437503046470606892),(1755,53332018855953),(1756,29017540449518823783596048),(1757,1085497268072390820),(1758,3800484172986658979881),(1759,4685972946511357853718),(1760,8301994206003068993669),(1761,7969952794534355206277),(1762,8302025743848535761041),(1763,1071984270166507591),(1764,391843405828792327),(1765,391851654179504153),(1766,549493036447842323),(1767,1139534415615606988),(1768,423386199232012307),(1769,108312298430598),(1770,906210194089666827543739220009),(1771,28715308994614063085436932),(1772,572008833883758630),(1773,391851654649405465),(1775,16782821947026167265237107175562993670),(1776,4685936913316963606569),(1777,596741507091464576815783280772),(1778,55531914371117),(1779,70125630574459423940616337),(1780,31131795439656287464644612),(1781,436884902143983641),(1782,2515298598248603998723620597235756),(1783,17531343052985563626119172),(1784,68726725238869),(1785,1004372540053184550),(1786,463904850170945558),(1787,328789163828871193),(1788,38085295888475773427105836),(1789,486445391383273513),(1790,69827377856572),(1791,4685981954812271992864),(1792,4686036006804967137335),(1793,162179173105668),(1794,255045269358156281734655688708),(1795,34156176249234388490338350),(1796,7969714099905612619911),(1797,17531453733450004876681220),(1798,563005485268770889),(1799,68723436593188),(1800,34088820334630),(1801,572024229798355023),(1802,30226244885681618611650564),(1803,454910296508039221),(1804,25993897608793307228454916),(1805,454899299512557576),(1806,138546988810332),(1807,454917444138770437),(1808,463926292795170823),(1809,3726683708984293662752),(1810,69826370871355),(1811,4686036006805369921598),(1812,40134926082070),(1813,360328106927792153),(1814,283753167957860360),(1815,143617668984422448746939432964),(1816,508942496182009897),(1817,8892402623947866505385),(1818,68726725271643),(1819,15053106176229332729888),(1820,68726724976693),(1821,1032294),(1822,14610393325660497461292),(1823,27203708975711765798461486),(1824,508942496182009901),(1825,62129789599789),(1826,30829748429675369062522886),(1827,2576014589999930154452790685089798),(1828,563017031214809165),(1829,52232104517700),(1830,1819524072808636460),(1831,572019281995808830),(1832,37480722248671019294900268),(1833,118478493701241618152095750),(1834,8892402629996791070865),(1835,67627347927078),(1836,572019281996005414),(1837,53332488618049),(1838,14647106637931078631428),(1839,56631426015279),(1840,792726454290939941),(1841,508950742452011053),(1842,53332018733109),(1843,62129655373895),(1844,106113677393944),(1845,47831507476487),(1846,15089828495700107870212),(1847,184665178586136583),(1848,1139542662422692049),(1849,69825297096763),(1850,62128782958640),(1851,508942496181723153),(1852,864796144500637868),(1853,69827377356839),(1854,1819489987679658030),(1855,38085775490320789081276492),(1856,123616465476733266517180420),(1857,123315119465542951681663035),(1858,68726724984883),(1859,55529699713069),(1860,572025878461669447),(1861,572025877991931983),(1862,572024230469156911),(1863,1892478),(1864,8892344063958369771673),(1865,14942245545809868374022),(1866,68726724984891),(1867,27203967257159742351622150),(1868,139102986346560),(1869,1139541013222342862),(1870,139102986346670),(1871,88859811120683203371794438),(1872,12281954406),(1873,140202632265839),(1874,8892393616748611764393),(1875,9335065917328211706009),(1876,562985691710447648),(1877,4685981953712290521136),(1878,14905478154053432549425),(1879,270245118056177705),(1880,328789163828887559),(1881,4095641094161963606038),(1882,4685936904520669257750),(1884,14905541204448014311456),(1886,55529699713065),(1887,508958989997170729),(1888,77077323026170960596648082),(1889,51130847756321),(1890,76473413559225945288474678),(1891,563000536124137532),(1893,76472860107361944447033504),(1895,4058747622506346389541),(1897,490917101146767368),(1899,16980344893),(1900,139102985297970),(1901,132503634845865),(1902,3557138473),(1903,2089014),(1905,68726725247027),(1907,140200617967670),(1909,88859811269309687924940806),(1910,138546787434550),(1911,76167972019532010070442038),(1912,37222765392544992020978127761417830536),(1913,130298906689572),(1914,100061396860953),(1915,8301940157310452310151),(1917,292766964148117536),(1918,572019281996046398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36422e2c59b0b89 0x12ac4df4d918962 0x2bb60fb8aec937f 0x3baa4acc19d12b1) (w 0xb7c6cf4ddd800a 0x10e403088fa9b3f 0x3aee09a84829d6f 0x1862728ce510c19)) (q (w 0x369a764c44f0bee 0x1940874ecd85fa 0x3b5664d86129da3 0xd12344c4fb0d11) (w 0x3342683c6571a0e 0x182a770c5df0bb2 0x334c2f34ee583fe 0x3ba60ca8dac99a7))) (q (q (w 0x3ade1d78eb70761 0xa2a775c9470bd5 0x32741e24ef982ce 0xb9c4db4eff824a) (w 0x32c411286189e03 0x3c0e0ab8a509963 0x240476d81a703b9 0x1b0a76dc29305ce)) (q (w 0xa4a782c249047e 0xc944ab4f079202 0x37642c6866e9e13 0x3a785c5131216) (w 0x24cc30d4f0d872e 0x20e2499c333046e 0xe746c74f0f8282 0xe760f685f11932)))) (q (q (q (w 0x323a64cc2c30511 0x9ec1454c8f82d2 0x3c4607281089b1f 0x1c42789c0e90211) (w 0x3c56743828d02de 0x3c5e27e850507b9 0x124278cc5f10c31 0x5c3bb4f1b804a)) (q (w 0x1cae39586549e3b 0x285a78fc57d10e5 0x14fa69ec2c11a7a 0x10346684f219a06) (w 0x1284770887e99a3 0x8e45a84f238a26 0xcb475683309e4b 0x3a7a793ce4d1d5b))) (q (q (w 0x16444764f2982ce 0xa2416088c89e57 0x7f40f9860e9193 0x1db403187369e5b) (w 0x4f40ac8f2f821e 0x34f669e86589e63 0x7646c582070315 0x3cce11281ee9b17)) (q (w 0x25d279ac2491c99 0x53c6ff4f378302 0x3ce673e8f149bff 0x3c5617f83251e29) (w 0x3cee16282d50d81 0x3cd61968f350665 0x16bc1a5843907dd 0x145c23a84cc87df))))) (q (q (q (q (w 0xb2416d86c0899b 0x345c1a988ae9e7b 0xfc41b948af82de 0x1dd4032873687e3) (w 0x225c09e8f3f821e 0x542b34f41948a 0x3cd40f08e7c9e87 0x51439a4f279e4e)) (q (w 0x371c6ed4c0d981a 0x30f4075883f0bae 0xab47224c3d81d6 0x20bc10b8dc903f2) (w 0x21f46d382a51a56 0x21fa6e3c0eb04ee 0x2494649858d8b1a 0x3d162808bf09b93))) (q (q (w 0x9dc43e8b431b8d 0x15f4695876f01d6 0x3bec1464b439e3e 0x3ac6e44efb859e) (w 0x2d0c3a84dc98a26 0x3d1e1cd82209687 0x3c2e289882d1e15 0x3bc15280390941)) (q (w 0x3d2e1b683dc9e93 0x394a7a6c14f0659 0x1b641af4e538cee 0x1a40298cd09e9f) (w 0x334608684a110fe 0x95a737c0e91cdd 0x2d3a12bcf35049a 0x3d46199832d05f2)))) (q (q (q (w 0x11d46a283790de1 0x351624e84a1145e 0x14aa4c8c21f1321 0xbc27a9c3d707b2) (w 0x11d424e4f55857a 0x30327acc5171eaf 0x16dc71e4c0d827a 0x190c21c860f0c1a)) (q (w 0x11dc6e846438de2 0x14fc54a8b1c9ba3 0x63c4864b1d9ace 0xbdc5924e3d8606) (w 0x7cc288850d0426 0x2f1c199832d0a82 0x9dc1688149050e 0x10ac56d4b25887e))) (q (q (w 0x3d6e32a85530b56 0x1db27aec34718fd 0x1dca7afc781049a 0x1dc27b0c50b1882) (w 0x219c68a4f63982a 0x3d8a433c13d0f02 0x3b5c4174f638c66 0x1e2469e87b49ecb)) (q (w 0xb409180731eca 0x1404319800f10da 0x3440658f63096a 0x12d408f4d3d9686) (w 0x2d0c7b18d3d10da 0x210476c486d8ede 0x38425a85011ec2 0x1dbc4368b431ec6)))))) (q (q (q (q (q (w 0x26cc10b86c290db 0x3b46a38a8d1ba2 0x9dc6888bbf08ee 0x26ce43e882f03f2) (w 0x26cc55cc0ef1571 0x19fc29a49b384ee 0xa8c5468195092a 0xc0469186fb1ce6)) (q (w 0x21f468881671366 0x21b43bd449584ee 0x73c0578a668a6b 0x12d428088990aa6) (w 0xb44474833290db 0x21b40aa813d0eda 0x5a44cc8a4091d3 0x26ce3618b069333))) (q (q (w 0x1dda533c37318fd 0x492583c0170a6a 0x34f6026806710d2 0x285a7b1c1cf07b9) (w 0x3d9e1a183450456 0x2b2a7b4c4fd0911 0x3a8c4d14f6b85b6 0x3dbe20d86169edb)) (q (w 0x3dc614d8d131805 0x9dc68d4f738ea2 0x195c56a833c9a37 0x3dd6160882e95ab) (w 0x1df27bbc26d15aa 0xb044f18f799a22 0x1dcc7bb876d105e 0x16ac1a38b1a9eef)))) (q (q (q (w 0x194c637852a9ef7 0x3b7a295c67109fa 0x21c46d4c6f9eee 0x18542e18d8a91b7) (w 0x42230ac597129e 0x11043ba494f99ca 0x65c4f04ce58e6e 0x3df60758d1a9eef)) (q (w 0x285c1078143129d 0xbac3b74f7f8582 0x62414c876e9f03 0x9a415f812b0016) (w 0x2b54188826d04be 0x121432b85cb13c6 0x4ae7c0865909fa 0x1ec432a8f7b0911))) (q (q (w 0x7bc18885f50a56 0xbb417287ad04d2 0xafe315864505d6 0x278c3b78a6b0d1d) (w 0x4ac2498531057e 0xafe075893e8257 0xc7a295c041012d 0x28923d8c1e903d6)) (q (w 0x2e3c247493f81a6 0x2b56222874694d7 0xc760f481eb0639 0x2b127bdc21115c9) (w 0xfec2484f838286 0x3e1e32a872d1f0b 0x1e4c4028dfb100d 0x39ac6464dfb8f52))))) (q (q (q (q (w 0x3e260ab886c991b 0x323a444c8890e21 0x83c6464f8b8a02 0x34a449e8ad2991b) (w 0x1e1c2d387ad145a 0x1df249ec7a30f56 0x4c27c6c76d1f16 0x4c61728a1704d2)) (q (w 0x18ac33885a71961 0x28ec29485f30966 0x62251dc4530a02 0x32c61758b1f149e) (w 0x3e3e2808d251a01 0x3e4628082ef1961 0x29aa67cc0d319f1 0x34bc094800b019a))) (q (q (w 0x28ec1ee852318ae 0x1dac7808b891902 0x1d5a535c50119f2 0x3e563b58f938c5e) (w 0x2a8c14a4f9799f2 0x140450a84b3091e 0x28ec7604aa39902 0x2a8c0668b890a02)) (q (w 0x333c3ec4a3b9e02 0x1e12551c0eb1476 0x6ec5154a3b9476 0x5ac1a985668377) (w 0x3e660a08ac49d83 0x30427cdca170cb1 0x34a43ad4317862e 0x9dc4644c118eca)))) (q (q (q (w 0x30d609f8c349193 0x22227cec8c90edd 0x2226146816d115e 0x16840808cff1bc5) (w 0x26c41ab81a7116e 0x29160f4826d148a 0x3e6c5228f9d0ee1 0x33fe2498f890a02)) (q (w 0x2bc7ba8d7517e5 0x1e126bac751096a 0x34bc2df83610e12 0x2e245dd4f9d8a02) (w 0x35d46978f9d0ed6 0xaf462b4d758a02 0x196439583dd05e2 0x14043d982f19712))) (q (q (w 0x2e241ee4d759aea 0xe8a7cec4b5015e 0x1c243e386331a6e 0xdc446983610316) (w 0x16846978e910b7e 0x35d47ca8f9d08c2 0xbc22dfc5010926 0x34a440d42f18a02)) (q (w 0x342c30b85970bae 0xbc617887849a6f 0x4a400580cd1ab5 0x7b45c483dd18ae) (w 0xa925c4c5011d3a 0x1bd40874d5b9ada 0x69c1b9848f051e 0x196441c87c7198e))))))) (q (q (q (q (q (q (w 0xa3e12d850107b2 0xf742e4845d1a6d 0x3e743b58141051e 0x2e2440a87d90fd2) (w 0xa3e2808e9d04b6 0xa3c71985f50f09 0xa3e2808e9d04b6 0x122c065846f001d)) (q (w 0xdce25983710316 0x19c2237c6b10e3d 0x17cc39585291cf2 0x123e3c285010cb2) (w 0x8bc214852b0741 0x14a4338832f02b6 0x17dc22983db07ae 0x28ba197c2ef1d3a))) (q (q (w 0x1b2c5f28e81098e 0x17a438e87250e3e 0x348442983530696 0x206c2aa837d0ac6) (w 0xcbc40a87e90ed6 0x185c30c85ab0b2e 0x3a74107825b0bee 0x114c20185ff0926)) (q (w 0xcbe280848f19f2 0x38cc748826f02b5 0x34046978423083e 0x299a197c501065e) (w 0x2aba1d0c50117fe 0x34c14c448f896e 0x12d40ab85528533 0x1bd67c6876e8a57)))) (q (q (q (w 0x3e1a38fc50110c6 0x28be28084b501a6 0x140425a8bbb1881 0x1dc2533cc810b9a) (w 0x1964557c2c1105e 0x372a5c4c62f0a02 0x18ac3d68a2d032e 0x2e243a887870d92)) (q (w 0x218c5338bf10cbe 0x302c7aa4b898a02 0x2eee280865918ae 0x315e0cb837d1b95) (w 0x154c3448c5907b9 0x1a2628084b502ae 0xb0450b8c8d0f65 0x3166280865910c6))) (q (q (w 0x323625a8157039d 0x196450b85f9062d 0x302c73c43178a02 0x14a425a8549083a) (w 0x1e7462c876a9a6f 0x14ac5338e7098b3 0x20bc3d7452b8a02 0x2f3423a88fa94cf)) (q (w 0x271a6b6c9e71a42 0x35b43d184b31a4a 0x2c344ec85630032 0x1eac31587ad0aaa) (w 0x16ac0758a67105e 0xf7c43186590582 0x299e64085010e5a 0x3a04370888906b5))))) (q (q (q (q (w 0x189c13d816f0ac6 0xa24146877d0c4a 0x83c31787c1002e 0x32042d5862b142e) (w 0x1cb41ef86590582 0x1e7c3a88a670a02 0x14044318a670c5e 0x28b47b643df8ea2)) (q (w 0x20bc31583110f5a 0x2226431872b01d6 0xa242eb86251a4d 0x18ac18887c10ce2) (w 0x197c44486c90f6e 0x1d4431788630e56 0xf7c74d852317e2 0x320432c82c10a56))) (q (q (w 0x218c3d946c98a02 0x28b625a8a3c9113 0x376c4d182f51d45 0x11342a44a6781d6) (w 0x2eec69b83dc9adb 0x34de06080d69777 0x1a262808c8d0d11 0x35d625984590a91)) (q (w 0x3da273cc5011ce1 0x3d2c63f4a1b9436 0xd2c6f28adc98ff 0x5a44878a41161a) (w 0x142c2504add8aaa 0x285a533c0eb14ce 0xc043604e9b84be 0x3d561908c6e9d47)))) (q (q (q (w 0x15942d58c270cad 0x338a613c55502d2 0xb445204f6d85ea 0x1f027cfc76d1f0f) (w 0x36bc3ba4fa18c5e 0x3b7c3be8c9f0eda 0x208c14f882c9f47 0x1db27d2c9e11066)) (q (w 0x54c4ea4fa79a22 0x3eae0a9874e9f53 0x189c23a85e315b9 0x1dd47d6c8231a52) (w 0x357c3b687850c8a 0x14fa7d7c5ff0926 0x3ea409e8fb199ca 0x1dfc5a1877113aa))) (q (q (w 0x1dcc14184931abe 0x1c5c56e4fa99f5e 0xfa41a9851707aa 0x37ec4878e211f5a) (w 0x20345838403100e 0x1e4c3ef8c8f1e2e 0x17fc3228fa71f52 0x1c5e3be82831f46)) (q (w 0x2b7613b8f870f39 0x1db2583c6271bbd 0x1df438b8dfb9d7a 0x2f6e5ed8a508e2f) (w 0x50c3b24ebd90c6 0x144c75e87729f0f 0x3e8c38b87850ede 0x83c79d4fa78ef6)))))) (q (q (q (q (q (w 0x35fe79d8d7e9f53 0x10dc7d6c4eb0a81 0xbec11c83309f5f 0x1bb475c4d7f9afe) (w 0x188c4854eb9952a 0x7cc2b48565074e 0x229479d833315da 0x13543768e9d041e)) (q (w 0x3ebc29f853d085a 0x260c5958149152a 0x17fc24986450f3a 0x14fc2168eb8874f) (w 0x2cac0a485131ace 0x1dbc1d387850a26 0xe9e7d187171f4e 0x359c29f8d031d71))) (q (q (w 0x144c59581490e2f 0x3e8c1d3878d0fd2 0xbe459a43a79f4e 0xe9e1d3877a9307) (w 0x1df259acf3b0665 0x16434143a7874e 0x3c4478983d515ae 0x14fc6b38a95021e)) (q (w 0x13546474eb98a26 0x4f44ea4f138a7a 0x31bc3ec87c71e26 0x309c3158fa09f47) (w 0x124c6888fa31abe 0x1e1409587a0984f 0x309e3b685ff184e 0x1dcc095c5ff0255)))) (q (q (q (w 0x309c7d0c7850506 0x4f44ea8770984f 0x3e9e0a187509f47 0x1dcc2898fa31e25) (w 0x3af43b74f139a22 0x3e8e26a86609d7b 0x1db478985131d79 0x259e1b889669d7b)) (q (w 0x1df46138ebd0ee5 0x3af66fd8c278ef6 0x1c7453c8b5b0bd1 0x90c31586b90efe) (w 0x83c196833305ee 0x17fc32c8e9d0582 0xad429e4b5b8f0a 0x1e140a48b5b09aa))) (q (q (w 0x1e1215ac76d0ede 0x3af415a8b5b9dbe 0x334c1c442b5984e 0x242c2c1821b081a) (w 0x20b4337867b0542 0x144c46a82fd01de 0x229416a890891ab 0x1d4c669cd0315ae)) (q (w 0x135474e8967041e 0x2a5429f853d1ace 0xe942ff87870292 0x1c5a4b3c5131656) (w 0x37ec4b385131656 0x309c1d382b50292 0x2a5466942b58efa 0x144c595853f1ace))))) (q (q (q (q (w 0xad615a877a874f 0x2cd238bcf11167d 0x3a46684967969e 0x1c5c00280011c42) (w 0x28aa002cb2b12ce 0xcb417c86671d9e 0x282238bc5550666 0x43c5868499037a)) (q (w 0xb0432e85ab0212 0x1428b85190e2e 0x17be2ca85ee967f 0x1eca613cc6f0f09) (w 0x3e8461387a10256 0x37441808e468257 0x2efa613c2771572 0x309c1438ab91652))) (q (q (w 0x3c5a55cc2771ba2 0x4c62e189e30262 0x2ca605882090035 0x14ec21581310ee5) (w 0x4ac289885909aa 0x17cc3c2412b856a 0x8dc215861707ba 0x52416083330a82)) (q (w 0x135428284fd0b86 0x4c62e1865710b2 0x135409885131a7d 0x1dec15a812b10b2) (w 0xb044cc877c8257 0x19542d5876d0ede 0xad617587728263 0x26400d41318262)))) (q (q (q (w 0x17e4338401b84ce 0x2661768a170622 0x189413c820f1871 0x207c0b48a41142e) (w 0xf7404c88150f66 0x144428687730582 0x1e822fcc50b0a26 0x285a4ccc7d111c2)) (q (w 0x6e17682e50036 0x10ac3d784450e72 0x204400d8ad4984f 0x26641ee8c2711c2) (w 0x14f429d813d0856 0x1db415a82c10bf2 0x4c426a84fd0a0a 0x1b5c3b741318256))) (q (q (w 0x1db432b85ab0efa 0x14f409e8a508bf3 0x29467b8830a9333 0x2b1464d80eb0f6d) (w 0x169424284870212 0x124c338862b052e 0x195c2e882070c5e 0x15042158a510a0a)) (q (w 0x1d440a1850b09aa 0x174410381e90532 0x17e45ed85050cae 0x124c6af876d0cb2) (w 0x1dcc32c85f917b6 0x121609886588533 0x5a41f08bdd0f5d 0x17e641685650ac6)))))))) (q (q (q (q (q (q (q (w 0x17e4408843b17b9 0x195c2d585d103e2 0x19b4536882d0c3a 0x50c3b341f18a26) (w 0x17e65a18f870bb2 0x14f429d89c303e1 0x51c39a41f18a26 0x14144cc81f09387)) (q (w 0x144c3b6848509aa 0x1dcc09581310532 0xb047af83328263 0x1eba0f8c12b0262) (w 0x7c214cc811191e 0x1bb20f8c1310292 0xccc79a86051956 0x136c3768f3a890b))) (q (q (w 0x19742d5860b043e 0x14fc6b384d50862 0x93419883330a7a 0x87c37689669333) (w 0x16ac56d860b0876 0x195a528c24d0cba 0x87c3058ad58b56 0x143421d824d114a)) (q (w 0x150415682d50a22 0x14442868a5109aa 0xccc19882ad1332 0x5243b68781049a) (w 0x95c54a86ec9333 0x7c44cc42579ace 0x1e02098c12b0262 0x12dc3ab41f18256)))) (q (q (q (w 0xd9c107894f0912 0x20bc3da87b7142e 0x26665e382c10c5e 0x1edc0a983711765) (w 0x2292528c7b50e76 0x26643b74bb39ac6 0x219441c8ee69333 0x266417587c9189a)) (q (w 0x3a432cbc70c8a 0xdc425b815318f6 0x1dac3e3899998ee 0xbac3d98f7f105e) (w 0x21943ec87e90e9e 0xb0429f8bc7088a 0x2abe3178aae90cb 0x175c59084991b05))) (q (q (w 0x1dba5edc1970ce2 0x124c6af82b5155e 0x4c43b681f110ca 0x1dcc04c83dc856b) (w 0x357c29e850b10cb 0x13f428284930a7a 0x126a15ac2b509aa 0x189c4208713006e)) (q (w 0x183c1448edd042a 0x1d5a29cc5390c12 0x10fc3178a8514a2 0x51c29c853b0856) (w 0x19542d5872b0286 0x33ca29cc2e50582 0x14e428585370616 0x3dd43b986550b56))))) (q (q (q (q (w 0x1dca185c6550b9a 0xc2e3c2830b1f02 0x2646b4801b0e6d 0x14ec78b85050856) (w 0x124c0a388650a16 0x141427e84d5027a 0x4c418587850ee6 0x6e3b681f1056a)) (q (w 0xd9c25b80830789 0x1cdc3ba8fa7083e 0x10ac0a384931ad2 0x10fc26a850b0a76) (w 0x26626a850b0a76 0x306c1a08be10ce1 0x196432b85ab0132 0x2f6c3bf4099827a))) (q (q (w 0x142c3b8862b1836 0x196426a853d0c5e 0x1dcc098801b0eda 0x6c04c81f0856b) (w 0x1e143b982b50262 0x1cdc4cc87508037 0xc1204cc7710eea 0xad646589ad056e)) (q (w 0x135455c894f0131 0x144c4978bc70a7a 0x26b215bc2c1041e 0xa764658e59053a) (w 0xade3c082b7142d 0x1dba185c1530685 0xade175876d056e 0x1dc44d8825d0615)))) (q (q (q (w 0xc2e50b82ed022a 0xc2c2fc89570cd1 0x2ae417582c10a26 0x1db43b782c10a26) (w 0x4c400d82b705d6 0x187c60341318256 0x4c43b942b7935a 0x26b430f88228263)) (q (w 0xd9c25b84888617 0x4c42898a72883f 0x125455c45058036 0x93c30744958a26) (w 0x4f44ee81148a73 0x12563b684950ee2 0x125624a893f0edd 0x3e9a2fcc1971cb1))) (q (q (w 0x6c0958781092a 0x6e3b985050262 0xb0400d8a810ed9 0x63472c413183e2) (w 0x6c0a48130892b 0x182c671853c8263 0x195c32c85ab09aa 0x219610f8a7c8a0b)) (q (w 0xcc417a85050f09 0x6c3b68149049a 0x95a098c1f10262 0x524289853f0862) (w 0x6c0f881310eda 0x36fc6a9401b8ef6 0x301c24b887e8263 0x1b4a0f8c5d911a2)))))) (q (q (q (q (q (w 0x3ac15a81a10d66 0x232c43f8385042e 0x95e2ec88d1136a 0xccc196824914b9) (w 0xbfc5648dea8a0b 0x264432d43a7874e 0xccc6f582c11e76 0x10ec44d492f8292)) (q (w 0xccc49782c10dda 0x10ec7d6489b8292 0x24fe069876e925f 0x39b20e6c1cd0edd) (w 0x21047a4494f9ba2 0x253e6e88683129e 0x264657c8be50211 0xe0c429499987aa))) (q (q (w 0x14c400d4a518bb6 0x2a162898f2094e7 0x396446582170569 0x19a410f85e6856b) (w 0x16ac0b08578955f 0x27cc30781c9068e 0xec24f9c24f00ce 0x1dfa55cc37d17d6)) (q (w 0x290c2504bdb9686 0x208c1be862317bb 0x143426d853c97c3 0xf545f2810c97d7) (w 0x309e4168822980f 0x188c23a89f91a4d 0x30e64f08823033a 0x31361908c6f1035)))) (q (q (q (w 0x17c630c85f11f35 0x1eb2668c26d0b2e 0x135461c8cd1189a 0x14f46b3842b085a) (w 0x31362ff8a730a7e 0x9b409e8f750689 0x26c626876f14e6 0x17c2626ca730a62)) (q (w 0x14fc29e842b09aa 0x17c409e83428be3 0x1dfc2cb8f0b05ea 0x29cc1368c4d1f4a) (w 0x31367aa87848be3 0x168446d822d0c31 0x33461368f9b0eea 0x77c669c16110f9))) (q (q (w 0x1dbc3ba80870b42 0x14c404d826d0be2 0x24c43c245f194e6 0x13547b24ce3827a) (w 0x29cc671853d19e7 0x11140a987389a07 0x340c3d987af1262 0x26c2f88ce30a7e)) (q (w 0x20ba3d9ca730a62 0x10fc29d8d03826a 0x136c5374d3f978e 0x1df226dc53f0a7a) (w 0x9dc26d894f1a2e 0x48c0708f22929f 0x1df404284b71a2e 0x253c09e81150eea))))) (q (q (q (q (w 0x374413b8f491a7e 0x29cc2f887b30f02 0x29cc298809b0ede 0x253e2ec8caa8f67) (w 0x2c743588be110e5 0x10ac26a8cd10372 0xa22668c53f0a7a 0xd0c16082f50cf6)) (q (w 0x3134668813d068a 0x1dbc539826d0f66 0x334653985310136 0x36fe3e1862f103d) (w 0x1f1c39d81531261 0x225c3178faa9bf7 0x14fc6df84451bf6 0x338e5398ce314e6))) (q (q (w 0xd141a1822f142d 0x9ac04081530166 0x18cc0f8877e9b7f 0x338c3c087710efa) (w 0x38ea3d9c7b319a2 0x359c2ff842d1872 0x31bc3ec4c398a7e 0x12dc42b4cd1982a)) (q (w 0x3344671c76f0eea 0x14f426a87b31872 0x33460a487729873 0x334261cc7b31872) (w 0x11bc2f34dfb8f66 0x86c4118d970346 0x3764337882d01de 0x6e43b982fd11ea)))) (q (q (q (w 0x30e42ff87b314e6 0x11bc46a877288df 0x11be2ff87b31872 0x20cc01a84770aad) (w 0x155e4f0882317c2 0x1bc246ac46f16b5 0x187c23a86b11c26 0x21ca4f0c82317c2)) (q (w 0x41453981b90aae 0x35ca439c46f0aaf 0xb44393832d0426 0x17fc3b98b2b152a) (w 0x2f866b3853f1e42 0x21c2d080d31db5 0x30e63e487b50f42 0x1eb41bb855517b9))) (q (q (w 0x21c2d086330796 0x1eac3d188550f3e 0x35cc59a48558372 0x21540698f07041e) (w 0x2a5437886ed0d62 0x10ac6b38f210bfe 0x2f8461c8b2b0a7e 0x1ecc2378873002e)) (q (w 0x1cc242ac8d514e6 0x21c65b8c7b1b66 0x23563e488790f6a 0x21cc42a813d0292) (w 0x1ecc539801708de 0x1dca11ac23508df 0x21ce60a88558f66 0x1bb47838fa90a09))))))) (q (q (q (q (q (q (w 0x1e043b7843101a6 0x14141878f3a966b 0x2fac59a4bdd8dda 0x21544398d670a7e) (w 0x39842b3485588de 0x1f6418c834704c6 0x15540d688ab0912 0x32c3e9800f03e2)) (q (w 0x236439e81210c66 0x1f540438371088a 0x1f443e488790f6a 0x98e46c812083e3) (w 0xcb410982491765 0x10c467182d10e4e 0x8d40f88beb0f02 0x14f46b384d510aa))) (q (q (w 0x1ecc53980170a7e 0x21720f8cdfb08de 0x19142ce85c31896 0x14fc2158bc70ab2) (w 0x2f1c3c0853d09aa 0x1dba11ac1f114e6 0x8d43c08665182a 0x8d60f88a73178e)) (q (w 0x340c29d842b0c35 0x17c439e87a104de 0x29cc2ce85c30cca 0x8d40a3814903e2) (w 0x1dbc69f878084df 0x9bc53985310136 0x8d611a81490ee6 0x155a137c09b0edd)))) (q (q (q (w 0x167c1e64235846a 0x11be11a87748633 0xd9c25b80870631 0x14fc215846f0633) (w 0x1dba237ca7303e2 0xc643ba45579a06 0x155c2f8c53b0856 0x14c42378cd10136)) (q (w 0x26e11a81f114e6 0x5c46a81050131 0x26426a85f08133 0x11bc0a4813d028e) (w 0x29cc0f882350136 0x199413787a08133 0x10ac6a188588137 0x7c62e1859d1896))) (q (q (w 0x8d63d788a30e5d 0x27e2076c0ed1cb9 0x34a42aa819d1c46 0x31343c0446f93ae) (w 0x3d9426a8541087e 0x155e3b980990a26 0x155c2f8c26f0ee5 0x1dfa2abca730a62)) (q (w 0x357c3be862b08de 0x143428885130926 0x1e02237c0990bfe 0x1cbe2378557164a) (w 0x1ece3b780d31e0d 0x275c365821b1739 0x3cec28248559a52 0x3ebc439c6ed10bb))))) (q (q (q (q (w 0x21e63c087b3041e 0x14342ab872f08de 0x24ca237c0990a22 0x21644f184d50582) (w 0x7c43b985578b86 0x1cbe2378a730b3a 0x10fc7d787290ce1 0x19143b987811836)) (q (w 0x541af47298ab2 0xa92451c3b3075e 0x228c24c837d1a96 0x1b2c36e871d0b46) (w 0x143428885131b36 0x142c39448d5887e 0x124c6af850d0a22 0xebc1be8c9e8e53))) (q (q (w 0x235421f854107ce 0x1ae246cc5590f02 0x17ac421871d05ee 0x8fc124849906fa) (w 0xf9c304860f075e 0x144428988d507da 0x191446c45eb84ee 0x11bc13b872f002e)) (q (w 0x17ac2a048d58132 0x1ca446a881f087e 0x144c00b86450e5e 0x17ae23785590132) (w 0x14c42ce85570135 0x26c43c87728137 0x14c423785eb04de 0x264286851114e6)))) (q (q (q (w 0x124c76f8d5e8137 0x155a04dc09b0132 0x24c43b9446f8b3a 0x29cc2f5c1490aaf) (w 0x17aa04dc09b027a 0x26c6ae45eb827a 0x33cc2a0409b8132 0x1cdc3c084450e53)) (q (w 0x1dcc09e815318de 0x14c42f88a730aae 0x1bb4282455794e6 0x1c9a2f8c2d109d6) (w 0x15541a3856315be 0x18ac2d0877f079a 0x143428886450bfe 0x2643ba8087096e))) (q (q (w 0x1cbe2158a730136 0x10ec37682d10a09 0x1df4394872f0f02 0x2642ab850d0a22) (w 0x1e042f885408e53 0x1ca418c846f0856 0x14342888a730eea 0x5242ab809b0132)) (q (w 0x34c422446f8aae 0x1dd43b780870b42 0x83c49788728be3 0x2f72394c7b30f02) (w 0x17c4394472f925e 0x1434288850b14e6 0x11bc2ab809b0132 0x124c6af8a730bd6)))))) (q (q (q (q (q (w 0x2646af8edf0132 0xdf453340998926 0x11be04c8f728137 0xd5a2abc0990ea1) (w 0x9b42d08f9b11a6 0x167c2a341f183e2 0x155c3178ef486af 0x3c844f08eb88a8f)) (q (w 0x17ae6b381b90f8e 0x29cc0dc89e10f09 0x7c43ba45f188de 0x135421585f10ee6) (w 0x17ac29f853d1ace 0x29cc23785570a8e 0x32ac36541f18f02 0x1e1415a85d90da2))) (q (q (w 0x14fc6b381f10862 0x2f6a0f8c54708de 0x1dc20f8c1f10132 0x214441142b588de) (w 0x2b5c02c8a068bd7 0x17c61c18beb021e 0x1ca6087816f1e85 0x17ac08480e50be1)) (q (w 0x17ae2ab853f1ace 0x3d3414486d51139 0xb4426d8605047e 0x126c2f5853f0e4e) (w 0x7c43b7855710a2 0x26604c8b430efe 0x124c6af846f1dbd 0x2dbc43140998132)))) (q (q (q (w 0x7c604c846f0f6a 0x17ae1758cb90829 0x17c653980990ee6 0x20442aa8ef30cb5) (w 0xbac58f8c9702c2 0x14f426a85f10faa 0x7c604c81f114e6 0x11bc3e3829d09b5)) (q (w 0x1a1a14ec54703e2 0x128440a80331e86 0x188c23b82b7020e 0x17c6222843f093a) (w 0x17c40708a370555 0x2c7c64b80cd02c2 0x6e41758a251972 0x26466385470aae))) (q (q (w 0x1f622f8c53f14e6 0x151c0f885f1056e 0x27841d341f1853a 0x7c46b3846f0f8e) (w 0x155c53981b90a8e 0xb040788f4c853b 0xc8c44d43a78cb2 0x176424288cb1956)) (q (w 0xe9c3e3829d150a 0x359c08484d501c2 0x151c0f8853f0a7a 0x2642ab846f14e6) (w 0x2642a38d5e8133 0xad4319877f0926 0xf7204cc5570286 0x3c341e441f19ed2))))) (q (q (q (q (w 0x12dc0438c7706ce 0x123c1ee429d9e6e 0xc647b483c90832 0xad61b384b7010e) (w 0xc8e74e825b1e31 0x2b32061c0c301ad 0x3bec146827b01d2 0xe9e16882890212)) (q (w 0xe9c237cb2d021d 0x5fc5a143a785a2 0x1f4214ecf2b053a 0x3e2445d878b1f16) (w 0x3e2c3aa448590da 0x121624287530ec6 0x1d62247cf890ee5 0x4ac242848f1f22))) (q (q (w 0x3e3449e45478132 0x4ac2808f9b04be 0x3e2c3d045578a8e 0x4ac2ab878b0fa2) (w 0x17c628088628aaf 0x1ed43e98c570f91 0x151c2ab85f10f16 0x34443d445478256)) (q (w 0x18163c987bd100a 0x1e8a343cadd1029 0x1e7c3d687ab1b5e 0x3e2c3b146d58f0e) (w 0x3e2c3f047278ea6 0x317c343478b8f1a 0x1e241be80eb14ce 0x3df43df46878f2e)))) (q (q (q (w 0x1c9c3438f8b101e 0x181436a878b11d2 0x36bc3b146878132 0x1d6c3a987570eca) (w 0xdf417e8dda8dab 0x1c9e3cb87890f1a 0x1efa3c5c2fd1885 0x1e2c3e08141167e)) (q (w 0x1b541608a3b0e4e 0x6c2808cf90cb2 0x140474e820f0d0e 0x151e2a386870036) (w 0x4ac2428d131f1d 0x4ac2808e990132 0x1bd4302412b8a8e 0x17d431b44858132))) (q (q (w 0xb0449484610c32 0x340474e813d0cb2 0x4ac242801b0a02 0x29aa2a3c4930a8e) (w 0x2eb45514605975a 0x28ea302c3210c0a 0x1e243df8757000a 0x33e432c82c10c0a)) (q (w 0x340409e8e9d041e 0x12142808d2f0a16 0x6c2a385a70256 0x4ae62b877e800b) (w 0x6a242c37d1281 0x1600285c31902 0x208c41984771751 0x151e04c877a8037))))))))) (q (q (q (q (q (q (q (q (w 0x155a302c50110b1 0x155e2a3850110b2 0x1dca31bc5710ca9 0x1404343c2ef1962) (w 0x140442c85470aae 0x3b5c19945578a8e 0x1e2e37a85468e4f 0x1e5e2a3850110b2)) (q (w 0x142c28b8c0d0e2d 0xcc416281ba8e2f 0x145c3338717181a 0x178c760801b0a16) (w 0x388460889d7041e 0x1d8c7cb8e9d0aaa 0x140414d875b0eca 0x143cb8cf90aae))) (q (q (w 0x3a0a002c76d0a8e 0xd4c5cd8a630d06 0x155471089d71c36 0x3a4579401b87c2) (w 0x50457c810d06be 0x121456983e10036 0x6e1be80691a42 0x3a740a0820f167d)) (q (w 0x6ee00b801b0fc2 0x28ec0dd8f990fc5 0x155c280876d000a 0x140442c85470f2e) (w 0x166c76a40058a8e 0x1e2a0ddc5c306ce 0x11840dd85010d0e 0x124c2a380050966)))) (q (q (q (w 0x1dfc59f877c8aaf 0x1db43a88a3b1e4a 0x6ec2ab86f519f2 0x12cc2308d01027a) (w 0x124c2a38501000a 0x10ac55d8654800b 0x1e822abc54f0377 0x140438f87d1191e)) (q (w 0x1e8c64787e08d0f 0x1db434385468deb 0x10ac7ae83ae8d0f 0x55c25a85530e2f) (w 0x2e2238fc37d0a02 0x39a42ab478b862e 0x316418585d90a16 0x140404c871f0ece))) (q (q (w 0x6ec2a945578f16 0x1d6c2ec8157096a 0x14042ab87e90fca 0x4442d41bb8f16) (w 0x105c2c5819907aa 0x3484569834707c2 0x1764655837d090a 0x41462c87810eea)) (q (w 0x2eea008c78b0376 0x320432c872b0b9a 0x3d8418541bb8a02 0x1dfc00887728aaf) (w 0x151c00285a90d0e 0x17c42a340118eda 0x3e7a008c7730022 0x1e74317878904ee))))) (q (q (q (q (w 0x1e1c3cc8795111e 0x17c600280110f1a 0xab472f867f12cd 0x188c23b8aeb00c2) (w 0x20cc55c83330662 0x5542858a031046 0x39e42a98549027a 0x1d52343c501096a)) (q (w 0x14043438763191e 0x1dba343c5010dea 0x1a0c370835f02d2 0x71c0e481990032) (w 0x2b4c1f08299049a 0xdf40348d21090a 0x17c434386f5002e 0x442a38501000a))) (q (q (w 0x1d4c53387888533 0x223c3ce8a2f0c5e 0x1e343cc879506fa 0x223c317876a8be3) (w 0x1d8c3b3875b0daa 0xccc12685e88d0f 0x298c33f82c50e46 0x386c1a98b9b0326)) (q (w 0x15547108d2913ae 0x1214569877d0282 0xdf400d80691a42 0x504393401b802e) (w 0x6c3f286d5849a 0xa642f88cf90d0e 0x442a38501000a 0x3d6c16088e28037)))) (q (q (q (w 0x12d43c0824d0cb2 0xa663b687510a02 0x1dbc0cc81671c29 0x1e0412689a10392) (w 0x1a42428ad307c2 0x5c1be8d210eda 0x4400d82990ab2 0xa663ba80050a8e)) (q (w 0x1b822f8ccf90ea1 0x2be4086835f17ca 0x121456983e10282 0xdf42f8876d00d2) (w 0xa643ba8559002e 0x1dfc00885470036 0x1be473b84468023 0x16bc37686cb1c9a))) (q (q (w 0x6e305860d0b62 0x442a384b31479 0x1041e14005800a 0x6ec3ac4299879a) (w 0x151c7a280048b63 0x1a743b540058022 0x17c634981248023 0x123e2a3848f0ea1)) (q (w 0x1404646852b0d11 0x123c2a384930ee6 0xa0c67f448f8ea2 0xca409e88388a57) (w 0x1a1e002852b0ede 0x1dc2344ca450f3d 0x124c34386890bd6 0x123c2958f9b020a)))))) (q (q (q (q (q (w 0x1dcc2a38501000a 0x34a433388328a57 0x1edc44787c28d0f 0x1a2646487851e82) (w 0x1a4e3d1888f0f5d 0x1a4a34ec5011111 0x1404344869d10c6 0x1df4082854707be)) (q (w 0x1a4e4e3872c8d13 0xf7e08283df0f09 0x42412b849911a1 0x4f41ef81b90f02) (w 0x1a2425985010d26 0x123c00285470efa 0x279a12bc7730a56 0xcbc7ce43df9536))) (q (q (w 0xcb2247c32105fa 0x4f4280848f1dae 0xe94671448f90da 0x123e2808c15091e) (w 0x1e043c2888f0ee9 0x142478a3c8a57 0x123e2a384b504ae 0x1a2630e84990b09)) (q (w 0xa3a2dfc32f0b7d 0x123c3a8428f865e 0x16fe14785be891f 0x15541be8a430d0d) (w 0x34bc5db8e908d27 0x275c5d886868d3b 0x1df4455869d0eea 0x1a7624982f50ee2)))) (q (q (q (w 0x309c2858a930a91 0x12d428080af0eea 0x33e446983728deb 0x1437a85a108c2) (w 0x1404002869d0a02 0xc8400285bf0ea2 0xdce247854704ae 0x3e541b98a2d0a8d)) (q (w 0x197c29545bf891e 0x1dbc4338ef68a57 0x98c06580d3001e 0x1dc4295808706e2) (w 0x98e3be8501096a 0x35e470382491401 0x29444da8cab070a 0xbfc17c85d911a2))) (q (q (w 0x16fc13187508a57 0x95c002848f06e6 0x3ad46ed42638a8e 0x377a1b9c0eb05fa) (w 0x214c33483850c42 0x123e17f82f9136a 0x128424d8b33160d 0x3a1c6bc45bf8b06)) (q (w 0x199c4da8853070a 0x31d234ec2ff05f2 0xa3c17846f58282 0x95c2a38321065e) (w 0x366451a428f800a 0xbc624e884108ee 0xbc4072867f1e71 0x123c2df8589070a))))) (q (q (q (q (w 0xbfc17c855506e6 0x478a872885e3 0x15541b9869d05e2 0x2ccc70142f18dea) (w 0xcbe69086870d26 0xcbc247c05f16a9 0x22dc74e432f86fa 0x3e3c3b780e11a26)) (q (w 0xbd419787750a02 0x584515432f8372 0xcb416082c50522 0x178c28b81410662) (w 0x1dd46948c270bca 0xbc419785550ede 0x151c14783730372 0x16fe002826304ae))) (q (q (w 0xcc42eb82371c65 0x3404285813d0cde 0xbc419785bf1a5e 0x142a385010372) (w 0x95c131828f06e6 0x11dc69a428f8efa 0xdf46908e0485e3 0x95c7878262865f)) (q (w 0x14ac3c045bf96b6 0x2db2295c3730372 0x1bec1c2801b1606 0x23444478cab136a) (w 0x14ac3c085d914a2 0x6e1b981b90132 0x1df21d3c141074d 0x98c14785bf0036)))) (q (q (q (w 0x1dea00dc00504ae 0xc5c36442578c0a 0xd0a147c5b104c7 0x1dac0ab8659156a) (w 0x151c280828f0fb2 0x203218bc09904ae 0x3142295c7cf1836 0x285c50d8f690c6e)) (q (w 0x323462086590a5e 0x1f643b584b502ae 0xc5c2958501051e 0x95e04c82570926) (w 0x3e4a18bc59f0569 0x1e1419088c90376 0x1400d82570a8e 0x268c14f858a84af))) (q (q (w 0xdf43c085d90a57 0x6c30283170eea 0x151c12b8751000a 0x1ed47b082b68b63) (w 0x12d4280871f0faa 0x6c30283170eea 0x95c2d88751000a 0x1c7c3f242b78a8e)) (q (w 0x349c3ba45b18faa 0x16c42ec866b0c3a 0x1400d8605062e 0x95c2a382b70ea2) (w 0xebc1a6867e856f 0x152c2158e7d19f6 0x2e541be8c270a16 0xbf454689d904ee))))))) (q (q (q (q (q (q (w 0x1a2446545b1859e 0x16c43f285d91076 0x9dc43382891932 0x18322d8c2fd18be) (w 0x152c6bc842b0492 0x268c2c5850b006a 0xbe43e185d90616 0x162a2dfc37d05fe)) (q (w 0x1e042ec89a31762 0x12d40dc837d0b7e 0x152a2dfc77505ea 0xdf4613850b0e2e) (w 0x16fc3ba84b50a02 0x12d428085b110ce 0x181415b8257062e 0x95e002801b0a8e))) (q (q (w 0x92436585b71401 0xade0d08d790d5e 0x105c4d1858b006a 0xbe42ec8cab06fa) (w 0x95c3a845b185fe 0x16de77e8d2684af 0x5c14780110751 0x12ec3ea428f8c0a)) (q (w 0x12ec3e443a98f5e 0xa3c1d485570f46 0x12d4302850104ae 0x1400d83170a8e) (w 0x12d40088a14851f 0x155e2ec85b68977 0x1e8a2dbc2fd0f02 0x16c42ab45bf9816)))) (q (q (q (w 0x12ec2df85b7046a 0xc5c14783210376 0x140412b81b9002e 0x1400d85470c0a) (w 0x98c3b941bb8ea2 0x8d62a387850c0a 0x369c41986671345 0xeca12bc37d01d6)) (q (w 0x1b2c33b843900be 0x19ac10b81a10d5e 0x32ac693858b0c3a 0x1e042ec84171696) (w 0xdf4690823504ae 0x6862a386050372 0x140411acbf10ee9 0x12820d0c5470342))) (q (q (w 0x3ac6ed89a30cce 0x151c2808a9684af 0x1400d81bb0342 0x98e2808ec48343) (w 0x34ca147c2791931 0x10e438283b30d66 0x11d42c48d410a3a 0xdf441989e70c46)) (q (w 0xd3402f83b0862f 0x8fc7288876869b 0x15641d341e183c2 0xbfc15b43a78372) (w 0x141d3801a8977 0x19da1d3c1bb0342 0x14746a08703069a 0x268c25084750822))))) (q (q (q (q (w 0xdf407589d917fa 0x176c18b434d9a42 0xc5e1be89a30bba 0x325c16080f10659) (w 0xc5c07081411a26 0x2641a682630ede 0x3c62a386050372 0x8d20bfc17f0edd)) (q (w 0x3c62a3850101e2 0x78472c8b2b056d 0x176465583830932 0x146417c84ba83c3) (w 0x161430e8cd71076 0x32ac66781e10b16 0xdcc3c085d91696 0x6e432283a701e2))) (q (q (w 0x6c2a386050ab2 0x1dfc0dd81a1000a 0x6e11b8c54800b 0x14d2078c2fd1879) (w 0x33e404cc0050132 0x6ee3a881a18a8e 0x151c04c85011d31 0x8d636a87c283c3)) (q (w 0x2a02131c96f0cfd 0x18cc3c442b78282 0x1eda18bc1411072 0xc5c7878f990c66) (w 0x68400281e10ea2 0xdce2598a14862f 0x43c0268a111549 0x340409e81bb06e6)))) (q (q (q (w 0x12cc04c8501000a 0x8d218bc547062e 0x1404002876d0c66 0xc5c3a88f0f0a8e) (w 0xc8a0d0c1e10342 0x8d651e859908c2 0x3a7419184530739 0x124c28082ef0b2e)) (q (w 0x68404c8547000a 0xc5e160899685df 0x179a191ce8f0009 0x315435c87250492) (w 0x68c16086af0d6e 0xe413e821b0526 0xa9c151883f0a32 0xc8c17e88f51bb6))) (q (q (w 0x264002857d01d6 0x6ec0f081a10372 0x18cc31587c68347 0xdce07282628647) (w 0x5046678f3501d2 0x18cc1cec7b70f86 0x68c19182930582 0x7841778099000a)) (q (w 0xdcc79d41a38376 0xe740168141199e 0xbfc31987b7001e 0x1edc13186c086e7) (w 0x39416a823f0c66 0x260c196833101d2 0xdcc3c08141199e 0x33406a8f0f0646)))))) (q (q (q (q (q (w 0x1417781bb0346 0x8d20d1c1e10132 0x6840d184b30a02 0x6862a380050132) (w 0x3c65783970785 0x12cc5058f69019a 0x2640c285470a02 0x16442b9829d0b9e)) (q (w 0x6840d18f2b06ce 0x2b8c12a4005800a 0x6860df83b48133 0x193a0d1c0d50635) (w 0x23bc23f41bb89ca 0x78600981c2837f 0x1f9a11ac18f1c5d 0x202c3fa88130e42))) (q (q (w 0xbbe1f485bc853b 0x2e6c20386230935 0xdce2d6860a8637 0x4a2115c22b13a5) (w 0x1964062c0c5057a 0xf6c057846a873b 0x2fc473843a787b2 0xe9e27d83a708c2)) (q (w 0xc842a4846302b5 0x48225dc4fb0a9a 0xef432c82bd107a 0x1524623839d094a) (w 0x94439343bd89f6 0x4f425d83bd0ffe 0x152423080170a9a 0xef445e44bb89f6)))) (q (q (q (w 0x14d627d854d0a62 0x1dba2a3c0170ef1 0x15dc0b0877110fa 0x18d41db83bb1ce2) (w 0x56c1ce8863094a 0x152423184610a9a 0x14d42a38c47073b 0xede27d80170976)) (q (w 0x118c00b839d0e85 0x1d0c62383bd0a92 0x13ec2a48463076e 0x341cf439d802e) (w 0xaf40628129094a 0x311c062c6310cb2 0x13ec1ed839d0a8e 0x13ec1ed80c4873b))) (q (q (w 0xe9c3bb40c5988e 0x15242a68155074f 0x1f321dbc39d09f6 0x20f21ddc7cb000a) (w 0x28543d384d305ce 0x19643bb84fb000a 0x3161ce80c509f6 0x28545ff80c309a5)) (q (w 0xedc06282830eee 0xe9a061c39d09f6 0x1524061839d08c6 0x129c3bc40c389f6) (w 0x9dc70c40c5800a 0x43c144802f00be 0x143bb439d8212 0xede0a28c84874f))))) (q (q (q (q (w 0x19721dec02f021d 0xe9a25dc5cb05da 0x18d43bc4535802e 0x35b22d8c5350aaf) (w 0x13408345b78a4a 0x16fe1a78b1a820f 0x172e2ec8e570cd5 0x1d6c3b185bf0ec9)) (q (w 0x173e0b489388b7f 0x179e084813f0e6d 0x2ed2302c2db02e5 0x49231bc4ad0a4a) (w 0x250a06ec0dd011a 0x11fc24186270512 0x16a42bb8d070582 0x1fc46de87b88d0f))) (q (q (w 0x1fbc3c78a0f0f4a 0x94343c5770d0e 0x7c34346898b52 0x18c42d48689024a) (w 0x3e406e83dd1396 0x16c401089cf01fa 0x140c26a84af02ae 0xfd432a402189f6)) (q (w 0x73c6c683dd01bb 0x55c257854d0a42 0x3dd44f683dc87eb 0x12bc2a68521039e) (w 0x27cc3df468782ae 0x1cec22e87c3191e 0x1a1c1ee87b70f12 0x363421581cf0b62)))) (q (q (q (w 0x55c257854d0a42 0x20da010c0210ede 0x307c01046878592 0x55c2808d2d0a4a) (w 0x307a010c3f5095e 0x9d41ee83f58a4a 0x27b432c822509f6 0xbac4d489e3067e)) (q (w 0x55c0108ea71e06 0x32cc0484021895e 0x36fc7b380ad08be 0xd0c09282ed142e) (w 0x55c1358081068a 0x9d64f883dc844b 0x185469d8113073e 0xca42578f891bc6))) (q (q (w 0x8c411581ed03d2 0x55c01082590686 0x11ac6e78d8c8227 0x8425782250226) (w 0x140c06e8d8c8227 0x235c08f40dd8226 0x3760ab84af01ba 0x8ac06e8cb31a11)) (q (w 0x84257815704b2 0x30e29080c281bb 0x55c2578a1713d9 0x12bc06180dd07ba) (w 0x1f0c56a89f681bb 0x38442187b70e76 0x1ce2089c2f5094a 0x44c3d183a913ee)))))))) (q (q (q (q (q (q (q (w 0x89419485b10642 0x841a28237067e 0x106432b85ab1396 0x37429281570aa2) (w 0x75a089ca17095e 0x342401282590456 0x3e4007811300f6 0x154420c84a501fa)) (q (w 0x55c01080dd0a4a 0x30c7654021895e 0x55c0108637095e 0x9606183dc8043) (w 0x1d5206ec9c70c6e 0x7b60848113905e 0x7b43dc8a610f3d 0xbac16085010b62))) (q (q (w 0xd1c1ba856b0cae 0x2f8c07083c50796 0x14944248501027a 0x32bc1ee85b70c6e) (w 0x30c0108af1001e 0x44c3ab41ed895a 0x16c432c82c1021e 0x218c4e3813d0042)) (q (w 0x19541fd83c5009a 0xe5422c84ad0a06 0x2122089c1ed001e 0x920f6c6371292) (w 0x2407f4025895a 0xb641708aca844b 0x14542ef866e8457 0xe7e16f882e8463)))) (q (q (q (w 0xe160cf83851b95 0x2c3a04ec4250139 0x2e84084810f005e 0x117e16e8eae8753) (w 0x1942235c18512e9 0xcc2c446158b56 0x1a26599810d0062 0x1eec349c0170f71)) (q (w 0x1abe00b87cc8d3b 0x1702359c44313e5 0x29d22e0c6c30e36 0x18ec386443b8876) (w 0x13b4563864f0d6f 0x1ade31e86b68d93 0x1b5623a85171045 0x1bd600b80050fd9))) (q (q (w 0xcaa37cc95f0525 0xf9c158470385a6 0x1c1642f851a8563 0xdca38bc2fd107d) (w 0x1354328471f849a 0x1c8e1a385610922 0x1c12393c1491759 0x102c45247298bc6)) (q (w 0x1ce62398b788e57 0x1d560cf83810b15 0x27123c3c47308fd 0x2ebc4d1478989fe) (w 0x276a3c5c5d91892 0x258423f478d8582 0x161c2058b268f2b 0x1e6616f8a4a8f2f))))) (q (q (q (q (w 0x1bea3cfcae304a5 0x2e442c247a18602 0xb043ca47a38b0e 0x13e42a647a589e6) (w 0x13cc3ca47a78a42 0xbf44958c548f53 0x13544be47ab8c72 0x1ebe31c89788f5b)) (q (w 0x22923d9c2df12fd 0x138416682e10d42 0x38d424d481189ea 0x143429d481388ea) (w 0x187c24f4837887e 0x210667b88fe907b 0x211673a85df10f5 0x1b0c38682e10c99))) (q (q (w 0x216e2338dc490a3 0x273242fc0d10919 0x18e448b8d931022 0x13cc5e048118b5a) (w 0x219e43a847c90c7 0x21ce27084f51149 0x2176071826310b9 0x21d616682e110e5)) (q (w 0xcbe02f8055065d 0x3c6a43bc4e90a81 0x93438140298052 0x21e60348b568e07) (w 0x1624429821b1bf1 0x13fc4ae48898aaa 0x223c3d383dc911f 0xcca44dc9cb0f4f)))) (q (q (q (w 0x25b244ec1ff03ee 0xb7c14648ab80aa 0xe5c03883c6916f 0xf1e2058dac872f) (w 0x22ee17085b50ca1 0x150429e84070891 0x22f648e82a28893 0x314a464c3e106bd)) (q (w 0xda442f48d185b2 0x234e066848a90bf 0x23560fa81f30519 0x12fe27284bf0a81) (w 0x142246ccb690d81 0x11b2471c3d707b6 0xdb4614441b8836 0x27e119809e86db))) (q (q (w 0x35a119c3f30799 0x276c2a740d78012 0x162c0c6878a91d3 0x226e253889a8f17) (w 0x23d6309825f0bf9 0x375248ec1530169 0x9f411a492991e2 0x24c620e85509257)) (q (w 0x183a30dc8f50c35 0x45429e48f5848a 0x97c50b89e29267 0x10ce219853a927b) (w 0x24da04fc427013d 0xa92213c05f00aa 0x250e3138473046a 0x228a4a4c2fd0cd5)))))) (q (q (q (q (q (w 0x155453848a38dba 0x259e21f8e5a92bb 0xae24b6caeb172d 0xf5c64342b984fa) (w 0x25e6557866c92df 0x10b4334840d075d 0xcc1c5497f8a2a 0x14ea1c5c3af076a)) (q (w 0x2eb24c1c515085a 0x9c472a4997829e 0x273e0688a18938b 0x35a2b4c1f90ad1) (w 0x374c26940d7801a 0x2dac58e49d38912 0x278617e85ca93b3 0x1554581868911f9))) (q (q (w 0xc6e202831a93e3 0x80615d82011e65 0x27ce23a84771d6d 0x27e662d862108bd) (w 0x251a501c895021d 0x209c4bc8e73043e 0x251e31c85171956 0x1de24bcc2d90f95)) (q (w 0x25d40074a0b9e3a 0xcc24bac00f030a 0x60c1484a0f8282 0x1e520c1c9b112be) (w 0x1d7a508c4f305b2 0x1e4250cc75d002e 0x2a0250dc78f002e 0x4543bd4a2d85b2)))) (q (q (q (w 0x28d638d82ee945f 0x1dea51bc9870fcd 0x130c4794a3b8292 0x19ac10a86030822) (w 0x2e8c1f6832b0cda 0x180e16988470c72 0xf3251ec24b11a1 0x22921b0c36108b6)) (q (w 0xcb4328821307ca 0x290e5fb8b0b0666 0x25ce019803112e5 0x24da1fac15907e9) (w 0x23aa522caf91cde 0xfb44784a4b8c42 0x18e4423864d0362 0x104431c864f0986))) (q (q (w 0x15d20d8c88b104e 0x214a478c5c30b36 0xa92504ca0918fa 0x1c12531c2a31a9a) (w 0x1932533ce750872 0x29ae16b832b03ee 0xac448b83e519bd 0x209c10f887a94e7)) (q (w 0x2a1627f8d7494eb 0x16da546c4b31975 0xc4c0c145b7895a 0x2a5e2d887828307) (w 0x219a54dc2d11ed5 0x1a41974867869e 0x1cbe0a4872e865f 0x2fe2551c4611631))))) (q (q (q (q (w 0x133c44c4aaf82ae 0x242255ac157155e 0x114c214490985ae 0x192632486289573) (w 0xb746fe81fd1209 0xf5431c88509577 0x18ec261864e90a3 0x2b5600b87ee959b)) (q (w 0x1592271c43709c5 0x1abc3e54add83e6 0x2b7e58081c28d5f 0x87c30084091365) (w 0x209c43d853b1376 0x2b8e07e800e8c03 0xabe15782ad0545 0x3ac5fe83c70939))) (q (q (w 0x5c00287f0878f 0x2c065fd870495e7 0x3a22581caf30ff9 0x101c43d4b078816) (w 0x87c2c54b0f8812 0x23241d84b19842e 0x94445a48c98766 0x65c4f04b1d8296)) (q (w 0x233e4678c7293c3 0x5e2592c4f917e1 0x6040ef417980fe 0x1a0e0b386828303) (w 0xe8a593c0f71ddd 0x2c9c3e24b2b8b2a 0x25ce0178972964f 0x136a596c3931bcd)))) (q (q (q (w 0x13e46054b339b36 0x2bf41bb8b82966b 0x144c4de8c26967f 0x11cc6d149bd86fa) (w 0x2d2e241847f08e2 0x2d5607e84b118f1 0x2ef45aa8d51001d 0x2a2c33f4b558962)) (q (w 0x2d5e0a08af91afe 0x16412a82310e5d 0x19f433f86c5021e 0x22d45368ab31e76) (w 0xb1416a80e701c6 0xbf40a78997180a 0x1cbe60280e716ae 0x3bfa4cbc4e90c95))) (q (q (w 0x1a7c5bc4b578b36 0x11c423983d51942 0x90c5b94b5b8c4e 0xf54537887696db) (w 0x21de71b85110a1a 0x83610684010ba9 0x10062dd8de51bf9 0x133429e812f108d)) (q (w 0x29d2097c51309b2 0x94446844cd8a26 0x239e0a988e684a3 0x23ea529c6bf14a5) (w 0x24441da48fb9026 0x25dc1514b738696 0x2e0e210892292ef 0x1bb25b8c07f16e1))))))) (q (q (q (q (q (w 0x1b0c51a4b8989d2 0x2e46216853e946b 0x1c6c1ea85bd1be1 0x227644e8dfc972f) (w 0x10fc5cec4ed1801 0x2ea667d8db49743 0xb64521ca430a81 0xf943254bad89da)) (q (w 0x6025d7c4e90a76 0x1b0c5cb418180fe 0x1ce631387389763 0xae632083010571) (w 0x1c325d9c5b511e9 0x144429d4bb58a1e 0x5245d64bbb8862 0xbf40cb8b3e975b))) (q (q (w 0x6de01f81b6967f 0x221a5edc05f0769 0x2f865a5888781ce 0x189c4b9805f1ab5) (w 0x347c56983b315fe 0x3ac1bc8e75093e 0x18340fb879e95ff 0x3ac098479f8c12)) (q (w 0xb6c2048ca08263 0xf84417882d0cd2 0x246c241861f08e2 0x242204c4e70a76) (w 0x97405680b307ee 0x26dc134409183d2 0x2b613682eb127a 0x2b7a059cd5f104d)))) (q (q (q (w 0x14a44e4425d831e 0x26de4e0876e87ef 0x270627c85231881 0x16124afc95f0edd) (w 0x33bc3b749c98816 0x25361f3894c95bf 0xbf40cb8a4b0cd5 0x2fae00287829497)) (q (w 0x190a5fbc0e31731 0x139c3fa4bf9926e 0x1456a4c0189da 0x2294746882a95ab) (w 0x3036413866b0822 0x273a140c2811359 0x9fc4954117822e 0xbac05683449257))) (q (q (w 0x39c5df887c9823 0x243468d830101c6 0x25641104bbf832e 0xc0c10c85e5033a) (w 0x307e5018a649837 0x1fca110cab30441 0x2ac2613c005002e 0xfa45c94ab18596)) (q (w 0xa9410b8a269727 0x872513c2771086 0x34e25c80d309fe 0x375a10ec3910785) (w 0x11c400a83e101ce 0x4242a0810f08e6 0x139c48d88830cea 0x101c2a04c298286))))) (q (q (w 0xea65b183a89873 0x2d8e06480f9182d 0x261c16f84ed12f9 0x3106399811e92fb) (w 0xf12623c27b1b99 0xf12625c049007e 0x312c155803d008e 0x2dc40bc85d49897)) (w 0x9b42d08bf50302 0x17520bcc4610b62 0x1494214418187fe 0xb71871a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16980287575),(3,220453289377796),(8,9371617095063800545304),(11,712789),(13,797206957395509303),(16,1139534415212847257),(17,13221855373),(18,9335065929424517562569),(19,8560320691077555454101),(20,990910679572848773),(34,972869339471618183),(37,68010047270111171421732997),(53,490925348289396781),(72,477902587829124466117000102020),(73,2662693),(75,539804728798110070748749037703),(76,33852062992223840661471248),(77,9408303396187145691161),(78,122607224619151),(79,16040190086),(84,10810242428942808555524),(86,1139543209829376177),(87,9335137989218249908424),(89,9371909829592087273534),(95,954863736451145863),(97,1139534415481471191),(98,139103322185941),(105,8301994212603360354457),(107,98966248267911),(108,4706088545150464936051577227116678),(109,116560313385109),(110,9335065929974877331616),(111,55531042119757),(118,1787976884513071108),(120,70126220505415531740192793),(128,117657945956485),(131,75318694191126),(137,76472860093842898354847876),(138,9664471073),(139,959350843404001413),(147,1085478022457639057),(149,8485894127209840713753),(151,572025878663094359),(152,4685972942113311342617),(155,572024227247915055),(166,53329065615377),(186,68726725025851),(188,596755108982805384875237253253),(191,125905424130100),(192,1135037413527888044),(193,1031430430359216309),(208,2951807851953010319399),(209,125908377051269),(216,38388006963242141405921340),(218,69520245214845237038596230),(219,1035927981531652233),(221,563017030140862524),(223,50583239622709),(224,8412530502476195242009),(229,1080973868241920017),(230,117110606078004),(231,1013430876934627488),(240,216195324652363781),(243,220455974060076),(246,1013428127551528985),(248,9335025395928359600324),(253,10773348929249242054660),(256,12819341489),(262,138554371768461),(268,30239925592079),(270,70125667467950870096281735),(272,38387453335714109019439118),(274,819738705199775877),(277,567522276753776686),(280,572019281593229374),(281,70125851971419304699134088),(282,17531453724441157293981700),(296,68727060570129),(299,4685936913317299150873),(302,247725470450524196),(305,14942191480071398768646),(307,106115355779217),(308,132504104681649),(311,8265100717856723771444),(314,68010047315149916877668502),(320,572019281996005446),(327,4362559541),(332,8560262142083443753095),(334,623994622598536329341751165000),(343,33539064520726),(344,51132458672198),(346,76473118411316922678583449),(347,508942496047636505),(348,571990141984759834),(351,3579060193706555678737),(375,13429734148748914237484),(376,51682885181459),(387,1432213955031851062),(388,4648867771589467684908),(389,4685981958111276752969),(390,869299194304921649),(391,508942495712141344),(392,140200686117036),(395,103914653884478),(396,8449568166842304110745),(397,56630687965263),(398,105565935550637),(401,15503179830),(404,9335065917328211648672),(407,31133455808768451700531209),(410,4612194984565687156772),(422,38084963779533401053650969),(426,76774168810667520975085650),(427,9335083936124767641736),(432,72846340893926240267346056),(437,1044961021121699973),(438,8449622214436684669076),(440,990909029500002437),(441,563012083211083824),(450,463918594066161671),(453,98531217821736868141146180),(459,70126220870269782511984775),(461,62127776063527),(462,3173168776439746789401),(463,8389058613),(464,76472970819351584565723336),(467,16979255380),(468,3726679202636423757849),(475,35737685008401),(477,1139528366354497600),(478,17593863954439),(483,2069028635076703936651532179808262),(490,224306412503116),(495,3800421132488084480022),(503,4169419074803425943564),(504,1026935627428962436),(506,8302007728900203356305),(507,9408924968811622949024),(510,1139534415213011077),(512,572025878931587117),(516,4685909895568832258101),(519,38387453479846891496267846),(522,1085473625820594345),(523,572019280922140745),(525,8855446084306689687696),(526,140201759989950),(527,1031445275242733721),(531,1787969185918369801),(537,436900847076106257),(541,508967237811183693),(542,563003284902903825),(548,831929559901807477600748306448),(549,572019282331172911),(559,562979093835259945),(565,1044961021927006341),(567,270245116848054277),(578,3800421132488487018521),(583,454903699236659205),(586,752170964343382110),(605,1139543211641413805),(606,2361467000100808409132),(607,563003285440143392),(610,30240126869509),(614,572025878663061551),(619,88255274419400942658322436),(621,1837530776884461600),(625,436895898267099168),(642,14905478154053365456928),(655,572019281391935567),(661,4058747614811174461495),(666,2072663),(668,508966136889810961),(675,1753173),(683,1499222),(685,30226134187202777844858884),(686,4501496501875354517541),(687,454917993894920229),(692,486444289657118765),(695,1139534415213011140),(710,574473998380395573308752715798),(721,307043285955912527111399260236),(728,2072759),(731,1013430876867518665),(735,69521647243942284707405848),(736,37480722248663321169739820),(738,1085493418036633764),(741,572019281995743270),(743,454914145603985449),(755,9663881238),(757,9335137974922383892649),(759,1085494517682479280),(760,7969862718693181554784),(764,4685981958111276490793),(768,21104030004186244424891751680094715948),(769,4686036000755103023157),(770,88255274455431388676268036),(778,130300517253180),(781,628946386445513125418786996417),(795,1013428127551529120),(801,980486898678163469707078221865),(803,626466878298031264889001279512),(804,302088200883787143912926838834),(816,139102986444852),(817,4612194984565687418948),(818,9335137994713458876569),(825,213856219611140),(826,53332622876704),(827,216055242866692),(828,1787951593732325385),(829,69825297104947),(830,213858904293420),(831,222652312633348),(832,3318039),(833,15089675365617135403014),(834,59380406575172),(835,172880058983147226134990868334546285281284),(836,3800484196624749502471),(837,3350793),(838,22541666271239),(839,1139536062668251304),(840,3318029),(841,116560447070262),(842,3186967),(844,3252503),(846,117661972742198),(847,3350807),(848,572024230469533743),(850,3219749),(851,3252517),(853,3350821),(854,3186983),(855,117661972824128),(856,3252519),(857,1031386441974095889),(859,4612240023311276949550),(860,216057927548972),(861,14646976032994075500562),(862,217707194990636),(863,213861052039244),(864,222105241501740),(865,224854020571180),(868,37783101318063511000547374),(869,216060075294796),(870,8560320691077555593380),(871,508963389318815791),(874,572013783632502857),(875,59380406329385),(877,2761029),(878,3252549),(879,3318085),(881,3187015),(883,3252551),(884,3318087),(886,222657145061452),(887,218259904036963),(888,217709342736460),(889,224307217989731),(890,139103254085719),(891,391853304319385607),(892,106115020210324),(893,69826370846779),(894,3318097),(897,4612194960923569856553),(898,3542202753600629358668),(899,3318111),(900,140202833862860),(902,37783101318059662709833774),(903,13429788191944442880044),(904,2213848004917117108228),(905,2213848004917117394950),(907,572017630178107414),(911,4612194985665198825513),(912,8892362091552025682056),(913,534854477731978009061391564837),(915,572010483352567863),(916,314470321470442572765213671500),(917,28715308972093318854197292),(918,1139542662422692044),(919,572010483352526873),(920,959350843269857414),(921,117108257235078),(924,84023517686049007905202200),(938,495452588758982663),(963,6174711827),(964,8302007727800557576352),(965,453124442385416930754709610566),(966,121508719485053),(970,68725651447868),(971,4685968447311387877414),(972,563012082606710825),(973,279805279438555332391464910852),(975,279807697290302658488111005712),(976,69826370822199),(977,98531513046213137300832328),(978,12684599381),(979,72846082639510308382163104),(980,8389304380),(981,4686036006802416959543),(982,121504423968819),(983,572025879736918108),(984,139650796011693),(985,8389361717),(1032,69827377897573),(1033,563009333156831302),(1041,463922444504809545),(1042,463924093772251215),(1043,69827377741886),(1044,62129655373872),(1045,33853944789827131569438764),(1046,69825297276990),(1047,4026982453),(1048,463909248217432086),(1049,463922444504735766),(1050,68725987065881),(1051,4169401060405856100425),(1052,47832447057945),(1053,572024230469492798),(1054,67625804152854),(1055,572017629976780822),(1056,9298240004618901397700),(1057,34088551882774),(1058,572025879736737840),(1059,69827377725500),(1060,1013428127551529110),(1061,972894630990479493),(1062,8412674674845252124825),(1063,4362510386),(1064,314474553079719074496963362862),(1065,60480052568134),(1066,2555860939762476901350322098241609),(1067,990910679572979865),(1068,139104396026076),(1069,8892344074404938391697),(1070,2292093044105448341195183530106886),(1071,972894630990520453),(1072,7969862718693315772512),(1073,68726255427657),(1074,4649079440771954163756),(1075,454914145604149284),(1076,977365238222061640),(1077,977365238222078024),(1078,9335137992516583030937),(1079,64987179143083960426365063),(1080,1499238),(1081,4612104896077579534380),(1082,563001085946994734),(1083,15053106176229332672544),(1084,3800358072196287201305),(1085,69827377872990),(1086,3691421732),(1087,572017632124526614),(1088,968384434159108228),(1089,6510256196),(1090,990910679573176521),(1091,40135865606151),(1092,311994743623349224523654709292),(1093,69827377872958),(1094,8449622213886123122823),(1095,8892344072205713907872),(1096,3172948079714691497988),(1097,106115355779241),(1098,30240126607365),(1099,1139516820879122592),(1100,8892344074403931488409),(1101,1085491219684565152),(1102,4686035980413802225696),(1103,7379386762146062336052),(1104,1139543212245614780),(1105,119989577323913041765015622),(1106,3320765255823988736044),(1107,117110606307475),(1108,382838957232398341),(1109,328793011515498503),(1110,1035927981732978822),(1111,55530236583941),(1112,8560262140434176327816),(1113,1139543211641512124),(1114,571992890495336480),(1115,8389042212),(1116,9297843613625530097688),(1117,68727060791341),(1118,38083524775852071021019158),(1119,8892375584755768656008),(1120,37782363340203724858834988),(1121,9335137999664684245200),(1122,9335065933273479381197),(1123,5704810547),(1124,97926681115942210632744964),(1125,572019281996005438),(1126,1144019321397624999),(1127,4888635186668328272240811124719752),(1128,68723839205393),(1129,990910679572979859),(1130,3557171245),(1131,118207768879236),(1132,38386973868998525884678188),(1133,8892235973167320187033),(1134,68727664771125),(1135,69827377766453),(1136,55529364168745),(1137,138553499295951),(1138,574469467639149514019320365081),(1139,7969898769480768733329),(1140,68010268644528310065274940),(1141,571992890495352870),(1142,1044961021927170212),(1143,5570527285),(1144,1139543212245459108),(1145,33854018585810625662386222),(1146,508966136889843753),(1147,38387195238940657437827113),(1148,900803498021822473),(1149,2535568621801959056138523656634372),(1150,2140029502323630850052),(1151,9298240004618901356740),(1152,139100905971886),(1153,68727664771137),(1154,32989040255012),(1155,139104395690157),(1156,562985690569318417),(1157,572010484829143110),(1158,34088551882790),(1159,463926291520200745),(1160,68726255394893),(1161,454892702644117542),(1162,869291495843684413),(1163,69827377856604),(1164,571992890495377446),(1165,6510256210),(1166,62871263855890825760309384),(1167,8855464076159572877366),(1168,508960090381426720),(1169,76171219038349435975893196),(1170,4685909891719534927897),(1171,563017031214399533),(1172,2555863417153749640113457493278761),(1173,2029371555881054167044),(1174,83015275585544),(1175,62128917159968),(1176,77077323035183657610887328),(1177,79171347529820),(1178,8255144021),(1179,218254266122244),(1180,50583239565348),(1181,76171219038349435975631020),(1182,1139543212245393585),(1183,117108257234996),(1184,328801260268757017),(1185,210474894029341685010047090692),(1186,68725651284021),(1187,2576175538527269983786079416197164),(1188,572024230267854903),(1189,8412616117598292582454),(1190,68727664648261),(1191,572019281995980887),(1192,477901680581208801499799199793),(1193,4169401049959085973529),(1194,1026930671908069381),(1195,8254881845),(1196,56628540219439),(1197,68726725247061),(1198,563012082741321796),(1199,106115557081140),(1200,68725651431484),(1201,563000536661000252),(1202,9194176537),(1203,508960090381426753),(1204,900799097895395409),(1205,122602056810528),(1206,463924641380319239),(1207,139653010940109),(1208,30240126844950),(1209,47832446869511),(1210,8560320691626036052102),(1211,391851654649405462),(1212,954868682508107837),(1213,3726571094801937383449),(1214,8389402677),(1215,4686022487208381456452),(1216,109953914503193),(1217,572010485164662857),(1218,8560226109437797523465),(1219,8389042226),(1220,563017031214342189),(1221,574473094970082794893888102536),(1222,8301940149613870915732),(1223,131947905556553),(1224,1842020079102066713),(1225,127558718095469),(1226,68723839205401),(1227,563017030879158349),(1228,27204041026120537021349913),(1229,72846082639502610793832584),(1230,7969817686545534091396),(1231,1085498367650930864),(1232,328789163828887577),(1233,495452589698629654),(1234,869299193835159697),(1235,1148524020469334161),(1236,139100369068205),(1237,508946894765105169),(1238,572024230469492830),(1239,8389304402),(1240,106115691372716),(1241,33854018585804027250196524),(1242,60480052568102),(1243,1148550409083945012),(1244,6678387956154769383516),(1245,38387490413869084560539692),(1246,6752080344761731047497),(1247,968391028141875336),(1248,77077323021672859131453593),(1249,684626314707345432),(1250,8892402629996791210129),(1251,9335065929974206242976),(1252,495452590437032015),(1253,8892344072205848141984),(1254,563017031214735420),(1255,972894627769163909),(1256,508946894630887441),(1257,67103500542411431344251014),(1258,1139543209829392544),(1259,463926292795432998),(1260,14610393316862055751712),(1261,121504558719036),(1262,869298094457749649),(1263,103366240837765),(1264,4685981958109330333737),(1265,139104396026044),(1266,8855473099851636269140),(1267,463918595878494230),(1268,972894630655205529),(1269,572025879736934494),(1270,9335065929974206136480),(1271,8892402626148500578480),(1272,2089338270595290063989420543066116),(1273,2292127711867563191954186176897030),(1274,1085473625350774944),(1275,508966136420106257),(1276,4612194960922965811241),(1277,495452589698654246),(1278,100615380787239),(1279,32946549349750620708782124),(1280,572019282331623472),(1281,247727118711201797),(1282,69827377725505),(1283,31133160660864922755940356),(1284,110621361578704934185582662),(1285,1753300),(1286,7969952817076222886035),(1287,35738289045529),(1288,8389304385),(1289,8855337958878606925848),(1290,1139534415280119956),(1291,139101174472878),(1292,117661972496408),(1293,117661972627496),(1294,1135007166018068534),(1295,1135033556780195901),(1296,1135017062092513341),(1297,30226466255621554296102916),(1298,139101174407316),(1299,255033179546553311831286497284),(1300,968391031027835033),(1301,250093509938992619872183500836),(1302,563012080190693408),(1303,15033565217),(1304,69825632911422),(1305,30225285519868054475153412),(1306,33853944789815585354924076),(1307,1135017062092415026),(1308,8892344075504718643407),(1309,15032918049),(1310,68723839148049),(1311,508929300297359377),(1312,454896551270432809),(1313,309514329667076999896604573728),(1314,14647106630235101274130),(1315,8117526740522062389318),(1316,553998283530739753),(1317,4685968447310448222249),(1318,4169401060404647960601),(1319,12617949317),(1320,508963389520404559),(1321,27203930345656096844718084),(1322,563009333827960868),(1323,3136320334185749331972),(1324,508960089106317320),(1325,508960090381459488),(1326,1819489987813892140),(1327,508963389318750249),(1328,46733808074805),(1329,88859811125191751070040070),(1330,1787959290313760772),(1331,279803466603453438483109584944),(1332,4685981958111746252841),(1333,563017027993190445),(1334,69825498669118),(1335,1837530776884428881),(1336,563012082607079492),(1337,572025877320769606),(1338,69827377741871),(1339,16980082781),(1340,495452590638030889),(1341,3173083187703512612868),(1342,4648863265240792809516),(1343,19042611016973841802141704),(1344,508942496047636512),(1345,9798975495),(1346,1013431976244912329),(1347,37480722248671019093557292),(1348,6174761045),(1349,30238717452307),(1350,123709353992393),(1351,34088551653395),(1352,237713202851774116047855476780),(1353,132506252427473),(1354,69825498669088),(1355,1499260),(1356,4685981958110337048617),(1357,567488191759032366),(1358,508960089911697440),(1359,69827176046639),(1360,35737148137504),(1361,77077913376038260135502000),(1362,117110136283270),(1363,33853944789827131569438781),(1364,463924642386993193),(1365,65289669037080275546341511),(1366,539807146797449369332682391687),(1367,8892344075503443386521),(1368,68725651234869),(1369,69822679752751),(1370,8892344073854175944857),(1371,3726625152843020312601),(1372,72846562295392469364818062),(1373,572025875844210733),(1374,139103590645965),(1375,53332018855968),(1376,572025879736918076),(1377,1761334),(1378,40134926139417),(1379,8389361723),(1380,69825296998447),(1381,4648867771589669011500),(1382,68725852823612),(1383,72846488431829686724542526),(1384,33853465129440271045066768),(1385,360328107062009881),(1386,139103522553943),(1387,33853243727977340482420752),(1388,22542136057873),(1389,508966136890007593),(1390,486444291670286381),(1391,1031430430090666036),(1392,8449514115399096279176),(1393,968358042658816132),(1394,33852284393686771224117264),(1395,2576143337577404545406726624821264),(1396,1761382),(1397,56631425687559),(1398,37480832969660160073408558),(1399,1761406),(1400,981902929958609095),(1401,139103656788055),(1402,25390246441303524050518020),(1403,14429241398),(1404,22542136057861),(1405,118209714831414),(1406,4685936903971114770473),(1407,2292164853695851285129792976248857),(1408,3542202751401538994252),(1409,139103657705574),(1410,68725651152941),(1411,69827377619015),(1412,68726255427661),(1413,68725651284027),(1414,59380540940324),(1415,69827377635407),(1416,68725584339004),(1417,11953868506667541897220),(1418,9408839333338694475817),(1419,139652406165606),(1420,56629546967087),(1421,59380540940356),(1422,4685981937217938071569),(1423,139101174407332),(1424,495452588557656105),(1425,787368252881775604444546121774),(1426,1031448024424554697),(1427,9297848146914588983350),(1428,62871669742819887916654734),(1429,72846377778403339872559238),(1430,70126220901798828529885329),(1431,30829748465705265861550086),(1432,572024229395554336),(1433,123325043930958643830816800),(1434,1013430326977274009),(1435,68726255132717),(1436,572025876515348512),(1437,563009333827764284),(1438,108312969494662),(1439,549710667369639997507639894057),(1440,454889953395154949),(1441,127005673848919),(1442,118210385412150),(1443,7822068058931142991945),(1444,972895727079120967),(1445,414377900197355526),(1446,972895723387936791),(1447,1819489987478298665),(1448,571992890025566240),(1449,50583642480708),(1450,968384432951263385),(1451,40047719721693028543584105932006826120),(1452,34088820334614),(1453,2576078971043255406898245378867224),(1454,67103352950408151892246566),(1455,8412688192242478907524),(1456,7969952816526467080339),(1457,7933005274737353629843),(1458,68725987065888),(1459,68727664812097),(1460,1824027674583752780),(1461,1783495277937418316),(1462,562985690569449504),(1463,121502545199136),(1464,71939388270291888180371598),(1465,563005483926495240),(1466,574473094970082794893887996036),(1467,72846340893919642727358599),(1468,84023517582450822507331602),(1469,586853704731496090487578239174),(1470,574473094970082798742581878982),(1471,972894630655205523),(1472,463901001410486308),(1473,623994626140779625236309573831),(1474,126452360945775),(1475,77078319244940828349309135),(1476,14942425702990713929806),(1477,463924644064911433),(1478,563005485335814217),(1479,1067478469435760772),(1480,436900846203641888),(1481,33853944789817235360546820),(1482,463906499438460975),(1483,1010196855121254340687550840876),(1484,2089231806845254059076751080964100),(1485,56631426162767),(1486,68725986951193),(1487,999917878961823879),(1488,563012082338439193),(1489,563017030878896181),(1490,123709890928846),(1491,33853944789819433645621292),(1492,21103969142100037119945102567420575788),(1493,53332622876737),(1494,563003285775695937),(1495,563017030140936269),(1496,2535578529251540516355800075452460),(1497,563012081197359145),(1498,2576175538829759720132764454305838),(1499,1035950524204638342),(1500,905307647540011140),(1501,508960090381541455),(1502,7969898762884168753285),(1503,4685936895723972141081),(1504,55531511914569),(1505,454910296508121096),(1506,563017030409134125),(1507,508960090515644448),(1508,7969808679346279424133),(1509,689131017068421254),(1510,508963389319012425),(1511,1148524020469432480),(1512,6235720156976914792583),(1513,495452590638030895),(1514,972865490711117959),(1515,30226281806193013062418436),(1516,37936372719621),(1517,360328106927661061),(1518,34155475169369098644021280),(1519,508960090515800137),(1520,3394583758416736870425),(1521,999917878961578119),(1522,1842020078028251140),(1523,232759931426677612220204130308),(1524,161084493905996),(1525,14295203927),(1526,6494042136800291659911),(1527,1031445275377049801),(1528,1031448024491663561),(1529,1139540463198052540),(1531,2089231806845254059076751081005060),(1532,21103786568223535939442643953273323524),(1533,6376087637),(1534,391858252256043033),(1535,120960776315013),(1536,138552692973661),(1537,6509764630),(1538,53330676228118),(1539,222855504085979434330626260996),(1540,1148550411030347951),(1541,1013430876733087897),(1542,21104030036376312445122396702735024172),(1543,8302025743298712903840),(1544,1139543209829376160),(1545,1148550411231813822),(1546,4362526773),(1547,7933005268139210096788),(1548,1031443076219478164),(1549,572013781216280623),(1550,8707908163812835532964),(1551,14646962521644095184919),(1552,118761551667348),(1553,436884902143926289),(1554,572025878461554743),(1555,139104327958615),(1556,53332018651161),(1557,1080994217999245484),(1558,8191327264457945718919),(1559,68723839262773),(1560,1139543212447015076),(1561,9335137999112780685444),(1562,40133852315665),(1563,4686035998007800373303),(1564,436901396831920160),(1565,1139528917520589001),(1566,70126220505415531538866201),(1567,70126220906298579530875015),(1568,7969952794534355320966),(1569,35738289143833),(1570,68723839320089),(1571,549493036447866899),(1572,572025879736934462),(1573,65289669010055928600780935),(1575,968373436022988947),(1578,571992890830938160),(1579,3800421132487614603289),(1581,563017031214440493),(1582,571992890495352854),(1583,571992890495377430),(1584,1135039063399170237),(1585,508967236401635369),(1586,8892362086054467592393),(1587,1049465172316979241),(1588,53330676531260),(1589,67405584369311056089612424),(1590,534855084371945943980223701127),(1592,990910129817165977),(1593,72846340934460285912645768),(1595,1031441426146336915),(1599,76473007712840831697854670),(1601,117110136406169),(1604,97311141642300),(1605,131949919068263),(1606,8302025742199201210521),(1608,9335138000214372655293),(1609,423386197419933718),(1610,99516071190662),(1611,125906699329705),(1613,591805464962424588981524570308),(1614,125359158239381),(1615,2089062),(1616,38386715538020300621275180),(1617,8707908163810620702888),(1618,2751668241),(1619,83569393803297),(1620,563003285440069692),(1621,69826371084375),(1622,901253294632539205489865859109),(1623,123709689569481),(1626,563017029805056045),(1630,4685891865225860669488),(1631,391858251249369095),(1632,140200618278976),(1633,72846304040972138493558980),(1634,7859195780443304616061),(1636,968391031363379333),(1637,68725987065921),(1638,68723839320096),(1639,4362280982),(1640,12885696545),(1641,11073413173),(1642,9335065929424987136153),(1644,1031442526463664276),(1645,139104060407869),(1646,9335137994716411928752),(1648,4686022496006085025847),(1650,109960827248721),(1651,1013416031782568089),(1652,1148524020670898357),(1653,572025879535558743),(1654,7859218305040390627481),(1656,1677860872),(1658,1031445275242733716),(1661,38386900045993434027507756),(1662,572010485164728352),(1664,8892344074404737130656),(1665,51130982113313),(1666,114905475432480),(1669,9335137996365679403184),(1670,8892344075504449691793),(1671,1139534415213011092),(1672,55529028624425),(1673,100061396803607),(1674,123705863905296),(1675,55528894382085),(1676,463893304023654407),(1677,463901001746030614),(1678,139101979844796),(1679,47833453633555),(1680,463918595274121235),(1681,33539064520742),(1682,10804731926),(1683,495452590436966473),(1685,47832447000584),(1686,139103322218702),(1687,8892344075504718618825),(1688,6644531285),(1691,810731505945059460),(1692,5704925261),(1694,396187059444590585098147078153),(1696,4649011904371877331020),(1698,34155881069802362142638084),(1699,47832447107091),(1700,563017029335531597),(1703,88255274414892394825711620),(1704,7969961813278951940243),(1705,423386197419933721),(1706,8301994206003069091976),(1707,53332488618001),(1708,68725986893841),(1711,139652338819167),(1712,139646366089276),(1713,4027015221),(1714,123709689569425),(1716,1008928926910300366),(1717,1080990362929848399),(1719,1144037465621504206),(1720,70125593703468927116034120),(1723,8412679160296561352741),(1724,17531416839961858464342022),(1725,72846304000435343800713412),(1726,508967237542551600),(1727,1819489987276906528),(1728,436896997912944708),(1729,495452587550883862),(1730,495452587550908438),(1731,572013781216305199),(1732,55528894382121),(1733,71637415128336662732808358),(1735,3557064723),(1736,8191322753158112985223),(1737,572024230469533775),(1738,55531042127945),(1742,8892393620597372477615),(1743,8389304373),(1744,125906229338245),(1746,66498890031625530464845957),(1747,391847256133115929),(1748,572025878663061566),(1749,391853303446970393),(1751,3800484190580187258921),(1752,463901001410486280),(1755,53332018855953),(1756,29017540449518823783596048),(1757,1085497268072390820),(1760,8301994206003068993669),(1761,7969952794534355206277),(1763,3763527634444456624153),(1764,70126220505421030774726681),(1767,1139534415615606988),(1768,51682885427219),(1772,572008833883758630),(1773,391851654649405465),(1774,10847144930335655264275),(1776,4685936913316963606569),(1777,596741507091464576815783280772),(1778,55531914371117),(1780,31131795439656287464644612),(1781,436884902143983641),(1782,2515298598248603998723620597235756),(1783,17531343052985563626119172),(1785,1004372540053184550),(1786,463904850170945558),(1787,328789163828871193),(1790,69827377856572),(1791,38387564173822132165812249),(1792,4686036006804967137335),(1795,34156176249234388490338350),(1796,7969714099905612619911),(1797,17531453733450004876681220),(1798,563005485268770889),(1799,68723436593188),(1800,34088820334630),(1801,572024229798355023),(1803,454910296508039221),(1806,138546988810332),(1807,454917444138770437),(1810,69826370871355),(1811,4686036006805369921598),(1812,40134926082070),(1813,360328106927792153),(1814,283753167957860360),(1816,508942496182009897),(1817,8892402623947866505385),(1818,68726725271643),(1820,68726724976693),(1821,1032294),(1822,571987392802971689),(1823,27203708975711765798461486),(1824,508942496182009901),(1825,62129789599789),(1826,30829748429675369062522886),(1828,563017031214809165),(1829,52232104517700),(1830,1819524072808636460),(1831,572019281995808830),(1833,252556090025577527100190015492),(1835,67627347927078),(1839,56631426015279),(1841,508950742452011053),(1842,53332018733109),(1843,62129655373895),(1844,106113677393944),(1845,47831507476487),(1847,391835709717291015),(1849,69825297096763),(1850,62128782958640),(1853,69827377356839),(1854,1819489987679658030),(1855,38085775490320789081276492),(1856,123616465476733266517180420),(1858,68726724984883),(1861,572025877991931983),(1862,572024230469156911),(1863,1892478),(1865,14942245545809868374022),(1866,68726724984891),(1867,27203967257159742351622150),(1869,1139543209829441713),(1871,88859811120683203371794438),(1872,12281954406),(1873,14905541203348301398060),(1874,8892393616748611764393),(1876,562985691710447648),(1877,4685981953712290521136),(1878,14905478154053499658272),(1880,328789163828887559),(1881,4095641094161963606038),(1885,46733808082977),(1887,508958989997170729),(1889,51130847756321),(1891,563000536124137532),(1892,8892375592454497632431),(1894,4685864843627626668057),(1896,40134322102289),(1897,490917101146767368),(1900,139102985297970),(1902,3557138473),(1904,314470926228392185669124931588),(1905,68726725247027),(1906,508967235126427693),(1908,2069028632356399463574783756935207),(1909,38085258954455229361668140),(1910,138546787434550),(1912,37222765392544992020978127761417830536),(1915,8301940157310452310151),(1916,29140413915141),(1917,35737685041184),(1920,1139536062601142440),(1922,1842034374364053553),(1924,553978492522766369),(1925,70126220505421030774784055),(1927,47833118335001),(1931,139103053717710),(1934,1736791),(1935,1892406),(1938,571992889958408224),(1939,14905541230836763238432),(1940,727939572700690847966047551493),(1941,1040457422299799716),(1942,62127776047141),(1943,92368640671769),(1944,1013416030306050073),(1946,14905541230836763295776),(1949,222105711386670),(1950,222105442885678),(1951,109960826716185),(1955,34156213048131548558516238),(1957,1031444175731146949),(1959,14315123807345938309124),(1960,14905541204448148529184),(1961,123160269340877),(1963,51683154124822),(1964,69825095983126),(1969,8302025744948584349856),(1972,1139531116745236676),(1974,140195182403647),(1975,8892402629996657107120),(1976,53332152868889),(1978,12684025909),(1979,3800452665382795665449),(1980,125348016988201),(1981,33852284393686771089858576),(1984,139101174472756),(1985,53331213230105),(1986,8744747601617900642452),(1987,1035911484024823841),(1988,9335137992516583301273),(1996,40136536825881),(1997,139102986444974),(2001,139101173686324),(2007,53331481927712),(2008,900799096821628960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20525fac2df1bf9 0x22da3cec79d0dae 0xb7c4704c4d82c2 0x5c3c787ef18a3) (w 0x314e6cf87ea8f1f 0x314c3c78c4d0b89 0x1fc31980d88b8b 0xd941eb80090b42)) (q (w 0x1e0c23085c501b3 0x12a2e2c5b10c6a 0x12e403e8c731656 0x12e1b283d70012) (w 0x3c743c88ad90e85 0x1dbc4fa813d02b2 0x118406c8a190b8a 0xe8a025c6350096))) (q (q (w 0x13fc6d2852f0c56 0xf6402584b3150a 0x18d4004846107ae 0x742ca8c728097) (w 0x13e46d284910746 0x12cc004846107ba 0xe3c66140d986d2 0x6d619b81b486cb)) (q (w 0x3543b78e1d0f39 0x8342ea82070056 0x185c4f783bf0b56 0x135408081b50c32) (w 0x108455785511a5e 0x18bc0048461176e 0x3641b281790b62 0x1dba015c4b306d2)))) (q (q (q (w 0xb0416f80d593be 0x16c43c28783108e 0xac6d283c509aa 0x18bc23084b306d2) (w 0x154426785528057 0x1fac6bb893881b3 0x5e600b87f68203 0xac50541b59006)) (q (w 0xae3c086350096 0x1dba025c2df1ac1 0x1e0c025820d93ea 0x12e68084d50b62) (w 0xcde09e85a11e5d 0xd9601f803d0555 0x4b419e82a9018d 0x7ac105800f1b16))) (q (q (w 0x32742ea80770df2 0x108469783670796 0x3b242f784231936 0x3cc41368e331d4a) (w 0x12cc23085b1066e 0x18bc025815907ba 0x14c4734404b9416 0x193c160833e8553)) (q (w 0xda631c882705ea 0x1da45938ef71881 0x154426a850b06d2 0xa6c3c282a91a02) (w 0x12c25984610b62 0x1752025ca0b0c5e 0x18cc2fe861b03d2 0x18bc23085b11246))))) (q (q (q (q (w 0x1d42154cb2507b6 0x36442d82a9066e 0x11840258ab509f2 0xac3c08a0b0966) (w 0x16ac5fa402b8c6a 0x18d45468a0a8097 0x281a015c7750056 0x7f414642a988ee)) (q (w 0xda616e8dfd066f 0xa64698029001d 0x4bc48b8baf0c01 0x18e442382e1059a) (w 0x2454423412f89da 0x454138838f904e 0x357c276853d027a 0x9c63c086350cbe))) (q (q (w 0x1e0a1dfcd5f16c9 0x9c6015877b04e2 0x2032248c0170fd9 0x18bc3c245c58c5e) (w 0x1a3a138c2710bdf 0x9c42f582eb13c6 0x26c2138c7810ede 0x3c7408042eb920e)) (q (w 0x285c17587808203 0x5a43b643138626 0x19742d5877d161a 0x7400745eb89aa) (w 0x17f60028778803b 0x40658185eb0202 0x4022f5c6f50ff1 0xc4c20a82710c6a)))) (q (q (q (w 0x42a080c78113c6 0x11940ae441581ea 0x40631981008c03 0x1a3e3fd8d771619) (w 0x2b5458681691435 0x18d4581868f000a 0x341430b468f8c66 0x2b543fd46f98bd6)) (q (w 0x1e4452486688f1f 0x21fc3fb479d9006 0x3843ce8005002e 0x175c11682ab0f1e) (w 0x4f42f58d5f0df2 0x1a3c2d589d50c6a 0x97c16083130056 0x9c43c08101142e))) (q (q (w 0x166c2e18ca284bf 0x9c4141877504be 0x97e3c0810105da 0x69c46d812702b9) (w 0x40450b825f112e 0x4063c087750056 0x3d42093c4bd104d 0x2e8a0aecf251cfa)) (q (w 0x2da4793425f8c42 0x1a144a584808627 0x1b0a342c7bf1296 0x97c144468f85ae) (w 0x1be64c8887684bf 0x2f2a0e0c1c10edd 0x47c0928bd501ee 0xcd62d683348f1f)))))) (q (q (q (q (q (w 0x17523cec461119d 0x33414b47eb8416 0x233e2868f56912f 0x3aa2331c5ad0cc5) (w 0xdfc25048db85ee 0xbec77540ef81de 0x24ac153490785fa 0xa4c3b749158546)) (q (w 0x269c67489a48527 0x2cec39183349257 0x52419847238b5a 0x264607587789297) (w 0x1c124d3c2d90f99 0x2a3c49b49d58c7e 0x72e0e5874a93bf 0xea23a5c5df0e19))) (q (q (w 0x154a1d4c14309ce 0x5641fa8d651a5a 0x281e1a48ca093eb 0x193250dc6bf1e9d) (w 0x24da035c2dd00d6 0x122223cc62908f2 0xf643964a499e96 0x293c3b743d989fa)) (q (w 0x293e02f810a8e5b 0x2a161a18e9b067d 0x2abe58785150a75 0x392428c830310a1) (w 0x32ac43d888b0f42 0xe346364ab58c72 0x188c2af828a95ab 0x2b24306455f8c4a)))) (q (q (q (w 0x2a9c48b4ac98bc2 0x18e42728a730376 0x39320ddc5150a1e 0x2b3428e489d913a) (w 0x2a8e2ca8aa28a3b 0x14f2462c45d1189 0x189c0354aa789b2 0x178454f860c80d7)) (q (w 0x2cae1658d62964f 0x95a5b2ceab0661 0x7f4500425786fa 0x2ede0a08efa83fb) (w 0x2f2e4a684390769 0x27cc32480bb093d 0xeac1d689371632 0x2c9c3218e4906e6))) (q (q (w 0x18e42f08a9f1d1a 0xdce0308057082e 0x1c3448b84f510a1 0x1bba1b9c41706e6) (w 0xc143148adb0b5a 0x19fc07686d30176 0x2ecc36086bd03ce 0xc2c53a849d0756)) (q (w 0x11d428b849b104e 0x18402b863906e6 0x5de0bb876e83cf 0x1dba148c2910edd) (w 0xb8c3b74295852a 0xba6174876e85c7 0x1dba14bc2970edd 0x3343b740c98192))))) (q (q (q (q (w 0x33e067876e819b 0xbca0bec17d0edd 0xb9c3b742f38506 0x6160c2876e85cf) (w 0x62a0c3c283030d 0x215c3b7418b8506 0xc2e4f4876e860b 0x1dba1b9ca290edd)) (q (w 0x24043b743ad9352 0x126e4d2876e882f 0x1dba321ca250edd 0x28343b74857963e) (w 0x2696552876e9203 0x1dba4d4cc0b0edd 0x33543b749e9989e 0x283664a876e93e7))) (q (q (w 0x1dba512ccc50edd 0x33243b74a299906 0x2c7e638876e954b 0x1dba605cd510edd) (w 0x2d843b74bc99792 0x36e14180da96c3 0x1dba620cced0edd 0x36843b74bbd977a)) (q (w 0x26e64dc876e989f 0x378a570cae10edd 0x325c3b74c538506 0xca6194876e98b3) (w 0x1dba366c6cd0edd 0x191c3b746658cca 0x31b6780876e8c8f 0x1dba1b5c36b0edd)))) (q (q (q (w 0xd5c3b7484d909a 0x11ae235876e86af 0x34da5a1c2831685 0x234c3b74c6f8506) (w 0x2dfe5bf876e91a7 0x1dba453c8a70edd 0x25d43b741838306 0x35e14180d692eb)) (q (w 0x1dba0d1c1a30edd 0x2d543b74283966a 0x2d56608876e966b 0x1dba44bc8970edd) (w 0x2b43b740298052 0x2d8e5b1876e815b 0x1dba069c0d30edd 0x3cec621476f9256))) (q (q (w 0x50417e88b51566 0xd644638d169257 0x1204313828a86b3 0x722463c0150026) (w 0x2d5c1e54c11849e 0x2d5e0ab84611132 0x1c12346c0e70d19 0x19ac4138c718822)) (q (w 0x2c1c1d94c738c72 0x29940854c75961e 0x22a6454828c98f3 0x382a63dc06519e1) (w 0xc0413b82a51c7a 0x31f60b38163121a 0xc5629483151261 0x38d41568a9f1c7d))))))) (q (q (q (q (q (q (w 0x222c6fe8d930c16 0x24c631c8e4910f6 0x4b24f6c9ed1ec5 0x129c52444d189a2) (w 0xf3402089749493 0x1a3a640cb7f0786 0x55c5de468f858e 0x31a45508e4c9907)) (q (w 0x2212550c1490dda 0xe7c3c14885895a 0x21244e983dc990b 0x22142568bff18de) (w 0x321e2858d2e93a7 0x1e0a647c95d1041 0x25763c0877d12ba 0x176438b4c958226))) (q (q (w 0x32543c287730f02 0x3c1ca84a501c2 0x18b43b8850b095a 0x12244698347190e) (w 0x18d45f784ad154a 0x35c4e94c8795d2 0x9d2643c50b190e 0x9d61ca84ad1092)) (q (w 0x323c64ac9eb0f05 0x196c1a387810efa 0x4a40f582bd1856 0x1e0464a87848253) (w 0x8a404b815b0226 0x303c5b885fb03d2 0x4a426983dd195e 0x128c01e80431a5e)))) (q (q (q (w 0x2ffc244800f04ea 0x15f45f784ad0c5a 0x4a6643888515d2 0x21241ee852113a5) (w 0x12b400688d30182 0x9d2094c129110a 0xdc4065800f01fa 0x12b42458129110a)) (q (w 0x20bc1658a268253 0x9dc145816d02de 0x1f120adc77d0f06 0x1e0a0adc15b0f66) (w 0xa4c1608785108e 0x2dc31680e102b6 0x21240608cd909aa 0x13fc31a84f907ba))) (q (q (w 0x18c43bf81290a02 0x203c3d78816816f 0x72060c8191036 0x306400ec3c517c6) (w 0x121c00e415b86ce 0xd1c0ad895c803b 0x56c00e80c1091a 0x2bc431685250c62)) (q (w 0x135425683dd195e 0x4a427f84f90a02 0x29e43b640c1816e 0xf44cd87710efa) (w 0x30463280b701fe 0x18d4256838d1092 0x212c007403d95d2 0x3fa00ec38d003a))))) (q (q (q (q (w 0xf42eb8ab90086 0xe342928849016e 0x7201ec6350182 0x12b4292803d185a) (w 0x30423080b70252 0x4a427c84ff07ba 0xf612588b4803b 0x222c41384e10e51)) (q (w 0x13d44234043908e 0x1282021c2d90086 0x360a05bcc930b1a 0x2da060c1970262) (w 0x2de0758c3d0cce 0x3fe15086251551 0x37ba094c1f715b9 0x29543318ac70032))) (q (q (w 0x3284445415b8b5a 0x245c28781ff1376 0x54c4db4275908e 0xff4619856e86e3) (w 0x1dc2250c01d17e6 0x134e3c184a38b62 0x5545e4458d8606 0xa944b688908bf7)) (q (w 0x3fa32dc62708e6 0x58c76940ff832e 0x12c407e811c8e53 0x37a4597411d80ea) (w 0x244c6c4887d04f2 0x5a40e4805b00a2 0x120c1f48b5a80a3 0xfb42de405b88fe)))) (q (q (q (w 0x212e59888a48f5f 0x22162cf817f0af5 0x243232dc6230cb5 0x1834448c21b043e) (w 0x9fc079495d8476 0x3fc47582a7006e 0x1af44d98699032e 0x5a43d7499b85fa)) (q (w 0x1ebe0f18e0f1c72 0x297a4e9c3f30a11 0x3b7414487130c4a 0x201c40482df14bf) (w 0x1e0c4be8aa98f26 0x1ffc29c87429573 0x195a29cc0050f22 0x16ac52f8add8582))) (q (q (w 0x2c0c29c87910ffe 0xfcc23688e3000a 0x11146ab45398856 0x25f440e874d0f23) (w 0x2074554880a903b 0x14e41e283911e2e 0x2ab21c8c02d09aa 0xd9c59284ff195e)) (q (w 0x31dc0078075083e 0x2aaa29cc4b710be 0x3c5c55c445188a2 0xb425b839108a2) (w 0x164461f439180ea 0x3c5c26789d2903b 0xe5456a84a5078a 0xe4403a84b701fa)))))) (q (q (q (q (q (w 0x48c05581dc8723 0xfcc023804908da 0xad418c83c911c6 0x207418583910b3e) (w 0x31dc007853900ea 0xd9c20f84b710be 0xad65dc83cc808f 0xa7218cc1150a81)) (q (w 0xf7427e83190f66 0x11ec1d2855900ea 0x107c1f9842b09aa 0x166c15a844f08ca) (w 0xc2c0238c7710be 0x217c0078367096e 0x1da2023cc77096e 0x1d8214ec74d19e2))) (q (q (w 0x150215ac74519e2 0x25f414e43919386 0x13f415a804d008e 0x1184232844f07ba) (w 0xf241e1804d07e6 0xa762cd804706ce 0x18cc43e897d0f89 0x238c1d18f2b02c2)) (q (w 0x14c414e8493000a 0xd9c61d81f0856b 0x50c47241f198ca 0x25f40f887690787) (w 0x13542cd804706ce 0xf341e1875e879b 0x166c0238367056a 0x14042f542b589aa)))) (q (q (q (w 0xe8c6268f2a8787 0xf0c14e880b11c6 0x108430c43a3856a 0x81c0c383dd03a2) (w 0xd9c2bb8573003e 0x13fc59284610b36 0x61e14e83a30e42 0x18b4406804b0ae5)) (q (w 0x202c2cd801d06ce 0xad40c3801d03e2 0x12c06b8c188097 0x12e1b38489008e) (w 0x61e1ee844f0439 0xd9c0258b7f001d 0x61c22d829883a3 0xdac1b381d1030f))) (q (q (w 0x1d820e8c59b0096 0x32943c941f18722 0x10ac0f883190e8a 0x119426a8b25008e) (w 0x166c1b5800f0532 0xd9c025848916fe 0x26443dd420783a2 0x18440ee421d9a26)) (q (w 0x1040248207110a 0x2dfc1b5800f0532 0x1061b3859b0096 0x43c09f81150e89) (w 0x1354592804703e2 0xa6424484650856 0x3c02083c9009a 0x2dfc2cd836b03a2))))) (q (q (q (q (w 0x270a020c3670096 0x1502025c143008e 0x1194215804b09da 0xd9c2e185728097) (w 0x12c3c181d18b36 0x12e02084b30ef6 0x7c602084b30ef5 0x21fc583858311e5)) (q (w 0x13a426c8d53124a 0x144c6d489170606 0x13b448b420781d6 0x10425488010533) (w 0xa762e185ab03e2 0x17fc02382070ea1 0x81e0f8829d0b56 0x249443f85831031))) (q (q (w 0x1da40758dc91aa6 0x170c14e8513040e 0x81e0f8859b008e 0x65c0e289850b11) (w 0x30607580c0853b 0x166c1b382070ae5 0xd9c14e877e840f 0x12e3b6804b0b36)) (q (w 0x16041e389971031 0x3ac5fe82a5119e 0xa76311861d0c4a 0x13a426c8d231c7d) (w 0x974325864d0386 0x1d943b48197104a 0x15cc2d5829d0ea6 0x189430e8623197e)))) (q (q (q (w 0x166c1b383a50096 0x12e002804703e2 0x166c025816111d9 0x12a43bc82071d1e) (w 0x334c0bf40418082 0x106020859b11da 0x300a025c6150af5 0x1043b8420781c2)) (q (w 0x2ce05987848083 0x1e1412ec5ab0531 0xd9c2cd862f0ae6 0x7443c1804103e2) (w 0x7466ce84168083 0x3a038c07108a1 0x7c666c8aa5019a 0xa2a14cc51310fd))) (q (q (w 0x4ba14ec1bd1bd2 0x2274196412f8a26 0xdae1608722856b 0x13640fb8b391095) (w 0x53c09b833309d2 0x18e416988471746 0xe462878aa683ef 0x332a1d1c8910cd5)) (q (w 0x18ec2a08bad080e 0x35e21e1c4ed0c9e 0x7fc19543c78072 0x240a124c2490c16) (w 0x10fc304432b89e6 0x504131892a879b 0x107e372838a87e7 0x1764593839b1cad)))))))) (q (q (q (q (q (q (q (w 0x6ec1c08b4a8843 0x38920ddc51509ca 0x11464158ba70822 0x1ae430e86e50f45) (w 0x395a22dc6fb0cd6 0x222a236ca9f0422 0xd245f444ff8bca 0x120c00c817308e2)) (q (w 0x243229cc93908fe 0x210a0cdc3030336 0x1ce2308c90d006a 0x1b2c34b8c291942) (w 0x2acc79d461588e2 0x1b2c20f464d8662 0x15a60ff8568883f 0x10161da84051785))) (q (q (w 0xa843138fa308fd 0x22ca390c5b10eae 0x12b406e47398a06 0x1d4e29a877881bb) (w 0xf641ee479395de 0x14040238c8d10da 0x282c25c8157138e 0x1d7c0028a1887b3)) (q (w 0x39a406e43d987b2 0xf1206ec53107b2 0x116406e839312ca 0x12b44e3813d07f6) (w 0x31c172812c87b3 0x36c4968659018f 0x1fc0898661020a 0x2dec1e2804d0b4a)))) (q (q (q (w 0xfec061801d01ba 0x271c09e84590a06 0x17341ec85c9095a 0x1e4c140877e81b7) (w 0x152428585c90f02 0xf6422c84ad0a06 0xcf206dc0db06ee 0x7542e8812d8f62)) (q (w 0x341e280890b42 0x194c1fa811306ea 0x11341c68b7b0b6e 0x75600e84ad004a) (w 0xf2a005c00b0449 0xf2a083c59f020e 0x41c04483c50ad6 0x2c08981d5001a))) (q (q (w 0x18dc1fa80e1027a 0x941c6844d1092 0x1e4c32f829b01b6 0x2e25680dd020a) (w 0x195c160882f1f01 0x36505800b8016 0x2e006800b0bf9 0x3614d821d1a49)) (q (w 0xa6c292821d0211 0x9628081cf027a 0xff4044cc6f0949 0x942a48419001a) (w 0x122c28081cf191a 0x222006c0c50a02 0x129c2a4848b0832 0x143af852507fa))))) (q (q (q (q (w 0x362808c8d001a 0x1d4400680211415 0x19bc264851a804b 0x343bb40898cd6) (w 0x3b6426a8be0801b 0x34012840304ee 0x5647688736801b 0x343ba4025827a)) (q (w 0x32442d3400d8016 0x154c19c8d0b0c2e 0x140c2e4865d08ba 0x17247ba865c818b) (w 0x157c2b140db8a06 0x3763ba877d069e 0x2c32e88a10b56 0x346e7882f0582))) (q (q (w 0x1e9a06dc0db0eee 0x8b46294107894e 0x2e3c0f7808b0c2e 0x35c1d080c507e2) (w 0x31fc42d82e50672 0x12840838a150186 0x1de42b783fd094e 0x140400284bb1f12)) (q (w 0x316006800b01b6 0x30c1ee8f751a39 0x1de4006856f094e 0x13ec32c40d7800a) (w 0x29dc24140db87ba 0x1df2083c82f0582 0x3406d41138b9a 0x1972006c82f0582)))) (q (q (q (w 0xb0400685030226 0x156406e400d905e 0x36c2b0810681b7 0x1ddc005887d001a) (w 0x24fc3bb400d81ae 0x151c06dc64301af 0x198206ec00d0042 0x41e00687770a02)) (q (w 0x564089cf3f0ea1 0x2c06e89ed027a 0x73e061800d1f02 0x195c2d58f3f0b7d) (w 0x347c0863113c6 0x272c09e83f5020e 0x30c0e7850307ba 0xa5a0eac00b01ba))) (q (q (w 0xd3c3b1422582fa 0x1cd4172c3b50d66 0x384085875b0ece 0x23e42158419094a) (w 0x1cd450982e48743 0x43c47c875b0ece 0xe842a8813d11f2 0x41c06e800b0eda)) (q (w 0x7541ee83f50a4a 0x7560e785030186 0x754194813d0225 0x73c28183dd07ea) (w 0x2c06e800d0186 0xca42a286608227 0x3ac20e7c113001a 0x100c26a8b4b032a)))))) (q (q (q (q (q (w 0x7560e7876d020e 0x2f845a581950e41 0x41c26a80dd001a 0xd0417a81cf0eda) (w 0x44c2a281d5046e 0x1dd400684031f02 0x140c27d83dd0016 0x41c2a3800d0cc2)) (q (w 0x22ac54783f28017 0x3761be8b14801b 0x159400a85af15e9 0xc0c1d140158ace) (w 0x2be433f815c820f 0x1bc456888a282bb 0x178c28c840e839f 0x31643b641d5961e))) (q (q (w 0xca617e860285cb 0xd0607180e70ce5 0x25c4085803114c5 0x7ec35186ad0682) (w 0xc0c55d8ea28063 0xd06272877683f7 0xc21d0c4e70f71 0x135446e403184ee)) (q (w 0x17c53289d88747 0xed608781091f5e 0xf5e1eb83db0a0d 0xf6600585b10f75) (w 0xf6e07a800300d9 0xad43478a9f16a1 0x10f41c886ed07aa 0x10ca0a8c63902a2)))) (q (q (q (w 0x11c42642b58a2a 0x273c2f843919882 0xe44255893f16be 0x13444f443918ef2) (w 0x2c7c149800f05c6 0x3e0428443f1927e 0x55c5f184cf0526 0x24fc07e8bd50242)) (q (w 0x2c7c1b983f90956 0xfc41b7839087e7 0xdce3bc837307e6 0x35820efc1df0ed9) (w 0x7c14a439189e6 0x1dec0ab84af024a 0x3a00fc779019e 0x1dec25781571816))) (q (q (w 0x2ec200fc779003e 0x2b5477843f39a92 0xe54004835706ea 0x5fc3b6435780ea) (w 0xb043d4877686eb 0x209c6d88b1687eb 0x1f1c039876d009a 0xd1417a8237104e)) (q (w 0x142c29383f5067e 0x3f4091863517c6 0x55c01084af0f06 0x1de41b9801f0ef6) (w 0xe3c053874e803f 0x1bc276853d0a76 0x1e43a7433f846e 0x14ec1c780a7001e))))) (q (q (q (q (w 0xdce1a082370a7a 0xdcc1f8c9cf07e1 0x1fda19fcc0b067e 0xb0427688470722) (w 0x2f8c1f8800f01aa 0x356605833f0a16 0x211c3f48d590e9d 0x1fdc3d28292867f)) (q (w 0x211c160834486e7 0x4641b98341046e 0x1dd206ac0d50956 0x54c08cc7371ab2) (w 0xb0414840d581aa 0x35631680d48683 0x12fc29e8ac704e9 0x18c415a813d0efe))) (q (q (w 0x1ddc00784e51816 0x18b425887370f0a 0x12c403a808307e2 0x7c3bc80d500fa) (w 0x20e064829480fb 0x1343b68db115d1 0x1de4561877900fa 0x3564b584a480fb)) (q (w 0x12c414a8b3d0789 0x150421580fd01f2 0x1dfc0cb883106ee 0x33c5de813d01c2) (w 0x9d625884ed0eda 0x1dc215ac8471029 0x1de403e855704ea 0x18c43bc88d7003e)))) (q (q (q (w 0x220406a42758ef2 0x33c06484ed01ab 0x9d44738121022a 0x1f400f87790962) (w 0xdce5418b4a84eb 0xbbc183823b1e8d 0x1b4c36084130822 0x19fc325853b0e2a)) (q (w 0x260c2168673000e 0x2d2c1a8861f08e6 0xb34241847f1782 0xc84016879505c2) (w 0x18d43db801f09da 0x2d6a183c779141a 0x18b43f44391955e 0x3cc1578942878b))) (q (q (w 0xf141a880070d36 0x11cc2418105005a 0xe4400781ff08fe 0x120c1f48779020a) (w 0x11fc30f864f03fe 0x33c183801f12b6 0x1ddc00f84ed0192 0x1e13a876d127e)) (q (w 0xb040a9862d067d 0x12ac14984ed024a 0x54c5a38540860f 0xc1c3bb433f827a) (w 0xd1c2d58578860f 0xa5c16089630ca2 0x3834272877d030a 0x3e407e8775001e))))))) (q (q (q (q (q (q (w 0x72a08dc3070236 0x33942a041cb92d2 0x139408d813d02a6 0x1f413a8007060e) (w 0x220a003c01f0ef2 0x7c3be8775069e 0x46e6db873e80fb 0x2d2c0a389830e9d)) (q (w 0x72c08d84e70a82 0x33c064800f005a 0x1c3c18643003e 0x1e0c7c0807d13c6) (w 0x263c3ba407d800e 0xa841a481a08237 0x183c47a86670c2a 0x6863138515079a))) (q (q (w 0x25446be85d915d1 0x1dc423f861f0342 0x14ec3c287750f02 0x2d547c0876d0236) (w 0x1c3c1807d02a6 0x190a03ec779003e 0x139c03e411b8192 0x1f63bc8635003e)) (q (w 0x1bc18f80950121 0x1e0a048c1530012 0x3a04ac00701b6 0x35bc1178d910e5a) (w 0xcf463683d7063e 0x46c05689e30cb2 0x14c47c081cd0c6a 0x15042228736815b)))) (q (q (q (w 0x54c056878109ce 0x25403e8b35027a 0x1de40038783003e 0x1502003c7790c5a) (w 0x44406a407d8396 0x12c45b1813d019e 0x2b64408b74812b 0x168445f8ae102fa)) (q (w 0x3565b184b1010e 0x1fda06dc62d0ef1 0x211c4b0881506aa 0xb042ce84ed0343) (w 0x33c0be8225117e 0x26ea13ac53104de 0xd242c38ac705c2 0x34c440a880f08e2))) (q (q (w 0xc1e5e0847f0906 0x16e42f288d9071d 0x245c56382e1136a 0x1fdc3f787f1067e) (w 0x295a183c4ed060e 0x2c24709802d12aa 0x3c23f84830c72 0x227c3f487e10fc6)) (q (w 0xb0414b80c9060e 0x165c2ce818d0342 0x9d413688bf03ae 0x13b406d877901aa) (w 0x7c298800704de 0x1ddc5e0877c805b 0xb40bf84ed0eea 0x1de4298826f01aa))))) (q (q (q (q (w 0x1d02016c01f000e 0x1dd42a0844110ce 0x9bc33280d50efa 0x2d540a9813d0a62) (w 0x135414881610f06 0xb43c18f810cc2 0xb6003801f0ef2 0x1e0a0bfc11b001d)) (q (w 0x9bc06a817f0232 0x20403d80730a62 0x1ddc433877c81ab 0x3543bc41198eea) (w 0xb60168007003e 0x89400780fd17a1 0x1dda06ac11b1f02 0x139c3ed417f89ce))) (q (q (w 0x14c4137817e8343 0x8945718c1682ff 0xd5c4b784a4844b 0x33c088800f1102) (w 0x12c459a822502a6 0x44608d8f8104de 0x9d609e815300f9 0xc1e298811102fe)) (q (w 0x46203ec11500f9 0x24456f829102c2 0x3e0403e826b0676 0x33c007853104de) (w 0xc1c06a86350236 0x1f60bf85310222 0x72c135817f0631 0x9d41a2409184d6)))) (q (q (q (w 0x3541608d6081ab 0x1f43c1817f0122 0xb044dc82b48123 0x2b8404a8781044a) (w 0x2445b18b35010e 0xb40bf807d0f06 0x7c3bc800701b6 0x7e0648292800f)) (q (w 0x2fb2016c1531c11 0x3c74003407d84b2 0x1fb460089328123 0x11c3ba40958c8a) (w 0x3c480809081ab 0x55c4c68bd51906 0x115459441118972 0x6242468c211e96))) (q (q (w 0x3c742fd82831452 0x257c133849b045e 0xa4c17182e9000e 0x12d478e411982ae) (w 0x46600381190237 0x12d44e78bd50119 0x46404881571aaa 0x2d8478e408d8222)) (q (w 0x47c00384930206 0x444046815717aa 0x1a046c0070236 0x10404a4091802e) (w 0x1864285841d08d2 0x17d4604893b133e 0xba44af831106e2 0x2341498f810f06)))))) (q (q (q (q (q (w 0xa4c17182690122 0xf0418280948207 0x142c20e8d6908d2 0x15b414a40959ea6) (w 0x3d4c04a86170baa 0xc441b885f51812 0xba4003849312be 0x2341498f810f06)) (q (w 0xb8c13481030122 0x13b43c840958526 0x1e0c3c0877b0e6e 0xc441a181531f02) (w 0x234149809505d2 0x1d1469e8c108207 0x19445dd86c88223 0x1e04088811989da))) (q (q (w 0x3e043c182c1000e 0xa4c4af820f011a 0xce414a81610eda 0xb8c4498267012a) (w 0x25614980910206 0x126c3bd82f50165 0x3e043c180070926 0x54c04a808d0526)) (q (w 0x40e24983be8167 0x1a088c4ed19f9 0x1dec7c087830206 0x2340598a2f012a) (w 0x2c3c523408d8526 0x2ce2488006812b 0x211c19f89b70fed 0x83c08c87f304e2)))) (q (q (q (w 0x1c04682c112be 0xa4c7c0878309da 0x2ce00380b3002e 0x40e27688470bdd) (w 0xa4c7c087830582 0x291c0594119811a 0x20342ec878a8237 0x11c3ef837d0c5e)) (q (w 0x5841608335100a 0x18cc40380071452 0x464404808d0166 0x4661498f810f06) (w 0x1e0c3178a251019 0x23414980b31f02 0x2b4403383b1068e 0x135427080950236))) (q (q (w 0x18bc406884714e6 0x1db4160880706fa 0x18cc1378f810f06 0x17fc13882930166) (w 0x40c003808d0232 0xa4c7c087830582 0x45c6aa40b3811a 0x23407b80fb001e)) (q (w 0xd9401440fb8166 0x13543bb8d55096a 0x26c416082950c9e 0x234003801705d2) (w 0x3e043c186390166 0x3ec08f40298526 0x2ce0598157096a 0x18bc05980290fed))))) (q (q (q (q (w 0x1e003808d002e 0xa62ec837d0f15 0x35a039c0730ed9 0x1eda003c0070122) (w 0x2bb2046c7bf008e 0xfa43108051135a 0x243c36b8d891dba 0x83c0c5807d0eda)) (q (w 0x61a028c00703d2 0x3e6c2d084fd193a 0x2460ed876c80fb 0x1db45908c8b0f09) (w 0x15ac2b885c303b6 0x1c6428655171e 0x2e7c25283770efe 0x2b0c07e86310c5a))) (q (q (w 0x142c7d840b38912 0x3f4091813d005a 0x3f443040d78166 0x3ec5b780d681f7) (w 0x3f4091813d0a16 0x2cc78b8c8481af 0x2b0c00380d7185a 0x21bc24a87808167)) (q (w 0x1443b6809d00fa 0x1dfc39b877d1a22 0x11c016882f0592 0x2204252850b000e) (w 0x191407e8121137e 0x1c642862d0f0a 0xb656186310166 0x14625889bf001e)))) (q (q (q (w 0x26ca03ec2ad0df5 0x19ec4a4809d8822 0x163474640b38c42 0x2edc109871081af) (w 0x424199802f065a 0x31ca07dc2d1021e 0x1cda081c4dd09de 0x219438f4117828a)) (q (w 0x46e0a087508233 0x282a0bfcca70ef5 0x1cda0c3c4b5095e 0x3dc007814500f2) (w 0x4f408f8bd5024a 0x48c037811680f3 0x1e449f8a0d017e 0x46c51d813d030e))) (q (q (w 0x16e44a68b1a80f3 0xc947138916817f 0x10ac2a788e909aa 0x2fec28d4117827a) (w 0x72e00e8776830f 0x230a0edc0410ee9 0x1a72107c4610b36 0x2d2a112c7bb000a)) (q (w 0x2b34553422f8c22 0x99e2d0876c84b3 0x1e22134c0070ea1 0x12dc42f426f8966) (w 0xad62f28bd284eb 0x11b2171c0c313e9 0x17843a54307842a 0x97e169825e8633))))))))) (q (q (q (q (q (q (q (q (w 0x74209bc639026d 0xe0c0ea41d18ca6 0xc7e2aa868883ab 0x1db219ac3d3128d) (w 0x9943b6426184c2 0x5de0bb876c84cb 0x1db2135c26b0ed9 0x16743b6426d84da)) (q (w 0xcfe2c9876c8673 0x1db21aac59f0ed9 0x16643b643578b2e 0x96e12d876c86e3) (w 0x1db2040c0810ed9 0x21c3b64085810a 0x1ee03d876c810f 0x1db203bc0770ed9))) (q (q (w 0x69c3b6417d82fa 0x6a60d4876c834f 0x1db20d5c1ab0ed9 0x5ec3b641af835e) (w 0x1fe03f876c82f7 0x1db20e9c1d30ed9 0x7643b641ad835a 0x75e0eb876c83b3)) (q (w 0x6ca0eec1dd0ed9 0x6e40c441b38372 0x9ce0dc82728313 0x266a0dcc1b90b51) (w 0x1ca46fe438384fa 0xdd42bb438f85ba 0x1f2402387ca8723 0xaec17943bf8fa2)))) (q (q (q (w 0x6be0d782aa8577 0x7240e28b371ef5 0xf061b484bc85e7 0x2620aece6f02b9) (w 0x86c0594099953e 0x2ce15182a704fa 0x282423a8e810e49 0xa8e690837d10aa)) (q (w 0xbf44a48bc50165 0x14d43c140b38c72 0x42c009828a87af 0xfd609a878687e3) (w 0x3ee168846f01f5 0x1e1c33f42d18282 0x103e59388a487f3 0x18e427485150a66))) (q (q (w 0x99412d81ee8827 0x21c13383ca8833 0x2d401d80b0883b 0x2ff42c089708077) (w 0x1c3205ac62301d6 0x32c08f443389c2 0x113603d8dc0887b 0x1e0221ec0f70879)) (q (w 0x1d7222ac88b170a 0x2c0a22cc769000a 0x3a22ec4931686 0x113421e899d00e6) (w 0x11a66428770887b 0x11b63bf86330a6a 0x162c22a80e113f9 0x1e0c3ba837d1346))))) (q (q (q (q (w 0x17642be85ff0a6a 0x2ad43b8445588da 0x11b42ec85350f06 0x1cc016445588aa) (w 0x11b61678e40805b 0x394a237c5b10ead 0x42c13d8de9006a 0x1a40b48d89115e)) (q (w 0x2d0457a448992f6 0xdc08544919bee 0xb4c47040338066 0x27344ab893e806f) (w 0x2040af44958e46 0xada24dc121023e 0xdbc24644bb85b2 0x133e2d68bf486df))) (q (q (w 0x13ee6168f170ca9 0x13ec29684231edd 0xb227dc5c3127a 0x2d2472740098012) (w 0x86c722402d9196 0x65c6f98b3e8a07 0x14266e1899c8a0f 0x149e067817d052d)) (q (w 0x202a296c3750529 0x22b4048453b8dea 0x9940ef454583be 0xf8e1f18d4084cb) (w 0x151e17e87ab0361 0x12722a9c01910f9 0xf5224fc49f0816 0x1c342d98e0f0d06)))) (q (q (q (w 0x1bdc36e835e8abf 0x16cc2af86f10002 0xac4325455f8b5a 0x20c00742b18b66) (w 0x74e039807b03a6 0x90c5a78a5d1c21 0x15b603c8a2c8ad7 0x1caa17fc2ff09fd)) (q (w 0x19ac429887b1cbe 0x13fe31c85551376 0x5b62dd816d0ac9 0x15960b484e71271) (w 0xfc0f7817703bd 0x8140c5403f8352 0x4b6176812c8317 0x146043827500a1))) (q (q (w 0x20542e18add037d 0x36c2102c56509ce 0x28e213ac0670496 0x16c43db42ed8a4a) (w 0x16c43dc45718016 0x10622bcc7cb0016 0x1066309861718ce 0x1efc2d58cdb1c2d)) (q (w 0x16063db88590d0a 0x164e19c83751861 0x6fc5e082db0a71 0xecc18d82a28b2f) (w 0xdf41978b8d091e 0x89c13942a38aaa 0x9ce0ac876e844f 0x22a1a2c1570689)))))) (q (q (q (q (q (w 0xfc0ec408b8352 0x223c4e083dc807f 0x153a2ccc4b502ae 0x10f22a7c4f90a46) (w 0x2f9a21ec4b502ae 0x208c31384751df2 0x7644668ce68b3b 0xd5c1368345087a)) (q (w 0x5ec2e38dba8b3f 0x153427c8cae82f7 0x9bc38484b30aa2 0x148c54683dc84df) (w 0x14ba27ccc130ce2 0x154406c89230846 0x1ec00740d9911e 0x19fc756442380e6))) (q (q (w 0x15363168a0a8a5f 0x398a2a8cf0507a9 0x2a3c29745a183ea 0x169677d8bf68a5f) (w 0x169e0a780790ead 0x1e0a2d4c01701b5 0x35e22dbc62d0ea6 0x9845e7421b8436)) (q (w 0x16fe614877a84c3 0x1e0a237c46f0ed1 0x225452c45c78016 0x30543b945c98aa6) (w 0x174660f81088b9b 0x97a2f8cc2f0f05 0x99212fcb2b174e 0x30a43a8417782ee)))) (q (q (q (w 0x9461288d1484cb 0x16ac2bd83470905 0x258c1a3804a8af7 0x12a2fdc2d90097) (w 0x1242a2404b89e6 0xb7451940498122 0x180e417887d1656 0x24ba31bc4e914b5)) (q (w 0x16fc3b846438286 0x55c3ce8b568b7f 0x12e613380870972 0x24ec30c89ef0c01) (w 0x1c4db895f0bea 0x1dc2174c2e91f02 0x10fc3cd45cd8b9a 0x318414b45f58b92))) (q (q (w 0x15d42bb802707f6 0xa42300c33f06ea 0x1fc0074655882e 0x30e45ee407f80ee) (w 0x195e54e84e71756 0xd5c12d81ab03b9 0x1ac46ee893683bb 0x1af45328cce84b7)) (q (w 0x19761fd8c608cb3 0x21f2332c1991d61 0x2a6c4864671837a 0xb2421f823512ba) (w 0x1a162d08aca8d07 0x2a02344c0070ee5 0x1034631469b80f2 0x1036034842f0766))))) (q (q (q (q (w 0xc22356c14f0df1 0x1b2615382a504fa 0x20a432883e30939 0x16d430f863b15b6) (w 0xf8e12682d718b6 0x14720f0c1e1038d 0x174695449d9cea 0xc940348a7e8a3b)) (q (w 0x347c73a849d0712 0x65c0ca82351ba2 0x1c1c37482f7049a 0x8d607583e314ba) (w 0x351c0e389730cfd 0x3ac1f18a5d046a 0x147448a824d0a3a 0x1a6a11ac0eb07c6))) (q (q (w 0x111a1f1c9f905ae 0x1c3ab449d9222 0xbbc328463b8f6a 0x192a34dc4e51952) (w 0x1f5a0ffc64f03fe 0x1c3b146d3873e 0x11242168b968deb 0x1a6c19384bf0a82)) (q (w 0x19f436186fd0e2a 0x8e42728b0b0d82 0x10b62728b050496 0x1de2224c6f50fa1) (w 0x31e435e44bf8c62 0x1bd62328b2c8d37 0x9dc5ca85a51809 0x53c1618a03029e)))) (q (q (q (w 0x256479d45a5905e 0xf0e16c83c28def 0x1ed237dc97d0ef5 0x5241e1471181f6) (w 0x243430885f48787 0x5043884721951e 0x1ca621383b08e23 0x25c2395c85d199d)) (q (w 0xf0c3b9472d94ca 0x98e54582628e6b 0x20ac71c47419156 0x1e4562474b83c6) (w 0x26fc39881248ec7 0x12ac09e81150102 0x12ac49f8c20822b 0x1db61c98d7a8e63))) (q (q (w 0x20aa3b7cb69178d 0x1fda3c4c917196a 0x1fda3c5c7d91cca 0x28c42b1479189ce) (w 0x24e430281be8ac7 0x38343c446059782 0x1e2628785150c72 0x14cc5a580010c09)) (q (w 0x138c37686a9157e 0x19d4577850f0a2a 0x1832271c7750eee 0x2244337430d861a) (w 0xd2452c45338606 0x18343cf8ca1014a 0x29618083031c86 0x6ec1a486e90715))))))) (q (q (q (q (q (q (w 0x260c3c48e0d03f6 0xbd4333830c8377 0x120c2a98676861b 0x9dc3088b790d2e) (w 0x39cc6b146058f0e 0x1e262368e448ceb 0xae441d80b90be9 0xd417e86410586)) (q (w 0xae613b8c5d1232 0x1e8418085d90e41 0x69e0d38a168beb 0x19063348f090cdd) (w 0xcea3c9c14909c5 0x1d3c16082f504d6 0x1e2c0a3882f0c0a 0x4f431684930f22))) (q (q (w 0x138c6818ac2828f 0x11c416d8a068f17 0x246c417822f0906 0x1e02117c7c91306) (w 0x185216dc783150a 0x6ec16d46158692 0x14dc09e8493014a 0x199c17a850f0a2a)) (q (w 0x1e2c11786050eea 0x138c5618793028e 0x2b0c0a384090926 0x1ddc271814309c6) (w 0x51e21f8a98814b 0x11c41648349081d 0x6fc24189830c3e 0x10fc2738edd1236)))) (q (q (q (w 0x318c43287028377 0x2940dd8784845f 0x6ee3ba87810c5a 0xb6e02b81990389) (w 0x2082207ca9f038d 0x278a102cd9f040a 0x64420744e38582 0xd241648057114a)) (q (w 0x120c0df8b4b0c3e 0x15e2878edd1236 0xb24334821f0979 0x246c0df861f105a) (w 0x39944c180571dba 0x2940dd820509ce 0x138c3f340578c5a 0x15946cf81bf0fc2))) (q (q (w 0x2940dd80570342 0x20bc341881e80af 0x64626282051dba 0x3b7448d86150905) (w 0x139c3c381911306 0x29402b862d0926 0x278c30487e48323 0x199c5b4805b07c2)) (q (w 0x1f8430282c10a2a 0x20bc2048f3d0906 0x38f42b28edd1852 0x6443f481a1146e) (w 0x18b4249805704ee 0x2cac1e04057814a 0x1b7c1af897e80b7 0x290438c81671056))))) (q (q (q (q (w 0x38e416587af1c1e 0x13a431c81e304f2 0x8544d9419189b2 0x6ee19f85748343) (w 0xf720dfc2230365 0x30e46280c305da 0x18320f1c8b90eb9 0x65c40d42058482)) (q (w 0x87e00c835e842b 0x88e29085251491 0x146a176c35117b5 0x13cc3bb43c186f6) (w 0x103e279875c8813 0xc0c10c839b0441 0xaac0d3833c8433 0xb2c16e86bc834f))) (q (q (w 0x317c073852e8443 0x3be45c942ab85fa 0x11fc241864b0c4e 0x27c4e2447f926a) (w 0x824105803b0162 0x5644ee83431362 0x88c061403b88ce 0x108a04fc4a70a02)) (q (w 0x3441b740b18196 0xd8c1198abc8187 0xe3420e40cb86aa 0x71a068c4b1089e) (w 0xe1a104c193060e 0x6dc0ef423381ce 0x87c39441b783b2 0x1b744c388b704f6)))) (q (q (q (w 0x22da1a1c4f50de2 0xd8e7148be502ce 0x145c4138a750979 0xe362d581ba86df) (w 0x2452271cc471731 0x3dc21140ed81da 0x2a1c11d844a81ef 0x2f9449b8b328847)) (q (w 0x3a649780e901ca 0x1422290c00b0fa9 0x1cca292c1550102 0x1c41ee406f80de) (w 0x2343ab40719ed2 0x1fa40208814811b 0x159609b87128a5f 0x37f22bac3031465))) (q (q (w 0x17d42ba438d871a 0x15d63c087210b92 0x15d21dac1430769 0x1e1413b828b03f2) (w 0x391439645758ef6 0xb2c08382210c0b 0x84c6be42cb8c72 0x10fc39086851122)) (q (w 0x1af230ac3b5103e 0x16bc38246058c0a 0x2acc2648e750896 0xb2430280d70a66) (w 0x345c0fc82cb03f2 0x9dc6e388870516 0x1854404880d0597 0x3ebc3b745758aea)))))) (q (q (q (q (q (w 0x2f7c1f78b688b5f 0x4ce2d781350266 0x86613b88910431 0x1d42099c1331e79) (w 0x18121f7c82f0aea 0x7cc10982f71156 0x280c1998905065a 0x2acc3088e4485ef)) (q (w 0x53c17e8919116a 0x22ac18786048aeb 0xb3c1618575103e 0xb3e0a78a0305ee) (w 0x14cc1cd84c914cd 0xb0c72280d71566 0xca4308846d0512 0x203417e8ecd1232))) (q (q (w 0xb0e13b82cf1012 0x246410c86110f11 0x1dac21f82fd0572 0xfbc16187670ec2) (w 0x176463d879e8433 0x9dc60d843f0bea 0x25646be42b98f02 0xae43c242c39122)) (q (w 0x18fc23c42b98b4a 0x17044528d170aaa 0x94c21784390c16 0x1af43aa8c7b0f3e) (w 0x9dc60d867d0d8a 0xb3e1cf85d90f42 0xb3a17bc1f51dc9 0x176441782f7182a)))) (q (q (q (w 0x86415c8809101a 0xa2c09981728573 0x1af435385c904ee 0x1e8421f8e43105e) (w 0x1d843b585d90586 0x4ce10c82b90ece 0x42c1d9803301e9 0x9ec33d84270a26)) (q (w 0x12f434c843f0512 0x117477642198d7a 0x8666b182188573 0xb0e2ef85150cd1) (w 0x10fc10c8957164d 0xc3c796828c861f 0x50c2d7430f887e 0x6452c439b8d82))) (q (q (w 0xcc1d943ef80be 0xb241cd442780aa 0x178421f830f0b42 0x1a8c371838a88db) (w 0x11e6543817307d2 0x11e421d8561083d 0x1454310828b07de 0xe6c5648b270a1e)) (q (w 0xf3421f85a10572 0x2c9c25e42b980fa 0x1f415c86391116 0x10fc18785a108da) (w 0xe2a15cc1330f02 0xc4c28a86e907ce 0x29346ff8bc71e4e 0xae43c0814f087e))))) (q (q (q (q (w 0x108410c42b98f0a 0x86621f85d91c86 0x390c10c807d0735 0x1e0421f85d90842) (w 0xf341f683128433 0x53c2ec8a4d178e 0xae43c282190f02 0x4ce3a8877b0266)) (q (w 0x4ca02bc0570eed 0x3be434341339f06 0x20bc43e80e301ce 0x86676e82771a22) (w 0xbb438983f514f5 0x86476e84271592 0x298215cc0690216 0x4cc3bd42ed9d76))) (q (q (w 0x12f411d8e2c8267 0x2cac15b84e1181a 0xb7c1cf87b317ea 0x18e45e589890f32) (w 0x38b474642b780d2 0x4cc3a8430f8476 0xc4e31685fc8267 0x4ce4be85b70265)) (q (w 0x1dea1c5cb031031 0x10bc56941338266 0x13841a1439b86f2 0x136441b43438f66) (w 0x129c0898782879b 0x1cea1f6caf70227 0xb8e25385b105c6 0x1dcc50182ab0f09)))) (q (q (q (w 0x1dca155c3ed15ee 0xd1c4e841138226 0x1e0c1f6c56f05c6 0x4cc08d87730226) (w 0x20ba089c1330556 0x1f64018c0310596 0x208208dc5310016 0x14c4501811b0062)) (q (w 0xaae31987c48063 0x4cc01884a31dd9 0x154c176403181f6 0x4cc3c185790236) (w 0x44c018814115ee 0x8643ec40318ef2 0x4cc2518e290016 0x46e1ec87cc8227))) (q (q (w 0xc47cc81130061 0x44e2058b008063 0xbb41a48ad30572 0x108c4524219958a) (w 0xae426f8a888573 0x8642178b010cea 0x2b1476e82ed0692 0xc601887828433)) (q (w 0x1c1215cc2df0739 0x12f443d8a9f1cea 0x16cc2708c730632 0x18e45fa87b31656) (w 0xe7c31c89890597 0xae40a087850a62 0x1a6a018c0310266 0x275446542b99656)))))))) (q (q (q (q (q (q (q (w 0x163406b842f0872 0xeac2c543d98842 0x3ec131879f1af2 0x3b442ec82c91e7a) (w 0xbdc0878055073a 0x176429883d9073a 0x23540fe828c81f7 0x4ca0fec5d905ee)) (q (w 0x2d1207dc03101f6 0x1fd2171c78305c6 0x28cc14642f78af2 0x10bc3cf43ef9ac6) (w 0xfbc09a807d0a72 0xbdc1768351069e 0x31ec0a082cf05c6 0xfbe29883d90bb2))) (q (q (w 0x2524727863f0781 0x161a1e0c5d905fa 0x20ea1e3c585078e 0x189430e8289064a) (w 0xfba1e0c3c1078e 0xf0432043ef83fa 0x176471286c10e0e 0x4cc1f787788783)) (q (w 0x200207dc0fb0062 0x16c43e3411b8236 0x3ec3c243ef8016 0x10841d58b1881f7) (w 0xe7416982cf097a 0x26246248b2b021e 0xb3c16543ab8c72 0xf02165c6391312)))) (q (q (q (w 0xeac31c898905fe 0x3ec29887850596 0x162a07dc0310266 0xbda0ccc3810332) (w 0x3b7417184890432 0x2efc08d853118f6 0x280421c8cac8433 0x363c10c824d18c6)) (q (w 0x1b0c340871b01ea 0x7f4389807d0d82 0x6645df80690216 0x1e1429883d90bb2) (w 0xc607d80310266 0x3ec01882b70f09 0x3ca449b403181b6 0x11743c1407d8d62))) (q (q (w 0x4ce002882081f7 0x1e120ccc493036a 0x12f210cc3a508aa 0x2cac62483691632) (w 0x86610c8030856f 0xc410c8beb0a99 0xb3e63d873a8597 0xb8e3e081bb0f7d)) (q (w 0x8621d5ce850511 0x1c443da4219993e 0x16b45e683428783 0x5c4c383ab0c4a) (w 0xb2c01882df06fa 0x16c43e140318432 0xc43c042198016 0x209c04e888a8063))))) (q (q (q (q (w 0x2c64445409d897a 0x29cc1b489bb114a 0x2cac1be81d50daa 0x11bc00587688597) (w 0xc601887508687 0x18a453184970761 0x1bbc00085530026 0x1ac443e82770c06)) (q (w 0xf1a1ecc82f0442 0x1764310862501ae 0xc3c67d8126878f 0x18e44c481e71796) (w 0x79e1da877a824f 0xf02062c0c50f05 0x129c28082cf10b6 0x206c31687fc859f))) (q (q (w 0xfd657787788783 0x200220fcafb0f75 0x1d32211c8210c5a 0xee136803b18f6) (w 0x3ec213cae90ef1 0xb742dd8dfc81f7 0x2a7c73d81c688bb 0xe7c07d446d8c72)) (q (w 0x1dea237c8710ee2 0x18b43e6447983ee 0x18b440644978fb2 0xbac0d344a38ff2) (w 0x300c1ce80e10582 0x9b43c187710286 0xce461841a78062 0x79c0d3877285d7)))) (q (q (q (w 0x100c2cb41a78ef6 0xbdc2c084d51a5a 0xc41d285b1059e 0x79c01d87c483cf) (w 0x69c3bc8031018a 0x237c01dc3f50ee6 0x2a4c56740c58ef6 0x146c2608e350b56)) (q (w 0x222c41387070bc6 0x14c431c84bd0d82 0x397c3128986834f 0x2cac0d385e51116) (w 0x3141cf826d06d2 0xee01d846f0062 0x209c38385e3030d 0x31625e86c11116))) (q (q (w 0xb441fa803b0ee5 0x61e11287c48077 0xb2c0d3c3a70f05 0x15446441e7802e) (w 0x1a8c35486730dbe 0x279c01a821a80ab 0x18943138d270b12 0xd61be81730516)) (q (w 0x20bc52781f9144d 0x2cac69080eb10fa 0x349c10d8588844b 0xa3414582dd0c4a) (w 0x402f83b10032 0xeaa02fcb2b06fa 0xd410dc2dd066e 0x894151805f00aa)))))) (q (q (q (q (q (w 0x348400b837d1656 0x79c00b85ff034e 0xd623780310076 0xee0b188d51bed) (w 0x22202ac63f0a35 0x12f438381c70b06 0x31ec1648f3d15ca 0xe04389837b1f06)) (q (w 0x2efc03482090076 0x190402a866a80bf 0xc9c38389a10b06 0x1c4c02f8e7d064a) (w 0xec562838106f6 0x1567c180690412 0x1c4c144862515d5 0x2f641fc821e80bf))) (q (q (w 0x2b9436f8df70cca 0x31ec1648f3d026a 0x42c01d805f158a 0x250456983e100d2) (w 0xec5df82090912 0xfd4168805500d2 0xd423780310bfe 0x144c6788ad080ab)) (q (w 0x167403485ff0daa 0x2b4c18d848507c2 0x2fac17b405f86fa 0xd8c38d40898a76) (w 0x17fc044881305de 0x3504168803b002e 0x2b1401d85370912 0x12141f0859d18ae)))) (q (q (q (w 0x17c1be8ad30636 0xc4237803500aa 0x2da45c886ec8063 0x1d4201acfaf152a) (w 0x7e443e40318062 0x52401a403b905e 0x14642898a90806b 0x25cc077861116e6)) (q (w 0x5bc35e833504b6 0x21f4595882f07b2 0x5b202ac639020e 0x3b1c1d7405f8aaa) (w 0x242a044c43709d2 0x244a035c63900d6 0x3be31c8a9f1cf6 0x133436081911561))) (q (q (w 0x8244524163802e 0x29cc0e7874b00ce 0x5a470784fe82db 0x29cc376816302da) (w 0xdf400b86d503aa 0x1ac03381ce82c7 0x29cc0b1805f071e 0xdf400b86d503aa)) (q (w 0x1ae1648d6280bf 0x9ec00080130829 0x58e146828902e6 0x10d4452863f1645) (w 0x1704304860b04a6 0x5b635c86d10d8e 0x136a07ac0f507e1 0x1ac36186c116d2))))) (q (q (q (q (w 0x10520c8c1430c86 0x5bc1ac8625002a 0x5600180011a2e 0x42409c80b9126d) (w 0x94c678813f009e 0xf9c1f583e10c1e 0x2294703851b0ac6 0x1ae436386c30e16)) (q (w 0x4220b7c06b0d7a 0x157414541a7877a 0x18941428566839f 0x23c307813b039e) (w 0x183a047c44704a6 0x284051827b039e 0x4fc0278139126e 0x132c1ad808f19e2))) (q (q (w 0x19b45fd84c70986 0x540b783d10c7e 0x1b0c37f86e10d7a 0x1b1c36086810d22) (w 0x1ac25e806b0d72 0x23e08d87f8802b 0x24dc27b80b90271 0x13c05081090902)) (q (w 0x1824678813f0ac2 0x101c68b828b04a6 0x19bc310861f1cea 0x12f41e983cf0cd6) (w 0x1ae435e87010d8e 0x5600a806b0d86 0x2daa027c2f70fd9 0xc0c0cd8d1713be)))) (q (q (q (w 0x812050c2770a66 0x345c03640a3888a 0x3a341ea86210d16 0x1a7c1ed406d8462) (w 0x84c3068a6f0d16 0x2a5408781a700da 0x28405181431806 0x2032036c5e10876)) (q (w 0x108c047862d07de 0x205431687fa8143 0xe00180f48147 0x1f8c1c5801d0fe1) (w 0x3d600e87748173 0x15043c380190ab5 0x139c44181a71272 0x1dca08dc1430752))) (q (q (w 0x1ef209cc7710202 0x743bd413b8c6a 0x66e561877882df 0x73e3ff862d103d) (w 0x79e3e581010f71 0x5cc24084f10151 0x29ec6c780bd0f0e 0x424087802f118e)) (q (w 0x9ec6c48a86805f 0x112c3068a7b0862 0x2a5457c823b0bc2 0x50c0c8892f034e) (w 0x4043e840a99806 0x19c469542058f7e 0x572109c0eb12e2 0x576289814f05e2))))))) (q (q (q (q (q (w 0x300c0a18af901d1 0x38c50188fc81d3 0x50c035803b01ce 0xfd413b8c1b1806) (w 0x1b46f6844a81c7 0x7f40c88421060e 0x3ec0a1892f152a 0x38c31681390062)) (q (w 0x107a036c03101f6 0x1b41fa40e38c6a 0xfd2036c5350ef2 0x2a2073c005177e) (w 0x1b407380a99dba 0x1eda0c8c00501f6 0x2b92112c7c90202 0x5346c4830704f2))) (q (q (w 0xfa447084911bca 0x155468c8d8f161a 0x1041028169121e 0x11ec0c88781044a) (w 0x3ec036831301ce 0x39c00280e30062 0x143bc80fb00da 0x2efc08d87f681c7)) (q (w 0x124c05440e78a9a 0x3ec03680e301ce 0x46c0f341918062 0x38c073854d0322) (w 0x46e01880fb00da 0x2a607480e70151 0x3a6249811b07e9 0x61c0da80a90201)))) (q (q (q (w 0x153407380e90d5e 0x3ec018806d01c6 0x15340da406d85a2 0x1f242b887de8153) (w 0x2e62073c16f01c7 0xbb409a85530f0e 0x1af441782770ba2 0x9dc01d8c1b00d6)) (q (w 0x19ba074c0e7009e 0x214c6bc858d0226 0x7e44dd802f136a 0x1e1c14484df09e2) (w 0x1ac53d827b1b1e 0x43c46381a70212 0x6409a8938805f 0xf843cf41019152))) (q (q (w 0x44e2ec81fd02da 0x18fc5cd83e1150d 0x35c210844b0c3a 0x44e0fe8113060e) (w 0x542b082110895 0xf1c1458113136a 0x4fc09c85d903fa 0x124c32f802f05da)) (q (w 0x39c027806b01d2 0x5c00282f6802b 0x54017c5eb011e 0x288c3cb858a802b) (w 0x120426f84f11376 0x161a074c0bd0f0e 0x19fc31186c10bca 0x2be414e80e917ae))))) (q (w 0x3b74084810f034e 0xf3c1ae40e980d6 0x1b0425e86df08b6 0x64c72b80d68227) (w 0x4e408085d90226 0x197c24980e905da 0x13c0358edd177e 0x35e00a802f01ce))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,688320655740280225601519927301),(2,16980287575),(3,12953264180),(4,65289927318514504312086568),(5,139103321989175),(6,38386088290167302222250009),(8,9371617095063800545304),(10,42039411539757891367455280971844485145),(11,712789),(13,797206957395509303),(14,123709488275657),(15,103364361871412),(16,1139534415212847257),(17,13221855373),(18,1013416029835567129),(19,8560320691077555454101),(20,55313042283376089710125129),(21,1013416031312281672),(22,65289927034751441219412030),(23,1139528361791193152),(24,10201145397),(25,4764934151),(26,1824027674583572545),(27,563005483121025065),(29,3691421741),(30,4685765758937326682129),(31,70124560519167615516966952),(32,132506520821961),(33,38388006922706447634014270),(34,972869339471618183),(35,125908377215129),(36,70126183936238790938525736),(37,8560320664684242575420),(39,954831297166606400),(40,7933059328929608966184),(42,21104030011615395559538546948106977320),(43,968390481539768373),(45,38388006747047918077124654),(47,314474553042884138092301033513),(53,483381),(54,9334737116616624349209),(55,959350843269849225),(56,626462949731893429312716677255),(57,84121834545192),(59,110510113611816),(60,100609676443681),(61,84121834528808),(62,982955220793479184595938246662),(63,110510717607976),(64,84122371432488),(65,90170222338100),(66,110510650499112),(67,110511187370024),(68,4612122909927340032060),(69,495228912380657396922425835560),(70,7859132685512864088088),(71,963838496421363776),(72,1044926384022028328),(73,2662693),(74,544757998046270071654650028102),(75,539804728798110070748749037703),(76,314473646348316744244521140240),(77,9408303396187145691161),(78,2576175538527269862172944947855404),(79,9335137994716412043477),(80,7121010734181099683904),(81,125352782102614),(82,7933054824773782511656),(84,14363033726),(86,4706083593995028985776418560475268),(87,9335137989218249908424),(88,959350843269783592),(89,314474553042879642188718202902),(90,3800475183379724541977),(91,70126220505428727356121113),(92,8486515651999118819400),(95,563017030543646797),(96,4685936913316292403225),(97,1031443076219084933),(98,172884213672596778408614625709326139244588),(99,76472601740340074663542931),(100,84122639949876),(101,76473007672301287218675752),(102,117107988783156),(103,84122639835188),(104,8892299031260832145448),(105,8301994212603360124980),(106,125908376821832),(107,42039411539757891515137324351362605081),(108,345768760362175891304139785454129895833760),(109,2089046),(110,77077211818719932202803241),(111,55531042119757),(113,1139520663330553920),(115,9335020892321349173312),(118,119989097609474187471429636),(119,4686036000204541780009),(120,70126220505415531740192793),(122,123709488275528),(123,824242854582886440),(125,83571206045749),(127,463909248687333417),(129,38388006891179600975142974),(131,572024226576769071),(136,572025878663061536),(138,64987621806386135186079777),(139,557140117747445742427292835873),(140,20937876514617858110839654367917080617),(142,7933005263191407755399),(147,21104030014086741649736387827320922153),(148,55531914272813),(149,8485894127209840713753),(150,9372085506265264292013),(151,69827377766487),(152,4685972942113311342617),(153,1144031411797196887),(155,572025876515356719),(157,123159731503158),(163,38387564200849227488174121),(166,53329065615377),(168,4686035998007196393489),(173,309519165702405844644403707944),(174,38386973832963681216176153),(177,48522460603633246501417096908206571545),(186,68726725025851),(187,8892375573758436868136),(188,139652204838999),(189,1085494519158644776),(190,90718635196456),(191,123155503390753),(192,1135037413527888044),(193,1031430430359216180),(194,125905155432500),(195,117659959001142),(196,1026915284114505769),(197,1026924629963341877),(204,139646433460311),(205,704566),(208,33854018585804027250221100),(209,125908376657972),(212,96218475716648),(213,127005338427432),(214,100616522227752),(215,1040435979809374248),(216,38388006963242141405921340),(217,1035927981531652137),(218,139652339761278),(219,70126183859674299409661992),(220,1080992019110232105),(221,1062976521021718568),(223,1035927981732978729),(224,8412152194057900466201),(229,123709488177236),(230,117110606078004),(231,131949851967574),(232,626470506219318860588716105780),(233,1049422835011190824),(234,572025879065714767),(235,792724804889280552),(236,1044931881714614312),(237,132506520821832),(238,1085494515534463016),(239,1044931881580167208),(240,26391030841349),(241,9298113859840010592280),(246,1013428127551528985),(248,8449577176790337634356),(251,4686035998006323879961),(253,14905541237433698803765),(255,68727664771117),(256,12819341489),(259,10134233113),(260,572013780679335944),(262,1085473625350602804),(263,9335137999664482885833),(265,391843407708102681),(266,9371981886631671308327),(268,1139542662221144176),(269,8389042221),(270,117659958190103),(271,11953940565911115702309),(272,1783494176009527342),(273,8449622218285445210325),(275,7084346956006177234985),(277,567522276753776686),(279,20937876514611511250264157367522656297),(280,572019281593229374),(281,807162900397206027469699883031),(282,2555893129225628389310410262913049),(292,508967235394977837),(296,8301759996830333935681),(299,4685936913317500477465),(300,563003285842657312),(302,130300651741281),(303,309518863433985402392948359212),(304,9408708775685926420520),(305,14942191492716252307462),(306,83569393967159),(307,132506789158952),(308,12952436760),(309,106114751537192),(310,132504104607784),(311,1148541614333436064),(312,869295340913229876),(313,1148541612990799924),(314,3800358077694784905233),(320,572019281996005446),(321,1013430326977044532),(327,4362559541),(328,12617809972),(329,12617678900),(330,11007066164),(331,103365100077108),(332,572017632325853206),(337,2555893128923655251886275522117657),(340,31133160660868771382616068),(341,138553968263222),(343,33539064520726),(344,4612235519709502054470),(346,572013784303329327),(347,314474553079777616893267329077),(348,309501634506926831462938378244),(349,1135012122142801973),(351,3579060193706555678737),(353,572024230469443663),(357,4686036001306335322165),(360,4362510361),(365,463910896545333255),(369,71333338710752372277559336),(370,125906698272808),(371,139100906020916),(372,631422266376370301448219918388),(373,1139543212245155880),(376,51682885181459),(377,2535578529552997117917126090424328),(379,1013426472713093184),(383,572025879065534511),(386,990910679572750388),(388,4648867771589467684908),(389,972894630654976052),(390,477901680581208796550788677695),(391,4686022496002326732808),(392,140200686117036),(394,77077323008157111104757920),(395,103914653884478),(396,38388006967750691788636218),(397,56630687965263),(398,105565935550637),(399,463926289104052231),(401,15503179830),(404,4686036000755102965813),(405,68727664713793),(407,31133455808768451700531209),(412,132506789388328),(415,128108608659496),(416,11006353460),(417,1013416029232005144),(418,1013416031648350361),(422,38084963779533401053650969),(426,128108474212392),(427,132506789404712),(432,72846340893926240267346056),(434,104465886683271),(437,65289853423427077526134885),(438,8449622214436684669076),(439,314474552268048816757071593516),(440,128108608430120),(441,5387043795257241747529),(442,125905154768936),(449,1416249785051858071799064684793700401908359192),(450,463918594066161671),(453,126458199507046),(454,69823915430190760080146472),(456,1044961020785098792),(459,70126220870269782511984775),(461,4169356017261548478489),(463,8389058613),(464,954863183070994486),(465,121504424476725),(469,68726724984885),(470,139100100599860),(474,572010483889397785),(475,35737685008401),(477,1139528366354497600),(479,7084238830028674629696),(480,126452293746774),(481,8389402689),(482,118210922790984),(486,4612194978517702336585),(490,224306412503116),(491,1015895),(495,3800421132488084480022),(497,6752071343057886617641),(502,5132006767729173024900932979572761),(504,238718269719232517),(505,20771662165439751099645084773223088172),(506,1032278),(507,9408924968811622949024),(508,1824008432324231172),(510,1139534415213011077),(512,572025878931587117),(514,3726625152293264719880),(516,14228103261),(518,4169319985165457760281),(519,954846692275626008),(521,2576175538829316989266697464004652),(523,139100905914420),(524,596759038729719519000762319034),(525,8855446084306689687696),(526,72845750562080487002808360),(527,100064014549046),(529,138546921832534),(531,835670),(534,309518863434079988981044748329),(537,37783101318061311977275438),(542,8301994206005082398760),(548,1026875694917255192),(550,8301994206003068969000),(552,21103766332862303684425424588553699372),(554,900789752046477365),(556,684615318920396824),(557,2576138397605417973879515526840364),(558,572025878931218477),(559,562979093835259945),(564,16912924725),(565,1044961021926613044),(566,572025875307241480),(572,8264713370898394423321),(575,2535578529251798802295830041952297),(583,454903699236659205),(586,65289853261284845751672892),(587,105561572687936),(589,67707815756634327472046120),(590,831933489058313194882934046736),(591,47834259382294),(592,9335137992516717682876),(593,123153758814294),(604,8892344063958034096168),(605,563012080190693401),(606,2361467000100808409132),(607,1892438),(610,30240126869509),(614,572025878663061551),(615,572025879736918069),(616,14832582811),(617,1015862),(619,88255274419400942658322436),(625,1360485669730347099899032106072221965416079364),(636,77077913403056558559535294),(637,2832539046016351728182920086464525790361100423),(639,314474552710833739215743172652),(641,33551454891329966674599942),(642,14905478154053365456928),(643,534855081420025466296696496169),(644,7969952807179208827016),(654,391843406902665221),(655,572019281391935567),(656,9335133488910176878647),(658,68010047306130069816221736),(659,846760851511083048),(661,4058747614811174461495),(662,125904013918248),(663,9372031474061093404744),(669,123153624596567),(674,70126183859667699789512744),(675,4686036000755103006775),(678,2089172),(679,9408852907918848819360),(680,34155475169369098644045873),(681,37936842579973),(683,1499222),(687,1393950400650569285392232411904550659040813074),(690,314474551308696521685982322694),(692,55529901105197),(693,14905261975772955222054),(694,6752071343057886674985),(695,1139534415213011140),(701,8560320664683168890965),(713,1139543212244238376),(716,77077913344503165864124569),(719,5152328796250227917925941851136040),(721,307043285955912527111399260236),(723,5608247083309310836769),(724,2089045),(735,123157516820505),(738,123157584265312),(739,123708011151415),(741,572019281995743270),(742,12886392885),(743,454914145603985449),(755,9663881238),(759,1499262),(760,138542827626549),(764,4685981958111276490793),(765,70126146885093315647807553),(766,16980295893),(768,623994323872435739229776412712),(769,37782621459499023270739972),(781,628946386445513125418786996417),(795,563012082338471968),(797,819690320177823768),(803,626466878298031200566765748248),(804,302088200883787143912926838834),(806,122106193546840333605068832),(810,139099899199540),(811,34155733477834273908514848),(812,19647184638773545622773764),(813,255041643134230372695291396100),(814,1135039063399112893),(816,139102986444852),(817,563012082607030340),(827,216055242866692),(828,1787951593732325385),(830,213858904293420),(831,222652312633348),(836,10268180532),(838,30239321432071),(839,1842040971433844782),(841,116560447070262),(842,3186967),(846,117661972742198),(847,3350807),(848,572024230469533743),(850,3219749),(851,3252517),(853,3350821),(854,37783101264014817041391641),(855,117661972824128),(857,1031386441974095889),(859,4612240023311276949550),(860,216057927548972),(861,14646976032994075500562),(862,217707194990636),(863,213861052039244),(864,222105241501740),(865,224854020571180),(868,38083524748825525051768854),(869,216060075294796),(870,8560320691077555454004),(871,508963389318815791),(873,1135012663509049397),(874,572013783632502857),(875,59380406329385),(877,2761029),(883,3252551),(884,3318087),(886,222657145061452),(887,218259904036963),(888,217709342736460),(889,224307217989731),(890,72846340961481333920702609),(891,14905433118057158860849),(892,37783101264014815430705177),(893,15033409589),(894,3318097),(897,4612194960923569856553),(898,3542202753600629358668),(900,140202833862860),(902,37783101318059662709833774),(903,13429788191944442880044),(907,572017630178107414),(911,4612194985665198825513),(913,65289853238766847614820412),(915,572010483352567863),(917,279796514173028361962302676998),(919,572010483352526873),(920,968391031631585332),(921,117108257235078),(922,12885925985),(924,1139543211977056444),(928,1823997984950714393),(937,2072790),(938,495452588758982663),(945,6751837129488111837209),(950,72846304000439192561197252),(963,6174711827),(966,121508719485053),(967,7969817686545534189713),(968,1144030862041161821),(972,563012082606710825),(976,69826370822199),(978,12684599381),(981,4686036006802416959543),(982,121504423968819),(985,8389361717),(1013,1135037413527748797),(1032,69827377897573),(1041,463922444504809545),(1043,69827377741886),(1044,62129655373872),(1046,69825297276990),(1047,4026982453),(1049,463922444504735766),(1050,68725987065881),(1052,47832447057945),(1053,572024230469492798),(1054,67625804152854),(1055,572017629976780822),(1056,9298240004618901397700),(1058,572025879736737840),(1059,69827377725500),(1063,4362510386),(1064,314474553079719074496963362862),(1067,139101174267956),(1073,68726255427657),(1076,977365238222061640),(1077,977365238222078024),(1079,64987179143083960426365063),(1080,1499238),(1081,4612104896077579534380),(1082,563001085946994734),(1083,15053106176229332672544),(1084,3800358072196287201305),(1085,69827377872990),(1086,3691421732),(1088,968384434159108228),(1092,311994743623349224523654709292),(1093,69827377872958),(1094,8449622213886123122823),(1095,8892344072205713907872),(1099,959370085729984564),(1100,8892344074403931488409),(1101,1085491219684565152),(1106,3320765255823988736044),(1107,117110606028852),(1112,8560262140434176327816),(1114,571992890495336480),(1115,8389042212),(1117,68727060791341),(1118,38083524775852071021019158),(1120,37782363340203724858834988),(1127,53332421566486),(1128,68723839205393),(1129,990910679572701236),(1131,118207768879236),(1133,562985691509088288),(1135,69827377766453),(1136,55529364168745),(1141,571992890495352870),(1143,5570527285),(1144,1139543212245459108),(1145,33854018585810625662386222),(1147,38387195238940657437827113),(1149,2535568621801959056138523656634372),(1151,9298240004618901356740),(1155,274853519207739438184538759212),(1156,562985690569318417),(1159,463926291520200745),(1160,68726255394893),(1161,454892702644117542),(1163,69827377856604),(1165,6510256210),(1166,62871263855890825760309384),(1167,8855464076159572877366),(1168,508960090381426720),(1170,4685909891719534927897),(1171,563017031214399533),(1172,2555863417153749640113457493278761),(1176,572025879736991852),(1179,218254266122244),(1182,1139543212245393585),(1183,117108257234996),(1186,68725651284021),(1188,572024230267854903),(1189,53330676531248),(1190,68727664648261),(1191,572019281995980887),(1193,4169401049959085973529),(1199,106115557081140),(1203,508960090381426753),(1206,463924641380319239),(1210,8560320691623687143476),(1211,391851654649405462),(1212,954868682508107837),(1214,8389402677),(1216,109953914503193),(1217,572010485164662857),(1219,8389042226),(1220,563017031214342189),(1221,574473094970082794893888102536),(1223,131947905556553),(1225,127558718095469),(1226,68723839205401),(1228,27204041026120537021349913),(1229,1416249785051858071799064795492179242675150872),(1232,328789163828887577),(1234,117107988676660),(1235,963875881762865213),(1236,1013430876732858420),(1237,508946894765105169),(1239,8389304402),(1241,33854018585804027250196524),(1246,6752080344761731047497),(1252,495452590437032015),(1255,972894627769163909),(1259,463926292795432998),(1261,121504558719036),(1264,4685981958109330333737),(1265,139104396026044),(1266,8855473099851636269140),(1267,463918595878494230),(1268,968358592548855860),(1269,572025879736934494),(1272,2089338270595290063989420543066116),(1273,9335065929424986906676),(1275,508966136420106257),(1277,495452589698654246),(1279,32946549349750620708782124),(1282,69827377725505),(1285,1753300),(1287,35738289045529),(1288,8389304385),(1289,8855337958878606925848),(1290,1139534415280119956),(1292,117661972496408),(1293,30226466282644251840389124),(1294,1135007166018068534),(1295,1135033556780195901),(1296,1135017062092513341),(1300,117108995465268),(1301,250093509938992619872183500836),(1302,563012080190693408),(1303,15033565217),(1306,33853944789815585354924076),(1310,68723839148049),(1311,508929300297359377),(1313,309514329667076999896604573728),(1314,14647106630235101274130),(1315,8117526740522062389318),(1317,4685968447310448222249),(1320,508963389520404559),(1321,27203930345656096844718084),(1322,563009333827960868),(1324,508960089106317320),(1326,1819489987813892140),(1330,1787959290313760772),(1332,4685981958111746252841),(1333,563017027993190445),(1334,69825498669118),(1336,563012082607079492),(1338,69827377741871),(1340,495452590638030889),(1342,4648863265240792809516),(1344,508942496047636512),(1351,34088551653395),(1352,237713202851774116047855476780),(1353,132506252427473),(1354,69825498669088),(1355,1499260),(1360,314466089750377500406322790441),(1361,9408924972110761762992),(1362,968391031362986036),(1369,69822679752751),(1370,4686036006805437079607),(1371,3726625152843020312601),(1373,572025875844210733),(1376,572025879736918076),(1377,1761334),(1378,40134926139417),(1379,8389361723),(1382,68725852823612),(1384,33853465129440271045066768),(1387,33853243727977340482420752),(1388,22542136057873),(1389,508966136890007593),(1395,2576143337577404545406726624821264),(1396,1761382),(1397,56631425687559),(1399,1761406),(1401,139103656788055),(1403,14429241398),(1404,22542136057861),(1406,4685936903971114770473),(1407,2292164853695851285129792976248857),(1408,3542202751401538994252),(1411,69827377619015),(1412,68726255427661),(1414,59380540940324),(1416,68725584339004),(1417,11953868506667541897220),(1420,56629546967087),(1421,59380540940356),(1422,4685981937217938071569),(1423,990910129816936500),(1424,495452588557656105),(1426,1031448024424554697),(1427,572024230469304367),(1429,8389091381),(1432,572024229395554336),(1434,968384431541919796),(1435,68726255132717),(1436,572025876515348512),(1437,563009333827764284),(1439,549710667369639997507639894057),(1440,454889953395154949),(1442,118210385412150),(1445,414377900197355526),(1446,972895723387936791),(1449,50583642480708),(1452,34088820334614),(1454,67103352950408151892246566),(1455,8412688192242478907524),(1458,38387564164811084083363872),(1459,68727664812097),(1461,1783495277937418316),(1462,562985690569449504),(1465,563005483926495240),(1467,72846340893919642727358599),(1470,574473094970082798742581878982),(1471,972894630654926900),(1472,463901001410486308),(1473,623994626140779625236309573831),(1475,77078319244940828349309135),(1476,14942425702990713929806),(1477,463924644064911433),(1478,563005485335814217),(1483,1010196855121254340687550840876),(1484,2089231806845254059076751080964100),(1485,56631426162767),(1486,68725986951193),(1487,999917878961823879),(1488,563012082338439193),(1490,123709890928846),(1492,21103969142100037119945102567420575788),(1495,563017030140936269),(1497,563012081197359145),(1498,2576175538829759720132764454305838),(1501,508960090381541455),(1504,55531511914569),(1506,563017030409134125),(1516,37936372719621),(1518,34155475169369098644021280),(1525,14295203927),(1528,1031448024491663561),(1530,69827377856565),(1532,21103786568223535939442643953273323524),(1533,6376087637),(1536,138552692973661),(1538,53330676228118),(1539,222855504085979434330626260996),(1542,21104030036376312445122396702735024172),(1545,1148550411231813822),(1549,572013781216280623),(1550,8707908163812835532964),(1553,436884902143926289),(1554,572025878461554743),(1555,139104327958615),(1556,53332018651161),(1558,8191327264457945718919),(1562,40133852315665),(1563,4686035998007800373303),(1565,1139528917520589001),(1566,70126220505415531538866201),(1569,35738289143833),(1570,68723839320089),(1571,549493036447866899),(1572,572025879736934462),(1573,65289669010055928600780935),(1575,125904350126132),(1576,68726255165481),(1578,571992890830938160),(1579,3800421132487614603289),(1582,571992890495352854),(1587,1049465172316979241),(1588,53330676531260),(1589,67405584369311056089612424),(1592,4095609582160590848076),(1594,572025877454987272),(1598,38385424153325907137044505),(1600,574473397201542205999301558324),(1602,16911884341),(1604,97311141642300),(1616,38386715538020300621275180),(1623,123709689569481),(1630,4685891865225860669488),(1632,140200618278976),(1637,68725987065921),(1638,68723839320096),(1639,4362280982),(1640,12885696545),(1646,9335137994716411928752),(1648,4686022496006085025847),(1651,1013416031782568089),(1653,572025879535558743),(1658,1031445275242733716),(1661,38386900045993434027507756),(1669,9335137996365679403184),(1670,8892344075504449691793),(1671,1139534415213011092),(1673,100061396803607),(1674,123705863905296),(1677,463901001746030614),(1679,47833453633555),(1680,463918595274121235),(1682,10804731926),(1683,495452590436966473),(1685,47832447000584),(1687,8892344075504718618825),(1692,5704925261),(1696,4649011904371877331020),(1698,34155881069802362142638084),(1700,563017029335531597),(1703,88255274414892394825711620),(1705,423386197419933721),(1712,139646366089276),(1714,123709689569425),(1717,1080990362929848399),(1720,70125593703468927116034120),(1726,508967237542551600),(1727,1819489987276906528),(1728,436896997912944708),(1730,495452587550908438),(1731,572013781216305199),(1732,55528894382121),(1735,3557064723),(1737,572024230469533775),(1738,55531042127945),(1743,8389304373),(1747,391847256133115929),(1748,572025878663061566),(1749,391853303446970393),(1751,3800484190580187258921),(1752,463901001410486280),(1756,29017540449518823783596048),(1757,1085497268072390820),(1763,3763527634444456624153),(1772,572008833883758630),(1773,391851654649405465),(1776,4685936913316963606569),(1780,31131795439656287464644612),(1781,436884902143983641),(1786,463904850170945558),(1790,69827377856572),(1792,4686036006804967137335),(1799,68723436593188),(1801,572024229798355023),(1807,454917444138770437),(1813,360328106927792153),(1816,508942496182009897),(1818,68726725271643),(1821,1032294),(1822,571987392802971689),(1828,563017031214809165),(1829,52232104517700),(1830,1819524072808636460),(1831,572019281995808830),(1839,56631426015279),(1843,62129655373895),(1844,106113677393944),(1845,47831507476487),(1847,391835709717291015),(1855,38085775490320789081276492),(1861,572025877991931983),(1862,572024230469156911),(1863,1892478),(1865,14942245545809868374022),(1866,68726724984891),(1867,27203967257159742351622150),(1871,88859811120683203371794438),(1872,12281954406),(1876,562985691710447648),(1880,328789163828887559),(1881,4095641094161963606038),(1887,508958989997170729),(1889,51130847756321),(1902,3557138473),(1904,314470926228392185669124931588),(1905,68726725247027),(1908,2069028632356399463574783756935207),(1909,38085258954455229361668140),(1925,70126220505421030774784055),(1927,47833118335001),(1931,139103053717710),(1934,1736791),(1935,1892406),(1938,571992889958408224),(1941,1040457422299799716),(1946,14905541230836763295776),(1949,222105711386670),(1957,1031444175731146949),(1964,69825095983126),(1974,140195182403647),(1976,53332152868889),(1978,12684025909),(1979,3800452665382795665449),(1980,125348016988201),(1984,139101174472756),(1985,53331213230105),(1986,8744747601617900642452),(1987,1035911484024823841),(1996,40136536825881),(2007,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b0c6f489f11225 0x387c2e78d891b1e 0x1ac06b81690aaa 0xbc073804f1dba) (w 0x28424b4015802a 0xbc2498015009f 0x19bc30e89c8802b 0x1ae17e894908b6)) (q (w 0xc403682d10029 0x743fb401581f6 0x1b631687e9101a 0x1e0a050c01707e9) (w 0x104c48b4015802a 0x222c4138a6d0632 0x39e1e287dc81af 0x1fda074c97d0029))) (q (q (w 0xd5460e40fb8a9a 0x144418d853e8203 0x1a5435581628227 0x46e2de87150e36) (w 0xa7c2c58b07070d 0x7ec00083f10dd2 0x613b8c1b0c06 0x1a9434f800302e5)) (q (w 0x189437286eb0516 0x2c1c0198e5f070e 0x86c00082b700b6 0x176449885ad1892) (w 0x13fc08d400187ea 0x211c6fe84e109ea 0x2cac10d82df073e 0xc421383f50002)))) (q (q (q (w 0x6bc4074001802a 0x1a72001c2e30202 0x38400187f1035e 0x1a9c0b980130216) (w 0x18e460686f105ea 0x13d474585ab02c2 0x211c6fe8ac10c4e 0x124c16f8987116e)) (q (w 0x86c5958dc706de 0x1ef2001c455002e 0x1fa2009c80d0c5e 0x2052019c7e30c56) (w 0x16b4080880f0c56 0x22dc1d581610b56 0x5c07d803305be 0xac3b840038006))) (q (q (w 0x46e3bd80338ee6 0x5401880031b8e 0x138a001c00101d2 0x361c55d830107e2) (w 0x9dc6d380eb016a 0xfc426b40b58c72 0xadc72f84990c4a 0xf5459586a70d86)) (q (w 0x24c472485ad0de2 0x253c2ec89eb1312 0x2d40ea86391892 0x1eda05ac0b50236) (w 0x247a08dc7e90c5e 0x46c08088150c5e 0xeac0b085ab0b5a 0x3ec2ff82df116e))))) (q (q (q (q (w 0x46e05a839f002e 0xe7c08d80330025 0xc40008003016a 0x1862000c0e9002a) (w 0xb44000400384da 0x4e00e87788003 0x1046978b871749 0x15343c240b584ce)) (q (w 0xc4009877481d3 0x230412688448237 0xa3409b816904be 0x2514277821b051e) (w 0x1dca09cc77705a6 0xc401941638056 0x392475f8b008067 0x18e42ec89eb018a))) (q (q (w 0xcc5748b2b0436 0x1ddc09c87790a62 0xce00a80010236 0x21f415c81bd18f9) (w 0xcc2628107018b 0x5400086390436 0x131471e80c48067 0x19e411040c58436)) (q (w 0x3bc4708d8f05e6 0x1dec0a6877d02d2 0x2cac23c87810082 0x2f415b8648820f) (w 0x24dc084838704f6 0x143c5b585370dce 0x174029887b1c92 0x12f423685e1164e)))) (q (q (q (w 0x1e64595821b01ae 0x1dec029c6390586 0x2f60628479020e 0x243c5868a6d13fd) (w 0x383c04e84bd1c26 0x18e40b480ef08ba 0x139410d847e81af 0x14c0fb80d70eee)) (q (w 0x405e877b03ee 0x31401980150062 0xc43ba80150002 0xdbc2dc84fe8067) (w 0x117436b8e0f013a 0xde0b4803701de 0x1f42029c2d30ac9 0x1e0402087bf0056))) (q (q (w 0x2f610d825e813b 0xde01b82d10139 0x311c33f805d00f9 0x1b0c35e8c490de6) (w 0x14c595805b0d82 0x17631c89891cd6 0x14640318e491b71 0x29d418785e1164e)) (q (w 0x2cac029836f00ba 0x1e6431c89891cd6 0xde1098531006e 0x14e28c851f1d15) (w 0xcc3ba80371e39 0xde01880150002 0x574062805b1b51 0xcc01b877b099a)))))) (q (q (q (q (q (w 0xfd4019c001002a 0x117c3108988806f 0x1df4020878080b7 0x1dd400b80fb18a2) (w 0x540008033006e 0x13545f8405d8062 0x3ec3cc877d0f66 0xdc0008015002e)) (q (w 0xc43ba805d0066 0x63a880150df6 0x2c8200ac01708b1 0xc62fc8d1b169a) (w 0xe32019ce6904dd 0x9dc169828702c2 0x339c15d8344806f 0x226a02ec00104da))) (q (q (w 0x62c2cf407d82ae 0x276136844d068a 0x1ce468582c10035 0x1419487828037) (w 0x12e43b940c5884e 0x1543e440d78002 0x15678f84271576 0x15204ec09d0001)) (q (w 0x31404e87d701ae 0x1478f865f0ef6 0x5c3bb8781084e 0x10f43b94055884e) (w 0x3163b8809d8002 0x143be84cf0f05 0x5c3bb8055084e 0x17c41914055884e)))) (q (q (q (w 0x5c02a80fb000a 0x3ec06280d7884e 0x109c3bd8055002e 0x3be1cf8198818b) (w 0x3dd40ab82610689 0x35c06280ef0da6 0x5c02a80fb000a 0x15621380010ef6)) (q (w 0x18cc3b880370f05 0xde02a8427000a 0x140bd805d0ee5 0xdc213877b00aa) (w 0xdc22a8780806f 0x42138055008e 0x47c0588122806f 0xdc74740558002))) (q (q (w 0x1dfc21380170eee 0x1760028c84806f 0x15f401b88df1d1d 0x12fc002805d0556) (w 0x13544c785408163 0x282a062c7750916 0x1de2058c6310162 0x3dc02a405d80ba)) (q (w 0x1dfa02ac0010a12 0x1743b840d78162 0x14234405d8bde 0x35c165877481df) (w 0x4f408840d780ba 0x3de00084b700aa 0x17407b809d0ef5 0x2ea204ec0ef01ae))))) (q (q (q (q (w 0x91c17c85b909c2 0xcb46fe8847047a 0x1cdc3be86390666 0x1dec29282df013a) (w 0x15409e80f7006e 0x17406b84b7008e 0x143c1800101de 0x201bca0b0ef2)) (q (w 0x24da028c03700a2 0x120c35e896d0aa6 0xec16487870c46 0x1ddc41784e71236) (w 0x1dfc13b8c1b00a2 0x20448e403b8162 0x10ac22080230e6e 0x13541368541025a))) (q (q (w 0x122c2468115018a 0x2439987830eea 0x18b401d80a50956 0x237c00085cd006e) (w 0x1dea004c03715de 0xdc00087830042 0x1dc42e68009073e 0x1732004c0370c6a)) (q (w 0xedc00440238c6a 0x131432d891a806f 0x408281970eee 0x402387710012) (w 0x3de4004403b8926 0xee01d877100a3 0xc62ec80310011 0x18c43bd803b0efd)))) (q (q (q (w 0x55c1d188988077 0x15600080230076 0x1e0425880310efd 0x843c1863900aa) (w 0x1dc401180010076 0x18d4318849307ea 0x3c06389e28077 0x38427d80c30e66)) (q (w 0x18b40048d1b00a2 0x8c05780010042 0x15a028c77f0076 0x12ac028403b8076) (w 0x1e0c010877b0076 0x1dea010c0230002 0x8c00088df00fa 0x367c3bb40238042))) (q (q (w 0x124c1fa80230042 0x1dfc01887808043 0xec3bd40218042 0x401084ab095e) (w 0x18c43b8849307ea 0x2fac3bc40218c6a 0x1de2018c0210047 0x11c3be40218042)) (q (w 0xe7c018403b8eea 0x1fa4023881480a3 0x146028877080ab 0x1460288f1d0041) (w 0x223a02bc1530f1d 0x176686870902aa 0xfdc447854f07b9 0x20618a859880fb))))))) (q (q (q (q (q (q (w 0x2763bd897d0061 0x211c09b84f50179 0x238401d40a585be 0x4004803105be) (w 0x211417c8432815f 0xb7c5fa8847026e 0x2c6004824d0e06 0xb7c47080a50f09)) (q (w 0x1cda052c0310012 0x12d402e4037806e 0x274052803700bb 0x21c402840378002) (w 0x2401880af00be 0x23bc411405f8042 0x29616f8021015e 0x152202fc05f0f09))) (q (q (w 0x10ac28582890f5a 0xdf403383b3014a 0x12d400487d30e7a 0x840578001013a) (w 0x55c040406785be 0x19a040c001096a 0x17c02e80810c56 0x404e8051006e)) (q (w 0xc201bc7810062 0x3ac449b405f8f66 0x9ec21782170de2 0xa3c427822f14fa) (w 0x138427a8ec302ce 0x93454080b100be 0x2bc028829b0e06 0xc416f803700b6)))) (q (q (q (w 0x1bc284405b8012 0x1f643a7815700ae 0x311c2af4057896a 0x1bc409386ef03ca) (w 0x14c16585b309c2 0xa6c31c8bf5108e 0xdc057801700a2 0x2401882df11c2)) (q (w 0x15a02fc05b0042 0x24359805f0c5e 0xdc000805b015e 0x2052000c09d00a2) (w 0x238402f80010c5e 0x24028803105be 0x601080170eee 0xbf428340098b26))) (q (q (w 0xd479d8aa08043 0x150421b8f25152a 0x100c26a81490076 0x43c18b1f1e2e) (w 0x1dcc31687850063 0x1e0c00385590012 0x24fc29640378002 0x8440340518002)) (q (w 0xdc3e787bd101a 0x18b44f984ab0c62 0x4003878300a2 0x1544b3881e806f) (w 0x18b458f84d50062 0x33442a040318002 0xc43e487d5087e 0x40038b1f09aa))))) (q (q (q (q (w 0x20244f088068063 0xc43e787bd101a 0x11c0038559006e 0x1e0c318805113e6) (w 0xc631a80010c5a 0x1a5c12181e10ced 0x9f405d80f31336 0x179447582a70702)) (q (w 0x292c2f1819715fa 0xc4011403785fa 0xbf40a0800c8063 0xe45fc8ee0801b) (w 0x2a3c15385df055e 0x1c5c62a8f591bb6 0x93428e80eb05fa 0x16444208c808073))) (q (q (w 0x15e00083670966 0xf2202dc9a50529 0x12a41aa839500ee 0x17e000836703e2) (w 0xd439386f70661 0x1be17e817f00cf 0x1d9403788570eb1 0xdd404f86310ec2)) (q (w 0x17c3ad862d0ed6 0x1be00080050ebe 0xbf438b80e10059 0x3ebc5ee402d8bb2) (w 0x1d841188a6d02fe 0x1dac3ac82fd0ece 0x206002875f0c5a 0x129c01686310ec9)))) (q (q (q (w 0x18b43b587590102 0x215c3b380050ebe 0x17c3ad837500de 0xc43c180050ebe) (w 0x18d43ab406f8002 0xc43af806f0103 0x1dd2037c783000a 0x341fa409d80be)) (q (w 0x1bc04e8783000a 0x2be0058772814b 0x1e0c1da80b18ef6 0x1be052806f013a) (w 0x2940378857092d 0x41ba8783000a 0xd479d8f3480df 0x169c29f8b65047e))) (q (q (w 0x27600087c3087e 0x392c21c84c10e09 0xe6414083af1e96 0x3842528af706ee) (w 0x88c1a38ccf001e 0x1404253856f019a 0x2743de8d0f07fa 0x43e18005083e)) (q (w 0x17f40378ac2813b 0xd542bb406f8f06 0x296000837506ce 0x1cda05dc0310ea1) (w 0x7c42548071029a 0x1dd40008c3b06ce 0x1d145178ad8817b 0xd9c0f884a900e2)))))) (q (q (q (q (q (w 0x30e000801d1876 0x129c01686310171 0x30c3f287df01c6 0x2ec0ed80bd00da) (w 0x1b6037878308f6 0x2362ac86350119 0x1c4061814d0e75 0xd9c0f884a90c6a)) (q (w 0x1eda038c0011876 0x1b40468071152e 0x2ea036c78300de 0x1c6036806f1f06) (w 0x343e78f8113c5 0x43b1408d8002 0x3e040c1833c8173 0x1ef405c87cf127a))) (q (q (w 0x1c404f880d011a 0x18b4037806d0176 0x2c2046c0010f06 0x1b405d8783001a) (w 0x1d8c04e409f80e2 0x86204ecb450002 0x27c04e813b07da 0x1b405d80710062)) (q (w 0xc6046878300de 0x18c44d08215083d 0x73c027824d0c6a 0x2ec038808d0062) (w 0x1e0c002862d00da 0x1962011c02300de 0xab416a82fb15f2 0x53c1268a811bd6)))) (q (q (q (w 0x143af847b0776 0x417389e28063 0xdd4514875080db 0x564045406f8002) (w 0x11ac0ec81b703be 0x18c419c826d1136 0x4028805f06ea 0x22e000826880e3)) (q (w 0x2c942598caf1901 0x236000836706aa 0x1dcc011863916cd 0x142c59f8a1e813b) (w 0xbf43228827108e 0x12ac58f84d50c62 0x276a04fc0010046 0x114c0aa854b134e))) (q (q (w 0x312413a87ff0e86 0xbf4413850b096a 0x2c44d385468163 0x12d4141836d07ba) (w 0x8c04f87f90fba 0x274023893f00de 0x25204ec7730002 0x4bc0114095960e)) (q (w 0x70c0b08296813f 0xb1c0d089b3031e 0x37840d88a6b0582 0x417e86391116) (w 0xb1c386860e8163 0x9341988c55022e 0x2c428585170bc2 0xf7420188271116))))) (q (q (q (q (w 0x12d449f836d0506 0xbf4011809f0ef6 0x1bc04e87730002 0x27e16c81b0813b) (w 0x23ca04ec09d0ea1 0x22c04e4095812a 0x6ec32e8576813b 0xdd40118645067e)) (q (w 0xbec35b40b18002 0x1a3c04440bb8ca2 0x17a438e87250d96 0x144428680ff05f6) (w 0x65c7bb837d13f6 0x17fc01183f51c76 0x1b2c1158088817b 0x3fc58c85e90e3a))) (q (q (w 0xdf44fd85110a1a 0x1f6466081971eee 0xfd400385ff017a 0x3b2044c0010046) (w 0x1bc4376806114ba 0x291a05ecd8114b2 0x286c5dd837909aa 0x2b6c2d980bd17b2)) (q (w 0x93421f83cd1766 0x24fc23d85590f02 0x1441fa80d50112 0x2260008023013a) (w 0x22405ec0010d11 0x345403e87848113 0x38ec22984b504ea 0x24fc25a836d07ba)))) (q (q (q (w 0x1f4a061c0010506 0x1f64294862b01ba 0xdb41ee80070186 0x4141893f096a) (w 0x38c405d864e8187 0x35942a584d505b2 0xb6471840bb8e6e 0x1acc68a80ba818b)) (q (w 0x100c3c285290f02 0x24fc25a836d07ba 0x35406180230506 0x1441fa80890ef6) (w 0x1c3b98001013a 0x262028c7510002 0x53c53581511d52 0x22631c82fd1bd6))) (q (q (w 0x76c3ff805f0fc9 0x24c41618bb4813b 0x24c205dc6390fbe 0xc0c05d81010b56) (w 0x31242ec89eb0602 0x2ee00083750046 0x17e02f86310fc5 0x17c3ee83551ae1)) (q (w 0x2741ba85590176 0x1dca02fc3f50002 0x22602880230112 0x16a04ec0cd0529) (w 0x9b40ec81b70352 0xdd414d83390112 0x384c3c0805b8002 0x1dec2be80230c72)))))))) (q (q (q (q (q (q (q (w 0x16c7c38b308113 0x18e402881050c62 0x205a02dc0890046 0x16e044805b0c62) (w 0x22402d8631100d 0x1ff412e81ba80b7 0xdd4044805b0ff2 0x16e1fa80010046)) (q (w 0x17c3bd8ba10045 0x1e0202dc05100b6 0x134695405f83b6 0xdd419c826d03be) (w 0x3dc402d40898002 0xfd202dc77b00a2 0x8c16c8c4305fa 0x30e02887730177))) (q (q (w 0x30c3bc80710f01 0x1f92038c05b0536 0x140a061c1db011a 0x29ac153827d06fe) (w 0xbf44a48c5d12ee 0x31e075863904ae 0x30c063834d1c75 0x20e2063c5310046)) (q (w 0x16ac48b8dfd026a 0x8c12b87d30376 0x1f4a06ac00106ea 0x3543ec862b0136) (w 0x1e040618089018e 0x1c602d805100e2 0x287a044c08d0ee9 0x146c71a85ab0376)))) (q (q (q (w 0x3a3434785df0e16 0x1eac61289491892 0xdd4322863905fa 0x1412061c0010046) (w 0x30c1fa40c78e82 0xd0456640c38a62 0x4fc12988451522 0x1b0435c82630d8e)) (q (w 0xc0c18089310b6a 0x1d5400086391c92 0x31242ec89eb01ab 0x224298802306ea) (w 0x21d2061c0010186 0x245c6fe86a11b26 0x30c3bf81bb0b56 0x41ba80230c72))) (q (q (w 0x50406340c387ea 0x8c046877505b2 0x2de05b8ab4818f 0x22412b877f067e) (w 0x20e2044c0230186 0x1f24139873f027e 0xfa06bc0010fd2 0x174c4ba81eb0406)) (q (w 0x2c41c883fb112e 0x8c322833f0376 0xfe00085ff06ea 0xac423a85db1a81) (w 0xf7c4f3852b107a 0x2c6075837d1066 0x206c3e982730e91 0x35c01f8c350162))))) (q (q (q (q (w 0x30c07580c70112 0x16c2988071011a 0xfe00080510046 0x14202dc0010139) (w 0xe411a40718176 0x8c0ed87810073 0x2032044c839029e 0x3c471d408d8c56)) (q (w 0x22462b812b0b1e 0x20e40a780390f02 0xfc028802300e2 0x8240f98ae680e3) (w 0x1a40cb88791b62 0x353c049835e8113 0x29c7158019129a 0x65c43c8db10112))) (q (q (w 0x226000863900d2 0x1dea049cac500bd 0x4f40a187791136 0x22456240938126) (w 0x24e04987808113 0x7fc5638ca11819 0x18dc2768a95122e 0x8c31c85591662)) (q (w 0x3d43bd409d8126 0x8ca04ec09d014f 0x189435c82a50dca 0x162c2c385b5160e) (w 0x176418083031262 0x2c63fe81971892 0x27604e8143014d 0xfd401180930162)))) (q (q (q (w 0xfc04e8778814f 0x33467a409d80a2 0xffc3a1839712ea 0x15cc4208a3f0c5a) (w 0x16440b0878511fe 0x27407383671e56 0x24c2ff8645014e 0x401f802300a2)) (q (w 0x5844c98930813b 0x24c3bf88790bb2 0xe942ff81b90046 0x14401f8093013a) (w 0x17a049c3f5097e 0x2ebc774409d9b56 0xa6449285130262 0x2da053c63901d6))) (q (q (w 0x1dd2058c7df0b22 0x1dfc058805780ae 0x14c05385ff0c8a 0x3040758f59013a) (w 0x13d448b40538046 0x36ac029409d8b66 0x14e0288093007e 0x37d46c28f6d1aa5)) (q (w 0x14bc31587e3032e 0x3ac2ac87810082 0x1447b88092814f 0x29c62b8e3a8163) (w 0x14c0288093007e 0x8ac49386c8814f 0xa9c15285dd0c42 0x2de07581971b0a)))))) (q (q (q (q (q (w 0x2dc3bf80570119 0x24c03886450162 0x17fc029802300a2 0x24c6d5803f014e) (w 0x38aa01fc03f00a2 0x413940518c0e 0xc1450e89da80a7 0x19143ab863b083e)) (q (w 0xfc0cd40578002 0x23601f877080e3 0x1547268b891485 0x2db40898259065a) (w 0x1f8c03c862f0582 0x1c02383bf039a 0x8c319847b0ab2 0x11e03787510002))) (q (q (w 0x135426c856d0129 0x26f44238baf0fa6 0x18e467584cd0a26 0x7341608007127e) (w 0x18cc01185ef0002 0x1bc3bd80470ea2 0x3582023c071011a 0xb044d4862f09aa)) (q (w 0x11c3a88001039a 0x1be2023c023011a 0x87c02840558286 0x39ac0d28e9f1342) (w 0x1ad436c82cd1d2a 0xe6c37686bf10a2 0x1a431c830f013a 0x244100836480a3)))) (q (q (q (w 0x17ba037c1ad03b2 0x155c3c0877f0052 0x8c31980a50eea 0x16c007806f0672) (w 0x41ba82e50346 0x16c25d805e80b7 0x9c43e4405f8046 0x10600085ff0082)) (q (w 0x1e04011805500b5 0x1c43bd805f0082 0x3a020c047011a 0x2dfc0c181a31896) (w 0x32bc3b9800106ce 0x23402f84b3164a 0x1063ba8041008e 0x83402fc13d1589))) (q (q (w 0x1be3c087730002 0x138456388bb06dd 0x2e4037802900a2 0x1c4020855908f6) (w 0x11c046803f00b6 0x8e04685ef0046 0x112014c57b122d 0x2442a28b7702be)) (q (w 0xdd431880870092 0xfe25880010672 0x106007807b0a89 0x1b32022c5fb0fed) (w 0xce41ba8023007e 0xfe00085310642 0x1dac0f18993122d 0xce41ba8023007e))))) (q (q (q (q (w 0x43bc80090f06 0x106a01fc0230a9a 0xf2c25280478156 0x10402481df01fa) (w 0xd540438b350196 0x41ba80830c62 0x6a432a40518962 0x16e00080730122)) (q (w 0x149c04881ab082d 0x16c007804100f6 0x154202dc0010106 0xcb428784eb058a) (w 0x19bc11885411afa 0x279421f82fd0292 0x1be3ed87f30f72 0x1f94038c1490cad))) (q (q (w 0x205c0a4806680f7 0x1ec038806785fa 0x168a038c2fd14da 0x52454a8faf087e) (w 0x1edc3e189830bb2 0x1bc03883a10f82 0x259a038c0230ab2 0x1c4073881f0f22)) (q (w 0x14402d833f0046 0xfc3bc83750f06 0x11a028c0010a62 0x1245cf83cb1162) (w 0x2cd402081df0122 0x20c3188355010e 0x11e258800106ea 0x287c5108ce100cd)))) (q (q (q (w 0x191431c8847143a 0x19c50887f680cf 0x1914300802309da 0xfc023802300a2) (w 0x153400085310ef2 0xfd201fc7510046 0x1fc2023c59b0052 0x1463fb87db006e)) (q (w 0x1dfa033c3c30f05 0x1a7c37540718042 0x9fc575838701e6 0x23ac15385e30afe) (w 0x65c525803715fa 0xd46bf408d85fa 0x2e043bf40938292 0x1394216804702c2))) (q (q (w 0x1ddc2ff85590f06 0xf2a023c0230c62 0x48423280c91102 0x235c125804d0e9e) (w 0x65c0108b81038a 0x6143bf80010962 0x166c02388f102c2 0x4011854d0c62)) (q (w 0x2341fa40478ee2 0x24c3f140958bfe 0x170c6dd80950782 0xb6c03083f8812b) (w 0x15ac046879101ce 0x1440cb8b81038a 0x584318877f0a9a 0x8c2ff8067012a))))))) (q (q (q (q (q (q (w 0x1de401f8771008e 0x18c403840478ea2 0x1d441fa84b100a3 0x1dda030c779007e) (w 0x24c03d40718046 0x18417e8a6d00e2 0x1dc41fa8047007e 0x33c0648372807f)) (q (w 0xfc05e40478002 0x1860d48090807f 0x332a01fc03f0ea1 0x3004022807b8a26) (w 0xdd419c80090f06 0x401f80230a9a 0x37847858af2808b 0x23dc579858f05fa))) (q (q (w 0x8c34e8c370f06 0x124c02280a90926 0x1ba022c03f0046 0x5c02d833f06aa) (w 0x41ba80230f06 0x8c2a6817900f6 0x309c126894a80df 0x5e461b82fd0f06)) (q (w 0xfc022806f0d26 0x52022c0230a9a 0x1143ab876b186e 0x5601f80230a9a) (w 0x8c24980070d5d 0x5401f87510002 0xfe01180e8802b 0x1dc400a8c2900e1)))) (q (q (q (w 0x9e0138296802b 0x9a022c68d1695 0x3a013c0010046 0x1be00080fd189e) (w 0x1cc4bc8c8903bd 0x2404180410f06 0xbf42be83750672 0x1d7400387cb01f6)) (q (w 0x10a03dc0010046 0x82048c2fd1bc2 0x1e0c3a98093895e 0x1fb407d807b0122) (w 0x1d7400387cb002a 0x1d4a03dc0010046 0x6c2048c7830c62 0xbf43f8809112f2))) (q (q (w 0x1c3e580fb00f6 0x4011875d0fe6 0x256000829080f7 0xa5a04ec0010529) (w 0x406440a58002 0x2a600080ce814f 0xb9a055c00102e1 0x47c040b18002)) (q (w 0x2ee000895e8173 0x832060c0010615 0x41d640c38002 0x3260008416818f) (w 0x1982065c0010d75 0x40e040cd8002 0x37600089e8819f 0x2c7a070c0011549))))) (q (q (q (q (w 0x414940e38002 0x3be000864681db 0x732008c0010021 0x446940f38002) (w 0x3de00088a681eb 0x9c207fc0011349 0x444b41018002 0x34e00080d2820f)) (q (w 0xa0a088c00113e5 0x449f41138002 0x45e000815a822b 0xdd208dc00103a1) (w 0x4003411f8002 0x7e000801e800f 0x1e2091c00102f9 0x44d440798002))) (q (q (w 0x20e0008082824f 0x149a095c00103a5 0x4174412d8002 0x4e60008176826b) (w 0x1cc209dc0010891 0x223402040018002 0x53608f808306aa 0x104064807300c1)) (q (w 0x10608f8083004e 0x3a5a030c2fd1979 0x189c13f8b8b15d6 0xa9c1508dd90c4a) (w 0x18411b81d7031a 0x120a030c2fd09be 0x315479d87871d26 0x6740cf81d7046e)))) (q (q (q (w 0x142c5ae4073831a 0xa846ec806f0c4a 0x20c17e806100e6 0x1040958521023e) (w 0x1d9c257814d0fca 0x543bc80091012 0x1ec00b87830afa 0x18625880208083)) (q (w 0x18404980370fbd 0x5403d80170ef2 0x18600387730082 0x8425680370eb5) (w 0x1d8450c83430eb2 0x5c00a802300c2 0x1ea01bc04100f6 0x12a01bc0370142))) (q (q (w 0x47c04a82c1023e 0x10603d80370672 0x2bba025c0150ef5 0x18605e84af0042) (w 0x178c4758a6b0705 0x18e417e8a4b0bca 0x153400b81b50d5e 0x1840118007032e)) (q (w 0x1ec01b80410096 0x189c13e83f28083 0x23ac17f8b0714d6 0x18e40cb8afd05fa) (w 0x106020875080c3 0x1a3c6fe8b1108a1 0x11c04e406f972e 0x35ac535806f09de)))))) (q (q (q (q (q (w 0xbf4413888b0bca 0x5343f281cf0c72 0x20242be85590926 0x47c00387d5002a) (w 0xdc03d80170ef2 0x207a023c0410ece 0x8c2ac854d00c2 0x11c3b380070faa)) (q (w 0xde03d80370082 0x6c2020c0910efd 0x18c417e8645143e 0x5c1fa80370082) (w 0x1de4003877300f6 0x1d7a020c07b002e 0x1043b280170c62 0x16a01bc03700f6))) (q (q (w 0x2c02020c11f067e 0xbac3c140479a72 0x130c336405b823e 0x40c014406f8c7e) (w 0xbf400a80230eee 0x16c19c811f0926 0x11c3bb402995de 0x178c6ec88eb0c4e)) (q (w 0x124c00a80231496 0x7ba023c19705fa 0x83c66e80c70452 0x11c574405b80da) (w 0x16c7cc80e6808f 0x11e24980470846 0x1ddc31880610efd 0xa402380230ab2)))) (q (q (q (w 0xa657780370096 0x2c02023c0231415 0xa402340619a92 0x6dc11681d88053) (w 0x11843b9826d0006 0xe19c811f0c62 0x1c43c187a5004d 0xce408f80290006)) (q (w 0x1e0a001c04b0012 0x16c3eb4009815e 0x7b430d40278b8e 0x118427989170b56) (w 0x120c0ff8a3480b7 0x1ddc02d877280db 0x166c31880230a9a 0xa4025802707ea))) (q (q (w 0x12a013c0370926 0x1ce014805b8012 0x8c2ac80890fb5 0x178c313806080f7) (w 0x18e444588270542 0x1b448b4061832e 0x184180830309e6 0xa400a855900f6)) (q (w 0xdc00180270926 0x112014c0730c72 0x1f8c0348c7509e6 0x1cc01480710c62) (w 0xfd401b8003004e 0x1dc43c080470926 0x242463a88a48007 0x34e4382402780ca))))) (q (q (q (q (w 0x161c5fd840b0c46 0x65c2ec85f91642 0x11cc1a88b988053 0x26bc24188bb0c4e) (w 0xb43f8403789e6 0x8c001804b095e 0x1d7417b8041008b 0x1063c1804b0046)) (q (w 0x534256802d0ec9 0x12c005800301de 0x1f24435802c80c3 0x11f2032c4930eb6) (w 0xd2438a86090e1e 0x674452867d0872 0x172c30f863f06f6 0xbf4124883b1c9e))) (q (q (w 0x24036c5d90f42 0x12c005855900ca 0x104001878300c2 0x2e318877f002a) (w 0x1d42020c9930c95 0x112030c04b029a 0x1c3b986390656 0xc341358a12808b)) (q (w 0x103c42382c10676 0x1d6462482f51cd2 0x1d942ec8e0110f6 0x17fc00a8023008a) (w 0x18c403080030016 0xb6016877e8017 0x12c0048045895a 0x1024020404b8006)))) (q (q (q (w 0xd5402586390046 0x1b40354041823e 0x172c1248777033a 0x8c2ac82fd1c02) (w 0x16c025c0030bb2 0x3543ed405b8926 0x176443d811f002a 0x18600180231892)) (q (w 0x17643d080370ee9 0x16c0308c490606 0x10400184930096 0x2e318877f0016) (w 0xde12682fd141d 0x106122823b0d81 0x8c3bb80290efd 0xc0058493002a))) (q (q (w 0x2e05e87508007 0xfc02386310005 0xe3bc86350ee2 0xe001801700e1) (w 0x6cc0df81e9012d 0x47403a886f02be 0xaf40c48106802b 0x38c06e84d103d6)) (q (w 0x109400a40238006 0x8c00780fd185a 0x408a80e1089e 0x17dc22b84188003) (w 0x324058865302be 0x2d7c4e7812d024a 0x38c78b811501a2 0x115c0af40158006))))))))) (q (q (q (q (q (q (q (w 0x3b44e7811b024a 0x540008b5f18ce 0x45407184fd1e2e 0x135450240018006) (w 0x1e0c3b980e3002b 0x8c31880008047 0x1de43c087510956 0x8e2ca86f48003)) (q (w 0x1dc2000c0010eed 0x43b980298e5e 0x193463440018ef6 0xd617e8149006a) (w 0x1b1412a8059021d 0x42435e867d14ca 0xcb455981f5058a 0x201fc2fd116a))) (q (q (w 0x1dd2000c7790c6a 0x3f407c800f01c2 0x248425581150936 0x11e07184d519a2) (w 0x1dc401d8a690efd 0x43a880470c62 0xec0a38ae88077 0xa40008751008e)) (q (w 0x1dcc3bd87790eee 0x2b2000c7790c6a 0x21c258812d003e 0xb04393401f8006) (w 0x7e133801e8053 0x7c01ac0350ee9 0x7e3a8847b0052 0x1cdc3bf80230069)))) (q (q (q (w 0xbf400f8c23011a 0x43a887810ee2 0x2a4440898a803f 0x99c0438121014e) (w 0x2522011c0030962 0x365430f882d18e2 0xa617e84f100de 0xb200fc01f0ef5)) (q (w 0xd4258802d8c62 0x1dec3b88751003e 0x63b980010b7e 0x200fc0030ef9) (w 0x3c5a000c7790c6a 0x3b4066848718d6 0x3dc440807f094a 0x29201ac0e10172))) (q (q (w 0x3dc07f800f0246 0x12a410380348077 0x1dc41da8774806b 0x22c31a8783006a) (w 0x1dfa01ac7770002 0x18c437686c1056a 0x145417082cd0b72 0x211c48b877d0a1e)) (q (w 0xc27681430a7a 0x3a023c6350ee2 0x11c01a400f8246 0xd63bd80010116) (w 0xd400080cf0115 0x99201ac77b0006 0x2b0c01a8001000e 0xf72000c7790ef6))))) (q (q (q (q (w 0x4bc00040359706 0x12e5f58000808f 0x1dda02cc0050fad 0x11c00080170096) (w 0x25dc75980b28003 0x11e07582fd0e2e 0x28aa000c0010ef5 0x5ac5a0862908ea)) (q (w 0xe22025c67f0196 0x347c086849f00d2 0x16e73780e508ee 0xe5402480f9001d) (w 0x107413380870046 0x3e257801d08c2 0x226a011c141007d 0xfe3a984a1062e))) (q (q (w 0xfc3ff81110ecd 0x42988042807f 0xfc3c1809f05fa 0x20201fc00105fa) (w 0x10e3c187790222 0x1263dd84a700ad 0x18d43af8015024d 0x401f80430092)) (q (w 0x1dd40148bc0802b 0xa6c298800f0eee 0x543c086310002 0x142007c751003e) (w 0x3c3a88001095e 0x3e3bc8ac30ef2 0x2f200ac8630ee9 0x8c007c751001e)))) (q (q (q (w 0xe4c00d8b7c8047 0x1184256801d0b2a 0x1e0c3bf80030002 0x401184ad0042) (w 0x425380508037 0xa60a5803c8043 0x37c568806f16a5 0x1a455b834f080a)) (q (w 0x843bb80290eea 0x429880230036 0x6e17e801f001e 0x6c17e8c45001d) (w 0x2010c4d30037 0xa650880238396 0x26427a84e1004d 0x265442381371672))) (q (q (w 0x19143db8a1d0282 0x18d400f8639178a 0x3c00d80210052 0x13fc26e83f8804f) (w 0x18c43bf8b09063e 0x2ce47928af90d82 0x2f14011877100f2 0x2ce443940298c72)) (q (w 0x28740a08847026e 0x19143db806918ea 0xf403c8980807b 0x3c00f8639178a) (w 0x7c00780270052 0x2400dc0210036 0x1db43bf40218002 0x120c238834709fe)))))) (q (q (q (q (q (w 0x13cc0ff89af158e 0x18e40008461095a 0x7c01080231612 0x1ddc012889a8047) (w 0x8c3ba80010ee6 0x7a007c00f0036 0x8c010800f002a 0x3e3c087791586)) (q (w 0x49c079878d0f05 0x5c3bb8001000a 0x376a00ac751001e 0xbf409880b30b06) (w 0x344c00f87710e2e 0x3c3b983d7001e 0xe2c1ab80f08037 0x20fc1538ddb0b06))) (q (q (w 0x124c0c380eb05fa 0x7c023800e8043 0x3c54b80208047 0xbc406586288043) (w 0x229467d86bd08ea 0x155405f82ff03aa 0x1e43198b390efe 0x2f1401183210036)) (q (w 0x8400f800f0c72 0x9601787828043 0x2d62013c4930a62 0x7c15a88a51942) (w 0x2fc0ea84010ee2 0x7c7ac86390aaa 0x2ec19e4029801e 0x30f402682f503ba)))) (q (q (q (w 0x9b43bf8d2b06ae 0x3c68980290ee2 0x123c603402f8036 0xcbc1be86d5027a) (w 0x43b9802b0186 0x7c2aa829b001e 0x7c31c80bf03aa 0x840178871001e)) (q (w 0x3c0008021004e 0xf5c0074021802a 0x33ec178804a805f 0x7c2aa80bf03aa) (w 0x1b0435e800f0c72 0xf402d8a44807b 0x39bc36186bd0dd6 0x1e47928b39001e))) (q (q (w 0x8c00f8639178a 0xbc00a83210036 0x9c00040158042 0x2a011c015001e) (w 0x165406c402f802a 0x1dd423381590966 0x34ac03180690e6e 0x1914249865f0efe)) (q (w 0xa43b880030002 0x6e007801b1a26 0x1dcc061805f0055 0xbc3bb801b0002) (w 0x3c00b80150046 0xd420e400f8042 0x99c230811301a6 0x1e0200ac0030966))))) (q (q (q (q (w 0x12bc016400f801e 0x43bc87710ea2 0xf2a00dc557001e 0x118c042839306e2) (w 0x3c00084ad008a 0x860078b1d0e6e 0x6c010800d0ee9 0xdc007400d8ee2)) (q (w 0x18d43b8801b001a 0x1dc400080090ef2 0x20440074001952e 0xf5c000800d803e) (w 0x18b43b54001801a 0x41fa400d8ebe 0x6e3c18005001f 0x3a2006c0010019))) (q (q (w 0x1e12010c0010036 0x9443c040238002 0x4540438015024a 0x5625987510c8a) (w 0xa7c44484111065 0x234446d8ccd0252 0x1e0402e8737028a 0x3cc3c282c1092a)) (q (w 0x155469389d7096a 0x1dd43a8800106fa 0x841e1877b002a 0x7c007801701f6) (w 0x1dc200ac7710002 0x5600780151e1e 0x1fac10581811f09 0x42f740178006)))) (q (q (q (w 0x184a00ac0150053 0x1e041ab85ed1526 0x5c3be877f0e46 0x45425a811301e6) (w 0x1534002878305b2 0xf0c3bd87510006 0x3c0028783002a 0x3a00bc0230a9a)) (q (w 0x5e3b880171e1e 0x400b80151d41 0xc4200bc773002b 0xec19e80770272) (w 0x1dd41368267026a 0x3ec01180170057 0x2aa016c0010f02 0x22ec52a86ab0032))) (q (q (w 0x50c27688770cc6 0x1e0c045801f0b5a 0x3ec00b800f000a 0x2a016c001005a) (w 0x26c3bf402f802a 0x2c3b8862b006b 0x8c00a862d0ef2 0x1fc1b0402d805a)) (q (w 0x148c2a183dd01ea 0x2d4133826f0a52 0x543e787c90966 0x1401687810056) (w 0x3ec011862d0ef2 0x26c407402b8002 0x1f0201bc0030f7e 0x2c01b80350546))))))) (q (q (q (q (q (q (w 0x5431687790c56 0xac3c180010046 0x8c3168779000a 0x45a015c00101f6) (w 0xb43bd40359176 0x9e013808e806f 0x294c5cd85db0c11 0x6401a84e109ea)) (q (w 0x155458d8b0d0d9e 0x18ac3fe40198b5a 0x18b4051841f0032 0x1d6a00cc0030002) (w 0x9ba019c0070066 0x4fc08440359a4a 0x3ac01a80d68077 0x400a80190066))) (q (q (w 0x5c01b80270ee2 0xac01680fb002a 0x5e00080230c5a 0xdf45c6835311f5) (w 0x29446908b1b070a 0x22f200cc5ad0aaa 0x2cec53885690c4a 0x2bfa013c0010b5a)) (q (w 0xd2c73f4033885e 0x9c1a98d450066 0x3ca00cc0eb0032 0xce08a84b506d6) (w 0x16b401980190eb1 0x1f343da87d100b2 0xb407d80150f9e 0xac00b80230c5a)))) (q (q (q (w 0x1d1a00cc0030002 0x20140758053186a 0xce001813b0f7e 0x1cda01ac2cd1d29) (w 0x3ac61a877b00a6 0xdf41bc8eea806f 0x26ac3048b370482 0x14c39d844313ee)) (q (w 0xbc01b87bd006a 0x9406d80330b5a 0x5431680170032 0x4015802d0046) (w 0x8c2d480230c5e 0x5e00080fa802b 0x5c00d87350ef5 0x89c21440198116))) (q (q (w 0x3042ea83b90c2e 0x304c2f98b87063a 0x14a4657800700ba 0x5408980d307ba) (w 0x36c00287810006 0x8c00c853110d2 0x1d44011862f0eea 0x3ac6024007802e)) (q (w 0x660018015019e 0x194477182e11179 0x20d42038ad707ca 0x643c184ed173a) (w 0x1407582bf119e 0x540008007019e 0x14344cc40198006 0x2e7441a8911080e))))) (q (q (q (q (w 0x643df81870286 0x8c3168007019e 0x663bd8003002a 0x4043b983c3152e) (w 0x1f1200cc77b0032 0x29e471d401b9072 0x400a87710efa 0xbd427c85d70006)) (q (w 0x1400d82d9065a 0x1c137813d0026 0x4e3c080190046 0x18c3b981590e6d) (w 0x9bc09e821d021a 0x1c0098015003a 0x1612009c0190046 0x2fc31484e10552))) (q (q (w 0xacc56385d70aaa 0x29f427c877f0c7a 0x8dc11c82f51546 0xb644ca8af9065a) (w 0x1de454b8b6d0efa 0x1e414d801d000e 0x5401180190026 0x58c3c080030002)) (q (w 0x3ec3ba80190026 0x1403340078002 0x4e011877b01b6 0x3e0c00a40198016) (w 0x1c00c877b0037 0x345200cc00101f6 0x2a4c03e8015147a 0x1e0c3a88113096a)))) (q (q (q (w 0x8c00b800f000a 0x42a00cc00b0032 0x543168069043a 0xa400c80070046) (w 0x1ab43c140078f02 0x41431680cf0062 0x6600a80030642 0x6425180390a75)) (q (w 0x107a00cc001002a 0x643de81870d5a 0x6600080150c5a 0x4e000801301f5) (w 0x1450a81150019 0x7c16c8494800b 0x143c187510966 0x1dd400980070966))) (q (q (w 0x1ab40994005802e 0xc00a8001019e 0x40028007101a 0x5e06784a2801b) (w 0x7600080150006 0x1c0068a970031 0x4644024025800a 0xab414d86ad07c6)) (q (w 0x1e4540824d0662 0xc0008015003a 0x140038019004a 0xe43b8400d801a) (w 0x1c298800f0033 0x340108005002a 0x845168014800b 0x3ec0028079000e)))))) (q (q (q (q (q (w 0xc05140058002 0x444401400d8002 0x124c31680010ed6 0x206a010c7830ea6) (w 0x123431883471636 0x1dac0088803096a 0x36c000800d01f6 0x3ec010800d0b5a)) (q (w 0x4600080070026 0x1c8c16b89070189 0x1c7c0ba8115096a 0x36bc12685ad1052) (w 0x960108751002a 0x1d5c25a8a1d0929 0x7c0108645004a 0x4c00280070022))) (q (q (w 0x1caa008c00101f6 0x71c0ca818f0282 0x54034824d0f8e 0x1d4c21140218002) (w 0xf5c01080010c5a 0x1034775871e8043 0x5940cb818f02ea 0x93420f81c9038e)) (q (w 0x5400085ad00d2 0x62006c021001a 0x8400680150a62 0x4c00280070022) (w 0x2e00580058052 0x3bac37e849d0c11 0x16b411d824f0082 0x3ea006c0150002)))) (q (q (q (w 0x4005801d17d6 0x400b800a8023 0x1dca009c0150006 0x399c6ed4017800a) (w 0x91411d800d0612 0x400385ad000a 0x1b6c589400d802a 0x183c28e8911088e)) (q (w 0xec013800d1052 0x3dc405b8035001b 0x1c002801f0b5a 0x2c00e80eb0022) (w 0x663b88001002a 0x5400380550015 0x4c00c80110b8a 0x3dc43df40138002))) (q (q (w 0x24a2001c0030016 0xdf400185ad16e6 0x1a41e6843f12a6 0x54003800b0736) (w 0x34ac3de40038002 0x7403480110006 0xe00a800b0026 0x1714005801b0025)) (q (w 0x61a001c0010006 0x1402784930012 0x2600080030a62 0x1f1c07580b70019) (w 0xd40018531000a 0x7c2d6800f0016 0x400a8009000e 0x56468985e6800b))))) (q (w 0x5c002877504de 0x3c005800301f6 0x36ac00a40018002 0x2c00780010ee2) (w 0x8a000c47b0052 0x10a9a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h64 h79 h92 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1104 85),(R u101 Z1941 101),Z2862⟩,⟨Z184,(R Z1256 u17 17),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3326⟩,⟨(R Z560 u79 79),Z1566,Z2367,Z3749⟩,⟨Z925,Z1775,Z2610,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1154 u151 151),(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨Z365,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3446⟩,⟨(R Z615 u92 92),Z1606,Z2409,Z3823⟩,⟨(R Z957 u17 17),(R Z1815 u97 97),Z2692,Z4035⟩⟩,⟨⟨(R u65 Z118 65),Z1192,Z2029,(R u57 Z3118 57)⟩,⟨(R u65 Z434 65),Z1500,Z2276,Z3524⟩,⟨(R u14 Z789 14),(R Z1656 u128 128),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3907⟩,⟨Z1001,Z1861,(R Z2778 u53 53),Z4058⟩⟩,⟨⟨Z157,Z1219,Z2054,Z3225⟩,⟨Z512,(R u14 Z1520 14),(R u14 Z2339 14),Z3641⟩,⟨Z883,Z1749,Z2560,Z3931⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),Z2815,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4137,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z188,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R Z2164 u105 105) u122 122),Z3352⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1577 u15 15),(R Z2379 u78 78),Z3756⟩,⟨(R Z932 u81 81),(R Z1788 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4018⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),Z2009,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z375 u136 136),Z1384,Z2251,Z3495⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R (R Z1627 u28 28) u160 160),Z2416,Z3865⟩,⟨Z968,Z1822,(R Z2698 u124 124),Z4041⟩⟩,⟨⟨(R u65 Z130 65),Z1197,Z2034,Z3178⟩,⟨Z488,(R u14 Z1506 14),(R u37 Z2290 37),Z3550⟩,⟨(R u14 Z793 14),Z1723,(R Z2482 u128 128),Z3911⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1868,Z2793,Z4067⟩⟩,⟨⟨Z161,Z1223,Z2059,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z521,Z1537,Z2343,Z3649⟩,⟨Z898,Z1753,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3938⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),(R Z2830 u53 53),Z4113⟩⟩⟩,⟨⟨⟨⟨Z35,Z4144,Z35,Z35⟩,(R u21 Z1130 21),(R u37 Z1972 37),Z2901⟩,⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2169 u122 122),Z3378⟩,⟨Z592,Z1583,Z2387,Z3773⟩,⟨Z942,Z1798,Z2676,Z4024⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1170 85),Z2019,(R u123 (R u121 Z3039 121) 123)⟩,⟨Z403,(R u21 Z1456 21),Z2258,Z3501⟩,⟨(R u14 Z681 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2435,Z3871⟩,⟨Z972,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2766,Z4048⟩⟩,⟨⟨Z147,Z1202,Z2044,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z500,(R u14 Z1512 14),(R u101 Z2311 101),Z3608⟩,⟨Z797,Z1727,(R Z2486 u128 128),(R (R Z3919 u15 15) u79 79)⟩,⟨Z1027,(R u37 Z1875 37),(R Z2802 u117 117),Z4071⟩⟩,⟨⟨Z174,Z1228,(R u57 Z2070 57),(R (R Z3261 u125 125) u128 128)⟩,⟨(R Z533 u15 15),(R Z1547 u78 78),(R u14 Z2347 14),Z3665⟩,⟨(R Z904 u17 17),(R Z1760 u97 97),Z2586,(R (R Z3965 u15 15) u79 79)⟩,⟨Z1076,(R u101 Z1932 101),Z2839,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1141 21),(R u101 Z1985 101),(R Z2910 u128 128)⟩,⟨Z336,(R (R Z1340 u92 92) u122 122),Z2188,Z3425⟩,⟨Z606,Z1592,Z2399,Z3816⟩,⟨Z946,Z1809,Z2683,Z4030⟩⟩,⟨⟨(R u1 Z104 1),Z1187,Z2023,(R u57 Z3106 57)⟩,⟨(R u1 Z417 1),(R Z1470 u157 157),Z2267,Z3517⟩,⟨(R (R u14 (R Z693 u10 10) 14) u142 142),Z1646,Z2450,Z3901⟩,⟨Z989,Z1847,Z2770,Z4054⟩⟩,⟨⟨Z152,Z1213,Z2048,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R Z507 u78 78),(R u14 Z1516 14),Z2332,Z3632⟩,⟨Z823,Z1732,Z2541,Z3925⟩,⟨(R Z1037 u92 92),(R u101 Z1891 101),Z2811,Z4078⟩⟩,⟨⟨Z178,(R u57 Z1242 57),(R u57 Z2083 57),Z3321⟩,⟨Z542,Z1557,Z2356,Z3690⟩,⟨Z921,Z1770,(R (R Z2592 u113 113) u122 122),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u21 Z1081 21),(R u101 Z1936 101),Z2852,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4132,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1106 85),Z1958,Z2863⟩,⟨Z185,Z1288,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3327⟩,⟨(R Z564 u79 79),Z1571,Z2369,Z3752⟩,⟨Z927,Z1782,Z2613,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1156 85),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨Z366,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u123 Z2215 123),Z3488⟩,⟨(R Z616 u92 92),Z1608,Z2411,Z3824⟩,⟨(R Z959 u17 17),(R Z1817 u97 97),(R Z2694 u124 124),Z4038⟩⟩,⟨⟨(R u65 Z125 65),Z1193,Z2030,(R Z3129 u53 53)⟩,⟨(R u65 Z437 65),Z1501,(R u37 Z2278 37),Z3525⟩,⟨(R u14 Z790 14),(R (R Z1657 u92 92) u128 128),Z2465,Z3908⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1865,Z2790,Z4061⟩⟩,⟨⟨Z158,Z1220,Z2055,Z3226⟩,⟨Z515,Z1527,Z2340,Z3642⟩,⟨Z894,Z1750,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3932⟩,⟨(R u21 Z1046 21),(R u37 Z1907 37),Z2823,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z189,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R Z2166 u105 105) u122 122),Z3359⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1578 u15 15),Z2382,Z3757⟩,⟨(R Z934 u81 81),(R Z1791 u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4019⟩⟩,⟨⟨Z87,(R u85 Z1166 85),Z2011,(R u123 (R u121 Z3036 121) 123)⟩,⟨Z399,(R (R Z1388 u89 89) u92 92),Z2253,Z3496⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2430 u79 79),Z3866⟩,⟨Z969,Z1825,Z2753,Z4042⟩⟩,⟨⟨Z139,Z1199,Z2035,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z489,Z1507,(R u37 Z2291 37),Z3557⟩,⟨Z794,Z1724,Z2483,Z3914⟩,⟨Z1016,Z1869,Z2794,Z4068⟩⟩,⟨⟨Z163,Z1225,Z2060,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z522,Z1539,(R u14 Z2344 14),Z3651⟩,⟨Z899,Z1754,Z2579,Z3939⟩,⟨(R u85 Z1062 85),(R u37 Z1912 37),(R Z2832 u53 53),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4146,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1131 21),(R u37 Z1973 37),(R Z2906 u128 128)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2170,Z3384⟩,⟨Z593,Z1584,Z2388,Z3774⟩,⟨Z943,Z1799,Z2677,Z4025⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1171 85),Z2020,(R u123 (R u121 Z3040 121) 123)⟩,⟨Z404,(R u21 Z1458 21),Z2260,Z3503⟩,⟨(R u14 Z685 14),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2437,Z3872⟩,⟨(R Z984 u81 81),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2767,Z4049⟩⟩,⟨⟨Z149,Z1203,Z2045,Z3204⟩,⟨Z501,Z1513,(R (R Z2325 u105 105) u125 125),Z3610⟩,⟨Z820,Z1728,(R Z2487 u128 128),Z3922⟩,⟨Z1031,(R u37 Z1879 37),(R Z2803 u117 117),Z4072⟩⟩,⟨⟨Z175,Z1229,(R u57 Z2074 57),Z3317⟩,⟨(R Z534 u15 15),(R Z1551 u78 78),(R u14 Z2348 14),Z3666⟩,⟨(R Z906 u17 17),(R Z1761 u97 97),(R (R Z2588 u113 113) u122 122),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u21 Z1077 21),(R u101 Z1933 101),Z2840,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4153,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R Z2911 u128 128)⟩,⟨Z345,Z1341,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3427⟩,⟨(R Z612 u92 92),Z1597,(R Z2404 u15 15),Z3817⟩,⟨Z953,(R Z1812 u97 97),Z2685,Z4032⟩⟩,⟨⟨(R u65 Z115 65),Z1189,Z2025,(R u57 Z3111 57)⟩,⟨(R u1 Z420 1),(R u85 Z1475 85),(R Z2270 u124 124),Z3519⟩,⟨(R (R u14 (R Z696 u10 10) 14) u142 142),(R Z1653 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3902⟩,⟨Z990,Z1850,Z2771,Z4055⟩⟩,⟨⟨Z153,Z1215,Z2049,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z508 u78 78),(R u14 Z1517 14),(R u14 Z2333 14),Z3633⟩,⟨(R (R Z824 u78 78) u79 79),(R Z1734 u33 33),Z2547,Z3928⟩,⟨(R Z1039 u92 92),(R u101 Z1895 101),Z2812,Z4103⟩⟩,⟨⟨Z181,(R u57 Z1245 57),Z2117,Z3322⟩,⟨Z546,Z1558,Z2358,Z3691⟩,⟨Z922,Z1771,(R Z2593 u122 122),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u21 Z1082 21),(R u101 Z1937 101),(R Z2854 u117 117),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4133,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z2869⟩,⟨Z186,Z1293,Z2156,Z3328⟩,⟨Z565,(R Z1574 u15 15),Z2372,Z3754⟩,⟨Z929,Z1785,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1157 85),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨Z370,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2218 u105 105),Z3489⟩,⟨(R Z617 u92 92),Z1609,Z2413,Z3825⟩,⟨(R Z962 u17 17),Z1818,(R Z2695 u124 124),Z4039⟩⟩,⟨⟨(R u65 Z128 65),Z1195,Z2031,Z3158⟩,⟨(R u65 Z443 65),(R u14 Z1503 14),(R u37 Z2284 37),Z3545⟩,⟨(R u14 Z791 14),(R (R Z1658 u92 92) u128 128),Z2474,Z3909⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1866,Z2791,Z4063⟩⟩,⟨⟨Z159,Z1221,Z2056,Z3227⟩,⟨Z516,Z1530,Z2341,Z3644⟩,⟨Z896,Z1751,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3933⟩,⟨(R u21 Z1050 21),(R u37 Z1908 37),Z2824,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z190,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R Z2167 u105 105) u122 122),Z3372⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1579 u15 15),Z2383,Z3765⟩,⟨Z936,Z1796,(R Z2643 u113 113),Z4022⟩⟩,⟨⟨Z88,(R u85 Z1168 85),Z2016,(R u123 (R u121 Z3037 121) 123)⟩,⟨Z400,(R u21 Z1449 21),Z2254,Z3498⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2432 u79 79),Z3868⟩,⟨Z970,Z1831,Z2764,Z4043⟩⟩,⟨⟨Z141,Z1200,Z2042,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z495,(R u14 Z1510 14),(R Z2299 u173 173),Z3560⟩,⟨Z795,Z1725,(R Z2484 u128 128),Z3916⟩,⟨Z1018,Z1870,Z2796,Z4069⟩⟩,⟨⟨Z164,Z1226,Z2061,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1541,(R u14 Z2345 14),Z3661⟩,⟨Z901,Z1755,Z2580,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u85 Z1066 85),(R u37 Z1913 37),Z2837,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4147,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R Z2907 u128 128)⟩,⟨Z332,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2183,Z3422⟩,⟨Z598,Z1586,Z2390,Z3810⟩,⟨Z944,Z1800,Z2679,Z4026⟩⟩,⟨⟨(R u1 Z102 1),Z1180,Z2021,(R u123 (R u121 Z3041 121) 123)⟩,⟨Z405,(R u21 Z1461 21),Z2262,Z3505⟩,⟨(R u14 Z687 14),Z1635,Z2439,Z3895⟩,⟨(R Z985 u81 81),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2768,Z4050⟩⟩,⟨⟨Z150,Z1205,Z2046,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z505,(R u14 Z1514 14),Z2329,Z3612⟩,⟨Z821,Z1729,(R u57 Z2490 57),Z3923⟩,⟨Z1034,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2804 u117 117),Z4075⟩⟩,⟨⟨Z176,Z1231,(R u57 Z2076 57),Z3318⟩,⟨(R Z538 u15 15),Z1553,(R u14 Z2349 14),Z3668⟩,⟨(R Z908 u17 17),(R Z1763 u97 97),(R (R Z2589 u113 113) u122 122),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u21 Z1078 21),(R u101 Z1934 101),Z2841,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4163,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1143 21),(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨(R (R Z350 u69 69) u79 79),Z1355,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3428⟩,⟨Z613,(R Z1600 u79 79),(R Z2406 u15 15),Z3820⟩,⟨Z954,(R Z1813 u97 97),Z2686,Z4033⟩⟩,⟨⟨(R u65 Z116 65),Z1190,Z2026,(R u57 Z3112 57)⟩,⟨(R u1 Z421 1),(R u85 Z1481 85),(R Z2272 u124 124),Z3521⟩,⟨Z777,(R (R Z1654 u92 92) u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3903⟩,⟨Z992,Z1851,(R Z2776 u53 53),Z4056⟩⟩,⟨⟨Z155,Z1216,Z2051,(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z510 u78 78),Z1518,Z2335,Z3635⟩,⟨(R (R Z825 u78 78) u79 79),(R Z1735 u33 33),Z2548,Z3929⟩,⟨(R Z1040 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2813,Z4104⟩⟩,⟨⟨Z182,(R u57 Z1248 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3323⟩,⟨Z547,Z1560,Z2361,Z3694⟩,⟨Z923,Z1773,Z2594,(R (R Z3973 u15 15) u79 79)⟩,⟨(R u21 Z1083 21),(R u101 Z1938 101),(R Z2858 u117 117),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4134,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2875⟩,⟨Z187,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2161,Z3351⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R Z1576 u15 15),(R Z2377 u78 78),Z3755⟩,⟨(R Z930 u81 81),(R Z1787 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4017⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1158 85),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨Z373,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2250,Z3491⟩,⟨(R (R Z644 u5 5) u15 15),Z1620,Z2414,Z3854⟩,⟨Z967,Z1819,(R Z2697 u124 124),Z4040⟩⟩,⟨⟨(R u65 Z129 65),Z1196,Z2033,Z3166⟩,⟨(R (R Z455 u89 89) u105 105),Z1504,(R u37 Z2287 37),Z3546⟩,⟨(R u14 Z792 14),Z1712,Z2476,Z3910⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1867,Z2792,Z4064⟩⟩,⟨⟨Z160,Z1222,Z2057,Z3231⟩,⟨Z520,Z1533,(R u14 Z2342 14),Z3645⟩,⟨Z897,Z1752,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3936⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1910 37),(R Z2829 u53 53),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4141,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1129,(R u37 Z1971 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z270 u5 5),Z1331,(R (R Z2168 u105 105) u122 122),Z3373⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1580,Z2385,Z3769⟩,⟨Z941,Z1797,Z2674,Z4023⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1169 85),Z2017,(R u123 (R u121 Z3038 121) 123)⟩,⟨Z402,(R u21 Z1452 21),Z2256,Z3500⟩,⟨(R u14 Z674 14),(R (R Z1630 u64 64) u160 160),(R Z2434 u79 79),Z3870⟩,⟨Z971,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2765,Z4046⟩⟩,⟨⟨Z146,Z1201,Z2043,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z499,Z1511,(R u101 Z2304 101),Z3606⟩,⟨Z796,Z1726,(R Z2485 u128 128),Z3917⟩,⟨Z1019,(R u37 Z1873 37),Z2797,Z4070⟩⟩,⟨⟨Z172,Z1227,(R u57 Z2067 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z532,Z1544,Z2346,Z3663⟩,⟨Z903,Z1758,Z2583,(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1931 u166 166),Z2838,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4150,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1140 21),(R Z1983 u167 167),(R Z2909 u128 128)⟩,⟨Z333,(R (R Z1339 u89 89) u122 122),Z2185,Z3424⟩,⟨Z600,Z1588,Z2394,Z3813⟩,⟨Z945,Z1801,Z2680,Z4027⟩⟩,⟨⟨(R u1 Z103 1),Z1182,Z2022,(R (R u123 Z3050 123) u124 124)⟩,⟨Z406,(R u21 Z1462 21),Z2264,Z3506⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),Z1640,Z2444,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z988 u81 81),Z1845,Z2769,Z4053⟩⟩,⟨⟨Z151,Z1206,Z2047,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R Z506 u78 78),Z1515,Z2330,Z3613⟩,⟨Z822,Z1730,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3924⟩,⟨(R Z1036 u92 92),(R u101 Z1889 101),Z2806,Z4077⟩⟩,⟨⟨Z177,(R u57 Z1239 57),(R u57 Z2080 57),Z3319⟩,⟨Z541,Z1554,Z2350,Z3670⟩,⟨Z920,Z1765,(R (R Z2591 u113 113) u122 122),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u21 Z1080 21),(R u101 Z1935 101),Z2842,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨(R (R Z352 u69 69) u79 79),Z1358,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3430⟩,⟨(R Z614 u92 92),(R Z1605 u79 79),(R Z2408 u15 15),Z3821⟩,⟨Z956,(R Z1814 u97 97),Z2689,Z4034⟩⟩,⟨⟨(R u65 Z117 65),Z1191,Z2028,(R u57 Z3117 57)⟩,⟨(R (R Z429 u10 10) u137 137),(R (R Z1496 u89 89) u125 125),(R Z2275 u124 124),Z3522⟩,⟨(R u14 Z788 14),(R (R Z1655 u92 92) u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3906⟩,⟨Z995,Z1854,(R Z2777 u53 53),Z4057⟩⟩,⟨⟨Z156,Z1217,Z2052,Z3211⟩,⟨(R Z511 u78 78),(R u14 Z1519 14),(R u14 Z2336 14),Z3639⟩,⟨(R (R Z827 u78 78) u79 79),(R Z1737 u33 33),Z2551,Z3930⟩,⟨(R Z1041 u92 92),Z1905,Z2814,Z4105⟩⟩,⟨⟨Z183,(R u57 Z1251 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3325⟩,⟨(R Z559 u79 79),Z1562,Z2366,Z3696⟩,⟨Z924,Z1774,Z2606,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u21 Z1085 21),(R u101 Z1939 101),Z2859,Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
