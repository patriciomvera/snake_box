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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963377180726) (lf 57349) (lf 57349)) (lf 15906250925) (lf 1695823) (lf 1144046262788341934)) (node (lf 110511187370119) (lf 12282405043) (lf 117112149942421) (lf 69827243663455)) (node (lf 118207768879239) (lf 139101174472891) (lf 12839492374438240485452) (lf 3244331)) (node (lf 125906229436549) (lf 125908377182341) (lf 131407277777095) (lf 83572547584016))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (lf 4058562945784431820814) (lf 14966972559) (lf 8892402629997261095088)) (node (lf 112711552835717) (lf 846776247694688404) (lf 9076798002144061571270) (lf 17114734817)) (node (lf 972865490711134356) (lf 11732696719620923932718) (lf 140202699612375) (lf 3178821)) (node (lf 100617059377319) (lf 113812943986823) (lf 132506789388457) (lf 98966247473176))) (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 101553901350691461298487312) (lf 1859763)) (node (lf 3422740499) (lf 1531963) (lf 1008925627905638600) (lf 3260675)) (node (lf 4362346513) (lf 35738289143840) (lf 1859683) (lf 3178833)) (node (lf 26940786647049) (lf 44535120437257) (lf 13429734148748914294828) (lf 1638472))) (node (node (node (lf 22541129293829) (lf 138553901154406) (lf 22541129293829) (lf 22541129293829)) (lf 106114751766697) (lf 5839167571) (lf 17114833147)) (node (lf 810731505810817156) (lf 4362575931) (lf 6510305365) (lf 3326231)) (node (lf 24741763391493) (lf 46734143692805) (lf 128108474179749) (lf 3195245)) (node (lf 483375) (lf 1695949) (lf 69826572574767) (lf 125355600674856)))) (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 6375989319) (lf 62129856946225)) (node (lf 92919001325701) (lf 12282388627) (lf 117112082825364) (lf 69827176546398)) (node (lf 819738705199775878) (lf 139101174472877) (lf 53332690001999) (lf 3178801)) (node (lf 1368103) (lf 47834058006599) (lf 9076870068535266394278) (lf 100065222246416))) (node (node (node (lf 13221601413) (lf 123158724870216) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 53331750412361) (lf 811091)) (node (lf 113261375783055) (lf 34638307581975) (lf 9076798002144061472918) (lf 16980517057)) (node (lf 1270064576834265106) (lf 106115691372719) (lf 1144037465621479630) (lf 3342661)) (node (lf 127005875314855) (lf 127008023109831) (lf 1080992019110461608) (lf 116558433779736))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 62126769446957) (lf 132506252353743) (lf 17114783959)) (node (lf 10403094675) (lf 4228341811) (lf 1008925627771322520) (lf 3350935)) (node (lf 53328528744465) (lf 106115691421873) (lf 15436906723) (lf 3342685)) (node (lf 26391030824968) (lf 43985364615176) (lf 132507057823949) (lf 1867876))) (node (node (node (lf 40134925950981) (lf 139654889193596) (lf 40134925950981) (lf 40134925950981)) (lf 106114751733905) (lf 5839151123) (lf 17114816699)) (node (lf 30238247673875) (lf 8389107771) (lf 745557) (lf 3195173)) (node (lf 55528088969221) (lf 55531042021381) (lf 1044961022799544484) (lf 3162479)) (node (lf 1532079) (lf 1679437) (lf 13503584177088541343790) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 139650191573046) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 7449731087) (lf 62129789829168)) (node (lf 110511187435657) (lf 32988906012708) (lf 52232641470487) (lf 17114718399)) (node (lf 18143619768329) (lf 35738356244535) (lf 69825364418639) (lf 3227955)) (node (lf 56628540153895) (lf 56629748359175) (lf 9076870067985174806694) (lf 123154966773776))) (node (node (node (lf 1105927) (lf 138551887888456) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 62127843418185) (lf 2056439)) (node (lf 114909770817679) (lf 34088551759894) (lf 119311441764505) (lf 139654890127552)) (node (lf 270349) (lf 140200551833775) (lf 6510338081) (lf 3293511)) (node (lf 127005875298439) (lf 1035945575865450695) (lf 68727060930661) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 62126769446929) (lf 123709085556881) (lf 16577650871)) (node (lf 7748434236364146507923) (lf 12819341499) (lf 1007707) (lf 3178765)) (node (lf 106113677861009) (lf 106115557105825) (lf 59930162274341) (lf 3318163)) (node (lf 792726454291169416) (lf 8560226109437932765320) (lf 130307497500845) (lf 2080894))) (node (node (lf 40134926082057) (lf 8855301943827497320592) (lf 14698586323) (lf 8389615725)) (node (lf 47832447000599) (lf 4362575917) (lf 794709) (lf 3162407)) (node (lf 10773348927599370608644) (lf 117111747322053) (lf 61029808365639) (lf 3309935)) (node (lf 4094042157) (lf 630853) (lf 132507192058031) (lf 117659824472116)))) (node (node (node (node (lf 4630618117) (lf 123158187999296) (lf 4630618117) (lf 4630618117)) (lf 3154436111) (lf 16040730831) (lf 16175194349)) (node (lf 7379454317793767399558) (lf 103915996881045) (lf 51682885648406) (lf 9408965512754617893054)) (node (lf 2147688456) (lf 69823350956079) (lf 123710025195735) (lf 3277119)) (node (lf 56628540137479) (lf 12027736546106405347334) (lf 132506789404873) (lf 138548129792016))) (node (node (node (lf 2617434119) (lf 126458065109076) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 62127843385361) (lf 2056419)) (node (lf 7674638256168252850312) (lf 1107989974220161174) (lf 123709622493385) (lf 3187075)) (node (lf 1318945) (lf 35738356260897) (lf 15101321433) (lf 3244363)) (node (lf 1384489) (lf 1646665) (lf 68727060930605) (lf 1376296))) (node (node (node (lf 22541666164743) (lf 131956697071716) (lf 22541666164743) (lf 22541666164743)) (lf 106114751783081) (lf 8855378520966094717072) (lf 8389615675)) (node (lf 99516071190661) (lf 12550824091) (lf 16846151899) (lf 3211543)) (node (lf 123158188531864) (lf 46734412161093) (lf 59380406452260) (lf 3228003)) (node (lf 1044931881915957384) (lf 647245) (lf 69826572574823) (lf 109962437656616))) (node (node (lf 84122371432583) (lf 3557187603) (lf 981902380739747986) (lf 139105067180221)) (node (lf 10256777044238822162438) (lf 68723570810925) (lf 8389304397) (lf 3309863)) (node (lf 99517145063557) (lf 125907571875973) (lf 60480052543558) (lf 3187075)) (node (lf 7315234853) (lf 15906513101) (lf 140203773452463) (lf 131953475846196))))) (node (node (node (node (node (lf 155653) (lf 116560447045686) (lf 155653) (lf 155653)) (lf 12684992677) (lf 5436465223) (lf 1144046262788145326)) (node (lf 110512261111943) (lf 12550840499) (lf 118761551708356) (lf 69827243663423)) (node (lf 118209782161559) (lf 139100906021045) (lf 1826911) (lf 3260715)) (node (lf 810742502202318980) (lf 954875284611965060) (lf 128108608413863) (lf 1179664))) (node (node (node (lf 13221568645) (lf 139650862661696) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 16040714383) (lf 1007715)) (node (lf 112161729912964) (lf 103366241058964) (lf 8191327264458147414166) (lf 17114734785)) (node (lf 972861642219094152) (lf 11732696719070832541742) (lf 140202699579599) (lf 3195205)) (node (lf 96218610196615) (lf 127008023060679) (lf 128108474212521) (lf 100065759117336))) (node (node (node (lf 11208302727) (lf 125358687682646) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 123709085573321) (lf 1728691)) (node (lf 5570224147) (lf 4228358203) (lf 1008925627905638552) (lf 3293443)) (node (lf 6509830161) (lf 292768064666468384) (lf 6913040483) (lf 3211601)) (node (lf 26391030841380) (lf 43985364631620) (lf 13429788193594314162220) (lf 1736788))) (node (node (node (lf 40133315338245) (lf 139653412798566) (lf 40133315338245) (lf 40133315338245)) (lf 97318390276241) (lf 6107603027) (lf 16980599003)) (node (lf 954846693886673028) (lf 68723839311931) (lf 8389402715) (lf 3277083)) (node (lf 55528357437477) (lf 55530236715013) (lf 130307497435301) (lf 3244397)) (node (lf 163831125229612) (lf 1794253) (lf 69826438291535) (lf 131952670539816)))) (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 7449731143) (lf 62129856716849)) (node (lf 110511187370117) (lf 12550824083) (lf 118761551593620) (lf 69827176546366)) (node (lf 963853893275631750) (lf 139100905971885) (lf 69825498701911) (lf 3211569)) (node (lf 30239724216359) (lf 56630151028807) (lf 8781695141208057757862) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 125357748158536) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 62127843434569) (lf 811059)) (node (lf 113261375774854) (lf 34088551858214) (lf 9076798001593970114710) (lf 16980385985)) (node (lf 12483518610) (lf 140200686117047) (lf 1144037465621446862) (lf 3162439)) (node (lf 127004935774343) (lf 118211393151111) (lf 1080992019110232232) (lf 117657945423896))) (node (node (node (lf 13355835527) (lf 139652339056726) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 123709085573265) (lf 17114783927)) (node (lf 12013707411) (lf 4228341787) (lf 1794139) (lf 3178761)) (node (lf 53330676293657) (lf 12953575613) (lf 1876069) (lf 3211615)) (node (lf 92919941079177) (lf 119310502125765) (lf 132507057823917) (lf 1884262))) (node (node (lf 22541666230281) (lf 132504104607913) (lf 6107586579) (lf 16846119099)) (node (lf 47830433718291) (lf 35738221977645) (lf 1024091) (lf 3227941)) (node (lf 55528894341157) (lf 11953868503918762827780) (lf 1062975421309026468) (lf 3211631)) (node (lf 12483674284) (lf 5436448837) (lf 13503584176538181550126) (lf 105565196386356)))) (node (node (node (node (lf 872488965) (lf 109964048269376) (lf 872488965) (lf 872488965)) (lf 4228259887) (lf 4058707078566841466894) (lf 508967238280806448)) (node (lf 110512261177481) (lf 4026966066) (lf 47834326425623) (lf 140204578824415)) (node (lf 2147688470) (lf 69823350956091) (lf 12913153249393756520526) (lf 3309875)) (node (lf 56627600613383) (lf 56630687948871) (lf 132506789404901) (lf 125353990062096))) (node (node (node (lf 1543577607) (lf 139651399532616) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 62128917192781) (lf 2023651)) (node (lf 6493974569610265067656) (lf 105015642742935) (lf 123709622509769) (lf 139654084690112)) (node (lf 499745) (lf 1144019871287689390) (lf 53332689952801) (lf 3342663)) (node (lf 819750800968704134) (lf 963883583378350214) (lf 62129722662989) (lf 131951596797976))) (node (node (node (lf 7305658333200028598407) (lf 138553498501216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91880723694654925561987088) (lf 132506252353737) (lf 2056315)) (node (lf 99516071190675) (lf 12685107355) (lf 6376087635) (lf 3326221)) (node (lf 123705863905425) (lf 12953559201) (lf 59380406698052) (lf 3342687)) (node (lf 1044931881915957412) (lf 8560262138234951729288) (lf 1080994217999302828) (lf 98967321215016))) (node (node (lf 79790579942186610048679940) (lf 1466419) (lf 14295916691) (lf 8389615677)) (node (lf 47832446984211) (lf 68723839311917) (lf 8389402701) (lf 3211559)) (node (lf 99517413531813) (lf 125907840344261) (lf 61029808365607) (lf 3342703)) (node (lf 7315267629) (lf 7315497029) (lf 140203907735759) (lf 123157382692916)))) (node (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 14966972615) (lf 16175177961)) (node (lf 7379454317793767399556) (lf 103366241173668) (lf 47834259308566) (lf 17114833137)) (node (lf 119307817394313) (lf 69823216705591) (lf 123710025162959) (lf 3309887)) (node (lf 10846928735012546469894) (lf 12027736550504854511622) (lf 132506789404841) (lf 139647641436176))) (node (node (node (lf 4764917767) (lf 131955623329876) (lf 4764917767) (lf 4764917767)) (lf 62125695688745) (lf 62128917192721) (lf 2056403)) (node (lf 7674638256168252833928) (lf 1107986125593821334) (lf 123709622493337) (lf 3195139)) (node (lf 2214797329) (lf 35738356162593) (lf 15101321377) (lf 3260747)) (node (lf 26940786663461) (lf 44535120453701) (lf 62129722466349) (lf 1474612))) (node (node (node (lf 40133852209159) (lf 138553766936676) (lf 40133852209159) (lf 40133852209159)) (lf 97318524493969) (lf 8855446076609906933904) (lf 8523833435)) (node (lf 117108257235077) (lf 16845856923) (lf 14967070875) (lf 3227927)) (node (lf 123158188531856) (lf 55530505183301) (lf 130307497681061) (lf 3309923)) (node (lf 1044931881915941000) (lf 745549) (lf 62129856897103) (lf 116559507521576))) (node (node (lf 92918464454791) (lf 3959873587) (lf 1744981) (lf 16980484285)) (node (lf 100615582834835) (lf 8389107765) (lf 696397) (lf 3326247)) (node (lf 125906229469349) (lf 125908377247941) (lf 60480052543526) (lf 3219847)) (node (lf 7315365933) (lf 15906480325) (lf 131407143362735) (lf 138550545711156))))) (node (node (node (node (node (lf 155655) (lf 117659958689846) (lf 155655) (lf 155655)) (lf 11611185293) (lf 6376005711) (lf 1974385)) (node (lf 84122371432581) (lf 12148170899) (lf 118761551708308) (lf 69827243532351)) (node (lf 118209782145171) (lf 106115557138605) (lf 53332690034775) (lf 3309867)) (node (lf 1026915284316102788) (lf 1026932878649892996) (lf 131407143297191) (lf 92368640737296))) (node (node (node (lf 10000375941) (lf 116561655005256) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 8781650092566125265038) (lf 1007699)) (node (lf 1216014783430647814) (lf 1499191) (lf 9076798002144061571222) (lf 17114603713)) (node (lf 972865490711134344) (lf 106115691405495) (lf 1008928926708973774) (lf 3227973)) (node (lf 127005338443943) (lf 118210990497927) (lf 132506789159081) (lf 105563317338136))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 62125695672361) (lf 132505178595529) (lf 1126035161941164210)) (node (lf 369322658980085779) (lf 4094124083) (lf 977398781112287384) (lf 3318163)) (node (lf 6510092321) (lf 35738289045536) (lf 194620404039779) (lf 3277139)) (node (lf 22542538801160) (lf 40136872591368) (lf 13429788191944442740780) (lf 1753174))) (node (node (node (lf 22541666164741) (lf 138554572243056) (lf 22541666164741) (lf 22541666164741)) (lf 132503030833321) (lf 5704933395) (lf 16980598971)) (node (lf 954862087049461892) (lf 4094124085) (lf 794715) (lf 3211553)) (node (lf 29139809902597) (lf 55531042086981) (lf 1062977070778040516) (lf 3309933)) (node (lf 1433773) (lf 1794255) (lf 69826438291503) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 5302181903) (lf 62129722499121)) (node (lf 110512261111941) (lf 1482805) (lf 1761367) (lf 69827176415294)) (node (lf 963870385950048390) (lf 1135012671898730668) (lf 69825498701903) (lf 3309873)) (node (lf 56628003282983) (lf 56630687899719) (lf 9076843046387410583718) (lf 109960827043856))) (node (node (node (lf 13221666949) (lf 126457259802696) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 62128917192783) (lf 679987)) (node (lf 44532435656713) (lf 34088551858198) (lf 123709622509781) (lf 16175079617)) (node (lf 14631256219) (lf 140200686117039) (lf 1843297) (lf 3211591)) (node (lf 127005875364007) (lf 127007486173319) (lf 1080992018976014504) (lf 123155503644696))) (node (node (node (lf 11208417415) (lf 125359358771296) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 123709085556937) (lf 16577781975)) (node (lf 14161191059) (lf 8254906427) (lf 778331) (lf 3211529)) (node (lf 53330676293649) (lf 12953575601) (lf 59930162520133) (lf 3277151)) (node (lf 97318121808009) (lf 8560262142083443769540) (lf 139104127590605) (lf 1966192))) (node (node (lf 40133852274697) (lf 132503030800529) (lf 12470404365078758055954) (lf 1144052860663316666)) (node (lf 30238247673863) (lf 4362575925) (lf 6510256205) (lf 3309861)) (node (lf 55528894275589) (lf 11953940561512800755716) (lf 1062977070777794724) (lf 3244399)) (node (lf 1417261) (lf 663629) (lf 140203907735783) (lf 109963242962996)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 14027448519) (lf 62129789599792)) (node (lf 110512261243017) (lf 3557179428) (lf 52232641372183) (lf 140204578824383)) (node (lf 1677901832) (lf 35738356211759) (lf 12913288357932669026382) (lf 3162431)) (node (lf 30239724199943) (lf 56630687883271) (lf 128108608659657) (lf 126453501706256))) (node (node (node (lf 2617319431) (lf 117661971955796) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 62128917192777) (lf 2023635)) (node (lf 7674638247921714299016) (lf 855784546461073558) (lf 123709622509721) (lf 138554573062336)) (node (lf 499725) (lf 1581121) (lf 6510223393) (lf 3162443)) (node (lf 1035923583082487942) (lf 1035941177416278150) (lf 62129722662957) (lf 138548666662936))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 91882494582086001678942224) (lf 123709085524113) (lf 8523849851)) (node (lf 117108257235091) (lf 16845873339) (lf 8255168603) (lf 3211535)) (node (lf 123708011454617) (lf 869299194305052832) (lf 59380406698020) (lf 3162467)) (node (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 1135039063399170220) (lf 100066832859176))) (node (node (lf 79791760533807327459983364) (lf 3691421747) (lf 14698602707) (lf 8389500989)) (node (lf 47832446984199) (lf 8389140541) (lf 794701) (lf 3227943)) (node (lf 95119098552453) (lf 125908377215173) (lf 56631493189671) (lf 3252619)) (node (lf 4094009381) (lf 893005) (lf 140203907735727) (lf 125356405981236)))) (node (node (node (node (lf 306264566675865605) (lf 126456722931776) (lf 306264566675865605) (lf 306264566675865605)) (lf 4228243471) (lf 16040714439) (lf 16175177905)) (node (lf 9887797121270329483268) (lf 103366241173652) (lf 51682885550102) (lf 17114833121)) (node (lf 720660063086346376) (lf 69823216672815) (lf 140202833862871) (lf 3326271)) (node (lf 10847144907794660253702) (lf 118211393167559) (lf 128108608430249) (lf 1245208))) (node (node (node (lf 4765048839) (lf 138552693194836) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 101553310987325458780586000) (lf 2056371)) (node (lf 1204243) (lf 1107989974220062870) (lf 119311307448473) (lf 3227907)) (node (lf 4362346521) (lf 292768064666468384) (lf 15101272273) (lf 3293515)) (node (lf 22542605918217) (lf 40136939708425) (lf 68726792429645) (lf 1490998))) (node (node (node (lf 40134925950983) (lf 139653278580836) (lf 40134925950983) (lf 40134925950983)) (lf 132503030849705) (lf 8855446076609772716176) (lf 8523833403)) (node (lf 117110136316053) (lf 1548349) (lf 16846119067) (lf 3277079)) (node (lf 1351717) (lf 42336097181701) (lf 130307766132933) (lf 3342691)) (node (lf 385069) (lf 745551) (lf 62129856897071) (lf 117659019165736))) (node (node (lf 110510650499207) (lf 3691405331) (lf 5704925252) (lf 139105000063164)) (node (lf 118207768879251) (lf 8389107757) (lf 1024085) (lf 3162411)) (node (lf 125905424130181) (lf 117111747289221) (lf 56631426072614) (lf 3277179)) (node (lf 11879686309) (lf 13758931085) (lf 140203773255855) (lf 139650057355316))))) (node (node (node (node (node (lf 141838207991812) (lf 123157516910646) (lf 141838207991812) (lf 141838207991812)) (lf 15906218149) (lf 7449747535) (lf 62129856946257)) (node (lf 92918464454789) (lf 12550856883) (lf 972894631594852500) (lf 69826438225983)) (node (lf 118209782145159) (lf 139101174472885) (lf 69825498701915) (lf 3326251)) (node (lf 1026919682631049348) (lf 1630279) (lf 9076870068535266394310) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 117661166649416) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 1712209) (lf 1007667)) (node (lf 113809185431687) (lf 30239992635415) (lf 9076770979996205891734) (lf 16980517089)) (node (lf 972865490711117960) (lf 140200686117051) (lf 1144037465621479638) (lf 3293509)) (node (lf 100616656707719) (lf 127007083520135) (lf 1080992019110461640) (lf 109961363914776))) (node (node (node (lf 10134610055) (lf 131955757547606) (lf 10134610055) (lf 10134610055)) (lf 35737416605713) (lf 114912858284177) (lf 17114783975)) (node (lf 10134659219) (lf 8254890043) (lf 1008925627905540248) (lf 3326211)) (node (lf 35736342700049) (lf 35738154827808) (lf 15504023779) (lf 3277149)) (node (lf 26391030841352) (lf 43985364631560) (lf 139104396091621) (lf 1835104))) (node (node (node (lf 40133852209157) (lf 139654083887216) (lf 40133852209157) (lf 40133852209157)) (lf 106114751766673) (lf 6107619411) (lf 17114816731)) (node (lf 1237015) (lf 68723570860085) (lf 8389353557) (lf 3178789)) (node (lf 55528894308389) (lf 46734412128261) (lf 1062977070778040484) (lf 3342701)) (node (lf 1532077) (lf 14631420108) (lf 13503521126143398363182) (lf 139649252048936)))) (node (node (node (node (lf 9798992004) (lf 138550679928886) (lf 9798992004) (lf 9798992004)) (lf 1433647) (lf 7449862223) (lf 62129789829200)) (node (lf 92919001391241) (lf 33538661834789) (lf 52232641470535) (lf 69826371108926)) (node (lf 1253401) (lf 1564735) (lf 69825364451415) (lf 3326257)) (node (lf 30239321546759) (lf 47833655336967) (lf 9076870068535266164902) (lf 117657408552976))) (node (node (node (lf 13221798021) (lf 131954818023496) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 62127843434513) (lf 67076786634802)) (node (lf 2951623176328392572936) (lf 30239925518358) (lf 119311441764553) (lf 139654890127584)) (node (lf 499739) (lf 140200551866551) (lf 6510338129) (lf 3227975)) (node (lf 127005338427527) (lf 127008023044231) (lf 1941613) (lf 125354526933016))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 132505178579145) (lf 16577781943)) (node (lf 14161207443) (lf 4501284810151336230938) (lf 745555) (lf 3326217)) (node (lf 10625756967207516176400) (lf 12953575585) (lf 55531981545509) (lf 3293535)) (node (lf 128104447385737) (lf 7969930299079227113608) (lf 139104127590573) (lf 2064508))) (node (node (lf 40134926016521) (lf 8855301943827497320616) (lf 14430150867) (lf 2072701)) (node (lf 47830433718279) (lf 68723839311925) (lf 8389402709) (lf 3326245)) (node (lf 10773348923201055662084) (lf 11953940565911115702276) (lf 1892455) (lf 3285391)) (node (lf 3288703013) (lf 7315529805) (lf 132507192058063) (lf 116560312827956)))) (node (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 14966989007) (lf 62129655382064)) (node (lf 7379454313395251101828) (lf 4026966052) (lf 51682885648454) (lf 140203773386943)) (node (lf 17593863946248) (lf 69823350956087) (lf 12913288357382577635406) (lf 3211583)) (node (lf 56628540203047) (lf 12027664488512367419398) (lf 128108608659625) (lf 131951059927056))) (node (node (node (lf 4764803079) (lf 123159530176596) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 53331750363153) (lf 2023603)) (node (lf 7674638256168252850316) (lf 1107989974220161190) (lf 119311441666201) (lf 3162371)) (node (lf 32987496529932) (lf 35738356260913) (lf 53332622835744) (lf 3195211)) (node (lf 1035927981531652230) (lf 1035945575865442438) (lf 68727060930637) (lf 139648178307096))) (node (node (node (lf 22541129293831) (lf 126459138850916) (lf 22541129293831) (lf 22541129293831)) (lf 91882494649641645491191824) (lf 132505178546321) (lf 8389615707)) (node (lf 117110136283283) (lf 16845889723) (lf 14967070931) (lf 3162391)) (node (lf 105563922038928) (lf 1613893) (lf 55531914428452) (lf 3195235)) (node (lf 1044928033423917192) (lf 8560262142083443753096) (lf 1957999) (lf 105564391079976))) (node (node (lf 79791760605864921497911300) (lf 3959857203) (lf 14430134419) (lf 68727664902204)) (node (lf 10256632912558071889926) (lf 4094074925) (lf 1024097) (lf 3260711)) (node (lf 125905692598437) (lf 117111478853765) (lf 61029808136231) (lf 3162491)) (node (lf 3020201997) (lf 14027432133) (lf 140203773452495) (lf 126455917625396)))) (node (node (node (node (lf 10000343173) (lf 131954281152576) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 16040845519) (lf 16175145137)) (node (lf 112711552868493) (lf 99517749035156) (lf 135804653068439) (lf 17114833089)) (node (lf 7969714099905612644488) (lf 11732417495893935570990) (lf 140202833862863) (lf 3350935)) (node (lf 10847144912193109417990) (lf 127007486189767) (lf 132506789388489) (lf 92369177608216))) (node (node (node (lf 9597689991) (lf 139652204838996) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 101553901283135817486237712) (lf 1859795)) (node (lf 1812127763) (lf 9076653868811560468630) (lf 123709622395033) (lf 3252619)) (node (lf 6509830169) (lf 35738289143856) (lf 1013431976446263456) (lf 3342667)) (node (lf 26940786663433) (lf 44535120453641) (lf 68726792429613) (lf 1572928))) (node (node (node (lf 13745036271621) (lf 131956831289446) (lf 13745036271621) (lf 13745036271621)) (lf 106114751783057) (lf 1728595) (lf 13946306041455445753914)) (node (lf 117110136283269) (lf 35738222026805) (lf 1126021967331868826) (lf 3293463)) (node (lf 29140078370853) (lf 55531042054213) (lf 130307766132901) (lf 3178861)) (node (lf 483373) (lf 181425459019852) (lf 69826572574799) (lf 123156577386536))) (node (node (lf 92919001325703) (lf 11289668611578937106450) (lf 119311307530389) (lf 2089087)) (node (lf 100615582834823) (lf 106115557187765) (lf 1024077) (lf 3195179)) (node (lf 125906229502117) (lf 125907840311429) (lf 60480052314150) (lf 3309947)) (node (lf 12685025453) (lf 1062963875027648652) (lf 1144046262788341966) (lf 105565330604086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x125a435c38d092d 0xaf2436c3930a12 0xf9a15ac2b50c6e 0xa0415c42bd8a42) (w 0x21c632a868c90df 0x7aa439c4610931 0x1a32193c327065a 0x9d4149432d8c4a)) (q (w 0x192429184a090eb 0x21e61c6849c90ef 0x21ee02c8065000d 0x78c18e818b0555) (w 0x1afc373870102de 0x1c35b86bd0d72 0x18dc320858890fb 0x2206078811290ff))) (q (q (w 0x174a441c5d90d15 0xfec150817b02e6 0x2d2442c6430902 0x29e1f380a3014e) (w 0x1262443c6270559 0x9d415648898c5a 0x223632484a49117 0x128e25186350951)) (q (w 0x121a254c51b073a 0xa4a447c0df06ee 0x224e316889185da 0x15e237bc76f0ded) (w 0x12f43f748958a86 0x37424248978fda 0x226e3bd87369133 0x405283df0daa)))) (q (q (q (w 0x1b560aa87c6814b 0x12f441b489d824a 0x12ec412489f9052 0x210244fc89f097e) (w 0x209a450c829096e 0x228645084b5097e 0x1efa451c89d1031 0x228e09288a302aa)) (q (w 0x206a452c3a500a5 0x229e3eb88130b46 0x22a640984bd1029 0x1632455c5a30ac9) (w 0xe8c25348ad8746 0x22c632a8688915f 0x1a22459c2750529 0x22de24b88b58c4a))) (q (q (w 0x206245cc3710905 0x1f1a45dc813097e 0x1a2a45ec7c1097e 0xe9425148bf8caa) (w 0x200425e88029183 0x231618b868c9187 0xa72463c17303d5 0x9840f548c98c6e)) (q (w 0x233600a88b29197 0x86610e82190555 0xc8a10ec5af0cf9 0x233e31382770d12) (w 0x234641280dd0fd9 0x20fa362c6c50dbd 0x4da36fc7fd01ba 0x37441d40138026))))) (q (q (q (q (w 0x1d4439e48d38ff2 0x23560f183df0e0a 0xaea46bc5f503d5 0xa1414e48d9834e) (w 0x104445b48db81ae 0xe94007440d881a 0x237618782b88823 0x1c1e0f186c90e0d)) (q (w 0xae246fc46f0909 0x69c15a48e18c96 0x2396230847c91c7 0x1b6a473c62b0aad) (w 0x1b2437046db8eea 0x23a60fe81ea8dc3 0x3a475c3170689 0x68415a48ed8512))) (q (q (w 0x23c619781ea91df 0x1a32479c5191181 0x190c15d48f58cb6 0x192c15d48f78c6a) (w 0x23ee316847c91f3 0x1a3a382c70503c5 0x6ac0ec48fd8bb2 0x23b415d48ff8b3a)) (q (w 0x24060d4864f074e 0x240e2a185d90af1 0x3a482c32d0931 0x2426080890781fa) (w 0x3a485c6510575 0x2044486c0ff01f6 0x24460b38296921f 0x15a2489c3170555)))) (q (q (q (w 0x19ac322491586ea 0xf7c44d876a8cd7 0x231248cc5e7122f 0x2476489891b8c4e) (w 0x1af248fc06f0f01 0x1c38089218eea 0x15a410385d49247 0xc2c0f549258aca)) (q (w 0x248439c49278606 0xa42490c3df000e 0x1dd439c492984ea 0x24b631185549257) (w 0x1592497c50b092d 0x199432249318b9a 0x9d4155428b8516 0x24d60b385569267))) (q (q (w 0x342363c6c90d8d 0xa1c32246c9850a 0x24e60b381c2926f 0x125a49dc28703d5) (w 0xc5c499493d88c2 0x25063318644927f 0x250e40d835f1025 0x251640485b11019)) (q (w 0x12724a3c66903d5 0x16e433b494981e2 0x253611b83469297 0x14da4a7c6090ced) (w 0x1af400349518876 0x11d433549538d7e 0x255603883c48cd7 0x44a4abc7070ee5)))))) (q (q (q (q (q (w 0xd7c400495981ce 0x24ec15c495b9012 0xa0414d495d835a 0x25860d281ea92bf) (w 0x1c44b1c435078d 0x248e49181e292cb 0xf0a4b3c6270525 0x1c040f14969886a)) (q (w 0x25ae31582aa8e03 0xf7a4b6c6230aa5 0xbfc0f547398e72 0x25c6126893892df) (w 0x1e124b9c2030539 0x21ea3c2c07100da 0x159a35ec6bf0d7a 0x189c34646bf8b9e))) (q (q (w 0x1ae435b800690f7 0x1ae6073849c8d6f 0x255a4bac0ed022d 0x1a3410f85e70626) (w 0x19c08c49778d12 0x25ee13a82ae92f3 0x25f624d862d055d 0x126a4bfc3810ad1)) (q (w 0x59c0e249818c5a 0x261613982b89307 0x261e3e080710f71 0x1f9a4c1c0711305) (w 0x19124c4c7dd0a16 0x1f5a4c5c4730512 0xa4a4c6c7ff0352 0x11bc252498f85f6)))) (q (q (q (w 0xb6c16c86449323 0x16e417c867685b3 0xf7c44d874a85b7 0x49a28bc5171137) (w 0x16c43e44993812a 0x265e21a87cc932b 0x1a224b7c30512dd 0xd5c24549998bc2)) (q (w 0x26762d786109337 0x121a4cfc5af0acd 0x4f41a349a188de 0x4e41a049a385ea) (w 0xa543158554934b 0x2ae11580aa934f 0x15e2115c071038d 0x26ae24d89a98c52))) (q (q (w 0x1a224d6c439078d 0x79c19949af8bb2 0xca40f549b183ca 0x17e40f549b3864a) (w 0x26de28d84a0936b 0x26e623a85190941 0x19440828477094d 0x1c4035878c9377)) (q (w 0x250e4a1847c937b 0x1c8a4dfc5430af5 0x61414d47238ef6 0xaea4e0c1e70506) (w 0x180a4e1c04f00a2 0x179446a49c5883a 0x18a42be49c78bc6 0x272e2a385889393))))) (q (q (q (q (w 0x4924e6c2290369 0x270c4e649cf8086 0x40c25382bb0572 0x27463118578939b) (w 0x19da4e9c2990ad5 0xe1c2c849d58b62 0x16c42ac49d78bae 0x276e07382ba93b3)) (q (w 0x7c09049dd8312 0x13c2c849df824a 0x278e21c83c893c3 0x27960c483870b19) (w 0x15f24f3c1ad056d 0x126a4f4c543071a 0xcac15b49eb9392 0x12b44c849ed8c96))) (q (q (w 0xe344e4849693df 0x27ce1c6849a93e3 0x1632474c22511d1 0x37424349f5808a) (w 0x27e6281887093ef 0xa6a4fdc5d91161 0x190414f49fd8c82 0x280623789f693ff)) (q (w 0x128a363c6c7000d 0x8042b54a038a32 0x281e03783c8940b 0xaea504c4390c2d) (w 0xca44b74a0b8362 0x283e1c6857e941b 0x23c2508c2d10665 0x60414f48f18662)))) (q (q (q (w 0x285611682b69427 0xa0443782290575 0x18c433281eb142f 0x279e32789e69433) (w 0x125a50dc64f10dd 0x285c5084a1d870e 0xe9c1ea4a1190de 0x25ce4b9829e943f)) (q (w 0x432510c51d1119 0xad2511c00b0012 0x289e0c48a25861e 0x17643084a298d1e) (w 0x93412587969457 0x28b6478886e8f2f 0xa72517c5430af9 0x28b2508c2811422))) (q (q (w 0x192c4374a2d8c96 0xdd40c24a318656 0x114c2cc83d49467 0x10c02480b2946b) (w 0x3400480e28167 0x28e621c8780946f 0xc06184830103d5 0x28d2184c5470b0d)) (q (w 0xbd44074a35874e 0xf7c49587249477 0xd7c42d492b86da 0xa140864a3d9062) (w 0x8140c24a3f8502 0x1240554a41804e 0x2ae25984a88093 0x23fa254c4b11401))))))) (q (q (q (q (q (q (w 0x193c4ae48ff8106 0x1036288840c92bb 0x1a467c275119d 0x1aec00346c38d86) (w 0x1e36080068d77 0x78a360c6fd03c5 0x1c0c0f146fd8dfe 0x1bfe388827e83c7)) (q (w 0xf7a13fc71304fd 0x1cdc1ef47038e6a 0x1c4e39d83de8e23 0xf7a39ac73d07bd) (w 0x1d1423643df8e7e 0x1cde3ac854488db 0x151239dc75d0a89 0x1d6c2a2473d8eae))) (q (q (w 0x15163aa85448e7f 0x197a3a2c77d0cbd 0x1ddc32f47558efe 0x1c563bc87148cbf) (w 0x1bc236bc7790dad 0x1de439546f18ef2 0x1d5e3bc87688e57 0x1c0a360c7790d81)) (q (w 0x1de42a247038ef2 0x197e3bc865e8a8b 0x1d82374c77b0dd1 0x1dec35d47598ef6) (w 0x1bf63bd86fc8d77 0x1cf2388c77b0e21 0x1dd4375473d8ef6 0x1bd63ba86f48dd7)))) (q (q (q (w 0x1cba392c7750e49 0x1dd437f472f8eea 0x1cde3ba87368dff 0x78a003c76f000d) (w 0x1dbc38941e38ede 0x1c9e3a887268e27 0x1d3a398c7510e61 0x1d44361474f8ea2)) (q (w 0x1cd63a887348d87 0x1bba38ec71f0e39 0x1c7c37d46ef8e3e 0x1b3e38f86ce8df7) (w 0x1c3a369c71f0da5 0x257415a470f8e3e 0x1d4632889cc8e3f 0xa52053c009014d))) (q (q (w 0x59c4d3475b8c56 0x1d860b385588ebb 0x3a3b4c0811469 0x122c239876f86ee) (w 0x9dc4914775890a 0xa4c0b2877784f2 0xde41eb4779852e 0xd1a3bdc59f08a6)) (q (w 0x193c2c6477d85da 0x26fa4aec1a90eff 0x9c24d3c5d91452 0xc3414e4271844a) (w 0x19a631e866912e6 0x3a4e6c8f111c1 0x28a606a8a0181b6 0x290e12885b11411))))) (q (q (q (q (w 0x291622985a507a9 0x155c0f983f311a9 0xe3c4a94a478aaa 0x292624c849d08d2) (w 0x292e3fc85d90fed 0x3a526c2510689 0x5e414f4a4f81fe 0x3a529c28114a3)) (q (w 0x295e47b8a55834e 0x296644c8473001d 0x122252dc1670521 0x189c52d4a5d86ae) (w 0x2cc15d4a5f93aa 0xa6a059c651020e 0x27041418a618056 0x298e21a83c89383))) (q (q (w 0xa4a532c2070ba5 0x64c49148fb91f6 0x270414e4a67831a 0x97c0f549c18506) (w 0x3a44a94a6984ce 0x17640c8857a94d7 0x58c3824a6d8a86 0xc74154831b0386)) (q (w 0x29c628388f494df 0x29ce216843307bd 0x185c28685b307bd 0x29bc5388a730a6e) (w 0x16407486c70d86 0x29be08c811300ca 0x1a2253ac6c714e5 0x16cc3074a778cb6)))) (q (q (q (w 0x29ee31d84a694f3 0x182c539850714ed 0x1a1c53c83de94ef 0x29dc29b850d0a0e) (w 0x1c1a53ec31b0e0e 0x182c539868b0cba 0x6444df4a7f94e2 0x1c36e80f89503)) (q (w 0x2a1610e86169507 0x2a1e37e87170645 0xaa40e34a898586 0x3a44904a8b822e) (w 0x2a3e1268346951b 0x1f42548c4f10f85 0x1d942e24a938d3e 0x3a40894a958e6a))) (q (q (w 0x2a6613e82ac952f 0x15343174a9b81d2 0x2a7e0cf81c2953b 0x27760e189dd0225) (w 0x2a863de832b0fa1 0x1efa551c62d0559 0x8743084aa58296 0x2a9e1fe80a2843b)) (q (w 0x29be3e88a6f0f91 0x2aa61d280d7001d 0x154c2aa816906d5 0x257c0ae89dc9557) (w 0x2aaa4eec6510502 0x29bc3de4aab8c46 0x29be34f813f13ba 0x1aca556c2f1068d)))))) (q (q (q (q (q (w 0x2abe53786050a5a 0x1c02558c0df001d 0xc4418a8a8b0d7a 0x2a5c1a382f1068a) (w 0x129a559c7bf1517 0x152455ac3a312b2 0x1ffc25782810c8a 0x2ade324846f1026)) (q (w 0x2a2410ec21f0439 0x2adc1a382f1068a 0x10d433f8a6f1566 0x4fc5578661150a) (w 0x6442be4a6f9522 0x29be53787c49513 0xf9c557c3a1079d 0xe7443b4ab3801e))) (q (q (w 0xb741a387be90ef 0x29be5378307027e 0xaba55bc6270555 0x16bc3074ab9831e) (w 0x1c7432e831e9577 0x2ce059800e957b 0x29aa55fc24d0f7d 0x35c0594a6b81da)) (q (w 0x257c14e8a410056 0x6e43de87830502 0x1c1a059c24f046e 0x29dc53f8689059a) (w 0x462560c5370c16 0x6fc08c4ac380e2 0xf7c383827b0556 0x91411d8a7d09ea)))) (q (q (q (w 0x29f629b850d099a 0x128406b80df0821 0x29f441584af090a 0x14dc281846f1586) (w 0x4640e0855894fb 0x20b4257848306ae 0x16bc30785d910ae 0x11bc318864d0cfa)) (q (w 0x1c1a53ecac314fa 0x29f453b8a7f0636 0x230253bc2450476 0x37c089800f01ce) (w 0x20cc257848501ae 0x11bc29b85030d3e 0x12bc55a88629183 0x1a7c42e88331502))) (q (q (w 0x2a044314a7d88de 0x29f4324864d10ba 0x29dc53ec8c10c16 0x1292059cac30166) (w 0x11bc29b850312b2 0x1f140598abe94ff 0x2ce09f8a9114de 0x1ef4257865114fd)) (q (w 0x14bc5604a7f8f82 0x2b0c122823b14fe 0xd5c2ac4a7794ee 0x12bc14d848302ba) (w 0x217440888330502 0x2afc460860d0d3e 0x230653b846f1586 0x29dc4608a7d02b1))))) (q (q (q (q (w 0x1f14296810f1586 0x2a44537813f0166 0x2cc1838abe8167 0x16c42a940b394de) (w 0x230632a89d482b3 0x29be3e184ef0f9d 0xc8619081e30e31 0x12bc2424a778586)) (q (w 0x29fe27b87ce94fb 0x1941b540b38166 0x18ba55ac1c90ab2 0x1b0c3764abf84f6) (w 0x2b1632486989583 0x2b1e2ee818d0af5 0x2b2610982150d15 0x1a3a565c6a90f99))) (q (q (w 0x1d0a566c213042a 0xe40e24acf8e22 0x10fa568c059022e 0x1ac08c4ad3959e) (w 0x170c3ac870a95ab 0x2b5e0f983ef04ae 0x170a56cc35f0f81 0x7cc56dc7030ebe)) (q (w 0x84455b8ac895bb 0x179c3444ab78426 0x7bc52386230a86 0x1c2c3b5825703be) (w 0x1b043844adf8e22 0x1282571c25715c3 0x170a572c64d0746 0x70408c4ae783e6)))) (q (q (q (w 0x2bae1ce83e695d3 0xdac576c6c70e51 0x2bc6140829c95df 0x2bce23784af0949) (w 0x2bd6406869b1021 0xaba57bc69b0f99 0x46257cc117037e 0x261c08c4afb80ca)) (q (w 0x8b449349878372 0x2bfe2f3868a95fb 0x3a580c62b0af9 0xac2581c107020a) (w 0xaaa582c2130422 0x2bd44074b078426 0x2c2601d857c95eb 0x2c2e10a8211137d))) (q (q (w 0x15e2586c5430aa9 0x2c462048b0f881e 0x2c22589c30715e1 0x2b5c2aa4b098072) (w 0x2be458281c10c56 0xfac1b54b05822e 0x2c5e18782aa962b 0x71258cc5430aa5)) (q (w 0x1ce258dc19f00e2 0xc1c4af4b1d8852 0x1ffc354880c963f 0xfd42ac4b21901e) (w 0xc7c3454b2387e2 0x95c2f381df164b 0x1c6438787711592 0x1c4c1ef87350c46)))))))) (q (q (q (q (q (q (q (w 0x2c8c56e8b0d0aaa 0x1434266853115d2 0x2c52387c53115aa 0x138439186fb1636) (w 0x179c56f876b0ee6 0x188c57d8689080e 0x2b4458685550ab2 0xfb45668ad715d2)) (q (w 0x11bc53e4adf8a6e 0x4fc56a8ade94fb 0x1aea387c0b30e1e 0x45c38580ed01d2) (w 0x7bc0e0816904ae 0x2bec5468af895bf 0x2c8c56e85550c56 0x13342868ae915a2))) (q (q (w 0x101c2f34a8d8a62 0x2bec4a986890eda 0x155456880e90c46 0x2b5c56f8b05161a) (w 0x4fc29b8ad5156e 0x1c3e059870f151a 0x2352546c3f515b9 0x52c5744ad789ea)) (q (w 0xc4c3b58afe95bf 0x2c3431188d50e22 0x2a3456f8b230aaa 0x8e405984cd0a1a) (w 0x1d9a57cc70f0486 0x1a2257fcae70e0e 0xc4c5384b058c46 0x25da546caff151a)))) (q (q (q (w 0x2a342aa8b0d0c46 0x188c57f8554951b 0x101c34786890626 0x14dc56f83ed151a) (w 0x8e40a580b315f2 0x1a32387c70f0486 0x2be61898a8d8cba 0x2c6e34d869f103d)) (q (w 0x2c6c41186a910cd 0x2c9e26685169637 0x219441086a310d1 0xfd42a94b299636) (w 0x20c453e883c9657 0x1efc54987ce965b 0x115c3104b2f8e1e 0x218441885ed0b32))) (q (q (w 0x2cc643288690f32 0x2c22599c3a30b0d 0x11bc2444b358a86 0x2b7e56f8b2e966f) (w 0x1c42593cb23164d 0x2b9c2ac8b1509c2 0x10fc3a187230eb2 0x2c340cf443f9646)) (q (w 0x2c9c21f85368e47 0xe8c22b83d0887f 0x20cc431879b0b32 0xb8409b475990ce) (w 0x2bfc3b386d3013a 0x2bdc3ac46d395ce 0x2c8c369855906ae 0x161c2a085548ab3))))) (q (q (q (q (w 0x17b42cc83a30b5e 0x21a443088311662 0x2bd4328855910ca 0x2a0c05f8a2f046e) (w 0x1562369c4090ab3 0x10fc36985370806 0x46402a8071037e 0x8e40898ad10486)) (q (w 0x2b7c57d814b0496 0x2cbc0a5870f0166 0x10fe1708340837f 0x8e436187050622) (w 0x44c0748afb0486 0x52c0df8ae915a2 0x1c41e341bf965e 0x14dc20386888ab3))) (q (q (w 0x7c433b46d38a1a 0xc4c1a0470f8b7e 0x25b64b686768eb3 0x200256fc02f001d) (w 0x1c3a573c80314fa 0x6fa387c5bf125a 0x2aa424241bf89ee 0x25d2554c4a7111e)) (q (w 0x6fc3e44ae980b2 0x70c5688722837f 0x1bf437b816303f6 0x1b4a391c7170e32) (w 0x1cd42e180711556 0x1d7c27284f50232 0xc8c36087050e42 0xd141a382c30e46)))) (q (q (q (w 0x67c37d87288e47 0x2b445618b0d156a 0x58c0fd81c31646 0x722391c3470e46) (w 0x22ba555c16900ca 0x20cc55ac46f095e 0x1f3c34d883f10c6 0x1f344ac87bd0ca2)) (q (w 0x85c0e38071137e 0x1c8c1a2821f0632 0x6f4157472389ee 0x13c4545872295a3) (w 0x2aa2391c1bf0166 0x204c23784af0ca2 0x21ba545c8150ffe 0x2bd65908aa98ca2))) (q (q (w 0x20544098377166d 0x41c0828b13001e 0x2052573cae7165a 0x256457a4b219562) (w 0x4145908ae695eb 0x2b0c3ff8a8b020e 0x25bc4ee4a8b89ee 0x13dc5458af50652)) (q (w 0x1c8c0df80b30f7a 0x20c4354882e93bb 0x2bcc20d83e69517 0x11bc3188663094e) (w 0x188c3694ae7895e 0x2c6c2d785530e72 0x120c1b88ae70cfa 0x2a2c3e7846f095e)))))) (q (q (q (q (q (w 0x1f3a545c11301ce 0x1c841b58a8b060e 0x20f2545c9530d6e 0x2a2a573c83b0d52) (w 0x1efc5748ae700e2 0x139427a8a970232 0x2cc4ee8aab09ee 0x4fc2788723037e)) (q (w 0x6fe02884aa8167 0x1c8e1c385030945 0x197434549dd81ce 0x2ce05987c89517) (w 0x2b9e39a87650b81 0x1d62574c7730bcd 0x90c382475985c6 0xc641a24af58472))) (q (q (w 0x17c40d685889637 0x2ce05987c49643 0x129a593c6390d31 0x2cb632883a5020e) (w 0x71248dc91b0559 0x11bc5724b2f8322 0xe1c2514ae5895e 0x2ce61d183d49663)) (q (w 0x35c2424b3b8b32 0x2cfe1ab83c4967b 0x2d0628685070e69 0x2d0e28685070e71) (w 0x185a5a2c5d70d1d 0x107434c4b478b62 0x2d2e21b85369693 0x2d3607383870955)))) (q (q (q (w 0x223a5a7c3eb0aa5 0xbcc1a34b5188de 0x2d561d184a296a7 0x246a558c0d71561) (w 0x8b40d9491b862e 0xf525abc58d0b0e 0xf325acc07d08ae 0x121a5adc3d50046)) (q (w 0x298414e4b5d81ae 0x2d7e2ec87ca94c3 0xe125b0c477001d 0x2c4429b4b6387f6) (w 0x2d9601e83969623 0xaaa5b3c05503a9 0xaba5b4c315032e 0x1c043618a6b0332))) (q (q (w 0x100c2bc4b6b8e0a 0x2c465888b6d880e 0xada5b7c247068d 0xbbc33b4b718342) (w 0x2dd620e83b496e7 0x2dde360875f0b81 0x2de600386dd01ed 0x6725a5c1491695)) (q (w 0xc5c1a04b7b81ea 0x2dfe07382b496fb 0x106c1db4b818312 0x2e16040800e9707) (w 0x2e1e090812501a6 0x2e2604580d9024d 0x282a5c5c503092d 0xd7c1e24a0b8c9e))))) (q (q (q (q (w 0x1141da4b8d871a 0x2e3e25284a70a36 0x48a4fac04313e9 0x12625c8c2bb0086) (w 0x10d429b4b9381ce 0x40c47b84a6972b 0x2e6620d83b4972f 0x2e762538b9b894a)) (q (w 0x15e25cfc085001d 0xf0a5d0c5db0716 0x1040934ba3871a 0xd4c1514ba58242) (w 0x28ce1bb8a32974f 0x2ea635b872106d9 0xe625d5c9730309 0x173c33e4bad8816))) (q (q (w 0x2ec62d78a2a975f 0x102c2f0865d11a9 0x2ece24b868f0d1a 0xad40c489c910d5) (w 0x272643c830f01ce 0x2ed62e5817f0acd 0x129a50ac2311429 0x28cc2454bb788de)) (q (w 0x2eee02681b49773 0x1b1a5dec5df0d11 0x29245dfc0eb01de 0x104a5e0c73907be) (w 0x177c1c4840d881a 0x2f0e1ab84828827 0x120a5e2c46f0905 0x2f2625c8bc786ea)))) (q (q (q (w 0x278a5dcc4b91771 0xc9447449e380da 0x1b44d6432592be 0x2f2e0838bb6935b) (w 0x12125e6c0f10935 0x4625e7c483005a 0xa1456f4bd1827e 0x44a5e9c2a3053a)) (q (w 0x52c0894bd5827e 0x2f665e9848897af 0x22624a7c94f0d15 0xe7c2c34bdb8976) (w 0x2f7632385f7073f 0x2f7e28d84430a7d 0x22425f0c64d1665 0x19342534be384ea))) (q (q (w 0x2f9e103818297cb 0xa8a457c64d115d 0xdd42434be982f6 0x2fb61ba856c97d7) (w 0x129a5f7c5cd0cf9 0xd125f8c4a50836 0x19544624bf38496 0x128402784a497eb)) (q (w 0x2fe61fd85d297ef 0x21d25fdc3ab0945 0x171c2b34bfd85de 0x300602684a697ff) (w 0x762601c50b17e9 0x12bc45c4c0580fe 0x5244a84c0788de 0x302e0c482b09813))))))) (q (q (q (q (q (q (w 0x3036318863b17ed 0xbd4607c13d0681 0x11341b983ce9823 0x30562ec88be9827) (w 0x37460bc3750915 0x2ac47983e69833 0x306e0a0834691e7 0x2fee28d810117f5)) (q (w 0x23ca3bdc08b0ef5 0x20408083a51826 0x304e2398bea91e7 0xcfa60ec5470ad1) (w 0x2fdc0074c1f862e 0x308e04583ce9843 0xab2612c2f31295 0x30a613a8c27862e))) (q (q (w 0x30ae12884390c29 0x1852616c20b0ba9 0xbbc1484c2f849a 0x30ce23b88ae9863) (w 0x128261ac1450681 0x12f460c4c37876a 0x37425888de9833 0x2f161ba8bc491bf)) (q (w 0x159261cc4750949 0x2f9c2b24c3b8c7e 0xf5a5f3c63f0ad2 0xbb41a04c3d88a6) (w 0x304e06a8c12987f 0x3fc620c0810249 0x2e4607f8b909887 0x17a2622c651057d)))) (q (q (q (w 0xcac15a4c478436 0x312e0d482ba9893 0x48a626c0dd053d 0x2e5a627c023005a) (w 0x31463288043008a 0x14a2629c24b0ef9 0x19444c84c5587c6 0x315e281853e9323)) (q (w 0xa7a62cc0dd1625 0x34c14f4c5b8502 0x2540924c5d82f6 0x67a630c4bf18bf) (w 0x8140c14c638dea 0x319e0bd8c5a98cb 0x3a634c889055d 0x2d82635c0d301b2))) (q (q (w 0x193425184a5075e 0x31b6113860296c3 0x31be0bd82830535 0xada465c2591195) (w 0x191c2c34c718c9e 0xfd426683de98e7 0x2ad63268ab498eb 0x163a49bc64f126d)) (q (w 0x235263bc5ed0c8e 0x66a63cc31b063a 0x31ee2bc857d0436 0x1e7263ec54712b9) (w 0x35c3644c7f8296 0xbbc2e246c988e6 0x11341f34c8182ce 0x274c33e444d8886))))) (q (q (q (q (w 0xab24e9c63f0c76 0xa4a641c0f11112 0x12f409347778eee 0x6c5bc4c85812a) (w 0xa4c14b827504f2 0x40c25a84a2990f 0x322e2e8856a9913 0x5ba63ec59718f9)) (q (w 0x1b0c37580f51572 0x126a646c7050e02 0x323e07a82af007a 0x2412648c4030731) (w 0x2942482c3170a16 0x41c46c4a5181be 0x2d462578b5091b3 0x44a649c51d1911))) (q (q (w 0x6b44e54c95827a 0x325e397876c9397 0x49245ac8b50931 0x190c14f4c9998a2) (w 0x11bc2578bea9937 0x327e16e867c993b 0x328630b83470b5e 0x328e128843b029a)) (q (w 0xe0a599c5471665 0x140c4d74ca587f6 0x19542858688994f 0x32ae09d81189953) (w 0x32b62c4841d0765 0x2572657c3750911 0xfe42b24cad995a 0x32ce14382b69963)))) (q (q (q (w 0x13024c9c4bf1325 0x32d6090811d012a 0x24ba65bc65b0c5d 0x32e636984030c4a) (w 0x14da4e5c64f1395 0x22d265dc503084e 0x39c320849d13ae 0x142c32782b5056e)) (q (w 0x30ce07e8c32997b 0x121265fc4b7115d 0xad2660c46f095a 0x2f12661c125069e) (w 0x12f46094bc5895e 0x30ce25b8c329827 0x2f7a3b4c4bf0ed1 0x19445e54bdf8966))) (q (q (w 0x1dee25f877a9797 0x1dd246cc65111b1 0x198433447758972 0x2e5e3288b968cd3) (w 0x3202479c4b711e5 0x7bc3874c8183ea 0x104e28884128e1f 0x26604c80090135)) (q (w 0x26e22e83e108b5 0xf9629383e50a55 0x116e2c586330b1d 0x2cf222ec28518b9) (w 0x10ac209452788e6 0x14ae0b388b28827 0xf7a2c5c173163d 0x24d2276c4e109da)))))) (q (q (q (q (q (w 0x247c3d3458f8a86 0x1cec317491f937a 0x26f60b68294926b 0x2cf60c980590389) (w 0x126a62ec191055d 0xe34662c46901d6 0xb0c16282aa998f 0x84c4b5857a9993)) (q (w 0x1fc007496b842a 0x33361c685789997 0x201c4278a810fbd 0x333e2a18ccc9503) (w 0x125c1e1845f14b9 0x3346078811494bb 0x334e330864b0c89 0x126266ac0350335))) (q (q (w 0x69c0eb4cd781d6 0xe4c4904cd980fe 0x21cc24b80eb19b7 0x1c443a5851499bb) (w 0xd6c2d9855299bf 0xf2c2424ce18c52 0xaba1e5cab10912 0x5c2671c0f304fa)) (q (w 0x3c46344ce583de 0x3745d58c4c99cf 0x12ec0aa81269757 0x29443218bce99d3) (w 0x3740bc8ba699d7 0x29441408a22974f 0x33ac2588ba7023a 0x1222511c0dd0112)))) (q (q (q (w 0x21c43e84ba7870a 0x33b628587d099d7 0x33ac3e74cef8f8a 0x33c61838a7e99d7) (w 0xf8e29283e3174d 0x1e62292cb950f99 0x30140074ba789ee 0x37414e8285180b)) (q (w 0x68c0074cf384b2 0x33d606e829d050a 0x278267bc5f90d31 0x4741aa810d0462) (w 0xf8c67b86ae93c3 0xe141fd83e10cfa 0x169c4f0834f0912 0x96467a8cf3039e))) (q (q (w 0x2fa425884bd1446 0x190431e863715e2 0xa8c14e82850c86 0xa0c0f580dd19e2) (w 0x33c41518173053a 0x1aa467543e381ba 0xc3c25886a319de 0x20c24f0c26b06aa)) (q (w 0x2e9c29b843709ee 0x33bc4f0813902a2 0x12c425e86a90d46 0x7421f1ccf107c6) (w 0x24b44ea49e18346 0xf8e1f187c6925b 0x49a5d3ca231809 0x2e9a0e6c351039a))))) (q (q (q (q (w 0x3741f181cd0a4e 0x232c4f081ea839b 0xbfc142800f00fe 0x374151829f060a) (w 0xd4c09343519446 0x3741a881cb13c3 0x12a451f4a2387c6 0x134511829d17a6)) (q (w 0xf8c06e81cb0246 0x190c44c41cb86a2 0xf8c511c0dd053a 0x7340e789e0974f) (w 0x3741a881cb174e 0x50c3c141cb87c6 0x191c4da8590839b 0x154c0fc85c2839f))) (q (q (w 0x12aa1a8c6290aae 0x18521f1c6490a3a 0x2ef24dac2110436 0x12b424149e18c4a) (w 0x18540f98a94974f 0x134c2364be98c1e 0x134e0a38b6e88db 0x2dbe02680510945)) (q (w 0x301602080450945 0x15541f985b511a9 0xe8c4dc4ceb8aae 0x143c34449b98c9a) (w 0x221c3454cf18cb6 0x33ce3998398910f 0x33d6287851111a9 0xf9a67bc2770525)))) (q (q (q (w 0x1222225c4510896 0xfb429b4cf98c7e 0x177c2f1885e99f7 0x1b0c37c819c99fb) (w 0x2cce2ca8b3299ff 0x3406569824711a9 0xaea681c53719f6 0x165c2c44d0590fe)) (q (w 0x1882683c5470352 0x1b2a103c20703fa 0x5ba365c0770d6e 0x1bd40cd4ac19582) (w 0x14443474d098e02 0x343621a86149a17 0xd041a3831115e9 0x10a41c483c29a1f))) (q (q (w 0xabc315857a9a23 0x24ca68ac1911a27 0x129268bc197063a 0x346623b8651020a) (w 0x3a68dc1670529 0x28e43d34d1d811a 0x40c15c4a398f66 0x264268fc6430c6a)) (q (w 0x101430749918206 0x11f2690c5df0d12 0xe2424b4d2386be 0xebc2c64d258a22) (w 0x142428287389a4f 0x34ae10a85e69a53 0xad44e681a11275 0x34b606c8a129277))))))))) (q (q (q (q (q (q (q (q (w 0x2482697c8f10d31 0x193c6254d3186b2 0x34ce25e848a9897 0xab269ac37701b6) (w 0x341a69bc27501e2 0x142c4384d078c9e 0x34ee02283b29a73 0x27da69ec5930b11)) (q (w 0xa745e98d3f8c86 0x33425e9c0dd174a 0x1cbc1cc4d4180e2 0x6444f44d438e72) (w 0x351e08182ba9a8b 0xaaa2b9c5730555 0x6440e34d498322 0x352613a8d489a97))) (q (q (w 0x353609280c7024d 0x15fa567cacf0879 0x16e446a4b319662 0xadc5dd82b89a9f) (w 0x354634382b09777 0x49a6a9c0db19d1 0x3744c94d5581b6 0x355e1c3845a9327)) (q (w 0x1ae2679c6c719e5 0x2f3235cc2bf070e 0x3c46acc2af0c5a 0x3576234862e9ab7) (w 0x12626afc6850c5d 0x1344e74d6181e6 0x3f406a8122939f 0x359608181249ac7)))) (q (q (q (w 0x32601680c9001d 0x126a5d5c2811755 0x21ec1554d6796f2 0x3c45518bcc9ad3) (w 0x2e9e2378ba69ad7 0x12926b6c46f179d 0xa0415b4d6f91ee 0x35ce24a82b09ae3)) (q (w 0x35d60fa81fb0aa9 0x35de13b827914cd 0x2c060c88b011225 0xafa6bcc1650391) (w 0x27aa6bdc30f01ce 0xd124f5c39501ea 0x1bac3804d7d8296 0x360608182b49aff))) (q (q (w 0x7226c1c6370535 0xc3c5bf4d8580e2 0x2c046b98d6896ff 0x3002580c191062e) (w 0x123c3174c0180a2 0xed602883b4891f 0x19da6b9c5dd11a9 0x142c5ca4d878caa)) (q (w 0x362e18b8c149b13 0x271a6c6c6c30df1 0x16cc46a4d8f89c6 0x1e40924d918b6a) (w 0x36560ae856a9b27 0x60a6cbca6b0e01 0x142c4a44d998056 0x366e061862e9293))))) (q (q (q (q (w 0xa426cec0e910f9 0x178c3444d9f84ee 0x1ca41b74da18a1a 0x143c4904da38d8e) (w 0x369e13c8a829b4b 0x36a60b182430391 0x155a6d5c0eb0229 0x28ba6d6c16906d2)) (q (w 0x2caa517c193072a 0xc4c5454daf86b6 0x100c4f084969b63 0x36d6259853e9b67) (w 0x10f26dbc0710229 0x1c41e44db980d6 0x36f610b81c69b77 0x36fe380818f12a5))) (q (q (w 0x21ca6e0c24d067d 0x138c5394dc381e2 0xb9c33b4dc58a6e 0x17843804dc78cb2) (w 0x372e0f888d49b93 0x183a6e6c249067d 0x1c126e7c61503e6 0xd46ac4dd1847e)) (q (w 0x1bca6e9c0f1006e 0x134c03b4dd58dfa 0x16dc1f6860e9baf 0x101420483c29bb3) (w 0x37566ea819c9bb7 0x377618c83130e09 0x377e2ec89d11105 0xf7a6f0c0230915)))) (q (q (q (w 0x188c2bd4de38816 0x379e2ec89af1bcb 0x27aa6f4c0f512a5 0x87c2bd49eb8332) (w 0x36c0914deb842e 0x24cc0dd82909bdb 0x2cfa6f7c275067e 0x5740e84b3f80aa)) (q (w 0x37ce0fd86169be3 0x2fca6fac4b718bd 0x102c30a414d829a 0x1cb4648839917e7) (w 0x125c07580ef0d76 0x4526fbc46110e6 0x71a6fcc05901de 0x37ee1cc8037007a))) (q (q (w 0x1cb46fec4e90e21 0x37fe23084971bf6 0x1cb45df8dfb0935 0x2fca700c71107be) (w 0x118424b8dff0806 0x103c20286149bff 0x38062668e011c07 0x3772702c1471499)) (q (w 0x33d2703c34705e2 0x185430883ed0b6a 0x382618983190d0e 0x11f41f88e011bed) (w 0x6c0e44e0188c2 0x37ec6488bf29c17 0x125c01d86c70e66 0x3cc5f9c46110e6)))))) (q (q (q (q (q (w 0x3d43634e0d90e6 0x1b1c1ca849a9c1f 0xb1419f4e11977e 0x2caa709c27f0592) (w 0x143c57c436586ca 0x13443174b2b87be 0x33741c98b0e9c2b 0x11847088b0f87be)) (q (w 0x44c5df8b0e9c23 0x150c517813d09d2 0x118423e836907e2 0x385e20588b0961f) (w 0x1da70cc511092e 0x2c3c3e54e1b828e 0xf4422984c2961f 0x1a6c3e844c387a6))) (q (q (w 0xbc43e78ddd1c3b 0x4f43618345068e 0xe1c24d80eb01de 0x43c246847b0986) (w 0x1664230847d06ae 0x388609e81189c3f 0x387e70f8e2380aa 0x18bc10b8673067d)) (q (w 0x1b0c3798e13033e 0x724077854f0d76 0x11846d58115038e 0x85c0e14e2586d2) (w 0xbcc317854f0e0a 0xd1c70982c30ce6 0x3ac08886c3068a 0x16426183870936)))) (q (q (q (w 0x166470f8e2500aa 0xd5c087848d08f6 0x15bc230847d06d2 0x19cc70087cc8ce7) (w 0x11f41b4835f051a 0x130a339c56f08c2 0x43c24683871c46 0xd0416581369c03)) (q (w 0x1b4404e870505c2 0x3bc09e86c30d6e 0x11ec700849b01d6 0x11f41b483f106ae) (w 0x8e4121824b08c2 0x19cc12687cd0b32 0x2b6423e4673961e 0x19ce3dc867308c2))) (q (q (w 0x2a2a56cc0711719 0x2c3e6ee85111a56 0x1ce25c6c24d0f99 0x125c67d840309c2) (w 0x19da700c4610a6e 0x338c4904e138b7e 0xda46e98d430322 0x334426683f106be)) (q (w 0x11845e6840908fa 0x1ee470fc0f110e6 0x16a41e846738ce6 0xd942748e109c47) (w 0x3bc07585431b5a 0x286c4084e2590e6 0x1efc550869f10c6 0x38a6164827e9c4f))))) (q (q (q (q (w 0x2b346fb86a7103d 0x37de40c868f063e 0x37dc715c6ab0f8d 0x13c471386890cba) (w 0x1aec38b80e70ce6 0xd7c1b48cf30816 0x21cc07580ef08fa 0x37de23084971c4a)) (q (w 0x28c4437864f10c5 0x1efc5508e2d8f7a 0x102c6fb87cf1162 0x11f41af836919e6) (w 0x39c23084970ce6 0x389443980ef01d6 0x724108819e9bef 0x11547114e25838a))) (q (q (w 0x250c3c588190d4e 0x2c7c01580e29c5f 0x1aac4034e319626 0x38be23d8e2f1c62) (w 0x388a718c4fd1041 0x1e6442984550d5a 0x38bc71884fd1062 0x15403583870a62)) (q (w 0x3ac6d5849b0226 0x13341ab8e11017a 0x19cc2a5810f08fa 0x2b64517856f1bee) (w 0x11842a183651b5a 0x2b6602c811486cb 0xe626d5cbbf0d8e 0x36ac396849b000a)))) (q (q (q (w 0x38461ef8711177e 0x144424d80e71c4d 0x39c7164e238812 0x1024288849b1542) (w 0xda43df8e1108c2 0x11f426683f106be 0xf40e24e1188c2 0x37dc1b28e109c4f)) (q (w 0xd963dc8e1f0ce6 0x19ce0b881df04fd 0x1bb42688e250c5e 0x1c41c48bc10de6) (w 0x2ea435d86c30e76 0x3bc07580f1177e 0x1a226fbc3f1092e 0x2bea708c67d0ca6))) (q (q (w 0xe345d48e1f827a 0x38b470f8df69c5b 0x3ac2308497051a 0x19da6fbc3f101de) (w 0x37dc3df4e1f8cb2 0x37de439846108fa 0x5c40e381dd033d 0xcf2716ce2519ca)) (q (w 0x77c0ee81f50646 0x37da191cce502e2 0x13c4715433d86ca 0x38be27e87ce9bef) (w 0xf7a19ec33d1bee 0x2efc5d48559080a 0x1efa6fbc49501d6 0x37dc57d8e33827a))))))) (q (q (q (q (q (q (w 0x11f42668df907e2 0x38d619e846106ca 0x13f471bce2b0f9d 0x37dc57d85311c6a) (w 0x37e419e84cd06ca 0x38d6230847d07e2 0x102403880651255 0xfc471a849b022a)) (q (w 0xd94230847d099a 0x9340e3433d867a 0x19742bb868a86cb 0x1d563aa862e9c6b) (w 0x1b0c37986ed1c59 0x1a7c4084e398d76 0x33940e34e3b901e 0xef45d44ce5838a))) (q (q (w 0xef44954e3d802e 0x126c08a8409002e 0x390600b81189c7f 0x38fa19ec33d0f71) (w 0x11f41f88873099a 0x15dc1584e4388c2 0xa5a723c8871c8b 0x39263ae81670cea)) (q (w 0x192c4314e4b8f76 0xd12726c2bb0c9e 0x2be4703caf51c0e 0x394617682969c9f) (w 0x13a45e04e5382ce 0x15dc3474e558712 0x396609982969caf 0x13a411d8cdd1bfd)))) (q (q (q (w 0x7ec13b85c30e0a 0x1d740b38295052e 0x2efc3b3835f0f76 0x21cc07780eb0d86) (w 0x37fe230847d07e2 0x3ac6ff8e551751 0xfc443980ef092e 0x2f026ffc46108fa)) (q (w 0x139c7258ba90712 0x3ac23e83f11bfe 0x118424b887301de 0x395610f831e9bff) (w 0x389272dce590f75 0x102c46a4e5d8aee 0xe4c46a4e5f9162 0x11f400d8e5a9cc3))) (q (q (w 0xcf42308dff15f6 0x13346fc8df69bff 0x390c230847d07e2 0x396e11d8e029bef) (w 0x1c143b383df0b86 0x9dc6ba8dab0d86 0x153414a829704f2 0x37e43dd875d02ce)) (q (w 0x118423e83f1099a 0xcf46fb8e4b1bee 0x1b0c13f454d9bfe 0xcf619e87ba9b57) (w 0x103c37985791c49 0x72410888d50dfa 0x18ac13b81f1038a 0x72419e8295052e))))) (q (q (q (q (w 0x4541f8801b092a 0x19423e84cd19a2 0x11846ff854d0002 0x2fa437d8e5c867b) (w 0xf7a2a6c1c507be 0x3ac5df8ba90712 0x5ac14b4df781de 0x13446f14dff85d6)) (q (w 0x37746f1c68d0d1e 0x37fc5df8e4b8d86 0x3bc07583f106d2 0x21c410f8e5e9cbb) (w 0xcf43dc4e5f9162 0x44c01b8e1a867b 0x1b3c5df849b022a 0xcfc6d48ddc9c37))) (q (q (w 0x393c0a0813300ea 0xf7c39a86cf15ea 0xbcc7094e6395f2 0xae432787ca9c27) (w 0xc3c18b87bd0502 0x398c20583931a16 0xfc4073833d0f7e 0x21cc23084970076)) (q (w 0x13a43dd835f06d2 0x26fa731c46108fa 0x219a0ddcb0d0376 0x16643e54e658d4e) (w 0x1f3425f8453079a 0x1a743e84e678f82 0x398e73187cf1cd3 0x39ae0d880d3001d)))) (q (q (q (w 0x398e27e8e630f8d 0x28f425f8b89170d 0x2a025c3c1550d56 0x2a062b789a70bb2) (w 0x193c15d8a611cd5 0x2eca5c4c28115e2 0x91438283dd0636 0x38343618cf3159a)) (q (w 0x213c5c4880701e6 0x215435488511502 0x2e1c42983070d3e 0x118424b803b01ce) (w 0xd7c1b4854b10e6 0x1fcc35587fa9503 0x13f419e879d1502 0x118423e83f11cc6))) (q (q (w 0xe642b8862e9503 0x2e1e1ee84d119e2 0x393c716814100e9 0x1b3c5c3892b0726) (w 0x1c9c378872b0dde 0xdb406087210e52 0x125c01d83f11752 0x1b9c37a8e2c9c1b)) (q (w 0x38b2727c7030e72 0x1bbc37d86c701e6 0xe241de838d07be 0x18bc1538ce49cc7) (w 0x1b9c37d8e2c9cd7 0x18bc2a2c5450e76 0x383406083bd071a 0x125c01d88c516f2)))))) (q (q (q (q (q (w 0x2ea40798e0c9cdb 0x398c24b803b07e2 0xec1f88e6d09a2 0x118443987bf092e) (w 0x193c72b881c9c1b 0xa0415a82bb061e 0x2d1422d4e578312 0xaa40c8881d0b2a)) (q (w 0x206c4098e570ffe 0x125c1c380e70fd6 0x39825a2c18908c2 0x1c0437f819f170e) (w 0x1a3a5c3c6fd0de6 0x2e1c18b8b01175a 0x2be41218af50e62 0x7240e28211168a))) (q (q (w 0xc1b080170036 0x125c01d83f11c1a 0x24aa5a2c87308c2 0x2e1e1f8839309d2) (w 0x197c19181e1153d 0x1d4317824b0282 0xe64716873f07ba 0x1c9c0608461170e)) (q (w 0x1c5401d8ba901e6 0x1bbc390872b0de2 0xfc41b687290d9e 0x18bc2688e4e80eb) (w 0xc8e71c80c10a8a 0x1cec37684d11cd5 0x1b1c36183df0a8b 0xef41c6832301e6)))) (q (q (q (w 0x11843df80750712 0x3da03ac03b07e2 0x3da191c7390db6 0x389438ac6f90d8a) (w 0xec27483230726 0x18bc398873e8647 0x2a7e1ee84d10732 0x31da5c3c24d1ccd)) (q (w 0x215442788510b2a 0x6445c3884d1052 0x6243df824d0646 0x5c00d81c9038a) (w 0x21cc03a800306c2 0x125c1c383f106ae 0x387a03acb4508c2 0x6c0e2432385c6))) (q (q (w 0x38f41c681911752 0xd841c48920968b 0x11f427e8074970f 0xcf4540879d08c2) (w 0x1bbc2ba8ce480eb 0x30426887290c5e 0xfc45d4892b06da 0x1ab44324bad8076)) (q (w 0x1aa44284c778d56 0x10f263bcc7710a6 0x15360e4854d049e 0x33c4381874118ee) (w 0x2eb400d81c50aee 0xe34439803b07e2 0x1d0623084970726 0x1344317857119e1))))) (q (q (q (q (w 0x5c71e892b0182 0xfc41c683930e82 0x21cc23084970076 0x201c5c4884e89a3) (w 0x1eec3e786ab060e 0x134643980e709a2 0x2a7c6a1840b1a15 0x6c0e282a9054e)) (q (w 0x3cc5a28e3d1752 0x15123a0c3f10076 0xd845c386c70d86 0x3cc5a28e3d08c2) (w 0x13443a083f10076 0x13464398461092e 0x28c442a86ab10d1 0x31243f445459c76))) (q (q (w 0x1f3a2a2c5450ffa 0x1a7c42a47418d56 0x13f4268874110a6 0x11f419e879d00ea) (w 0x392a03aca8108c2 0x63446a44d18d8e 0x318c3804a818726 0xb1e163862e953f)) (q (w 0x24ac370800301ed 0x13b627083f109da 0x350a5a2c0171c15 0x13c403a4b898816) (w 0x379c51388fc80eb 0x318e0d8858c975b 0x23e263bc9b30571 0x54c3c148f98502)))) (q (q (q (w 0x382e3798e249a17 0x3836201840b0c1d 0x118424b803b16f1 0xbac14b4e3990e6) (w 0xcdc43d4e3b82be 0x6c14a82970392 0x38ec1f884d1002e 0x7c414b4e4b88fa)) (q (w 0x22443df4e4f82be 0x23d272bce3904f2 0x2ea443e8b870636 0x3cc459816702be) (w 0x21cc24b803b04ea 0x23d6230847d07e2 0x26bc7124e579cae 0x1a9c380881f0dea))) (q (q (w 0x189c13b81f10422 0xa5c0e481c51032 0x5c72588b3052a 0x11f472b800302ca) (w 0x21cc23084970076 0xf32725c33d00ea 0x395e25f84530b3e 0x23d6459816511e9)) (q (w 0x39861de838d1c49 0x21f2731c31b1519 0x392a733c27502be 0x59c7334e4b8d56) (w 0x392e72587c69ccf 0x1f3c27382e71cbd 0xfc424b82790526 0x2a0272fc46108fa)))))))) (q (q (q (q (q (q (q (w 0x1c0437a8e2509d2 0x9dc727c2111c9e 0x5c14a81c50392 0x21cc24b803b02ca) (w 0x39ae230847d07e2 0x9e414a815f1cbd 0x1d447a8e6b1c72 0x1a3247ac33d1c96)) (q (w 0x23d271cc65d0586 0x86c30948f589e2 0x31ca309c23b038e 0x31ce2c985ed0a8e) (w 0x59c5d484e9170d 0x2fca725c3f102ca 0x8ec27481c31502 0x35d433a85c30e02))) (q (q (w 0x1bcc7308ba90eba 0x1b1c4a986bb0ece 0x125c01d847d07e2 0x18ac14b887308c2) (w 0x7222e1c29504ee 0x170c00b81c51c9e 0xfc4725829504ee 0x118424b803b08fa)) (q (w 0x1cd439f45c390e6 0x392e1c4838d17e7 0xe2472587350ea9 0x393e39f862e8eab) (w 0x1c8439383930cbe 0xb943aa836d1256 0xa4c0b384fd09d2 0x170c0018279052a)))) (q (q (q (w 0x118424b847d07e2 0xafa2e1c8f500ea 0x8ec380465f8c96 0xfd42e248f5848a) (w 0x13e427387389cbf 0x171c2cf856c9cc3 0x39b61738d9e9cd7 0x207c40d8e571025)) (q (w 0x2ab272bc8190f4a 0x1cfc70a4aad8486 0x11f40b383f1170e 0xe3423082751166) (w 0x11f41f88ba89cdf 0x39ce0b288b29ce3 0x11842958e6f1ce1 0x3d40798e730d86))) (q (q (w 0x170c439849700ea 0xb1c149407588c2 0x392c5c382790eaa 0x38f46bc42c788c2) (w 0x2c4c40845c39752 0x21423aac8690ffa 0x2bd25d4c69d0d36 0xe3c1634d7984ee)) (q (w 0x392e57b87ce858f 0x5942e18d790529 0xb1c49580030002 0xa5431c8d94858f) (w 0x3dc16e82790cfa 0xdb22e1c357190e 0x170c0008033078e 0x126a2e1c3f1092a))))) (q (q (q (q (w 0x1b6c39285c3058e 0x14242978d290e6a 0x219c2e386a710aa 0xfc4725886910ba) (w 0xb1e230847d099a 0x170e1ac838f170d 0xb1e03a833d058d 0x7125c3c0371c4d)) (q (w 0x2e1c24d80390066 0xb1e72982c6970f 0xbb44488d79067d 0xfc46bcc7351bba) (w 0x143c288847d1c76 0xb1e23082c700ea 0x365635386a91031 0x142c3e78e278f9a))) (q (q (w 0xb1e03a82c71652 0x1d2c2978d790a29 0xfc454a87110c2e 0x380c23e84cd1c76) (w 0x9c6324d79849a 0xcfa632c56b004f 0x11846bc4e4b85d6 0x2152163c2c700ea)) (q (w 0x1efc34f8d798d56 0x208435288529ceb 0x1efa73bce7510d2 0x39ee6778e798d3e) (w 0x1d42468e770f9e 0x1741e34e77858e 0x39fe64f82929cfb 0x3a060af82f7052d)))) (q (q (q (w 0xb1c741ce2b0f7d 0x1f3c73b80750a16 0x31d413c86c6858f 0x11f43ae829506d2) (w 0x10246b34c7582ce 0xa5463a836904f2 0x2e1c0b3846108fa 0xcf423082c702ce)) (q (w 0x3cc06242c780ea 0x103c2bf873e818b 0x39bc1ef818b0c5e 0x1b1c7338c8d0e8a) (w 0x31400386c31ce2 0x323c73982e5025e 0xfc413a8293099a 0x22cc0af846108fa))) (q (q (w 0x316079849a800f 0xab40c886851269 0x1c03a412f855e 0x1e163852b058e) (w 0x34f2163c18d0afd 0x1a1632385470bda 0x1d161c7805d0789 0x15fa003c4fd000d)) (q (w 0xef471649358322 0x1b1c060849b13e6 0x38d424d43bd86da 0x1d2c36c80f70a2a) (w 0x1cd437c8e250e22 0x2fa412b4c75838a 0x126c1a080af0aee 0x13b42978531014a)))))) (q (q (q (q (q (w 0x77c0f082c518ea 0x38a40e281c91c4a 0xd8400b801904fe 0x1c841de80030036) (w 0xf7c37686f90e1a 0xfc426687350e06 0x389200cc46108fa 0x1b7400d80170dee)) (q (w 0x15e406080f716f2 0x64204840f0936 0x66230847d0c56 0x39f2052c6ed0ce5) (w 0x1cd41b68409080a 0x45c380a50e4e 0x13341f88019000a 0x1d419e846108fa))) (q (q (w 0xfc466f4005800e 0x2ea473288548033 0x101420787cf185e 0x1a9c3e640198032) (w 0x15dc6ee8a8a814b 0x71424d824315ea 0x5c07b8e250392 0x2be37c80030036)) (q (w 0x393a12bc0a50f8d 0x72213fc6810bb2 0x18441e08a9503f2 0x1cd4126827f185e) (w 0xef412b87ce877b 0x1c4436c80af1256 0xcf400c85110e6a 0xfc403a84cd000a)))) (q (q (q (w 0x1bb200cc46108fa 0x3394057c36d0e4e 0x126c0198039078e 0x95e0008409080a) (w 0x17467280390935 0x1cd449586ed071e 0x207a12bc00104ae 0x27409b43bd8d56)) (q (w 0x1a2c18f81df0586 0x53c0c680bf0c46 0x38b4672849b0af2 0x2fa41e083bb0872) (w 0x1b1c4958e2704fe 0x1cd438d86f90dda 0x145438186d10dca 0x95c1ef87110e96))) (q (q (w 0x118423e84cd07e2 0x15347158e56813b 0x5c07b849b070e 0x274001801b06c2) (w 0x1c443a186d906ae 0x11f426683f104ae 0x95c00c87cf08c2 0x1423e84cd07e2)) (q (w 0x118419e8075000e 0x15fc0c48544800b 0x1f3c0738e230f7e 0x103c288849b0f76) (w 0x95c00c80050812 0x118423e84cd07e2 0x3282002c00700ea 0x13c40024019849a))))) (q (q (q (q (w 0x2760998344800b 0x164c2b2414f983e 0x219c2a385c70777 0x15165d4885d10c6) (w 0x24d42a2824d1c05 0x151666f8409081e 0x2bd22a6c0f31531 0x724121824d161e)) (q (w 0x1dc4363801b002e 0x144412b873507be 0x151418b8b010a9a 0x357c2a6454586ae) (w 0xa9c24d467384fa 0xd8400b81c50732 0x19cc31786c70036 0x1b4628884610e7e))) (q (q (w 0x1b1c00d80170389 0x91471346d999c6 0x33d400d80170392 0x1b44339865d0d8e) (w 0x1b640c581910e7e 0x1cd438883df0e5a 0x39d4288846104ae 0x11f41f884cd0a8a)) (q (w 0x60a12bc7cf08c2 0x93430b45458b9e 0x1c12b80048ce7 0x13ec66f400580ea) (w 0x151c1dd4007899a 0x6e4337800484af 0x8ec30b400589e2 0x2afa1ddc60f0bd6)))) (q (q (q (w 0x1471746598cb2 0x1b4618a8704800b 0x1b9610d8217117d 0x34ba338c6711539) (w 0x31e466f470d942a 0x2a7631386769533 0x13c455fce370f7d 0x1a747324b0f89fa)) (q (w 0x1c202840f185e 0x13c45878e2f0f8e 0xcfa003c1b900ea 0x1d41268e09013a) (w 0x1f1c05281b9000a 0x38bc587800709e2 0x1e27887c6800b 0x1d60038e691c5d))) (q (q (w 0x1ee204ece690f8d 0x9d46474b87800a 0x2542d28c3c9753 0x5dc2e5856698eb) (w 0x172c2b64c8d8b42 0xf1a650c5a102ee 0x235c34c4ce58066 0x1ef246bc63d0506)) (q (w 0x2c2463d4d3d95e2 0x359e2a8816e9abf 0x3072704c6270521 0xbac3824c1d8b2e) (w 0x2545224e2385be 0x171c2b64a45897e 0x12fc63a4e278b42 0x1984325870c98eb))))))) (q (q (q (q (q (q (w 0x38a634e87ce8e1b 0x2dc2715c17b1839 0x12fc0914b7191e2 0x3fc4714e2d812a) (w 0x97413281ea91c7 0x393e63e881c9c6b 0x317e45d8c5f1025 0x2a272bc17b12bd)) (q (w 0xf3c0298443045e 0xda466e881c845f 0x204c23088a70b3a 0x370e6e1879c99bb) (w 0x213249dc8f11275 0x742732c7f318ce 0x11f2737c617046e 0x39de27484610b86))) (q (q (w 0x39f64278c7d1099 0x39c3df8aa111c1 0x28f463e886091c3 0x3a1e1768c869d0b) (w 0x20c2744c03b021e 0x3a144074c6198c2 0x3a2e1408c4a9d0b 0x3a3618a823f0689)) (q (w 0x1674625864112b9 0x3a46128877c9d1f 0x1ef2749c2170339 0x1aac3da4e959102) (w 0x201c58988529d2f 0x18bc2b8873e9d33 0x38e470f82c90ce2 0x7422b8c6550d12)))) (q (q (q (w 0x310a338c1a300fe 0x249c4af44bf897e 0x1cc473b83988e7f 0x86c01e819d0df2) (w 0x126c44382b10aee 0xd846984e7788c2 0x1aec1b3847c9a63 0x86c0ce86f30e22)) (q (w 0x35a432d840b0aee 0xc5c46280f30d1e 0x118424b803b000a 0x386a1b3c07510e6) (w 0x38fc002846106d2 0x23161af8e4286d3 0x11f41f8836907bd 0x118403a85110a1e))) (q (q (w 0x38fe0f7834686d3 0x1e7423e88c506d1 0x39021b4cb0f08c2 0xfc41ef8e1b027a) (w 0x1f22462c47d1a62 0x3bc4624e1b98ce 0x11841b4879d01d6 0x14442878b0f000a)) (q (w 0x1473b436980ea 0x1d418b854d0a22 0x39062f0868a918b 0x1ef2721c089001d) (w 0x38b270dc35f1c36 0x294c3e387c1121a 0x11f470d87bd1cef 0xda403a850b08c2))))) (q (q (q (q (w 0x188c4414e9b970e 0x249c11281d09d3b 0x395c03f88e3034e 0x1f3c3e4800f02f6) (w 0x75a74fc0d901a6 0x66a750c1ab0b2e 0x188c2bf88830632 0x202c1c68c7b0bb2)) (q (w 0x1fc713880d1d42 0x203c007817b0062 0xee41af8e9f12b6 0xd5c06c80d3000a) (w 0x171263dc46108fa 0xd0c515890305e2 0x8bc12887cb070e 0x342c3e6830f1d16))) (q (q (w 0x69c07f813902a6 0x2546218c7511c6 0x1f1c3e088bd001e 0x13f463d87bd045f) (w 0xfc439a86f90eca 0x34c06c847d06ae 0x142c58784611d36 0x2e1c03a85110a1e)) (q (w 0x34c423e476586d2 0x1d418b854d08c2 0x2132713c0f5161e 0x342a74dc82b1c5a) (w 0x3a7e3e68139149a 0x22f463a8095024a 0x11f41ab87c70f82 0xc5c46280e71c4e)))) (q (q (q (w 0x143c28883690eca 0x1d458784610a16 0x39944034765970e 0x118470d847c917b) (w 0x37f437948c5970e 0xfc469284fd18f6 0x231403a846108fa 0x2002462cb87161e)) (q (w 0x3a6c45e8c671c5a 0x201c716895a917b 0x39c45e854b1cee 0x340c6ba8342917b) (w 0x150c34785e5138e 0x1a0c0cd89be8687 0x23f41a146838632 0x3042a1862f0d06))) (q (q (w 0x13841f880f709da 0x100c36d86f51a86 0x32d409c85371c02 0xfc445e852d09c2) (w 0x14246847b08fa 0x125c01d80e715f2 0x2c3c3b2887308c2 0x23145c3810f00ea)) (q (w 0x1f2c1c987028687 0x1ef4745822f0ebe 0x39c03a84fd09d2 0xd5c4398461092e) (w 0x36423e84f107e2 0x2e1c462834301a6 0x8be58784610eca 0xd0e3d18e8b0f61)))))) (q (q (q (q (q (w 0x2efc6d5873b196d 0x3ac1b0835f0b86 0x2e1c1c6834311ca 0x125c01d80e715f2) (w 0x2c3c3b2887308c2 0x249a1a1c22f00ea 0x1e72276c30f11de 0x3882341c0171c42)) (q (w 0x2de436682f11bae 0x125c01d86bb09a2 0x8bc34144d188c2 0x21cc1a183f109a2) (w 0x1403a8b0f0eca 0x3ac3ce434391ca 0x1d9411788730686 0x1eec587876506ce))) (q (q (w 0x1a2c304833e845f 0xbbc33b82db1bba 0x34ac19f43438caa 0x184422043678d16) (w 0xcc0a08687078e 0x7dc24d8137067e 0x170c09481f903de 0x9e413b816f1a62)) (q (w 0x11841768891052e 0x1d0c285822f000a 0x1bbc38986e30e22 0x144428783f107be) (w 0x4a61af836100ea 0x1efa09bcc7d0f95 0x1f3c09481f78d56 0x2b2419f412989fa)))) (q (q (q (w 0x37fc6ee8cf50883 0x189c13b801b1256 0x1efc1768891052e 0x13f43e781290d56) (w 0x143c11783f10e6a 0x1f1c47280750a22 0x359a094c0750a16 0x19dc14b81f90036)) (q (w 0x178430844d185de 0x15c4268831e8b87 0x1c4439a86eb0e2e 0x195427c84e71cc2) (w 0x22c4205847d043e 0x144388461092e 0x1346094822f00ea 0x15c62308e89092d))) (q (q (w 0xee41c681f71d09 0x1aac62f4683870e 0x229a371c52d18c2 0xf4c40f881d134e) (w 0x22ec04a8a451d1e 0x1a0c37181551026 0x39c24b83870ae2 0x1d4002846110e6)) (q (w 0xd5c2688129045e 0x3a1a2b8c52d11ca 0xec1f884e91bee 0x118424b835f06c2) (w 0x1a0e117812910e6 0x46400d8339052d 0x39740758e3d1ce2 0x21ec01d83f108c2))))) (q (q (q (q (w 0x1a0c01d88911d0e 0x118424b822f00ea 0x250a341c12910e6 0xe3474286ab1c9e) (w 0x118424b83870772 0x46409d878a8dc7 0x337426180550126 0x11ec3d2881f1026)) (q (w 0x125c1c38357091a 0x125c01d874108c2 0x85c55e44c388c2 0x1bf438b831e8ecb) (w 0x2b340f9865d114f 0x383430a86890d1e 0x2eb46a184030816 0x1a0c37184e90986))) (q (q (w 0x21cc07384970076 0x4a403a800508c2 0x15c447283f109a2 0x13464808e8e8987) (w 0x1a2b8c16f0529 0x1f92261c7bd0986 0x3a1c23e46838d56 0x125c01d833d045e)) (q (w 0x130c094887308c2 0x1f5c27e8682867b 0xcf600284c3067a 0xa4c341c1f502dd) (w 0xcf427887de8dc7 0xf0a002c0050986 0xc746f1433d87da 0x7d436389530e02)))) (q (q (q (w 0x321c14a8e390036 0x21cc079847d07e2 0x9d40878129127a 0x8bc03a84611752) (w 0xda46e14075800a 0x1622002c00500ea 0x31dc5084075938a 0x38a094c28112e6)) (q (w 0x8be063800901fe 0x16221b4c1770d7d 0x17644e844618be2 0x27f435f81ea8987) (w 0x76c111892718de 0x2542d185f183ae 0x22466546bf82f6 0x15a4652856690e7))) (q (q (w 0x17c60bd85f09177 0x329245ecac90b85 0x23162b48567005a 0xa741518283118d) (w 0x23962db8d4e918f 0x33fa480c5d71575 0x101c308493d936a 0x21cc2f849438c2e)) (q (w 0x15b2439c45d0b42 0xf9a4d3c5c906e6 0xc642204a458742 0x2aee11f85c28883) (w 0x116a55ec05b0229 0xe344814b0f8bae 0x2e1e2fb83b296f3 0x15a25d4c01b11f5)))))))))) (q (q (q (q (q (w 0x270c0074c5f8c66 0x6de11181b698c3 0x31be27c84e711a9 0x29da2a7c54f08f9) (w 0x32ca63ac2af042e 0xf421a6c8cb069a 0x293a465c055070e 0xaea63dc1251a9a)) (q (w 0x1bd46944c8781f6 0x32d61ca8cda994b 0x1a32587c387161d 0x35fc0b74cb78c46) (w 0x1b4618886d099b7 0x26aa66ec015052d 0x3422681c0ef072a 0x5947334d2b8492))) (q (q (w 0x12640738bac9a63 0x359e0a48ad49a9f 0x38940e486f511e9 0x36ae16e82969aff) (w 0x1de26e1c5d90f99 0x80c0c14dd79d02 0x15942a285689bc7 0xde40c085688a8b)) (q (w 0x37f62fc85889bef 0x16326ffc2271395 0x26cc638407580ea 0x162e14081a90b16) (w 0x39c2700c623135d 0x3c43de4e0d84f2 0x22cc34188749c37 0x7ac4b08dfc8d07)))) (q (q (q (w 0xdcc4984dfd8c8e 0x1f5c35f87a49263 0x34163278d048d7f 0x2c3a1cfc5ef073d) (w 0xc4c4e34b0f8312 0x462710c68d0d12 0x388a713c06b028e 0x1cd46ee4e2d8d86)) (q (w 0x393e2168a949c7b 0xa4272ec3190ef1 0xfbc54a4e619a62 0x399e02c81169ccb) (w 0x258a73bc6870c29 0x10c41e14e8580ba 0x3a2611f8e229d0f 0x35ca747c5f91395))) (q (q (w 0x57c1484d738bb6 0x3a8602e81c69d37 0x2a9a751c3ad0b19 0x12cc4dc40298052) (w 0x2a9e1408a509373 0x2642599c64d1665 0xa0469649918962 0x35b62568d6c9a5b)) (q (w 0x358a4d3c59f134d 0x193c5904d638962 0xe7e2cc839e9643 0xc9257fc1f315fd) (w 0x192c69743258692 0x34be3288d6e8693 0x1c3246bc63711ad 0x65c4b5470d83ca))))) (q (q (q (w 0x238615288e092d7 0x23826b7c4051b65 0x1a449048e18cfe 0x18526d9c4311243) (w 0xc5c69b4e659cca 0x3a9e03681189d4b 0x18f415f4ea9828e 0x18e433e4eab8c62)) (q (w 0x3abe027893a9d5b 0x33ca758c08107a9 0x1842759c5df0bb2 0x325c2f34eb583f6) (w 0x3ade0c78d42992f 0x36ce1e18db30789 0x3ae6493817312bd 0xa524abc9570bd5))) (q (q (w 0x1541e84ebb82ca 0xc0c4e04ebd822e 0x38d40d081d89383 0x38d65788303124e) (w 0x3a2a463c927118d 0xce44b34ebf81ce 0x35a4587868e9d83 0x18cc32082b89d87)) (q (w 0x3b1e1d3800e9d8b 0x175c15f830f0d1d 0x39c2c6845b0c82 0x193c4978499070e) (w 0xec98a16 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(3,1835093),(9,270233571573178373),(12,76473781971612892796362784),(19,98967322140813),(20,13221855373),(36,13825794191),(58,628947897750361596845895303334),(76,900812294652559497),(77,1080987069898621072),(78,16979574880),(82,16980385904),(83,539804728798110070748749037703),(85,1013428127551529110),(87,10810242428942808555524),(89,8412530502476195242009),(98,391858252256043027),(100,108312298430598),(148,9372053975570247237780),(151,8275537585286510760625446454632470),(155,1031433178601300070),(166,436884902143926289),(167,571992890965155888),(172,563012082607079492),(219,1035927981732978822),(221,4058770141607484596265),(223,74357129229057801099329671),(229,8265100717857529208985),(230,9664471073),(231,77077544414117043620905126),(241,220455974060076),(251,16980385856),(259,8892402627796626940069),(268,30239925592079),(270,76473782309401006656847919),(277,328789163828887577),(279,954863736451145863),(299,1085497268072390852),(312,8855301951524280041616),(319,1000293939306824141793743487026),(325,9335160511064274591891),(346,104465886920854),(350,1148540514956067020),(355,495452588557590569),(364,1108009767241474203),(365,563017031214342189),(384,139101174472878),(388,9076870068535266418886),(400,4648867771589467684908),(401,68726725025851),(402,869299743725363377),(403,140200686117036),(406,69825297276990),(414,42336097189956),(417,14905541237437054328885),(420,9408965508355497320620),(422,9076667379610375495846),(424,110016824881920224040419396),(434,508942494772543496),(435,7423676388582859890083266424193084),(436,9335097462319832473769),(463,9076883578784056991945),(474,1035941177416278183),(477,906210194089666827543739220009),(478,1139542662220480576),(485,7859258841836291530886),(495,224306412503116),(497,9408852905719624155286),(498,139653010940118),(518,38387453479846891496267846),(520,968384434159108228),(521,572019280922140745),(543,35738289135648),(544,572024227247915055),(549,123709689569425),(550,123709689569481),(557,1071984270166769830),(558,1031423831812808851),(560,74357830281905344559308966),(566,14757823148216879308818),(583,4501446958981254275122),(593,999917878962077846),(596,968391031027835033),(607,8301940157310452310151),(609,572024780225306694),(616,8523301086195570884740),(617,292766964148019217),(630,76471531784143406464417855),(651,4649007398023202455628),(658,1080917243191697440),(659,118761551470739),(661,55529028624425),(674,626467786025566774630070681732),(678,47832917008403),(679,454917993894920229),(684,360328107062009881),(696,88255274419400942658322436),(697,4095641109555126394930),(709,9335092938926110187689),(711,463926291520200745),(737,572019282331172911),(760,9335097462316812542088),(777,4169450593401734242312),(812,563003834994483255),(815,9408695262138332397718),(820,1148555906575147156),(821,9076816018191838306482),(824,6494042136800291659911),(825,508966136890007593),(833,10773348929249242054660),(834,1148550411634647206),(859,213856219611140),(860,609126650398519927660924878935),(861,216055242866692),(862,1787951593732325385),(863,626466878298031264889001279512),(864,213858904293420),(865,222652312633348),(866,3318039),(867,224851335888900),(868,959366236768223379),(869,21762140573662811898560516),(871,3350793),(872,1819489987813892140),(873,572024229395554336),(874,106113677860960),(875,3186967),(876,123615875099843272185790470),(877,3252503),(879,9371635122109512581172),(880,3350807),(881,88255274419400942389862404),(882,69827377356839),(884,3219749),(885,3252517),(887,3350821),(888,3186983),(890,3252519),(891,3285287),(893,3350823),(894,216057927548972),(895,14646976032994075500562),(896,217707194990636),(897,213861052039244),(898,222105241501740),(899,224854020571180),(902,9408979010355669123247),(903,68726255132717),(904,216060075294796),(905,220458121805900),(906,10883822211064196644870),(910,3350847),(911,1040435979809554582),(913,972895727079120967),(914,3252549),(915,3318085),(917,3187015),(919,3252551),(920,3318087),(922,222657145061452),(923,218259904036963),(924,217709342736460),(925,224307217989731),(926,216060880781411),(927,1139511323186806948),(928,15101075580),(930,391853304319385607),(935,3318111),(936,569517707998579924663146971289),(938,76773910655343426886090804),(939,3187055),(940,572025876515348512),(941,6644211748),(942,59380406329385),(944,486444289657053225),(946,123617351082568498106777639),(948,8892371098750474723463),(951,959377234770149510),(954,1013427027636813958),(955,2213848004917117108228),(956,2213848004917117394950),(957,8892362091551219982469),(958,35737685065760),(959,8560329705973257527462),(962,756683907134595081),(971,1080943079768596521),(1077,463922444504809545),(1078,463924093772251215),(1079,1107989974220185750),(1080,69827377741886),(1081,9335137994713458876569),(1082,4026982453),(1083,9408812373322977894601),(1084,463922444504735766),(1085,69825297104947),(1086,21103522817663573781386730943262277636),(1087,1071984270166614182),(1088,47832447057945),(1089,572024230469492798),(1090,594282855571058041966338416809),(1091,572017629976780822),(1092,51682885394454),(1093,34088551882774),(1094,9408839395470833500310),(1095,7969952822025367494789),(1096,4362510386),(1097,5570568245),(1098,60480052568134),(1099,8006697660041149349940),(1100,972894631594729625),(1101,192970331111500),(1102,7969862718693315772512),(1103,977365238222061640),(1104,977365238222078024),(1105,7969682573058013659200),(1106,64987179143083960426365063),(1107,2361467000100808409132),(1108,8006751703236677795904),(1109,8707894651363880632489),(1110,74357498236005668642955430),(1111,8523368657784919367830),(1112,69827377872990),(1113,3691421732),(1114,572017632124526614),(1115,572017632124526662),(1116,972894631594926281),(1117,70126147164364328548991108),(1118,572024230469533743),(1119,69827377872958),(1120,572025879736918076),(1121,8006706667240404090934),(1122,70126147164364328548991125),(1123,1139510223205376148),(1124,135802303979668),(1125,8560226109437797523465),(1126,30240126607365),(1127,96113661366432238636785710),(1128,7379386762146062336052),(1129,8855126288044705611828),(1130,3320765255823988736044),(1131,77077913330979720920457388),(1132,968374537145360519),(1133,117110606307475),(1134,1107986125593690175),(1135,118211795656857),(1136,1148518522239320087),(1137,855784545856987271),(1138,37783101318059662709833774),(1139,55529901023268),(1140,105015844151461),(1141,571992890495336480),(1142,100617327526020),(1143,855784546259771542),(1144,140200551833772),(1145,8449622213886123122823),(1146,1783487578738401321),(1147,116010759012502),(1148,1148518522441482390),(1149,46733808074805),(1150,572019281996005438),(1151,1040442026653720711),(1152,131407545245776),(1153,572019281996062790),(1154,4685909891719199383574),(1155,968358042658717828),(1156,118207768879236),(1157,968374537145335958),(1158,100615582834820),(1159,9371635123209427206198),(1160,55529364168745),(1161,571992890495352870),(1162,8560320698775009566884),(1163,201766424133708),(1164,33854018585810625662386222),(1165,572008834085085206),(1166,572008834085085222),(1167,900803498021822473),(1168,222852783929084819268595425286),(1169,2140029502323630850052),(1170,76171182117838041390874820),(1171,139100905971886),(1172,32989040255012),(1173,30226466255621554296102916),(1174,4612194984565687156772),(1175,572010484829143110),(1176,9335097462319832735945),(1177,34088551882790),(1178,495452588557656105),(1179,9224412492627606724791),(1180,454892702644117542),(1181,1148518521837527190),(1182,279805279438555332391464910852),(1183,571992890495377446),(1184,9335160511064878760114),(1185,62129655373872),(1186,8855464076159572877366),(1187,140204578291884),(1188,4685909891719534927897),(1189,563017031214399533),(1190,97311141625888),(1191,38388007008284184792236081),(1192,508960090515308561),(1193,218254266122244),(1194,328801260268757017),(1195,38085258954455229361668140),(1196,10133700633),(1197,8412616117598292582454),(1198,8560329705973257527465),(1199,103366375415972),(1200,1040433780048076967),(1201,508960089106333704),(1202,4169401049959085973529),(1203,8254881845),(1204,508960089106333764),(1205,56628540219439),(1206,563009333827764284),(1207,106115557138606),(1208,4169419059958408093734),(1209,99517749108884),(1210,247715573369208839),(1211,314473646348514927369418973228),(1212,40134322102277),(1213,30240126844950),(1214,391851654179504150),(1215,8560320698775009263749),(1216,47833453846550),(1217,3726571094801937383449),(1218,1107989974219931699),(1219,109953914503193),(1220,9371909852130196578344),(1221,9224480046622218576019),(1222,8523260544995784310824),(1223,8389042226),(1224,999917329071923353),(1225,68009936571621333592703129),(1226,125352715100269),(1227,131947905556553),(1228,572024230469419055),(1229,118761551200325),(1230,130299712094256),(1231,1044961022799282285),(1232,972895731307806868),(1233,68723839205401),(1234,88515048620092),(1235,1085493418036633764),(1236,60480052420678),(1237,495452589698629654),(1238,508946894765105169),(1239,572024230469492830),(1240,139650863194285),(1241,106115691372716),(1242,62127776063527),(1243,74357239914028594649227462),(1244,1040455223679312073),(1245,972895730301067411),(1246,55528894382085),(1247,60480052568102),(1248,1139536062601142440),(1249,1107994922022486151),(1250,1144046262788087982),(1251,38387490413869084560539692),(1252,55312156700034667538595903),(1253,8781695141208258961583),(1254,1148518522240204950),(1255,972869339471618183),(1256,67627347927110),(1257,76473265985268412507922581),(1258,563017031214735420),(1259,9076838540034976899143),(1260,563012082606833700),(1261,1107986125593821207),(1262,972895723387936791),(1263,972865490711134341),(1264,572019281391935567),(1265,508946894630887441),(1266,9076843046387409543207),(1267,1040435979809603759),(1268,463926292795432998),(1269,56630687752199),(1270,1148524020133937318),(1271,9076811516241478590614),(1272,463922444504735782),(1273,463918595878494230),(1274,9076843046387410083975),(1275,7969952822025031950489),(1276,122604070346814),(1277,572025879736934494),(1278,124807187701924),(1279,124806717800596),(1280,959350843269857414),(1281,8302021240249378193558),(1282,8449626707038779580580),(1283,360328106927792145),(1284,508966136420106257),(1285,1040432131183132807),(1286,869299744128032949),(1287,495452589698654246),(1288,76775866208404963610247316),(1289,1031423832416747653),(1290,1108016912255041711),(1291,1107986125795221654),(1292,9335183005420965167254),(1293,1040435979809628310),(1294,109407715909714),(1295,70126220906302428157116551),(1296,9408852906269715611798),(1297,972894630118334617),(1298,100616455241791),(1299,100615380787239),(1300,117108257235078),(1301,572019282331623472),(1302,1148518522441531542),(1303,463926292795170823),(1304,1148524020133961878),(1305,7859218307238809895077),(1306,72846304040972138493051015),(1307,116558434312327),(1308,8855337958878606925848),(1309,1135007166018068534),(1310,9298185943824139460677),(1311,963869838073323654),(1312,125355601207437),(1313,4612194980715517452305),(1314,981896882443313287),(1315,250093509938992619872183500836),(1316,14647138180724011745284),(1317,8855473082259450224692),(1318,508942496181780497),(1319,824242854582960260),(1320,959366238378991749),(1321,824258248953725061),(1322,824251651749724292),(1323,7785350250756039655556),(1324,7969952806079227281540),(1325,454896551270432809),(1326,64380760554111020678324294),(1327,4612194980714644938793),(1328,103366241173637),(1329,508960089106317320),(1330,1080994217999302821),(1331,31131979875570177766735876),(1332,106115355779217),(1333,1787959290313760772),(1334,4685981958111746252841),(1335,16913170529),(1336,69825498669118),(1337,1837530776884428881),(1338,34155733477832071730741252),(1339,4648867771589669011500),(1340,508967237811044429),(1341,9261373529272213880982),(1342,118211795820692),(1343,2064481),(1344,2089311044680134223620899460161575),(1345,3173083187703512612868),(1346,9335178504565552709680),(1347,4648863265240792809516),(1348,463924642386993193),(1349,69826370846779),(1350,69825297104955),(1351,508942496047636512),(1352,1736801),(1353,16980123774),(1354,37480722248671019093557292),(1355,30238717452307),(1356,237713202851774116047855476780),(1357,34088551653395),(1358,68726724984883),(1359,30829748465705265861550086),(1360,106115690905654),(1361,45633893752854),(1362,105559626096665),(1363,959367338091946117),(1364,968378385771700374),(1365,454889953395154949),(1366,35737148137504),(1367,65289669037080275546341511),(1368,117110136283270),(1369,4422100146564705233573334823796868),(1370,1040449725718405270),(1371,69822679752751),(1372,247725470047715335),(1373,572019282331312175),(1374,40133852315655),(1375,8322285632),(1376,30224768984008543076139012),(1377,40134926139417),(1378,9408965508355497582782),(1379,508963389318750249),(1380,69827176046639),(1381,16980123760),(1382,69825296998447),(1383,29017540449518823783596048),(1384,2029367050631890780169),(1385,33853243727977340482420752),(1386,22542136057873),(1387,3579073717150962532396),(1388,22541666271239),(1389,37480832969667857997201452),(1390,37480832969667857997201457),(1391,108312969494662),(1392,167679415926828),(1393,33852284393686771224117264),(1394,1040453574143418569),(1395,33853944789827131569438764),(1396,15053047628335000698926),(1397,981902929958609095),(1398,178671847522308),(1399,25390246441303524050518020),(1400,103366375415956),(1401,9076798001594171465878),(1402,1819489987478298665),(1403,17114833008),(1404,69825297129531),(1405,22542136057861),(1406,1139542110049312935),(1407,37480832969660160073408558),(1408,4685936913316963606569),(1409,118209782145156),(1410,69826371149918),(1411,247725470584791078),(1412,56631425687559),(1413,56631627227183),(1414,59380540940324),(1415,1044962114592628775),(1416,463924644199129120),(1417,1139516820879220884),(1418,11953868506667541897220),(1419,105007051849766),(1420,59380540940356),(1421,571992890025566240),(1422,14610258205025279508553),(1423,1139516820879220900),(1424,8892375605650314944687),(1425,6778626084),(1426,787368252881775604444546121774),(1427,9408947493957323702462),(1428,69277554966592),(1429,123315119465542951681663035),(1430,7969961829224622252167),(1431,463901000940683272),(1432,67103352950408152362049574),(1433,1071983720276877513),(1434,56631627014151),(1435,118211795779732),(1436,70126220906306276918108296),(1437,72846304000439192561197192),(1438,463893304023654407),(1439,108311089848390),(1440,1824027674583752780),(1441,1783495277937418316),(1442,37936372719621),(1443,563012082606932016),(1444,77078245480477032680317118),(1445,436900845800595473),(1446,9076798001593969074199),(1447,486444291670548557),(1448,968391031363379333),(1449,562985690770808864),(1450,8523395679932774949014),(1451,609136625549358428175966994566),(1452,72846340893919642727358599),(1453,8560262142083443769477),(1454,7969952822025031950483),(1455,126452360945775),(1456,8523395679932774531204),(1457,1067478469435760772),(1458,12027664488512367419431),(1459,8560081976655523119113),(1460,463906499438460975),(1461,2089231806845254059076751080964100),(1462,56631426162767),(1463,999917878961823879),(1464,77078097622773475076047017),(1465,563017030878896181),(1466,1076486768202145926),(1467,33853944789819433645621292),(1468,4685981958111746515017),(1469,727939573918184966781059522583),(1470,571992890830938144),(1471,100616454529047),(1472,104465885880343),(1473,1035950524204638342),(1474,905307647540011140),(1475,77077839584549018143350918),(1476,33551455035462749084246022),(1477,122601385640006),(1478,131945757810729),(1479,4990042282926429514369593045598345),(1480,74356907723996135383269511),(1481,83019436843090),(1482,508960090515644448),(1483,7969961822626344386713),(1484,1035950523265114246),(1485,4990042280206309504225034221305990),(1486,609136020532996765652469596294),(1487,689131017068421254),(1488,508963389319012425),(1489,463918595744276548),(1490,972865490711117959),(1491,123709488275652),(1492,382838957232398341),(1493,68916630855267512113897604),(1494,6752183940748373975134),(1495,1139548160047677613),(1496,1067422938259316784),(1497,2576145822525718206518734099038252),(1498,8892375604550803300525),(1499,9076770979996407218326),(1500,68009936571616385723310228),(1501,74357424264358147099312296),(1502,572024230469419087),(1503,1842020078028251140),(1504,232759931426677612220204130308),(1505,118761551708229),(1506,125908511531209),(1507,1031443076219551945),(1508,1031448024021876937),(1509,7969961830873688367239),(1510,391858252256043033),(1511,118761551708293),(1512,6509764616),(1513,7969952809929397239961),(1514,6509764630),(1515,53330676228118),(1516,7859258834688257720454),(1517,1013427028241064089),(1518,9408884439714182586569),(1519,1013428127551529120),(1520,8781695141208057897161),(1521,4362526773),(1522,8523368657784919343254),(1523,70126147096801536703266948),(1524,307043285955912527111399260236),(1525,8449581680390569533588),(1526,8707908163812835532964),(1527,1139548160047816892),(1528,9076770979996205965462),(1529,3763586205431351590988),(1530,572025878461554743),(1531,9076798002144061571207),(1532,1080994217999245484),(1533,8302007728900203028615),(1534,68723839262773),(1535,9335137996365948010660),(1536,9076770979996205637767),(1537,4686035998007800373303),(1538,999917878961578119),(1539,118211795853513),(1540,508960090515251217),(1541,91813382119446),(1542,1130525566757953671),(1543,35738289143833),(1544,68723839320089),(1545,1031441426146336915),(1546,572025879736934462),(1547,1031443076219478164),(1548,1031441426146566297),(1549,35738154827793),(1550,1040457421158686884),(1551,571992890830938160),(1552,74357129233564152391417988),(1553,65289669010057028514816133),(1554,563017031214440493),(1555,571992890495352854),(1556,571992890495377430),(1557,508967235931873297),(1558,1135039063399170237),(1559,508967236401635369),(1560,562985691106394148),(1561,1040449724912705683),(1562,53330676531260),(1563,4990042282019735149658621567631494),(1564,9076798003793396162710),(1565,1062977070777917636),(1566,72846340934460285912645768),(1567,35738289086496),(1568,7969898751338826875015),(1569,7969898763983680381063),(1570,7932955736241568268438),(1571,13503584177088541343783),(1572,1148524020133838998),(1573,1040432131183288470),(1574,959366238378950809),(1575,972885831676248197),(1576,7969961814377993674887),(1577,292763115588943889),(1578,1144037465621381325),(1579,1013428677374115935),(1580,9335011874132817518745),(1581,100617461989524),(1582,463901001544704022),(1583,1112516666678870180),(1584,9076694401208206639236),(1585,74357498236005667501957255),(1586,71335072983970160288530573),(1587,1031424932129874068),(1588,423386197419933718),(1589,99516071190662),(1590,1144046262788145329),(1591,4612068867280560570412),(1592,1040435979809603750),(1593,1148550411634647238),(1594,311980235037594166445973274646),(1595,9076667379610442629270),(1596,38386715538020300621275180),(1597,7969817686545534091396),(1598,1040457421293019305),(1599,83569393803297),(1600,901253294632539205489865859109),(1601,423386197889835033),(1602,7859218291844841676948),(1603,9076622340864584392851),(1604,8302034750497363517593),(1605,8449626711987856973988),(1606,1085493419445690537),(1607,391858251249369095),(1608,12027736547755672788998),(1609,9408852905718818726041),(1610,4362280982),(1611,12064675088394053337134),(1612,65289927183388373549236359),(1613,116010624778388),(1614,1031442526463664276),(1615,139105000063037),(1616,1085493417432424617),(1617,9335178463332792803345),(1618,1328615222764298316),(1619,1004372544080191591),(1620,572025879535558743),(1621,1677860872),(1622,40878466961410820634091620507504132230),(1623,1031441426750709908),(1624,8560320698774741164228),(1625,1107989974488637606),(1626,31133160660864922755940356),(1627,69825632911422),(1628,4685909891720273322016),(1629,122609573044256),(1630,69822476669742844266422359),(1631,8523364151435908554902),(1632,123709488275604),(1633,65289115526652428863848584),(1634,47833453633555),(1635,463918595274121235),(1636,33539064520742),(1637,761192459464155268),(1638,495452590436966473),(1639,495452590638293065),(1640,47832447000584),(1641,9408979012556504359090),(1642,10846928735012546469897),(1643,423386199231766547),(1644,8560113501852780404871),(1645,30225285519868054475153412),(1646,32988905676805),(1647,4649011904371877331020),(1648,508962288800735305),(1649,47832447107091),(1650,360328107061862407),(1651,423386197419933721),(1652,8301994206003069091976),(1653,279804977871408416812245041188),(1654,139644487065687),(1655,139652338819167),(1656,69826371084375),(1657,30830486416546749686530052),(1658,38386900045993434027507756),(1659,4027015221),(1660,124808865546388),(1661,53332622811168),(1662,1080990362929848399),(1663,30829305680793252013326340),(1664,18611017558423014092934938014148599854),(1665,495452589698260999),(1666,8781695141205171814550),(1667,1071983720276615337),(1668,17531416839961858464342022),(1669,123705863905296),(1670,508967237542551600),(1671,14905261978522136944672),(1672,436896997912944708),(1673,495452587550883862),(1674,495452587550908438),(1675,572013781216305199),(1676,999917878961954963),(1677,55528894382121),(1678,905316443633033350),(1679,968389931113570457),(1680,572024230469533775),(1681,55531042127945),(1682,572004986935435337),(1683,74357498236005668642668679),(1684,1783478785128718412),(1685,2292073234949162710815533139550214),(1686,1031424932129742981),(1687,8191327264456335212694),(1688,314454301432251563378183651334),(1689,959377234703098004),(1690,117111478493317),(1691,391847256133115929),(1692,572025878663061566),(1693,963883583378350217),(1694,103366240927798),(1695,7969952814327443906713),(1696,391853303446970393),(1697,30830929165428868883472390),(1698,3800484190580187258921),(1699,9076766458802244731033),(1700,463904850171043881),(1701,463901001410486280),(1702,972865490711109768),(1703,55313042229327396019560530),(1704,4685972946511357853718),(1705,8301994206003068993669),(1706,7969952794534355206277),(1707,1071984270166507591),(1708,3210048751038498021398),(1709,391851654179504153),(1710,549493036447842323),(1711,88859848212345678522023959),(1712,423386199232012307),(1713,968391028141875336),(1714,7969961814378463568008),(1715,53329065615377),(1716,572008833883758630),(1717,391851654649405465),(1718,123709488275589),(1719,572019280922157135),(1720,1107989974220185766),(1721,34156250045217882449068076),(1722,55531914371117),(1723,31131795439656287464644612),(1724,1144053406526062688),(1725,9076622340864583655447),(1726,436884902143983641),(1727,279805278626961644643747430406),(1728,968378385771577497),(1729,135802303979684),(1730,328789163828871193),(1731,69827377856572),(1732,4685981954812271992864),(1733,4686036006804967137335),(1734,162179173105668),(1735,314474553005990655442641436716),(1736,34156176249234388490338350),(1737,7969714099905612619911),(1738,139104394936384),(1739,17531453733450004876681220),(1740,810742502202318997),(1741,549493033964593171),(1742,172880058922299996417120099891054009958404),(1743,32989308690468),(1744,572024229798355023),(1745,30226244885681618611650564),(1746,314465485176787228646323568644),(1747,25993897608793307228454916),(1748,454899299512557576),(1749,12684009508),(1750,454917444138770437),(1751,55531914502217),(1752,69826370871355),(1753,2292135137996457148764911801876486),(1754,8302034750498034753696),(1755,40134926082070),(1756,6815127335798129937043953392230409),(1757,360328106927792153),(1758,283753167957860360),(1759,143617668984422448746939432964),(1760,508942496182009897),(1761,131949919068263),(1762,15053106176229332729888),(1763,68726724976693),(1764,14610393325660497461292),(1765,27203708975711765798461486),(1766,508942496182009901),(1767,62129789599789),(1768,14905478154053231190060),(1769,391843405828792327),(1770,30829748429675369062522886),(1771,270245117787709446),(1772,68727060938829),(1773,52232104517700),(1774,1819524072808636460),(1775,572019281995808830),(1776,972894627433619589),(1777,851279296895164548),(1778,67627347927078),(1779,572019281996005414),(1780,14647106637931078631428),(1781,56631426015279),(1782,7969952790685863182469),(1783,2398355985748178935849),(1784,792726454290939941),(1785,508950742452011053),(1786,7933005268139679883414),(1787,8560320698774204096645),(1788,47831507476487),(1789,98531217785703672605704233),(1790,77077581330138582339649705),(1791,8560329707621518287023),(1792,572019281996046430),(1793,62128782958640),(1794,508942496181723153),(1795,14905541204448014311456),(1796,67623992074276),(1797,118478493701241618152095750),(1798,247613700556333182251805229060),(1799,15089828495700107870212),(1800,9335115454171709292638),(1801,563017030409134125),(1802,53882177339442),(1803,572025878461669447),(1804,572025877991931983),(1805,100061396803607),(1806,16980516990),(1807,68726724984891),(1808,314473646016437503046470606892),(1809,1819489987679658030),(1810,88859811120683203371794438),(1811,35736879570961),(1812,17114603644),(1813,1040457421158785193),(1814,19647295310230786880356356),(1815,2064469),(1816,138551350698048),(1817,12885172249),(1818,626470506219147708956918579336),(1819,12953026656),(1820,69825297096763),(1821,35737685041193),(1822,38386715538020300755558444),(1823,292766964148117536),(1824,572024230469156911),(1825,761192459464155270),(1826,4095641094161963606038),(1827,4685936904520669257750),(1828,68726255165481),(1829,292768064196706349),(1830,6752310062980900307046),(1831,2515298598248603998723620597235756),(1832,4362510372),(1833,55529699713065),(1834,11732629165626513375286),(1835,1031427681043259561),(1836,3557064737),(1837,508958989997170729),(1838,314456417347615325953523523590),(1839,1639378441399468076),(1840,2576014589999930154452790685089798),(1841,69825297080375),(1842,2515298598551167508531403343396908),(1843,184665178586136583),(1844,16980385918),(1845,9335137994714801275044),(1846,68723436593188),(1847,51083240936415667466109008),(1848,30226281806193013062418436),(1849,30240126869509),(1850,139096677417024),(1851,4685981953712290521136),(1852,17114832960),(1853,1139528359979245632),(1854,67707151633324070153257056),(1855,1139548160516333618),(1856,3557138473),(1857,16979329088),(1858,4169401049959085973511),(1859,508949093990056004),(1860,14905478154053432549425),(1861,1040432131384615062),(1862,508942495712141344),(1863,9408884439714383716527),(1864,508942495577800721),(1865,10847144917140509089798),(1866,100061396860953),(1867,1013416029232005144),(1868,67706967156864590407270454),(1869,270245118056177705),(1870,572019281996046398),(1871,8855450553817697361982),(1872,328789163828887559),(1873,74357498236005668105797767),(1874,4685864843627626668057),(1875,40134322102289),(1876,40136536694801),(1877,1130507972356915350),(1878,139104060465340),(1879,9408735794534576103559),(1880,70125667467947571359719559),(1881,314470926228392185669124931588),(1882,508967235126427693),(1883,2069028632356399463574783756935207),(1884,9334876759546322591913),(1885,29140413915141),(1886,574467049787519346382024679446),(1887,1040432131384614935),(1888,553978492522766369),(1889,70126220505419380433600567),(1890,124807321936022),(1891,1040442028197036164),(1892,574474000446755190729370951762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4a765c13d1101 0x9e414a4ecd85be 0x3b466ee83449d9f 0x3b42769c0eb0225) (w 0x133c24b4ed585d6 0x324639887351922 0x3aca76ace891da9 0xd40cf4ed788d2)) (q (w 0x3b6e0738a489db3 0x122a76ec69f1311 0xe044bf8edf8056 0x3b4657a8ed09dc3) (w 0xa5a771c0050f85 0xbb40e0c3470382 0x29d62338a749dcb 0x14dc2168cf3092e))) (q (q (w 0x33cc53a892e9dcf 0x29d62858537085a 0xefc5e08467125d 0x1eea679c0670852) (w 0x3b9608c87bf1dca 0xd04149830f1309 0x3b9677287b8930b 0x3b9e4a98d291dcd)) (q (w 0xf7c774ccb90a6d 0x139427a86c70a16 0x13d47734eeb9652 0x44c03280eb1dd6) (w 0x19bc5618df90232 0x1a22773c3350ade 0x38e4313887b1caa 0x5438d8297052a)))) (q (q (q (w 0xcc2168a751922 0x4640898cfb0a6e 0x1f8c3f38ed3172a 0x1a7c77387d31dba) (w 0x123477283350d52 0x38e46bf471b8ade 0x38e43bc4a75852e 0x397c30b861311ea)) (q (w 0x1adc4a9875f0a6a 0x3acc45a46138a16 0x184a648c50b093a 0x29d40af816502ce) (w 0x142c33780eb0222 0x1c40328ed68223 0x45424c849d116a 0x1f343e88cef0222))) (q (q (w 0x1aa434f8df90f76 0x1c6c2b7848d154a 0x6b40f541118f72 0x16bc3038e108c27) (w 0x446088879c8e37 0x215253ac2391635 0x3b4258dc6a70d36 0x38ec0e086c305be)) (q (w 0x1b0c76a4d7f9b2a 0x35fc3df81c10f9a 0x3bc0758065013a 0x3a241a2409d8232) (w 0x35fe6ee81c18682 0x1eec088809d0f71 0xc3c720409d8226 0x5947124e118ef2))))) (q (q (q (q (w 0x276719809c9cab 0x38ce2a385951229 0x3a262e6837b0ad5 0x185a088c1110f8d) (w 0x1e0a768c1f903de 0x3b5608c87b900d6 0x1e7404e86ab0221 0x44663681d4813b)) (q (w 0x2f0276bc22503d5 0x193c6564edd8852 0x10c43074cad8352 0x32546bd83409dcb) (w 0xa4c1398d7b827a 0x8dc5b34ee785da 0x37725b3c3470232 0x6a47734eeb8492))) (q (q (w 0x5f44bf4eed8c9e 0x3bb43dd4eef8a8e 0x116c43f86b89ddb 0xcb4344830f0bae) (w 0x193c2858ec90c4a 0x57420e81108d73 0x190443f829512ba 0x33d2088c1a904e6)) (q (w 0x39042ab855507e6 0x189c315828f10f6 0x27d468e8cac851f 0x193c32082890222) (w 0xa5413b828e8223 0x3bb43df428f852e 0x52c6c4495d813a 0xbc46e883449a3b)))) (q (q (q (w 0xafc6bd830f05c2 0x35ee64a80e7027a 0x362617082f10e09 0x37461a08eeb068d) (w 0x33c41ef85b31dc9 0xb9417b87049d93 0xa5c0b587769dcb 0x1b0c76485e11dca)) (q (w 0x3b2607780eb177e 0x5b44de836311cd 0x119c670873882db 0x142c20984991492) (w 0x21441478e7491cf 0xe1c67781ed1cfa 0xd5424d830f1366 0xa5416e862d1112))) (q (q (w 0xd340e8815d052e 0x45409c80550d3e 0xa3e19a848d0226 0x2a840b684131d91) (w 0xad43e687c10f92 0x193c2b7828f01ce 0x166c3dd86ab0352 0x452147c5970b3a)) (q (w 0x76402a811113b6 0x193c354869f069a 0x1ae43fe41118352 0x6a424681110fe6) (w 0x2574147869f0d56 0x774711409d813a 0x35f2088cd7f1ba2 0x2743de428f847a)))))) (q (q (q (q (q (w 0xa1c15f409d8f3a 0x1904638434d91e2 0xe1c2eb830f0b22 0x126424e88b5065a) (w 0x355c6b547f38c9e 0x302c07888870bae 0xb0c6ea495d81e2 0x21d410b8dd303ea)) (q (w 0x22cc69b82af19a2 0x22d24edc0f104ea 0x25246348aa1961e 0x22cc56889da961f) (w 0x33443dd80f104ea 0xa5a04ec09d0ade 0x2c3a568c2eb1c7e 0x1e72587c50b01e2))) (q (q (w 0xf424e409d813a 0x1162605c0f5055e 0x11661fb84150896 0xf9a6abc41507cd) (w 0xdec2c68589083a 0x1994331848912c2 0x165c2a386310c76 0x305e25c8c168ccb)) (q (w 0x341c1c385d7116d 0x1e5c3dc48b798fa 0x35fe1bd83e68f2f 0xd026e9c1a90d71) (w 0x166c6e94e3f8296 0x382e35d8e0a9cfb 0x399a764c72106dd 0x16746e94e6781de)))) (q (q (q (w 0xd041898af49ba7 0x87c4ce4eeb868e 0x3bb62338498933b 0x16ec6e44ef18a1e) (w 0x23d421886170c2a 0x11a46b048f58e72 0x14dc2728b1c9ac3 0x62c4994b1d99f6)) (q (w 0xc4456b4dc9863a 0x7bc28485050426 0xa445ca83470682 0x2b5e13a82ed028a) (w 0x397671d8e5d067d 0xa4c1398a4f1895 0x275e4eb84969897 0xcfc3e6824d0f71))) (q (q (w 0x3fc0d882bf061e 0x193c1498273001e 0xbb46258ef385da 0x312e04e80d501b6) (w 0x109c6bf841f0a7d 0x1141e485ad0b22 0x6c408f805513ea 0xd5c1dc864f01fe)) (q (w 0x49a77ac4bb0916 0xc3c1a081391c86 0x193c0d48c711722 0x54c3cb877c9c87) (w 0x8c09347978272 0x122c3cb8ef5001e 0x11cc1768e4308e2 0x121425d86430c7e))))) (q (q (q (q (w 0x312c04e87c70976 0x3c69a87c09deb 0x11cc7794ef781fe 0x8c3cb811e9de7) (w 0x27477b8e431de6 0x121423986430916 0x108c0294e4385da 0x227c6258e429de7)) (q (w 0x1f1c04e80051dea 0xeb47798590913f 0x227e44f81f69897 0x275e19689d70d1d) (w 0x227e3dd889f0f8d 0x39fa138c9b104e1 0x26c6346887b0ca6 0x2032721cbe30f79))) (q (q (w 0x3a446854e7f97c6 0x390a748c1390f9a 0x227e3dd81f7113e 0x358409782170e0d) (w 0x11a40798ce30a9a 0x7d413a852b1a62 0x2ae2097c8b310ea 0x9d40978ab981ea)) (q (w 0x1244361827e825f 0x38e4156854d031e 0x4bc18d8cc91516 0x9d4459852b02ca) (w 0x1a9c44f87c6825f 0x2ba63838ae8913f 0x1212779c9b30e3d 0x30ec5f54ef581aa)))) (q (q (q (w 0x30ee2e383750b3e 0x2f5277bc4710905 0x1e7477cc2a51c36 0x317613a8c5c9df7) (w 0xada77ec52b0f91 0x1f0277fc6350c86 0x27c2780c783086e 0xc1c3dd4f038322)) (q (w 0x3c1e25e88989e0b 0x24ba784c4710c89 0x8445714f0b8c5a 0x3c3e09f8ac29e1b) (w 0x3132788c0dd0539 0xa045d5848b005e 0x155a789c0dd0976 0x2b0a78ac16906c6))) (q (q (w 0x1bd43b64f17827a 0x190c52883848edb 0x12ec5ed80dd0916 0x3c6625e88b894a3) (w 0x356e0c8838d1ab5 0x17ec0d783ad0b21 0xeb606380e0835f 0x2b6a78dc5971bf9)) (q (w 0x296c586835b1aea 0x296e2a181670b1e 0x296a78ec31b0e09 0x333c31684670bc6) (w 0x3c0429b4a5b90d6 0xd8c034801c9e03 0x1ce44a9801d82d2 0x4c42728389071e))))))) (q (q (q (q (q (q (w 0x3622098ca5d09ea 0x36246874f1f841e 0xc5411c83449e43 0x1cd47034f219e42) (w 0x381e29b8cb909ca 0x3c8e57c814519f6 0xd1a21fc313087d 0x11cc5c24f259b12)) (q (w 0x3a08fc485023e 0x34d408f4ef59dea 0x4fc3ce411f897a 0x3ac625e8eb09e4f) (w 0x5341a38deb1b11 0x51439a8ad30496 0xfac1f78552829b 0xe62794c543029a))) (q (q (w 0x15dc10d840b192e 0x1a3c43d82ab125e 0x241418b80f5065a 0xbc426949058a16) (w 0x139465c8ad311aa 0x142c57c853719f6 0x358418d8e60992f 0x34c2730c2751572)) (q (w 0x39841488ab9151a 0x70a546c2751ac2 0x6ea55cc1c91db2 0x1faa0ddca2b0bb2) (w 0x50c3c04e619222 0x154c0b48b149db3 0x37ec49786290aaa 0x182c39c87250e5e)))) (q (q (q (w 0x14dc67d8b9509ca 0xf3a2aac1bb0a16 0x24422f8a1d943a 0x1cd2795cf19097a) (w 0xd1c6e8860b19e2 0x3cbe10f86109e5b 0x3a798ccf711a9 0x12f40a88f339886)) (q (w 0x1d5279acc131a6a 0x125a3aac8230dbe 0x18b444487790076 0x185c1498e81042a) (w 0x9ba29ac5350c1e 0x3cd43ce4f3783fe 0x3cd63de87c10f06 0x23f44d782cd063d))) (q (q (w 0x379c3b289ae859b 0x32f23b2c3df11fa 0x189c5de4cbd835a 0x13947408293152a) (w 0x14d628584f50a6a 0x3cac69a8ef71565 0x22a4559c0911826 0x2ef64098375000a)) (q (w 0x21aa5c9c45f1725 0x34fa795c9af0c4a 0x120a69fcf11097a 0x2b4a79cc375097a) (w 0x4bc5464f3b9ace 0x6c4638412f8a16 0x3cf60d783e6951b 0x2aca79fc1911bcd))))) (q (q (q (q (w 0x379a559c375097a 0x87c5434f418312 0xfbc7408a949e87 0x17645158cf10c2a) (w 0x6346788cea9e8b 0x339a675c5d90a86 0x124c45a4d519aa2 0x124e2ec89031a9e)) (q (w 0xc061a58cbd0601 0xd2e25e8d3518f5 0x1b4265ec4bd17a5 0x353e1a383410492) (w 0x35f2679ccf30231 0x325e64b8319159a 0x3d1e67d853719e6 0x181434d87e71312))) (q (q (w 0x36224c4c145091a 0x35f410ec2dd043a 0x4627a4c145068e 0x10cc54240138026) (w 0xd1c7a482dd0e6a 0x1aa43df4f4b828a 0x32e46798f3a9e9b 0x4fc2728cfb0a6e)) (q (w 0x2e9452c4cf38a16 0x49279dc7fd0dbe 0x54479d852b121e 0x1e6c25e8d350122) (w 0x27d405d490f9066 0x29a4520882d17b2 0x232453686410c86 0x200478889c10546)))) (q (q (q (w 0x1fb45898151060e 0x2ee2d688d10f1a 0x12f42428b93023d 0x1eec1838bd2823f) (w 0x288c3c349c1897a 0x12f44e0815106a6 0x1d7205dc0050176 0x2ec48882dd0e36)) (q (w 0x1a7c2138005121e 0x35479988088f0f 0x5444e0811f025e 0x20ac3c984bd1a6a) (w 0x2e5421d878710ba 0x14dc3dc869f0f9a 0x1f323c3c7bf1e9a 0x59c72c490f9e9a))) (q (q (w 0x1b7c6b081309383 0x1e45ab47558eaa 0x4743c4880b0c82 0xc1c62c8f111192) (w 0xe1c47380e70f76 0x4c452e80031ac2 0x4c65bc81430272 0x4c4473c0dd0f75)) (q (w 0x19bc1dc85ad0eaa 0x1f02098c69f000a 0x4e409888e7023e 0x1ee43c3890f1382) (w 0x32f208fc7bf1e9a 0x2ec3fe8833060e 0x109c21a87bf0d3e 0x3d343dc89c1023e)))))) (q (q (q (q (q (w 0x243c3c381430272 0x1a7c67740bb8f92 0x4c62468e7a823f 0x4723aac48d023d) (w 0x4c405d478780f2 0x2ca467987b28177 0x13945df8a729447 0x14dc0898119002e)) (q (w 0x1edc431813f0b1e 0x24441618a809483 0x240c6f388fd0b6a 0x1ec467d84e50376) (w 0x1945df49c19382 0x1394089811914e6 0x27045e9c13f0a6e 0xa3404e8a231482))) (q (q (w 0x91446a49c18cde 0x1a24308865d0476 0x139465c871b0aaa 0x15560028cfb0a6e) (w 0x302a38dcd611c1d 0x3584363871b1112 0x1fa424987f68e37 0x15541838881013a)) (q (w 0x27043e8879d027e 0x15563378a230d3e 0x2bec4e0cbbf0225 0x15545e987a49483) (w 0x15563e4866f1446 0x13d45e9ca4107bd 0x32e63db8c59827e 0x32e434f8c590f49)))) (q (q (q (w 0x142c284850518b3 0x22522aac5551973 0x155265ec5db0726 0x2ee3dc8f4d0176) (w 0x3ca46678c4713d1 0x1c6c09a801c8aab 0x284200ec1451a1e 0x2eac32780111db6)) (q (w 0x1ff419a801d1022 0xe9c758401d9ca6 0x12f469a859914b2 0x1554431801d1066) (w 0x1cd439c83df0ed6 0x109c2728cfb0e22 0x394c3fe81450a6e 0x20cc22f8f06803b))) (q (q (w 0x742018429092e 0x14dc72986df0ffa 0x2be4703401d828a 0x1434d801c826b) (w 0x1f343dc80bb1e46 0x19f44ce88d4803b 0xbc417083450cc2 0x93421686b305ba)) (q (w 0x139400e8605151e 0x14b40a28cfb0a6e 0x763dc80bb066a 0x1556246869b19dd) (w 0x643e6499d803a 0x1acc2978661028a 0x2ec19a852d133a 0xf7a00cc01d0f72))))) (q (q (q (q (w 0x2c541a8401d9382 0x12745df87290ece 0x742018429092e 0x1edc272801d95f6) (w 0x5147918cfb0a6e 0x19bc302869b19de 0x643dc8005091a 0x743d943518176)) (q (w 0x1cd410e401d99f6 0x9342168a8f068a 0x33ec29b84e5003a 0x760a280050cde) (w 0x126a10ecbd30f65 0x1645df86c708d2 0x26fc0b48dfb0f3a 0x85c10f81c3038e))) (q (q (w 0x34a41ef88d50e5e 0xbc41a285050a12 0xb74542843505c2 0x19840a2824d151e) (w 0x14142848145043a 0x1acc27a8661003a 0x2ec19a852d06a2 0x4d200cc0190f72)) (q (w 0x1f2200ec1450a16 0x142c77440198032 0x23f410b82cc8177 0x87c2f341359bce) (w 0x20450e421d8d12 0x1e6a166c00f08be 0x1e2a1a8c8331566 0x3cfc09a499d977a)))) (q (q (q (w 0x14dc21687130e32 0xb0418f49c189ca 0x2664187835514d2 0x350a160c625065a) (w 0x266624b84990076 0x4bc40083010581 0x1e343f6882d02a2 0x4be29b843b172a)) (q (w 0xc1c06e878717b1 0x3ce43c6812f02a2 0x182c6fd849d01ce 0x2664312845f0d12) (w 0x1c4438c872d1382 0x267434f83510e26 0x1f345ca843b085a 0x4be29b84e5084e))) (q (q (w 0x258c1e1806906dd 0x77454a42c1886a 0xb041c683bb0bd6 0x1c0c38887210ed6) (w 0x1aca180c43517d2 0x4bc29687551cf2 0xd462728c58825f 0x286c0e182a90f45)) (q (w 0x1ec4719809d02ba 0x12740738bd30f4e 0x1a24187860b1bf6 0x26643968625065a) (w 0x10b41a889c10e22 0x14dc51184e5086a 0x4bc65c812f0cde 0x4be00c87b91e9a)))))))) (q (q (q (q (q (q (q (w 0x4be097813119f5 0x297431682930dbd 0x4cc1808389092e 0x19bc21a84f509ca) (w 0x31e2098c54b000a 0x6c0e48e25048a 0xcb4363806914c6 0x1be41ef8f2b08d2)) (q (w 0x9145d943518e6a 0x6c36c81c90552 0xf7c38d806914c6 0xeee20983510932) (w 0x47229ac1330a69 0x298c02a853511ce 0xeec07b800306de 0xe3c1a8849901ce))) (q (q (w 0x1c4c39086dd0582 0x19bc27a84e50e06 0x104c0878139000a 0x15b42a385aa823b) (w 0xd5c2d7815d0ad6 0x1bc50386170392 0x4c2160c3b9049e 0x642a58acb023a)) (q (w 0x33bc34f87b9025e 0x4763df848d0d3e 0xe3422f8bc30789 0x3c9c097413190d6) (w 0x3b94149411d823a 0x27dc39a821f0f76 0x119c4f0832d0d12 0x13d4316862508be)))) (q (q (q (w 0x1d921a8c4bd06ea 0x176479f886d19e2 0x2f9c2ca87ca8777 0xdd469a8f391832) (w 0x2a4c3e083510776 0x4743dc890f09ea 0x476246811f0032 0x1efa08fc63f0ad5)) (q (w 0x2743e5411d823a 0x4bc08e8f2686a3 0x4be5ca8af6823b 0x18a41ddcd5f0939) (w 0x1f4229ac86b071a 0x47409787b9003a 0xc043e6412f89ea 0x14337869b0f72))) (q (q (w 0x142c27a80190a96 0x33bc09785050a12 0x3cba097c48d025e 0xb843838301952a) (w 0x29cc216834505e2 0x33ec29b824d151e 0x7434d88328db3 0x19bc67d86d9105e)) (q (w 0x4bc3e0476589ca 0x1e1e5c283ce825f 0x109c69a82cd1e71 0x304c25e83750a6e) (w 0x2b4411c8778859b 0x1fe401882ed0efa 0x304c69a8c19001e 0x57472886de92c7))))) (q (q (q (q (w 0xcd43598e6b1876 0x36224cec4bd06ea 0x1cd41a282f10602 0xc063dc824d151e) (w 0x14244ce8af709ea 0x139409782cd0a16 0x152c29680050cde 0x2f02097c11d0032)) (q (w 0x1f8c3d9842915f6 0x26243cf42cd905e 0x2bec76e87649313 0x1a6c4c4801d0f6e) (w 0x33ec29b84e5059a 0x218c588814c859b 0x159400e85410a8e 0x1a6c2e3859f1312))) (q (q (w 0xb341dc83750f9a 0x642a5853719f6 0x7608e84e5025e 0x3af20a6c50917a5) (w 0x532166c387092a 0x1a6c4c487b709ea 0x743e6850b09ca 0x325200ec11d025e)) (q (w 0x38fc1658013177e 0x8fc1248d8911aa 0x1e7c53987351e92 0x14dc21684f509ca) (w 0x4e272866f0db2 0x198400985090601 0x7430284f50d66 0x152c296866f09ca)))) (q (q (q (w 0x4bc08e83350032 0x66196886a8027 0x47200ec3751a65 0xf9a009c013028a) (w 0x4cc43a411d88e2 0x29ca0a6cb95025f 0x1f22165c53709ca 0x9d4165871b137a)) (q (w 0x4940738c908603 0x1f2404984bd137a 0xc0409c81cd0f82 0x358413a8c0b029a) (w 0x4c3548a930f9a 0x4c29681cb0f76 0x1b662ec8cf08603 0x1c6e3de8e7d0f95))) (q (q (w 0x1e4c6e984930f29 0x1d964a887890f1a 0x35340928047001d 0x1e3640088c31a6a) (w 0x154a1a5c34b1055 0x26f4344836b0c0e 0x266431686250c52 0x14dc27287030e42)) (q (w 0x1e341a5849319f6 0x9a404781510172 0x109c29287cd0eca 0x3da05ccee90a6e) (w 0x222436e84970076 0xa4c389862d04f2 0x3de27a813309ca 0x1f2a1a5c10f0826)))))) (q (q (q (q (q (w 0x1f043e48dd30926 0x2e43e6834b0f7a 0x1aa45498013000a 0x14b40e587bb0602) (w 0x5143df40b98026 0x179a1a5c0b90603 0x21ac692819d0eda 0x1a3c19680f50436)) (q (w 0x1efc18b891b1ad2 0x181405c80130372 0x24143df436b9c3a 0x181405c8e1d06d6) (w 0xe4234871486d7 0x27c4435853510f2 0x1bd46d087388dbb 0x21ac29a862508ce))) (q (q (w 0x387436e871a8e2b 0x1b7608780130372 0x84c680471b86d6 0x1394176877d0682) (w 0x3ba430287bf15f2 0x38d23b2ccfb0a6e 0x1fac04a85a501ba 0xeea3b6c8130ffe)) (q (w 0xf543fb83870a86 0x1fa404a85a51ba6 0x6e43fa87ed112e 0x83c6808f248777) (w 0x1bd41dd80dd118e 0x181427287390e6a 0x14dc2138cfb1dd2 0x143b2876d15f2)))) (q (q (q (w 0x4c05c836b0e36 0x353450043bb9c3a 0x1ffc04a8c851886 0x5143b2c8131152) (w 0xdac38d83bb0272 0xdae05c8013000a 0x2e43df43bb8a4a 0x353a3b6cbe30e37)) (q (w 0x37439a88c71e3e 0x1e363e687bb085a 0x1cd46a78e8d1b11 0x4c272878c8fd3) (w 0x1c6c3b68cfb0a6e 0x37c42ab471b86d6 0x208c478835704c6 0x150c0d388e30906))) (q (q (w 0x20740078a570926 0x1e2c09184d101aa 0x25469a843b121a 0x204c45487ff103e) (w 0x2e4c09144939036 0x134625e8095090a 0x3cc22abc90d0245 0xd04109876d8492)) (q (w 0x1f023c6c2ed0efa 0x10b43c688e709a2 0xeec24984e50f9a 0x1429b8cfb0e36) (w 0xd2c1b580b90026 0x26c418e8ee48173 0x1aa459487eb10ea 0x19bc2e388730e6a))))) (q (q (q (q (w 0x14dc2148b9519f6 0x4c5ca87cd09ca 0x2f8c3dd434b8172 0x2e541a587cd10e6) (w 0x1faa1a5c0b90026 0x4c43986a9025e 0xdae1a581450172 0x72c3dd814d0f99)) (q (w 0x1efc1b580130a5a 0x1b740a6c34b028a 0xda475788668697 0x165c45b8c7d195a) (w 0x1bec29a885f0a8e 0x10a4272880d07be 0x123429b8cfb172a 0x3da1b5c3b90372))) (q (q (w 0xa4c31684970712 0x72c3dd40f78266 0x124e009852d0777 0x1ffc3f580dd18cd) (w 0xdac0a280f70926 0x2e408780130696 0x168c1eb40f7829a 0xd2e07b87c0829b)) (q (w 0xdd425e80950299 0x14dc213834b029b 0x1eea1a5c0130172 0xd2c18081cb025e) (w 0x3cd20e5c0130a5a 0x50c0028765021e 0x72c1a581450272 0x2e600980b901ee)))) (q (q (q (w 0x20343fc88d318cd 0x36c79987bc81ef 0x12f404a8c851a9a 0x3cc6f441cb8272) (w 0x1efc3aa80b881e7 0xdae2aa80b88697 0xdac1a58ad70f99 0x1eec06e88c68927)) (q (w 0x14d66c48d4e89a3 0x134410784f50e6a 0x124c1b585558f9a 0x2e428485050696) (w 0x5c1b744938026 0x335236ec3c70786 0x17741e38daf194a 0xe3466789e90a86))) (q (q (w 0x5746cf471b886a 0x8fc12481d111aa 0x1d563be82ed046e 0x2c8c2d9815d1cdd) (w 0x1c6c3e581a90eaa 0x10d46518783011e 0x6e43de87c90f9a 0x4c34d85050a12)) (q (w 0x1984249834b0172 0x1344140870c8697 0xd2c268c7bd0f76 0x4c05c85030926) (w 0xd2e05c848d19de 0xfc436e87251a51 0xe3409b470d8786 0x1f3421a870d070e))))))) (q (q (q (q (q (q (w 0x4c00287bd0d36 0xd2c2a584930172 0x39e209bc0b919da 0x4de09b834b828a) (w 0x1b3435d84690189 0xf0c1e3801700e6 0x33b2039c38d13d6 0x24c2062c0b9026e)) (q (w 0x1cd46a741378c7e 0x1a6c3e682ed09ea 0x2e473c85050a12 0x1fa2249ce79028a) (w 0x1a6c2aa46cd89ea 0x2e428285090026 0x33bc1a584931cf2 0x30fa1a5c0b9091a))) (q (q (w 0x8fc3b64493861e 0x14243be82ed09ea 0x39e41b587cd0a0a 0x72c3e0436b8172) (w 0x72c1b584d08397 0x31405c85030026 0x123405c8cef0696 0x1e72062cefb0173)) (q (w 0xdd41e841cb8172 0x2dc4493434b8b46 0xdae32582810616 0x1c42268c8f118e1) (w 0x4d42ec871719e2 0x243c21687d1026b 0x39e4062853719f6 0x155405c83508aab)))) (q (q (q (w 0x1c3606287bc86a3 0x32d238dc89310d5 0x139408c8ad300be 0x1c6c08980eb0726) (w 0x1c6e0e5853719f6 0x38fc149871d119d 0xbb4165860b047e 0x125c38d85370efa)) (q (w 0xd443dd81cb1126 0xd4605c809d0f96 0x2efc00a875b1abd 0x1bd40898119092a) (w 0x14142848d2907be 0x31400981b909ea 0x1f2c3dd81cb06a2 0x72a05cc0b9013a))) (q (q (w 0x3ae451643519d2a 0x39c1a8864b142e 0x72c00980b90226 0x204438a8c9686a3) (w 0xd442aa8cfb018a 0x182e0e580130372 0x1c5616e84ed1c7d 0x186c30e8a5503b1)) (q (w 0x46433e80550d66 0x257c06b81731432 0x14b4553871515e2 0x194c7a5461b866a) (w 0x26bc47e8cf1066e 0x182c05d85d91e5a 0x44c073861b1022 0xd442aa853719f6))))) (q (q (q (q (w 0x2e40e580c50026 0x15562d189148177 0x257c0b989591399 0x33ba305c28106d6) (w 0x2ee24680bb06a2 0x13421a8c7f31045 0x257c40e898d02e6 0xa040dc836b0d3e)) (q (w 0x186e05d87ca89a3 0x6a42c580e706a1 0x314268861b1d16 0x31605c80130176) (w 0xd4642f89591d15 0x39c7458f4710c5 0xd461a8869b0226 0xd44302860b0d65))) (q (q (w 0x72c29680c5066a 0x4c05c870d0176 0x2ec3058cee8177 0x72c009848d0e1a) (w 0x4e0e5813f0172 0x304c1ba8ec707a5 0x2e677784bd012a 0x1ecc22e8ccb0be1)) (q (w 0xa0c44286448177 0x19843238dfd0606 0xf9c09b8f18818b 0x53477b83d3082a) (w 0x4de1ba84bd012a 0x72e31c8dab0cf9 0xa5c13c80ef1581 0xbb4149811315a2)))) (q (q (q (w 0x117666e811886a3 0x72a1a8c2ed06a2 0x5ec04e44d182ba 0x1f2a05cce330172) (w 0xe344aa458b9ab6 0x182e00987c68be3 0xc4c57a8ed30d85 0x186e09e8341068e)) (q (w 0x2db453386c71655 0x28bc4f48da906c6 0x2bb230ec3eb0a86 0x2bec08b836f01de) (w 0x15641f5861d027a 0xe340388cc70be2 0x1c36353860a8c3b 0x1a2a38acb790f91))) (q (q (w 0x39c3118189144a 0x1ffc4d58ccd0afe 0x204c2ec838d126a 0x39d43eb881d103e) (w 0x182c38680130d56 0xd1c12685e88e37 0x299c36182e10ee2 0x36a41b18b6d031a)) (q (w 0x150c5178ccf13d2 0x17c42ac87c9027a 0xe3430e8071198e 0x240c3f3461d800a) (w 0x2b6a38ec7e30fc2 0x143c3438add1c96 0x296c586835b19fa 0x219c0b3858f199e)))))) (q (q (q (q (q (w 0x346a1adc7f910b2 0x3c5458685b51aee 0x1ff44b8854302ce 0x19bc1ad871510ba) (w 0x1a7438d838d0e3a 0x36c21adc60b0e1a 0x59c65e8ceb0bb2 0x20ac419824d1272)) (q (w 0xd6c3ec882f0fda 0x182c34e871b0e1a 0x3c4c30e87b686b7 0xd6c42e8d451022) (w 0x1a741c6871d0e36 0x1eba30ec70d0c16 0x2a5478981f91b0a 0x30bc678880907de))) (q (q (w 0x17645bc84131456 0x1f34126861d1602 0x1c34337838d0e3a 0xd6c305869d0e36) (w 0x18766d88a8086b7 0x16cc481857b19e2 0x150c2ec81bb0b6a 0x1f64417882b1066)) (q (w 0x1a7438d870d06b6 0xfbc388435b8c16 0x9243798a2b0c2a 0xc6418b8d090336) (w 0x188c01c88830626 0x33344d5857f19e2 0x1f8c3f384130bb2 0x315c4354715871a)))) (q (q (q (w 0x1e6c314842702a6 0x1c766158ccd185e 0xd5c2b2863f0905 0x1d5633983c30b5e) (w 0x119c2348b091241 0x21ac43c81310c52 0x1e6c0a9853f0a06 0x1d5421384310872)) (q (w 0xe3425d871d0bb6 0x64c00d8da28263 0x156411581c90862 0xe3466380710be2) (w 0x1c760a9853e8be3 0x9342f881310f6d 0x4c62a5800510ce 0x14022f8c0db17cd))) (q (q (w 0x30bc1f787130e8e 0x104c2ec8a2b19e2 0x1c5409887cd049a 0x1a7400980050cde) (w 0xd1c05681c88263 0x1d0c0fd81f9087a 0xfbc6b78711152a 0x9346788a2b185e)) (q (w 0x20bc41980ad8bb2 0xd6c2a581310fb2 0x16ac009866f0d3a 0x1f2c38d860b0e1a) (w 0x1d0c702843c8263 0x16cc39a87111bba 0xd6e30886150b6a 0x18542888e0116d9))))) (q (q (q (q (w 0x37aa21ec5d91e8a 0xb2424747138c56 0x2a0409a865d1516 0x26fc67885b50b66) (w 0x17640dd890314da 0x4d665e85431cea 0x7e43a18db90391 0xfbc6b78a950e22)) (q (w 0x17646788a2b0c2a 0x2a2c1618e60891f 0x33c43ff8a811e26 0x16cc4818a6d137e) (w 0x206c2ec81bb0b6a 0xef43558e750f4a 0x394c3fc41bb8026 0x219c580880d1e26))) (q (q (w 0xef60dd88590f66 0x15477b844d07ad 0x59c2c781c906ae 0x16cc30e47158972) (w 0x240c4df8cf10b6a 0x1ff4525861d9456 0x33c4540471b849a 0x17644818313137e)) (q (w 0x19f416e833f0fa2 0x2c642d785b50b66 0x2f6c245863b06ae 0x93434e84b901ba) (w 0x1edc2ec861c8b6b 0x4c438a871b0b6a 0x934305869d0e1a 0x93421e45b58f72)))) (q (q (q (w 0xdc45228eb0887b 0x29642458471089a 0x10f43fa80dd17b6 0x16d43d7885d1a6a) (w 0x19bc0dd869d077a 0x4c430584b90f72 0x206a0ddc70d0b52 0x4c355881f026a)) (q (w 0x4d630587b90e1a 0xef61eb80450799 0x248a21ec70d0f99 0x3ac17082f11bd6) (w 0x4f464a8347068a 0x6ec5178aab0a86 0x1ee409a843d049a 0x6ec056885c8377))) (q (q (w 0x19bc09a869d087a 0x1ee409883b90026 0xcec43d40ad8c16 0x140c4b182931cba) (w 0x113417687970a7e 0x219c69a800f0062 0x11cc25c87b311a6 0x1de209acc171792)) (q (w 0xc419f82930e26 0x1edc69a800f05da 0x80c6cc41bb9c76 0x28ac2d7856b0cfa) (w 0x9341ba828d0376 0xcee36f87b68377 0x10f67448de30cf9 0xf3c1d083e70b9a))))))))) (q (q (q (q (q (q (q (q (w 0x30640078081089a 0x12e41ba8ef71a6a 0x2f24239863f0c76 0x1e845d889d28103) (w 0x9340dd833b0102 0x3bdc60b8005026a 0x18fc31d84b906ea 0x2060fb8bc908e6)) (q (w 0x1f34126848f0fa1 0x152c0fb869d0102 0x19bc3dc860b015a 0x4c41dc870d0026) (w 0x7dc30540818f96 0x1a04248862e815b 0x4c62a18ccf0032 0x4c209acaa313e5))) (q (q (w 0x4c64f48135054e 0x337a0ddc495110d 0x21e44f9846719c2 0x20cc65e89e90552) (w 0x1f02153c31710ce 0x123e3e687d116f2 0x39fc481849511f9 0xa943e883171852)) (q (w 0x2cfc09145a98d4e 0xe3409a848b01ce 0x12ec00288330676 0x240c0dd88fc8b6b) (w 0x4c441785d90377 0x4c600982a70b6a 0x1e6a153c3170fa1 0x264c09c8153149a)))) (q (q (q (w 0x6ea2dac8670ffa 0x264a0ddc7f91496 0xa9c2da81bb1d3e 0x1a9c34e85a90262) (w 0x4c630580ad0102 0x6ee31184950af1 0x4c63ce81310f91 0x123a153ce690c15)) (q (w 0x3a4425f448f8cfe 0x35406e800f0f76 0x123c04a8d350aae 0x123e3e484bb0f7a) (w 0x34246c882491455 0x32f44df8cf1072a 0xc6418985d91206 0xa9c247879c897f))) (q (q (w 0x2b404081310e1a 0x391c6b541318c16 0x335a247c0f1062e 0x12fc3e6455788d2) (w 0x34aa25fc48f0372 0x2a2c1ca835b1616 0x240c5bc8cf1137e 0x12fc3e685d9197a)) (q (w 0xd6e24781b90026 0x1f221a8c13d06a1 0x4c438682a706b6 0x4da098c081015a) (w 0xaa42bf41378b46 0xd74361435b9356 0x109c7118cf50786 0xe3400c85030a7e))))) (q (q (q (q (w 0x15344f5827516d2 0x23f21cac2eb062e 0x20bc2ec88830376 0x3a441498ecd072a) (w 0x6ee18b8c2904ea 0x342421382490c29 0x15fc28180390a7e 0x20342ec8f2b1356)) (q (w 0xe561c683190626 0x17644d58b810afd 0x6e41c683950f9a 0xe563e0830f0976) (w 0x117c4f980e70249 0xf0c02a83570906 0x140c29f8427078e 0x1f0425d838d0032))) (q (q (w 0x12ec0dd8e91072a 0x1a9c05682a7026e 0x6ee04081310c16 0x92438885bb1455) (w 0x66e0cd8d090de6 0x104c4d5857f0072 0xc4c2ec8cf1071a 0x6ec3ce43958632)) (q (w 0x12fe74e8ccc8377 0x1ff4242817b1935 0x12fa2a6c4bb0676 0xc5c3e684bf8bb2) (w 0x5ec64d8bda8b53 0x12fa2dac7ed11a2 0x16d42d480f7072a 0x4dc056869d0a9a)))) (q (q (q (w 0x1a9c0dd81b9000a 0x3de04081310c16 0x4de5e4863f0aa9 0x127207bc0f70f39) (w 0x3c46b589ab0d0e 0x4de0bd81368377 0x219a1cac7eb1026 0x9dc76644bf8d3a)) (q (w 0xf1c37b8cd48a9b 0x337c28a84310e9a 0x27cc31484670afa 0xf122aac38d10f2) (w 0x2aea1aec35d00ce 0x16a60ee823f1cca 0xd460dc854b06a1 0x4c22dac3190335))) (q (q (w 0x3dc056808106a2 0x1d2c1ae86ba86a3 0x119c207851519be 0x27ac5e689ab093a) (w 0xd76663838d01e2 0x26ac2ee85db0aa9 0x13b41a04555871a 0x4f470d8e5705ba)) (q (w 0x12fc3dd855501ce 0x1a9c0dc801306ba 0x5ec3dd435d8c16 0x1eec09b87c0897f) (w 0x66a09bc60b06ba 0x12542d48de715f2 0x66e2ec8cf10726 0x220c28883130b69)))))) (q (q (q (q (q (w 0x15fc2bc86231c02 0x340c6788c950336 0x4dc24787cd0bb2 0x152c0dc866f06a2) (w 0x204098860b0d4e 0x2063e580f7015a 0x3de4898b7b0559 0x227a098c31712b9)) (q (w 0x4e30580810026 0x14fa09bc319067d 0x116420d82dd134a 0xbc5ab83e70542) (w 0x37425d800906fa 0x11c431f86430c6a 0x66e18b85ad17b6 0x14fc2818ec3092d))) (q (q (w 0xb7418b83410272 0x2d8c1c2867d07ee 0x3c4c04082a70336 0x18ec25d80dd0916) (w 0x182c0098bdb08be 0x1ef438685ad015a 0x66e30580131e26 0xd4633e8a650541)) (q (w 0xd443ba8f3d124d 0x66c1b886a706a3 0x18ec321863f08e2 0x3745ed848b0c6a) (w 0x182c00980810976 0xd7603887c08337 0xb7409e8b8d068d 0x123e4bc86c288b3)))) (q (q (q (w 0x35ea276c13d151d 0x123c32782810362 0x325444080eb0faa 0x1f643f18031027a) (w 0xdc41a845559562 0x18ec321863f08e2 0x12e4242848b0c6a 0xdc634e881086a3)) (q (w 0x3ac3618d890c35 0x29d408c811300ca 0xa9c3dc813d1bf2 0x66e056819b0f3a) (w 0x1a742218c6d11fd 0x6ac041845b07aa 0x35c06f800f074e 0x167425c86a706a2))) (q (q (w 0x2e9416e89a486a3 0x190c1be800f053a 0x2f6c52885270916 0xc5c07b44438976) (w 0x182c221879c81ef 0xa9c18b819b0026 0x3743ce4443815a 0x110e009844308b7)) (q (w 0xdf40078b910f79 0x149c24586350c86 0x1e7425d8bdb14a2 0x110c0cd80130c16) (w 0x179a1bec01308b6 0x307c37e87730492 0x67416e86f30df6 0x9cc13d821b053a))))) (q (q (q (q (w 0xab44438511007a 0xc5c48d8d6b0562 0x2042b780f1054e 0x2b40cd81b90026) (w 0x193c6b842a786fa 0xc0c4b083710887 0xc3c60743718616 0xdc616e837108b7)) (q (w 0xdc434e8af11021 0x16d6075848e86e3 0x4f464a8dd101de 0x110a2ddc801101a) (w 0xc0c4b085bb08b6 0xdc469e82dd0616 0x4c3058081054e 0xdf4056870d0336))) (q (q (w 0x325475f8810854f 0x6a422143718d3a 0x32542da8d8888b7 0x16ec018813d0b6b) (w 0xc6422d8801001e 0x123c382445b861e 0xbc411f8e8b1002 0xd1407380ef01d6)) (q (w 0x4f464a843f0682 0xdc422d87cd087f 0xa9c06b80df1d96 0x182c040870d06fa) (w 0xd44056819b0026 0x182c04080130336 0x19f42b182a08337 0x3c0d78926854f)))) (q (q (q (w 0x11c41c08d7f054e 0x18d431d864308e6 0x12ec06e8bdb0916 0x3b2c3ce41af8a8e) (w 0x4c0d7879c86a3 0xdc6040819b0c16 0x1a9c3dc84590f39 0x182c0568013035e)) (q (w 0x7221bec0810336 0x1ee43ce8071171a 0xdf435382a302ba 0x182c0568013035e) (w 0x15520d7c0810336 0x6bc35383711e2e 0x20430580ad0026 0x6ac75141af8f82))) (q (q (w 0x11cc238800f1afe 0x151c242848b0c6a 0x12ec06e85971dde 0x21fc11381d481bb) (w 0x3c4b081eb13ea 0xdc631b82850506 0xd443d1813d16cd 0xda416e830312c2)) (q (w 0xd460bd85470b2e 0x3746338665054e 0x38ac1b8860b015a 0x3bbc1b4801302f6) (w 0x66c2a381af0b2e 0x193c32242a78102 0xdc42b3867906a2 0x151c2cb836902f6))))))) (q (q (q (q (q (q (w 0x1e0403d81d486a3 0xd0419f8141046e 0x12547438cf486e3 0x3dc0ce887b0562) (w 0xbc417086fd0de6 0xcec18b8abb06e2 0xa340dc80050176 0x15bc765803102f6)) (q (w 0x6ac71583570b2e 0xc642da8b668177 0x2034408813d087e 0xd4472b80bb0f46) (w 0x120400780310356 0x1a9c06282a701ae 0x16bc71583691dde 0x165c2a3817b0ace))) (q (q (w 0x182c0d7801301ba 0x2b605680810336 0x4f416e894d03a5 0x395c09888008177) (w 0x35c00781ab0176 0xe540628833054e 0x159c06e80ad0f4e 0xa340bd8e2b0d56)) (q (w 0x1a9c77783690026 0x151c30581af0b2e 0xf32056c0810336 0x35c007844d074e) (w 0x182c25c8bb91dee 0x2e42e780130302 0x38cc1ba85950aca 0x2040cd8547015a)))) (q (q (q (w 0x20657082548027 0xad2056c103197d 0x22c6f640b9876a 0x31606f8a128177) (w 0x37623784ad0941 0x34bc18785030d1d 0x11dc5c740f7856a 0x12ac073811482f7)) (q (w 0x6be2f783088337 0x36fa153cb5b001d 0x17c424143098316 0x18a424b433b8916) (w 0x18421a8cb6d080a 0x143e243718b62 0xe5617688fa86fb 0x10fe40a8013102d))) (q (q (w 0x116608b8b4d078d 0xcc03382751b4d 0x116e08981190526 0x314a2aac0130f85) (w 0xcc08c45b58282 0x179e0a387828b77 0x14415f45f18f7e 0x1fbc00287f08c17)) (q (w 0x155600285548c37 0xf9a30ec39d0941 0x1a2a332c41507f2 0x1872340c5d91bca) (w 0x164230ec51b0966 0x1f62309c5470c26 0x1aee08c8785123e 0x1e043d98a390581))))) (q (q (q (q (w 0x45236fc79f0f4e 0xf9a1aec0e706ba 0x18c453d46fb9406 0xbd417e8a768e1b) (w 0x129c26b85288e27 0x177c34744d78946 0xbec43a47158a1a 0x108621080a88e37)) (q (w 0x1aca3a1c2ed0ff5 0x1e0a3a3c67d0cc2 0x24609387c10122 0x1d3663980510d09) (w 0x12123aac2f91d35 0x138c1ef475b8c86 0xd401b857c8ecb 0x3423b6cb35022e))) (q (q (w 0x34623b8289020a 0x1dc640280051005 0x10fc3b9c005102d 0xb0621c82c08eeb) (w 0x171638387670b89 0x3caa3c0c43314f1 0x35cc30747858a16 0x1e5e063810a8f1b)) (q (w 0x1e86233850f10d5 0x1ebe0028013106d 0xcfa15ec5230579 0xfc419e47d585de) (w 0x1f5e44d8512867b 0xdc23ecc317110d 0x2e6425347e1849a 0x11bc32881031322)))) (q (q (q (w 0x5145be47e38962 0x1fbe2e6856a8fd3 0x23523f8c5e30fad 0xe442bf47f58812) (w 0x2dfc4d541998332 0x2c123fbc5d9182a 0x297a3fec57b0812 0x2b84129485985f6)) (q (w 0x221618d8a8a90e7 0x224e2bd8b650af1 0x307a44bc51d13dd 0x226e32a8317129e) (w 0x334a44fc0350229 0x10ac3eb48a98502 0x12b424348b78862 0xbe40b58e089187))) (q (q (w 0x2ac4244416b85b6 0x233e0fe8a04918f 0x2352468c5d91999 0x13ac17482fd117a) (w 0x6a42d648d389fe 0x2fda2d6c5910b0e 0x14645fb48e38a36 0x240e1408a1291ff)) (q (w 0x2416364847305b1 0x249248dc6671e11 0x177c45849219962 0xbf433b494d9c06) (w 0x27524a7c70711ca 0x16c432a8d2111a6 0x13ac27f88d491a7 0x3a4247853492a3)))))) (q (q (q (q (q (w 0xba417e89508a6b 0x6be1d481ae85fb 0x3b7a4b0c24d1a19 0x17242b2402f805e) (w 0x1f5612687d492c7 0x30c24b8c62713a9 0x1c4597497984ea 0x263603884589313)) (q (w 0xea44db49938a06 0x7cc1a349998c9a 0x16c4ba499d83f6 0x2696187888a92eb) (w 0xa5a4d8c5470efd 0x11cc5ae49b785f6 0x274e2048d429383 0xab2014c2050051))) (q (q (w 0xfac1b7420598ea 0x27ae17a8c1a93d3 0x30b24f8c5191871 0x7bc14b4307860e) (w 0x32c0074a0183e2 0x279424e4a038056 0x122a4f2c0f119ce 0x33fc6644a0586f6)) (q (w 0x286600480e0940f 0x1fde2bf81890fed 0xc2250ec3af1795 0x91430b4a2384f6) (w 0x129426c8644944b 0x6ba065c0c70196 0x172412b41af8c9a 0x19c02d895289b3)))) (q (q (q (w 0x12d425d861a945f 0x11bc25884a09473 0x31cc3a683b2948b 0x293618b868a9497) (w 0x562528c5cb04ad 0x186433e41598a86 0x186631f8be10c76 0x151c2ca822d0b19)) (q (w 0x17fc301864d0746 0x29561268d7c8bff 0xb3a52bc08b1709 0xf8462a42cf84f6) (w 0x6be2c981ae94b3 0xe6a10ec21d0d19 0xe6e1e183c9006e 0x2f92051c2090145))) (q (q (w 0x52c5be4209875e 0xa2408282ba94b7 0xe841a54a5f8ca2 0x36c6f04a658106) (w 0x28660068a1894cf 0x32624180c909bd 0x2c72534c1f10689 0xe0459b4a6d9686)) (q (w 0x29ee118860294f3 0xdde1bb8b031569 0x28b4069817f18b5 0x2c2c3b68922945b) (w 0x165c1b4476d8a86 0x10400743698a8e 0xada491c0c7003e 0x2a0632586990c7a))))) (q (q (q (q (w 0x3b5a1a8c40306a1 0x744201c2d103fe 0x119c2348db2950b 0x309431387549527) (w 0x2a9e46681189547 0x2d22559cc6507fd 0x318a560c3b30836 0x257a569c64f074e)) (q (w 0x151c0bf85670416 0x151c0bf88bb0b2a 0x272c11882be9177 0x2bc24e5c64f035a) (w 0x33c50d42d185a2 0x286a067c0cd05a2 0xb5416b8af1018e 0x151c32780cf0c8a))) (q (q (w 0x35c45d40cf8502 0x5fc2b3820b0542 0xa042a381ad03d6 0xaea168c0cf0016) (w 0x193c1688281018e 0x159c10582a09177 0x28540f5420b82fe 0x162445d820b15af)) (q (w 0x151c32780cf05a2 0x247c5e840cf8502 0xb463ee87ab1082 0x3a45dcee30f89) (w 0x15a401688c515a6 0xa042a3817f0416 0x258c1f3491f819e 0xb5c32284711afe)))) (q (q (q (w 0x16141d9804f057e 0x2c845da81eb0502 0x17bc32788bb0a8e 0x16160c0800e85af) (w 0x25fc00749638362 0x258e0d8896315b7 0x151c06782d70b1a 0x2b6a16bc64f1176)) (q (w 0x162256dc00f0302 0x22ec067854712c6 0x12042b449638c9e 0x23c4322817f0416) (w 0x272c15f89c50d2a 0x2b6c0d8877f009e 0x22ec06782810a8e 0x3a240c9630c9e))) (q (q (w 0x120416b8ad31bee 0xb5e067854712c6 0x12062a380cf15b5 0x1dfe32783af18c5) (w 0xf9c18185ef0ba9 0x2b7c1bf82a10ace 0xc0e2a3800f005a 0x19ac18185850ad1)) (q (w 0x161c0d6891f03d6 0x33c140864f0b1a 0x151c16b877f0902 0x118433c85d48607) (w 0x11d40f58645035a 0xdfc15083e70cd6 0x6042b48567118a 0xa04327891f001e)))))))) (q (q (q (q (q (q (w 0x151c3bf8481019e 0xb5c18183a90746 0x33c2c987cc819f 0xc0e23a894085af) (w 0x6041f3837f0fdd 0x161609e83448903 0x12042f7ca5f001d 0xa042a3864f0606)) (q (w 0xea41d780cf0b06 0x33c2c184428cf3 0x1b7c2f886ba8887 0x174447886b08be3) (w 0x110c33c80cf0b26 0x6041bf856a8d77 0x160c2a386bb0bde 0x8321bfc3af019e))) (q (q (w 0x25bc0bf85d10142 0x26cc1928a5f18c2 0x110c1bf82810652 0x28606785830c9e) (w 0x29840168c2d0ad5 0x297c63081811426 0x164c14085470c9e 0x19e405080cf0b06)) (q (w 0x270c08582ba805b 0x126a050c2810c9e 0x1ca43818bbf08ce 0x27a4218842b0e42) (w 0x25546c285590036 0x31c4b9410b849a 0x28463882bb1366 0x193c3d4810b102a)))) (q (q (q (w 0x83641a83870502 0x834696890d0575 0x193c2a587db104a 0x160c2cb85950502) (w 0x3182106c02d019e 0xc961408d2d190e 0x1eac40b8f17104d 0x209a1bfc0050fba)) (q (w 0x143ee87ab1b0a 0x1f7440b824d0887 0x19e62cb8595000a 0x836016837d0419) (w 0x1f743d58955104d 0x20ec00288468d77 0x33c2c9802d041a 0x236c5068c70805b))) (q (q (w 0x1f02050c2810142 0x152c3ce87b90216 0x11ec1c385970b2a 0x160c16b8325005a) (w 0x3742085c64f019e 0x86c2f581f5027a 0x1d5c377861102e2 0x1c8439487270b5e)) (q (w 0x6c21589e90ad6 0x8ac6c2855902ba 0x209c35d824d06ae 0x152c08587dd0f56) (w 0x165414685470ade 0xb423d83870b2e 0x33c2c1864f064a 0xc9405087bf05ae))))) (q (q (q (q (w 0xb432780cf0b06 0x241426e812c8143 0x3c085c1050d92 0x11bc558864514f2) (w 0x193c01680a1075e 0x1912016c2810a8e 0x151c140846f0216 0x1a4c53d40a18c9e)) (q (w 0x12ac2c88c45083e 0x42e32781070362 0x3a096c0df14f1 0x1914085812d0142) (w 0xa042a3864f08de 0x28601680cf0b26 0x25bc085ca150c25 0x193c578897305fe))) (q (q (w 0x7aa096c02d0502 0x25cc16a820d8216 0x35c016828111b6 0xb562a3864f1316) (w 0xb4140864f0419 0x9344d187ce841b 0x1efc3e6879d0026 0x165c2c987c50f72)) (q (w 0x20c2192c0a1019e 0x211a2c1c7e51e2e 0x322a1b2c7dd06ca 0x3fc19245eb82fe) (w 0x164430188f10cbe 0x164c140864f0362 0x7a41f0802d019e 0x151c1bd85eb041a)))) (q (q (q (w 0x34b4192420d825a 0xb54096820d001e 0x180c47882b6841b 0x6c4140864f03d2) (w 0x3c0d8859115ae 0xa04327820d01be 0xb5401680cf0b26 0x151c1bd85eb07c2)) (q (w 0xc964788a7a841b 0x26cc4b7817f12bd 0x1a5478483e687c3 0x208445f88230bee) (w 0x17ae18785d70eea 0x184e1f3891b14f5 0x4c12689a310d1 0x1aee42587e710ce))) (q (q (w 0x160e35d88bf0b05 0x16a437a819f06c9 0x209c42388f500e2 0x196c2c180130fba) (w 0x1aec45f8db10d16 0x17ac30984010bee 0xa94187823107c2 0x165c140856f0a96)) (q (w 0x175c018820d0b26 0x151c32781b10b22 0x33c2ca80a1005a 0xa0432781b1056e) (w 0x3fc50540a18f3a 0x28614080a1041b 0x28400780df1205 0x28541f040a185aa)))))) (q (q (q (q (q (w 0x6c42c88281151a 0x8c601685470c9e 0x193c50d8a1707c1 0x25bc182810a85ab) (w 0x31c0078a6105fe 0x193c096823105aa 0x282a085c02d0502 0xf8c336412d820e)) (q (w 0x191426482d909ba 0x8c623b89bb01a2 0x8c442489a30f55 0x93400282810c9e) (w 0x8c408287c48463 0x28b45084231800a 0x151c327823101f6 0x28401680cf0b2a))) (q (q (w 0x3a118c2d70216 0x8361408d2d041a 0x57400781070885 0x1654140829f1426) (w 0x33c2cb82d7049a 0x1ed216ac231041a 0x62411582d989fa 0xb7419f830f188a)) (q (w 0xbfe12682810542 0x312c2c88325057d 0x70c00780550312 0x5740c0817f0392) (w 0x164c14085470c9e 0xdfa192c02d019e 0x83416a832505fe 0x165c08585950462)))) (q (q (q (w 0x8c616b824d019e 0x8c406785950f81 0x25cc4e68a108463 0x8c43dc42d58502) (w 0x1f0a118c0cf0b2e 0x1f3a118c2310142 0xc3c308833f0cea 0x6242c882bf0bae)) (q (w 0x934140864f0456 0xbfe3e187c105b2 0x1f92192c0d30419 0x151c17f87db09fa) (w 0xb5c050802d0b2a 0x8c419280cf0b2e 0xb661ae82d885af 0xb644128db70f51))) (q (q (w 0xc9416b80e70f72 0x33c2cb85950462 0x42c3df42318142 0xc9450842318462) (w 0x1cfa16bc20d145a 0x249c14d42d9835a 0x120416c85910bf6 0xc0c083800f0302)) (q (w 0xb414085470c9e 0x143d542d98462 0x1f7217fc35d0f52 0xbfe17f87db000a) (w 0x165c2ca820d05b2 0xbfa106c0a1019e 0x1654106810501f6 0x83605080cf0b2e))))) (q (q (q (w 0x834085864f05ad 0x12ac29c84c885af 0xb5c45d84771376 0x165401680a1041a) (w 0xafa16cc64f019e 0x3c0d8859114f6 0x83445d83030902 0x33c2c9802d0142)) (q (w 0x193c2a382810462 0x9405a42ff85b2 0x9bc071801f0be2 0x19f42af85cf0542) (w 0x17ec2118419124e 0x12ac31d82d90502 0x22ec17f851b0c9e 0x42c118820d05ae))) (q (w 0xb42ca85930142 0x3a012c0cf0b2e 0x6b40d8892714c2 0x8c401680250b22) (w 0xb6432785470502 0x33c2c9810b0d66 0x4b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(3,1835093),(9,16980287575),(12,4685936917166730846270),(14,1031441426146336916),(18,1144041314314543285),(19,98967322140813),(20,13221798029),(22,1040457421360128181),(23,118761551339653),(36,13825794191),(57,255041945181172799619350069264),(58,628947897750361596845895303334),(64,33852062992223840661471248),(72,7969714099905477804048),(76,900812294652559497),(77,1080987069898621072),(78,1139537711398584407),(80,1040457422299652277),(81,112162870763652),(82,16980385904),(83,539804728798110070748749037703),(85,1013428127551529110),(86,8523364151435908800665),(87,10810242428942808555524),(89,8412530502476195242009),(92,69520835587228885514117270),(93,7969952817074343690373),(98,1031441424804364421),(100,619037123106325548285136380038),(101,609134811717862121814629720211),(103,1044962122512392373),(104,968374535534575763),(110,9076811516241478590662),(121,1787976884513071108),(123,65289927183391671882604654),(136,14905541230836763238432),(142,117112150016204),(143,1062975420302393508),(148,9372053975570247237780),(150,1040449723704950919),(151,3691421729),(152,70126220505415531740192793),(154,3800421132488084480022),(155,571992890830880815),(166,8449568166842304110745),(167,571992890965155888),(172,563012082741321796),(181,563012082606710829),(182,55530236583941),(189,4990042282926429514364092131991689),(204,495452588758982663),(205,74357129229057803178680328),(215,1085494519158989007),(219,1035927981732978822),(221,4685936913317299150873),(223,74357129229057801099329671),(224,14905478154053499658272),(229,1139540463330959396),(230,9664471073),(231,77077544414117043620905126),(241,220455974060076),(251,16980385856),(258,38083524775852071021019158),(259,8892402627796626940069),(260,8523368657784918950023),(261,70126147164347284642439316),(262,1040457420286369943),(268,30239925592079),(270,110621398517234025747955790),(277,328789163828887577),(279,954863736451145863),(280,1135034115059802293),(299,1085497268072390852),(312,9372026958920956649616),(319,1000293939306824141793743487026),(325,9335160511064274591891),(327,3578961118363446878225),(339,70125667467947571359662214),(346,104465886920854),(350,140202699579596),(352,72543998542330374161506321),(355,495452588557590569),(357,1837530776884461600),(358,4706034071859284243751928628248601),(359,4501284810151336271898),(360,67707742005695076124196950),(362,9076662876011016405140),(363,1040457420286369945),(364,1040457420286369939),(365,563017031214342189),(382,68724711727150),(384,12885696545),(385,9335160511064878801074),(387,8855504620655411175605),(388,17531453724441157293981700),(400,4648867771589467684908),(401,68726725025851),(403,140200686117036),(406,69825297276990),(413,574473397201542199400822276249),(414,5167980614),(417,14905541237437054328885),(420,9408965508355497320620),(421,69218862422772157221511304),(422,77078097640790622163222678),(424,56630687965263),(429,4058747614811174461495),(435,7423676388582859890083266424193084),(436,1139537714687090857),(437,9408978992213727289513),(440,563012083211083824),(443,8523364153085176357047),(446,1753173),(458,46733808115765),(461,98531217821736868141146180),(463,9076883578784056991945),(470,810731505945059460),(474,1035941177416278183),(477,8265100717856723771444),(478,8560262142083443753095),(485,7859258841836291530886),(495,224306412503116),(496,8449478085502700003502),(497,9408852905719624155286),(498,139653010940118),(513,12819341489),(518,38387453479846891496267846),(520,968384434159108228),(521,572019280922140745),(528,122607224619151),(542,42041906553475795282949013116196028548),(543,1139528366354497600),(544,572024227247915055),(549,123709689569425),(550,123709689569481),(556,4990022472863264430258459691393032),(557,3173168776439746789401),(558,270245116848054277),(560,74357830281905344559308966),(566,14757823148216879308818),(576,76473007717344430653874309),(583,14942191480071398768646),(585,105007722962976),(593,999917878962077846),(596,968391031027835033),(607,125905424130100),(609,572024780225306694),(616,1139540463331876917),(617,292766964148019217),(619,628947897159993720095716720790),(620,1085494519158907076),(630,508942496047636505),(651,4649007398023202455628),(658,1080917243191697440),(659,118761551470739),(661,55529028624425),(666,2292093044105448341195183530106886),(674,626467786025566774630070681732),(678,4362559541),(679,454917993894920229),(682,2072663),(683,51682885181459),(684,360328107062009881),(696,88255274419400942658322436),(697,4095641109555126394930),(706,35738289045529),(709,8485894127209840713753),(711,463926291520200745),(726,4990067045656777596600438381658295),(730,35737685008401),(733,17593863954439),(737,572019282331172911),(738,37480722248663321169739820),(755,79169199546393),(759,968374536339767428),(767,76775645059170552631640265),(773,74356280566225577106915463),(780,626470506219363900433549041852),(781,117661972725812),(782,9076811512392852299977),(812,563003834994483255),(815,9408695262138332397718),(818,130306759336135),(820,1148555906575147156),(821,9076816018191838306482),(824,6494042136800291659911),(825,508966136890007593),(828,4726373435167888298642479807897636),(832,572019281995743270),(833,10773348929249242054660),(834,1148550411634647206),(859,213856219611140),(860,70126220757660545743331415),(862,1787951593732325385),(863,626466878298031264889001279512),(864,213858904293420),(865,222652312633348),(866,3318039),(867,224851335888900),(869,21762140573662811898560516),(870,34155733477830425617817632),(871,3350793),(872,1819489987813892140),(873,572024229395554336),(874,106113677860960),(875,3186967),(876,572019281995980887),(877,3252503),(878,97926681115946059326627910),(880,3350807),(881,88255274419400942389862404),(882,69827377356839),(884,3219749),(885,3252517),(887,3350821),(888,3186983),(890,3252519),(891,3285287),(893,68010047315149916877668502),(894,216057927548972),(895,14646976032994075500562),(896,217707194990636),(897,213861052039244),(898,222105241501740),(899,224854020571180),(902,1130522268155822230),(903,68726255132717),(904,216060075294796),(905,567522276753776686),(906,572019281593229374),(909,8389058613),(910,8302034751047790174353),(911,1040435979809554582),(913,972895727079120967),(914,3252549),(915,3318085),(917,3187015),(919,3252551),(920,3318087),(922,222657145061452),(923,218259904036963),(924,217709342736460),(925,224307217989731),(926,216060880781411),(928,15101075580),(929,1135006070465896509),(930,391853304319385607),(931,9335133494965008072892),(934,1148550411634647175),(935,3318111),(936,569517707998579924663146971289),(938,562979093835259945),(940,572025876515348512),(941,118761551454356),(942,59380406329385),(944,486444289657053225),(946,1837537373954097228),(948,8892371098750474723463),(950,2089338270595290063989420543066116),(951,959377234770149510),(952,117661972742198),(953,117660629770304),(955,2213848004917117108228),(956,2213848004917117394950),(957,8892362091551219982469),(958,35737685065760),(959,8560329705974398378119),(960,508967237811183693),(962,4685981958111478079561),(963,534852968530387177593373868164),(966,279807093676060184251115978796),(971,963853893275656326),(976,572013783632502857),(983,139103254085719),(1002,4612194960923569856553),(1003,3542202753600629358668),(1004,572017630178107414),(1008,4612194985665198825513),(1009,69521167687169556727668870),(1012,572010483352567863),(1016,314470321470442572765213671500),(1017,69822218338743175975985174),(1018,28715308972093318854197292),(1019,453124442385416930754709610566),(1022,4685968447311387877414),(1068,563012082606710825),(1077,463922444504809545),(1078,463924093772251215),(1079,1107989974220185750),(1080,69827377741886),(1081,19344953156848290564997136),(1082,4026982453),(1083,9408812373322977894601),(1084,463922444504735766),(1085,69825297104947),(1086,21103522817663573781386730943262277636),(1087,1071984270166614182),(1088,47832447057945),(1089,572024230469492798),(1090,69826370822199),(1091,572017629976780822),(1092,51682885394454),(1093,34088551882774),(1094,9408839395470833500310),(1095,7969952822025367494789),(1096,4362510386),(1097,98531513046213137300832328),(1098,60480052568134),(1099,9408947486809692741782),(1100,972894631594729625),(1101,4686036006802416959543),(1102,7969862718693315772512),(1103,21442154643463),(1104,977365238222078024),(1105,7969682573058013659200),(1106,64987179143083960426365063),(1107,2361467000100808409132),(1108,9408979012556504359093),(1109,8707894651363880632489),(1110,74357498236005668642955430),(1111,8523368657784919367830),(1112,69827377872990),(1113,3691421732),(1114,572017632124526614),(1115,34155696606866874814832713),(1116,972894631594926281),(1117,1753300),(1118,572024230469533743),(1119,69827377872958),(1120,572025879736918076),(1121,8302003224201265709204),(1122,70126147164364328548991125),(1123,959382182505652358),(1124,135802303979668),(1125,8560226109437797523465),(1126,30240126607365),(1127,1031448572636569773),(1128,4685981958111545188425),(1129,69827377897573),(1130,3320765255823988736044),(1131,77077913330979720920457388),(1132,968374537145360519),(1133,117110606307475),(1134,1107986125593690175),(1135,118211795656857),(1136,1148518522239320087),(1137,74357239914028594649227399),(1138,37783101318059662709833774),(1139,117108257234996),(1140,105015844151461),(1141,571992890495336480),(1142,100617327526020),(1143,855784546259771542),(1144,140200551833772),(1145,8449622213886123122823),(1146,980486898678163469707078221865),(1147,116010759012502),(1148,1148518522441482390),(1149,46733808074805),(1150,572019281996005438),(1151,74357239927539943622721671),(1152,131407545245776),(1155,968358042658717828),(1156,118207768879236),(1157,968374537145335958),(1158,100615582834820),(1159,16979460160),(1160,55529364168745),(1161,571992890495352870),(1162,8560320698775009566884),(1163,201766424133708),(1164,33854018585810625662386222),(1166,572008834085085222),(1168,76171182117838041390915780),(1169,10134659209),(1170,76171182117838041390874820),(1171,139100905971886),(1172,32989040255012),(1173,30226466255621554296102916),(1174,4612194984565687156772),(1175,572010484829143110),(1176,9335097462319832735945),(1177,34088551882790),(1178,495452588557656105),(1179,9224412492627606724791),(1180,454892702644117542),(1181,1148518521837527190),(1182,279805279438555332391464910852),(1183,571992890495377446),(1185,62129655373872),(1186,8855464076159572877366),(1187,140204578291884),(1188,4685909891719534927897),(1189,563017031214399533),(1190,572025879736737840),(1191,1012672735568818532255474860078),(1192,562992838267486252),(1193,218254266122244),(1194,328801260268757017),(1195,38085258954455229361668140),(1196,10133700633),(1197,8412616117598292582454),(1198,70126220505415531538866201),(1199,103366375415972),(1200,4169459609948582846505),(1202,4169401049959085973529),(1203,8254881845),(1204,508960089106333764),(1205,56628540219439),(1206,563009333827764284),(1207,106115557138606),(1208,563012082606768179),(1210,328793011515498503),(1211,314473646348514927369418973228),(1212,562985691240636452),(1213,30240126844950),(1214,391851654179504150),(1215,8560320698775009263749),(1216,47833453846550),(1217,3726571094801937383449),(1218,74355690090206354200764448),(1219,109953914503193),(1220,3800358072196287201305),(1221,9224480046622218576019),(1222,4990022472863264430258460295430169),(1223,8389042226),(1224,999917329071923353),(1225,4990005140187314409279372042436633),(1226,125352715100269),(1227,131947905556553),(1228,8523409190731657134287),(1229,118761551200325),(1230,59927746158624),(1231,1044961022799282285),(1232,972895731307806868),(1233,68723839205401),(1234,105007051874326),(1235,1085493418036633764),(1236,60480052420678),(1237,495452589698629654),(1238,508946894765105169),(1239,572024230469492830),(1240,8560329707622524969126),(1241,106115691372716),(1242,62127776063527),(1243,8389042212),(1244,1040455223679312073),(1245,972895730301067411),(1246,55528894382085),(1247,60480052568102),(1248,972894630655205523),(1249,1107994922022486151),(1250,1144046262788087982),(1251,38387490413869084560539692),(1252,55312156700034667538595903),(1254,1148518522240204950),(1255,972869339471618183),(1256,67627347927110),(1257,30831113686912801507434502),(1258,563017031214735420),(1259,609136323133165828765366542398),(1260,563012082606833700),(1261,3763527634444456624153),(1262,972895723387936791),(1263,972865490711134341),(1264,572019281391935567),(1265,508946894630887441),(1266,609136625549358370994986082329),(1267,1040435979809603759),(1268,11953940565911451246596),(1269,68723839205393),(1270,1148524020133937318),(1271,9076811516241478590614),(1272,9076811514592278274198),(1273,463918595878494230),(1274,9076843046387410083975),(1275,7969952822025031950489),(1276,122604070346814),(1277,572025879736934494),(1278,124807187701924),(1279,124806717800596),(1280,3557171245),(1281,98417364869254),(1282,1031443076219510932),(1283,2068956826090948387987620001529860),(1284,508966136420106257),(1285,1040432131183132807),(1287,495452589698654246),(1288,76775866208404963610247316),(1291,1107986125795221654),(1292,98966248267911),(1294,8523368657785120546951),(1295,70126220906302428157116551),(1296,9408852906269715611798),(1297,16624611785777595736539140),(1298,508966136889843753),(1299,100615380787239),(1300,117108257235078),(1301,572019282331623472),(1303,1787969185918369801),(1304,1148524020133961878),(1305,7859218307238809895077),(1306,72846304040972138493051015),(1307,116558434312327),(1308,1013429225250824244),(1309,1135007166018068534),(1310,9298185943824139460677),(1311,963869838073323654),(1312,1842020079102066713),(1313,4612194980715517452305),(1314,9076798001594171441305),(1315,250093509938992619872183500836),(1316,14647138180724011745284),(1317,77077913371533560258347208),(1318,572024230267854903),(1319,824242854582960260),(1320,1085494519158833325),(1321,824258248953725061),(1322,4169401045560502591513),(1323,110511187443849),(1324,139653010940109),(1325,4685909879624235933721),(1326,64380760554111020678324294),(1327,118209782268051),(1328,103366241173637),(1329,508960089106317320),(1330,69218862422775455957721223),(1331,972894627769163909),(1332,292768064733552672),(1333,1787959290313760772),(1334,14610393316862055751712),(1335,16913170529),(1336,69825498669118),(1337,1837530776884428881),(1338,571992889958408224),(1339,4648867771589669011500),(1341,1144046262788145343),(1342,118211795820692),(1343,2064481),(1344,9408911456361728368806),(1345,3173083187703512612868),(1346,7047507509406495703176),(1347,4648863265240792809516),(1348,463924642386993193),(1349,69826370846779),(1351,508942496047636512),(1352,1736801),(1353,2292127711867563191954186176897030),(1354,37480722248671019093557292),(1355,30238717452307),(1356,237713202851774116047855476780),(1357,34088551653395),(1358,68726724984883),(1359,30829748465705265861550086),(1360,574473998380395573308752715798),(1361,4612194960922965811241),(1362,105559626096665),(1363,247727118711201797),(1364,968378385771700374),(1365,454889953395154949),(1366,35737148137504),(1367,65289669037080275546341511),(1368,117110136283270),(1369,584376917884737610024945615016),(1370,1040449725718405270),(1371,69822679752751),(1372,88859811120687052333850660),(1373,572019282331312175),(1374,40133852315655),(1375,8322285632),(1376,631424986976031819071848169606),(1377,40134926139417),(1378,9408965508355497582782),(1379,508963389318750249),(1380,69827176046639),(1381,16980123760),(1382,69825296998447),(1383,29017540449518823783596048),(1384,35737685041184),(1386,22542136057873),(1388,22541666271239),(1389,70126147164364877029589126),(1393,33852284393686771224117264),(1394,1040453574143418569),(1395,33853944789827131569438764),(1396,33854018585804027250196524),(1397,981902929958609095),(1399,25390246441303524050518020),(1401,9076798001594171465878),(1404,69825297129531),(1405,22542136057861),(1406,1139542110049312935),(1407,37480832969660160073408558),(1408,4685936913316963606569),(1409,118209782145156),(1411,247725470584791078),(1414,59380540940324),(1415,70126220505421030774726681),(1417,1139516820879220884),(1419,105007051849766),(1420,59380540940356),(1421,139104395182176),(1423,1139516820879220900),(1426,787368252881775604444546121774),(1427,9408947493957323702462),(1430,7969961829224622252167),(1431,463901000940683272),(1432,67103352950408152362049574),(1433,1071983720276877513),(1435,118211795779732),(1436,70126220906306276918108296),(1437,72846304000439192561197192),(1438,463893304023654407),(1440,1824027674583752780),(1441,1783495277937418316),(1442,37936372719621),(1443,563012082606932016),(1445,436900845800595473),(1446,9076798001593969074199),(1447,486444291670548557),(1448,968391031363379333),(1449,562985690770808864),(1450,8523395679932774949014),(1452,72846340893919642727358599),(1453,8560262142083443769477),(1455,126452360945775),(1456,8523395679932774531204),(1457,1067478469435760772),(1460,463906499438460975),(1461,2089231806845254059076751080964100),(1462,56631426162767),(1463,999917878961823879),(1465,563017030878896181),(1466,1076486768202145926),(1467,33853944789819433645621292),(1471,100616454529047),(1473,1035950524204638342),(1475,77077839584549018143350918),(1476,33551455035462749084246022),(1477,122601385640006),(1482,508960090515644448),(1483,7969961822626344386713),(1485,4990042280206309504225034221305990),(1486,609136020532996765652469596294),(1487,689131017068421254),(1488,508963389319012425),(1489,463918595744276548),(1490,972865490711117959),(1491,123709488275652),(1492,382838957232398341),(1494,6752183940748373975134),(1495,1139548160047677613),(1498,8892375604550803300525),(1499,9076770979996407218326),(1501,74357424264358147099312296),(1503,1842020078028251140),(1506,125908511531209),(1507,1031443076219551945),(1508,1031448024021876937),(1510,391858252256043033),(1511,118761551708293),(1514,6509764630),(1515,53330676228118),(1516,7859258834688257720454),(1517,1013427028241064089),(1518,9408884439714182586569),(1519,1013428127551529120),(1521,4362526773),(1523,70126147096801536703266948),(1525,8449581680390569533588),(1526,8707908163812835532964),(1527,1139548160047816892),(1528,9076770979996205965462),(1529,3763586205431351590988),(1530,572025878461554743),(1531,9076798002144061571207),(1532,1080994217999245484),(1533,8302007728900203028615),(1534,68723839262773),(1535,9335137996365948010660),(1536,9076770979996205637767),(1537,4686035998007800373303),(1538,999917878961578119),(1539,118211795853513),(1540,508960090515251217),(1542,1130525566757953671),(1543,35738289143833),(1544,68723839320089),(1545,1031441426146336915),(1546,572025879736934462),(1548,1031441426146566297),(1550,1040457421158686884),(1551,571992890830938160),(1552,74357129233564152391417988),(1553,65289669010057028514816133),(1554,563017031214440493),(1555,571992890495352854),(1556,571992890495377430),(1558,1135039063399170237),(1559,508967236401635369),(1561,1040449724912705683),(1562,53330676531260),(1563,4990042282019735149658621567631494),(1564,9076798003793396162710),(1566,72846340934460285912645768),(1568,7969898751338826875015),(1572,1148524020133838998),(1574,959366238378950809),(1575,972885831676248197),(1576,7969961814377993674887),(1581,100617461989524),(1582,463901001746030614),(1583,1112516666678870180),(1584,9076694401208206639236),(1587,1031424932129874068),(1588,423386197419933718),(1589,99516071190662),(1590,1144046262788145329),(1591,4612068867280560570412),(1592,1040435979809603750),(1593,1148550411634647238),(1595,9076667379610442629270),(1596,38386715538020300621275180),(1597,7969817686545534091396),(1598,1040457421293019305),(1599,83569393803297),(1600,901253294632539205489865859109),(1601,423386197889835033),(1604,8302034750497363517593),(1606,1085493419445690537),(1607,391858251249369095),(1609,9408852905718818726041),(1610,4362280982),(1612,65289927183388373549236359),(1613,116010624778388),(1614,1031442526463664276),(1615,139105000063037),(1616,1085493417432424617),(1619,1004372544080191591),(1620,572025879535558743),(1621,1677860872),(1623,1031441426750709908),(1625,1107989974488637606),(1627,69825632911422),(1629,122609573044256),(1632,123709488275604),(1633,65289115526652428863848584),(1634,47833453633555),(1636,33539064520742),(1640,47832447000584),(1641,9408979012556504359090),(1644,8560113501852780404871),(1645,30225285519868054475153412),(1647,4649011904371877331020),(1649,47832447107091),(1650,360328107061862407),(1651,423386197419933721),(1652,8301994206003069091976),(1655,139652338819167),(1656,69826371084375),(1658,38386900045993434027507756),(1659,4027015221),(1660,124808865546388),(1666,8781695141205171814550),(1667,1071983720276615337),(1668,17531416839961858464342022),(1669,123705863905296),(1670,508967237542551600),(1672,436896997912944708),(1673,495452587550883862),(1674,495452587550908438),(1675,572013781216305199),(1676,999917878961954963),(1677,55528894382121),(1678,38387564173822132165812249),(1679,968389931113570457),(1680,572024230469533775),(1681,55531042127945),(1683,74357498236005668642668679),(1684,1783478785128718412),(1686,1031424932129742981),(1688,314454301432251563378183651334),(1690,117111478493317),(1691,391847256133115929),(1692,572025878663061566),(1693,963883583378350217),(1695,7859218306690127929497),(1696,391853303446970393),(1698,3800484190580187258921),(1699,9076766458802244731033),(1700,463904850171043881),(1701,463901001410486280),(1703,14905478154053365456928),(1704,38387490341792246518718486),(1705,8301994206003068993669),(1706,7969952794534355206277),(1707,119860794851527),(1708,3210048751038498021398),(1709,3800421132487614603289),(1710,549493036447842323),(1712,51682885427219),(1713,968391028141875336),(1714,7969961814378463568008),(1715,53329065615377),(1717,391851654649405465),(1718,123709488275589),(1722,55531914371117),(1723,31131795439656287464644612),(1724,1144053406526062688),(1726,436884902143983641),(1727,1031444175731146949),(1728,968378385771577497),(1729,135802303979684),(1730,328789163828871193),(1731,69827377856572),(1732,222105711386670),(1733,4686036006804967137335),(1734,162179173105668),(1735,314474553005990655442641436716),(1736,34156176249234388490338350),(1737,7969714099905612619911),(1738,139104394936384),(1739,17531453733450004876681220),(1740,810742502202318997),(1741,549493033964593171),(1742,172880058922299996417120099891054009958404),(1744,572024229798355023),(1746,314465485176787228646323568644),(1750,454917444138770437),(1751,55531914502217),(1752,69826370871355),(1754,8302034750498034753696),(1755,40134926082070),(1757,360328106927792153),(1758,283753167957860360),(1760,508942496182009897),(1761,131949919068263),(1762,15053106176229332729888),(1763,68726724976693),(1764,571987392802971689),(1765,27203708975711765798461486),(1766,508942496182009901),(1767,62129789599789),(1768,14905541230836763295776),(1770,30829748429675369062522886),(1771,270245117787709446),(1772,68727060938829),(1773,52232104517700),(1774,1819524072808636460),(1775,572019281995808830),(1777,851279296895164548),(1778,67627347927078),(1781,56631426015279),(1782,7969952790685863182469),(1783,2398355985748178935849),(1785,508950742452011053),(1786,7933005268139679883414),(1787,8560320698774204096645),(1788,47831507476487),(1790,77077581330138582339649705),(1791,8560329707621518287023),(1793,62128782958640),(1796,67623992074276),(1797,252556090025577527100190015492),(1798,247613700556333182251805229060),(1800,3874254707943854270215715213877254),(1801,563017030409134125),(1802,53882177339442),(1803,572025878461669447),(1804,572025877991931983),(1805,100061396803607),(1807,68726724984891),(1808,314473646016437503046470606892),(1809,1819489987679658030),(1810,88859811120683203371794438),(1811,35736879570961),(1812,17114603644),(1814,19647295310230786880356356),(1815,2064469),(1816,138551350698048),(1817,1040457422299799716),(1819,12953026656),(1820,69825297096763),(1821,35737685041193),(1822,38386715538020300755558444),(1823,436884902144081945),(1824,572024230469156911),(1825,12214345781),(1826,4095641094161963606038),(1828,68726255165481),(1830,6752310062980900307046),(1831,2515298598248603998723620597235756),(1833,55529699713065),(1834,727939572700690847966047551493),(1835,1031427681043259561),(1836,3557064737),(1837,508958989997170729),(1839,1639378441399468076),(1841,69825297080375),(1843,391835709717291015),(1845,9335137994714801275044),(1846,68723436593188),(1848,30226281806193013062418436),(1849,30240126869509),(1851,4685981953712290521136),(1856,3557138473),(1857,16979329088),(1858,4169401049959085973511),(1860,9335083949870810767524),(1861,1040432131384615062),(1862,508942495712141344),(1863,9408884439714383716527),(1865,10847144917140509089798),(1867,1013416029232005144),(1868,67706967156864590407270454),(1872,328789163828887559),(1874,4685864843627626668057),(1875,40134322102289),(1876,40136536694801),(1877,1130507972356915350),(1878,139104060465340),(1881,314470926228392185669124931588),(1882,508967235126427693),(1883,2069028632356399463574783756935207),(1885,29140413915141),(1888,553978492522766369),(1890,124807321936022),(1892,14315123807345938309124),(1893,47833118335001),(1895,3557064723),(1896,62127776047141),(1898,92368640671769),(1900,684626314707345432),(1904,8560320698775210991749),(1905,1736791),(1906,222105442885678),(1907,9076622334260735811609),(1909,14905541204448148529184),(1910,51683154124822),(1912,69825095983126),(1913,1040437629076996246),(1914,7969952822022145884292),(1915,120411020501188),(1916,53332152868889),(1918,125348016988201),(1919,116011228913830),(1920,900799096821628960),(1921,3800452665382795665449),(1922,139101174472756),(1925,572010484829044787),(1926,33852284393686771089858576),(1927,53331213230105),(1928,959370086871089305),(1931,40136536825881),(1933,77077544427643235665805481),(1934,14905541203348301398060),(1936,1819489987276906528),(1941,4685981958111276752969),(1947,8855301950424768430248),(1948,1031441426750709913),(1951,4685981958111276490793),(1952,752170964343382110),(1953,4649079440771954163756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c42c88697057d 0xc0c2918481001e 0xb4050820d1176 0x193c2a382810462) (w 0x1322071c02505b2 0x9407184a30d3a 0x8c410682d71176 0x33c2ca802d0142)) (q (w 0xebc21e8478804b 0x23c41b486910b22 0x151c3278cd3057e 0x173433081b1004a) (w 0x3a2434e84c0805b 0x198433e40a18a8e 0x378c1018f1a819f 0xebc1d380a1019e))) (q (q (w 0x2862e680250a8e 0x1644067c6910569 0x193c01682870142 0xb61f381b10a8e) (w 0x16342ca869d098d 0xb402780ff020e 0xb60d885470c9e 0x15ac013853d07fd)) (q (w 0x41c26284c71afe 0x31f41f3802501fe 0x151c327858d0b2a 0x2a402940a18362) (w 0x2661ff84510132 0x191413982950f75 0x131c23784ab0d26 0x17e42c685950132)))) (q (q (q (w 0x5740d8864f0b22 0x942a3856b004e 0xbec410409998fa 0x2a3a054c29105da) (w 0x1fe43e980e385ea 0xcac05487fb0fd6 0x4e450582b504e6 0xcac1aa410b8362)) (q (w 0x191434a82be835b 0x8360e687c68407 0x2a43fc8c2f0fa5 0x1d0a054c2730f7e) (w 0x2142118cc3509ee 0x1efc11887df185e 0x6b405482bf061e 0x26c03c80530162))) (q (q (w 0x26425d83ff084e 0x378c0138183119e 0x946bf856b02ba 0x16342ca8c7d07ce) (w 0x151c32785910bae 0x3c01680a10362 0x132447b83e2804f 0x1f5440b4099898a)) (q (w 0x26e42387dd1092 0x1464984fd1091 0x20c44b088528153 0x38c427e88650fca) (w 0x2642c885d70152 0x193c2c685951892 0x3c0d88c7d0a8e 0xb405080270f86))))) (q (q (q (q (w 0x23c46594027801e 0x9c2e881eb0133 0x151c32785910bf2 0x9e00783e70362) (w 0x3a3c0bb834d03d5 0x2863278597183a 0x35fc47b8a190911 0xe9c0278025098a)) (q (w 0x3c01381b1075e 0x2c60a287c68153 0x12ec08581ad0d69 0x5746f1818303fa) (w 0x9c027802d004a 0x1c7a085c0a9001e 0x42c2b585d111e2 0x13c1f385471afe))) (q (q (w 0x33a085c00f004e 0x151c0d88589009e 0x3b8c04d40cf8c9e 0x9a0d6ca390137) (w 0x1a62067c00f019e 0x13020feceab0a72 0xc3c1958025035a 0x1304067858103fa)) (q (w 0xb40d8864f0216 0x2a402783a7075e 0x3362016c00f004e 0xb42cb893b02ee) (w 0x3c013804f0152 0x1140728122804f 0x941bd800f009e 0x2a604d861a805b)))) (q (q (q (w 0x392067c64f18c1 0x33c32181230906 0x9c1f38025005a 0xb6007804f008a) (w 0x57441a8679108d 0x2a42b2856b013a 0xad418788f10ba2 0xebc0d880250a8e)) (q (w 0x27416840a9809e 0x1a7404d40cf8d6a 0x26a067c0cf0c36 0x33c05a8f370cfa) (w 0x18f418783310c36 0xfec1fe89c3056a 0x6c432780a907ee 0x1141d383af07ce))) (q (q (w 0x94007804b009e 0x13c0d88c49005a 0x28643ad409b801e 0x94327809b18c2) (w 0x9e016800f004e 0x37f2016cd7f0141 0xfec143856702ee 0x151c32780a10406)) (q (w 0xb423c8d070b2e 0x6c41d7804f004e 0x2462013c00f07ce 0x854304840f099a) (w 0xfd419f868d0d16 0xb6177865516e6 0x2ea04dc28711d1 0xdd452840a1897a)))))) (q (q (q (q (q (w 0xdc01a897c8153 0x2bec73389528177 0xd9c1fa8916819f 0x103c26686550cee) (w 0x225a072c8bf10e2 0x3a4c157410b8c92 0x10c43eb41ad855a 0xcf44e341fd9c06)) (q (w 0xcfc0f986768407 0x15cc32c423185e6 0x143c101849104f6 0x9be1c68871026a) (w 0x1a1c43584670405 0x80e1c6826f0636 0x101c2e083630785 0x254a137c7350826))) (q (q (w 0x2354137840719ca 0x127424b846708d2 0x1c0467a87671162 0x22c2137c7050e0e) (w 0x22e2168c871043e 0x11d447f42d78972 0xbfe23788c285b3 0x3262181c32907c1)) (q (w 0x193c2d6432581fe 0xd360a286cc8663 0x3a160c1b90581 0xdcc26c40bd817a) (w 0xd8e17984d286bb 0x18e44a382230b11 0x2fcc31742238c8e 0x200401287ec86cb)))) (q (q (q (w 0x361c0fc892886cf 0x19544a7436985f2 0x26cc15b437f87be 0xf863b98814874f) (w 0x15a21f1cb070385 0xab21bcc59506f2 0x22b2162c2c50586 0xfde32685470b2a)) (q (w 0xff6324851d17ed 0x3c45e689d30931 0x14009883887ff 0x10f6328880a8847) (w 0x2112221c4cd0fad 0x102470b44238846 0x101c20288b088eb 0x23bc64681ea880f))) (q (q (w 0x11e615c82871d8a 0x120610b821f0afd 0x12461e389e90789 0x13060a3825111d5) (w 0xbfa262ca370369 0x11c45e442ff8702 0x132625b8b54898f 0x2ea269c1650d8d)) (q (w 0xf2c6cc40bb8066 0x11345ad43cb995e 0x34a416544d99372 0x14e62388bda89bb) (w 0xe3428589c90031 0x3640698c608033 0x12dc620453d8502 0xa04485455f8202))))) (q (q (q (q (w 0x3f423b8a208ae7 0x2a5c36140fd896a 0x160609e8afb1e42 0x17c12a87150699) (w 0x1b0436187090232 0x23ac5388ab71b12 0xb8417880ed01d2 0xc5c0a58a5b17ae)) (q (w 0x17e5eb80ed0b02 0xf7a121c24316a5 0x3714284850509e6 0xb8628582d084ab) (w 0x2d82128c25113d5 0xd5c4ec434d9212 0x160e4c082ac8b03 0x14da2d4c4f30e69))) (q (q (w 0x299c6a944298852 0x117c5c586988b5b 0x251c49b45cf8c76 0x33d471045d183d6) (w 0x84410a857e8bd7 0x18262028cde8be3 0x17c624085f10689 0xd2e22b80930695)) (q (w 0xb3a309c3150d81 0x2892167c65d0636 0x3b455e461b8b72 0x19b613e81ac8cb3) (w 0x183c30a81f310e5 0x1a4e0788d508cf3 0x168c455866507a5 0xf8e0c583e28ccb)))) (q (q (q (w 0x15e234ac96f0f75 0x4c3e746978812 0x1aee0748b6a8d67 0xb6616c88e307cd) (w 0x2ed2363c95311e9 0xb52364c5470b26 0x390457346df8c6a 0x21c4345840f11aa)) (q (w 0x235411f8ae68e53 0x1d0e1bb83d28e7f 0x26ba3abc209001d 0x16c43b044c38986) (w 0x82608082088ec3 0x288a334c6690f75 0xa04626427d84fa 0x1dd65e7800e8ee7))) (q (q (w 0x34c445947d38a4e 0x317418d80e901da 0x8823edc1911266 0x8642f2819712d6) (w 0x2a9c53547e7863a 0x88655b82208fd7 0x12dc61983a30f0d 0x1fb61d083cc8f0f)) (q (w 0xa2461984770ea1 0x157c6fa89df001e 0x35723a8c103096e 0x10c1e747ef84f2) (w 0x13c1e7405180a2 0x1fe602882b50082 0x1fee2cc83a316b5 0xe761ce851b0849))))))) (q (q (q (q (q (q (w 0x20fa435c2fb1b0d 0xad2439c84b000a 0xf9a44bc0430082 0x27c457548ab93e2) (w 0x194425981051376 0x22e635687cc915b 0xa5a461cdc711a9 0xbe46c388cf83f2)) (q (w 0x12bc59687d291c7 0xbc00747d388de 0x29fc3e348e98a4e 0x20da47fc8b911df) (w 0x1aa447f4903800a 0x4c3e248ff8f9a 0x24263d78840920b 0x363a485c0f90229))) (q (q (w 0x229c438491789e6 0x29d47118eea9237 0x24de74785d0923f 0x44249dc62716e5) (w 0xbcc38349419682 0x24ee49d8292928f 0x1d5a194c32913cd 0x290412a47579606)) (q (w 0x3c0d888f684ab 0x2cc3dd41b18eae 0x2e9407d8b9e8167 0x24b23abc121024e) (w 0xe24137492d8b62 0x2c0c457494f92ee 0x258e27c88d4915f 0x25be14280d70541)))) (q (q (q (w 0x12724b9c5051dd9 0x230a07ac0f5071e 0xc544ab48c385b6 0x9f41584977862e) (w 0x266c4b6427d855a 0x27d450f496d8b62 0x260607887c492fb 0x1f5a4cdc2f5102d)) (q (w 0x2a6c4a949c98cb6 0x274e2ef88e49397 0x6246ea820f00e9 0x1c0c76449d98ade) (w 0x25c64b8829293cf 0x1212309c3110c25 0x254a331c6630192 0x120a235c62f08d6))) (q (q (w 0x16dc36e49e99afe 0x231c3dd46dd8b62 0x27ae53087ba918f 0xdfa243c63b090d) (w 0x22146ec8511063a 0x282e67888b1117e 0x18ac314854f0529 0x178456686148a9f)) (q (w 0x14562668514941b 0xcee25e83750675 0x3692142c2850f75 0x284e19e849d198a) (w 0x28562f08ac90c29 0x263a50dc2e719ed 0x286c380895304f2 0xb6c50983bf142a))))) (q (q (q (q (w 0x284e209805b0caa 0x6ea50fce770689 0x7e451541bb871a 0x288609e8ad083f3) (w 0xd1c5b981ef1c11 0xf224cec2eb133a 0x126a511c3f10862 0x120454983650182)) (q (w 0xdc41df83c112a6 0x390450a88f51bb2 0x104c32a85e11592 0xdfa1b8c06900ba) (w 0x104c1b883c189fe 0x19cc2d8873686e3 0x1c64060831f0c5e 0x1c040f186c301e6))) (q (q (w 0x12641df861b0e0a 0x125c4388f2b05a2 0x19541b884670a1e 0x1eea02ec06900ba) (w 0xa6c3dd40c182e6 0x78e14f87ba82e7 0x1eea14dc86f0f75 0xc143dd429d853a)) (q (w 0xa8615087ba853f 0x382151c2a30f75 0x34c3dd40e1851a 0x35e06b87ba81a7) (w 0x1eea06cc0d90f75 0x5e43dd40df81be 0xa0614087ba82f3 0x1eea141c2830f75)))) (q (q (q (w 0x6043dd417f82fe 0x60e14681828303 0x1eea0c3c28d030d 0xc2c3dd42998532) (w 0xc2e44c87ba860b 0x1eea1b8c95f0f75 0x27dc3dd47199462 0x12a625487ba90df)) (q (w 0x1eea44cc9270f75 0x285c3dd48f59422 0x257e4fe87ba924f 0x1eea4fbc9ff0f75) (w 0x28fc3dd49fd94a6 0x284655487ba93ff 0x1eea50bcb130f75 0x149c3dd4a25963e))) (q (q (w 0x223e44787ba8a4f 0x1eea516cafd0f75 0x30643dd4a319562 0x28e65ec87ba946f) (w 0x1eea51fcbdb0f75 0x31ac3dd48df91be 0x294662687ba9483 0x1eea529c28d17cd)) (q (w 0x319c3dd4a5b96a2 0x299e62d87ba94c3 0x1eea53ccd830f75 0x23e43dd4a8d9a5a) (w 0x4a609487ba91f3 0x1eea549ce990f75 0x3a2c3dd48d791ae 0x2ac672b87ba9553)))))) (q (q (q (q (q (w 0x1eea464c8c90f75 0xa342a246bf8d7e 0x2af66fb87ba8a8b 0x1eea566cf110f75) (w 0x34fc3dd436b86d6 0x276146809c95a7 0x1eea1d6c28d0759 0xa346f14307860e)) (q (w 0x27064e087ba95af 0x1eea46dc8db0f75 0xc0c3dd48a99152 0xb5616a87ba8607) (w 0x1eea56dcadb0f75 0x2ed43dd420b8416 0x2ace1468ab295bb 0x1eea50cc28d1431))) (q (q (w 0x943dd40c5818a 0x14e629c87ba804b 0x1eea2b9c5730f75 0x14f43dd4adf9936) (w 0x1dce3b987ba8a7b 0x1eea3e9c7d30f75 0x25bc3dd46df8dbe 0x23a647487ba92df)) (q (w 0xcea364c6c90f75 0x3624607428d851a 0x4f418b88eb156e 0x11f431682948677) (w 0x2b8600b80150f77 0x2b62573c24f0391 0x151c1bc4ad981da 0x30742a385950a8a)))) (q (q (q (w 0x139c45e88c286f3 0x13e432a85b11a42 0x230e20787d68a8b 0x2bb632a868b10e2) (w 0x2bc62038475078d 0xa5a57aca6b0229 0x18141604af79752 0x2bf60368caa8583)) (q (w 0x9d41578dc91b2d 0x5940af89330636 0xb0c5648dca960b 0x361c6908611099a) (w 0x19546ec88b1117e 0x9461288792960f 0x27a2584c4b31671 0x2faa4f4c4ad08de))) (q (q (w 0x1145188adb0c7e 0xf364e083cd07ae 0x35b424280c71841 0x42c28e864908de) (w 0xb8c4a34b0b895a 0xe8c6118786928f 0x11bc25788768f0f 0x36c56b856a90ef)) (q (w 0x15ae241848b0c7e 0x1cd461a8aad1bb9 0x11bc16b4ad7828a 0x11bc59687749623) (w 0x265443547758966 0x1dd458888ac932b 0x22b64dc87ca8eeb 0x11bc25989990f95))))) (q (q (q (q (w 0x266445683e69333 0x1f3a16bc46f05ae 0x3241f348ad8e36 0x18c45e783ad0156) (w 0x326588846f0966 0x5ca4ccc527001d 0x187c05a80a30052 0x18dc2518b59008e)) (q (w 0x12cc16c83a5180a 0x55c4cc802988a6 0x2c44229853f0d5a 0x11bc2418a5b0a06) (w 0x56443440a38966 0x1f240ac87ce816b 0x1f6230fc6ab0f9a 0x1f443df87cd0bb2))) (q (q (w 0xe9425180e70c3e 0x1ef428184b3001e 0xd5c051800f07fa 0x12cc52d84830a4e) (w 0xb5c3ba8bc508de 0x27bc06381088147 0x140c0518a190192 0x2bac25340a38eea)) (q (w 0x12cc16c810913e2 0x12cc05586fa8213 0xa40ab461f874a 0x2c44229853f0d5a) (w 0x12cc2378483179e 0x18de4fd87ce8053 0xd5c3e687c9016a 0x79c1698bf90cfa)))) (q (q (q (w 0x18dc3e840b58256 0x29c0ab86ab0f9a 0xe7430081e5044e 0x137c1f3844d17be) (w 0x1040238029016a 0x384007861f093e 0x18c43248bcf0906 0x2f1423784b30212)) (q (w 0x2c4416b856f0eea 0x32461c40298146 0x31c05583e70a32 0x2c44259800d0a4e) (w 0x40430f40298052 0x2c4469a80d5001e 0x11bc25984850052 0x21c427587f08053))) (q (q (w 0x1272023c4ff117e 0x344a051cc691542 0x28a053c1910d26 0x28e078895d0d0e) (w 0x2d6155862b1511 0x35fa063c319157d 0x12b45d38bf113e2 0x9405940c988de)) (q (w 0x4ae2ff8b328213 0x2d20abc77f001d 0x167c2b240b58322 0x2a7a113c3730b92) (w 0x346c45982771aee 0x72403080571272 0xfd42e0405782ce 0xb4e36988d480c3)))))))) (q (q (q (q (q (q (q (w 0x15b216bc0590391 0x1c621cec5a3097e 0x5441aa449f921a 0x87c499425f84be) (w 0x8ec30a83558436 0x371c0b3806089bf 0x365a030c1df1cda 0x720efc2e505ee)) (q (w 0x12f41e783a11452 0x761ba8c1314ae 0xedc02788e70245 0xf5c2ca846f003a) (w 0x295c25e8375079e 0x2a7440742f79826 0x203a2e4c8750526 0xbec3e7460185f6))) (q (q (w 0x190c31a82bb0b92 0xbdc55985af0b9a 0xf9c1db8051009e 0xf5c1e78595003a) (w 0x18fc25e8375029a 0x304c52b846f08e2 0x1de43158ac6803b 0x214417d8e810526)) (q (w 0x1f3c27b87df109e 0x3c2cf85950062 0x742268d35051a 0x1992028cc1308e2) (w 0x11c431f84bd06ea 0x53600e8c1314ae 0x18fc1e989311aad 0xfe42b5867c851b)))) (q (q (q (w 0xbde238863b07ce 0x185434f85d90fa1 0x50c127877d102e 0x24243ee88470f1e) (w 0x111c23780130846 0xa342cf859505ee 0x295c25e837500a2 0x11c400e844d084e)) (q (w 0x7651b814d1826 0x3ce2028c447155d 0x13dc424401d803a 0x11cc77080e0829b) (w 0xdd4241848b0c7e 0x2992127c59f003a 0xf9c529800f088a 0xa362cf837508e6))) (q (q (w 0xbde1f384450fd9 0xdd412789c1001d 0xbdc22783bc879f 0x2af431f888e85ef) (w 0xdd417b83ce877b 0x93e2cf824f077a 0x93e1278471178d 0xbde70d89811009)) (q (w 0x115c09f801d1db1 0xef476a879c877b 0x15921dec01d08ae 0x171c735839d09a2) (w 0xef43e7859f06ea 0x93c25c87c709ee 0x93c25c87c6877b 0x10c02082be879f))))) (q (q (q (q (w 0x13c30542bf87a2 0xfe6142864487af 0x109e2e5817f0ad9 0x22d423a85771231) (w 0x13cc2718ce71292 0x3c42858d39063a 0x93c257814c888b 0x1e72223c5c7079e)) (q (w 0x111c302801d088a 0x15dc4304445879e 0x2c3c6738949116a 0x142c22287b501e2) (w 0x167c00e85c7088e 0x22cc1ce4445879e 0xdd4222856d02ba 0x13dc3da439d8b3e))) (q (q (w 0x714465857c888f 0x1f74422844f8322 0x29e07880a688af 0x25cc45a818f1711) (w 0x218463484f31292 0x1ee4078850b014e 0x4c22380130772 0x15040ae839d08ae)) (q (w 0x11142b282570ada 0x12bc2cf801d06ea 0x95e1e783bd049e 0x167c1ba844f0f95) (w 0x21821cec7b9077a 0x25cc2ba83ff09e6 0x18ac0788bcd055e 0x33246e543ff8c52)))) (q (q (q (w 0x19dc0e184f309c6 0x1ed40c8886d07c6 0x16bc1ff879f0f62 0x18a42a08c8f0aca) (w 0xee41ce862b0c46 0x741e7859f06ea 0xc8c37e439d8026 0x17a4351876b0f4a)) (q (w 0x1540e3896b03de 0x15ec1c3839307a2 0x1ec43da81911512 0xf8e302879f0f6e) (w 0x18b45e685310599 0xb360788ce7055e 0x1ee41ffc1910f95 0x15042d783e3059a))) (q (q (w 0xe740ae89150ada 0xef42cf801d06ea 0xe760098257079e 0x1d34639811d0795) (w 0xd7405487d117ba 0x167c1ce85471c66 0x18cc593435d84ae 0x12bc1ae87c4873b)) (q (w 0x25e425f435d849e 0x12bc3e243cb82ba 0x26043ce43e3849e 0x15413581d4888b) (w 0x62408a8bd70f7e 0x167c222879d059a 0xf3c1ae83e3077a 0xdd400e824f095e)))))) (q (q (q (q (q (w 0xf2c35187be859b 0x4c1ae82cd0f9e 0x95c3e842cd87c6 0x11c41464257859a) (w 0xb360738bd4851b 0x1ef21aec6911775 0x17cc1ce425784ae 0xd74103439d9706)) (q (w 0x172c2b2856d0c82 0xdd40f28ca10152 0x95c32583bd0b3e 0x81e1eb82be8153) (w 0x20c11a804b07a1 0x60c2fa825d0342 0x1904143891503d6 0xef42cf8375040e))) (q (q (w 0x95c05488f10c96 0x192c23c81828097 0x1e5c12b80a911e2 0x7412784af0096) (w 0xafe1ce83b6846b 0x1e5c11a8ec51229 0x12bc2cf801d0096 0x95c05488f1049e)) (q (w 0x245415f83d08097 0x12c004802b003e 0x93c257859f06ea 0x95c05488f1077a) (w 0x12c2a389368097 0x11fc12b859f0152 0x3c2c14a404b849e 0x111a054c14d070e)))) (q (q (q (w 0xd2c02a81cd0232 0xef400e80a907a2 0x171c0ae824f095e 0x60c1e7804b0fa2) (w 0xac1ba85650b96 0x532015c59f122a 0x93c25783cf0396 0x2a6015855b02ba)) (q (w 0x222418780e71d89 0x189c054850b0d1a 0x5740158257052a 0xae1e7804b0fa2) (w 0xdd40158e6b14fd 0xb1c383402b879e 0x13cc17c83df122e 0x1f746e38d8709c6))) (q (q (w 0x1f444978849108a 0xe1c5c1841d0692 0xe7c004802107a2 0x16bc2e385cb0802) (w 0x117c08e828d02fa 0x159411386350c76 0xac67c8caf122a 0x93c257859f06ea)) (q (w 0xae12b83cf077a 0x1f944108e270f31 0x10942eb88bf0f6a 0x1f441f2807d007e) (w 0xe8418788f107a2 0x4742e3800f040e 0x89c55e863508e6 0x33e46578a610aca))))) (q (q (q (q (w 0x109c1de84b9003a 0x181447f83750b3e 0x12bc12b802b0502 0xa64756403f849e) (w 0xdd42e38e6b0aca 0xae01f802b0b3e 0xac3e784f7079d 0xfe03e80508057)) (q (w 0x2842025c3030569 0x35c00740519606 0x125a03ecc9d14b6 0x14242ed83931352) (w 0x47628588b48153 0x5360de8d770529 0x138c0f9875905a5 0x52c220834709e6))) (q (q (w 0x60e32a82ef16e6 0x34220e5c3550d15 0x7ec19f4207807a 0x24a2113c2490c22) (w 0x10d4307423583de 0x93e215860e8493 0x159c1ab815d0f75 0x123c19d42578aca)) (q (w 0x1cb41cd428d827a 0xafe25a871c8533 0x176450a89b51bc9 0xb4e5348340858f) (w 0x1bf4311872d1125 0x379219dca8b0d16 0x22fa19fcac90422 0x65449943498bca)))) (q (q (q (w 0xe44454195863a 0x1c4414c434b9266 0xafe22882be8533 0x1f0a1aec5550f89) (w 0x2a6c146439d91ce 0x243436f428d92ea 0x1dcc4738a3f005e 0x72e18e81ca873f)) (q (w 0xe8657d86c3123d 0x27ac0608b031399 0xdae140836b06e2 0x33d21dbca85056d) (w 0x27ec6ec8db10632 0x195461285d9182a 0x178c288840c877b 0xbbc4b843cb880e))) (q (q (w 0xf5e55887b8879f 0x1ada1f1c3170059 0x6b21f2c0e901da 0xf944bd8115006a) (w 0x6b634186e70de2 0x103618e83691e39 0x1632212c4ef0f85 0x6b2213c589170e)) (q (w 0x29ac53641ad84ea 0x46408984f500ce 0x3e40018076888b 0x113e46f87c4888f) (w 0x1f0a0edc1db0f71 0x1aac3e7845189fa 0x142227c44f0f8e 0x2cbc3dc40518606))))))) (q (q (q (q (q (q (w 0x1ee222bc05500fe 0xa140f1445f897e 0x237c3e1447381a6 0x11fe33786ae88f3) (w 0x1f02227c4f1089d 0x11e43e2448b932e 0x1a7c53f444f889e 0x125e35487ce88f3)) (q (w 0x1a6225fc103124d 0x5446c944d196ea 0x156e12c86708a63 0x20da2b5c63d0539) (w 0x15f6002856d94de 0x2b342e4cee3089d 0x12262c084888b97 0x5fc3e487cd0afa))) (q (q (w 0x2b4a2c0c66f02ba 0x20dc03788291466 0x5740dc800515ce 0xeec2be45cd889e) (w 0xeee22786a50cde 0x1f022b6c66f0ad9 0x1f245ca857d803a 0x142b68489039a)) (q (w 0x7342e68790839b 0xc9c0f5825f02ba 0x1a9432186a30b02 0xa8c2e58283089e) (w 0x140c3e683bb0f72 0x113c2c083270d32 0xa8c352856b1192 0x1f3c35185cb0c86)))) (q (q (q (w 0x2b9c3ca41cd8d3e 0xaba22bc05508ae 0x115c02980e707fe 0x123400e83b10f7a) (w 0x57400481850f72 0x143e687c31472 0x17f434f87cf0776 0x97c2fc822d0466)) (q (w 0x9cc22782a303d6 0x172c14082830c86 0x1f3a029c1cd0d46 0x14c0c2c69f0b02) (w 0x190c15186a5089e 0xc9a029c6a30b96 0x190c3518053030a 0xa8c22786a50b96))) (q (q (w 0x1f3c2aa844e80a7 0x1722029c05308fe 0x27fc14e41858976 0x113c2468ba50242) (w 0x14c0c2805302aa 0x61627b87c680a7 0x14c3568053092e 0x73625d8ee280a7)) (q (w 0x123408685271dc5 0x5545d28121089e 0x113a086c44f039a 0x4343e341cd800a) (w 0x8b67828a7e821b 0x2972086c053021a 0x113a119c511080e 0x8b4029425f9206))))) (q (q (q (q (w 0x1fda12fc25f045b 0xe3424f88550bb2 0x2134546801d1052 0x1dcc0ae82dd125a) (w 0x1a54194884f089e 0x2144086828104be 0x14c78287cf045a 0x8b430288fe845b)) (q (w 0x12ec44b88e8845b 0x26cc53387c319d2 0x4342278005053e 0x1fda029c053045a) (w 0x1ee2086c5d9071a 0x7341ce407f80fe 0x74400405380a6 0x330c3de41cd9012))) (q (q (w 0x358c00781011802 0x15c4d78afe845b 0x346c74083f30c4e 0x156c3dc858f0eba) (w 0x14c0f2820f030e 0x8b432887bc80af 0x97e38d8852845b 0x1ee214ec3530cf9)) (q (w 0x370c3e8432783ae 0x171c0eb87b9126a 0xa745b1855d0ac6 0xe1c3e58053115a) (w 0x22346068b6f0946 0x8b408081250412 0x140c78041d78906 0x40409281390a62)))) (q (q (q (w 0x40444e41d783ae 0x3d043e641d783ae 0x15c21086a9114a 0xb943e587830f92) (w 0x14c00e853110ea 0x358c20884a30a06 0x19243e8866f0202 0x4046b18411176e)) (q (w 0x8240eb8053115a 0x6246ac4057845a 0x3c42c38589070e 0x75e1618a8a8203) (w 0x11bc603866315d5 0x103c574429d874a 0x189c43d8a4d0653 0xe760638e4086a7))) (q (q (w 0x1dda1d8c3ef0b89 0xcc1a08a210426 0xbb408c8113068e 0x22640d083b68777) (w 0xa044fe89eb003e 0x13e457643b782f2 0x5043c143ff89ce 0x113e7a187e08843)) (q (w 0x1f1a22bc13d0f39 0x12d445d447f98fe 0x2143c144898976 0x49c07d800f0282) (w 0x21609c8121174a 0x8bc09280790841 0x122404288e71482 0x21622b80b10272)))))) (q (q (q (q (q (w 0x2c62de83f11631 0x1f0a093c4cd0a25 0x2aa43dc422f8052 0x1a041a287cb049a) (w 0x15cc14d8189061e 0x1f44328808512b2 0x2aa2210c7cf0d3a 0x4243dc83b71606)) (q (w 0x1a02084c651091a 0x15cc14d8189061e 0xdac1db87d11606 0x2c0c14d436b8ca2) (w 0xb746be89eb061e 0xdac3dc8a8f049a 0x21414081090f96 0x1f3c21087c70ca2))) (q (q (w 0x13121b5c7cf06ba 0x15cc49388f51676 0x44c08c80e700aa 0x1f0422984b30052) (w 0x21419a869d1586 0x15543e28651021e 0x1f3c1b587cd0f72 0x1f040158a908843)) (q (w 0x1ee405980851586 0x1f3421087c70aaa 0x1f021b5c7cf06d6 0xa2c0f544218056) (w 0xdc455880c10a92 0x11dc4938aa91132 0x23641db800f020a 0x15543e2865106d6)))) (q (q (q (w 0x20a2145c2810f9e 0x1284007829d1ada 0x1dc21b5c46f17ee 0x284a1dbc8050026) (w 0x16943dc448980ce 0x1316029879c893f 0x1e1a293c281074d 0x3340654531896e)) (q (w 0x33610a833e8197 0x24ea19fc5e113a5 0x14c1cf455b85de 0x109e3238426873f) (w 0x6c22aec6350b9d 0x195422041b19606 0xe4e1c983ca8883 0x1ee20f9c1f30e7d))) (q (q (w 0x98c3dc426184c2 0x99613287b884c7 0x1ee20bac1750f71 0x9643dc40c18182) (w 0x9a613487b884b3 0x1ee2135c26b0f71 0x165c3dc43cb8b42 0x15b62d187b88ad7)) (q (w 0x1ee22c0c59b0f71 0x9b43dc45978b3a 0x97612e87b884db 0x1ee212dc25b0f71) (w 0x24c3dc408f811e 0x25604a87b88127 0x1ee2044c0890f71 0x1ec3dc4087810e))))) (q (q (q (q (w 0x20e04187b880f7 0x1ee20bcc1790f71 0x68c3dc41a18342 0x6960d287b88347) (w 0x1ee20d5c1ab0f71 0x5dc3dc41a98352 0x5f60be87b882ef 0x1ee2046c08d0f71)) (q (w 0x74c3dc41a7834e 0x7460e887b883a7 0x1ee20ecc1d90f71 0x6e40d941d583aa) (w 0x6d60dc81b48367 0x25a2cdc1b90b55 0xc0c14d40978372 0x167622f85688373))) (q (q (w 0x16322d0c26b03b1 0x7440a458d8352 0x3a2d1c81b1026 0x8a40d945a5834e) (w 0x17261408acc8b57 0x16322e5c3cb0b39 0x6a415a458d8c9e 0x7143878f0c8b9b)) (q (w 0x238c45341c58392 0xe8673383a08b9f 0xd4a040cac90101 0xab4158827b0436) (w 0x195418b8a4d1c26 0x3614122821c855b 0xe3463c8e9302c2 0x12746418a490c4a)))) (q (q (q (w 0x1bd424c80f518d2 0x3bc4388876b0e72 0x15543e740f581e2 0x11a4517811482c3) (w 0x8760788ef10e72 0xd4e08a80150529 0x17ba0eac17703a9 0x2242f740218042)) (q (w 0x17be3168e0c893b 0x17ce23e83f106d9 0x26ca2fac4531611 0x17f61938c7102ea) (w 0xeea305c6511a8d 0x4f41ddc2ed08ba 0x14bc50a88d488bb 0x14be32a84f30a1a))) (q (q (w 0x976132825d03d5 0x8960d082250569 0x1c7a132c1a913d9 0x16344d983b3009e) (w 0x93e2ed824e8c3f 0x3c45e6857512f5 0x1a943e845758c52 0x1cd413d827e8c63)) (q (w 0x234c07a821d06fe 0x17842ef87c109fe 0x3bc43e687cf1416 0x1aac35686310f7a) (w 0x14a10ec2f70f8a 0x874355879d115a 0x9fe27588e4843b 0xf0210ec21d0f79))))))))) (q (q (q (q (q (q (q (q (w 0x35409042f789d6 0x18d60448d528783 0xc403f8e11112d 0xf0607d83c08c6f) (w 0x16b463d8637001d 0x16b60aa84bb0782 0x9bc31582e70525 0x234416d8b071bb2)) (q (w 0x1f0432a85d9071a 0x1f2231bc7cf0f9a 0x1f3c2b587cd11a6 0x193c638864100ea) (w 0x22fc5af87cc8c8b 0x1f041c684808cc7 0x1aac3568637117e 0x1f3c2ec87c50ccb))) (q (q (w 0x19c63e586ab0c62 0x217c31b85e50cc9 0x1ab43e78671108e 0x229a31bc6310d56) (w 0xb6c16888711436 0x125424446658caa 0x33d2244c33d1446 0x122432a82db1436)) (q (w 0x1f043ce85550f9e 0x18dc0d486448ce3 0x1ef418782170456 0x83c0e58ac91c82) (w 0x1cd41a187bf0ce2 0x143c67784890f8e 0x1e74302867f091a 0x104c2aa87cf0caa)))) (q (q (q (w 0x286c46a43438f82 0x21aa244c65505b6 0xb4420984890b6e 0x181c00d83c88913) (w 0x254c1778b73052e 0xb6c38088a7145e 0xf2457c86648793 0xf6c77880f501de)) (q (w 0xb4443885570912 0x195420983431162 0x15543ce87cf0f82 0x123404e842281eb) (w 0xc3c32089d68687 0x1fcc07382b50576 0x3a1e4c64f0352 0x18d41e08c7b00fe))) (q (q (w 0x122625d86d50783 0xb4220831305ed 0x1f1c24487bf05de 0x33bc2aa87cf0f86) (w 0x104c246867f0792 0x71c1c78a9e85ef 0x9342db826f00ba 0x2dcc2208aa30626)) (q (w 0x1efc32a82ef005a 0x612137c5550f9e 0x1f3c32a82db0b5a 0x15543e787c305f6) (w 0x9be15282f704de 0x155417bc8ad0f79 0x1f0400280f504de 0x39c51340f58f96))))) (q (q (q (q (w 0xe344d5857f0cc6 0x18142aa87cf0f82 0x9be07a85d90ade 0x15543e78a0b0f79) (w 0x3d613780f50bb2 0x2e72137c17d03a5 0x194415a8d1f1802 0x5d40e844138206)) (q (w 0x16b603f80568913 0x11bc5db8bf10171 0xbac6e640b98ca2 0x18d604781248c0f) (w 0xa9a31bcbcf1de9 0x151c2ff841912fa 0xe8c3268b330b2a 0x35dc01c8e0a854f))) (q (q (w 0x346c0b6811504f2 0x5b64c1807102ce 0x10666c28aab15dd 0xde01b803b0229) (w 0x2e201dc2ef1221 0x2c5c56240b98206 0x24d454485d70c56 0x259c47345ff8322)) (q (w 0x742322c96d13aa 0x37b2331c15d046e 0x69c62446658112 0x2e6c5db467181fe) (w 0x151c0be897e8d07 0x97c403417d8ad6 0x165c1d1874284bf 0x1a4617a84ec8d0f)))) (q (q (q (w 0x21aa357c3811341 0x62459846d38b62 0x17645d680f70a06 0x24628805681ef) (w 0x11bc2d6405788de 0xa1c2fe40098012 0x98412c818703d6 0x165c0d481d9064e)) (q (w 0x2b40d488f6830f 0xa1c12e40ad8206 0x377a2d6c60b03b2 0xa9a2fec8fd0e46) (w 0x86c6ea46d59866 0x1b7e6aa8c7a8437 0x1a0a1dac41b0769 0x1145db468388de))) (q (q (w 0x6a424e40458082 0xae411481b48de3 0x6d6144810514be 0xc9a114c7af10a5) (w 0x7620dbc1db036e 0x26e15a82bb0136 0x299a1f6c3ed19bd 0x226c07246fb88be)) (q (w 0x16040ec470f862e 0x22424447198352 0xa242e8800f04c2 0x19c40d486410c86) (w 0x6c459448984ca 0x126c20484988c87 0x39b426983de8937 0xdba269c8e50b6e)))))) (q (q (q (q (q (w 0x1ce400087450e4a 0x134e2d885b709a6 0x73c2c485971581 0x7a42fc863d0c82) (w 0x99433881a903ca 0x73e19586470912 0x26c204cc64b0131 0x38a0f4c1a90ad6)) (q (w 0x26c1934489810a 0xadc20181d28137 0xd2618c83488c7b 0x22544588deb0fe9) (w 0x19542a189c70d16 0x1a540d085268ce3 0x69c2d0429f853e 0x76a293c083093e))) (q (q (w 0x68c02181eb0182 0x26ec1da8d188087 0x46c24e800f0347 0x118208dc07f0112) (w 0x352a0d2c581034a 0x2052037c06f0496 0xff461b424b8d56 0x12121dac6490a3a)) (q (w 0x1c6c43044619462 0x10e02181d28e3f 0xf0625d81550781 0x1c8e03f8089001d) (w 0x1c8a1cac35f0729 0x3041b8473f8512 0x3ec06982d48e87 0x23e406c85a481a7)))) (q (q (q (w 0x169632580d305aa 0xd023a2c17903c5 0x1ec0e8477591ba 0x1b0c0e04777834e) (w 0x1e1e0a583ba8383 0x41e0d381070ae5 0x16923a1c3050e85 0x7c46f945a58206)) (q (w 0x76422f85a68f2f 0x2a6c0e045a783a2 0x235420488948383 0x183c6e783f50b8a) (w 0xc4418a86990bae 0x1e7e2668503061e 0x1e8a35dcad10d75 0x38523d7c14b010a))) (q (q (w 0x4e424944cf899e 0x1ee634f87ce8927 0x2b123ddc69b0f9d 0x233453147dd8bae) (w 0x19d43c646438c86 0x1efa33ac4e309e6 0x1fac089478d97c6 0x1f965fe87ce8fbf)) (q (w 0x1fae50d8b770ab5 0xadc4f581a11131 0x1d0c4e688f11606 0x258a3a1c6490502) (w 0x38ba3f6c4e71286 0x1f323f8c0070d3a 0x1fc43e147f38d42 0x1fde2a0899e8feb))))) (q (q (q (q (w 0xace159840303a1 0x21b6325829f07ad 0x22cc50d82f919b5 0x1e343de488990ea) (w 0x40c378809a8f1b 0x15ac2a3877f0352 0x223e0d48ee6911b 0x224e3e483cf0f9d)) (q (w 0x109c4fa804f0135 0x191c2a3856b1362 0x1f7c380404f8352 0x1c8c12e8718913b) (w 0x341463880fb065e 0x17b42c081a910fe 0x190c21a893c84bb 0xfec61682a2865f))) (q (q (w 0x117c2b38569118a 0x3a43fc5470ad6 0x201a046c083011a 0x22962a380250202) (w 0x23141fd83070545 0x15ac22f85670ad2 0x36040e743078a8e 0x325245ac32b0352)) (q (w 0x30b2464c70114d6 0xe4474248cb87f6 0x18ec1c385fe919b 0x39c32484a50946) (w 0x22ca468cc5d0c77 0x1e5c53b48d9837a 0x23a623f8b9491bb 0xac468a830f0fb9)))) (q (q (q (w 0x14c3df47dd8322 0x23e64af88c491eb 0x19aa481c085151d 0x18ec3ee466b8506) (w 0xf1c2058c2e8c77 0x952205c0710856 0x9ec19047dd8296 0x1262190c2b1055e)) (q (w 0x195c339894307da 0x93461285b90c4a 0x1456701851487db 0x358232bc06519a1) (w 0xc4412683090a2a 0x3c41f686d10e9e 0x71c05d86c28613 0xfb4368830919c6))) (q (q (w 0x9f4126865701e2 0x2ee07883ed0cae 0xc2655182f31205 0xfb63ea80850689) (w 0xa6a28ac36d08f9 0x13e45bb429b8206 0x23c43de49038cee 0x1a143a685aa922b)) (q (w 0x245e13a87548b57 0x1c0248fc71b1041 0x2f3c483492f95ea 0x140c483c4a517ee) (w 0x1ffc4008145172a 0x12c4237880d100e 0x29145fb84d09263 0x1346258846f0c92))))))) (q (q (q (q (q (q (w 0x120c1fd8c9f10e9 0x134407389a4926f 0x192449b82bd094a 0x19843fa84b108de) (w 0x192435a893111be 0xa7452244a58fea 0x12c43248c07057a 0x12963fa84a50d6a)) (q (w 0x201c3ff87870f45 0x25d43cf81c089a3 0x1f2c3218435172a 0x19bc63f87cd0f3a) (w 0x2f5a498c6490cc2 0x52c13a8b690d76 0x24c649887c68d77 0x52c16f8aa70d75))) (q (q (w 0x20b43d386bb90ea 0x13443df89311052 0x28b42d34931894a 0x183c11b85af0e8e) (w 0x169e21a85d71a1a 0x150c1278daf0a2d 0x2ebc3a388090b5e 0x169c5628915060a)) (q (w 0x1334281845900aa 0x1e8c21a87af172a 0x201c40587ff1002 0x1924246867f101a) (w 0x1fd433084a508de 0x93c36643059262 0xd0416e87470b5e 0x19bc5ca84cd0f3e)))) (q (q (q (w 0x11fc127c4350cc2 0x145e32487b30f62 0x1b0c37a8a6b0cd9 0x175c6e786d10e02) (w 0xc3c18883150d32 0x8fc50387048b4f 0x38fc6be82d30d86 0x16c03385a71536)) (q (w 0x192421a824f08b2 0x52c33087f508de 0xc1428b87cd049f 0xb4e3e084a50d6a) (w 0x140c23f848b0a6d 0x1efc3e384a505a6 0x1ec043800e85a7 0x21e4b58d8880f7))) (q (q (w 0x12820f9c1f30ced 0x192460382bd053a 0xf9a15ec4af08de 0x1f943de4305980e) (w 0x129615e86b48917 0x1e72169c7f505a6 0x19b63fa85179322 0x1e9a05cc4b10171)) (q (w 0xb4a3a3c7b311d2 0x124c092479f8cda 0x40c05c85a5008a 0x19243fa87e30962) (w 0x1e7c2818747008b 0xb4c02287ad05a6 0xb4c3c38742808b 0x1efc3e386b5008a))))) (q (q (q (q (w 0x129c6b18410808b 0x11bc08180950142 0x129402242d3895e 0xbfc40440458fea) (w 0x191407e8a29001e 0x11bc1fe880d0f46 0x1fd41778875095a 0x1fd428b869d0f9e)) (q (w 0xe040ac881a85ff 0xc3c562848706ae 0x28a400787ff1116 0x20843d287e301fa) (w 0xff417f881f103a 0x107434e810b01ce 0x374256846f076a 0x1d120acc6490fea))) (q (q (w 0x118217fcb030502 0x11425683fd02b2 0x19d20acc7f508de 0x18da1dac8751436) (w 0x121e23784b10012 0x5660ac879d0fea 0x5640738c950f7d 0x11602287f50216)) (q (w 0xed20acc4f7100d 0xe1c36e86171402 0x39c1f284ab0e42 0x1fd4237847b0c92) (w 0x1ee21dac643086a 0x1a9402283e5830a 0xaf43e74045808a 0x97c27b87f5008a)))) (q (q (q (w 0x1143fa8029057a 0x124e5ea87b484bf 0x1f1c07382bd09ee 0x2bcc12f80291322) (w 0x97e3fa80450c92 0x1044333854907f1 0x97c52d830500fa 0x12bc43b8bf70942)) (q (w 0x1fd42378649008a 0x12c45e7834c808b 0x169c0e0425f88de 0x190c21a814b12ea) (w 0x15bc32487bd0f7e 0x1fd457287c10cc2 0x97c3ce80450f9a 0xc163e380450fea))) (q (q (w 0x2a6c499834b065d 0x11e418286b487f3 0x12c41a643058f8e 0xc14352878c869b) (w 0x11e63fa8517060b 0x12ac32f83af11d9 0x12960d486491606 0x11e40d486491dcd)) (q (w 0x11e63df8045060a 0x7421e2ca2f0789 0x145e11b84a780aa 0x74400f8023166d) (w 0x17e42e8826102ea 0x9942528a810c82 0x6a423784790656 0x8e3fa8305008a)))))) (q (q (q (q (q (w 0x114182c25f0f39 0x93c3de432b8fea 0x2b943e387c10656 0x1efc3e687f5008a) (w 0xcae29a8c94849f 0x93e1f2824f11dd 0x15cc00780df05fd 0xbfe0d4810714be)) (q (w 0x11bc25683fd08c1 0x6ae0d58d2687cb 0x8c17f83e5049d 0x25ea011c7f5008a) (w 0x1a6c53f404594d6 0x123a127c7c70046 0xf964ba82ff952e 0x93a23cc49310a5))) (q (q (w 0x241a011c0230d42 0x1fd4324846f0962 0x31745a685fe849f 0x258440e448f8c92) (w 0x175c247885f105a 0x192433084d10d32 0x93c01187f508de 0x207452a87b08927)) (q (w 0x124c247830f10be 0x11bc35a866109a2 0x124e011824f0fea 0x201c4278661091d) (w 0x2d344b2448f90a6 0x2184432883118ba 0x124c34f87b5101e 0x1fd42378649091e)))) (q (q (q (w 0x1ad2247c023049e 0x66a249c48f0cde 0x66e4b28071070e 0x11bc40688010f46) (w 0x137c46e8778894b 0x1e9c6a488cd086a 0x134648b87b30f62 0x8c62e83b50f81)) (q (w 0xed40cd882c876b 0x8c3fa846f0c92 0x2dac3b18060876b 0x71c0748a6b12d6) (w 0x20bc0c88c5d00e2 0x134475d83b510be 0x19fc2528275122e 0xcd401186490fea))) (q (q (w 0x93c24784930f8e 0x564468871e80c3 0xaf457980e708f2 0x19241278061095e) (w 0x97c030c0230fea 0x19240cd879d0fea 0x1f0401187f508de 0x1f3403087f515ca)) (q (w 0x11fc1a240618f8e 0x30bc2eb8ac5061e 0x1e943308435049a 0x1fd44c887b50f4e) (w 0x2a944c641598046 0x5643e0824f886a 0x1fd4030846f0c92 0x2b0a0acc7b90046))))) (q (q (q (q (w 0x1a7c40f825f8296 0x2644432882f0f66 0x1840ac80230fea 0x2bcc073847882b3) (w 0x1844c88649057a 0x11fc56142bd8fea 0x214c3d6869f1032 0x8c15e81591052)) (q (w 0x13dc3fa80611322 0x1c8424840618f8e 0x1863dd806082b3 0x18212fc25f0045) (w 0x217a030c7c709ee 0xd5c4b4880d0c76 0x12c452284a9070e 0x1e7401186490fea))) (q (q (w 0xaf603087cf0cc2 0xaf409f8ac30045 0xc1618287f4857b 0xc1412f819b103d) (w 0x1fd42378649057a 0x66e3e087bb0046 0x207c12fc0851585 0x11bc324879d049e)) (q (w 0x1eec01187f51322 0xb0c5568a86849f 0x2a3c1268d7d158e 0x2144178541105a) (w 0x1e9c34d88a90212 0x264412788311026 0x11bc33f819b054a 0x1ee403080230fea)))) (q (q (q (w 0x4260628b0280c3 0x12bc250829d0f9d 0x1fd4237864900c2 0x38a4030c7c709ee) (w 0x202430089108337 0x3f400780db0d5e 0x12b423783fd0f46 0x6f40ac40db8cde)) (q (w 0xec4bc861302ca 0x3741c387bf08f6 0x222c4bd89170c92 0x42c073819b01b6) (w 0x1a9401180610fea 0x39c0118db700c2 0x11843fa80610216 0x1fd423784ad07fa))) (q (q (w 0x18401487c100c2 0x8c6db866d0fea 0x1843fa810b01ce 0x1fd403080290f82) (w 0x18646f879c8047 0x8c28183010a49 0x13dc3dd84f70f72 0x1f04011851d0f8e)) (q (w 0x148c29083e7180e 0x2e52011c7f50046 0x8c3e840db9682 0x3f6278883e81bb) (w 0x1904255841f0b21 0x40c0d4860b11ee 0x1c8a085c3a90c9a 0x16040d485ad14be)))))))) (q (q (q (q (q (q (q (w 0x66e65b855282b3 0x93e18e83550d1d 0x375214ece3919ed 0x2fc19742bd8c0e) (w 0x197416f82cf1106 0x309c49f8039062e 0x17641fc403984ea 0x1a3a05fc8850636)) (q (w 0x1f52167c6891d82 0x2742180cc2f1e86 0xc166d085e30716 0xc5c6f7834b1c59) (w 0x286c2e7432f9b92 0xff6081879c876b 0x32a10ac21515d1 0x301c5e283e70a92))) (q (q (w 0x2864070868317e2 0x159a065c46f075a 0x171c12b40e18ad6 0x186212bc5470b26) (w 0x54c31a43ad8b32 0x11861208614883f 0x32a23cc19110c5 0x29f42418bcf06ee)) (q (w 0xdde328846f095e 0x27a21b7c01b06dd 0x9ba247c5190a36 0x16241d4800f18da) (w 0x6a42c6877f14be 0x9be2b586510a8e 0x1ea2248c38b0a25 0x26d4110449389fa)))) (q (q (q (w 0x1c0210cc31d0432 0x702110c2e705f2 0x70618b8c2901da 0x2ae25980ab1155) (w 0x1c8a250c3a309b1 0x105c29840d581aa 0x6c426484d7189e 0xe8c32684b70206)) (q (w 0x280c0e841b19866 0x1c8c13883af0246 0x105e25a8bfa84e3 0x1fa2252c48f1321) (w 0xdbc1e244a985da 0x1c944c789b704f2 0x187a1e2c4ff0e72 0x1d42c481e50bf6))) (q (q (w 0x151c2b5864f0352 0x2efc0b289b68993 0x13ac27f83df1b6e 0x21c416888a689a3) (w 0x2340c344d78a1e 0x9961328289030f 0x16bc070c54701c1 0x6a42b5858889b3)) (q (w 0x1fbc5b544df8a8e 0xaec39f809a8a1f 0x146e32785810352 0x1c8a079c0f304f9) (w 0x1e1440940fb81f6 0x170a13ec81f103a 0x137228eca950476 0x3bc0758bbf12a6))))) (q (q (q (q (w 0x23c36f40ef89ea 0x1e4514415382a6 0x3bdc01f83e680f3 0x7360e687a2807f) (w 0x1376419802b10b9 0x336a290c4410ef1 0x13646c34523863a 0x190c05f852289b3)) (q (w 0x1112291c7cd07f2 0x7d42914445827e 0x1f1c3e88275052a 0x1166ea80448a47) (w 0x195417381cb0442 0xd541098d0c85cf 0x219c21a83f911ba 0x11438043f9888a))) (q (q (w 0x170c2d987d6808b 0x93c55b84d51c06 0x7d41728045073a 0x26f40fa82e70a4b) (w 0x9d44ed8659052a 0xfe4428885505cf 0x13d406d43f98a46 0x862291c13301b7)) (q (w 0x3b9210cc27506aa 0xfe43ce45238a46 0x25d402243f990ea 0xd040f782130622) (w 0x7be55383471252 0x2adc188c34b1ba9 0x52c18b893f11d6 0x25d474680448a6b)))) (q (q (q (w 0xbac16f853510ce 0x7be0a58aa703de 0x93c4da84d503f9 0xb7c6ea839d156e) (w 0xf8c1a586070526 0x215418b8ea5127e 0x7be13a81ef10a2 0x24fc10c834b0579)) (q (w 0x1edc21a83170072 0xfe40f787b30f5a 0x176457e86788073 0x9d43f38435017e) (w 0x25ac68640bf8f9a 0x2fc3e841ef86aa 0x196c23540bf8d76 0x171446a89bd0a86))) (q (q (w 0x94c21584310c22 0x1c040cc8afd0cf2 0x9d43f386c10e12 0x7f638d85d9110a) (w 0x7f20f8c1f11d69 0x176443a81f117c6 0xe405f885110aa 0x7bc2918874817f)) (q (w 0x2fc3d987ad0f6e 0xdc07c40398072 0x28bc2858115078e 0x10d4149827910f6) (w 0x2fe38088a70db6 0x142c40783c910c1 0x33dc05f41ef8686 0x177c2868688817f)))))) (q (q (q (q (q (w 0x2fc4b38a14857b 0x193c26f43f9886a 0xfe4768829688d7 0x4fc06d43f9886a) (w 0x6c53140db8e0a 0xdc1e3401b80ce 0xb9406d44d580b6 0x178421a83f90f2e)) (q (w 0x1b9c395839a8a47 0x14d654a816f07e6 0x14d43c085510531 0x143431382950036) (w 0x36c5068a150a0e 0x92421a879703de 0x2854453401b83ae 0x75c00d8655117e))) (q (q (w 0x10d41fc87970a46 0x57425381188037 0x6c3e641ef852a 0x9bc264401b8072) (w 0x1cc41f8839a8533 0x2e5408889410a1a 0x4460a584351a3a 0xe6e5a5850308b1)) (q (w 0x1f4400d81110f99 0x373c16380be8037 0x36a05fc4350bb2 0xb1c6e780bf03ae) (w 0x2fe3e684350bb2 0x2e5412483f51281 0x2fc3e6814b0bb2 0x1f1c01c801b0fa2)))) (q (q (q (w 0x264c5ca401b8f3a 0x3c3c00d4039886a 0x283409987788037 0x23ea05fce8109aa) (w 0x6c3e340db8266 0x229c11d8dbc8037 0x286c27684eb0e52 0x216417d871b10d6)) (q (w 0x1c432a8a2305b6 0x8ec6de8e408223 0x6e00d879c8493 0x1fd41fcc0231209) (w 0x1f1200dc01b0f9e 0x13dc00d44598046 0x108e21188608037 0x156200dc01b0f8d))) (q (q (w 0xf12253c3890856 0x193421e43c589d6 0x12b44ac8bb6887b 0x2a9c0e087d08993) (w 0xebc05e41c18f7e 0x16c03387cb1506 0x13246b681190226 0x19e3a081c1087a)) (q (w 0x115c05ec7410f7d 0x19e00d80670036 0x6b60d682e710e9 0x70629686ab1046) (w 0x2a9c0e081ad10d1 0x1aac00d41ad8a5a 0x18b413481ee8383 0x28f4753847d0f32))))) (q (q (q (q (w 0x203c41e81a90532 0x6b43df81c110c2 0xeec033801b0772 0x4f405e801a80cf) (w 0x196c45b406780ce 0x6b61ce8219049e 0x15ac26f89010ac9 0x1f120e0c64f0a8e)) (q (w 0x7dc00d406780ce 0x7de355881683df 0x25540738387176d 0x12b45d38357022a) (w 0xcba14cc64d00e2 0x7ba173cc2901d2 0x110a033c0671e2e 0x156405f81ef8812))) (q (q (w 0x2fe56180db06b2 0xa74274851d11a9 0xd6405f842b0886 0x2fe5618e8101b6) (w 0x116a033c0670f9d 0x380c3eb429d85f6 0xcfc45388b11592 0x286c2db84eb15da)) (q (w 0xb6c197c65510d6 0x14b419fc71b0caa 0x6c14e813d0fa2 0x286c497406780ce) (w 0x10c44e488fc853b 0xb1c063839d0856 0x34241df857e88af 0x3b941dd82ff0cf2)))) (q (q (q (w 0x116c75385d905ca 0x116c0f8811900b6 0x16e2ec852d08ae 0x7c450081f9052d) (w 0x16c00d41f98bb2 0x1944065405b80ce 0x12143558d6d0ffe 0x32e256846f0f9e)) (q (w 0xa5a125c24b1079 0xd7c0998cf719b6 0x32c12580db06c2 0x115c2b7813d03fa) (w 0x196c24843618a5a 0x176418b8a4d1bbe 0x15e4103857a8777 0xa4c19c8882840f))) (q (q (w 0xeec103862b0c46 0xd860fc83608777 0x1c143a783bb059d 0x1f12167c5d91b62) (w 0x16c033801b06c2 0x7de0fb884880b7 0x120202dc05b0fa1 0x7f445382c7077e)) (q (w 0x286c08c845b05de 0xd8632a82db182a 0x195416d81fd065d 0xb6c1a482ce83fb) (w 0x1f440fe83610caa 0x19c00d805b0a5a 0xe440c9857e80b7 0x5b405f824a8327))))))) (q (q (q (q (q (q (w 0x7dc2968e810196 0x320205fc7db0ade 0x9346178a2b0862 0x1d9c07c8ecf017e) (w 0x75c38287070d8a 0x1c408a81f90ef2 0x115c2ec81930fb6 0x19c00d87d10a5a)) (q (w 0x4443e8406780b6 0x16e22c805b00ce 0x19e37a8e5512a5 0x21a205fc3430f9d) (w 0x123443980cb8026 0xee407a87d08223 0x64e25384d082db 0x30544718481114d))) (q (q (w 0x5b402d41fd9436 0x5b435987f482db 0x1a940b642cf80b6 0x384404401b8036) (w 0x3aa440e432f9016 0x3aa43c443438f2a 0xd5c0e043618ffe 0x1e2c40d843913c6)) (q (w 0x1e4c0ae80e08383 0x156c75482970b5e 0x255a0e0c1c105de 0x282430783890482) (w 0x156c3c58439135a 0xd840e085b102d6 0x5ae4ed8a1b0686 0x16bc2d8815d065d)))) (q (q (q (w 0x1ffc177855b052e 0x174413181d48383 0x34ec006802708e2 0x7a42138e8f0bee) (w 0x151c0be856b09be 0xa4a006c1a90c8e 0x156c3df4027953a 0x70400687c90b62)) (q (w 0x276c00d816b0f96 0x19fc02d848d0772 0x64c167816d0fea 0xf12006c05b059e) (w 0x9c31585b11742 0xbec1c68005131e 0x1f3400682cf00b6 0x21c419488be801b))) (q (q (w 0x120445f401b914e 0xcf447189c711aa 0x286c1c683930f42 0x36006879c80b7) (w 0x6b46ea82df10e9 0x244c18b86070696 0x2c0c064416b84ea 0x81a0b6c6511ada)) (q (w 0x1764313862b073a 0x92467a891a8327 0x195416d805d1446 0x52421b839a80bb) (w 0x6b635387ce8293 0x20420e0c0dd0f89 0x4b20eac8050046 0x74c010877f0c82))))) (q (q (q (q (w 0x6a42c0826b0b42 0x4b654887c68043 0x2112103c69b1095 0x2122120c8630046) (w 0x1ae2131c8690046 0x16fc6c342cf8352 0x1b940e3434385f2 0x1efa1b0c6551592)) (q (w 0x286c00d43918d5a 0x60c3e3439b91c6 0x208c01188168307 0x1a8c010884a8777) (w 0x5260368148877f 0xf16420802310a9 0x32213c6a10fa1 0x1f1c27b87bf092e))) (q (q (w 0x49a006c00d0d5a 0x22fc438874f0bc6 0x1efa21bc8a70e0a 0x203a006c45d001a) (w 0x233c01343b7876e 0x10a439a42f985f2 0x10a627a84e51682 0x22ca006c00d0f39)) (q (w 0x10a221cc87503ea 0x8d460f4457828a 0x33d44a7423585d6 0xa2463b42eb8caa) (w 0x24e2144c651020a 0x116632a8ac90dca 0x101e23a84070785 0x110418983f505d5)))) (q (q (q (w 0x2022175c0e51b0e 0x200440588051666 0x229c13a84ce88b7 0x94c30b8a7314e2) (w 0x1c142e28b411812 0x1bf438587070e76 0x193c26f87c888e3 0x13d4238448588b6)) (q (w 0xb961728cf688e3 0x4bc3ef447188e2 0x54485412f8e02 0xa4c0b782790002) (w 0x1aac42d4491852e 0x196c5924497909a 0x1844129842f11aa 0x1c5c38585c50c1e))) (q (q (w 0x144c347442f8dfa 0x1aac427431f863e 0x116c24b846b10c2 0xf641ed831e88b7) (w 0x4bc22d85d7085e 0x1c1c37e87530e2e 0x118c236431f88e2 0x1cf43a7862f0a26)) (q (w 0x67437986f90dee 0x103c54d89330696 0x9dc731831b110a 0x75c149419d8cba) (w 0x9dc0ce845b0bae 0x2a520cec471063e 0x196c28686110866 0x72c1278ab70432)))))) (w 0x1d78bc2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(3,1835093),(4,65289927318514504312086568),(6,10201145397),(9,16980287575),(12,6752080344761731047497),(13,2576175538527269862172944947855404),(14,125908377215129),(16,8892371093252379959336),(17,2089175),(18,127008962437172),(19,68726724984885),(20,123709488275657),(21,132506520821961),(22,4686036000755103023157),(23,118761551339653),(27,4764934151),(28,4990005140187978568627219251593241),(29,563005483121025065),(31,65289853491010213759819911),(33,70124560519167615516966952),(34,16948833462204113462208488191410880516),(35,4686036001306939408446),(36,13825794191),(37,8449478081103512387636),(39,77077544427636639535652904),(40,8449577165794013380660),(41,12953264180),(43,65289927318514506325500039),(45,4686036001306335322165),(46,21104030014086741649736387827320922153),(47,572010483352526873),(48,118211794599960),(51,982955220793479184595938246662),(55,3800358077694784905233),(57,255041945181172799619350069264),(58,628947897750361596845895303334),(60,959350843269849225),(61,80274080735272),(62,8449577176790337634356),(63,84121834545192),(64,314473646348316744244521140240),(65,110510113611816),(66,100609676443681),(67,14905433118057158860849),(68,84121834528808),(70,110510717607976),(71,84122371432488),(72,7969714099905477804048),(73,110510650499112),(74,110511187370024),(75,7379346223155702169641),(76,1148520721599004838),(77,74357498019799896817729576),(78,1139537709519003701),(80,959377231817392261),(81,70126220505428727356121113),(82,16980385904),(83,4685936913316292403225),(84,508963389251969103),(85,9076811512392449597590),(86,8523364146486898270248),(87,10810242428942808555524),(88,68726389776461),(89,8412152194057900466201),(90,463909248687333417),(92,69521167687169557197676697),(93,2555893129225628389310410262913049),(94,15100510272),(95,684615319927054389),(96,95118829191208),(98,1031441424602669108),(99,572025328839942191),(100,9076829532289255514262),(101,1144031411797196887),(102,69825900978223),(103,14647106630235101274130),(104,968374535534575763),(105,9076662876009137332276),(106,959350843269783592),(107,117107988783156),(108,84122639835188),(109,46733808017441),(110,1761406),(111,117107988668468),(112,1062976521021718568),(113,563012080190693408),(114,38388006963242141405921340),(119,34155733464294335283650564),(121,119989097609474187471429636),(122,900789752046477365),(123,65289927183382874245963879),(125,824242854582886440),(126,139652204839009),(128,609138438975003871652071530521),(131,968374534258720808),(132,69218936232256553249595444),(133,8523364149785433153576),(134,55313042283376089710125129),(136,139646433460311),(141,569517405213601089508321861672),(142,572017632325853206),(143,1062975420302393508),(147,1576312652513853518),(148,9372053975568166846516),(149,76775645023141755612676297),(150,1835220),(151,2140070039669958869017),(152,70126220505415531740192793),(154,3800421132488084480022),(155,571992890830880815),(164,74356870952060642312527889),(166,31131795408129440671145988),(167,571992890965155888),(169,68010047306130069816221736),(171,70126220951342271513641092),(172,8892371093251708624936),(176,1015895),(181,172884047721936259633470124597180266618920),(182,1031448024156119223),(185,103366039732276),(186,95118829854760),(187,125905692565544),(188,90718635196456),(189,4990042282926429514364092131991689),(190,1040457422299242536),(191,125905692565556),(192,125905155432500),(193,8264713370898394423321),(194,1835133),(195,571997214338024133840788168744),(201,21104009731681974549867625990418956328),(202,571987392802971655),(204,495452588758982663),(205,4685959439013628117054),(206,144431347846536843695560861304244216419909580024512537),(208,100617059360808),(209,69521204589664903401627795),(210,9076883578784056729640),(211,100616522227752),(212,127005875298344),(213,74357498236005668642414632),(214,16175079548),(215,1085494519158989007),(216,76775312950215533928046745),(217,819750800901324841),(218,74357424376948135702872105),(219,70126183859667699789512744),(220,9076829514694921470004),(221,4685936913317500477465),(223,74357129229057801099329671),(224,1032278),(226,2535578529552997117917126090424328),(229,572024226576769071),(230,7859132685512864088088),(231,77077544360071099111907368),(232,792724804889280552),(233,1044931881714614312),(234,100064014549046),(235,2576173062949349107956895973761068),(236,1044931881714384936),(237,1044931881580167208),(239,18438148129687273660932100),(241,97867541938228),(244,1040457421293019176),(247,432397796801871943),(248,62129789444141),(249,20771662135726167583965475826318131249),(251,1013427572224737344),(252,572019281995669549),(254,314474553079777616893267329077),(257,314474553005990649944881946668),(258,38083524775852071021019158),(259,1139543211238211670),(260,8523368657784918974599),(261,70126147164345635039248436),(262,15033565217),(266,33854018585804027250221100),(268,4685981945464275509295),(269,33551454891329966674599942),(270,1013427577325887670),(272,1783494176009527342),(273,77078282337941882249027756),(274,824256050333138984),(275,508967235394977837),(276,123153624596567),(277,328789163828887577),(278,4381532852988701921359624315895862),(279,123709488177236),(280,563017027993190445),(281,527407191676933730896196476998),(282,571992890495377453),(288,126452293746774),(289,562985690569449504),(292,4686022496002326732808),(293,1013426472713093184),(295,572008833413980207),(296,8412363884684957745217),(298,37783101264014815430705177),(299,9335137995816191041589),(300,106114751782952),(301,97318524297256),(302,9408924972107942797352),(303,6751837129488111837209),(304,106114751766568),(305,138546921832534),(306,631419243914247312285203079208),(308,106114751537192),(309,132504104607784),(310,132503030603816),(311,76775645023141755612487720),(312,1557195079943776963564925630339763399852693563626738548776),(318,594280739471172763566899650624),(319,4612194985113899450414),(320,12282388532),(321,12550823988),(322,12013690932),(324,968380035039068307),(325,824226905892225049),(326,38386088290167302222250009),(327,3578961118363446878225),(332,69823768085969026909806617),(333,9076766462650870865972),(334,309501634506926831462938378244),(335,9076667382909312073768),(336,846774597487591476),(337,103365100077108),(339,628946084029577262529404018834),(342,314474553042879642188718202902),(345,57733181580107307199561768),(346,104465886920854),(350,572024230469443663),(351,8302034750497833033873),(352,1031386441974095889),(354,33539064520726),(355,572019281995890735),(357,1837530776884461600),(358,10134233113),(359,70126220757639103253241896),(360,69827377741871),(361,74356870965628623182307368),(362,9076662876008936013876),(363,216195324518277127),(364,74357239914028594649202823),(365,563017031214342189),(368,572025878663061551),(370,483381),(371,38385793097221177853812740),(373,2576175538527269965763983452897324),(379,16912924725),(380,8389042221),(382,68724711727150),(383,14942191492716252307462),(384,20937876514611511250264157367522656297),(385,1031430430359216180),(386,572013784035090505),(387,594281042772628935630511308840),(388,6752071343057886617641),(389,972894631594500148),(392,2068959301668795535373010177687591),(400,38083524748825525051768854),(401,68726725025851),(402,7969961814378463568007),(403,1044926384022028328),(404,33854018585813373099032620),(405,279796514173028361962302676998),(406,69825297276990),(407,71333338710752372277559336),(408,594283158466672309414565298359),(413,2576138397605417973879515526840364),(414,5167980614),(415,38388006967742443907711029),(417,572025878931218477),(420,572025879065534511),(421,34088551882759),(422,8523395679382884524164),(424,56630687965263),(425,238718269719232517),(426,61026586763311),(429,4058747614811174461495),(430,2072790),(432,572025875307241480),(433,562985690569318417),(434,302088200883787143912926838834),(435,8523427196324475748404),(436,572025875844210733),(437,5132058763326553974796694338666568),(439,11953940565911115702309),(440,103366375276596),(443,7933059328928937869365),(444,76473081517822177854128181),(446,1753173),(447,314474553079719074496963362862),(456,16175079488),(457,572025879065714767),(458,454910296508080181),(461,314474553042879621847014875182),(462,4686031508153813434415),(463,8302007727799080788020),(464,314463066513378650913555816466),(467,9076667379610442629286),(470,76473450461718548888232124),(472,37480722248666069948809260),(474,38388006747047918077124654),(475,117659959001142),(477,105561572687936),(478,4686036006804967317569),(479,72846303896838803441762344),(480,8301994206005082398760),(482,123153758814294),(484,8523219990610918957096),(485,132506789388328),(486,574473397201542205999301558324),(487,563012082606809141),(491,1031427681042202664),(495,224306412503116),(496,117661972824128),(497,4686036000755102965813),(498,1823997984950714393),(502,55312968442330208312623145),(507,1040457422434017446),(508,17114833109),(510,118209782145048),(511,4686035997457977614398),(513,12819341489),(515,572025877454987332),(517,4169319985165457760281),(518,14905541237433698803765),(520,968384434159108228),(521,69521204589664903871520921),(523,1013428127551135879),(524,16783207357379011348564428296804253702),(527,8302007694811517296680),(528,132506520821832),(529,126458199507046),(530,14228103265),(531,16175079550),(532,1824027674583572512),(535,1416266118938264108094714141724578874019643432),(539,21104029989330661426738261161429811244),(540,3691421741),(542,135804115271734),(543,1139528366354497600),(544,572025876515356719),(545,432397796801888332),(546,572010483889397785),(547,46196027622608640038666204618059489286),(549,123709689569425),(550,123709689569481),(551,20937876514617858110839654367917080617),(552,1736829),(555,1824027674583572545),(556,4686036000204541780009),(557,39548447686694713032235770671746433064),(558,4362510361),(559,125905154768936),(560,508967236401487889),(565,1071983720276615208),(569,90170222338100),(570,69827377619015),(572,9371981886631671308327),(575,123155503390753),(576,56629546967087),(578,589329277929509953970140266536),(579,968391030826278952),(580,6752071343057886674985),(581,138550679445557),(583,1031448024693006549),(584,48522460603633246501417096908206571545),(585,116558434115608),(589,47834259382294),(590,64986515060298955814387752),(591,132506789158952),(592,70126220946839223790018693),(593,999917878962077846),(594,8449622213886928674969),(595,4169356017261548478489),(596,572010483352526901),(607,9076766458802043297844),(608,4685981937217938071569),(609,572019281996005446),(610,12952436760),(611,1031448024424554697),(617,1393950400650569285392232411904550659040813074),(619,314474552268048816757071593516),(620,69823915430190760080146472),(622,9372031474061093404744),(647,1360485669730347099899032106072221965416079364),(650,97926681120450758465617924),(651,747687701385641993),(653,8892371075657509290024),(656,314474551308696521685982322694),(658,778600532898815193555166843375588462545539960122514653188),(659,8892235973168259457064),(661,55529028624425),(663,314474553079750609041143316524),(664,8523364150336397279385),(668,1013430326977044532),(670,9076694401206528942132),(674,4686036006804833083445),(678,4362559541),(679,55531981676597),(682,2072663),(683,51682885181459),(686,9408911450314413629510),(687,968384431541919879),(693,128108608659496),(694,128108474212392),(696,88255274419400942658322436),(697,968374536339898420),(698,3800475183379724541977),(702,125908376821832),(704,132506789404712),(705,391851654649405462),(706,35738289045529),(709,8485894127209840713753),(710,8560329705973257527336),(711,463926291520200745),(715,128108608430120),(717,1080992019110232105),(718,8560320698773867495464),(720,8892375584755567099944),(721,7084238830028674629696),(724,1824026575072084046),(725,77077913371533558714646569),(730,35737685008401),(733,17593863954439),(737,572019282331172911),(738,37480722248663321169739820),(740,959370087005102132),(741,8892362092100639424552),(742,1040435979809374248),(755,79169199546393),(757,21103969142100037119945102567420575788),(759,30226281761146573642842116),(760,463909248888594464),(761,11953940566461274193924),(762,72846340961486832418758792),(766,65289927034751441219412030),(772,4649011904371877355596),(773,968374537145335961),(781,563012081197359145),(782,9076811512392852299977),(792,15101075582),(795,972894631594500230),(798,609136623999638260204197675048),(802,65289853261284845751672892),(811,391843406902665221),(817,747672308222853157),(818,7969952790685863157800),(820,1148555906574876724),(821,9076816018191838306356),(824,314474552710833739215743172652),(825,508966136890007593),(828,279807697290302658488111005712),(832,572019281995743270),(833,609136020532996767301737037958),(834,1148550411634647206),(835,571993588077164205907767263272),(840,563012080190693401),(841,4685972942113311342617),(842,106115557081140),(843,495452590437032015),(855,8449581681490282053765),(857,14295203927),(859,213856219611140),(862,1787951593732325385),(863,626466878298031200566765748248),(864,213858904293420),(865,222652312633348),(867,21103786568223535939442643953273323524),(868,1085494519158644788),(869,21762140573662811898560516),(870,34155733477830425617817632),(871,3350793),(872,1819489987813892140),(873,572025879736918069),(874,628946084029577262529404018841),(875,3186967),(876,572019281995980887),(879,7969952807179208827016),(880,3350807),(881,88255274419400942389862404),(884,3219749),(885,3252517),(887,3350821),(888,69823399006939383589814312),(893,1031424929914322984),(894,216057927548972),(895,14646976032994075500562),(896,217707194990636),(897,213861052039244),(898,222105241501740),(899,224854020571180),(902,1130522268155822230),(903,4686036000755103006775),(904,216060075294796),(905,567522276753776686),(906,572019281593229374),(908,8892371075659052679208),(909,8389058613),(910,8302034751047790174353),(913,84122438541352),(914,3252549),(915,3318085),(916,21104030036376312445122396702735024172),(919,3252551),(920,3318087),(922,222657145061452),(923,218259904036963),(924,217709342736460),(925,224307217989731),(928,15101075580),(934,1148550411634647175),(935,3318111),(936,968384433085481113),(938,562979093835259945),(939,7969817686545534189713),(940,572025876515348512),(941,118761551454356),(942,59380406329385),(944,4612194980715181809705),(946,1837537373954097228),(948,8892371098750474723463),(950,2089338270595290063989420543066116),(951,959377234770149510),(952,117661972742198),(953,959367336950964276),(954,74355690216353873346920480),(955,6752301054681798467624),(957,8892362091551219982469),(958,35737685065760),(960,508967237811183693),(966,12886392885),(983,5608247083309310836769),(1001,968391031363395636),(1002,4612194960923569856553),(1003,3542202753600629358668),(1004,572017630178107414),(1005,4685936895723972141081),(1006,37783101264014817041391641),(1007,1787959292192882713),(1008,4612194985665198825513),(1009,69521167687169556727668870),(1010,138542827626549),(1011,572013781216280623),(1012,572010483352567863),(1013,309518863433985402392948359212),(1014,309519165960628739777614954540),(1015,549493036447866899),(1016,2089045),(1017,17114603632),(1018,2089172),(1019,1044961018638082147),(1020,65289669010055928600780935),(1021,72846304000439192561197189),(1022,4685968447311387877414),(1068,563012082606710825),(1077,69827377856565),(1078,9408870908021692596264),(1079,7969952822025031721012),(1080,69827377741886),(1081,139652339761278),(1082,4026982453),(1084,463922444504735766),(1086,21103522817663573781386730943262277636),(1087,623994323872435739229776412712),(1088,47832447057945),(1089,572024230469492798),(1090,69826370822199),(1091,572017629976780822),(1092,37782621459499023270739972),(1094,74357461333504272507281448),(1095,74357461126256217551077401),(1096,4362510386),(1097,1135032458006765621),(1098,60480052568134),(1099,104465886683271),(1100,139100905914420),(1101,4686036006802416959543),(1102,17531453764976303055044633),(1103,21442154643463),(1104,977365238222078024),(1105,7969682573058013659200),(1106,40878588658345834333469803795362250777),(1107,2361467000100808409132),(1110,16911884341),(1111,69823436044574059461533828),(1112,69827377872990),(1113,3691421732),(1114,9408879915220948164648),(1116,15101075568),(1117,1753300),(1118,572024230469533743),(1119,69827377872958),(1120,572025879736918076),(1121,4095609582160590848076),(1122,70126147164364328548991125),(1123,959382182505267252),(1124,19647184638773545622773764),(1125,1135039063399112893),(1129,69827377897573),(1130,3320765255823988736044),(1131,77077913330979720786182196),(1132,247727119315296265),(1133,117110606028852),(1135,118211795427380),(1136,1148518522239320087),(1138,37783101318059662709833774),(1139,117108257234996),(1143,2064608),(1144,140200551833772),(1145,8449622213886123122823),(1146,10268180532),(1148,574473397053909695616869638196),(1149,46733808074805),(1151,1581168),(1153,2535603291679657116643798167175212),(1154,16980295893),(1156,139103255052384),(1158,100615582834820),(1159,16979460160),(1160,55529364168745),(1161,571992890495352870),(1164,33854018585810625662386222),(1166,572008834085085222),(1167,1135012663509049397),(1168,76171182117838041390915780),(1169,10134659209),(1170,76171182117838041390874820),(1171,1107986125392363572),(1173,30226466255621554296102916),(1174,563012082606768164),(1177,34088551882790),(1178,495452588557656105),(1180,454892702644117542),(1183,571992890495377446),(1185,62129655373872),(1186,8855464076159572877366),(1187,1842040971433844782),(1188,4685909891719534927897),(1189,563017031214399533),(1190,572025879736737840),(1192,562992838267486252),(1193,218254266122244),(1195,38085258954455229361668140),(1196,10133700633),(1197,8412616117598292582454),(1199,124807187562548),(1206,65289853238766847614820412),(1207,959370085729984564),(1211,274853519207739438184538759212),(1213,30240126844950),(1218,74355690090206354200764448),(1219,109953914503193),(1220,3800358072196287201305),(1221,9224480046622218576019),(1223,8389042226),(1224,999917329071923353),(1226,1026890542418370613),(1229,963875881762865213),(1230,562985691106353184),(1233,68723839205401),(1235,1085493418036633764),(1243,8389042212),(1244,1040455223679312073),(1245,972895730301067411),(1246,55528894382085),(1247,60480052568102),(1248,972894630654926900),(1249,1107994922022486151),(1250,1144046262788087982),(1251,38387490413869084560539692),(1253,14646994047940528488452),(1254,1148518522240204950),(1255,972869339471618183),(1260,345767763420896643920313983711795510304774),(1261,3763527634444456624153),(1262,972895723387936791),(1263,972865490711134341),(1264,572019281391935567),(1266,609136625549358370994986082329),(1267,30226466282644251840389124),(1269,103366039478324),(1272,9076811514592278274198),(1273,463918595878494230),(1275,124805576818740),(1276,122604070346814),(1277,572025879736934494),(1281,98417364869254),(1282,1031443076219510932),(1285,4686036006805437079607),(1287,495452589698654246),(1290,572024230469304367),(1291,1139516820878950452),(1293,8389091381),(1294,8523368657785120546951),(1295,38387564164811084083363872),(1297,62127574949896),(1298,1139516820879081524),(1300,117108257235078),(1301,572019282331623472),(1304,117107988676660),(1306,72846304040972138493051015),(1309,1135007166018068534),(1312,84122639843380),(1313,4612194980715517452305),(1315,250093509938992619872183500836),(1317,77077913371533560258347208),(1318,572024230267854903),(1319,824242854582960260),(1320,959364588171894836),(1324,139653010940109),(1325,968391031362986036),(1326,64380760554111020678324294),(1327,118209782268051),(1329,508960089106317320),(1333,1787959290313760772),(1336,69825498669118),(1337,1837530776884428881),(1338,571992889958408224),(1340,135802303840308),(1341,1144046262788145343),(1343,2064481),(1345,3173083187703512612868),(1347,4648863265240792809516),(1350,1031424930250530868),(1351,508942496047636512),(1352,1736801),(1353,67706967008232606685118516),(1354,37480722248671019093557292),(1355,30238717452307),(1356,237713202851774116047855476780),(1357,34088551653395),(1363,247727118711201797),(1365,454889953395154949),(1370,1040449725718405270),(1371,69822679752751),(1372,88859811120687052333850660),(1373,572019282331312175),(1376,631424986976031819071848169606),(1377,40134926139417),(1381,16980123760),(1382,959370086669557812),(1383,29017540449518823783596048),(1386,22542136057873),(1387,314466089750377500406322790441),(1388,30239321432071),(1389,70126147164364874680680500),(1390,8892375604550803234868),(1391,116009483796532),(1392,46732801024005),(1393,33852284393686771224117264),(1394,1040453574143418569),(1396,33854018585804027250196524),(1398,38388006891177951707627582),(1400,572025877454987272),(1403,46733271146501),(1405,22542136057861),(1408,4685936913316963606569),(1409,118209782145156),(1410,38385424153325907137044505),(1411,572025879736991852),(1412,70126220946838673564442760),(1413,140202833797333),(1414,59380540940324),(1421,139104395182176),(1430,7969961829224622252167),(1438,463893304023654407),(1440,1824027674583752780),(1441,1783495277937418316),(1442,37936372719621),(1443,563012082606932016),(1447,486444291670548557),(1452,72846340893919642727358599),(1462,56631426162767),(1471,100616454529047),(1482,508960090515644448),(1483,7969961822626344386713),(1489,463918595744276548),(1491,123709488275652),(1499,9076770979996407218326),(1508,1031448024021876937),(1514,6509764630),(1521,4362526773),(1526,8707908163812835532964),(1527,1139548160047816892),(1528,9076770979996205965462),(1530,572025878461554743),(1531,9076798002144061571207),(1534,68723839262773),(1535,9335137996365948010660),(1537,4686035998007800373303),(1539,118211795853513),(1543,35738289143833),(1544,68723839320089),(1546,572025879736934462),(1551,571992890830938160),(1554,563017031214440493),(1555,571992890495352854),(1559,508967236401635369),(1561,1040449724912705683),(1566,72846340934460285912645768),(1576,7969961814377993674887),(1582,463901001746030614),(1583,1112516666678870180),(1584,9076694401208206639236),(1591,4612068867280560570412),(1592,1040435979809603750),(1593,1148550411634647238),(1596,38386715538020300621275180),(1604,8302034750497363517593),(1610,4362280982),(1619,1004372544080191591),(1620,572025879535558743),(1629,122609573044256),(1632,123709488275604),(1634,47833453633555),(1640,47832447000584),(1647,4649011904371877331020),(1658,38386900045993434027507756),(1668,17531416839961858464342022),(1669,123705863905296),(1672,436896997912944708),(1674,495452587550908438),(1675,572013781216305199),(1677,55528894382121),(1680,572024230469533775),(1681,55531042127945),(1690,117111478493317),(1691,391847256133115929),(1692,572025878663061566),(1693,963883583378350217),(1696,391853303446970393),(1698,3800484190580187258921),(1703,14905478154053365456928),(1709,3800421132487614603289),(1714,7969961814378463568008),(1715,53329065615377),(1717,391851654649405465),(1718,123709488275589),(1722,55531914371117),(1723,31131795439656287464644612),(1724,1144053406526062688),(1726,436884902143983641),(1727,1031444175731146949),(1728,968378385771577497),(1731,69827377856572),(1732,222105711386670),(1733,4686036006804967137335),(1734,162179173105668),(1736,34156176249234388490338350),(1738,139104394936384),(1739,17531453733450004876681220),(1741,549493033964593171),(1742,172880058922299996417120099891054009958404),(1750,454917444138770437),(1752,69826370871355),(1754,8302034750498034753696),(1757,360328106927792153),(1760,508942496182009897),(1764,571987392802971689),(1767,62129789599789),(1768,14905541230836763295776),(1771,270245117787709446),(1772,68727060938829),(1773,52232104517700),(1774,1819524072808636460),(1775,572019281995808830),(1778,67627347927078),(1781,56631426015279),(1788,47831507476487),(1791,8560329707621518287023),(1793,62128782958640),(1801,563017030409134125),(1804,572025877991931983),(1805,100061396803607),(1807,68726724984891),(1810,88859811120683203371794438),(1815,2064469),(1816,138551350698048),(1817,1040457422299799716),(1819,12953026656),(1821,35737685041193),(1822,38386715538020300755558444),(1824,572024230469156911),(1825,12214345781),(1826,4095641094161963606038),(1828,68726255165481),(1830,6752310062980900307046),(1831,2515298598248603998723620597235756),(1833,55529699713065),(1836,3557064737),(1837,508958989997170729),(1839,1639378441399468076),(1843,391835709717291015),(1846,68723436593188),(1848,30226281806193013062418436),(1849,30240126869509),(1856,3557138473),(1857,16979329088),(1863,9408884439714383716527),(1867,1013416029232005144),(1872,328789163828887559),(1881,314470926228392185669124931588),(1883,2069028632356399463574783756935207),(1885,29140413915141),(1893,47833118335001),(1895,3557064723),(1905,1736791),(1912,69825095983126),(1913,1040437629076996246),(1916,53332152868889),(1918,125348016988201),(1919,116011228913830),(1921,3800452665382795665449),(1922,139101174472756),(1927,53331213230105),(1951,4685981958111276490793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27143de81e90f91 0x18140eb87cb090a 0x75e0ce820f0cfe 0x184470183ef0fad) (w 0x8662f08ab70432 0x407cc0f906a5 0x1ba4370816f0006 0xa54289874b0ea6)) (q (w 0x86422d86030802 0x31c313865b0d1e 0x83c2f081d7073a 0x67633f8605033a) (w 0x2f544de81df10e9 0x2d0416541d784ea 0x13d417287070e0a 0x227c4bd41df827e))) (q (q (w 0x22cc43a852501da 0x66a10cc275137a 0x23546c8851307e2 0x66e17287070ea6) (w 0x1a3218fc5bb0225 0x66c1edc65b099a 0x177c0cdc2e5114e 0x7de0fb884087df)) (q (w 0x340ce821907dd 0x11f428043ef83be 0x101414a860f0aa2 0x1a2c34786270c4a) (w 0x1d2445383dd07b2 0x66e0cd82e50e0e 0x66a1eec24b106d 0x6740ef821907de)))) (q (q (q (w 0x272c5a14219801a 0x93c18e8195137a 0x10ec230419584ea 0x1b3c4de807687df) (w 0x1c5472083df0c4e 0x1b3c370844680ef 0x1dc109861514e6 0x2f542728119063e)) (q (w 0x1e040ca83ef027e 0x2b943e040778bc2 0x154423e83dd0f96 0x140c0fb84050c1e) (w 0x16cc5a7860e832b 0xa540ca87d68427 0x196c3478213033a 0x31c31386230c4a))) (q (q (w 0x8642f08077073a 0xb2a0cac00d033a 0xb943838957081e 0x10ec129419d827e) (w 0x1bf430786110e16 0x84e27a82e50b8a 0x212c41983f710b9 0x84a10cc69f0352)) (q (w 0x297c0c3419d833a 0x1a7c0d4884b1066 0x61c0eb81d4830f 0x98c120819d0a96) (w 0x7dc0118d78833b 0x2a9c365421384c6 0x3b4074813f0232 0xd5443a83ef040a))))) (q (q (q (q (w 0x864074c1d504ea 0x84c0ce82630482 0x152c0c380e881db 0x674131824101da) (w 0x1efc00681950426 0xc5c188893e81d3 0x61e2268b0881db 0x24ca0cac54d1139)) (q (w 0x21d40ca83390622 0x8c42141958a9a 0xc07c419d90ba 0x3a622e80e88007) (w 0x20b421180291071 0x81601487c081f3 0xc7c5538a9710f9 0x9d409f81d705ca))) (q (q (w 0x13d45a141d79166 0x75c127813f0fbe 0x204c010880083af 0x205a127cab50433) (w 0xb3412742cb9596 0x343e681d70596 0x1f3c3e180e90f96 0x1a9c3e341d789e2)) (q (w 0x204c3558828849f 0x93e12787ce8597 0x8640c8021100d 0x3a43e681d7049d) (w 0x256455a41d78382 0xf4465d84aa849f 0x11f416e8357075a 0x2a0c13c80c30526)))) (q (q (q (w 0xc7c02a8ae101ce 0x93c3e181190226 0x1f043e783a30b02 0x1f343e587c5087a) (w 0x462127c14b00be 0x2c2402a80930bce 0x21442cb89b9089a 0x1e42188c82f108e)) (q (w 0x74c13687990d4e 0xd140a388b302ba 0x62416f80ed156e 0x9d418b893f0526) (w 0x51e01487c681db 0x12cc2fa89bb0119 0xe8c2c087bd0f8e 0x3b43e283110f82))) (q (q (w 0x93c3e583110b02 0x3b60eb80e9001a 0x93e423802310cd 0x2a5c18a828f0d95) (w 0x2a9c08c8195063e 0x223c0ea41958296 0x81c120864d032a 0x3b4131824f1636)) (q (w 0x3a6074800d03ae 0x3b641780291075 0xa9a0cacacb1029 0x13ec05741d79376) (w 0x3b3c061816f08fa 0x4640198ae11506 0x2fc07440af8226 0x3a600687c0817f)))))) (q (q (q (q (q (w 0x1ef2103c439017d 0x12bc08a80550d0e 0x1efa136cab501ce 0x6a42c68641074e) (w 0x165c32681ed0f7a 0x3a422e87cb0746 0x1f1205fc207017e 0x2fc04ec423013a)) (q (w 0x26474781ea817f 0x2660d4859704ca 0x213a05fc0bf0f9d 0x6f43558119027e) (w 0x5941738b05103a 0x81e24682411166 0x90613a8ebb05cd 0xa3e55a82cd028d))) (q (q (w 0x3aec1728d9d17a9 0x22cc56c852b04ea 0xfdc0c48b0485bf 0x206c355884c85cf) (w 0xb7c459852b05ce 0x90407480bf040e 0x10e424681c1017e 0x9e468d8a94840f)) (q (w 0x170c30a8a83085a 0x139457d823b0bc2 0x4fc0ef84f5063e 0x13c40ca824197aa) (w 0x11741478e83091a 0x81c3e580e9017e 0x1946c642df81ba 0x9140e48ab905ae)))) (q (q (q (w 0x206a0eec15f03ba 0x7ec3ae82459596 0x1f340ca8257052e 0x57c767828f03ba) (w 0x2fc3e580e908ba 0x2743e782df040e 0x2364668409d8f9e 0xe8205fc0f112f6)) (q (w 0x3a6285814b0aae 0x2f5409f8afb01dd 0x1dc72785c281df 0x7e40ef82c7019a) (w 0x3404e84f509ca 0xddc0ea4077921e 0x155403b81c082bf 0x4c3ed81c080ef))) (q (q (w 0x77e740824083bb 0x4c04e807703ba 0x81e565881283f7 0x346c066827715c5) (w 0x244420c8d751ace 0x2cf47678b0d07e6 0x9140b3858f0a86 0x7ec3e682070056)) (q (w 0x3404e807708f6 0x7ec0af883283f7 0x1dc1fc81dd0026 0x4c3e2800d013a) (w 0x1fd43ed80fc82bf 0x77424681de83bb 0x7ee04e807702be 0x57c0fd84f10329))))) (q (q (q (q (w 0x3bc0ee81de832b 0x12340ca81c081df 0x21cc0778aca832b 0x57c3fa819507c2) (w 0x1de22e809d00ee 0x4ba077c1470595 0x9d421c87e705ca 0x31c0f7868e825f)) (q (w 0x2bc4df88951a12 0x13a427d81f5138e 0x2a0c13c8ecf0526 0x2b8418f811305ca) (w 0x1b8c14a40af8232 0x4cc57b40c78bde 0x10bc1f58678828f 0x2a520afc5d903f2))) (q (q (w 0x188c32d8b6d07d6 0x3341ce82c70b86 0x170a066c1f902be 0x26fc0cd85510422) (w 0x7e40c98295019a 0x36c09d890f0bb2 0xb94097848d015e 0x17ca057c0ef07ba)) (q (w 0x1bb435b87270186 0x92a063c0c70dce 0x24240fb80050026 0x15fa057c0af019b) (w 0x13ec4e3892b0ffa 0x4be061847d09d2 0x18a438285e50af5 0x5340978e710d86)))) (q (q (q (w 0x44c08c831f15f6 0xdb2097c2e51d02 0x229c393833b07b2 0x37941ce414d8e0a) (w 0x51c2ec814d031a 0x123409780db121e 0xf741728e810fb6 0x36e05780cd01de)) (q (w 0x39646bb876d1271 0x150c6d68d1b1d9e 0x3a0417280db02ce 0x2bc06680ef07ba) (w 0x36e10983ba815f 0x2be066848d015e 0xcec34786230d2d 0x2ba066c317149a))) (q (q (w 0x274006807708ba 0x2b8401980c680ef 0x20aa04ec1130232 0x2be412880102da) (w 0x20cc42a8029107d 0x1dc3e740c78046 0x29ac01a897a80ef 0x88450d8045053a)) (q (w 0x9b43e2403590ea 0x21c4538852e808b 0x209c011883281df 0x9940bb8e32825f) (w 0x13dc03b40998132 0x5363fa883e828f 0x1d920afc56d17d9 0xd4429b417789e6))))))) (q (q (q (q (q (q (w 0x31bc3e1418d8a12 0xd60e580348327 0x343e580450f81 0x19545538034808b) (w 0x9e46cd403585f2 0x274570854f1506 0xcc01a80450f86 0x1dc32a81130232)) (q (w 0x702019c00d0382 0xd60a38077067e 0x1d9c36b86ef0921 0x20b2022c5c10ebe) (w 0x36d204ec8270432 0x140c04e802108a6 0x13ac576821f1162 0x1c6c6c3839b07ea))) (q (q (w 0x1f343e581c105f6 0xcc09c80350f8a 0x86006814700ee 0xaa42bf8475072d) (w 0x103400083530e62 0x613a87e71112 0x1ba4370800302dd 0x18ac3968733052a)) (q (w 0x11d401b8deb072e 0xbe400081fd076a 0x176458385b1182a 0x19c402240018382) (w 0x1c6c6c384eb09fe 0x450d82f905f6 0x1dc00680210382 0x57c2e688568003)))) (q (q (q (w 0x17343b84003865e 0x45407380031072 0xc3c375816f002a 0x57432a87290e72) (w 0x18b427f8e190b5e 0x263c4db8d871182 0x276c26b848d05f6 0x3d400282f91436)) (q (w 0x201c04c87f48007 0x213c414881910aa 0x204c3528832802b 0xce352885c8043) (w 0x5742d785b102be 0x1efc17d89b7004e 0x54002814d0042 0x204a001c9db0006))) (q (q (w 0x22e43df40159172 0xc01bc7c7006b 0x40a38077001a 0xc6c1a9850e8007) (w 0x3c42ba8d1706d2 0x11632a82751a6e 0x125431583530ae1 0x1bac38381fd1bd6)) (q (w 0x16c439c83df1436 0x27ec16d8b071bb2 0x195460a86d90bb2 0x11601b80450726) (w 0x238424d8cdf0931 0x9cc31684eb09fe 0x20cc4008099931e 0x217404c8944813b))))) (q (q (q (q (w 0x16bc2d8809d02be 0xbec4db802702ba 0x1c6c002814d0c0a 0x54414409d808a) (w 0x215404c8806802b 0x11438d809d006a 0x1dc00680010006 0x1f12000c45d028e)) (q (w 0x1fd43e840038052 0x3400187c0808b 0x31bc126894c8007 0xa5c22081670fd6) (w 0xbbc27c82f90a9a 0x75a04ec7c30133 0x396c22141478746 0x17644fd84371bb2))) (q (q (w 0x1f2a0afca1b05f2 0x12cc33f87c9028e 0x15140af87bd0c0a 0x2743e2852d006a) (w 0x1dc00080030f86 0xa740de8b04806b 0x39cc0e5809d9166 0x432a82f9006a)) (q (w 0x177c289403580ee 0x21c445f874f099a 0x110a0a3c8a70e0a 0x17844a688b11bb2) (w 0xbe400a81470476 0x372404e40159436 0x5404ec2f91ce6 0xc01a88250132)))) (q (q (q (w 0x1dc000800d0a5a 0x71435e82208007 0x59c22c89111d9e 0xac3e38d670f92) (w 0x5650d81830f9a 0x9e406181fd06c9 0x1cbc4a98113072e 0x37642838b430a66)) (q (w 0x285403280591162 0x3bc45383610bc2 0xaf442c8a1b05f2 0x60c00a87c70caa) (w 0x10943e34015813a 0x1dc0068001002a 0xe00687c10006 0x6c26b85bd0ce1))) (q (q (w 0x11641a1875d1cda 0x148200ac1670076 0x22e440d401b85de 0x1faa01ac7cd0056) (w 0x117401a403b85f2 0x1940334015802a 0x305439d87ef0d86 0xed438287070e02)) (q (w 0xb6c6fc801b1436 0x376456740358caa 0x178450a851100d6 0x135c01a82d10492) (w 0xb6c6fc8a1b0036 0x14b400a88590caa 0x278470c4015817e 0x54771401b8a22)))))) (q (q (q (q (q (w 0x1dc00080030f82 0xed469c4015801a 0x1f1c17080e9013a 0x403b8003002a) (w 0xb6a00ac1c10007 0x1f3201ac7550c4e 0x53472487c90056 0xc00a87c1000a)) (q (w 0x16600680770002 0x5742d7811f1791 0x1f241ba89b7004e 0xbec002814d10b2) (w 0xc00a800100ee 0x61400687c100b2 0x1dba000c79d00ee 0x127c0468c3d146a))) (q (q (w 0x11dc30e40038972 0x12cc326812b054e 0x31744ee8934801b 0x1dec1d940159e7e) (w 0x211c28d890d01fe 0x7a4446841d0f8e 0x9e000864f08d6 0xbbc148815d09b1)) (q (w 0xf8c3df405984ea 0x123c1a640658d5a 0x2f8c407406782fa 0x1ae35686a71042) (w 0x27642c485d71109 0x8d449f834b0312 0x1aac40f8077862e 0x1ac127880d10ca)))) (q (q (q (w 0x1ae32680230a8e 0x2362c080950be9 0x40ac83e30f79 0x8245148cc08133) (w 0x27600084b508de 0x200440483951005 0x2f8c0008159011a 0x61a046c391013a)) (q (w 0x359204ec0950b2e 0x1f3205fc3250de2 0x1f1c3e587c5011a 0xbbc46087c8811b) (w 0x2e5c13882b48187 0x40c52f841f0c16 0x425a80230352 0x2764dc809c81d3))) (q (q (w 0x181419a80e90f79 0x3be3e287cb011a 0x274077816b0f81 0x404687cb0186) (w 0x55405f40c38f8a 0x2fe00084b501d2 0x23406189950179 0x2302046c7c501ba)) (q (w 0x5d400740c385de 0x98419881d1075e 0x3bcc3208a7b0e46 0x42c3058d8114be) (w 0x8c0d48103015a 0x2343e340ad8002 0x26604c87cc811b 0x22e440f80650ffd))))) (q (q (q (q (w 0x15ac013806b0132 0x1f2c3e887c5011a 0x1ef2013c7c50046 0x15ac0118077017e) (w 0x1f143df85470c9a 0x1d0404680270c0a 0x1f14046806708a2 0x1f1406e87cb0002)) (q (w 0x243428d40278f8e 0x2c3de80658002 0x3fc31b40038006 0x40d4851b1dfe) (w 0x20041a182ea8017 0xb4187800b1012 0x1f1c25d82ef0006 0x4c3e780270002))) (q (q (w 0x143e187cd004e 0xbc1934003804e 0x6a428d890d0112 0x160400087c70976) (w 0x2c35687fe8017 0xf0440f400b8f8e 0x43e3800b101a 0x146c07d85a08017)) (q (w 0x1dc41f085810352 0x1234001800b1076 0xe0138001000a 0x9c00983e30f9d) (w 0x1f3400187c70722 0xe01380050f86 0x2e00083c10f7d 0x1b4c3e7402d8f7a)))) (q (q (q (w 0xc01380130f92 0xe01380050f86 0xbe000825d0fa1 0x1f3401786a11021) (w 0xc0a680130fca 0x19e01387c7000a 0x1f3c3e48a430f81 0x224c033406b8f06)) (q (w 0x14001814d0026 0x5340168067804e 0x9c3e38003000a 0x1de38d8110805b) (w 0xb403b86a5123d 0xc0a6801300ce 0xe01387c7000a 0x1f3a016c17d00c9))) (q (q (w 0x4c01687bd00b2 0x762016c003004e 0x1d420e8d3b1bfe 0x193c0d4846b03d2) (w 0x2032032c5470ad6 0x19e000801d01ea 0x19c02c80f510c9 0x4c246802d00ca)) (q (w 0x40138003003a 0xe443e3402d8cfe 0x1f32016c02d00b3 0xc00e802d01ea) (w 0x192016c001004e 0x109c3de804f809e 0xc00e87c7005a 0x1960008027091a)))))))) (q (q (q (q (q (q (q (w 0x9c00987cf17fa 0x1a84356882280cf 0x48406a812480ef 0x87448f408d8002) (w 0x19c03b804f00ca 0x1234009801d005a 0xc01380010f8e 0x1f2c01380050f86)) (q (w 0x40c37881228007 0x11bc1048a290f7a 0xb600087c50962 0x12343de802f009d) (w 0xb3c3de404f805a 0x15bc001856b009e 0x198c5a3404f805a 0xbbc21a892d011e))) (q (q (w 0x1f043e487cd00d6 0xbc0d480010f9e 0x4c2b780030f7a 0xbaa017c04f005a) (w 0xedc17783430186 0x142c1e488091002 0xc246804f005e 0x1df2016c02d0ade)) (q (w 0x1b7c0ec8139046e 0x25425e87bd0352 0xb601685970002 0xb4017c0131159) (w 0x12a4001404f8382 0xb6027802d0ade 0x1efa027c6b30381 0x1c6c0274065805a)))) (q (q (q (w 0x1ef40e787d0809f 0x1234000804f00ca 0x212c13780ac80cf 0x7541dd88b5077e) (w 0xb4000804f00ce 0x15bc27b8002805b 0x13c1e4880e809f 0xc009850b005e)) (q (w 0x121c3e2802d0ade 0xc548800100ca 0xbc3e2402d8ade 0x1b7c07d808c805f) (w 0xb43e5404f8002 0x2a1c164829280cb 0x4e44ce83410be2 0xbbc1c687bd009e))) (q (q (w 0x1f1c3e080010976 0xbc3df806509ee 0x1ef2033c0130f9e 0xf3c128402f805e) (w 0x54c00e84270f9a 0x1efc27b87c7097a 0x1acc000802f00ce 0xbc1e0818480cf)) (q (w 0x4c3e7800100ce 0x4c17b402f8f8a 0x19402d87c080cf 0x2c3e34065805e) (w 0x17aa005c06709ee 0x91c18985bd09d6 0xd1c1a08d87047a 0x2c3c187c90caa))))) (q (q (q (q (w 0xc3e3815305f6 0x74027813909ee 0x19c0178065097a 0x1f1400987cf0002) (w 0x2e0a184288007 0x2a42001c0031175 0x43c68003090e 0x13e25a87c6805f)) (q (w 0x1e34017871b1c6d 0xb4c548402f8f7a 0xc01780010ca2 0x228c176898480cb) (w 0x2546b2813900ca 0xbc0818651096e 0x1dda033c0030002 0xe140ad825b0ac2))) (q (q (w 0xa1c52c84830666 0x46c0d389c30136 0x2e44c88bb70cca 0x12c4237808d0fc6) (w 0x8c016852d1522 0x401781030ca2 0x5ec391406b8006 0xbc0818651005a)) (q (w 0x261203bc0030002 0x40c3288d650272 0x2360018001005e 0x23e033806b0f8d) (w 0x1dc45182ed0119 0x40178103011e 0x13c033806b0006 0xc000806700d6)))) (q (q (q (w 0x280c1a782b8809f 0x1944135849f03b6 0x40c04a81231aca 0x2a4400487e280cf) (w 0xb4000800980ca 0x196027802f0006 0x3592033c52700cd 0x21440338413069e)) (q (w 0xbc0018001005a 0x68c24e406b809e 0x19c0358c510e46 0x19401380f710a2) (w 0xbc081802d091a 0x9e02780030002 0x5546b2809500ed 0x13c01780030002))) (q (q (w 0x9c004885480cb 0x8c016800100ca 0x26027802f0006 0x9e25a84b10259) (w 0xe00080030012 0xc53a82ed1bad 0xb62588a908013 0x136c69a80d10821)) (q (w 0x2cb451489910a52 0x11bc5f88bb70046 0xbe32880010206 0x1a0c01881450011) (w 0xbc00086510206 0x2450e86368013 0x1efc3c6800108de 0x4da004c7c71522)))))) (q (q (q (q (q (w 0x372017c0030472 0xb400040098012 0x1f22004c7c70012 0x13f43e18911094a) (w 0x24176848b0f9e 0xa016c0030002 0x329c3e640318b6a 0xde44d382bf0f96)) (q (w 0x13e00080ab06e6 0x1a9c46a8d210f99 0x23ec1ac84e91cbe 0x1d7c3e1804f0f82) (w 0x1b04313815d02da 0x38ec44882970f92 0xc43c18e530a9a 0x194408182ed005e))) (q (q (w 0xc016866f1c86 0x12340e080010012 0x30cc0da40098f7e 0xc000808b001e) (w 0x74548402d8ca2 0x3bf4001402f8002 0xa017c02f0f7a 0x1f1a00ac5d9002a)) (q (w 0x24356802f805e 0x12dc00a87ca8063 0x1ef400080310f9a 0x3a018c48d0382) (w 0x30cc25b87690ff6 0x13e4dc844d0002 0xd5c3e487610f9d 0x13c3e686d50a62)))) (q (q (q (w 0x1aac0018023096e 0x26e422680090002 0x8b2017c02f0062 0x11bc02b80a1005a) (w 0x40c00482a5096e 0x3dc3e5402d8002 0x2425b88ef1596 0xc601780010206)) (q (w 0x2400081550ea1 0xc407e8854809f 0xbc027802d0046 0x4017804f0362) (w 0x1aa4004402d8046 0x1ab43e3402f8f9e 0xbe017800909ee 0xbc3e580150f99))) (q (q (w 0x12340e08001004e 0x82431b40158f7a 0x4258801508de 0x2471b8a91002b) (w 0x18da00ac01508a2 0x2a44258846f00ae 0x1f1c00a80090002 0xf9c04f80b6804f)) (q (w 0x297c1d482670092 0x112c4dd81b50512 0x4941928097001e 0x55425a89f113be) (w 0x240168003004e 0x400a81030ca2 0x5635987c48013 0x243e240278012))))) (q (q (q (q (w 0x1f0400e87c88013 0xbe38d8026805b 0xc6419801d10b9 0x22017c02f0f79) (w 0x1d5a017c02f1dc6 0x13dc013404982a2 0x13fc01d404f8f8e 0xb201dc2fb0882)) (q (w 0xc01382fb1222 0xc4c13f402d8002 0xbec4358441129a 0x15e001824d0faa) (w 0xbec488803b0fa1 0x13c35080270006 0xec1c8804e8077 0x3a844a9403b8f9a))) (q (q (w 0x9e421582170e72 0x15344488301150e 0x13ac27f8e5902ca 0x1f541268a8f00ae) (w 0xd4016802f054a 0xc01382fb0076 0x12403c86de806b 0x12ec411879b02aa)) (q (w 0x7843f784d28093 0x13ac39c805d0e6e 0x21ac00d805b0b6e 0x1401782a50caa) (w 0xbec488803b005a 0xd40048003004e 0x12435287be80af 0xb400182c100ae)))) (q (q (q (w 0xbc01d8001006a 0xcc40d4001809e 0x244401a80570002 0xc027802705f6) (w 0x600480050f86 0x237a001cd8915ad 0x40c09440098002 0xb60048014804f)) (q (w 0x35fc0f580010cd5 0x1b240d781a50b96 0xbe000864d0a8e 0xce18b813d0519) (w 0xb1401e86c71d65 0x35ac54d82b10bbe 0xc5c3ec8c1f1de2 0xd6126865701e2))) (q (q (w 0x12e42ca89210799 0xee000854706ea 0xf4a01ec1090371 0x12bc2b683a50106) (w 0x126000837500fa 0x115c3f480870689 0x1e92027c31708fe 0x1eb43d8804f0d52)) (q (w 0x8c3db86a7005e 0x4c3d580490f4e 0x1f6407385fc805f 0x1b32027c5d9062e) (w 0x1eb438a8a7108fe 0x1edc3d283170f66 0x15e00987ab0046 0x13c5fb864d0f61))))))) (q (q (q (q (q (q (w 0x33042568a31091e 0x1edc23787a500ae 0x1ecc00987ab0046 0x2c33c40578002) (w 0xb1c4428dcf0e0a 0x6aa005c4350bb2 0x28c400587b10ad6 0x1eb4151895f14f2)) (q (w 0x15c19a8e971e0a 0x1edc22f802f0f66 0x1eac02487a70046 0x401687cf0026) (w 0x41c51886fa8017 0x1eac00587a3005f 0x43e78013005a 0x12602487c08017))) (q (q (w 0x1efc18b847f0681 0x19f478282dd0d4e 0x171c1e58bff0c72 0x4c0e0800108be) (w 0x4c01981c080af 0x16e00580490f9e 0x1243e784451d05 0x74202ec05b0016)) (q (w 0x1ec28180e7037e 0x3c5ca811304d2 0x52406f813f0f36 0x3c144b78a790546) (w 0x1741dd824f01b6 0xb4024805700b6 0x2c22f87cf0026 0x2e000802308de)))) (q (q (q (w 0x3742017c001005d 0x287c11f84571b12 0x203421a87af0a6e 0x132c3eb40498002) (w 0x35fc6ed80578862 0xe1c1d584c30786 0x39c16c84a3087a 0xd5c1bd8c95001e)) (q (w 0x12b45d380d7091e 0x1244038cc11ada 0x203400981d508de 0xbc3de40498002) (w 0x2e3e789050016 0xdd42b68c5f0c79 0x41eb828108be 0xd045bf811280b7))) (q (q (w 0x196016879c80bb 0x12bc01f8d670f05 0x4603837500fa 0x83456a40678f82) (w 0x1f4257803f0f22 0x40148c0706ea 0x3e4326836a80d7 0x12b402780d7091e)) (q (w 0x20bc41482cb1982 0x108403380c700d6 0x2c3e7847b00ca 0x12bc59640678002) (w 0x152c3d381cd00fa 0x1e2203bc00108de 0x2cb401f806b1ace 0x301c1ba807d095e))))) (q (q (q (q (w 0x81a01fc00108de 0xfc40086050516 0x2c033802d00ee 0x1712035c0010f9e) (w 0x2a3c515843303e2 0x9346d88c2f14ea 0x1e600085d9010a 0x285c03dc0df00a1)) (q (w 0x1ac41780791026 0xd9c4008829105a 0x1dc01f812f015e 0xb423d854b00ce) (w 0x400587cf0026 0x2c7878064807f 0x4fc01c4067807e 0x1ae0198d948073))) (q (q (w 0x365403bc00104bd 0x1a9c42a806b100e 0x2c01f806500ce 0x3a0a035c7cf0046) (w 0xfc03287cf0066 0x97c024407980ce 0x5b440c40498002 0x2a4a024c0490ffe)) (q (w 0x1aac000880700f6 0x19c01680790092 0x1f3c005803f00ca 0x11e40ea402d80d6) (w 0x9340b682990456 0xb412780db078a 0xfc032806700d6 0x2c3e780130046)))) (q (q (q (w 0x2bec464400b802a 0x35f416182f1062a 0x10fc0a5824d151e 0x5600987ab08f6) (w 0x142016c0df0d5d 0xfe0008a250302 0x1263e2800100c1 0x41e58add0619)) (q (w 0x300c26c827c80c3 0x78c16e828300c2 0x239c00e89f70546 0x422f800b0cde) (w 0x19460187a480cb 0x48a032c0490016 0x3c03f81d1009a 0xa0c186838103fe))) (q (q (w 0x2b7c0f1847310de 0x19bc47384bb0546 0x136000845f0016 0x19603287c70f3a) (w 0xf32033c0010989 0x15b426384b9089a 0x192035c00106ea 0x13dc005406580ce)) (q (w 0x1e3c224871c80f3 0x12ec60a806f108e 0x1be18b88710a06 0xf9c037899b0e1d) (w 0x209c25d8539140a 0x19400580091082 0x403c801d11ce 0x11d4119406f8f7e)))))) (q (q (q (q (q (w 0x9cc0ae82a080f7 0x2ba40c589130386 0x8c416e82e3042a 0x195445f8b0101ca) (w 0x10043028001062e 0x239c502853907ce 0x1ac4000800b0976 0x1e43e3867f0cde)) (q (w 0x19403787bf0016 0x1be17a80e480cb 0x2462032c0650f39 0x19c032407b80f6) (w 0x384465856880cb 0x117c005866f0ad6 0x1843e6407d8002 0xa8c3378a510506))) (q (q (w 0x14c473845f13ee 0x279a041c0010016 0x1cc27983c700c6 0x10d41c680a91746) (w 0x15f404184e30f96 0x1f1c3e2847b0a96 0x18403e8009009a 0x19bc0298a510506)) (q (w 0x117c4fb82a30016 0x1c42031c00111ce 0x1ce2f4876b09e6 0x142428280b5062a) (w 0x644781838d141e 0x19dc4a381768107 0x88c10786210b5e 0x105456081b30ca6)))) (q (q (q (w 0x16ac32385ed0802 0x292c63986850e9a 0x1f4400085930d92 0x7415280830f96) (w 0x181400581c1091a 0x2d424080728107 0xe3450785090a0a 0xa82039c1911e06)) (q (w 0x19dc16e88c70ac6 0x194c11186210b5e 0x1054560855d11ae 0x191c2f683870836) (w 0x292c639874d0b56 0x1cc40e86c90b26 0xa9430280831046 0x123400e805311ce))) (q (q (w 0x1ce000800b0382 0x1cd403486d101e5 0x1a66888a630e72 0x279c284838914b9) (w 0x19cc2db8069168a 0x93421a84e30c36 0x239c23d854b0f9a 0x18c0e0857d00e6)) (q (w 0x1a6000800b00ca 0x1a4039c00111e9 0x20e350882280d3 0x21e3c1844b0a7d) (w 0x21a045c2f51b81 0x147c3e682c11a16 0x12ec50283e70fa2 0x15f4213853911ce))))) (q (q (q (q (w 0x19403180690f8e 0x78a031c79d0002 0x1f1a032c28501ae 0x10843e6406980f2) (w 0x76c02a8cd0810f 0x422f83cb04d6 0x23e0768846811b 0xbd460783170381)) (q (w 0x18c3df80958016 0xb6000802c812f 0x25e03488b9012d 0x266210806b105d) (w 0xac413d838f0435 0x293461385830462 0x3c432a81bb062e 0x26e0058099084e))) (q (q (w 0x16bc6c381331101 0x2c0dd881d01c2 0x26c041800108be 0x25c3e68099011a) (w 0x1f02041c06900c6 0x1d4c093408d80d6 0x293472089470bbe 0x195418b889b17ea)) (q (w 0xf946a740978016 0x14b404b81c08133 0x25342668a98812f 0xbfc385813b04a6) (w 0x2c1c2dc87050dfa 0x6646ec831d0636 0x30542ec89fb0137 0x25c046852d0016)))) (q (q (q (w 0x22f469082fc812f 0x1f2c07085af1b0e 0x117c0058655012e 0x26204bc1c10002) (w 0x1ac3e082f5027a 0x28c50540998016 0x6ec3e5856b013f 0x2360058097011a)) (q (w 0x2b6c0f382010085 0x16741fd896f0baa 0x151c2b580e100fa 0x181422f800b0cde) (w 0x176c66f40438002 0x27cc1ad833d08ce 0x3c41c68879026a 0x218c352881c8143))) (q (q (w 0x23401080430142 0x20c03580970132 0x8603180690a5a 0x18a021c00100c9) (w 0xd405d4065812a 0x2c21087cd006b 0x2292035c8810296 0x164c42a86470bda)) (q (w 0x4c4041c4270002 0x22040a5858b0b26 0x52c01a87cd00d6 0x18c00580651102) (w 0x2b0c04340658042 0x1ac09f805880d7 0x8143e340598f9a 0x15ea035c7c500f2))))))))) (q (q (q (q (q (q (q (q (w 0x17640ae8b070fee 0x1643e581911312 0xee4302859b0016 0x84032805900d6) (w 0x3243e3408d80c6 0x193401c811501ce 0x1f1402c807108de 0x84032806b011a)) (q (w 0x21a01cc1c100c6 0x13cc75b40599a82 0x3c408e89490d26 0x20a42ca809e80d7) (w 0xee01d87c0811b 0x181433787cb011a 0x3bc402c801b00d6 0x350400580a701e2))) (q (q (w 0x6e03180390042 0xac26e86a31025 0xe202cc54b0f9a 0x1f32035c0631df2) (w 0x1646ad87cb0106 0xe4032802100d6 0xc8202cc01b00c6 0x177431387131296)) (q (w 0x64468a82b1055e 0x1824307408381e2 0xfa42d785d7099a 0x279449285650202) (w 0x21541ba85950c8e 0x1814005866f1052 0x20c3e5803b0a8e 0xe4032866f00d6)))) (q (q (q (w 0x181400d800b00c6 0xe46a0802100b2 0x36ea00dc02100c6 0x243d140218c1a) (w 0x69c02d4039805e 0x1dcc37d87a71462 0x422f854b039a 0x13cc00b89e68077)) (q (w 0x138c1c683c71746 0x203440584350152 0x1f1c141806100fa 0x1dcc52882a313ee) (w 0x152c4738053009a 0x117c005866f08f6 0x1f1401d879d0002 0xc2c3d140178072))) (q (q (w 0x239c01340398002 0x9e3ce80010ca2 0x6c3e280230f7a 0x13600d87bc8077) (w 0xd0401885a91bb9 0xb74121818d09c6 0x20b40bf8085139a 0x168c546890d0b92)) (q (w 0x152c029801d0ee6 0x2c140802508f6 0x7600b879d0002 0x2074271848900f5) (w 0x32a4170801909e6 0x66000805311ce 0x192c4e680d3149d 0x2a340bf80190fa2))))) (q (q (q (q (w 0x9400580530ee6 0x743ce80010502 0x6c02680170f8e 0x12ec1cf40178076) (w 0x5c3ce80198002 0x4fc12a4017809a 0x8ac1b78020803b 0x387c6fc819f1c4a)) (q (w 0xdfc37c872105d2 0x13fc25387350e06 0x8603886550492 0x74c1938403112d) (w 0xbc3e24031834e 0x268c28b8118805f 0x1f4201dc001010a 0x43401d87bf10da))) (q (q (w 0x1f0401787cd0f96 0x2c01281a700b6 0x10c00780310796 0x117c1eb8281018a) (w 0x144409402f8002 0x1f140008029005a 0x11ec047800b0d22 0xb600087d28053)) (q (w 0xb442084b90051 0x20a42568028805b 0x108403c802d104e 0xf440c4029805e) (w 0x4140865102da 0x1dc00584f70f8a 0x5c026802f0052 0xbc34880868053)))) (q (q (q (w 0x23fc409402d8016 0xba015c6050056 0xac3e6800b003a 0x13401487c7005a) (w 0x1fe4007401d802e 0x27041408303018a 0x11343df800106ea 0x13401684b9098e)) (q (w 0x763e0801d002e 0xdc08684eb0041 0x152c23d807700f2 0x6c0178029003a) (w 0x2e0058017009a 0x1a400586310f7d 0x134017801d00ee 0x2240db400b802e))) (q (q (w 0x29d40014017801e 0x51422b84f509ca 0x2c3e14003860a 0x11200ec4f10037) (w 0x23e415140218016 0x5ca014c0010016 0x40f1402b8002 0xbe00080d6805b)) (q (w 0x37a01bc00101b1 0x4140403b8002 0x10e0008170807b 0xdc2026c0011e09) (w 0x434a40518002 0x16e000889880b3 0x19a2030c001124d 0x437f40638002)))))) (q (q (q (q (q (w 0x1a60008a2480cb 0x27aa035c0010165 0x452d40778002 0x1ee0008a7880f3) (w 0x4a203ec0011519 0x435f40838002 0x2260008acc810f 0xb52046c00111b5)) (q (w 0x4105408f8002 0x25e0008a30812b 0x15ca012c0010049 0x429e40998002) (w 0x2860008a40813f 0x12a051c00111cd 0x42ce404b8002 0x2a6000845e814f))) (q (q (w 0xa2a029c00100a5 0x40bc40ab8002 0x2160008084815b 0x12fa057c0010181) (w 0x423940b38002 0x2de00083d6816b 0x34a05cc0010df5 0x408340bb8002)) (q (w 0x306000829e817f 0xc1a061c00110fd 0x414d40c58002 0x15b447980168003) (w 0x53a00bc0a9016a 0x743e340c7862e 0xb8c17983288193 0x3460728871117e)))) (q (q (q (w 0x3842b5867b0051 0x194c5f740298152 0x140c28c868d07ce 0x3560d680c881a7) (w 0x7400583ff0f85 0x35424680d7862e 0x1a9c13140d581ba 0x36e00588ba81b3)) (q (w 0x356064839101aa 0x1f3206ec0bd0191 0x235206ac7bd01aa 0x1b6036836315e2) (w 0x133420484fb0fad 0x37e2ec8f3f126a 0x32425a804f1071 0xa2070c00b01aa))) (q (q (w 0x13c3d84029801a 0x35404380170966 0x13a00bc0c90d56 0x12343d388131142) (w 0x1d7c72f860e810f 0x65c46a86c10862 0x377c340865b0716 0x221418b82271106)) (q (w 0x21c05e80e98bb2 0x5c06486ab0a96 0x1f2c00e80d50f9e 0x19fc06a86050052) (w 0x38200bc0c90f9e 0x124c02987bf09fa 0x30a014c0170016 0x5c3378029001a))))) (q (q (q (q (w 0x19fc06a86050016 0x13c3e540178192 0x32405e80298966 0x2c228408781aa) (w 0x3a40664087810e 0x362c3408227032e 0x3542ec854b062e 0x33624680dd0187)) (q (w 0x22c400e809b1049 0x3540058c150bb2 0x123406180cd09fa 0x21e3e58017010e) (w 0xf0c1f380571239 0x16241c383a90312 0x12342eb85df0b0e 0x22146cb40578c9a))) (q (q (w 0x2aec02b82270fb2 0x743e080bd062e 0x441ab85af002e 0x2a42b383fb0706) (w 0x32433f800d0016 0x15ac05380d50c0a 0xaaa008c0870a8e 0x13e42738d2118f2)) (q (w 0x195400580d7102a 0x1d4139818901aa 0x17540f281ed012a 0x16bc1fd80110cde) (w 0x23140628567014e 0x151c326800d0ad6 0x181400580a9010e 0x1234064867f01aa)))) (q (q (q (w 0x3600687c08023 0x35400bc24d018d 0xc5c2c240578022 0x15c06e4075849a) (w 0x1f0c06f87ca810f 0x44246801d0016 0x32433f800d01aa 0x2bb2006c0d50c0a)) (q (w 0x2565118871099a 0x25418d84eb06fd 0x1c41248a2315e2 0x2c40a80530f52) (w 0x15c32a848d003a 0x3406a8011010e 0x46039879c801b 0x36c04384fd0019))) (q (q (w 0xc2006c7bd0042 0x20ec3d480a10796 0x2e405b80a90016 0xf2c3d9401d801a) (w 0x1f14328860b0c7a 0x16c0d0801d000a 0x2dc054803d0f9e 0x68431e4031801a)) (q (w 0x2ffc02d863300a7 0x2c41d883d0796 0x3405b80a9007a 0xf2c029805a80af) (w 0x44c073877480a7 0x21405b82dd007a 0x343288087801a 0x21a04dc031012b))))))) (q (q (q (q (q (q (w 0x1f3c1e58bff0c66 0x15c002809b108e 0x3a018c0a90062 0x34054807d016a) (w 0xc427e801c80af 0xe4c3ac81f2803b 0x19541a384ff09d6 0x20d4042854b029a)) (q (w 0x34012800b1072 0x3405b82dd012a 0xc427e801d0062 0x1640d081d2803b) (w 0x20ec40a83cb04d6 0x3405b80a90016 0x14c4104031803a 0x2a401e80c1103e))) (q (q (w 0x14e00e800d016e 0x19443e78069102d 0x2a4006800500a6 0xc200ec031003a) (w 0x16a00ec01d09fa 0x21c3e783fd00c2 0xc60068651016e 0x124a00fc01f0565)) (q (w 0x3405f80570016 0x343288031010e 0x1fc11281d08063 0x2a403e8057121a) (w 0x1ea2029c00d0342 0x16c0d0805300ba 0x3404280b705ba 0xef40a640538016)))) (q (q (q (w 0x9441c8031106a 0x74029883d001a 0xc41be401d8016 0x7c581401d803a) (w 0xf40d08061056e 0x16c718401f8ca2 0x19440608815003e 0x2dc05c80a90016)) (q (w 0x12a00fc01d001a 0x9640d081d11246 0x2a4005881500b2 0x7400680b9016e) (w 0x2c00f837c8017 0x28ac0f883b08017 0x2a3c53a8db10c2a 0x3412680850a96))) (q (q (w 0x56a00ec5d90016 0x3c630855f16b2 0xf403e80bb096e 0x1e742cf800d0ca2) (w 0x1f0200fc7cd066a 0x7c00587c70006 0x2ac00680250f96 0x34a001c021001a)) (q (w 0x3c02d8c89082e 0x2ec0598c61061e 0xcd401e807d0002 0x1eca00fc00d0ca2) (w 0x6b4432801f0156 0x93a00fc003001a 0x7c001848d01b2 0x9400e87ca8007))))) (q (q (q (q (w 0xe0108003001a 0x19542a582f51205 0x6c53a87590486 0x76005800d010a) (w 0x239400084e10f59 0xfb44a687ed061e 0x90c328801d049a 0x21400d8a750eb2)) (q (w 0x145200ec00b001a 0x1b0c561846509f2 0x152c4278b3d003f 0x13bc005800d004a) (w 0x1c9400e8afb0086 0x29d438087050dd6 0x2142a582430eb2 0x76005800d0036))) (q (q (w 0xf403e8c611911 0xc3c4fc800d0ca2 0x3432880010176 0x600e83350f3a) (w 0x76005854b003d 0x2cf416b833701a1 0x10c3928705003a 0x240c57d87010dd6)) (q (w 0x1d6412186550a96 0x21400d800114ea 0x7200fc00b001a 0x10c00f824d05ae) (w 0x1c0438286eb0e4a 0x90c3ac8a7515f6 0x6c042854b0002 0xc010800b001a)))) (q (q (q (w 0x1400d40018f8a 0x63df80010007 0x1f14000803f1c5d 0x6001801b001a) (w 0x1ef2001c0490f85 0x1f1c00187bf00be 0x3633f80268017 0x6e0468077001d)) (q (w 0x7601d80ad0059 0x3c0178105011d 0x194401e80bf003a 0x7c035800c803f) (w 0x1f0c00587c70002 0x230c526400b8f8a 0xf6c6918625065a 0x2a010c31709f6))) (q (q (w 0x43e44007800e 0x19f435485d28017 0x1ec0578001009a 0x2342088bb70e1a) (w 0x6a012c079009a 0xf432880bf0182 0x301c16680248037 0x11143e04025895e)) (q (w 0x6c3e780250f7a 0x13dc3e1800700ce 0x1ac033401b8f8e 0x1f1c000801b000e) (w 0x1e3e287c709e2 0x1a00dc1030105 0x1c00287c30d66 0x3914156400789ee)))))) (q (q (q (q (q (w 0x3c418b87d90b06 0x1e00387c6804b 0x2aac3178467148d 0x9e361806502d2) (w 0x45c24d80710731 0x399c0758469198a 0xc63538006805f 0x1a9c42380090f65)) (q (w 0x1c29680468077 0xec3e7806f062e 0xe201dc007062e 0xe6402846f095a) (w 0xe400680190f55 0x1a006c0070076 0x114201cc7cf014a 0x1e740398039001a))) (q (q (w 0xc601887ce801b 0xc418b8c110019 0xc405587bc8063 0x8bc003403b801a) (w 0x1b2021c4fd007f 0x1d6404084ff09d6 0x28ec09e89a30882 0x1954709866f1002)) (q (w 0x7c3e140478016 0x38f2023c335008e 0x256c1ff84e7080e 0x384c003852d1002) (w 0x12600084f90caa 0x139c18c840711a9 0x14b43e083ff06be 0x13e432a8e13000e)))) (q (q (q (w 0x11c02480850eb2 0xc401d800b0086 0x139c3384043801a 0x18fc0ab404789f2) (w 0x12841d188af1376 0x1f2a024c4b30b32 0x2143ac8049008e 0x384c003803f0f7a)) (q (w 0x1d644a8403f8caa 0x2bc451d813d0882 0x11e337880100e2 0x384c0238085130d) (w 0xfc006800b0caa 0xec018800b0086 0x1efc3568006801b 0x363e2800d0063))) (q (q (w 0xd1402a82370e31 0xaec0738085022e 0x193c0d482b7061e 0x343e6403b807a) (w 0x5041018090801b 0x22fc1a080e50272 0x28c17a86550462 0x15543e187cf0976)) (q (w 0x340038005062e 0x1f0c00c8006807f 0x34002803f0f7a 0x4600880198f3a) (w 0x1a4c15685771ad5 0x2c3de87d9062e 0x1efc0b0800d1c36 0x1604098403f801a))))) (q (q (q (q (w 0xac46b585770846 0xedc0788317110e 0x940064043891a 0x2ac02140258016) (w 0x1943174043801a 0x33d438084670aae 0x2c41a4839311aa 0xec3ac87cb0a86)) (q (w 0x9419a803f010a 0x2c00686551c26 0x4600880310086 0xe4c67a8557004d) (w 0x195400585430162 0x9e3828701001a 0x1ccc013802f019d 0x3473387070e02))) (q (q (w 0x384c0428a750eb2 0xfc012800b0caa 0x4401c8019066a 0x272006c7cd0062) (w 0x460068007002e 0x1f2c00880210f81 0x2425a87c3009e 0x1f243e287bd0f3a)) (q (w 0x400680070a5a 0x322429d89ce8023 0x26401b809f001e 0x1944081801b0176) (w 0x1f14003867f096a 0x463ce8011066a 0x24c1d1859707a9 0x1c259802908aa)))) (q (q (q (w 0x342608783001a 0x5c01987c0802f 0x3200bc7bd0022 0x1ef4008801700ea) (w 0x5c0558010802f 0x348455d81928023 0x1d64612800b0b62 0x2140068335003e)) (q (w 0x38c0088655002e 0x4400b8085001a 0x1e00380bd0f8a 0x3600588d30019) (w 0x1e0068161000e 0x1f3c009800d8382 0x5e3ad80888023 0x4600380110089))) (q (q (w 0x1fca00cc0070fa1 0x5c3e882dd0c8a 0x1e7400380a30976 0x53400884f70f8e) (w 0x1c005800d000a 0x1476587bc800b 0x18c4c54017801a 0x3e3258097001e)) (q (w 0x3c0d389590575 0xcd400e80190c96 0x21401e856f0a92 0x1140008005002e) (w 0xacc0284005800e 0xadc02088f1015e 0x7400781a70576 0x218c3fa864b007a)))))))) (q (q (q (q (q (w 0x3e00080070a92 0xb41598041012d 0x1fd447880af0056 0x6a47268c710032) (w 0xf40028335001e 0x163df8007002e 0x534006801314fd 0x1a94007c7c7000e)) (q (w 0x643f88019000a 0x4e003814c800b 0x5e00c87f3001d 0x1ac00a87dd0f9d) (w 0x419a810f0046 0xd41144015800a 0x1c0028015078a 0xedc3ee81d4802b))) (q (q (w 0x140118015100e 0xbd43224015800e 0x1f3c3ce84b90016 0x6400780170d3a) (w 0x32a009c0130f82 0x14003806b0fba 0x4c00b88550002 0x1ac1e2401b800e)) (q (w 0x7600380050002 0x5c00d80ab0029 0x113c426401f8026 0xb0c15287dd0612) (w 0x214547824d068a 0x40038005003a 0x4c00b8015003e 0xd43de40158036)))) (q (q (q (w 0x5c296800d0037 0x540088013000a 0x440718004801b 0x34008c085002e) (w 0x672006c007029a 0x212a000c0070002 0x2c2c00387b70012 0x263e7835d091a)) (q (w 0x25b417989770115 0x1f8419180a30976 0x351412685b11286 0x4e004879d000a) (w 0x1e8c25d8a3b0c89 0x2c004866f0026 0x3c00680170006 0xcaa001c007029a))) (q (q (w 0x71c0c7818b027a 0x14038824d1022 0xd741314009800e 0x58400480070046) (w 0x102c4ab87e08013 0x58c0c8818b0646 0x9340ea81c9038e 0x1400385b100e2)) (q (w 0x6a000c0090002 0x2400080050a5a 0x3c00680170006 0x62000c7bf0022) (w 0x11ec00780010d4a 0x43fa80188003 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  intro h10 h14 h15 h28 h44 h46 h52 h58 h59 h60 h64 h79 h92 h122 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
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
  have u130 := (R Z3330 u207 207)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4053,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),Z1958,(R Z2854 u117 117)⟩,⟨Z176,(R u121 Z1265 121),Z2152,Z3225⟩,⟨Z547,Z1530,(R u46 Z2350 46),Z3521⟩,⟨Z929,Z1758,Z2626,Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1154 u151 151),(R u101 Z1999 101),Z2908⟩,⟨Z292,(R Z1339 u122 122),Z2217,(R u128 Z3298 128)⟩,⟨(R Z614 u92 92),(R Z1577 u15 15),Z2420,Z3632⟩,⟨Z967,Z1798,Z2686,Z3923⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,Z2035,(R u121 Z2943 121)⟩,⟨(R u1 Z420 1),Z1447,(R Z2270 u124 124),Z3323⟩,⟨(R u14 Z791 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2488,Z3689⟩,⟨Z1001,Z1831,(R Z2776 u53 53),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z153,Z4152,Z153,Z153⟩,Z1219,(R u57 Z2067 57),(R u121 Z3132 121)⟩,⟨(R Z506 u78 78),(R u14 Z1503 14),(R u46 Z2330 46),Z3430⟩,⟨Z895,Z1727,Z2583,Z3811⟩,⟨(R u21 Z1050 21),(R u101 Z1889 101),Z2815,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u37 Z1969 37),Z2863⟩,⟨Z181,(R u121 Z1277 121),(R (R Z2168 u110 110) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z559 u79 79),Z1541,Z2387,Z3545⟩,⟨Z936,Z1770,Z2642,Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4105,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),Z2016,(R u57 Z2926 57)⟩,⟨(R (R Z350 u69 69) u79 79),Z1358,Z2221,(R u128 Z3305 128)⟩,⟨(R (R Z644 u5 5) u15 15),Z1584,(R Z2432 u79 79),Z3641⟩,⟨Z971,Z1808,(R Z2695 u124 124),Z3929⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,Z2045,(R u121 Z3037 121)⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),(R Z2275 u124 124),Z3328⟩,⟨Z795,Z1634,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3749⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2791,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨⟨Z157,Z4167,Z157,Z157⟩,Z1225,(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨Z515,(R u14 Z1510 14),(R u46 (R u14 Z2336 14) 46),Z3489⟩,⟨Z899,Z1732,(R Z2591 u122 122),Z3818⟩,⟨(R u85 Z1066 85),Z1905,(R Z2830 u53 53),Z4034⟩⟩⟩,⟨⟨⟨⟨Z35,Z4064,Z35,Z35⟩,(R u21 Z1130 21),(R u37 Z1974 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z185,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2183,(R u128 Z3246 128)⟩,⟨Z570,Z1554,Z2399,Z3557⟩,⟨Z945,Z1775,Z2646,Z3909⟩⟩,⟨⟨⟨Z88,Z4112,Z88,Z88⟩,(R u85 Z1170 85),Z2023,(R u121 Z2935 121)⟩,⟨Z388,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2253,(R u128 (R Z3312 u124 124) 128)⟩,⟨(R u46 (R u14 Z686 14) 46),Z1597,(R u46 Z2439 46),Z3649⟩,⟨Z982,(R Z1812 u97 97),Z2764,Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1202,Z2052,(R u121 Z3041 121)⟩,⟨Z455,(R u85 Z1475 85),(R u46 (R u37 Z2284 37) 46),Z3372⟩,⟨Z820,Z1646,Z2560,Z3756⟩,⟨(R Z1036 u92 92),Z1867,Z2798,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z161,Z1232,(R u121 Z2096 121),(R u46 Z3166 46)⟩,⟨Z522,(R u14 Z1514 14),(R u46 (R u14 Z2342 14) 46),Z3498⟩,⟨(R Z908 u17 17),Z1749,Z2606,Z3824⟩,⟨(R u21 Z1078 21),(R u46 (R u37 Z1910 37) 46),Z2839,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4070,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1141 21),(R u101 Z1987 101),(R u128 Z2887 128)⟩,⟨Z192,Z1331,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1562,Z2409,Z3610⟩,⟨Z956,(R Z1788 u33 33),Z2679,Z3916⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,Z2030,(R u121 Z2939 121)⟩,⟨Z404,(R Z1390 u92 92),Z2260,Z3318⟩,⟨Z777,Z1609,(R u128 Z2467 128),Z3665⟩,⟨Z989,Z1818,Z2768,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨Z149,Z4144,Z149,Z149⟩,Z1213,Z2060,(R u57 Z3112 57)⟩,⟨Z499,(R u85 Z1490 85),(R u101 Z2316 101),Z3424⟩,⟨(R (R Z826 u78 78) u79 79),Z1723,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3769⟩,⟨(R Z1040 u92 92),(R u37 Z1873 37),Z2811,Z4022⟩⟩,⟨⟨Z172,(R u57 Z1245 57),(R Z2112 u97 97),Z3193⟩,⟨(R Z538 u15 15),Z1518,(R u46 Z2346 46),Z3505⟩,⟨Z923,Z1754,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3866⟩,⟨(R u21 Z1083 21),(R u101 Z1934 101),Z2850,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R Z2856 u117 117)⟩,⟨Z177,(R u121 Z1268 121),(R (R Z2164 u110 110) u122 122),Z3226⟩,⟨Z548,Z1533,Z2382,Z3522⟩,⟨(R Z930 u81 81),(R Z1760 u97 97),Z2630,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4078,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1340 u92 92) u122 122),Z2218,(R u128 Z3299 128)⟩,⟨(R Z615 u92 92),(R Z1579 u15 15),Z2425,Z3633⟩,⟨Z968,Z1799,Z2689,Z3924⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,Z2042,(R u121 Z2944 121)⟩,⟨(R u1 Z421 1),(R u21 Z1449 21),(R Z2272 u124 124),Z3325⟩,⟨(R u14 Z792 14),(R (R Z1630 u64 64) u160 160),(R u57 Z2490 57),Z3690⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2777 u53 53),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z154,Z4153,Z154,Z154⟩,Z1220,(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨(R Z507 u78 78),Z1504,(R u46 Z2332 46),Z3446⟩,⟨Z896,Z1728,Z2586,Z3813⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1891 101),Z2823,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z2869⟩,⟨Z182,(R u121 Z1280 121),(R (R Z2169 u110 110) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z560 u79 79),Z1544,Z2388,Z3546⟩,⟨Z941,Z1771,Z2643,Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4106,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),Z2017,(R u57 Z2927 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2222,(R u128 Z3306 128)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1586,(R Z2433 u79 79),Z3642⟩,⟨Z972,Z1809,(R Z2698 u124 124),Z3930⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1199,Z2046,(R u121 Z3038 121)⟩,⟨(R u65 Z440 65),(R u21 Z1461 21),Z2276,Z3351⟩,⟨Z796,(R u128 Z1636 128),Z2541,Z3752⟩,⟨Z1018,Z1846,Z2792,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z158,Z1226,(R u57 Z2083 57),(R u121 Z3150 121)⟩,⟨Z516,Z1511,(R u46 (R u14 Z2339 14) 46),Z3491⟩,⟨Z901,(R Z1734 u33 33),(R Z2592 u122 122),Z3820⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1906 37),(R Z2832 u53 53),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4067,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1131 21),(R Z1983 u167 167),(R (R Z2882 u52 52) u184 184)⟩,⟨Z186,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2185,Z3251⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1557,(R Z2404 u15 15),Z3560⟩,⟨Z946,Z1782,Z2674,Z3910⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4113,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2025,(R u121 Z2936 121)⟩,⟨Z400,Z1384,Z2254,(R u128 (R Z3315 u124 124) 128)⟩,⟨(R u46 (R u14 Z687 14) 46),(R Z1603 u79 79),Z2444,Z3651⟩,⟨(R Z983 u81 81),(R Z1813 u97 97),Z2765,Z3936⟩⟩,⟨⟨⟨Z139,Z4139,Z139,Z139⟩,Z1203,Z2054,Z3105⟩,⟨Z488,(R u85 Z1481 85),(R u37 Z2287 37),Z3380⟩,⟨Z821,(R u128 Z1648 128),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3757⟩,⟨(R Z1037 u92 92),Z1868,(R Z2802 u117 117),Z4017⟩⟩,⟨⟨Z162,Z1235,(R u121 Z2100 121),(R u46 Z3168 46)⟩,⟨Z528,Z1515,(R u46 Z2343 46),Z3500⟩,⟨Z920,Z1750,Z2607,Z3825⟩,⟨(R u21 Z1080 21),(R u37 Z1911 37),Z2840,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u101 Z1995 101),(R u128 Z2896 128)⟩,⟨Z193,(R (R Z1336 u92 92) u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3292 128)⟩,⟨Z609,Z1566,Z2413,Z3611⟩,⟨(R Z957 u17 17),(R Z1791 u33 33),Z2680,Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4120,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1189,Z2031,(R u121 Z2940 121)⟩,⟨Z405,(R Z1391 u92 92),Z2262,Z3319⟩,⟨(R u14 Z788 14),Z1614,(R u128 Z2471 128),Z3666⟩,⟨Z990,Z1819,Z2769,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨Z150,Z4146,Z150,Z150⟩,Z1214,Z2062,(R u57 Z3117 57)⟩,⟨Z500,(R u85 Z1493 85),(R u101 Z2317 101),Z3425⟩,⟨(R (R Z827 u78 78) u79 79),Z1724,Z2574,Z3773⟩,⟨(R Z1041 u92 92),(R u37 Z1875 37),Z2812,Z4023⟩⟩,⟨⟨Z173,(R u57 Z1248 57),Z2117,(R u128 Z3199 128)⟩,⟨Z541,(R u14 Z1519 14),(R u46 (R u14 Z2347 14) 46),Z3506⟩,⟨Z924,Z1755,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3868⟩,⟨(R u21 Z1085 21),(R u101 Z1937 101),Z2851,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4055,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),(R u37 Z1960 37),Z2859⟩,⟨Z178,(R u121 Z1271 121),(R (R Z2166 u110 110) u122 122),Z3227⟩,⟨Z554,Z1537,Z2383,Z3524⟩,⟨(R Z932 u81 81),(R Z1761 u97 97),Z2639,Z3900⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),Z2009,(R u57 Z2924 57)⟩,⟨(R (R Z326 u5 5) u15 15),Z1341,Z2219,(R u128 Z3300 128)⟩,⟨(R Z616 u92 92),Z1580,(R Z2430 u79 79),Z3635⟩,⟨Z969,Z1800,Z2692,Z3925⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1195,Z2043,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z429 u10 10) u137 137),(R u21 Z1452 21),(R Z2273 u124 124),Z3326⟩,⟨(R u14 Z793 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3703⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2778 u53 53),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨Z155,Z4163,Z155,Z155⟩,Z1221,(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨(R Z510 u78 78),(R u14 Z1506 14),(R u46 (R u14 Z2333 14) 46),Z3470⟩,⟨Z897,Z1729,(R Z2588 u122 122),Z3816⟩,⟨(R u85 Z1060 85),(R u101 Z1895 101),Z2824,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R u37 Z1971 37),Z2875⟩,⟨Z183,Z1288,Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z564 u79 79),(R Z1550 u78 78),Z2390,Z3550⟩,⟨Z943,Z1773,Z2644,Z3906⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4107,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),Z2019,(R u57 Z2928 57)⟩,⟨Z371,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2250,(R u128 Z3310 128)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1588,Z2435,Z3644⟩,⟨Z980,Z1810,(R Z2699 u124 124),Z3931⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,Z2048,(R u121 Z3039 121)⟩,⟨(R u65 Z441 65),(R u21 Z1462 21),(R u46 (R u37 Z2278 37) 46),Z3352⟩,⟨Z797,(R u128 Z1641 128),Z2547,Z3754⟩,⟨Z1027,Z1865,Z2796,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z159,Z1227,(R Z2086 u33 33),(R Z3155 u117 117)⟩,⟨Z520,(R u14 Z1512 14),(R u46 Z2340 46),Z3495⟩,⟨Z903,(R Z1735 u33 33),(R Z2593 u122 122),Z3821⟩,⟨Z1076,(R u46 (R u37 Z1907 37) 46),Z2837,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z187,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2188,Z3252⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1558,(R Z2406 u15 15),Z3606⟩,⟨Z953,Z1785,Z2676,Z3911⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4114,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2028,(R u121 Z2937 121)⟩,⟨Z402,(R Z1388 u92 92),Z2256,(R u128 (R Z3316 u124 124) 128)⟩,⟨(R u46 (R u14 Z691 14) 46),Z1606,(R u46 Z2450 46),Z3661⟩,⟨(R Z985 u81 81),(R Z1814 u97 97),Z2766,Z3938⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,Z1205,Z2055,(R u57 Z3106 57)⟩,⟨Z489,(R u85 Z1482 85),(R u37 Z2290 37),Z3384⟩,⟨Z822,(R Z1653 u92 92),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3765⟩,⟨Z1038,Z1869,(R Z2803 u117 117),Z4018⟩⟩,⟨⟨Z163,(R u57 Z1239 57),(R u121 Z2102 121),(R u46 Z3178 46)⟩,⟨Z532,(R u14 Z1516 14),(R u46 (R u14 Z2344 14) 46),Z3501⟩,⟨Z921,Z1752,Z2610,Z3854⟩,⟨(R u21 Z1081 21),(R u46 (R u37 Z1913 37) 46),Z2841,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4072,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u21 Z1143 21),(R u101 Z1996 101),(R u128 Z2900 128)⟩,⟨(R Z270 u5 5),(R (R Z1337 u92 92) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3293 128)⟩,⟨(R Z612 u92 92),Z1571,Z2414,Z3612⟩,⟨(R Z959 u17 17),Z1796,Z2683,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,Z2033,(R u121 Z2941 121)⟩,⟨Z406,(R Z1392 u92 92),Z2264,Z3321⟩,⟨(R u14 Z789 14),(R (R Z1627 u28 28) u160 160),(R u128 Z2478 128),Z3668⟩,⟨Z992,Z1822,Z2770,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨Z151,Z4147,Z151,Z151⟩,Z1215,Z2063,(R u57 Z3118 57)⟩,⟨Z501,Z1500,(R u101 Z2322 101),Z3427⟩,⟨Z883,Z1725,Z2579,Z3774⟩,⟨(R u21 Z1044 21),(R u37 Z1879 37),Z2813,Z4024⟩⟩,⟨⟨Z174,(R u57 Z1251 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3209 u110 110) u122 122)⟩,⟨Z542,(R u14 Z1520 14),(R u46 (R u14 Z2348 14) 46),Z3517⟩,⟨Z925,Z1756,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3870⟩,⟨(R u85 Z1103 85),(R u101 Z1938 101),Z2852,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4056,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z2862⟩,⟨Z179,(R u121 Z1274 121),(R Z2167 u122 122),Z3231⟩,⟨Z558,Z1539,Z2385,Z3525⟩,⟨(R Z934 u81 81),Z1765,Z2641,Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2011,(R u57 Z2925 57)⟩,⟨Z333,Z1355,Z2220,(R u128 Z3304 128)⟩,⟨(R Z617 u92 92),Z1583,(R Z2431 u79 79),Z3639⟩,⟨Z970,Z1801,(R Z2694 u124 124),Z3928⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4129,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1196,Z2044,(R u121 Z3036 121)⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),(R Z2274 u124 124),Z3327⟩,⟨Z794,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3746⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2790,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨Z156,Z4164,Z156,Z156⟩,Z1222,(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨Z512,Z1507,(R u46 Z2335 46),Z3488⟩,⟨Z898,Z1730,(R Z2589 u122 122),Z3817⟩,⟨(R u85 Z1062 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2829 u53 53),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4063,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1129,(R u37 Z1972 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z184,Z1293,Z2181,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z565,Z1553,Z2394,Z3551⟩,⟨Z944,Z1774,Z2645,Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4110,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),Z2021,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z375 u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2251,(R u128 (R Z3311 u124 124) 128)⟩,⟨(R u46 (R u14 Z681 14) 46),Z1592,(R u46 Z2437 46),Z3645⟩,⟨Z981,Z1811,Z2753,Z3932⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,Z2049,(R u121 Z3040 121)⟩,⟨(R u65 Z447 65),(R Z1470 u157 157),(R u46 (R u37 Z2281 37) 46),Z3359⟩,⟨(R Z802 u15 15),(R u128 Z1642 128),Z2551,Z3755⟩,⟨Z1031,Z1866,Z2797,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z160,Z1230,(R u121 Z2093 121),Z3158⟩,⟨Z521,Z1513,(R u46 Z2341 46),Z3496⟩,⟨(R Z906 u17 17),(R Z1737 u33 33),Z2594,Z3823⟩,⟨(R u21 Z1077 21),(R u37 Z1908 37),Z2838,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z190,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3257⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1560,(R Z2408 u15 15),Z3608⟩,⟨Z954,(R Z1787 u33 33),Z2677,Z3914⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4115,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2029,(R u121 Z2938 121)⟩,⟨Z403,(R Z1389 u92 92),Z2258,Z3317⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),Z1608,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨(R Z988 u81 81),(R Z1817 u97 97),Z2767,Z3939⟩⟩,⟨⟨⟨Z147,Z4141,Z147,Z147⟩,Z1206,Z2056,(R u57 Z3111 57)⟩,⟨Z495,(R u85 Z1488 85),(R u101 Z2313 101),Z3422⟩,⟨(R (R Z824 u78 78) u79 79),Z1712,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3767⟩,⟨(R Z1039 u92 92),Z1870,Z2806,Z4019⟩⟩,⟨⟨Z164,(R u57 Z1242 57),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z533 u15 15),(R u14 Z1517 14),(R u46 (R u14 Z2345 14) 46),Z3503⟩,⟨Z922,Z1753,Z2613,Z3865⟩,⟨(R u21 Z1082 21),(R u101 Z1932 101),Z2849,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4075,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R u128 Z2903 128)⟩,⟨Z289,(R (R Z1338 u92 92) u122 122),Z2215,(R u128 Z3294 128)⟩,⟨Z613,(R Z1574 u15 15),Z2416,Z3613⟩,⟨(R Z962 u17 17),Z1797,Z2685,Z3922⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4123,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,Z2034,(R u121 Z2942 121)⟩,⟨(R u1 Z417 1),Z1393,Z2267,Z3322⟩,⟨(R u14 Z790 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2483 u110 110),Z3670⟩,⟨Z995,Z1825,Z2771,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z152,Z4150,Z152,Z152⟩,Z1216,Z2064,(R Z3129 u53 53)⟩,⟨Z505,Z1501,(R Z2325 u110 110),Z3428⟩,⟨Z894,Z1726,Z2580,Z3810⟩,⟨(R u21 Z1046 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2814,Z4025⟩⟩,⟨⟨Z175,(R Z1256 u17 17),Z2147,Z3211⟩,⟨Z546,Z1527,(R u46 (R u14 Z2349 14) 46),Z3519⟩,⟨Z927,Z1757,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3871⟩,⟨(R u85 Z1104 85),(R Z1957 u110 110),(R Z2853 u117 117),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
