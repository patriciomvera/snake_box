import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2512676 : Store4 := (node (node (node (node (node (lf 1204359) (lf 131407143297191) (lf 1204359) (lf 1204359)) (node (lf 16040468655) (lf 140204578824383) (lf 16040468655) (lf 16040468655)) (lf 1581121) (lf 120960373522580)) (node (node (lf 7748434236364146507923) (lf 16175177901) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 1376296) (lf 1532083) (lf 1532083)) (lf 118211393167559) (lf 14967087323)) (node (node (lf 6509830173) (lf 131407143362735) (lf 6509830173) (lf 6509830173)) (lf 855784546461073558) (lf 14631420108) (lf 14832738461)) (node (node (lf 127005338443943) (lf 2089211) (lf 127005338443943) (lf 127005338443943)) (lf 12684992669) (lf 132505178595529) (lf 1008928926708973774))) (node (node (node (lf 11074183301) (lf 1071984270166769830) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605713) (lf 3162411) (lf 35737416605713) (lf 35737416605713)) (lf 4362469408) (lf 6308945942)) (node (node (lf 1237015) (lf 1941677) (lf 1237015) (lf 1237015)) (node (lf 12684927125) (lf 1753174) (lf 12684927125) (lf 12684927125)) (lf 127007083520135) (lf 1810525)) (node (node (lf 53328528777233) (lf 62129789829200) (lf 53328528777233) (lf 53328528777233)) (lf 12819341499) (lf 15906480325) (lf 53332690001999)) (node (node (lf 127005875364007) (lf 16846266557) (lf 127005875364007) (lf 127005875364007)) (lf 35738356211759) (lf 132506252353741) (lf 53332622835744))) (node (node (node (lf 13355786375) (lf 15638257833) (lf 13355786375) (lf 13355786375)) (node (lf 62125695639569) (lf 3293515) (lf 62125695639569) (lf 62125695639569)) (lf 1646789) (lf 972895731106496662)) (node (node (lf 100065692762246) (lf 69826572574767) (lf 100065692762246) (lf 100065692762246)) (node (lf 103366039732372) (lf 2080894) (lf 103366039732372) (lf 103366039732372)) (lf 963883583378350214) (lf 15101305051)) (node (node (lf 11611218085) (lf 1085498367919390896) (lf 11611218085) (lf 11611218085)) (lf 12953559227) (lf 16040714439) (lf 8523620447)) (node (node (lf 8560081976655523119240) (lf 137454792966332) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823216705591) (lf 1728659) (lf 1013431976714698912))) (node (node (node (lf 10134659219) (lf 15638012073) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 1179664) (lf 132503030833321) (lf 132503030833321)) (lf 1613957) (lf 14564384969)) (node (node (lf 4228128791) (lf 140203907735759) (lf 4228128791) (lf 4228128791)) (node (lf 855785096552530086) (lf 131952670539816) (lf 855785096552530086) (lf 855785096552530086)) (lf 8560262138234951729288) (lf 1843421)) (node (node (lf 1417381) (lf 1859795) (lf 1417381) (lf 1417381)) (lf 1581245) (lf 53331750395977) (lf 140202833862871)) (node (node (lf 15906349229) (lf 8523726910) (lf 15906349229) (lf 15906349229)) (lf 106115691372719) (lf 14832836757) (lf 129757943185572)))) (node (node (node (node (lf 9798992004) (lf 1071984270166999238) (lf 9798992004) (lf 9798992004)) (node (lf 16040452263) (lf 140204511707358) (lf 16040452263) (lf 16040452263)) (lf 4362584112) (lf 120960776175764)) (node (node (lf 1220755) (lf 16175177933) (lf 1220755) (lf 1220755)) (node (lf 1466515) (lf 1490998) (lf 1466515) (lf 1466515)) (lf 113812943986823) (lf 16846135515)) (node (node (lf 6509830161) (lf 1144046262788341966) (lf 6509830161) (lf 6509830161)) (lf 12953526455) (lf 6241787981) (lf 1810589)) (node (node (lf 100616656707719) (lf 2056411) (lf 100616656707719) (lf 100616656707719)) (lf 1564735) (lf 132506252353743) (lf 1843297))) (node (node (node (lf 13221666949) (lf 1071983720075411622) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446957) (lf 3309867) (lf 62126769446957) (lf 62126769446957)) (lf 869299194305052832) (lf 51682885550102)) (node (node (lf 5838921751) (lf 1957999) (lf 5838921751) (lf 5838921751)) (node (lf 103366442500260) (lf 1835104) (lf 103366442500260) (lf 103366442500260)) (lf 127008023109831) (lf 53332555816989)) (node (node (lf 53330676293661) (lf 62129789829168) (lf 53330676293661) (lf 53330676293661)) (lf 16845889723) (lf 15906611405) (lf 69825498701911)) (node (node (lf 127005338427527) (lf 16779149532) (lf 127005338427527) (lf 127005338427527)) (lf 4362592311) (lf 132505178546321) (lf 53332488618016))) (node (node (node (lf 13355901063) (lf 132506789404841) (lf 13355901063) (lf 13355901063)) (node (lf 91880723694654925561987088) (lf 3178833) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13490495621) (lf 999917878962077846)) (node (node (lf 102265051635858) (lf 69826438291503) (lf 102265051635858) (lf 102265051635858)) (node (lf 103366442385556) (lf 105563585773596) (lf 103366442385556) (lf 103366442385556)) (lf 1035941177416278150) (lf 1810651)) (node (node (lf 11342749829) (lf 2056419) (lf 11342749829) (lf 11342749829)) (lf 12953559227) (lf 16040845519) (lf 8523604055)) (node (node (lf 163831125229612) (lf 15839494332) (lf 163831125229612) (lf 163831125229612)) (lf 8523341879) (lf 14698602707) (lf 1892579))) (node (node (node (lf 10403094675) (lf 1941613) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 85771570872336) (lf 132504104607917) (lf 132504104607917)) (lf 1630279) (lf 123709622509769)) (node (node (lf 6375858209) (lf 140203907735727) (lf 6375858209) (lf 6375858209)) (node (lf 855785096552530070) (lf 139649252048936) (lf 855785096552530070) (lf 855785096552530070)) (lf 8560262142083443769480) (lf 15101305037)) (node (node (lf 1351813) (lf 1859763) (lf 1351813) (lf 1351813)) (lf 12953559213) (lf 62128917192777) (lf 140202833862863)) (node (node (lf 4228259887) (lf 8523595838) (lf 4228259887) (lf 4228259887)) (lf 140200686117039) (lf 120960776290500) (lf 127558517031076)))) (node (node (node (node (lf 10000343173) (lf 1071984270166999206) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 140204511707326) (lf 16040583343) (lf 16040583343)) (lf 4362584096) (lf 1761367)) (node (node (lf 1286293) (lf 16175177901) (lf 1286293) (lf 1286293)) (node (lf 12282388627) (lf 1572928) (lf 12282388627) (lf 12282388627)) (lf 127008023060679) (lf 16846119067)) (node (node (lf 6510092321) (lf 1144046262788145326) (lf 6510092321) (lf 6510092321)) (lf 12416639145) (lf 14832771277) (lf 1826911)) (node (node (lf 127005875314855) (lf 2056379) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244535) (lf 132505178595473) (lf 53332622934096))) (node (node (node (lf 10134560903) (lf 16175145191) (lf 10134560903) (lf 10134560903)) (node (lf 35737416572945) (lf 3178801) (lf 35737416572945) (lf 35737416572945)) (lf 13758963909) (lf 999917878962176198)) (node (node (lf 118209782145171) (lf 69826572574823) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366442500244) (lf 1884262) (lf 103366442500244) (lf 103366442500244)) (lf 127007486173319) (lf 53332555702301)) (node (node (lf 123708011454609) (lf 62129789599792) (lf 123708011454609) (lf 123708011454609)) (lf 12550824091) (lf 16040730831) (lf 6510338135)) (node (node (lf 127005875298439) (lf 16779149500) (lf 127005875298439) (lf 127005875298439)) (lf 69823350956087) (lf 1761491) (lf 1013431976714764496))) (node (node (node (lf 92918464454791) (lf 16175145161) (lf 92918464454791) (lf 92918464454791)) (node (lf 132503030849705) (lf 3318163) (lf 132503030849705) (lf 132503030849705)) (lf 13490495621) (lf 999917328870719638)) (node (node (lf 119859250954395) (lf 132507192058063) (lf 119859250954395) (lf 119859250954395)) (node (lf 1499191) (lf 123155772080156) (lf 1499191) (lf 1499191)) (lf 8560262142083443769540) (lf 14832853149)) (node (node (lf 1384613) (lf 2056403) (lf 1384613) (lf 1384613)) (lf 1548475) (lf 1712209) (lf 123710025195735)) (node (node (lf 12483674284) (lf 2089087) (lf 12483674284) (lf 12483674284)) (lf 106115691405495) (lf 14430134419) (lf 15906414757))) (node (node (node (lf 14161191059) (lf 1974509) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607913) (lf 139647641436176) (lf 132504104607913) (lf 132504104607913)) (lf 56630687899719) (lf 15101272265)) (node (node (lf 1318945) (lf 132507191861423) (lf 1318945) (lf 1318945)) (node (lf 828762948696850582) (lf 131954281152576) (lf 828762948696850582) (lf 828762948696850582)) (lf 8560262142083443753096) (lf 15101304989)) (node (node (lf 100617059377319) (lf 1728691) (lf 100617059377319) (lf 100617059377319)) (lf 1548461) (lf 101553901283135817486237712) (lf 140202699612375)) (node (node (lf 7449485359) (lf 69826371108926) (lf 7449485359) (lf 7449485359)) (lf 140200551866551) (lf 120960776290452) (lf 129757540286628)))) (node (node (node (node (lf 13221568645) (lf 1044962122311188646) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 140204511576254) (lf 1450033) (lf 1450033)) (lf 35738289045536) (lf 6308945990)) (node (node (lf 1220741) (lf 1941709) (lf 1220741) (lf 1220741)) (node (lf 12416491669) (lf 1638472) (lf 12416491669) (lf 12416491669)) (lf 118210990497927) (lf 9224371956933029675162)) (node (node (lf 35736342732817) (lf 1974385) (lf 35736342732817) (lf 35736342732817)) (lf 12953526441) (lf 14832738501) (lf 69825498701915)) (node (node (lf 127004935774343) (lf 16846266589) (lf 127004935774343) (lf 127004935774343)) (lf 69823350956091) (lf 132505178579145) (lf 53332622934048))) (node (node (node (lf 11208302727) (lf 15638257865) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446953) (lf 3162443) (lf 62126769446953) (lf 62126769446953)) (lf 13758963909) (lf 999917878962176150)) (node (node (lf 118209782145159) (lf 69826572574799) (lf 118209782145159) (lf 118209782145159)) (node (lf 101167016476820) (lf 1966192) (lf 101167016476820) (lf 101167016476820)) (lf 127008023044231) (lf 15101305051)) (node (node (lf 11611218085) (lf 1085498367919587504) (lf 11611218085) (lf 11611218085)) (lf 16845856923) (lf 14966972615) (lf 69825498701903)) (node (node (lf 6789194545579406164104) (lf 16779018428) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8523358271) (lf 1794259) (lf 1013431976714764448))) (node (node (node (lf 110512261111943) (lf 16175145129) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607919) (lf 3187075) (lf 132504104607919) (lf 132504104607919)) (lf 1679557) (lf 15101272279)) (node (node (lf 88521223397525) (lf 132507192058031) (lf 88521223397525) (lf 88521223397525)) (node (lf 4161200150) (lf 139648446742556) (lf 4161200150) (lf 4161200150)) (lf 7969930299079227113608) (lf 15101305037)) (node (node (lf 11342749829) (lf 2056371) (lf 11342749829) (lf 11342749829)) (lf 12953559213) (lf 53331750412361) (lf 123710025162959)) (node (node (lf 7315267629) (lf 8523726942) (lf 7315267629) (lf 7315267629)) (lf 140200686117051) (lf 14161584277) (lf 129757943185604))) (node (node (node (lf 14161207443) (lf 16175177933) (lf 14161207443) (lf 14161207443)) (node (lf 1499315) (lf 1277980) (lf 1499315) (lf 1499315)) (lf 56630687948871) (lf 123159866687688)) (node (node (lf 4362346525) (lf 140203773452463) (lf 4362346525) (lf 4362346525)) (node (lf 855785096552431766) (lf 139650862661696) (lf 855785096552431766) (lf 855785096552431766)) (lf 181425459019852) (lf 1810637)) (node (node (lf 96218610196615) (lf 137454121795762) (lf 96218610196615) (lf 96218610196615)) (lf 1548445) (lf 123709085573321) (lf 140202699579599)) (node (node (lf 11879702695) (lf 140204578824415) (lf 11879702695) (lf 11879702695)) (lf 140200551833775) (lf 118761350267028) (lf 7382818886)))))
set_option maxRecDepth 65536 in
private def p2512676 : Prog := (q (q (q (q (q (q (q (q (w 0xb0601f80eb0209 0x61a161c11d030d 0x1d208fc11f0392 0x63207bc0f701f6) (w 0x4740c540fb83be 0x72612d82048317 0x9740bb80550161 0xb1e10e826a858b)) (q (w 0xce01b801b0065 0x64a01bc26104d5 0x5fa0c9c1d70242 0xac2089c0270226) (w 0x98413742c9806e 0xb3610e80368597 0xaea15ec2bf057a 0xb2215cc2b9059a))) (q (q (w 0x36416542bb843a 0xb2615282b1057f 0x9b2167c10d02f5 0x3b413d42d184c2) (w 0x60e086818285a7 0xa4216ac21d04e5 0x1cc09f828b052a 0xb6606c826e85af)) (q (w 0x2fa16dc0df04dd 0x3f403a42dd80ba 0x6ee0dd81ec81fb 0xb6a145c28b00e5) (w 0x7040c141bd837a 0xb6e08881fa8307 0x1d2141c2610505 0x61a16fc0d501ba)))) (q (q (q (w 0x89c0fb41878396 0x86051802085c3 0x1d2171c09f0155 0x34403a406180c2) (w 0xb9611481f881a3 0x7ea173c2610509 0x1040f342e98232 0x33c066825e85d7)) (q (w 0x33e06b80d0819b 0x3460e980ef04f5 0x1d206bc22d04ed 0x63207ac0f501f2) (w 0x5d40c842ed83ae 0x912177c02d02eb 0x7cc10242f182a2 0xbd6008820685e7))) (q (q (w 0x3f217bc25b0155 0x4a409d40fd81fe 0x92e116824a81ff 0x24614c8091055d) (w 0x7f217cc1b902f9 0x64a17dc26b04a6 0xa2403941938336 0xa26147813e80e7)) (q (w 0x1ca09fc291027d 0xa5c1444073852e 0x4fe14a813e8513 0xa3e075802b016d) (w 0x2ba148c0fd0175 0x58c0f6429580a6 0x2600480aa852f 0x9ea17ec261050d))))) (q (q (q (q (w 0x23c08442ff838e 0xc0e0e381e68603 0x9ba182c0c305c5 0x6ac181430784ca) (w 0x3cc0e8827c8357 0x3ee09080fa8607 0x2ea184c1bf059d 0x1f413c40bb8186)) (q (w 0x1cc146407b80f6 0x574144829280e7 0x27c06180ac80fb 0xbc01680028187) (w 0x30e06c80c282bb 0xa26058825704dd 0x80a073c0e704f5 0x5b40c04203824a))) (q (q (w 0x2ee04f80ba851b 0x812149c0270005 0x642185c23700d2 0x9b2186c127005e) (w 0x894136430f84ca 0x4fa188c07505be 0x1d20e3c1cf038e 0x50204bc09b012e)) (q (w 0x8c001409b8242 0xc560b681128627 0x2da149c0230525 0x1c09a40b781da) (w 0x8c0bf40078276 0x2600480ac8277 0xde11181bf006d 0x632111c05d0171)))) (q (q (q (w 0x6bc0a0431783ba 0xc6e0e681e68633 0xbd218ec0ed0209 0x56c0f4400f801e) (w 0x88402c81f885eb 0xc860b68190863f 0xc8e0ce811102f5 0x5f2192c1b904e5)) (q (w 0x602193c17b0016 0x4440bf41f583ea 0xcae0e182708653 0x8a413080db04d9) (w 0x6f613081bc84db 0x53e0c7814f0321 0x5fe0be814702fd 0x63a196c04503cd))) (q (q (w 0x7e2197c18d0026 0x7140f64331843a 0x664184433382aa 0x874187433582da) (w 0xcde0f981fa861f 0x93219cc0ed0205 0x8f4127433b811e 0x4ce099818c867b)) (q (w 0x63a19fc0450209 0xfc084418f82e6 0xd0e0dc817a8683 0x2ba1a2c0650179) (w 0x31402a8347813e 0xace06f82b28693 0x860b880230041 0x1d21a5c0fd05cd)))))) (q (q (q (q (q (w 0x9bc13580790192 0xc5e0b983168193 0x622167c1b7059d 0x9c14a434d83a6) (w 0xc560cc8314852b 0xbaa179c06905e5 0x164172434f83a2 0x3ce079827a86a3)) (q (w 0x9ee0b681990651 0xc6a101c1f30405 0x8ec067431b8352 0x5b40cb82f886a7) (w 0x5d600c817486ab 0x9cc144825503e9 0x37c0e1828984de 0x5241394357804a))) (q (q (w 0x47608e81fe8293 0x7fe11280dd04e5 0x10e02080430535 0x79a14dc1970685) (w 0xcfa0a1c1e90286 0x83c10140ef81de 0x1f404482d683cf 0x6840a9814080fb)) (q (w 0xafc0a582e705fa 0xa7a044c0d905a2 0x9b407b41a185d6 0x522044c0890407) (w 0xd4c1734147828e 0x4de0a281368293 0x4340bf8327000a 0x51606282e2800b)))) (q (q (q (w 0xa52136c12f040d 0xac05b4295818a 0x2c00d8002816f 0x6e0b6829a8017) (w 0xa6e0dc816d064d 0x92216bc04505e9 0xaca175c24d00ee 0x98415b42b381b2)) (q (w 0xbd616a82c701be 0xaac15881bd053d 0x22604482b0837b 0x1b41034343854a) (w 0x30e06182a286a7 0xa2a1acc25303ed 0x8b419d40e981d2 0x15410883368677))) (q (q (w 0x88e07e8222866f 0x25604a809900e9 0x78204cc0550289 0x51617e82e702a6) (w 0xa920f0c09f0689 0x58c0f840c38186 0x85c10e835885cf 0x1441724345858e)) (q (w 0x8de11b820480a3 0x942172c1cd0659 0x13c03a432d847a 0xd6605680b30142) (w 0x502072c0e501d1 0x54c17e40e982d2 0x7ea142c261050a 0x81208ac11500b6))))) (q (q (q (q (w 0xc3c04b423f847e 0x1d4030823e85fb 0x43e08782e0847f 0xd2a03fc07f049d) (w 0x20c03f423b8476 0x93e131814080ff 0xa6a14ac09f0529 0x3140f0429b832e)) (q (w 0x9c412e81f483c3 0x2cc0e180ad04ae 0xd62056c0df004a 0x38c13e41f585be) (w 0x82412d822b0182 0x62408d8029040e 0xb9208dc1cb030e 0xc1c03a41878352))) (q (q (w 0x94c137420985be 0x6cc0df814084b7 0x9760348074837f 0x15e0f9805705d1) (w 0x502138c0290311 0x19408d42e1822e 0xa41a6411b8426 0x6cc0b7817a8053)) (q (w 0x36c07b81488427 0x89407b814481b7 0x36c16582d10366 0x36e15281e3030a) (w 0x3de14e816504a1 0xb1c1a2826305c1 0x5260d98140828b 0x58c173815304a1)))) (q (q (q (w 0x33c04b832c82c7 0x6e415d409781a6 0xae015818881a7 0xac4151823b0411) (w 0x1d20b2c1b903fe 0x9940288095067a 0x51410b821d04a6 0x51613a8342812b)) (q (w 0x904035812d0415 0x15412b80aa80d7 0x4b606c80c705b2 0x57e0ce815f03d9) (w 0x6820c4c1ff0411 0x6b40f541a18352 0x72c015415982b2 0xfe01f82b48057))) (q (q (w 0xaf40d6c0d905a9 0x89618d81ff848e 0x70c06d8041056d 0xa9206dc22503fe) (w 0x25c0df41ad835a 0x8ac17e8250812f 0x72c10e809704ee 0x6a40f28155054a)) (q (w 0x25e06d81cb035a 0x2a617d80a90301 0x424043808d01ed 0x12c05482e1047a) (w 0x91c15c818905ea 0x98c12a82cd043a 0x61c06882d5058e 0x67a046c2ab012e))))))) (q (q (q (q (q (q (w 0x25e0be81810222 0xb22054c08d055d 0x10415940db8636 0x80c142404181b6) (w 0xa94130826f037e 0xa92020c2b10082 0x35c15640db81b2 0xc035814081ef)) (q (w 0x25c035c023004e 0x89c12a82630412 0x9bc12d80f70452 0xabc0e5818504e6) (w 0x68402080db011a 0x10602081cb06ae 0x2a402083010541 0x1aa020c041008a))) (q (q (w 0x9bc144820904c6 0x104155406b83e6 0x41404580e48083 0x78c020408b8212) (w 0x22e09f808a811b 0xac204bc28f0289 0x262015c0970056 0xa8c04682a501b2)) (q (w 0x88c16f40978056 0x2a604f80c501ba 0xac151808d0132 0x18c18981f481cb) (w 0xa5406280bf05ba 0x1f408340298052 0x47c11981e90286 0xa407182ff04fa)))) (q (q (q (w 0x23404b80e70586 0x394158802b0546 0xa408d82ac8053 0xac151808d055e) (w 0x782014c0e50562 0xa406b82ad04e2 0xa8c04680e50562 0x25c02281cd0056)) (q (w 0xae10c82da8053 0x35405082c504bd 0xc9203ec261047e 0x104046c21d01b6) (w 0x58c07481f0812f 0xce41698087038a 0x98c0768105007a 0xa8c0dc821d04d6))) (q (q (w 0xf604b804101a6 0x234020c0290555 0x2d40688164811b 0xf6020803d011a) (w 0x62a046c1d301ad 0x42408180390076 0x2341584039811e 0x38c026810a8077)) (q (w 0x92c13c80870122 0xabc15082c9045a 0x6e406c83250436 0xa94156803d0082) (w 0xa8401c82ae809b 0xe6026803d054e 0x23c1ab8341053d 0x23615082af009b))))) (q (q (q (q (w 0x93201cc0390559 0x24611680d70666 0x25e09e80110269 0x5540f681c501ad) (w 0x514158822d0492 0x9540ce826b0436 0x2d615781b90646 0x84c0a081db02bd)) (q (w 0x9ac113819d0222 0xac40dc832304aa 0x674157808f0122 0xe401e82a1016a) (w 0xe615680410372 0xf60dc8095058d 0xaa047c22d0239 0x6f2015c32304b2))) (q (q (w 0xabc04780290582 0x264054803a8053 0xac15380290546 0xabc02a812d054a) (w 0xe402081b9007a 0x8a40354029855a 0xa9406c8273044e 0xae01480410372)) (q (w 0x8da01cc11903f9 0x7cc106821d00fe 0xb7c0158029011a 0xe602d80388077) (w 0xec0dc82d50119 0x1c201dc0410056 0x1d400781c90102 0x2dc158403d80c2)))) (q (q (q (w 0xf400140418546 0x10201ec0a30142 0xcdc03e802b0692 0x7cc01d821100a2) (w 0x9a412f40418052 0x14402a803d03f2 0x1c201ec1f30422 0x11c0438299002a)) (q (w 0xa7c07681050206 0x19c10880550562 0xc01e80990546 0x104011802502ee) (w 0xcdc028805700fa 0xa401d821103e6 0x65c0c640158056 0x354019402982da))) (q (q (w 0x98c0b782f9034e 0x7bc131826f0362 0x54154402b8362 0x66c090818c8067) (w 0x1c001403b83ae 0x7cc12e820a800f 0xae0ea802a807b 0x1060e7822f04f9)) (q (w 0xc72023c0eb067d 0x1cc049404b8096 0x15e078827880a3 0xcba030c22d0605) (w 0x754197406b83ae 0x97c0d2814080e3 0x332039c1f30256 0x7da03ec02102e2)))))) (q (q (q (q (q (w 0x4ac176407f843e 0x21e0b8813a8103 0x5f2046c1d5031d 0x8c0be408f836a) (w 0x20c103409182e2 0x91409281f3041e 0x77c14140838486 0xb405e40938472)) (q (w 0x2c0d34095814a 0x464146400b82f6 0x32404282828133 0x912052c261050e) (w 0x4a41a940a9810a 0xbcc04280c0816b 0x99412f408580d2 0x2de04f81f302e2))) (q (q (w 0x7cc034835100e9 0x8840544069816e 0x1d4053828103f2 0x21406080bd04be) (w 0x2dc04f8019003a 0x1a4102820702a2 0x1e4058401d83e6 0x93a03cc05903f2)) (q (w 0x7c098825f021e 0x1e403a8085005a 0x81c1028151003a 0x7cc00080b700d2) (w 0x1fc0a04001813e 0x32c12f816f05c2 0x80409880130182 0xc2c18f8075013e)))) (q (q (q (w 0xa00ec23503e6 0xa00fc06d00b6 0x1b400f806985d2 0x400e8207003f) (w 0x16c034401d83e6 0x7c102405b8006 0x7ea00fc00103e6 0x97c02c807902ee)) (q (w 0x304178828101fa 0x1b41038013010a 0x404f81f300b6 0x4540014013803e) (w 0x4c00e80b500d3 0x4e00081f3003e 0x60f9800100b5 0x4c000812f06a5))) (q (q (w 0x52c0a0400183e6 0x4e04c80390346 0x45c0c081c10069 0x1f403981a5003b) (w 0x4c001802d0042 0x4ac0b6829304be 0x27c0f98033025e 0x6940b6801c8027)) (q (w 0x8a40e18272803b 0x54c01e803501c2 0x6540d2801d0282 0x4c016802100fa) (w 0x7cc04f816d04be 0x2641338038803b 0x54c13f80a8803f 0x1b40ca820b0182))))) (q (q (q (q (w 0x9c00f4021805e 0xc011801c803f 0x5b412f8021003e 0x4106809f03e6) (w 0xc12000c0330026 0x4e07a80cf00b2 0x1c200ec19d059d 0x3e4009401f82e6)) (q (w 0x860ec832e8027 0xd60b781af0645 0x7a201cc09f0179 0x1dc028403d82ae) (w 0x502028c249049a 0x4d200fc01f00d6 0x23404d40598246 0xb60cd802d05de))) (q (q (w 0x2c202dc34f053d 0x23a035c0a30046 0x3c07f406d82de 0x6cc005817c801f) (w 0xb840bd400b84c6 0x140ba800280e3 0x4da002c16d02fe 0x434002817b001a)) (q (w 0x66407d81410642 0x160cc831702da 0x932039c1690375 0x1c203ac23100f6) (w 0x72038c19702da 0xc9c001401d82da 0x1de0cd816d061a 0xb603b801d0059)))) (q (q (q (w 0xc4046809b0321 0xb40b6819b003e 0x2340a0402d803a 0x740cd80190326) (w 0x5b40cd817d005a 0x5040b6803a8033 0x6600c81af036e 0x6c0a7808d05c1)) (q (w 0x7aa00ec16d032e 0x162016c2ab0086 0x1a4018c14102c2 0x60c194806d04b2) (w 0x4440438215004a 0x4440438002804b 0xc40b380968077 0x45412c81128063))) (q (q (w 0x444018803a8087 0xb2018c2150086 0x6a401a802502aa 0x10c001809702d6) (w 0x4440bd8087042a 0xca012c03102de 0x2ea012c0250332 0xc54189402d82ba)) (q (w 0x774005403184f6 0xc2400281270136 0x24400f8002800b 0x6c14d8197028e) (w 0x6e416c82550066 0x4c016400b81b2 0xafc0a582d08027 0x154150401b81b2)))))))) (q (q (q (q (q (w 0xb6022803e803f 0xa82019c04f0541 0x85c1504035813a 0xfe10882a08077) (w 0xa82021c2190541 0x5c1504045818e 0x13e02982a0802f 0xa82029c0c50541)) (q (w 0x17c150405580ba 0x17603382a080b3 0xa8202fc0650541 0x1bc150406380c6) (w 0x534007800680cb 0x79c10781f30106 0x441904007824a 0x7c1a3400d801a))) (q (q (w 0x5e40068064801f 0xc137831100b2 0x2ac01382570142 0x364022806b0166) (w 0x75c14b400d806a 0x76401081328023 0x5f40bf8318806b 0xcc17140598526)) (q (w 0x13e02780ae8067 0x14c031802f0071 0x14c06e8032805f 0x2402a82de8067) (w 0xa4407e815d0172 0x2604f80530066 0xa8c15280470555 0x6640b680048067)))) (q (q (q (w 0x260048032800b 0xdc04981490149 0x27c029804e808f 0x544141404f82ba) (w 0x240cb80350052 0x1413a808902da 0x9d40448032800b 0xc013804e8013)) (q (w 0x14c01780950072 0x20402c400380be 0x860b681970042 0x22014c05d04d9) (w 0xe00280030042 0x9d4157804d0685 0xaba001c0470006 0x6c15582a505ae))) (q (q (w 0x5040ec81c5006e 0x1600181df03ba 0x7740a08335054d 0xe002800303be) (w 0x502002c15b0675 0x26039802b0022 0x460ea81d700e1 0x260cb81b90012)) (q (w 0x3ca00dc025054d 0x57400e402183a2 0xf409f401d8536 0x960ac81ab038e) (w 0x92015c1a900b5 0x37c19540258092 0x49c00b81388067 0x44401881990086))))) (q (q (q (q (w 0x12c00682a4802f 0xaac1298033053e 0x2410e803b0662 0xaa400182b1003e) (w 0x564045400d802a 0xbfc1ab829f005a 0x3b415782ab0082 0xaa400182b1054a)) (q (w 0x44197402d802a 0xd540dc81970526 0x54154816d005a 0xa2c01280508023) (w 0x8b403a805705d6 0xfc014402582b6 0xa4c14f8025055a 0xaac05980ad05ee))) (q (q (w 0x40400580d9008a 0x7c00682af0022 0x5c15380030562 0x3a006c0150552) (w 0xa8c029802f0526 0x3600a82a9001a 0x8c00380610559 0x9ec0cc82af0556)) (q (w 0xac4153801b0032 0x66418640078006 0x5b415382a30062 0x4e0138012801f) (w 0xb52003c007001d 0xa9406c83570056 0x3e00182b101de 0x5e00180210561)))) (q (w 0x1415280130185 0x4156800f055e 0x3400380170546 0xa8a000c0030562) (w 0x2c00e80090022 0xaa400380010556 0x2a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2512676 : (runProg 5 (evenMask 217) (s2512676,get4 s2512676 0) p2512676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  intro h12 h15 h28 h30 h44 h52 h58 h59 h60 h64 h76 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u90 := (R (R (R Z3923 u12 12) u26 26) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u106 := (R (R (R Z3929 u12 12) u42 42) u76 76)
  have u114 := (R (R (R Z3932 u12 12) u50 50) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u126 := (R (R (R Z3938 u12 12) u62 62) u76 76)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2512676 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z2639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1159 85),Z3252,(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1606,(R (R u106 Z2168 106) u122 122)⟩,⟨⟨Z455,(R u114 Z2792 114),Z455,Z455⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z3922 u12 12) u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z1796,(R u101 Z2304 101)⟩,⟨⟨(R u15 Z781 15),Z2851,(R u15 Z781 15),(R u15 Z781 15)⟩,(R Z1393 u123 123),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u106 Z2373 106)⟩,⟨⟨Z969,(R u126 (R u121 Z3132 121) 126),Z969,Z969⟩,(R u126 Z1546 126),Z2043,(R Z2430 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2645 u123 123),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,Z3517,Z1196,Z1196⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨Z512,(R u126 (R u114 Z2797 114) 126),Z512,Z512⟩,⟨(R u90 Z1331 90),(R (R Z3930 u12 12) u76 76),(R u90 Z1331 90),(R u90 Z1331 90)⟩,Z1801,Z2329⟩,⟨⟨Z792,(R (R (R Z2880 u52 52) u64 64) u184 184),Z792,Z792⟩,(R u85 Z1475 85),(R u101 Z1937 101),Z2387⟩,⟨⟨Z980,(R u126 Z3193 126),Z980,Z980⟩,Z1558,Z2051,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u114 Z2677 114),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,Z3668,Z1201,Z1201⟩,(R u114 (R u106 Z1752 106) 114),(R Z2220 u123 123)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z2815,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z3939 u12 12) u76 76),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,(R Z1813 u97 97),(R u126 Z2358 126)⟩,⟨⟨(R u114 Z922 114),(R Z2909 u128 128),(R u114 Z922 114),(R u114 Z922 114)⟩,(R u90 Z1527 90),(R u101 Z1996 101),(R u15 Z2392 15)⟩,⟨⟨Z1038,(R u126 (R Z3209 u122 122) 126),Z1038,Z1038⟩,Z1566,(R u121 (R u106 Z2100 106) 121),(R Z2485 u128 128)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R u114 Z2689 114),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1221,(R (R Z3895 u12 12) u76 76),Z1221,Z1221⟩,(R u114 (R u106 Z1758 106) 114),(R u106 Z2251 106)⟩,⟨⟨(R u15 Z730 15),Z2840,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1389 u123 123),Z4030,(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z1868,(R u126 (R u106 Z2367 106) 126)⟩,⟨⟨(R u114 (R u90 Z927 90) 114),(R u121 Z2942 121),(R u114 (R u90 Z927 90) 114),(R u114 (R u90 Z927 90) 114)⟩,(R u126 (R u90 Z1539 90) 126),Z2022,Z2414⟩,⟨⟨(R u85 Z1111 85),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1584,(R u106 Z2156 106),(R (R u114 Z2589 114) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z2641 u123 123),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u85 Z1168 85),(R (R Z3258 u123 123) u128 128),(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R u106 Z2169 106) u122 122)⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R u126 Z2793 126),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z3924 u12 12) u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z1798,(R u101 Z2310 101)⟩,⟨⟨(R u15 Z786 15),(R Z2853 u117 117),(R u15 Z786 15),(R u15 Z786 15)⟩,(R u90 Z1421 90),(R u37 Z1907 37),(R u126 (R u106 Z2374 106) 126)⟩,⟨⟨Z970,(R u126 (R u121 Z3137 121) 126),Z970,Z970⟩,Z1553,Z2045,Z2435⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2646 u123 123),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,Z3524,Z1197,Z1197⟩,(R Z1656 u128 128),(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u15 Z531 15),Z2806,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z3931 u12 12) u76 76),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,Z1808,Z2333⟩,⟨⟨Z793,(R (R (R Z2881 u52 52) u64 64) u184 184),Z793,Z793⟩,(R u85 Z1488 85),(R u101 Z1939 101),Z2388⟩,⟨⟨Z981,(R (R u126 (R Z3205 u122 122) 126) u128 128),Z981,Z981⟩,(R u15 Z1559 15),Z2056,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2680,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1203,Z3689,Z1203,Z1203⟩,(R u106 Z1753 106),(R Z2221 u123 123)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z2824,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,⟨(R (R u90 Z1340 90) u122 122),Z3946,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,(R Z1814 u97 97),(R u126 (R u106 Z2361 106) 126)⟩,⟨⟨(R u90 Z923 90),(R u121 Z2939 121),(R u90 Z923 90),(R u90 Z923 90)⟩,(R u126 Z1530 126),(R u101 Z1998 101),(R u15 Z2401 15)⟩,⟨⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,(R u15 Z1572 15),(R u121 Z2102 121),(R u121 (R u114 Z2516 114) 121)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z2753,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1223,Z3896,Z1223,Z1223⟩,Z1765,Z2254⟩,⟨⟨(R u15 Z734 15),Z2841,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1390 u123 123),Z4033,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z1869,(R u126 Z2369 126)⟩,⟨⟨(R u114 (R u90 Z929 90) 114),(R u121 Z2943 121),(R u114 (R u90 Z929 90) 114),(R u114 (R u90 Z929 90) 114)⟩,(R u126 Z1541 126),Z2028,Z2416⟩,⟨⟨(R u21 Z1131 21),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z1588,(R (R u106 Z2164 106) u122 122),(R (R u114 Z2591 114) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z2642 u123 123),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1170 85),(R (R Z3259 u123 123) u128 128),(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2170⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R u126 Z2794 126),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u121 Z1277 121),(R (R Z3925 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z1799,(R u101 Z2322 101)⟩,⟨⟨(R u15 Z787 15),(R Z2856 u117 117),(R u15 Z787 15),(R u15 Z787 15)⟩,(R u90 Z1422 90),(R u101 Z1933 101),Z2382⟩,⟨⟨Z971,(R u126 (R u121 Z3138 121) 126),Z971,Z971⟩,Z1554,Z2047,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u114 Z2674 114),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1199,Z3545,Z1199,Z1199⟩,(R u106 Z1749 106),(R Z2217 u123 123)⟩,⟨⟨Z554,Z2811,Z554,Z554⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z3933 u12 12) u76 76),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,Z1810,Z2344⟩,⟨⟨Z823,(R (R (R Z2884 u52 52) u64 64) u184 184),Z823,Z823⟩,(R u85 Z1490 85),(R u101 Z1987 101),(R u15 Z2389 15)⟩,⟨⟨Z982,(R (R u126 (R Z3206 u122 122) 126) u128 128),Z982,Z982⟩,Z1560,(R u121 (R u106 Z2093 106) 121),(R Z2482 u128 128)⟩⟩,⟨⟨⟨Z173,(R u114 Z2685 114),Z173,Z173⟩,⟨Z1215,Z3756,Z1215,Z1215⟩,(R u114 Z1754 114),(R Z2222 u123 123)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z2838,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,⟨Z1341,Z3952,Z1341,Z1341⟩,Z1865,(R u106 Z2362 106)⟩,⟨⟨(R u114 (R u90 Z924 90) 114),(R u121 Z2940 121),(R u114 (R u90 Z924 90) 114),(R u114 (R u90 Z924 90) 114)⟩,(R u126 (R u90 Z1533 90) 126),Z2011,Z2409⟩,⟨⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3211,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,Z1580,(R u121 Z2106 121),(R u114 Z2586 114)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R u126 (R u114 Z2790 114) 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1226,Z3917,Z1226,Z1226⟩,Z1773,(R u106 Z2260 106)⟩,⟨⟨Z777,Z2842,Z777,Z777⟩,⟨(R Z1391 u123 123),Z4075,(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z1870,(R u126 Z2371 126)⟩,⟨⟨Z967,(R u121 Z2944 121),Z967,Z967⟩,(R u126 (R u90 Z1544 90) 126),Z2034,Z2420⟩,⟨⟨(R u21 Z1133 21),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z1592,(R (R u106 Z2166 106) u122 122),(R (R u114 Z2592 114) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z2644 u123 123),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,(R (R Z3260 u123 123) u128 128),Z1182,Z1182⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R u126 (R u114 Z2796 114) 126),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u90 Z1328 90),(R (R Z3928 u12 12) u76 76),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z1800,Z2325⟩,⟨⟨Z791,Z2859,Z791,Z791⟩,(R u90 Z1431 90),(R u101 Z1936 101),Z2385⟩,⟨⟨Z972,(R u126 Z3192 126),Z972,Z972⟩,Z1557,Z2049,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u114 Z2676 114),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,Z3661,Z1200,Z1200⟩,(R u114 Z1750 114),(R Z2219 u123 123)⟩,⟨⟨Z558,Z2814,Z558,Z558⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z3936 u12 12) u76 76),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,Z1811,(R u106 Z2356 106)⟩,⟨⟨(R u90 Z920 90),(R Z2907 u128 128),(R u90 Z920 90),(R u90 Z920 90)⟩,(R u85 Z1493 85),(R u101 Z1995 101),Z2390⟩,⟨⟨Z1036,(R (R u126 (R Z3207 u122 122) 126) u128 128),Z1036,Z1036⟩,(R u15 Z1563 15),(R u121 (R u106 Z2096 106) 121),(R Z2484 u128 128)⟩⟩,⟨⟨⟨Z177,(R u114 Z2686 114),Z177,Z177⟩,⟨Z1217,Z3866,Z1217,Z1217⟩,(R u114 (R u106 Z1755 106) 114),(R u106 Z2250 106)⟩,⟨⟨Z698,Z2839,Z698,Z698⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z3960,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩,Z1866,(R u106 Z2366 106)⟩,⟨⟨(R u114 Z925 114),(R u121 Z2941 121),(R u114 Z925 114),(R u114 Z925 114)⟩,(R u90 Z1537 90),Z2016,Z2413⟩,⟨⟨(R u21 Z1080 21),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1583,(R u106 Z2152 106),(R (R u114 Z2588 114) u122 122)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R u114 Z2791 114),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z3918 u12 12) u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z1782,(R (R Z2274 u76 76) u124 124)⟩,⟨⟨(R u15 Z780 15),Z2850,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R Z1392 u123 123),Z4078,(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 (R u106 Z2372 106) 126)⟩,⟨⟨Z968,(R (R (R u121 Z2945 121) u122 122) u123 123),Z968,Z968⟩,(R u126 (R u90 Z1545 90) 126),Z2042,Z2425⟩,⟨⟨(R u85 Z1156 85),Z3251,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z1597,(R (R u106 Z2167 106) u122 122),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2512676 ok2512676)
