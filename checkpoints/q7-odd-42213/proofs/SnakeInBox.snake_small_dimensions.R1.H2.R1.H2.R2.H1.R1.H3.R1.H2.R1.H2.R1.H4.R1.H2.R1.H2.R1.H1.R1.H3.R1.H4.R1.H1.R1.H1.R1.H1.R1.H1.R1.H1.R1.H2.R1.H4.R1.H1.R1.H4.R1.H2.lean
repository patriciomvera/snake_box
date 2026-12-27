import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354877866086) (lf 57349) (lf 57349)) (lf 11879702697) (lf 9003002017000365523092) (lf 67077457805372)) (node (lf 29139004465171) (lf 4094124061) (lf 140202833862875) (lf 3178801)) (node (lf 1466531) (lf 811075) (lf 1908841) (lf 15771762704)) (node (lf 385069) (lf 15906480325) (lf 17248886961) (lf 704566))) (node (node (lf 10000343173) (lf 3691421747) (lf 6376087579) (lf 141304358969569)) (node (lf 99516339626117) (lf 106115557138589) (lf 123709890961617) (lf 3227975)) (node (lf 99517145063557) (lf 117111747289221) (lf 15638257833) (lf 136349911810076)) (node (lf 4094042157) (lf 4058707078566841466894) (lf 2056437) (lf 15772155968))) (node (node (lf 2751537157) (lf 29140413874196) (lf 53332555767837) (lf 3293443)) (node (lf 33537319477269) (lf 11732696719620923932726) (lf 59930430971941) (lf 3195235)) (node (lf 56627600613383) (lf 4765294601) (lf 1941613) (lf 16644333688)) (node (lf 1433647) (lf 6510223377) (lf 16712114389) (lf 16643981379))) (node (node (lf 918828892453707908) (lf 4094124059) (lf 1008927827197329612) (lf 3178789)) (node (lf 1826971) (lf 35738221944865) (lf 61029808365607) (lf 3252619)) (node (lf 468396903785332744) (lf 1925327) (lf 17114718415) (lf 12080037940)) (node (lf 12819226767) (lf 6107586579) (lf 2056315) (lf 1925206)))) (node (node (node (node (lf 1335429) (lf 17046683755) (lf 1335429) (lf 1335429)) (lf 106114751766697) (lf 6308946002) (lf 69826438225983)) (node (lf 46731190509573) (lf 35738221912093) (lf 17114603743) (lf 3227955)) (node (lf 55528357437477) (lf 1859779) (lf 8121032807) (lf 92369446043676)) (node (lf 1433773) (lf 15906480269) (lf 1071986469257216176) (lf 876598))) (node (node (lf 13221601413) (lf 3691405331) (lf 14832853147) (lf 141304358772929)) (node (lf 1777801) (lf 864795044787683484) (lf 1153045214564942032) (lf 3293515)) (node (lf 125906229502117) (lf 1026937276495052932) (lf 136904835899561) (lf 442403)) (node (lf 7315365933) (lf 16040714439) (lf 2056439) (lf 14228676692))) (node (node (lf 11342520453) (lf 1098981675319574692) (lf 6241820749) (lf 3293449)) (node (lf 3394471143134332141580) (lf 12953575611) (lf 468429893160960036) (lf 3211625)) (node (lf 88858040197222780681601030) (lf 57179973926920) (lf 15906676941) (lf 105564391079976)) (node (lf 4228243495) (lf 14027448465) (lf 16443416757) (lf 14227783764))) (node (node (lf 13892968591) (lf 12685107355) (lf 1008927826794610844) (lf 3309861)) (node (lf 35736342732817) (lf 35738154827808) (lf 495453140528414758) (lf 10939924496)) (node (lf 128104447402149) (lf 1679437) (lf 140203773255855) (lf 116560312827956)) (node (lf 1450033) (lf 51132995624981) (lf 8523833435) (lf 126458870415456)))) (node (node (node (lf 1409359877) (lf 12953460909) (lf 15101272277) (lf 69826371108926)) (node (lf 10182981046450943836164) (lf 4094074925) (lf 53332690051153) (lf 3244351)) (node (lf 55528894341157) (lf 5167947781) (lf 66527500738601) (lf 13087506460)) (node (lf 1433763) (lf 6376005711) (lf 1007715) (lf 12885450816))) (node (node (lf 7231862348606289805445) (lf 102266662445218) (lf 1810525) (lf 17248821441)) (node (lf 12550643867) (lf 1564735) (lf 6913040483) (lf 3293521)) (node (lf 8412490009117514285188) (lf 6912925767) (lf 893035) (lf 1597603)) (node (lf 15906250925) (lf 16040714383) (lf 2056419) (lf 15033983072))) (node (node (lf 86321394720901) (lf 1098981675319459988) (lf 105180088500219139439820828) (lf 3277077)) (node (lf 121508719730829) (lf 17114341567) (lf 9003074085041039229124) (lf 3309933)) (node (lf 95668787273890) (lf 745551) (lf 1957999) (lf 11274993704)) (node (lf 7449600047) (lf 15101206673) (lf 2039929) (lf 14227955796))) (node (node (lf 936828446616682632) (lf 12550824091) (lf 53332690001999) (lf 3309863)) (node (lf 1297071879269613584) (lf 140750441922748) (lf 127008828350631) (lf 105562780467216)) (node (lf 128104447385737) (lf 6241755205) (lf 17248936169) (lf 126455917625396)) (node (lf 35737416605737) (lf 46734747664404) (lf 1144052309766652090) (lf 139653010145376)))) (node (node (node (lf 2483200005) (lf 11879653521) (lf 1794139) (lf 9445881521099197104318)) (node (lf 14295474325) (lf 106115557187765) (lf 53332622934096) (lf 3178821)) (node (lf 88255274414894044026257412) (lf 55531042086981) (lf 15638257893) (lf 125354795368476)) (node (lf 1925307) (lf 5302181903) (lf 811059) (lf 123158187999296))) (node (node (lf 1122313) (lf 29140480991253) (lf 51133398294557) (lf 3195139)) (node (lf 1286173) (lf 69823350956087) (lf 57731139264549) (lf 3293535)) (node (lf 25841275035655) (lf 56630687883271) (lf 1941739) (lf 15302156388)) (node (lf 12684992653) (lf 53331750412305) (lf 1859763) (lf 15436636262))) (node (node (lf 112710479126669) (lf 3691397158) (lf 123709890928845) (lf 3178785)) (node (lf 990895282651873420) (lf 1581121) (lf 9003074083391570215076) (lf 3244399)) (node (lf 22542605918217) (lf 1794253) (lf 13503584176538449985582) (lf 11275165736)) (node (lf 16040468655) (lf 6107603027) (lf 1153058410315284696) (lf 15033172054))) (node (node (lf 1812111379) (lf 35738222026781) (lf 69825364418639) (lf 3244331)) (node (lf 417827) (lf 1597507) (lf 8781695141208057757862) (lf 123154966773776)) (node (lf 8560081976655523119240) (lf 14027432133) (lf 17248936113) (lf 139650057355316)) (node (lf 11215841098488869093392) (lf 9003002018649834406084) (lf 7315628093) (lf 136354743648356))))) (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 106114751783057) (lf 9003002018649834291348) (lf 7248511036)) (node (lf 46731190509587) (lf 35738221977645) (lf 15101321435) (lf 3244337)) (node (lf 1859747) (lf 1614019) (lf 66527500755045) (lf 136349106503696)) (node (lf 483373) (lf 13758931085) (lf 15638077617) (lf 15033172022))) (node (node (lf 11074084997) (lf 3959857203) (lf 4501428942933745877018) (lf 141304358969537)) (node (lf 117108525670533) (lf 106115557073053) (lf 141302345474257) (lf 3162443)) (node (lf 125906229469349) (lf 125908377182341) (lf 136904835915945) (lf 139648446742556)) (node (lf 7315267629) (lf 14027448519) (lf 2007267) (lf 136352327729216))) (node (node (lf 2751602697) (lf 32988905898004) (lf 6510321741) (lf 3326211)) (node (lf 51129505521685) (lf 11732696719620923932718) (lf 59930162274341) (lf 3228003)) (node (lf 56628540203047) (lf 57179973926980) (lf 7315693645) (lf 17046986878)) (node (lf 3288719399) (lf 12396644407632502292496) (lf 16712114357) (lf 16644595832))) (node (node (lf 11745239183) (lf 8254906427) (lf 1008927827197329564) (lf 3195173)) (node (lf 1826959) (lf 35738289143856) (lf 56631493189671) (lf 3187075)) (node (lf 468400752277372936) (lf 1794243) (lf 17114718383) (lf 105565196386356)) (node (lf 16040583343) (lf 14698586323) (lf 1040507) (lf 16643981398)))) (node (node (node (node (lf 1597573) (lf 17047576702) (lf 1597573) (lf 1597573)) (lf 97318390276241) (lf 5839142982) (lf 69827176546398)) (node (lf 46732801187861) (lf 4362575917) (lf 17114587355) (lf 3178813)) (node (lf 29139809902597) (lf 1613893) (lf 66527500754985) (lf 98966515908636)) (node (lf 1417379) (lf 8707854109071898083468) (lf 1153052362329948336) (lf 1925174))) (node (node (lf 11074183301) (lf 3959840787) (lf 14967070875) (lf 17249018081)) (node (lf 14496727176) (lf 864795044787617948) (lf 1153045214564909264) (lf 3342667)) (node (lf 125905692565637) (lf 1630279) (lf 16712016041) (lf 1335350)) (node (lf 7315234829) (lf 13893165199) (lf 2023651) (lf 704579))) (node (node (lf 11342585993) (lf 1098981675319574676) (lf 51132995575837) (lf 3326221)) (node (lf 3394471141484863324172) (lf 140200686117051) (lf 486445941139210276) (lf 3178861)) (node (lf 88859811084653856798556166) (lf 57179973910536) (lf 15906676909) (lf 11274838056)) (node (lf 3154436111) (lf 15101206733) (lf 17114800375) (lf 123159530176596))) (node (node (lf 113261375783055) (lf 12819325107) (lf 1826911) (lf 3326245)) (node (lf 53328528777233) (lf 141300197744829) (lf 468430992672604198) (lf 92368640737296)) (node (lf 128104984289447) (lf 5436448837) (lf 17248936173) (lf 12080300084)) (node (lf 35737416622121) (lf 51132995510293) (lf 8523833403) (lf 15033262176)))) (node (node (node (lf 2483101701) (lf 11879686289) (lf 16711885013) (lf 9445881521099734106334)) (node (lf 10182981059645083369476) (lf 4094074909) (lf 53332690051105) (lf 3277119)) (node (lf 55528894275589) (lf 6778691653) (lf 7047258153) (lf 116558702215196)) (node (lf 1532079) (lf 7449747535) (lf 1007699) (lf 13087801408))) (node (node (lf 2617319431) (lf 1482805) (lf 6510321755) (lf 1157564758855778496)) (node (lf 14698127515) (lf 35738356244535) (lf 106993846205060452603936802) (lf 3178845)) (node (lf 8412526040113556504708) (lf 5839052807) (lf 909419) (lf 14228414548)) (node (lf 12684992677) (lf 8781650092566125265038) (lf 2056403) (lf 15301640259))) (node (node (lf 95117487743109) (lf 34638307680295) (lf 123709890978005) (lf 3293461)) (node (lf 846763051944411276) (lf 17114325179) (lf 9003074085041039229092) (lf 3342701)) (node (lf 126455515504802) (lf 12175328519692063703106) (lf 69826438291535) (lf 123156577386536)) (node (lf 4058562945784431820814) (lf 1008921229322190992) (lf 141303956299993) (lf 15772319828))) (node (node (lf 936845489248256140) (lf 16845856923) (lf 69825498701911) (lf 3326247)) (node (lf 1297089471455658000) (lf 1153027620231151792) (lf 131407143297191) (lf 13087408144)) (node (lf 128104984289417) (lf 7315497029) (lf 16040927441) (lf 12080472116)) (node (lf 26941055115281) (lf 414377900465750036) (lf 8255283293) (lf 126459138850916)))) (node (node (node (lf 4630683653) (lf 12953460881) (lf 6376104027) (lf 9445881518900173848766)) (node (lf 12147925125) (lf 106115557187741) (lf 53332622934048) (lf 3227973)) (node (lf 99517413531813) (lf 55531042021381) (lf 136904835916005) (lf 126454307012636)) (node (lf 1053944579064430754) (lf 7449862223) (lf 679987) (lf 125357211287616))) (node (node (lf 22541129293831) (lf 33538661720085) (lf 6241869853) (lf 3227907)) (node (lf 33537319477275) (lf 69823350956079) (lf 59930162520133) (lf 3318163)) (node (lf 56628003282983) (lf 98531217821735768159698950) (lf 1958123) (lf 15436374118)) (node (lf 15906349229) (lf 6510223437) (lf 1728691) (lf 1925187))) (node (node (lf 95118293049477) (lf 4161200166) (lf 123709890928797) (lf 3211553)) (node (lf 990895282651824268) (lf 35738356260913) (lf 9003074085041038983332) (lf 3285391)) (node (lf 26940786663433) (lf 1925325) (lf 17114718439) (lf 15771959336)) (node (lf 12819226791) (lf 5704933395) (lf 1121531563521933528) (lf 15301640278))) (node (node (lf 3422724115) (lf 4362575931) (lf 12913153249393756520526) (lf 3260715)) (node (lf 811043) (lf 565315) (lf 9076843046387410583718) (lf 125353990062096)) (node (lf 1044928033423917192) (lf 14832771277) (lf 16040730801) (lf 12885426230)) (node (lf 11215908654132681342992) (lf 8117540287063797563540) (lf 8188166236) (lf 139653278580836))))) (node (node (node (node (node (lf 155655) (lf 16643981419) (lf 155655) (lf 155655)) (lf 12953460911) (lf 52232641470535) (lf 2089087)) (node (lf 46732801122323) (lf 35738221977629) (lf 140202833862863) (lf 3309873)) (node (lf 1351717) (lf 1630403) (lf 7047274597) (lf 139647641436176)) (node (lf 483375) (lf 15906611405) (lf 1153052362330144976) (lf 15301640246))) (node (node (lf 13221568645) (lf 3557187603) (lf 14967087323) (lf 17249067233)) (node (lf 117110136348821) (lf 103915996946589) (lf 1013431976714764496) (lf 3195211)) (node (lf 125905424130181) (lf 954875284410613892) (lf 16712016101) (lf 11275624488)) (node (lf 4094009381) (lf 14966989007) (lf 2007251) (lf 139650862661696))) (node (node (lf 9740061023700435124228) (lf 103915996995749) (lf 53332555702301) (lf 3350935)) (node (lf 51131384602653) (lf 11732696719620923899950) (lf 486445941139456068) (lf 3309923)) (node (lf 56628003266567) (lf 43985163288584) (lf 7315693613) (lf 98967321215016)) (node (lf 4228259887) (lf 15101206735) (lf 16443547861) (lf 17046683715))) (node (node (lf 13892722831) (lf 4501284810151336230938) (lf 1008927827197264028) (lf 3227941)) (node (lf 1827007) (lf 35738289143840) (lf 61029808136231) (lf 3219847)) (node (lf 468400752277356552) (lf 1925339) (lf 140203773452495) (lf 12080144436)) (node (lf 16040452239) (lf 119860996235458) (lf 1007707) (lf 17046683734)))) (node (node (node (node (lf 13020446852) (lf 139654620758136) (lf 13020446852) (lf 13020446852)) (lf 11879686313) (lf 6308945990) (lf 69827176546366)) (node (lf 46732801122309) (lf 4362575901) (lf 17114587343) (lf 3326269)) (node (lf 55528894308389) (lf 5704884293) (lf 7047274537) (lf 10469425180)) (node (lf 1532077) (lf 1695823) (lf 1153052362061512880) (lf 16643981366))) (node (node (lf 13221666949) (lf 92484965266054652776169490) (lf 14698569883) (lf 17249018049)) (node (lf 1270064574820999186) (lf 851282596235411612) (lf 1153045214430691536) (lf 3178833)) (node (lf 125906229436549) (lf 5839118407) (lf 1117020816129425576) (lf 12886237248)) (node (lf 11879686309) (lf 16040845519) (lf 2023635) (lf 1597526))) (node (node (lf 92368641532036) (lf 1098977826827436180) (lf 6241820701) (lf 3178773)) (node (lf 3394471143134332092428) (lf 12953575599) (lf 128108474179749) (lf 3195245)) (node (lf 88859811120685952352403462) (lf 647245) (lf 15906480301) (lf 13087604776)) (node (lf 7449468967) (lf 123709085556881) (lf 16712130791) (lf 125358553464916))) (node (node (lf 1187857) (lf 12819325083) (lf 53332690034775) (lf 3211559)) (node (lf 53330676293661) (lf 141300197728433) (lf 495453140528185382) (lf 98965710602256)) (node (lf 97318121808009) (lf 6241787981) (lf 16040960209) (lf 123157382692916)) (node (lf 26941189333009) (lf 50583239802948) (lf 17114816731) (lf 15772418144)))) (node (node (node (lf 4630585349) (lf 106114751733905) (lf 16711950553) (lf 9445881521099734106302)) (node (lf 10537312389) (lf 4094009373) (lf 53332689952801) (lf 3326271)) (node (lf 88253503491431971867082756) (lf 5704818693) (lf 8121032745) (lf 10469687324)) (node (lf 1925295) (lf 6375989319) (lf 1007667) (lf 116561118134336))) (node (node (lf 4764803079) (lf 33538661834789) (lf 53332555816989) (lf 3162371)) (node (lf 14698373275) (lf 69823350956091) (lf 15504023779) (lf 3211615)) (node (lf 1368103) (lf 6912794631) (lf 876643) (lf 1335382)) (node (lf 11611185293) (lf 1712209) (lf 2056371) (lf 15302418532))) (node (node (lf 112709673787525) (lf 34088551858214) (lf 123709890977949) (lf 3326229)) (node (lf 990878240020267148) (lf 17114325167) (lf 8707908163813707907236) (lf 3162479)) (node (lf 1384489) (lf 1695949) (lf 69826438291503) (lf 125355600674856)) (node (lf 11879702695) (lf 1728595) (lf 9445854497302812360920) (lf 136353669906516))) (node (node (lf 936845489248256136) (lf 9224227824150620029082) (lf 69825498701903) (lf 3162411)) (node (lf 303139) (lf 140750441922736) (lf 9076870068535266394310) (lf 116557896908816)) (node (lf 792726454291169416) (lf 7315628109) (lf 16040927409) (lf 15772057652)) (node (lf 35737416605713) (lf 50583239688212) (lf 8255283261) (lf 15301697636)))) (node (node (node (lf 4630814725) (lf 7084346957107568115856) (lf 6376087635) (lf 9408965512754617893054)) (node (lf 14295408773) (lf 103916399665309) (lf 53332622835744) (lf 3293509)) (node (lf 95119098552453) (lf 97926681115943859833552900) (lf 128108608659625) (lf 10469859356)) (node (lf 1417261) (lf 6375989263) (lf 67076786634802) (lf 126456722931776))) (node (node (lf 2751537159) (lf 32988906012708) (lf 53332555767885) (lf 3252619)) (node (lf 51129505521691) (lf 69823216705591) (lf 59930162520101) (lf 3342687)) (node (lf 30239321546759) (lf 13826056386) (lf 1925347) (lf 1335403)) (node (lf 15906218125) (lf 5436448785) (lf 9224480056518695862450) (lf 1597547))) (node (node (lf 112710479093893) (lf 1531963) (lf 123709890863261) (lf 3293473)) (node (lf 1269903) (lf 35738356260897) (lf 1892455) (lf 3309935)) (node (lf 26940786647049) (lf 1695939) (lf 16040911055) (lf 136350717116456)) (node (lf 11745419407) (lf 6107619411) (lf 1153058410315186392) (lf 15435874390))) (node (node (lf 5570207763) (lf 33539064504349) (lf 12913288357932669026382) (lf 3309867)) (node (lf 1351843) (lf 581699) (lf 9076870068535266164902) (lf 126453501706256)) (node (lf 1044931881915957384) (lf 15906513101) (lf 17248919729) (lf 1597494)) (node (lf 106114751783081) (lf 9003002018649834406036) (lf 8188166204) (lf 15435915366))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644923512) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702673) (lf 51682885648454) (lf 69827243532351)) (node (lf 29139004465157) (lf 4362575925) (lf 15101321423) (lf 3326257)) (node (lf 29140078370853) (lf 1728707) (lf 57731273498665) (lf 10940022812)) (node (lf 10994736881380318609442) (lf 14832738445) (lf 1153052362330144944) (lf 15435874358))) (node (node (lf 11074117765) (lf 3959873587) (lf 16846135515) (lf 17249067201)) (node (lf 117110136283269) (lf 864795044787683500) (lf 1153045214564942040) (lf 3244363)) (node (lf 99517413499013) (lf 1026932878448541828) (lf 15638241449) (lf 12080930868)) (node (lf 7315234853) (lf 14966972615) (lf 2007219) (lf 14227767363))) (node (node (lf 9731907717) (lf 846776247694688404) (lf 6510321693) (lf 3211529)) (node (lf 51131384569877) (lf 11732696719070832541742) (lf 486445941139456036) (lf 3342691)) (node (lf 56628540137479) (lf 57179302821896) (lf 13429720636300764741676) (lf 11274731560)) (node (lf 7449485359) (lf 123709085573265) (lf 16443547829) (lf 17047249022))) (node (node (lf 113811198713999) (lf 12819341499) (lf 995415378645057692) (lf 3260709)) (node (lf 122058542629006) (lf 35738289045536) (lf 495453140528414790) (lf 85771570872336)) (node (lf 97318121824421) (lf 1053962173398220994) (lf 140203773452463) (lf 13087703092)) (node (lf 8781505959783715618958) (lf 1744981) (lf 1007675) (lf 125359358771296)))) (node (node (node (lf 1089541) (lf 106114751766673) (lf 136904298930389) (lf 69827176415294)) (node (lf 10182836931262867980292) (lf 33538661785629) (lf 1843297) (lf 3211583)) (node (lf 55528088969221) (lf 6778626117) (lf 8121032805) (lf 105563585773596)) (node (lf 1925293) (lf 5436465223) (lf 1153051262549885104) (lf 17046683702))) (node (node (lf 13221798021) (lf 12550840499) (lf 9224371956933029675162) (lf 141303956119745)) (node (lf 1270064576834265106) (lf 864795044384964764) (lf 1859683) (lf 3211601)) (node (lf 6641602578041397330052) (lf 6912860231) (lf 1925227) (lf 1335363)) (node (lf 12685025453) (lf 14966972559) (lf 2023603) (lf 15033172035))) (node (node (lf 9887797121270329483268) (lf 9002857884217955877012) (lf 6241755165) (lf 3227925)) (node (lf 121508719730843) (lf 140200686117039) (lf 130307497435301) (lf 3244397)) (node (lf 127005338443943) (lf 745549) (lf 1067481769849749676) (lf 116559507521576)) (node (lf 4228243471) (lf 14027432081) (lf 17114783975) (lf 126458065109076))) (node (node (lf 792713258540826760) (lf 16845889723) (lf 69825498701915) (lf 3227943)) (node (lf 53330676293649) (lf 106115624304816) (lf 128108608413863) (lf 9664118800)) (node (lf 128104984289445) (lf 7315529805) (lf 16040960177) (lf 125356405981236)) (node (lf 35737416622097) (lf 50583239802900) (lf 17114816699) (lf 136354475212896)))) (node (node (node (lf 2483134469) (lf 12953460905) (lf 136354476007636) (lf 9445881521099733975230)) (node (lf 12147990677) (lf 95507501207548606221221916) (lf 53332555735073) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 6778560517) (lf 13282196222757368004648) (lf 123155772080156)) (node (lf 1532067) (lf 7449731143) (lf 811091) (lf 12885606464))) (node (node (lf 4765048839) (lf 33538661834773) (lf 6241869909) (lf 3187075)) (node (lf 119859250954395) (lf 35738356211759) (lf 1876069) (lf 3277151)) (node (lf 30239724216359) (lf 56630687948871) (lf 1007723) (lf 15033720928)) (node (lf 15906218149) (lf 6510223439) (lf 1859795) (lf 15435874371))) (node (node (lf 95118293082253) (lf 4161200178) (lf 121510733455517) (lf 3326235)) (node (lf 990895282651873428) (lf 1144019871287689390) (lf 9003056068993060733092) (lf 3211631)) (node (lf 26940786663461) (lf 1679555) (lf 13503516619794991923246) (lf 126455112319016)) (node (lf 12819243183) (lf 5839167571) (lf 1153058410315284712) (lf 139652204838996))) (node (node (lf 936845489248239752) (lf 1548349) (lf 69825364451415) (lf 3195179)) (node (lf 319523) (lf 140750441906352) (lf 9076870068535266394278) (lf 9664380944)) (node (lf 1044931881915957412) (lf 7315496973) (lf 17248936145) (lf 136351522422836)) (node (lf 35737416572945) (lf 121510599237829) (lf 8255152189) (lf 15772450916)))) (node (node (node (lf 9463472261) (lf 1466419) (lf 8255168603) (lf 17249067257)) (node (lf 14295670933) (lf 106115557138605) (lf 53332488618016) (lf 3342661)) (node (lf 125905692598437) (lf 125908377247941) (lf 16712016103) (lf 15771861020)) (node (lf 3288703013) (lf 7449731087) (lf 2023669) (lf 12885778496))) (node (node (lf 1140924421) (lf 32988906012692) (lf 6510321749) (lf 3260675)) (node (lf 51129237069845) (lf 69823216672815) (lf 55531981545509) (lf 3162467)) (node (lf 56628540153895) (lf 7047012421) (lf 2056427) (lf 1925283)) (node (lf 8707709976289488437388) (lf 53331750395921) (lf 16712114405) (lf 1925315))) (node (node (lf 918828891648401540) (lf 4228358203) (lf 121510330736797) (lf 3326241)) (node (lf 1564827) (lf 35738356162593) (lf 61029942616135) (lf 3342703)) (node (lf 468400752277372964) (lf 1794255) (lf 16040911023) (lf 139649252048936)) (node (lf 16040452263) (lf 5839151123) (lf 1153058410180968664) (lf 876630))) (node (node (lf 1220629) (lf 4094124085) (lf 12913288357382577635406) (lf 3326251)) (node (lf 1368227) (lf 680003) (lf 9076870067985174806694) (lf 9664552976)) (node (lf 1044931881915941000) (lf 14832738501) (lf 17248886993) (lf 14227767350)) (node (lf 97318524493969) (lf 9002984002601856041108) (lf 8188035132) (lf 15772467302))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x101a407c331080d 0x942408c33708e2 0xa94123c2470b4e 0x91a409c0a1024e) (w 0x183a40ac0a10242 0xf5c20448178bc6 0x17ec2c983ec9033 0xb2c167819a9037)) (q (w 0x20762c9860e8597 0x92a40fc38300bd 0x166412c48218542 0x1032412c4eb1047) (w 0x110c24d48278662 0x13542d184da9053 0xafc09b825489ab 0x198433c8117030e))) (q (q (w 0x18d431d86370c7a 0x79403544db800e 0x20ae2ca825680d7 0x20b6243848306cd) (w 0xfea417c59b0811 0xff21fdc4030b4a 0x88412b44038b66 0x20ce1eb83ee9063)) (q (w 0x92a41ac09b0019 0xb340cd48378b3e 0x12c427342c98592 0x20e604f83fc859b) (w 0x79a41dc3d7080d 0x167c2ee483d8ac6 0x1b9435245dd8bbe 0x1d3c20887528bbf)))) (q (q (q (w 0x21062e085d4907f 0x1322421c2d50335 0x14a43cd48458b2e 0x182a423c7490f46) (w 0x212e20388498b26 0x66a41cc5c91071 0x3f408d81230fee 0x213e15c860e909b)) (q (w 0x2146385809f0e25 0x952429c2090335 0xbda0e5c1cf0396 0x88412041cf842e) (w 0x215e2e587e490ab 0x1d3c42cc09f0e89 0x1de404f87d690b7 0x19f435d86a890bb))) (q (q (w 0x66a42fc18706a6 0x212a430c53b0ac6 0x91a1ccc399073e 0xb4417a439f8236) (w 0x61c322867e9097 0x218e2cc84c88cff 0x214404b80990ed1 0x21960d6819a90a3)) (q (w 0x1f0e3a087c30019 0xfc2433c5bb0801 0x17a4307486987ae 0x21b62cd83f090d7) (w 0x176233ec67d030d 0x1224255486f8b96 0x10941bf836690e3 0x21ce25584ad074e))))) (q (q (q (q (w 0x102243ac21705e9 0x1eb40064877903a 0x1ccc00647ad8e6a 0xa4c2ff47a98f52) (w 0x187c3f24879888e 0x21f6110823e90f7 0x21ea43fc54f0b11 0x1e5a43dc5ff0bc6)) (q (w 0x178c2ff48818c5a 0x221630f87d69107 0x1e52443c2b904a9 0xa1c44148898c5a) (w 0x223604a80aa9117 0x17fa447c2930479 0xac412a48918b2a 0x225623984069127))) (q (q (w 0x225e1a985df0dad 0x4140af48998aae 0x227630f85d49137 0x227e4438595109d) (w 0xa1417448a188e6 0x2296077849c9147 0x19e4453c6e10c75 0x17c42de48a9800e)) (q (w 0x22ae21884008be3 0xd4c00388a70d4d 0x22b62a085fc914f 0x8f2457c01d02c1) (w 0xc4c1f648b18442 0x225245ac43f1167 0x3bc24f48b787ae 0x22ee13b824a9173)))) (q (q (q (w 0x132245ec22104a9 0x191432148bf821a 0x134c2be817e8c87 0x1fc1fa457d8246) (w 0x23062a085fa8c8b 0x230e1f685970989 0x17fa462c10d02bd 0xae445e48c785ba)) (q (w 0x110404583ee9193 0x23362ca82549197 0x221a467c43f1105 0x17fa468c221026a) (w 0x144c26448d3850e 0xc4c3cd48d5821a 0xe8c2a6836691af 0x2366182858d0b0e))) (q (q (w 0x236e2c681b10b09 0x66a46ec5850a9e 0xa1c17448df8bde 0x238e1d1858c91c3) (w 0xbdc17a82a30591 0x239e1da849e91cb 0x134a474c5e30bf5 0x170c2eb48c19182)) (q (w 0x178c21f88d291d7 0x18f431d800691db 0x18f62df88c08c77 0xfd2460c5bf09a1) (w 0xf4c2c248ef8626 0x16341be854e91e3 0xc2c40d48f38b0e 0x23d626984d70a82)))))) (q (q (q (q (q (w 0x1b7a47bc313068d 0xc4c3c248f98cfe 0x23f61b985fa91f7 0x66a137c26f0b79) (w 0x18b43bd48ff829e 0x22a645481869203 0x135c01283810649 0x170c091857d09a6)) (q (w 0x24161e0849e9207 0x1de2483c62d0f49 0x19e40c349098c3e 0x242e2cc82548cf3) (w 0x24361f785930bf5 0x1312487c5950bf5 0x1a9c1a949118b22 0x244e14c819a8d4f))) (q (q (w 0x2456152829d0335 0x94612881210019 0x245e3d089150e1d 0xfb448cc5930bfd) (w 0x122c059842e9237 0x6cc125491d8bda 0x248610f824e923f 0x1a491c5950c1d)) (q (w 0x237a31ac6370c6a 0x122c30e46378a7e 0x226c26b48df8bda 0x24961eb840a9137) (w 0x7442ab82b511f1 0x96247cc60b0c1e 0x166c12c49278442 0xc8c26b49298816)))) (q (q (q (w 0x34096887e9257 0x24b62cd840a90ff 0x126a43fc87f048d 0xa1c456492f88e6) (w 0x24ce448823e9263 0x21e249ac05b01b5 0xf0424e48798bc6 0x22961e088a4926f)) (q (w 0x100249cc32307f5 0x11cc3af493b80fe 0xb4c30e493d8ea2 0x126c2398908927f) (w 0x250e02380709283 0x251620985c10bb5 0x35a4a3c04b00e9 0xe9c19e49498166))) (q (q (w 0x8fa4a6c6131297 0x102a4a7c2930116 0x9624a8c3d70656 0x25561108953826a) (w 0x10fc2f188d31201 0x17044aa877f0f1e 0x240621f85fe91a7 0x255e27785cd1289)) (q (w 0x16f2118c2310be1 0x9ba138c27304e2 0x8c413880e704d6 0xcf41af83ab07ca) (w 0xc142e680ff12ae 0x8c6469823309e2 0xcf2135c3051295 0xc14135823106c2))))) (q (q (q (q (w 0x9be0fb82e88463 0x1ad2139c8cb0e45 0x11fc2efc3530bbe 0x17c6028894288ff) (w 0x24fa465c269054d 0xa4c38748d38bde 0x252e2c98406927f 0x176a118c61f0461)) (q (w 0x22dc48449578b86 0x13bc4a287690656 0x8c6118876b0b9a 0xcac1eb8895120d) (w 0x244e14f89129213 0x222430f89091101 0x22062e684ef128a 0x4d43bf88a11109))) (q (q (w 0x13bc4a287c91102 0x75443f48818b9a 0x91c0068151024e 0x9462e180ff04a2) (w 0x162443fc5410c05 0x220421f81d504ee 0xd841aa83a304a2 0x8c407f8835067a)) (q (w 0x221618284ef09e6 0x21ea444c219128d 0x22cc3fd487b887e 0x21ec1eb88b71213) (w 0x544481843f0c3e 0x94413b8881110a 0xcf41b083550746 0x3fc4a28231106a)))) (q (q (q (w 0x13bc182832b0b9a 0xaba118c4f309e2 0x2372128c2a9031a 0xcf41b083550746) (w 0xc142e685d70b7e 0x8c611884f309de 0x1772154c4131081 0x13c63f882af882a)) (q (w 0xc142eb85a11299 0x122430944f189e2 0x13bc2e684f0906b 0x1fea277c23109e6) (w 0x10544ab44f189a6 0x210618583fa89e7 0x8c443dc62b0fe1 0x13be277861f09de))) (q (q (w 0x131a440c44d0bfd 0x20ca442c2410b32 0x251e0458903889a 0xdf62c6837d0b0d) (w 0x2536205859709cd 0xbd417882031225 0x256e29285d692b3 0x39a4aec20505e9)) (q (w 0x86c17a495f80d2 0x258e031807492c3 0x175a4b2c44d07dd 0x259e2e6851f0c56) (w 0x66a4b4c05701b5 0x6b4123496b8ace 0xa8c0cd496d85ee 0x122430b429b8536))))))) (q (q (q (q (q (q (w 0x25c610882f692df 0x9224b9c5e31101 0x6360c6822f0262 0x25d62a9855510bd) (w 0x17724bbc59709d5 0x8c12649798a3e 0x17724bdc09b0156 0xa7c4b8497d8c56)) (q (w 0x25fe23584aa92e3 0x20b63b387751059 0xbc417b82110591 0x260e1e284aa9303) (w 0x13fa4c2c455094d 0x10c41fd49878656 0x146c2df85da9313 0x18ac4bc498b8b9a))) (q (q (w 0x263e04b8246931b 0xbd24c8c4151319 0xa7c48982c903aa 0xbdc10782c89327) (w 0x18c0f3420f85e2 0x244c4c982c90406 0xfb24c9c20f053e 0x102a4cac313089a)) (q (w 0x18c42c3499792ee 0x266e05882749333 0x91a4cec30b0991 0x35a4cfc0210046) (w 0x18c417a49a18162 0x1f3c1eb87dc9347 0x269e198840a934b 0x1c82432c1d710c9)))) (q (q (q (w 0x26a603f809712ca 0x258a4d5c09f07fd 0x16c430a49ad85da 0x26c6165895c935f) (w 0x9324d9c55b0c25 0x1a4dac5a30b72 0x173c27b46438c86 0x26e6021834a936f)) (q (w 0x26ee13b82b105e1 0x13b24dec02700ed 0x4b412649bf8662 0x15042c549c18b8e) (w 0x271625884e89387 0x1da48fc91f0499 0x9c06d49c787a2 0x272e25884ea9393))) (q (q (w 0x18dc30a49cd8662 0x274616482f4939f 0x18da4e9c3311249 0x22c4b249d583b2) (w 0x276601283fe93af 0x16b42cf809d0156 0x27762f1860c93b7 0x18da4efc28d0e19)) (q (w 0x278630d86170ac6 0x173c2ad88d31086 0x18642d4861a9087 0x9c0da81308c33) (w 0x1ae1d8806a8c37 0x186a1d8c029103d 0xc1419e461b81fa 0xf9618383e4867b))))) (q (q (q (q (w 0xc9a192c3030649 0xc0c19443278606 0x54607f81508653 0x153a0a9c0ff02a5) (w 0x3f4098454f8a72 0x4be07e812e8263 0x2192099c0fd0265 0x25c410481f81fa)) (q (w 0x151e29885469043 0x52241bc5af106d 0x3dc0a6414981ee 0x52e07b814a829b) (w 0xc72116c0f90459 0xbf419d431d85f6 0x45607a81148677 0x155a2acc5330ab1))) (q (q (w 0x14d425945578a66 0x45e07a81168967 0x245a08cc0f50231 0x171449548658e5a) (w 0x24ae2e489aa922f 0x21ca4d5c5051399 0x63c46c48738606 0x6360cb818c91b3)) (q (w 0x25d21ccc4790731 0x170c2be49758a66 0x3d607a84da8afb 0x1a26dc641000d) (w 0x18fc00346398c72 0x18fe33a8186800f 0x61a320c677030d 0x1a2411641878cf6)))) (q (q (q (w 0x19d63518352845b 0xd4a33bc6a506a5 0x1aac1a9467b8d52 0x1a2636184b286a7) (w 0x12ca351c6c70965 0x1b1425946a58d82 0x12ce35f84b28d53 0x18fa355c6e30da9)) (q (w 0x1b8c33a463f8dc6 0x12ce37184b28ceb 0x1b32331c6e50cc5 0x1b9431c46bf8dca) (w 0x190637286408c73 0x1a9233bc6e50ced 0x1b8432746a58dca 0x199637086648c9f))) (q (q (w 0x1a6a337c6e10cdd 0x1b84350469b8dc2 0x8b6370822c8d43 0x199a344c6e10d11) (w 0x1b6c00346678db6 0x61e36d8186800f 0x194a324c6bb0c91 0x1aec32e46538d76)) (q (w 0x1a7635d869c8cbb 0x1ae2358c6bb0d61 0x1aec26d46b98d76 0x19ee35d867a89b7) (w 0x19aa34ac6970d29 0x1a5c32b466b8d2e 0x19ce34b86728caf 0x1a3232ac6970ca9)))))) (q (q (q (q (q (w 0x1a5c325468d8d2e 0x197e34b865e8c97 0x32343c6970d0d 0xd7400646978f7e) (w 0xc1e183800c86bb 0x32181c3030019 0xbe400646bb8f7a 0xc16182800c85f3)) (q (w 0x32184c3090019 0xd8c006435786ae 0x1b063a6800c86c7 0x32361c7b50019) (w 0x1f1c00646c58f26 0x1b363be800c8d8f 0x3236ac7b90019 0x1d9c00646db8f62))) (q (q (w 0x1b8e379800c8dc3 0xd9a006c7110019 0x2c1b346e58e62 0xd9e39f86e48017) (w 0x1aea34bc73f0d2d 0x1cbc17c46bb8e7a 0xc26081830885f3 0x1aa2351c0fb0d45)) (q (w 0x3ec25946a981f6 0x1a9607d86a48967 0x1b0207dc0fb0d11 0x1ce436146898e4a) (w 0x1b0e39686c48d83 0x1b32362c7430d8d 0x1cec36a46c78e56 0x1b5639b86da8d9b)))) (q (q (q (w 0x1b8a36dc7270dc1 0x1c1c00646e18dd2 0x15f6294857c801b 0x1362371c10d1109) (w 0x16dc372c6030a82 0x17141fd83ff0862 0x1bce08684ca8dd3 0x1c4608688630479)) (q (w 0x1cc611282231151 0x93448f80230261 0x201c00587c28e9b 0x8bc2a582aa8ecf) (w 0x26d4123824d09a6 0x1df629381230b8e 0x18ea3c9c3310ee1 0x102420683df0666))) (q (q (w 0x1ed618987fa8f63 0x1fea3dcc1210499 0x143c3c247bd8a1e 0x1f1e28787cc8f7f) (w 0x2216143828d0e15 0x1dba4e6c30307f5 0x6bc4ea49e38a1e 0x2796185840093ab)) (q (w 0x7860eb81e100dd 0x634117802b0491 0x91c30d80da831b 0x27a62c885fa93cf) (w 0xf6445349eb898e 0x41426448a787b6 0xfb403f8597048e 0x21b411f49ed87ea))))) (q (q (q (q (w 0x4ec0a088a890db 0x8bc0c6824a93df 0x27c601c8076831b 0x21aa4f9c2b105dd) (w 0x4fc4e2486b88de 0x27de117899a93eb 0x126a4fcc22904ad 0x5340af49fb88de)) (q (w 0xb040c282c493fb 0xb16168878e8583 0x27ea4ffc59b04ad 0x6b409849fb886a) (w 0x280e1c180609403 0xff2502c13f09d5 0x29c1fe4a07814a 0x282e00586c29413))) (q (q (w 0x1b12506c13d04b1 0xbca507c80b0016 0x1fc4554a1185a2 0x14c429b85fc9157) (w 0x1a2e34582969427 0x97c16181870d25 0x285e0148326942b 0x36c2008a198706)) (q (w 0x17ea50dc5c9014a 0x89c2ce4a1d8a6e 0x28862f385fe943f 0x71c3064a238502) (w 0xbec1f64a25838a 0x189c5084a2785fe 0x28ae08281609453 0x7140e188cd1449)))) (q (q (q (w 0x7ec31f8680919b 0x28be00d84ca945b 0x2482356c6750d59 0x14d42634921820a) (w 0x28ce2ab860c9463 0x96a51ac59909d5 0x95251bc1c50386 0x14c450e4a39838a)) (q (w 0x28ee0d08602943b 0x28f62a183191185 0x17ea51fc27b1441 0x29062a1836b1222) (w 0x2712521c4bd0b39 0x139a522c1c70386 0xb0a523c3950736 0x156c2c6426384c6))) (q (q (w 0x292e25884c49493 0x132a517c10f145d 0x182a526c37106ea 0x183a527c5370a66) (w 0x1312528c2b50bd6 0x156c30c4a5386ea 0x295e2a284ca94ab 0x11d424e83930c15)) (q (w 0x28c62988a3094b3 0x6862a281a10bf9 0x290a52dc2b505c9 0x24442fe4a438be6) (w 0x29761db83489223 0x167252fc02f0605 0x640b04a6187d2 0x299600586c094c7)))))))) (q (q (q (q (q (q (q (w 0x187251dc1a31475 0x11ac40b4a678ab6 0x29ae158860e94d3 0x282a52fc0fd14bd) (w 0xdbc4614a0b8f42 0x11d43074a6d86d6 0x29c610d870494df 0x29ce29885350989)) (q (w 0x1ca53ac5eb0c19 0xbca53bc0650792 0x189c16889e10422 0x19ec368854694f3) (w 0x155a53ec1a914f7 0x15042c74a7f8dbe 0x22a614588a89503 0x296a541c5e50bfd))) (q (q (w 0x7c433e4a5b84f6 0xaec1734a8583d6 0x1f8400587ac950f 0x2a2e2a186029513) (w 0x127a163c693058d 0x9dc44146938776 0x2a3e15b82e6951b 0x2a4613d82b305c9)) (q (w 0x217a549c5b10c39 0xf641f64a9594a2 0x2a5e168861887b3 0x84410282cb139d) (w 0xc5c1a349cf8c4e 0x2a6e25884c89533 0xbca54ec36f0bf5 0xe5c2754a9f8436)))) (q (q (q (w 0x4fc258850713ea 0xffc1bf83269543 0xf240384aa387fa 0xae440b4aa580ca) (w 0x2aa62af84fc954f 0x58a52bc10914ad 0x111c24d4aab8272 0x2abe0058326955b)) (q (w 0x156c30985b109ed 0x13d2558c51f0c3e 0x8c4559c6130b62 0x187c28f8ab10ab6) (w 0x111c14685fe9563 0x11d4237867a956b 0x2a3a55cc60f156f 0x16544434abb83d6))) (q (q (w 0x2afe1db849c957b 0x1a4a560c22704a9 0x178c55a443d887a 0x2b1621f849a9587) (w 0x244a563c3a90c39 0x83c4c9895903c6 0x25661df849e841f 0x84610882050335)) (q (w 0x264e08080fd0491 0x1c1a564c5b50499 0x9dc48d4acb8542 0x29c00649ed93da) (w 0x83c37a4acd814a 0x264a567c7330fa6 0xb92383c7070542 0x17942fd4ad1851a))))) (q (q (q (q (w 0x13d40ef815095a7 0x4fc0af41df89f6 0x178c3054ad5820a 0x66c169861495af) (w 0x2b6610982070c6e 0x36a56dc56111b9 0x158c30a4add80b2 0x11fe219847e95bf)) (q (w 0x2b86103806300e5 0x2b8e05289150495 0x227256ccad90b19 0xa2c174489d8b96) (w 0x2b9e52282e695cb 0x2ba618785430989 0x1272575c32f0685 0x1a743684aed948e))) (q (q (w 0x150c18c881a95df 0x2bce0a9817895e3 0xadc57ac14304a9 0x2be60a3825895ef) (w 0x2bee1c9838f09cd 0x87c2ce4aed95da 0x2bfe36b855895fb 0x1ca580c0a5048d)) (q (w 0xba2581c075003e 0xc4c48d4b0583ea 0x2c260d38114960f 0x13d4277c4ef09ed) (w 0x17f2585c5cb0c0a 0xd642314b0d850e 0x1b2c2a3446388d2 0x182587c63f08d3)))) (q (q (q (w 0x7e0398075003e 0x92a039c06100ed 0x18844374b11812e 0x2c562e083fe9627) (w 0x18a4165829f12d9 0x2c5e235840692db 0x273a58cc74d0155 0x2c4a58dc5cf0ab6)) (q (w 0x21ba58ec4150b7e 0x11c055486f8c46 0x2c8630f85dc963f 0x1262591c51f0bb5) (w 0x14942ee4b2588d6 0x25c416582f0964f 0x2cae13b887e9653 0x4c2596c5090ead))) (q (q (w 0x212a597c02f099a 0x26d426b4b318c4e 0x2cd631386189667 0x93459bc91f0261) (w 0x2cee02b80769673 0x92a59ec3e30801 0x25dc4074b3f8b92 0x152c09484d292ef)) (q (w 0x2d0e2e685d69683 0x8c627a823109ed 0x22da5a2c4b509a5 0x2d263af8b478662) (w 0xedc5a5c65506a5 0x2d3e30f895a969b 0x1ba5a8c3d7101d 0x2d4e0a8806303aa)))))) (q (q (q (q (q (w 0x2d3e2e585bf169d 0x173428d84b50461 0x173428d85d696ab 0xe661cc83a096af) (w 0xa6a1d0c5bf12b5 0xb44178861903b2 0x247c597495b91ca 0x2d6e311861696b3)) (q (w 0x1ba5aec5250261 0x38406a4b5f835e 0x10cc236849a81c3 0xa2c51d82e896c3) (w 0x106c20e83ee9477 0xbc4136881e96c7 0x178c2ce481f85ee 0x2d9e09f825896cb))) (q (q (w 0x22325b4c28d12e5 0x10fc513488d8092 0x2db652f824696d7 0x1eaa5b7c5630c31) (w 0x2dc617f82fd0816 0x12a25b9c4111071 0x173c5334b7587a2 0xbfc17e840a94cf)) (q (w 0x2dde091824685ff 0x1ba4d9c5cf1365 0x8842ce4b79840e 0x2df61e284a496f7) (w 0x15845bfc4850c31 0x21c631288709703 0x189c5c1c2171095 0x207e40f8246970b)))) (q (q (q (w 0x18625c3c4890c31 0x245a5c4c561091a 0xa141724b8b8a4e 0x2e3e15c82e2971b) (w 0xb925c8c5cd0ba9 0xdfc1ff4b938572 0x8640be4b9587fa 0x2e660fb82e6972f)) (q (w 0x17725cdc5c30495 0x17525cec4150c5e 0x2e425cfc5cd0a3e 0x11641fd4b918a36) (w 0x2e8e1e584ac9743 0x2c2a558c5cd1561 0x175c2d18b0b8ab6 0x4fc4504ba58a3e))) (q (q (w 0x2e9e2398aa69143 0x8fa5d4c2c905dd 0x9325d5c2210526 0x8040a94bad8246) (w 0xbd25d7c17f02f6 0x2ec6100817703b6 0x12aa5d9c0e905d1 0x75c2c54bb5890e)) (q (w 0x2ee625a84d6976f 0x2eee24085ed085d 0x95a5dec52b0bb9 0x148c2ed4bbf8572) (w 0x2f0e143823c9783 0xf3c5e2c05900ed 0x2f260aa852c978f 0xfb25e5c0ed05c9))))) (q (q (q (q (w 0xac41714bcd887e 0x2f462a584d4979f 0x17625e9c1cd0ab1 0x9325eac5c10826) (w 0x2f525ebc09f0b92 0x171c1264bd98c5a 0x2f760da812e97b7 0x134a5efc50909cd)) (q (w 0xa1c1724be18a96 0xd541e28ada97c7 0x20bc12c4adb8c4a 0x1f4c00587a897cb) (w 0x27de16989f697cf 0x81c0cd8637122a 0x26c3d44be98426 0x2fb604a87a897d7))) (q (q (w 0x2fbe091822f0491 0x5f2429c1fd10a5 0x13d25f8c14f0402 0xcf427c4bf38b9e) (w 0xdd420d835297eb 0x156c2e784fc97ef 0xaf415f885e97f3 0x5fc0ea817a97f7)) (q (w 0x214046864297fb 0x300621f891a97ff 0x2fda417c82f04ad 0x8fc2fe80190c86) (w 0x8fa601c23d0bfe 0xa442ff47318e62 0x290c0d38b0e980b 0x2c3e2ff85fd06ea)))) (q (q (q (w 0x136c3328a0d022d 0x180a603c67d0cf2 0x3026148823d034e 0x302e12c80370815) (w 0x206243bc47310ed 0xf5c2ce4c0d88e6 0x3046195840c981f 0x2c4a609c33109d5)) (q (w 0x104c4954c15882a 0x30662188882982f 0x1ee62e480a70f71 0x246a556c0ed1559) (w 0x1d260dc44d051a 0x21242044c1d87a2 0x307e2dd824c9093 0x1ca407c80f704b1))) (q (q (w 0x3e61b9834281ef 0x1ca62a8846b0c31 0x14ac610c61f0bad 0x30961c083249847) (w 0x309e4a285af17ad 0x30a62f184730c15 0x20ca615c447093d 0x151c2fe4c2d887e)) (q (w 0x30c602480aa985f 0x30ce189850f13d9 0x134c26b85490649 0x2aa60a78aa8986b) (w 0x30de27c83a317e9 0x2fbe2e3829917dd 0x2ca44b889b11225 0x2ca644b85589363))))))) (q (q (q (q (q (q (w 0x13dc1d4c3a90679 0x173428f89449873 0x30f621f83ee9877 0x100261fc4130bb9) (w 0x1fc4204c418b66 0x310e1d284ac9083 0x2e92622c5e90b39 0x147c5854ba58c3e)) (q (w 0x311e01783249617 0x2862624c3d10955 0xff406d83fb0b8a 0x312e13b82f69433) (w 0x1aa2626c3730695 0xc0407d46a98602 0x1a8e18086a281f7 0x1a92259c3010965))) (q (q (w 0x27c5f543018602 0x2e962e78ba48d4b 0x28a24e5c5031395 0x17341184beb8436) (w 0x2d6e2e58b5a8463 0x2fc2504c5c91411 0x14c45fb4bf18a42 0x2aa62908aa897ef)) (q (w 0x2b6a578c44915e1 0x27c4e64adb86c2 0x2b8e2e48ae2939b 0x27d24d8c6271361) (w 0x141c54d49f58a0e 0x13e42d584fc989f 0x13f62248a3c89f3 0x290251ec36d14d9)))) (q (q (q (w 0x43442a4a4186da 0x22fe25888be94db 0x249a596c5151659 0x29140af4c51827e) (w 0x314e351859c948b 0x22ca62ac1130481 0x18945ba4c5787ae 0x31661da834896eb)) (q (w 0x2f5a62dc13f1355 0x16b42d7892b16b2 0x2d66209809f0bb2 0x13a262ec52902ed) (w 0x71c0e2890b9216 0xbc266832698bf 0x139a631cb9518c3 0x319e2588c658662))) (q (q (w 0x101c1a183d513c9 0x29963fb8a6493cb 0x1d7a0a4c0330291 0x1ad423e4c698a22) (w 0x8a412c4c6b8cee 0x112447e83ec98db 0x17fc00d88a898df 0x22a607b83ef07da)) (q (w 0x3dc31a864d011d 0x31ce0cf811898e3 0x2c7a63ac6610231 0x2cdc5eb4b1f8136) (w 0x1f6259bc09f0b92 0x4d40a787e91356 0x1f9c489885302ea 0x8bc02480090fda))))) (q (q (q (q (w 0x1ee404f8121048e 0x31e620880aa98ef 0x31ee38a89ab0e35 0x209a63ec4471105) (w 0x31f463d4c7f88e6 0x1f6c63f87f298f7 0x3ac24f4c7b98f6 0x1c14640c4470782)) (q (w 0x2b8463d8c838e46 0x4d4290857f02a6 0xbb40ba817f0c4e 0xa8413b812110ea) (w 0x1c7c63e880a98f7 0x321613b82d10592 0x91c14f82a118f6 0x39a63dc0090242))) (q (q (w 0x1094214891303ba 0x10041c3846506ca 0xbb40ba8c7b0052 0x32142dd85c910ea) (w 0x91c14f82a10f72 0x2e2c63b80090242 0x27c0248121136a 0xc0c23284009717)) (q (w 0x5d263bc35706c6 0x16ec63b4c7b842e 0xa842e4824d0202 0xa842e48c76990b) (w 0x27c5c58c8501fa 0x27c64280fd060e 0x159c30e4c779716 0x11cc53582ee990b)))) (q (q (q (w 0x189c4058a6b8bc6 0x85c63b87e1039e 0x91c08d82171752 0x27c2e48c771326) (w 0x2aa0e7cb8b0daa 0x5c4055499382da 0x13fc29d896a9717 0x2c370496b8b9e)) (q (w 0x310c2534c778e02 0xf2c22e84a89887 0x25be168896e990f 0x257a644c28b0bfd) (w 0x11dc305495f85aa 0x20ac3064c8b8bd2 0x11dc23c885e991b 0xf1c0054c8f81ee))) (q (q (w 0x16dc2004c91879a 0x140c4614c938b46 0x23e607b88f89187 0x27ba4bac0f712e9) (w 0x3dc31a49ef81ee 0x1e07b80068c6b 0x229a31cc0f70c71 0x3dc32148a781ee)) (q (w 0x18ee07b863a8c87 0x19f226dc0f709b5 0x3dc33f467d81ee 0x19e607b86788cff) (w 0x190231fc0f70c7d 0x3dc0c3464181ee 0x1ec607b87b0830f 0x217a54ac0f71529)))))) (q (q (q (q (q (w 0x3dc542485f81ee 0x28b607b8a2c950b 0x2fea50ac0f71429 0x3dc3984bfb81ee) (w 0x300e07b8c028e63 0x2ffa587c0f7161d 0x3dc6034bff81ee 0x301e1db885e81ef)) (q (w 0x131264ac4130fc5 0x52a64bc85f061e 0x19f264cc4db0ce2 0xcd42754c9b89b6) (w 0x1b6631d86d8866b 0x32543e44c9d8aae 0x4343a84c9f8ba2 0x136c3344ca18fb6))) (q (q (w 0x17344014ca3822e 0x2c36a4ca58b96 0x190c1a94ca78fda 0xba41598a849953) (w 0xcb41a14cab85ca 0xafc45e4cad876e 0x4341204caf8286 0x17942a1885e9963)) (q (w 0x32ce2ff86030bce 0x32d60be802302ed 0x32de0de81bb01b5 0x13e447fc0ff11fd) (w 0x19d435984509973 0x8fc00c8ca288a3 0x6c417946b3847a 0x8fc3bc41b18376)))) (q (q (q (w 0x328e2ff85950bc6 0x217c4ee81cd1179 0x9fc224843717f6 0x8ec2654cbb8522) (w 0x32f6189850f07e2 0xccc0a2855509d9 0xd4c3538bff01f6 0xcb4203414590be)) (q (w 0x2ffc3514cbf88f2 0xb1a660c3310666 0x44411e42c7830e 0x11c423686a69987) (w 0x331e0e38556998b 0x3326226808b1265 0x2aa665c30d1951 0x33361928025005a))) (q (q (w 0x333e2e480a70801 0x2352668c135130d 0x1d6a46ac2410b32 0x311c2694cd3842e) (w 0x14f429c835b09a2 0x335609a84fe988f 0x59266bc51519a5 0x146427b4cd98086)) (q (w 0x3376086816499b7 0x24aa66fc51d09a5 0x27c1258b6d0b76 0xc4c1f84b6d8b92) (w 0x338e481871e99c3 0x542672c3610679 0x259438f4ce782d6 0x33ae19e84fe99d3))))) (q (q (q (q (w 0x1f4a676cc5b0f15 0x338c3e94cef93a6 0x338e03f809f012e 0x58a678c13f04a9) (w 0x8846784cf3827e 0x14ec10d88f099e3 0x23c629c836106b6 0x311a669c50b19a5)) (q (w 0x14942ee88f1081e 0x1e2a478c62d0b7e 0x7a40218163027e 0xd8410d8c770eb6) (w 0x201c669835b06ca 0x2e1a478c7f711e2 0xd945444c478a76 0x2312669c35b06c2))) (q (q (w 0x33b44784cf5827e 0x31e2478ccd30eb6 0x85c4784cd3813a 0x33de2e7861491e3) (w 0x329a67cc67f14fd 0x337267dcb9d0462 0x140428c8a650086 0x33761b2836106b6)) (q (w 0x13dc3fb859f09a5 0x59409a8105021a 0x7a466b804302c6 0x1d6c10d8c770a72) (w 0x1ffc67d8807042e 0xd841b2853d11e2 0x1f4a66bc53b06b6 0xf7c2ce4cfb924a)))) (q (q (q (w 0x86c66e8c7699fb 0xd941b0835b03d2 0x335c3ad88f10ffe 0x339c27a4365842e) (w 0x65429d8cd789fe 0x339447887ff0a7a 0x111c5b987ec99bb 0x1c7c2f185ff0862)) (q (w 0x92c410880b04ee 0x33742d685af0b9e 0xd943ba85c9013e 0x25ca66ec8f10ffe) (w 0x1fc4814ce784ee 0x1f8438f8ce70496 0x16bc2e788211016 0xd943ba8cd70b3e))) (q (q (w 0x1ffc29e81950a76 0x33743e98ce511e2 0xb8c13b824e86cb 0x16f42e487d291e3) (w 0x14f429f83d507ae 0x335e0a884f68b7b 0x65429d815109f1 0x112c3534cdd99ca)) (q (w 0x14bc31d8c710872 0xae440544398f76 0x8a409a825712d6 0x66439f818f18da) (w 0xa1c388444b8a7a 0xfb4196844b0872 0xc4c1eb892507e2 0x14043f08041007a))))))))) (q (q (q (q (q (q (q (q (w 0x14643fb878b0f42 0x10e63ad836519ba 0xfc415c807f11e1 0x229c2cf85af1016) (w 0x28f427f896b0eea 0x414087810d071e 0xd1c1a58135027a 0x14ec21c816302ca)) (q (w 0x14f429781990e7e 0x1e8428081e90f76 0x1fdc189875b0f16 0xd940c78cdd0a32) (w 0xcac49287e08873 0x4345e144398872 0x2f3c67b444b8442 0x14ec29f8b8f1016))) (q (q (w 0x1e2c3d0858103d2 0x184a453c36519ba 0x14fc2e78cf701ca 0x23c666e85810a76) (w 0x1f8251ec45b0951 0x11ac51e87ed08e6 0x23c440582b9102e 0x1f4c453828d0e3e)) (q (w 0x16042c1878b0872 0x10e61b287a119ba 0x86438045838a42 0x213426948a781de) (w 0x14e40cc81950fee 0x248c12a484d8a7a 0x91c04b871e91e3 0xac41718277051a)))) (q (q (q (w 0x14ec29f85cf0c3a 0x59c1b287a103d2 0xae412d4a3d8872 0x4d451e880b19bb) (w 0x14ec5fa83650f42 0xb8a51ec53d06c2 0x1e840f48cff850e 0x173c30e4d0186ca)) (q (w 0x14fc15882b91016 0x34043ba4d038a76 0xd943d08d03147a 0x1dd251ec4390a42) (w 0x28f43c54d01850e 0x227e44f880a947b 0x160e29d858309f1 0x4d40b58bf3113d))) (q (q (w 0x14f429d878b0b06 0x11ac21c83650f42 0x34020b5cce5147a 0x1c04074871f1622) (w 0x2e3c17382770432 0xd943d081e90572 0x10e63c585af0b3e 0x9dc588828d0e3d)) (q (w 0x1ffa2c1c3650f42 0x100244fc16b134e 0x2f5c04f8105133a 0xf5c48c87d30862) (w 0x160c25885ad113e 0x1f8442685030b5e 0x227e0b587ff0b3e 0x107c23e84931965))))) (q (q (q (q (w 0x102c204859d066e 0x9640a3863b07be 0x1ad433c84b10f76 0x444089852f0c82) (w 0xb8c174823d0566 0x1ffc1108af703d2 0x26761b287a102d6 0x28f61b287a1050e)) (q (w 0x2f0a588c43107d9 0x28f43fb84d3020a 0x1e2c44f87750442 0x14e42cf84390fc2) (w 0x10e61b287a10a7a 0x41411e82210f15 0x36c10c83b0913f 0x3324218807f0e3e))) (q (q (w 0x1f4c153891b10da 0x134c26a85c50616 0x14e40cc818f113e 0xa1c11983650a7a) (w 0x1e8244fc3650f42 0x22e251ec365050e 0xadc42f48b9876a 0x1e8415c878a9a03)) (q (w 0x189430a4d0586ca 0x14fc1588d051016 0x1e840f48cff0a76 0x229c1734d0786ca) (w 0xd943d081e9114f 0x1e2a683cd070fda 0x341c6828a3d133a 0x10e444f87f70fc2)))) (q (q (q (w 0x26760908696913f 0x3bc380804b02f6 0xd943d081e905d2 0x14fc30e84890fda) (w 0x227c3ba84390a76 0xd943d081e9179e 0x2f3e5c7878a947b 0x1e840f48a3d1016)) (q (w 0x171c4264a3d86ca 0x1554647484d8fee 0x1e2c15c884f13ba 0x1e843dd852f0bc6) (w 0x34160b587ff06ca 0xcdc21f843708f9 0x1674114840b1152 0xd943d087bb0a5e))) (q (q (w 0x5ac3ff81470286 0x131c18d81149153 0x22a42fa85f71186 0x19e432086650d6a) (w 0x12c4297825b0286 0xa2c0b587ff0a06 0x203c1b287a104f6 0x4560b587ff02aa)) (q (w 0x11ac2448ac50fd9 0x45415882dd0c3a 0xd943d0853b0a7e 0x13f4682878b1016) (w 0x16f43e9828b04f6 0xd943d085a70b92 0x5ac3ff85030eea 0x17d6082817a822b)))))) (q (q (q (q (q (w 0x11ac244849d0fd9 0xae416e880b0c3a 0x22a629d853f0562 0x1e2c2c1821f04ad) (w 0x1f844268a3d022a 0x230e21c889f0eea 0x2bfa682c99f0d2d 0x22a40d4864115f6)) (q (w 0x230c26382b30572 0x2bdc6328d050bea 0x4543c58583043e 0x14bc3f08a3d04ee) (w 0x12c421c83650f42 0x227c3ba884d0a06 0x131a08ac16b0ffe 0x33fa21cc1a50352))) (q (q (w 0x23ac30a87750562 0x172c0f4853b0a7e 0x201c30f83650f42 0x10544034583822a) (w 0x2d1c3f045f5822a 0x1f4c3f6816b0ffe 0x17d62fa85831016 0x17d244fc81d101d)) (q (w 0x17d608a88070826 0x1dd2461c62b0fd9 0x27c4c94a3d99fe 0x1e2c15c8a3d184e) (w 0x264e1b287a103d2 0x1dd451ec287171d 0xd943d081e90b86 0x1e840f48a3c968f)))) (q (q (q (w 0xd942c1878b1016 0x93404b82aa947b 0x6640c782498492 0x1fc04b8ce89a0b) (w 0xd94682816d0156 0x1f8451e877507ae 0x1e2c5a385db0b5e 0x201c2fa89930fa6)) (q (w 0x4562c1880b022a 0x27ba2c1c50719e9 0x33ea2fac223044a 0x171426949938822) (w 0x2d1e09f8886947b 0x1f844d3878b0b36 0xd943d0816b0ffe 0x33d608a8ce98eb6))) (q (q (w 0x161267dc313117d 0x14e429d83d10c4a 0x1f844d587f69a0b 0x14f429c859f09a6) (w 0x1e2c158825a9a0f 0x25de19889769a13 0x342430e846b0fc2 0x4fc0af81051a0e)) (q (w 0x7a429d853f0f16 0x5ac3ff875b0a16 0x341e08a8cf51016 0x184a4cbc339132d) (w 0x14ec29f85cb164a 0x172c15487d3087e 0x14e430f8585076a 0x1fb468388070a76))))) (q (q (q (q (w 0x87467a880b1a0a 0xd940ca818f022a 0x1e2c09f8d08822b 0x25da10ec16b0ffe) (w 0x1f843c58b25827e 0x33d629d861908d6 0x14040b587ff043a 0x209c3f0421d822a)) (q (w 0x1ffc29d861908d6 0xac44534d0582d6 0xd943d081e91a0a 0x4542c0821d0eb6) (w 0x229e3328678843b 0x34162f284370bf5 0x4524c9c9930155 0x149c08a4d078b02))) (q (q (w 0x14ec1588b869a13 0x4fc51a82549a17 0x5ac3ff878b146b 0x1ffc3f083311a16) (w 0x1404684875b02d6 0x8743f68d07022a 0x17440b5852c9a13 0x1dd4580871e9a1b)) (q (w 0xb8c13b8287051a 0xd943d08d0b03d2 0x454686816f19de 0x8743f68d070fc2) (w 0x2c06684816b0ffe 0x2c0440385cb1069 0x14fc10e87ed1a0e 0x4fc66e421d8a76)))) (q (q (q (w 0x874674880a906b 0x1e840f48bce9603 0x2f3e10e880b06ca 0x2ba43c58c8f154d) (w 0x15545e7843904f6 0x149c3fb84b118ce 0x5ac3ff87bb0a5e 0x4542808b010fc2)) (q (w 0x87440583650f42 0x87633f86de822b 0x8f21b2c3310fc1 0x6540a94b01820a) (w 0x315a08ac11502d6 0x178c2fe416b887e 0x14e429d8586979f 0x33a63168cdd822a))) (q (q (w 0x1e2a677c61f19b9 0x33a43d08d07954e 0x33bc40587e108e6 0x33be2398d0699d3) (w 0x230e66e8ce91185 0x8f266ec43312e9 0xac455c4ce9821a 0x9dc13f82ef0cfa)) (q (w 0x341e223871e9573 0xfb2684c4730931 0x2642324d0d87ae 0x1d6a687c3f9162a) (w 0x1fdc67688c30a56 0x147c3ff87e10a4a 0xc5c26448c39186 0x10cc24c4ced821e))))))) (q (q (q (q (q (q (w 0x2136426875a9a23 0x1312689c43f1865 0x220a584c4c91612 0x341e13b82a11a0e) (w 0x182a68ac2230479 0xf6268bc4750aa6 0x101a1ecc313086e 0x346619883dd08ee)) (q (w 0x13aa68dc63f0d95 0x136c5424d1d93de 0x4240f881649a3f 0x1ab635683c29a43) (w 0x1322691c2b117c5 0x272a692c10f0636 0x19fa693c1410672 0x11242fd4d29839a))) (q (q (w 0x19e409e863a9a57 0x179420d85fa9a5b 0x179c13f85fc9a5f 0x34ce18588689a63) (w 0x34d615d82b50cf9 0x34de38080e905c9 0x31ba69cc1cd04b5 0x3c64e4c6f87ae)) (q (w 0x1a5c1148137027a 0x1eec41a825704b6 0x2a9c2f1860d0736 0x32763d0878b0572) (w 0x4d4024812102e9 0x32743ad825b0d2e 0x1e843c582b9022a 0x45415889a2993b)))) (q (q (q (w 0x34ee18a86429347 0x17f4574854510bd 0x1fdc31882f704ee 0x166411381cd1382) (w 0x95c12d8697043e 0x18341cd847719c6 0x1eec29789a3102e 0x32743c585e3022a)) (q (w 0x17c06d49a38fc2 0x34f601283fa993b 0x1e2c69fc221177d 0x268c3ba87a11a83) (w 0x28c49c4d438fda 0x32fc6058ca89273 0x1f4c1eb8437010a 0x8843dd852f0822))) (q (q (w 0x1aa415e8cf09a8b 0x167460584db01ea 0x1eec29783d7010a 0x351e08680190442) (w 0x2fec3538cf101f5 0x16742048cbf0836 0x1f4c2e283fd07aa 0x14bc08687f71a8e)) (q (w 0x10c411085e30f76 0x12434b4d4780fe 0x1d6c6a5c0ab1a93 0xdd400c8d451a8e) (w 0x17f411e807f034e 0x8842f185ff10fa 0x35163c589a30eea 0x22cc40c84770289))))) (q (q (q (q (w 0x167465f8cbb1066 0x10443e983d718de 0x8842f187bb0a5e 0x268c3ba827f0522) (w 0x36c01486969977 0x351e22d809907f6 0x22f430681cd191d 0x31bc17782b1102e)) (q (w 0x1c7c65d8d470fa6 0x9dc148827f0526 0x4543dd852f1a8a 0x1e2c4d187750bc6) (w 0x268e3f68d430fc2 0x173c3ff83311469 0x14fc68584890c26 0x1d6c312878b0a76))) (q (q (w 0x350e09a825a9977 0x1ffc2358d0312d6 0x264c19583651032 0x1e2c6718cbb1a92) (w 0x1cfc0c784110fa6 0x1e84405853d0332 0x351667987fe9327 0x1fb44d18cbb1015)) (q (w 0x1fb44c98ce31a96 0x18a442549939346 0x202c3f681151326 0x189430949939346) (w 0x1fb4244853b0a7e 0x1ffc1b289249977 0x268c4058cbb0b9e 0xd963f684110fa6)))) (q (q (q (w 0x311e31482d1188d 0x1c0431283d10b15 0x45429c853b03ee 0xe46818d449977) (w 0x1d6c65d80ab05c6 0x1e2c43e807f0f42 0x22cc3fb4cbb8eea 0x161c25385270862)) (q (w 0x14e429d83d70c4a 0xa1c2448cbb022a 0x264c1b287750f42 0x32ee3f689a31016) (w 0x162c1e88d0b1a6d 0x1f4c6a3871f0c4a 0x1e8415382871976 0x14e40cc853b031e))) (q (q (w 0x268c40587ed022a 0x311c1b289930eea 0x1f844d1880b0fda 0x1454287884c86cb) (w 0xd9428088c3100e 0x230c28488068e3f 0x35043ba484d86ca 0x14ec4cc471f8e3e)) (q (w 0x14043f681150a72 0x1c7c3d047ed86ca 0x33945f9471f8fda 0x1ffc29e871f1016) (w 0xd94280853b109a 0xd94677880a86cb 0x205c68389f28e3f 0x1c7c3d08365022a)))))) (q (q (q (q (q (w 0x1fb61b2880b08e6 0x228a426c3130e21 0x164427448a383ee 0x266609f8c6c9327) (w 0x19e24d1c7ff01ee 0x10c1a44c478f62 0x19e432780909977 0x17f458781a707be)) (q (w 0x178c43c8883087e 0x9dc43e823d0032 0xac415e82bf05de 0x8841b281150a5e) (w 0x202c239878b102e 0x1e843f6877506ca 0xcf427a471f8e3e 0x93c56a87fe8fdb))) (q (q (w 0x1c7c2cf85af0b9e 0x30444b5480b8f16 0x66439f818f026a 0x1e2c38f8be50a7a) (w 0x2c3e59287fe95ab 0x326a56ac78b15aa 0x57c3018013034e 0x14bc16f849319e6)) (q (w 0xadc15983650f76 0x11ac68187ff027e 0x127c1b7860285bf 0xb7c655867b0886) (w 0x1ffc09f899718da 0x11ac238846d1a06 0x1e2c3dd852f15aa 0xcf44b542df86ca)))) (q (q (q (w 0xd840cc873f031e 0x6540a8871f0a7a 0x1d6c3c58b0f031f 0x124c41585fe8333) (w 0x6641b2878b05ca 0x301a16fc75b05be 0x126c414873f8866 0x202c454861d08d6)) (q (w 0xac415b82db05ba 0x1eec297853b0a7e 0xd94671878b0e3e 0xb6e145827b04ee) (w 0x16f43e988b50fed 0xd942d385c90b8e 0x954490815e8b7b 0x16f40c787ff027e))) (q (q (w 0x338c3c582e11016 0x63e3ad82db04ee 0x217c2dec4430d25 0x11b40c782e703d6) (w 0xa2c16d819908e2 0x1eec29782df04f6 0x63e3ad83650eea 0x54a0ccc46d10bd)) (q (w 0x4840bf81750a42 0x1c0416dc04b0d2e 0xd9408a819501de 0x4540ca82da85bf) (w 0xb6e49b8364832b 0x217a349c44312b1 0xb940e281f50566 0x1e2c3dd852f05d2))))) (q (q (q (q (w 0x1f4e0f78a8e8d2f 0x1a5c13d828b0cfe 0x11c4236869306a6 0xb7c0ca870105b6) (w 0x1eec29787a1031e 0x63e3ba878b06ca 0x1c7c0c781151661 0xacc15b8c46831f)) (q (w 0x8f4171810b020e 0x1e2c11087bb0a5e 0x11b41a94195831e 0xb7e159867885b7) (w 0x8f40ca815717c9 0xa1c0c7878b0442 0x6560c7875b0f42 0x189c67b8cf50ffd))) (q (q (w 0x1d6c29d853f05a2 0x340c4d1453f8e3e 0x1eec29782b3056e 0xb8c0ab88bc8d2f) (w 0x42c08681070d2e 0x11ac1438221047a 0x1d6c29f87a1032a 0x1fb20cac18f0f16)) (q (w 0xd8429d85210b9e 0x209c3ff453d8a7a 0x14f60ca871f0a7a 0x45a29fc147132d) (w 0x19e422186651966 0xd943dd852f10be 0x302424982e88a5f 0xacc15b852f033e)))) (q (q (q (w 0x6412b83650442 0x1e2c110823f047a 0x11c40ca8155031e 0xd943d0853d08da) (w 0x63e0c787a1050e 0x6560e481d109d1 0x11ac0c782d11669 0x63e29d871f0a7a)) (q (w 0x8f20a0c1410669 0x88417188bd02ae 0x43418988d482af 0x14be18a83f4866b) (w 0x14f645983131089 0x347a34bc28d1795 0x2e62380c03d0082 0x4d445e471f81de))) (q (q (w 0x63c3f047a18562 0x63c28a875a831f 0x8fa3adc8c3100e 0x18ea3ddc221050e) (w 0xf4c2c447e1811a 0x26740bf47f78096 0x1d6c0c78501022a 0x1dd4493878a8fff)) (q (w 0x4540be81350ffe 0x1fdc3ad818f0a02 0xd841ad853b0eb6 0xd9424781150a72) (w 0x2f9208ac18f0a02 0x43c0b2418f826a 0x740b2435b8022 0xd961ca840a86c3)))))))) (q (q (q (q (q (q (q (w 0xfb229cc3391249 0x2b5a18cc31914a6 0x12245ba453b872e 0x1dd6312875e8eb7) (w 0x34d423c8cc714e9 0xc642c8860c8f17 0x1fde36f8353198e 0x1b5c2cc83190ced)) (q (w 0x29d42f5855704ca 0x1fdc32b867f015a 0xc6621b8a82815b 0x17f2056c0ad18d5) (w 0x70c0a647f78a8a 0x282a3ffc16102ca 0x582403c45508ba 0x1a3c161480b806e))) (q (q (w 0x34c318881e8d1f 0x12dc15082470c36 0x179c617481f822a 0x19d442f86cb108b) (w 0x179c2fe48a9886e 0x58c0c0814c9187 0x6063ff8c730232 0x127a422c27b1089)) (q (w 0xae430648d586d6 0x19b433481809243 0xd4a49bc63909b6 0x32342998959861a) (w 0xe5417f84770572 0x58a17fc3d70816 0x1e7a4cbc16118e6 0x26762988537161a)))) (q (q (q (w 0x268e08682850485 0x294e53c82a313c1 0x11e42f18c6f06a5 0x4441214a7988ee) (w 0xa2c3fb4a838506 0x2a3e113867c8fef 0x2b5604b82a113cd 0x1a8c33086730301)) (q (w 0x9ec45444b38966 0x230a454c43710be 0x21143204b0f84f6 0xcdc3ff866d0d7e) (w 0x5840e181f11152 0xdc400a801d02ca 0xc541968ca88d7f 0x22a604b88ba908b))) (q (q (w 0x2cd619b813b10bd 0x1c621b0c01506c1 0x445314b9995aa 0x4400c816494c7) (w 0x30461da834a980f 0x30be29b85350b39 0x90a623c1ed0cf1 0xd4a639c1070506)) (q (w 0x68c0b24cb38bd2 0x21146608c4499c7 0x2141eb8313061a 0x6c1898936988b) (w 0xd0419887fe926f 0x88408380f499cb 0x97c30740f5821a 0x12d45f94cef8bd6))))) (q (q (q (q (w 0x340e28c8cf58ab6 0xcc4683c67b0d51 0x347e2ce8d0b865a 0x1a9a69bc3710bee) (w 0x311a6a0c449086e 0x9fc68a41f383e6 0xcc41a08936988f 0xd4c339814c926f)) (q (w 0x57a0a6c32d0662 0x42c42a4d15826e 0xdcc3014d45811a 0x18a42e7896e9a8f) (w 0xc34199884492df 0x102c01a880a9a93 0x2f760138bdc9017 0x352e083828f0485))) (q (q (w 0xc6c5fb82250c85 0xfbc1f886e30482 0x2dc41eb8365021a 0x13b40e885588dc7) (w 0x3304354813f19e2 0x8841a8841f0b3a 0x314a6a6c6df07ae 0x96412b813f0c0e)) (q (w 0x353e2ad8cf698a7 0x11a26a8c30d07d9 0x90c0858c730c6a 0x2aaa6a9c23f044a) (w 0x19ec42f803d150a 0x88c2fe8d5306ca 0x31cc11f8a130b2a 0x21142054aab850e)))) (q (q (q (w 0x2dc41eb82250f12 0x11f44ba84ec908b 0x217c07d86b50276 0xd226a9c6a70cee) (w 0x355635184ed02b2 0xd240ae815903a5 0x355434a867f0582 0xe441ce839b08f2)) (q (w 0x17dc69b859d1aa6 0x90411f810704fe 0x2aac21f8845185e 0xfc45b183ef0892) (w 0xf0a120c3d716e2 0x4e41a4816303da 0x217c199803d0d5e 0x8d450983650cee))) (q (q (w 0x202c0838b710446 0x8fc69b840a8273 0x90409c8c2f03db 0x2d8c1f78449087e) (w 0x4e61eb8b7107e2 0x18e43368ce50815 0x2341eb82391016 0x350211acb71010a)) (q (w 0xf5c405863b06ca 0x9065b88085011a 0x8dc11a83ed1426 0x8d609c83d70472) (w 0x180c11cc3730a8d 0x1b4c1438c090583 0x17de20f859c873b 0x2dc42058d491982)))))) (q (q (q (q (q (w 0x1abe1eb8c2f010a 0x173c25a855b19b5 0x4e411a86ae908b 0x2aae2a386028d5f) (w 0x2dc4660c36518d5 0x1abe357881899b7 0xf5c5ff836506a5 0xf41a34ce596e2)) (q (w 0x106c2248ce50666 0x8d461786af07da 0x4e61eb88190272 0x202c37182411165) (w 0xf5c09c810d1462 0x2d8c0f641399032 0x88461783ef07e2 0x4fc27641ed87ae))) (q (q (w 0xe541c88342846b 0x30bc1f58d410483 0x302c0f680850c76 0x35145b883d70442) (w 0x21426d8d4c8d5f 0x7b45ff8a791a8a 0xf5c1108c2f1816 0x7cc68a867c8dc7)) (q (w 0x180c078823b04fe 0xdac1b9849f1812 0x8845b8835308fa 0x41c55541f38d7a) (w 0x1af61a68221047a 0x4dc45e81c502bd 0x1af411d82910cfa 0x8d4351859d0bce)))) (q (q (q (w 0x1b8c0f983950736 0x196435783ed073a 0x136c31d86d314f2 0x7b40428bff0c6a) (w 0x35144eb881916e2 0xf5c1108c0b185e 0x71445e41ed8272 0x136c33e8137118a)) (q (w 0x8f4042827f0522 0x302c0f6810d10aa 0x4e41108d45185e 0x60209ccb7107ae) (w 0x60620589a70682 0x6020f6c3330815 0x102a0f9c6690ce2 0xe765b883d7126e))) (q (q (w 0xc340f6867b03e5 0x7ce5b883d70036 0x1342357c6070b39 0x1abc4fc46bd8a32) (w 0x1aa469d86af8452 0x540b046a987ae 0x1b8e6368643003a 0x1aa6371813f0d51)) (q (w 0x1dbc3bc88450ee1 0x4544b682f0926f 0x102c01a899692db 0x198e3318639027a) (w 0x15442cc88930c31 0x224e09f823509d6 0xbfc12d813d0c85 0x2dc400d82b913f2))))) (q (q (q (q (w 0x31c06182e485ff 0x31b409a8844818f 0x1af625a86bc9557 0x66a165c1150595) (w 0x454439419b822a 0xb2608a82c890e7 0x23ca472c11511c9 0x45448a48f3822a)) (q (w 0x244e08a8912922b 0x237214dc1150535 0x4544c048dd822a 0x210e08a88429303) (w 0x2a4e8c11513a1 0x4544e7400b822a 0x2abe08a8aae939f 0x83a571c11515c5))) (q (q (w 0x454108420f822a 0x2b6608a8ad88423 0x2c6a4d8c1151361 0x4544ad4b1b822a) (w 0x214e08a885292b7 0x32425f4c11517d1 0x4545d44c91822a 0x32e608a8cb89753)) (q (w 0xd0a08ac11511fd 0x98c2ce436d86da 0x31b4531808e84c7 0x3b446a835291ff) (w 0x6c5b88c710c86 0x1ec13189f891ab 0x6c3718643026e 0x331407d81ed0d2a)))) (q (q (q (w 0x11b4239847106a6 0x2dc440c83d7061a 0x462131c3eb143a 0x7ca333c6510cce) (w 0x11c409c8a1d04c6 0x98e1f5881908da 0x2f32371c1a70231 0x7b2131c3d704c6)) (q (w 0xd042594d1587ae 0xe7403d840b0b3a 0x107c00d813907ae 0x345409c881903e6) (w 0xf5c3c4881906ca 0x1d0c422873a8967 0x19d269bc0ff0e72 0x1e2469dc64d06ca))) (q (q (w 0x2dc40028001011e 0x342c5b28c6a9a9b 0x31c4205807b072a 0xd9433b4b6596e2) (w 0x4400c87ff0cda 0x2d966a68b7116ca 0x113420d84490f12 0x4e41eb84b307da)) (q (w 0x151a6a6c2631032 0x107c2fd83190352 0x190c36983531032 0x20c1b28b711a2a) (w 0x6c1f5881907ae 0x97c2a386009aa7 0x1a5436782c30306 0x107c2ce86a301f6))))))) (q (q (q (q (q (q (w 0x6a45fd460198d6 0x180423b888311d2 0x1ec63689f9026e 0x102c1ca8d1518e2) (w 0x4e440c83d71aa6 0xfac6a6826316e2 0xc341f58a1d0036 0x1a5642287e88c03)) (q (w 0x1b3e10f85c71175 0x2dc445dc44918d5 0x331c3064d538836 0x16746388253180e) (w 0x3ec09e86dd0d5e 0x350432a88ff0cf6 0x29e42f1844d0892 0x106c5b8813907ae))) (q (q (w 0x20646a986af9032 0x353430083ed04c6 0x18041a1426387ae 0x206413183950722) (w 0x23fe2f38a1e84c7 0x171c22688210e39 0x30bc3fa879f043e 0x18041f682630ee6)) (q (w 0x31c2131c13907ae 0x14e65b881390a72 0x102a131c9d304c5 0xa844c043398672) (w 0x1e0c383870d0c62 0x3302300cb990b8e 0x10fc2248b630f3e 0x20645b8826307de)))) (q (q (q (w 0x19ec3544a1f87ae 0x7b450f847914f2 0xfbc1f88b630892 0x20641eb879f0ef6) (w 0x336a50fc26316e2 0x30b4224881916c6 0x98c1eb8cdb87de 0x1c74314895a9a9b)) (q (w 0x11ac6a687eb1012 0x171c3838c2d1032 0xf5c1f784311732 0x98c4818a1f02aa) (w 0x2e6600586da92b7 0x35365b883d71981 0x256c09c87731032 0x30b41f78b630892))) (q (q (w 0x256e131881907ae 0x1d840aa84310c01 0x19ec0f686a88c03 0x11dc5b883d714f2) (w 0x1aa6224881908f2 0x1dcc6a9c5c71041 0x30bc3fa871d043e 0x240c1f886010d52)) (q (w 0x98c09c83d71066 0x20644ad8473143e 0x11c409c81f284c7 0x10fc50e881908da) (w 0x14e20f9c3d7179a 0x4f446a45399332 0x180a300c9f904b6 0xd0414581650dc6))))) (q (q (q (q (w 0x19ec42f8665150a 0x28fc2368471198a 0x127c16e86028683 0xadc1a0836b06e6) (w 0x6c0f9840b0c02 0x11b421f8bcd143a 0x4e440c83d708e2 0xe720f9c26316e2)) (q (w 0x20c22683ed03da 0x23a1a0c13907ae 0xe76002880b0cce 0xf5c1f689a70965) (w 0x106c0f98d4c8967 0x12cc300c4491032 0x1fd43678a128967 0xf5c2598773185e))) (q (q (w 0x11f2259c07f0272 0x198c18c86b506ca 0xf5c0418089051a 0x98c5b881391032) (w 0x11f2331c4b303e6 0x19e435b80fb0bee 0x1ec6368137030e 0x102c1ca839d18e2)) (q (w 0xdcc635439d96e2 0xe7414583190c06 0xe5429c8a3f03e6 0x4e41f6801b0816) (w 0x98c2598b710cc6 0xe76300881907ae 0x4b46438b751939 0x93c312871d0252)))) (q (q (q (w 0x171c218844d04ee 0x202450e8a13043e 0x1dcc61787f50fd6 0x11ac09c83d7073a) (w 0xe760f9807f1032 0x178c63789a716c9 0x4e423b81f30682 0x1e2440c839d07ae)) (q (w 0xfb429986ae83e7 0xae417f88350c1a 0xe7423c85e303e6 0x7ce131881907ae) (w 0x336a17fc04301e5 0x102a1a0c3d703e6 0xfbc1f881ed0d7e 0xf5c5b8826303e6))) (q (q (w 0x19ac339818084c7 0x7b4131834114f2 0x20641f88b710272 0x22a20c0c3d703e6) (w 0x284c38e821f0b8e 0x98e3b98c2f0fea 0x240c09c83d70302 0xadc33e418183e6)) (q (w 0xfc43548cc08683 0xfbc2248c2d16c6 0x20640f9818107ae 0x7cc481826316e2) (w 0x2fca0c0c13907ae 0x22cc0c041f38ab6 0x5ac0c0426387ae 0x12ce59a8a44873b)))))) (q (q (q (q (q (w 0x27f229ccb7118d5 0x106c29c41fb83f6 0x112440c83d706ca 0x23a29cc263087e) (w 0x7244ee45f79a76 0x178c512815f039a 0x1ffc02181fb0c03 0x7ee48885451486)) (q (w 0xa5c0c2825f1465 0x7ec2fc84cb0212 0x1403d859d0962 0x61633d86dd0bc6) (w 0x6469284b10ffd 0x7ee04780010022 0x19543468687030a 0x14e423c8a790ce6))) (q (q (w 0x206420d8b7107ae 0x4e40c0844d0892 0x19f20c2c26307d6 0x15142ce822b0966) (w 0x8ae25884c70be6 0x338214bc63f0d15 0x1e240c083d7030a 0x12ce1898180830b)) (q (w 0x12c41158a430989 0xb8c0e4814c8457 0x19bc0fd44c582be 0x1e2c26241fb8c9e) (w 0x18042a285f9191e 0x11e433d86dd0996 0xbfc17344c58836 0x217c54281cd02c6)))) (q (q (q (w 0x34d4488860d04f6 0x8ac26281091486 0x12cc1f8807b0816 0x178c1ce83d7000a) (w 0x60427e84790cf6 0x29e432f82630836 0x61440c8b710a72 0x17f413d822c8213)) (q (w 0x202c25f84c30b3a 0x7ec1f8831b0c76 0x11e42f186a70212 0xf5c131841b0a72) (w 0x13f45b881391032 0xf5c4ca81850302 0x263c38e41098302 0x284c082844d04ee))) (q (q (w 0x4243b98a31143a 0x31aa084c1810272 0xc4c52b818597f6 0xf5c4fc840b072a) (w 0x60408484fd16e2 0x7ee40c841b087e 0x20641eb81850159 0x60408484fd16e2)) (q (w 0xd6c531813706ca 0x15142fc84b118e2 0x4e426584c91016 0x206420d843f16e2) (w 0x12cc1f8826303f6 0x2b60c0810907ae 0xfc405680190bed 0x98c20d81fb0966))))) (q (q (q (q (w 0x2dc409c881907ae 0x180a056c18109fa 0x26540564109889a 0x29ca056c18107ae) (w 0x2b60c080ad0626 0x26c209cc00b0d99 0x302a0c0c0ad0e4a 0x235c5e641858442)) (q (w 0x2ffa0fdc4b707ae 0x25c44e8422b830a 0xb2a116c631042e 0x98e17a82f70546) (w 0x2cca165c627042e 0xbfe09185270b8e 0xc6e293811f17c1 0x28a42b7857509a1))) (q (q (w 0x167c2d585630536 0x189c1688a530c32 0x1c24185872508d6 0xfb40c087450116) (w 0xf5c3af875507de 0x1ce20c0cc57015a 0xd6e08080fd17b6 0x2f421cecb850301)) (q (w 0x217a259c527023e 0x16542f383731812 0xa6c2ff86030382 0x1c8c2598ba904ee) (w 0xc2c17f87790116 0xf5c238846d179a 0x85c3a1807f16e2 0x2ec448944bf8ff6)))) (q (q (q (w 0x239439144c58246 0xbdc26287790116 0x149c25f87f10c62 0x12fe3a187fb042e) (w 0x13f64da82770dc9 0x60462b839d097d 0xe7600486c68303 0x6061eb818107dd)) (q (w 0x48c2e384fd048d 0x6145ff8958897f 0x1d8c3c883d70ef6 0x1e6c03f830b097e) (w 0x11c42368bcd0e92 0x1e7227ec0ad07ae 0x11ac1eb8843134e 0x12cc3cc86250e5a))) (q (q (w 0x1d241eb83ed0616 0x315c27e879b015a 0x5fa0c0c1810f4a 0xfba27ec3250092) (w 0xbba0c0c3d70302 0x1a2229cc2c910a6 0xb545b745f38016 0x180616a819a8bef)) (q (w 0x16d411788610c39 0x8ae1eb822a8cbf 0x198e15b8a3705cd 0x199e51f8a3b0cf9) (w 0x15042ca8b0109a9 0x198c33346878bfe 0x23ea346c7470d17 0x1fc34682ff0d16)))))))))) (q (q (q (q (w 0xdac24a867b0616 0x20cc2368471015a 0x1a361eb83ed144e 0x1bac3448417163d) (w 0xadc4d3814a8d53 0x23c00289f918da 0x6c662864f0cde 0x14401846af81da)) (q (w 0xc3435788fa8d6b 0x127c07786a905fe 0x2b41f382330d1a 0xfb41858a2700fe) (w 0x123c2e8883307ae 0x130c08b468d8302 0x331411e8c090cca 0x180c2ff83730b2a))) (q (q (w 0xb92354c745050e 0xa1c33382e9038a 0x125433d868b0ec2 0x289c236847106d6) (w 0x2aa333c3d707da 0xf9c377804b082e 0x8ac35746b780fe 0x123c2e883530d6e)) (q (w 0xfb4513846d08e2 0x180a115c0ef07ae 0x1ade3b086af850e 0x31bc30182dd1055) (w 0x1aa4186822a8d7f 0xf5c1f68a270036 0x2b43468667093e 0x1e12115c1811066)))) (q (q (q (w 0xdcc35f430d897e 0x8f225fc3d707da 0xc4c18646678b2a 0x20cc03f80ad0e8e) (w 0xc361eb83ed0616 0x96a1b2c3d706c9 0x193401b863f056e 0x1a8a346c08f18e2)) (q (w 0x12ec27186a98cfe 0x27e4636859d056e 0xa34205868d00f6 0x107c69783191912) (w 0xc3403dc36518d6 0x2dc41158181147e 0xf5c1f6801b0466 0x1ae4345430d9066))) (q (q (w 0xd3c1a6847d097e 0xc341eb8d50869f 0x107e28e8bb8861b 0x1354273851d0f0d) (w 0x31ac3c283950736 0x164411e81050986 0x15042ff83190b2a 0x1d1c3b086b7050e)) (w 0xc2c5b8822b015a 0xf5c0c0830d07da 0x8fb 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,119860593524869),(6,10470064156),(15,62871669684270893469147278),(53,16040198287),(57,515044718053547159299254452356),(61,51838717126438981769914971505992850151762190811360982499577733124),(86,57180443811881),(99,418870503634346005),(112,1004423673719980172),(122,172881056005563541084963187352185109266436),(123,144296340263207871467024384530026814652420),(124,490949539357368390),(125,218259904036963),(132,59379332644893),(138,1040433780048076967),(139,10773348923201055662084),(140,10773348927599370608644),(151,810742502202318980),(152,1026915284316102788),(153,1026919682631049348),(156,1035947774888738918),(160,468430992672366599),(162,778587062877608577486785420080947178257873043168740868117),(164,10846928735012546469897),(165,10847144907794660253702),(166,17614096576439003012277370320161398790),(168,11678318759),(169,15436464295),(171,2398355985748178935849),(181,55531847475285),(192,311992930271486276827269996608),(194,391858251249393671),(195,1806001728584532012),(198,9003038032051945513128),(199,91815529865271),(202,468430992672546863),(204,17614238573116594006839822205619388460),(205,102266259734690),(208,67076987691053),(216,1153051809688305837),(229,30239925592079),(231,1008923427472842921),(239,9076843046387410583720),(240,860283745827127432),(246,5839142919),(249,1148545463832297670),(253,7084004641198985355328),(263,1153027619626958993),(264,106115355779234),(270,1652879341253935148),(277,2555883223589989114900280798535765),(278,1013416031178530978),(280,9187550532977523703905),(282,4058752127206894788649),(284,1639370194458026028),(288,57180980633668),(291,103366241058964),(292,73751559383985732564910244),(296,105565801316508),(305,9445881489758954471581),(309,1827015),(311,292766963879641105),(312,9076897086833086128283),(313,76772545497186835041501237),(331,262462633392378466706752110620),(333,869298643609600157),(340,1153058410315186389),(343,140754200363233),(352,13429680096205456506924),(354,106115690905654),(355,38085074311363111413989420),(356,106115691282594),(357,1148524019194282141),(358,495453140528439366),(365,1010191112170186332089059213378),(367,119687567144360528807575596),(380,1081411),(383,1031432078955454612),(384,216060880781411),(385,13221773444),(386,13355991172),(387,14161297540),(388,1859716),(390,3671428135724769484076480245456981),(396,6107603004),(397,1099004218327802025),(398,11953940565911115702276),(402,116561924366468),(403,125358017388676),(404,125358554259588),(410,454910295165706260),(412,56630687973383),(413,12027736550504854511622),(414,1687751),(416,122105418783589787358388268),(423,20937491106743615000901529296133693495),(425,15053020595190753755202),(427,13758644356),(429,99516742271076),(430,13892862084),(432,468412297619251205),(433,14698168452),(434,52232641486927),(435,119860593524899),(438,468425493705179204),(446,1153052362061488304),(460,38387453479846891496267846),(462,1335350),(463,846776247359185044),(464,140754200477925),(468,1958087),(472,108313439240333),(492,6778740821),(498,14631469267),(509,990910679573102740),(513,9261364524272049627284),(527,9003051565391419875492),(540,468429893160902701),(542,53332018831392),(549,454899300183744553),(552,2150173130585465956269840052797468),(561,123160135106716),(564,1747456585514975276),(574,20937795367649190755462610458971308086),(575,2555846082668395399946444158369858),(601,125907236135081),(610,633895426261130433643538620578),(618,1062977070777794724),(621,1823994134176776196),(631,616568497283720817802066059390),(632,628947293139877834188691325028),(633,1121531562716569781),(636,1071984270166769830),(638,70125519875978382674305188),(663,50583239294981),(668,7121289991447958069410),(669,69825297244231),(670,468429892758446116),(671,468430991934283783),(675,1639370194458083372),(679,130307430383788),(683,1648378493358686254),(684,1648386740299874350),(702,77682671420237203461447816),(705,3800484172986658979881),(734,6510190624),(750,140754200363224),(751,12950091770787864870978),(760,936835043887792261),(761,981897982156013608),(762,2150190453584401461496005454520324),(763,140754602934447),(768,1148522920823586978),(780,1153061708313116862),(781,125355601207437),(794,1751936540138848260),(795,1148555905367113890),(796,1769950938648330244),(797,1787965337157812228),(798,75264192591709437846044764),(799,1751958533056086060),(800,1769972931565568044),(801,1842008532686258180),(802,81919790981188),(804,3318025),(805,3350797),(807,3252501),(809,3318037),(810,3350805),(811,3350811),(814,3318049),(815,631423777164660392066855305378),(817,35737819275296),(818,3252517),(819,67623992074276),(821,3350821),(823,3252519),(825,3350823),(826,14352044320389790793794),(827,14499618272979467206722),(828,1783483730447679532),(829,14942340130748496445506),(830,1819512527466643500),(831,1842030525603495980),(835,70126147029199707630436405),(836,11275370536),(839,14462814842529937571886),(841,53331481591825),(842,9408870925062982385760),(843,53330676531229),(845,3252549),(846,3318085),(848,3252551),(849,224307217989731),(850,12147925076),(851,14610298737421724516418),(852,32040297805993102333558828),(853,3187055),(854,262472305868950137102397882384),(855,59379802447925),(856,3318097),(857,2028404386586195586886435954900998),(858,59243416400319521383055493),(859,810707312729137206),(861,1081451),(862,1099008066954502340),(864,15301902436),(865,12885983296),(866,17046732926),(867,1081398),(870,15436120166),(874,15033466976),(876,1652857348336697348),(877,12080676916),(880,9664757776),(881,10773389486384832880644),(884,69218973125751846554730556),(889,3984965149812410720297),(896,262463238002862224961412677641),(899,1098984424098521116),(904,3837377668281373466665),(911,436884902143926289),(916,1153061705090981983),(920,2150098844208105591415719610859524),(927,2150175606465212449601667782262828),(934,73752887527039391577047177),(941,140202833838225),(947,1117012568181407864),(954,1157548810567663656),(958,8449473576404574765204),(969,1035926876180766772),(976,105014568083509),(980,14228160596),(982,1081430),(984,1787980734951604228),(986,1144039658134085701),(988,959366238378991749),(989,35737819324436),(990,1144039658134380649),(991,125352446599222),(993,16644079736),(995,1026937271394050132),(1001,292764215503224849),(1008,119989023840511190087385094),(1014,9076870068535266394318),(1019,67076987822125),(1027,8302030241949530955840),(1029,3837314625581896466439),(1031,56631157776466),(1032,463924093772251215),(1033,99517413433477),(1034,846776247090651269),(1035,8523595838),(1036,6308946005),(1037,59379802611780),(1038,69825297276990),(1039,68009198611779245032243301),(1040,1098984424098644125),(1041,6644228134),(1042,468430990793433126),(1043,6912983127),(1044,53332622811168),(1045,8254898231),(1046,1013432525396541492),(1047,51682885484599),(1048,4161200181),(1049,50583374045204),(1050,572013781887410217),(1051,135802303979668),(1052,990910679573217461),(1053,51682885673030),(1054,9408695258289840373902),(1055,977373484559269928),(1056,990910679572062229),(1057,9445881510652762488994),(1058,140203236565158),(1059,8597047495454515265576),(1060,69826371108951),(1061,140754602696880),(1062,3837377677627222302761),(1063,572024229194113079),(1064,81919253839900),(1065,869296994543542434),(1066,30240126828564),(1067,136905774579798),(1068,959359089606295592),(1069,756686656652083240),(1070,1143996227424780340),(1071,262470492037476332793191841836),(1073,468429891147554852),(1074,7084401004151520624668),(1075,9003002016999425859732),(1076,47834460618772),(1077,69825498669118),(1078,382843355748802580),(1079,1148554810553467073),(1080,140202833805520),(1081,9445746394416664862917),(1082,140750441922729),(1083,69825498636350),(1084,69825498357789),(1085,1157564758922084448),(1086,32989040254996),(1087,15905554492),(1088,67075914039325),(1089,8523579452),(1090,98966516015165),(1091,571992890495352870),(1092,114360551874702),(1093,69825162911797),(1094,118758598484101),(1095,29140413874205),(1096,6174507059),(1097,633902377325937933076073472041),(1098,572010484829143110),(1099,13540387581146570522690),(1100,274854729019115366590001463342),(1101,4949482416688577983912224267509798),(1102,1148554810553598168),(1103,572013783833829438),(1104,38387195238940657437827113),(1105,2398315442904628437009),(1106,53332622712849),(1107,1319612968828518444),(1109,9002970490152766119957),(1110,15905800252),(1111,3837233538248413872133),(1112,32989040255012),(1113,55531511914578),(1114,55531847458898),(1115,572010484829167686),(1116,941305654608928785),(1117,2555846082366163945044986357727298),(1118,34088551882790),(1119,3837386693623106936873),(1120,9187541525778134745284),(1121,7248248891),(1122,3837377660034230853670),(1123,549489736436670497),(1124,571992890495377446),(1125,864795044384964763),(1126,69822679752751),(1127,69825498619964),(1128,752170961121763381),(1129,1148553160883421371),(1131,1026926273861558336),(1132,77380034150470326601253037),(1133,1153052362061512877),(1134,9445804950009255952588),(1135,1148553160883396798),(1136,35737685065760),(1137,9445804950007846592688),(1138,1153027619291414685),(1139,114905475416096),(1140,8523710556),(1141,1153058410315186357),(1142,572010484694786101),(1143,55531511914516),(1144,572008833883758630),(1145,9445804950009255690412),(1146,73753035317191151377416277),(1147,468429892288561160),(1148,314473646127153998484904353836),(1149,125350030385206),(1150,67076383940677),(1151,53881573171255),(1152,67076719550524),(1153,47834460299284),(1154,53332488224785),(1155,1157564758922084416),(1156,9371972879434899955794),(1157,4058752127206357917734),(1158,59379802611732),(1159,7248511027),(1160,486445941139210300),(1161,869298644079460514),(1162,851279847053607069),(1163,8560320698775009263749),(1164,6174695484),(1165,50583239688252),(1166,1148538865957093533),(1167,1098977826827509908),(1168,572024230267854903),(1169,69825297104947),(1170,5839167558),(1171,3691421734),(1172,47833453879334),(1173,972894631594852533),(1174,5839044659),(1175,572010485164728352),(1176,130300315705397),(1177,50581561843732),(1178,8117414164280441471109),(1179,6641575533349660557364),(1180,8449599696438547423365),(1181,9003002017000365522965),(1182,1144006670839177256),(1183,864776894657568821),(1184,636376442466221238246942605344),(1185,936828446616682629),(1186,136905708339413),(1187,47834460495901),(1188,990912327162503316),(1189,67626274054214),(1190,495453140528324678),(1191,46732801359901),(1192,13355376725),(1193,11207630898),(1194,11207630901),(1195,1121531562716496053),(1198,140750441922735),(1199,1148539964663128218),(1200,140750441922705),(1201,936845491261546632),(1202,46734747344916),(1203,136905574113505),(1204,8117414164280441471121),(1205,631419243840446821342454792354),(1206,633902377437019264621860896916),(1207,1148555359436939457),(1208,140750441849005),(1209,69824693108765),(1210,314470321470415540720478142508),(1211,468430992404308006),(1212,140754200355032),(1213,1098997068482363525),(1214,136904768757976),(1215,1153045214162190431),(1216,140750441906338),(1217,1153045214564909263),(1218,9445746397715938082973),(1219,9076870067985174544455),(1220,972894630654935133),(1221,136904701681880),(1222,136904701649112),(1223,103366241058973),(1224,16711999713),(1225,554003234286264358),(1226,55531042127901),(1227,722988418703555085364703068164),(1229,9224227824150620029085),(1230,12885778485),(1231,103366240837765),(1232,990895284665163924),(1233,3726535066004918345748),(1234,126458065109075),(1235,6912925778),(1236,9150400294014161690706),(1237,56631627538470),(1238,77681158625073231324913800),(1239,9445881518900173889726),(1240,140200686035106),(1241,1153061709118496990),(1242,124806717800596),(1243,9408911461862038323366),(1244,468418346275381265),(1245,140750440882237),(1246,7674638258917031870597),(1247,495453140528324646),(1248,1031423832416747653),(1249,1153052360450637933),(1250,495453140528439334),(1251,1013406682913538184),(1252,8117414159882394960005),(1253,544992186539229222),(1254,8117540287061851127940),(1255,9408947493955041632418),(1256,1153027619291496610),(1257,6912925781),(1258,9408970012502665863330),(1259,46734747541533),(1260,73752444949314401467441285),(1261,135804183289989),(1262,8523726910),(1263,85766269542454),(1264,77380661402821425928437922),(1265,1026919679208005684),(1266,4949452701289053749914950640992326),(1267,68916889132202542184505492),(1268,7248568412),(1269,486445941139406884),(1270,6678189784575616131140),(1271,2150190453584585897409895756611588),(1272,936845489248239625),(1273,106115489988671),(1274,495452590638030889),(1275,9408965480865357799581),(1276,4161200147),(1277,572010485097168925),(1279,5570543671),(1280,1026918033095172228),(1281,887303695062114436),(1282,3837386691973973729321),(1283,73752592536779443454517405),(1284,8117540287063797440645),(1285,981897982156210240),(1286,30239925542919),(1287,1144034165945630846),(1288,1153061705292939440),(1289,876604),(1290,38085074315869460290191404),(1291,125358017388685),(1292,66498890031626629103722644),(1293,68916889244808477129744541),(1294,876636),(1296,6174507067),(1297,6174498845),(1298,69827176046639),(1300,140200686092464),(1301,743151115872550920),(1302,32038895664264827462058000),(1303,3984965149810598518789),(1304,58830852235300),(1306,3837386676580274069545),(1307,3691388975),(1308,247725470584791078),(1309,50581897322528),(1310,8707908163813708046500),(1311,6174548027),(1312,57181383303245),(1313,4021845122763840700453),(1315,468430992672809039),(1316,9445881511203122577584),(1317,486445941273698372),(1318,468429892825489444),(1319,8523702366),(1320,69825297129531),(1321,633902378211913122856238858397),(1322,1153061707843354814),(1324,572024229395554336),(1325,69823350923296),(1326,468427692862652424),(1327,1613989),(1328,4501446957881608257557),(1329,468396903785209861),(1330,1026940575633997924),(1331,1148555359436914878),(1332,14966317118),(1333,7121289985947379441751),(1334,454893802491289620),(1335,572024229395554366),(1336,1144020420103487504),(1337,58830852235332),(1338,69826370846779),(1339,113811265822860),(1340,123315119551120691188899906),(1341,269902968788186869195566759980),(1342,269902968788186869195566759997),(1343,1837529677708247086),(1344,1153049061915754605),(1345,454899300049461268),(1346,14905446628855839596585),(1347,571992890025566240),(1348,119860593524822),(1349,55531511849020),(1350,12684615772),(1351,14905446623357811671084),(1352,35738087776288),(1353,9408947493957323702462),(1354,21103644601263457654040081686669410348),(1355,1153061708313116865),(1356,468429891281420293),(1357,468430992873914404),(1358,67076383973453),(1359,1153027620231151761),(1360,463926292258414633),(1361,73752887684684622807072900),(1362,113809185407112),(1363,69825297129527),(1364,1108012515215138985),(1365,1148544913940865043),(1366,53332622712861),(1367,1026940575633998021),(1368,1148554809681100897),(1369,633902378211985201893505482950),(1370,67076719386653),(1371,122408425186410819356295234),(1372,2152261491548486623366267599002500850776391724),(1373,292764215503298592),(1374,572024777003687974),(1375,53332622827552),(1376,34088820334630),(1377,69825498456093),(1378,53332622876704),(1379,77078245480477032680317118),(1380,1130537659036631188),(1381,869298644079370268),(1382,117110136283164),(1383,9445687834975312445456),(1384,35738288914461),(1385,7248511067),(1386,8412706195644597207197),(1387,8523726942),(1388,633902378211985201891961487505),(1389,1148545463630962895),(1390,8117490733720443977873),(1391,9445881521099733713071),(1392,114360954527884),(1393,7859128224801036189853),(1394,35737349496864),(1395,31435871794158843363450912),(1396,57181383442509),(1397,468430991464718404),(1398,3837386691975785865248),(1399,2990405),(1400,6778691661),(1401,70126183832651601798267016),(1402,463904850171019311),(1403,463906499438460975),(1404,56628540227591),(1405,468430992672694351),(1406,98414478770258),(1407,1765480330611507246),(1409,936845489248256133),(1410,292766964148076561),(1411,55531511914556),(1412,722988418740655753939327975428),(1413,140204444541154),(1414,67077457584181),(1415,7248289851),(1416,121501739794500),(1417,1148554810553540824),(1418,9187451443338951557268),(1419,122601385640006),(1420,73752887684667028473708692),(1421,1148544911525945506),(1422,140204444524769),(1423,118759403692165),(1424,140204444549336),(1425,1121531563521925336),(1426,3837386689776091324457),(1427,140754200338648),(1428,311994441502525245713119985710),(1429,15906349148),(1430,126455112474729),(1431,1049447026616762533),(1432,17114341552),(1435,8412674663849934520452),(1436,73752887527039391577047172),(1437,7674638263315883761800),(1438,9003002020299101733012),(1439,959370086871089300),(1440,9003056068993060610221),(1441,1153058410180968679),(1442,9003074085041173471396),(1443,4685936901221664571433),(1444,76772988115461812775460904),(1445,10219973647878851231810),(1446,83722024154955344087973954),(1447,17114800357),(1448,56631157776469),(1449,756696556351094920),(1450,1121527164602982497),(1451,1153058410180960485),(1452,77380440032891391016607912),(1453,9408965514402811355326),(1454,9187527981989809660036),(1455,6973648462321869226120),(1456,53332421566496),(1459,56628540227625),(1460,69824693149725),(1461,6510256195),(1462,118761551528117),(1464,67),(1465,1013430876733325493),(1466,1148541614937571473),(1467,1031427680908943508),(1468,788209658913456264),(1469,549493036112338997),(1470,1013431976714764495),(1471,9445881514501254799550),(1472,1153061707440578750),(1473,140754602696873),(1474,17114341545),(1475,1153061708313141438),(1476,140754602811582),(1477,1049457471775875220),(1478,292768064196575261),(1479,571992890830938160),(1480,9445854496202428293336),(1481,571992890830938144),(1482,9002984002601856114836),(1483,1044928033423761544),(1484,981897982156111924),(1485,1121499673456427156),(1486,136904768757953),(1487,1153058410180960472),(1488,8302007727800557535380),(1489,1153045214430691533),(1490,17114800359),(1491,572010484829003831),(1492,869298093988085922),(1493,30240126771220),(1494,9003042531802678108308),(1495,1044961568729890952),(1496,9445777906967457898660),(1497,292766964349378577),(1498,1153045214162190543),(1499,9445804952206936891567),(1501,9408852908469007302810),(1502,140754200232105),(1503,69823350890546),(1504,9187586568371612352681),(1505,35737685082148),(1506,7674768869354344947848),(1507,923334691171475592),(1508,1117020816129425449),(1509,436884902144081949),(1511,8523710524),(1513,1648386740299874343),(1514,140754200477909),(1515,117110136520868),(1516,136905708183745),(1518,98967322140813),(1519,544996034964373574),(1521,35738289086496),(1522,51682885427238),(1523,981901280825409620),(1524,9408654726442077364369),(1525,140200686092433),(1526,116558769856596),(1527,1031430430090764457),(1528,127005338443912),(1529,9408911461862038323398),(1530,8781695141208057823398),(1531,15053034108739421585474),(1532,1148545463832068262),(1533,2576128490155799620174094440783916),(1534,1044931332160127112),(1535,15089819494550180372486),(1536,53332018757692),(1537,20272877106370138091793196425368715270),(1538,67076383744045),(1539,468400752277233669),(1540,50581092057133),(1541,391858251249369095),(1542,69825498636373),(1543,549493036448129074),(1544,114905944981512),(1545,468430992672743462),(1546,140204444647649),(1547,1121513419298078901),(1548,14832099388),(1549,46733808115741),(1550,1013406682913554568),(1551,1098994319703179412),(1552,1148554810687914216),(1553,1148554810687914153),(1554,130306356584580),(1555,1121523864859746468),(1556,69826371133527),(1557,53331682918429),(1558,53332153114644),(1559,7181320242),(1560,118758598410373),(1561,815218059786289237),(1562,73753035317191154599231620),(1563,8781695141208057847974),(1564,9076843046387410591910),(1565,16711999701),(1566,53332018872340),(1567,140754200363221),(1568,9261364524271848161428),(1569,1153045214430691535),(1570,172881056431560996360063363657586268348422),(1571,3959857188),(1572,1153045214564909201),(1573,140750441807933),(1574,490949539357368328),(1575,463926291520102436),(1576,56628540252201),(1577,1010197459141419770584160944169),(1578,454892702778163205),(1579,55531511930965),(1580,114905944997896),(1581,463926292795285545),(1582,9187509969790390550692),(1583,3837386668333064380454),(1584,128106796458149),(1585,604185167070210948325298184340),(1586,495453140528414807),(1587,495453140528439383),(1588,9371702663459204046949),(1589,311992929976338370547801489474),(1590,3691298835),(1591,67076048461901),(1592,19949194611137382822494212),(1593,292763115857453076),(1594,14315123789751604518916),(1595,981897982155816976),(1596,123709353525384),(1597,869287647956467848),(1598,69825498415133),(1599,69825901371479),(1600,6509797393),(1601,1144000076923781217),(1602,77078245480481981489201327),(1603,1153045214564819101),(1604,67076383842349),(1605,69826371084375),(1606,69826370846775),(1607,2576128491667288936085707345477676),(1608,1013429776952729733),(1609,1022438075987951764),(1610,119311306784854),(1611,147019596890410258641206522568857549652012),(1612,252559716987521837668862312452),(1613,262463237744553761983627837444),(1615,136903760986196),(1616,1026913079789002789),(1617,1144013267573112852),(1618,136905774579814),(1619,1008926177124515936),(1620,262470492037476332790507159556),(1621,122105418783588137889505312),(1622,468427693399597124),(1623,572013781216305199),(1624,454892702778335252),(1625,123315119627687931564097602),(1626,1044931881915957381),(1627,1067474069576982676),(1628,71939646596761015184359593),(1629,468418346409598993),(1630,36573990994972750910038069),(1631,69824827506767),(1633,454896551270432813),(1634,119687567288493311217205314),(1635,1648378493358686257),(1636,46733271146525),(1637,2150158272886700103058918511525892),(1638,118761484550341),(1639,8117526774614708363397),(1640,9076870067985173766183),(1641,123709353427077),(1642,9076870067985174806567),(1643,74357719601440902301991080),(1644,468400752277356561),(1646,2576140873485902440565880637571116),(1647,73753182900152593737392292),(1649,4021858607171692167176),(1650,2150170653798582344836374688079878),(1651,103912372346909),(1652,454896551270432809),(1653,9076870067985174872230),(1654,468429893160738821),(1655,69825297096763),(1656,463904850171043881),(1657,3837386668332997222408),(1658,1148545463832322246),(1659,9445881521099197178046),(1660,33551602663459632861003820),(1661,3837386693624247787561),(1662,549493036447842323),(1663,35738289086512),(1664,17614096554156082120668585983862038572),(1665,140203236565190),(1666,7248502869),(1667,262474119626695511910847709250),(1668,572010485164728400),(1669,262473515126851682402793218114),(1670,50583374045252),(1671,5050924173756326852867019085807812),(1672,53332622925904),(1673,815218059786330197),(1674,5839167495),(1675,572024229798355023),(1676,69825901322327),(1677,1643872141999194156),(1678,144297005627753958997277645950011090026500),(1679,20272877118753166036968185995280793650),(1680,3837377666631099293704),(1681,105007722962976),(1683,4464575992130506661895),(1684,15089936610131060293671),(1685,67077457748045),(1686,17613609726801645310645872814238875652),(1687,7248535643),(1688,7248240693),(1689,108307734503444),(1690,14905541226988472623148),(1691,89618654216292),(1692,61027056541743),(1694,8117540287059636330629),(1695,69823350890549),(1696,14610298739071461736514),(1697,11207688247),(1698,382836208453361669),(1699,50582702825532),(1700,262470492369558261266127536146),(1701,238715522013962260),(1703,1153061709118496958),(1705,1031430429688086685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x302411e84c30d65 0x61411086af050e 0xf5c1f683ef010a 0x8ac056847d00f6) (w 0xfbc1f6801b16e2 0x1ee0c08a3f07ae 0x1ec1b9834f0d6d 0x60418683ed0456)) (q (w 0x138c0a5407b87ae 0x8ae14687088303 0x272a186c6670bfd 0x9321a7c2cd17a6) (w 0x321223ec10101fa 0x186225fc5cf05aa 0x10fc03d468b8aa2 0x1ec20d88ba8d1b))) (q (q (w 0x1ee1b2868d16e2 0x107a1b2c27b05c9 0x1b6a20fc5c70246 0x18c037468d812a) (w 0x804106819a8d6f 0x1afe33081168d73 0x282a0c0c1810b39 0x32367c48b091a)) (q (w 0x1ec40c46e58016 0xc2c17f88fa80f7 0x1e4621888b28f17 0x52a3ffc2831985) (w 0x31b44fc88618392 0x354c6858afc9153 0x10c43848ad5103e 0x352432183ed0112)))) (q (q (q (w 0x1fc20589a71152 0xf5c3a381ed08ee 0x29e433985e318de 0x2064056874b00f6) (w 0x1ec0568c0d0ea6 0x190c4d388a8903f 0xd4c338874703da 0x20643a584770cf6)) (q (w 0xfc41f78371062a 0x1d243a28cbf103e 0x19c603d80ad07ae 0x35c29cc0b10a71) (w 0x7f431889d0903f 0x22b245dc29b0546 0x85402f48ad84ee 0x207c06982ef070e))) (q (q (w 0x60202fc5390592 0x95c12c8607057e 0x48411686d48303 0x8b438b4215848e) (w 0x85413b82a112e6 0x2b2a10ac07b08e6 0x85407e824719ce 0xe1e03f821580f6)) (q (w 0x85404b809b0019 0x85633883871206 0x2c42a8811509ed 0x1e7406b860d0a42) (w 0x12bc258870f17f6 0x1324218844d0a8a 0x1e6c46b88b30996 0x20dc5bb81050236))))) (q (q (q (q (w 0xe1e2f18b71048e 0x1244d38bf10f39 0x9dc4b988650d86 0x11e423b83d7070e) (w 0x1ec3bd85e318de 0x25c481870e870f 0x19c410a838700fe 0x1c2c49a881e842b)) (q (w 0x342c4598431089a 0x3c32182290b3a 0x1c9c5b8840b0db6 0xe1e1eb876103da) (w 0x9dc4b988bb0e15 0x178c53c8c6f070e 0x1d8c393847716e2 0x1ec23986710eda))) (q (q (w 0x8241644387842a 0x274229cc2f105ee 0x1a34385467190a6 0x8541c3807f1206) (w 0x7340a542159032 0x1d1c15c8c8d04b6 0xf5c20589a70666 0x2b43a58a790ce6)) (q (w 0x19cc53f438780f6 0x13940e680370296 0xf5c2058c8d04b6 0x2b403d82b908f2) (w 0x1a3618a8cca8297 0xe1e40c83870429 0x322447483130a8d 0x31bc33d86d107d6)))) (q (q (q (w 0x2fc448a481f8bc6 0x1e1c3638049102a 0x11344d3872b0e1a 0xe1c1eb881f07da) (w 0x8545b8847908ee 0x1e2c1f8481f80f6 0xe1e1c383d7103e 0x1fc04b89030e19)) (q (w 0xe1e10a814b070e 0x347a3c5c1d10aad 0xbf41eb85e3086e 0x1d841c38818903f) (w 0xe1c0a58818870f 0x1124672414b842a 0x52c1eb81ed07e2 0xf5c1f6807b08ee))) (q (q (w 0xe1e0d3823c842b 0x214e3068cc705c5 0x45a432c3c50951 0xa1c12185fd034e) (w 0x235651282e29177 0x207a0a2c4bb0289 0xc4c17d8d49044a 0x207e10b88e48977)) (q (w 0x22ec3bd88d78c62 0x1cac05683150626 0x19ac2f184730f06 0x275c38682fb14f2) (w 0xfac1eb814b00f6 0x5142ce466b842a 0x23a4602823704fe 0x31bc33588831066)))))) (q (q (q (q (q (w 0x11dc0a583d70bc6 0x1ec10a82fb08f2 0x35020a2c0ad0e8e 0xfb4042808d0c76) (w 0x51440c421587e2 0x85421b84ba828b 0xf5c65f85e318de 0x32f4661421580f6)) (q (w 0x19045fb859d0d46 0x19cc0e48607057a 0x60412c82570cda 0x2dc411083d70662) (w 0x614056840b08f2 0x1ec0a5814507ae 0x61410a883a8303 0x5145b8814b07ae))) (q (q (w 0x11e434641818302 0x6141f6807b08ee 0x6041f7808516e2 0x8560a5814507ae) (w 0xfbc10a8c451075 0x614110818107da 0x52c03d8b7107ae 0x107c3fa407b828a)) (q (w 0x14cc63287fd0626 0x2b403d87590a6a 0x1fc5d641458616 0x52e53983f10fea) (w 0x29cc0a585c70fe9 0x14dc2ce821f028a 0xf5c05687590a6a 0x1e22056c07b0ee6)))) (q (q (q (w 0xf5c29b859d0442 0x1ee03d80ad0a6a 0x13ea056cb690e41 0x52e29181459872) (w 0x7440c0c1a9052d 0xbee4818720842b 0x32d225dc05b01a5 0x2d0a303c52b0402)) (q (w 0x269c400466b8a46 0x24541008175029e 0x1f0c09088150092 0xe7c02f468d8e82) (w 0x13da02fc2a1102a 0x11543b3439f8abe 0x20563a0822c8e57 0x1a3603d83d70d19))) (q (q (w 0x20ce0cd863713ed 0x315a45dc0ef1209 0x1ec3908903889a 0xa34301468d8d1a) (w 0x24d60318912920b 0x13f24acc4870ecd 0x245426983810402 0x25c12389b505fe)) (q (w 0xbfe29381230b8e 0xf9c17f89a90ef9 0x1fe416c874107ae 0xdbc1a142ff80f6) (w 0xbfe34682fe92b7 0x303440687411361 0xbfc3d188150fde 0x149c0bf42ff80f6))))) (q (q (q (q (w 0x20565df87a28d1b 0x25f620a852b12f9 0x10fc4f6499985fe 0x27b62958bfc9353) (w 0x10fc36a89f78092 0x91c48a82770bfe 0x178c04b85c308fa 0x287e235880e93fb)) (q (w 0x27f40908c0d0da9 0x308a4fec2ff1332 0x170c3f88a278b96 0x27f445ac3d7116a) (w 0x14e24fec99905fe 0x17fc3cc82770c5a 0x1cdc38b844d16d2 0x28ce17f85e3181a))) (q (q (w 0xbfa522cc230d89 0x26644fe8a33116a 0x1242be85d6916b 0x26d412686d50b5e) (w 0x170c3f385290246 0x29124cccc0d012e 0x93448a85af13ee 0x170c04b847d048e)) (q (w 0x1fec2e18a2693ef 0x25f44cc89f70246 0xaaa4ccc8b505fe 0x8bc0dd85d70c5a) (w 0x26d412684d30b5e 0x48c29485c316ee 0x303461187fa93ef 0x27dc2d7897d0fce)))) (q (q (q (w 0x134a4fbc5c3049a 0x16ac61a49fd984a 0xf9c360852909e6 0x259438b4a338b86) (w 0x291661e896587ae 0x27dc03f809b1466 0xbfc45a899907ae 0x48c09086c085ff)) (q (w 0x91a17fc8b505fe 0x2f0245ac097122a 0xb461249998b9a 0x934016c4d709a6) (w 0x66a4fbc5ab0b5e 0x92c123822f0236 0x25f43b64a33922a 0x1dbc0b5807b0eee))) (q (q (w 0x6cc17b4a5785fe 0x1de253cc9d114e7 0x25f43b68c0d169e 0x1ec17f877714ae) (w 0x295e02d803085ff 0x23aa2b4c5690c39 0x29fe294812313ee 0x29fa395c45d0e55)) (q (w 0x12d45854a7f8b86 0x66c08a839e9597 0x2c0669f878c95fb 0x2a9a599c625101a) (w 0x1ec5994b3588f2 0xaec46a4b3385fe 0x2d8e2a884f891ab 0x1b02599c62b1665))))))) (q (q (q (q (q (q (w 0x32a25b2c63b001e 0x744364b6f8666 0x167c2d584d690db 0x2ee61898c00975b) (w 0x300411e84c30d5d 0x2efe110843f050e 0xbfc1438bb90ff1 0x2f0603d8b330fde)) (q (w 0xcac67a83311001 0x2f0429383d70816 0x2ccc16c807b0c66 0x2f3669f87f09783) (w 0x2ee43fd4bd18f06 0x1e3a5e9c287181a 0xa1c46787fb177e 0x2ccc17f861f17a2))) (q (q (w 0x12f42fe4bbf9782 0x8842f1859d047a 0xf5c3c187e70fe2 0x187c3f84bd1850e) (w 0x2f861598d0097b7 0x1e0c17f8d3f17b5 0x54a599cbc11666 0x5ec4f6857916aa)) (q (w 0x1b14024812502fe 0x7540a945798a52 0x2efc30f857893db 0x2ccc14388cf1782) (w 0x23b43c7457985fe 0x1fbc31887a2919f 0x18b43cc4b3380f6 0x2cce2bc8b330c56)))) (q (q (q (w 0x2efe224843710bd 0x28525e0c27713e5 0x2fc612c8bdb8392 0x1e8c60686271019) (w 0x2fde599807b0af2 0x1e925fecd1b0a8d 0x2ccc2bc8c23981a 0x2fdc3168bf70c3e)) (q (w 0x1ec58082fe8af3 0x2b6c2d887ec9603 0x173c29089b30ab6 0x1ec25b89d31002) (w 0x5fc10688429667 0x1fe42938125175e 0x12243e180491666 0x1fbc2bc807b0e82))) (q (q (w 0x1ec3d18b01101a 0x2cce1e287669603 0x2004195851d19e9 0x2ee43fc89a70816) (w 0x1ec1eb8c0d101a 0x1e8c58082ff050e 0x23943904b0180f6 0x1d043c68221129e)) (q (w 0x15e417f807b042e 0x2fde4be8b019602 0x352612c489094d 0x274c3f44c358166) (w 0x30f61438bb89873 0x321661c8c4585fe 0x12dc17f8ba517a1 0x2f465808c85188a))))) (q (q (q (q (w 0x16fc2eb85cb1799 0x2f363f387830a52 0x172c29485bf0bad 0x200a467c8cf0f0a) (w 0x32161eb8c45934e 0x269c3f94c89974e 0xf5c5808c89169e 0x2c045e88bcd119e)) (q (w 0x2f4a467c2ff0af2 0x233c33585bf174a 0x15e45808bd1179a 0x1e62335cbf705fe) (w 0x233e3358bf702d6 0x16fc2eb85cb1845 0x1ec46788470f36 0x1e64580857902aa))) (q (q (w 0x1fa2335cbf70cd6 0x11341f9484792fa 0x233e2918b9c87e7 0xa6c5e6c1e311e5) (w 0x2f4617a82f70546 0x2f4e39b808b0e2e 0x2f4c5e883f30e2d 0xf5c39b84b7042e)) (q (w 0x211c29188cf0626 0x19ac2bc82ff13a6 0xa6c17b43f39602 0xfce0b583f2908f) (w 0x2f32467c66f1989 0x3fc0bb4bcd8312 0xa4450a4bd181fa 0x52e2e6814a97a7)))) (q (q (q (w 0x303a5fbc9d70e2d 0x2f444724c0f8442 0xf5c4be8bf71847 0x1fea644c52b042e) (w 0x308a646c2171096 0x32345a78273042e 0x14ac1f982ff07ae 0x30342bc8b010cd6)) (q (w 0x19ac2bc82ff1912 0x14a42ee42739602 0x15e62d18b0a87e7 0x2d8a0a3c1471935) (w 0x7fc0cd466b8656 0x229c08b420b8416 0xacc15b8c9a914f 0xd0615983409603))) (q (q (w 0x12aa5b1c3c10691 0x42c07a4c23882a 0xe9c1d184a881eb 0x26e61e089b89913) (w 0x323628f85250fe5 0x326e258810d098d 0x1dba4e7c575139d 0xea40ef4c9d98ae)) (q (w 0x31a663487fa8753 0x33ea654c56709ed 0x142403d4cb58a1a 0x33065bd8772997b) (w 0x173c0cd81151951 0x330e287807a9953 0x1ea665c5090f39 0x15745074cdb8a2a)))))) (q (q (q (q (q (w 0x81c4b14ce18ab6 0x326e2838c9a92c7 0x90a672c2b919e1 0x4d43354ce78116) (w 0x8941118d1c8cd7 0xb4c3004cf58b32 0x1806289884c85a7 0x2d125bcc06316f1)) (q (w 0xee424e4b458a32 0x340624585f299f7 0x12b2685c67b1a69 0x41c11e4d1b882a) (w 0xf9621683e49a3b 0x33aa216c03d02c5 0x280a0f2c06903ca 0x2645f64a038052))) (q (q (w 0x2e462df8b9097db 0x257a283c507117d 0x2dc463848bf891a 0x2d662e08b5892bf) (w 0x20ca638c50b19e5 0x11f45194833922a 0x28ce07e8a7888fb 0x25b253cc51102bd)) (q (w 0x16bc32f496d8c52 0x27de2cf89f68cbf 0x317a0eec1dd03c9 0xb4452941e58286) (w 0x22a600288a894a7 0x53253ac2bd14e9 0x293c47c414d8666 0x317e2828c6691f3)))) (q (q (q (w 0x197a633c2931991 0x189c529465f8202 0x53617e814c94a7 0x58a17ecb4f0ea9) (w 0x13d2664c03903ee 0xc9426a4ceb8746 0x256624189589a3f 0x15a2692c2d30c31)) (q (w 0x21122b4c48d05aa 0x22c38d4d3b83b6 0x10ae21580d49a93 0x353624284811731) (w 0x35463a9850b0fd1 0x354e28a850f0ea9 0x35563af850b1005 0x2254478866b0c21))) (q (q (w 0x1ef403d461188e6 0x1ae446c8ca891e3 0x32a628487f28d73 0x1dc226fc4df080d) (w 0x14243c34d578a12 0x356e04b847c9ab3 0x26da654c50f1951 0x3fc08187430ab6)) (q (w 0x157c19e8cb8936f 0x143c39c41938326 0x90c08987309973 0xf1c2524a839506) (w 0xae01583fa9abb 0x357e02880a301b5 0x337a0ebc1d70335 0x49448b4cdf896a))))) (q (q (q (q (w 0xa2433e4d61896a 0x17a4211427984f2 0x19f2144c47707ba 0x218a2f4c27d051e) (w 0x218e0898c55062e 0x8fa6b1c379064d 0x19ac4244d658446 0x11cc40e86108cd7)) (q (w 0x96401b840c8c23 0x5960fb8164806f 0xc8c18f83670605 0x2abc1838400903b) (w 0x324a424c3670016 0xc3c5b74aaf8616 0x3da5b7c34b0692 0x2dc4110810d020e))) (q (q (w 0x324e1ee840881ef 0x2dc431a864d0121 0x359c00c823c9acf 0x35ae1ef84089ad3) (w 0x4dc45e4d6d9ace 0xebc2524d6f857e 0xc8c64888491286 0xf8c1fd83210052)) (q (w 0x19fa1d7c41107fa 0x27e46b58c530392 0x29b407a83df18da 0x215443e81a50442) (w 0x90a0d2c221141a 0x210608687111082 0x136a424cceb0b11 0x17a62f48081010e)))) (q (q (q (w 0x17724a1c22119d1 0x21c62a4b5996b2 0x1a2e345894c98a7 0x13fa41ec0631079) (w 0x315607f810304d6 0x2c92648c597080d 0xf0465d4ceb8a1a 0x35c629582a89977)) (q (w 0x269a27dc95309f5 0x35ce09f82590b36 0x26ca5acc41316b1 0x144c6764d758902) (w 0x35de1ee880e99db 0x25326bcc2d11711 0xd9c18347298e52 0x2ed61e28bb49af7))) (q (q (w 0x6c542880b09b5 0x90c2cd8223044a 0x4345188ce90e22 0x154462f4d7d8a22) (w 0x36061dd86769aff 0x127a6c1c2791955 0x360a222c3bb088a 0x10c0b24abb9576)) (q (w 0x360e032801e82cb 0x217a6c2c2b11795 0x81c0cd4d878776 0x7e033801e9b13) (w 0x102a033c09f0801 0x1e2c3054d8b87be 0x363628a87488f17 0x10d623684350935)))))))) (q (q (q (q (q (q (q (w 0x31606280c310f9 0x21f2431c08710c5 0x317c3fe4d699ad2 0x73457f4d8f8a66) (w 0x317c4d58aff8cee 0x5418e4d8f9b1e 0x19026c8c3490686 0x1a6c6624d938566)) (q (w 0x362c6b34d959b22 0x18e26cbc3310a7e 0x1143238d999b16 0x13ee19584fa8c8f) (w 0xd0c1a480150c8d 0x191e5b883310a7e 0x35a26cdc5b109fd 0x29402f4d698442))) (q (q (w 0x1d0c3d287230ef2 0x3676287879a80bf 0x367e3ce85030f35 0x24726d0c5091005) (w 0x27fc4d3491d87c6 0xd0457c84da9b47 0x369e2c88c649b4b 0x13626d4c987068d)) (q (w 0x219c4e04dab8646 0x4b46d548678646 0x36b615c889e9b57 0x1a060fc863f0d01) (w 0x36be1e080eb0939 0x36c63af82b90e8d 0x36ce2f582bd0c1d 0x11826d6c4731b59)))) (q (q (q (w 0x43451844298852 0x147c44e4a318fea 0x29c4e045798af2 0x9be077826e9383) (w 0x142c2744db584ee 0x2f7a6dbc5350a66 0x34b25efc5350a66 0x10ec6b34d2d826e)) (q (w 0x2dc431d86a71a82 0x35762438d5c9b73 0x32421bbc377009d 0x2c82648cafb0722) (w 0x50c4e24dbb8a56 0x16a42d7899a938b 0x36fe14c82109b7b 0x37064b8898113a2))) (q (q (w 0x292a18ac31507e1 0x228a1f8c3130a0a 0x14443ed48a381d2 0x2e626e1c7510fc6) (w 0xa5450a4dc58796 0x115c48e4dc7851a 0x2b960f88ae4923b 0x3726145827b191d)) (q (w 0x173425a851b09e9 0x34761488d1c9b97 0x169e2d385bb1729 0x373609689b5122d) (w 0x91c26c84311655 0x4b41918867136a 0x9a415548678b92 0x10cc1a94b2b819e))))) (q (q (q (q (w 0x56c62c84a49b9f 0x31662ff82e30862 0x11e413280bd08a1 0x205c6478ba708ee) (w 0x1ec3cb4dd180f6 0xa34428824a9ba7 0x30a26eac23304ee 0x37661188dd78aa2)) (q (w 0x13526edcae910bd 0x8fc08285951262 0x1622498c2870486 0x18ac5cf4ddd8a9e) (w 0x377e2958bd0973f 0x9226f0c21717a1 0x3f4080818b0b86 0x14a439c4249832e))) (q (q (w 0x379629287389bc7 0x1c944be8dad0e6d 0x1d0c1ce82b919e2 0x92436d87350d86) (w 0x1c443444de78012 0x1ccc282831304e6 0x2436d828717aa 0x22c26f4c61f0b96)) (q (w 0x37a46f34deb850e 0x2412487350d86 0x173428f81449bcf 0x40c07f8de70e76) (w 0x25141924de78e82 0x135c26983810012 0x40c2df80fd0a4a 0x172c5e787428703)))) (q (q (q (w 0x134c2a082870702 0x379c39c85bf0a4a 0x1b6c361810301fa 0x92600487410492) (w 0x51608180ff0289 0x2dc208845b0949 0x13e41af83ab01ce 0x11ac39b8bf5186e)) (q (w 0x277440b86110aa2 0x2de0cb810301fe 0x1ec1928bad1971 0x2dc5fa873306aa) (w 0xb5c15c89dd0aa2 0x5142e787430d8e 0x40c07f80fd0e6a 0x1cec36181970322))) (q (q (w 0x221444140b78012 0x24ac218845b028b 0x16b428c832707f2 0xd5400486c30b3e) (w 0xa3400641918822 0x1294218845b1106 0x10440c884ff0746 0x205c23584730e6e)) (q (w 0x1ec3d4810301fe 0x64600486c30a02 0x1c9c42885c9049d 0x40413b8287051a) (w 0x65e00487a901fa 0x70c42f8ae91a6d 0xb8c0d186c704aa 0x16442f2861d0562)))))) (q (q (q (q (q (w 0x17fc30185950bc2 0x173c39e872f147e 0xb5e39d80090d8a 0xe061ee841b080d) (w 0x1c921b6c37106d9 0x1cbc33d8a850a42 0x17244f243f98e7a 0x124c24b872710a2)) (q (w 0x1a2439b8d7d01da 0x34dc290858b0c4a 0x7a41fc88c30a82 0x65c3d482e305ca) (w 0x1cbc1b6843100f6 0x173c27f832b0702 0x3fc081873b0d8a 0x1b1a24bc0090a02))) (q (q (w 0x31aa308c0090566 0x1cf4397840d0926 0x18441fc82e9071a 0xb5c1c0836d092e) (w 0x13fc19583a70746 0x40c07f86c50b9e 0x1ec00481970e76 0x1b1a16bc38d0a02)) (q (w 0xb5c0c884978572 0x2436180b70e76 0xfe41138dd08323 0xb9446681a306ea) (w 0x2e3c2fe847908ee 0x178c441884f0572 0x13fc2e787430d8e 0x1ec0cb8191067a)))) (q (q (q (w 0x1cbc08180ff0e6a 0x2439d86c30e7a 0x114205bc0b70a02 0x177c23d419186ea) (w 0x1d0c24b89dc85af 0x1b0c05b85510ab6 0x180a05bc73b0012 0x2f5a1fcc3fb0862)) (q (w 0x28f223dc0fd0202 0x7e224bc10301fa 0xb8c20880e918b2 0xd94342873708a2) (w 0x19ec23584730c12 0x15542a98a9512ea 0x1b0462f89ab0a8a 0xe041ba8541092e))) (q (q (w 0x1cbc2f188830bfa 0x1ea40cb83310e7a 0xd96004850900f6 0xe40ad81790e49) (w 0x7a42c483b50692 0x209a0adc0ff01fa 0x19fc36f8559148e 0x15140ad82e30c22)) (q (w 0x65c198873d0a82 0x1544258836500f6 0x142462f89ab039a 0x17f42c989a682b7) (w 0x142403d819702b6 0x319457f84ea82b7 0x16442f2836d15f6 0xc2c2fe86030686))))) (q (q (q (q (w 0x171424b84d70a82 0x3f41b2815b0e72 0xcc439e872f0206 0x142403d81970f52) (w 0xe6c594415b8012 0x31942758407039a 0x164c2f185e506da 0x1cbc2fe86030b22)) (q (w 0xd9628483310e7a 0x149c344813f0d8d 0x1b0c05b873902b6 0x12922efc0090492) (w 0x1ab2308c7370822 0x101c02183810922 0x16442cb86890bfe 0x32442ef84eb0a4e))) (q (q (w 0xc2c1a1834706de 0x17141b2854109b2 0x1cbc08180fd0e72 0x1ea40cb83310e7a) (w 0x2dc0ad850900f6 0x40e00486c30492 0x17fc21884910c21 0xed403d87a9032e)) (q (w 0xd9623580090a12 0x13742f185e51b1d 0x151454a8d8e8bbf 0x17fc2fe83650702) (w 0x1cf43978c910bbe 0x1ec0cb833109ba 0x26ac0e684b115d2 0x19f21b2c50918be)))) (q (q (q (w 0x130c08884db1186 0x546cb88b10102 0x11ec36d8a830686 0xcc41b283490066) (w 0x1ec0cb873d0f52 0x317c4d581cd0e5e 0x1b0c05b85090206 0x19b20cbc2490012)) (q (w 0xcc0cb81491b32 0xd941a48343002a 0x26ac29681cd02aa 0x56c08184b718be) (w 0x1b0c39783310a12 0x2dc26e85d10012 0x130c1fc40158492 0x2bec57540b78616))) (q (q (w 0x5265ca83268207 0x30ca0adc0090f59 0x540ad4197889a 0x9262a982d6802b) (w 0x1f821b2c39510bd 0xf6c1f743f9810a 0x14241a4452d810a 0x1a1610b8dde8c23)) (q (w 0xf7c3048bd31805 0x269c4a6840d0b26 0x96429f81430662 0xb6439e872f04ae) (w 0x140400a815b0442 0x4fc6f0872482b7 0x30fa397c01504b2 0x56c397473d8c5a))))))) (q (q (q (q (q (q (w 0x2d3c39c415b8442 0x303462b86c50e5f 0x2ef23f0c009087e 0x3f463d4a3d8c5a) (w 0x56c3634a8381fe 0x32f43d6415b8012 0x56c3938bd70e66 0x2bae004810101fa)) (q (w 0x2e7439a8c571bc9 0x2f5c3998707089a 0x1d042e180fd0202 0x540ad872715d6) (w 0x1ccc3f087348e0f 0x404575874117ae 0x1cdc07e815b0e4e 0x2a84397415b8e0e))) (q (q (w 0x1c92383c39d02b6 0x1a1600a87070d0a 0x1b84158862712c1 0x2a0c344804319e2) (w 0x1a143e186110072 0x56c19783b70012 0x1cd2308c015073a 0x315c3604685997a)) (q (w 0x1a143a08735169e 0x2f5c399843f0012 0x40407e86110e4e 0x139c2c88d168c23) (w 0x1d0c2a9832f0a12 0x3782273c15b0c22 0xb3439287390a52 0x85c62e4685846a)))) (q (q (q (w 0x141428687390e4a 0xe72383c0ff01fa 0x139c3a087070d0a 0xcbc30887430aa6) (w 0x1c92273c15b002a 0x140411a82cd1bc6 0x154c1978015173a 0x18460ad84e70e6e)) (q (w 0x1b04550897d0e49 0x2430886c5163a 0x139c39b839d02b6 0x1846244868a873b) (w 0x1cdc314873505a2 0x1424197801509ce 0x56c004839d0f86 0x1eb423c8ad6873b))) (q (q (w 0x241ce87430aa6 0x2b34127415b82b6 0x10cc569439d8e4e 0x1a1622d83fa89cf) (w 0xe72345c37b094d 0x40413b8287051a 0x114c253410181fa 0x1c1e644833c873b)) (q (w 0xd9e22c845306cd 0x186417a89d505e1 0x1ce603f89888e5f 0x110c219847110bd) (w 0x111c56684008fc3 0x343a4c4c5c90862 0x101a4eac5c10826 0xfea541c3dd1a5e))))) (q (q (q (q (w 0x329c372841117da 0x1b9621884330876 0x19a342c4110d09 0x1ae45f940678b92) (w 0x14842d885ed0bde 0x1ae631289b30ab6 0x2cf2566c5930815 0xd041734ad38b92)) (q (w 0x2bee04d87ac95d7 0x1eb257fc09f167d 0x1243d64b1d808e 0x104422d8c249653) (w 0x6545734b3d8c4a 0x318458a4ae78962 0x2cfe2e18247172a 0x283a448c89119d1))) (q (q (w 0x304a1e6c3c7079a 0x31124f7cd5513de 0x111c14985ff0b26 0x17142a08b44977b) (w 0x2f4c4f7880297a7 0x20243af810d0ff6 0x4142ff85910f8a 0x1a9a4f7c603034e)) (q (w 0x1e3c605863b195a 0x202426084c30a86 0x171466f44c18f8a 0x27bc5de84c10ff6) (w 0x4142a080870102 0x328c2ca85930bca 0x17fc3eb830d0c06 0x111c63382931446)))) (q (q (q (w 0xacc3f044c18466 0xb9424f849d038a 0x233c6b547e185d2 0x2cfc2ed48cf9152) (w 0x170457f88370b76 0x30ec62248378826 0xbc1ff83d50fca 0x91420985c11672)) (q (w 0x4b43624245906e 0x52460b4245848a 0x104c2ed85ad0293 0x17040a448378b82) (w 0x14ac41b41498826 0x217412281230242 0x126a122c7790fae 0x178455a4837998a))) (q (q (w 0x2cfe63183fe93df 0xc32122c2451019 0xbc0154bbd850e 0x2f4e55287048057) (w 0x29ca1d0c62d0741 0x2cfc04e812f035a 0x17045ea8c3f0b5a 0x29ce31684130466)) (q (w 0x2ef25ecc5ad17b1 0x104c082802b0862 0x29ce53986c50f4a 0x2ef604e80230155) (w 0x1b12539ca731019 0x8c3624bbd977a 0xffc01786c497eb 0x305e0fa83409827)))))) (q (q (q (q (q (w 0x16b4609809d0d89 0x14ac20985c1128a 0x30962958c3e9827 0x29ce5398c131019) (w 0x912609c4710819 0x22c2122c7d714e6 0x10c41864a73820a 0x311620881050056)) (q (w 0x316622f84570015 0x2e8a62ec3790b15 0x68c1744ba388b2 0xa444584c618352) (w 0x9645ed810500be 0xb6c24d405f84ae 0x2f6e13f8d2c85b7 0xb1a36cc6d90ab1))) (q (q (w 0x7141634c638392 0x2ef62088bbc858f 0x4843624c7b8fe2 0x1e3c0828deb0ef2) (w 0x1fc121885c9913 0xe4442f4ca3820a 0x111421a8aad147e 0x101a21ac447093e)) (q (w 0xdbc1e1838f0722 0xd2430d89f08787 0x217c2a3832d096e 0x1ca4f8c67f0da6) (w 0xd2c09681290072 0xda457483730ff6 0x2a1435883c313e2 0x180c2c885e50ef2)))) (q (q (q (w 0x17fc1868919147e 0x145408287c51012 0x1c140f881eb03d2 0x280a039c75f03ee) (w 0x37ac3bc43c3836a 0x5841a389cd029a 0xc2c1e180770072 0x113c21d802b07f6)) (q (w 0x10441e880730862 0x1c1465184350fe2 0x7a40fb81eb03e2 0x32243af851505d2) (w 0x20243a180b9051a 0x1f5c3f281050f8a 0x194c0484073848a 0xb940d082c68787))) (q (q (w 0x37ac17485950446 0x1de43fd82871786 0x4144048121024a 0x1adc38241a18d8a) (w 0xba4137819b03d2 0x36c13482770366 0x1c12163c74301aa 0x1a442f80710d26)) (q (w 0x1a63e288090382 0x1de43fd82871121 0x1de2095c1270256 0x34c13b829d061a) (w 0x1a4095819b0162 0x283c2368471076a 0x126c51d8a3f093e 0xb1c218845f08ae))))) (q (q (q (q (w 0x1a601381050e86 0x1fc4208845b0055 0x6843af86c500d2 0x1cc391809917ea) (w 0x1c12034c7d70fca 0x1fc4137819b16f2 0x104413482770366 0x1d0c01580d501b6)) (q (w 0x1ce01380230132 0x1fc450780ef17a5 0x1cc22d845f08ae 0x1b143af8023004e) (w 0x182039c0690fae 0x1d403881ad004e 0x114c50783cd00ca 0xac362406188b2))) (q (q (w 0x1fc42088bf500c2 0x1c8c07480ed0e0a 0x1a43eb807300c3 0x35446580da80e3) (w 0x9c090811d00e7 0x18404c82d90d8a 0x1c140138aa48257 0x1fc450780ef0d8a)) (q (w 0x4ac22d845f08ae 0x3bc63d406180c2 0x1c4030804b0e0a 0x1f5a030c7d700d2) (w 0x2fc412b4069977a 0x88402f88b080e3 0x130408288090f1e 0x1fc43f281cf0ef2)))) (q (q (q (w 0x9143eb80690f4a 0x1304391405f80c2 0x1f5c3f2885d0132 0x34740384069848a) (w 0x20243c782211162 0x17c3af8061020a 0x1bc49a8ba88257 0x1d0c640870514e2)) (q (w 0xbbc0c682108343 0xb240d087230542 0x8c013812710ce 0x1b142e487f10e86) (w 0x1843d2812b0ef2 0x1fc403487d700be 0xf34101801e80d3 0x1164229804d141e))) (q (q (w 0x244c1508023139a 0x21745b68c790366 0x104402f87430ef2 0x1843d280690fae) (w 0x1c8c1498c44803f 0x1044362802b08b6 0x7e3eb8069003e 0x12b202fc36b0639)) (q (w 0xa345d940618c62 0x4ae3158b2680d3 0x1c8a0d0c21702ed 0x115c1fe41ad8132) (w 0x91619186b48407 0x372a134c0990d09 0xb1e25a8ca509de 0xc0a1b5c28d1725))))))))) (q (q (q (q (q (q (q (q (w 0xf3613480ab004a 0x17fa21ac6251491 0xf742f284230176 0x111c66286a70936) (w 0x1306199840c8847 0x9dc1468beb0ec5 0x180c0d5804e89df 0x192c05784ef0192)) (q (w 0x12541a987790cae 0x18ec260846d08e6 0x111c5118c810dda 0x1d943b983b70846) (w 0x195c05780ca809f 0x13241a98019002e 0x1dc200bc317195a 0x1d8c2ef86271366))) (q (q (w 0x1264076846b08e2 0x17842238765093e 0x1d9400b804e815f 0x1e406440178ee6) (w 0x12543d8404f819a 0x5c0018377009e 0xedc21183530c96 0x17942a18545015e)) (q (w 0x288c2ff86030b22 0x278c4418c810ef2 0x111c3b787730eca 0xe941bd8b988007) (w 0xc7c5d04017884a 0xf142298b98809f 0x2e8c4168c23094e 0x20b203cc62b082a)))) (q (q (q (w 0x2be25384ad0796 0x4ac3b78c570ed5 0x2bc21880790ed2 0x1d8a03cc62b082a) (w 0x2be20985c110de 0x2e62064c0790ed9 0xf419d40cb8792 0x6ae1e28dc4819b)) (q (w 0x8c219dc04318e1 0x173428f85d70b46 0xe9616882f086ef 0x188c2e582cf15bd) (w 0x188c1d242cf8b42 0x1ddc39382cf0536 0x1c9c4e788e4859f 0x175c3bb86230b96))) (q (q (w 0xb3c3bb85cb0c46 0x172c4d78230859f 0x9c61f28270874b 0x32721f2c2271a59) (w 0x1ddc2268423969e 0x1dac3b482cf0e16 0x2be3bb82d9015e 0x14943b78c5b0ed5)) (q (w 0xb3e3bb862d0bba 0x1dc4277c62d12f1 0xb3e3b08777059e 0x1ddc1678a3d0e89) (w 0x23ca167c7770826 0xa8e14d82a30abe 0x2e622efc0b301cd 0x81414d464b879e))))) (q (q (q (q (w 0x1daa32bc8e51302 0x1da40578779181a 0x9dc54f40af859e 0x1a162df8b56859f) (w 0x2be3bb80af0191 0x86c3b8833b0dd9 0x2bc39381e91636 0x1ac621f88ba8677)) (q (w 0x1ad640e85490d79 0x1daa3d8c59b12a5 0x10c41da88679a12 0xcf468148cb8eda) (w 0x1de46ab89e3126b 0xdec230835f1196 0x11540a2877886bf 0x14543a281ab0d72))) (q (q (w 0x355c00b84310e4e 0x12cc156414586be 0xbdc66682f504ce 0x11543b18745042e) (w 0xdec4f185150356 0x5141af84a10946 0xd7e22981aa828b 0x14543a28d610db5)) (q (w 0x14044f18d57028a 0x11866848778828b 0x1db2250c6271365 0x247406544a386be) (w 0x3bc07686ed0e16 0xdec21883b5093e 0x5143b5807b0ed2 0x18642bd82f49197)))) (q (q (q (w 0x232c3b182d10c4e 0x1da400b835f0eda 0xd7e0a2876b00f6 0xd7c3bc8d090945) (w 0x5143b5807b0ed2 0x1dda0a2c431076a 0x184a064c1450192 0x1daa1afc5cb0ae6)) (q (w 0x1ddc21884238846 0x175c2e08769028a 0x1ddc00b85cb06be 0x1de200bc427028a) (w 0x10c41da801710ce 0x5e1bd80cb0192 0x2bc3b184311171 0x1bb2065c1450192))) (q (q (w 0x1d8200bc0cb002e 0x172c3bc80cb974e 0xed430f846086bf 0x5143bb80c90862) (w 0x2e6200bc76b002e 0x1e2c30740c980ca 0x182c1cb8342828b 0x12621bdc475076e)) (q (w 0x2b5a213c475076e 0x220c12f85fb042a 0x1da10ac5e3102e 0x5c25344618afe) (w 0x2744ec40178956 0x15ce04e8d3c8947 0x18322bdc4591731 0x18c45d1460b832a)))))) (q (q (q (q (q (w 0x219e22b8c348f17 0x15ea45cc62714a9 0xae438f457b88a6 0xa41c183249197) (w 0x25e61c78c908707 0x6be13381af03ad 0x130c11c8aef00bd 0x363a0ebc01d034e)) (q (w 0x74410e44c389ba 0x322c40b814519de 0x377210ec5e308ee 0x2aa40c983550746) (w 0x12c5cb49af8402 0x2d0c2d1814a93b3 0xe9c563414b8a46 0x1541c549f1867a))) (q (q (w 0xa34389438b8642 0x6ec1274a038f2a 0x288e2e3812909a6 0xc252ac5c71681) (w 0x20742684a718142 0x1dac4a78714903b 0x1ec3b5494f8f92 0x207254fc7690eee)) (q (w 0xe6c307481d8b8a 0x151c365867513ba 0xe6c20d8898958f 0xb8c307860d038e) (w 0x178c58683751426 0x17ca56fc2871106 0x1a2577c45308b2 0xdbc42f4b2783ee)))) (q (q (q (w 0xba41728603038a 0x6025a0ca3b147e 0xcc494418184be 0x53c48a4929806a) (w 0x27dc5bb877d09ee 0x12d42e38123005a 0xdd444b4b438a42 0x178c44185fd10a6)) (q (w 0xe6c2f185ff0836 0xb1a429c9dd102e 0x166c0f642c78a36 0x143c21c85fc912f) (w 0x2d5e2c985450b2e 0x40414385c90e4d 0x143c2848d368203 0x126c39f849c96ef))) (q (q (w 0x218412c473f9052 0x34e467c482984ae 0x1dcc429827b0516 0x213c1cd82b90eca) (w 0x256a430c7610bc6 0xdb426d88e90622 0xc462aa89750cfa 0xa2c17181a30bf9)) (q (w 0x203c1ee831092b7 0x368c15e86091ad6 0x2dc429983310a7e 0x23a41b780f88623) (w 0x323c20640f986da 0x2e5e0e88ad696f3 0x11643b34ba1902e 0xa341714bbd88a6))))) (q (q (q (q (w 0x189c6bc4bd38572 0xb1e26e82c697e3 0x37325fac5c71b55 0x14ac4ec4c35814e) (w 0x23de28788f693b3 0x602122c0a30489 0x14cc67c41818a62 0x8d62858234988b)) (q (w 0x522638c6311b81 0xcb46094149813e 0x64e0c481929827 0x1b9218ac08d0629) (w 0x28745a046e5886e 0x1e045c787969683 0xb43be4b8f8fca 0x1e1c55484b5116a))) (q (q (w 0x171c091850913ee 0x1df628087610f7e 0x14dc29a8cc10f11 0x140469989309553) (w 0x1a1c357493180f6 0x1a1e143830b07d6 0x2f7403981b301b5 0xec61d8807297bb)) (q (w 0x48c5f781150341 0x1af208ac4b514aa 0xc146814bef8a82 0x1c8a63dca0f0016) (w 0x17b46ba4c8993ae 0x15045e74c8b8c4a 0x137e26f8ad69923 0x16c431b81d509ed)))) (q (q (q (w 0x143c5324c9d8b9e 0x236c1e283cb18f6 0x1814280855b1916 0x13f20c5c18b0c4a) (w 0x12cc08f858f0796 0x2cb4654820d0a96 0x62e31285010316 0x18646a98d3b0c6d)) (q (w 0x2ddc2ad86b91366 0xeca27ec6250c0a 0x142409c43b3878a 0x18145bb8d248273) (w 0xf9c0c584890c4a 0x142438d46b980f6 0x18145bb82d298f7 0x328e03d83e70316))) (q (q (w 0x115442a808b18f5 0x48c6ab80b51776 0x35646548b2d020a 0x158409c85630336) (w 0x27842d684fd0d72 0x12241f3818b1946 0x189403d860516ee 0x942b78af2816b)) (q (w 0x2d45d684d3064a 0x328c4f0859f0b56 0x18943028b770a02 0x122427e8ca9165a) (w 0x158c03d83e70316 0xf2c25440b58d72 0x4e624480b50c4a 0x48c6ab808b10a9))))))) (q (q (q (q (q (q (w 0xdfc63d84d5020a 0x2d42a4813908ba 0x13f45968ca91ab2 0x14041f3818b0912) (w 0x341c2ce40b580f6 0x48c4fe4139985e 0x62e25a85c7083e 0x1d1a27ecc710e89)) (q (w 0x27e45b246b98a2a 0x1df41f682b91a82 0x1e6c492832b067e 0x354c1f389e3045a) (w 0x2d43de8cbf1972 0x143c3d987f507ae 0x30142a3422d80f6 0x2ffc6dc86d311d2))) (q (q (w 0x1df62f1808d010a 0x17fc31a81a908d1 0x1134044808311d2 0x1df411640838bc6) (w 0x1ef465f85e318de 0x1ecc3fa83d7016a 0x2492116c07b0a1e 0x1ec434833f867e)) (q (w 0xd4c23b814488d3 0x8b423447b38dbe 0x235c391422d9a2a 0x21a608a877918ce) (w 0x134c012856f02fd 0x107c091818b1686 0x20a20c5c4b50b8e 0x23404286390cda)))) (q (q (q (w 0x62c3bc82211262 0x2ddc26e850107ce 0x1e9403d85150ebe 0x2ddc3af878f10d2) (w 0x8b45b88d150a02 0x107e03d8515016a 0x23c2b7c00f0db5 0x1df433986551152)) (q (w 0x2aa423487b30106 0x137428083e70316 0x1ec28a8b71096e 0x178c63783d7197e) (w 0x3c3444639802a 0x19544fc808f10d3 0x1ecc15c80830efa 0x18e43ac8d8d08d2))) (q (q (w 0x14545b884b709ba 0x31bc1eb8cbf00f6 0x62c3b046398bc6 0x1e24234877d0d72) (w 0x14041f380150c72 0x32fc03d8b71096e 0x18e62f18c6f07ae 0x20c3be88d70e15)) (q (w 0x85c5548bd108d2 0x2dc425b8501022a 0x178c63783d7197e 0x8b468a807b0c72) (w 0x1df427e4083883e 0x20c392875908d2 0x178c65f8c6f0c72 0x12dc1eb8515083e))))) (q (q (q (q (w 0x1ec1168b711a2a 0x45608a818a8107 0x1b320c5ccb30f65 0x7b44548643001e) (w 0x1edc0c586730a2a 0x32fc3fe85e318de 0x14240418da107ae 0x1ec6ac80b500f6)) (q (w 0x69c45840838106 0x23aa05ac291179e 0x107e295822d8c5a 0x106e2f2841b0bfd) (w 0x1e5a234c19f098d 0x13f63d187950106 0x30c231cca3902bd 0xe4c62246558136))) (q (q (w 0x2b5c24c897503a2 0x26c1234673902e 0x94c4ad8d2c8d73 0x1df611482270b2a) (w 0x220a29dc3950a75 0x2b5a060c0c10186 0x13b21c9c3930722 0xd1a3d9c1c903a2)) (q (w 0x8fa02fc34900be 0x1ede11082571376 0x2e7a1cec4830739 0x4fc41248d78b82) (w 0x115421748258a16 0xcf40ef442f8166 0x24c6316898083bf 0xe924ddc55b15b1)))) (q (q (q (w 0x185a1d2c61f0ab6 0x207a4fec5ed0916 0x16ec4bd481f8c5a 0x17a442a44a38946) (w 0x189c52445e99162 0x5242dd8b3692f7 0x114c5b94a399316 0x17242514a4987c6)) (q (w 0x1a360f4868c9553 0x307a564c5a11591 0x140c52545a58b4a 0x10c289834a9497) (w 0x2b663ed83c10626 0x153a41bc63b106d 0x20b20dec1bd0712 0x2f3a1c4c0170f16))) (q (q (w 0x852416c5450872 0xa2424d88830176 0x2e8205dc4730866 0xb4445c421588e6) (w 0x2bce69486de9173 0x18945d18d4d002d 0x2cde2a18d2a802f 0x15442ad8c5f0ee1)) (q (w 0xc3c520834a9687 0x29761968a5c9483 0x43c2578cd502c1 0x95a5b2c51319da) (w 0xc841fd492d925a 0x2e861098d88973f 0x34325d6c5a10c25 0x10fc2114bbb887e)))))) (q (q (q (q (q (w 0x1de403c876d0847 0x16fc292889c97a3 0x30ae0768c2a913b 0x174405780cb0ec5) (w 0x32e03c876d0ed6 0x30be2e5861f17a9 0x5ac3b480cb0ef2 0x1dbc03c876d0ed6)) (q (w 0x31ee5e887689863 0x1e43b688b717a1 0x1dac618898b0f26 0xffc19186da97a3) (w 0x214429285db0b5a 0x30c42df8bd10ed2 0x1dac4a085d88db7 0x1744057876301da))) (q (q (w 0x1e43b686db088e 0x2bc1af87629283 0x1dac03c876d0ba2 0x17044978c7a86bf) (w 0x2bc3b180ed1282 0xd7c36d84470ba2 0x2be03c876d0ed6 0x2bc20984230ed1)) (q (w 0x32c3bc80790eda 0x2be2388abe80f3 0x1b4c1a985471a09 0xd7e6308bce8197) (w 0x108e33d86dd0289 0x178c47481810bfd 0x1b6e2e28b448da7 0x6464418191179d)))) (q (q (q (w 0x2a6236ec3db011d 0x2c5c30e49418082 0x2d9254cc5b307aa 0x25064a080410656) (w 0x127a58bc97906a5 0x111c1468b419682 0x5e208801696cb 0xb9c0e181c709d9)) (q (w 0x2a7424c44ed8f66 0x2adc56b4a9d8886 0x1d1428a8a9e97a3 0x18fa618c0790eee) (w 0x154411a4c7b856e 0x24d430c87710f26 0x1d842358bf105a2 0x189c3b580790eee))) (q (q (w 0xcac68187929947 0x32965f889348f27 0x101c2cb8a050ee2 0x1d143b08ca30f26) (w 0x328e3b7876b0ef2 0x10c42a08c5d0801 0xc2ff85fd10a2 0x1ddc1f38a1104ee)) (q (w 0x1784313876b00f2 0x33dc5cc85a10b66 0x30c45f882d113fa 0x1d843b6833b0c4e) (w 0x316c3b885cf0e8a 0x1dac65184b71686 0xe3bc87450ec2 0x20bc2048b570681))))) (q (q (q (q (w 0xcee09e8d6b09b6 0x1fdc1958d8b1a59 0x299c2d885e109fe 0x11ac12b82b10566) (w 0x250409a877d0676 0x1fdc6ed433b8b9e 0xacc15b85950b32 0x11c4236825b04b2)) (q (w 0x2d0c3b8833b17ca 0x1de43b2877318b6 0x1db400187630ed6 0x1d8403c87450eee) (w 0x102c3d889368007 0xc3b78793104a 0x1d143b087770ed6 0x1032001c77900f2))) (q (q (w 0x1dbe44c833b865a 0x30a405d8a9d164a 0x1dac5d38473042a 0x1d943b980030bc6) (w 0x14543a2876d0ec2 0xe03c87770e8a 0x1dba325c3c90c95 0x2a745d380bb104e)) (q (w 0x205c15f8c290bc6 0x11cc3b087730eca 0x1de23b8c76d0ed6 0x1df60018771170a) (w 0x864025864b1789 0x2e6424e80ef0dda 0x1db43b4891d076e 0xe343b887790006)))) (q (q (q (w 0x10fc1c784988f27 0x2ab438587931076 0x1db4238877d0ec6 0xf7c4d388ce8f27) (w 0xd4c2b787b18c86 0x10cc3b987650886 0x1d8400181550f26 0x143c18e456f8eda)) (q (w 0x24a41a28349105f 0x12442b780010666 0x19d434c843f0ec2 0x10cc3b987650886) (w 0x1e4c03c87770eda 0x1d402c80c88adf 0x32610c804b00ee 0x1db41da83c10dda))) (q (q (w 0x24742b7849d0006 0x10fc3b487710ef2 0x15be3b684470e16 0x1ec419989290691) (w 0x247432580c88ceb 0x1d8c07786ed0193 0x1da4385856f0596 0x1db4393843f088e)) (q (w 0xb2e3b887790006 0x1dc43bc80c90005 0x2ab42368b648193 0x1bb4064870b01da) (w 0x1e4c3b687651176 0x234c57e40c98596 0x156c2e784b3091a 0x355c1858935096a)))))))) (q (q (q (q (q (q (q (w 0xf5c1f6850113c6 0x1d8c0648769153e 0x1de400187270efa 0xb2c03c87770ee2) (w 0x3260768b648007 0x5c001c0030ed5 0x1da4041876a802f 0x1e43bb80170597)) (q (w 0x2e4c3b040178006 0x12ce44280170ef2 0x10442bd80e30949 0x1da22b7c0650006) (w 0xf44444856f1102 0x221425980e90dda 0x5c3bc80030bc6 0x6e450c44b38e16))) (q (q (w 0x6ac1d883e310ce 0x205c23584a507a2 0x1da4428845b04d2 0xae4001876b0106) (w 0x1ddc00b87790ec2 0x1d8c25980b900f2 0x1ddc20882ca8357 0x21820dcc00300f2)) (q (w 0x256c49085150622 0x6ac3a2876b0bc6 0x5c3bc82b90372 0x1e43bb87630ec2) (w 0x31140e08cd6802f 0x18c40dc83888357 0x1ddc1658003002e 0x244a001c00300f2)))) (q (q (q (w 0x2c7c3d64017935a 0x126c07586f7082e 0x1c5422083e70ba2 0x36fc17a40798fb2) (w 0x14e20dcc62d05e2 0x78c17a42cb8e6a 0x73c53f838991e6 0xec610b897d0a56)) (q (w 0xa7c10b84c511e5 0x73c5948c788967 0x1f6c0cb87c9013e 0xbd40f184b30a4e) (w 0xa7c38a83b10fc6 0x1cd416582a11226 0x344c3f141e3842e 0x1f640e787c90c5a))) (q (q (w 0x5fa0f1c1e30c62 0x1f6c09185271652 0x27320f1c21703c6 0x4dc31c42cb8946) (w 0x12ce24289828763 0x2192262c9b10005 0x244c0014539890a 0xdc61b888fc8adf)) (q (w 0xae409f8abd0c19 0x18e610882ee8af7 0x192e25a851914a9 0x17ac11382bd04c9) (w 0x1bb644b8a0c8bd7 0xb7a385c5cd0741 0x194c04889f9056e 0x6408b86690cca))))) (q (q (q (q (w 0xb7e01b8d6c822f 0x282a334c4571291 0x2e7a393c5c50d6a 0x2a4251445988b2) (w 0x8a41f244a38b92 0x7a462589428453 0x150c55c43e58b06 0x250c65781e90346)) (q (w 0x160e2f185831936 0x2fea217c483085d 0x178c05a8817153a 0x1d8613f8a208e8b) (w 0x18723b1c0191ad9 0x7240a347659b36 0x51e110883104b2 0x153a3b4c22519f9))) (q (q (w 0x20c3eb4385870a 0x20c389454f8fca 0x20c5f3476b8e2a 0x20c3e7476d9512) (w 0x14ec62247718fba 0x2f3c0d382428ee7 0xa6c4d047778522 0x19ca3bcc2050422)) (q (w 0xa5414080bb153a 0x2ee22385e31106 0x220a140c1270d71 0x1c4a14ac8171782) (w 0x3372339c43f088e 0x10543c1477d8886 0x12d46ec47939316 0x2b2c3c787930a36)))) (q (q (q (w 0x165458647938f02 0x21962df896690c3 0x2c62442c28b0cfd 0x218411f4889812e) (w 0x2104218889090c3 0xeb61d684f89083 0x225e38b8b690f95 0x233e086829319cd)) (q (w 0x2c2c2ad85b119ed 0x244e4c8878291fb 0x1dfa49bc91501b5 0x1e4c3c2878102d6) (w 0xa1c42047939226 0x1e4e61d87929227 0x2de24a0caad0e19 0x242247cc8f9065a))) (q (q (w 0xf9c3a1843f022a 0x21ec29187e507ae 0x1d0e29185cd11d6 0x10fc1eb86851211) (w 0x1ed243dc4150fe2 0x24cc1438c010d0e 0x1ed6483843f050e 0xc20a87f110f6)) (q (w 0x1d0e29187e50e86 0x1ed629187b50bb9 0x1ed43f88523055d 0x1ed63da87f10c56) (w 0xabe291862b055d 0x255c3a187b50005 0x1d0e2e685230e86 0x1ed62e185cd1645)))))) (q (q (q (q (q (w 0xb1c342856b1181 0x1fec18584b50a36 0x1fc421f88b307da 0x1ed43f283d7082a) (w 0x173428f822c8ad7 0x10a621480d28d0b 0x12d4163851b0751 0xf5c2e688b30ff6)) (q (w 0xb1e3f2843f0e86 0x33a414384ef0f49 0x21943fd87930442 0xc16387f1082a) (w 0xb1e3a1875f0ad6 0x2d922b5c5c31331 0x1945af47438836 0x30ec3eb47b580e6))) (q (q (w 0x16941fe42c7858e 0x324a432c5c10826 0x2d54479487b88da 0x230628f81890abe) (w 0x23ae0058c59173d 0x1f22483c8a90121 0x242629185cd128a 0x24243158ba70f95)) (q (w 0x148c2e689450f26 0x2424468814a9213 0x2e94163414b8f26 0x26ba0a5c14b11a3) (w 0x1c4c23e81890abe 0xb1c2398aad10a2 0x15ac64f85c3174a 0x52c00184f30f96)))) (q (q (q (w 0x5408a85230b9a 0x52c001852305b2 0x52e29185cd128a 0x52c3ca8733103d) (w 0x107e2e6841e88fb 0xb1c20f88790005 0x1f2c23e8713174a 0x148c0a58795173a)) (q (w 0x52e29185cd128a 0x230442388790e29 0x8b431682170006 0x17345d282c7181a) (w 0x107e2918de10296 0x2fda23ecb9d0fb1 0xe8400182f70546 0x2e74116862d042e))) (q (q (w 0xf5c2918de10b9a 0x148c20f847d0296 0xa8e2f18c0e845b 0xa1c15184b91161) (w 0x1b241808b7a8547 0x174413982a30a2e 0xf5c3c9815509ba 0x9ce5d282c70bc6)) (q (w 0x53c0c9860706b9 0x148c22687171ab6 0x7046ad41938b86 0x17fc1468dc90e2e) (w 0x1f9c59b81931032 0x9cc00185c3022a 0x1e645d282c70bc6 0x2dc415787eb0fb2))))) (q (q (q (q (w 0x540a583e70a46 0x220c4684115845a 0x30344684193850e 0xa139c1150296) (w 0x64e3cb843f0326 0x8640bf81210f59 0x1bda151c5230096 0x1e5c0c982a31176)) (q (w 0x8b40a5843f04e6 0x1443d64115822a 0x64e13b8c008297 0x18b44ca86570e2d) (w 0x8b63ec83d70e6e 0x173411683a10fcd 0x8b420a898d045b 0x2e744a287ca845b))) (q (q (w 0x8b62e6822d0a3e 0x2dc412b822904b5 0x120c1e58a0a8453 0x1e4425384ad1886) (w 0xf5c20a8b910f36 0x9cc46b879484e7 0x1e643cb862b082a 0x9ce3c982c70572)) (q (w 0xa8e20a868b1845 0x1762157c56516fd 0xac447e43018b86 0x9cc30f822d04e6) (w 0xe346634273845a 0x190435581df14ea 0x1374079865b0cb2 0x25cc3f384b50fd6)))) (q (q (q (w 0xb940fb81f103d6 0x1d4c13985cd05c6 0x8b43cc851f022a 0x1f2c3c98ba5058e) (w 0x226449041df8826 0x279c48a81c1166a 0x10dc0018717012e 0x180459b8431089a)) (q (w 0x1f2c0ef84b70bfe 0x2dc426e84130fb2 0x4543a987eb002a 0x8b43cc85e30f26) (w 0xa0efcba5058e 0x17340ef895702ae 0x1e4c08a875304e6 0x77e28f822d0f32))) (q (q (w 0x248426e85510355 0x1f645cd8b350b72 0x9ec0018717012e 0x9dc143828d0516) (w 0x17342f1851f03be 0x1e4c08a822d0f32 0x325a0d5cba5058e 0xa1c0ab41df8872)) (q (w 0x22642108264845b 0x6aa132c39b188a 0xa445ed41ab9322 0x107e11e827396e2) (w 0x1e541638c0d0f2d 0x6ac25a87271616 0x1e52210c35906aa 0x6ac61d879703f6))))))) (q (q (q (q (q (w 0x2ac20fdc4210f36 0x108660682c70d9e 0x6ac2108c3b0f29 0x195a0fdc79703f6) (w 0x233c38a84218c5a 0x1a14001870b0fb6 0x45439a87510f92 0x375c16344398826)) (q (w 0x6ac3168ba506ee 0x7ec27781fb0872 0x214046827283f7 0x80e1f1820284e7) (w 0xdde163861f1375 0x1e4c0d58ba703f5 0x2d5221ccb0b058e 0x173425a847d8752))) (q (q (w 0x12e628f81ab022a 0x12e43e68c0d06ed 0x540d585cd0a3e 0x8b21bbc1fb05b2) (w 0xb1c00184ef8572 0x1d5428f857912ae 0x7ec08a87930b9a 0xdde1bb84b90826)) (q (w 0x173425a851b08f9 0x263c38c447d822a 0x9dc143828d0006 0x145e5cd800289e7) (w 0x2541378277050e 0x16e41e08c2b0e32 0x12e43aa86fb0872 0x6ac0fd811506ee)))) (q (q (q (w 0x156c30f88da8873 0x9bc27981310a3e 0x1bec5d382c70872 0x1e4c1bb84b90eaa) (w 0xdde0fd81ab022a 0x104c2358ac50f99 0xb1c07785791562 0x6ac3c981fb174e)) (q (w 0x104c58f8a388873 0x55c5068b0089e7 0x2ac20abc22116e2 0x13cc001451b8916) (w 0xae4606822d0f9a 0xf3c532851b058e 0x1d5421c86fb0792 0x7ec0d581150f26))) (q (q (w 0x1f6a1bbc4b906ee 0xdde0d5837708fa 0x88408a875119d2 0x10e60fd82870f26) (w 0xac415c83a5058d 0x147c0fd81ab0f26 0x17341d48230874b 0x79a118c1ab022a)) (q (w 0x157c103806303c2 0x2e6c30d8b53122a 0x8c42dc89b50e9a 0x1bdc55a8715012e) (w 0x327c1638ad90bc6 0xc2e18957174a 0x542e6851f0872 0xddc25b81ab05b2))))) (w 0x4560fd81150ea2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1474612),(3,1805979735667294212),(5,119860593524869),(6,10470064156),(10,1573027),(11,636364051456599914313369657480),(15,139649050722388),(21,990910679572848773),(22,73753035317191154599231637),(27,423386197420032007),(39,8449622214436684669076),(47,97926828761958441661038596),(48,1013430876934635713),(51,990909030104334517),(52,35737349365777),(53,16040198287),(56,38085074315868360375943212),(57,66498004439271410540642444),(60,67706524322401985273446485),(61,66527433515093),(65,123703179010133),(86,9150287691928849522753),(87,53332153065504),(90,69822679785517),(91,65289853238753650522161189),(93,2576128492272010149849650170331165),(96,69821203193877),(98,418865005472260125),(99,418870503634346005),(100,3579073717151499558941),(101,1010191112280821755587106193452),(102,98531217821735768159494153),(112,1004423673719980172),(122,21103644531929143198848045331077283846),(123,2150079035656319750811386629996548),(124,69825968316486),(125,218259904036963),(128,117108927635517),(129,468430992672677956),(132,59379332644893),(138,16711999574),(139,17614299393104074156870490665355804693),(140,10773348927599370608644),(149,136904567431384),(151,810742502202318980),(152,1026915284316102788),(153,1026919682631049348),(156,2474706541639984282934696663859250),(160,468430992672366599),(162,13503588686185123004494),(163,2150190453584585946956089062998020),(164,9187505486534479880324),(165,86321394720854),(166,262470492369517728868474404903),(168,11678318759),(169,15436464295),(171,2150096368328100839156663451795460),(173,1335399),(178,468410098126192657),(181,55531847475285),(192,32945590051500394952376348),(194,391858251249393671),(195,1806001728584532012),(197,1010197459362812227416389943362),(198,9003038032051945513128),(199,91815529865271),(200,2576128491969631107489201522180124),(201,103910359081028),(202,468430992672546863),(203,815218059786231837),(204,17614238573116594006839822205619388460),(205,102266259734690),(208,1044941227764793508),(210,2576128489248662452534512252690452),(213,16711999584),(214,1144031413340717084),(215,105016045478050),(216,1153051809688305837),(220,1121502422839500962),(222,15906668685),(229,30239925592079),(231,1008923427472842921),(235,490938544308133925),(238,1108012517094187151),(239,147019596890410258641206522568857751076910),(241,106115020169302),(242,468430989786751023),(246,5839142919),(249,1148545463832297670),(257,9002997515050206601364),(261,837766848812695697),(263,1153027619626958993),(264,106115355779234),(266,69825498636335),(270,314468810276252043934337310764),(276,3910988997042844803076),(277,756690503667785768),(278,292768064330965033),(282,4464607518426269147177),(284,1639370194458026028),(288,57180980633668),(290,69218862224589580804358277),(291,103366241058964),(292,21103746043025966528323443807335579714),(296,105565801316508),(305,9445881489758954471581),(306,1360496560095620893472743829360340005711888428),(308,123709353918621),(309,1827015),(311,436884902009708561),(312,9076897086833220346011),(313,262468980252917933260457435157),(316,14905446628856040898589),(320,103366241132677),(324,572007736318550042),(330,869291493629345884),(331,262462633392378466706752110620),(333,869298643609600157),(337,1153058408905818317),(340,1153058410315186389),(343,9445881510652964102334),(352,13429680096205456506924),(354,106115690905654),(355,139654688727166),(356,106115691282594),(357,73752592536779441508204681),(358,495453140528439366),(359,1153027620230799421),(361,140200551743650),(363,262472306053458114634320543810),(365,8275485590898055752009130818682912),(367,232759024621528839717965176836),(380,1081411),(381,9150287688078344232980),(382,1148554805452242984),(383,761165517469425716),(384,1153058410315055285),(385,13221773444),(386,13355991172),(387,14161297540),(388,1859716),(390,50581561843748),(392,38387490418379831751663660),(394,46734747541509),(396,6107603004),(397,1099004218327802025),(398,11953940565911115702276),(402,116561924366468),(403,125358017388676),(404,125358554259588),(410,454910295165706260),(412,56630687973383),(413,6308945999),(414,1687751),(415,57730199625797),(416,14905446628856175190060),(423,906210194384796718875747663942),(425,15053020595190753755202),(427,13758644356),(429,99516742271076),(430,13892862084),(431,571992890830856224),(432,468412297619251205),(433,14698168452),(434,2150170653798176453410861072367660),(435,1013431426489106595),(437,571992890495205405),(438,57180846399558),(440,8187912261),(445,4686022491057880162372),(446,1153052362061488304),(448,51133398310982),(449,14228693133),(450,130307430523052),(451,490925348289396781),(452,77379812771513298138292396),(453,71334740884036637108084869),(457,8523489359),(460,38387453479846891496267846),(462,1153045214363582677),(463,9076843046387410395302),(464,136905708314817),(466,16711999551),(470,8560329704324594188454),(471,73752777022234574898471045),(472,3837170492802037260324),(473,8781663611061588770958),(481,14942241017468008153092),(486,8302007727797671534740),(492,6778740821),(498,77378373362475009715904553),(504,59380540940373),(505,1153058409174204585),(508,14647097636781151133702),(509,990910679573102740),(513,9261364524272049627284),(525,6376087612),(527,2150071607411510425738882674999300),(528,136902150996125),(529,2576168109073645555594934409068610),(531,69825498677327),(532,554663938573722396358173950092),(533,8228238769199542075532),(534,468400752277372935),(535,1126023616599310493),(538,9408884439714115485872),(542,53332018831392),(546,53331481591837),(549,454899300183744553),(552,2150173130585465956269840052797468),(556,8302007727800557142149),(560,9482675889366642032776),(561,123160135106716),(564,3984965149814423953453),(573,14295670947),(575,2555846082668395399946444158369858),(587,1062977070777933987),(592,1148555359436914881),(593,117110136184965),(601,1153061707440652495),(605,6936754980772325261445),(607,1148555359436914863),(608,6308945927),(609,311992023466418580665611681858),(610,140200685879348),(618,1062977070777794724),(621,1823994134176776196),(623,4685945929314257789010),(627,7248552027),(630,3837386676580475330592),(631,571992890495377449),(632,628947293139877834188691325028),(636,1071984270166769830),(637,74357498236005658978082866),(638,1117016416874659904),(643,463926291520200745),(651,1121499673254854708),(662,50583239565331),(663,50583239294981),(668,1153061707440685263),(669,8523472967),(670,468429892758446116),(671,468430991934283783),(675,1639370194458083372),(679,1144038014638342265),(683,1648378493358686254),(684,1648386740299874350),(692,1148555360443424943),(695,869298643609600052),(697,990910679572619397),(701,4685968447310448222249),(702,77682671420237203461447816),(705,32070201526805181090983069950799159337),(722,116010624778388),(723,972894631259168916),(734,6510190624),(750,140754200363224),(751,999919526551462030),(756,262463237633904823839481896966),(757,571990141984759834),(760,936835043887792261),(761,981897982156013608),(762,2150190453584401461496005454520324),(763,140754602934447),(773,38387896273771601955930159),(776,633902377437005707638255312966),(780,1153061708313116862),(794,1751936540138848260),(795,1148555905367113890),(796,869299194305134754),(797,1787965337157812228),(798,75264192591709437846044764),(799,1751958533056086060),(800,1769972931565568044),(801,1842008532686258180),(802,81919790981188),(803,31435871731116694447652880),(804,3318025),(805,127008962420909),(807,3252501),(809,3318037),(810,118759403888773),(811,140750441693341),(814,3318049),(815,9408839381174900383916),(817,35737819275296),(818,3252517),(819,67623992074276),(820,986405429000249492),(821,70126220505419381507416103),(823,3252519),(824,9445602262733498425506),(825,116558702321757),(826,556719566663210261805880319045603405660164),(827,14499618272979467206722),(828,1783483730447679532),(829,14942340130748496445506),(830,1819512527466643500),(831,1842030525603495980),(832,32038674262801896899411984),(835,70126146529278156947759125),(836,11275370536),(838,1031417234407358513),(839,14462814842529937571886),(841,53331481591825),(842,9408870925062982385760),(843,53330676531229),(845,3252549),(846,3318085),(848,3252551),(849,224307217989731),(850,12147925076),(851,14610298737421724516418),(852,32040297805993102333558828),(854,262472305868950137102397882384),(855,59379802447925),(856,53332018733073),(857,2028404386586195586886435954900998),(858,73752998423698609201070285),(859,792729751416569992),(860,103366241058949),(861,1081451),(862,1099008066954502340),(863,14315123785353289572356),(864,15301902436),(865,12885983296),(866,17046732926),(867,1081398),(870,15436120166),(873,38386789261939053112442908),(874,15033466976),(876,311994440469399473598249353220),(877,1062976521022120100),(878,83419017873729301931794436),(880,9664757776),(881,10773389486384832880644),(882,65894316409826376868929627),(884,69218973125751846554730556),(886,47832447131655),(889,3984965149812410720297),(896,262463238002862224961412677641),(899,140752589652167),(904,3837377668281373466665),(911,436884902143926289),(916,633902376145346312360340152390),(917,9150598491985956544632),(919,77380661425339424266764450),(920,2150098844208105591415719610859524),(924,972894630654484501),(926,136904768659649),(927,262472608247911428357827690528),(929,240189082487568969585580572701),(930,2576128492272010163367046256451637),(941,140202833838225),(944,6174498869),(945,28412966872735322611032070),(946,631423777755140872551546732710),(947,1117012568181407864),(948,549493036447866899),(949,1013426474860879900),(950,8302016734450123636857),(951,2251609940124740711107125177761838),(952,1035951623581409382),(953,38387490409355038364647468),(954,1157548810567663656),(955,69822545502228),(956,8117436684477937197204),(958,314470321470447075263718572076),(965,1013428677710028993),(968,121502813560914),(976,105014568083509),(980,14228160596),(982,1081430),(984,67958931460108475641414832898961358852),(985,468430990793498671),(986,36557968818299245872730281079022387336),(987,1153027611170349076),(988,959366238378991749),(989,35737819324436),(990,1144039658134380649),(991,125352446599222),(993,16644079736),(995,1026937271394050132),(1001,292764215503224849),(1008,17614238553307437315318011542511124512),(1014,9076870068535266394318),(1019,67076987822125),(1023,454899300049502253),(1027,8302030241949530955840),(1029,3837314625581896466439),(1031,56631157776466),(1032,463924093772251215),(1033,99517413433477),(1034,9150449821515434614834),(1035,8523595838),(1037,59379802611780),(1038,71335183677961896652873934),(1040,1098984424098644125),(1041,6644228134),(1042,544992184458731561),(1043,6912983127),(1044,10847144912743133675526),(1045,8254898231),(1046,572014334059495469),(1047,97927455973774946325798916),(1048,4161200181),(1049,9408654724793481052317),(1050,572013781887410217),(1051,17614238565688953697295509570730377220),(1052,990910679573217461),(1053,51682885673030),(1054,9408695258289840373905),(1055,977373484559269928),(1056,65289853040595266313822249),(1057,9445881510652762488994),(1058,140203236565158),(1059,9445602257236074447005),(1060,609138439122582330599483760816),(1061,140754602696880),(1062,3837377677627222302761),(1063,572024229194113079),(1064,81919253839900),(1065,38387305941911552959955004),(1066,30240126828564),(1067,136905774579798),(1068,959359089606295592),(1069,756686656652083240),(1070,1143996227424780340),(1071,262470492037476332793191841836),(1072,486424497910882324),(1073,468429890140741637),(1074,9187469457735514620052),(1075,986405426919800972),(1076,11274616837),(1077,69825498669118),(1078,3136216737647807332357),(1079,1148554810553467073),(1080,140202833805520),(1081,9445746394416664862917),(1082,140750441922729),(1083,69825498636350),(1084,69825498357789),(1085,6510305367),(1086,32989040254996),(1087,15905554492),(1088,67075914039325),(1089,8523579452),(1090,15089914069593136513070),(1091,571992890495352870),(1092,73752887684667028473708701),(1093,69825162911797),(1094,118758598484101),(1095,29140413874205),(1096,454914143926263849),(1097,633902377325937933076073472041),(1098,572010484829143110),(1099,8265096193913312247873),(1100,274854729019115366590001463342),(1101,4949482416688577983912224267509798),(1102,140204444524760),(1103,572013783833829438),(1104,38387195238940657437827113),(1105,292763115588919313),(1106,53332622712849),(1107,262473513614020486333089488900),(1108,1324114369231257619),(1109,9002970490152766119957),(1110,15906349178),(1111,3837233538248413872133),(1112,32989040255012),(1113,55531511914578),(1114,815247201072857245),(1115,572010484829167686),(1116,140203236507841),(1117,53332488495121),(1118,34088551882790),(1119,140201625510042),(1121,7248248891),(1122,3837377660034230853670),(1123,549489736436670497),(1124,571992890495377446),(1125,4685909879623900274705),(1126,69822679752751),(1129,1148553160883421371),(1130,572024227247915055),(1132,77380034150470326601253037),(1133,1153052362061512877),(1134,9445804950009255952588),(1135,1148553160883396798),(1136,35737685065760),(1137,9445804950007846592688),(1138,1153027619291414685),(1139,114905475416096),(1140,8523710556),(1141,65894427121817113412665477),(1142,572010484694786101),(1143,55531511914516),(1144,9371972879436846129237),(1145,9445804950009255690412),(1146,73753035317191151377416277),(1147,544991085953859592),(1148,1416263395516091970146420349910766209726791724),(1149,125350030385206),(1151,53881573171255),(1152,67076719550524),(1153,55531176370205),(1154,59379802447901),(1155,5963711797205984335449634971492356),(1157,4058752127206357917734),(1158,59379802611732),(1159,7248511027),(1160,486445941139210300),(1161,65289853040595266649366569),(1162,851279847053607069),(1163,8560320698775009263749),(1164,6174695484),(1165,50583239688252),(1166,140202431127709),(1167,1098977826827509908),(1168,572024230267854903),(1169,69825297104947),(1170,5839167558),(1171,3691421734),(1172,47832446869511),(1173,972894631594852533),(1174,47833453936695),(1175,572010485164728352),(1176,136902151209122),(1177,50581561843732),(1178,140203236565198),(1179,66497598583874693608145036),(1180,8449599696438547423365),(1181,9003002017000365522965),(1182,1144006670839177256),(1183,864776894657568821),(1184,702614874492510262),(1185,454896551404675113),(1186,136905708339413),(1187,47834460495901),(1189,67626274054214),(1190,495453140528324678),(1191,954862087518732338),(1192,13355376725),(1193,11207630898),(1194,11207630901),(1195,1121531562716496053),(1196,1117016417612955768),(1197,67074571878445),(1198,140750441922735),(1199,1918587496001439842308),(1200,140750441922705),(1201,114360954527880),(1202,8264843959346146222100),(1204,8117414164280441471121),(1205,631419243840446821342454792354),(1206,77077322904563873509294228),(1207,1148555359436939457),(1208,140750441849005),(1209,69824693108765),(1210,314470321470415540720478142508),(1211,468430992404308006),(1212,468430991934496847),(1213,9408884439712974512304),(1214,16711950505),(1215,1153045214162190431),(1216,140750441906338),(1218,9445746397715938082973),(1219,9076870067985174544455),(1220,7859258839086303813725),(1225,554003234286264358),(1226,55531042127901),(1227,722988418703555085364703068164),(1229,9224227824150620029085),(1230,12885778485),(1231,103366240837765),(1232,990895284665163924),(1233,3726535066004918345748),(1234,126458065109075),(1235,6912925778),(1236,6678189784575951675460),(1237,56631627538470),(1241,1153061709118496990),(1242,124806717800596),(1243,127558852305022),(1244,468427692124217361),(1246,7674638258917031870597),(1247,495453140528324646),(1248,1031441424804364421),(1249,1153052360450637933),(1250,4058752127208975163439),(1251,1013406682913538184),(1252,8117414159882394960005),(1253,544992186539229222),(1254,8117540287061851127940),(1255,9408947491206262562978),(1256,1153027619291496610),(1257,6912925781),(1258,75263897394257518854242500),(1259,46734747541533),(1260,136900540416145),(1261,135804183289989),(1262,8523726910),(1263,85766269542454),(1264,77380661402821425928437922),(1266,4949452701289053749914950640992326),(1268,7248568412),(1269,486445941139406884),(1270,15436488871),(1271,137995219378205),(1272,1148555360443359422),(1273,106115489988671),(1274,495452590638030889),(1275,9113736533434378395812),(1276,4161200147),(1277,572010485097168925),(1278,1153061708849963198),(1279,5570543671),(1280,1026918033095172228),(1281,954868684588482621),(1282,3837386691973973729321),(1283,73752592536779443454517405),(1284,8117540287063797440645),(1286,30239925542919),(1287,1144034165945630846),(1288,1153061705292939440),(1289,876604),(1290,38085074315869460290191404),(1291,125358017388685),(1293,68916889244808477129744541),(1294,876636),(1295,122602459422802),(1297,70126147164347284642439316),(1298,69827176046639),(1299,140204444647593),(1300,140200686092464),(1301,743151115872550920),(1302,32038895664264827462058000),(1303,3984965149810598518789),(1304,1026879545892315177),(1305,140750441808037),(1306,3837386676580274069545),(1307,3691388975),(1309,50581897322528),(1310,136903694753961),(1311,6174548027),(1312,57181383270408),(1313,4021845122763840700453),(1314,8264843954398209654804),(1315,468430992672809039),(1316,123709756711093),(1317,544994935452770372),(1318,468429892825489444),(1319,8523702366),(1320,69825297129531),(1321,9408947485158948487325),(1322,1044961022799421613),(1323,59243748473242993550229637),(1324,572024229395554336),(1325,69823350923296),(1326,468427693399597064),(1327,1613989),(1328,4501446957881608257557),(1329,468396903785209861),(1331,1148555359436914878),(1332,14966317118),(1333,7121289985947379441751),(1334,454893802491289620),(1335,572024229395554366),(1336,59244043621148172366184581),(1337,90713736273973),(1339,113811265822860),(1340,4464566955791106752548),(1341,269902968788186869195566759980),(1342,269902968788186869195566759997),(1343,9445854487954815623337),(1344,1153049061915754605),(1345,59379735519302),(1346,14905446628855839596585),(1347,571992890025566240),(1348,119860593524822),(1349,55531511849020),(1350,12684615772),(1351,14905446623357811671084),(1352,35738087776288),(1353,9408947493957323702462),(1354,21103644601263457654040081686669410348),(1355,1153061708313116865),(1356,77078097870489597529219142),(1357,468430992873914404),(1358,67076719624269),(1360,463926292258414633),(1361,73752887684684622807072900),(1362,113809185407112),(1363,69825297129527),(1364,972894629648212101),(1365,1148544913940865043),(1366,53332622712861),(1367,1022438075987558469),(1369,633902378211985201893505482950),(1370,67076719386653),(1371,122408425186410819356295234),(1373,122105418783585388170838045),(1375,53332622827552),(1376,34088820334630),(1377,69825498456093),(1379,21103969156960153774326526741991374892),(1380,138000857333908),(1382,8255103046),(1383,9445687834975312445456),(1384,35738288914461),(1385,8117553797861740028052),(1386,8412706195644597207197),(1387,8523726942),(1389,1148545463630962895),(1390,8117490733720443977873),(1391,4685932398172464201781),(1392,114360954527884),(1393,7859128224801036189853),(1394,35737148137504),(1395,3837386693622905561120),(1396,57181383442509),(1397,122105418783585388640698400),(1398,3837386691975785865248),(1399,8302030245798761267240),(1400,6778691661),(1401,13540410107939457957927),(1402,463904850171019311),(1403,463906499438460975),(1404,56628540227591),(1405,12147925078),(1407,117110606307506),(1409,936845489248256133),(1410,292766964148076561),(1411,55531511914556),(1412,722988418740655753939327975428),(1414,67077457584181),(1415,7248289851),(1416,121501739794500),(1417,1148554810553540824),(1418,9187451443338951557268),(1419,8275485593014081778220100504617026),(1421,1148544911525945506),(1422,9731907670),(1423,118759403692165),(1424,140204444549336),(1426,3837386689776091324457),(1427,35736879603729),(1428,11342520406),(1429,995401083450130587),(1430,126455112474729),(1431,1049447026616762533),(1432,17114341552),(1433,9150598490336890814584),(1434,572004986733994039),(1435,67076987985997),(1436,73752887527039391577047172),(1437,7674638263315883761800),(1438,140202833780893),(1439,73753072152125359902728340),(1440,240188176235980160128348815392),(1442,1099008066954502308),(1443,4685936901221664571433),(1444,76772988115461812775460904),(1445,10219973647878851231810),(1446,83722024154955344087973954),(1447,17114800357),(1448,56631157776469),(1452,1153058408100176040),(1453,9408965514402811355326),(1454,9187527981989809660036),(1456,53332421566496),(1457,468427692258238472),(1459,56628540227625),(1460,69824693149725),(1461,6510256195),(1462,118761551528117),(1463,144297005587169337887797071298041693143044),(1464,67),(1465,1013430876733325493),(1466,1148541614937571473),(1467,89618654371945),(1468,2576128489249031441465229621706796),(1469,549493036112338997),(1470,1013431976714764495),(1472,1153061707440578750),(1473,140754602696873),(1474,17114341545),(1475,1153061708313141438),(1476,140754602811582),(1477,1049457471775875220),(1478,292768064196575261),(1479,1144019864240226352),(1481,571992890830938144),(1482,9002984002601856114836),(1483,69825297113135),(1486,136904768757953),(1488,102266460979345),(1489,1153045214162231501),(1490,17114800359),(1491,572010484829003831),(1492,869298093988085922),(1493,30240126771220),(1494,9445881518900643741918),(1495,1044961568729890952),(1496,9445777906967457898660),(1497,292766964349378577),(1498,140752589619407),(1499,9445804952206936891567),(1500,55531847458876),(1501,53332153114692),(1502,9150598491986426708088),(1503,262471398990104467996261335084),(1504,106114683756605),(1505,35737685082148),(1507,923334691171475592),(1508,1117020816129425449),(1509,436884902144081949),(1510,9445777926209985183919),(1511,8523710524),(1512,122408425204430165802319938),(1513,571992890495336477),(1514,140754200477909),(1515,117110136520868),(1516,136903493574849),(1518,66498004439269212054331540),(1519,66527634972742),(1520,2150158270771006118245676999958572),(1521,35738289086496),(1522,51682885427238),(1524,9408654726442077364369),(1525,140200686092433),(1526,10537312340),(1527,1099005318040944749),(1528,17114456257),(1529,9408911461862038323398),(1530,8707894651364685815941),(1532,1148545463832068262),(1533,2576128490155799620174094440783916),(1534,32947139744644019507281964),(1535,15089819494550180372486),(1536,53332018757692),(1537,20272877106370138091793196425368715270),(1538,67076383744045),(1539,468400752277233669),(1540,50581092057133),(1541,391858251249369095),(1542,69825498636373),(1544,114905944981512),(1545,6510272591),(1546,140204444647649),(1547,122105418783589787157012497),(1548,14832099388),(1549,46733808115741),(1550,1013406682913554568),(1551,1098994319703179412),(1552,1148554810687914216),(1553,1153058408905818320),(1554,140754200207529),(1555,1121523864859746468),(1556,69826371133527),(1557,53331683188765),(1558,53332153114644),(1559,17114800341),(1561,815218059786289237),(1562,1044961021927006341),(1563,8781695141208057847974),(1564,1035951066040688725),(1566,454916894383153205),(1567,140754200363221),(1568,9261364524271848161428),(1569,1153045214430691535),(1570,4095636594410358423596),(1571,3959857188),(1572,1153045214564909201),(1574,490949539357368328),(1575,463926291520102436),(1576,56628540252201),(1577,454892702778236933),(1578,1108016365720821923),(1579,55531511930965),(1580,995412629462950021),(1581,463926292795285545),(1583,60480052568151),(1584,59927746158624),(1585,38085074311363111413973031),(1586,495453140528414807),(1587,5704687645),(1588,9371972902526926135401),(1589,311992929976338370547801489474),(1590,3691298835),(1591,67076048461901),(1592,123708011618466),(1593,292763115857453076),(1594,14315123789751604518916),(1595,981897982155816976),(1596,123709353525384),(1597,117571946960034927953240108),(1598,69825498415133),(1599,69825901371479),(1600,6509797393),(1601,1144000076923781217),(1602,1144040757645729877),(1603,1153045214564819101),(1604,9371648620261259493429),(1605,140203236532443),(1606,136904834859108),(1607,2576128491667288936085707345477676),(1608,15905841212),(1610,119311306784854),(1612,252559716987521837668862312452),(1614,631425288912419899384035377314),(1615,136903760986196),(1616,1026913079789002789),(1618,140203236565185),(1619,1008926177124515936),(1620,126459139006569),(1621,122105418783588137889505312),(1622,468427693399597124),(1623,572013781216305199),(1624,454892702778335252),(1626,463926292661051433),(1627,1067474069576982676),(1629,468427692258435089),(1630,66527366406229),(1631,69824827506767),(1633,66527232188501),(1634,119687567288493311217205314),(1636,5054876286294543351825),(1637,1035933475532513344),(1639,8117526774614708363397),(1640,9076870067985173766183),(1641,123709353427077),(1644,468400752277356561),(1645,66526292647977),(1648,1076487319165960318),(1649,4021858607171692167176),(1650,4685936901221664596009),(1652,454896551270432809),(1653,463922444504588329),(1654,55531914207237),(1656,463904850171043881),(1657,3837386668332997222408),(1658,17614380569785721819540063253036343300),(1661,436900846203306001),(1663,35738289086512),(1664,9408843893572164190248),(1665,140203236565190),(1666,7248502869),(1668,572010485164728400),(1669,2576128490155799620174094575067180),(1672,53332622925904),(1673,815218059786330197),(1675,572024229798355023),(1676,69825901322327),(1677,1153058408905801936),(1678,29140413947945),(1679,71335183677954199131553924),(1680,3837377666631099293704),(1681,105007722962976),(1683,4464575992130506661895),(1686,2150098843603716459575852614696964),(1688,7248240693),(1690,14905541226988472623148),(1691,89618654216292),(1695,69823350890549),(1696,14610298739071461736514),(1697,11207688247),(1698,382836208453361669),(1699,50582702825532),(1700,8486204891529061244949),(1701,238715522013962260),(1703,1153061709118496958),(1704,8486511172590022500448),(1705,125355600846953),(1706,9371981909726180876393),(1708,126451958226998),(1709,1098977826559041693),(1710,1013430876934627473),(1711,8117526762517462917253),(1713,125358352932996),(1714,32989308690452),(1715,3099179116718851145732),(1716,25389656068923176257732614),(1717,6308945939),(1718,28412966872730374338822148),(1719,571987392802971689),(1720,1153058410315030697),(1721,56630687752233),(1723,56631157809239),(1725,981900731069595780),(1727,131398552559703),(1728,118780872923779590154469442),(1729,62871780490838325389918353),(1730,860240859504279581),(1731,2150175605558518093897895155974188),(1736,97926828761958442332684358),(1737,118780872779649556926545964),(1738,144297005566904261862805316873531551170626),(1742,1026926276277772352),(1743,8486529200182671515712),(1744,1144040757646008425),(1746,17614360195767043992805522884022910980),(1747,554003234286264407),(1748,609138438938087832522307698696),(1750,4685936918815998222391),(1751,53332622417937),(1752,1144006668691431464),(1753,69825297080375),(1754,851233660249382929),(1755,544994385696464934),(1757,140204444418217),(1758,1112493574183149725),(1761,1117018063188598870),(1763,4649056922774018572317),(1767,123314344747336098625716290),(1769,864757655888633920),(1770,9002826357364987797565),(1776,127556302217379),(1781,35737819324452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac5d28877058d 0x2a8a08ac3a5022a 0xc4c3a741ab8b6e 0x7ee2188d0883c3) (w 0x8c603182d501cd 0x8c406980571065 0xdde0058d7a858f 0xe9655185bb1671)) (q (w 0x2824053802b183d 0xea611587488057 0x10e63cb828d0e29 0xd4a16bc39b05ad) (w 0x2e8453b43bd877a 0x12e609b8c4488fb 0x13ce38a8ac30f2d 0x107e110841f04b1))) (q (q (w 0xe1e14883870bf9 0xdac44180c3047d 0x180a061c28d0442 0x146e488823f07d6) (w 0x261228fc2b318f5 0xf142f945238906 0x20ec23582a31846 0x1d5c19884150a46)) (q (w 0xa151c62b022a 0xa8c180870913ae 0x2c0a291c3d7082a 0xa8400145659742) (w 0x7845dd87528ad7 0xe843a787550a46 0x172c316875117aa 0x7845dd87508af3)))) (q (q (q (w 0x258437541e18e9e 0x205c158849b01d6 0x15e43af862d127a 0x7843aa4579888e) (w 0x1c242bc875283c3 0x15e439284208af3 0x1e2c5da85f28af3 0x18b420785b7873a)) (q (w 0x21f43a345cd8af2 0x22c316898104ee 0x31c400184210e12 0x1c942e6874f0af2) (w 0x17365ac80028af3 0x1a9a2eccb6d0005 0x302c31d86b30a86 0x164c2f28081010e))) (q (q (w 0x30242ff887d0c06 0x2042300c2210526 0xa4c30085ff0b26 0xe3c4a54607888e) (w 0x186e14986010bfe 0x1d643a586070989 0x2c6c42546078e4a 0x189c30387570d0b)) (q (w 0x181e3af87510e4a 0x28a2345c9890005 0xa6c4cd86ab8422 0x294c2fb85a90b5e) (w 0xb44392846b0c4e 0x17de30387090ebe 0xa6c30185631385 0x189c5f5821b04ee))))) (q (q (q (q (w 0x12641da83c10dd6 0x181c38487250bee 0x1d8c11e45f78ebe 0xa84001822110fa) (w 0x2643bc42a184ee 0x1d3c39282a11452 0x10c43a887090982 0x1d7c30385f7087e)) (q (w 0x19d441783448543 0x1a6c00089290666 0x443487b08003 0x11c42488cc506a6) (w 0x10cc21f84430542 0x1d643a587510bee 0x3402000c5790eba 0x16cc1ff42a1891a))) (q (q (w 0x43a344c18b42 0x12b42428aee8003 0x168462045b38956 0xf9c000883e8bef) (w 0x17cc24084a68c0f 0x2e8c2d983c515de 0x18a430385b68b67 0x181e3af80010ea6)) (q (w 0x19d63a780830ea1 0x1d4c2bc875d0c0e 0x1ec3a840018002 0x124421146078e9e) (w 0x357c3444423876e 0xd7e1af8d348d67 0x1d72364c3cf00ed 0x2c32367c757022a)))) (q (q (q (w 0x323a385c2870cce 0x11440748a5b18c2 0x205a393c37508f2 0x235444187271b62) (w 0x178c0018287161a 0x1d243af84191492 0x18c431285f30dd6 0x129425383cb07a2)) (q (w 0xf9c41f87590e96 0x2262393c75315de 0x36c43a4474d904e 0x1d7c2f988170f16) (w 0x1c9c23584890906 0x1c9e3a983e7107e 0xc023b1c0a50005 0x29dc2f947938c42))) (q (q (w 0x158c5db86149023 0x2f2c30f8db09033 0x2cbc1fd845f0e12 0x247c6ea85ad12ae) (w 0x2d642d38b9517ae 0xf9c2bc87490826 0x169e42c80030b82 0x207e14384471265)) (q (w 0x264417c8eb0d11 0xd5440f88598e12 0x104c2bc874906b2 0xd641aa882e90d3) (w 0x20da417c41300fe 0x1c2422380810672 0x445ca83d5105e 0x1d643a5886900fe)))))) (q (q (q (q (q (w 0x170408a875706d2 0x269c3ab43398826 0x14141a3482f822a 0xc2c18f83310eaa) (w 0x20ba18fc45f07f6 0x170403f8b9507aa 0x26418f482f8826 0xce4417881f0e12)) (q (w 0x4543ab85790e92 0x216218fc7510826 0x169c209831f01da 0xd641aa85790e92) (w 0x1d7c62b82fc863f 0x4543ab8331116e 0xc7c3a7843f0ea2 0x4544e9875685fb))) (q (q (w 0x25e04b8002863f 0x30b219cc2871265 0x207c384435980fe 0xd643a7885b0132) (w 0x1d4403f85790e92 0x207e30f89fc8b4f 0x1d7c417caa70e8d 0x24bc3af483788d6)) (q (w 0x17cc246883690b3 0xbf42bc8749084a 0x104c16580aa884b 0xb2e00185c10e4a) (w 0x16ec2ed84cd1671 0xac41c83fb0b5a 0x1704209802b90ca 0x170401544cd8006)))) (q (q (q (w 0x20de219849a8057 0x20e61ea846b0811 0x104c3a885c107fa 0x2d221fec5a7084a) (w 0x1d3c08a87570542 0xa863a882fd07fa 0x187c2b08d230c31 0x15e43a4891d0be6)) (q (w 0x111c384843f0e9e 0x10962cd838687fb 0x227a42dc4130405 0xff43af893d1b62) (w 0x4543ab85790e92 0xa8417e84cd0ea2 0x10fc3a784310b4e 0x1336587885e87fb))) (q (q (w 0x17cc2b980290f69 0xfec10186890d66 0xb2c37582330826 0x1c242e083fd01de) (w 0x10c421f84470e9e 0x169c17e85790e92 0x1a241e485f08597 0x3b438483fb80ca)) (q (w 0x15e43a480ef0dd6 0x39c0d7806e87fb 0x1d7c2e5881e81cf 0x66c3a38267174e) (w 0x6be2bc87490e4a 0x6cc018830b1775 0x34c0738063035e 0x1bac392804700a2))))) (q (q (q (q (w 0x1a243a887090166 0x3b42f980ef0e9e 0x216a069c5790e92 0x17cc06980e78b82) (w 0x1d24076870907fa 0xa842d382fd0af2 0x39c18f874e81a7 0x1d42073c5f30ea2)) (q (w 0x2aa434441af863e 0x2e2218fc0030156 0x24f45f182b10c3e 0xc7c2bc87490936) (w 0x39c0d7874f0826 0x34c16585a705fa 0x187c4f7861281cf 0x126c49e85cb0ac2))) (q (q (w 0x185a0d7c5790e92 0x172c2f6861f1b0a 0x17cc42c85790e92 0xea43848751035e) (w 0xa8416580d301ce 0x24da069c57905fa 0xe2c34440a5814a 0x2c414d82a70376)) (q (w 0x16439280d501b6 0x354051868881ab 0x1ad206ac05915c2 0x27422c40e78b8a) (w 0x67c33341af8822 0xa0c63082e9161a 0xa8615280028507 0xa093c1270005)))) (q (q (q (w 0x2084001411b8236 0x9361268002854b 0xa153c8130005 0xa64001424b8496) (w 0xa7e14f80028533 0xa04fc09f0005 0x91c001424f849e 0x2860508002848f)) (q (w 0xa04dc09b0005 0x170c00140a7814e 0xbf62e480028597 0xa18fc5c70005) (w 0x8cc15641218242 0x8be1178002855b 0xa14ec29d0005 0x4a400141238246))) (q (q (w 0x4b609680028253 0x4ca097c233025d 0x8cc12841338466 0xe2e2be800284a3) (w 0xa1fec9150005 0x267c001445992e2 0x15f649580028ac3 0xa2d3c9b50005)) (q (w 0x2734001418d831a 0x171e50d80028b87 0xa2e4cae30005 0x83c0014617959e) (w 0x199e5b98002841f 0xa352c6a50005 0x2f5c00146b38f72 0x1ed65f480028d6b))))))) (q (q (q (q (q (q (w 0xa3dccc270005 0x2c7c00141cf839e 0x207e61980029027 0xa410cccf0005) (w 0x25b400148599a26 0x219656a800290b7 0xa32fc65f0005 0xd6c00148339066)) (q (w 0x21a645a800286b7 0xa44fc9f70005 0x2bfc00148b594fe 0x233e5fa80029183) (w 0xa468cdd50005 0x31c400148d7986a 0x11ee23d800291fb 0x1ca0a4c1490005))) (q (q (w 0x19c00140738466 0x2426569800280cf 0xa48ac23317b9 0x288c001491f94e2) (w 0x24be52a80029257 0xa49bc233129d 0x292400149499382 0x195632a80029297)) (q (w 0xa4a7cac90005 0x1ae400145a58b4a 0x255e55480028d73 0xa0cbc1970005) (w 0x6e4001407980f2 0x258657d80028373 0xa0f1c1e30005 0x5c00149679ab6)))) (q (q (q (w 0xa061408002802f 0xa251c4a30005 0x2224001464b8c96 0xc0618080029113) (w 0xa4b6c9a90005 0xe9400142c7858e 0x25c65038002874b 0xa3c9c7930005)) (q (w 0x294001402b8056 0x29611980d48007 0x3563ea81150f9d 0x135418f8105111d) (w 0x18c432b423389a2 0x1cd40f18221126e 0xb5c40b49838f02 0x23f216bc5e30c1a))) (q (q (w 0xb3c37b49898e6a 0xf402183eb0e62 0x14541a483430082 0x1d443d587df0c62) (w 0xe4c29d87c91306 0xaf44c480b5177e 0x1eac3ef82b1057e 0x112416b87c90f02)) (q (w 0x1eac3ef848f086e 0x1cd44c0403d8f92 0x18c401e85ff04ee 0x14ec1a4403d8bc6) (w 0xc4c3ed42cf8726 0xf42a787c9108a 0x1cd412e86aa9303 0x97613b803d0a9e))))) (q (q (q (q (w 0xfd41ed80891a59 0xb6414b898107da 0x9743e487ab0fbe 0x1f7409b81350352) (w 0x260c3a88781027e 0x9cc4ff83ee8113 0x260c3a887c90112 0x216a044c7df0f02)) (q (w 0x9542cd83ef00fe 0x1e0439a8089117a 0x9dc01e854f0f92 0x4fc4b787dc8113) (w 0x17ec48785e104aa 0x260c3a887810112 0x216a044c03d0a9e 0x2c6c179425d812e))) (q (q (w 0x1cd409f87dd05a2 0x18a44c187510f02 0x9ce13b803d0a9e 0x1dac13988bd04b9) (w 0x1cd413b8089089a 0xf42a787c90f02 0x97639a84c48113 0x17fa139c03d0a9e)) (q (w 0x1a8c2f388ff07d2 0x250c09e86431a5a 0x21f404680851a3a 0x9cc11088bd19e2) (w 0x1e043d587df0112 0x2264c187510f92 0x1cd409f8b1b0fb9 0x8442f7899a84e7)))) (q (q (q (w 0xbcc1398259043e 0x1cd4226876b0ad6 0x260c3a887c90f02 0xac401e854f0c52) (w 0x353c3ee42738112 0x16542f08259027e 0x1d443c082730bfe 0xf42a786291306)) (q (w 0x2982139c0890562 0x179c5ff85ff0d46 0x964696813d027e 0x2340428d1d1286) (w 0x1f7c139822110fa 0x1d443e487810f56 0x9dc17842739306 0xf42a7862904e6))) (q (q (w 0x90a044c0890562 0xd22139c08d10da 0x1f9214bc16319a2 0xaf407a43db9106) (w 0x163c1bc84d487df 0x111c30045498a92 0x11c430d84988b1f 0x111c2ff85370b1e)) (q (w 0x20ca29bc29316e2 0x93a2c7c3fd12d2 0x135a2f7c22f053a 0x10441e646018b4e) (w 0x186e13d8884879b 0xb1e163823107f9 0x10b6696842d09b5 0x1156240845516e9)))))) (q (q (q (q (q (w 0x24ca42dc597101d 0x10ec124486d8526 0x92644189dd102e 0xa34124844f1105) (w 0x2f94335840c8493 0x11a60d184688cd7 0x1f5a442cbfb13b9 0x68c5e748ff970a)) (q (w 0x25a6083829102be 0x25be2cf85af0499 0x1c824c0c07f0499 0x41c67149838ed6) (w 0x26360a981769317 0x1cfa4c7c3750a8d 0x33943c04991956e 0x8941e149998ea2))) (q (q (w 0x33a41218d35062e 0x1f6c65085450e22 0x1c5404c89150db6 0x214c21884470a82) (w 0x1f7c28a85ff179e 0x1f2416c87510f56 0x1f7408a87e31202 0xf0e14385e31332)) (q (w 0x1e5c39a82051751 0x92c094822f0336 0x27c2e28735048e 0x111c33387d8922b) (w 0x9dc12e83db0862 0x1eb212ec56b0e2a 0x245412e85bb1292 0x2f6458a425d8f2e)))) (q (q (q (w 0x24564b783008ccf 0x1f64095c4150255 0xfcc5b387509293 0xfce11081150fba) (w 0x1f6c536897d0ea1 0x1e04317841507e6 0x1e5c055807f12c2 0x105405543f3882a)) (q (w 0x4ac4d187da9333 0x1fc04a89610e2a 0xfcc4be87511332 0x2c7466486f687e7) (w 0x1d443c0813f0a1a 0x4543ee83f30092 0x32841898c4e9333 0x18bc33389150f92))) (q (q (w 0x4543ee89990f2e 0x940118021082a 0x25243ed80490ea2 0x1e02010c48f07e6) (w 0xfce3ed87510896 0xe92333c7e312fa 0xe961658415013e 0x10542d7862b0601)) (q (w 0x1c5421c89729293 0xe943e489491112 0xb64010841512fa 0x199c1658c150fca) (w 0xf943a840218fc6 0x4543ee898912fa 0x1e5c3c0862f0fb6 0x1f8c09587e30042))))) (q (q (q (q (w 0xe2e594838a8043 0x4d407789d90ded 0x843ec88c917c6 0x1f8c1c587e30572) (w 0x48c5948bae8717 0x176c64f843f1116 0x4542df838b0b56 0x1f8c29580210fb2)) (q (w 0xe96189896c8717 0x1f2447683e58a0a 0x14ac01087d9128a 0x199e3f181150fba) (w 0x1f6c08a83e50fb9 0x1f643f187970716 0x1acc0a448898042 0x16bc2d688890f92))) (q (q (w 0x1e5c1c587db0cce 0x223455141498fc6 0x23b427987c90132 0x167c2d685d30292) (w 0x1f641c587db0cce 0x5263cb87e30042 0x1f8c4768c250f91 0x2cfa1c5c0210fb2)) (q (w 0x13ce61f89150b5a 0xb2c64a809f1ae2 0x22d41f287da8ba7 0x5241c585d30f92) (w 0x1e5c3f181150fba 0x289a0a4c0210fb2 0x36ea1c5c7e30596 0x1afa1f2c7e3193e)))) (q (q (q (w 0x20c445885d38a3e 0x2ee43ed408d811a 0xe2c14383e5169e 0x843ec81490fca) (w 0x5263c087e30f2e 0x85c4238bcd10e9 0xf965d8898c8717 0xe2c38a808b07e9)) (q (w 0xc4c0f1862d0a56 0x1f6439a8c9f087e 0x1f8c3ed81490042 0xe2c08f82c88717) (w 0x14ac51e887507ca 0x45439a82170c5a 0xfcc0a4c7e30292 0xa1c3438c008717))) (q (q (w 0x327c1f2c43f0672 0xf0c42b85250bb6 0xe2c2df80210fb2 0x26021c5c7e30292) (w 0xf0e29e88ef020a 0x21443e48c9f0055 0x1f642188447087e 0xfce3f181490042)) (q (w 0x128c026847d1511 0x2ac14e845f01a2 0x327c2ec82030056 0xb2c0a487350f92) (w 0xc02015c0970fc6 0x2d9c3c042038c3e 0x1f6a14ec751043e 0x1d442868b4f074a)))))))) (q (q (q (q (q (q (q (w 0x1f8c08a87dd0292 0xe2c01580210fb2 0x25c54685168057 0xe963f1838b07e6) (w 0xe9410f8b470f01 0x5243a8802b0fca 0xae3f181150fba 0x17343ed8b070f91)) (q (w 0x221c3f2861f169e 0xfcc10f8781027e 0x1f740a487510716 0xb6421c87e3022a) (w 0xf0c3e443a58056 0x187c5a785cd0fb6 0x14341c583f30596 0x4543ee81490ea2))) (q (q (w 0x220a1d2c3a50fc6 0xb6421c838b07e6 0xae1d287e50056 0x1e5c3f187351261) (w 0x1cd4164438b8056 0xa7c39a87e30372 0xe2e01587970716 0x1e0429285830fb5)) (q (w 0x1eac3ef862d187e 0x843ec81150fba 0x1f941c581490ea2 0x1f242e08c9f10de) (w 0x5263f1802b0f2e 0x524045844110d9 0x8601087d90716 0xac3cb87350841)))) (q (q (q (w 0x8601087150fc6 0x22f2015c50102fd 0x1f92045c1cd03a2 0x31443ee4149970a) (w 0x1cd431382f51636 0x5243f2875105a2 0x5263f28735098a 0x91c1c5c12d0f59)) (q (w 0x31621e1c09f074b 0xaac59583db117e 0x20840dd84310336 0x8bc3d68323119e) (w 0xe2c2d385a5049a 0xc7c39a83c304ee 0x6ee12e82d9013e 0x10e212ec2770749))) (q (q (w 0x97616c825d012e 0xf0e0918b290d19 0x82e105895302e9 0x259c24481d90c39) (w 0x4d438a87d902ea 0x96407480ef0562 0xb6417482e3171e 0x1cd410586f70f02)) (q (w 0x25bc4a78b2904ba 0x934117821f0f02 0xf0c091831f12c2 0x4d442287e483b3) (w 0x95c12c87dd0572 0x2584126821f053a 0xe2c18f81d90f02 0x1eb420b881283b3))))) (q (q (q (q (w 0x1e5c01080890ba2 0xe92105c1bb03b2 0x7643cb80970ad6 0x23a453e85fe84bb) (w 0x11bc24f83bf0bc6 0x1e422080eb08ea 0x843d587df0e2a 0x1f2425b825d0fb2)) (q (w 0x1bdc01081bb0112 0x7643cb81490416 0x4fc12d40798f02 0x263a075c2b9188a) (w 0x60c6238d31021a 0x1e0430281488377 0x11c43a141498f2e 0x1d4c1d487090936))) (q (q (w 0xa4c38641d98ea2 0x97644187f08417 0xdda14ec8791019 0x16ac549437787c6) (w 0xe9643f84d48717 0x7621dfc28710c1 0x1d2438480ed0e96 0x2e422381d98ea6)) (q (w 0x11cc05d43c3891e 0xd7e1af82e487b7 0x1d2420886310b6d 0x1d4c43c80ba87c7) (w 0x1d643a4800107c6 0x16ca05dc7090e96 0x20fc417875f0c4a 0xf9c05d8aad0ea6)))) (q (q (q (w 0x116c6ae40bb8e12 0xea4441877487c7 0x357425584310c62 0xf1e1e383e3090e) (w 0x342a1f1c6251701 0x1d7c441844f0876 0xb940fa82b107c6 0x1d241d480e900d2)) (q (w 0x1c241c6874b0eb2 0x18c44bf80ba83eb 0x1bac0fa8751078a 0x121c5be41f5878e) (w 0x1c9a0fac1f508b6 0x10440fa8751091e 0xf1e01a864283eb 0x423980b90175))) (q (q (w 0x18e205dc1f50ea6 0x1c24152856b045e 0x11cc40b82b10176 0x1d4c39287490002) (w 0x204205dc2fd03ea 0x1ed42c7805708be 0xa963928833123a 0x7d43a988a50175)) (q (w 0x18c0c781e687e7 0x1ed415282d50ac6 0x27c1f986eb0e4a 0xf0c3848ba70ebe) (w 0x1d4c3a380bb05b2 0xf540f6418f83ea 0x3c19087b100ce 0x117c1a9868906d2)))))) (q (q (q (q (q (w 0x11c43a5875906d2 0x14453b41ed88da 0x186c58243698f6a 0x2a441a9867f07ab) (w 0xda437580ef0d26 0x7040f685f30d12 0x24743a587250eb2 0x186a0f6c46d08e2)) (q (w 0xd0417282e703de 0x3bc349867b06a6 0x20cc152819d0dd6 0x63c238846d03da) (w 0x2e9c1e1875f0e12 0x27c3a380bb05b2 0x1d4c3a587250eb2 0x21ec33d40bb83ea))) (q (q (w 0x1a4c3f083410772 0x1d1c14380ef05ca 0x1d2c3ac80ef0506 0x43a481f50ea6) (w 0x2920c7c0bb0c0a 0x17ca052c45f079e 0x63c37580a507f6 0x296384891d0176)) (q (w 0x30142ff82611889 0xf742198289101e 0x1d2c3ac833b0e9a 0x2a7410a8c290176) (w 0x1d7c0fa87530bc6 0x2940fa8753127a 0xf0c43c8000814b 0x7d43a980bb014a)))) (q (q (q (w 0x11bc41b40a58ea2 0x2adc5cb886a8177 0x1b2c3688a7b0c7e 0x63e2fc8547084e) (w 0x2b720f6c08b0c19 0xe4455641ef88be 0x17fc2f2849f0192 0xc2c12040c9888e)) (q (w 0x97c0d4818e83eb 0x240421f88e9153a 0x1d4c0c7c5e3102e 0x20c291875c8353) (w 0x1d4212fc0a50e9e 0x986052874f16a2 0x4543ae80a50ce9 0x1d640d482610eae))) (q (q (w 0x2943a784b70e96 0x1d3c41d87508353 0x1d7c681832b014a 0x6a613087570352) (w 0x264a065c3910195 0x22020e1ca250386 0x2cb2130c7090752 0xa26052860709ba)) (q (w 0x150448784fb1249 0x12d42e784d10e8e 0xc2c18f82890eae 0x43a48bbb07ca) (w 0x1d4c239893d087e 0x6a430380830a02 0x6052874f0ea2 0x1d442e5862104bd))))) (q (q (q (q (w 0x43ae80d30ea6 0x1d4c151874e8353 0x294000875d01a6 0x1d7c2f182610ea2) (w 0x43ae85790352 0x1d72000c0a50e9e 0x2943a780830546 0x15544ee40d38ea2)) (q (w 0x884604808c8353 0x2fba046c2870672 0xdfc214425f8616 0x9e2130c4630706) (w 0x93a13cc2e7119a 0x229402242898c8a 0x354c28286ce808b 0x2462151c0010eaa))) (q (q (w 0x290c1f642a587d2 0xe3c47b42a5854a 0x7843a942e78696 0x6052800101a6) (w 0x25cc1658b130ebd 0x1d7420a822b18ce 0x113416c81d90106 0x438480a50e9e)) (q (w 0x1d7415186068003 0x29400087490af2 0x209c3f140018ea2 0x34e0968324814b) (w 0x7665b8842d0cf9 0x20c433682b71b25 0x78611080051052 0x3694115c3df134d)))) (q (q (q (w 0x3a40fc42a396e2 0xa8c49641f98d06 0xacc0ec43258662 0xcc444941d9856e) (w 0x7b615f81ec8677 0x454295873d0f39 0x1ab434d8d90871f 0x11e41cc43a98d4e)) (q (w 0x35921ccc3930aa6 0xee613d8a3f07d6 0xd2c1a18011078d 0x4401a895e8787) (w 0x243201ac34b0686 0xae456f43c7887e 0xfae21f877e87d3 0x1e02130c26101b5))) (q (q (w 0xfee3bf83f38106 0x269c07d44298f06 0x2c3418c86a7097a 0x178c6378b7b1162) (w 0x10b659a83d7050e 0x2a1a220c5d10041 0xd4c1af861b144a 0x3bc34980bb0cf6)) (q (w 0x5243f240bb8bc6 0x2ac25187ac86bf 0x78c6e14463813e 0x78e03c80210ba2) (w 0x1e43ed88590041 0x95409f889888eb 0x109c158846f13ba 0x4141d882ef052a))))))) (q (q (q (q (q (q (w 0x91c3c0821f0422 0x9dc2a188c1031a 0x1f7c5b8888311d2 0x1e43ed81e30e6a) (w 0x73c000809f05fa 0xb641af84750f92 0x219438a41e3891e 0x73c03c8431088e)) (q (w 0x78c24784750f92 0xf4208846283c7 0x841af81e30fb2 0x5fc000403d85b2) (w 0x78e10882f482ff 0x92a231c22f0421 0x223ac5a30b72 0x48c000447d842e))) (q (q (w 0x13ee0ad873a897b 0x1ae2140c29f0501 0x9dc5d44517825a 0x15ac63e87208a47) (w 0x20ca2b1c80d04ee 0x15e64b187b51676 0x1b043d4851100f5 0x7c43b86d48b07)) (q (w 0xf43e1858307ce 0xbbc15881290502 0x3f45d4811b0002 0x160e1238a01048e) (w 0x3f408d82171751 0x118c5d4458f848e 0x160c18f81290496 0x118e2c7824701fa)))) (q (q (q (w 0x105c17e818d0421 0x145c2b08ba90156 0x3f42c784630502 0x3f4262418d848e) (w 0x16d41254211848e 0x30343fd42818b42 0x24c40c644638fce 0x23f4108824701fa)) (q (w 0x2d720c6c24701fa 0x18bc05589150046 0x63414f8b9d082a 0x86c07282f48423) (w 0x20c3a040e59892 0x1044036820f0c2e 0x1b6108803d01ca 0x31e420889570099))) (q (q (w 0x20c3a088fc81cb 0x83c39988fc841f 0xf4108806d01ca 0x1d04338406d8c62) (w 0xf40418299053e 0x10545c5891481cb 0xe242b7420f973a 0x3f4091817102da)) (q (w 0x2ec42b74123853e 0x11ec3d4416d9bc2 0x5b40b982f50592 0xa7c05586550246) (w 0x1b4318820f01ca 0x1ccc3384123831a 0xa7c07281230822 0x18c4107818d0532))))) (q (q (q (q (w 0x814425406d80da 0x6343a080e58ade 0x1ec5bb84c48247 0x48e302803d0246) (w 0x48c08a84fb01c9 0x26dc39d4123831a 0x11ec399416d82b6 0x5c4072818c82e3)) (q (w 0x158c3f740e58246 0xd6c16481e28247 0x6e20b9c07b0a22 0x78e08a84fb0592) (w 0x14040008de10ce1 0x78c091807b02e6 0x63414c829f007a 0x2572072c0e500da))) (q (q (w 0x3940b8856f0592 0x189c072c18d053e 0x73c339888282e7 0x634036856b04ee) (w 0x2c943b78ad683c7 0x1c342b781c10a2a 0x110c21981710e3a 0x4546843f088e)) (q (w 0x6342b58b7103c6 0x48a0b8c03d08e6 0x1b430281710c5a 0xaa0b8c18d01ca) (w 0x1b1417f80490242 0xf40e786270fae 0x63407282ed00da 0xc2c43f82328057)))) (q (q (q (w 0x24041f684b50b2a 0x1c8c0918c691aaa 0xf41eb856b04ee 0x39403686270a02) (w 0x78e0b8802b031a 0x78c03d86270245 0x19cc01e80e500da 0x1f5a091c18d0ad6)) (q (w 0x5c407281230c4e 0x15fc2bb8c368247 0x4fc64180171006 0x1b1412c84a3026a) (w 0x1ad410f847b0ad6 0xac00083e7003e 0x169c0c680e50f1e 0x48c0b883e7003e))) (q (q (w 0x5e072862d02e6 0x216a015c62d01c9 0x8d451a84eb0c12 0x4fc31387f10662) (w 0xf407287e91aa2 0x1fbc3c181cf0002 0x48e03680170056 0x5c623c839313c9)) (q (w 0x68c0d38cd90751 0x22644ee8bfb0a8a 0x5ce28a83e702e2 0x69c09c825302bd) (w 0x10145fd85450346 0x14ec44c8ad713ba 0x10c421d844f02e6 0x178c28a8883179e)))))) (q (q (q (q (q (w 0x13743f586270fe2 0xbf40e780010246 0x1c5c072827716e2 0x70401e87830ad6) (w 0x1fbc0c687370ade 0xae03680170056 0x1f2c226862704b9 0x39400b87170056)) (q (w 0x6342b5827700da 0xae0ad88fc802f 0x1f5a036c15b0989 0x2dc416c806d07b6) (w 0x27c3e587d110a2 0x1b601e802b002e 0x56c0dc84590591 0x368403d40e58c5a))) (q (q (w 0xd6400b4123901a 0x1fba0b9c03d00da 0x1b40728173197a 0x2912015c03d0056) (w 0xf5c00b809700fe 0x1fc17d803d0106 0x1b601e8017012e 0x1b603686a5002d)) (q (w 0x1b408a84fb11f9 0x27c60687ce81cb 0x3943f4803d002e 0x5e03681150056) (w 0x13ec00b84c51005 0x5e015806d022a 0x1fca015cb830001 0xf5c08a8b4f132a)))) (q (q (q (w 0x1b62958000807b 0x45427d89cf1739 0x5ac3f940e58b96 0x98c07287e9169e) (w 0x188c27d803d0e36 0x1cbc5ad403d822a 0x13ec1688a1f0c46 0xf601e83d7022a)) (q (w 0x3961108b670001 0x5ae1eb89d7002d 0x1c5a0b9c97d0001 0x13ec210418d8842) (w 0x73e38681b9822a 0x78e08a84fb0cad 0x32220b5c16b039d 0x45427d8c0d0842))) (q (q (w 0xf600b803d07ae 0x25f421089470e2d 0xf400b811509f6 0x45427d818c839f) (w 0x5c1eb89d7007a 0xf431781e2807b 0x454072871a807b 0xf5c0b581cf13ae)) (q (w 0x1744010803d002e 0x39662d8000807b 0x161c47982b10361 0x30a42398551102e) (w 0x25f410b8c9f0f96 0x18b447f8a3d0a56 0x35425b80e5007a 0xf4220877f0ba2))))) (q (q (q (q (w 0x5ae2398cea81cb 0x85c08a84fb13a1 0x1f2c0b580010636 0x16fc2d587d7173a) (w 0x1f341d08b4f0a4a 0x354316844101ca 0xf601e877f0ba2 0x43444784210e35)) (q (w 0x30fc3c38c8d0442 0xb641c7862d0002 0xf408a84fb002e 0x1b1c4a186c081cb) (w 0x28f4000801713b6 0x30fc2928bd50826 0x1c620c6c03d0c5a 0x634149820b18b6))) (q (q (w 0x30fc00080210a4a 0x5c3168a3d0372 0x39401e84130ba2 0x39604c83cc807b) (w 0x63614984470c05 0x6920bdc17b0001 0x15045e78d310476 0x1fa46818b450fe2)) (q (w 0x1fac5b8832b0662 0x69608687e7020a 0x4343f385c50816 0x2c6c47141b18f96) (w 0x189c681855b126a 0x3e45bc41b98a32 0x28a20e7c7eb0fe2 0x1bca0f1c7371636)))) (q (q (q (w 0x167435182058a86 0x5140c5840506e2 0x1fc40e785e3065a 0x1b7c5b387e903c6) (w 0x311c3cc867f04ee 0x2dc45e183b11162 0x88468e85150fd6 0x1e640dc87f08317)) (q (w 0x57445e81d907de 0x281402f87e902b2 0x171431a81a50d32 0x6c43f3859707be) (w 0x34740c5810b021a 0x2dc403d87cb141a 0x145411087370fd6 0x189c39b868480bf))) (q (q (w 0x24841cd8c448317 0xb5a0d2c5951246 0x3820d8c4370892 0x1ba2070c48d18b2) (w 0x20c37a41cf8646 0x292a0ecc6f70e06 0x5c20f1c54306e2 0x10441ce4171865a)) (q (w 0x84628c84fa841f 0x18210bc11509f5 0xde41bf80150822 0x85c3a040618606) (w 0x15b461b84fa842f 0xc0c07f8309092e 0xc9c1088061064e 0xc0a10dc0610606))))))))) (q (q (q (q (q (q (q (q (w 0xeb41b342118422 0x104425684ab10e6 0xc0c07f821109f6 0x184193821b0c62) (w 0x844648849680c3 0x846181872d0202 0x18618180610029 0x1843d48083042d)) (q (w 0x20da030c3030f5a 0x14846f0421b8836 0x1b82119c4fb002a 0x9dc19389b903de) (w 0xa4c00683e717da 0x144403086d50e22 0xc2c36082330002 0xca401e87c308f6))) (q (q (w 0x1b0a12ec303002a 0x45e781010342 0x150452f80ff0a2a 0x140412e8303092e) (w 0x18f207fc303042e 0x1b543d4843f0bc6 0xc2452f825d00c2 0x68611980008203)) (q (w 0x3fc08087c30a2a 0x14040b685010606 0x2d1427d40ff8606 0x40621f881b0a82) (w 0x1fc006838304c1 0x30041fa82770526 0x1ea421f8101063e 0x18436a8a5f0616)))) (q (q (q (w 0xf0a080c30304ba 0x8dc1a9813900fa 0x2f3c22184330846 0x178c1bd854111d2) (w 0x13ec23d8d370db6 0xbe435d84b702b6 0x1b540808a5f0616 0x3fc181825d00c2)) (q (w 0x85435080cc82db 0x217c353834b0686 0x34c422184330846 0x1ddc1bd854111d2) (w 0x34dc36d80010bc6 0x56c27d823308f6 0xc2c17c86bb02da 0x40425b80ff14be))) (q (q (w 0x18436a825d0606 0x336312853880c3 0x39a07fc0a311d5 0xbf44b840e786aa) (w 0x56e20a87928203 0x2ff20b6c0090ac9 0xc7c30042178a62 0x8de14388d08467)) (q (w 0x226212ec5551389 0x14c453d42618a66 0x70e0e381c28533 0x1b92051c0a301c1) (w 0x140c1a740e18832 0xbb62d68a98853f 0xda217dc5e311a9 0x143c17342ff8012))))) (q (q (q (q (w 0xc0e19b839885cf 0xc4207bc10b01ed 0x143c52043118a12 0x68e0d18a7a8637) (w 0x210ec3510439 0x83400042098412 0x47608e8000841b 0x208dc11b0001)) (q (w 0x14a400041fd83fa 0xcde29380008653 0x21a7c51d0001 0x86400043518a42) (w 0x59e0b380008433 0x2100c2010001 0x5bc00041ff83fe 0x12e025800082df))) (q (q (w 0x2024c0490001 0x53c00041218242 0x47e08f8000829f 0x2092c1250001) (w 0x5dc000416982d2 0x5d60ba800082ef 0x20bec17d0001 0x5540a8400182f2)) (q (w 0x4c60aa813082a3 0x132097c155025d 0x14cc132404d82aa 0x5e62988ac682ab) (w 0x2f3a075c22701d5 0x135a132c2911316 0x21521acc31f097a 0x4ba1adc4311276)))) (q (q (q (w 0x4be26b84d1036e 0x135a0dbc5550c15 0x1eb21b3c3370b8a 0x4d41b4c6c11356) (w 0x8bc2e4846486e3 0xde62088deb00ce 0x1841bc8deb0af9 0xd8c1ab8307020a)) (q (w 0x23a21bcc0fd0336 0x340c2a086c506b6 0x5c09985c5103a 0xc2403083790d86) (w 0xd8c1828307020a 0x22f21adc0fd06ba 0x37ac361837993e6 0x4140d9811b0d8e))) (q (q (w 0xd6a0d9c167026a 0x5a60d98169029e 0x1b0c1bc82771161 0x12f41b841b39bd6) (w 0x4140b486cd0366 0x5a63638167026a 0x12c32383b50af1 0x31dc36388250367)) (q (w 0xd5c28483311176 0xd6e07e835d06c6 0x98a1b8cc510d8d 0x1b0c006862708fa) (w 0x1eb21bcc2870526 0x111c6b3437f934e 0xe3e03e89190713 0x21f4458811306fe)))))) (q (q (q (q (q (w 0xdfe1f3822115f2 0x1b541b886c706f2 0x1b1c62d81b28727 0x11943d688bb18ee) (w 0x1a2c00b80670d86 0xd5c18380610726 0x1b54284835d06c6 0x28142a089e88727)) (q (w 0x11941ad836709b2 0x1a2c00b80670d86 0xd5c183830900c2 0xcc42e2850906c6) (w 0x1b541c986c10f5a 0x300c1438a1486b7 0x1644636808b08e2 0x8d46758cf11a3a))) (q (q (w 0x14fc1988a05027e 0x29ca11ac2210a12 0xd6c11a836706f2 0xc2403086bb05f2) (w 0x1b043d686d50c0a 0x22ac121435b8726 0x99c1564399861a 0x18c4156c2f705ea)) (q (w 0x148c30143a184d2 0x3404c84010862 0x11f41d086d5031a 0x1504183870b0d86) (w 0x134407e8105023e 0x1842e2833706ce 0x11cc3d640fd8612 0x1b0c362847d052a)))) (q (q (q (w 0x1b3214ac28706f2 0xc14184839303e6 0x10040fd87ac86cf 0x1eb20fdc0610b3e) (w 0x7ec27a85511852 0x7ee18283070612 0x1b042a88c5f0f59 0x77c5e743798d9a)) (q (w 0x16242a084e71a62 0xde446e863308fa 0x1b342588d17036e 0x3204006809903f6) (w 0xbe41b386c50bc6 0x1b0428785d10d76 0x123c1ab83d301fa 0x77e37083c106ba))) (q (q (w 0x9fc14a80e110bd 0xd5c03086bb05f2 0x2ba40db882d06ba 0x178c68b84b10a1e) (w 0x3f436083930d8a 0xdfc36340e1891e 0x3f436086cd01c2 0x15c099817e81c3)) (q (w 0x2640fd83b500ee 0x8640258879001a 0xd441b381df0d8a 0x123c07e86c101c2) (w 0x1b0c5d986e080af 0xa4c0f4847d0432 0x15c36a8269001a 0x1b32070c0610342))))) (q (q (q (q (w 0x189419284c11366 0x283c3ff807f0912 0x1aec06182211756 0x218c3d686c700c2) (w 0x1044134800d0a1e 0xd7403080570daa 0x1b040d0835706c6 0xc440aa40c381fa)) (q (w 0x205c4ee81ed089e 0x1b1411085e31106 0xa4c17c82d10d8e 0xbd40ce87ad0562) (w 0x30c36186310742 0x1b54134800d01c2 0x15e03081a100ae 0x1b52061cab70289))) (q (q (w 0x104400d880b0712 0x2244121859b044a 0x43467488410e22 0x22ac1df40e187ce) (w 0x41426c85410d5e 0x38436085c50732 0x1b0c00a8287060e 0x15c28a830900c2)) (q (w 0x5ac11a40fd8f5a 0x1b3435d82f90d8e 0x1842e2812f0a32 0x4ce3d680570612) (w 0x8fc6a5810b19e9 0xffc149807f0486 0x1b541348411001a 0x1b3418383310266)))) (q (q (q (w 0x1714097851909f6 0xc2403086bb05f2 0x4be3d680570a2a 0x1b0402b85151081) (w 0x341498411025e 0x15a006c06104d2 0x76c0a8413386e2 0x2c6c27f82f302ab)) (q (w 0x1b1467086270b9e 0xd8c1ab83050612 0x150c2138260836f 0x165c26341db93d6) (w 0x76c62285f9197e 0x76e10a8c29043a 0x173c2ad8c55152d 0x76c36281b70c4e))) (q (q (w 0x9dc14881330d9a 0x3436a80e1188e 0x1eb428a86bb05f2 0x4bc360810d01fa) (w 0x1c040af400d80ae 0x13fc09a8c6d02c2 0x1b1436685cf0ab6 0x1aec17c8ba718b6)) (q (w 0x41412340578612 0x28fc28a830500ae 0x1eb436380670862 0xffc20886d50d86) (w 0xbf400b8015060e 0x15e030800d013e 0xd6c36089350d99 0x1b1c5d386c500ae))))))) (q (q (q (q (q (q (w 0x1eb41ae84110daa 0xbf400a830707fe 0x5c3618061013e 0x2a40374057801a) (w 0xff4068820700c6 0x1b0c45d8c7700ae 0x119436a843106ba 0x10441b1835700ce)) (q (w 0x5c00a830707fe 0x184006809f05fa 0x1b341a881f280af 0x220c36286c706b6) (w 0x10c420883050612 0xc1c1ff805700ce 0x5c00a809f05fa 0x1b32031c00d00c2))) (q (q (w 0xd6c08d816912d6 0x8dc3628247045e 0x18c3638ba704ee 0xffc20886d500ae) (w 0x543d68307060a 0xbf400b809f0d86 0xc2403083e7001a 0x563b686d4801b)) (q (w 0xa340478b4d0069 0x22cc600810f00fa 0xc4c29e83d911de 0x1eb201acaf1087e) (w 0x343d4851500f6 0x300411d88ee80af 0x18e189843f0a7a 0x343d48cc30f59)))) (q (q (q (w 0x340c60686c480df 0x1bc36085090d9a 0x343d487ad00f6 0x5402b81a1060a) (w 0x6841ab836306ba 0x18a006c00d00ae 0x175c36082cb0a0a 0x1b142e5861f169e)) (q (w 0x1ea43d68331116e 0x1b40b986d513aa 0xd5c18386cd00c2 0x1f0c08a84fb06c6) (w 0x2d3c3604015801a 0x10fc45b8c570d8a 0x1eb436a87a90662 0x45436684150826))) (q (q (w 0x1eb202bc00d0f86 0x1b5436286c7174e 0x1b0c2ee862b0c3e 0x15c00687c3007a) (w 0x15c292836880af 0x4543668015027e 0x80a006c00d0f86 0x3436340158b96)) (q (w 0x15e2e58c20801b 0x692030ca250d01 0x95c12d8227039a 0xe4420d8b4080c7) (w 0x18a037c49b093e 0x178c15c89210fee 0x23e17e824e80c7 0x12ea070c2190d91))))) (q (q (q (q (w 0x28416980df0542 0x253c2b4883281bf 0x1e7207ec0a1054e 0x5fa097c115007a) (w 0x8040cd4133841a 0x10fc3574169841a 0x2e005800c8343 0x334a0d2c8270f0d)) (q (w 0x9dc06b41b78092 0x76e2888912839b 0x245a015c6270055 0x4961a784b5024a) (w 0x77e180809f09e5 0x26e04d8121048d 0x7ce03f887d013d 0x8dc0f989db1545))) (q (q (w 0x1b44a285ad0b5e 0xf9c3c1803d0f32 0x1b520f9c4b70b82 0x1f9c194894513b6) (w 0x25c44b41f383e6 0x1f2c08a8c3883f7 0x5ea0f9c1f30407 0x80a103c17f13da)) (q (w 0x1e0a0f9c1f30826 0x4543f481f31ae6 0x24844ad831083e7 0x1fbc2f187830572) (w 0xc444a6420383e6 0x1fbc3c180b50662 0x80c3cc801703e6 0x80e0f987ef0a12)))) (q (q (q (w 0xaf413f89f91805 0x87611085e31b66 0x1fbc02fc05f0f05 0x49436a423783e6) (w 0x1f2c10187e9046e 0x4941088358846f 0x84600b84b5069e 0x58a11dc2b910a5)) (q (w 0x145402181f70972 0xf242f886d4852b 0x1be40f78ca700ca 0x9ec38b8669052a) (w 0x84411d8277051a 0x213c490895b08f2 0x5c04f87990572 0x1fac3d787cb046e))) (q (q (w 0x1e0c10187e90bc6 0x1c5a108c1f30fde 0x9dc14684311342 0x70417d85fb0336) (w 0x89c33f892b02f2 0x11dc09c8353043e 0xae4427895b03f6 0x1cdc3d780170f32)) (q (w 0x1fa425a84b70fd6 0x178c63783e70406 0xf5c65f807b0a02 0x7cc3f787830422) (w 0x2dec10e86a88273 0x4e405a81ed030a 0x12dc10883d7197e 0x80c2f187eb0f5e)))))) (q (q (q (q (q (w 0xc5c26541398f06 0x1f9c45484db0226 0x19f410187af0272 0x178c0f686790cde) (w 0x44e3c180b50fd6 0x28bc5268c8f1ad9 0xa4c0898a6d021a 0x7b428785fb179e)) (q (w 0x1ebc05a87eb0bc6 0x1fbc3c181390fce 0x323c0a2411383e6 0x19fc36f85e30a86) (w 0xbbc0fe819a82f3 0x1b5415880b100b6 0x283404c81cd01b6 0x1f2c08987171062))) (q (q (w 0x10c45df82770526 0x1cdc0bc85fb179e 0x2d409c87e70fd6 0x1e642f181ed0442) (w 0x1e0c10187af07d2 0x11e429d840c8227 0xaf441841138226 0x44e3c1811302f3)) (q (w 0x44c00b80630f31 0x80c3c181390fce 0x4dc53c87e68227 0x41408d812903d6) (w 0x1fc439b82471066 0x7cc3f781c10226 0x4e651b82e28253 0xadc0948717051a)))) (q (q (q (w 0x25943e541298f06 0x61603f809f012e 0x9dc3c182b70271 0x20c2094c1850252) (w 0x4a43c18139856e 0x62c3f841298f32 0x14244df41858226 0x7243f481f30fde)) (q (w 0x44c3f8818b03a2 0x88457a41cd8252 0x4a43c187e9002e 0x1fc4094818b039a) (w 0x6c42a41298226 0x1904347401d803a 0x21f413f80f6839b 0x9fc6b241fb90aa))) (q (q (w 0x5c62887828407 0x1fc20c2c1850fd2 0x6160c281130056 0x5f4108c0490019) (w 0x130a11bc501043b 0xd1c4bc81d71506 0x4140ba80390692 0x94c15141d78662)) (q (w 0xa5609086d484a7 0x75c6f5821102ea 0x1f9c3f484b115d2 0x44c3d7833706a2) (w 0x1ec0c287990f06 0x8740f987ef046e 0x1f9c4d587e883af 0xa5210ec33706a2))))) (q (q (q (q (w 0x1e640bf81051bd6 0x4d410e8211030a 0x21a20ebc78303ae 0x1cdc0348717124e) (w 0x4d437c81850f32 0x59e0f481670f06 0x8762ba85810c29 0xc9211bc0490da9)) (q (w 0xd443f387e90222 0x6411087eb066e 0x1c5c4198deb0f76 0x86437c81e900d2) (w 0x83408987f10e6e 0x6143cc81d70402 0xa5411b817a852b 0x1c5c4198deb020a))) (q (q (w 0x44c3f8878300d2 0x1be40f481850f32 0x1cdc10c820102ce 0x31aa034c1d7041a) (w 0x17c034416783ea 0x1a202fc1f30fde 0x5ee0f987ef0a2a 0x1e04980070ca1)) (q (w 0x75e6368a630dda 0x1ebc42281350f06 0x1ec03481130fe2 0x7cc3f7805f02f6) (w 0x1e0c09f81d683eb 0x1a43d781f50fd2 0x7cc3f7817b00f6 0x298c36c41d780be)))) (q (q (q (w 0x4fc4fa8aa118da 0x44c3d78d270f06 0x7cc3f780690252 0x7d60eb87e702f6) (w 0x24a412d8d210681 0x24c32686530c6a 0xe2c4c3409398da 0x27e4235840b0562)) (q (w 0x4f40038d6b07be 0x1e2e78093026a 0x4d426484af1b51 0x43c531801b0022) (w 0x24c00387828127 0x7d43f485cf0ab6 0x5ec03d81d70fce 0x1fc43f587af00be))) (q (q (w 0x6143cc80690226 0x34b2003c1f30fde 0x1fdc159805f99da 0x165c1ef825904ae) (w 0x1fac3d7859b0b26 0x136a049c1850f32 0x96c2cc834119da 0x4d43768c6d04b2)) (q (w 0x16c42f084ff0fee 0x1e6403487eb0f5e 0x1fc42ad85cf030a 0x1fdc02f413d8226) (w 0x96c4158599044e 0x299c15889f904ae 0x1024195846b027a 0x1fac3d780930816)))))))) (q (q (q (q (q (q (w 0x1e6403481130fe2 0x2b0202fc783030a 0x24e0f88a850682 0x4f613d828b1a59) (w 0x1a462d805f0fd1 0x904203405f8f06 0x113c353831d065a 0xba42c985e501e6)) (q (w 0x1b8c14585fd0c06 0x265c0af80430232 0x1a7c32c86610126 0x190c31a84db0c76) (w 0x1ec37687eb0f5e 0x1e640f987ef18da 0x340c3f440f3830a 0x135a08cc32b0662))) (q (q (w 0x12d428c81351456 0x22bc07941d7908a 0xc2c0eb87e9027e 0x1e0c17e8069068e) (w 0x5ec03d87cb0232 0x17c3f381f30fde 0x1a5208cc1130fe2 0x1040798135027e)) (q (w 0x1e0c02f87e70232 0x1a408987f102f6 0x4341ba821680bf 0x31cc1df89330406) (w 0x1c02f82870486 0x6143cc812900d2 0x15e0368056800f 0xd9202fc2bb0351)))) (q (q (q (w 0x18341668ad7032a 0x1a62f184b112ea 0x3ce2a28111098d 0x23140b0803b1459) (w 0x9f42f480811a5a 0x43465883b1051e 0xee1108c531286 0xcc4449846b19d5)) (q (w 0xd440a7839e8233 0x58609f890a8253 0x5ee19b84bd09a9 0xa7a0c2c59f1759) (w 0x6564e582cd15e6 0x156c21a88db1939 0x83c259800a8353 0x12a20f9c4111746))) (q (q (w 0x2a0fac4530902 0x25ec1be820d878a 0x156c645835108fa 0xf2c2a6858a841f) (w 0x8de20884aa844f 0x2a004c0090019 0x2e8c25383c508a6 0x2a11bc411046e)) (q (w 0x8dc5d1839d090e 0x1b6a13ec4110483 0x1e5208fc11f0a96 0x1c3ec428f9ba6) (w 0x1dfc03d8780852b 0x30f421f808c853f 0xa8608d8868811b 0xa8e10c804b02fd))))) (q (q (q (q (w 0x2a153cd59053d 0x267404642bb978e 0xc2c0c942a7854e 0xcdc25e8233048e) (w 0x1504185817a8327 0x8ce40f87da82f7 0x1ec153843f00f2 0xf1c0bd83f4854f)) (q (w 0x10fc1f2819300fe 0x5ee15385011952 0x21a4100821102fd 0x1ba0c9c4bd066e) (w 0x1be3d386731406 0xba417284690681 0xa9e1a9867b0c36 0x86c13b809b0019))) (q (q (w 0x12c45738aed054e 0x16f403781930f9a 0x14243d387d10e66 0x1bd40d987128437) (w 0x13320d9c0ef01da 0x13b45b084c30532 0xcc414185bd015e 0x12546b642a78a12)) (q (w 0x1eec29f86470032 0x3bc076877f1bd6 0x14243d387d1054e 0x1dfc0d9821a854f) (w 0x1ccc30287c9054e 0x5ee0bd87cf0a12 0x5ec3ce8509051d 0x6ce03d87d882f7)))) (q (q (q (w 0x5ec3e587e90a12 0x177c22a806a82f7 0x189464386190eda 0x20c4158848907c6) (w 0x123c2148c670ed6 0x194005406b82f6 0x20640098c108437 0x21a44b7894f1612)) (q (w 0x350408280970cca 0x2a6c08185410ed6 0x12c41f88197103e 0x189403c87db0626) (w 0x14243d587df0e6a 0x5ec03587710106 0x65e150883280d7 0x1dfc49682b10c21))) (q (q (w 0x1f2419885090c4a 0x1ae0bd806b0f9e 0x1aa0bdc13502ed 0x152c68f406b8056) (w 0x5d609a81748543 0x1e5438980ed00dd 0xa0c2498c0880df 0xb362a186ae854f)) (q (w 0x88408b82a705bd 0x45e3dd8deb0032 0xa2208dc11b0265 0x1354269830b0b72) (w 0x422099c541063e 0x4262e889830872 0xa2648d830b0749 0x4ca0c9c0090325)))))) (q (q (q (q (q (w 0xa44453413384ee 0xa9e43e88550406 0x1e0c47d83eb1235 0x143c152891085e7) (w 0x267404687e70626 0xa1c1108deb0f76 0xbe61a883e4811b 0x234143806b05e6)) (q (w 0x236035829505f2 0x143c3cd89511a05 0x1ac046828f0f2e 0xbce1e5800a811b) (w 0x340c14484310e0d 0xa9428d42f98c4a 0xbe43ed83130a1e 0xa1c6f587bb020a))) (q (q (w 0x20c3c082210106 0x13f40358351011a 0x2aa046c5d1011a 0x11ac25042a58422) (w 0x10fc2fd84990bc2 0x25ec2c383b50a82 0x189c2ad83510316 0x62e046806b08fa)) (q (w 0x62c107c629041d 0x23d2046c06b011a 0x62e25a84bd063e 0xb40cd822f0499) (w 0x192c25e831f0252 0xb61a88009096a 0x2aca0c5c34f0315 0xff423a42f98b9e)))) (q (q (q (w 0x156c5fc8bf3029e 0x53c0be430186a2 0xa7a100c3510402 0xcfc03d43058f7e) (w 0x10fc0c582331776 0x62e14a806b011a 0x422119c5cf0059 0x16142a0808301b2)) (q (w 0x9b413386250796 0x5a41c28d4f037a 0xdf446d81a90b0a 0x8cc56d800b0796) (w 0x156c1a88c8b0c4a 0x62c046806b0012 0x236035818b041e 0x244418851f0c99))) (q (q (w 0x4260f080d98032 0x18ea088c1170222 0x1eea0c5c66f1152 0x44629b8deb0222) (w 0x1f2c3e8806b09ba 0x83e046877f0f92 0x189c13185370e25 0x24107879508fa)) (q (w 0x2343bf87c90f96 0xbe40b488d8841f 0x173c24488d31086 0x189464583510ab6) (w 0x24035820f02d3 0x7740b781e6841f 0x12fc1c584f7129e 0x25c2b3814f05aa))))) (q (q (w 0xc020b7c5cf032e 0x1bc04b816f04d6 0x24035820f05b2 0x1ac0b4808d0f96) (w 0x5c3ca416f8012 0x236046820f02de 0x24020b7c3f90e61 0x93a0eec27f0bce)) (q (w 0x14ba050c0a11392 0xec42f4420f980e 0x359c0fd42338442 0xb1a133c221141a) (w 0x232059c48b0166 0x145414f426b8a2a 0x163c08d04db 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8560081975006121230376),(1,66498779175495411019382836),(3,15033172055),(4,163),(5,14631420108),(6,132),(10,140204444418100),(11,1581108),(14,37936842579973),(15,139649050722388),(16,983126),(21,17114341416),(22,9076838541687330865192),(26,2150192940044204420497530541211689),(27,423386197420032007),(29,2150192940043060627783320254881821),(30,2040001),(34,653661660662087081728235585540),(36,9195003944),(37,9731907624),(38,79174032195625),(39,8449622214436684669076),(43,140204444647464),(47,69825901109295),(48,314473646126955815360006520848),(49,572013234547597367),(51,990909030104334388),(52,21103644626026188297274718012517597228),(53,1148544363044741160),(54,16712015912),(55,954868684588589140),(56,38085074315868360375943212),(57,66498004403234366580424757),(60,15368634420),(61,66527433515093),(65,123703179010133),(68,1013426477343907926),(69,61026586763311),(70,140201960611880),(71,7859159749997756579892),(73,122105418783585388707782694),(75,10537312308),(77,103363018915880),(79,14295408692),(80,73752592410659408877494324),(81,9408843897417300541573),(82,136347495751774),(83,117107988668468),(86,9150287691928849522753),(87,53332153065504),(89,77077101404006355901227060),(90,69822679785517),(91,65289853238753650522161189),(93,38387305919400151960002577),(96,69821203193877),(97,67299590962999948704284397254835011650),(98,418865005472260125),(99,418870503634346005),(100,3578965623613214162973),(101,8275485591804860788178994969722924),(102,140202833838287),(105,8449563661043385016372),(106,116556286443604),(108,17613974827505671848963242545522057234),(111,9408699754191678119988),(112,923317647600320552),(114,123709353640093),(115,1040457422635442381),(117,2576140865928935305203199806636073),(121,468429893160837165),(122,21103644531929143198848045331077283846),(123,262460819782265594581468094482),(124,69825968316486),(125,218259904036963),(126,631423776611140965818419945524),(127,8043753310768690602117),(128,8117540287063797243956),(129,468430992672677956),(132,144296672935307521722383344891734975021077),(136,2150187987074752519976177524711464),(137,123153825923159),(138,2040039),(139,17614299425297165340303998387933741084),(140,77380660763244850986803241),(141,1044930230432989224),(142,95118829854760),(143,1040457422299570216),(144,90718635196456),(145,9372063008604333727829),(146,1040457422299242536),(147,95118829854772),(148,1108012517094187048),(149,16711983329),(150,125905155432500),(151,16710942784),(152,1026915284114505769),(153,574473395282612384192801513524),(156,35737819324463),(158,2150098845719558054369934086127620),(160,468430992672366599),(162,13503588686185123004494),(163,2150190453584585946956089062998020),(164,17113464896),(165,86321394720854),(166,262470492369517728868474404903),(167,127005338427432),(168,11678310441),(169,15436464295),(170,12819161129),(171,2150096368328100839156663451795460),(173,1148554810687758388),(176,4058752127206357917737),(178,468410098126192657),(179,3995946684849650564299684869406786),(180,1148544913673306152),(181,4685936918815998140457),(182,936850986806395013),(183,65965089436714193438302656806399295492),(184,604181237950323956726469681231),(185,16711950376),(186,792723703497818151),(187,1044931881714614312),(188,69822948237365),(189,1044931881579380775),(190,1044931881714384936),(191,1044931881580167208),(192,32945590051500394952376348),(194,1153061708783010014),(195,1806001728584532012),(197,119989651029810796998737924),(198,59380137893917),(199,38387305932921398081790018),(200,2576128491969631107489201522180124),(201,125904617898024),(202,20937795367649191050651043086161362988),(203,9408623192998012157992),(204,17614238573116594006839822205619388460),(205,102266259734690),(208,486442091774746677),(209,269902968788186869195566759985),(210,126450146140214),(212,633902378396425620482678194338),(213,73752887734225868176916612),(214,1144031413340717084),(215,123709353992325),(216,314468810054900121699791421502),(217,1008872843964579925),(219,123709353402408),(220,1148544913941995682),(221,1639361395613409321),(222,15906668685),(225,572014334193311791),(229,30239925592079),(230,38085074315869460088864812),(231,69218973125734253294821436),(235,631423173033967626705810300936),(236,1117016416874266640),(237,65289853117156460314665001),(238,53332018683957),(239,9445854496201421529140),(240,262474118335225248024327684115),(241,549505681905721421),(242,468430989786751023),(246,572024226576769071),(247,7859236316688510255249),(249,140754602959061),(250,9445881507354026614992),(252,980468157966578024442530897949),(253,32038563600351852950093842),(254,106114751782952),(255,97318524297256),(256,127005338173480),(257,3959857172),(258,3837377673229712662569),(259,1044961568394117160),(260,106114751766568),(261,85766001049653),(262,123709689569484),(263,3837337145229770563589),(264,1122344),(266,69825498636335),(267,4021840609816753848364),(268,11879456808),(269,119860458823823),(270,9408965512754282086577),(275,9445804946159421489325),(276,3910988997042844803076),(277,6912925715),(278,292768064330965033),(279,12550823988),(280,1148539962515472529),(281,2150192929464553828238399742648326),(282,20937795367648888597772153551493439529),(283,140752589668565),(284,1639370194458026028),(285,38387305941911552959938615),(288,140752589619413),(290,69218862224589580804358277),(291,103365100077108),(292,2576128494085472661744289210417181),(293,1098981675118002228),(294,1098976176620339252),(295,9002857882567748780084),(296,105565801119797),(297,2150190459931704790379820694691844),(302,4685941425715099918383),(303,1099005318040232005),(304,33551455035463848864268334),(305,9445881489758954471581),(306,4685941398223551012872),(307,2150143408538362590585680780476420),(308,123709353918621),(309,140201960611945),(310,116556353159209),(311,436884902009708561),(312,9076897086833220346011),(313,46733271146501),(316,8194407948684185913638484961394717),(318,17181712597),(320,138001326964788),(321,35737685041184),(324,8560320664682027982908),(327,954868682239836224),(330,1835104),(331,4990062091780815244786372289306632),(332,32946918338680239438708780),(333,869298643609600157),(334,9372062948129247764509),(335,116556353568822),(336,70126147101309533907353732),(337,127554355863592),(338,14496727080),(339,262473513503371548187735261188),(340,1153058410315186389),(342,9445602257235940180021),(343,9445881510652964102334),(349,8043708254428163350664),(352,13429680096205456506924),(354,106115690905654),(355,140201960611894),(356,106115691282594),(357,16712114228),(358,454914145067212853),(359,69825968332808),(361,140200551743650),(363,314468810054886610900305330238),(365,8275485590898055752009130818682912),(367,232759024621528839717965176836),(371,4464566976134622248968),(374,9408911450314413629510),(377,123709689569486),(381,69823350931503),(382,16443416628),(383,9408771809036131672116),(385,69825901289551),(386,125358553636918),(390,50581561843748),(392,38387859384786503334289452),(394,46734747541509),(396,6107603004),(397,66527232106504),(398,11953940565911115702276),(399,16443547700),(403,125358017388676),(410,454910295165706260),(411,15638241320),(412,50581897388052),(413,633902377325937933077214322729),(414,1687751),(416,14905446628856175190060),(423,128108608659496),(424,15638257704),(431,8456421440),(432,468412297619251205),(437,571992890495205405),(438,57180846399558),(443,117112150016204),(445,4686022491057880162372),(448,51133398310982),(449,14228693133),(451,67073766473773),(453,1148548762098712766),(455,29319550552490896521216004),(462,1153045214363582677),(468,144297005566901784471458764106455837065232),(471,73752777022234574898471045),(472,3837170492802037260324),(473,8781663611061588770958),(476,382843905840209973),(478,123314344715804304164274193),(490,123616576058098727105331217),(492,6778740821),(493,314468810091766577252920623133),(497,140202833731774),(498,8560320627847918526517),(500,4685932398172464144437),(504,59380540940373),(505,123703178993718),(509,123709286195254),(510,851275997957562420),(513,9261364524272049627284),(525,6376087612),(527,32038563600349103835463684),(530,67075779764269),(532,116556353503286),(533,8228238769199542075532),(534,314468809722822688579541983285),(535,1126023616599310493),(538,9408884439714115485872),(540,105563585953853),(542,53332018831392),(544,2039894),(546,53331481591837),(549,454899300183744553),(552,2150173130585465956269840052797468),(560,9482675889366642032776),(561,9371972933311506604117),(574,12953460776),(575,2555846082668395399946444158369858),(593,117107183362100),(601,1153061707440652495),(606,125905154768936),(607,1148555359436914863),(609,311992023466418580665611681858),(621,1823994134176776196),(623,4685945929314257789010),(631,571992890495377449),(632,628947293139877834188691325028),(636,1071984270166769830),(638,1117016416874659904),(643,463926291520200745),(655,14352044306644888641580),(662,50583239565331),(667,3579060193707361107997),(669,8523472967),(671,468430991934283783),(675,1639370194458083372),(676,9445777926760680521892),(679,1144038014638342265),(683,1648378493358686254),(684,1648386740299874350),(692,1148555360443424943),(693,106115556941876),(697,990910679572619397),(701,4685968447310448222249),(722,116009483796532),(723,124805576818740),(734,6510190624),(737,8117540287060575813684),(739,68916889244808477129547828),(740,7859114711802325475380),(745,2150183025642303247206571399487492),(748,118761551527988),(750,140754200363224),(757,571990141984759834),(759,9002853371271070253108),(760,936835043887792261),(762,2150190453584401461496005454520324),(763,1130524467044843668),(780,1153061708313116862),(781,1842030526073380910),(794,1751936540138848260),(795,1148555905367113890),(797,1787965337157812228),(799,1751958533056086060),(800,1769972931565568044),(801,1842008532686258180),(803,31435871731116694447652880),(804,3318025),(805,127008962355252),(807,3252501),(811,140750441693341),(814,3318049),(815,9408839381174766108724),(817,35737819275296),(820,986405429000249492),(821,8560329651540451844151),(823,3252519),(825,116558702321757),(827,14499618272979467206722),(828,1783483730447679532),(829,14942340130748496445506),(830,1819512527466643500),(831,1842030525603495980),(837,7859258839080666636340),(841,53331481591825),(843,53330676531229),(846,3318085),(853,1148524020469547170),(855,59379802447925),(856,53332018733073),(858,117109935079476),(859,792729751416569992),(862,1099008066954502340),(865,12885983296),(866,17046732926),(867,1081398),(873,38386789261939053112442908),(877,1062976521022120100),(878,83419017873729301931794436),(884,69218973125751846554730556),(901,59377990410276),(904,3837377668281373466665),(911,436884902143926289),(916,633902376145346312360340152390),(917,9150598491985956544632),(924,972894630654484501),(927,262472608247911428357827690528),(930,2576128492272010163367046256451637),(941,140202833838225),(944,6174498869),(945,117108525670452),(946,631423777755140872551546732710),(947,1117012568181407864),(948,549493036447866899),(949,1013426474860879900),(950,8302016734450123636857),(952,1035951623581409382),(953,38387490409355038364647468),(955,69822545502228),(956,8117436684477937197204),(958,314470321470447075263718572076),(965,1013428677710028993),(968,121502813560914),(976,105014568083509),(980,14228160596),(982,1081430),(985,468430990793498671),(986,9408636703796895031348),(987,1153027611170349076),(988,1121523864859607092),(989,35737819324436),(990,1144039658134380649),(993,16644079736),(995,1026937271394050132),(1001,292764215503224849),(1014,9076870068535266394318),(1019,67076987822125),(1023,454899300049502253),(1027,8302030241949530955840),(1029,3837314625581896466439),(1031,56631157776466),(1033,118756987674676),(1034,9150449821515434614834),(1035,8523595838),(1041,6644228134),(1042,544992184458731561),(1043,6912983127),(1044,10847144912743133675526),(1046,572014334059495469),(1048,4161200181),(1049,9408623198495906701364),(1050,572013781887410217),(1051,53332622925856),(1052,14967005271),(1053,51682885673030),(1054,9408695258289840373905),(1057,9445881510652762488994),(1058,140203236565158),(1060,609138439122582330599483760816),(1062,3837377677627222302761),(1065,38387305941911552959955004),(1066,30240126828564),(1068,544991086759288884),(1070,1143996227424780340),(1071,262470492037476332793191841836),(1075,986405426919800972),(1076,783716505988866100),(1080,140202833805520),(1083,69825498636350),(1084,69825498357789),(1085,6510305367),(1086,32989040254996),(1087,15905554492),(1089,8523579452),(1090,2576138398512259912545276376047660),(1091,571992890495352870),(1093,69825162911797),(1096,454914143926263849),(1097,633902377325937933076073472041),(1098,572010484829143110),(1101,4949482416688577983912224267509798),(1102,140204444524760),(1103,9113736533434378256436),(1104,38387195238940657437827113),(1105,292763115588919313),(1106,53332622712849),(1110,15906349178),(1112,32989040255012),(1113,55531511914578),(1115,572010484829167686),(1116,140203236507841),(1117,53332488495121),(1118,34088551882790),(1119,140201625510042),(1121,7248248891),(1123,549489736436670497),(1125,4685909879623900274705),(1129,1148553160883421371),(1131,1044961021926613044),(1135,1148553160883396798),(1136,35737685065760),(1138,1153027619291414685),(1139,114905475416096),(1140,8523710556),(1142,572010484694786101),(1144,9371972879436846129237),(1148,1416263395516091970146420349910766209726791724),(1152,67076719550524),(1153,55531176370205),(1154,59379802447901),(1155,5963711797205984335449634971492356),(1156,8117553797861739757620),(1161,65289853040595266649366569),(1163,8560320698775009263749),(1164,6174695484),(1166,140202431127709),(1167,59243416400315122732539956),(1168,572024230267854903),(1171,3691421734),(1172,47832446869511),(1174,47833453936695),(1175,1044961022799355956),(1178,140203236565198),(1179,954848888681308210),(1180,8449599696438547423365),(1183,864776894657568821),(1184,702614874492510262),(1185,454896551404675113),(1186,136905708339413),(1187,47834460495901),(1189,123709756710964),(1190,495453140528324678),(1191,137999716352052),(1194,11207630901),(1196,1117016417612955768),(1197,67074571878445),(1201,114360954527880),(1204,4685941398223551012902),(1207,135800693096500),(1210,314470321470415540720478142508),(1211,468430992404308006),(1212,468430991934496847),(1217,1117016416874364956),(1218,9445746397715938082973),(1224,67294743415103637411727715431889600544),(1230,12885778485),(1234,126458065109075),(1235,6912925778),(1237,56631627538470),(1241,1153061709118496990),(1244,468427692124217361),(1246,7674638258917031870597),(1247,495453140528324646),(1251,1013406682913538184),(1252,8117414159882394960005),(1256,1153027619291496610),(1257,6912925781),(1262,8523726910),(1263,85766269542454),(1264,77380661402821425928437922),(1272,1148555360443359422),(1276,4161200147),(1277,572010485097168925),(1281,954868684588482621),(1282,3837386691973973729321),(1286,30239925542919),(1288,1153061705292939440),(1289,876604),(1291,125358017388685),(1294,876636),(1300,140200686092464),(1302,32038895664264827462058000),(1304,1026879545892315177),(1305,140750441808037),(1306,3837386676580274069545),(1309,50581897322528),(1311,6174548027),(1313,4021845122763840700453),(1315,468430992672809039),(1319,8523702366),(1320,69825297129531),(1321,9408947485158948487325),(1323,59243748473242993550229637),(1324,572024229395554336),(1325,69823350923296),(1326,468427693399597064),(1331,1148555359436914878),(1332,14966317118),(1333,7121289985947379441751),(1334,454893802491289620),(1335,572024229395554366),(1339,113811265822860),(1344,1153049061915754605),(1345,59379735519302),(1349,55531511849020),(1351,14905446623357811671084),(1352,35738087776288),(1354,21103644601263457654040081686669410348),(1358,67076719624269),(1361,73752887684684622807072900),(1362,113809185407112),(1365,1148544913940865043),(1366,53332622712861),(1367,1022438075987558469),(1370,67076719386653),(1371,122408425186410819356295234),(1373,122105418783585388170838045),(1375,53332622827552),(1382,8255103046),(1384,35738288914461),(1387,8523726942),(1389,1148545463630962895),(1391,4685932398172464201781),(1394,35737148137504),(1395,3837386693622905561120),(1396,57181383442509),(1397,122105418783585388640698400),(1398,3837386691975785865248),(1400,6778691661),(1403,463906499438460975),(1404,56628540227591),(1409,936845489248256133),(1414,67077457584181),(1415,7248289851),(1416,121501739794500),(1419,8275485593014081778220100504617026),(1421,1148544911525945506),(1422,9731907670),(1424,140204444549336),(1427,35736879603729),(1432,17114341552),(1433,9150598490336890814584),(1434,572004986733994039),(1435,67076987985997),(1438,140202833780893),(1442,1099008066954502308),(1445,10219973647878851231810),(1447,17114800357),(1448,56631157776469),(1456,53332421566496),(1457,468427692258238472),(1459,56628540227625),(1460,69824693149725),(1461,6510256195),(1463,144297005587169337887797071298041693143044),(1464,67),(1470,1013431976714764495),(1475,1153061708313141438),(1478,292768064196575261),(1481,571992890830938144),(1488,102266460979345),(1489,1153045214162231501),(1491,572010484829003831),(1493,30240126771220),(1498,140752589619407),(1501,53332153114692),(1502,9150598491986426708088),(1504,106114683756605),(1505,35737685082148),(1507,923334691171475592),(1508,1117020816129425449),(1509,436884902144081949),(1511,8523710524),(1512,122408425204430165802319938),(1513,571992890495336477),(1519,66527634972742),(1520,2150158270771006118245676999958572),(1521,35738289086496),(1528,17114456257),(1533,2576128490155799620174094440783916),(1536,53332018757692),(1538,67076383744045),(1539,468400752277233669),(1540,50581092057133),(1542,69825498636373),(1545,6510272591),(1547,122105418783589787157012497),(1548,14832099388),(1549,46733808115741),(1550,1013406682913554568),(1556,69826371133527),(1557,53331683188765),(1558,53332153114644),(1559,17114800341),(1566,454916894383153205),(1567,140754200363221),(1569,1153045214430691535),(1570,4095636594410358423596),(1571,3959857188),(1574,490949539357368328),(1576,56628540252201),(1579,55531511930965),(1581,463926292795285545),(1583,60480052568151),(1584,59927746158624),(1585,38085074311363111413973031),(1586,495453140528414807),(1590,3691298835),(1594,14315123789751604518916),(1596,123709353525384),(1599,69825901371479),(1600,6509797393),(1602,1144040757645729877),(1603,1153045214564819101),(1605,140203236532443),(1606,136904834859108),(1607,2576128491667288936085707345477676),(1612,252559716987521837668862312452),(1614,631425288912419899384035377314),(1615,136903760986196),(1618,140203236565185),(1620,126459139006569),(1621,122105418783588137889505312),(1622,468427693399597124),(1623,572013781216305199),(1626,463926292661051433),(1627,1067474069576982676),(1629,468427692258435089),(1634,119687567288493311217205314),(1637,1035933475532513344),(1640,9076870067985173766183),(1645,66526292647977),(1648,1076487319165960318),(1650,4685936901221664596009),(1652,454896551270432809),(1653,463922444504588329),(1657,3837386668332997222408),(1661,436900846203306001),(1663,35738289086512),(1665,140203236565190),(1666,7248502869),(1668,572010485164728400),(1672,53332622925904),(1675,572024229798355023),(1676,69825901322327),(1677,1153058408905801936),(1678,29140413947945),(1680,3837377666631099293704),(1686,2150098843603716459575852614696964),(1688,7248240693),(1690,14905541226988472623148),(1695,69823350890549),(1697,11207688247),(1698,382836208453361669),(1699,50582702825532),(1700,8486204891529061244949),(1708,126451958226998),(1713,125358352932996),(1715,3099179116718851145732),(1716,25389656068923176257732614),(1717,6308945939),(1718,28412966872730374338822148),(1719,571987392802971689),(1721,56630687752233),(1723,56631157809239),(1727,131398552559703),(1728,118780872923779590154469442),(1729,62871780490838325389918353),(1731,2150175605558518093897895155974188),(1736,97926828761958442332684358),(1738,144297005566904261862805316873531551170626),(1742,1026926276277772352),(1743,8486529200182671515712),(1747,554003234286264407),(1750,4685936918815998222391),(1751,53332622417937),(1753,69825297080375),(1754,851233660249382929),(1755,544994385696464934),(1758,1112493574183149725),(1763,4649056922774018572317),(1767,123314344747336098625716290),(1781,35737819324452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6a17cc0170ef5 0x336c0a44301802e 0x34741b98216860f 0x88461e81a11802) (w 0x147c63a41a1850e 0x10fc1608c008613 0x126c065849e8583 0xb0416e80cb887a)) (q (w 0x2dc428f867f0d96 0x10fc50e82b70566 0x10fc50e803485bb 0xadc0d082dd16e2) (w 0x4d441e42dd8566 0x1c543da815f1066 0x180c07686f7034e 0x6741458a3b04de))) (q (q (w 0xac4004807b05ba 0xacc15b81a1087e 0x23428a808d058e 0x85a0d0c08d060e) (w 0x69e2ff85fd0892 0x6860d0826b0365 0xc4c45986dd07e9 0xb761f981a08367)) (q (w 0x1dc409f882309d1 0xac45c385510ab6 0x68416e808d0c4a 0x25c12741a184d6) (w 0x554422426b820a 0x10fc107822882ab 0x2343ec87df0f02 0xb8a114c07b0342)))) (q (q (q (w 0x8a611481a10516 0x52216ec2211a39 0xfec114c07b0452 0x156c0b08770860f) (w 0x9aa0b0c08d0aa2 0x4fc12a815f043e 0x6cc1ec8b4a84d7 0x3345788431041e)) (q (w 0x5543b687db071a 0x61413587711916 0x2dc43128c870c32 0x10e41468cff0fbe) (w 0xb6403d82e304ee 0x8a4183808d02c2 0x52411484890342 0x586046851500f6))) (q (q (w 0xa640ae832f068d 0x28fc1dc8c4706ea 0xc645b881f1161e 0x16440a0415d850e) (w 0x57433c81a702de 0x9cc5b881f103d6 0xb840654141850e 0x18fc33f86cb0582)) (q (w 0x32e5b5843f147e 0x2dac0658c3d0069 0x7c40f5807b0fbe 0x1ec04681610292) (w 0x23428a807b0fb2 0xfc45e48a80806b 0x50403c40cb896e 0x7a42e880cb0fb6))))) (q (q (q (q (w 0xf4431280830fbe 0x2340fb85d103b2 0x32e01a877102c2 0xc4c42f803905cd) (w 0x341458789c715e2 0x14642a081bd0fb6 0x32c2ad84350b16 0x7c40f5862503d2)) (q (w 0xf4404187ab0fbe 0x2340fb85d103b2 0x1dc2065c03502c2 0x32c280850b086a) (w 0x17440fb81d907a2 0xd40b081e9011a 0xd601a80830292 0x37ac16e80d90f75))) (q (q (w 0x3e00787a88197 0x136a049c09315d5 0x1f445728093001e 0x14fc09f8c6d0f4e) (w 0xaea007c035011a 0x1ea4049c2ff008e 0x1ed404b80b30283 0x32c00780ef0dea)) (q (w 0x1f44004806f0172 0x1f3c09f8c6d05b2 0x1f2404687cb058e 0x2aac0ab400f806a) (w 0xb74086810b0f9a 0xd43e88deb050e 0x3e04682c7001e 0x33ea065c0350f91)))) (q (q (q (w 0xd0443d867b08e2 0x526572871f0d26 0x2405987b50281 0x3bc0a44141812e) (w 0x5240a086f48293 0x1f4400780cb00de 0x1f2c04682d90f4e 0x1f22007c2c7006a)) (q (w 0xd424488930662 0xb1c046800f0c4a 0x43c09e816280df 0x7dc0b2804305c6) (w 0x2e8411384668197 0x32c37a81410eb6 0xac43d387d10012 0x8b44fc8625170e))) (q (q (w 0x210c15881550f9a 0x322c2448b8711a6 0x1bc3e785cf0ab6 0x23401a8009058e) (w 0x23428a800f0c4a 0x1dfc08c87c8801f 0x1e5431387cf0a16 0x1be01a808d001e)) (q (w 0x9dc4a181b90f99 0x2458d86271422 0x2340078795002e 0xd43bf803500de) (w 0xd634e8d90801f 0x1be076828d0191 0x1eea02cc05901c1 0x2366f5806f0212)))))) (q (q (q (q (q (w 0x299c1c581290c6d 0x34c2064c0090ab6 0x32065c1830532 0xa1c49f409d813a) (w 0xce01983468213 0x1d65e3821b00e9 0x2a087c04b0432 0x8645e380750792)) (q (w 0x46623e8bc080eb 0x4f6158847d05dd 0xa6434e831d06f5 0x311c67486d10216) (w 0x88c698827f0376 0x10cc22185e30306 0x55e19b87f88283 0xed41e0810f0e05))) (q (q (w 0x5760e38c44821f 0x2a0b0c0990e35 0x3360668625190e 0x1e6202cc04b00b1) (w 0x60e3ca816f887e 0x1f3a0c2c1ff0d6d 0x10fc3eb41a1887e 0x117c22b800a834f)) (q (w 0x9fc14886788367 0x6f653b87668373 0xb220cdc0090335 0x2447241c78012) (w 0x7c6004863683b3 0xa6a0ffc00907f9 0x244e8420f8012 0x88e00489e08437)))) (q (q (q (w 0x2c6a113c0090b91 0x243da42298012 0x9ce0048a5284d7 0x21a214dc0091065) (w 0x2416942bb8012 0xb1e0048c9c8583 0x195a164c0091741 0x243bc42d38012)) (q (w 0xe004800285c3 0x1aaa173c0090b85 0x2407242ff8012 0x65e004819681cb) (w 0x6a2131c00904c5 0x2407e41a98012 0x37e00480de81fb 0x2ca0b4c00902d1))) (q (q (w 0xac3d140098012 0x3b41428b928057 0x71e0e382f08167 0x1fe2131c62704c5) (w 0x71a178cc3d07ca 0x58a0e3c1d90412 0x1e1a09dc13b0386 0x168420141c389de)) (q (w 0xc1e23980a48413 0x1e3218cc9470fa9 0x7f4107431d98a2 0x1f8a0e3c1d9038e) (w 0x83c4e441d9860e 0x20041a8820102fe 0x1f0c406843103b2 0x2cc414e87210132))))) (q (q (q (q (w 0x20342f185ff08fa 0x766108847d1662 0x20340ec8c0d0fa9 0x76623e87e31662) (w 0x1e8a0fec47d04c5 0x22e440641d983b2 0x3112131c46b08e6 0x30a420683971a3a)) (q (w 0x88440b82bf057a 0x98c18e8800853b 0x209c14e42638fc6 0x1f8c131880d0f1a) (w 0x2941148800853b 0x764131829d1662 0x33ac40040a58f46 0x1d9c02e87c283b3))) (q (q (w 0x20143e08bfb071a 0x110c40b80db101a 0xa4423984310866 0xa4c39080990cd2) (w 0x203460687d504ee 0xf0468442638fc6 0xa74078849a853b 0x205c15f867d0cba)) (q (w 0x98c4068473100a 0x294149827f0522 0x9ca131c78d0fc6 0x11ac16882ff1b7a) (w 0x28a411481d884e7 0x1c840fe878d04e6 0x1e8c3f182630526 0xb82052c0a504ee)))) (q (q (q (w 0x2645148bf10366 0x20345d380a483b3 0x2a940d942298fc6 0x84c5e381bc84c7) (w 0x98c04c886700e6 0x1e32039c0a505b2 0x30ac05241bd8452 0x15407042138782)) (q (w 0x47443f81be81c3 0xf246c1411d80a6 0x3744738b02837f 0x15dc4de800081bb) (w 0x16bc111861d0ae2 0x8c40cd815304ea 0x1d9c2f68a6701ba 0x38408e82c1037e))) (q (q (w 0x864223804b0172 0x84c38182510f86 0x2e40de82d908d6 0x2ab4052828501da) (w 0x34746c34001814a 0x2e3454882b7093e 0x88407688050f82 0x11b42388447014a)) (q (w 0x2ab400087e30f1a 0x11ac5564001814a 0x2ac02387c281bb 0x38621f833900fe) (w 0xa1c5f18c1705d1 0x11c4236811d8cf6 0x1d6025807482a7 0x1d438181530939))))))) (q (q (q (q (q (q (w 0x1f0448e810f0b7a 0x439081bd100a 0x55a087c0a50fc6 0x1f5405282f1187a) (w 0xa1c655410f821e 0x55e2de867a82a7 0x54c3e0846d08e2 0x1f8c052878d021e)) (q (w 0x304c0ab41bd900a 0x1f040a981bd106e 0x1e343f1810f100a 0x144039410f814a) (w 0x2940778703008e 0x43c3e180010e42 0x1f5420b80e08003 0x43c07787030002))) (q (q (w 0x1fe2000c48f014a 0x2a2c08e40739166 0x11c42368447050a 0x38604e80aa814b) (w 0xc643f781b70f85 0x71c00087210fc6 0x43f787a30c62 0x47602487c2821f)) (q (w 0x21c45d1839d1665 0x12920a9c4110c4a 0x30740718065177a 0x1c0c1e882190096) (w 0x54c406836b01d2 0x1fbc208810f0f1a 0x2ccc25240e38002 0x6bc014895910ce)))) (q (q (q (w 0x264134845b0822 0x43f787c302af 0x2002071c0e30e42 0x10b4406816913a6) (w 0x201400087ef0f82 0x1f543c6810f0fc6 0x152415040e381c6 0x1e2c4ac8236821f)) (q (w 0x43f784110c62 0x6f63c68221102a 0x203400081530fdd 0x18c416941bd837a) (w 0x1f04406842d0f46 0x1fbc4a38721100a 0x6f43ea878d0002 0x21420f41c78fc6))) (q (q (w 0x32943fc810d066a 0xc544028b671002 0x1f541eb878d0442 0x71c07187e3037a) (w 0x84e2868cf2810b 0x322c02181f71002 0x12243ad80cd0e06 0xac4418878c819b)) (q (w 0x1e8c066872b07c6 0x251c39081c7010a 0x1f8c3c681bd0faa 0x600087ef01c6) (w 0x216025841301c1 0x1e92070c7d70e0a 0x21437840e3807a 0x6f601e879a810b))))) (q (q (q (q (w 0xa920e3c03d0f29 0x2e408a81610826 0x88e04c82a482c3 0x172c05c81ad0549) (w 0x1fc15240b9928a 0x8a62078240835b 0x5843c380b30e35 0x45409788030f9e)) (q (w 0x36bc04240b38002 0x18b420982230e1e 0x30fc01084730002 0x403681c701c6) (w 0x5866d68020810b 0x58438684130445 0x840008473155a 0x150405284f082c3))) (q (q (w 0x1c8c2d5818d155a 0x104c05c894501de 0x1e3c404801f01c2 0x17040368b7102c2) (w 0x8405980850002 0x1f5c6d6877e814b 0x840598085014a 0xf4675877a810b)) (q (w 0x40718473025e 0x82052c0850042 0x4540e140b398fe 0x2cc00080a5010a) (w 0x1f3c450877e814b 0x12446ca40b3822a 0x45462888028173 0x1e3c04280a50002)))) (q (q (q (w 0x170402b4085814a 0x1f3c2098b20814b 0x82070c06d022a 0x29400040e3904e) (w 0x35fc30940a5810a 0x15c2d0861f0042 0x38a0b0c0010b96 0x2d3c3e6816108d6)) (q (w 0x404280a501c2 0x1dec62d81bc814b 0x4bc01e8413113a 0x40428021038e) (w 0x21ec5f040e1814a 0x112c64640e384ae 0x4543e782a90f0e 0x404285cb0c3e))) (q (q (w 0x130a0b0c0a501c2 0x1e120c6c46d08e2 0x584209889d18a2 0x2160428001014a) (w 0x4209850d1225 0x58405280e1010a 0x8845b380a4810b 0x216042877f02c2)) (q (w 0x408a84ef1005 0x3860b98294814b 0xa54000862b0451 0x22743eb4161810a) (w 0x71c62d8ce50f9a 0x8408a87cf0efe 0x5840008173082a 0x3212042c085052a)))))) (q (q (q (q (q (w 0x846068001022a 0x274c3f94161810a 0x22cc0108001022a 0xf5c0008161169e) (w 0x5860428021087e 0x70e19888b70f1d 0x386000816101c1 0x18ac68d8c4305e5)) (q (w 0x2ed44034223882a 0x16a42d6842f0446 0xf420a870f0baa 0x18ac0108085128e) (w 0x16fc2928161052a 0x32d40de403d8002 0x214000812f007a 0x22743f9403d81c2))) (q (q (w 0x6f60008115014a 0x10540de8c5101c1 0xa5400080e1007a 0x261400541bd82c2) (w 0x29424484b3190e 0x6f419a8c5b1a92 0x43158115082a 0xf40b0829501c2)) (q (w 0x3232052c021010a 0x18ac2ee8501109a 0x21401e828701c2 0x58414a8001082a) (w 0xf2c241800a837b 0x10c425384ad1886 0xa5400084150c56 0x222c01e422382c2)))) (q (q (q (w 0x88e05282230f1e 0x294111889d0f09 0x58414a8001082a 0xa1c0de850d109a) (w 0x604280e1007a 0x1d8201ec0f9156d 0x209a042c2030e72 0x2772052c3310e52)) (q (w 0x1ddc4ba885f0f66 0x14241818d1901f2 0x38600082030662 0x2212073c0e70015) (w 0x29640a2855708de 0x2f3a0b0c5e30b7a 0x1faa0dec2910a8a 0x1a2111c5331852))) (q (q (w 0xf2c106422987c2 0x2adc55f867a841b 0x30a118c44513f6 0x2d8c1a5853b061e) (w 0x8c2061c3c10bc6 0x323c47c423181da 0xeec5e842378bc6 0xd1c1a5892709ca)) (q (w 0x2dc400e80130483 0x136a009c0010a12 0x2be4574859d0452 0x19f400982a70962) (w 0x8845b888550406 0x428485e3195e 0x7400882408027 0x46000850916e2))))) (q (q (q (q (w 0x1384271803d15ad 0x178c636807d0b3a 0xf600085090442 0x194401e80110121) (w 0x32bc5b881870cfa 0x46009817910f2 0x2a5442f849314b5 0x4e2f18d170866)) (q (w 0x221201ec4b101e5 0xcc407c83030622 0x24600085091a32 0xb8c6b4863b03f1) (w 0x96412989f917c6 0x2bdc3dd8deb0032 0x1ec5b882210a7e 0x3ce14380010a12))) (q (q (w 0x4c69a80c70321 0x220c02f80e10cf6 0xcc418180f91a32 0xa1c000850900f6) (w 0x24641b680b88027 0x1ec1988827134e 0xd0a02fc0010a12 0x31e1dd84431a8e)) (q (w 0x61e2f184251129 0x346407080c10321 0x4284807b0606 0x2b341c340c1850e) (w 0x30a070c3310442 0x1b5c0b080f10086 0x35bc320867d0cb6 0x434623887916e2)))) (q (q (q (w 0x1d82061c0010a2a 0x50600085150282 0x297432d804301e1 0x50439f8c450c82) (w 0x85443c84731852 0x428a807b16e2 0xad41ba823682c3 0x214c5e7888305f6)) (q (w 0x24d40aa82ae8323 0x50433e41f98c4a 0x428a807b042a 0x10c09d885e8453) (w 0x145407c83a90196 0x311c034413b8002 0x19ec114813b021a 0x1ec68c830301f2))) (q (q (w 0x1a619880010a2a 0x85c6c88a83162d 0x1a7c198800100f6 0x25e401a413b8cfe) (w 0xe040dd82990da2 0x1ec3b08d3106da 0xd619880010a2a 0x9940c380430751)) (q (w 0xc0c07c8069007a 0x428a807b1a32 0x1ecc171403d8662 0x15646d3406983d6) (w 0xd341b686df0bfe 0x145401a813b0cfe 0xd601e83310002 0x26ac67483170be9)))))))) (q (q (q (q (q (q (q (w 0x1f5a01ac0350a0e 0x110c6e740f9801e 0x1e5a0ddc2db0277 0x11b468840898112) (w 0x85e5b883e883d7 0x11f431880e50559 0x6a60d489b28453 0x1fb40d785a30355)) (q (w 0x156c56d84110016 0x1f940078c8b0b9e 0x1e0443e807f07d2 0xd445b88001050e) (w 0x18c413e41ab8fba 0x6ac3cb80890483 0x8a20d5c001052a 0x43cb8089023e))) (q (q (w 0xf1424281a884a3 0x1f940d4c9350c4a 0xd3c3c0825107d2 0x6ae0d58b710fba) (w 0x9465b883e90f01 0x6420d5c1ab0529 0x6461438785037a 0xb640d5899d16e2)) (q (w 0x4260848c18837b 0x10a400382410ef5 0x6f600081ab037a 0x323c18d89291051) (w 0x884320866d0cd6 0x2dc405a85e303da 0x1e6c3cf81790002 0x85c12081bd0356)))) (q (q (q (w 0x6ac0de800706a2 0xbd43d0817684a7 0x13f423e86311466 0x6f41298351042e) (w 0x40d580070ba2 0x2b6c5d1800a82ef 0xd443c78c8b0c4a 0x6f600080f90822)) (q (w 0x94e00081690f79 0x2dc64c83330065 0x22c403f81e10032 0xa1c3dd8139124e) (w 0x2dc40b487fb0ffe 0x94c4ce82210822 0x20c0bb80f9037a 0x416c81ab000e))) (q (q (w 0x2de03f87ba8067 0x3e40b482410f49 0x5dc01980010106 0x1b1a019c1ab000e) (w 0x4e601981251a7e 0x49408f82290d85 0x4e40d580070066 0xd3c0d486c48273)) (q (w 0x6ac0038033024a 0x2eac38741398272 0x20bbc07f0132 0x2dc456f41bd8852) (w 0x1f5c10b81bc83c3 0x1c0418139001e 0x5fa0dec0010356 0x28cc10d810f0092))))) (q (q (q (q (w 0x6f427e847d0c62 0x1744019834f0272 0xce00081ab000e 0x1dc4087c1b70019) (w 0x40d580070066 0x49609286c68067 0x3243f68cb71091 0x11ac0f482b10716)) (q (w 0x229447082e50862 0x1d437780ef1176 0x173c48e855b06a2 0x1bc3868099050e) (w 0x1e3c26e803316e2 0x26745b881250322 0x26616c878109ba 0x47c1d382c10191))) (q (q (w 0x3262e78d03126a 0x2674088c1110065 0x26416c83e709ba 0x47c06487e4823f) (w 0xcc5b8808c8193 0x1f7c06487db0ffe 0x8841f384dd023e 0x13740f0408d8132)) (q (w 0x23604c808d0572 0x19bc483409986be 0x6416f40c98c9e 0x47e110823f047a) (w 0x331416184430ec1 0x20c449381c9023e 0x284c00c80c90d22 0x8845b8823d047e)))) (q (q (q (w 0x1c2064c0330a6e 0x324092c2910442 0x13741f380990f3e 0x247403a4139811a) (w 0x7c0bd82548323 0xbdc17786270562 0x9dc110835108fa 0xf9c04680990192)) (q (w 0x1dec04cc13909ba 0x2cc43c740c9811a 0x264064813988fa 0xd1429d813a8133) (w 0x3c41e0803f1a12 0x197433f8b710e7e 0x2d452782150cfa 0xfe00e84731b66))) (q (q (w 0x85408f81b90316 0xdc1f38b710a6e 0xcc2398a4f0442 0x205c08c811e806f) (w 0xda064c4730a6e 0xde26e8099011a 0x26208cc08d0ef6 0x11f426e803314d6)) (q (w 0xbac2c6417b8232 0xcf41d583a303ce 0x83c2af814f09f2 0xd4401b870d02f6) (w 0x26443c811908fa 0x1e5a01bc4dd0066 0x5f2046c037011a 0x11f41a8821112aa)))))) (q (q (q (q (q (w 0xde01b8781011a 0x2365d38c0d0f29 0xf5c1f288b308c5 0x2343eb81a70f4a) (w 0x266000800f091e 0x2643f282510f2d 0xdc26e8033001e 0x30b204cc3510002)) (q (w 0x3c3eb87e5035a 0x123c00085d1082e 0x46601b84dd0066 0x3246d987731075) (w 0x2d401984731852 0x1eb20a7c5e303da 0x53c49b82a5012a 0x174420b80990442))) (q (q (w 0x1374019848f0002 0x1dfa04ac119006e 0x12dc0c7409991da 0x2dc4111877f060a) (w 0x11cc000848f012a 0xdc26e80330232 0x1e7201bc0950f02 0xb3204ac0370222)) (q (w 0x11b433f867b0276 0x47c159834108e2 0x45c3ff82871062 0x14dc1108b7115ee) (w 0x365403880c68223 0x6440ca86f10782 0x1c3c3d2822116e2 0xcc407081110a6e)))) (q (q (q (w 0xf9c000899d012a 0x290c05c411788e2 0x1d840638019071e 0x9fc4618c470406) (w 0x14fc1108b71022e 0xf9c4ce80950662 0x136c00e8102822f 0x9fc54e867d10be)) (q (w 0x164c2cb83dd0286 0x203c4bb8d6b023e 0x332c29f80e1022e 0x14dc01b8b710222) (w 0xf9c000899d012a 0x22c3d981d2812b 0x8840a181cb03ca 0x8840e682568117))) (q (q (w 0x106c1ba81668207 0x9fc4618761010a 0x26742088b710206 0x209c198808b01c2) (w 0x3ca042c0011996 0xcc01b808501c2 0x21604a8295133a 0x200c29b81fd0e35)) (q (w 0x8ac6b4408b806e 0x1c400085090a7e 0x8841988bdf01c2 0x14dc1f3808b05b2) (w 0x31e2045c0850002 0x1edc03f80958422 0x21404582950c62 0x291c022834880ff))))) (q (q (q (q (w 0x179442f832f076e 0x1f42588ae90b3a 0x3642e98649000a 0x641108af70cfa) (w 0x20c415987bb1bd6 0x42848b7100de 0x3bc0c886f6800b 0x1bc38a80050506)) (q (w 0x1f7c3f283e716e2 0x1601b807f0fba 0xba2022cb3d0fc9 0x51c604819f018a) (w 0x1c5404088310566 0x1eec4588019008a 0x1e5c00287d9050e 0x1f743ef822116e2))) (q (q (w 0xd7a002c03700fe 0x1603f800505b2 0xdc3c340198ef6 0x1f60c68826808b) (w 0x1fe2588ae916e2 0x1fc02fcb7100bd 0xdc4ce8d59050e 0x1400c80450002)) (q (w 0x1fe31281f28033 0x1400c82950f1e 0x6400281388033 0x6400287808033) (w 0x1dec05a8310800b 0x660008c290f3a 0xc0c2a28d1910bd 0x1145868a5100be)))) (q (q (q (w 0x2a7400c8ba7050e 0x2dc4239899d042a 0x11600285e3006e 0x1e7c3bd80e10121) (w 0x314228405f96e2 0x14c41ba847908ee 0x2f3c441881705ca 0x21615c828716e2)) (q (w 0x22e019805f07ce 0x2f3c00980c118c1 0x17c143808b0f12 0x145b880450066) (w 0x11cc06481a48027 0x43c14a4045806e 0x141f380450117 0xf9c00840138026))) (q (q (w 0x1f7400280b50fbe 0x1eb2002c0370026 0x4c00287d9036e 0x1f5a002c0130f02) (w 0x2e9c04c40118246 0x34fc02f40138032 0x4400980330852 0xdc00285d100d6)) (q (w 0x137c0a740138002 0x1141eb807b1ab2 0x6601b800108e6 0x20c05a87d10121) (w 0x6401982950852 0x2dc42e880110026 0x401b800500d6 0x2dc40d885fe8023))))))) (q (q (q (q (q (q (w 0xae414388ed0bc6 0xdc03587e50fbe 0x4400287c90002 0x9dc09e88308027) (w 0x2243cb82951202 0x1f942f187c90026 0xdc002806b0022 0x1600887810002)) (q (w 0x90414a40119146 0x6669f87968027 0x11cc6b5803f04cd 0x35bc43c8019174e) (w 0x66002899d07ce 0x1c5458e82450f59 0x1bdc3ed810500de 0xa1c13789431162))) (q (q (w 0xce0028b710f2e 0x564357836f1899 0x11c4493813b01c6 0xadc159811f0cfe) (w 0x8b41438bc300de 0x1411082dd16e2 0xfe4aa8844806f 0xfc3cd80711285)) (q (w 0x1e743d282dd0442 0xcc01b8b71046a 0xf9c002899d0032 0x245c00640198002) (w 0xde28c84b50067 0x1e1c19880690069 0x2dc40828107006e 0xd61438781000a)))) (q (q (q (w 0x6c6038cad0345 0x110c219880b1ace 0xc34121859b044a 0x1e1401a870b047a) (w 0x2dc4143806f07ce 0x359a00dc0050f02 0x166c11283171016 0x43467487110486)) (q (w 0x1bc00d8035800a 0x643c0877b050e 0x664ce83e716e2 0x9413486e90e31) (w 0x3dc04080ab001a 0xadc15988b1020a 0xa1c3dd80b703b6 0x10440008005045a))) (q (q (w 0x9a4084401b852a 0x2ac36180250ae6 0x1fc3d240258822 0x267400d8177004a) (w 0x3200dc019052a 0x1bbc04e80ab008e 0x1dec072870d0022 0x6414a84110036)) (q (w 0x8e41b7834a8023 0xb3c09d88e90a8e 0x16f44c8401996e2 0x1b2c00c804301e2) (w 0x19f431f867f0cba 0x21e40028b710282 0x6462880c28033 0xf9c0028d6f05ba))))) (q (q (q (q (w 0x6616c835f0fbe 0x21ec206853b0e89 0x123c5b884730446 0x1d8422180ca8037) (w 0x47c43d81cd08e2 0xb745b881251062 0x6ea012c01b000a 0x10c07885bd015e)) (q (w 0x18d40e2865902c6 0x31b445e810b0c86 0x2dc401281370762 0x960028221141a) (w 0xde00281251285 0x1d8401fcd2d124d 0x2eac2238081010e 0xb745b88037004a))) (q (q (w 0xb6400c801b000a 0x32943fe402587ce 0x14d44048a3118ca 0x6400d80250a66) (w 0x28b2009c013000a 0x301c167834b077a 0x99c1ee801d0082 0x3ec3b4859d03f6)) (q (w 0x8840bc86790cfe 0xb7404885e31ade 0x4200ccb71000a 0x10cc0a640138026) (w 0x5840c38969180a 0x178c0028b71007a 0xa542398a9d042a 0x1e043c4801105b2)))) (q (q (q (w 0x4412085e30026 0x1e1c16280a4803b 0x189c3c08785194a 0x4c008801d0f1e) (w 0x9dc0ec820a804b 0xd42238890806f 0x1414a8025006e 0x1e3c3c0801107ce)) (q (w 0x189c0f98013003a 0x4c008801d0f1e 0x3514296803e8023 0x1f7c3e4843f03ba) (w 0xa7c14a82dd16e2 0x4e00080050022 0x4c03d801b0fad 0x4414f800f052a))) (q (q (w 0x34fc04440138002 0x3c009854f053e 0x17aa00dc0010022 0x20444180f5017e) (w 0x645d582930466 0x1f441108a0d16e2 0xa7c00d807b010a 0x123c007854f000a)) (q (w 0x6600080110026 0x35b40a28041059d 0x403d85e3000a 0x323c1878204803b) (w 0x311c32086d7003a 0x4346288a6d0076 0x283404287d10032 0x35bc16e801b00f6)))))) (q (q (q (q (q (w 0x2dc4009848f0a9e 0xa7c110800f000a 0x2a008c0010022 0x2a009c66903de) (w 0x18942598ba303ea 0x6e53484a48033 0x763fd86db1005 0x9662f8d1912e9)) (q (w 0x1400085150021 0xaaa002c0790003 0x419b8193125e 0x169c123824d045e) (w 0x425e831f013e 0xd600083da8023 0x4600080170021 0x1941e485f10f59))) (q (q (w 0x20d442982770026 0x415c809f16e2 0x1c7c38a86f70027 0x178c15c87df156a) (w 0x95201bc7970022 0x277409f855501d6 0xae42f1895b071a 0x10e422d8b7c8077)) (q (w 0x205c235803b0476 0x10444a5804f0016 0x2dc415c87df0fb2 0x401b809f0022) (w 0x5c413040378f2e 0x1b4c21884330077 0x2b5c67582bf153a 0x1e7c28a83db10ee)))) (q (q (q (w 0xc7c2398ba70f46 0x404f85e316e2 0x87c082808e807b 0x311409b888702be) (w 0x256c13b827b02ba 0x2774299883510a6 0x415c85e316e2 0x116c49c82e6807f)) (q (w 0x1762020c0010822 0x1294218888304ee 0x252c0058487078a 0x4208809f009e) (w 0x4401b803d0226 0x121c24180e6806f 0x400b8036807b 0x9ac04987ac806f))) (q (q (w 0x43f286f7123a 0xa2c1b08308808b 0x9bc4dc81f702ca 0x1bc38a80450e3e) (w 0x1e5c3ef8b71096e 0x1160008515002e 0xf1420880190fc9 0x13c000894b0016)) (q (w 0x27c02287d90822 0x24c00640198002 0x448e826b008b 0x19dc30d80c680bf) (w 0xadc2ac86d70dbe 0x26fc238846d146a 0x4fc67583311b6e 0x1bf2034c51516e2))))) (q (q (q (q (w 0x1c6c401814900be 0x75a035cb710ffa 0x10c4dc88090616 0x14545b8831f0292) (w 0x7c01940718002 0xce28c84b507ce 0x17f42fd861b0275 0xb1c0e085890a82)) (q (w 0xe8c4f881510bc2 0x5542e7855b071a 0x2dc449a8d03108a 0x20600085190c96) (w 0x20438e805f0dfd 0x1a403580710066 0xce00c8b7100de 0x31c2fd8dc70301))) (q (q (w 0x156436b86770886 0x28d450287b30b22 0xcc44df847108da 0x14545b8813f19d6) (w 0x133c04740718002 0x17f42fd82770d16 0x178416385890a82 0xe8c4f882ed0cbe)) (q (w 0x173c2ad832b074e 0x146449a8d0302aa 0x1e94038879d0c96 0x5c04f80330f3e) (w 0xdc00880010032 0x1c619888248067 0x129439184311209 0x7401e85410082)))) (q (q (q (w 0xf9c25b801f1006 0x1044027800b078a 0x1fc000894b013e 0xcec3ce401d80e2) (w 0x1e9424281f90c4a 0x13c0058017003a 0x14544a5809f0822 0x334412d401d8002)) (q (w 0x74003403d925a 0x4401b80190066 0x10c0fb82128033 0x1b5c6c0849e803b) (w 0x14345b8894d0ab2 0xadc019c33116c2 0x111c55684711796 0x17c390828d01da))) (q (q (w 0x2034402801d0e06 0x7600080170f46 0x1f0c000812d122d 0x7440084b50a32) (w 0x20340108153052a 0x6601b80110032 0x22ec45285bd0171 0x95c09b8a8e806f)) (q (w 0x982027c19d04b6 0x2bc10a8433104e 0x11cc6148a9d0936 0x145465d40718bc6) (w 0x169406880668103 0x128c191891f048e 0x1bc386800d025a 0xbe404f8b71052a))))))))) (q (q (q (q (q (q (q (q (w 0x73a042c0010032 0x1044ef86c7025a 0xbe404f80850822 0x110400cc0010032) (w 0x422d81008083 0x21e31581de810b 0xc7c0008ba7052a 0x104c00080190082)) (q (w 0x7c3dc40898032 0x641f38525113a 0x104c04480918002 0x235c36340898032) (w 0x22400080190a4a 0x5ac20980908113 0x22409780410022 0x103c04340118032))) (q (q (w 0x400c831f052a 0x404482f90022 0x6609988e88023 0x1060068049040d) (w 0x1f5c391828d0511 0x3b41188aba810f 0x60c00c89008113 0x178c24780110f2a)) (q (w 0xb402040198002 0x4419b84bd113e 0x5c3cb402d8002 0x5c3d140918002) (w 0x11cc5d389408127 0xcdc0c98673010e 0x14008800f097a 0x2e9c13640878002)))) (q (q (q (w 0x336c3eb40998022 0x4400780870132 0x240224087800a 0x26000809704d6) (w 0x11600886b10fa9 0x10fc5a884710065 0x7541aa81be8067 0x192c422893502a2)) (q (w 0xcc40040998002 0x3b434b82b70132 0x11438180090e42 0x1e345d3880d005a) (w 0x1400887d5100a 0x12f400c4009810e 0x3c3d2828f0a02 0x660008011002e))) (q (q (w 0xfb4474825f0f39 0xa3c18f80190a16 0x5bc1eb800f0f4a 0x4400b848f0f2a) (w 0x24c00480050002 0x1c4a004c0010012 0x2cc2398193155a 0x1e400881c70fae)) (q (w 0x10200cc001169e 0x2408a8525097a 0x30344018d730002 0x1e408a8019169e) (w 0x1e1a016c0010012 0x2d3c00c802d0386 0x4004811500f2 0x4409800c8013))))) (q (q (q (q (w 0x12f419b80408033 0x20d4016c00109ba 0x4400b879501f2 0xa8c37a40338002) (w 0x1c4c50182e501d2 0x5c3ca84bd0326 0x226a022c0010022 0x311406d81370706)) (q (w 0x9dc13d828b02ba 0x277442988170736 0x1f445b8831f0a2a 0x5c3ca80f90572) (w 0x443e78519096a 0x1af203cc001012e 0x23a42a08b4501a6 0xc7c03c843108ba))) (q (q (w 0x1f3c07c80090f96 0x214a03cc0010022 0x146402280791406 0x3e401982b90f9e) (w 0x5c3ca812b0faa 0x2dc400887d10f96 0x49a019c0010012 0x412640458002)) (q (w 0x21e000824a80f3 0x1d8a049c001049d 0x405340998002 0x29600082ca813f) (w 0xc7a053c00105f9 0x411740b38002 0x2de000812c816b 0x169a05cc00103fd)))) (q (q (q (w 0x42e340bf8002 0x30e00082268183 0x1ee2062c0010d69 0x442c40c78002) (w 0x32e000865e8193 0xaea068c0010535 0x442e40d38002 0x19e000806681b3)) (q (w 0x247a070c0011211 0x44a740e78002 0x3ce00086d281e3 0x192a07ac0010945) (w 0x408040f78002 0x406000894a81f7 0x56a001c0010005 0x404b41038002))) (q (q (w 0x416000856a812f 0x25ba083c0010bdd 0x400b41098002 0x42e0008280802f) (w 0x52086c0010241 0x404d40158002 0x44600081968137 0x23a089c0010235)) (q (w 0x407e408f8002 0x37e00080de81fb 0xbe208bc0010601 0x405041198002) (w 0x2862e581028003 0x3aa081c0090529 0x15542a9888712b6 0x13f42f182b90af6)))))) (q (q (q (q (q (w 0x4fc2e8800f0a9e 0x46e5b4898281d7 0x3ac08fcd730041 0xb40818011002e) (w 0xcc0418004805b 0x22b404940058206 0x16bc3e180b7168a 0x6a440685e30166)) (q (w 0x25c09588010a32 0x2e413880d68127 0x1cac3f6855f0336 0x3dc25a80110166) (w 0x350c27b40b38a32 0x25c04980b30aba 0x6a440682b9096a 0x46c09588010a32))) (q (q (w 0x6a440680330022 0x4ac01688010a32 0x4ac3d180050206 0x160818017000a) (w 0x44214812b0f19 0x1600480050f06 0x1f52004c0b50335 0x3c3f2401181f2)) (q (w 0x5c3ca402d8fc6 0x8c413c8bca8067 0x382049c2b901da 0x16422b8867142e) (w 0x29bc05d86f700ea 0x1f7c04987150bc6 0x166002809d0572 0x1bdc04480130e29)))) (q (q (q (w 0x1f243ef80591196 0x1f643cb8b710f02 0x27c08680788027 0x2bc416b4059814e) (w 0x3243ed407587b2 0x1f8c00987d9000a 0x1e6a009c441002e 0x4a03cc005174e)) (q (w 0x1df40794089974e 0x2b5c12e82bd105a 0x1e8c6cf8817006a 0x2dc400984730f3e) (w 0x24e00284b109ba 0x1e600980790112 0x80408980090185 0x27e108800986a2))) (q (q (w 0x1e7404f80350e1d 0x4c5b88ba70f3e 0x23604680128167 0x1e1203cc0790166) (w 0x2a7401240b3800a 0x12c440b82b5105a 0x962f184730a06 0x1c205bcb710166)) (q (w 0x2402586ef01de 0x11cc556870d0f0e 0x2400283048013 0x1e343bd8b71016e) (w 0x2a8a004c0790026 0x251406385ad021a 0x2940368413013a 0x234038c009000a))))) (q (q (q (q (w 0x11cc5a8878680f3 0x4c046c77f022a 0x26004807900e2 0x1e1401287f7046d) (w 0x88c10a8a51153a 0x178c0098473174e 0x1e32012c00516e2 0x4c0128071974e)) (q (w 0x29c049803a804b 0x10c42f18a9d013a 0x205c0e880f30866 0x144401a847315ae) (w 0x943d1879f0f36 0x140098b710012 0xa7a012c0250ef6 0x4c5d387850a22))) (q (q (w 0xd60098071000a 0x1e6c3d18511051d 0x9401a803b800a 0x229437740258012) (w 0x2242098019006b 0x1c6012801308e6 0x4543ce8c5b0ef5 0x4c03880050f36)) (q (w 0x232004c0250012 0x4c0128009174e 0x1e545a8879c80e3 0x9408a800900e2) (w 0x2600b801308e6 0x1e00480070025 0x1a004c0050fb5 0x205a009c09d012a)))) (q (q (q (w 0xae428a803f08f2 0x1f34009809d022e 0x1400480070106 0x1e12004c0050f0a) (w 0x1c08b8173106a 0x1fe400281150fe6 0x21a004c0050012 0x87c38a80a70132)) (q (w 0x106c20e82770b3a 0x14cc0f1824905ae 0x123c25889dd102e 0x178c15c8b71000e) (w 0xa343ef8852804b 0x2dc401280e50e2a 0x1e0400380090572 0x1c2478074804b))) (q (q (w 0xae43e487df0012 0x2dc4003848f0852 0x960488021004a 0x256c4ee831100c5) (w 0x9400482b90bc6 0xfe00380e5053e 0x3a405e85eb00c1 0x256c568888305c6)) (q (w 0xb6415c85e31406 0x43c3b580830fa2 0x43c14f8007004a 0x13f201fc007007e) (w 0xfc0038017021e 0x20c08787c6807f 0x9401f8005000e 0x1864e98024807f))))))) (q (q (q (q (q (q (w 0x802038c09b0f85 0x18440040758422 0x1f5403880b900ea 0x1e8c056803f0026) (w 0xfc00987d5002e 0x2ac07a800c8027 0x1c01fc411013a 0x2441a806280c3)) (q (w 0x1c24780610852 0x5c38740638026 0x1d600b879e80e3 0x4c03080170075) (w 0x6d4098403b80c6 0x29c06d8001011e 0x6a000c0050132 0x55c22d82691ac6))) (q (q (w 0x6e00280070822 0x3438180651605 0x2ef45e981e903ee 0x83440b846b094a) (w 0x1044080801b0e42 0x1e8c15c8013000e 0x3200dc03b002e 0x36c058819b00b6)) (q (w 0x1e4405c809701ae 0x248423b82610382 0x2cd439082b90c1e 0x241eb85e3166e) (w 0x1f5400b87a3106a 0x94009878d0036 0x1f545b4803b0f82 0x5c3d1878d0036)))) (q (q (q (w 0x16ec00040138076 0x5cc00340018182 0x316c06a401b8026 0x129a01dc009004a) (w 0x205c23584151622 0xae401d83d70626 0x1744003862b004a 0x1e004801b0026)) (q (w 0x1c3bf89d30f0d 0x4c08a802500c2 0x4bc62d8118800f 0x4c0128009000e) (w 0x47405540078036 0x4e00b87a28013 0x64437d80ef006d 0x1f9c198806f0e32))) (q (q (w 0x1fd426e807f1952 0x1f6c3fd800f07ce 0x2dc400380050ff2 0x2294576847e8037) (w 0x9600380ef1176 0x1bdc025814b0309 0x1c543f28111004a 0x12c45b88ae900de)) (q (w 0x1c00d85030fbe 0x1f64087802c804b 0x963f18007004a 0x217a01bc05d01cd) (w 0xee219813b07aa 0xec24d8a3b0331 0x2a445738aed0d26 0x17607785030962))))) (q (q (q (q (w 0xedc261818d1aed 0x2ba402e864700c3 0x140c1988bdf0962 0xfc14a405d800e) (w 0x445b8805d00c7 0x6c281802500f6 0x64401a405d800e 0x1c3c78b71031a)) (q (w 0x12c4072829515d2 0x140c012807b0022 0xd6003805d0036 0xd4386806f0115) (w 0x1ec0088b7100ba 0x1c012801b0a06 0x3944e98010806b 0x11c4556405d800e))) (q (q (w 0x103423580ca80f3 0x203408882d50312 0x105c3e18059000e 0x94198848f0012) (w 0xa52004c035012e 0x26012800900ba 0x1e42368ae90985 0x1c28284b1155a)) (q (w 0xd4004872100c6 0x1765b8801b004a 0x1c8402e89030021 0xd4012801b0012) (w 0x16b430e4009800e 0x6e04c80fb0412 0x34a012c0070fc9 0xa5403787230252)))) (q (q (q (w 0x36408480bf007e 0x244018011003e 0x1c4784035800e 0x2dc40128035000a) (w 0x8740ba8258806b 0x1040788109043e 0xb54024810d00b2 0x10604e8111001a)) (q (w 0x104024c09f001d 0x32020c035001e 0x44c0cd80b500b2 0x1c6c10883510402) (w 0xd400780090082 0x2a443e9803a8083 0x1e1c024870c8077 0x10601a80090082))) (q (q (w 0x1bc14a803f001d 0xd601a804116e2 0x27c400403f8fc6 0x234a020c0350012) (w 0x804089819b01ba 0x156c1a885cf0422 0x1c840048801101a 0x10600380350082)) (q (w 0x3541eb843f00e5 0xd401f80090082 0x5a4400403f800a 0xfc3f7880d0012) (w 0x31a004c007006a 0xd600383e7003e 0x140038c570ff5 0x1b401a87d7034e)))))) (q (q (q (q (q (w 0x1c00481730fe2 0xd600485d10042 0xd201fc10d0019 0x2600480a500ae) (w 0x2401ac0170f49 0x2ba403e4041800e 0xd7c024879d0962 0x1c0048d9d0f36)) (q (w 0x1260208b71000a 0x12c43238ae900c1 0xfc0bf4059800e 0x12c02c879d06a2) (w 0x8646ce879b06be 0x1c00280090de2 0x1dec024870f1902 0x4c00b800916e2))) (q (q (w 0x22c008403f8012 0xaa01fc007007e 0xfc1f3800f0012 0x15c3d2402b8082) (w 0x1c004802b014a 0x13c1604009802e 0x762015c0090562 0x66439f403f820a)) (q (w 0x2a4457285bd0cc6 0x1ada020c009015e 0x1b1405480d300a2 0x1c1408382c90032) (w 0x1f9403781490e46 0x1fc43e28809014e 0x36400480070f1e 0x1c01a8007003e)))) (q (q (q (w 0x1a4c1ca803a8033 0x20445d88a501de 0x1bc38a805f0dee 0x245b887810fbe) (w 0xa42158a66803f 0xddc03385ed064e 0x1404e81b30016 0x10c455782968053)) (q (w 0x22ec1e081f71372 0x231a01dc0090086 0x6c2f0803d0862 0x3fc2468a670716) (w 0x173c48e800d01be 0xde19080368037 0xa62e780fd0051 0x16c52b83f70005))) (q (q (w 0xdc01482d50582 0x10400d8099001a 0x1872001cb71052a 0xbc04c85f70146) (w 0x6e02282c1004e 0x15a445f80cf0215 0x114068801b0366 0x173c04c8003001a)) (q (w 0x31410f80e28007 0x8c026401b96e2 0x297418d8d210036 0x1bec37f80030072) (w 0x1ac2e7855b0076 0x2dc414a806f0a2a 0x1c00280090132 0x154018400380be))))) (q (q (q (q (w 0x118427c401b8642 0xb04164815100a6 0x237c46984bf1366 0xcf4005848b0bda) (w 0xa6004855b0b9e 0x123403288d302d9 0x11c00d80290792 0x156c2e7809d001a)) (q (w 0x7c410e84f88037 0xf3c4b1807702a2 0x156c2e7833d0052 0x11455280090582) (w 0x6c0068023004e 0x1c6c0a486e7001b 0x1bc03480030e3a 0x645b88295003e))) (q (q (w 0x318a001c0070012 0x1c7c690816304f6 0x1bbc02181f704de 0x1e243c2870d00be) (w 0x145414a806f0006 0x240038b710032 0x140004003800a 0x22ec2188db50012)) (q (w 0x17c6178703052a 0x3438140018012 0xa3400e826f1002 0xa543c687210042) (w 0x40038009185e 0x1d92000c0190006 0x31b46b5813508d6 0xcac33d8b6f0056)))) (q (q (q (w 0xc6c52e81eb062e 0x10c1e089b90102 0x17c2e7855b0de2 0x316c289803f0f3a) (w 0x14004811700ea 0x1e7400686f08007 0xc0388c81002e 0x2dc414a835f18b6)) (q (w 0x1c00481170232 0x30bc0094003800a 0x600080190006 0x4400a8c5b193d) (w 0x3e406a87cd0fae 0x1dfc00280070012 0x20e425240018002 0x834208845b010a))) (q (q (w 0xcac56640038202 0x121c03283b30bfe 0xebc0058ce10862 0x2c9c38286c5035e) (w 0x200c0018723051a 0x1fec08080a718b6 0x940028009000e 0x43eb80d90f1e)) (q (w 0x2840084003800e 0x4001807f000e 0x1fc00380348007 0x600080030066) (w 0x1ec016400387ce 0x1c40687fb0a22 0x1400180010012 0x2c00787e28017)))))))) (q (q (q (w 0x1fe41898bbb0006 0x4005800f0fde 0x332006c0050006 0xf5c3fc87a30f22) (w 0x2c007878d005a 0xc0008009001a 0x260a008c005000e 0x1e8c18980111836)) (q (w 0x34005800f0ff2 0x2e00280030002 0x2400585d1023d 0x26940d088b28013) (w 0x45400487e90fe6 0x1400180010016 0x10fc62b80b28007 0x2c2e88021052a))) (q (w 0x2a001c0010006 0x274c00040058882 0x2605088028003 0x45400480010009) (w 0x5c00380030016 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h62 h64 h75 h76 h79 h80 h92 h100 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4151,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u120 Z1215 120),Z2168,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z465,(R u62 Z1510 62),Z2411,Z3545⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),Z2647,Z3913⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),(R u120 Z2903 120),(R (R Z4055 u91 91) u107 107)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1239 57),(R u37 Z2291 37),Z3296⟩,⟨Z502,Z1538,Z2472,Z3645⟩,⟨Z923,Z1756,(R u120 Z2680 120),Z3958⟩,⟨(R u21 Z1078 21),(R Z1983 u167 167),(R u121 Z2931 121),Z4074⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2342,Z3325⟩,⟨Z683,(R Z1576 u15 15),Z2554,Z3767⟩,⟨Z946,(R u36 Z1822 36),Z2753,Z4012⟩,⟨Z1129,(R u36 Z2029 36),(R u121 Z2975 121),Z4097⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1455 21),(R Z2376 u126 126),Z3488⟩,⟨(R u79 (R u75 Z763 75) 79),Z1620,Z2607,Z3854⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1896 101),(R u120 Z2840 120),(R Z4034 u91 91)⟩,⟨(R u85 Z1169 85),(R u57 Z2083 57),Z3105,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4160,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1219,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3231⟩,⟨Z477,Z1514,(R u79 Z2418 79),Z3557⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),(R u36 Z2655 36),Z3943⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),(R u120 Z2908 120),(R Z4059 u91 91)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1251 57),(R u101 Z2311 101),Z3300⟩,⟨(R u76 (R u75 Z600 75) 76),(R Z1549 u126 126),(R Z2485 u80 80),Z3668⟩,⟨Z927,(R Z1762 u100 100),Z2688,(R Z3985 u91 91)⟩,⟨(R u21 Z1085 21),(R u101 Z1996 101),(R u121 Z2935 121),Z4082⟩⟩,⟨⟨(R u76 Z181 76),(R Z1336 u92 92),(R u62 Z2346 62),Z3357⟩,⟨(R Z695 u142 142),(R u79 Z1582 79),(R (R Z2565 u58 58) u178 178),Z3794⟩,⟨Z957,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2791 120),Z4019⟩,⟨(R u21 Z1140 21),(R u120 Z2047 120),(R u121 Z2982 121),(R Z4114 u107 107)⟩⟩,⟨⟨(R u79 Z346 79),(R u85 Z1481 85),(R Z2381 u126 126),Z3495⟩,⟨Z791,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3899⟩,⟨Z1019,Z1905,Z2852,Z4039⟩,⟨Z1182,Z2124,(R u57 Z3117 57),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1223 120),(R u76 Z2262 76),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z481 u12 12),(R u62 Z1518 62),Z2437,Z3609⟩,⟨Z901,(R u36 Z1725 36),Z2662,Z3948⟩,⟨(R u85 Z1065 85),(R u37 Z1960 37),(R u57 Z2923 57),Z4065⟩⟩,⟨⟨Z87,(R (R Z1282 u73 73) u91 91),Z2329,(R u120 Z3310 120)⟩,⟨(R u79 Z647 79),Z1553,(R u57 Z2490 57),Z3694⟩,⟨Z932,(R u36 Z1773 36),(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z2939 121),Z4086⟩⟩,⟨⟨Z284,(R Z1340 u92 92),Z2351,Z3417⟩,⟨Z717,(R u79 Z1589 79),Z2588,Z3816⟩,⟨(R (R Z983 u67 67) u91 91),(R u37 Z1879 37),Z2806,(R Z4024 u107 107)⟩,⟨(R u21 Z1144 21),(R u120 Z2057 120),Z3052,Z4118⟩⟩,⟨⟨(R Z401 u80 80),(R u85 Z1490 85),Z2387,Z3505⟩,⟨(R (R Z798 u12 12) u15 15),(R (R Z1655 u80 80) u92 92),Z2636,Z3903⟩,⟨Z1031,(R u37 Z1910 37),(R u120 Z2890 120),Z4043⟩,⟨Z1193,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3155 u126 126),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1227 120),Z2276,Z3261⟩,⟨(R u76 Z498 76),Z1527,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨Z908,Z1729,(R u120 Z2674 120),Z3953⟩,⟨(R u85 Z1073 85),(R u37 Z1971 37),(R u57 Z2927 57),Z4070⟩⟩,⟨⟨Z141,Z1296,Z2336,Z3319⟩,⟨Z671,Z1560,Z2545,Z3755⟩,⟨Z942,Z1785,(R u101 (R u85 Z2736 85) 101),Z4002⟩,⟨(R u85 Z1110 85),Z2020,(R u121 Z2943 121),Z4090⟩⟩,⟨⟨Z288,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2366,Z3469⟩,⟨(R Z721 u80 80),Z1606,Z2592,Z3821⟩,⟨Z992,(R u101 Z1891 101),(R Z2830 u56 56),Z4028⟩,⟨(R u85 Z1159 85),(R u57 Z2070 57),(R Z3101 u92 92),(R Z4124 u107 107)⟩⟩,⟨⟨(R u1 Z411 1),Z1503,Z2399,Z3521⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,Z2643,Z3909⟩,⟨Z1038,(R u101 Z1932 101),(R u120 Z2894 120),Z4049⟩,⟨(R Z1205 u56 56),Z2164,(R u62 Z3178 62),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4153,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1216,Z2169,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z466,Z1511,(R u79 Z2412 79),Z3547⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2649,Z3915⟩,⟨(R u21 Z1046 21),(R u101 Z1938 101),(R u120 Z2904 120),(R Z4056 u91 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),(R Z2299 u173 173),Z3297⟩,⟨Z503,Z1540,Z2475,Z3661⟩,⟨Z924,Z1758,Z2682,Z3960⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),(R u121 Z2932 121),Z4076⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u62 Z2343 62),Z3327⟩,⟨Z684,(R Z1577 u15 15),Z2560,Z3769⟩,⟨Z954,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u62 Z2770 62),Z4016⟩,⟨(R u21 Z1130 21),(R Z2035 u56 56),(R u121 Z2976 121),Z4098⟩⟩,⟨⟨(R u79 Z334 79),(R u21 Z1462 21),(R Z2378 u126 126),Z3489⟩,⟨(R u79 (R u75 Z768 75) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2610,Z3866⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1898 101),(R u120 Z2841 120),Z4035⟩,⟨(R u85 Z1170 85),(R u121 Z2096 121),(R u62 (R u57 Z3106 57) 62),(R Z4130 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4161,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1220,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z478,(R u62 Z1515 62),(R u79 Z2424 79),Z3598⟩,⟨Z897,Z1712,Z2656,Z3944⟩,⟨(R u85 Z1061 85),Z1957,(R u120 Z2909 120),(R Z4060 u91 91)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1254 57),(R u101 Z2317 101),(R u120 Z3307 120)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R Z1550 u126 126),(R Z2486 u80 80),Z3670⟩,⟨Z928,Z1765,(R u120 Z2691 120),(R Z3986 u91 91)⟩,⟨(R u21 Z1086 21),(R u101 Z1997 101),(R u121 Z2936 121),(R Z4083 u107 107)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1337 u92 92),Z2347,Z3380⟩,⟨(R Z696 u142 142),Z1583,(R (R Z2567 u58 58) u178 178),Z3810⟩,⟨Z959,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2792 120),Z4020⟩,⟨(R u21 Z1141 21),(R u120 Z2051 120),(R u121 Z3026 121),Z4115⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u85 Z1484 85),Z2382,Z3496⟩,⟨Z792,Z1636,(R (R Z2618 u59 59) u179 179),Z3900⟩,⟨Z1022,(R u37 Z1906 37),(R u120 Z2887 120),(R Z4040 u107 107)⟩,⟨Z1187,Z2135,(R u57 Z3118 57),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1224 120),(R u76 Z2265 76),Z3258⟩,⟨(R Z483 u12 12),(R u62 Z1519 62),Z2439,Z3610⟩,⟨Z903,(R u36 Z1726 36),(R u36 Z2663 36),Z3950⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R u57 Z2924 57),Z4066⟩⟩,⟨⟨(R u1 Z91 1),Z1288,(R u62 Z2332 62),(R Z3313 u126 126)⟩,⟨(R u79 Z648 79),Z1554,Z2511,Z3742⟩,⟨Z934,(R u36 Z1774 36),(R u37 (R u21 Z2716 21) 37),Z3996⟩,⟨(R u85 Z1107 85),Z2009,(R u121 Z2940 121),Z4087⟩⟩,⟨⟨Z285,Z1352,Z2356,Z3418⟩,⟨(R Z718 u80 80),(R u79 Z1595 79),Z2589,Z3817⟩,⟨(R (R Z988 u67 67) u91 91),(R u37 (R Z1888 u5 5) 37),Z2823,Z4025⟩,⟨(R Z1154 u151 151),(R Z2059 u100 100),Z3084,Z4119⟩⟩,⟨⟨(R Z403 u80 80),(R u85 Z1493 85),Z2388,Z3506⟩,⟨(R (R Z799 u12 12) u15 15),(R Z1656 u80 80),Z2639,Z3905⟩,⟨Z1034,(R u37 Z1911 37),(R u120 Z2891 120),Z4044⟩,⟨Z1194,(R (R Z2142 u58 58) u170 170),(R u62 Z3166 62),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1228 120),(R u37 Z2278 37),Z3262⟩,⟨(R u76 Z499 76),Z1529,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635⟩,⟨Z920,Z1732,Z2675,Z3954⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u57 Z2928 57),Z4071⟩⟩,⟨⟨Z147,Z1305,(R u62 Z2339 62),Z3321⟩,⟨Z674,Z1562,Z2547,Z3756⟩,⟨Z943,Z1791,(R u101 (R u85 Z2742 85) 101),Z4004⟩,⟨(R u85 Z1111 85),(R u36 Z2022 36),(R u121 Z2944 121),Z4092⟩⟩,⟨⟨Z290,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2368,Z3470⟩,⟨(R Z723 u80 80),Z1608,Z2593,Z3823⟩,⟨Z995,(R u101 Z1892 101),(R u120 Z2837 120),Z4029⟩,⟨(R u85 Z1166 85),(R u57 Z2074 57),(R Z3102 u92 92),(R Z4125 u107 107)⟩⟩,⟨⟨(R u1 Z414 1),(R u62 Z1504 62),(R Z2404 u15 15),Z3522⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2644,Z3910⟩,⟨(R Z1039 u92 92),(R u101 Z1933 101),(R u120 Z2895 120),(R Z4050 u91 91)⟩,⟨(R Z1206 u56 56),Z2165,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4156,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u120 Z1217 120),Z2181,Z3211⟩,⟨Z469,Z1512,Z2416,Z3550⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R u36 Z2650 36),Z3917⟩,⟨(R u21 Z1050 21),(R u101 Z1939 101),(R u120 Z2906 120),(R Z4057 u91 91)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),(R u101 Z2304 101),(R u120 Z3298 120)⟩,⟨Z504,Z1543,(R Z2483 u80 80),Z3663⟩,⟨Z925,(R Z1760 u100 100),(R u120 Z2684 120),Z3982⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R u121 Z2933 121),Z4078⟩⟩,⟨⟨(R Z162 u12 12),Z1319,Z2344,Z3328⟩,⟨Z687,(R Z1578 u15 15),(R (R Z2562 u58 58) u178 178),Z3773⟩,⟨Z955,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u62 Z2771 62),Z4017⟩,⟨(R u21 Z1131 21),(R u120 Z2045 120),(R u121 Z2980 121),Z4101⟩⟩,⟨⟨(R u79 Z335 79),(R Z1470 u157 157),(R Z2379 u126 126),Z3491⟩,⟨(R u79 (R u75 Z769 75) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,Z3868⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1901 101),Z2849,Z4036⟩,⟨(R u85 Z1171 85),(R (R Z2112 u73 73) u107 107),(R u62 (R u57 Z3111 57) 62),(R Z4132 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4166,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u120 Z1221 120),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z479,(R u62 Z1516 62),(R u79 Z2428 79),Z3604⟩,⟨Z898,(R u36 Z1723 36),(R u36 Z2657 36),(R Z3945 u91 91)⟩,⟨(R u85 Z1062 85),Z1958,(R u120 Z2910 120),(R Z4062 u91 91)⟩⟩,⟨⟨(R u65 Z70 65),Z1256,(R u101 Z2320 101),(R u120 Z3308 120)⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1551 u126 126),(R Z2487 u80 80),Z3689⟩,⟨Z929,(R u36 Z1770 36),(R Z2697 u100 100),Z3988⟩,⟨(R u85 Z1103 85),(R u101 Z1998 101),(R u121 Z2937 121),(R Z4084 u107 107)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R Z1338 u92 92),(R u62 Z2348 62),Z3412⟩,⟨(R Z697 u142 142),(R u79 Z1587 79),Z2583,Z3811⟩,⟨Z962,(R u37 Z1873 37),(R u120 Z2795 120),Z4021⟩,⟨(R u21 Z1142 21),Z2052,(R u121 Z3027 121),Z4116⟩⟩,⟨⟨Z353,(R u85 Z1487 85),Z2383,Z3500⟩,⟨Z793,Z1647,(R (R Z2619 u59 59) u179 179),Z3901⟩,⟨Z1027,(R u37 Z1907 37),(R u120 Z2888 120),Z4041⟩,⟨Z1188,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3143 121),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1225,(R u76 Z2268 76),Z3259⟩,⟨(R u76 Z496 76),(R u62 Z1520 62),Z2444,Z3612⟩,⟨Z904,(R u36 Z1727 36),(R u36 Z2667 36),(R Z3951 u107 107)⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),(R u57 Z2925 57),Z4068⟩⟩,⟨⟨(R u1 Z92 1),Z1293,Z2333,Z3317⟩,⟨(R u79 Z660 79),Z1557,(R u121 Z2516 121),Z3752⟩,⟨Z936,(R u36 Z1775 36),(R u37 (R u21 Z2719 21) 37),(R Z3998 u107 107)⟩,⟨(R u85 Z1108 85),Z2011,(R u121 Z2941 121),Z4088⟩⟩,⟨⟨Z286,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2359,Z3420⟩,⟨(R Z719 u80 80),(R u79 Z1599 79),Z2590,Z3818⟩,⟨Z989,(R u101 Z1889 101),Z2824,Z4026⟩,⟨(R u85 Z1156 85),Z2064,Z3099,Z4121⟩⟩,⟨⟨(R Z404 u80 80),Z1496,Z2390,Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1657 u80 80) u92 92),Z2641,Z3907⟩,⟨(R Z1036 u92 92),(R u37 Z1913 37),(R u120 Z2892 120),Z4045⟩,⟨Z1196,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u62 Z3167 62),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1229,(R u37 Z2287 37),Z3263⟩,⟨(R u76 Z500 76),Z1532,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩,⟨Z921,Z1737,Z2677,Z3955⟩,⟨Z1076,(R u37 Z1973 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4072⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2340,Z3322⟩,⟨Z675,Z1566,Z2548,Z3757⟩,⟨Z944,(R (R (R Z1813 u67 67) u100 100) u107 107),(R u101 (R u85 Z2745 85) 101),Z4007⟩,⟨(R u85 Z1112 85),(R u36 Z2024 36),(R u121 Z2945 121),Z4093⟩⟩,⟨⟨Z291,Z1447,Z2370,Z3473⟩,⟨(R u79 (R u75 Z761 75) 79),Z1609,Z2594,Z3824⟩,⟨Z1001,(R u101 Z1894 101),(R u120 Z2838 120),Z4031⟩,⟨(R u85 Z1167 85),(R u57 Z2076 57),(R Z3103 u92 92),(R Z4126 u107 107)⟩⟩,⟨⟨(R u1 Z415 1),Z1506,(R Z2406 u15 15),Z3524⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),Z2645,Z3911⟩,⟨(R Z1040 u92 92),(R u101 Z1934 101),(R u120 Z2900 120),(R Z4052 u91 91)⟩,⟨Z1213,Z2166,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4157,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u120 Z1218 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3227⟩,⟨Z476,(R u62 Z1513 62),(R u79 Z2417 79),Z3551⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2651,Z3942⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),(R u120 Z2907 120),(R Z4058 u91 91)⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1248 57),(R u101 Z2310 101),(R u120 Z3299 120)⟩,⟨Z505,(R Z1548 u126 126),(R Z2484 u80 80),Z3665⟩,⟨Z926,(R Z1761 u100 100),(R u120 Z2686 120),Z3984⟩,⟨(R u21 Z1083 21),(R u101 Z1995 101),(R u121 Z2934 121),Z4081⟩⟩,⟨⟨(R u76 Z178 76),(R Z1335 u92 92),(R u62 Z2345 62),Z3352⟩,⟨Z690,(R Z1579 u15 15),(R (R Z2563 u58 58) u178 178),Z3774⟩,⟨Z956,(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2776 u56 56),(R Z4018 u91 91)⟩,⟨(R u21 Z1133 21),Z2046,(R u121 Z2981 121),Z4102⟩⟩,⟨⟨Z336,(R u85 Z1475 85),(R Z2380 u126 126),Z3493⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3896⟩,⟨Z1016,(R u101 (R Z1904 u69 69) 101),Z2850,Z4037⟩,⟨Z1180,Z2117,(R u62 (R u57 Z3112 57) 62),Z4133⟩⟩⟩,⟨⟨⟨Z35,Z1222,Z2261,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z480 u12 12),Z1517,Z2435,Z3608⟩,⟨Z899,(R u36 Z1724 36),(R u36 Z2661 36),Z3946⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),(R u120 Z2911 120),(R Z4064 u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),Z2325,Z3309⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1552 u126 126),Z2488,Z3690⟩,⟨Z930,(R u36 Z1771 36),Z2700,Z3991⟩,⟨(R u85 Z1104 85),(R u101 Z1999 101),(R u121 Z2938 121),Z4085⟩⟩,⟨⟨(R Z270 u5 5),Z1339,(R u62 Z2349 62),Z3415⟩,⟨Z707,Z1588,Z2586,Z3813⟩,⟨Z969,(R u37 Z1875 37),(R Z2804 u126 126),Z4023⟩,⟨(R u21 Z1143 21),(R u120 Z2053 120),(R u121 Z3036 121),Z4117⟩⟩,⟨⟨(R Z400 u80 80),(R u85 Z1488 85),Z2385,Z3501⟩,⟨Z797,(R (R Z1653 u80 80) u92 92),Z2630,(R Z3902 u91 91)⟩,⟨Z1028,(R u37 Z1908 37),(R u120 Z2889 120),Z4042⟩,⟨Z1190,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3144 121),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u120 Z1226 120),(R (R Z2270 u100 100) u107 107),Z3260⟩,⟨(R u76 Z497 76),Z1521,Z2450,Z3613⟩,⟨Z906,(R u36 Z1728 36),(R Z2669 u56 56),Z3952⟩,⟨(R u85 Z1069 85),(R u37 Z1970 37),(R u57 Z2926 57),(R Z4069 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),Z1294,(R u62 Z2335 62),Z3318⟩,⟨(R (R Z669 u69 69) u73 73),Z1558,Z2541,Z3754⟩,⟨Z941,Z1782,(R u37 (R u21 Z2720 21) 37),Z4000⟩,⟨(R u85 Z1109 85),(R u36 Z2016 36),(R u121 Z2942 121),Z4089⟩⟩,⟨⟨Z287,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),Z2362,Z3449⟩,⟨(R Z720 u80 80),(R Z1601 u91 91),Z2591,Z3820⟩,⟨Z990,(R u101 Z1890 101),(R Z2829 u56 56),Z4027⟩,⟨(R u85 Z1157 85),(R u57 Z2067 57),(R Z3100 u92 92),Z4123⟩⟩,⟨⟨(R Z405 u80 80),Z1500,Z2394,Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1658 u80 80) u92 92),Z2642,(R Z3908 u107 107)⟩,⟨(R Z1037 u92 92),(R u37 Z1915 37),(R u120 Z2893 120),Z4047⟩,⟨Z1199,Z2154,(R u62 Z3168 62),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1235,(R u37 Z2290 37),(R u120 Z3295 120)⟩,⟨(R u76 Z501 76),Z1537,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641⟩,⟨Z922,Z1755,(R u120 Z2678 120),Z3956⟩,⟨(R u21 Z1077 21),(R u37 Z1974 37),(R u121 Z2930 121),Z4073⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u62 Z2341 62),Z3323⟩,⟨Z678,Z1571,Z2551,Z3765⟩,⟨Z945,(R u36 Z1821 36),(R u101 (R u85 Z2746 85) 101),Z4008⟩,⟨Z1128,Z2026,(R u121 Z2974 121),Z4094⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1449 21),Z2373,Z3475⟩,⟨(R u79 (R u75 Z762 75) 79),Z1614,Z2600,Z3825⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1895 101),(R u120 Z2839 120),Z4033⟩,⟨(R u85 Z1168 85),(R u57 Z2080 57),(R Z3104 u92 92),(R Z4127 u107 107)⟩⟩,⟨⟨Z459,(R u62 Z1507 62),(R Z2408 u15 15),Z3525⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),Z2646,Z3912⟩,⟨(R Z1041 u92 92),(R u101 Z1936 101),(R u120 Z2902 120),(R Z4054 u91 91)⟩,⟨Z1214,Z2167,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
