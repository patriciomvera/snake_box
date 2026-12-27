import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2747164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126459138850916) (lf 57349) (lf 57349)) (lf 15906218149) (lf 9224371956933029675162) (lf 3375401)) (node (lf 918828891648401540) (lf 1499191) (lf 9076870068535266164902) (lf 3490135)) (node (lf 121506572230797) (lf 12819325111) (lf 7449944113) (lf 3506557)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 2089087) (lf 11274977320))) (node (node (node (lf 2483200005) (lf 17047576702) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 1576329145188302926) (lf 3391797)) (node (lf 1543675923) (lf 9076653869361651925142) (lf 15638257833) (lf 3162467)) (node (lf 122058542596238) (lf 680003) (lf 2023603) (lf 1925264)) (node (lf 10920940888539839889416) (lf 6376005711) (lf 9445881518900173848766) (lf 12080472116))) (node (node (lf 4764803079) (lf 97318457376912) (lf 59930162520133) (lf 3178821)) (node (lf 5704425477) (lf 12685107355) (lf 8389501005) (lf 3309933)) (node (lf 55528088969221) (lf 1630279) (lf 25233924200) (lf 1278072)) (node (lf 8560081976655523119240) (lf 14027448465) (lf 3514795) (lf 688195))) (node (node (lf 2751537157) (lf 33538661834789) (lf 61029808365639) (lf 3342667)) (node (lf 12282159239) (lf 139100906021045) (lf 7449927727) (lf 3252619)) (node (lf 125906229436549) (lf 1908873) (lf 68727732019293) (lf 15302156388)) (node (lf 1532079) (lf 12544200348022960848916) (lf 3522841) (lf 17047249022)))) (node (node (node (node (lf 1106053) (lf 138553766936676) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 1567303803656110156) (lf 3162411)) (node (lf 11745239183) (lf 1396149973036711958) (lf 66527500755045) (lf 3244381)) (node (lf 846763051944411276) (lf 140200551833775) (lf 1657385142991847472) (lf 3408255)) (node (lf 127005875314855) (lf 7315529805) (lf 69826438225983) (lf 11275165736))) (node (node (lf 10000343173) (lf 16040452239) (lf 1827023) (lf 3522869)) (node (lf 10134659219) (lf 101717107974313) (lf 893035) (lf 3375461)) (node (lf 319523) (lf 1728707) (lf 1859795) (lf 1277987)) (node (lf 101716168335525) (lf 5302181903) (lf 3162371) (lf 139650057355316))) (node (node (lf 10134560903) (lf 3959857203) (lf 59930162274341) (lf 3293509)) (node (lf 99516339626117) (lf 12550824091) (lf 68726792429613) (lf 3285391)) (node (lf 88253503491431971867082756) (lf 12027664488512300269574) (lf 8389615675) (lf 11275624488)) (node (lf 385069) (lf 1712273) (lf 3211529) (lf 15301640259))) (node (node (lf 11342520455) (lf 1387141674136125460) (lf 13208364209916567371814) (lf 3293521)) (node (lf 188425) (lf 139100905971869) (lf 69826438291535) (lf 3449251)) (node (lf 1368103) (lf 876621) (lf 1711436586065559612) (lf 1335403)) (node (lf 1417261) (lf 1540282755446358086) (lf 3178789) (lf 876628)))) (node (node (node (node (lf 1597575) (lf 15436021862) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 16980353229) (lf 3309867)) (node (lf 13892968591) (lf 105015777091751) (lf 66527500754985) (lf 3162463)) (node (lf 990895282651824268) (lf 4228358193) (lf 1007667) (lf 3539327)) (node (lf 127005875298439) (lf 15906513101) (lf 1720444884026638398) (lf 139649252048936))) (node (node (lf 13221601413) (lf 401455) (lf 17248805085) (lf 3506487)) (node (lf 14161207443) (lf 1531963) (lf 1941739) (lf 3506533)) (node (lf 1368227) (lf 46734412128261) (lf 17114783975) (lf 12215091254)) (node (lf 101716168335497) (lf 16040714439) (lf 3252619) (lf 12214517814))) (node (node (lf 11208351879) (lf 3959840787) (lf 13134568224772871192612) (lf 3227975)) (node (lf 5838659603) (lf 4094124085) (lf 130307497500845) (lf 3441009)) (node (lf 95119098552453) (lf 15503777927) (lf 17114833147) (lf 12215148598)) (node (lf 876591) (lf 6107619411) (lf 3391763) (lf 1925187))) (node (node (lf 11342585993) (lf 103916265447573) (lf 131407277777095) (lf 3424597)) (node (lf 155037179789339) (lf 4228341815) (lf 140203773452463) (lf 3187075)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 139105067180221) (lf 16912449571)) (node (lf 7315234853) (lf 1794139) (lf 3309861) (lf 17046683732)))) (node (node (node (node (lf 1089541) (lf 1925240) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 1826911) (lf 3277107)) (node (lf 936845489248256140) (lf 135802505322663) (lf 8121032745) (lf 3293535)) (node (lf 104463940632718) (lf 175926021685296) (lf 1666398938913718322) (lf 1179732)) (node (lf 1384489) (lf 15906480269) (lf 9445881521099734106334) (lf 12080283700))) (node (node (lf 7231862348606289805445) (lf 97318524493969) (lf 6913040483) (lf 3375425)) (node (lf 3556941843) (lf 4228341811) (lf 1941613) (lf 3424615)) (node (lf 29140078370853) (lf 15369609413) (lf 25233924200) (lf 15302099044)) (node (lf 101716705222793) (lf 1712209) (lf 3326211) (lf 15772074038))) (node (node (lf 13356032135) (lf 12148170899) (lf 1044961022799544484) (lf 3195211)) (node (lf 47832446984211) (lf 8389107765) (lf 1135037413930401964) (lf 3359091)) (node (lf 125905424130181) (lf 15638077637) (lf 17114816699) (lf 1335380)) (node (lf 1417379) (lf 51132995510293) (lf 3293463) (lf 1597560))) (node (node (lf 112710479126669) (lf 846777897163571348) (lf 9076870068535266394310) (lf 3359063)) (node (lf 120407060603027) (lf 8523341871) (lf 1076488969238724782) (lf 3391869)) (node (lf 88858040197222780681601030) (lf 1695939) (lf 1153060609606910140) (lf 98967321215016)) (node (lf 11879686285) (lf 6376087635) (lf 3227943) (lf 1925206))))) (node (node (node (node (node (lf 155653) (lf 15301697636) (lf 155653) (lf 155653)) (lf 15906349229) (lf 1810525) (lf 3408169)) (node (lf 918828892453707908) (lf 34638307680295) (lf 9076870067985174806694) (lf 3539287)) (node (lf 103914386137229) (lf 140200551866551) (lf 1657385143260479568) (lf 3539325)) (node (lf 96218610196615) (lf 1679437) (lf 69827243663455) (lf 11274993704))) (node (node (node (lf 4630683653) (lf 16912449656) (lf 4630683653) (lf 4630683653)) (lf 11745419407) (lf 17114587355) (lf 3424565)) (node (lf 3422724115) (lf 9076626847213796245654) (lf 15638241449) (lf 3228003)) (node (lf 999903581216882830) (lf 811075) (lf 2056419) (lf 1179768)) (node (lf 10920940892388331929608) (lf 7449747535) (lf 9408965512754617893054) (lf 15772057652))) (node (node (lf 2617434119) (lf 97318323159184) (lf 59930162520101) (lf 3195205)) (node (lf 5704687637) (lf 16845873339) (lf 8389500973) (lf 3342701)) (node (lf 29140078338053) (lf 56630687948871) (lf 2056315) (lf 16912711804)) (node (lf 8560118005452542083208) (lf 1712333) (lf 3547567) (lf 1597524))) (node (node (lf 1188972292462395396) (lf 29140480991253) (lf 56631493189671) (lf 3178833)) (node (lf 100065692762246) (lf 139100906021021) (lf 8523735119) (lf 3375481)) (node (lf 6641602578041397330052) (lf 1044949476048404616) (lf 68726792364093) (lf 15435874339)) (node (lf 1925295) (lf 1531274456545656852) (lf 3195163) (lf 704596)))) (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 1567320846287716428) (lf 3195179)) (node (lf 13892722831) (lf 1396146124410372118) (lf 57731273498665) (lf 3277149)) (node (lf 990878240020267148) (lf 17114325175) (lf 1657384043480219696) (lf 3441023)) (node (lf 127004935774343) (lf 6241755205) (lf 1720444884832075870) (lf 15771959336))) (node (node (lf 11074084997) (lf 8781505959783715618958) (lf 2089183) (lf 3359031)) (node (lf 10403094675) (lf 12416630964) (lf 909419) (lf 3391845)) (node (lf 417827) (lf 1859779) (lf 1859763) (lf 1335452)) (node (lf 101716705222823) (lf 7449862223) (lf 3187075) (lf 12214362166))) (node (node (lf 11208302727) (lf 3557187603) (lf 13134568226422340206660) (lf 3342661)) (node (lf 98966046916740) (lf 16845856923) (lf 110016824868412175078228012) (lf 3342703)) (node (lf 88255274378863047984037892) (lf 12027736546106338197510) (lf 8523833435) (lf 12080021539)) (node (lf 483373) (lf 5839167571) (lf 3227913) (lf 15302418532))) (node (node (lf 92918464454789) (lf 1387137825643986964) (lf 13208337187768711561254) (lf 3342673)) (node (lf 172041) (lf 139100905906333) (lf 69826438291503) (lf 3473785)) (node (lf 30239724216359) (lf 745551) (lf 14020088513050138345532) (lf 1925283)) (node (lf 3288703013) (lf 1540282755446358038) (lf 3195173) (lf 1925204)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 14832738461) (lf 3326251)) (node (lf 927837190414786694) (lf 105015777091735) (lf 8121032805) (lf 3211615)) (node (lf 10403111055) (lf 516157) (lf 811091) (lf 11275468840)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 14093884496544365527102) (lf 100067638165556))) (node (node (lf 11074183301) (lf 3288703017) (lf 1827025) (lf 3522871)) (node (lf 14161240211) (lf 4228358203) (lf 1958123) (lf 3539301)) (node (lf 1466531) (lf 55531042021381) (lf 17114783927) (lf 1278019)) (node (lf 128105521160359) (lf 13893165199) (lf 3260675) (lf 125356540198966))) (node (node (lf 13355835527) (lf 92484965266054652776169490) (lf 13134568226422339960868) (lf 3293511)) (node (lf 3691175943) (lf 8389107771) (lf 139104127393965) (lf 3457393)) (node (lf 125905692598437) (lf 1035941177349128326) (lf 16980599003) (lf 1597475)) (node (lf 876603) (lf 5839151123) (lf 3490067) (lf 1597547))) (node (node (lf 86321394720901) (lf 101716973625493) (lf 131407277777063) (lf 3473749)) (node (lf 10537361555) (lf 8523341883) (lf 131407143362735) (lf 3219847)) (node (lf 56627600613383) (lf 1679555) (lf 141304224653501) (lf 16912769148)) (node (lf 7315365933) (lf 6376104027) (lf 3326245) (lf 15301640278)))) (node (node (node (node (lf 1409359877) (lf 16912449643) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 69825364451415) (lf 3309875)) (node (lf 936845489248256136) (lf 135801968320663) (lf 13282196222757368004648) (lf 3318163)) (node (lf 122056126677134) (lf 1597507) (lf 2056439) (lf 1179734)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 9445881521099734106302) (lf 12080300084))) (node (node (lf 1105927) (lf 97318390276241) (lf 106993846205060452603936802) (lf 3408193)) (node (lf 5704425491) (lf 4228341787) (lf 8389501029) (lf 3457383)) (node (lf 55528357437477) (lf 13758931077) (lf 25233924200) (lf 15436316774)) (node (lf 128105521225897) (lf 184723389923404) (lf 3350935) (lf 12214796342))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 1062975421309026468) (lf 3244363)) (node (lf 47832446984199) (lf 8389107757) (lf 1957999) (lf 3391859)) (node (lf 99517413499013) (lf 1908933) (lf 16846119099) (lf 704547)) (node (lf 1532077) (lf 1531274456545771588) (lf 3375385) (lf 16912449603))) (node (node (lf 95118293049477) (lf 828761849185206420) (lf 9076870068535266394278) (lf 3408215)) (node (lf 12550627475) (lf 69823216705591) (lf 1144045712696787118) (lf 3416479)) (node (lf 88859811084653856798556166) (lf 1794255) (lf 1153060609606779068) (lf 100066832859176)) (node (lf 15906250925) (lf 8255168603) (lf 3260711) (lf 983126))))) (node (node (node (node (node (lf 155655) (lf 15772450916) (lf 155655) (lf 155655)) (lf 15906218125) (lf 68725718605909) (lf 3457321)) (node (lf 9731956871) (lf 34638307581975) (lf 1908841) (lf 3359067)) (node (lf 121506572181645) (lf 17114325179) (lf 1657385143260479536) (lf 3359103)) (node (lf 127005338443943) (lf 5436448837) (lf 69827243663423) (lf 125355600674856))) (node (node (node (lf 4630814725) (lf 17046683768) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 1827035) (lf 3473717)) (node (lf 3422740499) (lf 9076653869361651826838) (lf 128108541542568) (lf 3309923)) (node (lf 1335331) (lf 1614019) (lf 2056403) (lf 16912613500)) (node (lf 10920940892388331913224) (lf 6375989319) (lf 17249067261) (lf 12080578612))) (node (node (lf 4764917767) (lf 1466419) (lf 55531981545509) (lf 3227973)) (node (lf 46732801122309) (lf 12819325083) (lf 7315497005) (lf 3211631)) (node (lf 55528894341157) (lf 47834057990151) (lf 8523849851) (lf 17046929534)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 3383707) (lf 704579))) (node (node (lf 92918464454791) (lf 33538661720085) (lf 61029808136231) (lf 3211601)) (node (lf 188437) (lf 103915996946589) (lf 8523735087) (lf 3408249)) (node (lf 8412490009117514285188) (lf 647245) (lf 1711436586065690716) (lf 15436374118)) (node (lf 1925307) (lf 52232641470535) (lf 3244315) (lf 15301640276)))) (node (node (node (node (lf 1597573) (lf 15435915366) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 16980353243) (lf 3244331)) (node (lf 11745222791) (lf 1396149973036613654) (lf 8121032807) (lf 3293533)) (node (lf 990895282651873428) (lf 17114325167) (lf 1007715) (lf 3473791)) (node (lf 127005875364007) (lf 7315497029) (lf 1720444884832075838) (lf 11275272232))) (node (node (lf 10000375941) (lf 1450033) (lf 17114587355) (lf 3408183)) (node (lf 14161191059) (lf 12416630952) (lf 876643) (lf 3424613)) (node (lf 811043) (lf 1613893) (lf 1728691) (lf 11275567144)) (node (lf 97318121824393) (lf 6375989263) (lf 3195139) (lf 13087719478))) (node (node (lf 13355786375) (lf 3959873587) (lf 13134568226422340206628) (lf 3162439)) (node (lf 1237015) (lf 9224227824150620029082) (lf 139104127590605) (lf 3375473)) (node (lf 88255274414894044026257412) (lf 15503843527) (lf 8523833403) (lf 12080930868)) (node (lf 876589) (lf 6107603027) (lf 3326217) (lf 15436636262))) (node (node (lf 9731907717) (lf 1387141674136010772) (lf 13208364209916567142438) (lf 3375445)) (node (lf 153933104447496) (lf 1135011022429913260) (lf 110621361574202983892762670) (lf 3506553)) (node (lf 56628003282983) (lf 876623) (lf 1711436585126035516) (lf 983075)) (node (lf 7315267629) (lf 1540278906820018198) (lf 3227941) (lf 983124)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 16980353181) (lf 3522863)) (node (lf 792713258540826760) (lf 101717107859607) (lf 7047258153) (lf 3244383)) (node (lf 14966546575) (lf 516145) (lf 811059) (lf 12080775220)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 141304358985967) (lf 12080144436))) (node (node (lf 13221666949) (lf 401453) (lf 140752388325584) (lf 3277119)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 1925347) (lf 3359079)) (node (lf 1859747) (lf 11953868503918561476612) (lf 16577781943) (lf 1278036)) (node (lf 101716705222821) (lf 16040714383) (lf 3293443) (lf 126456051843126))) (node (node (lf 11208417415) (lf 12282405043) (lf 1062977070778040516) (lf 3342663)) (node (lf 5838659591) (lf 68723570860085) (lf 1135037413930598572) (lf 3482023)) (node (lf 99517145063557) (lf 1630405) (lf 16980598971) (lf 1335363)) (node (lf 10994736881380318609442) (lf 14698569875) (lf 3522835) (lf 1925315))) (node (node (lf 95117487743109) (lf 103915996881045) (lf 131407143297191) (lf 3490133)) (node (lf 12550643867) (lf 4228309039) (lf 140203773255855) (lf 3342715)) (node (lf 56628540203047) (lf 1794253) (lf 139104127525053) (lf 17046683683)) (node (lf 11879686309) (lf 8255152219) (lf 3162407) (lf 15435874390)))) (node (node (node (node (lf 2483101701) (lf 16913358972) (lf 2483101701) (lf 2483101701)) (lf 11879702671) (lf 69825364418639) (lf 3326259)) (node (lf 936845489248239752) (lf 7010591510958326464662) (lf 15638257893) (lf 3342687)) (node (lf 122058542629014) (lf 565315) (lf 2023651) (lf 15302000740)) (node (lf 22542605918217) (lf 1695823) (lf 9445881521099733975230) (lf 125356405981236))) (node (node (lf 1543577607) (lf 97318457409704) (lf 15504023779) (lf 3522881)) (node (lf 46732801122323) (lf 8254906427) (lf 7315693645) (lf 3506535)) (node (lf 29139809902597) (lf 15369543813) (lf 3080313) (lf 1278059)) (node (lf 6789194545579406164104) (lf 1712335) (lf 3416479) (lf 138550679928886))) (node (node (lf 1122313) (lf 12282388627) (lf 1062977070777794724) (lf 3260747)) (node (lf 10256777044238822162438) (lf 68723570810925) (lf 8523735143) (lf 3424627)) (node (lf 125906229502117) (lf 1908945) (lf 9372081034554964132026) (lf 1335382)) (node (lf 1925293) (lf 1531274456545771540) (lf 3408153) (lf 16913031292))) (node (node (lf 112710479093893) (lf 846776247694688404) (lf 8781695141208057757862) (lf 3424599)) (node (lf 86322065875085) (lf 69823216672815) (lf 7449976913) (lf 3441021)) (node (lf 88859811120682653817520134) (lf 1794243) (lf 1139548160517701820) (lf 11274838056)) (node (lf 12684992677) (lf 104576584825608357357961242) (lf 3309863) (lf 16912449622))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301804132) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 68725718556749) (lf 3522857)) (node (lf 113809185431687) (lf 1396149973036711974) (lf 7047274597) (lf 3178845)) (node (lf 121508719730837) (lf 12819292335) (lf 1657385143260282928) (lf 3383707)) (node (lf 100616656707719) (lf 6241787981) (lf 69827243532351) (lf 126455112319016))) (node (node (node (lf 9463472261) (lf 139654889193596) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 17114587343) (lf 3506485)) (node (lf 82814444134824463330082835) (lf 9076653868811560468630) (lf 1925227) (lf 3342691)) (node (lf 303139) (lf 1630403) (lf 2056371) (lf 17046831230)) (node (lf 97318121824421) (lf 7449731143) (lf 17249059068) (lf 138550545711156))) (node (node (lf 4765048839) (lf 3691421747) (lf 57731139018789) (lf 3260741)) (node (lf 99516339626131) (lf 16845889723) (lf 68726792429645) (lf 3260783)) (node (lf 55528894275589) (lf 56630687883271) (lf 8389615707) (lf 11274616867)) (node (lf 8560118009301034107016) (lf 14027432081) (lf 3178761) (lf 1597526))) (node (node (lf 9731907719) (lf 1387141674136125476) (lf 13208364209916567371846) (lf 3244369)) (node (lf 1543675913) (lf 139100905971885) (lf 7449731119) (lf 3424633)) (node (lf 8412526040113556504708) (lf 745549) (lf 1711436586065690684) (lf 1925155)) (node (lf 1053944579064430754) (lf 52232641372183) (lf 3326235) (lf 15435874388)))) (node (node (node (node (lf 1335431) (lf 15772467302) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 14832853149) (lf 3260715)) (node (lf 13892706439) (lf 11437260579116744491030) (lf 7047274537) (lf 3342685)) (node (lf 990895282651873420) (lf 1144019321196298414) (lf 1007699) (lf 3506559)) (node (lf 127005338427527) (lf 7315628109) (lf 1720444884831944766) (lf 138549740404776))) (node (node (lf 11074117765) (lf 3288719401) (lf 17114587343) (lf 3473719)) (node (lf 10403111059) (lf 12416614568) (lf 1007723) (lf 3457381)) (node (lf 1351843) (lf 55531042086981) (lf 1126035161941164210) (lf 12080873524)) (node (lf 128104984289447) (lf 16040730831) (lf 3227907) (lf 12214501430))) (node (node (lf 10134610055) (lf 3691405331) (lf 13134550210374361710628) (lf 3211591)) (node (lf 3691175955) (lf 1548349) (lf 139104127590573) (lf 3408241)) (node (lf 99517413531813) (lf 13893165191) (lf 114248139091603012690067514) (lf 12214255651)) (node (lf 483375) (lf 5704933395) (lf 3358995) (lf 876611))) (node (node (lf 11342520453) (lf 103916265447589) (lf 135805726957799) (lf 3391829)) (node (lf 155035032051730) (lf 1564735) (lf 140203773452495) (lf 3539321)) (node (lf 30239321546759) (lf 876635) (lf 141304224768237) (lf 1335416)) (node (lf 4094009381) (lf 1540282755446259734) (lf 3260709) (lf 16912449620)))) (node (node (node (node (lf 873787397950718084) (lf 983147) (lf 873787397950718084) (lf 873787397950718084)) (lf 91277957943850287122137102) (lf 139103053652125) (lf 3227955)) (node (lf 936828446616682632) (lf 105015642742935) (lf 66527500738601) (lf 3277151)) (node (lf 14966841499) (lf 499761) (lf 679987) (lf 12214992950)) (node (lf 8486322024707295297670) (lf 14832738445) (lf 140204578824383) (lf 13087703092))) (node (node (lf 13221798021) (lf 401449) (lf 1859683) (lf 3350935)) (node (lf 1220629) (lf 8254890043) (lf 2056427) (lf 3408231)) (node (lf 1351717) (lf 11953940561512599404548) (lf 139654554501302) (lf 1278038)) (node (lf 128104984289445) (lf 8781650092566125265038) (lf 3318163) (lf 12214689846))) (node (node (lf 13355901063) (lf 12550840499) (lf 1062977070778040484) (lf 3162443)) (node (lf 5838921751) (lf 4094074925) (lf 1067481769849749676) (lf 3539313)) (node (lf 125906229469349) (lf 1712325) (lf 17114816731) (lf 688163)) (node (lf 1433773) (lf 119860928987282) (lf 3277079) (lf 983107))) (node (node (lf 95118293082253) (lf 846777897163571364) (lf 135805189808295) (lf 3539285)) (node (lf 14698127515) (lf 8523341879) (lf 1144045712696983726) (lf 3375485)) (node (lf 56628540137479) (lf 1925325) (lf 1153060609606910172) (lf 17046986878)) (node (lf 12685025453) (lf 6241869851) (lf 3211559) (lf 876630)))) (node (node (node (node (lf 4630585349) (lf 17046683755) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 1576312102422495310) (lf 3375413)) (node (lf 1204243) (lf 9076653869361651925158) (lf 128108608659625) (lf 3514795)) (node (lf 122058542629006) (lf 581699) (lf 2023635) (lf 15436218470)) (node (lf 10920940892388331929636) (lf 5436465223) (lf 9445881521099197104318) (lf 126455917625396))) (node (node (lf 2617319431) (lf 97318457409680) (lf 1876069) (lf 3547567)) (node (lf 3556941829) (lf 12819341499) (lf 7315693613) (lf 3178857)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 25233924200) (lf 1925276)) (node (lf 8560118009301034123428) (lf 14027448465) (lf 3449251) (lf 139650191573046))) (node (node (lf 2751537159) (lf 1482805) (lf 1892455) (lf 3293515)) (node (lf 12282159251) (lf 103916399665309) (lf 7449927759) (lf 3539315)) (node (lf 125905692565637) (lf 1712265) (lf 2072701) (lf 15301640227)) (node (lf 1433763) (lf 1531270608053633044) (lf 3490073) (lf 17046683715))) (node (node (lf 112711552966797) (lf 846777897163456660) (lf 9076843046387410583718) (lf 3473751)) (node (lf 103914386186389) (lf 11732696719070832541742) (lf 7449976881) (lf 3473789)) (node (lf 88859811120685952352403462) (lf 1925339) (lf 1153060608667254972) (lf 13087604776)) (node (lf 11611185293) (lf 14698569883) (lf 3326247) (lf 17046683734))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed22a7c4af0a9d 0x14841524829891a 0xb9413f429d853a 0xa82152c0c902b6) (w 0x55413f482b84aa 0x15142c7482d8192 0x20c61e583ea905f 0x20ce2b2850f07b5)) (q (w 0xeda41ac50f0b1d 0x87c214812100ae 0x12841b148378436 0x20ee37d86aa9073) (w 0x9a21cac3950101 0x20fe123883d8186 0x18aa420c7070cf1 0x1bec37c462b8e0e))) (q (q (w 0x210e11480928df3 0x2116290852b08f5 0xa22423c4dd0b19 0x212e2c788498a22) (w 0x16fc2e0870b0c62 0xe02426c67d0d02 0xfaa427c429084a 0x91c14448518a2e)) (q (w 0x2156383870490a7 0x215e07980c70211 0x17ea42cc6f90d9d 0x10e423345fb8d92) (w 0x1c1438386e290b7 0x19b242fc53d10bb 0x196233cc6790e0e 0x15442bd48618de6)))) (q (q (q (w 0x171436c851890c7 0x1b6624685088b8b 0x219635d86d50cfd 0xa82433c30b0539) (w 0x19ba434c5330616 0x1ba4338486b8df6 0x21be287858a90db 0x21a2438c5510af1)) (q (w 0x20140f3487384aa 0x21d6097814f02ae 0x18e243bc2f70b1d 0x169443148798e0e) (w 0x178e37985e290f7 0x15f243ec52104f1 0x91c135487f8732 0x220e38386cc9103))) (q (q (w 0x79a2dbc5b70bb1 0x1a6c32f45d98402 0x22160ea83710c22 0x184a443c25904f1) (w 0x1b92309c1d50b76 0x14f4444c6210df6 0xa82446c8811117 0x20d41f4488f8a66)) (q (w 0x224e174857a9123 0x5a310c6fb0c41 0x189a3ecc76f0fb2 0x9ac44ac6750d3e) (w 0x226612383df112f 0x226e35786d50ce5 0x9e244ec44f07be 0x60414e489f85d2))))) (q (q (q (q (w 0xc0e18181e69143 0x19d243cc8790e09 0x4c40e148a38d3e 0x21ac37248a5825e) (w 0x22a629e83df114f 0x1c1c35a48ab8796 0x22be28b83de915b 0x1c12308c61103a9)) (q (w 0x220e2c687059106 0x1002458c4151125 0x227a07cc3d501f2 0x1ba437e489f84aa) (w 0x22d617b82869167 0x9a245bc6fb0c05 0x218436248b98a2e 0x1ba433e46c586e2))) (q (q (w 0x22ee1f4870b0cfb 0x16ba45ec5510b31 0x1c30688bf8dc2 0x116410084d89183) (w 0x8040e348c388aa 0x79a462c4d903f6 0x196a463c2e105ce 0x22fe1b88007117e)) (q (w 0x196a464c24704cd 0x143422648cb8dc2 0x233e12a827a919b 0x9e2468c4cd08a9) (w 0x145414348d3859e 0x235e123828691ab 0x79a46cc079012d 0xe6a171c2e305d6)))) (q (q (q (w 0xb1418748db806a 0x16e2162c1210236 0x96405a430f8b76 0xf6c289844a8b73) (w 0x16ee2de866f0d56 0x1a022dec25b0a5d 0x237631886ab8d3e 0x227a443c0c7110d)) (q (w 0x4fc0cf48df818e 0x79a471c49511c3 0x32444f48e584b6 0x23a62a2856491cf) (w 0x20fa475c2f711ad 0xb6413448ed85b2 0x23c62ac81e691df 0x159a479c8dd0515))) (q (q (w 0x23de16c88f58986 0x15922f0c5c30bc1 0x21b437e48f98976 0x15a428783dc91f7) (w 0x16fc2e086fd0cea 0x1a2e0c6230c4e 0xf722d7c5b10b5e 0x1bf428b85bf0ce2)) (q (w 0x16c62e0856904d2 0x16c22dfc8b70cdd 0x3d408e462385b2 0x188e06186228cdf) (w 0xa82338c38d0ac9 0x19d6098818d11ca 0x9da45bc0b707c5 0x170c30348e584aa)))))) (q (q (q (q (q (w 0x18ce2e186328c0f 0x220247ec18503cd 0x170c31448818186 0x230646081d48b87) (w 0x9a247fc15d11c9 0x30c2e0c5110b82 0x752311c62305b2 0x23ec1ee460d8c1a)) (q (w 0x143c2b249018aca 0x240e33686f707ba 0x241628885171201 0xdc2483c50d0895) (w 0xb7c0f3465b8cb6 0x1b54369490985ca 0x10b407b84008da7 0x8dc471490b8aae))) (q (q (w 0x24360fe827891c7 0x1cba487c0c304d5 0x1dc10349118186 0x244e122827c840f) (w 0x115a48ac0f50599 0x14442c74917899e 0x177248dc8b51233 0x16a4003491d90d6)) (q (w 0x210430f45a98b56 0x181636a86048b57 0x168a48fc8f307d9 0x12dc47849218616) (w 0x49c095890e91e3 0x249607b83809247 0xa32493c5510b35 0x14442c5492985de)))) (q (q (q (w 0x24b6123828a9257 0xfb4497c5170515 0x24ce16c85669263 0x2d249ac0770131) (w 0xc142d1493781e6 0x24ee28882689273 0x14ba49ec7070c01 0x1a4a164c2cb0592)) (q (w 0xbb2165c37110c2 0x156449c42c18582 0x24e111809285db 0xa3c2acc8dd07d9) (w 0x218638088f8851f 0x21da46ec0b107ad 0xecc49249398a8a 0xc9c4278121023a))) (q (q (w 0x11641c98456909f 0x24fe47d83da924b 0x48a4a0c607033d 0x3ee18080df01f6) (w 0x9ac4a1c5150899 0x1ba431486ad128b 0x18a638186fd0c7e 0x164a441c8830a09)) (q (w 0x14ba2c9c4670a1a 0xdfc25a87d511ba 0x144c233437f896e 0x14ac22d48dd87da) (w 0x2526048811e928f 0x162a4a5c0890135 0x1c14284494d89ba 0x2546374870a929f))))) (q (q (q (q (w 0x79a4a9c0770221 0x22cc356495589e2 0x20c433c83dc92af 0x2566215859c8cf3) (w 0xfb2321c6f30c85 0xa8a4adc46d10ca 0x9fa4aec05700b2 0xec427d495f826e)) (q (w 0x13a4275888492c3 0x2596289846a92c7 0x1b424b3c43d08f5 0x1ae428286d18dd2) (w 0x1af4235496988d2 0x1a0634085150d3e 0xa3a35ec50d08cd 0x15aa147c3ed0d02))) (q (q (w 0xcbc26383e111f6 0x15ae37486ac87c3 0x1ae2340c89b0895 0x1b5435d46ad92a2) (w 0x1ad649e86b48d73 0x1aba35dc4bb0acd 0x63414f46af8daa 0x226e45986e68dab)) (q (w 0x151429c88b38ad2 0x25464b283ec927b 0x14e24b2c8410dc5 0x25941f5485d90ba) (w 0x20ba4b5c3cb0a72 0xac13f496d90ba 0x3d4086496f8052 0x14e445383dc92e3)))) (q (q (q (w 0x25ce26e87e6914f 0x142a026c04d08fd 0x9da42cc56510b2 0x14ac13d49758a56) (w 0xc3e187800692ef 0x140a4bcc04b0545 0xf2404d497b8d9e 0x25fe044812092fb)) (q (w 0xc0a4c0c0850135 0x58413d43038612 0x2616112829e9307 0x14cc2a883090b36) (w 0x20ac11082a28b37 0x10e4234498784aa 0x262e29a882a9313 0x1b9a486c90d04f5))) (q (q (w 0xbbc14e46d18da2 0x137428246e782d2 0x257e167895e931b 0x18f24c7c4db0b45) (w 0x88c090463d8c7e 0x11aa4c8c307053a 0x15142b449938872 0x265e04583b6932b)) (q (w 0x166e12a859b118d 0x163233cc3cb0cf1 0x232c32249998a8a 0x116a465c33706e2) (w 0xc142ce499b8a46 0x16824cec8f103ce 0x5922cfc59f0a36 0x210a2d0c02f03fe))))))) (q (q (q (q (q (q (w 0xc41ca4843876a 0x24e02880928063 0x15721cac12f0b41 0xc9c1a9455d896e) (w 0x13e625984f886a7 0xf5a27bc4b309ed 0xc9419f43298652 0x64e0988192867f)) (q (w 0x6520cbc131032d 0x12cc27d41958262 0x135e25884d687af 0x135226cc4b109b1) (w 0x4bc0b244d58962 0x58e097816282cb 0x25820b3c12f02cd 0x12a426544fb8966))) (q (q (w 0x5f6094817c8997 0x5fa0bcc12902f1 0x4a40bd417f8252 0x94e095825282f7) (w 0xd2219bc31d066d 0xc7c1a54349863e 0x52609381488697 0x13b219ac31d0669)) (q (w 0x12b421d44ed8956 0x52e093814a8877 0x19d20a6c1270299 0x12c446245a18a6a) (w 0xf8620383e08ceb 0x20da462c4ab12c5 0x16d40034837843a 0x16b62d680068b6b)))) (q (q (q (w 0x29a003c5b3000d 0x174405345b38b9e 0x17462e980a68b9f 0x752053c5d5014d) (w 0x182c0ea45d38c12 0x75630781d48bab 0x94a10bc615042d 0x186412946098c2e)) (q (w 0x183e30d82528c17 0xdc2129c61d04a5 0x19641b846158cae 0x186632e83708c2f) (w 0xdc230dc65f06e1 0x1a141fe43718cc2 0x1876351843a87fb 0x10ea32bc6a70875))) (q (q (w 0x1a8421d46598d4a 0x197636d85188877 0x146232fc6dd0a31 0x1bd42a745198dbe) (w 0x16ce38385b28a9f 0x173a1fec70707f9 0x1bec32e45cf8df6 0x197e374865e8cbb)) (q (w 0x17422efc69f0bbd 0x18fc05345d18d3e 0x85e31f8216814f 0x19322fac6f10be9) (w 0x1bc4348463f8de2 0x174e37885d28c9b 0x10ea30ac6f10c29 0x1bcc2f5443b8de2))))) (q (q (q (q (w 0x16b637985ac8bd7 0x185a2eac6f30ba9 0x1b842e546178de6 0x17b637085ec8b97) (w 0x19122fcc6e10bf1 0x1b8432846458dc2 0x182637086088ca3 0x17ba30ec6e10c39)) (q (w 0x1b2436345ef8d92 0x191e36486468cc3 0x752003c6c9000d 0x1b2430c41d58d92) (w 0x192634d86488c33 0x19a2329c69b0ca5 0x1a6c34646698d36 0x1a3634d86988d0b))) (q (q (w 0x186a2dac69b0b69 0x18dc2f9461b8d36 0x179e31b85e68be7 0x17322ffc6370bfd) (w 0x18dc12945cd8c6e 0x18de3ea801684a7 0x5a1bcc379002d 0x1d4c00b4325864a)) (q (w 0x1a663e980168d23 0x5a18dc31b002d 0xcac00b4327864e 0xdce1b980168657) (w 0x5a1bec37d002d 0x1f2c00b469b8efe 0x1a863e180168d3f 0x5a351c7dd002d)))) (q (q (q (w 0x1f1c00b46a58fc2 0x1b1e3d680168d4f 0x5a364c7cd002d 0x541c040178f2e) (w 0x360068380802b 0x18da008c0110701 0x49434843818ed6 0x1a463b486988c6f)) (q (w 0xcaa18dc7550635 0x4b432b432b826a 0x196609686588caf 0x187221dc12d0875) (w 0x1d2434d461d825a 0x1a6e3b0869e8d33 0x1a8a34fc7590d41 0x1ddc35246a18ee6))) (q (q (w 0x1a963ae86a68d47 0x1b22353c7510d8d 0x1d3400b46c78eca 0x16862d0829c802f) (w 0x2512364c51504d5 0x12e422d46db827e 0x92446046dd8ada 0x9a409e86df8496)) (q (w 0xac0b246e184da 0x1f62374c27b121a 0x20640068011002a 0x15ac4a182668de3) (w 0x159c38186fd0b86 0x1bce09f84950976 0x62437ac53508fd 0x1c1e31982888df7)))))) (q (q (q (q (q (w 0x222413447538e22 0x1dfe12387738a76 0x1e5e0ab825904f5 0x9ea3d6c4dd0f3d) (w 0x1e723e1c25502aa 0x124c40547c78926 0x1f3624987b28f97 0x1f923e9c4931011)) (q (w 0x213441847d58926 0x1f860c4847a8fbb 0x222631286af0899 0x125437982670a1a) (w 0x1bcc28884bb027e 0x120c26d858c8de7 0xa224a1c5230a86 0xcc13b4945848a))) (q (q (w 0x258e1ca811092c3 0x14342b2499f84fe 0x268641d86f9089a 0xf3e1e783cd117d) (w 0x188443588af04d1 0x16c62e085b0915f 0x17060b681731181 0x67a4d1c5510b39)) (q (w 0x16ba4d2c13702d2 0x12f41b849a7819e 0x26ae063869e9353 0x26224d6c5270af9) (w 0x175c06e49af82e2 0x95c48a45d7800e 0x26ce12688c09363 0x26d625484ab0a09)))) (q (q (q (w 0x26de0948127033d 0x1b0630d86c10995 0x33c4dcc24f0511 0x26f630286ea9377) (w 0x1b442a049bf8a82 0x270605b83de8da3 0x270e24c8495100d 0x17124e2c5170511)) (q (w 0x15542bd49c78882 0x272e23983629393 0x11aa0fac1f502c9 0x273e21c89cd82e2) (w 0x10e44e8c4dd08cd 0x2756224850a93a7 0xa2a4ebc0730139 0x4435149d982de))) (q (q (w 0x2724edc821001a 0x26024eec07300da 0xefc04e498180ce 0x277e039806d001a) (w 0x278604280770129 0x49c096844d0ebd 0x27961d5850293c7 0x140a4d3c0d3134d)) (q (w 0x215442549e789ba 0x12bc2b3881a9097 0x151435d49e98952 0x27b6257856493d7) (w 0x1f624f7c5490ad1 0x68a4c0c9dd1302 0x83c2c649f182d6 0xc741ed420d841a))))) (q (q (q (q (w 0x95415649f38642 0x198a4fac27f04fa 0xc2c4d149f78c2a 0x27ee256844c93f3) (w 0x27b24fec51508d5 0xcbc2dd49ed8952 0xb4c4f749ff898e 0xe14483856493df)) (q (w 0x1142354907898e 0x83c10589889403 0x281635786ea9407 0x281e21c853f089a) (w 0x2802504c3ab08cd 0xe1419a4a018086 0x282e21c844a866b 0x28361c5838f08a5))) (q (q (w 0x283e25784ab0b15 0x2846179854d0b1d 0x2802509c38f0895 0x12a44fd4a158872) (w 0x158422185c493f7 0x285e01b83248ac3 0x3400a80110d35 0x50403081a49433)) (q (w 0x28760ce828a9437 0x27d24dfc9bf0349 0xbbc2c7496392c6 0x285e0978a16943f) (w 0x16ee1c283890b75 0x1baa510c54d0b19 0x20ca511c53f0d72 0x2302419c3850712)))) (q (q (q (w 0x8cc3084a2585b6 0xba44fa422f845e 0x3400886a4944f 0xbfa514c7f9002a) (w 0xf341ed42ff8c6a 0x28ae2aa857c8c6b 0x112a425c62b1095 0x131c1c2856512ae)) (q (w 0x26bc1d3846a92af 0x28b60b884390916 0x276a517c52308f5 0x246a4edc821002a) (w 0x12fc281491b90aa 0x4cc09782769463 0x28d641d844a9467 0x28de13e83950211))) (q (q (w 0x212a51cc62b0511 0x8940c9484b85ee 0x15b20c9c47f08f2 0x258413c4a3b859e) (w 0x2516319894492c3 0x1b5251ec5450b15 0x21404a46d5860e 0xebe1d783d6947f)) (q (w 0xd22520c5ed0291 0x228c1ed4a43808e 0x255c225850f0d62 0x1132358c385098e) (w 0x5d41434a419482 0x5dc1454a4585ea 0x184430685b5134e 0xe8c1cf8466934f)))))))) (q (q (q (q (q (q (q (w 0x26c0138098948f 0x21ac372853c804f 0xccc06083e29493 0x2936066829c9497) (w 0xb41cb81050105 0xb604b809b03f2 0x20e25d85451105 0x140a082c3cb114d)) (q (w 0xe5e33f81f98da6 0x1e12026c04b0099 0x11d40ca48838926 0x164202cc059044a) (w 0x25dc22c4a4f89ba 0x294e1dc836294a3 0x29562d48641066d 0x20c252bc4cf0af9))) (q (q (w 0x1b8c29c4a599082 0x2616113898494b7 0x297606f80e10d31 0x11a252fc0c70d31) (w 0x1540ca4a618d5a 0x2996271858a94c7 0x299e1f7886508cd 0x140a432c86508d5)) (q (w 0x261447847058e0a 0x2616181859f0b3a 0x2372534c1371341 0x65246ec841115a) (w 0x1a041ef4a6b8432 0x29be42083ec94db 0x260a47fc2e511fd 0x121c2264a718192)))) (q (q (q (w 0x32452f4a738872 0x151442f858c94bf 0x26ec0ba89b290bf 0xf724d9c28d0512) (w 0xfb21fcc3f307f2 0x259429e4a7581ae 0xc8418f8a7514ef 0x1b8c0738a6e94f3)) (q (w 0xc8418f853d1156 0x281429c4a7b863a 0xc8406188a894fb 0x18ac3714a7f863a) (w 0x2a0e1448a818a7a 0x1bca542c24704d1 0x21ac1ed46f385b2 0xc8418f8a74950f))) (q (q (w 0x225644a82689513 0x14f2545c2290241 0x251c13e4a8d8dc6 0x296e4208a5a928f) (w 0x281629d8a050895 0x9f2547ca7707d9 0xd3423c4a9182c2 0x14ea549c53109de)) (q (w 0x2a1c3724a95892e 0x296c53a4a878a7a 0x2a5e24e819294b7 0x1f1254cc42b0b3d) (w 0x1a0a3d5c7ab14f2 0x25043594a9b8e0e 0x171430f8268953b 0x2a860648a90953f))))) (q (q (q (q (w 0x1f5a551c2f70b19 0xbdc14447ab8f56 0x30c1ef4aa5848e 0x2aa618e8321154f) (w 0x1972541c5111505 0x2dc4554aab848e 0x2abe10284d8955b 0xf7a558c43d08b1)) (q (w 0xbdc18c4895912a 0x23d616d88f49567 0x2a9255ac14d0349 0x8dc2844ab781ae) (w 0x2aee16c856c9573 0x19ea48ec91d01d9 0x29bc3714a35946a 0x8dc18c4a6f8a76))) (q (q (w 0xa9a55fc2ef157b 0xbbc18c4ac18616 0xc8418f8a6e9587 0x2b161dc843494df) (w 0xa7a490c5331241 0x6241514ac78616 0xbbc11683189593 0x2b36201857c9597)) (q (w 0x2746191831f13a1 0xc8407283df0f81 0x21041f6886b063a 0xc7c29e86e50dc6) (w 0x2b02567c7c50642 0x55c4674ac18a66 0x214414548cf8552 0x3400a869e95a3)))) (q (q (q (w 0x26c2569c7eb0022 0x1e408549b1860a 0x2844604ad58826 0xa1c522828b05e2) (w 0x2b5e10f83d69183 0x2b660ab825704ed 0x2a3a56dc535053d 0x14c423c4a8f8796)) (q (w 0xe3c1f9837095bb 0x16f629a85bc95bf 0x2b8617d82fd1109 0x5e201bc03702c5) (w 0x2b8e233846b0426 0x2812572c43d0df5 0xefc4cb4a058976 0x79c1718a2a932f))) (q (q (w 0x2f4062830e9457 0x231c52b81e695cf 0x256252bc3070602 0x2ba6292851f0b4a) (w 0x2bae1de83c30021 0x18ac06b88510511 0xafc0f34aed9082 0x2bbe2bd85770406)) (q (w 0x159c010830f15bd 0x2bc6133856904d2 0x15a236fc6df04d1 0x8ec0e04af385ba) (w 0x2b920a8c06b02a2 0x27640a54ae5893e 0x18342da85ed01b6 0xed427c49d98c22)))))) (q (q (q (q (q (w 0x11c1f643b58452 0x1b8c31988410516 0xd2a57ac0db0dde 0x1c2c2c74af7873e) (w 0x8dc4db465f8cbe 0x38431b49b78c0e 0x2bee484872895f3 0x12743b184dd08d1)) (q (w 0x2bf6242812d0252 0x2bf257fc4031279 0x1bba57ec6e3115a 0x12144dbc53b136e) (w 0x29f44f14b018eda 0x1d1c251875f0976 0x278e3b684851602 0x29f624285410ed9))) (q (q (w 0x9dc3ba85a50b35 0x1d9c092815715fa 0xaa44f1877104aa 0x16942cd887095fb) (w 0x278c3b88767024a 0x11a426e87748ee3 0x12e425087630ee2 0x22b457e875f089a)) (q (w 0x29f437286e31076 0x121409681270252 0x49e58087470552 0x1ca2096c5350da9) (w 0x7dc4b046d5818e 0xa40e3830103ce 0x61c36a863702aa 0x49415189871056)))) (q (q (q (w 0xaa409382550ece 0x55401481c283ef 0xa5c36acaf90053 0xa5e05482a9024e) (w 0x15431b80c90e51 0x7dc0548297053e 0x1b520fbc2a904aa 0xaa409380a90536)) (q (w 0x49457d429783ee 0x95413b829b8ece 0x86c0df46d58552 0x1b540c0829d0e53) (w 0x49e14b82a9024e 0x1b560c083070539 0xb340c380ab0c6d 0x1b540f38301053a))) (q (q (w 0x49c0198275029e 0x4940fb851b052e 0x49615482550ece 0xc1c14e80df15f1) (w 0x9ec0aa829b0302 0x494154825504f2 0x49e0c68966824b 0x1d1c3b68499136d)) (q (w 0x2b341ed4125824a 0x21bc1f541f78796 0xa5e06b828a84eb 0xab214dc15d122d) (w 0x4a414b46378332 0x1d3c3b68a810256 0x11fa092c75b024a 0x126429d412986a2))))) (q (q (q (q (w 0x1db444589228257 0xe6410284d6852f 0x1d3e44582668e8f 0x4823adc2391295) (w 0x14d4093475f860e 0x1d8e12d8914824f 0x1d2a356c6ad1299 0x4963ab8125052e)) (q (w 0x196214bc3c913b9 0xc8c30e46598646 0x195e19186568c3b 0x2aba191c3230875) (w 0xaa43e143998732 0x1d2e24489928877 0x28523abc4891311 0x12a456f47678912))) (q (q (w 0x1dc624389d28edb 0x1b023bac489140d 0xe1c4ab46c18952 0x248e2498a0490df) (w 0x1ac24a1c51b1285 0x14cc4c246b1880e 0x9040eb82429297 0x11f428e84808483)) (q (w 0x11f624589ae8487 0x16ea240c40713fd 0xe1c48345bb870e 0x20ce2038832920f) (w 0x255e3c680710e45 0x259e52f80670e25 0x26163c680690fb1 0x1b924c9c7470221)))) (q (q (q (w 0x18324d7c53f115e 0x26de09284ab097e 0x9aa4e9c6570b89 0x49452a49e3828e) (w 0x281e2d288bc940b 0x2856315884115a1 0x29561e980d107d9 0x18424fcc53313f1)) (q (w 0x9242c585b509ca 0x112413585110496 0x11a253ec125097e 0x35c07648d591aa) (w 0x28664028a189503 0x2abe2a885330a5d 0xfa40688343117d 0x108245fc1251062))) (q (q (w 0x207c56fc6170d26 0x12f42254af98fbe 0xdc420283da95f7 0x4941878a0515fb) (w 0x364127828a9603 0x101c33883da9607 0x2892338c6f910d6 0xf741ed85690046)) (q (w 0x289609286f910d6 0x1b8a582c1eb0299 0x2a5606b8a95142a 0x1aea583c4f10b45) (w 0x12cc4aa48cd919a 0x15f24aac5310906 0x84c2844b09882a 0x143c5324b0b8416))))))) (q (q (q (q (q (q (w 0x170c41d86da94cb 0x30c29f86ef0dca 0x22ce459853c961b 0x2522587c2db0ad1) (w 0x253c2c84949861a 0xe3425f8884929f 0x2c46092844f089a 0x2c4e2a5841b0b15)) (q (w 0xd2a58aca830b19 0xcc41ef4b178caa 0x106c20e88848663 0x18f418c4b19824a) (w 0x92441e4b1b8e06 0xf1c1e0800c907b 0x27e62d289f8963b 0x1b82462c1251189))) (q (q (w 0x4942e046e1824a 0x16a609285a88b83 0x16b2003c125000d 0x4941e745ad824a) (w 0xc3e092830e879f 0x16d22d7c1250b5d 0x49430845b5824a 0x184e09286128c23)) (q (w 0x174a306c1250c19 0x4942ea45d3824a 0x75609281d48bab 0x22122ebc1250bad) (w 0x4941174885824a 0x269e09289a6845f 0x23024d9c1251365 0x49457048c1824a)))) (q (q (q (w 0x1b7e09286de95c3 0x2b9a578c12515e1 0x4944ec4ae7824a 0x27660088698824b) (w 0x2c7e2da85fd02f5 0x11ea590c5b50c21 0x2c8e21e8189093e 0xa8a592c1690379)) (q (w 0x28ac28d85270302 0x16a42e34b278afa 0x16d42f845c780c6 0x17e40bc4b298296) (w 0x10742c84b2b8c1a 0x2cbe1878370965b 0xa2c598c51508d1 0x1bbc3718633115a))) (q (q (w 0x2cd629385769667 0x14ac29084a108f5 0x8141018110966f 0x23f609888fc9673) (w 0x2cee30a86870811 0x99c13480211651 0x2cfe0af845c967b 0x23920eac1d505fd)) (q (w 0xc0c2d142ff8552 0x2b2629a8ac89683 0x91c5a1c0d70511 0x2d1e0c48482968b) (w 0x2d2625884b70af1 0x1f825a5c5351645 0x2d0c3dc47e18a6a 0x239613b88e5048a))))) (q (q (q (q (w 0x2d0e32d86510695 0x68a4a0c9410ddd 0x16324dec53f137a 0x15144234b4d918a) (w 0x2d4626e8082969f 0x1ee25a9c0c301d9 0x27dc1dd4b55853e 0x2c4c20e838913ef)) (q (w 0x13744c682750a12 0x3b25abc7d1094e 0x12cc54c4b598bc2 0x2d76261888496b7) (w 0x68a54ac1711529 0x298c1504b5f82e2 0x2a742264a63853e 0x2d862c4828c953b))) (q (q (w 0x9a25b1c0c31155 0x11c2d7492b9256 0xd041214b658cb6 0x285606b8a1496cf) (w 0x141258bc30f162d 0x24c25b4c81d0976 0x1bbc37186331082 0xd043dc80d70a7a)) (q (w 0x11ec23c81690312 0x2dae25984b50ff2 0xde22b803708a9 0x2db625a84b103ba) (w 0x8f25b7c0d907d5 0x2dc60f181dd0942 0xb125b9c2cf04f9 0xc9a162c05700a6)))) (q (q (q (w 0x77411e4b758156 0x150440c4b7783c6 0x21d422b4b79890a 0x12c40f281e3100a) (w 0x12cc3f04b7b896a 0x18cc48d47e1896a 0x14f448dc6ef0dc6 0x324063838096fb)) (q (w 0xc64167827f0e7e 0x12dc29885a305de 0x6ac0c5822d0966 0x9da5bfcb77034e) (w 0x2acc45a82cf048a 0x6ac0d38b7f1042 0x18f45bb822d02d2 0x29d25bfc6ef0c66))) (q (q (w 0x18cc06b89c5938a 0x2e0637188410dde 0xd0441087f905ee 0x2dfc23d82430a62) (w 0x1cfa5bfc4b50966 0xb3c16c881d1612 0x8b425884b70632 0x14c42d14b838c7a)) (q (w 0x12dc17782f71042 0x2e0c3d14b858966 0x2e1429e8b7f0dde 0x1f825bfc81916e2) (w 0x2ddc5bf87b916e2 0x210442a889096ff 0x206417b853d0dc6 0x1752448c5311042)))))) (q (q (q (q (q (w 0x5ec58885f703de 0x138c272850d0a96 0x28442c888770086 0xbdc48d884b1566) (w 0x117c11687d1094e 0x12145bf84190332 0x1bbc31e849f100a 0x1b8c42a86e51076)) (q (w 0x2df2588cb7716f2 0x14d45a34b7985ee 0x20825a3c4b50966 0x77412189551622) (w 0x12d40f2876b0966 0x1dae5bb8b470f72 0x2b744108b791031 0x1ee43b58169035e))) (q (q (w 0x2ddc25a84b3168e 0x20623b5cb7f0832 0x1dac5b8847716d6 0x224423d447796ee) (w 0x1f843fc87b908ee 0x10643b5834116e2 0x12d42598b7716fe 0xfa4287894c88ef)) (q (w 0x203c371884110aa 0xd043fc853d08ee 0x10c42bc476b8832 0x20bc167881d0afa) (w 0x8b425884b70632 0x20c43f544318832 0x2a9a448c29d019a 0xd8c3f5832d0796)))) (q (q (q (w 0x224415487a30866 0x37c14e44338832 0x1a403781b90702 0x215421882ef0866) (w 0x1b8c31e886b1082 0x14dc29e86ef0dca 0x1dac2c084770ff2 0x291c52288848373)) (q (w 0x14342a5838903e6 0x26342848a210a22 0x129c24684dd108e 0x11dc407822d0fa2) (w 0xbdc42a88ad0c56 0x1bbc31e822d1566 0x2d5a0f9c6eb0da6 0x1644286846707ce))) (q (q (w 0x8b424684dd108e 0x22b44208477101e 0x1bac369843190aa 0x8b45ab44338ff2) (w 0x203c24688551082 0x7c436f453788ee 0x1e8c1c0826d0032 0x474154808501e6)) (q (w 0x354072829d0242 0x12344c68537019a 0x1f4425387210e7e 0xbe423b880f045a) (w 0x1fe4219831305de 0x170c36981f30f72 0x6e60dc86ef0dd6 0x143c145846514e9))))) (q (q (q (q (w 0x12ec35d85050a22 0x10ac2cf85a5103a 0x203c11684b301ae 0x18cc177831308ee) (w 0x210437286f90dde 0x1ee43fc86eb0da6 0x1b8c0dc88210a66 0x203c5bd84890a7a)) (q (w 0x2c245b441f388ee 0x35c146873f08ca 0x7cc18c82cf1702 0x12c425b8b7b0912) (w 0x18f423b880f045a 0x1bac36986ef0c66 0x208429987b90ff2 0x7ce29e86e30372))) (q (q (w 0x19741a183fb0841 0x16bc1e983ed07d6 0x10e43e8828b02ee 0x129c2ea86930c1a) (w 0x36c14288c08867 0xbc40a281470866 0x129c18c826704d2 0x91c522822d0fa2)) (q (w 0x16ba142c477101e 0x4141ed8023017a 0x15f41e5840315ea 0xb44306881d0fd6) (w 0xa1416782d705b2 0x12c425384b70912 0x21ac2e1863d0fa2 0x291437188410dca)))) (q (q (q (w 0x18cc23b880f048e 0x7dc3f542858dde 0x99c16782d9103a 0x115c22a8137065a) (w 0x1e8c1238285100a 0x14cc3fc87b903e6 0x6e42e1886b1042 0x14f437786e50dc6)) (q (w 0x6e625a84b1096e 0x99c122824716a9 0xbbc22b8137036a 0x8b425a84b10632) (w 0x100c06183e2836b 0x1fac22a857d065a 0x6d416782d9103a 0x6e425a84b1096e))) (q (q (w 0x21ac37785c30c7a 0x2caa0dac53d0dca 0x263406a8989097e 0xbdc17c853709ba) (w 0x66411684a705e6 0x1bac36986e3115a 0x11dc40784890a7a 0x7de21585a283e7)) (q (w 0x12dc17781f31042 0x10c441041f38966 0x207420a857f0b4a 0xc6416782d90e7e) (w 0x1b8c11684b103e6 0x1bac36986ef0c7a 0x6d440287f90a7a 0x12dc0fb41b58372))))))))) (q (q (q (q (q (q (q (q (w 0x8b456181b90966 0x122429c86ef0c7a 0xa7a0f9c477101e 0x1ee4154828584aa) (w 0x7cc4108acb1566 0x122429c86ef0c7a 0x6e423b880f045a 0xa320f9c1b50f46)) (q (w 0x1dae3a5843387ce 0xaa412a837f0545 0x2074196892286ff 0xf244108a0706c6) (w 0x1064390843100e2 0xc4c5c08aed0682 0x1b4c37184390966 0x2dec24485390dd6))) (q (q (w 0xdfc3dc8477101e 0x1e8c3fc8b7b03e6 0x4320dac1b9036a 0x121c5a84117822e) (w 0x6d60da88188373 0x18cc0b889fd1169 0x7ce37188ad0dde 0x6921bfc30f0ca9)) (q (w 0x36c4a84891827a 0x6d411e4951868e 0x8f20dac1e303ba 0x78c0ee89fd8332) (w 0x2b2e2f6860c9587 0x2c462a384050ac9 0x19943218617066a 0x941c28a470776)))) (q (q (q (w 0x1b4c226844b0a16 0x1bac41d86f9115a 0x1f4425386e50dc6 0x11dc4078439045a) (w 0x128c402853b0976 0x206411e881d090a 0x6d40f181dd0b4a 0x12cc1778a98866b)) (q (w 0x5c43b58a948c87 0x1b8c45686ef0c66 0xb6447287a28ed7 0x190c1168319059e) (w 0x18cc31e81bb036e 0x12145bb853f0dde 0x6de19a87f9036a 0x12dc18c82cf0af1))) (q (q (w 0x18f4321822d0962 0x6d4242853f0dde 0x20640db881d066a 0xcd62908276836f) (w 0x10c429b82ef1499 0x1bac369823d0376 0x78c0ee853b0dc6 0x208440c81b5090a)) (q (w 0x1b8a0ddc7f9036e 0x1b443fc85410862 0x208440c81b5090a 0x6ec3dc82f7036e) (w 0x10ca0dac1b71042 0x1bbc0f9891b0c66 0x6520dbc17105ee 0x115a0d6c04b035a))))) (q (q (q (q (w 0x12d425881af034e 0x14cc2cc41a7836a 0x7ce30986ca8377 0x1fac1968b630ff1) (w 0x2b0c0d3878a8863 0x7740d7823c834f 0x65a0d7c1b503c6 0x2401a87a30876)) (q (w 0xf241b1833f0862 0xd040d7823f047a 0x14fc37188ad0e96 0x7740d388050912) (w 0x6d40d6816906ee 0x206423b880f03c6 0x238435a8988832f 0x6b62a28566834f))) (q (q (w 0x211a0d7ca351061 0x1c3435d85050622 0x22b435c86f90d9a 0x151426e84bb0d6e) (w 0x12fc25e8884836b 0x21344288752847f 0xdde17b80d71272 0x1aea219c8bb1299)) (q (w 0x286c2d744779636 0x2d3c43c83188a6f 0x27c04283808af3 0x1ad612482668b33) (w 0x8ce09d82330349 0x1d9c1f380d715c5 0x166418746cb8872 0x174030805f0136)))) (q (q (q (w 0x3b22ccc1970fa2 0x113a368c0d10176 0x1d2a386c1410666 0xdc23a9c173068e) (w 0x30c4d7484d883a 0x116c19687eb1177 0xb3c17487a302c6 0x12c425b81dd1612)) (q (w 0x20643c58499096a 0x23961798a2083bb 0x5b41dd86650baa 0x1dc43ab84bf073e) (w 0x1b641c481dd100a 0x22b425384dd131a 0x1bac36986e310aa 0x8dc40c84990a82))) (q (q (w 0x1cfc0cb89dd0f16 0x2a3a0eec7210792 0x166406a81a3008e 0x129c32d83710b5e) (w 0x142a4d7c8190fa2 0x26bc51ac4bd0b76 0x106c0428381013e 0x1fe43f5809b083a)) (q (w 0x1b4c372819706c2 0x181c50d83c90dd6 0x206424c85410dde 0x1430485c486c3) (w 0x6940bf813f0886 0x1bbc30386e30346 0x11240cf40058bf2 0x17c075817f07be)))))) (q (q (q (q (q (w 0x1bbc30383cd000a 0x1fac2fc86e510d6 0x1834442854b10ee 0x12fc25e84e509c6) (w 0x1f44253850b0a12 0x284411b86eb0da6 0x12642a086e310aa 0x84c30940059032)) (q (w 0x152c11981a30b16 0x199433586170b32 0x181c3e884a70776 0x1cfc0cb89dd0dde) (w 0x215450887210792 0x29941f443818dc6 0x16ec3f54609873e 0x1600286090702))) (q (q (w 0x1b9424e880506c2 0x150437188551082 0x277411b88190932 0xf243fc880f032e) (w 0x1b921b0c73f0e42 0x1b8c42a8841000a 0x8dc40c84990a82 0xba458440058ff2)) (q (w 0x12c425b8b6d0703 0x26bc2cc86d08b77 0x17843e884a706e2 0x20642a086ef0c0e) (w 0x107420d87eb146a 0x16ec4028a1b000a 0x27740ee87f906c2 0x181c37281970792)))) (q (q (q (w 0x150437586d30dde 0x1e2c11b88190932 0xe02002c73f0e42 0x1faa0cbc4b1096e) (w 0x159c1c78371080a 0xc4c27186130ad2 0x28444b6858b05f2 0x1b8c42a87d1094e)) (q (w 0x1b9437c854511ea 0x77640c84990a82 0xc641698b190ff1 0x142426084e50b12) (w 0x18f43e884a70a16 0x8dc37586d30dde 0x1b9437c854511ea 0xd8640c84990a82))) (q (q (w 0x159418984fd10bd 0xee421a8403132a 0x1be40ee841906c2 0x12642a085450dca) (w 0x20742d3878b1032 0x2ad2002c581000a 0x17a401180eb0186 0x22142e9863507f2)) (q (w 0x1e8a0eec7d1094e 0x16ba0cbc73f032e 0x142a1b0c60d02de 0x2afc5ad4381846e) (w 0x2d2437782cf0c7a 0x1e2c24c85a50a7e 0x166600288211032 0x1fe43dc80d71061))))) (q (q (q (q (w 0xc2c0fb45bb8a66 0x20c406b87b90e7f 0x16ee2dd84b3096e 0x210400288210ff2) (w 0x1e2c24c85410dc6 0x2c0c58049af9032 0x2d7c0b8834700c2 0x14c43dc880f14ea)) (q (w 0xf2c3e884a70a66 0x774585828c949b 0x208418587b901ae 0x130426184bb000a) (w 0x1b9443586070c66 0x1bac36985090756 0xbbc18c82d30ac6 0x12642a086ef0c7a))) (q (q (w 0x29342d188190f16 0x12cc25b85090756 0x130425d80051042 0x21ac37786070c66) (w 0x1b4c37188410dca 0x1e2c24c85410dd6 0x1ee2532c4191032 0x77418580eb13e2)) (q (w 0xc642b182d3020a 0xe8452685a305de 0x208425984b714ca 0x130426184bb000a) (w 0x1bbc30386330c7a 0x1b8c42086e510d6 0x20643c584990a82 0x166440e89af0832)))) (q (q (q (w 0x1fac3c582370ff2 0x26be4d787ea83bb 0x27c62a383f30ac9 0x1a4c30b88330fd5) (w 0x143e884a70842 0x1b9437c89f110d6 0x1b4c28283ab0a16 0x1e2c24c85410dd6)) (q (w 0x20642cc881d03ba 0x163c58237135e 0x7764b580e50209 0x166606880d5061d) (w 0x1e2e2a482d50acd 0x26be40784a10fc1 0x1b4c002850909ba 0x293640c85410dd6))) (q (q (w 0xfa44078341168d 0x152c1e8894d14cb 0x2a5642a8841000a 0x2ad63e884a713ed) (w 0x2ad41c4898d135d 0x21040028a4d0c12 0x2a5437586d310aa 0x1ee440c85410dc6)) (q (w 0x1f844074a4d85ee 0x29343f0c485091a 0x1440c82f70f72 0x190e2d28642949b) (w 0x2992526ca4d1042 0x164441a87b909ba 0x1b8c420885515da 0x2a5640c80050a7a))))))) (q (q (q (q (q (q (w 0x20843f58a770b75 0x207440c8a4d152a 0x143f08818949b 0x293652687f88fc3) (w 0x143406a8b2b08d1 0x29de26e894d04ea 0x66425382f3135e 0x1b8c42a88ad1082)) (q (w 0xa0440c80050a7a 0xbdc3dc89af8fc2 0x2992321c6431042 0x129c508883514ee) (w 0x215445688410332 0x1b8c57687b90fc2 0x1f8640c80050a7a 0x1f8441085bb0fd5))) (q (q (w 0x14f437188410c86 0x207440c82350462 0x26ba2ddca4d0ff2 0x151417c87b911ea) (w 0x14f437286f906ee 0x14cc0fb46439032 0x208417784b3096e 0x22120fbc5bb0c86)) (q (w 0x11941a185050982 0x2e1447a880f091a 0xfac215850f07a2 0xbc456882f507de) (w 0x129c0fb87b901ae 0x1be437786330fa2 0x1b4c37188410dca 0x208440c853d0dd6)))) (q (q (q (w 0x7de18a85bb0c86 0x14cc25984b70e7d 0x2bb441087b90c87 0x1b8c42a81f7105e) (w 0x7de40c85bb0a7a 0x1fe22ddc5451299 0x21d422d41f783ee 0x8d418c473f900a)) (q (w 0xcb445547e185b6 0x65e0618196935f 0x293630c868b0815 0x7dc3e884a7083a) (w 0x12dc2d281ba94cb 0xe2c53241bb8966 0x20640cb88ab020a 0x20740dd88210836))) (q (q (w 0x6ee3f581f70832 0x12ce32d85cb00c5 0xe9400f80410716 0xfe454088ab020a) (w 0x1f442538197151e 0x20740fb80050332 0x1b9443586ef0bc2 0x1ee406b88190a82)) (q (w 0x65e3fc87eb0376 0x24c20ddc0410b5d 0x35c25bc041007e 0x115421887a2903b) (w 0x1214249880516f6 0x12d425881970863 0x203a0cbc0051032 0xc3c1a08347168e))))) (q (q (q (q (w 0x39405d80c1151e 0x201640c80050fa2 0x100c498c3c90869 0x19c41b88805020a) (w 0x169c2a2841d0836 0x129c39086431042 0x157c0fb84190fa2 0x20640cb85410dca)) (q (w 0xa32390c7f90796 0xbdc20d867116ca 0x65c3e884a70a8a 0x7dc1d280d70796) (w 0x2b7a402c0c10176 0x1cfa532c7d1094e 0x27c431a84bb065a 0x12c40f281e307e6))) (q (q (w 0x65c0fb8005096a 0x16b42888af483c7 0x108453286930ce2 0x1b940cb87d1100a) (w 0x29d41d286ef0c66 0x7dc1e586e31082 0x1be40f180c10176 0x20642a086e510d6)) (q (w 0xaee15d80f083cb 0xc3c4dd824f0b66 0x207400f83710bce 0x22ac0828a81080e) (w 0x35c53a83a503ca 0x1f4425387210f72 0x1bbc2f0863303ee 0x78c1e586e31082)))) (q (q (q (w 0x1504372886b0df2 0x1e8c40c87f9032e 0x7962ea85f683c7 0x1394023817b049a) (w 0x2d3c42f828d0512 0x151417b88f51702 0x65c0028199094e 0x1be437786331032)) (q (w 0x16ce37188550dca 0xeac5c083150a11 0x1bac36983a1074a 0x1e8e1c3850a8e7f) (w 0x1be418983150ada 0x130437586d30dca 0xe941d588dc900b 0x10645c28a65101e))) (q (q (w 0x78e0f187ea94cb 0x24f42b384c11675 0x20842a2841d0836 0x1f4425387210c86) (w 0x150437286f903ee 0x65c16c88190ff2 0x151c578464383c6 0x2e44078a6502ee)) (q (w 0x1dfc1458b85100a 0x35c5a285b30e7e 0xb6432187b9048e 0x7dc20c87d1094e) (w 0x1bbc2e186330dc6 0x1fe42a086e50df2 0x65e0f18819032e 0x13042b283870a05)))))) (q (q (q (q (q (w 0x1bac36986e50df2 0x7de26e885e83c7 0x5ea253c4bb0a05 0xbcc30841e583ca) (w 0x10c40cb45b385f2 0x206400284b50962 0x65e35e8846800b 0x19c2218c767151d)) (q (w 0xe9c1b844b18796 0x190e0b4828c896b 0x19c630685490d75 0x253435ec50d08d1) (w 0x66c46b472189ba 0x5dc4a8419b8632 0x84410a84688e7f 0x1ee612e89368eff))) (q (q (w 0x2bdc1a583a70a11 0x34406a85ad0c9e 0x1f461e5883107d2 0x12ec2d38ac50a15) (w 0x1854343840b0abe 0x1f4420c83f9083a 0x297c34886a3046e 0xc7420180c9018e)) (q (w 0xf7c19983dd0716 0x18423f5c3cb016e 0x21043e847f98276 0xc7422f88058dc6) (w 0x21ac1e583df0666 0x1bac36982370dca 0x354076480f8a7e 0x2086187881980be)))) (q (q (q (w 0x24de02080470345 0x166454749518696 0x185c1b8864f12a2 0xc743778607083a) (w 0xf2c1ee83df0716 0xfe437586d3136a 0x1d1429f86e510d6 0xccc22f8237101e)) (q (w 0x21ac1e580b707be 0x1fac396853f0dca 0x1bac36986e31082 0x14fc372886b08be) (w 0x16644a883ec8fd7 0x203e30b83710c9e 0xfe425d85050756 0x8dc43d87d10d42))) (q (q (w 0x3240638a5f0d22 0xf741c5831d0806 0xf2c05b83df0666 0xeac1d0850894cb) (w 0x2a561fc880f14ef 0x8dc4da8ab58fa2 0xf741ef838b063a 0x1fac532872d0796)) (q (w 0x210437786070666 0x117c37586d30dc6 0xf2c05b83df04e2 0x1fae29f86e510d6) (w 0x1ce406480c70d35 0x1b4c402469b8fd6 0x181c54a853f0dd6 0xe2c18e86e31082))))) (q (q (q (q (w 0x21ac1e583dd07be 0x1bac36989b50dca 0xccc29f86ef046e 0x1b9443583cb07be) (w 0x21438947eb8a7e 0x1fac042871c900b 0xd440c8805b100a 0x2dc156845f0d36)) (q (w 0xfa418f87d08d37 0x19544a848058796 0x17c073830f07da 0xbbc5b9831894cb) (w 0x6940b48137054e 0x2a5612a85350346 0x29dc54a8a7b14c9 0xf2c50d80bb100a))) (q (q (w 0x210437786070c7a 0x14fc37586d30dc6 0xb3253dc23708be 0x54079855b0602) (w 0x22c34c890903ce 0x1d2412a80850112 0x1dc03c855b800a 0xf2404e89dd0136)) (q (w 0x2b0e53d8abf8e26 0x2a544028a7714c9 0x1e1411b80c10176 0x18f41e58ac30f92) (w 0x1b8c42086ef0c0e 0x117c29f86eb0da6 0xe2c18e8ab48f93 0x26d41e583dd07be)))) (q (q (q (w 0x2ad621589f8952b 0x692561c7eb157d 0x8dc54a8061004a 0x1f241ef8ac30f0a) (w 0x21ac37786070796 0x1b4c37188410dca 0x1f2622f853f0dd6 0x1ce422f8a7b0fd5)) (q (w 0xfb23e4c7c90e5a 0x2b0e4188a7b874a 0x1a6e156869b0f91 0x68c562c01f1529) (w 0x21043778607046e 0xf7c37586d30dc6 0x14fc372886b0796 0x2b4452f872c95a3))) (q (q (w 0x95415181690322 0x2b4605b845f0a6a 0x1ecc11b8a1b1529 0x181c05b8ad10ef6) (w 0x2104372886b0dde 0x14fc37586d30dc6 0x281c3de4ad188be 0x11243df89f10a62)) (q (w 0x69420d83f30c6a 0x29dc05d8a65101e 0x201451a8a950832 0x1dec3d982371436) (w 0x2b443e487ab0f6e 0x21ac37786070796 0x1b8c42086e50df2 0x117c29f86eb0da6)))))))) (q (q (q (q (q (q (q (w 0x250c405469b8d36 0x1fac404857d10f6 0xc6428284b90ac6 0x2154377863d046e) (w 0x117c37586d30dc6 0x21ac1e583dd0806 0x2bda3e4c53f0dca 0x29bc1f6804706fe)) (q (w 0x30405d80e50346 0x1bbc30383cb01d6 0xdfe29f86e31082 0x142416787c9046e) (w 0x1bbc31e82370632 0x117c29f86eb0da6 0x1f2455f872c8f93 0x136c12a82a705de))) (q (q (w 0x286c1bf8a948f93 0x1dec3d982370a12 0x21ac37786070f92 0x1b4c37188410dca) (w 0x136c22f853f0dd6 0x1a6c239846f08e2 0x5bc2d6437f893a 0x2544532864f0346)) (q (w 0x30405d8831074a 0x2a241e580d714ea 0x117c3778607046e 0x11be29f86e31082) (w 0xe54044890904fd 0x1c4c1e4809d0136 0x2dc23787490e5a 0xe560028281055a)))) (q (q (q (w 0x181c2f08ac51501 0x1b4c37188410dde 0x21ac1e583df0dd6 0x11be11b853f0dca) (w 0x18c1fc85cd06e1 0xccc41883a5103a 0x1e1406b8a751502 0xf7c1c5846f0f12)) (q (w 0x178431983cb07ba 0x2a24372886b0dde 0x11be29f86e31082 0x11ba238c5a51345) (w 0xdfc24e845f072a 0xe5607581a286ff 0x1db4237ca0507b5 0x119436c85050712))) (q (q (w 0x29dc1a3830f072a 0xf2c072883107da 0x1b9443586ef0c0e 0x2ec06086e31082) (w 0x14fc37586d3046e 0xc3c1a383ec872b 0xfcc31a47c98b32 0x18d63258371066e)) (q (w 0xd1c0d1803d151d 0x14fc377860702e6 0x1441118194900b 0x203e560830b0242) (w 0xc624a1c5b31659 0xad630782b9056a 0xcbc1ed876d0895 0xfb41d283fb0cb6))))) (q (q (q (q (w 0x21ac1e580e51062 0x1b8c42086e51076 0xad42e284af0a7e 0xf2c3e485b50b5e) (w 0x1b8c42086ef0c7a 0x201405d80c10a7e 0x39453748058872 0xf6a402c805146b)) (q (w 0x1712509c32f1426 0x182e25781d30c16 0x101432d80e51585 0x16d42d7861113de) (w 0x2ec06088410796 0x192c19b8afc94cb 0x102c1fa85c4957f 0x1f242da868f056a))) (q (q (w 0x6744c44ac39082 0x1854562c4ab13f6 0xfe41d2840b0d0e 0x344368883107da) (w 0x1bbc2f0863d1586 0xc7412f88411076 0xf7c19983dd0716 0x10e4372886b0796)) (q (w 0x14fc37188ad0ea6 0x22fc1a18a089587 0x171425783711413 0xf2c3e485b5056a) (w 0x1dd2568c8ad1082 0x5b40ce88850992 0x67c09d88c495e3 0x27ec57848c59312)))) (q (q (q (w 0x171412888c5033a 0x94621c88ad0a8a 0x10843498ac50c2d 0x20c41f683a504a2) (w 0x101456880d10da2 0x181c2f0863d0796 0x2104372883b0dde 0x1b8c45687530872)) (q (w 0x97c56182518a7e 0xccc1ee838b063a 0x1b9443583cb07be 0x10ac4074ac38a7e) (w 0x10c61a38430958b 0x16bc3058a090cb5 0x22b442083cb000e 0x2b461e483629413))) (q (q (w 0x1bbc3038ac31529 0x1bac36986e31082 0x21ac1e583df0666 0xd4a561c53f0dca) (w 0xd8c04d83b3010a 0x2b0e11b8ac295e3 0xfe457ec68f0815 0x21041f683e90b32)) (q (w 0xf7c1c5831d0dc6 0x1b9443583cb07ba 0x2d1e1b5840a9617 0xd2a5a4c211033d) (w 0x1a3c585840b06d6 0x3b406a85990caa 0xe2c18e86ef0bc2 0x21ac1e583dd07be)))))) (q (q (q (q (q (w 0x2b0427d4b518dca 0xd8c04d822908ea 0x8a612a837f0d36 0x74c4fd819d1189) (w 0x193430a834b0842 0x2a521bfc3a50c7e 0xdfc343840b04a2 0x210441d86ef0c0e)) (q (w 0x1bac36986e3115a 0xccc1ee838b063a 0x21ac1fc83cb07be 0x8dc02f853f0dca) (w 0x2c4c25d8a4c84a3 0x1dc426e898d0686 0x1b4c3718855115a 0x294c285437f8dd6))) (q (q (w 0x3b425d834100ba 0x27e4066878f07da 0xdfc3c8842b101e 0x178421f845f094a) (w 0x1b4c37188410dde 0xe2c18e832d0dd6 0xf2c1ef878907ba 0x95429f86e510d6)) (q (w 0xd2a1bfcac30ef6 0x19441f680ed0082 0x29dc1b8865b0b32 0x17841bf87d107f2) (w 0x1b4c37188410dde 0xf741c5831d0dd6 0x21ac1e583df0666 0x2b0c3c4853f0dca)))) (q (q (q (w 0x2b14527879086ff 0x2824066831507e6 0x2bc402e86d101da 0x117c21c8431094a) (w 0x22b437785e1087e 0xc7419686e310aa 0x1dec19983dd0716 0xf2c1ef83c9045a)) (q (w 0x1c4c29f86e510d6 0xc5c2d7867088eb 0x1b440768b5101aa 0x277452e822900ba) (w 0xf2423a87870e5a 0x8b411a82310e26 0x178421f825f06fe 0xc7419686f90dde))) (q (q (w 0xf2c1ef87890666 0x95429f86e510d6 0x2012114cac30ef6 0xdfe114825f046e) (w 0x1664187893707d9 0xfb41d2895088eb 0x195407283cb1062 0x1bbc30383cb08ea)) (q (w 0x30429f86e31082 0x12b430544a58176 0x183420289ee8c17 0x151c45946718cb6) (w 0x8dc252469b880a 0x28d4114837f094b 0x183c2e2437f8452 0x1b2c3c88a110a96))))) (q (q (q (q (w 0x16d450485f7158a 0x22b406680d50b5a 0x1dec3be86e310aa 0x20ec21c8a1308be) (w 0xf2c29f86e510d6 0x73c338878e8d97 0x1e4430789f90396 0x16d41fd841b0b8a)) (q (w 0xd0c1a383710b5e 0x1b2c41883ed0832 0xf2c21c87c91426 0x1b9437c883b10d6) (w 0x1df429f86e31082 0x258a0e5c77b0f12 0x8a20e7c2e9082a 0x27c44fb467181ca))) (q (q (w 0x1b9437c84bb0a16 0x1df4365c6eb0da6 0xf5400a46d18f12 0x2b5408d80b50116) (w 0x277452e869901e6 0x1c4c1e486d1045a 0x1e3c2408b170076 0xfb420c83a5039e)) (q (w 0xf2c0e586711062 0x2104372843f04be 0x30405b853f0dc6 0x8a4396877d0176) (w 0x141bf877b04aa 0x2c0c2558b2e816b 0x185a0e5c17108fa 0x2c0c327819d13f6)))) (q (q (q (w 0x20740e58b170696 0x2a041fc838b0666 0x178431983dd07be 0x1b9441d886b0dde) (w 0x29d41d28a89115a 0x210406b88310796 0x1dd20e5c53f0dc6 0x12ac4db860d0276)) (q (w 0x11f42d782f105ea 0x1b8c45687530ed6 0x3041d28b168453 0xc540d1437f8176) (w 0xdfc0b7805f051a 0x72c06080bb0452 0x2a2437786070c66 0x35c41883cb14ea))) (q (q (w 0x8a629f86e31082 0xe2c199881d0965 0xf741ef8a8107f2 0x29d41d28a8906ff) (w 0xf5606b88310796 0x2c3c23ec2f51365 0x73c126878f144a 0xdc41f983fb0b8a)) (q (w 0x10e41a387c91426 0x2a2437c883b087e 0x20c41e58a75074a 0x2ec06080b701ae) (w 0x21043c483d50e5a 0x1784372886b0dc6 0x8a429f86ef0c66 0x2a2458b4671816a))))))) (q (q (q (q (q (q (w 0x20c41e58a75074a 0xf5405d80c101ae 0x21ac37188410f12 0x1bbc31985e10dca) (w 0x19c405a82290a7e 0x73c365878e8ce3 0x14541468a13062a 0x1cb43388af5008e)) (q (w 0x8a43c483d5016e 0x35c53a8831074a 0x20ec42080b51512 0x1b8c31985e110d6) (w 0xf2c29f86ef0dca 0xae430740b5887e 0x694105817e8573 0xe9430a43d58342))) (q (q (w 0xfe42058b0b0d0e 0xf2c1ee83df0716 0x682338c6e510d6 0x35402f83ed008e) (w 0x29d41d2837e8d97 0xdfe06b88310796 0x354368c0d11409 0x21041f48753863e)) (q (w 0x150c2c5476b8716 0x8dc0d247d18afa 0x203e00f8805804a 0x1daa462c5490acd) (w 0x181c1ee83df101e 0xf2c372886b0dde 0x24de4b5853f0dc6 0x5340d181c902fd)))) (q (q (q (w 0x17c41ca83d5160a 0x7262d685b50bee 0x97c49b80c101ce 0x35c3778607016a) (w 0xc7c4b580d501a2 0x1b8c42083cb07d2 0xc7450243d58a7e 0x20124b1c0d1126f)) (q (w 0xe2c4b1801f0c0e 0x178405a83df1032 0x21ac1e583dd0dde 0x140a4dbc53f0dca) (w 0x12ac32286670776 0x18446583370952 0x26dc1f680ed074a 0xf7c1fc831d0716))) (q (q (w 0x178405a83cb07ba 0x2104372886b0dde 0x14fc37586d30dc6 0x2ec0e4464587aa) (w 0x181c06b80d50182 0x39c29f825f0dde 0x39e56780b50c8a 0x11d41878b050d95)) (q (w 0x53436541c98be6 0x73430585ef000e 0x11942c640079082 0x8bc18a81a10a9a) (w 0xc620d0c5f1160a 0x5342e281ef0b0e 0x68c0d282b508c6 0x16d458b85f10342))))) (q (q (q (q (w 0x25420d0c3a510aa 0xe940d08347046e 0x21040e4865507da 0xad607581a1800e) (w 0x6dc146816f162d 0x18d2333c63305ee 0x26de210895186ce 0x2ec537863d0569)) (q (w 0x1b8c37786070182 0x1c4db83cb0a7e 0xfb41d286e510d6 0x2ec53781c90d3a) (w 0x181c37188410182 0x1e1e5853f0dde 0xe9453786670ddd 0x14fc371884107da))) (q (q (w 0xdbc4a842b58796 0xe9400382b50842 0x72434e83d507da 0x30405d80e714de) (w 0x181c37188410c8a 0x21ac12f80b50dde 0x39e1e5853f0dca 0x34415ac38b1409)) (q (w 0x236400843d581aa 0x1c4c52f8967010a 0x1e44ec4645800a 0x1914086811101e6) (w 0x1c4c1e484250852 0x3f404b4645800a 0x297c4b380850236 0x156c3af46678e26)))) (q (q (q (w 0x57407a807903ce 0x1d7e13e810d0222 0x1c4c1e486450cce 0x1e3c17483d50032) (w 0x100c3c287490efa 0x35c3bd8255019a 0x22121eac0050e5a 0x25b41d3821511ea)) (q (w 0xf542a28405147a 0x1e243be80b51422 0xf7c1c588550df2 0xfa4372886b07ba) (w 0x14fc37188410796 0x1a621eac0e712d6 0x3cc52f89091522 0x2b1408e8191031a))) (q (q (w 0x1e441858ac10856 0x1e143a4872d07aa 0x1dec12a80cd016a 0x14073896b01ae) (w 0x191600f8a0487ab 0xe2c3be80b51409 0x21ac1e583dd07be 0x354068853f0dca)) (q (w 0x1d243af495181ce 0x25fa3afc00504aa 0x199c3af8909060e 0x254400c87130792) (w 0x1d2406680d70ef6 0xf7420180b50f0a 0x14fc372886b0796 0x1407383d50832)))))) (q (w 0xe9400f88ca8ccf 0x1cb24a8c3ed01da 0xf541fc89510cce 0x17843c4877d016a) (w 0xe2c37188410dde 0x21ac1e583dd07be 0xf56073853f0dca 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,235),(3,164713947582155615492525090469400526635029),(6,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,810728206269186100),(19,936845489248256133),(20,70124486754712069675851909),(22,8154397711225463095432),(24,108313439240333),(27,71335183677961894102401192),(38,9076843046387410083975),(44,131404995559591),(65,38388006954236044078727216),(73,113260906021007),(83,130869245464505973024653331),(90,54710091988563472859979861),(115,54710091988563471920439337),(124,9224371956933029240979),(125,999901933895573646),(130,4464580490782332067860),(139,8228238753808459735188),(146,28317776298909169624835092882556359134184931999748),(147,8781695141208258961583),(148,9076843046387410321543),(149,25233924137),(150,1040432681274720431),(164,10773132750418941878276),(165,10773348923201055662084),(166,10773348927599370608644),(168,8560068465856640852101),(177,810742502202318980),(178,1026915284316102788),(179,1026919682631049348),(188,10846928735012546469894),(189,10847144907794660253702),(190,10847144912192706764806),(191,10847144912193109417990),(201,609136625549358428175966994566),(202,1035923583082487942),(203,945894393560854487196821405758),(205,792375319181330021054232731685),(208,169914416738426876323810009880157955026838498957769749334985867268),(211,272378244514577812723161440294),(214,1711437685778645052),(215,2190757759251544695377515323621398),(218,13245334270802591015013),(219,113945944440104513876451369),(220,4686036001307274756144),(221,14647034586384019038212),(228,4560967948561005738517044373600475749594316804),(229,299612925305006169673976586260),(231,9335079421529151479956),(234,38085074311363111413989420),(238,4464580491882179256405),(241,13909408048608015351885),(242,262474118076930293647676858374),(249,1652879341253935148),(250,1026918033095172228),(251,572025880273805374),(252,1914090322020597840),(259,71333560125763489279221905),(262,1720444884831576111),(267,130870278536229392593764366),(276,36573843421021260946530345),(279,1819512527466668073),(281,10920940921525658525704),(287,269902968825080357342314709038),(288,11879645328),(289,1071984270166769830),(296,1349336658759172301587880652436616750697709577),(297,15089697890763104739346),(314,115465033918161135642271766),(322,9076653869361651949734),(327,2109625640725028670359478737354774),(331,96767560523909),(333,9335097462319832539309),(334,855785096552431766),(338,828761848849604741),(346,30226576895548098724544516),(348,14905252968024146075666),(349,155037179830299),(352,1135011022027194523),(354,9371945897975350673543),(356,1108009767241474203),(357,12950091770787864870978),(369,9335106447525364908189),(374,1148553160883421371),(383,846777347407683748),(385,9408893424920318804130),(391,1842008532686258180),(397,80273342496835),(401,213861857525859),(402,887298196832829572),(403,896305396087570564),(404,14631461010),(405,124804368744580),(408,12544168821175965876229),(410,1112492474403037348),(411,1459221259950268420),(415,125358017388676),(420,1468220762757849094),(421,1468229558850871302),(425,126457663250566),(432,17613609726801645310645872814238875652),(440,15053020595190753755202),(441,923326993851793540),(443,572025878461734967),(444,932334193106534532),(446,986377388634980484),(447,3813890264481013207341247472392404585152839700),(448,1657384043480219689),(458,2454429084703553076146140837388309),(459,1544795152576217168),(460,16913375373),(471,139654017458350),(474,16040902799),(487,262468981064678267941168398340),(490,54710091988563471920439316),(491,139654017433774),(496,309521885785468468857410125844),(508,1531276106215890964),(510,124826092304153396034289690),(536,108203325431501441643225095),(537,38387896242240905932324934),(541,824258248953725061),(567,56494218289625949693239314183582957572),(568,1148557009710989502),(570,556758782783325891885875440006004530626564),(571,4612235513111425548336),(574,51509735027119074550252981486371258372),(576,15385147564608570695757),(594,299612925341899657822133886997),(595,13577366648683770978384),(600,15385147574503235821645),(601,2150158270771006118231929480331268),(602,123314529255307582965866562),(603,103374594950219899986845703),(613,13429788191944442740780),(618,138554371768492),(619,130307430383788),(620,138554371571884),(630,13503584176538181550126),(635,139654017630382),(636,131407076245678),(637,139654017376430),(652,1945622115810689074),(667,8052849504588767952977013351006214),(679,15053110685878018850874),(684,1400667318371532822),(685,33899026021659107245098904584226635816),(686,1144052860663316666),(688,1022576255403432186992226877477),(693,3449189),(700,4686036001304657494064),(713,7748766872050519959116362566647870),(716,1842020080779714564),(717,5192928284428055190603983178080418),(719,1153061708313116862),(720,70730683699002957085638806),(724,1751936540138848260),(725,2810165),(726,1769950938648330244),(727,1787965337157812228),(728,4612100396326377136148),(729,1819524075560099884),(730,1823994134176776196),(731,3318039),(732,7748447747163028619411),(733,1720444885033345118),(734,9224412492627606724791),(735,2793769),(736,2150190453584585897409895756611588),(737,3547445),(738,1860053722890649650),(739,2435150371610964312068),(741,3252489),(742,3350793),(743,126033542186047456325828627),(744,129660319644891343849947155),(745,1751958533056086060),(746,1769972931565568044),(747,25994340335139282386731012),(748,8744810635517391839394),(751,3514649),(752,3547417),(753,3219739),(755,3350811),(757,3219749),(758,3252517),(759,3285285),(761,3350821),(762,3186983),(764,3252519),(765,3285287),(767,3350823),(770,3481897),(771,3547433),(772,115465033918152339079438415),(773,124836348752399673659392018),(774,1783483730447679532),(775,14905230450026009223186),(776,1819512527466643500),(777,1842030525603495980),(778,14352044320389790793794),(779,14499618272979467206722),(780,14794766178158820032578),(781,14942340130748496445506),(782,218259904036963),(784,3416373),(785,68725651447861),(788,115154169283443240294711316),(789,3383607),(793,3547447),(794,67797524066769466065293509006912405508),(795,12416630825),(798,3547457),(799,3187015),(801,1396207697866973206),(802,30225949706249592599814150),(803,3285317),(804,3318085),(806,3187039),(808,3252551),(809,3318087),(811,224307217989731),(812,222108194734179),(813,14610298737421724516418),(814,1878068121400131634),(815,38387896219722907459764274),(816,3285359),(820,3318097),(823,999903583431532694),(824,7646775461746462017157867916918788),(826,76171071437359852419358856),(828,3468402264857574031380),(830,3449175),(832,12581165904211053658180),(834,3318109),(838,3318111),(840,80273342496875),(844,756685010740740136),(845,563016479982395452),(847,80273342496852),(848,1134987379439861884),(849,1143994578694602878),(850,80273342496854),(851,819735405523927094),(853,3514711),(854,1616862093402497118),(855,3481957),(856,37782769240641937435402317),(858,1387141674538803236),(860,3481959),(861,1711436586065633340),(862,13208422760010325221414),(864,307042076661112988414421516332),(866,13540387581146570522690),(867,1035908187637710950),(868,1387163114612752404),(869,846840451219166216171825692679),(872,247614304797868557027942383620),(873,3481969),(874,828762948495548566),(876,13577348634285194215472),(877,881506399244266231986032812052),(878,940903649198873063455611125820),(879,51177427936563469212387987540404125700),(880,51177427936563469212387987541813526534),(883,828762946816958503),(884,68915560935102388437680265),(888,119860593524856),(889,68726255165481),(890,8560329705973257527462),(892,3416445),(893,8560329705973257527465),(898,1724939137671037008),(899,1950092727203282966),(902,107598235323386772274356229),(912,115465624213968196417077286),(916,70124745022643199228035236),(927,108211478896886720403791879),(931,15906668685),(933,13208413748962578186278),(935,544968543817842724),(937,30226355566147163803279364),(939,13208413752811003355174),(941,936844941103079560),(943,20920217866495308376414885546917331009573615599656),(945,9224227824150620070045),(947,13208413748962577801223),(949,8376882782729185208344942376837124),(950,15053034108739421585474),(952,1612358492500041798),(953,4464580473187864035348),(954,544994935452770340),(959,13208337187768711503919),(965,1711436585125765173),(971,8449437547607555735699),(977,13577290084190832402480),(981,1491011),(982,1035926878865449012),(988,7748456756011550802067),(993,6789226077374068719749),(995,1026919679208005684),(996,1012738319093439253098075930628),(997,1144039658134380649),(998,1026920778719633462),(1000,945862663279975253389777682526),(1001,1135032458745421929),(1002,125352446599252),(1004,80273342496888),(1006,38386863152510234679238678),(1008,175930249560109),(1013,299612925341962709317703770132),(1020,122105418945716624359235621),(1026,10920940903933203775493),(1031,1333122668937158661),(1036,1261055727171174407),(1038,12618969110134265028615),(1040,1012719580152844817851912175620),(1044,1035927977974374454),(1045,9076653869361651949718),(1046,6936804533563372576901),(1047,1720444885033271358),(1048,1540282755446382614),(1049,14021056788617746849869),(1050,1720444882952806462),(1051,936862533826240647),(1052,8523332619641111781512),(1053,3416421),(1054,1387155418501308469),(1055,1387155418501275701),(1056,3383639),(1057,131401304367238),(1058,1071984270166614182),(1059,1720444884832018494),(1060,1396183508611162134),(1061,1860056471401062422),(1062,1010197459362780703868869771330),(1063,8633995070234212671638),(1064,1540282755446104086),(1065,1396149973036736534),(1066,3383679),(1067,846776246285262988),(1068,37783433354957087375491120),(1069,13208364209916567396422),(1070,25703686248),(1071,572025880273862718),(1072,1927609368179417180),(1073,1153061709319733436),(1074,12654934865557425012774),(1075,1148519072331514006),(1076,1148519072331612310),(1077,3416405),(1078,3449173),(1079,37783433336941040001228877),(1080,1153061709319864508),(1081,1148519072331636886),(1082,6863004042621361627236),(1083,1720444884831944759),(1084,3137857),(1085,140204712886460),(1086,1112492474403037332),(1087,9335178522163913654413),(1088,1387155418165714980),(1089,1026913082138239016),(1090,262470492037476332793191841836),(1091,846777897163399315),(1092,11400574283493642354724),(1093,2531449),(1094,544965795038658580),(1095,9408695262688423854230),(1096,89464347812967061796225029),(1097,9445872513898734067869),(1098,25692699239116721896177684),(1099,1535756613347213332),(1100,25692699239113973116993556),(1101,3121529),(1102,257522057164249056065618214932),(1103,9334881264245931221140),(1104,7010591510958125162646),(1105,3514709),(1106,1044936279962443912),(1107,4464580490782197825556),(1108,544982289659494420),(1109,544983389372448788),(1110,3383655),(1111,15384967400829514850324),(1112,1153060609606459549),(1113,563017031751532604),(1114,1396185707164614694),(1115,1531305793096949828),(1116,1387154318989631508),(1117,4464580486932766097461),(1118,9445881522749001547998),(1119,3813571725788028250200155760373684982306095108),(1120,421967749342159458715783104809592705564676),(1121,76170960756909156876255428),(1122,1711436585125773371),(1123,9335106447525834768546),(1124,1387141674270367780),(1125,262473514794756239832709087236),(1126,940942028867007175288410308644),(1127,1031424932129874068),(1128,9335097462319832735940),(1129,828761849185075261),(1130,886458763938104537795170590758),(1131,1396149973036736550),(1132,7674768858908179153032),(1133,71334740861516985945653381),(1134,124825649627337670324174870),(1135,9334881264245931221139),(1136,89464348029142593159110694),(1137,1333121018595975206),(1138,210015244632123),(1139,9334881264245931221125),(1140,1711437685778645084),(1141,1396185707164639270),(1142,1387177410411552821),(1143,1387177408264028180),(1144,1148555905367113890),(1145,1544764912113598486),(1146,208915598884909),(1147,1711436586065240109),(1148,1711436586065633372),(1149,3121493),(1150,8634116660276118233255),(1151,8449437548707872874653),(1152,37783433354950489835978772),(1153,15200680126069894455316),(1154,4612172457770383466516),(1155,114861087508177387602452557),(1156,8633927506343123763357),(1157,1148538865957093533),(1158,828761849185280148),(1159,1387155418031472676),(1160,98966516178965),(1161,846776246755033139),(1162,9224227824150620029085),(1163,9335097462319832473764),(1164,1720444882952634419),(1165,13909417040410885677094),(1166,187468209094664),(1167,26297162157928486757777430),(1168,1148555359906676919),(1169,563016480653590596),(1170,1044961022799618212),(1171,9445881522749001547966),(1172,1396220891536605206),(1173,945879281988109298831693619220),(1174,1396146124611698710),(1175,1396161517908705302),(1176,140752388325521),(1177,1711436586065690677),(1178,7674638263315883761806),(1179,3689691126247949647876),(1180,1720444885033271351),(1181,1387176309222187028),(1182,4686036011203080978492),(1183,1715922041267961924),(1184,13909313432329279291428),(1185,1000371008844328908165869068332),(1186,1950157049103310870),(1187,71335072848857773487980692),(1188,1148539964663128218),(1189,5192928278685214803058177340702882),(1190,1720444884832018526),(1191,38387453524886736060530736),(1192,31242719746572185015320566107893095137332512866324),(1193,8117414164280441471121),(1194,631419243840446821342454792354),(1195,9194897448),(1196,1153061709118619838),(1197,272378244514514778272773226518),(1198,9076694401758298259591),(1199,828761847171096613),(1200,846777897163571333),(1201,30226355566146061204504580),(1202,3088727),(1204,33249445004553216239992870),(1205,4464580491881843695638),(1206,4686036011203080994878),(1207,846777897163235461),(1208,990895284665163924),(1209,126452360929364),(1210,1022420481855627428),(1211,1022418282630906004),(1212,74355727132375417770549383),(1213,1873557925374263376),(1214,96766755192968),(1215,999903582626168977),(1216,7674638254519052542072),(1217,8449437547608159715461),(1218,657600871001948200),(1219,9076626847213997645974),(1220,13208364209916567396390),(1221,8523251547150365401238),(1222,13577375654783514107952),(1223,9408965512753543889007),(1224,999900284628361366),(1225,8744783632612264747156),(1226,1711437685778513980),(1227,1071978770998018193),(1228,1720444885033402430),(1229,1130533264211607716),(1230,633902378211967181993612247202),(1231,564567155771016743521914953876),(1232,126035128867289459990429732),(1233,9445881522749001416894),(1234,10921224683490514436137),(1235,421967749342159459622661963987299036446724),(1236,123314455468337336381194306),(1237,6678428501746964791380),(1238,1139540462862303411),(1239,887275652884635668),(1240,9408965480865357799581),(1241,51509735027119074808543427315323944964),(1242,202317321011248),(1243,555398983436118420613358757349987122167812),(1244,1396149973036482579),(1245,170428463505427),(1246,4464580466589988864008),(1247,4464580466589988847624),(1248,1531305792627163204),(1249,15301681193),(1250,103374594950228149008785430),(1251,124826092371712337643085874),(1252,1153060607593251003),(1253,72241841054593734300459144),(1254,108202698242201285109932073),(1255,108202698242202934377373737),(1256,1612358492567167043),(1257,124836643967869845626306610),(1258,111225012782220763120140325),(1259,7674638254518985359493),(1261,1144034165945630846),(1262,936845490053587077),(1263,70730204146703035628920965),(1264,6494033123002691944583),(1265,11363649242107861958661),(1266,13577290084190966644815),(1267,13577375654783514107984),(1268,208924121587772),(1269,1711437685778587708),(1270,208915598762076),(1271,208915598639163),(1272,1711436585126060123),(1273,186923151433795),(1274,846776247023599764),(1275,3911115112128344326210),(1277,1603340298196131876),(1278,97318457409577),(1279,126035128849273411609469005),(1280,13208337187768711176199),(1281,13208337187768912715823),(1282,30225949706249592599789572),(1283,1148557009711120606),(1285,13134568226422474448964),(1286,13134550210374026240036),(1287,210015244607582),(1288,210015244501051),(1289,881516070503235683983752314957),(1290,1860038328989442086),(1291,108312969494662),(1292,1026940575633997924),(1293,10920940921525859852293),(1294,93693780387184392930508809),(1295,1720480069539807326),(1296,1720444884026376251),(1297,24093073512),(1298,4649875535349972493186543013738974340112859142),(1299,9334867745199571050644),(1300,119860593524822),(1301,626468995135826796303411855517),(1302,13208332683068297371689),(1303,9261373541367982907558),(1304,13577299091390624038957),(1305,103366442524835),(1307,564557484106178380711255556244),(1308,1860020734655873046),(1309,1711471770639106140),(1310,1720444885033402462),(1311,792713258406576263),(1312,65970160096071834471158154567690289156),(1313,1468220762757849127),(1314,1396172513025081391),(1315,13208337187768711651407),(1316,2793593),(1317,1531279404817883141),(1318,37480611536681379444654146),(1319,1720444883556876350),(1320,70126147029240945290018964),(1322,188022327394323),(1323,5132068670474125354534603496792226),(1324,1860038328989687830),(1325,4464580488033217331255),(1326,824251100920053800),(1328,14130701413602044952614),(1329,609136019573626447386241253544),(1330,4605621133465631090176147057417447437571891206),(1331,272378244514564324466885181462),(1332,126036604683378749644513372),(1333,1035925232349929606),(1334,267426484283635822124312592404),(1336,8449437547608159789189),(1337,1603340847884836900),(1338,1540278906820018231),(1339,1657381843852976176),(1340,66526292500535),(1341,12618000836216192884758),(1342,34896786078917436165541591087193280535101471506436),(1343,66526158282805),(1344,1261055728110698504),(1345,554009278781251606),(1346,1387141674270367764),(1347,544986138151632964),(1348,188022327369783),(1349,1076482369484349590),(1350,3375225),(1351,544983389372465174),(1353,1148545463832297679),(1355,609136323244116548223835111558),(1356,140754603065534),(1357,1544768760739938326),(1358,267426484283635801780595769380),(1359,36875853429412795251048468),(1360,8449455562006669271173),(1361,1720444884832075831),(1362,1396185707164639254),(1363,1531270608053633077),(1364,186922681524277),(1365,15385134050509878386741),(1366,671102870770851908),(1367,9408979012556504359090),(1368,1044962122512498852),(1369,1441221703773904944),(1370,17114833079),(1371,1396185709312139317),(1372,1657385142991847465),(1373,1711436585126035509),(1374,175926021685289),(1375,555397317540356105267894880936708150935556),(1376,1148518522240155798),(1378,9408875406123427233942),(1379,9408947464267556602022),(1380,8523224525002509721750),(1381,1319612968828518444),(1382,1139548160517439581),(1383,991299),(1384,1044943978355630216),(1385,119860593524820),(1387,139654017433777),(1388,8449455565305607004329),(1389,8523251547150365376678),(1390,9408911461862038323398),(1391,38085074455495893286748226),(1392,2576128490155799620174094440783916),(1393,7261830578286269596025549368918022),(1394,1040457421293019305),(1395,15089819494550180372486),(1396,140204712812734),(1397,128657491894407),(1398,1860038328989499447),(1399,633901773896631326170330546338),(1401,14020088513049064284205),(1402,13909236889828251287559),(1403,1468229559052197894),(1404,9371513495230343659596),(1405,13134550210374361784388),(1406,1837536823929946188),(1407,8154032906459895627836),(1408,3791296842547965798877896812522907600360095748),(1409,1396163716931960851),(1411,77078245480481981489201327),(1412,1139548160517439645),(1414,36573991008492346086432809),(1415,1711436586065559597),(1416,1711436585126027349),(1417,1720444884026613847),(1418,115457101791187840623108118),(1419,30830486412040401280090116),(1420,2576128491667288936085707345477676),(1421,209461126332464),(1422,1053962173599064197),(1423,252559716987521837668862312452),(1424,262463237744553761983627837444),(1425,9076870067985376010409),(1426,6789194545579271716903),(1427,2821365533052878665656442548337357565497417878),(1428,247607956756593339174915981316),(1429,262460819745340580137078677510),(1430,14093884489945752133694),(1431,262470492037476332790507159556),(1432,13208364209916566986790),(1433,113945317250806005604073494),(1434,1153060608667254963),(1435,1071983716921057446),(1436,1067474069576982676),(1437,32039965719555534293139522),(1438,51177306242105847302383458256748167174),(1439,8707908163811694452869),(1440,5172633493308538258687149508755618),(1441,262474119257666047147430658054),(1442,1396163717401862197),(1443,1567320846287626316),(1444,89464347858003058472853540),(1445,1071983720276615337),(1446,63473212966837899439544735333379162156),(1447,1720444885033345086),(1449,1261054628464869384),(1452,238045743972360),(1454,2535571103424878000936832075251758),(1455,89464348038150891925479432),(1456,93696436993080272397582358),(1459,1071984270166507591),(1463,12617996332616565317651),(1465,815249400095998013),(1466,7342533809698187034756),(1472,1697904892972613687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2747164,get4 s2747164 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2747164 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c41883f912a1 0x199e1e583dd07be 0x5840ae875f0101 0x1054174827d0222) (w 0xe3421088e90f1e 0x9541b283670706 0x3941ea475f8832 0xac40c685d892cf)) (q (w 0x94c23f845508b2 0x171429a843d093a 0xd1c1fd83230f0e 0x281431a88cb0c82) (w 0x1e243be83cb066e 0xe941a087850e92 0xac6002877b065a 0x1e4421e8531152d))) (q (q (w 0xec1a3841b0f0e 0x1e243be8a051196 0xa041d283410f0a 0xac6435825f0562) (w 0x23a40b08a270f1d 0xd9c3af842114ba 0x3ec34c4323871a 0x8040b081e70ab6)) (q (w 0x115422c8713031a 0x14d421e849d08fe 0x16b43e4803b0f0e 0x1df419186930d3a) (w 0xe941a084190e92 0x141c1832d07da 0x2c54232828c81f7 0x2c5c349842105ee)))) (q (q (q (w 0x1e42191c3a50b5a 0x12740c982f70a62 0x11c3c3828d087a 0x1dec191803b068e) (w 0x1df4158836701f6 0x20c442a86f90f0a 0xf2c42083ed0682 0x18cc37280b507b2)) (q (w 0x2ec06080b70dde 0x1b8c4b383d50e5a 0x10d207dc0e70a7e 0x1c4c0c9c3c90b4e) (w 0x102c2af84210b02 0x185430c86870d2e 0xe9420c87890efa 0xfcc201884107da))) (q (q (w 0x441e083b68563 0x1a640f384db011a 0x3cc07a80810a06 0x574086811101ee) (w 0x1e3c17489f502c2 0xe0c2038387071e 0x3ec1ed84030562 0x21ac05a87850e92)) (q (w 0x2dc37586d30dca 0x20c420c83d50e5a 0x21044b383ed0682 0x39c1e5853f0dc6) (w 0x119447040b5800a 0x2844117860f1626 0x21a43d440e786de 0xb5c2e088e281f7))))) (q (q (q (q (w 0x8be09f826d0492 0x39c11780fb0f25 0x2c5c21c85c5048a 0x102c1b5836f07ea) (w 0x39e18f85b510aa 0x2c3409f856304d9 0x1e8445f87ea845f 0x181c0738405045e)) (q (w 0x35406b80cd0b86 0x21ac1ee83df0716 0xc7c410868f0dca 0x1b8c42083cb07d2) (w 0x1bbc2f0896b01a2 0x12bc49940e78a7e 0x39c3b542b18952 0xf741ef86e312d6))) (q (q (w 0x14fc372886b0796 0x1e9c55a87a881cf 0x203c07343d58f26 0x1bbc30383cb07be) (w 0x39429f86e510d6 0x39e05a896b055e 0x19c22adc36f0815 0xf2c1ef831d0f42)) (q (w 0x158e29f86e510d6 0xc7458684a90ce1 0x1b9443583cb07be 0x25422b1c5630a7e) (w 0x206442087a112c6 0x206436845c1863a 0xc7437785e10bb3 0xf2c1ee83df0716)))) (q (q (q (w 0x1712368c6e510d6 0x191425784ad0496 0x1b44389c0ed0cce 0x1b8c42085630b82) (w 0xfe437785e11032 0xf741ef838b063a 0x14fc372886b0796 0xf2403689ca8ac7)) (q (w 0x24c02c8017032a 0x168c090822500a2 0xc2c433852704ba 0x10743d480fb0a66) (w 0x3342cc8371073a 0x3b202cc7a10832 0x1e4c02c83ed04a2 0x170c2f0822f0396))) (q (q (w 0xfe437188410dde 0xf7c1c5831d065a 0xabc2b183cb07ba 0x14fc372886b01ce) (w 0xc742ec4059816a 0x206442085c10e26 0xf7c1c5831d07f2 0xf520e5c3cb07ba)) (q (w 0x8be3d08599109a 0x1bbc2f080590395 0x14fc37186e510d6 0xf5202cc0e7016a) (w 0x8dc23a41cb8836 0x1e843ca825186e2 0x10e425241cb8396 0xfb41d281cb1426)))))) (q (q (q (q (q (w 0x1bbc30383cb01ca 0x2104372883b10d6 0x1e5405d853f0dc6 0x183a0e5c2290186) (w 0x171436584758b6a 0xf6c4f784410892 0xf2c1f983fb13e2 0xfb41d282511082)) (q (w 0x8a40e5848101ca 0x21ac37786070796 0x1b8c42086e50df2 0x1e843ca80bb0a7e) (w 0xe541a541cb8186 0x18f41ea81a100be 0x1e540e581c90caa 0x2ec07283ed074a))) (q (q (w 0x181c37188410186 0x6861e5853f0dde 0x6dc146816f0695 0x1954377863305ee) (w 0x210453a83a501ae 0x6de1e5853f0dc6 0x1a743d08795136d 0x68453a83a5036e)) (q (w 0x72c0e486e510d6 0x1b8c42080c30f2a 0x2ec29f86ef0c0e 0x12c41b841a18796) (w 0x6de20d841d0a8a 0x72c06180e5000d 0x1e02c80b501ce 0x1c53a83a5136d)))) (q (q (q (w 0x1b9443581a1036e 0x72c0e4869d0f42 0x2104061879501ce 0x14fc37786070dc6) (w 0xf2c02c80bb016a 0x30440283de800f 0x181c372886b0796 0x1c030853f0dde)) (q (w 0xb5c0a2826c800f 0x16441fa84b480b3 0x1dca073c5b30b1e 0x21a43c7824505b2) (w 0x16d407341a1956a 0xccc02c859901cf 0x354068838b0186 0x72e1c587528393))) (q (q (w 0x243c13683131231 0x1e440e481cb004a 0x1bbc2e182af0342 0xf7c3c4877d10aa) (w 0x21ac3bc80c307ba 0x21041e583e90dca 0x1dec066853f0dc6 0x1c05a896b01ae)) (q (w 0x8a602080628397 0x17342cc83ed01da 0x1e4406681a084a3 0xdc41d2841d07da) (w 0xccc1bf877b04a2 0x210437785e10c66 0xe2c3c4877d0dc6 0xfe41e583dd07be))))) (q (q (q (q (w 0x14fc372886b0396 0x2d43bc80c3055e 0xb642054395800e 0x1664343802504da) (w 0x1e4420e83710c2a 0x33406b877b0342 0x178415783950cce 0x1b8c42086ef0b86)) (q (w 0xf7c1c587890efa 0x72c1fc83cb07ba 0x21ac00387790186 0x2d605a853f0dca) (w 0x14c4278830d124d 0x72e1d384a68343 0xe5609083b50b45 0x2c4c1a584610b89))) (q (q (w 0x129642a836b07ea 0x26d225ac2d31189 0xc3c0734563846e 0xd0c0b6888481cf) (w 0x1c843738a4e8b83 0x18560c8847e8bb3 0x146c2a18a1f0541 0x6c01081a48543)) (q (w 0x1cc42d288b08037 0x12b42e246d18aa2 0xe9c28146e7895e 0xb5c1364713873e) (w 0x152c1b8475f8272 0x1dae2c8858f074e 0x29320f6c1ed0349 0x163c2c8854b074e)))) (q (q (q (w 0x1e1627285908efb 0x186a02dc08500b5 0x24642c582b9074e 0x163a3f5ca0f0a22) (w 0xcda2a6c54d0566 0xe2c205868b0c8e 0x1a2e32c85c48c8f 0x196a2adc3690ab5)) (q (w 0x1ad2402c407080a 0xd945a346b585aa 0xf7415a83de901f 0xd94407846e856b) (w 0xfd415b854e88df 0xc3c347846e856f 0xa1c15e85c487eb 0x29341c787a2850f))) (q (q (w 0x171215eca7707e6 0x4c414f446f84c2 0x3642e8454f8266 0x5c42c389d28ba3) (w 0x102a3d1c28b0512 0x1a2a410ca0d07e6 0x17c22c1c58309ba 0x281a2f8c3370c92)) (q (w 0x26e2345c53109e2 0x133c0b140d981b2 0x79e00281e682c7 0xb8a2d0c0050b41) (w 0x1448442e3800a 0x230e00288c29213 0xc0a427c005109d 0x144634303800a))))))) (q (q (q (q (q (q (w 0x249e002899c918f 0x322cdc0050b35 0x14008400d800a 0x5600280148023) (w 0x252a4b1c00513bd 0x1452b494b800a 0x26760028aee92cf 0x28aa4dbc00515d5)) (q (w 0x1458e49b9800a 0x274e0028b269397 0x23f24ecc0051681 0x9342e24005800a) (w 0xa1e126828691fb 0x532141c2830b89 0x152447e49df83e2 0x23f6070829c8a93))) (q (q (w 0x1a4fcc2f50c21 0x257c2b640078332 0x94c4e3495f9342 0xeac253425391d2) (w 0x2b8456f44a78742 0x282659c84d6938f 0x283e00680150d4d 0x26dc00680150d41)) (q (w 0x1fe250fc3c3077a 0xef44ed47f98b6a 0x1f241b849db8786 0xf6c4f980bb065e) (w 0x289e1e58a4b07ba 0xe941d58a2310b5 0xf6c4f9832f15be 0xeac42d4a238796)))) (q (q (q (w 0x257e37c895e9457 0x1ea4453c0c3114d 0x14e44af86e4946b 0x91c57a495f8976) (w 0x2b7c1d089e494a7 0x2b9a4f2c4bb13e2 0x4bc13d4a5794a6 0xb3c36e4a5d8266)) (q (w 0x9f236ec27f12ee 0x117429584b91476 0x55c36e497788b2 0xd941b384208dbb) (w 0x297e18681e69477 0x1f22513ca270f3d 0x29be1e5879f0176 0xe252bc3cb14ad))) (q (q (w 0x11240a54a9180e6 0x1e4c55d87bc952b 0x15b41898a82952f 0x1041f64a838962) (w 0x1ef436e87b29587 0xe3437c8a828dbb 0x2a0e1e5886b07b6 0x29460ab84a314a1)) (q (w 0x2d256ac51104cd 0x1eac56f4ae18552 0x1b764af86dc95d7 0x257e02389b3162d) (w 0x18324d9c313051a 0x12fc285447d88fa 0xeec126847d046a 0x19ac2e2847d8b5e))))) (q (q (q (q (w 0x204c3e484390862 0x18cc50f80711072 0x1bac36988ad0dde 0x29d41a080d7065a) (w 0x2ec39286e31082 0x21ac1ed81050046 0x2bbe1e585390dca 0x110423186130cad)) (q (w 0x364581865d05ea 0x35c54146578146 0x1a6c58789b29507 0xcda578cadf07f6) (w 0x16643258af593ca 0x1eac57583a507da 0x1b4c37188410df2 0x21ac1ed80230dd6))) (q (q (w 0x4141e585390dca 0x1ecc0ab8946960b 0x1a6c25c82cf0976 0x41405b8b0513e2) (w 0x21ac1ed832d0df2 0x2d41e585390dca 0x16a43208af4928f 0xe941f680a101b6)) (q (w 0x1b4c37188410df2 0x21ac1ed80230dd6 0x4141e585390dca 0xfb432b89b28c83) (w 0x27c434d8b0f01ae 0x251c3208adf07f6 0x210437786330f56 0x21ac1ed80230dc6)))) (q (q (q (w 0x1be44f781050796 0x116232bc5390dca 0xb3c4a3c27d0a56 0x15b43bd81570946) (w 0xcbc1c68a830f66 0x41405b80070cae 0x21ac1ed832d0df2 0x195e1e585390dca)) (q (w 0x287c4d9c07106c5 0x127c5584af58946 0x202457a8724960b 0x2bac1f883fb15de) (w 0x21ac1ed832d0f56 0x29d41d283410dca 0x195c3de80070f1e 0xf2c29c86e31082))) (q (q (w 0x204c1a383228e4b 0x55c2518459087a 0x1c941b3832f1012 0x1ef405d8a7501ae) (w 0xcb401186570f1e 0x21ac420885507b6 0x1bbc37286e30c66 0x1c1e58539020a)) (q (w 0x127c3da46578f56 0xe941d5845d08ce 0x4dc2248adf0f66 0x1a6c288850d04ce) (w 0x2a5c16c84b90ad2 0x1eac003877b0f26 0x22b437c86ef0b86 0x21ac1ed832d0dc6)))))) (q (q (q (q (q (w 0xf2c32b85390dca 0x29d406b8af08e4b 0xf6c01186410176 0x1be41e5886b07ba) (w 0x1bbc31987ab0e4a 0x14e437286e31082 0xe345418a968c83 0x21ac1ed86f90c82)) (q (w 0xf2c32b85390dca 0x2cf40f583188c83 0xb5c308472584ce 0x30c3d34a8385a2) (w 0x21ac1ee8641152f 0xf2c32b85390dca 0x288c43488148c83 0x1664564864b066e))) (q (q (w 0x2b7c1d283ed019a 0x8c4f986e31082 0x14e4372886b07b6 0x2b8412a81050796) (w 0x136c28146578c82 0xb3c13f814f13b2 0x202c2b685430a66 0xe141c684b114ba)) (q (w 0x2d44678657065e 0x1be408280b70832 0x21ac1ed86eb0da6 0x2b841e585390dca) (w 0x234c2b446578c82 0x2b8429c86e50df2 0xfec12a8105016e 0x2b7a32bc6410cae)))) (q (q (q (w 0x1bac369832f094e 0x1b9443583db13e6 0x2812253c3cb0a72 0x2b7c1d283ed01aa) (w 0x27cc37188410176 0x1b9443583db0046 0x129c08283cb0a72 0x288e34e8a3a91a7)) (q (w 0x2bae1a08ae514de 0x2bac1f685991445 0x234c1c68abb0f3a 0x1b8c4208641094e) (w 0xf6c01186f913e6 0xf2c29c86e510d6 0x129e05a8657020a 0x27cc37586d313c9))) (q (q (w 0x1be4253836710d6 0x2afa469c5390dca 0xf2c1a08ae514de 0x166455f4abb8f3a) (w 0x30c4698abb07da 0x2d4253836b06ce 0x27cc37188410c82 0x1b9443583db0046)) (q (w 0x195c08283cb0a72 0x195e56a8568894f 0x20b22f8c5f10295 0x37c0c086a11212) (w 0x21a42a7829f01c2 0x234e12a85330616 0x1c3c789f38e86 0x190457084a7104e))))) (q (q (q (q (w 0x21ac06183dc8c83 0x190429c87a70dca 0x142a253c3cb094e 0x1972320c2350776) (w 0x10e4218866b08fa 0x1bbc31983cb0f92 0x1b8c45688410dca 0x35c29f86eb0da6)) (q (w 0x11c49489588863 0x11f639d8b170a62 0xfec2d288b10862 0x29d406b83a515be) (w 0x1eac25385510da2 0x1b8c42086ef0c66 0xcbc1ee80bb1496 0x14fc372886b07b6))) (q (q (w 0x1bc35149298796 0x2c5c40a803b1072 0x276c08680f30862 0xe9456f83f107f6) (w 0x29d417484150682 0x129c49487bf0e8a 0x1b8c42087ab016a 0xf7405d80b71496)) (q (w 0x21ac1ed832f065a 0x10c61e5853f0dca 0xba4494c4a3128d 0x1474503494782ae) (w 0x55c281845909b6 0x169445887390946 0x106456f8385071a 0xf6c19686eb0da6)))) (q (q (q (w 0xf2c29f86e510d6 0x11f24acc4a70aa2 0x29d431a8abb8f92 0x169445880d70796) (w 0x25642a8886b06ce 0x18cc3d584a70da2 0x8c37188410dde 0x21ac1ed83dd0176)) (q (w 0x18d61e5853f0dca 0x251e40589470e89 0x18d44acc3a514e9 0x2dc19689470da2) (w 0x21ac42083dd07b6 0x10c429f86e50dc6 0x10c605a84a70796 0x1d1409785a51295))) (q (q (w 0x2dc44f827b121a 0x14fc372886b07ba 0xf2c218825515c2 0x70a218c4a70832) (w 0xc342cf46358306 0x140c45284db05c6 0x10d41dc835d06be 0x15dc25c84150b4a)) (q (w 0x1bac369841910f6 0x16942a882ab016a 0xf7451a8911082a 0x10c429f86e510d6) (w 0x135a1afc4a70796 0x15f403b859f80f2 0xc3458349478222 0x2c353494b8a62)))))))) (q (q (q (q (q (q (q (w 0x1ec3534abf8026 0x43407a80f303ce 0x13b203dcabf0222 0x218a55fc5030462) (w 0x10543a6886385c6 0x268c18480c30b4a 0x14cc08289110b4a 0xd7c21884a70832)) (q (w 0xc261e58431146a 0xc0c1b98187053d 0x28cc0a7815709ae 0x237c47382ff0afa) (w 0x1544299825505d2 0x10c61e58a5a86bf 0x2b7c1d280e5151d 0xc2420383f30f56))) (q (q (w 0x1a9c03e8a0e894f 0x237e251845c89af 0x140c3d984b902ae 0xeac1d087ab13ca) (w 0x129c1ef832d14ea 0x21ac37c88410da6 0x14fc37286e30dd6 0xfcc1e58adf074a)) (q (w 0xc2420380b50f56 0x1f2455f82bc894f 0x108434b869d0cc2 0xfcc5268387071e) (w 0x1b4c1ef80c10176 0x1bac1c5886b1082 0x14fc52686e50dc6 0x129c3de8431074a)))) (q (q (q (w 0x1eac18483f30796 0x13b24f2c6d1094f 0x83c06080bb0f92 0x140c15e83df0cc2) (w 0xe1c1c586970d3a 0x108443588410da6 0x1b9437186eb149a 0x10c425c8539074a)) (q (w 0x100c1e582e90afa 0x15442af830907e6 0x30405d8aba841f 0x18cc435884107be) (w 0x1b94371838b0d3a 0x14fc52684210dde 0x10c406b85a5074a 0x157c18483f30796))) (q (q (w 0x1eac4f2820f0aa2 0x12ec229420f894e 0x129e0ab8b0488a7 0xc6c56f83a5151d) (w 0x37c0c08909105a 0x3842a7829f019a 0x14cc1f9830b10d2 0x2b8418480b5080e)) (q (w 0x334547431b84aa 0x2b7c43483a50cc3 0x9541f9831b0e66 0x83c184840715c2) (w 0xd7e1af88d28637 0x1cac2d2859b10f5 0x334434459b8e86 0x2b841af859a8e57))))) (q (q (q (q (w 0xc24201831b016a 0x101c56f420f841e 0xe94184831b87e6 0xf2438a435f8862) (w 0xd7c3d385a5086a 0x1e5418484030832 0x8e404a459b841e 0x42c088811305c6)) (q (w 0x1694431409580e6 0x234e1f98ade90c7 0xc224f2c1890769 0x272c4eb48d391a6) (w 0x3dc042801700d6 0x1c5408e812101e6 0xfb411680cd0616 0x1b4c46983a514ee))) (q (q (w 0x14e437186eb1082 0x1de43ca84190796 0x101c2cd8793000e 0xf5410783090e5e) (w 0x1742107c20f0b36 0x942d780d90576 0x91c52b826b07be 0x18cc37683cb14a6)) (q (w 0x1b9443586ef0b86 0x35c33342bb8bce 0xc5c15e437f86fe 0x19c4012826d0b37) (w 0x1d44171807a8ba3 0x1dc07a81e680f7 0x179e1718111021a 0x219c09089e50b45)))) (q (q (q (w 0x1a7457383de8ddb 0xfcc56f84210716 0x1a3c15d868893af 0x294c1f989d7101e) (w 0xaee372886b0796 0x7c4344c5e90295 0x942b385a90892 0x22ec3b9826d0a22)) (q (w 0x1c06180d501a2 0x2a3c2e186f913af 0x14e416c86ef0dca 0x83c1f98adf074a) (w 0x83c53f8309080e 0x174c0be821693cb 0xc5c18982d70bea 0xeac343824908ce))) (q (q (w 0x1b2413683a5075a 0x4526840b04d6 0xf7c338838b004a 0x170c43588ad1552) (w 0x14fc37786e50dc6 0x1c1e589e50186 0xeb6107830907e6 0x1eac18489e50575)) (q (w 0x83c1d6853b0502 0xaee0ab82fe841f 0xeb6183830103cd 0x5a4405829d11fe) (w 0x2b2440a846d10b6 0xe941d583ed019a 0x2be4236c2550eee 0x14e43718841115a)))))) (q (q (q (q (q (w 0xfcc1e587a915c2 0x1d1420380070f22 0x17d610787bf0612 0xf2c46989d714f5) (w 0xb6418484070fbe 0x1b9437c86ef0b86 0x83c29c86e31082 0x83c3ef835f0bea)) (q (w 0x29341c583de86bf 0x227c23680b70beb 0x1e4418483f30796 0xd7c41387df000e) (w 0x1efc3a28ae1041e 0x22b442086e510d6 0x11b6107853f0dc6 0x1bbc2e1835f0ba1))) (q (q (w 0xc243ef86eb0da6 0xf2c06183df041e 0x1ea429f86e510d6 0x251a236c20f08da) (w 0x9e413f852702ae 0xec2d645d185d2 0x108407986930d46 0x44408680730fbe)) (q (w 0x1d143d482e90e4e 0x2dc06080bb0186 0x1784435884106fe 0x1bbc37286e30c66) (w 0x1c21883a50a7e 0x1f7c18483f30806 0x11b4107835f104e 0xc264f987bc841f)))) (q (q (q (w 0x17121afc0d712d5 0x278c1878445056e 0xade1ef826b04d2 0x15f2218c14f05fd) (w 0x21438a446d9672 0x7f60fe857e8ce3 0x2d41848ab50da1 0x1b9437c86dc8613)) (q (w 0x2d4439855f0a72 0xf6c1968105016e 0xf2c29c86e510d6 0xc24107896b019a) (w 0x130c1188a648613 0xe7c1d385030a12 0x1be4060859906e2 0xc7c37586d30dca))) (q (q (w 0x1b8c42083e9008a 0xe7e4b583cb0a72 0x19541b88af70395 0x1b4c1998599117e) (w 0xc7c4b580450dd6 0x14e4371884107d2 0x29443d941cb8796 0xe7c1ef832d0396)) (q (w 0x14e4372886b016a 0x25ac06688730796 0x19d41c883628d0f 0x55c251806908ba) (w 0x31c06487b30d4e 0xd0405a87310396 0x157c371884107d2 0xf2c05b83df065a))))) (q (q (q (q (w 0x21cc29c86e510d6 0x10144b580cd0d0e 0x1b443de4391880e 0x3341c888730ceb) (w 0xc26107830912d6 0x11a4580850d0961 0x136c00c83430eae 0x6242d180170f3e)) (q (w 0x219c1858169030e 0xfa4293825d0856 0x210445683d501f6 0x33406a80d110d6) (w 0x14fc4b586e50dc6 0xc243ca87930a66 0x3ee05a820f0796 0x1c5c184c3c91365))) (q (q (w 0xcb40e587b30946 0x101c202839f07be 0x1b9443580b503ba 0x1b8c42083e90682) (w 0x2b8433a83cb0a7e 0x6433880168723 0xe7c1ef81cb056a 0x1cbc090811d01e6)) (q (w 0xc2c0ee8407080a 0xaac06883d50856 0xfa418f80450722 0x1b8c066886b1082) (w 0x3ec29f896b0dca 0x115a07dc20f0796 0xd7c07d41cb8a56 0x97400b40fb841e)))) (q (q (q (w 0x77619985ae802f 0x1bbc2e182d913ad 0xe4629f86e50df2 0xadc1cfc0250569) (w 0xade1ef83dd04d6 0x19c616b814504cd 0xe4233ac0490379 0x14fc372886b1552)) (q (w 0x1a8e06180fa8d0f 0x169421a83c90e2d 0x100c34387bd0856 0x1b9443583cb07ba) (w 0xd8a353c96b0a7e 0x21a456081b30362 0x2aa415b8245143e 0x47407b83df065a))) (q (q (w 0xd043a1842b0616 0x33405a8ab50796 0x1a1c02286ef0b86 0xf2c371884107d2) (w 0x34429f86e510d6 0x3ec35186a712d6 0x3ee107835f041e 0x144a5852312a9)) (q (w 0xb5c59441b183ce 0xccc59741b3804a 0x1a8e04480968d0f 0x40c48483c900e2) (w 0x202c46782bb0e4e 0xe2c20288bf0666 0x1d1407283df07ba 0x2b2440a80d50eee))))))) (q (q (q (q (q (q (w 0x3343d48ae104aa 0xd7c3df80070f22 0x21ac37188410796 0x1f7c4b5853f0dca) (w 0x1d12081c0fb041e 0x274a353c0b7113e 0x4dc0a787750972 0xba415d82771016)) (q (w 0x95456488150eee 0x1a9c1ee84030e8a 0x1ea45708103104e 0x1efc00387910796) (w 0x25ac06680fb06be 0x14fc372886b041e 0xeec27085088207 0x19ac02c86111406))) (q (q (w 0x22b42cc82b50b6a 0xf7c1c586eb0da6 0x21ac15b8249114e 0x3441c880c30dca) (w 0x25ac06a86ef0b86 0xfa41a181030fbe 0x3ec29f86e31082 0x1c9a353c20f0796)) (q (w 0xccc40584a31366 0xfc44ed86a7065a 0xf7c1c58341149a 0xd0c06180070f22) (w 0x229c3ef839107d2 0x1b8c42081030796 0x25ac29f86e510d6 0xf5a1f8c20f01f6)))) (q (q (q (w 0xc1c1998b17073a 0x1284153880b0486 0x205429a8ae50312 0xf7c15b824507e2) (w 0xd0408180c30722 0x170c435884107d2 0x1b8c06680d501a2 0x14fc4b586ef0dca)) (q (w 0x83c1e5835f0f7e 0x3ec3ef80070f22 0x40e12a8ac881f7 0x83e171897103cd) (w 0x2b2415bc52b0df5 0x149c43f43918942 0x9e42e8814f0102 0x206416827f0222))) (q (q (w 0x1b1c1f8c4a10df5 0x1a9e2cc81b68ba3 0x47c363c04f0239 0x21ac420837e8d93) (w 0x1b9437186330bc2 0x1c29f86d18dde 0x1c9e0c388fc8dbb 0x2282397c2cd03cd)) (q (w 0x12e44dc4743875a 0x1f7e329834a8eaf 0x11c2fec17b0bfa 0x2c5414684650426) (w 0x215442083cb07da 0x18cc17b841d0dc6 0x1c07d85390dde 0x119410985fc904f))))) (q (q (q (q (w 0xbdc2c8891b074e 0xfa40228855000e 0x14e437188410796 0x9422fec0fb12d6) (w 0x1c1e583d90666 0x2ec060830e90b7 0x21fe42d895090e7 0x106c37785e1020a)) (q (w 0x21041f6831f036e 0x1b9425883cb0dc6 0x234e07d85450a72 0xf6446589ef04a5) (w 0x1be446980bb0182 0xc7c0db841d0836 0xf2c371884107da 0x151429c86e50962))) (q (q (w 0x8e44be425381f6 0x1c5c48480710112 0xec07180af021a 0xf7c1ed88730806) (w 0xc7c0db80b504a6 0xf2c371884107da 0x1b9443587310ea2 0x183a47ec0fb0a72)) (q (w 0x23a422085c50146 0x8c1ec88cb13de 0x1742051c61b0a8a 0xfc439d44418656) (w 0x1f243e1844087e3 0x21041e580bb0182 0xf7a2e8c341063e 0x21ac2e8860f84a6)))) (q (q (q (w 0xfb418f81b7016a 0x1b941e586e31082 0x38406f80fb0a72 0x23f647e8ae111fa) (w 0x100c38bc1930e2d 0x10642c0825307b6 0x1b9443583cb0abe 0x2422129c0fb0a72)) (q (w 0x1d94079810d1322 0xec1a385d10e76 0x28c1ed840310e6 0x1be443586e30796) (w 0x12c420e841b0832 0x1b9418f81b70a8a 0x2b8408180fb0a72 0xfb4435860f016a))) (q (q (w 0x1b941e586e31082 0x94e12988fd0a72 0x2441de84f3076d 0xec3da807b09ae) (w 0xc7c1e588730f92 0x105406080bb0682 0x1ecc0ab892889e7 0xd2a2e8c32d065e)) (q (w 0x482307c03b13ce 0x2441de83b7044e 0x183c03d84d701c6 0x17441ed876d070e) (w 0x3cc279865506e2 0xba4086811101ee 0x21ac1e58731082a 0x1b4c37188410dca)))))) (q (q (q (q (q (w 0x106c20c85390dd6 0x3ec1a0831f083a 0xe2c42d837080f7 0x1ec08283df0cce) (w 0x1b9443586ef0bc2 0xfb418f841d0836 0x3ec29c86e31082 0x1cea03dc7bd0796)) (q (w 0x37c0818813113e 0x21cc3e4803b0882 0xede3e180bb0796 0x1106404889f0e71) (w 0x1a8440980df0721 0xfc41a5889f0076 0xdc450984370872 0x110406083b70caa))) (q (q (w 0x20ec43583cb0f86 0x106c37188410dca 0xd0418f80fb083a 0x21fa1c8c8cf15c2) (w 0xe2c1b886ef0bc2 0x1b9443583df020a 0xfb418f841d0836 0x3ec29c86e31082)) (q (w 0xe4429c43b78796 0x94c03d83b7016a 0x1b8c42083cb07da 0x1ed203dc0b50a72) (w 0x116421b843d15c6 0xccc3d981570946 0x17fc43983df065a 0x1c1e581b70d4e)))) (q (q (q (w 0x1b8c45686e510d6 0x1eac1f380fb0a72 0x7ac15e425381aa 0xe463d588210292) (w 0x9f428182450b05 0xe1c1c887b302ae 0x17a42e883db071e 0x16a42da868f06e2)) (q (w 0x1cc4060887305d2 0x29321c8c7bd0f56 0x17d408243b78716 0x34406a82530722) (w 0x21ac00383cb0f56 0x1b4c37186e51076 0x106c05a85390dd6 0xe4603d80fb083a))) (q (q (w 0x1b940608acf0d4d 0xfc603d80fb0a72 0x43413f80f510e9 0x297439c89911212) (w 0xc743538333119e 0xfc408283df0806 0x14e4372886b0796 0x1ec06680fb0832)) (q (w 0xe4605a839115c2 0x4141ef831d076d 0xf2c03d839101ca 0x106c29c86e510d6) (w 0x209a03dc0fb083a 0x1ee03d839181ae 0x21ac1e588d307bd 0x1c721f8c5390dca))))) (q (q (q (q (w 0x237a26bc3330326 0xaec16785670972 0x94c2cc84d702ae 0x16042af854507e2) (w 0xcb420184190df2 0x106c082838b06e2 0x2dc1ef831d083a 0x14e4372886b0796)) (q (w 0x4141c58a4d01f6 0xf7c18e841d0836 0x1b9443583cb016e 0xc7436e80fb0a72) (w 0xf2c03d80b707be 0x2d429c86e510d6 0x94e272858c80f7 0x12c437c83cb0145))) (q (q (w 0x231c15d40a38a8a 0xfc640087651026 0x231c17f814f0759 0x16140bc898889af) (w 0x3042cc44f385f2 0x1514258840506e2 0x1b8c42083e9063e 0x21ac1e583df07b6)) (q (w 0x3ec4b585390dca 0xfa442a8a3d074e 0x14e437188410796 0x10e4509458381f6) (w 0x279a2c2c83b10d6 0x2c5c2d4c38f070e 0x1a3c252880f0816 0x30443984750caa)))) (q (q (q (w 0x1bac36986e30796 0x2154508831f0a72 0x1b8c42083e9008a 0xf2c1ef80a107b6) (w 0x25ac29c86e510d6 0x174603d858301f6 0x17d605083d91449 0x118432e80a50fd5)) (q (w 0x17d408284051686 0x28f425882f9074e 0x2844372854512da 0xfa4022831f10aa) (w 0x14e437188410796 0x202052c0fb12d6 0xff2230c2e9082a 0x3944b543fd89e6))) (q (q (w 0x55c55844f380f6 0x2bdc1d38a308beb 0xccc32a80e7162e 0x12842fa87b310b6) (w 0x215437785e10f6a 0x11418f86eb0da6 0x1b8c42083cb07d2 0xe2c196896b0a72)) (q (w 0x2282073c0fb020a 0x204c3b283f112ce 0x25321f8c1031002 0x17fe1a18a4d0a96) (w 0x100c18f833307e2 0xfc612a82a10716 0x195434784a50815 0x2154508830f08ea))))))))) (q (q (q (q (q (q (q (q (w 0xf2c1f48045063e 0x1cc2307c6e31082 0x128c22c897505d2 0xfc43d987bd02ae) (w 0xf2c1f480b510aa 0xcb406686e31082 0x4141c5860f0666 0x1ec4b580a509e6)) (q (w 0xfc62e880fb0a72 0xfc457085ff01cd 0xfa418f80b510aa 0x14e437188410796) (w 0x4141c5807b014a 0x3442e880fb09e6 0x1ec2fe807b12d6 0x197415c885e80f7))) (q (q (w 0x1bec121843709b6 0xfb40c484a10682 0x6dc353861b14de 0x1e541e585450962) (w 0x2ec20e841b0f26 0x7fc0b340b58182 0x2c8c0e089dd013a 0x62425080710792)) (q (w 0x136c3d687150a6a 0xe1c15e8503045a 0x244405a8a4d071e 0x21ac1e583df07b6) (w 0x1b4c37188410dca 0x1de43ca85390dd6 0x107420d8793000e 0x2c8a05ac07b01f6)))) (q (q (q (w 0x39e29a8ae509f6 0x41420181930e29 0x1b942c0855f0146 0x107405a84190f2a) (w 0x3ec29c86e30836 0xc2438a40a380f6 0xcb451384a102cf 0x1eb428141938682)) (q (w 0x232c5728385071a 0x21ac1a081930f3a 0x1e5437586d30dca 0x1c3bc841b083a) (w 0x14e4371884100f6 0x2d2c3d6419381f6 0xe343ce850309b6 0xfb4117832f070a))) (q (q (w 0xf2c01183d90326 0x1bac36986e31082 0x1c3bc87950a72 0x2d407d841b0f26) (w 0x4120c9c07b0146 0x2d40518193076e 0x1e5407d841b083a 0x16a445f40a380f6)) (q (w 0x1a3c4078b17094a 0x30443984750caa 0xf7c1ed85830142 0x1bac36986e510d6) (w 0x2154508807b0f2a 0x21041e583e9008a 0x28c4b585390dc6 0x128c0b340a181f6))))) (q (q (q (q (w 0xd0430783330f3a 0x21041e583e9065a 0xe2c06887790dc6 0x2c5c1fe8370816b) (w 0x4162d685f7115a 0x62425082b7054d 0x4141a1879f0a6a 0x334197876b05de)) (q (w 0x179407788730682 0xf7402280230b5e 0xfa40528795016a 0x2843bc87931082) (w 0x1b9443583cb000e 0x28444b5807b01a2 0x14e437188550146 0xe344f340ef81f6))) (q (q (w 0xfd419b8b17070a 0x8c439864b01de 0x29406880b507ba 0x25ac1f480450142) (w 0x1b9443583cb0146 0x1bac36986e31082 0x1ec3ca80fb0a72 0xe442fe407b800e)) (q (w 0x7c4133407b80f6 0x163427f83188143 0x159c47b85b30147 0x186c052c54505b2) (w 0x21ac55340b5883a 0x1ec1e585390dca 0xeb433781e681df 0x59e1068318820b)))) (q (q (q (w 0x1bbc31e80a500f5 0x186c37188550df2 0x151429c86e50962 0xc7407d841b083a) (w 0x9454a419381de 0xb642b3826d03e2 0x8be2728504841b 0x3ec20e841b076d)) (q (w 0x64e0c980ef063a 0xc1c1d682e308d9 0xade291852b054e 0x11ec27d83071515) (w 0x64c45342b98df6 0x20120c9c07b0796 0xf6c05e80c50b5e 0x17b4106430987be))) (q (q (w 0x151437c83d9100a 0x215451e83a70612 0x21ac42083e9008a 0x2c82106c3cb14fe) (w 0x2bcc2a680bd018a 0x854106893d07ba 0x21541f48a3d008a 0x170c43586f91082)) (q (w 0x25ac37786e50dc6 0x15144b6853914fe 0x1ec07d80070796 0xc4c136420d8326) (w 0x72406882b5004a 0x1141ec831d0796 0x1c4c58b41c98efa 0xe2c18e81c88613)))))) (q (q (q (q (q (w 0x83441883cb07d2 0x1b9443586ef0b86 0x14e4371884110aa 0x3ec0c980ef00f6) (w 0x3bc1e588a681df 0x7bc0a5407b80f6 0x2812077c26b04d2 0x9ac1c58025088a)) (q (w 0x215455140fb87be 0x12ac25785390dc6 0x40c406419380f6 0x5e4348846901be) (w 0x182c23a85fb0032 0x12b425581d103a6 0x1edc3d087890f9e 0x3243e141c9915a))) (q (q (w 0x27e04f86910e7a 0xd1c4018ae51019 0x5241f689fb0682 0x7242f7800101aa) (w 0x1edc3c481cd0c16 0xbbc393809f1082 0x20ec32e88550b1a 0xf2c29c86e50dc6)) (q (w 0x1e2425684ab095e 0x64c3db8ae1000e 0x203204fc07b0f42 0x12ac0b4818908d2) (w 0x22b45638193895a 0x1c3c485390dc6 0x95404f881f0a66 0x1ec3d087b715c2)))) (q (q (q (w 0x108432686628393 0xdb425485030776 0x27c255836f06d2 0x1ec29f86eb0da6) (w 0x156a04fc1c906be 0x3b400f82510d1e 0x14d440641c98f9e 0x3341f382a708ce)) (q (w 0x207c2c682ef0392 0x1bbc2f084ab156a 0x64c12288551082 0xf7c45386e3115a) (w 0x24cc40d80c310d6 0xf2c32e82470f6e 0x1be40038789095a 0x12bc04f85390dca))) (q (q (w 0x207a0e4c07b0952 0x25ac2c580cd1582 0x91c3db81930392 0x19744568855048a) (w 0xf2c29c86e50dc6 0x1e2425684ab095e 0x1e04f800700f6 0x1ee07080df0fb1)) (q (w 0x53c43e83ad1055 0x1ec4c8890904fe 0x13ec23d409f8f86 0x11741cc80388327) (w 0x20ac48481168393 0x1d0c4844117930e 0x104c08b887d121a 0x1ec21484250de2))))) (q (q (q (q (w 0x9543b787c3013e 0x2424218409f800e 0x1ec14e8307075a 0x31c06487d9030e) (w 0x27e003876f013e 0x1e9404f80070e81 0xed408f409f800e 0x2614054829c822f)) (q (w 0xa40df81c30436 0x55c46781990946 0x201c15d88c70302 0x245a014c76f1046) (w 0xaa43d2415382a6 0x38a04fc007013e 0x93458c41878092 0x82c11a84810cba))) (q (q (w 0x13740dc87091312 0x204421c81b5169e 0x151400383cb0942 0x88408f41bf85ee) (w 0x255c0e241cd8446 0x24020e2c199045a 0x2cdc2038279016e 0x136c27288111632)) (q (w 0x6e416782d305b6 0x12ec0e284770106 0xbdc2a287ab0796 0x6e600387bb06ee) (w 0x2bc13c81cd1211 0x15407182590152 0xddc20c81bf0372 0x1eac00387bb0ede)))) (q (q (q (w 0x2be04f80070e82 0x11da0e6c40f0de1 0x4820e2c2cf038a 0x24240e282230442) (w 0x7741ef41c58ede 0xd1c32e8873049e 0x74643583cb0872 0x20440c588870fb1)) (q (w 0x1aac32d83ed03a2 0x18b43188481036e 0x20b40dc8169051a 0x106c20e81bf038a) (w 0xf2c06b83770832 0x1eec17b85450f56 0x1d04057809f000e 0xf1c37840af800e))) (q (q (w 0x190430841b98782 0x93c3e485b50cd6 0x17142a48a13004a 0x10e41a38a730896) (w 0xd041d281b11022 0x15ac3698a751062 0x1bf437f884110da 0x1dbc1e586bb0dee)) (q (w 0x2b7a0d8c4bb000e 0x18c424086ab12b2 0x25ea0dfc3cb0c5a 0x119456f84810d62) (w 0x2b7a0e2c4bb074a 0x19fc24086b91456 0xa2c0e28a750cf6 0x2c920dfc3cb037e))))))) (q (q (q (q (q (q (w 0x3b402e87230472 0x11342b6813707b2 0x20ec37c828b0896 0x1a0c33d86330bc2) (w 0x252c40881bf1062 0x14442a1850d0a8e 0xb9410484bb0362 0x1dbc167890905be)) (q (w 0x71600388250856 0x7460f388f11361 0x1540de823b0e45 0x9fc05480e3130a) (w 0x74e0038199029e 0x12844a584f1145d 0xe9421041dd8a62 0x210437f8a7513e2))) (q (q (w 0x772106c6a90d5e 0x940a441dd830a 0x86e21c8a730896 0x86c354820d14b1) (w 0x1a742f481dd1022 0xb4c16d86130ba6 0x7440f082090362 0x20b40cc83cb03a6)) (q (w 0x1eac3dd80cd038a 0x27c3b7842b0976 0x6c600380af104a 0x2a410f89850379) (w 0x4dc19a827f0b46 0x20ec145844d02d2 0x20c4341867b0c66 0xc340ee8811037e)))) (q (q (q (w 0x14342a381d303a2 0x12ec0d885110a86 0x33421581c5105a 0x27c3dd87ab0332) (w 0x1c3b780af104a 0x6fe369867e8363 0xe841d5839714e9 0x26020e9cadf074a)) (q (w 0x1c8c106c3c90476 0x1c0a7827f018e 0x3cc04687d88437 0x744186811d0242) (w 0x10ac0e2882d0436 0x1c06b88250ede 0x27c3dd87ab0362 0x29d2057c007015e))) (q (q (w 0x2bc3a041b190ca 0x167c4dc40af800e 0x26040428239012e 0x20406387d9041a) (w 0x20b439189570792 0x10fc3b7819905d2 0x1bc2040c0071046 0xcbc52641c58852)) (q (w 0x1d0420a80808437 0x20605780071046 0xd741ab84d908b9 0xddc20c84350786) (w 0x2be2af88250b4e 0x87c09081870379 0x252c2d183b5044a 0x1e5c13d85210a4e))))) (q (q (q (q (w 0x1f620c3c30d02ae 0x31c06480ff0d92 0x2424186842b030e 0xb9405780ff8ede) (w 0x199a0c3c7bb02ae 0x18c443585df0d56 0x117c0bd41bd8c5a 0x18341ce85f909f2)) (q (w 0x8860e881e9110a 0x23410f86750241 0x209421585a30442 0xbdc17882f502d2) (w 0x6f4144828b05de 0x91429387d90076 0x9dc41680b7018e 0x1d040c3827f066a))) (q (q (w 0x6642018407080a 0x55c3b787bb0f56 0x9ea046c007100e 0x26540838703128a) (w 0xb3c41280af05ee 0x55c07f874105ca 0x2b7a07fc7bb0e82 0x15b453b85470982)) (q (w 0xbdc18a83130ad2 0x228c14486d30e02 0x19e41ee81bd0ce6 0x9fc13b80b7048a) (w 0x1eac1e5808d01fe 0x1c40381570f76 0x27c00387bb01ae 0x1944f0408d8102)))) (q (q (q (w 0xbdc0de828881ff 0x21ec05b8245104a 0x1054174827f04ee 0x61e17b8420820f) (w 0x1eec3d581070e81 0x1c411880702ae 0x88626781e6820f 0x41a128c91703cd)) (q (w 0x1eec040808d01ae 0x942040c09f000e 0x8644638ad912ea 0x1d02046c1c3038e) (w 0x261431a410785d2 0x96401a832503ce 0x25d413b8459122e 0x1dbc0cc8ad904fe))) (q (q (w 0x7420e3c4a302ae 0xe4c26c42519212 0x23219ac45908ae 0x90a046c157114a) (w 0x14543834357843e 0x11c58b435d8cee 0x21041468a7506bf 0x35c35986a90c66)) (q (w 0xdb6316828886d3 0x11341ec85151342 0x2ec060836908a6 0x29d21b7c0d70796) (w 0x177c35580ed0452 0x2d64341422981ae 0x29e07880a6870b 0x3c61a38177051d)))))) (q (q (q (q (q (w 0x215414485110b19 0x1a431a41778c66 0x8a431889ba851f 0x74c0d74391861e) (w 0xf2c203840507b2 0x3fa0d7c4bb01ae 0x19ec3e440ff8476 0xe66079811e872f)) (q (w 0xe9e197838f14d9 0xfc6270817508d1 0x151c1fac4c116b9 0x521fec56d0ad2) (w 0xf6a218c40f0826 0x143443044538d02 0x12ec1ed84531146 0x1c04087a488db))) (q (q (w 0xf7c00e891c8103 0x21cc1c88333113a 0x101c40283710b96 0xf2c06b80f10872) (w 0x21542a48b4c88eb 0x114c33684c9098e 0x114e2a2843907b6 0xdc42e688730721)) (q (w 0x11d4229832f0666 0x3c43ee841b083a 0x3c61e582f701ae 0x2c3c10984c71631) (w 0xa342c6856513de 0x228c31988550e02 0x151417b86770cda 0x10d41e487228427)))) (q (q (q (w 0x1c2af85a708a7 0x149c5048b0888eb 0x4dc506448184fa 0x2ec060848106d2) (w 0xe0c20183cb016e 0xf7c1ae83a686d3 0xf2c3a08a4d06d2 0x1c411880701ae)) (q (w 0xe3c1c3897a86bb 0xd7452684dd0b0a 0x11d441181070436 0x16043d583cb0806) (w 0x1f7420d841d0832 0x27c3dd80d705ee 0x5221aec007100e 0xdc431e85f30fc2))) (q (q (w 0x292c197870306de 0x12ec23688f907ba 0xf2c2a280f10426 0xbdc3ee841b083a) (w 0x2bec5a140f181ae 0xa2453a8515008e 0x18cc42086af051a 0xf6c33b866d0ce6)) (q (w 0x1202109c0d70796 0x3cc3ec815500fa 0x21cc088810d0076 0x3b21b4c415016e) (w 0x1784420836f903a 0xe4433b866d0c62 0x17341b483dd0452 0xf2c197833306e2))))) (q (q (q (q (w 0x8a640380d70332 0x19dc33684dd02ed 0x41c11483db0426 0xd743a080f11046) (w 0xbdc3ee841d0836 0x66406b87ab0796 0x1c403809f0f76 0x84e07b86f081e3)) (q (w 0xf7c33681d315d9 0x20c428a8a9a8453 0x35c1e581d3035e 0x6be20284070976) (w 0x171a114c3cb0451 0x3b414689bb007e 0x2bb434185db0c66 0x74c1aec0d71062))) (q (q (w 0xf2c0d782290666 0x6be20284070976 0x142c28283a313ed 0x20c433f86d3062a) (w 0x101c20281af03a6 0x6be25d80d70796 0x1f84146895f14e9 0x1bdc31e86331082)) (q (w 0x74c1b589f10e06 0x212447c422981ae 0x2bb434186f70c66 0x8a21c8c0d71062) (w 0x8a625d83cb0176 0x8a44828a391205 0xcbc25d80d70722 0x8a61e5846d0666)))) (q (q (q (w 0x7a428a8a410c19 0x11c48481d10516 0x6644088b1703ba 0xeec42c43918ede) (w 0x16d43358611046a 0x29d41c8873f0f92 0x18cc42088ad0ad6 0x27c438186f70dfa)) (q (w 0x35c0e9836b07f6 0xccc19784bb0e82 0xbd417883cb08da 0x1eac0d782290856) (w 0x209404f87bb0332 0xe8c2824391800e 0xc4444283a38a16 0x23e42b6854705b6))) (q (q (w 0x19ec33f86f90da6 0x2ec48043a78976 0x20c40e9839107f6 0x8a417882f5074e) (w 0x12ec0d7846d065e 0x66406b87ab0796 0x6be04f80070f76 0x15442d288b10e81)) (q (w 0x20940d788230453 0x3c6003880701e2 0xb9413e8b390395 0x6be3a08581015e) (w 0x14a419c890b0de1 0x12e41ce845708ba 0x72e41281d315be 0xf2c05b84a3035e)))))))) (q (q (q (w 0x100c003874102ae 0x20420e9c405080e 0x5d416283af0486 0x7a430987d9086a) (w 0xdc406380c903ae 0x10740d785a7015e 0x1d042af87ab0b02 0x101420384030f76)) (q (w 0x128c0e581690832 0x6f41468289049a 0x35c3d583cb03a6 0x1eec3a08157087e) (w 0x10142038403000e 0xbdc25181ca82eb 0x55c3d583cb02ea 0x100c00387bb0e82))) (q (w 0x7020bac405080e 0x66418c822d12ae 0x3b400f83de835f 0xb3c13e80b706ba) (w 0xa240b48245035e 0x18f40cc83cb051a 0x21ac34185e10c66 0x72e06b88310cf6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1040433780048076967),(3,66527433515093),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,6752319077325906935860),(13,10920940892388331790341),(19,936845489248256133),(20,55617340025848369341464676),(22,8154397711225463095432),(24,108313439240333),(27,71335183677961894102401192),(38,9076843046387410083975),(44,1387164214124453908),(45,7305658333200229924999),(61,100615448461432),(64,55616823179208596810014772),(65,38388006954236044078727216),(70,76473118411300978417803400),(73,113260906021007),(74,42041297915283468415186856136252915845),(79,6752269496495165317172),(80,11363685274753373192237),(81,115464222261428490498195516),(82,1000371018179327176932072439861),(83,8782981583767186716637715365003283),(87,5152299082362783489273532739412023),(90,4259959615288764853431135058626859250496323637),(108,1396163717401862163),(115,9371986446864738533545),(119,762659319474213650280250245124),(120,564555368042947902978929631284),(124,9224371956933029240979),(125,3791545928077335452654124609426299489769111558),(127,779215654804922503),(129,8523224525002711048342),(130,67102135280663800927461526),(131,139100905971832),(139,1076486769678467226),(146,28317776298909169624835092882556359134184931999748),(147,8781695141208258961583),(148,9076843046387410321543),(149,25233924137),(150,1040432681274720431),(164,10773132750418941878276),(165,10773348923201055662084),(166,10773348927599370608644),(168,8560068465856640852101),(169,9335097462319832473769),(177,76473302878739515617616004),(178,1026915284316102788),(179,115464222261428487344062511),(186,311728891708018339145633548412871871488085),(187,130881457555906122228359190),(188,10846928735012546469894),(189,10847144907794660253702),(190,10847144912192706764806),(191,10847144912193109417990),(195,12913148743044544585783),(201,628947897455209185316324098214),(202,1035923583082487942),(203,945894393560854487196821405758),(205,792375319181330021054232731685),(208,1153061709319823535),(211,272378244514577812723161440294),(214,1711437685778645052),(215,792351749075928209047551459388),(216,257522661627167870579594682406),(217,2028411816040115190003808122060806),(218,13245334270802591015013),(219,8458775002182810373307018299220034),(220,119860794368120),(221,14647034586384019038212),(222,770030744659466993303550083092),(223,3023191),(226,122610177900664),(227,76473007546188951438303352),(228,623991905946860888497117528197),(229,315812113714168831436896958893306015105079),(230,995408781038035064),(231,9335079421529151479956),(232,77075957791451526288654493),(234,38085074311363111413989420),(238,1148544913472086185),(241,13909408048608015351885),(242,262474118076930293647676858374),(243,102266259734690),(246,89464532510089730620424200),(249,1652879341253935148),(250,1026918033095172228),(251,572025880273805374),(252,1914090322020597840),(254,9445872506202152607909),(259,71333560125763489279221905),(262,6383334644161992335480),(263,76472675441738631538253972),(265,927853683961716856),(267,130870278536229392593764366),(269,2515281264669944078225535354314818),(272,9335119980315284979874),(276,140204712566904),(279,13577375654783513657391),(281,10920940921525658525704),(287,269902968825080357342314709038),(288,11879645328),(289,1071984270166769830),(296,9408654724793481052317),(297,1720444884831682607),(314,115465033918161135642271766),(321,124826092322162295106363431),(322,9076653869361651949734),(323,124833028297934009629335590),(327,8560118008751278293127),(331,96767560523909),(333,9335097462319832539309),(334,855785096552431766),(336,945862056898437423727169757278),(338,828761848849604741),(344,208915598762037),(346,6896266878942124250284575321800708),(347,42041825401551738299404656300812058772),(348,42207978913407579309047578626400501910),(349,1031427681043259561),(350,911161349525626106050886778928),(352,1135011022027194523),(356,1108009767241474203),(357,12950091770787864870978),(369,1139514621251829917),(374,1148553160883421371),(383,846777347407683748),(385,1148522920622260386),(388,7464194160628135123715220610007044),(391,1842008532686258180),(397,311998672742916423160309596226),(401,4259864303160831471737884200833946170532347908),(402,887298196832829572),(403,896305396087570564),(404,14631461010),(405,124804368744580),(408,12544168821175965876229),(410,9298203974172413362340),(411,1459221259950268420),(415,125358017388676),(420,1468220762757849094),(421,1468229558850871302),(425,126457663250566),(427,8560329690578685386918),(431,30830486412040402689474564),(432,17613609726801645310645872814238875652),(436,556743993742876933988042644489991407288341),(438,1873531533537984534),(439,846844688952788766475017158663),(440,15053020595190753755202),(441,923326993851793540),(443,572025878461734967),(444,932334193106534532),(446,986377388634980484),(447,465562776425904932536256855243066729365524),(448,1657384043480219689),(450,188567720722440),(458,77078245480481431733387414),(459,1030089729150913121985339998212),(460,999903581418184846),(463,56494218272293881969218881507607855110),(465,1657384043480211504),(470,105015642783906),(471,139654017458350),(474,16040902799),(475,37480611536681379444596802),(487,262468981064678267941168398340),(490,810717210481180724),(491,139654017433774),(496,309521885785468468857410125844),(504,13208337187768711438383),(506,309517956961044677848063229998),(508,1531276106215890964),(510,7707625166437384878182974802575406),(536,121509860581523),(537,38387896242240905932324934),(541,824258248953725061),(544,68915560944111235617488996),(553,140752388325496),(560,9334881263145614286996),(567,124826092322162294972129317),(568,1148557009710989502),(571,4612235513111425548336),(574,28319449065801211758492483073835247170543532785668),(576,5132014196880233947826933437014164),(594,68628007662391953244709155911043006470),(595,1040457421158785193),(600,15385147574503235821645),(601,2150158270771006118231929480331268),(602,208915598770235),(603,103374594950219899986845703),(613,13429788191944442740780),(618,138554371768492),(619,76471605571119701638324386),(620,138554371571884),(630,13503584176538181550126),(635,139654017630382),(637,139654017376430),(652,1945622115810689074),(667,8052849504588767952977013351006214),(676,15237573608719084118071),(679,1107989974287311011),(684,1400667318371532822),(686,1144052860663316666),(688,1022576255403432186992226877477),(689,202317321011241),(700,4686036001304657494064),(713,7748766872050519959116362566647870),(716,1842020080779714564),(717,911161349525626106050886778941),(720,8523251547150365327510),(725,2810165),(726,1769950938648330244),(727,1787965337157812228),(728,4612100396326377136148),(729,1819524075560099884),(730,1823994134176776196),(731,3318039),(732,7748447747163028619411),(733,1720444885033345118),(734,9224412492627606724791),(735,2793769),(736,144296839210555928168030771995941166981159),(737,3547445),(738,1860053722890649650),(739,2435150371610964312068),(743,126033542186047456325828627),(745,1751958533056086060),(746,1769972931565568044),(747,25994340335139282386731012),(748,7748766889280406320438367570681950),(751,3514649),(752,3547417),(753,3219739),(755,76472675441733133644497041),(757,3219749),(758,3252517),(760,30225949706237499448532996),(762,8560329707622390735017),(764,3252519),(770,3481897),(771,3547433),(772,115465033918152339079438415),(774,1783483730447679532),(776,1819512527466643500),(777,1842030525603495980),(778,74357498236005667501957255),(779,14499618272979467206722),(780,14794766178158820032578),(781,14942340130748496445506),(782,218259904036963),(784,3416373),(785,68725651447861),(788,115154169283443240294711316),(789,3383607),(793,3547447),(795,12416630825),(798,3547457),(799,3187015),(801,1396207697866973206),(802,30225949706249592599814150),(803,4575242941376036904964),(804,3318085),(808,3252551),(809,3318087),(811,114859316620739711664037924),(812,222108194734179),(813,14610298737421724516418),(814,1878068121400131634),(815,38387896219722907459764274),(816,680110070025592902),(819,56831393532348857358355310152226357268),(820,3318097),(823,999903583431532694),(824,1387164214124494893),(828,3468402264857574031380),(830,3449175),(834,3318109),(835,17614319690375003757757909580850020358),(836,14315123785353289572356),(837,1148557008704356527),(838,3318111),(840,80273342496875),(844,756685010740740136),(845,563016479982395452),(847,80273342496852),(849,936844939492425864),(850,80273342496854),(853,3514711),(854,1616862093402497118),(855,3481957),(858,1387177408666705956),(860,3481959),(861,1711436586065633340),(862,13208422760010325221414),(864,307042076661112988414421516332),(866,13540387581146570522690),(867,999903581216825479),(869,846840451219166216171825692679),(872,933438829365512826028432883732),(873,3481969),(874,828762948495548566),(876,13577348634285194215472),(877,881506399244266231986032812052),(879,51177427936563469212387987540404125700),(880,51177427936563469212387987541813526534),(883,227056332455986),(884,68915560935102388437680265),(886,5172633493307947764697516477849750),(888,119860593524856),(889,68726255165481),(890,8560329705973257527462),(892,3416445),(893,8560329705973257527465),(898,1724939137671037008),(902,107598235323386772274356229),(905,1657384043480211527),(907,9372081018611105710134),(912,115465624213968196417077286),(914,435612606965043339685143058709363996901382),(915,855785096552456327),(916,70124745022643199228035236),(917,1148519072331612183),(919,619027450555899340452879679642),(927,108211478896886720403791879),(931,15906668685),(933,13208413748962578186278),(935,544968543817842724),(937,30226355566147163803279364),(939,76472675441738631538253933),(941,936844941103079560),(943,1387137825308483604),(945,9224227824150620070045),(947,13208413748962577801223),(950,15053034108739421585474),(952,1612358492500041798),(953,4464580473187864035348),(954,544994935452770340),(959,13208337187768711503919),(962,1720444882952634415),(965,1711436585125765173),(977,562214267069036816479660004715971211501590),(981,1491011),(988,7748456756011550802067),(995,1026919679208005684),(996,1012738319093439253098075930628),(997,1144039658134380649),(998,1026920778719633462),(1000,945862663279975253389777682526),(1001,1135032458745421929),(1002,125352446599252),(1004,80273342496888),(1006,38386863152510234679238678),(1007,1824013929413140486),(1008,175930249560109),(1020,17614319630945720442027993338986151940),(1026,119688268305299409180672066),(1036,1261055727171174407),(1038,12618969110134265028615),(1044,1035927977974374454),(1045,9076653869361651949718),(1046,6936804533563372576901),(1047,1720444885033271358),(1048,1540282755446382614),(1049,14021056788617746849869),(1050,1720444882952806462),(1051,936862533826240647),(1052,8523332619641111781512),(1053,3416421),(1054,1387155418501308469),(1055,1387155418501275701),(1056,3383639),(1057,131401304367238),(1058,1071984270166614182),(1059,1720444884832018494),(1061,1860056471401062422),(1062,1010197459362780703868869771330),(1063,918843738142515350),(1064,1540282755446104086),(1065,1396149973036736534),(1066,3383679),(1067,846776246285262988),(1070,25703686248),(1071,572025880273862718),(1073,9408979009255553384605),(1075,1148519072331514006),(1076,1148519072331612310),(1077,3416405),(1079,37783433336941040001228877),(1080,1153061709319864508),(1081,1842018981268070406),(1083,1720444884831944759),(1084,3137857),(1085,140204712886460),(1086,1112492474403037332),(1088,1387155418165714980),(1089,1026913082138239016),(1090,262470492037476332793191841836),(1091,846777897163399315),(1092,11400574283493642354724),(1093,2531449),(1094,544965795038658580),(1095,9408695262688423854230),(1096,89464347812967061796225029),(1097,9445872513898734067869),(1098,25692699239116721896177684),(1099,1535756613347213332),(1100,25692699239113973116993556),(1101,3121529),(1102,257522057164249056065618214932),(1103,9334881264245931221140),(1104,7010591510958125162646),(1105,3514709),(1108,544982289659494420),(1109,544983389372448788),(1110,3383655),(1111,15384967400829514850324),(1112,1153060609606459549),(1113,563017031751532604),(1114,1396185707164614694),(1115,1531305793096949828),(1116,1387154318989631508),(1117,4464580486932766097461),(1118,9445881522749001547998),(1119,3813571725788028250200155760373684982306095108),(1120,421967749342159458715783104809592705564676),(1121,9298203974172413624516),(1122,1711436585125773371),(1123,1139514621721690274),(1124,1387141674270367780),(1125,262473514794756239832709087236),(1126,940942028867007175288410308644),(1127,1031424932129874068),(1128,9335097462319832735940),(1130,886458763938104537795170590758),(1131,1396149973036736550),(1132,7674768858908179153032),(1133,71334740861516985945653381),(1134,124825649627337670324174870),(1136,89464348029142593159110694),(1137,1333121018595975206),(1138,210015244632123),(1139,9334881264245931221125),(1140,1711437685778645084),(1141,1396185707164639270),(1142,1387177410411552821),(1143,1387177408264028180),(1144,1148555905367113890),(1145,1544764912113598486),(1146,208915598884909),(1147,1711436586065240109),(1148,1711436586065633372),(1149,3121493),(1151,8449437548707872874653),(1155,114861087508177387602452557),(1156,851279847053607069),(1158,828761849185280148),(1159,1387155418031472676),(1161,846776246755033139),(1162,9224227824150620029085),(1163,9335097462319832473764),(1164,1720444882952634419),(1167,26297162157928486757777430),(1168,1148555359906676919),(1169,563016480653590596),(1170,1044961022799618212),(1171,77380661402821424854696098),(1173,945879281988109298831693619220),(1174,1396146124611698710),(1175,1396161517908705302),(1176,140752388325521),(1177,1711436586065690677),(1178,7674638263315883761806),(1179,3689691126247949647876),(1180,1720444885033271351),(1181,1387176309222187028),(1182,4686036011203080978492),(1183,1715922041267961924),(1184,13909313432329279291428),(1185,1000371008844328908165869068332),(1188,1148539964663128218),(1189,1148555359436914863),(1190,1720444884832018526),(1191,38387453524886736060530736),(1193,8117414164280441471121),(1195,9194897448),(1197,272378244514514778272773226518),(1198,9076694401758298259591),(1200,846777897163571333),(1201,8043699247228908609669),(1202,3088727),(1204,33249445004553216239992870),(1206,4686036011203080994878),(1207,846777897163235461),(1209,126452360929364),(1210,1022420481855627428),(1211,7707890122784098289403625519161436),(1212,74355727132375417770549383),(1215,999903582626168977),(1216,7674638254519052542072),(1217,8449437547608159715461),(1218,657600871001948200),(1219,9076626847213997645974),(1220,13208364209916567396390),(1221,8523251547150365401238),(1222,13577375654783514107952),(1223,9408965512753543889007),(1224,999900284628361366),(1225,8744783632612264747156),(1226,1711437685778513980),(1227,1071978770998018193),(1228,1720444885033402430),(1229,1130533264211607716),(1230,77380587633858430155210914),(1231,564567155771016743521914953876),(1233,9445881522749001416894),(1234,10921224683490514436137),(1235,421967749342159459622661963987299036446724),(1236,123314455468337336381194306),(1237,6678428501746964791380),(1238,1139540462862303411),(1239,887275652884635668),(1242,202317321011248),(1243,14631444615),(1245,170428463505427),(1246,4464580466589988864008),(1247,4464580466589988847624),(1248,1531305792627163204),(1249,15301681193),(1250,103374594950228149008785430),(1251,2150170653798250262905154383044652),(1252,1153060607593251003),(1253,119860794368133),(1254,108202698242201285109932073),(1255,108202698242202934377373737),(1256,1612358492567167043),(1258,111225012782220763120140325),(1260,631424986976139917556459077794),(1262,936845490053587077),(1263,10773389486384832880644),(1265,11363649242107861958661),(1268,208924121587772),(1269,1711437685778587708),(1270,208915598762076),(1274,846776247023599764),(1276,14905446627756328017964),(1278,97318457409577),(1279,126035128849273411609469005),(1280,13208337187768711176199),(1283,1148557009711120606),(1285,13134568226422474448964),(1286,13134550210374026240036),(1288,210015244501051),(1290,1860038328989442086),(1291,108312969494662),(1292,1026940575633997924),(1293,10920940921525859852293),(1294,93693780387184392930508809),(1296,1720444884026376251),(1297,224308828561485),(1300,119860593524822),(1302,13208332683068297371689),(1307,564557484106178380711255556244),(1309,192422991355981),(1310,1720444885033402462),(1311,792713258406576263),(1313,1468220762757849127),(1314,1396172513025081391),(1315,13208337187768711651407),(1316,2793593),(1318,37480611536681379444654146),(1319,1720444883556876350),(1321,13909236889828251312135),(1322,188022327394323),(1326,101167217795220),(1327,1148522920823586978),(1328,14130701413602044952614),(1329,609136019573626447386241253544),(1331,272378244514564324466885181462),(1332,126036604683378749644513372),(1333,1035925232349929606),(1334,267426484283635822124312592404),(1336,8449437547608159789189),(1337,1603340847884836900),(1338,1540278906820018231),(1339,1657381843852976176),(1340,66526292500535),(1342,34896786078917436165541591087193280535101471506436),(1343,66526158282805),(1344,1261055728110698504),(1345,1819512527668027438),(1346,1387141674270367764),(1347,544986138151632964),(1348,188022327369783),(1350,3375225),(1351,544983389372465174),(1352,59243416400319521383055493),(1353,1148545463832297679),(1355,1135006070466060309),(1356,140754603065534),(1357,1544768760739938326),(1358,267426484283635801780595769380),(1359,36875853429412795251048468),(1360,8449455562006669271173),(1361,1720444884832075831),(1362,1396185707164639254),(1364,186922681524277),(1365,15385134050509878386741),(1366,671102870770851908),(1367,9408979012556504359090),(1369,1441221703773904944),(1370,17114833079),(1371,1396185709312139317),(1372,1657385142991847465),(1374,175926021685289),(1376,1148518522240155798),(1377,12617964804666367746055),(1378,9408875406123427233942),(1381,1319612968828518444),(1382,1139548160517439581),(1383,991299),(1384,1044943978355630216),(1385,119860593524820),(1386,1387176309222187044),(1387,139654017433777),(1389,8523251547150365376678),(1390,9408911461862038323398),(1391,38085074455495893286748226),(1393,7261830578286269596025549368918022),(1394,1040457421293019305),(1395,15089819494550180372486),(1396,140204712812734),(1403,1468229559052197894),(1405,13134550210374361784388),(1406,1837536823929946188),(1407,8154032906459895627836),(1408,3791296842547965798877896812522907600360095748),(1409,1396163716931960851),(1410,1040457421158686884),(1412,1139548160517439645),(1416,1711436585126027349),(1417,1720444884026613847),(1418,115457101791187840623108118),(1419,30830486412040401280090116),(1420,2576128491667288936085707345477676),(1421,209461126332464),(1423,252559716987521837668862312452),(1429,262460819745340580137078677510),(1430,14093884489945752133694),(1432,13208364209916566986790),(1433,113945317250806005604073494),(1434,1153060608667254963),(1436,1067474069576982676),(1437,32039965719555534293139522),(1438,51177306242105847302383458256748167174),(1439,8707908163811694452869),(1441,262474119257666047147430658054),(1442,1396163717401862197),(1444,89464347858003058472853540),(1445,1071983720276615337),(1447,1720444885033345086),(1449,1261054628464869384),(1455,89464348038150891925479432),(1456,93696436993080272397582358),(1459,1071984270166507591),(1463,12617996332616565317651),(1465,815249400095998013),(1466,7342533809698187034756),(1472,1697904892972613687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2747164 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6c484895303a1 0x66439189570792 0x142a0e9c0b70ede 0x204421b84b9148e) (w 0x232c2fa845908ba 0xf7c18a801f065a 0x128c0e581d301da 0x178443586b90da6)) (q (w 0x1a0c33d867f104a 0x10140ba883106ee 0x1eac1e58403080e 0x1d040ab843f01ae) (w 0x6ba0bac0070f76 0xa240b4824516e6 0x74e31e8633051a 0xb161ed832d12ed))) (q (q (w 0x55c0e986770e06 0x74405741d38946 0x2141068239005a 0x5a439181c10792) (w 0x6f44c287d9051a 0x2dc13880c70192 0x1dbc0cc83cb03a6 0x1d040ab843f01ae)) (q (w 0x964106402d8946 0x1d6c48481d104fa 0x66439189570792 0x2094057c0b70ede) (w 0x1c0453b83fc83a3 0x228c18983150da6 0xf2c0e883dd0ce6 0x2bc33c41d1800e)))) (q (q (q (w 0xbc417a882503a2 0x1eac0ba802d05ee 0x1eec3a0815701ae 0x8e4018402d800e) (w 0x26140c181c10222 0x11640f3833d0fb2 0x14ac12b8259122e 0x1d04174841504fa)) (q (w 0x55c3b78199016e 0x166c0d740318946 0x19cc0b4863d0da6 0x6f41ef828d0cee) (w 0xe2c06b80070796 0x21ec412841d149a 0x208c0ab843f05d2 0xfcc20184a3000e))) (q (q (w 0x1c41180310e82 0x136c5b38810815f 0x21542c6884714ea 0x19b40b485111082) (w 0x6f41ee828d0512 0x21ec41280d70796 0x5d621f82e9082a 0xc40e580af0e82)) (q (w 0x1c251882302ae 0xbdc1148824815f 0x2be0038823015e 0x2ba0c1c4f50b45) (w 0x1eac3dd80f1005a 0xb60038081013e 0xb601680070f49 0x164a040c34712b5))))) (q (q (q (q (w 0x19fc35586b90e1e 0xd0c20e84e907d2 0x13bc2988a06813f 0x3c620981cc815f) (w 0x19741ef8263089d 0x22620d7c86b1076 0x1f243b641cb828e 0x1584418824b083a)) (q (w 0x29b433d866d028e 0xf2c0d783df113a 0x6be06184390a8a 0x1be413684491265) (w 0xb64341867b0b86 0x10740208b42839b 0x19ec076883107da 0x59a0e8c3cb0bba))) (q (q (w 0x51c36f816785f2 0x19dc2e1826d00b2 0xf7c457863b0e12 0x1c4c18d862283a7) (w 0x210436983ed1062 0xf2c35d86f70dfe 0x1c3eb82d90976 0x1c4c18d420d805a)) (q (w 0x210436983ed1062 0x98e134861f0c4a 0x83428880c30c46 0xb425d82d90fae) (w 0x1caa106c0070796 0x35c13487bb048a 0xb6438185c30186 0xc2c21586ec84e3)))) (q (q (q (w 0x150c06b87bb0a66 0x83406682711266 0x160400384bb005a 0x2f40628308841b) (w 0x9a41f68439008e 0x21042e286d30516 0x1bdc37f86330b86 0x12ec1e586bb0e06)) (q (w 0x1c4c56f40bd848e 0x210436983ed1062 0x9c61e586f70dfe 0x9c4499851104c5) (w 0x101c06182d90796 0x98e0168623080a 0x8c41b884e70a09 0x51c0a286df0b32))) (q (q (w 0x1bfc31485c30da6 0x1832138c0d50e06 0x14142d782350462 0x189426d83330da6) (w 0x143413485a314da 0x24cc46285110a86 0x354185842b04e2 0x101c202826301a2)) (q (w 0xaac06186230a66 0x1c3eb825f0796 0x160425d802d05b2 0x208c40385a7041a) (w 0x8c4117420d800e 0x22141a283e8845f 0x92411786df1632 0x6bc0e8430984d2)))))) (q (q (q (q (q (w 0xf2c2a283e1115e 0x1f2442641af880a 0xc6e1e581d11062 0x62437d812d0325) (w 0xd7626d8242868b 0xf7c44e846f0cd9 0x10741a18a668723 0xc6e420831a874f)) (q (w 0x1c4444285c31079 0x2d3c04f81e90462 0xf2c17783ad0af2 0x188c202840705b2) (w 0xf862c085a6813f 0x128c0ac833d08b9 0x12e41fec07b07f7 0x33400387d704c6))) (q (q (w 0x4419c836284c7 0x1f644c28053011e 0xd4c0ee810480a7 0xd8c42783b309a2) (w 0x24037833d07f6 0x128c3b7819900a6 0x47407980f70242 0x1bc2029c42b0616)) (q (w 0x3dc02983bd0786 0x98c185842b023a 0x8343a085a70b02 0x2b9a029c0071046) (w 0x186c13486590e7e 0x197425886b90d56 0x107420d8621036e 0x1f74316862f0c62)))) (q (q (q (w 0xf2c2a282f70512 0x199a047c24705b2 0x189c42085df1146 0x30c41f81b78c3e) (w 0x1eec06b82d90fae 0xb4003882300a6 0x24ca029c20d087e 0xcb425c83df11f6)) (q (w 0x3b20eec45908ae 0x9400e88af0bba 0x1c0c05a85ba841b 0x18842e188550c76) (w 0x9445740b58c3e 0x201435b85af04c7 0xd4e1f3841d08ce 0x11621d9c2f91655))) (q (q (w 0xe941af446d8a3a 0xf2c1f688310516 0x99c221856686bf 0x110e31086f90cba) (w 0xa2a237c95d064d 0x2f40db447582d2 0x221205ec0c3107e 0xf7a263c407080a)) (q (w 0x110c3164445888a 0xb641e5808f0512 0x23e17b82470a8a 0xc22221c3050cdd) (w 0x7342e186d3028a 0x6bc38186ff0c52 0xb641e584bb0d76 0x101420385450186))))) (q (q (q (q (w 0x1be418d41af8c46 0x12e412589330dee 0x201c0db83fb04d2 0x1eec03d8019035e) (w 0xb643eb80cd011e 0x101420385450186 0x23e003802d0c46 0x9c4314820d035d)) (q (w 0x30c16c84bb0d76 0x188c20284070a8a 0x73628e81dc835f 0x39c138c307054d) (w 0x2042d743098312 0xe9c153880502d2 0xc2440884dd013e 0x91428a824b039a))) (q (q (w 0x9b41348137041a 0xb643b787d7036e 0xb431185450186 0x1c40383cb104a) (w 0x7740ac87d88103 0x10f4184835104ba 0x20942a2853515ca 0x29844a641dd8946)) (q (w 0x734153835302d2 0x9a409b82450a2a 0x137404f80b504da 0x34406a81dd1022) (w 0xb643b787d70102 0x101c1e585450186 0xb44128623080a 0x20600388070946)))) (q (q (q (w 0x2043dd80d70179 0x20942a2808f035e 0xb416c80070fae 0x23e18587ba8103) (w 0x188c201842b08a5 0x1c41180530102 0x13ec37d4053805a 0x27e1a0835c8103)) (q (w 0x9ac15a802507bd 0x204205ac62110d6 0x86c1ee40bd86ba 0x1a1a0d7c86b07be) (w 0x9432341cd865e 0x21ac13583df07ba 0xf2c144862d0c42 0xccc0e541dd848e))) (q (q (w 0x83611c81e68397 0x52a10dca9b1061 0x29c2d6431b9596 0x29e03185c90bc6) (w 0x19dc16885c313c6 0x12ca1a9c3df112a 0x3b41a9832f0666 0xd4e06181af0bba)) (q (w 0x1454288839103a5 0xd7612581cd03a7 0xdc430684bd045d 0x170c4f1830f0b5e) (w 0x225433b82d705a2 0x3440e6c1cd07be 0xd740d783530d9e 0x14c2af81990796))))))) (q (q (q (q (q (q (w 0x3b2187c02d0186 0x3542ee867b1586 0xf2c18781af0723 0xb406187d70abe) (w 0x1694412841b083a 0x1722187c00700a6 0x74031814b0bd6 0xc323406381da)) (q (w 0x21ac05a83df07ba 0x243c16b80630bba 0x30c0db83cb04d2 0x1ec109811c80c7) (w 0xce419e82ef132e 0x1d6c1b1884709ee 0x1c8c57283c91022 0x3b41f6805d0682))) (q (q (w 0x19b42f0884110aa 0x52e25188250cee 0xf7c1d3c3b707b9 0x91c3dd814b07f7) (w 0xf2c3a080630a22 0x30c3eb855f0332 0x106c20e802d0832 0x201c02985a5104a)) (q (w 0x81a259c007061e 0x1d6c08284cf0476 0x66439189570792 0x16d42d942078ede) (w 0x243c09b82068993 0x19dc16785c30e82 0x81e06183df112a 0x30c13481b3121d)))) (q (q (q (w 0x189c45183a68367 0x6641e582070366 0x106406187d70abe 0x209420d841d005a) (w 0xc3c40380530b4a 0x35c3dd80d1019a 0xc22103c0070966 0x21ac1fd43098a6a)) (q (w 0x137423386b7074f 0x91428a83091022 0x35c1f387bb040e 0x157c1e584b3019a) (w 0x107401680c30fae 0x14c2d288250836 0x81e003830f100e 0x106c10383a70721))) (q (q (w 0xf2c2d28825083a 0x14c06187d70abe 0x250a103c02d000e 0xedc20584e30d0a) (w 0x9b41dd89d4861f 0x16cc18983150cd2 0xc3c1b5854b0b1e 0x1c3c02c83df065e)) (q (w 0x1aac2e1886b0da6 0x19e4341867b0cfe 0x14c2af83cb1062 0x732259c02d0186) (w 0x7361ae81af0d9e 0xf74199859915f9 0x139e06183cb07be 0x182459683110a11))))) (q (q (q (q (w 0x210442a86d304d2 0x19dc33686730b86 0x734271836509ce 0x30c25980d101aa) (w 0xf2c01680530abe 0x5f4118821689cf 0x22fc30885b30752 0x19f42fb805907d2)) (q (w 0x1c2c2d685b50b86 0x74c2c583330e22 0x138c27385110492 0x6641e581cd06ca) (w 0xb406180530abe 0x12cc06a80d101ae 0x3ec2d9865e82fb 0xccc2da83dd00b2))) (q (q (w 0x12941f440fb87be 0x195407d861f1082 0xf7c1ee83330b32 0x35406880c30796) (w 0x13242c740fb8a96 0x170c42a805913c6 0x30c07d86770cda 0x3ee2a580d501a2)) (q (w 0x8c427283bb129d 0x22220e6c6110b66 0x73402c8145097e 0xccc2cc85b50cd6) (w 0x3ec28a824903a6 0x3540be836b06ce 0x30c1e584b301a2 0xb5c49540fb805a)))) (q (q (q (w 0xe2c1db830f09c6 0x1aac435870f07be 0x20c433c81b70cf6 0x1c820bec0c30796) (w 0x2b944088a4f0766 0x22b442a83e90682 0xb5c168866d1082 0xf2c0d9826907be)) (q (w 0x201c01680c30332 0x14c2d2882501f6 0x35406887d7040e 0x6ce00380d70f76) (w 0x2b941db83431021 0xfa41ef83dd0682 0x187c31388411146 0x201c06187d70796))) (q (q (w 0xd0c1d38708839b 0xc244088433129a 0x7340d982450a22 0x5f406680d70f76) (w 0xb4061855f0796 0x169441280fb100e 0x1c3eb820700a6 0x20445a587ba8367)) (q (w 0x2c4c4a6887709b6 0x255c56841d38a96 0xcb41a087230946 0x21ac33e83df07d2) (w 0x6cc0e987090e16 0x169441280fb100e 0x1f5c02981990796 0x81c01680c3000e)))))) (q (q (q (q (q (w 0xbdc0d7836c8367 0x91c1e5841d0836 0x81e1ce8370835f 0x77210bc2f113f1) (w 0x218a0eec41b05ee 0x10543a0436d882a 0xea62678870874f 0x6cc1d9c41908a5)) (q (w 0x3ec0038053082a 0x1f5c0298ab5104a 0x1eec0038741000e 0x105422940fb800e) (w 0x6041fe82a6876f 0xbac171851b075a 0x13342bf8b350aee 0xedc21484250de2))) (q (q (w 0x201c3dd81b30ede 0x1c029841501f6 0x22bc1cf826c81f7 0x1d021cfc62110d6) (w 0x20fa07dc00701f6 0x86c18986830b86 0x86e06b82471062 0xe9e10d83a70765)) (q (w 0x6cc003805301f6 0x6bc0ee402d805a 0x3ee3198aa480a7 0x6be09b832d1609) (w 0x5f4355870f1625 0x23cc1f541b39062 0xece44b83dc83bb 0x21541f580cd0bb1)))) (q (q (q (w 0xa1a1dbc841115a 0x4fc44042878c56 0x2d1431681bd0c42 0x3b21fec0c301ae) (w 0x1a0c44085e1033a 0x91c41881b703ba 0x77606183cb01ae 0x176a1c2c3851061)) (q (w 0x67430980ed0f46 0xbf414588810272 0xff40de81b705f6 0x30c1e580d7048e) (w 0x29f436d419d83ba 0x21ac41d870f07be 0x1aac030805f0b86 0xfac1c286830cf6))) (q (q (w 0x249a0eec0c30796 0x268c18688c70752 0xea648a81e685f7 0x11621fec44707bd) (w 0x11620b1c45502c6 0x220a219c33d02c2 0x126439644538932 0x12ce24c8790894b)) (q (w 0x11ea264c4990e91 0x12643bc44e789e2 0x13e624c878689e7 0x13ee19e81591609) (w 0x11fa27fc21f024d 0x22c04b45298326 0xa9c0c683a88a9b 0xefc4c043a98a6a))))) (q (q (q (q (w 0x3dc07980790de2 0x20c22adc10d0222 0x158606b853d12ca 0x12bc2568aab0f41) (w 0x1784435884106fe 0x1bbc37286e30c66 0xdfe1e58a790a7a 0x22322b5c48d1001)) (q (w 0x9b20d7c8ab035e 0x19ec2e188af088e 0x1427345838d06 0x2342273c53103ce) (w 0xeb41d445858672 0x3dc03f86f08753 0x79a2c9c10d0222 0x5a404f459b8ec6))) (q (q (w 0xc161828a5e813f 0x25a2cfc41510f5 0x5a44b443bf877e 0x25c10e823c8b53) (w 0xf5c03b854c8b8b 0x16822a6c3af03ce 0x258c06545c9875a 0x81408780ab01ee)) (q (w 0x238a055c4d303f6 0xa8c38881690c0e 0xf7a150c5270542 0x16fe1998a1b0b7e) (w 0xecc435839106b9 0x106c20e83cb07ba 0x1b3c41d8a0c86bb 0x106c1ae82bd149a)))) (q (q (q (w 0x2a0a1aec55f083a 0xc640b583b38b6a 0x18ec47580d90d96 0x188431588410c0a) (w 0xbdc135861f0c4a 0x4fc1e582470396 0x8862aa82208397 0x15f426783ad0b35)) (q (w 0x35402f83848afb 0xfdc2e7867a870b 0x34433c817d07d6 0x5f62af83cb0496) (w 0x1b021fbc5a9054d 0x166e55c85050712 0xfc438687f9033d 0x8842bf43f18e7e))) (q (q (w 0x166a110c2e30af6 0x19cc2e186d30ebe 0x9c22bdc2370cee 0x7f448b4271831a) (w 0x15ec1fd41fd899e 0x8822bdc41d0836 0x13c40934221882a 0xf1403c839a8b37)) (q (w 0x105e2668339082e 0x169455a83a70f75 0x16a641287a5074f 0x2c222e5c13904cd) (w 0xbac03b81110156 0x77406685c90542 0x4fc11b841506ba 0x1c8c3a08535092a)))))))) (q (q (q (q (q (q (q (w 0x72c3dd876f055e 0x205c3eb8237092a 0xa863d285a90f1a 0x43c2e6c0f30195) (w 0x245c0af81ff0222 0x13fc11e415f85d6 0x57c2e4807b13ba 0x1d0439184150792)) (q (w 0x205c157819d0f76 0x1e342d4876f0fae 0x201c24e843d0f4a 0x2a0c13641ff8542) (w 0xedc068861f0b6a 0x69c0b6817303ba 0x2274199823709ba 0x4fc24783cb0872))) (q (q (w 0x72c3dd82af06ba 0x8dc09f88170fae 0x20443c6848f0f4a 0x15ea0b9c5a903fe) (w 0x22420d3c55f0796 0x180433682b500c2 0x69c0be8385076e 0xf2c157819d0f76)) (q (w 0x1e9411b87d7102e 0x204426e878d091e 0x5ce0b985a903fe 0x2c2418384b907ed) (w 0x148c29584370afa 0x5ca0cec4150a3a 0x9c20b9c7a50186 0xffc19441a78a6a)))) (q (q (q (w 0x16f416680b38166 0xaa408141cb84b6 0x77621789488207 0xf3a0ffc4990ac5) (w 0x12344c6425b8642 0xa862488b5e84e3 0x27620dac4870369 0xc7c58b42b58a66)) (q (w 0xc8618f8644859b 0x2d0a1aec31d1195 0xaa40144385863e 0xf3e25483f48053) (w 0x170211fc4a9047d 0x26d415e43f5863e 0xade28e82b6857b 0xd1204ac00b0129))) (q (q (w 0x96c58043458a6a 0xd7e544835e84b7 0xc8a1fbc31f08f9 0xba44434323863e) (w 0xc86020832087ff 0xada21bc2e30af9 0x12841a242b7826a 0x268c345899c868b)) (q (w 0x1abc58183f088fb 0x181c42088ad050e 0x19dc33686730c66 0xa1e21c81710796) (w 0x29d217dc42b05f5 0x21041c880d9059a 0x6f414643f18c66 0x54c0f344ff82e2))))) (q (q (q (q (w 0x147621b85230aaa 0x18cc25784ad0a31 0x91c10d8b4500a6 0xa043d582f70796) (w 0xff4135405381ae 0x19ec2e1886b016a 0x14d415c421b8d06 0x1bc2e642b98312)) (q (w 0x80410281c1021e 0xadc58483a903f6 0x62415c85230a56 0x152c1874201882a) (w 0x1c3c1ef858f065e 0xc4c33d86ab10d6 0x8161e588310cf2 0xfa40d382450435))) (q (q (w 0x1bec23d834107ae 0x62429a84850796 0x2c2426983a88437 0x1bc410d85230a56) (w 0x35410084250852 0x1f5c10280cd01a2 0x205c01684850ede 0x157c02987bb02e6)) (q (w 0x1d0416b82cf104a 0x92c16642058f4a 0xe441f683530437 0x19b443580191082) (w 0x8041fd80cd00f6 0x81420c841b083a 0x1f5c1e582cf0e82 0xb424281990ede)))) (q (q (q (w 0x1eec22f8173102e 0x1e94412855f00a6 0x1c2419988ae840b 0xbbc1ce8591059a) (w 0x136c0d382a707ae 0xd0437d82430a56 0xfa406680d101aa 0x14d422f83cb1062)) (q (w 0x14ac0d342b78312 0x1d0410082b905c6 0x205c01684850ede 0x86c13442018832) (w 0x19dc43585c30722 0x1ec1f6801907f6 0x106c20e8201019a 0xf2c1028583056e))) (q (q (w 0x205c01684850fae 0x14c3dd845f02e6 0x8063d288250abe 0x1ec0d3825d064d) (w 0x2b9427d80e706a2 0x14c3dd8201100e 0x5cc3b7855f104a 0x8063d283a70f4a)) (q (w 0x81628d8527054d 0x84a0e2c4250389 0x714090811d0122 0xc1c1028b09099a) (w 0x1d0420a851d0302 0x9a2109c76f059e 0x25340e98511039a 0x354109839f0e12)))))) (q (q (q (q (q (w 0xf2c0d9817d019a 0x121c40384850fae 0x1eec26e8817005a 0x18a0bec55f00a6) (w 0x21ac0a583910a22 0x84c3a083fb019a 0x12140cc87d70796 0x1eec4038817005a)) (q (w 0x18e412855f00a6 0xc1c09080890e45 0x1d043b784150a3a 0x205c0168485019a) (w 0x157c02987bb100e 0x14440a541b38832 0x6dc3a0826907f6 0x106c20e80630366))) (q (q (w 0x14c3dd817d0832 0x1f5c1e5855f104a 0x205c0168487100e 0x5cc1008811074e) (w 0x1ec09140538f4a 0x1e407e83ad038a 0x19c042809700ee 0x31c1e480c90fb2)) (q (w 0x1dbc3a08723039e 0x18e21f87bb00a6 0x1ec463815512e9 0x2044081812d068a) (w 0x18c01682a9090e 0x1eec12a876f102e 0x15540e5406380a6 0x48e46383ad03ce)))) (q (q (q (w 0x95421e81a70536 0x25fc082414b893a 0xd6c22d417d875a 0x5f40ae84cf0536) (w 0x204426e848f033a 0x714174876f0296 0x2a8403d419d882e 0x1d0439182e9033a)) (q (w 0xa43c6823704aa 0x1eec41280530abe 0x1f72014c063100e 0xa441280d705ee) (w 0x21ac14383f080c7 0x16fc1fd86770cda 0x6761e58237092a 0x1454166801d08a1))) (q (q (w 0x3b453a84bd065e 0xe440e889bb0512 0x18cc2f088410d5e 0x19dc336867310d6) (w 0x1e34016848707f6 0x205c1e5855f033a 0xa406b82f70fae 0x2094031841b083a)) (q (w 0x63e0c78356833b 0xa6c3ec823d06a2 0x6ce21e849d0866 0x26040d984ff1021) (w 0x1c8c1e48741110e 0x1f5c40b878d055a 0x67440382f70502 0x35c0298825020e))))) (q (q (q (q (w 0x6fc28341b38052 0x90c1a584db14ea 0x1f6411681ab0076 0x95c13e80c71302) (w 0xa6c1aa863f03ce 0x10f427d84a70d7e 0x6643b788110936 0x201c0e381570946)) (q (w 0x21ac4208666836f 0x1b5c36786cd0bc2 0x31c4c041bf81ae 0x6fc283822d0ab6) (w 0xe1c1c781b709ba 0x5d41e4875b149a 0x1d043918957082a 0x6cc0cc802d0946))) (q (q (w 0x106c0ce8807020e 0xf2c2af8063083a 0xbdc02987d7102e 0x265a014c8250052) (w 0x67a031c42f09de 0x8a40144107891e 0x7cc276402980a6 0x5d607b811c80a7)) (q (w 0x247a0cec13d04d5 0x6c606b81b10a2a 0x60e217830d0305 0x10d20d9c08b077d) (w 0x2dc0e741b78782 0x6fe3a081730052 0x105c2ad88370de1 0x1f640f389b70e46)))) (q (q (q (w 0x43407b80f301ea 0x58417484150ede 0x1d0417489f502ba 0x5cc0df8029016e) (w 0x6fe35e884682e7 0xb32031c34d00c5 0x35c53a828d008e 0x71606c83cb0182)) (q (w 0x71e01480c30f49 0x73611a82310c25 0x12041a681a908fd 0xe0c28d85230de2) (w 0x121c1b88b091022 0xc440383691326 0x107401684850fae 0xbdc06b87dd0836))) (q (q (w 0x2dc20a810d01ee 0x209415487bb102e 0x71c3a082e90b3e 0x1182018c02902e6) (w 0x71c0b98029016e 0x11fa014c7410062 0xa5406f80e1064e 0x10f421985350296)) (q (w 0xab4229848d09f2 0x1c2648485055e 0xc4c49d40318052 0x5ce24c87888297) (w 0xbea0d4c4990ef5 0x6841b641c78b4a 0x123427c84c9094a 0x6862d28029000e))))))) (q (q (q (q (q (q (w 0x89c1a086610b41 0x14d40c6812708fe 0x74621e8007090a 0x7440e9cab70351) (w 0x1324242822103fa 0x14f437786330062 0x68425284b3082a 0x13cc24684f9087a)) (q (w 0x7ce014800708a6 0x133c2b781d1086d 0x129420a80310992 0x123427c845303e6) (w 0xda0f9c029000e 0x105424281f302be 0x123427c843d094a 0x74c014800708a6))) (q (q (w 0x12cc29e86ef0c66 0xa400384f30342 0x12cc29881c6806f 0x114c24684f90992) (w 0x57e01b8029000e 0xc426481d10245 0x13e421e80370536 0x1c2428453091a)) (q (w 0x10740e240378052 0x158406b86670247 0x21ac37785e10c66 0x14f437188410dca) (w 0xdc3d581a905ee 0x12340b9843f02be 0xde014800708a6 0x1bbc31981230ac1)))) (q (q (q (w 0x48e29e86e31082 0x57e46389c903cd 0x1b4442a84ab1629 0x5ce17b853d0dc6) (w 0x68615484930881 0x1f2a0e3c4930ad5 0x7460148007156a 0xc3c0e9c41b1231)) (q (w 0x2d40f9c2d70626 0x199c06a80d1073e 0xf741c5831d1006 0x178437283cb07be) (w 0x1b8c42a88410dde 0x74c20541fd8a7a 0x1664153868f05de 0xb320e9c245019a))) (q (q (w 0xfac5478041083a 0x243c12581d301da 0x21540fe84470666 0x1b8c2f085c31082) (w 0x157c0e8853d0dde 0x71c0c4853508be 0xf741c5831d006e 0xf2c0038a4907be)) (q (w 0x17441c41d18052 0x90c0768227075e 0x2a3c37783410bc2 0x2b6c0668ab50a7a) (w 0x1f1c15482550206 0x29241ef832d03a2 0xdc24283cb0312 0x7460148007038e))))) (q (q (q (q (w 0x22c429e873d0da1 0xdc0cc85510b4a 0x5cc3e541d38052 0x1f3406b837f03a6) (w 0xdc0cc81d10f56 0x6820b9c029000e 0x30c3e380b70abe 0x1f2c29884708343)) (q (w 0xe940e282ef05ee 0x1f342b08a750832 0x1b8c31988410342 0xf2c0b9853d0dde) (w 0x1c0e3845f006e 0x124c3b041738052 0x39e11380e68343 0xa9a0e8c48d0f3d))) (q (q (w 0xb3c122887b01ce 0x2c1409b826d04d6 0x22ac1ee832d0806 0x62429a8b4b0796) (w 0x2b941a08a8f019a 0x1bbc2e18173006e 0xa429e86e510d6 0x5c18440e78186)) (q (w 0xf5427d83510b02 0xd0454780cd01ce 0xdc014855f15ca 0x205200bc28102e6) (w 0x2ad405a839f03e6 0x157c33380d501a2 0x178453f8173087e 0x1b8c42a88410dde)))) (q (q (q (w 0x1b9443583dd0716 0x203445583cb0a7a 0x7440148007091a 0x30c0148007002e) (w 0xa4003801703a2 0x1143ef85b2802f 0x106c41883e91232 0x21ec3df830f06d6)) (q (w 0x9b413582cf05ae 0x100c1c58b05026e 0x6bc1ee832d0f6e 0xdc1e5855f1156) (w 0x21ac37785c30f56 0x1b8c42a88410dca 0x5cc00b845f0a7a 0x1b42073c0c30052))) (q (q (w 0x6be3d0853d0332 0x249a091c2f70245 0x14c427381e10856 0x6bc09187a90b4a) (w 0x54c073874d0f26 0x1c242845f087a 0x5c3d58173006e 0x192410b40e78052)) (q (w 0xb5c1c580d9066e 0x2a141ee80b5004a 0x170c31988ab111a 0x294c372886b0dde) (w 0x14f437182470dce 0x74441480c30796 0x5cc21f800701ce 0x5e01480170f56)))))) (q (q (q (q (q (w 0x5c01489af094d 0xa7a073c03702e6 0x15d40af81810e52 0x117423681350ae6) (w 0xaa412a815708b2 0x22a2091c2bb05ce 0x12141e58123065a 0x1c00b8173006e)) (q (w 0x1409441238052 0x148412b8259064a 0x1cc4174827d09f6 0x54c25381570ea2) (w 0x2dc4678485087a 0x15c41fb8744800b 0x9f417b82e90ae6 0xd7c1d28245038a))) (q (q (w 0x2ec06b80c114ea 0x115c22f83cb0ac2 0x140ab8485087a 0x1bbc31986e31082) (w 0x5cc00b80b70a7a 0xa400380e7006e 0x123440686d0800b 0x48c3d588290a7a)) (q (w 0x1c00280370332 0x244c1af40e78052 0x2ec06b80c105d2 0x18cc0ab848d0e76) (w 0x14f437188410dde 0x39c05b88cf1052 0x1c01b8173002e 0x1b7a002c029000a)))) (q (q (q (w 0x5e02c826d028e 0x1fb2014c0d507d5 0xfc0bf4037800a 0x384033805a81cf) (w 0xa8a091c19106a2 0x10da094c1330262 0x5a43f282a30a4e 0x10540d281a3027e)) (q (w 0x1cd40eb8499046e 0x181c29a81290b92 0x3a4002853d0dde 0x1e6401b82af019a) (w 0x236c5694153800a 0x3cc055808b0196 0x43c088809701ee 0x1722055c2eb00ee))) (q (q (w 0x2772065c5350252 0x37c34f80730b8a 0x105405580cb01c2 0x1438c83c90e6a) (w 0x54c076805d055e 0xdc29e86ef0bc2 0x44c4e580968197 0x4a6085811381ee)) (q (w 0x1ebc00280cb0f01 0x22c09040cb800a 0x2b4a0afc42902a7 0x7020b9c40d0822) (w 0x8c400b417f95ae 0x6be20a8734802f 0x1bec09b83b102fd 0x914295884504d6))))) (q (q (q (q (w 0x20423d417f8312 0x11341c68b188103 0x98448c8253089e 0x26a20e2c5110a2a) (w 0x13941178b2d1626 0x278c2cc85af0c1a 0x34402c82d1038a 0x5c18c41c581aa)) (q (w 0x43a00bc0d5038a 0x3fc121811116ea 0xeb42a6807702a2 0x1f5400b80ed00ba) (w 0xc2417783010fca 0x1b9441d82a7034e 0x1bac36986e310aa 0x178439a87e90f82))) (q (q (w 0x14f437785c30c7a 0x1d643f885350312 0x1340358326838b 0x14ac12e817f0df6) (w 0x14d438c8759038a 0x71629e86ef0b86 0x7120e9c0170ec1 0xc9a0e2c005035e)) (q (w 0x5fc37d804d00de 0x14d4099852b04ba 0x16342808016809b 0x1cf439987450e72) (w 0x6840e98776802f 0x5c17187550ed2 0x8b40e0805d01da 0x9b418c8511026e)))) (q (q (q (w 0x71417782cf04d2 0x20ec15381a70612 0x1b4c37188550dca 0x62431e85e10dd6) (w 0x1bbc2e1804d0a6a 0x3d410640178a7a 0x1cc019810f0382 0x1d6434f8151012a)) (q (w 0x1bea019c7350e32 0x202026c32b064e 0x62429a813503be 0x6bc0c480328103) (w 0xb32019c0df01c2 0x21441f683a50082 0xb3c13485170496 0x17402680190066))) (q (q (w 0x33407080df01da 0x210422f8005002e 0x1bbc2e185e10dc6 0x1e6455a80810a7a) (w 0x5e0658037000a 0x9a2019c0730225 0x1284065404d8626 0x10ac23e4017802e)) (q (w 0x1762a885310b4a 0x5c040c0050f5d 0x2561248268802f 0xbbc241852b15b5) (w 0x9d441a834109b6 0x210442a83eb07de 0x3ec37740cb8a6a 0x2e0207dc0d70a7a))))))))) (q (q (q (q (q (q (q (q (w 0x2c5429e84db16ce 0x18ac32180d710aa 0x6bc02e410f81ae 0x44e0878a8c80bb) (w 0x17dc1e986e70ba9 0x7bc159817b163e 0x2a14108801d103a 0x21045a2828b1502)) (q (w 0x1b8c31985e10b86 0x91c446853d0dde 0x4ce06b82810f56 0x35c123888d143a) (w 0x5fe002879882a3 0x18cc2f08a8102a2 0x5c22f853d0dde 0x5461e08ad2802f))) (q (q (w 0x83a00bc017006d 0x1c41e480ab0eb6 0x1d640d780b70e32 0x2ae00b80050e6a) (w 0x2c6455c83890a09 0x32c17c82f30b12 0x99409c81690632 0x126407581a50346)) (q (w 0x2ac1578781046e 0x18f430386d301ca 0x14f437786e30dd6 0x1ebc3e087e90fda) (w 0x1a7a00bc017000a 0x434088807301e6 0x5e00b817e8157 0x5c0bf80fb006d)))) (q (q (q (w 0x4fc09c8124802f 0xde14087ab048e 0x143ac805d0fe1 0xf441f54017802e) (w 0xf4c5b7405d8836 0xbf40b588d68197 0x496042809681f7 0x5fe28f852d053d)) (q (w 0x26720d2cb330a7d 0x11fa0e2c551061a 0x109c05741d388ea 0x253428783b6815f) (w 0x53600e814c83bf 0xe120f7c98f0a09 0x7ce1f483eb008a 0x74e1a083e703a5))) (q (q (w 0x119a046c4a30119 0x77a0fec51307ca 0x80637181df90aa 0x2ba2106c48d0e75) (w 0x1dfa0e2c5a5038a 0x384153420f8a2a 0x2c542c382828427 0x8d4138421b90aa)) (q (w 0x2e405f85b48443 0x3541a383ee8453 0x3541a388dc847b 0x806100853884c3) (w 0x8d430b84c504e1 0x9960bc8b2b0bee 0x210446e858907dd 0x35c2a086e31702))))) (q (q (q (q (w 0xb5c050827084eb 0xbdc0874283846a 0x84e0c88212821f 0x62415485350509) (w 0x15602a80e2850b 0x51c2ea82d104cd 0x19c40bd8b1f0bee 0x235c06c828901b6)) (q (w 0x51e12386330b86 0x24ca0bdc89b0a75 0xf72143c6e50df2 0xf3c2b342b39172) (w 0x5ac1b042b7849a 0xb8e25c89328573 0xbae25d84950a09 0x1bac25c897303f1))) (q (q (w 0x71429f85770fe2 0x1f8c20083b9002e 0x224c3ac80f7086a 0x1f8a0fcc553081a) (w 0x7e424687e7002e 0x1cd42a9840d1126 0x145c125839e83f3 0xbf6002869e85f7)) (q (w 0xc06514800515a5 0x11da187c2dd0b95 0x1ec218ec2f70a8a 0x10940fc40818102) (w 0x95409684d683f3 0x132a096c2850552 0xc62199c6130d86 0xb8c22e433785b2)))) (q (q (q (w 0x9b413481370a22 0xb643a742e385b2 0x151442e858c868b 0xb2e165841e86a7) (w 0x1a1abc2f71629 0x4bc492435b891a 0x76422b84d9026a 0x119a097c135025e)) (q (w 0x29d209ac4691486 0x4bc0d041d98b56 0x1c34f412f890a 0x1d7417e812f0343) (w 0x3c009800b0fb2 0xf4420d8028825f 0x30c05c84090b6a 0x3b2014c685017e))) (q (q (w 0x10142b442fd807e 0xda6260856486c3 0x11fc23c822507ad 0x124c4618a18844b) (w 0x1dc084436d890a 0x1f6424c81a086ff 0xdf41b983791452 0x51456a41a1825e)) (q (w 0xb20a2c8f705ba 0x1a4419587d906da 0xc0434f8a29064a 0x4bc1bc837306fa) (w 0x28f2016c1a10d32 0x16b20d0ca7709c6 0x34016432b8172 0xf0c4db801506db)))))) (q (q (q (q (q (w 0xe0e033812486fb 0x7661e581d9107d 0xe3631086f90cad 0xe460b884391539) (w 0x41a1cec1711259 0x8dc19b4107846e 0xe9e21e86f4873f 0x1be41c6876d0acd)) (q (w 0x2fc1f687c9074a 0x144428b824b10a2 0x170c420826704da 0x14f437786e50dc6) (w 0xd440338362871b 0xe161d283848753 0x4421d7c2470689 0xb8a160c10b0582))) (q (q (w 0x1bbc37285c30df2 0xefe27184c6876f 0x10d20dac1b50ee1 0x7ac53943d395fe) (w 0x282a1eac4bf04e2 0xae21f2c4bb090e 0x3dc08f43f1849a 0xff60bd88e887ef)) (q (w 0x168a220c5451165 0x21540cb4117822e 0x115a0cbc4dd115a 0x8c1ae444f934a) (w 0x114627d802c8047 0x116e19d807d0735 0x22f204cc0850131 0x15442ce899d044e)))) (q (q (q (w 0xf5e11383d688c3 0x10742d9838f0c35 0x28f42c685670ad2 0x170c42a87031626) (w 0xcaa236c5450c3e 0x1444187432b817e 0x1be437785c311ea 0xf141c144718dca)) (q (w 0xf741c58936878b 0xd4430a447587be 0xf5c23d44778a6a 0x72c13c82910606) (w 0x16e223ec2550a6a 0x120612a8279052a 0x6340938227054d 0xafc23e41278a6a))) (q (q (w 0x14d437a82a70762 0x76c0098255087a 0x11f605880ad0a4a 0x95415f829104f1) (w 0xb8413783348523 0x76c21e81cb1316 0x11ea058c0b10a4a 0x2b4058829108fa)) (q (w 0x1bd2058c43d0a6a 0x2c429788f10326 0x4c29a843d04aa 0xcd20c9c1db03c2) (w 0x1204054898b04e6 0x155416182c70326 0x76c058852f0592 0x2c612a843d0a6a))))) (q (q (q (q (w 0x64e1bd8a930ab9 0x542ab83550449 0x9f4056852f0326 0x116422b83930406) (w 0x6340f3815d0536 0x4c12a843d0a6a 0x165c1eb41938162 0x2a405682a70a5e)) (q (w 0x11ec37a83b104aa 0x2a629a843d0326 0x57422b820304f9 0x79c06f8126815b) (w 0x4c05880a9015a 0xde2054c255087a 0x11bc23f82250322 0x95421e85350866))) (q (q (w 0x10f423b40b18152 0x1a7c01886a48327 0x10cc15480a90326 0xc9a018c43d0162) (w 0x4c40c880b18866 0x10f429a847b08f2 0x231c39741918152 0x154427883030166)) (q (w 0x10f414d8031155e 0x285a018c19104aa 0x1364461845708ee 0x23c4297832906ea) (w 0x2a412a843d0a6a 0x11dc19240318062 0x5740568459006a 0x2ce0548255087a)))) (q (q (q (w 0x64c19383790449 0xc4054843d0a6a 0xc621e84330166 0x49c37a80570161) (w 0x95421e8031031a 0xc624e812f0152 0x15e07b84250235 0x2a60ae82e704f9)) (q (w 0xb2058c5350425 0x1fea059c0c70192 0x28a093c7ed000a 0x1b8c42a86ef0c7a) (w 0x1be416c85451266 0x18cc25b40a38dca 0x63637188410dde 0xb20c8c485021d))) (q (q (w 0x9fc0b0827904b2 0x35c2ac828c8327 0x3d408f41cb8796 0x76e24684f881eb) (w 0xe420f0c4a90665 0x12643c742038916 0x89624688128427 0x17840768321151d)) (q (w 0x21ac1ee838b0dde 0x22ac1e5853d0dca 0x1436887bc84e7 0xe941ae42918f56) (w 0x2a3c13988310006 0xa9e29e86e31082 0x121406189af076d 0x9ca15fc53d000e))))))) (q (q (q (q (q (q (w 0x9141278279016e 0x14c427881d31212 0x43c1a084b315ba 0x6a406b856114ea) (w 0xafc2798031055a 0x4bc24283cb094a 0x1b8c42086ef0c66 0x10fc00282130a7a)) (q (w 0x1c22981db087a 0x2b4122835e8353 0x35c05b80c10176 0xce43de829109b2) (w 0x55c253803108ae 0x21043778633090a 0x123440d81990dc6 0x143e98225087a))) (q (q (w 0x2b0418441d3800e 0x34405a824503b7 0xd041f680cd01aa 0x2a5c1488ae50312) (w 0x89421f81d30f4e 0x1c40d87db0fa6 0x1b8c42086e50796 0x2d60cc80050a7a)) (q (w 0x111c17d80d5054d 0x9b413488ab0716 0x30c311869b13d2 0x170c0038a7f05b2) (w 0x14f437286f90dde 0x3460d480b5000a 0x33406b81030f99 0x124c4014103838e)))) (q (q (q (w 0x24c41f08ade83a7 0xf6c2018407080a 0x1c41e48839065a 0xc7c0e984930e3a) (w 0x20c41a08419074a 0x71c3e38103151e 0x1b9443583cb000e 0x1429e86e31082)) (q (w 0x40e06881a9016a 0x10842c0810f0e2d 0x101c20286190d2e 0x12141e583db0806) (w 0xc7c372886b000e 0x210441883a50832 0x14547853d0dc6 0xa3418988b283a7))) (q (q (w 0xb341af80470a22 0x1b4406080bb07b2 0x74c19684a70f26 0xc7c0cc86ef0c66) (w 0x1b8c4208831074a 0xd04572845f0a7a 0x3440d480b5151e 0x61c14641d38206)) (q (w 0x96c30c80470d2e 0xe9418f8407080a 0x2ec4678829058a 0x12141e580b70182) (w 0x21ac3778633000e 0x2a3c21f86e50df2 0x14f437188411062 0xe2c153418782ae))))) (q (q (q (q (w 0x61c45583dd07f2 0x1c41881d303a2 0x2104372886b0796 0x6a405a853d0dc6) (w 0x2d6081843f01a2 0x233c484828f0165 0x20a40ab82bb0552 0x4bc242820d03a2)) (q (w 0x2dc2018b38830f 0x1cc445583db09b2 0xc422b832d0672 0x12141e58157094e) (w 0x21ac06b8187087a 0x344002853d0dca 0x74608180070352 0x11420e9c18903b5))) (q (q (w 0x1e4c23b81d304ba 0x35c0c3843d03a2 0x1c24280b5019a 0x2d608180d10352) (w 0x2c1413e832d1559 0x55c1678245101a 0x1e844f486e7091a 0x6a40688103016a)) (q (w 0x14f437286e30df2 0x2d61e58005000e 0xf6c1ee89ed0045 0x103c21284348047) (w 0x8e258802281a3 0x40e07b80f306d9 0x61e2a383f30ad1 0x6a620a82e90221)))) (q (q (q (w 0x11620e8c54511f1 0xf120e9c49d067a 0xe141f541db80f2 0x3b2106c0d714ea) (w 0x1f9a109c0610182 0x7842814225800a 0xa3e1fc82ca84e7 0xda2112c2250fe9)) (q (w 0x2ad43f842918716 0x8cc15c42a78102 0x8ce11b84951436 0x100215dc48f1319) (w 0x66a15fc0f7081e 0x208a0cdc6330c7a 0x3dc08b42c3816a 0xf40c641178aae))) (q (q (w 0xbcc58d88c4831b 0x21044e242c585a6 0x2d43cc42c78c56 0x2622164c79b0f4a) (w 0xe8456f42cd9656 0xb9e17a85d285c3 0x18cc3718b611429 0x119a17dc0d70dde)) (q (w 0x124c3f94303874a 0x108c2138a288613 0xc86445883e863f 0x16341d582531109) (w 0x66c4644325905e 0x2b3c3eb419b8b86 0xca612783f0864f 0xcce3fe82c30fdd)))))) (q (q (q (q (q (w 0x6b215fc425057d 0x2d4c3f7417b82f6 0x1ffc05a87f0866b 0x1d6405a875c86bf) (w 0x1cdc05a873486d3 0x28a405a8ad286eb 0x12c024829c86f7 0x1fd405a87e68093)) (q (w 0xe2e0f8826c870b 0x2cf21c8c2d11079 0x5d21c9c2690172 0x14444994175885a) (w 0xf1620a857e8763 0x1c041d8c3b104d1 0xb6433b88a30b86 0x1cd4002873687af))) (q (q (w 0xf6e37987fc87b3 0x12ec41d86f91199 0x104c207800c87bb 0x1cd406489aa87c3) (w 0x177c1b7820c87e3 0x101c202862b1082 0x20fc311861f0c4e 0xb641e580d70186)) (q (w 0xbaa106c0050586 0x20cc44242eb846e 0x100612388ee86df 0x16d20a3c20b028d) (w 0x19c410b80db0042 0xa2c581826704d2 0x1eac31985c311ae 0xa32010c2470502)))) (q (q (q (w 0xa043d582890652 0x82e208830081b7 0xc06044830d023d 0xc04128890906fd) (w 0x942194c0c701e6 0xdfe180810900ee 0xdca1b6c01106d9 0x94c15b441188b6)) (q (w 0x18ac42a86f90512 0x1eac18c86390c76 0xade17b85450502 0xada109c21301b5) (w 0x103c1b642b7846e 0xdb2211c4130862 0x152c1654015802a 0xeae1d582ca86db))) (q (q (w 0x101c197893f11f1 0x2ec060825a884f 0x111e0f288b48863 0x114620186f703a1) (w 0x28616e80a10acd 0xb9a083c171020d 0x258416442e785e2 0x54e217815288a7)) (q (w 0x7f40d284630435 0x35c26e894d04ea 0x243a0d2c855115a 0x170c28a8513088a) (w 0x30c372886b0dde 0x1bbc0bb86e28437 0xb642d8417785ee 0x96612c82c8885f))))) (q (q (q (q (w 0x21541ab846505f5 0x35c2a082750dc6 0x1f9c24680050fce 0xbdc0894275800a) (w 0x8ca17dc275090a 0xc8c3f2878100c2 0x128420d824d008e 0xa2414680d9093a)) (q (w 0xbdc087884b058e 0x18cc06b87e90f82 0x1b8c42a86ef0c0e 0x9d417d810f8a82) (w 0xcac1344233800a 0x5e416482d70bee 0x144417c82a91656 0x25343908a4f03be))) (q (q (w 0x21040cc823d091a 0x5e642a8a11115a 0x894096c12d002d 0x1d643e087e902f2) (w 0x170c1198081000a 0xfc446741df8dde 0x9361ea82cc847b 0xbe4393823d0fca)) (q (w 0xaa4246819905de 0x29cc3ab83d8847b 0x265c09b814f02e6 0x231c27b87e505fe) (w 0xf24038875b011a 0x1b9441d87590e32 0x143f3848d0a82 0x8f40cb83410552)))) (q (q (q (w 0x106445685810fd2 0x25cc130885511ca 0x1bac36986e51076 0x143f3848d0a82) (w 0x3b2046c2330102 0x2dc3f289e3014e 0x1c43ad85e7086e 0x1c641ec81af0792)) (q (w 0x211c1f385110a86 0x143ac87c1032e 0x178411980810332 0x239420d86ef0b86) (w 0x13740fe826110aa 0x14f437188ad091a 0x123426e824c814f 0x5ce1c48270829f))) (q (q (w 0x145414183130725 0xbe40a7826508d2 0x23447282c9014e 0x984369841d0836) (w 0x170c41d88ad10aa 0x1b9437186eb03be 0x137424685410dde 0x1f9c0cc87c10fd2)) (q (w 0x1d641198081025a 0x4fc595408d800a 0x12244c4877504c2 0x2cc41c940a7915a) (w 0x8a4370412d9656 0x4b64568261025a 0x1234096831104e1 0x1f0437586d30b86)))))))) (q (q (q (q (q (q (w 0xbe417980a70b66 0x1b8c3778633156e 0x1b62053c7e90a7a 0x8fc1c4812d0622) (w 0x1b4c2e1841d1632 0x12342d98b130dd6 0x2adc17c82f310aa 0x14f437186ef0c66)) (q (w 0x8040bc82ae825b 0x97c053848d025a 0x1fa43e086e30b86 0x1bbc3198ab70f5e) (w 0x131432d40a78a7a 0xd1c15385af1626 0xfb41c68335074a 0x2fc07280eb07d6))) (q (q (w 0x232413685170496 0x1fa43e081f104ce 0x215442085c30bc2 0x14f437782d70dc6) (w 0x1bac369822081cb 0x1f9c4b9853d01ca 0x3963f1825f002e 0x8dc55c817307e9)) (q (w 0x1434234808d0f02 0x12340cb884711ca 0x25cc45688550da6 0x5c37186eb0fce) (w 0x1fa412f80e50a7a 0x2ca046c7f10fc6 0xeb42f380770706 0x1f8c11987af060e)))) (q (q (q (w 0x542096c1af0eb2 0x2cc055414f878e 0x57c02b80148157 0x4b411987af01c2) (w 0x2141e481db0fda 0x167c3f887e30156 0x2ae0d782c905d2 0x25cc58980a70119)) (q (w 0x21543f180170fce 0x1fb4072853d0dc6 0x6bc21a85a50fe2 0x2361e480ab04be) (w 0x1ebc0ef82af0401 0x71c29e82330dc6 0x5c3f384170fda 0x10943f880150fc6))) (q (q (w 0x23420c842b0852 0xb22046c0ab04be 0x56c16440a785ca 0x39613b82c88157) (w 0xb22096c27b0591 0x20ac1644151854a 0x5ce13c82c882b7 0xb220bcc27d0591)) (q (w 0x215c164419784fe 0x77e41682c8838f 0xb22064c0c90591 0x55416440c7818e) (w 0x7f615482c882ab 0xb22100c2550591 0xb7c164422184ae 0x55e0ab82c88453))))) (q (q (q (q (w 0xb220aec15d0591 0x97c157416182c2 0x8fe12f82aa847b 0xb22126c26f0591) (w 0x227c164425585d2 0x98647382c884af 0xb22132c9090591 0x2434164426792de)) (q (w 0x9d646382c884df 0xb2213bc9870591 0x1ba416442799306 0x9f64fa82c884f7) (w 0xb2213fc8b10591 0x28dc1644283933e 0xa9647f82c88513 0xb22153ca710591))) (q (q (w 0x94416442a99316 0xaae44382c884a3 0xb22157c87d0591 0x73c16442cd94ba) (w 0x58e12f8162839f 0xb2214dc29b0591 0x10cc16442df87fe 0x5e12f801685cb)) (q (w 0xb02142c2850591 0x2b4164425f84be 0x2a605482c8815b 0xb22059c0b30591) (w 0xc416441938326 0x6a60d482c88063 0xb22160c43b0591 0xca416442e987e2)))) (q (q (q (w 0xb261bf82c885e7 0x58c0e9c43d03a5 0x58e582843d093a 0x15142c683ab105d) (w 0x1b8c42a81a085f7 0x9b20d0c6eb0da6 0x170c37280c504c6 0xce41cd40c58dde)) (q (w 0x37c352426380f2 0x2fc0ce42ff81c2 0xc460938822833b 0x29a2191c3bd06f9) (w 0x65e14181970806 0x2c4426389ff1109 0x942141c4bb0df2 0x6c2194c26512a6))) (q (q (w 0x20443dd834302e2 0x252c10f82b50506 0x1fec19481d70412 0x4ec2a1850f0806) (w 0x205c1ee86bb0ada 0xf244c084bb0fae 0x6c637c842b05e6 0x75c039807b02f9)) (q (w 0x1ea19ac3290222 0x54c045809700da 0xc2c19a84230202 0xb3c1648197055a) (w 0x4bc37c84b50362 0x1e343a086f31386 0x1fb418888070976 0x65e39183c90856)))))) (q (q (q (w 0x1cc0d8c06d012d 0x22c4cb834f0fb2 0x1bc40ed8410855b 0x75c18084d501ee) (w 0x136c15680f10652 0xf240cb86cf05d6 0x1d04391842b05e6 0x157c097878d0de6)) (q (w 0xdca078c311100e 0x474378808501e6 0x1ec08b81530242 0x54e09785330616) (w 0x65e110822902f1 0x99410c82230135 0xb2418082648453 0x130c56589de855b))) (w 0x2c98976 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16979255381),(3,66527433515093),(6,119860593524869),(8,119860593524871),(10,14631420108),(11,139103723774005),(13,10920940892388331790341),(16,1072088114281993254781722206246),(17,4650222659586080175621638772194707298239266894),(19,936845489248256133),(20,8215222678852623980823807498035221),(22,9798992004),(24,127008962437172),(25,5792975780109901430917),(27,421967749017621098016838501415330152333316),(36,855785096552194183),(38,1387143323403567124),(41,311994441502579288907440308268),(42,100066766545042),(43,120407060562062),(44,1387164214124453908),(45,7305658333200229924999),(46,1540300897656692758),(49,140203236384913),(61,100615448461432),(64,16980033590),(65,38388006954236044078727216),(70,139098758193236),(71,140200551317558),(73,113260906021007),(74,1387141674538803220),(76,936845489248239751),(79,1044962114592628775),(80,114859316620756203868667949),(81,1697926886896156725),(82,1000371018179327176932072439861),(83,103915459944500),(84,9335083923479846879284),(85,95118829854772),(86,70126147164345635039248436),(87,140204712976591),(88,1040435979809603719),(89,86321663098932),(90,8120885333),(94,8560181054194970386534),(98,1697903792789823493),(99,86321663205428),(100,86321663090740),(101,1540282755446136851),(104,140752186900637),(108,1396163717401862163),(109,767554863178799545422083964932),(114,846777896962129972),(115,10847144912193109417993),(119,762659319474213650280250245124),(120,1148543260580544632),(122,999903583431532686),(124,9224371956933029240979),(125,11437553313092724973609),(127,779215654804922503),(129,927853683961716870),(130,67102135280663800927461526),(131,1333122118241820708),(135,69820152100732292421025847),(137,70126220505434224914317367),(139,77078097834466849771208861),(145,127005875118215),(146,936828446482432135),(147,2072696),(148,544741073195570517879846666373),(149,25233924137),(150,828760198978109492),(151,163),(153,36573769570976976991485972),(154,886463599641382996314285588558),(162,14020912673430744506413),(163,4828255632155160073100154074422081500387541031),(164,10773132750418941878276),(165,1387176309423513620),(166,10773348927599370608649),(167,119860794368084),(168,828757449729155124),(169,631418941461350395156343324792),(170,92919806599220),(171,125905424130100),(173,9076653869361651695668),(174,125905692565556),(175,113812205387921),(176,125905155432500),(177,9335092958718191763509),(178,1026915284316102788),(179,14094753694022032130095),(185,846777896961998900),(186,1148538314254688406),(187,1697926885889466390),(188,846774597487591476),(189,4686036011203349512252),(190,67102135271651103778979985),(191,950363987329343654),(193,1148555360443424943),(195,1711436584253612092),(198,1697904891965546503),(199,8560329690578685386887),(200,124830113842996196277936183),(201,8449455563653923258420),(202,1035923583082487942),(203,842263300809064500),(205,15975159623998408925225),(206,1387137825644027909),(208,13909417057456134676528),(210,1022576860346047418264533524535),(211,1040432131183337622),(212,1139497027320774708),(214,1711437685778645052),(215,16980353108),(216,936828446616682629),(217,113809185407112),(218,572025879065829446),(219,1153043565163176081),(220,119860794368120),(221,14647034586384019038212),(222,770030744659466993303550083092),(223,945894393560854487196821340198),(226,1148557007966068898),(227,846763051474583604),(228,623991905946860888497117528197),(229,3210116313280856645670),(230,224857241894961),(231,9335079414381587628084),(232,1711437685778587740),(233,127008962281605),(234,38085074311363111413989420),(236,3210116313280722427957),(237,112710479126663),(238,140201625510042),(239,6936804526965497307188),(240,37480722248663321169739820),(241,13909408048608015351885),(242,262474118076930293647676858374),(243,102266259734690),(246,89464532510089730620424200),(247,7464558159130790783854953674637360),(249,6936846558568276579038940627583052),(250,1026918033095172228),(251,572025880273805374),(252,1153060607525593172),(254,101717107875892),(255,202318260559913),(256,12282388532),(257,32644797613767974040444964),(258,1130507972356915350),(259,15053475467550016503874),(261,139103053758670),(262,3911169158622877245493),(263,13208337187766362595375),(265,6288240255593688089911211581579286),(267,1819512527802261548),(269,1697912591500353589),(272,12550823988),(274,16980426854),(276,515040184249637175666559483956),(279,1657394489109315631),(281,1139480532833984567),(286,12416516149),(287,12416630837),(288,11879645328),(289,1071984270166769830),(294,103916265316404),(296,9408623198495906701364),(297,1720444884831682607),(298,139100905775156),(299,9334881264244320534580),(300,12013690932),(301,462804790350093481308189430282135533568004),(303,76170443977819527712964661),(304,9334881264244320411700),(305,71335072956955161271705745),(306,851275997957562420),(307,846777894210412596),(311,828760199582089268),(312,13577375661930608123952),(313,61147003097275227364510479565839515692),(314,1139514621251829812),(315,9076626847213594787892),(316,8449437545956878884916),(317,68915560921586090655162420),(318,846769099929452596),(319,1153060609606262836),(321,567611759361752436411184634296069907660844),(322,1040435979809529908),(323,1697925787183579189),(324,564557483995452874225209212980),(327,6896281737245057883437319374520340),(328,1711436586065436741),(331,96767560523909),(333,9335097462319832473652),(334,855785096552431766),(336,89464975227449398050234376),(338,8449437548707335872564),(339,8449437545957482864692),(340,8523251547150365147188),(341,846777895552704564),(342,631416521395984781813470076980),(343,1112492474402766900),(344,208915598762037),(345,102770058275970783923052564),(346,77078245444448234050519202),(347,314474552231114794013781467158),(348,2150098843603716459575852614696964),(349,13577375654783446548521),(350,111225750665502758332284976),(351,137453652033693),(352,824251650474549300),(353,138546787311701),(354,572025879401029680),(355,15237402456538739040278),(356,309517956960900548364993863684),(357,32040039506532928642973762),(358,101166009712692),(367,1139511871331786804),(368,38085074455495893488074818),(369,940927525705320017646215143444),(370,1044961022799028276),(371,1751958533391704108),(372,81922609545268),(373,1657393389731881001),(374,1148553160883421371),(377,77077212084470798091427892),(381,7748194943147759566609713067475006),(382,1261029337617039367),(383,100615448461398),(385,108202919607636519910367311),(386,140200551743650),(388,125352446599254),(391,11363757328498919055401),(392,1015928),(397,262473513614020486333089488900),(398,4686036000205011607600),(399,140202699489366),(400,544982288182992949),(401,1786065),(402,519972560685230347577418159904106148741164),(403,67),(405,1769950940997263366),(408,12544168821175965876229),(409,2064508),(411,1441220604396478512),(415,125358017388676),(418,563016477431971876),(420,1468220762757849094),(421,1468229558850871302),(425,4686036011203483729982),(429,66527366406229),(430,32040223973969267557703684),(431,17046683769),(432,14020088513048997437500),(436,1335417),(438,314473948358577372546760015938),(439,4237604392511168465614293986215336967884095532),(440,15053020595190753755202),(441,923326993851793540),(442,1278073),(443,572025878461734967),(444,932334193106534532),(445,119860593524857),(448,1657384043480219689),(449,114358941220999),(450,15436030054),(453,11363685274753373151252),(456,169330495414325),(458,77078245480481431733387414),(459,1030089729150913121985339998212),(460,999903581418184846),(462,11437445226701668032534),(463,1441220604396478505),(465,1657384043480211504),(467,8560329707622524969126),(468,8560329696077518348423),(470,105015642783906),(471,563016477566214180),(472,114859316620748507757060116),(473,262463237855265752722788368388),(474,16040902799),(475,113949818819361076144414740),(479,21104030009140724628202379155176013868),(482,1153060608666992797),(487,37782953658532082238308398),(489,633892403171520873210995081276),(491,1535796199658266644),(493,1134962637206364201),(496,121509860581509),(498,1603350193733673028),(507,999919526551462030),(508,1531276106215890964),(509,6896326306411165735022234807320596),(510,4686036011203349512284),(512,1387177408398270484),(529,14832746653),(531,4612235513112969232461),(535,563000536660877332),(536,56494725384532895667503592563737272326),(539,626473226191728011716364353693),(544,572025880273715260),(545,1148539963320803478),(547,421971238626584755520611895132466763333638),(551,6004177620505584309317721861259305),(552,1855604551035363429),(553,846777896961876020),(557,8707854109071897763973),(560,77380661434359819607441570),(566,6267579042081335271672296522612780),(568,1697925782552551465),(570,841829452995864751357164568580),(571,1044962122311065735),(600,15385147574503235821645),(602,208915598770235),(611,2535563671855448907461402672087084),(620,138554371571884),(630,13503584176538181550126),(660,76775866388575340004229286),(667,8052849504588767952977013351006214),(676,15237573608719084118071),(679,1107989974287311011),(700,4686036001304657494064),(706,1139538264443338957),(713,66498520984134821182865528),(716,1842020080779714564),(717,9408884439714383716527),(719,140204712624285),(726,1769950938648330244),(729,1819524075560099884),(730,1823994134176776196),(731,3318039),(733,1720444885033345118),(737,3547445),(739,2435150371610964312068),(745,1751958533056086060),(746,1769972931565568044),(747,25994340335139282386731012),(752,3547417),(758,3252517),(760,30225949706237499448532996),(764,3252519),(771,3547433),(774,1783483730447679532),(776,1819512527466643500),(777,1842030525603495980),(781,14942340130748496445506),(782,218259904036963),(784,3416373),(785,68725651447861),(789,3383607),(793,3547447),(795,12416630825),(798,3547457),(808,3252551),(809,3318087),(813,14610298737421724516418),(820,3318097),(830,3449175),(834,3318109),(836,14315123785353289572356),(838,3318111),(847,80273342496852),(849,936844939492425864),(850,80273342496854),(853,3514711),(854,1616862093402497118),(858,1387177408666705956),(861,1711436586065633340),(866,13540387581146570522690),(867,999903581216825479),(873,3481969),(874,828762948495548566),(876,13577348634285194215472),(879,51177427936563469212387987540404125700),(880,51177427936563469212387987541813526534),(888,119860593524856),(889,68726255165481),(892,3416445),(898,1724939137671037008),(902,107598235323386772274356229),(914,435612606965043339685143058709363996901382),(915,855785096552456327),(927,108211478896886720403791879),(931,15906668685),(933,13208413748962578186278),(937,30226355566147163803279364),(943,1387137825308483604),(947,13208413748962577801223),(952,1612358492500041798),(953,4464580473187864035348),(962,1720444882952634415),(965,1711436585125765173),(981,1491011),(988,7748456756011550802067),(998,1026920778719633462),(1000,945862663279975253389777682526),(1004,80273342496888),(1008,175930249560109),(1026,119688268305299409180672066),(1036,1261055727171174407),(1044,1035927977974374454),(1048,1540282755446382614),(1049,14021056788617746849869),(1050,1720444882952806462),(1053,3416421),(1054,1387155418501308469),(1056,3383639),(1057,131401304367238),(1059,1720444884832018494),(1065,1396149973036736534),(1066,3383679),(1071,572025880273862718),(1075,1148519072331514006),(1076,1148519072331612310),(1077,3416405),(1079,37783433336941040001228877),(1081,1842018981268070406),(1084,3137857),(1088,1387155418165714980),(1090,262470492037476332793191841836),(1095,9408695262688423854230),(1104,7010591510958125162646),(1110,3383655),(1111,15384967400829514850324),(1114,1396185707164614694),(1115,1531305793096949828),(1117,4464580486932766097461),(1120,421967749342159458715783104809592705564676),(1124,1387141674270367780),(1130,886458763938104537795170590758),(1131,1396149973036736550),(1132,7674768858908179153032),(1136,89464348029142593159110694),(1138,210015244632123),(1140,1711437685778645084),(1141,1396185707164639270),(1142,1387177410411552821),(1144,1148555905367113890),(1146,208915598884909),(1147,1711436586065240109),(1155,114861087508177387602452557),(1163,9335097462319832473764),(1168,1148555359906676919),(1169,563016480653590596),(1174,1396146124611698710),(1175,1396161517908705302),(1176,140752388325521),(1178,7674638263315883761806),(1180,1720444885033271351),(1182,4686036011203080978492),(1184,13909313432329279291428),(1189,1148555359436914863),(1195,9194897448),(1204,33249445004553216239992870),(1206,4686036011203080994878),(1212,74355727132375417770549383),(1216,7674638254519052542072),(1224,999900284628361366),(1226,1711437685778513980),(1227,1071978770998018193),(1228,1720444885033402430),(1229,1130533264211607716),(1233,9445881522749001416894),(1235,421967749342159459622661963987299036446724),(1238,1139540462862303411),(1245,170428463505427),(1246,4464580466589988864008),(1247,4464580466589988847624),(1248,1531305792627163204),(1249,15301681193),(1251,2150170653798250262905154383044652),(1253,119860794368133),(1254,108202698242201285109932073),(1255,108202698242202934377373737),(1256,1612358492567167043),(1258,111225012782220763120140325),(1262,936845490053587077),(1269,1711437685778587708),(1278,97318457409577),(1280,13208337187768711176199),(1283,1148557009711120606),(1286,13134550210374026240036),(1296,1720444884026376251),(1297,224308828561485),(1300,119860593524822),(1302,13208332683068297371689),(1309,192422991355981),(1310,1720444885033402462),(1311,792713258406576263),(1314,1396172513025081391),(1319,1720444883556876350),(1321,13909236889828251312135),(1322,188022327394323),(1329,609136019573626447386241253544),(1333,1035925232349929606),(1337,1603340847884836900),(1339,1657381843852976176),(1343,66526158282805),(1344,1261055728110698504),(1347,544986138151632964),(1352,59243416400319521383055493),(1353,1148545463832297679),(1356,140754603065534),(1359,36875853429412795251048468),(1361,1720444884832075831),(1362,1396185707164639254),(1364,186922681524277),(1369,1441221703773904944),(1370,17114833079),(1372,1657385142991847465),(1374,175926021685289),(1376,1148518522240155798),(1378,9408875406123427233942),(1382,1139548160517439581),(1389,8523251547150365376678),(1391,38085074455495893286748226),(1393,7261830578286269596025549368918022),(1403,1468229559052197894),(1405,13134550210374361784388),(1409,1396163716931960851),(1416,1711436585126027349),(1418,115457101791187840623108118),(1420,2576128491667288936085707345477676),(1423,252559716987521837668862312452),(1429,262460819745340580137078677510),(1437,32039965719555534293139522),(1439,8707908163811694452869),(1442,1396163717401862197),(1444,89464347858003058472853540),(1447,1720444885033345086),(1449,1261054628464869384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2747164 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc0631086f90761 0x692194c3491399 0x3cc01641a5891a 0x69408787e6866b) (w 0x64429e86e30a8a 0x15143f181a50fce 0xb0a087c53d0dc6 0x14840964191800a)) (q (w 0x6961ba8740825b 0xace310886b0565 0x1ff20f6c13903d9 0xb3c16c8737078a) (w 0xb9e17386888587 0xb219cc32d1521 0x2ac13e435780da 0x2ac0bc437d84ca))) (q (q (w 0xe360ae817886ff 0x170c236870311ed 0x11c59543938a8a 0xb461688094808f) (w 0x8d4182854303dd 0x7a60f488f50986 0x1e043c180b50f19 0x8d617c878483df)) (q (w 0xeae03980c90221 0x4d20f5c1eb1191 0x16342ea850d0c9e 0x10c42943bd9442) (w 0x22dc0bc404391ae 0x21ac37c8022878b 0x82a011c1910796 0x10a40db420b881a)))) (q (q (q (w 0xf5602181e4836f 0x1f621ecc6ad0ee1 0x1b5413282ab08a6 0x7f439382010ede) (w 0x1ec06482c087bb 0xbe458c42c187ba 0x2d3c2dd81e311ca 0x23d4371885509ba)) (q (w 0x78e2a286e50df2 0x13744568855037d 0xf9e09581ee87bb 0x1ffa1b0c54706c1) (w 0x1ec21f8c7f1000a 0x1c6a1fac7af016a 0x1632002c719000a 0xacc37243ff8e0a))) (q (q (w 0x55e0ab81ee8567 0x1a0b9c52702e5 0x12ec3f2440d8932 0x70e0e181ee8823) (w 0x51e319814711ad 0xca621c8a2d0651 0x26fa1b6c38906d9 0x39e09f88e101ce)) (q (w 0x153c14f818104c9 0xca0c0c1fd0402 0x10ce156841780da 0x2b1221dc0b30221) (w 0x7f443444458402 0xdfa222c201088a 0xb2229c25104ca 0x14cc0fe818103be))))) (q (q (q (q (w 0xf0c21a41818616 0x114a0efc00d07c2 0x10ac54c81df09ea 0x9020efc0c90016) (w 0xa24048822b0066 0x2ac015816104a2 0x2ae064800b02f2 0x8ac0ee84170481)) (q (w 0x165405582650122 0xdf412840918016 0x32400580910306 0x2e215811703be) (w 0x1c6c391835b0e31 0xe403680918e3e 0x1f4088824d0676 0xa54005800d07c2))) (q (q (w 0x45c06481810402 0x14cc07080df005a 0x2e18584450856 0x47c13d80330121) (w 0xa7c53182a70446 0x60401680c90016 0x10ac18580e101be 0x69422285330402)) (q (w 0x8241be81e68017 0xe8c26d805305da 0x160425d82eb096a 0x14cc0f481ef046e) (w 0x1be436981ff0fca 0x2d41f386e50dd6 0x7bc097803108be 0x2c421580b3050a)))) (q (q (q (w 0xc407882010616 0xc2c05880b3050a 0x7bc01889c30402 0x2ad418582850666) (w 0x34219871a801b 0x4bc01681a50166 0x10ac18580b101be 0xb2006c00b0402)) (q (w 0x99405980f306fe 0x10ac098811d020a 0xc2c05881a71582 0x694005800d0402) (w 0x1c8c05a87188017 0xac351400d8e36 0x1a7c38c814f00e6 0xc606f80e1016a))) (q (q (w 0xac01781290019 0x38406f80310d4a 0x14ec18a89408057 0x10640b4849112da) (w 0x22844c8829d03de 0xac20184408063 0x99409b83ad0062 0x9bc1668333059e)) (q (w 0x80412b82af025a 0xe1428f851b057e 0xae005835f0a6a 0x38417f80b505d1) (w 0xba405a86a48063 0x3f41e381248073 0x12c0af81190022 0x147c28d82bf0532)))))) (q (q (q (q (q (w 0xf241c14011810a 0xeb403ec07700a7 0x3c0068011053a 0x32406380310072) (w 0x25e4092400f8056 0x1dc0e3869f01c2 0xae1008151014e 0x1cc13380330211)) (q (w 0xc416786ba8063 0x1a7c13c87e50067 0x56c07080df05d2 0x1b9437c802b075a) (w 0x23419985450a7a 0x56a015c2010eb2 0xccc1d685450066 0x9e413081510fe6))) (q (q (w 0xce3ae82010192 0xaac352804b0249 0x9dc1d6826500ee 0xcc17f815b0546) (w 0x14f43ae86e50df2 0xf24100802b016a 0x2c007835f001a 0x2241e48026801f)) (q (w 0x38410c802d004f 0x9ec04b402b81be 0xb04064827900e6 0x146c15f807b0372) (w 0x224015829f02fe 0xc2015c201060e 0x384132802d0192 0x3c015812f01be)))) (q (q (q (w 0x1c8a015c00f0e46 0xaac3ec4031801e 0xc1c1d6826502a2 0x9c3ec40338ede) (w 0x147c0ca8a6b0f72 0x56c154829d0582 0xaba013c0b30066 0xa7402480110452)) (q (w 0x7d4072401182b6 0x99415280ff126a 0x6e40088307075a 0x9c004808500ae) (w 0x3c01580310ede 0x32004c1a50402 0x3e0e780b300fa 0xd6400680770705))) (q (q (w 0x266c29180b3122e 0x10dc0ae84cf0152 0x7f410081d7001e 0x3e0d284150012) (w 0x1b8c26688550fa1 0x109405a853d1452 0x5f404684dd0832 0x3409383f102be)) (q (w 0x38412a83ad082a 0x8041d680b1044a 0x46407e80528023 0x440e7800d010a) (w 0xcd2008c3ad01c2 0x6a413e810d005e 0x4420a82550166 0x240fe800b001e))))) (q (q (q (q (w 0x432007c12f034a 0x46a008c0f3018e 0xde2013c11f0526 0x40404b838300da) (w 0x22c0db802701e6 0xdca013c3c90852 0x42c07981150362 0x10d403c81db0166)) (q (w 0x3440138423002a 0x169c09781a50792 0x34005800f0012 0x23a427e83528013) (w 0x10d41e984030626 0xe1c59d400b8772 0x9e0c887c0801f 0x642015c1910fd1))) (q (q (w 0x4c179402f8962 0xc616c83008027 0x45a019c4a90591 0x15140b34039885a) (w 0xde09e80368093 0x7ba025c23b03dd 0x128c0f74053893e 0x1f625081ee80af)) (q (w 0x7ba048c23903dd 0x1c40f740a98356 0x1ae03581ee80e3 0x7ba032c06503dd) (w 0x5540f7406980d2 0x2c60c281ee8157 0x7ba064c18b03dd 0x5640f740d18312)))) (q (q (q (w 0x1be03781ee81e3 0x65207ec1c103dd 0x6640b240ff8332 0x4160cc823c8203) (w 0x6b2084c4a90649 0x1162085c2dd03da 0x1444143410d82ae 0x1fba088c3450a7a)) (q (w 0x741354115821e 0x2d4a08bc0bf01da 0x27201fc767007e 0x1ae03a804b00d6) (w 0x72203ac089023d 0x89208cc0f1067a 0x92c135411b802e 0x114076411f8172))) (q (q (w 0x17c0d140418082 0x194c30186b70652 0x4ec26f82170506 0x10e425d820312d2) (w 0xbd411b848f02e2 0x324121404585e2 0xe1c56f412986a2 0x4c626e8392825b)) (q (w 0x36452281470e49 0x91c0cd80430632 0x170c319863d05ea 0x25616a8094828f) (w 0x53e1f683a507d5 0xebc31e81d5066d 0x14f437785c30d6a 0xe9a088c1110986))))))) (q (q (q (q (q (q (w 0x28fa0aac0d100a6 0xacc29f406580ca 0x18cc0b888d482b3 0x56e37188ad0dde) (w 0x5763d780070f61 0x204a0afc1cd06e1 0x21c00a4165844a 0x21e04c809b00f2)) (q (w 0x1ae20789cb00d5 0x17c204cc1190059 0x22bc20381f10892 0x188c01880c504da) (w 0x1bbc2e186e505b2 0x2ad40ae41198186 0x14ec08c83210666 0xccc2cf837482cf))) (q (q (w 0x59e0b382cf05b2 0x59a0bfc1190a79 0x2a420b3c385091a 0xc8c21a4181867a) (w 0x6bc21581f90307 0x83c0ea41858b4a 0xdea0c4c09504d2 0x27404d80790116)) (q (w 0x24841da80f480f3 0x12c04888f103ce 0x1c439a803900f2 0x14cc09787190792) (w 0x1e63d7830b0856 0x151c1f5814f0841 0x269c34980a10a1e 0x45c17880b90656)))) (q (q (q (w 0x2d142008a450e7e 0x1fbc03c80d7048e 0x1f043f48581030a 0x178431987e30fce) (w 0x1b9437c86ef0b86 0x14ec37188ad1082 0x59c3f3848d02ce 0x22e1978afa80f3)) (q (w 0x2c441d1836f0a15 0xcb429583c481eb 0x12e40b3c45d08ae 0x154413f81a48317) (w 0x24412841958b4a 0xe0c04280770136 0x2cc04c419980e2 0x15c03880130332))) (q (q (w 0x10ac1b4800d0792 0x2a4401641a786ea 0x1c400981990166 0xcb409b800d0792) (w 0x1fcc25d83e514e6 0xccc1ba842b034e 0x1b9441d8369032a 0x9fa0cac0070a76)) (q (w 0x6543fa41a78aa2 0xe120cac079000e 0x2620cac195091a 0x66421582e90026) (w 0x1c641e48071011a 0xce204cc0570eb2 0xba401689230156 0x2340cc80130fde))))) (q (q (q (q (w 0x1c6421583c900e2 0x2643f284390eb2 0x1cd40ca87e700f2 0x20a40ae4079832a) (w 0x2ae167818a8133 0x11820c5c0f103a5 0x16941058585063e 0x6540bf8332832b)) (q (w 0x2d4298843d1526 0x5fe097807900fa 0x10ac0e282bf0305 0x1544057820b06ea) (w 0x150408c83330b4a 0x1e40bf87f30926 0x13b2057c0b5025e 0x1bc01641198d8a))) (q (q (w 0x12c04e406980d2 0x324016406f80ee 0x3264a58250813b 0xb41288091052d) (w 0xf24038819900de 0x4bc006842b0026 0x10420bfc375015e 0x2dc01a803105c6)) (q (w 0x37c016807304be 0x18c037842302fa 0x1f41e480710246 0x4bc39a87190856) (w 0x170c55a87ef00f2 0x14f437286f90dde 0x46c3f1403582fe 0x60e0bf807908be)))) (q (q (q (w 0x1e2c2878a5303c9 0x12ec0a286bb0042 0x1b9437c86ef0b86 0xd1417382d90a7a) (w 0x294c28780a1048e 0x2e44968211163e 0x2d1409980d7017e 0x1be40c187ef0fc6)) (q (w 0x1bbc37286330b86 0xd43d782470a7a 0x1f043f4807908be 0x244115402182fe) (w 0x13c4058830d0112 0x10ec035802c806b 0x994025807700ca 0xd4215801304a2))) (q (q (w 0x1e40978719034a 0xb0a010c17f0042 0xbbc2828abd0972 0x8dc50389a309b6) (w 0x6241cf40658b4a 0x1d7c55a833305b2 0x1fdc2c080990186 0x18f405a83850922)) (q (w 0x1b8c45686ef0b86 0xcca035c0210a7a 0x1b7c20082cf0b3e 0xf400e81391182) (w 0x2914150810706ea 0x1ac1238171073a 0x8dc31986070b86 0x1f143fb853d0dde)))))) (q (q (q (q (q (w 0xf601080b5070a 0x1ae21e849d0b09 0x266c56d84731241 0xcb41228137076e) (w 0x9b425c82ef07ea 0x10043f988af04d2 0xf6c16c8031066e 0x1b4c21580650666)) (q (w 0x1b94375863d0b86 0x41406185410dde 0x8424c840d046e 0xeea01ec03d0a62) (w 0x93c23a40658746 0x17c07480eb0516 0x181c31982a100c2 0x1504372886b0dde))) (q (q (w 0x3d202fc1710932 0xa84270801d0066 0x181c11b815b020e 0x1b4c37286f910d6) (w 0x1bbc31e87e10dd6 0x2af416984990a82 0x126429c86ef0c7a 0xce053838c803b)) (q (w 0x32203cc0b30325 0x2cc016817302a2 0x2862d281a68133 0x58405cc06d0301) (w 0x17c074892e817f 0x1bbc30386330542 0x17e0b884990a72 0x2cc01682590065)))) (q (q (q (w 0x11fc278835104a2 0x1274172853108f6 0x243d84033887a 0x32601e8021081a) (w 0x10f4019849d089d 0x68c0a6819e81d3 0x3d432d816b0bda 0xdd207acb110746)) (q (w 0x17a050c3330142 0x11611b840d008a 0xe8c28288330231 0x1fca02fc2370702) (w 0x3a625c84bb01d2 0xbd402287f500be 0x4bc2c08abd06c2 0x1be443582370f8a))) (q (q (w 0x1fdc05083750dca 0x18f430386eb0da6 0xf4064853b0dde 0x1160108499081a) (w 0x20cc32d853701e9 0x8dc58883810746 0x1fd404c803b01d2 0xb6c169801d1376)) (q (w 0x4c02282cf0626 0x10ac0508375001a 0x21ac37c86d30c6e 0x1b9437586330c0e) (w 0x324140853b0dde 0x10343e287f7046e 0xf4010812f0932 0x10b407b82ac803b))))) (q (q (q (q (w 0x740c287ee8077 0x61c53b89c6807b 0xdc34680cb1476 0xebc0a382f1042e) (w 0x18f424c82d9073e 0xde123830f0c66 0x3343278af707d9 0x85444785ad1572)) (q (w 0x75412285170496 0x25440c81890ee6 0x170c2f084990b02 0x1b4c37188ad1082) (w 0x41423882d90dd6 0x1bbc31e839f05de 0x2e401640458256 0xa7c433825d01c2))) (q (q (w 0x2dc07581a302d2 0x126409b813d008a 0xbbc08285330c0e 0x4ac377863d073e) (w 0x1145a48110808b 0xe7c3f287350e32 0x1f043f485810de6 0x1bbc303863d0932)) (q (w 0x843f1803d0256 0x160401b801d0f5e 0x1bbc2e187c10fd2 0x1b8c42086e50df2) (w 0xf409586eb0da6 0x8dc010801d0fc6 0x4b41f540378042 0x151c1c083a30ada)))) (q (q (q (w 0xb6c47a84c30a1e 0x243d74045846e 0x2a0201bc037003a 0xd2a00dc0610036) (w 0xae40658a5514ee 0xbc411b817102de 0x35c02282170ca6 0x26f40c685b480bf)) (q (w 0x18cc10b805f1606 0x1bac36980d7008a 0x1b9437c86e31082 0x178430382370036) (w 0x36c24c812b0dde 0x126411b80450036 0x1bbc30385e10c66 0x1b8c42086e50df2))) (q (q (w 0x35c09586eb0da6 0x1f043f48581006e 0x8400e87e3007a 0x162c0a585908037) (w 0x66c02183b2803b 0x8631980fb05ee 0x9b402c802506b9 0x5201bc621115e)) (q (w 0xffa01ec3c1078e 0x13941df404389ba 0x17e09781e6808b 0x992030c12f11e1) (w 0x4bc13a4095825e 0x28609782b48133 0x5f205cc12f04a1 0x4bc18240c9825e)))))))) (q (q (q (q (q (q (q (w 0xce09780328197 0x269a01dc12f0075 0x18cc2e189bb0722 0x10741ec40db848e) (w 0xe5a070c5450686 0x15e42d980370286 0x9a4136815f0496 0x30c16c81310722)) (q (w 0xde1b8861b0796 0x19ec498841903e5 0x30c40b80310e46 0x3a63f687fb0796) (w 0x57c0848879066d 0x18742d98a9f0492 0xdc07484bb0986 0x101c20288050c36))) (q (q (w 0x1f5c3f680c30796 0x169c2a28403102e 0x1fec41282d90abe 0x943a940378622) (w 0x20c4457826d07d2 0x1aec3f680c30796 0x1c2438586f90cfa 0x138c20e8393147a)) (q (w 0xb642a2803706ca 0x209440b87d70622 0x188c3f640378ff6 0xe6a01bc0370622) (w 0x11ea03fc07f09a2 0x14e21e80d100a6 0x33406b808f0239 0x210456f8830811f)))) (q (q (q (w 0x23b40ec861f0686 0x182074c19105b2 0x22422d892103f6 0x6cc04b86f1076a) (w 0x54c14b806d00e6 0xc2c01c87230646 0x204407487bb0a66 0x101c2c088170fae)) (q (w 0x1d042158403080a 0x1b63fd81910c46 0x3b400f814f06b9 0xc41ef85dd0cf6) (w 0x101c1e580c307ae 0x7e0c88623080a 0x32422e80f100f5 0x5544ab806f06aa))) (q (q (w 0x27f2039c49d0e46 0x1ec4c0833d167e 0x1bc408e855701f2 0x12e403982630206) (w 0x201c24e859b003e 0xc2c31187410806 0x644391812300c6 0x205c22f820d0f76)) (q (w 0xb841f7401f8ff6 0xd8c11683410a0e 0x136c06f832d1302 0x3241ef867b0d9e) (w 0xf5c01880610142 0x1f44ab806f006a 0xf2400f86f30976 0x117c10687bb0e46))))) (q (q (q (q (w 0x160440b87d700da 0x101420383cb0186 0x64431187410856 0x1664103401f8ff6) (w 0xb44c080190126 0x88c02880ff0152 0xe542938205111e 0x23c07988170fae)) (q (w 0x1eec18581210a66 0x1fa00cc0cd01ae 0x17c01686f1067a 0x10f42cd84771526) (w 0x1bc0644035893a 0x201c37980690e46 0x3dc1918019006a 0x23c22187bb01e6))) (q (q (w 0x10ac00f80cd01ae 0x100c2028407006e 0x1fb40c886230e82 0xd4442140198ff6) (w 0x2a4c049847b08fe 0x7e298849d087a 0x1b8201ac4230b25 0x14d402940378092)) (q (w 0x1cd4046871880a3 0xc5c15e883480c3 0x22ec1ef83e30626 0x82034c0c30032) (w 0x863198aa5019e 0x9b2036caa90f81 0x11a2039c83d0636 0xa2023c467008e)))) (q (q (q (w 0x42c0d685b3071e 0x1bbc30380a3127a 0x1b8c42086e50df2 0xa616c80190a7a) (w 0x1fba010c19d0041 0x2043de407b80c2 0xb741c583b080ff 0xb5c0f58ab28103)) (q (w 0x784032850a811b 0xbdc1ea88ea80cb 0x1ec402887f2811f 0x24e038871a80a3) (w 0xc4c18a89d504d9 0xeec147854b0b1e 0x1a410d808b0c36 0x136c27180510fc6))) (q (q (w 0x20ec43586ef0b86 0x1b4c37188550dca 0x640b285410dd6 0xd941d0827280a3) (w 0x1a603d83f9083e 0x102c53b831702b1 0x86c04583f90c36 0x14400e806900f6)) (q (w 0x19ac347869d011e 0x18cc16886130c22 0x20ec43586ef0b86 0x1b4c37188550dca) (w 0x14600c85410dd6 0x14602880c30fc5 0x64034c01b0ffd 0x1f8c05783f080f7)))))) (q (q (q (q (q (w 0x64028808b8ffa 0x29dc1b6825280a3 0x139411a82f90a12 0x62047c231045e) (w 0x1b4c028808f0116 0x150437186eb10aa 0x70a028c7f70032 0x8fc0b481370126)) (q (w 0x22e14088eb1102 0x1c6c20c810300e9 0xd3426d8227003a 0xe9c02984770a52) (w 0x170c2c0843d00d6 0x14f437188550dde 0x14d406880c30032 0x1f8c04587b10612))) (q (q (w 0x1bbc39b86330b86 0x643fa84850a7a 0x1ec3fe832700a2 0x7408d8332803b) (w 0x1fcc09b8162803b 0x22bc02c826d065a 0x1b942e187e30186 0xb5c00c853d0dde)) (q (w 0xccc0b2801d002e 0x91c2e18020803b 0x20d2010c2810f56 0x107c1fd8517009a) (w 0x39c032836506ce 0x1834334868d0bf2 0x126411b808f0c22 0x2154372886b0c0e)))) (q (q (q (w 0x1fdc37586d30dc6 0x14f437785c305a2 0x136061875f0032 0x5c3fb80210039) (w 0x6429e86ef02ca 0x8402687e28043 0x7429e86ef0b86 0x640b280170f8a)) (q (w 0x6400b8068803b 0x5e1998165003a 0xfc200ec02b0fed 0xfc3a540218036) (w 0xae00c80c30082 0x13ac0b682f9037d 0x1434181403f8922 0x1fdc55183bd0b22))) (q (q (w 0x13a41a4404d85ee 0x1454023c04715c6 0xc00080dd022e 0x194c2db88ad0bc2) (w 0xb442ea85f70c22 0x1b8c3fb86ef0b86 0x11aa001c0190a76 0x1060208a0105fa)) (q (w 0x3bc28a824b0b6a 0x18442e985e90006 0x1b8c3fb88ad0bc2 0x14ec37785c305a2) (w 0x171c07640038032 0x92c0a180410bae 0xb5c3b9826d0a2a 0x1bbc2e185e10006))))) (q (q (q (q (w 0x6429d86e3115a 0x184432980468007 0x1a52020c5d50bee 0xe9409a841f0ca2) (w 0x1644286854b08ce 0x22b427582f90b1a 0x6429d86e310aa 0xf3420f8834808f)) (q (w 0x94274868d07be 0x220406d804d0c22 0x21ac31e82f7011a 0x21543fb88ad0dca) (w 0xe4406180470dc6 0x6429d86ef0b86 0xb4402c8040809b 0x1b8c45686ef0b86))) (q (q (w 0xac21c80190a76 0x30c02680470006 0x22b400e8061016a 0x14ec37786e30bc2) (w 0x6424680170032 0x9c3e24003802e 0x1b641c48064804f 0x124411b84dd0576)) (q (w 0xac08f85b48083 0x10409f84390e1a 0xe443af86110cd2 0xfc00e80610186) (w 0x20ec45688550da6 0x1b8c37585e10b86 0x124429d86ef0dca 0x6400b80270006)))) (q (q (q (w 0xc01080188007 0x19c04340038666 0x1fc200bc9dd005a 0x170c040401d8036) (w 0x8637286f90dde 0x1741f480d50695 0x9e1b5841b07a2 0x102406180c500e5)) (q (w 0x13043298685004e 0x27ac0d680a511ee 0xb642a280490882 0x210437785c30c7a) (w 0x1be415886e310aa 0x9e00c853d0dca 0x64015c0b50039 0x27440f14027804e))) (q (q (w 0x1be415886e3115a 0x7400c848d0dca 0x6429e802706b6 0x30c3f180278006) (w 0x11240248072807f 0xc4457885504da 0x843fb863d0b86 0x31437786e50dc6)) (q (w 0x1f8c00c82d90a7a 0x1a4001803f004e 0x682013c019004e 0x1242638499046e) (w 0x18f42e1885505a2 0x1bbc37180210fee 0x30c29e8a7f085e 0x9c3f182d90032))))))) (q (q (q (q (q (q (w 0xb6401b40218006 0x170c2f0863d1032 0x23dc37188550dde 0x6429e86e50df2) (w 0x3ac01440318a8a 0x1b401880190932 0x1b9405a87e910d6 0x9c01080190a7a)) (q (w 0xac03d80038006 0x5a001c0190006 0x147c15f4017807a 0x101c20282fa8033) (w 0x9e17b81f68043 0x22014c3cf0701 0x2b340b340098006 0x2ac474402b8006))) (q (q (w 0x272018c003132a 0x5c41ee40378316 0xc05f403f85ee 0x11e03383568083) (w 0xd3c4cb821f0171 0x76c092801500ee 0x1260018013008e 0x12405980410059)) (q (w 0xf40018013002e 0xf600180a6802f 0x5e2020c00301c9 0xc12c404d8006) (w 0x14e001814880a3 0x95202cc0030441 0xc04a405d8006 0x196001809880c3)))) (q (q (q (w 0xa6a035c0030171 0xc16f406d8006 0x1d600180ac80e7 0x4a03dc003018d) (w 0xc05940138006 0x21e00183aa8103 0x432045c003032d 0xc0ab408d8006)) (q (w 0x460018010811f 0x1e2049c00302cd 0xc01d40798006 0xe00180328077) (w 0x21cc4188a2304b5 0x21ac35580c10176 0x18c40de8343068e 0x35c14681cb0c5a))) (q (q (w 0x84018403382e2 0x21ac37c88550956 0x14f437286e310be 0x8617b87ab021e) (w 0x6f4435802f0861 0x72c14683470c5a 0x1ec045402f81ae 0x23c058803700be)) (q (w 0x16b443983308063 0xb2c20f86930d3a 0x143c2a58467074a 0x26ec52780d30a1a) (w 0x1bbc3198b150b1a 0x215445686e510d6 0x1ee26e85410dc6 0x5ac12985111169))))) (q (q (q (q (w 0x22e42a862b05ee 0x2563f182330229 0x16c26d80cd02ed 0x9c43fa83510252) (w 0xdd401580810972 0x19402c8555009a 0x8b4048804b00be 0x21ac02b808f01fa)) (q (w 0x1c437586d30dca 0xae05a853d000a 0x19419689c10099 0x1fd421e80b1011a) (w 0x9142888517108e 0x21540158169116a 0x1b8c199863310d6 0x14f401086ef0dca))) (q (q (w 0x25405a82f700ae 0x2d3c05e4021811e 0xd042a282f71546 0xae17b8855058e) (w 0x104c03084d90125 0x24c4048804b0806 0x19b44ab800d01fa 0x169c02b808f0056)) (q (w 0x10643a085810abe 0x1fec18880d706ee 0x2dc02880748057 0x6f421e80370062) (w 0x5a4017828d1022 0xddc3a0841d0056 0x205c06b805705ee 0x15143d5843f0ff6)))) (q (q (q (w 0x8601087ed0622 0x27f2015c2330665 0x2141a8809b031e 0xdd41e4807900ce) (w 0xccc0368637000a 0x1bbc31e8abd059e 0x1fd424e843d05ee 0x126429d86e3007e)) (q (w 0x1604a80b50042 0x11541e6832d150d 0x1142b284b9079e 0xd4c0d087e105a6) (w 0x10f424e80050a8a 0xfc0458abd0fea 0x1b94371863d0df2 0x14ec17b82370dde))) (q (q (w 0x126404a80b50fee 0x84a002c0210f56 0xb6c011862d0bba 0x3449882b70806) (w 0xddc20c841b083a 0x160421f85a701ae 0x1fec40b82f70abe 0x143f683110a8a)) (q (w 0x743f640058042 0x8603487fa803b 0x8741fb4023800a 0x5c4c0806b0196) (w 0xf24215801300de 0x6944128957001a 0x8c002801d016a 0xbe00d835e8047)))))) (q (q (q (q (q (w 0x5c2ab80190071 0xcc0d282ef001a 0xc4440b87ab087e 0x2094215801d0ff6) (w 0x8c002802f1022 0x5d402780e28033 0x5e00b801307ee 0x7c090839900a9)) (q (w 0x6f200bc42b002e 0xa3401e8593016e 0x108c00b82ef0196 0x12740018a9302d2) (w 0x209440b87ab087e 0xbc3fd80d7003a 0x1d040028019087a 0x1eea001c005005e))) (q (q (w 0xe004800307ea 0x2662002c1010081 0x2154163828d013e 0xcfc1d440178c56) (w 0x44043802d03b6 0x1f439b805d082a 0xf243f1807b0fea 0x1ff43fd84930e36)) (q (w 0xbdc3fb87f30f8a 0xc5c28540118006 0x20ec37c86d3120e 0x1bac16982db110a) (w 0xfcc27284e30dca 0xd4c1fe853b02f6 0x1f143fd849312da 0x4425d82f70fee)))) (q (q (q (w 0x12008c0030fe6 0x4943a38077135a 0xf240238087005a 0x16001841500e6) (w 0xe041f98283001d 0x6843f081d105a6 0x143fe84bb12da 0x1b4c55e82cf0e6e)) (q (w 0x1bac31e86f90116 0x1c6c37786e50dc6 0x12543fd853b0c6e 0x1ec417b8011046e) (w 0xc3fb87f30f8a 0x17a402940058012 0x2403f400f8ba6 0x4401580048023))) (q (q (w 0x145400084468023 0xa44506844b001e 0x2c64319883b0df2 0x1bbc37284ab09ca) (w 0xd4c4b682d305b6 0x124c1fe817b0a76 0x9c2a280050976 0x44a000c2f70022)) (q (w 0x14000880100fa 0xc17b8011004e 0xb4c00580288003 0x18f437c86d3157a) (w 0x68427284190836 0x25b437786e50dd6 0x1264095823706a6 0x169c00282f70002))))) (q (q (q (q (w 0x62c080110abe 0x1eac00087cd02b9 0x201c000c0090006 0x942d6400b8006) (w 0x3641f2844d0cca 0x21bc319883b0776 0x2a8c02187110e12 0x38425d854505ee)) (q (w 0x6d41a3843909ba 0x24c2007c487000a 0x1064006801708a2 0x3c408837700fa) (w 0x169c41182f701ae 0x160409387bb100e 0xc3d58001000a 0x24e42138b18801f))) (q (q (w 0x139427182830e12 0xbdc18e808305b6 0xf2c3d588170f76 0x12ec11b82c50a8a) (w 0x424a87ed0322 0x6007800b000a 0x3dc21286c707ed 0x60048000800b)) (q (w 0x2604037809100d5 0x1c8c4ab83c90026 0x1d0400088250856 0x6c000835e8017) (w 0x1ac0308034801f 0x2a008c001104a 0xc4e1800b801e 0x5e000801c801f)))) (q (q (q (w 0x202c24b80070041 0x2c00b8001104a 0x6ec4e740078006 0x180c35b8b030346) (w 0x504141860d0c5a 0x138426f82030276 0x12ec21c817112d2 0x3e00b800b001e)) (q (w 0x3c25a85490ded 0x12ec11b83cb0872 0x52005c0170016 0x4401d808911b2) (w 0x1dc065400f8036 0x2040248125000a 0x18c0238981001e 0x10ac00683c90026))) (q (w 0x1eec0058811034a 0x8440387d7102e 0xc000801b0622 0x70012) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h56 h58 h59 h64 h79 h100 h108 h112 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u112 (R u108 (R u100 Z2254 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2260 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2266 100) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2747164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4141,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),Z2325,Z3508⟩,⟨(R Z296 u69 69),Z1341,Z2645,Z3722⟩,⟨Z706,(R u79 Z1591 79),(R u56 Z2866 56),Z3878⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),Z3211,(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4161,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1166 85),(R (R Z2406 u15 15) u48 48),Z3564⟩,⟨(R u1 Z408 1),Z1390,(R u100 Z2683 100),Z3765⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 (R u1 Z1677 1) 37),(R u121 Z2938 121),(R Z3913 u8 8)⟩,⟨(R Z1013 u28 28),(R u37 Z1960 37),Z3262,Z4044⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1233 u96 96) u120 120),Z2547,Z3632⟩,⟨(R u12 Z474 12),(R u85 Z1481 85),(R u56 Z2767 56),Z3816⟩,⟨Z899,Z1765,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R (R Z3958 u14 14) u124 124)⟩,⟨Z1038,(R u112 Z2046 112),Z3337,(R Z4081 u106 106)⟩⟩,⟨⟨(R u12 Z155 12),Z1293,Z2606,Z3670⟩,⟨(R u79 Z555 79),Z1533,(R u56 Z2813 56),Z3854⟩,⟨Z929,(R u108 (R u100 Z1864 100) 108),Z3166,Z4002⟩,⟨(R u85 Z1066 85),(R Z2142 u58 58),Z3439,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R (R Z2351 u14 14) u48 48),Z3517⟩,⟨(R u79 Z334 79),(R (R Z1364 u28 28) u59 59),Z2649,Z3745⟩,⟨(R Z718 u80 80),Z1597,(R (R u56 Z2884 56) u64 64),Z3882⟩,⟨Z971,(R u37 Z1908 37),Z3231,Z4028⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1171 85),(R u112 (R u79 Z2417 79) 112),Z3570⟩,⟨(R u65 Z434 65),Z1422,(R u37 (R u21 Z2710 21) 37),Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R u121 Z2942 121),(R Z3941 u14 14)⟩,⟨Z1017,(R u37 Z1971 37),Z3317,Z4049⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),Z2560,Z3639⟩,⟨Z502,(R u85 Z1490 85),Z2771,Z3823⟩,⟨Z904,(R Z1787 u36 36),(R u57 Z3112 57),Z3982⟩,⟨(R u21 Z1044 21),(R u112 (R u100 Z2055 100) 112),Z3352,Z4087⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1311 u28 28) u58 58),(R Z2616 u59 59),Z3694⟩,⟨(R u16 (R u12 Z570 12) 16),Z1545,Z2823,Z3861⟩,⟨Z936,(R u37 Z1876 37),(R (R Z3181 u58 58) u64 64),Z4007⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),Z3488,(R Z4118 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4151 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),(R u112 Z2369 112),Z3524⟩,⟨(R u79 Z346 79),Z1372,Z2656,Z3750⟩,⟨(R Z723 u80 80),(R u32 Z1608 32),(R u57 Z2925 57),Z3886⟩,⟨Z982,(R u101 Z1934 101),(R (R Z3236 u59 59) u64 64),Z4033⟩⟩,⟨⟨(R u65 Z68 65),(R u56 (R u32 Z1191 32) 56),(R u112 Z2464 112),Z3578⟩,⟨(R u65 Z447 65),Z1447,(R u101 (R u85 Z2736 85) 101),Z3782⟩,⟨(R u85 (R u65 Z868 65) 85),Z1730,(R u121 Z3036 121),(R Z3945 u14 14)⟩,⟨Z1023,(R u101 Z1996 101),Z3322,(R Z4055 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1254 57),(R Z2566 u58 58),Z3645⟩,⟨(R u12 Z516 12),(R u32 Z1501 32),Z2798,Z3828⟩,⟨Z921,(R u100 Z1801 100),(R u121 Z3132 121),Z3986⟩,⟨(R u21 Z1052 21),(R u57 Z2076 57),Z3403,Z4092⟩⟩,⟨⟨(R u100 Z186 100),Z1326,Z2626,Z3710⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 Z1554 32),Z2850,Z3866⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),Z3193,Z4013⟩,⟨(R u21 Z1083 21),Z2276,Z3495,(R Z4123 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4157 u124 124),Z35,Z35⟩,(R u85 Z1156 85),Z2382,Z3559⟩,⟨(R Z403 u80 80),Z1385,(R u56 Z2665 56),Z3755⟩,⟨(R (R u79 Z771 79) u80 80),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3907 u8 8) u106 106)⟩,⟨Z989,(R u101 Z1941 101),Z3258,(R Z4039 u106 106)⟩⟩,⟨⟨Z87,Z1214,(R u57 Z2490 57),Z3614⟩,⟨(R u12 Z462 12),(R u21 Z1458 21),Z2753,Z3787⟩,⟨Z894,(R u100 Z1750 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3953 u14 14)⟩,⟨Z1032,Z2011,Z3327,Z4060⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),(R Z2591 u122 122),Z3663⟩,⟨Z528,(R u32 Z1513 32),(R Z2803 u120 120),Z3833⟩,⟨Z925,(R u100 Z1856 100),(R u121 Z3144 121),(R Z3996 u106 106)⟩,⟨(R u85 Z1061 85),Z2135,Z3428,(R Z4098 u124 124)⟩⟩,⟨⟨Z288,(R Z1337 u122 122),Z2641,Z3716⟩,⟨Z651,(R u32 Z1562 32),(R Z2855 u120 120),Z3874⟩,⟨Z957,(R u101 Z1894 101),(R Z3206 u122 122),Z4017⟩,⟨(R u85 Z1105 85),(R u37 Z2287 37),Z3501,(R Z4128 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),Z2329,Z3509⟩,⟨(R Z298 u69 69),Z1352,Z2646,Z3724⟩,⟨Z714,Z1592,(R (R u56 Z2880 56) u64 64),Z3879⟩,⟨Z968,Z1905,Z3225,(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4165 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1167 85),(R u112 Z2411 112),Z3566⟩,⟨(R u1 Z414 1),Z1391,(R u100 Z2689 100),Z3769⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1678 1) 37),(R u121 Z2939 121),(R (R Z3915 u8 8) u124 124)⟩,⟨(R Z1014 u28 28),(R u37 Z1961 37),Z3263,Z4045⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1234 u96 96) u120 120),Z2548,Z3633⟩,⟨(R u12 Z475 12),(R u85 Z1482 85),(R u56 Z2768 56),Z3817⟩,⟨Z900,Z1782,Z3105,(R Z3959 u14 14)⟩,⟨Z1039,(R u112 (R u100 Z2048 100) 112),Z3339,(R Z4082 u106 106)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1296,Z2610,Z3689⟩,⟨(R (R Z562 u76 76) u107 107),Z1536,(R u56 Z2814 56),Z3858⟩,⟨Z930,(R u100 Z1867 100),Z3178,Z4003⟩,⟨(R u85 Z1068 85),(R (R Z2143 u44 44) u58 58),Z3443,(R (R Z4114 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),(R (R Z2353 u14 14) u48 48),Z3519⟩,⟨(R u79 Z335 79),(R (R Z1365 u28 28) u59 59),Z2651,Z3746⟩,⟨(R Z719 u80 80),(R u79 Z1598 79),(R (R u56 Z2885 56) u64 64),Z3883⟩,⟨Z972,(R u37 Z1910 37),(R (R Z3232 u59 59) u64 64),Z4029⟩⟩,⟨⟨(R u65 Z64 65),Z1180,(R u112 (R u79 Z2418 79) 112),Z3572⟩,⟨(R u65 Z437 65),(R (R (R Z1443 u76 76) u96 96) u124 124),(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),(R u121 Z2943 121),(R Z3942 u14 14)⟩,⟨Z1020,(R u37 Z1972 37),Z3318,Z4051⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R Z2562 u58 58),Z3641⟩,⟨(R (R Z509 u76 76) u106 106),(R u85 Z1493 85),Z2778,Z3825⟩,⟨Z906,(R Z1788 u36 36),(R u57 Z3117 57),Z3983⟩,⟨(R u21 Z1046 21),(R u57 Z2067 57),Z3353,Z4088⟩⟩,⟨⟨Z179,(R (R Z1312 u28 28) u58 58),(R Z2618 u59 59),Z3696⟩,⟨(R u16 (R u12 Z576 12) 16),Z1546,Z2824,Z3862⟩,⟨Z941,(R u37 Z1879 37),(R Z3183 u58 58),Z4008⟩,⟨(R u21 Z1077 21),(R (R Z2193 u44 44) u59 59),Z3489,(R Z4119 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),(R u112 Z2370 112),Z3525⟩,⟨(R Z349 u69 69),Z1373,(R u56 Z2658 56),Z3752⟩,⟨(R u79 Z761 79),(R u32 (R u16 Z1609 16) 32),(R u57 Z2926 57),(R Z3900 u8 8)⟩,⟨Z983,(R u101 Z1937 101),(R Z3237 u59 59),Z4034⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1193 32),(R u112 (R u108 Z2466 108) 112),Z3579⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),(R u101 (R u85 Z2742 85) 101),Z3783⟩,⟨(R u85 (R u65 Z873 65) 85),Z1732,(R u121 Z3038 121),(R Z3947 u14 14)⟩,⟨Z1024,(R u101 Z1997 101),Z3323,Z4057⟩⟩,⟨⟨(R u65 Z127 65),Z1256,(R Z2567 u58 58),Z3649⟩,⟨(R u12 Z520 12),(R u32 Z1504 32),Z2799,Z3829⟩,⟨Z922,(R Z1817 u107 107),(R u121 Z3137 121),Z3990⟩,⟨(R u21 Z1057 21),(R u57 Z2080 57),Z3408,Z4093⟩⟩,⟨⟨Z284,Z1328,Z2627,Z3712⟩,⟨(R u79 Z645 79),(R u32 Z1557 32),Z2851,Z3868⟩,⟨Z946,(R u101 Z1890 101),Z3199,Z4014⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),Z3496,(R Z4125 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4158,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),Z2394,Z3560⟩,⟨(R Z404 u80 80),Z1387,(R Z2671 u36 36),Z3756⟩,⟨(R (R u79 Z772 79) u80 80),Z1659,(R u121 Z2935 121),(R (R Z3908 u8 8) u107 107)⟩,⟨Z990,Z1957,Z3259,(R Z4040 u107 107)⟩⟩,⟨⟨Z88,Z1220,Z2511,Z3615⟩,⟨(R u12 Z463 12),(R u21 Z1461 21),(R u56 Z2764 56),Z3789⟩,⟨Z896,(R u100 Z1751 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z3954 u14 14)⟩,⟨Z1033,(R (R (R Z2033 u8 8) u36 36) u48 48),Z3328,(R Z4062 u124 124)⟩⟩,⟨⟨Z139,(R u121 Z1274 121),(R Z2592 u122 122),Z3665⟩,⟨Z532,(R u32 Z1515 32),Z2806,Z3835⟩,⟨Z926,(R u108 (R u100 Z1858 100) 108),(R u121 Z3150 121),(R Z3997 u107 107)⟩,⟨(R u85 Z1062 85),(R (R Z2138 u44 44) u58 58),Z3432,Z4099⟩⟩,⟨⟨Z290,(R Z1338 u122 122),Z2642,Z3718⟩,⟨(R u79 Z656 79),Z1566,(R Z2856 u120 120),Z3875⟩,⟨Z959,(R u101 Z1895 101),(R Z3207 u122 122),Z4018⟩,⟨(R u85 Z1106 85),(R u37 Z2290 37),Z3503,(R (R Z4130 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4143,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),Z2335,Z3512⟩,⟨(R u79 Z331 79),Z1358,Z2647,Z3733⟩,⟨Z715,(R u79 Z1595 79),(R (R u56 Z2881 56) u64 64),Z3880⟩,⟨Z969,(R u37 Z1906 37),Z3226,Z4026⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4166 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1168 85),(R u112 (R u79 Z2412 79) 112),Z3568⟩,⟨(R u1 Z420 1),Z1392,(R (R Z2695 u120 120) u124 124),Z3773⟩,⟨Z830,(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),(R Z3916 u8 8)⟩,⟨(R Z1015 u28 28),(R u37 Z1969 37),(R u112 Z3293 112),(R Z4047 u124 124)⟩⟩,⟨⟨(R u1 Z103 1),Z1235,Z2551,Z3635⟩,⟨Z479,(R u85 Z1487 85),(R u56 Z2769 56),Z3820⟩,⟨Z901,Z1783,(R u57 Z3106 57),(R Z3960 u14 14)⟩,⟨Z1040,(R u100 Z2050 100),Z3341,(R Z4083 u107 107)⟩⟩,⟨⟨Z173,Z1305,Z2613,Z3690⟩,⟨(R u16 (R u12 Z566 12) 16),Z1543,(R u56 Z2815 56),Z3859⟩,⟨Z932,(R u37 Z1873 37),(R (R Z3179 u58 58) u64 64),Z4004⟩,⟨(R u85 Z1073 85),Z2181,Z3445,(R Z4116 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R u112 Z2358 112),Z3521⟩,⟨(R u79 Z343 79),(R (R Z1366 u28 28) u59 59),(R u56 Z2652 56),Z3747⟩,⟨(R Z720 u80 80),(R u79 Z1599 79),(R u57 Z2923 57),Z3884⟩,⟨Z980,(R u37 Z1911 37),(R (R Z3233 u59 59) u64 64),(R Z4031 u124 124)⟩⟩,⟨⟨(R u65 Z66 65),Z1182,(R u79 Z2424 79),Z3574⟩,⟨(R u65 Z441 65),(R (R (R Z1445 u76 76) u96 96) u124 124),(R u37 (R u21 Z2719 21) 37),Z3778⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R u121 Z2944 121),(R Z3943 u14 14)⟩,⟨Z1021,(R u37 Z1973 37),Z3319,Z4052⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),(R Z2563 u58 58),Z3642⟩,⟨Z512,Z1496,Z2796,Z3826⟩,⟨Z908,(R u100 Z1797 100),(R u57 Z3118 57),Z3984⟩,⟨(R u21 Z1048 21),(R u57 Z2070 57),Z3359,Z4090⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1314 u28 28) u58 58),(R Z2619 u59 59),Z3707⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1548 u96 96),Z2832,Z3863⟩,⟨Z943,(R u37 Z1880 37),(R (R Z3184 u58 58) u64 64),(R Z4011 u124 124)⟩,⟨(R u21 Z1080 21),(R (R Z2194 u44 44) u59 59),Z3491,(R (R Z4121 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),(R u112 Z2371 112),Z3543⟩,⟨(R Z400 u80 80),Z1375,(R u56 Z2660 56),Z3753⟩,⟨(R u79 Z765 79),(R u32 (R u16 Z1614 16) 32),(R u57 Z2927 57),(R Z3901 u8 8)⟩,⟨Z985,(R u101 Z1938 101),Z3239,Z4036⟩⟩,⟨⟨(R u65 Z70 65),(R u56 (R u32 Z1197 32) 56),(R u112 (R Z2485 u80 80) 112),Z3610⟩,⟨Z455,(R u21 Z1452 21),(R u101 (R u85 Z2745 85) 101),Z3784⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1734 u36 36),(R u121 Z3040 121),(R (R Z3950 u14 14) u106 106)⟩,⟨Z1026,(R u101 Z2000 101),Z3325,Z4058⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),(R Z2588 u122 122),Z3651⟩,⟨(R u12 Z521 12),Z1507,(R Z2801 u120 120),Z3830⟩,⟨Z923,(R u108 (R u100 Z1846 100) 108),(R u121 Z3138 121),Z3991⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2109 121),Z3410,Z4094⟩⟩,⟨⟨Z285,Z1331,Z2639,Z3713⟩,⟨(R u79 Z647 79),(R u32 Z1558 32),Z2852,Z3872⟩,⟨Z954,(R u101 Z1891 101),Z3204,Z4015⟩,⟨(R u85 Z1103 85),(R u37 Z2284 37),Z3498,(R Z4126 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4159,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1158 85),Z2399,Z3561⟩,⟨(R Z405 u80 80),Z1388,(R u100 Z2676 100),Z3757⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 (R u1 Z1666 1) 37),(R u121 Z2936 121),(R Z3910 u8 8)⟩,⟨Z992,Z1958,Z3260,Z4042⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1230 u96 96) u120 120),(R u121 Z2516 121),Z3619⟩,⟨Z469,(R u21 Z1462 21),(R u56 Z2765 56),Z3791⟩,⟨Z897,(R u100 Z1754 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3955 u14 14)⟩,⟨Z1036,(R u112 (R u100 Z2042 100) 112),Z3331,Z4063⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R Z2593 u122 122),Z3666⟩,⟨(R Z538 u15 15),Z1518,(R u56 Z2811 56),Z3837⟩,⟨Z927,(R u108 (R u100 Z1861 100) 108),Z3155,(R Z3998 u107 107)⟩,⟨(R u85 Z1064 85),(R (R Z2140 u44 44) u58 58),Z3433,Z4100⟩⟩,⟨⟨Z291,(R Z1339 u122 122),Z2643,Z3719⟩,⟨Z702,Z1571,(R u56 Z2862 56),Z3876⟩,⟨Z960,(R u101 Z1898 101),(R Z3209 u122 122),Z4020⟩,⟨(R u85 Z1107 85),Z2299,Z3505,(R Z4131 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4145 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,Z2346,Z3515⟩,⟨Z333,(R (R Z1363 u28 28) u59 59),(R u56 Z2648 56),Z3742⟩,⟨Z716,(R u79 Z1596 79),(R (R u56 Z2883 56) u64 64),Z3881⟩,⟨Z970,(R u37 Z1907 37),Z3227,Z4027⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4167,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),(R u112 Z2416 112),Z3569⟩,⟨Z429,Z1393,Z2700,Z3774⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R u121 Z2941 121),(R Z3917 u8 8)⟩,⟨Z1016,(R u37 Z1970 37),(R (R (R Z3312 u96 96) u120 120) u124 124),Z4048⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),Z2557,Z3637⟩,⟨Z491,(R u85 Z1488 85),Z2770,Z3822⟩,⟨Z903,Z1785,(R u57 Z3111 57),Z3981⟩,⟨Z1041,(R u112 Z2052 112),Z3351,(R Z4084 u107 107)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1310 u28 28) u58 58),(R Z2615 u59 59),Z3691⟩,⟨(R u12 Z567 12),Z1544,(R u56 Z2816 56),Z3860⟩,⟨Z934,(R u37 Z1875 37),(R (R Z3180 u58 58) u64 64),Z4006⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2188,Z3449,(R Z4117 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),(R u112 Z2359 112),Z3522⟩,⟨(R u79 Z344 79),(R Z1367 u59 59),(R u56 Z2654 56),Z3749⟩,⟨(R Z721 u80 80),(R Z1601 u96 96),(R u57 Z2924 57),Z3885⟩,⟨Z981,(R u37 Z1913 37),(R (R Z3234 u59 59) u64 64),Z4032⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1187 32),(R u79 Z2428 79),Z3577⟩,⟨(R u65 Z443 65),(R (R (R Z1446 u76 76) u96 96) u124 124),(R u37 (R u21 Z2720 21) 37),Z3780⟩,⟨(R u85 (R u65 Z862 65) 85),Z1729,(R (R u121 Z2945 121) u122 122),(R Z3944 u14 14)⟩,⟨Z1022,(R u101 Z1987 101),Z3321,(R Z4054 u106 106)⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1251 57),(R Z2565 u58 58),Z3644⟩,⟨(R u12 Z515 12),Z1500,Z2797,Z3827⟩,⟨Z920,(R u100 Z1798 100),Z3129,Z3985⟩,⟨(R u21 Z1050 21),(R u57 Z2074 57),Z3401,Z4091⟩⟩,⟨⟨(R u100 Z183 100),Z1325,Z2625,Z3708⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1553,Z2849,Z3864⟩,⟨Z944,(R u37 Z1885 37),Z3186,(R Z4012 u124 124)⟩,⟨(R u21 Z1081 21),(R (R Z2195 u44 44) u59 59),Z3493,(R Z4122 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4156 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1154,Z2375,Z3557⟩,⟨(R Z401 u80 80),Z1384,Z2662,Z3754⟩,⟨(R u79 Z766 79),(R u32 (R u16 Z1620 16) 32),(R u57 Z2928 57),(R Z3902 u8 8)⟩,⟨Z988,(R u101 Z1940 101),Z3252,Z4037⟩⟩,⟨⟨(R u65 Z71 65),(R u56 (R u32 Z1200 32) 56),Z2488,Z3613⟩,⟨Z459,(R u21 Z1456 21),(R u101 (R u85 Z2746 85) 101),Z3786⟩,⟨Z883,(R Z1735 u36 36),(R (R Z3050 u107 107) u124 124),(R (R Z3951 u14 14) u107 107)⟩,⟨Z1028,Z2009,Z3326,Z4059⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),(R Z2589 u122 122),Z3661⟩,⟨(R u12 Z522 12),(R u32 Z1511 32),(R Z2802 u120 120),Z3832⟩,⟨Z924,(R u108 (R u100 Z1855 100) 108),(R u121 Z3143 121),(R Z3995 u106 106)⟩,⟨(R u85 Z1060 85),(R (R Z2112 u106 106) u107 107),Z3427,(R Z4097 u124 124)⟩⟩,⟨⟨Z287,(R Z1336 u122 122),Z2640,Z3715⟩,⟨(R u79 Z648 79),(R u32 Z1560 32),(R Z2854 u120 120),Z3873⟩,⟨Z956,(R u101 Z1892 101),(R Z3205 u122 122),Z4016⟩,⟨(R u85 Z1104 85),(R u37 Z2285 37),Z3500,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R (R Z2404 u15 15) u48 48),Z3563⟩,⟨Z406,Z1389,Z2677,Z3763⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 (R u1 Z1672 1) 37),(R u121 Z2937 121),(R Z3911 u8 8)⟩,⟨(R Z1011 u28 28),(R u37 Z1959 37),Z3261,Z4043⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1232 u96 96) u120 120),Z2541,Z3620⟩,⟨(R u12 Z473 12),(R u85 Z1475 85),(R u56 Z2766 56),Z3793⟩,⟨Z898,(R Z1763 u106 106),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z3956 u14 14)⟩,⟨Z1037,(R u100 Z2044 100),Z3333,Z4064⟩⟩,⟨⟨(R u12 Z149 12),Z1288,Z2594,Z3668⟩,⟨(R u79 Z550 79),Z1532,(R u56 Z2812 56),Z3841⟩,⟨Z928,(R u108 (R u100 Z1862 100) 108),Z3158,Z4001⟩,⟨(R u85 Z1065 85),(R (R Z2141 u44 44) u58 58),Z3437,Z4101⟩⟩,⟨⟨Z293,(R Z1340 u122 122),Z2644,Z3721⟩,⟨Z703,(R Z1579 u15 15),(R u56 Z2863 56),Z3877⟩,⟨Z962,(R u101 Z1901 101),(R Z3210 u122 122),Z4021⟩,⟨(R u85 Z1108 85),(R u101 Z2320 101),Z3506,(R Z4132 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
