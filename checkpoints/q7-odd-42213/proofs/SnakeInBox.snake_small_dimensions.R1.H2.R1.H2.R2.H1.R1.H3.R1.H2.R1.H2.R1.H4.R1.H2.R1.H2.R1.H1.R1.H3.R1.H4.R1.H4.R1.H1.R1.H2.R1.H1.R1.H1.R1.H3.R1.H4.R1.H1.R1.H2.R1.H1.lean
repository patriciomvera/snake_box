import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2755311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 57349) (lf 57349)) (lf 99517413499013) (lf 7121298999747529801888) (lf 9003074085041039229124)) (node (node (lf 10268844169) (lf 126455112319016) (lf 10268844169) (lf 10268844169)) (lf 3984766962290204639244) (lf 14832738501) (lf 67076786634802)) (node (lf 10268876933) (lf 29140480991253) (lf 8117540287063797563540) (lf 69827243663455)) (node (lf 12684796045) (lf 68723570810925) (lf 139103053717709) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 14295801989) (lf 135805726957799)) (node (node (lf 11745239183) (lf 125357211287616) (lf 11745239183) (lf 11745239183)) (lf 4228243495) (lf 7449731087) (lf 9224480056518695862450)) (node (lf 10268893331) (lf 12416606375) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (lf 999903581619568790) (lf 12685058221) (lf 140202833862875) (lf 3178801))) (node (node (node (lf 4764917767) (lf 3277179) (lf 4764917767) (lf 4764917767)) (lf 468400752277372936) (lf 14430036103) (lf 15638241449)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 1513254010252525584) (lf 8389615675)) (node (lf 1253401) (lf 12416622745) (lf 8255152219) (lf 3318163)) (node (lf 10805780625) (lf 1581247) (lf 1843297) (lf 3326269))) (node (node (node (lf 22541666230281) (lf 98966247473176) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 745551) (lf 69826438291503)) (node (node (lf 1220629) (lf 139654889193596) (lf 1220629) (lf 1220629)) (lf 864788446912512144) (lf 14698586323) (lf 68727664902236)) (node (lf 1269787) (lf 3959840795) (lf 68725718556749) (lf 3293461)) (node (lf 55528357437477) (lf 35738221944865) (lf 1859683) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 810742502202318980) (lf 9445602264933327044768) (lf 9003074083391570215076)) (node (node (lf 9731940485) (lf 105565196386356) (lf 9731940485) (lf 9731940485)) (lf 15906250925) (lf 14832738445) (lf 2007251)) (node (lf 117108257235077) (lf 29140413874196) (lf 9003002018649834291348) (lf 69827176546398)) (node (lf 990895282853200012) (lf 106115557187765) (lf 1826911) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (lf 11745419399) (lf 125907840311429) (lf 9076870068535266394278)) (node (node (lf 13892968591) (lf 139650862661696) (lf 13892968591) (lf 13892968591)) (lf 11879702695) (lf 16040730831) (lf 16443547861)) (node (lf 1253527) (lf 16577405079) (lf 14564384981) (lf 141304224555201)) (node (lf 1318945) (lf 9298023808194401697964) (lf 15101321431) (lf 3326257))) (node (node (node (lf 11208302727) (lf 92368640737296) (lf 11208302727) (lf 11208302727)) (lf 92919941079177) (lf 14564253833) (lf 68726792429613)) (node (node (lf 1812127763) (lf 1835104) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 15101206733) (lf 13946306041455445753914)) (node (lf 18143619751945) (lf 106115288703145) (lf 14967087323) (lf 3211529)) (node (lf 15100813457) (lf 17114341567) (lf 436900847076114464) (lf 3277119))) (node (node (node (lf 92918464454791) (lf 123155503644696) (lf 92918464454791) (lf 92918464454791)) (lf 163831125229612) (lf 14631420108) (lf 140203773452495)) (node (lf 29138736029701) (lf 3557187603) (lf 981902380739747986) (lf 68726725247036)) (node (lf 1532059) (lf 16845873339) (lf 123709890978005) (lf 3277079)) (node (lf 29140078338053) (lf 35738289045536) (lf 1876069) (lf 3162443)))) (node (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (lf 25841275035655) (lf 46734412128261) (lf 61029808365639)) (node (node (lf 11610988677) (lf 125356405981236) (lf 11610988677) (lf 11610988677)) (lf 12684992653) (lf 5436465223) (lf 2023635)) (node (lf 14295670933) (lf 103916265447589) (lf 52232641372183) (lf 572024230268092478)) (node (lf 10403111055) (lf 139100906021045) (lf 69825498701911) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035923583082487942) (lf 56630687948871) (lf 1908841)) (node (node (lf 2951623176328392572936) (lf 126458065109076) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12819226791) (lf 13893165199) (lf 17114783959)) (node (lf 14429659287) (lf 855785096216887446) (lf 15101272277) (lf 141304157438144)) (node (lf 53330676293649) (lf 1432179870104240174) (lf 140202699612375) (lf 3277107))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 101716168335497) (lf 1044953874766020804) (lf 139104127590605)) (node (node (lf 10134659219) (lf 1867876) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 1728595) (lf 17114816731)) (node (lf 17593863929864) (lf 864792845361676440) (lf 9224371956933029675162) (lf 3178765)) (node (lf 15100813465) (lf 1564847) (lf 141302345474265) (lf 3178821))) (node (node (node (lf 11342520455) (lf 138548666662936) (lf 11342520455) (lf 11342520455)) (lf 12483674284) (lf 7315529805) (lf 131407076245678)) (node (lf 10182836929063844724740) (lf 12550840499) (lf 50583239802948) (lf 139104127525053)) (node (lf 10805797005) (lf 9224227824150620029082) (lf 14832853205) (lf 3195163)) (node (lf 10773348923201055662084) (lf 106115691323553) (lf 57731139018789) (lf 3293515)))) (node (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (lf 1324114368224616454) (lf 14295867589) (lf 495453140528414790)) (node (node (lf 1216014783430647814) (lf 139650057355316) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1433647) (lf 7449731143) (lf 2056371)) (node (lf 47830433718291) (lf 9002857885867424759956) (lf 51682885550102) (lf 9445881521099734106302)) (node (lf 14966841499) (lf 139101174472885) (lf 12913153249393756520526) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (lf 26940786647049) (lf 14430101703) (lf 7047258153)) (node (node (lf 7674566190327676371080) (lf 123159664394326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 1712209) (lf 2023639)) (node (lf 1237127) (lf 1107989974287171734) (lf 1008925627905638552) (lf 3227907)) (node (lf 1319065) (lf 12953575611) (lf 14967038159) (lf 3195197))) (node (node (node (lf 13745036271623) (lf 1179664) (lf 13745036271623) (lf 13745036271623)) (lf 8560118009301034123428) (lf 1044953874766020744) (lf 130307430383788)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 106114751766673) (lf 6107619411) (lf 68727732019293)) (node (lf 7969822190145161576596) (lf 8254890043) (lf 68725718605909) (lf 3178773)) (node (lf 123708011454617) (lf 1581121) (lf 9445746397716005191840) (lf 3293509))) (node (node (node (lf 92919001325701) (lf 116559507521576) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 6241755149) (lf 1007667)) (node (lf 117108257235091) (lf 12550824083) (lf 121510330785941) (lf 9445872513899808129212)) (node (lf 12684845197) (lf 68723570860085) (lf 15101305045) (lf 3293473)) (node (lf 125905692598437) (lf 141300197728441) (lf 468429893160960036) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 155653) (lf 155653)) (lf 125906229502117) (lf 9445602264933595545776) (lf 9003074085041039229092)) (node (node (lf 11342585993) (lf 1376296) (lf 11342585993) (lf 11342585993)) (lf 11879686309) (lf 15906480325) (lf 2023669)) (node (lf 12147957909) (lf 33538661720085) (lf 9003002018649834406036) (lf 69827243663423)) (node (lf 846764701211852940) (lf 11658630518499585720364) (lf 14832804045) (lf 3260709))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (lf 11342766215) (lf 15369543813) (lf 131407277777063)) (node (node (lf 13892722831) (lf 126456722931776) (lf 13892722831) (lf 13892722831)) (lf 7449468967) (lf 4058707078566841466894) (lf 16980549861)) (node (lf 10268893331) (lf 12819308711) (lf 9076798002144061472918) (lf 141304359002337)) (node (lf 999903581619568782) (lf 139100905971885) (lf 15101321435) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3309947) (lf 4765048839) (lf 4765048839)) (lf 468400752277356552) (lf 15503777927) (lf 128108541542568)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 26941189333009) (lf 15101206735) (lf 8523833435)) (node (lf 18143619768341) (lf 12953526441) (lf 6376087635) (lf 3326211)) (node (lf 12953329817) (lf 17114341567) (lf 53332690051153) (lf 3162431))) (node (node (node (lf 9739988966106397196292) (lf 105563317338136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 385069) (lf 181425459019852) (lf 1648386740300070990)) (node (lf 29138736029715) (lf 864788446778294416) (lf 14295916691) (lf 68727664902204)) (node (lf 155037179535378) (lf 4501284810151336230938) (lf 12839366271999406669900) (lf 3326229)) (node (lf 29139809902597) (lf 292768064666468384) (lf 6913040483) (lf 3260743)))) (node (node (node (node (lf 9798992004) (lf 3293533) (lf 9798992004) (lf 9798992004)) (lf 1026915284316102788) (lf 9445602263833815416992) (lf 9003074085041038983332)) (node (node (lf 112709673787525) (lf 116560312827956) (lf 112709673787525) (lf 112709673787525)) (lf 12684992677) (lf 15906480269) (lf 2007219)) (node (lf 117110136316053) (lf 32988905898004) (lf 1761367) (lf 69827176546366)) (node (lf 990895282853150860) (lf 12953559227) (lf 53332690034775) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (lf 15503581351) (lf 125908377182341) (lf 9076843046387410583718)) (node (node (lf 927837190414786694) (lf 117661971955796) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819243183) (lf 14027448463) (lf 16443547829)) (node (lf 14429659287) (lf 12013854871) (lf 15101272279) (lf 141304291885280)) (node (lf 35736342700049) (lf 1564735) (lf 140202833862863) (lf 3162419))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (lf 128104447402149) (lf 14027366537) (lf 1639378441399468108)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 11215841098488869093392) (lf 14027432081) (lf 17114833147)) (node (lf 17593863946260) (lf 106115288703129) (lf 14832853147) (lf 3227913)) (node (lf 15101075617) (lf 1564859) (lf 53332622934048) (lf 3309887))) (node (node (node (lf 9731907719) (lf 125354526933016) (lf 9731907719) (lf 9731907719)) (lf 1433773) (lf 1679437) (lf 140203773452463)) (node (lf 46730922074117) (lf 3959840787) (lf 1744981) (lf 141304224768237)) (node (lf 1794203) (lf 16845889723) (lf 139103322218715) (lf 3293463)) (node (lf 55528894341157) (lf 35738154827808) (lf 59930162520133) (lf 3195211)))) (node (node (node (node (lf 4630585349) (lf 3244383) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 55531042021381) (lf 61029808365607)) (node (node (lf 13758472325) (lf 126455917625396) (lf 13758472325) (lf 13758472325)) (lf 15906349229) (lf 6376005711) (lf 2023603)) (node (lf 117110136283269) (lf 101716973625493) (lf 51682885648454) (lf 141304358985967)) (node (lf 12819062935) (lf 16980091067) (lf 69825498701903) (lf 3326247))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 56630687883271) (lf 7047274597)) (node (node (lf 2951695233922430500872) (lf 1736788) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11745419407) (lf 16040845519) (lf 2089207)) (node (lf 1237139) (lf 1107989974287270054) (lf 123709622493337) (lf 3162371)) (node (lf 1297089471455625232) (lf 1432213955031851066) (lf 14967070935) (lf 3309875))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 128105521160359) (lf 972891882010476680) (lf 139104127590573)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 5839167571) (lf 17114816699)) (node (lf 101715094446217) (lf 1531963) (lf 1810525) (lf 3260685)) (node (lf 12953329809) (lf 17114325167) (lf 141302345441489) (lf 3195205))) (node (node (node (lf 84122371432581) (lf 139648178307096) (lf 84122371432581) (lf 84122371432581)) (lf 1417261) (lf 6241755205) (lf 139654017433774)) (node (lf 10182981059645083369476) (lf 12148170899) (lf 50583239802900) (lf 9445872513900345131228)) (node (lf 12684894363) (lf 1548349) (lf 16980353243) (lf 3293467)) (node (lf 10773348927599370608644) (lf 141300197744817) (lf 59930162274341) (lf 3342667)))) (node (node (node (node (lf 4630814725) (lf 3342687) (lf 4630814725) (lf 4630814725)) (lf 1324114368627269638) (lf 15369609413) (lf 495453140528414758)) (node (node (lf 9731956871) (lf 116561118134336) (lf 9731956871) (lf 9731956871)) (lf 3288719399) (lf 5302181903) (lf 1859795)) (node (lf 47830433718279) (lf 9002839869819446395028) (lf 9076798002144061571270) (lf 9445881521099733975230)) (node (lf 14966513807) (lf 12953559213) (lf 12913288357932669026382) (lf 3260715))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (lf 57727649128457) (lf 15503843527) (lf 15638257893)) (node (node (lf 7674638256168252850316) (lf 125358687682646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452239) (lf 53331750412305) (lf 2056315)) (node (lf 14429642887) (lf 1107989973884518550) (lf 1794139) (lf 3252619)) (node (lf 1319057) (lf 12953575611) (lf 17114587351) (lf 3244349))) (node (node (node (lf 22541666164743) (lf 138548129792016) (lf 22541666164743) (lf 22541666164743)) (lf 8560081976655523119240) (lf 1044953874766004360) (lf 138554371571884)) (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 5839151123) (lf 68727732019261)) (node (lf 7969822186296669536392) (lf 4228341811) (lf 53332555767885) (lf 3195157)) (node (lf 123708011454609) (lf 35738356260913) (lf 9445746397716005126304) (lf 3342661))) (node (node (node (lf 10268778629) (lf 117659019165736) (lf 10268778629) (lf 10268778629)) (lf 4094009381) (lf 14027432133) (lf 811091)) (node (lf 12147925139) (lf 1482805) (lf 121510599237829) (lf 9335178535360133824700)) (node (lf 14832328845) (lf 35738221977645) (lf 139103322218701) (lf 3326241)) (node (lf 99517145063557) (lf 141300197728433) (lf 486445941139210276) (lf 3260753))))) (node (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (lf 125905692565637) (lf 9445602264933595545760) (lf 8707908163813707907236)) (node (node (lf 11342651529) (lf 138549740404776) (lf 11342651529) (lf 11342651529)) (lf 12685025453) (lf 13758931085) (lf 2056437)) (node (lf 14295441557) (lf 32988906012708) (lf 9002984002601856041108) (lf 69827243532351)) (node (lf 990879889287708812) (lf 11658900736126696767532) (lf 16980353237) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (lf 15503532199) (lf 125908377247941) (lf 131407143297191)) (node (node (lf 11745222791) (lf 1572928) (lf 11745222791) (lf 11745222791)) (lf 7449600047) (lf 14027448519) (lf 16980549845)) (node (lf 118207768879251) (lf 12819308695) (lf 9076798001593970114710) (lf 141304359002305)) (node (lf 999903581619536014) (lf 16980091061) (lf 123710025162959) (lf 3260721))) (node (node (node (lf 2582715319200744800263) (lf 3342715) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 97318121824421) (lf 127007486173319) (lf 1941613)) (node (node (lf 3422724115) (lf 125359358771296) (lf 3422724115) (lf 3422724115)) (lf 35737416605737) (lf 14027448465) (lf 8523833403)) (node (lf 13745439023113) (lf 12953526425) (lf 8255168603) (lf 3350935)) (node (lf 15100813465) (lf 12953575599) (lf 53332690051105) (lf 3211583))) (node (node (node (lf 9740061023700435124228) (lf 116558433779736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 483373) (lf 1695949) (lf 1648378493358686254)) (node (lf 46730922074131) (lf 1466419) (lf 14698602707) (lf 68727664771132)) (node (lf 155037179789339) (lf 12819341499) (lf 12839492374438441861196) (lf 3211543)) (node (lf 55528894308389) (lf 35738289143856) (lf 194620404039779) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (lf 1026919682631049348) (lf 1613893) (lf 1892455)) (node (node (lf 11611021453) (lf 117659824472116) (lf 11611021453) (lf 11611021453)) (lf 11611185293) (lf 8707854109071898083468) (lf 2056439)) (node (lf 12147925125) (lf 103915996995749) (lf 52232641470535) (lf 69827176415294)) (node (lf 10805797015) (lf 139101174472891) (lf 69825498701915) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (lf 127005338427527) (lf 1026937276964839556) (lf 9076870068535266164902)) (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (lf 11879702671) (lf 14966972615) (lf 16443416757)) (node (lf 10268893319) (lf 12819161239) (lf 123709622509721) (lf 141304291885248)) (node (lf 53328528744465) (lf 69823350956091) (lf 15101321423) (lf 3195187))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (lf 97318121824393) (lf 15638143173) (lf 1639370194458083372)) (node (node (lf 5570224147) (lf 139653010145376) (lf 5570224147) (lf 5570224147)) (lf 11215908654132681342992) (lf 123709085556881) (lf 16980599003)) (node (lf 13745371906056) (lf 101716973658265) (lf 14967070875) (lf 3293449)) (node (lf 10805780625) (lf 17114325179) (lf 53332622835744) (lf 3326271))) (node (node (node (lf 92919001325703) (lf 126454038577176) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 5436448837) (lf 131407143362735)) (node (lf 46732801155093) (lf 1378133375302656018) (lf 51132995624981) (lf 141304224653533)) (node (lf 12550627475) (lf 12550824091) (lf 15101305051) (lf 3326231)) (node (lf 55528894275589) (lf 106115691421873) (lf 59930162520101) (lf 3244363)))) (node (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (lf 56627600613383) (lf 1459212463857246212) (lf 56631493189671)) (node (node (lf 13758734477) (lf 1474612) (lf 13758734477) (lf 13758734477)) (lf 15906218125) (lf 7449747535) (lf 2056419)) (node (lf 7822230218758660702340) (lf 6936804533563976614036) (lf 51682885648406) (lf 140204578824383)) (node (lf 14966546583) (lf 106115557138605) (lf 69825364451415) (lf 3162411))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (lf 26940786663461) (lf 1468220762757849094) (lf 57731273498665)) (node (node (lf 2951695242168969052172) (lf 138552693194836) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 16040452263) (lf 14966972559) (lf 16577781975)) (node (lf 14429642899) (lf 1107989974287270038) (lf 14564368537) (lf 3187075)) (node (lf 1297089473536073752) (lf 1432213955031851054) (lf 17114587355) (lf 3326259))) (node (node (node (lf 7305658333200028598407) (lf 125353990062096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104447385737) (lf 1044949476048404616) (lf 130307497500845)) (node (node (lf 14161191059) (lf 139653278580836) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 6107603027) (lf 16846119099)) (node (lf 6789122479188201341064) (lf 4228358203) (lf 53332555817045) (lf 3326221)) (node (lf 15100813457) (lf 2089151) (lf 9445746397716005191888) (lf 3227973))) (node (node (node (lf 92918464454789) (lf 98967321215016) (lf 92918464454789) (lf 92918464454789)) (lf 3288703013) (lf 7315497029) (lf 1007715)) (node (lf 10268876947) (lf 1532083) (lf 46734747664404) (lf 9445872513900345131196)) (node (lf 14832378011) (lf 35738222026805) (lf 123709890928845) (lf 3326235)) (node (lf 99517413531813) (lf 141300197744801) (lf 486445941139456068) (lf 3178833)))) (node (node (node (node (lf 2508919334607006007301) (lf 3162467) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11745435815) (lf 13758931077) (lf 468430992672604198)) (node (node (lf 96216999387271) (lf 117660629778496) (lf 96216999387271) (lf 96216999387271)) (lf 4228259887) (lf 7449862223) (lf 1859763)) (node (lf 1252013892092182534) (lf 9002857884217955877012) (lf 8191327264458147414166) (lf 9445881521099197104318)) (node (lf 855771900466610318) (lf 139101174472877) (lf 12913288357382577635406) (lf 3309867))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (lf 468400752277372964) (lf 13893165191) (lf 128108608659625)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8781505959783715618958) (lf 53331750395921) (lf 8523849851)) (node (lf 1761431) (lf 12953526453) (lf 6376104027) (lf 3260675)) (node (lf 1581217) (lf 140200686117051) (lf 17114587343) (lf 3277117))) (node (node (node (lf 13745036271621) (lf 139647641436176) (lf 13745036271621) (lf 13745036271621)) (lf 8560118005452542083208) (lf 647245) (lf 1957999)) (node (node (lf 14161240211) (lf 2064508) (lf 14161240211) (lf 14161240211)) (lf 864788446912544936) (lf 12470404365078758055954) (lf 68727731888189)) (node (lf 7969822190145161576584) (lf 4228341787) (lf 68725987057749) (lf 3227925)) (node (lf 1351717) (lf 35738356260897) (lf 9445746397715736690848) (lf 3162439))) (node (node (node (lf 11342520453) (lf 123156577386536) (lf 11342520453) (lf 11342520453)) (lf 7315234853) (lf 14832771277) (lf 811059)) (node (lf 14295408787) (lf 33538661834789) (lf 119311307415701) (lf 9445872510601273245884)) (node (lf 14832607387) (lf 68723839311925) (lf 15101305037) (lf 3178789)) (node (lf 125906229469349) (lf 141300197728417) (lf 130307497681061) (lf 3293521))))) (node (node (node (node (node (lf 141838207991812) (lf 3195229) (lf 141838207991812) (lf 141838207991812)) (lf 125906229436549) (lf 9445602264933595480224) (lf 9003056068993060733092)) (node (node (lf 1207006484530044932) (lf 139649252048936) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11879686285) (lf 15906611405) (lf 2007267)) (node (lf 99516071190661) (lf 32988906012692) (lf 9003002017000365523092) (lf 69826438225983)) (node (lf 990895282853200020) (lf 11658900734477227950124) (lf 16980353229) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 117111747289221) (lf 9076870068535266394310)) (node (node (lf 13892706439) (lf 138551351017536) (lf 13892706439) (lf 13892706439)) (lf 4058562945784431820814) (lf 14966989007) (lf 16980549813)) (node (lf 10268893319) (lf 12416508055) (lf 123709622509781) (lf 141304358772929)) (node (lf 999903581216882830) (lf 16980091053) (lf 140202833862871) (lf 3309873))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 101716168335525) (lf 14564253893) (lf 68726792429645)) (node (node (lf 5570207763) (lf 126458870415456) (lf 5570207763) (lf 5570207763)) (lf 26941055115281) (lf 123709085573265) (lf 8255135803)) (node (lf 18143619768329) (lf 12416524441) (lf 4501428942933745877018) (lf 3178761)) (node (lf 12953329809) (lf 140200686117039) (lf 53332622934096) (lf 3244351))) (node (node (node (lf 84122371432583) (lf 117657945423896) (lf 84122371432583) (lf 84122371432583)) (lf 483375) (lf 1794253) (lf 1648386740299874350)) (node (lf 46732801122323) (lf 3959857203) (lf 14430134419) (lf 563017030879117372)) (node (lf 1269907) (lf 12685107355) (lf 12839492372788973043788) (lf 3227927)) (node (lf 55528088969221) (lf 35738289143840) (lf 15504023779) (lf 3342663)))) (node (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 55531042086981) (lf 61029942616135)) (node (node (lf 13758505101) (lf 123157382692916) (lf 13758505101) (lf 13758505101)) (lf 15906218149) (lf 1695823) (lf 2023651)) (node (lf 14295408773) (lf 99517816152213) (lf 47834326425623) (lf 69826371108926)) (node (lf 14966595735) (lf 12685107381) (lf 53332690001999) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (lf 15503515783) (lf 1630279) (lf 9076870067985174806694)) (node (node (lf 44533509398541) (lf 125358553464916) (lf 44533509398541) (lf 44533509398541)) (lf 16040468655) (lf 16040714439) (lf 17114783975)) (node (lf 118207768879239) (lf 16577454247) (lf 14564384921) (lf 141304291655872)) (node (lf 53330676293657) (lf 69823350956079) (lf 17114603743) (lf 3227955))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (lf 128104984289447) (lf 14564237449) (lf 1639378441399271468)) (node (node (lf 3025491222364862709779) (lf 126459138850916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751783081) (lf 15101206673) (lf 16980598971)) (node (lf 17593863946248) (lf 106115288604825) (lf 14698569883) (lf 3326217)) (node (lf 12953329817) (lf 17114325179) (lf 53332488618016) (lf 3350935))) (node (node (node (lf 10268778631) (lf 1245208) (lf 10268778631) (lf 10268778631)) (lf 1532079) (lf 6241787981) (lf 140203773255855)) (node (lf 46732801122309) (lf 1482931) (lf 51132995510293) (lf 141304224653501)) (node (lf 10805797013) (lf 16845856923) (lf 139103053766869) (lf 3162395)) (node (lf 10773132750418941878276) (lf 141300197744829) (lf 55531981545509) (lf 3260747)))) (node (node (node (node (lf 2483200005) (lf 3293535) (lf 2483200005) (lf 2483200005)) (lf 1324083581899038726) (lf 1459221259950268420) (lf 61029808136231)) (node (node (lf 918828891648401540) (lf 138550545711156) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 6375989319) (lf 2056403)) (node (lf 1237015) (lf 9002857885867424759972) (lf 47834259308566) (lf 9445881521099734106334)) (node (lf 14966546575) (lf 12953559221) (lf 69825364418639) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (lf 22542605918217) (lf 1468229558850871302) (lf 7047274537)) (node (node (lf 6493974569610265067656) (lf 139652204838996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 16040714383) (lf 2023655)) (node (lf 14429642899) (lf 1107986675349635222) (lf 15101272217) (lf 3195139)) (node (lf 1297089473536073744) (lf 1432213954964701230) (lf 140202699579599) (lf 3178813))) (node (node (node (lf 1122313) (lf 126453501706256) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 1044953874094915720) (lf 139104127393965)) (node (node (lf 10403111059) (lf 1884262) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 5704933395) (lf 2072701)) (node (lf 7969714099905612644488) (lf 4094124083) (lf 68725987057755) (lf 3162383)) (node (lf 15101075617) (lf 17114325167) (lf 8302034753247350751392) (lf 3260741))) (node (node (node (lf 9731907717) (lf 105564391079976) (lf 9731907717) (lf 9731907717)) (lf 4094042157) (lf 7315628109) (lf 1007699)) (node (lf 99516071190675) (lf 1466515) (lf 50583239688212) (lf 9445872513900345000124)) (node (lf 10403094669) (lf 68723839311931) (lf 139103322218709) (lf 3244321)) (node (lf 95119098552453) (lf 106115557171377) (lf 486445941139456036) (lf 3211601)))) (node (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 15369674949) (lf 495453140528185382)) (node (node (lf 113809185431687) (lf 123158187999296) (lf 113809185431687) (lf 113809185431687)) (lf 7449485359) (lf 6375989263) (lf 1728691)) (node (lf 1252047976952643590) (lf 9002857885867424645268) (lf 9076798002144061571222) (lf 9445881518900173848766)) (node (lf 999887088542466190) (lf 16980123837) (lf 123710025195735) (lf 3326251))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 468396903785332744) (lf 15503909063) (lf 15638257833)) (node (node (lf 7674638256168252833928) (lf 1753174) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 1513262256791076940) (lf 8389615707)) (node (lf 14429642887) (lf 12416622761) (lf 6241869907) (lf 3293443)) (node (lf 1843361) (lf 12953575599) (lf 9371954918371161194702) (lf 3309885))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 745549) (lf 69826438291535)) (node (node (lf 7748434236364146507923) (lf 2080894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 797232803100295312) (lf 14430150867) (lf 68726792364093)) (node (lf 7969822190145161560200) (lf 8254906427) (lf 68725987057741) (lf 3277077)) (node (lf 29140078370853) (lf 35738356162593) (lf 9445746396616225063072) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 125355600674856) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 15906513101) (lf 679987)) (node (lf 117110136283283) (lf 33538661834773) (lf 9003002018649834406084) (lf 2089087)) (node (lf 12684894357) (lf 68723839311917) (lf 16980386013) (lf 3195173)) (node (lf 125905424130181) (lf 141300197695665) (lf 130307497435301) (lf 3342673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x238e218858f0a25 0xcc619886930671 0xc7a19cc0ed0295 0xe8418ac3150d16) (w 0xcd2472c10d0402 0x7ec18a48e785de 0x1af438648e9821a 0x23b6269851491d7)) (q (w 0x23be370867709e1 0xef61de83c704e1 0x1152478c6770e19 0x1c9c2ef48f38c7e) (w 0x1216242809691eb 0x1be637e86850df1 0xc6237ec0ed060d 0x182a47bc3970696))) (q (q (w 0x1002302c6050d0e 0x2aa126c251049a 0x1a74314460b8576 0x168c23448f98d26) (w 0x145247ec5ad11f7 0x1a2428048ff8cfe 0x1a5c28145018a12 0x240635286f30a13)) (q (w 0x240e35286cb0de5 0x1b92482c4d309e5 0x3ec0c149078d7a 0x49c005490982ce) (w 0x148a486c1211217 0x10e428ec51d0d22 0xca418c45238b4a 0x108428243298d06)))) (q (q (q (w 0x1e3a488c113121f 0x1a34379478f906a 0x232c0e588a69227 0x245e0e2815c922b) (w 0x24661a6834b10ed 0xeee1dd83c504e1 0x186248dc1c302b9 0xd3c48d491d8bc6)) (q (w 0x1b2c39286f69237 0x24862698512923f 0x1bda491c83f0fd5 0x1a9c48f49258d96) (w 0xe8c37b49278732 0x227a494c7230d96 0x5740e2887d1236 0x24ae22080549237))) (q (q (w 0xcd2496c3d50661 0x2282497c6b307aa 0x226a498c8770c82 0x190430049338a6a) (w 0xd141a38876926b 0x217c1a18862926f 0x10fc3154939926e 0x24f635c83349277)) (q (w 0x148249fc92f1151 0x1af43844941887e 0x251633b87089287 0x106427f49478a26) (w 0x252e29b889e9293 0x1c2a4a6c5371199 0x1b2c37a494f8d7a 0x254e0fa827092a3))))) (q (q (q (q (w 0x169c4aac4410a39 0x2496391892492af 0x1dc24acc6cf06e1 0x1a4c18c4771907e) (w 0x2576081815492b7 0x9c24afc1b902a9 0x1064280496185aa 0x25960dc819e92c7)) (q (w 0x1daa4b3c3ab07d1 0x1a6437a47418e82 0xd3c43a476b8d16 0x222a48cc9191112) (w 0x22ca4b4c6a70d4a 0x1fc24b5c8950216 0x9a4231879d1032 0x25be111833692db))) (q (q (w 0x251a4b8c2f30631 0x2a4b9c49b0942 0x7d418a49758882 0x1a9c1cc86f692ef) (w 0x154c1b986f692f3 0x9a43a2879e92f7 0x25f634485208f3f 0xcc24bfc6b30669)) (q (w 0x260e1e089818446 0x6924c2c4d309e9 0x19f42fc49878792 0xe9435386f69313) (w 0x263636782709317 0x1d9a4c7c1b902ad 0x1a9428147679076 0xd1c43a49918b0a)))) (q (q (q (w 0x11ec22c49938682 0x1d143b6499588ae 0x265e14182708edb 0x2a4ccc4410a41) (w 0x59c06f499b82ce 0x3f44cfc2f7133b 0x268e17b800a9343 0xc62316c6b70c59)) (q (w 0x87419849a5874a 0x44417789a4934f 0xf3413849a98d4a 0x26ae2ae8870879b) (w 0x22224d6c3c10669 0x17e24d7c88f03b2 0x73c44f49b18bc6 0x191437c49b383a2))) (q (q (w 0x26de2d4851c936b 0xcda4dcc6c30e19 0xcda4ddc6910d3e 0x19fc27a49bd8d66) (w 0x1e763ce8268937f 0x97a4e0c54b0bb1 0x262a4e1c63f044e 0x268c19b49c58afe)) (q (w 0x271e11286b70886 0x261e0e585af130d 0x14524e4c6850e35 0x1ae419b49cb91e2) (w 0xbbc35389a4939b 0x73c1cf840a934b 0x27462c18962939f 0x2a4e9c08102ad)))))) (q (q (q (q (q (w 0x275e08089d581ea 0x674256854d0b7d 0x107c30349d9834a 0x118c491883093b7) (w 0x8f24efc66513bb 0x1b2c38b49e183ba 0x279641d873893c7 0x9824f3c0070f32)) (q (w 0x27a632d8289051e 0x27ae1c883a304e1 0x118c00389e50fd9 0x27b634c872093cb) (w 0x17da4f7c83b0fd9 0x164428949f18cea 0x5ac2b9855093e7 0x27de328860093eb))) (q (q (w 0xe4e1c983a704e1 0x17e24fcc02d0919 0x1d143a149fb83ca 0x1d1617980de8e87) (w 0x118c3a8883d0fd1 0x19ec2fa49fd810e 0xa2c13849ff89e2 0x239c18d83190796)) (q (w 0xbd43504a0185de 0x25c607d89709407 0x8f2502c0fb1349 0xbd41384a0783ca) (w 0x282e08689a49413 0x9c2506c6bd0dc1 0xdf41f54a0f8da6 0x10241cd83ba9423)))) (q (q (q (w 0x28560de8a138816 0x1ce639d8739000d 0x1cee15882a90805 0x285e184867f09e5) (w 0x286615882a9080d 0x53a50dc1690341 0xdf43724a1d80c2 0x28863cf8838943f)) (q (w 0xcd2511c4750dc1 0xc5a512c22b1412 0xdac3504a2785de 0x8ac1388a2505ea) (w 0x88611082709453 0x9a2515c1690311 0x80c51349e793ce 0x28be33c8306945b))) (q (q (w 0x28c650f837d01da 0x28ce50f837d145d 0x1b823ccc79904d1 0x17d251ac4f30cee) (w 0x1fb42314a378cea 0x28e61c482708fdb 0xe3e1d0838f04e1 0x28ee27886770dc9)) (q (w 0x16d451ec16b0aa1 0xa2c18c4a3f8da2 0x290e07683089483 0xc7214bc08d052d) (w 0x194c3014a4585ca 0x292620684f4948f 0x1a525c6790e19 0x682399c7350e66))))) (q (q (q (q (w 0xf04200473582ce 0x24862c88920949b 0x11a2527c1170a31 0xbd41b84a5182d6) (w 0x2956365871894a7 0xa9433283ad1441 0x53a510c7090e1a 0x10ac3034a5780ae)) (q (w 0x296e0b981a694b3 0x1c8252ec3970631 0x3a40a84a5f87aa 0x298e0b3818694c3) (w 0x1dba532c6790dc9 0x2244cd476f907a 0x13f427d818b030e 0x13f6215850089f7))) (q (q (w 0x266e0d381750349 0x299e27182f70d41 0x2682534c0fd1339 0x89443b49a189c6) (w 0x1ce03980b894d7 0x1a82536c4df0a3d 0x20421b6c36f06da 0xdbe2ce84631246)) (q (w 0xea2039c08900e5 0xacc055436786ce 0xea6042815e8157 0xfaa491c1170a2d) (w 0xe5451c4a6f8592 0x29c62d485d69473 0x17da539c40d0a01 0x29de1848a758cfa)))) (q (q (q (w 0x102420282d31471 0x1a64141831694f3 0x68a53dc2890dea 0x28405e4a7d8152) (w 0x2a06046818a94ff 0x9c2541c66b04e1 0x102420282850716 0x13942cf851a950b)) (q (w 0x4dc2738520950f 0x169c38d4a898d72 0x9c2545c6b90786 0x1c6a546c38b0736) (w 0x178c30d4a8f8b5e 0x1f4e41f87d29523 0x45c49f4a938fee 0x1440298336927f))) (q (q (w 0x2a56257867280a3 0x2a5e32f866112d9 0x8c254cc5e70c51 0xcdc19a80510562) (w 0x177a54dc1310a42 0x2a7e2bd8a9d8992 0x2a8632e842f0c5d 0xcda551c3ab11d5)) (q (w 0x2a9e1078aa5822e 0x2aa60ae802102b1 0xeec555c2a90811 0xeea556c3951472) (w 0x2abe202840b05b2 0xb4c558c0a10579 0xe5451c8aad0776 0x8ac1994aad955e))))))) (q (q (q (q (q (q (w 0x2ad632e87089567 0x1bda55bc553120d 0xdc255cc7290afe 0xf0c1994abb82d2) (w 0x149c5364abd8d66 0x84011831494db 0x2afe32e86268043 0x265a545c7271515)) (q (w 0x12c31549978556 0xc7c17889969583 0x23aa18fc40b0632 0x1a7418d4ac38b12) (w 0xabc38c4ac58d0e 0x1a563c3bd0812 0x169c28e47438e86 0xefc55583329593))) (q (q (w 0x2b2e31c88d09557 0x2f2566c0a10349 0xf4c1e64acf8136 0x1aac103831a879b) (w 0x2b4e15a833295a3 0xbbc47382b1066d 0x2b5e35b88e695ab 0xc6a56cc42f0a25)) (q (w 0xb2442c4a419482 0xcc415981a495b7 0xaa41984add87a2 0x2b861e688e695bf) (w 0x1872571c0270315 0x2b545004ae58bc6 0x2b863598ae09403 0x2b9e1e186b311cd)))) (q (q (q (w 0x2ba6024804d016d 0x2bae0e583bb0811 0x9c2576c5770a05 0x2afa577c39d071a) (w 0xabc52a4abf885e 0x2b7c2044af195de 0xf041984adf877e 0x118c4f787d495e7)) (q (w 0x4a449749ef882e 0x1a543044af585de 0xc7c2024af78de6 0x1a3438f431f8732) (w 0xa34105471d8e3a 0x12dc305471f804e 0x121601484848c17 0x148a055c04d0155))) (q (q (w 0xcf457345238a56 0x2bd61a08af495cf 0xca247bc10311ed 0x1a9c49443298d26) (w 0x255e29589569253 0x270a4c1c1391305 0x1aa44ed49c380e2 0x291e3518a4693b7)) (q (w 0x2962039c1cd00e5 0x1a8c57b4a598d52 0x29ee1d18a7a95ef 0x2aba512c6b71449) (w 0x165c4b94af9838e 0x2bc61fd8af092e7 0x28a2556c1c71559 0x1cfc0034a298d6e))))) (q (q (q (q (w 0x1cde39b80068e7f 0x9a2003c73d000d 0x1e5c134473d8f2a 0x9a63cd82688f2b) (w 0xbb23cbc7af05d9 0x1eb4176479b8f62 0x1ebe3d982ec8f5b 0xbb23d5c7ab05d9)) (q (w 0x1fa423142ed8f6a 0x1ece3f584628f63 0x118a3dac7ef08c5 0x1fcc23147e98fe2) (w 0x1fae40184dc88c7 0x179226ec80109b9 0x208c2f247ef903e 0x1fce41085e48fe3))) (q (q (w 0x1b222f2c81d0bc9 0x211436448019082 0x1b2642186c89007 0x1d5a3e1c83d0f85) (w 0x20f43c44757907a 0x1f7641e87dc8f13 0x20ba407c83d101d 0x20f439e481d907a)) (q (w 0x1eae41e87aa8e7b 0x13723d8c83d0f61 0x20f42f244dd907a 0x1d6e41f875a8bcb) (w 0x1ee23bfc83f0efd 0x20fc40347b9907e 0x207e41f8826900f 0x1e5239bc83f0e6d)))) (q (q (q (w 0x20fc3d64795907e 0x1ece41f87b28f5b 0x1d723a5c83b0e95 0x20ec3c0475d9076) (w 0x1e3641d878c8f03 0x1f823eac83b0fa9 0x20ec3cb47e19076 0x1fbe41d87ee8f2f)) (q (w 0x1f5a3c1c8350f05 0x20d43a947d7906a 0x1e9641a87a48ea7 0x1fea3f1c8350fc5) (w 0x20d400347fb906a 0x9a641a8268800f 0x1d323dac8350f69 0x20643b0474d9032))) (q (q (w 0x1dce40c87728ec3 0x1f623bcc8190ef1 0x20643f247d99032 0x1ff640c87fc8fcb) (w 0x205a405c8191015 0x206439f48179032 0x1fa640c87e88e7f 0x1e1a3e6c7cf0f99)) (q (w 0x1f3c3ba47878f9e 0x1e4e3e787928eeb 0x1d8a3a7c7cf0e9d 0x1f3c3e047638f9e) (w 0x1d563e787548f83 0x1ea23bdc7cf0ef5 0x1f3c17647a98f9e 0x1f3e1a1898285db)))))) (q (q (q (q (q (w 0xcc240cc6a714f5 0xfb45784821944a 0x13ee0dd84fa87db 0xc22411c6b91535) (w 0x79453b48278cfa 0x20d6091800a905f 0xc1241dc1e50bf5 0x2a41ec1e51312)) (q (w 0x1404271883f8842 0x210635285770a06 0x210e17482e713cd 0x2116185830703c6) (w 0xc6c52080230415 0x262635b862a9307 0x16ac2344a25844a 0xa4c37b45ab8b42))) (q (q (w 0x1a5c53dc65914ef 0x1a9428185010906 0x2a6e2bb89019202 0x270c12e82830419) (w 0x25fa578c2270c7e 0x4240054afb879a 0x11d44b64afd81f2 0x2bfe2fb85f904f2)) (q (w 0xbbc580c1fb0635 0x18cc46b4b038d4e 0x26ec111800a960b 0x29ee53d86f2960f) (w 0x1022584c1e50609 0xf1e57783ed078e 0xb4c1f6c3bf0811 0x1bda557caaf15de)))) (q (q (q (w 0x10342834b0b8d16 0xf1e1e38404961b 0x62a587c02b062d 0x2c4e18a8b118e3e) (w 0x2c562fb86750dc1 0x2c5e26b84d513c9 0x19ec18a81dd0bf1 0x2c6627b84f101c2)) (q (w 0xc1a58dc28f0cb1 0xa244c64b1d937e 0x279a4c6c6f90dee 0x1c6a58fc213042a) (w 0xa3c1054b218d96 0x1a6418b83190056 0x8f2591c6f90dee 0x1edc1c34b25841e))) (q (q (w 0xb4c1384b278e7a 0x15c05f4b2985b2 0x8cc0ee871f0486 0x2cb604682709657) (w 0x2a4dcc58d1371 0x3240b14b2f81f6 0x196434c86fa8193 0x1c7c046808f063a)) (q (w 0x2cce3538b318316 0x47a59ac6970a41 0x2aea59bc0070ed2 0x7845934b3985e2) (w 0x16cc27289f49677 0x4d406f49f58d9a 0x59c17984e7167b 0xfc59b4b3f81f6))))) (q (q (q (q (w 0x53c12080eb01ca 0xcf42004b4182a2 0xcf409e89ac9687 0x1a024d6c6b905de) (w 0x38427a4b458bd6 0x2d260b18362968f 0x172a5a5c55509e1 0x8f25a6c5550b1a)) (q (w 0x2a9c0a54b4f8436 0x1ac45904aa7847a 0xecc13383b496a3 0xed62f786808767) (w 0xc725a9c33d144d 0xbbc0708b5583ba 0x2d6636786f696af 0x141c59982950909))) (q (q (w 0x161408886fb0316 0x1c7c18e4b5b8d4e 0x1a9c2c281110316 0x2d425adcb5b0d32) (w 0x2d4639285bb0792 0x4445aec5290a05 0x137c353858516bf 0x2d8e09d800a96c3)) (q (w 0x2d9634982f30a3e 0x2cac5b3c2830415 0x172c2c48b65063a 0x140c28285530842) (w 0x2cae29484df0466 0x17d42fb81e70829 0x2d6e26f8b5a96cb 0xc640ee80e1154d)))) (q (q (q (w 0x159a553c33d144e 0x2a9a5b4c7b1100a 0x2132553c6b905de 0x9fc5934b6b8376) (w 0x2dbe2c286fa96db 0x2ea5b8c5811291 0x1dc05f4b73832e 0x1c945904b758112)) (q (w 0x2b3e0358ace96ef 0xec25bcc55309e5 0x2fa5bdc7cd0d8a 0x22403b8469098a) (w 0x2df42c38b3296fb 0x23405b4b33821a 0xcf419a4b7f8136 0x2e0e1e08b429703))) (q (q (w 0x11a4265808b017d 0x139c272800b00ee 0xacc11886250a4a 0x694390809b0146) (w 0x4f42dd83d50676 0x104c00e408b8d62 0x760f3805f01d6 0x147a5c2c1bd16d5)) (q (w 0x4f45c3c4df0a52 0x4f42dd8b869713 0x4ec4aa4b8b8d72 0x2e362ae85ce92ab) (w 0x1cf45c7c7b70705 0x1caa5c9c3591723 0x2e5620584010786 0xc25cbc4cb16e9)))))))) (q (q (q (q (q (q (q (w 0x178c10d4b998402 0x2e4c3704b9b8bee 0x1ab45af4b938dd2 0x1afc1b74b9d89be) (w 0x1c2a5cfc9070dca 0x1fa41b7879d06aa 0x266609d89989743 0x90c2fd805f0829)) (q (w 0x2e962dc851c9747 0x1c825d3c6c10dc9 0x1ab44884ba98d62 0xa7414f870a9223) (w 0xa7414f870e9757 0x2ebe3928950975b 0x2ec60d789ad1149 0x53c11f803f0e65))) (q (q (w 0x18407580e50be6 0x135426084f309e2 0x209441587b10ffa 0x172c23884930c9e) (w 0x2ece13c8bb10b9e 0x2ba40d2808d0775 0x1ac04d813b1256 0xe9442c8b330016)) (q (w 0x2ed60d489f5167e 0x2ccc567cacf0015 0x16242e384b910b2 0x8cc59f89f5176a) (w 0x22941d281ad0352 0x6f45c14b33835e 0x2ede3d987f6976b 0x8fc5aac2ef16a9)))) (q (q (q (w 0x3942318743007e 0x1840a8814f01c2 0xc725dccbb70982 0xfc11f4bbb85de) (w 0x53a5dec05b029e 0x1ffc2608061023e 0x2ef400387430ed2 0x3840728bbb03ba)) (q (w 0xe945dc84d509e6 0x2ecc4ff8413081e 0x173c2e584930d4e 0x1ffe46e82bf1666) (w 0xb34327881f0f45 0x2ece13c84711667 0x2ee63d888250c9d 0x2d860d78b611135))) (q (q (w 0x2d841cc8b5b1165 0x2ee25adc8dd0352 0x19943844b6184f2 0x2bfc33a85e3177f) (w 0x20c4166826504ea 0x1e825e0c7b30f46 0x17ea5e1c2cd0e7a 0x8cc5ad4bc58032)) (q (w 0x2edc2604b5b8ffe 0x1ad421f851a976f 0x2f2613c864e978f 0x6420a87430fb5) (w 0xbbc19e83189797 0x1ccc3ac80f2979b 0x2ac61e88ab0979f 0x1ae45e8cb871165))))) (q (q (q (q (w 0x2f561ea8b2097a7 0x162435c813d17a1 0x2f6600c815097af 0x2f5a5edc6b1170d) (w 0x1ffe5ad85cb0ffe 0x291634081dd1489 0x118a5adc75f01e5 0x2f5e5de811f0eda)) (q (w 0x2f761ad87970f31 0x2d0a5efc6650e15 0x22941e08b43872e 0xafc5f0c1af0352) (w 0x2f961ab868097c7 0x16342e78493176d 0x2f9e35e86e10c8e 0x2e842f6861d0cc9))) (q (q (w 0x47c5de803f0082 0x1840a8814f01ca 0x241c13b8bab17ce 0x1fa441b87b50ed2) (w 0x1af437086470b1a 0x1a025d0c5cf0926 0x40794be98f2e 0x1ed43ac8769023e)) (q (w 0x5440a780c30f62 0x124c17d8be700c2 0x1b84323858d0b9e 0x1a025d0cba10d7a) (w 0x13025f3c6650bc6 0x1b043fe86e10c8e 0x1e9e1668bc30f4e 0x9dc3744beb8926)))) (q (q (q (w 0x13025f7c64917db 0x2e7c1c187bd0ff6 0x2fce2e7849317e3 0x2fd6323840f13fd) (w 0x2fbc5f5826717e5 0x13025f5cbf50b9e 0x2fde3ce8bf38ffa 0x2fe62498b9f06ee)) (q (w 0x173a5fdc377174d 0x2fbc5f582c117f2 0x2ef459b4beb97ea 0x2e4c26a84f10be6) (w 0x53c00e80e506de 0xb2405782c302a2 0x2fbc5fa8beb00c2 0x1e9a00ec5cf0926))) (q (q (w 0x2be2e7849317de 0x173c24982fb17e1 0x11b451b86e08f4f 0x99c3d34b938c8e) (w 0x173c5c98bef015e 0x124c5fb40af97c6 0x1e9e5fd85cf1726 0x1e9a549ca930981)) (q (w 0x2f8c5f780af0582 0x236c35a8b86815f 0xdba3d3c8b317b6 0x1e9c2f186810a86) (w 0x162436086e506ae 0xe0c5cf436f822e 0xbec1b7873d0f6e 0x18416482c3029e)))))) (q (q (q (q (q (w 0x2e8400e8b93015e 0xbec5f185cf0926 0x172a00ec7ff17de 0x7615f801d17c2) (w 0x2a42057c0410c39 0x5421b7c29f0536 0x17da3d3c05f01d6 0x103c58b47ff8bc6)) (q (w 0xc525d0c4f309ee 0x18625edc33d1472 0x2f8e24b8be1893a 0x2f325ecc05f17b1) (w 0x2ba5f5c6a70732 0x16ec38d40af807e 0x22a436583d50d62 0x11b420a4bef914e))) (q (q (w 0x2fde2dd88e097e3 0x2f125fcc5e30be9 0x27ac18e4bc583ce 0xbbc5ed88a70d4e) (w 0x1a9c1cc8a2697fb 0x3845fe4bff867a 0x2b9c4704bfd82a2 0x117c2604c0197fe)) (q (w 0x156c0794c0388c2 0xb343d1875b0f66 0x53c0a882990186 0x9d411c81e717fa) (w 0x2ee23adc2fb03ba 0x2bfc2fb826508ee 0x11cc23b85fa980b 0x20240728566980f)))) (q (q (q (w 0x30263f687b50e72 0x199413283b10e15 0x1ea441b8bab059a 0x118c3f486750f92) (w 0x2d843ff85f70f6a 0x14f42e2875b180e 0x11e44fe475b8b26 0x79c59b803b0162)) (q (w 0x301c5eb44798186 0x53c0a880c308f2 0x164c3ad8061058e 0x11e62e285c30a7a) (w 0x13b429f80c709b9 0x1140728732818f 0x118425084990ace 0x1a042f1866508ba))) (q (q (w 0x11640e814d018e 0x2c1148b2d15d1 0xe9459f8bbb021a 0xcf4453884d0d4e) (w 0x11408b88e70676 0x1c3438483ab06b6 0x1e841a986c5100e 0x79c1668bc30f46)) (q (w 0x77413a8239046a 0x2eb417786b9057e 0x128613c8b32808b 0x13b635c813d0675) (w 0x33c39b453f85de 0xb345e187a306ba 0x33c2aa816486bb 0x1dc43e98737082a))))) (q (q (q (q (w 0xd7413283b10f8a 0x17c02d8149028e 0xeac29f820f047e 0x19f433a867b0e1a) (w 0x301c25085f70bf6 0x2eb40d481ad008a 0x2f7424a8be6808b 0x2074063870d0e12)) (q (w 0x5443d086c50186 0x8e41668bc3029e 0xd765d682fb04ea 0x20c42aa87d317e1) (w 0x1c2424a86651782 0x17dc2fd867517b2 0x2eb45d9835d0ffe 0x2d721aec5cd08de))) (q (q (w 0xe945dd44a189be 0x229c3adc6a70a7f 0x1ae45fe8ad5067a 0x544070814f022e) (w 0x19d460247a980c2 0xcec1d589b90e1a 0x1ea40ee823f041e 0x18425d814f022e)) (q (w 0x2eb402285cd06ba 0x7435c82ef08f2 0x2d9427785f4808b 0x11e634c86f686bb) (w 0x11dc5b047a9863a 0x9a42ad8b5a93fb 0xdcc1f383ad12da 0x54407080c31776)))) (q (q (q (w 0x77411c81e7029e 0xb1416081af05f6 0x2cce2c9853d0d4e 0x1ecc1d6883117bd) (w 0x17dc3ff867512da 0x27f45998b5b980e 0xb0400e853d0b26 0x20b2599c045058a)) (q (w 0x3ca5b2cbc90f3e 0x19d43844bb38aaa 0x25b424a835d1783 0x1e7c3af87db1766) (w 0xf9c1d68b6504d2 0x3840618bbb06e6 0x8e40f3814f02a2 0xb1416082fb03ba))) (q (q (w 0x2ece0d785cd08de 0x2d944fe83ad1371 0x1ffc33a8a2097af 0x17da510cbd70bee) (w 0x1c241d6867516ca 0x11bc51084950e1e 0x2ccc2e68bb31443 0xb040d7801d0d4e)) (q (w 0xd72599c045058a 0x1b1438586650bc6 0x25b441887d5075a 0x12821aec7b30fda) (w 0xd742ad88b50d5a 0x2d6c11c815101c2 0x154c29e859313fa 0xd7616282c1035e))))))) (q (q (q (q (q (q (w 0x12861d686c50e19 0x25b42fa84951781 0x2d3427784a116ca 0x2ecc0a886ad116a) (w 0x17342378a210472 0x6bc00e8b3306ba 0x11602282c50582 0xd7646f87251149)) (q (w 0x2e7444d4a2191ba 0xcf41cb83149667 0x28844d68bee973b 0x2f0623b85f49767) (w 0x22d23d4c6a70f51 0x1145d94bd78d5a 0x2f7e2f180ae9767 0x1b2c42c81bb0115))) (q (q (w 0x237417782bf11be 0xeac1b983e68117 0x16ec46f4be78dee 0xb24119808a97df) (w 0x532022cbb3008a 0x1a0426e80c7019a 0xd6c1aa86e30bda 0xb3447587a11786)) (q (w 0x155c2ae81ad0b8a 0x22e13a86bd1756 0x2c42e184bb177d 0x1d4c3d28087059a) (w 0x2f7c3ac875f103a 0x30c5e780f30076 0x79c045814f02a2 0x157c2ae82750472)))) (q (q (q (w 0x2cca01dc6bd1756 0x171447583ab1686 0x15742a982bf0352 0x1e443a0811e8117) (w 0x2f642fc85e30436 0x53c0a880c3179e 0x2ef435e8bab047e 0x173424a8708818f)) (q (w 0x9dc37144dd8b26 0x18406345c38c92 0x13743d887a1059a 0x157417d803b0116) (w 0x170c5d585570abe 0x1ec43ac403b8d7a 0x53c0a880c301e6 0xf9a045c23903ce))) (q (q (w 0x25b436f80c7875a 0x6bc26e808b16b6 0x157c2ae82fb0076 0x1af42e18bab0aae) (w 0x22e26f8b5e8077 0x3ce36c85ed0d01 0x2e023d0ca370dc5 0x30c5e7481d85de)) (q (w 0x2d0e017800a946f 0x157409e8bef17a5 0x7600e80450076 0x170a01dc9ad1665) (w 0xcea022c64913e2 0x5c11f45c38456 0x39406684f29667 0x2d7e13c8bec96b7))))) (q (q (q (q (w 0xeda00ec01d11a1 0x1e543e28b8189ba 0xfa41aa8bb392da 0x1cc438d4bbf87d6) (w 0x1ab40888bba979f 0x16ec5e84bd3916e 0x8f40ee8bd30d62 0x45c5df83af0542)) (q (w 0x2efe1f483eb06e6 0x2eec5ecc6ad1165 0x2ecc150823d03ba 0xdcc5df814b01c2) (w 0xfac1bf83e906aa 0xfac2af85570dba 0x8f45de8b9a9767 0x1e543c781e104fe))) (q (q (w 0x2c9a5cdc7c50f92 0x2efe1f483eb06aa 0x2e8c10d87930fb5 0x8f46038bbd0ffe) (w 0xfac5df81e104fe 0x79c02f82429747 0x14f460185cc977f 0x11bc2ce85cc97db)) (q (w 0x202c5f6856708ba 0x1ef43df880f0ff6 0x25025f6c3870f6e 0x2fb25f7c4df0a52) (w 0xebc150824100c2 0xfa41aa82fb04c6 0xbec5d98ba307d6 0x1e2c5c087b29747)))) (q (q (q (w 0x17dc33a8bbd0436 0x78413f823d0ffe 0x15741aa8b9b164e 0x2e0617d85550ab6) (w 0x235c117810d0015 0xcec46e86a71776 0x304072814b022e 0x77439986b905de)) (q (w 0x8f454887b700b6 0xa9415083871682 0xdcc17d8b8104c6 0xfac1f483550756) (w 0x745d1855d177e 0xee2a9803a9683 0x20725c0c6a717ad 0x83c1204b9b8d72))) (q (q (w 0xee5a0803a9747 0x90a045c08b1165 0x2a9a5abc15116ae 0x22941cb88dd0d4e) (w 0xec2ae8b41003a 0x22e5ec808a8077 0x1c32553cb111775 0x2ec401d4b118756)) (q (w 0x39439c87f88077 0x16c0308ba10982 0x2d5c1b98b9e9683 0x1e9c5fa8b411767) (w 0x11c44ff4bbd8926 0xe9445349ff88da 0x2d045ab837307d6 0x124c5de89ff0f4e)))))) (q (q (q (q (q (w 0x745dec5cf0b96 0x1b825ebc08b0076 0x1fb427885450be6 0x2d6c01f8739162e) (w 0x2d040a782430482 0x2cea58bc4930f4e 0x90c12083550542 0x229c5a083eb07d2)) (q (w 0x172c4ff8493162e 0x2c5e35387a70b9e 0xec00e82fb17ae 0x1e9c5a04b3b8116) (w 0x173c2e589ff0926 0x7740708b9c9683 0x745a0824302a2 0x2cec0458b418076))) (q (q (w 0x2cee2c9870c8117 0x2f42045cbb10115 0x7745e9813d0d62 0x1e541d782a1047a) (w 0xfa45fd837306fe 0x2d6e2e5858907d6 0x6ec08883731655 0x226c42686ad173e)) (q (w 0x1fdc25c801d16b6 0x172c2498b930982 0x1fde030803b0b9e 0xa843cc8767023d) (w 0x90401f83e917f6 0x2cae0a781510186 0x2cac44d86ad1765 0x172c249824303c2)))) (q (q (q (w 0x743fb85cf1726 0x11b454947f78076 0xa845b64a9397e2 0x2cae1aa823d0bf6) (w 0x300c2ce83af164d 0x1edc3de880f0ff6 0x124c59581e1070e 0x2d5c0308a9306aa)) (q (w 0xbec1f583e906e6 0x173c2e58493177e 0x4d45b1459d9702 0x10e4407c51d0ff7) (w 0x15bc29484691222 0x226c45384df0b02 0x742e585890b3a 0x22e3fb803b0116))) (q (q (w 0x22a2c0c6c50e15 0x2c5c5de408b935a 0x22c01d801d05f6 0x745a0808a803b) (w 0xee0d788a4803b 0x23ba00ec9ad003a 0x1932045c46d08e2 0x19922cec7e91056)) (q (w 0x7446847f79072 0x24461bf89e6803b 0x2aea549c55d0b95 0x2b2c00e4b178d9e) (w 0x2cae35f86e4803b 0x1e72063c377018d 0x14fa5a0c2c1058a 0xebc1f4453f8222))))) (q (q (q (q (w 0x2d6e2c288c096af 0x22fa5b1c1111799 0x1f241db401d803a 0x266635c899896db) (w 0x25b25c9c20f047d 0x13542784b9f8942 0x2ece36786fa9763 0x2d8e356839716c5)) (q (w 0x2ef629484df178d 0x2f1e2c9858d0fd1 0x2f462c9858d0fd9 0x11a226ac4d51695) (w 0x24ba5a5c5b30b72 0xae451c4bd3827a 0x71c57c8aad14f2 0x2ab625e85ce94f3))) (q (q (w 0x2f5e292869b0c55 0x2c6658c83731475 0x11a253cca7910b1 0x1c7c0c14bd98872) (w 0x1aec3704bed863a 0x300e1bf83ea97fb 0x115a602c43f0a39 0x2dd24cac995085a)) (q (w 0x942284c0b857e 0x10b42284c0d88b2 0x304616488a4981f 0xc62609c3730dd1) (w 0xbbc5e94b0f961e 0x2ace1e88ab2982b 0x305e088838f0631 0xfa260cc4a90ce5)))) (q (q (q (w 0x2f8c2e64c1b86de 0x3076021843497c7 0x193420b87d91055 0x191c20788ee983f) (w 0x308602b825a91df 0x2f8c24a84910c31 0x308e10e833297c7 0x13da612c27d03dd)) (q (w 0x1b8a613c41301d6 0x20943264c2986fa 0x107c1054c2b8e7a 0x30b61cc83188417) (w 0x30be00387690239 0x16b42eec4c30bb9 0x30ce037800a9863 0x30d60ac815d01ee))) (q (q (w 0x30de03d810702bd 0x1ca418fc6a7063d 0x30ee2c485129873 0x101261ec5770a01) (w 0x4a41e08adf15de 0xf0c35983c6987f 0x2a1656f8a84878f 0x2b02620c7270786)) (q (w 0x4c428f4ac18092 0x311611483309887 0x29521e3c725078d 0x45c4764c478e4a) (w 0x312e080818a9893 0x313609889bb0a41 0x2b1e1cd8ac71519 0x82a627c2f30015))))))))) (q (q (q (q (q (q (q (q (w 0x1f4420b420b8842 0x182c3904c518e66 0x315632986fa98a7 0x10025bbc6b316ed) (w 0x1a6462942d985b2 0x315e1cd840098a7 0x2b4a62cc1010015 0x4e40054ad38572)) (q (w 0x148262ec13318b7 0x82c2804c5f89be 0x318602782308417 0x2852631c20f0661) (w 0x247a632c38b1652 0x13ca633c39f0b0a 0x25cc2514c6981da 0x25ce26f84fe8947))) (q (q (w 0x2a3257ccc6515f1 0xf24202871d055e 0x283a632ca15037a 0xf3438e871b15a6) (w 0x71c594840098d7 0x14c420f84fe98db 0x82e298820a98df 0x15dc37c4c718636)) (q (w 0x76e0ed8aae98e7 0x2b42516c3a11459 0x4fc62f4aaf821a 0x2cbe0868b2e98bf) (w 0x63e0c781950309 0x6562ab858b0b95 0x31d61bf8b5f07d5 0x150e29e854309e5)))) (q (q (q (w 0x140a63bc6bd0d01 0x69263cc4ff005a 0x10842804c7b8576 0xe7c37b4c7d821e) (w 0x19a421d862698ff 0x7f418a4c818d5e 0x130c2eb4c83869a 0x1aa420f8504990b)) (q (w 0x32261cf86f8990f 0x2502645c1c302bd 0x1a8c63f49418d6a 0xd2418a4c8d8e4a) (w 0x17fc2834c8f83fa 0x32462d7871c8bff 0x303a5b7c6a516dd 0xe7437a4c0f981a))) (q (q (w 0x324e32986a30d96 0x181264ac6cb1389 0x1a945764c97883e 0x326632886fa95db) (w 0x4040c5801f02ad 0x147c2568520803f 0x32760d785ca9937 0x5524e9c1c113a5)) (q (w 0x141203fc1c100fe 0xfa264fc5030902 0x120c32c4ca18592 0x329625986729947) (w 0x2dc2653c1bf0bb1 0x137c2948b718d4a 0x32ae03781569953 0x2dba656c5b912a9))))) (q (q (q (q (w 0x14ac4aa4caf8c8a 0x15344e04cb18b52 0x32ce26485d69383 0x54265ac397191d) (w 0x107c2804cb780c2 0x196a65dc10b1973 0x138c6434cbd852a 0x33062f38606997f)) (q (w 0x319a661c5ad0bad 0x1b442a84c678d4a 0x12a438e4cc58b42 0x13846624cc7894e) (w 0x33261418a46998b 0x562665c4e71281 0x2144c14ccd8206 0x33462c284fe999f))) (q (q (w 0x32ea669c1dd0c09 0x15742784cbb8a6a 0x25ce20f897299ab 0x147a66bc4e50a3d) (w 0x97266cc4e50b66 0x3e465f4cdb844a 0x32fe037815c81f3 0x7440ac4cdd825a)) (q (w 0x33861ea833a99bf 0xcea671c1b107d5 0xa8c3334ce58d72 0x297e3598a5e99cf) (w 0x89419b4ce98d96 0x1240258c4c99d7 0x154c37d404b8d72 0xbbc355831a989b)))) (q (q (q (w 0x564227815499db 0x7f407b831a889f 0x2140ae4cef8d56 0x56e667815a99e3) (w 0x552667c53719bd 0x1e3410d4cdf83a2 0x33d6146820899e7 0xc62670c6b319c1)) (q (w 0x7f46764cf7867e 0xf045bb4cf9867e 0x19744f68ce096ef 0x27b630e8619041e) (w 0x10b267dc37d07cd 0x10b62288c0d0906 0x19ca59cc3cf1671 0xbc418b4cfd855e))) (q (q (w 0xb3c4b04cff83fa 0x340635b833292c3 0x118a681c4d30a2d 0x2fba682c4770a7a) (w 0x1adc5014bef8d6a 0xbe01782089407 0x186430e82a3042d 0x34262f38a249a0f)) (q (w 0x2eca685c1470b99 0x1d0a5d9c2710726 0x28ea686c0e701de 0x31541384a3b8aba) (w 0x31561e883cb13d6 0x343e26184c908d1 0xa4c688c36504e1 0xcc2689c6f70de6)))))) (q (q (q (q (q (w 0x15c42344d158252 0x210c1834d178b06 0x25ce35489729087 0x1b924c7c127131d) (w 0x6c6174d198702 0x13bc183830b05d2 0x7dc16b825a9a37 0x14b428e4d1d80ea)) (q (w 0x18f46844d1f8262 0x25262ba89489a13 0x11dc079827d1855 0x1ba2690c6e50dc6) (w 0x12dc3384d2384fa 0x348c1824d258576 0x1a645554d238702 0x1c9c2028a8d158e))) (q (q (w 0x2b1e35983450786 0x1b22693c491086d 0xefc61146c98fd2 0x1ab40898b009a53) (w 0x2b865208ae09a57 0x26a2696c5a71a3d 0x1adc55949a9867e 0x34be15582589567)) (q (w 0x1452698c3d10661 0x2a62699c7210b12 0x251428a4a998456 0x13043fe8836928b) (w 0x11bc38484dd0cca 0x16440d785cd0b96 0xc7e081831e9a6b 0x1bd269bc69f0635)))) (q (q (q (w 0x291a69cc57b0cb2 0x70c2024d3b8406 0x137c2948c869a7b 0x35063a780629a7f) (w 0x9623f5c7b50fd5 0xabc47c4d4383ea 0x1c8434b85249a8b 0x1af42c887089a8f)) (q (w 0x352e2ae89049a93 0x257a6a6c64d0dc5 0x14ac28e4d4f810a 0x1aac1c48cfe9aa3) (w 0x1b40aa4cff8692 0x6b42e54d53825a 0x355e0a185189aab 0x3566354841f0a0d))) (q (q (w 0x26d26adc2f50665 0xa5432c49b586e6 0x14dc1d44d5d8916 0x5526afc3470753) (w 0x358e0428d618252 0x1ef26b2c08502a9 0x359e1c284170fae 0x141a6b4c5850ded)) (q (w 0x3845394d6b8d2e 0x34f61a78d3c94e7 0x29fa6b4c6cb1ad1 0x1b0c3404d6d85a2) (w 0x159e23785669adf 0x69264ec5911939 0x27ca04ec09d07a2 0x35c626e84910cee))))) (q (q (q (q (w 0x2aea54cc6b71531 0x2a844a24d7385ea 0xccc08b869d0a32 0x35d62c886b70662) (w 0x5626bbc1af07d5 0x18cc5724d79868a 0x332e0928cca95cb 0x2d726bdc2bf139d)) (q (w 0x2d762c284df0d4a 0x2dd26bec6bb0e35 0x122c65e4d7f899e 0x324e3928c92997b) (w 0x3e24b9c52912e5 0x14bc66540f98a6a 0x2c0e19f8b029997 0x2f7a6c0c6331521))) (q (q (w 0x1aac5164bdf8c66 0x31be3548c6e945b 0x33ba62fc6b918bd 0xd1c6a94cef869a) (w 0x210629888409b07 0x23ba6c2c6330ffd 0x2457848ef8ac2 0x2bc63568c168013)) (q (w 0x76a591c6a71645 0x73c56341db8e52 0x305e0d58ca0958f 0x3102022c2750089) (w 0x1acc6354c4183ae 0x2f3e3578bce98d7 0xb8a638ca4118e1 0x33ba170c2e104d6)))) (q (q (q (w 0x1c400442e385e6 0x2fd62b08bf48013 0x22a4ffc46f13fd 0x1ab4638408b8ac2) (w 0x18dc31c88ce98e3 0x1ae4583852099df 0x7d45ff4b079512 0x15542ad84629b0f)) (q (w 0x27ee2f189fa9b13 0x1be43d486970bfd 0x4441d285850dee 0xa3c65185068bff) (w 0x262c3d486f90d2e 0x1a942c28111074a 0x328e31989fa8f53 0x1be46aecd5d0315))) (q (q (w 0x36361b7823c9b17 0x8fa6c7c1ed0611 0x278a6c8c21500b6 0x120c37c49e38e46) (w 0x365626785de9b27 0x20725eac6b317a9 0x2bd44704d978782 0x2f2a6ccc89710e2)) (q (w 0x366e0a8814f0186 0x27926cec1190a29 0x23b428981190862 0x1ecc408859a93cb) (w 0x1ac427285249b3f 0x118c2ac84f09b43 0x36963a18c511b47 0x369e2b08a2309e1))))))) (q (q (q (q (q (q (w 0x13c437280191221 0x1d64078491189e6 0xd346b24da98e66 0x36b613a81f29b57) (w 0x49609280f702b1 0x36be29981d902bd 0x1c826d8c66b0c59 0x9f43274db38cd6)) (q (w 0xcc26dac5f90bea 0x2af26dbc3c10686 0x20ba6dcc343044a 0xbbc67b4dbb81da) (w 0x36f61bf86e499ef 0x344253ec3d714f9 0x6140c382b70522 0x2a1a148c1a112ca))) (q (q (w 0x1c2215bc6b5087e 0x10da4b2c6c30b2a 0x2de42eb4a878fce 0x16542cb896c96f3) (w 0x1bf617386fc9a23 0x36fe26684c708d1 0x141a6e0c72317a9 0x172a6e1c6870d36)) (q (w 0x2a237c5cd08de 0x88c12f4dc581fa 0x197c46b4dc780da 0x372e1a388709b93) (w 0x37362b387b51011 0x373e39f8791042d 0x179c112863d0c51 0x17dc23a864e9ba3)))) (q (q (q (w 0x27ee0f285e313f6 0x1a3434c821d066d 0x9c26e9c6fb1766 0x1a643678337043a) (w 0x1ccc3a34dd58d1a 0x85a6ecc0651baf 0x1c3a6edc7990f1a 0x15043644ddd8b2e)) (q (w 0x1c3a364c6811742 0x200634088010b22 0x2e862c3857308d1 0x2c842a484b308d1) (w 0x249c2438725188e 0x1acc1cc86a7175e 0x4dc28f49278792 0x364a5d7c4e70d72))) (q (q (w 0x7941844d938902 0x378603e800a9bbf 0x18fc3144de384be 0x62a6f2c69d0d26) (w 0x2b526f3c2950526 0x20142b14de98682 0x9a45b64deb8f62 0x37b60f5830496db)) (q (w 0x36a26f7c33f144d 0x162c3f64df18186 0xa7c3324df38b1e 0x2bec10e8a089beb) (w 0xd045684afb8662 0xf343904df7820e 0x33ae35b8cea9bf3 0x4246fdc5350a01))))) (q (q (q (q (w 0x44c2834dfd8842 0x1adc6e84dff8d5a 0x380e2ae84f29c03 0x10da702c10502b1) (w 0x562703c7ed0fc2 0x3440af4e0981ea 0x3b40a64e0b82ba 0x383e098815c9c1b)) (q (w 0x31861998c610669 0x42603d81091b5d 0x5726d7c0e11ab1 0x14dc0428e118252) (w 0x38560e581a49c27 0x293a543c743150d 0x18bc527c33b085e 0xbc3004e178d6e))) (q (q (w 0x4040aa402f8c06 0x386e3578c469c33 0x145a70ec3410635 0x137c63c4e1f985e) (w 0x245a710c5770d4a 0x37b2711c5370252 0x38966ed8ded86f6 0x257268ac3471a29)) (q (w 0xbbc199495d810a 0x25761a6895c9c4f 0x38a613d827f0bed 0x38ae1ba837b0f3d) (w 0x1472716c68b0665 0x16a45d74e2f827a 0xddc1bf896c9c63 0x38d60f182429c67)))) (q (q (q (w 0xfaa6ebcdd700c5 0x6bc1f44e3784f6 0x38ee3c087989c73 0x38f635f85590dc1) (w 0x38fe3418693062d 0x317a720c0e7185d 0x317e294823100a6 0x1b8a721c55d1461)) (q (w 0x104c4f24e458d7a 0x39262ab8a969c8f 0x171a725c1dd0615 0x3b458e4e4d8b22) (w 0x394601582089c9f 0xc1227dc03309f5 0x197c3844e5385ce 0x3a420a4e558b26))) (q (q (w 0x2f0a72bca430612 0xb141214e599756 0x14446834e5b83c2 0x29a272ec5e317be) (w 0x29a627182f70266 0x397e08c80e50299 0x39860f384130bf1 0x854731c43315c9)) (q (w 0x29c62958a709ccb 0x399e231877b036d 0xec2734c355129d 0x175a735c7950f8a) (w 0x39be2988e6d899e 0x25ca738c2a10481 0x14f43704e738b0a 0x50c4824e758d7e)))))) (q (q (q (q (q (w 0x46c3a14e7791da 0xde43714e798232 0x17cc1824e7b8d82 0x39fe19f88e69cfb) (w 0x2a4a740c40d1309 0x33ea741c55d1cee 0x20242b24cfb835e 0x3a1e2cb8e858f6a)) (q (w 0x3a12744c5310bad 0x133c2ed4e8b88e6 0x1ae409e8a6c9d1b 0xebc1d6879c9d1f) (w 0x369e2698da69d23 0x118a749c53702b1 0x15fc6444e958932 0x43c27e4c898e52))) (q (q (w 0x3a5e2bc850089fb 0xe1274cc6750c35 0x386274dc73d0f6e 0x157c5564e9d80f2) (w 0x3a7e1cf8406955b 0x186a750c1cf0801 0x2f3a751c2a1054a 0x12e42294ea58b76)) (q (w 0x3aa62978cf09d4f 0x532650c1b11941 0x902755c05b0236 0x10dc01c8ead8086) (w 0x1f7c73c85171d5f 0x2162758c7b308c6 0x1541d58c170136 0x2c221822f0676)))) (q (q (q (w 0xbbc35b810d01f6 0x3aba60bc88310de 0x5143a185170fce 0x1a1c3174eb380b6) (w 0xdcc28b831d085e 0xeac1f483e50286 0x90c10781dd0676 0x3ad617786b70482)) (q (w 0x144c75bc0411be1 0x340a75cc4d311da 0x1f840788eaf0186 0x3aee23187ed0ec6) (w 0x79e00781e70485 0x59c36a83cb06e1 0x2c1c7827108d2 0xbbc04d80a10146))) (q (q (w 0x3af62d78dc08dab 0x90a75fce070a2d 0x125c28b4ec18036 0x3acc762c8ed1d87) (w 0x18342698eb5028a 0x1b52759c0e501d6 0x2dd405e808d011e 0x2b6c26781d5017e)) (q (w 0x2a759ceb30dab 0x8bc0b380ab1afe 0xf5467081a1034a 0x250c46f85af1aff) (w 0x123c23084990aca 0x1f9c40681bf1d5e 0x183447685131cf2 0x13cc27a84731192))))) (q (q (q (q (w 0x6fc6bf4eb589a6 0x3ac4247859711be 0x183475a85890a86 0x13cc27a84731192) (w 0x104c36a82ef09a6 0x23444378eb309ea 0x305c26988c91106 0x133c59680be8dab)) (q (w 0x6a40d588590796 0x12dc1e68672965b 0x75405f80bd011a 0x2cb41f48adb099e) (w 0xbbc19d82b90756 0x1884464888310de 0x188631d86d50c46 0xa841aa827b0f39))) (q (q (w 0xfac12082430e7e 0x50c0a2811b07d2 0x52471b81f28c47 0x145a596c241047a) (w 0x305e73c87430866 0x118c20b853d1761 0xd46814bb18fb6 0x35fe10a84330482)) (q (w 0x69402682b30461 0x6fc67083d51c6f 0x1f647488ddc9d67 0xf9275ac41713de) (w 0x3b1e3d7835b06ae 0x103c2788d050be9 0x145c24b85450fda 0x3ac269862311da)))) (q (q (q (w 0x1ce4763868101ca 0x3ac2698c170e7e 0x3b262f18d7f01ca 0x7bc34086db1b09) (w 0x1e143df8ec7070e 0xfac39f83551c52 0x178c0a18bdf07d2 0xd861b085468db7)) (q (w 0x2f062078bc109e1 0x2a4457284990ccd 0x20e45e48d85046a 0x1282765c36f105a) (w 0x197c3ce84630b2a 0x2f246c282351522 0x305c39f882d1d96 0x8d673282c1058a))) (q (q (w 0x1fb41f381431d89 0xddc340855906b6 0x1ce43ce86c117f6 0x39407584d30e7e) (w 0x1f6c20b8da29d8b 0x15942a086809b47 0x305c39f880d1d8e 0x150c24b8e849d9b)) (q (w 0x3b3408c88ed0a2e 0x104c279847305f6 0x39942f184d309ea 0x27942188be09d9b) (w 0x2f862698c1708c6 0x8dc4b686491b09 0x78454b42378426 0x8dc767ca91047a)))))))) (q (q (q (q (q (q (q (w 0x178c35e868105d6 0x23b428b84971b3e 0x15645f081191cbe 0x8de73285e309a6) (w 0x104c27984731d9a 0x3aca766c4d309ea 0x12644a14eb38b5e 0x3b4e2cb85131da3)) (q (w 0x361276ac1ab00c9 0x8e42a1849716c2 0x46472f88ed0a2e 0x104c2798473046a) (w 0x1a0276bc4d309ea 0x361457f86d905d6 0x23b428b8239092e 0x15645f081191cbe))) (q (q (w 0x11cc2f18e651dae 0x134c27a841309e6 0x3b3446b4ed78582 0x3b3476b88d69d9b) (w 0x150c40685649d9b 0x11cc28b85131cf2 0x3b6626984f309ea 0x3abc76dc4610ac9)) (q (w 0xa8436e83e49dbb 0x1e2c763821b0d02 0x46c2f787370e7e 0x397c0a682410486) (w 0x3b7276fc41309a6 0x3ac276ec7e7101a 0x39e44768543092e 0x13d42398ed91dba)))) (q (q (q (w 0x8f276ec4d309e6 0x1b7410786810bde 0x1cfc1f58ce11d8e 0x4640a38ee191be) (w 0x125c24c88ed1286 0x134c27a841309e6 0x165c7704ee380b6 0x145c2898119028e)) (q (w 0x156402d8eb11dc6 0xbec1778edd1dbe 0x13d420984f308e6 0x10da76ec60d09a6) (w 0x1b8a76fc56508c2 0x86c360823f0be6 0x1cdc39f878b0f3a 0x5340a8811b07c2))) (q (q (w 0xb0416284131cbe 0x203476f8ed89dc3 0x53408d8e790fce 0x134c27984f508e6) (w 0x18946708a949dc7 0x1b5422a80bd0576 0x3b8a310c2ef0c42 0x72431080571dc2)) (q (w 0xafc56d88c9099e 0x504766860d1dba 0x13d4209840d0bd2 0x7242ef462189a6) (w 0x19d42f18d348dab 0xe1c1318e29076e 0x6bc71c83eb06aa 0x3b3669385129a6b))))) (q (q (q (q (w 0x34d476b8df30b9a 0x184279855d08e6 0x39e43f3873902a2 0x1cfc3df87370f8a) (w 0x6bc0a5811b0232 0x34d626984f50826 0x3ac276ec4970f61 0x3b744028565046e)) (q (w 0x13d420984f308e6 0x34d424b854309a6 0x8dc76b8e06846f 0x5342a1849700b6) (w 0x188408b88ed0a2e 0x13cc23982fb1a6a 0x8de44184d309ea 0xb141608ec50469))) (q (q (w 0x178c7328bc11d92 0x3ac17d823589a6 0x3ab2310c23701ca 0x39e43a1851700b6) (w 0xa841c383e29a6b 0x396c120821b04ce 0x3aba1c3c143028a 0x134c4768517092e)) (q (w 0x134c69a87e70c46 0x1602756c0e501d6 0x3a442cb8eb19bea 0x20cc75887989d93) (w 0x2f0433a870a9d63 0x3b5e41c84631bea 0x20c433e8bc10f65 0x1604362866506c6)))) (q (q (q (w 0x3b5c3ba879f02c6 0x17b41bb86e282c7 0x3b143cc823f0cea 0x1ce439b878b0436) (w 0x39407581450236 0x2fea2f6c2c1058a 0x1dd63f687990ab2 0x367a595c5591655)) (q (w 0x2fd42f6416382c6 0x237c2d78dc111ba 0x188c5a084a11192 0x3ac476811b0e7e) (w 0x370446f4ec581ca 0x2d0476488c911ba 0x20e43dd878b070e 0x396c39c87370e7e))) (q (q (w 0x16240a2811b1cf2 0x1a9c1d28b54870f 0x16c02188dd047e 0xe1c28b8497150e) (w 0x39407580e109a6 0xbec11b86211d8a 0x3ac2f68622870f 0x58a2f6cbf501ca)) (q (w 0x53c1ef83e11656 0xb043ba873900b6 0x145c24b8ead058a 0x134c1c38bf50bda) (w 0x188476280e501d6 0x3ac11a4163846e 0x15543f6423581ca 0x144c23785cb0922)))))) (q (q (q (q (q (w 0x173a1c3c4d30b9a 0x37cc6c485ed93fe 0x39e439c83870b1e 0x2a1a310c1af0236) (w 0x145c0a7858f00b6 0x6bc269862111da 0x3ac17d8163046a 0x2a9a0b1c23701ca)) (q (w 0x8d635383a50afe 0x8d20b1c1631105 0x103c2784235837e 0x1dd624b8a86846f) (w 0x2e8a553c0e501d6 0x2e0c1e08331057e 0x2d56453833d072e 0x1c4418b833d1151))) (q (q (w 0x904121861703ba 0x1c445258eca8e23 0x1a9c17283a5124a 0x2e0c0868b668e23) (w 0x227c1d28beb17fe 0x5440d48b550e22 0xcf445247118bd2 0x22a25d1c3a51646)) (q (w 0x3ab63948dc18e1a 0xe9435389251746 0x6ec5c14ba38bd2 0x214c44f8b29074a) (w 0x190c22a4ba39746 0x2e8c465885b099e 0xd4c388805700c2 0x103434087af06b6)))) (q (q (q (w 0x154c2aa85410ab2 0x17a417d84f309ea 0x23b408c811702c6 0x2f04289860d085e) (w 0x17e21a9c4d30bc6 0x3842778541148a 0x19e41b087ae8e23 0x7745c98ce086c3)) (q (w 0x2fac5dd88a905de 0x1c441b086810d86 0x45c17d86a7074a 0x1c4607084d311da) (w 0x291645381bd16a9 0x156435f83610d01 0xd4c0a28711148a 0x2f0473c873f17c2))) (q (q (w 0xbec26985e31cc2 0x46c08c811702c6 0x1adc40e435391da 0x247c522c8db0e23) (w 0xe9435388a50782 0x51c5d68e7096ab 0x1c3c2e686c50762 0x45c2b28b550e12)) (q (w 0x22a25aac6d70aa6 0x1eba5d1c89f1d7a 0x1adc6cb4e7186b6 0x11cc0b18b549b2f) (w 0x1f1473c880d09e6 0x126424884610e6e 0x46c27a8413150e 0x144c1a988ed0232))))) (q (q (q (q (w 0x2b9c5224b5589a6 0x176c0b58d0e948b 0x72c2d787270342 0x23646cb88a69d8b) (w 0x3b261e08a449b2f 0x2d546cb8943114a 0x13d42098a870932 0x45c269851302c6)) (q (w 0xd4c476811b0232 0x90c14d821a96ab 0x3843ad4ecb847e 0x1cdc3c58ecb03ba) (w 0x2d540a2811901d6 0x3b5e476811b06a6 0x62c51f808f08d1 0x15b42be84689dc3))) (q (q (w 0x154c2e4889f1dc7 0xe3c5dd86891dc2 0xbbc5b58ce10456 0x3b24451884d1152) (w 0x126424d80b11286 0x2a1c043848f0922 0x78476b8d9717ea 0x1e2c3a88ecb03ba)) (q (w 0x50c0a287370e66 0xd4c5aa80e101d6 0x144c08b81190236 0xd4e0b184d311da) (w 0x18424b85c51ccd 0x46472f85170296 0x58c279854317c2 0x2f047308e6506a6)))) (q (q (q (w 0x2e8a24dc4d30bc6 0x172635383a5179a 0x10123a8cb2b114d 0x24544708b558e4e) (w 0xe5c1944b6b872e 0xca619e83310666 0xcf43728b6b1195 0xd5c2e487510782)) (q (w 0x15142ca86810f5e 0x2f8439f858b0a7a 0x2f0424d80e101ca 0x134c2f18e651cc2) (w 0x126e1a9816305f6 0x159476c8edd1009 0x13cc27a84730a86 0x39e46c445c989a6))) (q (q (w 0x17142c7814b0ea3 0x5325b5c4d309e6 0x2f8673c874300b6 0x1f7c28b8005086d) (w 0x118c3d98e7917c2 0x43403b8b989cbf 0x5a400582710112 0x13415980ab02ce)) (q (w 0x6fc0d281a10676 0x145c454811707aa 0x227c24784970b2e 0x2dac72f82ef0d6e) (w 0x10342a185891146 0x134c27984f508e6 0xf0408b8a449733 0x134c24b85970a2e))))))) (q (q (q (q (q (q (w 0x11cc2098b991cbe 0x134c27984f50a86 0x2e66021823e948b 0x397e08d805b0a2e) (w 0x145c3c581451d95 0x134c72f8aa70e6e 0x2e3a553c0e501d6 0x1b9c34083570f56)) (q (w 0x151427885f30bde 0x28342cd4b8f8a7a 0x1b8a732c4ef0be6 0x1604738835501e6) (w 0x1af45d5879d0cca 0x3994278859b03c2 0x1fa469a88151062 0x3ac23187b50f66))) (q (q (w 0x2a9c0f08b8f17ea 0x134c17d8a4501ca 0x133c605800a971f 0x8bc05581670482) (w 0xcec0d281a1041e 0x45c0a281bf07aa 0x125c2cb85171152 0x134c44f8b8f091e)) (q (w 0x1adc1778a450b12 0x2ff45e74b8f9146 0x22a427883d50be6 0x2e3c2e085910aba) (w 0x134c451875b114e 0x2a9c0ee80e10b12 0xd4c24d8163148a 0x38455381dd173a)))) (q (q (q (w 0x58c1a9849b148a 0x15fc6c541639106 0x15921a9c1d70e52 0x2594742449b900a) (w 0x2dec3874a458dae 0x22a45228d890e12 0x83c109861719c2 0x3144009801b047e)) (q (w 0x46c08c81170862 0x13cc27a84730a26 0x3142522c8ed09a6 0x2dee08d8aa78232) (w 0x83c3154b8f88e6 0x4c00d823f0c76 0x228c35b85e7171e 0x22842698513085e))) (q (q (w 0x2e741778a44973b 0x23b426984f309ea 0x1bec35d8708948b 0x29144a188a6979f) (w 0x83c30b8ce11152 0x3144009801b047e 0x46408b82ef173a 0x11cc28988ed0236)) (q (w 0x291626984f309ea 0x2e761778ce111bd 0x83c30b83df0e1e 0x6c3d3823f0486) (w 0x3b7a5fecc510026 0x1e2c3c888070fca 0x6c3d38ecb035e 0x1b5c5fe8b8f0026))))) (q (q (q (q (w 0x46408b84d30a26 0x35325fec4730236 0x25b44128c0b8d82 0x3382732c5590f62) (w 0x3b264708e6785de 0xb141ef870f1cca 0xf8410782130c2e 0x6c3d3823f0486)) (q (w 0x11cc2188c510026 0x3b6636086e29daf 0x10dc3ca84610aca 0x201c40f87e50c9a) (w 0xa6c3c58791058a 0x3b2c12181af07c2 0x4c00d87a7047e 0x29145fe8ed7171e))) (q (q (w 0x144c27984f508e6 0x46c08c811709a6 0x98c10d480791da 0x3b2c6d681f30482) (w 0x12845a08622948b 0x2ff608c811b0e7e 0x98c13d83b707c5 0xf8e6d681f304ca)) (q (w 0xf8c11f820f1739 0x1f143c288a517fa 0x50c0a287370e7e 0x58c17d880701d6) (w 0x23b408d8119022e 0x201e1cc8b8287c7 0x3b2a579c33d15e5 0x185c24c84630f26)))) (q (q (q (w 0x8fc1078af297fb 0x2e3c009801b1daf 0x23b408b84f309ea 0xcf418a4edd89a6) (w 0xafc5da4edf83ba 0x2ed61cb8edf0486 0xf8c76e80e1028a 0x1ec21f1c16311da)) (q (w 0x15944028b9d0b2e 0x1a0276ec5c50dae 0xd5c2c086138c26 0x399468883551dbf) (w 0x118c3bd81b7058e 0x3acc45485970d7a 0x134c44f88a705de 0x3b74306829b0b8a))) (q (q (w 0x399424d4ee1841e 0x3241b1449b8f62 0x1934412876f0e7a 0x3b2433e86750dc6) (w 0x126c24e85970c32 0x3b841f082c507be 0x171428881171dba 0x90c11f829b041e)) (q (w 0x2a9c3d380130036 0x13d42a18eab08e6 0xf8c26984f302c6 0xd8e73388a88193) (w 0x1e2c3d985971739 0x83c08b80c91d96 0x2a9c009801b047e 0x150c75584f308e6)))))) (q (q (q (q (q (w 0x134c27a816307c6 0xd5c309894e8193 0x1af44b6849b06aa 0x3b2c0db859b058e) (w 0x1ed43c9877b102a 0xa6c2e284d308c6 0x322309c243047e 0x2a9c009801b1dae)) (q (w 0x11cc7558163022e 0x32626984f309ea 0x53424b805f13dd 0x150c23980c90a2e) (w 0x58c26984f309ea 0xddc60540c987c6 0x188c5a082c50edf 0x165c30f820f06c6))) (q (q (w 0x37cc5d88565093a 0x20ac39c8743022e 0x1e145228733100a 0x39439b878b0e7e) (w 0x14f417d811b01d6 0x25a3dac511028a 0x5a40058271013a 0x61c013828d02ce)) (q (w 0x6fc1d2818b0eb6 0xf9a04ec89f114e 0x8fc1d686c51dbe 0x188e3118dad1682) (w 0x15842ad859b013a 0x14f43da845d08d6 0x3841f185890aa6 0x134c4088143022e)))) (q (q (q (w 0x1e2c39f8785148a 0x3ac0a280e50e6e 0xbec0b1811b0192 0x2742bf88a68f6b) (w 0x2834311809d913e 0x45c07085890b36 0x1e1452288110286 0x51439b878b0e7e)) (q (w 0x11d42e782fb0236 0x117422f846b08da 0x134c3da84f116f6 0x39407583e302c6) (w 0x3845da80c90286 0x397a0a2c0c9028a 0x1e1c69a87431b5a 0x1d6c103800a8c47))) (q (q (w 0x27445381330272 0x118c2358561013b 0x185c385475b9142 0x2d041ef823f0d8a) (w 0xf923dac7851b5a 0x7cc340827b0e0a 0x9041218ec70c2a 0x1cfc54387850f6a)) (q (w 0x1e0475847b5892e 0x9d41608dad07be 0x1ed42198e5f1d5e 0x1f9c28b8497029e) (w 0x18445f247b58c46 0x3a44362858107ce 0x1a022c0c2c51682 0x2cb476387050c2a))))) (q (q (q (q (w 0x2a1c3c2858107d2 0x1ed402d81490e7e 0x16242cd875b0b03 0x394311881b01c2) (w 0x125c17d816301d6 0x14f426981450a2e 0x125c6c480c907c6 0x51431183e30a2e)) (q (w 0x58c06480eb01ca 0x2723adc4d305f6 0x118c2358475141a 0x2ec204ec5890b2a) (w 0x2743dac59b08be 0xf8c28b849701c2 0x3940a286231036 0x13c417d80c901d6))) (q (q (w 0x58c45084d30eb6 0x145c24b8580813b 0x1ed426980eb01ca 0x188c40d8517092e) (w 0x27426980eb01ca 0x58c064814507c6 0x9dc121409d85f6 0x1606360838304f6)) (q (w 0x10cc72f8dad1d5d 0x1edc3de87330f06 0x105a3dac6230fce 0x22940d785cf08da) (w 0x39431187db013a 0xbec0b180c901d6 0x276269875b09e2 0xd4e462835311a5)))) (q (q (q (w 0xd4c3adc6ab1799 0x118c2b08353872e 0x14f426982fb0c46 0x3842698517092e) (w 0x1d6a3dec0eb01ca 0x28341a94b2d872e 0x105c22f84750b36 0x206c3ed8517092e)) (q (w 0x134c27882fb0c46 0x3ac07280e10f7a 0x75c1e18b5486a7 0x231446a8397067a) (w 0x8fc6d682408f7b 0x2e765f588d296ab 0x16025dac3970eb6 0x173c37086e90292))) (q (q (w 0x1ed42368475176a 0x1f6c28b80e1082e 0x13c41ec82fb0c46 0x188c04e83531b12) (w 0x3940a28517092e 0x134c1f180c901d6 0x314204ec16305f6 0x4c62840c988e6)) (q (w 0x125c00989ee828b 0x5420a4c517029a 0x2dac2e281638026 0xd4e26984f509e6) (w 0x11cc47685430291 0xf8e26984f309ea 0x176a04ec09d1105 0xe122c0c4cf0e5a)))))))))) (q (q (q (w 0x79418582e71c52 0x185c50346239112 0x12845a087af12ca 0xc2c1bd89fa8f6b) (w 0x24bc44c49fb83ca 0x188c3da89fb16d7 0x2a1c2f1868105ca 0x1efc2b284610a82)) (q (w 0x1b7c18546238e7e 0x27ee6dd81e50f6b 0x45c3118bb5912a 0x13cc27a84730236) (w 0x144c5f0882d101a 0x188e476811909a6 0xcdc35b86b311b5 0x23b43118b8e97c3))) (w 0x188e26984f309ea 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(4,8523422683936004055175),(14,8412530502476195242009),(15,66498889919009148279898245),(16,846777897163235461),(23,604186074354943536044875022504),(29,105559626096665),(34,563007134804353069),(37,7969961814927749488775),(40,1107994922089595015),(57,936832844864536709),(63,6789163011584847675537),(69,68725181653069),(78,6678478016600699740185),(85,113260906021007),(87,468430992672219143),(99,572025876515348512),(100,3689767687441614946308),(121,37782953708079925550268453),(124,125908376821907),(132,8301994206005149507717),(146,65289927187903518518485139),(162,3689691126247949672454),(164,16617276999079299553541270503644381204),(173,4949472509237705193106983221379220),(177,310765968152494085),(199,1004423673317326988),(202,563003285842878496),(237,1139534413736378513),(243,3837377657284981858309),(261,68010194880076613185478804),(272,1040433780048076967),(282,9335079445719279796372),(283,454914145604223053),(294,58337681405923517195878537),(308,220455974060076),(328,67103500276664964442407060),(331,8707709976289488437393),(347,1040455223679320279),(364,58337681405931763935740049),(368,105564995911824),(369,1031423831812808851),(374,1842004136921817106),(394,846777897163456660),(399,77380587377133459514589337),(404,7121298995898836369556),(408,104465954029718),(412,382835107532316694),(425,3579096240098713477140),(430,141304223744064),(432,1000283964893958988116212998162),(433,7084364967106554347584),(435,9298023808193998979227),(438,9076897086833086128283),(439,468430992873758767),(451,14610258207224705490976),(455,12685058222),(457,16980091054),(468,8301863588420205617300),(473,174830805057599),(474,4501460462632102674469),(477,12953575596),(478,140200686117036),(483,1148557006153908384),(486,17114325164),(497,3689740674640413638676),(502,9445602261634255282336),(534,71637415128356456358346950),(551,7268845915344198615188),(561,224306412503116),(567,53332622811168),(572,9445872510600199241907),(578,108313439240333),(589,16617297288917450245978162564323196972),(592,69825297129531),(593,38387453479846891496267846),(618,53332421550148),(622,572024229395554336),(630,118210252128422),(637,8006846303025088307207),(638,1031445275444158597),(640,990910679573102740),(644,9261364524272049627284),(654,999917878962077846),(657,123709488226454),(671,1139544860438995108),(673,52232909922324),(691,12839492372788973043793),(704,628949710585643654532501340305),(718,4021840617514677665836),(725,140202833862860),(737,9076838520244573429910),(740,307038147467718293178493861892),(750,9445746397715736682656),(754,213861857525859),(758,31435797989182994966487072),(767,9445872510600803426485),(770,1062977070777794724),(773,131401304367238),(777,6277739328369243508021915984520624805636989188423011235069958),(784,17282012708760540060641942222846181380),(785,2141122016790733145768825421615315758111424516),(790,1071984270166769830),(868,11510708177673530382704159784512483238466725920772),(874,9445746396616225063057),(877,9500909268516295436917059639077431052427531010052),(892,1153060608667254972),(894,382838957635182617),(904,1040437629546832022),(910,1153061708313116862),(911,125355601207437),(921,213856219611140),(922,999903581619536019),(923,216055242866692),(924,218254266122244),(925,9445602263833815408807),(926,213858904293420),(927,222652312633348),(928,3318039),(929,224851335888900),(930,7748447747163028619411),(933,3252489),(934,3318025),(935,3350793),(936,240188478356786131135161884676),(937,3285261),(938,3350797),(939,3186959),(941,1031430430157873300),(942,3252501),(944,3318037),(945,3350805),(947,3252503),(949,1153060608666992819),(950,3350807),(951,110016861721351430827630636),(952,3219739),(953,3318043),(954,3763563672035219521540),(956,3318049),(957,3350817),(959,3219749),(960,3252517),(961,3285285),(963,3350821),(964,3186983),(966,3252519),(967,3285287),(969,3350823),(970,216057927548972),(971,1787960941393371154),(972,217707194990636),(973,1801471740275482642),(974,222105241501740),(975,224854020571180),(976,4612172464368527114300),(978,3285297),(979,382828510462550021),(980,1153060608130326709),(981,1751932144374407186),(982,1769946542883889170),(983,1819486138784964626),(984,213861052039244),(985,216060075294796),(986,4612176961917619044372),(988,3219773),(990,8412584591853896892512),(992,3350845),(993,3187007),(998,3350847),(999,12953395335),(1001,3219781),(1002,3252549),(1003,3285317),(1004,3318085),(1006,3187015),(1008,3252551),(1009,3285319),(1010,3318087),(1012,222657145061452),(1013,27204004159657838140555282),(1014,217709342736460),(1015,218259904036963),(1016,224307217989731),(1017,222108194734179),(1019,1837529677708247086),(1021,14429642884),(1022,3318097),(1023,486445941273698340),(1024,544472392338743929706584993514618278592562),(1025,15053110685878018850874),(1027,1139516820744962208),(1029,3318109),(1031,999917878962077828),(1035,3318111),(1036,9445872477612233072813),(1038,1107991623957389462),(1039,3219821),(1040,1040435979876663446),(1041,569517707998579925212902785177),(1043,54429382639636),(1047,3984965149811403989012),(1050,84122774061188),(1053,3984965149812410720297),(1054,3837377668281373466665),(1055,117111210000518),(1056,1139534415078260870),(1057,18135842856281024290144260),(1058,18135842856281025699545094),(1137,463924093772251215),(1138,101167217877125),(1139,1107989974287294614),(1140,846777897163497605),(1141,69827377741886),(1142,51682885672982),(1143,68726255427661),(1144,69825297276990),(1145,8523332619641111781512),(1146,77077323026176458423279776),(1147,1098984424098644121),(1148,1071984270166614182),(1149,123710025089228),(1150,15101321420),(1151,51682885394454),(1152,77380587534779240031101076),(1153,9445881522748330311893),(1154,50583374045204),(1155,69827377725500),(1156,846776246486589580),(1157,84122774159492),(1158,10268893316),(1159,9002984002601855647877),(1160,20771662115917615945649282286008549382),(1161,9445872512251077689564),(1162,1134995625105686592),(1163,8302007711854148894856),(1164,833250047998459944),(1165,534845713204365852970920181800),(1166,495453140528439366),(1167,9408979022452780179644),(1168,572010484829167686),(1169,83018967040070),(1170,9408979022453115945148),(1171,140204712665269),(1172,9408979012007419617453),(1173,7932847631706153353351),(1174,140200081932438),(1175,140200082030742),(1176,1049444273005002792),(1177,977386682524008512),(1178,9003074083391570215081),(1179,101715093749800),(1180,101709120864280),(1181,9076843046387410722982),(1182,968378385838784662),(1183,7084378484500895105047),(1184,1040450275608510614),(1185,69827377872990),(1186,572017632124526614),(1187,572017632124526662),(1188,9003024536647971258573),(1189,977386682524106816),(1190,1144033612632408160),(1191,69827377872958),(1192,9445881522748867313852),(1193,837769048171552933),(1194,122060287959175),(1195,1148541614467235975),(1196,9334908288592877338778),(1197,9113790554088039424148),(1198,815244452025278614),(1199,828746454143238280),(1200,106115355779241),(1201,990910679573176468),(1202,69826371084375),(1203,105007722922016),(1204,139104663273524),(1205,84122639433780),(1206,3320765255823988736044),(1207,9076626844464413065351),(1208,1098981675520925843),(1209,125908847091925),(1210,118210855846020),(1211,6936804533563641110676),(1212,9445872513898734166197),(1213,9445872513900343959613),(1214,9076901584935490994326),(1215,1148522370933604502),(1216,855785095612776583),(1217,604183654732200676539210301577),(1218,47834460618772),(1219,1148541612990840974),(1220,1044962122311188646),(1221,1153060609606779061),(1222,77380587606836832189685934),(1223,972861642084778119),(1224,1139529467276443796),(1225,101715093651496),(1226,70126110225840184721735812),(1227,105015844151461),(1228,118761685926023),(1229,999920626063032462),(1230,945853788350218387),(1231,115458788458643),(1232,14295416979),(1233,12013584516),(1234,139100570427540),(1235,855785096015585430),(1236,139102516584617),(1237,9297843613625530097688),(1238,14429986997),(1239,6641553030194527731764),(1240,468430992873914404),(1241,88520954478656),(1242,1153060607592603709),(1243,1013428677844189334),(1244,69825498669118),(1245,116010826121366),(1246,1148519071995969686),(1247,46733808001044),(1248,9445746396066468855963),(1249,1040432680804884615),(1250,1153060609606820021),(1251,8523292079546071957636),(1252,9445881518900643610814),(1253,572008835561537558),(1254,968375086901149846),(1255,9445872482560236716185),(1256,118761551667348),(1257,972861642219094161),(1258,84122639843460),(1259,10268876934),(1260,628941247698974383220416757902),(1261,1044961022799683748),(1262,201766424133708),(1263,4095636601008770613294),(1264,743151116342337574),(1265,9408979023553500029150),(1266,17115717215089039464917264092310323204),(1267,2140029502323630850052),(1268,76171071437359852419358856),(1269,139100905971886),(1270,5172623582532897792158853896093766),(1271,3689754181594427990020),(1272,554002134774620196),(1273,572010484829143110),(1274,16980336855),(1275,76473561146694288360972484),(1276,71334740861516985945653381),(1277,2535558722513438584592790202818580),(1278,4575283473772683313201),(1279,468429892288651341),(1280,9076897063741395484820),(1281,9224471042172615540923),(1282,139100570427539),(1283,3837377660034230853670),(1284,12013912236),(1285,139100570427525),(1286,69827377856604),(1287,140204578291884),(1288,562985691106377760),(1289,1153027619828400288),(1290,140750441873584),(1291,414377898519330836),(1292,9445602263833211363488),(1293,999903583431557270),(1294,184665178586136593),(1295,563017029805154357),(1296,141295700901952),(1297,563017029805252677),(1298,1044962122311188649),(1299,1098981675520925860),(1300,604184562976222497390690885782),(1301,990895284665188492),(1302,125906430894253),(1303,67623992074260),(1304,4612100396326712680473),(1305,563000535318700052),(1306,563009333223923732),(1307,3099287204209620992004),(1308,106115557138606),(1309,563003285440069692),(1310,1126021967399051474),(1311,140202498285778),(1312,9002839869819446468756),(1313,382835108740366361),(1314,48855051566222284086320996748709904388),(1315,9335097462319832473764),(1316,108307600261140),(1317,69825297104947),(1318,869298094524989600),(1319,74356280566222827522080855),(1320,13826097307),(1321,1126004373065261210),(1322,9445881522749001547966),(1323,75318694191126),(1324,8560320698775009263749),(1325,8191210156570895892622),(1326,9002880403865561612436),(1327,140204511707358),(1328,238708374114467845),(1329,990895282853150867),(1330,68725651243059),(1331,9224480056518695886995),(1332,1745043),(1333,1040437078246555688),(1334,9076811516241478590614),(1335,292766963879641105),(1336,1013430876867526816),(1337,990910679572062229),(1338,486445941139071012),(1339,77380587633871627382128813),(1340,1153027619828441104),(1341,77380587633871626778149068),(1342,9408839390520346411162),(1343,7674638264415596716168),(1344,8117414164280642797713),(1345,1148549312122667180),(1346,9445602264933326913686),(1347,3763487110841554223108),(1348,118761685827731),(1349,1148555359034204353),(1350,12953559214),(1351,9445881521099733999806),(1352,495453140528439334),(1353,563003286044188704),(1354,139654017376430),(1355,38387490413869084560539692),(1356,1071984270167023791),(1357,77380587534781988810170516),(1358,9445746396616225038496),(1359,9445872500154570481824),(1360,9076838540034976899143),(1361,105011884302430),(1362,1107986675349635095),(1363,247614304797868534487954014212),(1364,7969822190145161576581),(1365,77380329122716427379663008),(1366,563003284902903825),(1367,1031425481885761669),(1368,1071953480082833553),(1369,127005942497455),(1370,131400163344478),(1371,121504558719036),(1372,9335178535359395406012),(1373,1126004373065261234),(1374,1148524020201046182),(1375,9076843046387409870919),(1376,9076843046387410083975),(1377,122604070346814),(1378,1022418282630906004),(1379,140202833617049),(1380,9408852906269715513494),(1381,15301681193),(1382,8191210148874247389329),(1383,7674638256168319983748),(1384,8449437547608159715461),(1385,1108016912322150575),(1386,1107986675551035542),(1387,1040435979876737174),(1388,109407715909714),(1389,79169199677481),(1390,999900284091367574),(1391,9445602261634188050582),(1392,77078023840302429333799060),(1393,8117414159882596286597),(1394,56631627399206),(1395,140200686035094),(1396,6494006103054195196039),(1397,9445746381770670342316),(1398,9335065929974743187604),(1399,139101174472878),(1400,959367887847833774),(1401,106115020144790),(1402,17114243225),(1403,77380587570812985120686244),(1404,140750441873553),(1405,9408695262687685582998),(1406,117108257235078),(1407,2109620692289712716710386317246500),(1408,73751264213560905203613829),(1409,1139510222869659781),(1410,15435898981),(1411,65289927250955563173068932),(1412,454896551270432809),(1413,9445872513898734125235),(1414,9003002017000365129797),(1415,9002857885867424759941),(1416,105011884277854),(1417,564567155771016743521914978452),(1418,4612172464368527310884),(1419,1139515171947372722),(1420,455616642962511951453179519044),(1421,130307430383781),(1422,382843355748802580),(1423,31131979875570177766735876),(1424,9445881522749001416894),(1425,633901773084911518939671339176),(1426,752158315597078564),(1427,4575067281746565644332),(1428,106115355779217),(1429,68725584339004),(1430,125907034874004),(1431,12147925126),(1432,42041784839208411259169566986350002321),(1433,3837107435808439205893),(1434,9261373529272213880982),(1435,387322213545590788),(1436,1148555356550946997),(1437,572024229395554366),(1438,7933045805483725848723),(1439,14429888659),(1440,1819489987478298665),(1441,108312969494662),(1442,4501496501875354673202),(1443,81919321194564),(1444,698235057715145910666859528210),(1445,14967038156),(1446,572010485097603104),(1447,727940178934465571109608914950),(1448,140204712845505),(1449,1098984424568430756),(1450,722988418703555085364703068164),(1451,571992890025566240),(1452,9445872510600199241915),(1453,995413179688255574),(1454,139102651064468),(1455,68725651152941),(1456,4575283472122610548785),(1457,14295769269),(1458,37480722140567033904218156),(1459,1026918033095172228),(1460,4575211414528975290444),(1461,6789212564924643917876),(1462,567488191557648428),(1463,1139548160517644476),(1464,1139529467276443853),(1465,67405289081771745413832844),(1466,936845490254913669),(1467,140204712902849),(1468,557140121031340012155456602132),(1469,30226355566146061338861572),(1470,8043699247229109936261),(1471,6494033124651959386247),(1472,134702322122836),(1473,869298094323663008),(1474,10805051408),(1475,1108007568553975958),(1476,135254830145749),(1477,17114521813),(1478,563003285440167968),(1479,30226576976614541754556420),(1480,2361457992901419450412),(1481,752158315127275528),(1482,76170591646364754410602656),(1483,923334691372802181),(1484,3837242545447534395399),(1485,968380035508904086),(1486,8412584591855373484132),(1487,314465183056012789434441646124),(1488,16980353230),(1489,1139516267297505344),(1490,972895730905170070),(1491,68725651243067),(1492,9408965508355497582782),(1493,69827176046639),(1494,69825296998447),(1495,122060287959187),(1496,123314123377395616809844740),(1497,9335151509363248971948),(1498,3651143245102919992543975225630740),(1499,405368501919383568),(1500,4575283472122610548780),(1501,1098981675319459988),(1502,127008492937429),(1503,3837377657284981891077),(1504,3837377684775725842509),(1505,2361444477154332344336),(1506,3984965149810598518789),(1507,1824027674583752780),(1508,1639378441399271473),(1509,3099395315889445421062),(1510,1098984424568430740),(1511,626471413061253009550160543838),(1512,1783495277937418316),(1513,140202162454706),(1514,140754603188446),(1515,609136625549340423124380074134),(1516,119861197504711),(1517,869294245563105428),(1518,2324523968508660645906),(1519,56631627014151),(1520,6789203551128319410278),(1521,3837386691975785865248),(1522,549493036112388155),(1523,633901773896676362166603358240),(1524,119990389043703778071969810),(1525,139101174407316),(1526,4949472500775113761823840770670740),(1527,127008023158934),(1528,1459212464192790532),(1529,1824002384541089808),(1530,563007134804648013),(1531,1135029716073300092),(1532,486445941273698372),(1533,68725651284027),(1534,18445148034966666791827868406056550406),(1535,139101174407332),(1536,7121258454154461823100),(1537,562985690770808864),(1538,1040453574210543766),(1539,468429892825489444),(1540,2515249074903823188992562502352900),(1542,1044953874766020741),(1543,70126110225840185393381574),(1544,105556404936721),(1545,103912238317660),(1546,140202162454709),(1547,123616465476733266517180420),(1548,139654017458350),(1549,31435871794158843363450912),(1550,1468220762757849127),(1551,4021840609817492029444),(1552,8560081976655523119113),(1553,9076653869361316356265),(1554,10773389459995748507652),(1555,454914145603756037),(1556,563017030878896181),(1557,4021840609816753848364),(1558,76473560971029160861778068),(1559,108099036648620036),(1560,1153045214162182304),(1561,84122438541444),(1562,65288783476248604302295172),(1563,7969822201690503454853),(1564,76472859994754359898669204),(1565,122601385640006),(1566,9335065929974743072916),(1567,9445872482560236585113),(1568,1148541612991119510),(1569,9076798002144061571225),(1570,855785096015429767),(1571,9408979023553499766974),(1572,83019436843093),(1573,8117414157133347389573),(1574,9335178535360133562461),(1575,99517815898244),(1576,3689691126247949647876),(1577,631423777164660390964994629766),(1578,76473782561666368001269941),(1579,7121298997547969650848),(1580,84122639941766),(1581,10134634628),(1582,1237124),(1583,8486470664935945076903),(1584,74357424264358696855126184),(1585,104465953898535),(1586,1153061707239137464),(1587,140204712829121),(1588,414377900465627161),(1589,9445881505702410076332),(1590,7121298999747664085137),(1591,1031448024491663570),(1592,557139516457641665558668968084),(1593,9445872506202488479932),(1594,563000535318634528),(1595,572025878730129458),(1596,9003002018649834406021),(1597,8818543570815791923350),(1598,120960776315013),(1599,9445872513900345000129),(1600,1148545463832297679),(1601,8449455562006065258644),(1602,8302034753247350743200),(1603,1031443076219551892),(1604,139104060448961),(1605,7969862735735947427976),(1606,9408979025751919263937),(1607,8449478083853298245780),(1608,1153061708313141438),(1609,1148557008569901229),(1610,1153061709319774389),(1611,1062977070777933988),(1612,76473782561666368001384636),(1613,9076770979996205965462),(1614,4685909894469454929945),(1615,9002984002601856114836),(1616,436884902143926289),(1617,463926291520200745),(1618,139654017573038),(1619,1153045214564942040),(1620,139102651064525),(1621,7969714099905612644487),(1622,118761685901447),(1623,1139548158973935725),(1624,15101255815),(1625,8302034753247350726816),(1626,1031430429688012948),(1627,184665178586120209),(1628,1031445275444158612),(1629,1031445275242569881),(1630,16913375373),(1631,7969822190145161576583),(1632,9003056070092773687460),(1633,8302025743848535875744),(1634,9408852908469007327386),(1635,1153061706366836926),(1636,9335097462319832506541),(1637,127008022667411),(1638,7969822201690503454870),(1639,1013411081497002132),(1640,9335151498367663227076),(1641,1062977070777794597),(1642,563003285440184388),(1643,9076798003793396162710),(1644,1108005919353659542),(1645,8560329682881567031432),(1646,972878685320454279),(1647,8301863579623441465480),(1648,140199679279254),(1649,436884902009765905),(1650,968378385436033174),(1651,1648386740299874343),(1652,140204713033950),(1653,1040432680939102358),(1654,1031425481885646996),(1655,126459138875433),(1656,7969822195093433688214),(1657,1787985130246430726),(1658,810740302977540228),(1659,1098981675319500948),(1660,125906229469332),(1661,4612122903329531928601),(1662,139654017433777),(1663,1031430430090764457),(1664,1040435979876712614),(1665,47834460635158),(1666,1837528577726980174),(1667,88859885128367218314510342),(1668,127008962560169),(1669,3579091732646768861193),(1670,1842018980395655174),(1671,15101280465),(1672,38386900045993434027507756),(1673,77380587633871626241040558),(1674,104464947396761),(1675,14832804046),(1676,563017029805056045),(1677,230282539526668469289428901894),(1678,8560068465856640852101),(1679,1013431976379072665),(1680,309521885084379590869811314725),(1681,563000534513369133),(1682,16040902799),(1683,1468229559052197894),(1684,9076667380160198467753),(1685,7859141737249454235781),(1686,1148541614467629209),(1687,70124745022643199228035236),(1688,101166815166614),(1689,631424986976139899957829845014),(1691,9002961468658854166676),(1692,5192923331761572794916313897599148),(1693,9335097462319832539309),(1694,9445602264933595422873),(1695,125908511531156),(1696,15089544747482167164932),(1697,70124486754715918436475046),(1698,8560329680133324923046),(1699,631423777755100336306609701014),(1700,572025879535558743),(1701,563003285574426644),(1702,110016861820443817507520556),(1703,828755250437603476),(1704,1013431976379072662),(1705,6789163015433339699335),(1706,436900847075663889),(1707,3468379737510098706453),(1708,1031445275242807444),(1709,1107989974488645798),(1710,8744783632612264771732),(1711,1013402835629580436),(1712,828750302635262088),(1713,828755250907390100),(1714,6789163015433339715732),(1715,2515266401832800720248480370884612),(1716,9445881522748867125436),(1717,9261364524271848161428),(1718,7674633757517434462344),(1719,572011034853392434),(1720,4685909891720273322016),(1721,137451705696443),(1722,69822476674246443893792855),(1723,436884902009765913),(1724,7969862722541807911060),(1725,9445872482560236527665),(1726,9445881518899099844731),(1727,31435871731119442756968455),(1728,60480052568102),(1729,761196308224704647),(1730,59380540940324),(1731,1139516820744937641),(1732,1837521980522930254),(1733,77380587534779238151618708),(1734,31435871794148946349441060),(1735,454892702778163205),(1736,3837386660635610390535),(1737,1153060606586691772),(1738,9445746396616224669841),(1739,9297974247153862492224),(1740,1134976383651840024),(1741,25390246427772384673071110),(1742,423386199231766547),(1743,4649011904371877331020),(1744,9408839397120100843670),(1745,1010196854678464927274843602948),(1746,2535548814157015163209898149330948),(1747,563017029469773901),(1748,1918569481602930360324),(1749,6678482550991082406036),(1750,10773348927599706152964),(1751,1031445275242807317),(1752,9408884439712303276198),(1753,77078245480481981489201327),(1754,110016824845891428028088388),(1755,106114214838422),(1756,1148544911525953705),(1757,32644834507272614469509145),(1758,563017029805154349),(1759,123709689569425),(1760,9371810747649425408062),(1761,1022438075987951764),(1762,117107988676740),(1763,8560118009301034016903),(1764,126452360929359),(1765,1135008822265348120),(1766,37480131907821365780660300),(1767,1697280620208058318852),(1768,1108016365720871081),(1769,5132053815797784654266255417876630),(1770,9335183005970116976790),(1771,885524789128048197636),(1772,1475820599486753849348),(1773,2140029502325107515398),(1774,572017631654699070),(1775,454892702778335252),(1776,92918531563654),(1777,70124486732194071538974854),(1778,1071983716921057446),(1779,1067474069577007252),(1780,1107985025880760470),(1781,3542193746401240399948),(1782,454899300049502253),(1783,1098981675319500964),(1784,1918569482702643314692),(1785,1783478785128718412),(1786,1648378493358686257),(1787,1031423832416788613),(1788,9408965512754617893036),(1789,990909029164458132),(1790,120960574496901),(1791,8117526774614708363397),(1792,130857387729065),(1793,563003285440184340),(1794,7969952807728964640918),(1795,3763541157889266212870),(1796,7969822190145161576595),(1797,7969822190145161552008),(1798,382835107062530056),(1799,7969961814928219381896),(1800,972878685320454280),(1801,1013411082570825881),(1802,8302034738402198470798),(1803,589329282504707858800415850583),(1804,6789122479188201242757),(1805,9408979019154983493822),(1806,9002826357370357227668),(1807,26297162157911442179801092),(1808,9335065929974877429893),(1809,123707407409288),(1810,2048684319705305776743618332385286),(1811,1107989974287294630),(1812,468429893160902701),(1813,1842007985816510510),(1814,1108020211259736230),(1815,122060287959238),(1816,123709555400851),(1817,37782252628212986168188974),(1818,3837161484502867968005),(1819,69521425837986203972141206),(1820,436884902143983641),(1821,161082346160172),(1822,68726725238869),(1823,1112492474403037348),(1824,25691629129781720024924164),(1825,4612122914324849532953),(1826,69827377856572),(1827,140213118581642789757407029574218696302598),(1828,2576175538225075449395465706487852),(1829,90713736257556),(1830,572010485164728400),(1831,382843355748802585),(1832,810742502202318997),(1833,32989308690468),(1834,572024229798355023),(1835,97925795604661681705484313),(1836,38387896066580726705127440),(1837,3837377666631099293704),(1838,727940178971597776978400575511),(1840,3837377684775725506565),(1841,463926292795146247),(1842,2535548816574977482903601574953004),(1844,572025879535263803),(1845,288265014660677676),(1846,8302034753247350358161),(1847,8302034753247149031569),(1848,1819488887564034066),(1849,139103590605013),(1850,68726725271643),(1851,3468402264857574121497),(1852,1842020078028251140),(1853,68726724976693),(1854,4021845109568224796722),(1855,1107989974085869718),(1856,108307734503444),(1857,4612122919274128515097),(1858,4575224926977527496780),(1859,314474250221097398578958753868),(1860,8302034753247149424800),(1861,4575224926977527496773),(1862,9445746397716004733073),(1863,123709958054101),(1864,1819524072808636460),(1865,8301863583471933505684),(1866,1837529676902924359),(1867,1013428677709955220),(1868,554003234286264358),(1869,4575080794195117850668),(1870,6789163015433339715717),(1871,9445872482560639369376),(1872,7121298999747529801881),(1873,468430992672546863),(1874,631425591586592153364990525630),(1875,972886384317628497),(1876,7932928706946014584982),(1877,391835709247488007),(1878,636377956317296868540453224510),(1879,98531291680769657035685929),(1881,9408875429213171417238),(1882,21103725745757153064187735750503399428),(1883,2619671858843062804484),(1884,28412966877247168307175428),(1885,9500898103172103200294135469250187886761919815684),(1886,17114833121),(1887,252566972055261712116812529670),(1888,3837233542096905895941),(1889,427889798859579414),(1890,9408852908467262308502),(1893,88859885123832280323784710),(1894,98531217857769513719308294),(1895,21103604058730496046561872340423352358),(1896,572025878461669447),(1897,572025877991931983),(1898,653651987263137681299793297412),(1900,68726724984891),(1901,12839492374438441771084),(1905,15101305038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755311,get4 s2755311 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755311 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225c4478ebd1131 0x34d630b870e9817 0x24b433c83ab1b81 0x37064448a430662) (w 0x37041f0830b1129 0x1e9c11f8243041e 0x13d431180130036 0x188e476811709a6)) (q (w 0x188c6e0c0ed1129 0x188e0a0809d06a2 0xc2c13f82e70709 0x22546dd81e51486) (w 0x46439f87bf07b2 0x23b45c788ed0236 0x2e3e26984f309ea 0x126476289431131))) (q (q (w 0x223c23183c11b77 0x1564239855313f6 0x13d42398b8f18a2 0x46c08c811709e6) (w 0x134c28988ed1cf2 0x2e3e762889893f7 0x154c2ac8dbb08c5 0x397e15283b09b77)) (q (w 0x241c4a188eb06aa 0x27ee6e089fa9ccf 0x225c1e087291d3d 0x3a6a74fc1a9111e) (w 0x290c18582e704ee 0x3ac615f83d91d3e 0x1e4c4a186171d95 0xf047628dbb1132)))) (q (q (q (w 0x45c2698513111e 0x3b1e11f855311da 0x3b264a1849912d9 0x1acc46d843112d9) (w 0x3b241e0833b0d6e 0xc2c17282e70702 0x3ac42ac8ec71486 0x8fc121820f0536)) (q (w 0x13cc27a84730036 0x27ec075805f0f4e 0x144c08b811b0c46 0x188e04e84d311da) (w 0x27ee7558aa70291 0x17242698bb509e5 0x27ea553c09d0c46 0x13cc27a84730a86))) (q (q (w 0x165c5c749fb89a6 0x188c55389fa971f 0x2a9e39f87ae93f7 0x165c35e8da708c5) (w 0x2746e04bb58b2a 0x165c24d49fb93f6 0x24b416283e11132 0x3ac60a083511112)) (q (w 0x3a7c1e08b8f0c25 0x44478eb107b2 0x154c31187a70a86 0x45c20984f308e6) (w 0xa6c15f820f029a 0x13d400d823f0486 0x17c04e84d301d6 0x1864765461393f6))))) (q (q (q (q (w 0x25b43ca849d0f16 0x2e3e11f82430536 0xc2c33e82e704ee 0x144412186131486) (w 0x150c0a684730036 0x3ac02f84f309ea 0x134c31189fb0002 0x188e24885cc8c27)) (q (w 0x27942488d0b1d95 0x39e439b8d890f16 0x46c08c841303ca 0x155427a851311da) (w 0x134c07684f30ab6 0x9dc14d8e9a93f7 0xc2c11f824305ce 0x6bc5bd801b1486))) (q (q (w 0x15744fd814502a2 0x3b427984f50ab6 0x23b408c811b112a 0x6bc2e749fb89a6) (w 0x342e04e889496f7 0x27ec68580ed06a5 0xc2a04ec09d0c26 0x3a52309c37b03d6)) (q (w 0x3a44386870f0a82 0x39e4685c73f13f7 0x11cc07684130c26 0x220a74ac11b0232) (w 0x286419d4e9b813a 0x1bdc203868d131a 0x3b2250cc6a30e52 0x3a7e4a188eb054a)))) (q (q (q (w 0x5340a580391da9 0x3ac63a78e790a2e 0xba42f18c770b91 0x53401c8743086e) (w 0x1fb473c87e10a2e 0x13cc239859708c6 0x3b427a84130a86 0x1f341d84c7789a6)) (q (w 0x126415284631d8f 0x2aa466e800a9d93 0x3b561a081c50a6e 0x2d0410d81e10479) (w 0x27ee250879113f6 0x21cc43887231929 0x11a264ac86110d2 0xf5c52a4ed7953e))) (q (q (w 0x21ba52ac6af0cd6 0x3a2c2794edd9d36 0xd046664edf89ea 0x45c29b8ccd838a) (w 0x33364a58ccc9dc3 0x1c82770cee111d9 0xf54772c1a51a4a 0x232477088949dcf)) (q (w 0xf247624ee19dba 0x3ba643488731d8b 0x2c4e08183971625 0x26cc5894eeb8696) (w 0x1a02589c3d90696 0x15044b284370c22 0x3bbe2b28eed88c2 0x3bc608183411349)))))) (q (q (q (q (q (w 0xeac35b8d351145 0xd041778331066e 0x144c08b8889041e 0xd044de4d3589a6) (w 0x3bce3a0811c937b 0x10dc34087e50fe5 0x2b8277ac4610a82 0x1aac081834105de)) (q (w 0x2b8644488a11152 0x15644b683770935 0x207c3b787948937 0x10c4765878b0edf) (w 0x8fc14d82c50936 0x11cc009801b0486 0x274e29b89d2903f 0x1f6c3c487871489))) (q (q (w 0x105a522c4170fa2 0x3be63c28ef78fb2 0x3bee1cc87290815 0x1ef477ec1031659) (w 0x22641a28c408f7b 0x342a3dec7bd111e 0x1cbc4c54c418e86 0x157443885c10aa6)) (q (w 0x342e77888a69317 0x12642e683df1bb9 0x1284160896d0922 0x10c4109896c9dff) (w 0x33ce67987989e03 0x381c24c8ddd075e 0x396c77f82411e02 0x144c0208d0b0942)))) (q (q (q (w 0x15742aa88ed09a6 0x3bfe1628efe9e07 0x1d3c7148ce300c5 0x10c47678d891e02) (w 0x27ea671c5550bc6 0xebc031874f0e9a 0x12642e68ddd0362 0x3bfc6718e070922)) (q (w 0x144c0208d0b0942 0x15742aa88ed09a6 0x104c23988951e06 0x338e7788d9893f7) (w 0x22544fd8f038aba 0x4724fdce9b1dba 0x36244f7876d0006 0x1aec38484990edb))) (q (q (w 0x155402084731316 0x11cc3b64f058dfe 0x35043ed476d8aaa 0x3b02522c417148a) (w 0x17340d88a450026 0x3bfc3b688e30922 0x144c23985550082 0x22226a0c8ed09a6)) (q (w 0x21bc2ae8d411a16 0x342c78188949a17 0x27ee74d89fb10de 0x2bfa685c4991c0d) (w 0x198454b8ecf03c2 0xec26a0c5e30c2e 0x3504548870f0426 0x178c06586810d8a))))) (q (q (q (q (w 0x362470387cd0e86 0x35062aa804109a6 0x12442e681a91dd5 0x154c26985131a82) (w 0x2f3a760c5e907b2 0x1004410868b0512 0x377435b83ab066a 0xd1447184991126)) (q (w 0x134c28981171a82 0xe7c0e783d90aa6 0x21bc760855d112e 0x21ca6a0c8ed1d36) (w 0x249e4308871124e 0xcd2760c1cf1dd5 0x1a2c767c3450786 0x1c941cf86f70d06))) (q (q (w 0x3b0444b88990d96 0x17a42098d41124e 0x11cc2a981171d36 0x35064fd855d11da) (w 0x238c43683c11041 0xcc2775c11713de 0x4c11f820f0776 0x2ffc51681dd1dd6)) (q (w 0x21844358871067a 0xa6416f4eeb822e 0x2f3c20083b10512 0x1a9c0d483ab06be) (w 0x17346ee8709015a 0x12643e18a451b2e 0x27bc3e888e30922 0xf640208117082e)))) (q (q (q (w 0x185c70340ad8a26 0x3a841d5870f0932 0x6c121823f057e 0xe5c1a580ad0026) (w 0x225428980411dd6 0x154c77e8ec0815b 0x22443658c8c86bf 0x249c1af88971132)) (q (w 0x3a6c4fd8d41015a 0x11cc2a984d311da 0x13d4770855d0aaa 0x18aa056c4d309e6) (w 0x2c4419a4927845e 0xcd24fdc68d0d76 0x34d411f4a458776 0x37c4476800f002e))) (q (q (w 0x23b426985130082 0x2f3e74d80ad10c6 0x90a599c00f1665 0x21c2646c00f002e) (w 0x3bcc5a04d358682 0x1040618c8d1a83 0x2f3c2508ea1985e 0x10405680c31d36)) (q (w 0x2f3e47684d30a26 0x213404d806700a9 0x59c107800b1822 0x5c6468291047e) (w 0x16bc75c800d001e 0x227c43188a9038a 0x10bc08b855301c2 0x304647684d30a26))))))) (q (q (q (q (q (q (w 0x32524dec2ef1379 0x238264ac6d71de2 0x398424d49bd937a 0xbbc5f084310c2a) (w 0x26f42b0820f0682 0xb141078c9510de 0x5c646823f0582 0x23b408b8eb9001e)) (q (w 0x232264ac4d30a26 0x274c42c4ee1924a 0xb2443788c9022e 0x23b40708eb9191a) (w 0x2b474d8bcf1822 0x3bae7788872979f 0x3bce7758af510dd 0x45c77989bd10e1))) (q (q (w 0x15645fe8942937b 0x8fc02088710ac2 0xe5c3ad8ec097fb 0x2ff42a980e10eb7) (w 0x2b475c800f002e 0x23b4269851305f6 0x2b40708beb1d36 0x30ba5e7c2fb179e)) (q (w 0x134c2898bfd8082 0xb0c3cc4eff91da 0x144c00c8eb69e07 0x3ade26988ed09e2) (w 0xbec783c0ad1d36 0xdec1854bcf979e 0xf6c5254f0983be 0x6c184830b0486)))) (q (q (q (w 0x3bc7204f0b8026 0x11cc7858c409e1b 0x3a82620c4f51e12 0x222425080c30082) (w 0x144c5e78e9b015a 0xc2a750c8ed09a6 0x118a785c1df04ee 0x12647424f0f8d86)) (q (w 0x3c46386870f0d86 0x3bde7888ef71d21 0xc240f281df114a 0x1b5c2898eff05d2) (w 0x134c27984f508e6 0x3c560f28c509e27 0x3c4c0018c411149 0x134c289804109e6))) (q (q (w 0x1047204f1391da 0x3bc47684d30a26 0x3a847868f129c83 0x134c28980411d36) (w 0x35ec6464f1391da 0x1ca443083451d72 0x2f3c78980ad111e 0x9fc3274d7b9d36)) (q (w 0x3c5e0f2882f0616 0x11e650c86a308f1 0x1a3434c83451489 0x234435186530dee) (w 0x101250cc7290df2 0xdcc1a28f198782 0x1ca477f82e9060e 0xdcc50c4f1b83b2))))) (q (q (q (q (w 0x3c6c0f184130616 0x154c27a88ed022e 0x30ba50cc4d309e6 0x390450c4f1b81de) (w 0x35ec7898e9b1dba 0xc241748efe9433 0x134c27a81e50826 0x286650c88c89af7)) (q (w 0x384749c3451d25 0x21844478ea103b2 0x45c5e78e9b015a 0x3bdc4534bcf91da) (w 0x13cc27a84730a26 0xde474f4ea189a6 0xc1c7508ef78ab2 0x7940ef8eff05d2))) (q (q (w 0x13d4239851303c6 0x3a7a750c4d309e6 0x310445385590702 0xc2418582e905ce) (w 0x23b428980411d42 0x134c27984f508e6 0x3a8629b815c9d3f 0xafc107824100ae)) (q (w 0xd141e084010662 0x3c4e1ec8871122a 0xba418383731dee 0x11cc28988ed022e) (w 0x3a7c26984f309ea 0x185c4a183849e3b 0x1cf43c687b71d96 0xb9c14d8f0b0f32)))) (q (q (q (w 0xc24185823f0486 0x144c02081e30026 0x3c7e26984f511da 0x77c78e8ef71195) (w 0x3bfc1748309060e 0x11cc74f83d91e3e 0x134c28984f309ea 0x134c28980411e1a)) (q (w 0x26c02a4e9f91da 0x286474f8bce9def 0x2fac4304a199d36 0x39c424c87e8979f) (w 0x39c633c8a4b0e12 0x1ecc3c788e31d95 0x3b2a74fc7650ed2 0x8fc3cc8f010f1a))) (q (q (w 0x156c74f811c9e3b 0x6400b84f109aa 0x144c0208eb9001e 0x2b447680c309a6) (w 0x27ba26aca191d36 0xd543864e9f91c6 0x155470346c58d8a 0x3ad46b34f218ab6)) (q (w 0x3a7c3628f210932 0x77c77f82e9060e 0x23b4289804103c6 0x35ec2ad855509ea) (w 0x35ee26984f30aba 0xba46208f1f1dfd 0x1042798d7b0612 0x3c3447684d30a26)))))) (q (q (q (q (q (w 0x23b426985130082 0x135650c8e9b09aa 0x28664628ebd11a9 0x310602081e3185d) (w 0x2ff40098d410485 0x104620830905ce 0x11cc0f18f1497fb 0x38a436f83849883)) (q (w 0x1ce43dd8c51105e 0x10427984f508e6 0xc2c47684d30a26 0x350618482e70cfa) (w 0x3c743db85590709 0x90c785829b0e7a 0xb9c6a08013047e 0x2ff462083090616))) (q (q (w 0x10427984f508e6 0x1ede47684d30a26 0x28643518ee111bd 0xdcc0f288dd0aa6) (w 0x1f5c20b4c4186fa 0x202623985651012 0x35063cc87d5082d 0x359e23985591acd)) (q (w 0x27bc3e884310bc9 0x202436e8681082e 0x12fc05a480988e6 0x2baa05ac24100c6) (w 0x21cc4668ead068a 0x1a8c304891f0ca6 0x229a25fcba31432 0xafc25f88cb1e26)))) (q (q (q (w 0x26404381b5016a 0x1d3c3aa877b0ff2 0x1f443ed87d50eae 0x178477a84170c2a) (w 0x359c340826706aa 0x202423085410ab2 0x11cc206855309a6 0x7940ef8c4106e6)) (q (w 0xba4184830703ba 0x13d408b87b70006 0x134c289804109e6 0x135474d80ad11da) (w 0x2d6359833a8133 0x12fe2b085590fd9 0x22822f0c2c71e05 0x1d56462886b158e))) (q (q (w 0x178414d8dd7047d 0x394a3abc7390f32 0x117476d47b786f2 0x2c605882cc8ff3) (w 0xb3658f87570479 0x8f2140c64b0501 0x200c13b86810c2a 0x1eec1668381070a)) (q (w 0x3a6c78d464b8e72 0x144c02080990186 0x30ba3abc8ed09a6 0x144c02087bb8186) (w 0x212a50cc8ed09a6 0x3254447886113a6 0x6464684f10592 0x38426a8e9b1432))))) (q (q (q (q (w 0x23b42698099022e 0x8e405849d38eae 0x1e64363868095d7 0x2a1c231836f06c2) (w 0xd8639f87390e86 0x1ef42f48b131129 0x13c42a98c111dd2 0x135474d8a190032)) (q (w 0x23b426981170132 0x13d204cc9d30eae 0x200a064c4f30192 0x1ba22a0c54106b2) (w 0x369427886c788ea 0x20023abc739097e 0x1f5c1ba83dd0bca 0x105c18385cd0fa2))) (q (q (w 0xba447184910932 0x1045fe876d0006 0x155447684d30a26 0x38d23dec4ef0ab6) (w 0x1fca3ebcc51028a 0xe141ac86811d3e 0x1f6c3ec81df0f82 0xba420b83070612)) (q (w 0xa6c78e43598006 0x3c2c184823f05ce 0x31440a287d703c6 0x10427787bd06b2) (w 0x155447684d30a26 0x10478643598ab6 0x1f5e26987bd8a26 0x134c1ac8e4109e9)))) (q (q (q (w 0x314423685c686b3 0x13cc27880c301de 0x134c289804106b2 0xd6674d809911da) (w 0x3434248846d1b45 0x13cc27885c701de 0x144c02083590aba 0xd6604c84d311da)) (q (w 0x8fc10789bd1129 0x23b475c800f002e 0x2642ae84d51d36 0x3c1a26ac359015a) (w 0x3c5a1acc4d506b2 0x104c1748743105a 0x13d4184855b0aba 0x10472081e509e6))) (q (q (w 0x3a6c04c851311da 0x86a26ac35909a6 0x1045e488250f12 0x2f1411f85e30536) (w 0x3c00b81e71cc2 0x26474d855b1d72 0x23b426a80ad06b2 0xc52400c4d30a26)) (q (w 0x104c75c48038696 0xd6474d880109e2 0xd6626984d5015a 0xd64400c55d1d6d) (w 0x135405680991d36 0x1acc1e68b208133 0x1a8c36586f30ca6 0xd6639188c8815b)))))))) (q (q (q (q (q (q (q (w 0xe4c64c44d5815a 0x12dc692866b08d2 0x6840d2872102d6 0x21bc35983d50372) (w 0x26f636588d10d46 0x26f64de812910dd 0x274e0d284b70e41 0x4a41ea81b908d2)) (q (w 0x21bc35985730b0e 0x23742c486cb137a 0x286646f8e9b0132 0x20ac2c7880b0ff1) (w 0x3c24603864f1772 0x134c279882f0a86 0xe45cc4b1383ca 0x161c04a818a963f))) (q (q (w 0x12dc1c9827108d2 0x5ac0b48d250cd6 0x6e40d081a50e42 0x21bc359812907aa) (w 0x2e6607085890d96 0x23725dcc035047d 0x3a6c04c8b131732 0x145c01f8bb89733)) (q (w 0x2e6446f4b1f963e 0x3a2c27a4a199432 0x2ee607789ee9733 0x11ac23485371909) (w 0x23240e88bb91793 0x13c45e48e849773 0x744148816b1772 0x21bc46481290afe)))) (q (q (q (w 0x165c76f80e10b12 0x286404c85910b2a 0x2ee646e84d31d36 0x1d0c2318c07046d) (w 0x2c4c58f80ef01ce 0x16542cb8bb903ca 0x8de04c84d31432 0x237446880ad11bd)) (q (w 0x232456388a4815b 0x2f5250cc86f11be 0x237c46e8b138b12 0xd1461f4bb99442) (w 0x232445281c30e52 0x2ee42c888dd10de 0x8de74d8099046e 0x33d25dccebd10e5))) (q (q (w 0x2ff63048bc9804e 0x2352608c7291199 0x1c8c44f47558eaa 0x30444544c3f8e4a) (w 0xba43a14c11987e 0x20bc18484131a0a 0x30fe0f284f309ea 0xba4620c4971c3d)) (q (w 0x13d41848c3f0826 0xb3261fc1e509a6 0xba462842cd85ce 0x166c54b861e990b) (w 0x25b43f788110426 0x105a64ac7ed0f66 0x84c30f4c998fb6 0x1e7c20b87d10bca))))) (q (q (q (q (w 0x1a0464a849d1932 0x77c1bc86dd1012 0x15746428309060e 0x13d42a184f30ac2) (w 0x20ac6a64c8589a6 0xbf464ac4170fb2 0x326658f81df0cf2 0x341620b87d90fe5)) (q (w 0x145c24e803f0c3e 0x1b7440489ef0d02 0x15746428c99060e 0x13d42a184f30ac2) (w 0x3c745c74c8589a6 0x19f417383810536 0xc24185823f0486 0x321400081e30026))) (q (q (w 0x13cc27a85430ac2 0x11d46284b8f89a6 0xbfc33c84ef0dce 0x3bc2698301163e) (w 0x310425f46e781ce 0x3bc2698b1f0e72 0x1b9c2788c4181ce 0x1b9e5c784d30602)) (q (w 0x348c37484750c99 0x1c6a642c82d06fa 0x2a1a64cc6b30786 0x145c18183790c96) (w 0x117422f8c2f0eae 0x1f6c5da8c85082e 0x1b9c07380ef1a1a 0x192e5c784ef09a6)))) (q (q (q (w 0x1f64415864d0dd1 0x77c27780ef082e 0x1b1c2698b1f0606 0x13bc3258b1f0606) (w 0x26411b8b8f09a6 0x11d44f7464b9d36 0x47428b46c78dd2 0x118c3b48757892e)) (q (w 0x3bc2698d0d000e 0xb04732400781ce 0x3a442cd4c858ac2 0x1ecc4088c8507ca) (w 0x158429e855d0fd2 0x6cc1db83e6990b 0x1e7413487790f92 0x19343f7882884d3))) (q (q (w 0x1b0476c86810ef3 0x187c16482c104d2 0x145c01a803f0482 0x321424b849d0b2e) (w 0x1f262b0855d09a6 0x20442cd86bd1a99 0x15743f487b31056 0x1b8a3f7c5610a7a)) (q (w 0x2d223bcc6810ef2 0x165c50c43b38766 0xc0c00387c90fde 0x14f42b08c4103be) (w 0x1b9c32584f10aba 0x8dc04c8e9b171e 0x1924166464b89a6 0x2a1c2f18d850d02)))))) (q (q (q (q (q (w 0x30bc23085450a2e 0x30fc07780e7000e 0x192c0f28bf5163e 0x8dc04c8e9b09a6) (w 0x8de3c78eca800f 0x232c44f8bff111d 0x2b41ac88de859b 0x3a1c2a985891b32)) (q (w 0x2642a180071d36 0x134c27984f508e6 0xfc77c8b54815b 0x424b8517006a) (w 0x1b9e00089ef0c97 0x154c44a89bd1dd5 0x36642c484d309e6 0x26474d80ad0b22))) (q (q (w 0x2bd443440ad800e 0x22243658c988f1f 0x644f747c99132 0x26f6778886e8fdf) (w 0x22525a4c129199d 0x4a474949bd937a 0x223c4308889135e 0x232c69a8b48971f)) (q (w 0x26f45a4c89710e2 0x2b40038e9b01c2 0x22542c88ef2815b 0x222439287c8987f) (w 0x30fc6cc47c99132 0x26474d80ad0b22 0x19ac4f140ad800e 0x194c10449e38d5e)))) (q (q (q (w 0x2d7c13d8b4e987f 0x1ee43c9838304c6 0x145c21b87df0fce 0x1e0c0f947b99be2) (w 0x2c7c078827b0ebe 0x1ba436087b9000a 0x2b43f784751b4e 0x163c003809d09a6)) (q (w 0x13bc11980990b16 0x358443947b98032 0x2d7e13e81f2969f 0x134c3dc8cd50159) (w 0xd5c3cd47b98466 0x1df43c185e50d02 0x151473a8b2b16be 0x1400c80ad0fde))) (q (q (w 0x264003864b163e 0x1a023cdc4d30466 0x105c06287d10bca 0x134c3f785451b4a) (w 0x6411980ad0132 0x1eec76145e58f36 0x6404c879b0bca 0x17962698233013a)) (q (w 0x145c01f803516a9 0x2c7c6d68eaf0f37 0x1eec21b85169883 0x20543bf87e31882) (w 0x11d4506859b1022 0x134c2f2845d08be 0x2b40038099013a 0x179600c84ef0466))))) (q (q (q (q (w 0x125c3cd47b98f72 0x1d643af87b10f06 0x1e6e002800101e2 0x1eec28b84971c0d) (w 0x1ecc3a087568fc7 0x5c765878b0f22 0x1e6c3f18003001e 0x2b84557890c8eaf)) (q (w 0x1f8e43182ef0682 0x13c429e85610ead 0x1c26980ad0f72 0x1ee61198099013a) (w 0x228240ac6ab11ed 0x1e0c6d647e38fc6 0x36a43af8b1f1afe 0x27400384d301e2))) (q (q (w 0xafc11e47838466 0x2b8618a840103ba 0x2b8410782ef0651 0x22543f183c1067a) (w 0x173c37481a906e6 0x33543f7846d08ea 0x1c04e84d30aba 0x162c2c8858f01c2)) (q (w 0x8cc05682330132 0x70c0e5886895c3 0x192c3dd85169883 0x692325c45d092e) (w 0x1c9c38e8c859a4a 0x26bc44c812907aa 0x333e44788611112 0x2cb63aa8b2d0fc5)))) (q (q (q (w 0x4a46664ccf999e 0x2972666c863113e 0x1d6c43582ef0d56 0x154c5c78ccd067a) (w 0x1af46d387ef09e2 0x134c66785950b2e 0x2642c48007013a 0x1ee430680e10466)) (q (w 0x1d6e11980ad15c2 0x1c444809d0fc5 0x318c11f47b98466 0x7741c7805707a2) (w 0x40c676831902aa 0x1ee42c8889f038a 0xbbc1a08df7121a 0x1aac04e88630132))) (q (q (w 0x8cc00388891142 0x223c3c788cc8f73 0x231477e888e8f1f 0x8cc003809d10d2) (w 0x1f8e3ad8d4b0f72 0x1c9c1778a2d18d5 0xcf4596810310e6 0x2b1c44c47558eaa)) (q (w 0x2743f1875510c2 0x8cc04c8589000e 0x1d563ad8d4b0f72 0x2b23f1c72718c9) (w 0xcc23aac2330eaa 0x2c1078a2d8272 0xafc07d81dd047a 0x2e0c5578bcd16a6))))))) (q (q (q (q (q (q (w 0xbbc35583970782 0x8cc19e835f10d6 0xa1c625435f9882 0x2a34138800b0802) (w 0xacc0b48167009a 0xf0419881a1034a 0x21841a28129009b 0x24142a98c4106be)) (q (w 0x1d6c2c48007013a 0x2643aa85910f72 0x84c757435f8466 0x1d1c3ca87dd0eab) (w 0x1eec03185170e92 0x1d1e58f823d0486 0x18c28b87550481 0x1d8407880050186))) (q (q (w 0x1e143ee873d0e9a 0xf843a381f30efa 0x173c37481b106fe 0x2743f7846d08ea) (w 0x2642c5858f000e 0xd7c119855d17f6 0x1d1e2698cd50032 0x1e540f982130479)) (q (w 0x1dfc5a086e906fe 0x367c408881708ea 0x1c04c85e50b36 0x13c400c8bfb0e8e) (w 0x1d26269823306be 0x1e7c5af82c10479 0x1a045d886150f0e 0x30c0628dbd0a2e)))) (q (q (q (w 0x1e0c22f85451cea 0x1c04c85e50e92 0x13c400c8bfb0e8e 0x192c269823306be) (w 0x27426984f10032 0x179611980070132 0x192e28b84971b3d 0x27400384d31be2)) (q (w 0x8cc04c853d0e8e 0x1dbc3b247498ac2 0x125c28b8755823a 0x323416082c50936) (w 0x15843cd87490006 0x26426985e50a7a 0xd7c119809d000e 0x348411e45e58e8e))) (q (q (w 0xeb474882c906fe 0x2d544a78063075e 0x145c34086150c22 0x1e6c3c18df1018a) (w 0x369c3ab85970fd2 0x134c00385950d7a 0x17945da874f0f0e 0x8cc1af8099013a)) (q (w 0xb04162849a8c2b 0x1fbc2788615191a 0x165c2ca874709a6 0x179435e8da70132) (w 0x1a0224dc23306be 0x35022f2c6dd1a0a 0x32c2f2861f0426 0x125c24e8517185e))))) (q (q (q (q (w 0xdfc1bb86e71b3e 0xb0416482688bcb 0x8f477c81f284d3 0x18541508cf28c2b) (w 0x1de4360826907ca 0x186433a8c948c2b 0x1f4c20b46158c2a 0xb141f283b70f8a)) (q (w 0x32c30a826504c6 0x125c24e8517185e 0x1c2f286e71b3e 0x2642a184f5013a) (w 0x126c27985611a96 0x98e119835f09a6 0x145c16082c50ea9 0x6c009881f0486))) (q (q (w 0x13d43738d4b0006 0x126c2a184f30ac2 0x27404c800706be 0x27ba1afc4d30466) (w 0x13d41af82630b2e 0x13cc2b080990a86 0x2b411984d30936 0xd428b40ad8466)) (q (w 0xbb45a242638482 0x38a41c1435f941a 0x3c046c6896c8937 0x1ba42f986490bcb) (w 0x178c34086c10936 0x30c06285171c0e 0x1d743e080f1000a 0x104c2078df308c6)))) (q (q (q (w 0x134c2c7858b19aa 0x8cc04c809d000e 0x3c046c64615815a 0x125c2f28e068dcf) (w 0x192458f8df10a2e 0x1b9437486c10be6 0x27400380991656 0x13c42098bf50466)) (q (w 0x126a2f2c0ad09a6 0x3146d447478d82 0x17cc2f58b1f0d02 0x1b823a4c5451cea) (w 0x17bc2f987bf0e8e 0x1eec0788b1f0ec2 0x367c24b85170186 0x1c04e85e50e92))) (q (q (w 0x2fd430a82330132 0x2b426984f10826 0x3c406286808c2b 0x2ed450687630bd6) (w 0x13c420986150d7a 0x274003809909a6 0x185648280ad0466 0x2c23a3c53d1b3d)) (q (w 0x1eac04381b504ce 0x3cc3a987a50eee 0x9043ac875f0eba 0xfc01a80f1163e) (w 0x127c28b80c30f76 0x19243a384970926 0x1e543e383b28163 0x3b2c3c5878d0ee2)))))) (q (q (q (q (q (w 0x2ccc33e85e30536 0x3c00b81e71cc2 0x192405880030002 0x14f426987a10db2) (w 0x2b42ae85610132 0x13bc119809d000e 0x30c32540b18c2a 0x26429e84d303cf)) (q (w 0x8cc30a855d0ac2 0xfc01a82408767 0x6d428b826715d6 0x124c24f80870706) (w 0x1e943df8777092e 0x1d843ae87b10ea6 0x3c46d487590ebe 0x2f142fd81e10766))) (q (q (w 0x14f426980b10dbe 0x2b42ae85610132 0x13bc119809d000e 0xa844a740878c2a) (w 0x2eac11e80b18546 0x178c70341b58d7a 0x30c06285170d02 0x3b2a1d9c6bd000a)) (q (w 0x3c00b8e610bc6 0xecc325c0f10002 0x165c5da87930ec6 0x26429e84d3010e) (w 0x27400380ad0ac2 0x1e72043c6150466 0x192434082eb0dce 0xece2f185f70db2)))) (q (q (q (w 0x101236cc6d91689 0x157450c46e7872e 0x1d3e119809d0c2a 0x145c37185f30765) (w 0x1a0417580cb0936 0x39a43ce449b8bc6 0x86c11e80451bea 0x1a0437185ef036a)) (q (w 0x381c28b80cb0db2 0x20dc35e80050936 0xd5c176421b8fd2 0x17bc2f986810dc6) (w 0x1f0410d8743163e 0x165c35e8bb50f26 0x21c27a84130e9e 0x134c30a853d0ac2))) (q (q (w 0x2b411980070132 0xa946508062810f 0x141098a910482 0xdfc0788ebb0f3e) (w 0x17943a5875d1682 0x118c3f48bfb0826 0x157466a8d4b1be6 0x264269858f0b16)) (q (w 0x2b45fa809d000e 0x84413140638466 0x1ec439e8b41092e 0x3c46d487590ec2) (w 0x1af45a28a0c81e3 0x1d2407880c503ce 0x2fec2f2841306fe 0x274269890509e2))))) (q (q (q (q (w 0x2b45fa80070132 0x2252108c0630466 0x1e3c08b886f1daa 0x3043a384970a2e) (w 0x264003809d09a6 0x844031823317ea 0x9a2109c0ad010e 0x2fa43cc421b9db2)) (q (w 0xb0410d83770dba 0x396c12085ef0be6 0x30bc01f8035163e 0x84c6cf84970a2e) (w 0x27400384d30826 0x14f403180ad17ea 0x8cc04c80870422 0xecc07985f48427))) (q (q (w 0x14f40f3421b8bc6 0x1d743c6864a83cf 0x3c11b876884c7 0x3e58f8da9023a) (w 0x3cc0d98bdd07cd 0xddc12087a10592 0x3c401f803504ce 0x3c00b81e11b52)) (q (w 0x125c24e8517123a 0x79c1318777097e 0x1c269821309ea 0x18c0568bf5013a) (w 0x26404382110a7a 0xecc703400f8466 0x1b8a01fc0050fd2 0x145c06586d91c66)))) (q (q (q (w 0xfe35e81b5007e 0xbac0658a971d7d 0x17bc74886810e16 0x1af4269803f03c2) (w 0x2b45fa85970fd2 0x1411980990a7a 0x145c10d8e06807f 0xfc27a80c3018a)) (q (w 0x165c3f484d3000a 0x84429e80ad17ea 0x8cc0438099001e 0x1b8c1bb8796807f) (w 0x2c7c2f785f30d02 0x98c27a84130e72 0x165c35e87ed007e 0x134c108853d001e))) (q (q (w 0x2fd404e80070132 0x3e1198087015a 0x387201fc6790dc5 0x1f2444b406385de) (w 0x3c61cf8d8a810f 0x1bec2458de70cb1 0x26f46cc41b38316 0x6d60078007013a)) (q (w 0x79e11980990b22 0x3c04e80071b31 0x4a40ad42118466 0x2ee429b82ef0682) (w 0x27400386a70f1e 0x13cc07081e70bd2 0x84405684d30466 0x79c00780071816))))))))) (q (q (q (q (q (q (q (q (w 0x8d4434415b8466 0x3845a485e910c2 0x79c05684d309e6 0x8cc04e8007001e) (w 0x3847788b488423 0x3c0f384d309e6 0x844119809d000e 0x2c06082628427)) (q (w 0x14dc0ab806f00f6 0x84c4478129038a 0x16542cb87ed0422 0x13c4070840f02b6) (w 0x1c04c84d309e6 0x79c11980ad013a 0x1acc1e6871a82b7 0x1c8c4948c6a8423))) (q (q (w 0x6d2109c34105de 0x40c5a441b58466 0x2740038871112e 0x86e11981e7001e) (w 0x3a142078b470469 0x27426988690bd2 0x14f40f3800f015a 0x8cc04c859702b6)) (q (w 0x18a04ec21b036a 0x103c0ee84f501c2 0x2743538e85180e 0x79c00780ad09a6) (w 0x2642cb815b0a7a 0x225410d81b50466 0x6ca003c233000e 0x3e1d286cb0d4e)))) (q (q (q (w 0x87400581fb17b5 0x2b9c19980e10266 0x352c3e782ef0d66 0x24e443188710782) (w 0x118a031cedd000e 0x13c4072840f182e 0x2662698c2709e6 0x36e204ec1bd1149)) (q (w 0x235c45280ad85de 0x18c2c5858f0132 0x26446d40639dba 0xf040708329044a) (w 0x23844548d4b05de 0x163c76e806310e6 0x28e420240638b16 0xf2417786b31556))) (q (q (w 0x21cc3c78c410e4e 0x56e17d893910c6 0x367c24b849d1239 0x6ce26984f1081e) (w 0x1b9a0daca6b06c5 0xd2439383c1037a 0x45c46488d7036a 0xf5468041b5800e)) (q (w 0x145a10dc2ef03cf 0x103c6cf8497036a 0x6d626981b309e2 0x2a9c3c88267042d) (w 0x247430d84330e7e 0x398c55342378bc6 0x8dc33382670546 0x13cc0628c171072))))) (q (q (q (q (w 0x1c2698681184e 0x98e17d82378bc6 0x2b4535833f0435 0x11842a2826311ae) (w 0x56c46f8007036a 0x18e0318edd000e 0x145a056c7271191 0x37041a9415b885e)) (q (w 0x25820dac06310de 0x1c9c64c84090da6 0x86e43489391882 0x3b444783430fc5) (w 0x1c1e0821b120a 0x6d403185891dba 0x22246348862836b 0x226463488728437))) (q (q (w 0x18c10d81b504c7 0x1c441406389a6 0x3840e18d62836b 0x1c49c8063036a) (w 0x18e48280630282 0x2292133c0ad18c9 0x10bc491406380c6 0x38465a88d084d3)) (q (w 0x18c26984f31dba 0xbb66e0886e8547 0xb541de42a38546 0x2412194c4050816) (w 0x1e400542a38546 0x36ac12b812706c7 0x1c6c39083fd056a 0x28e43498699077a)))) (q (q (q (w 0x323c4b0831b072a 0xb8c67f81fd0d56 0x3841a7858911a2 0x1a4c3058d328767) (w 0x68c1b88117024e 0x258450781690342 0x100416782db05aa 0xff61e481cf069e)) (q (w 0x33541fe83730d8d 0x1624269858f0b16 0x2254077826711ba 0x6d41d9834f0b12) (w 0x241446f80630546 0x1914609831c84cf 0x24c430386050d3a 0x229c07084f1081a))) (q (q (w 0x1aac003887703fa 0x99c45084d30436 0x2bea031c90500c6 0x1a6438d42a387aa) (w 0x1acc09483d5125e 0x170439889390767 0xff60a080070b12 0x24bc03f8c530349)) (q (w 0x1acc6c1812907aa 0x26cc1d4889e8917 0x1c43b80e10937 0x18c13388a907fa) (w 0x117422f859a84cf 0x1c49c826687fb 0x18e48280630282 0x1002133c58916ee)))))) (q (q (q (q (q (w 0x117e1dd845d92c2 0xc640fa82f1037a 0x24141a480e1062a 0xf040e584048bcb) (w 0x1a9c1cc85e48c17 0x18c269826704c6 0x258420445e59dba 0xe741c68615877a)) (q (w 0x3452325c7250652 0x5041e08b4f049a 0x3841cf81c3069e 0x1b1e4828007110e) (w 0x263467f86cf1a71 0x3bec167881912c2 0x2582369c6a70732 0x102c20286e78772))) (q (q (w 0x2bbc4b083ec8e8f 0xfb63a3838d871a 0x18c2f282670d8d 0x179607089a484cf) (w 0x241419f84d30436 0x134c10d800710ee 0x122a031c06304ce 0x21dc07086c78372)) (q (w 0x24e448288a9000e 0x5041338589000e 0x1a0c4ad406380c6 0xbd40c6837084cf) (w 0x305a0c6cafb04e2 0x134c430889301ca 0x2fec63a879c8e93 0x1d3e0578d068e97)))) (q (q (q (w 0x7c23a9c0890061 0x348c3c087558be6 0x11d433c8df3060a 0x21d41be86e90dca) (w 0xa741f34757910a 0x1d2e1be874b07d6 0x1cc23acc37d0dd1 0x1d6e03185c107b2)) (q (w 0x53c3a180390a2d 0x134c0d780e51cf2 0xf544e48a408ebb 0x162417786b318d6) (w 0x1d7e3ad890501c2 0x21c23b0c6790609 0x1d8e3ae8749143e 0x11b46d38b7b10e1))) (q (q (w 0xccc112876308c6 0xf5438d86990d76 0x241426984f10032 0x1d7c3ab83b30d66) (w 0x162c2c78589000e 0x241426984f10032 0x3b721d9c75b00c6 0x21823afc341067e)) (q (w 0x118a3b1c871143e 0x645bd875d08da 0x1d9648284d309e2 0x1da609481b91b55) (w 0x1d7c1d9888710e6 0x1d9448280e1000e 0x1dbe031858f0b16 0x1fc3b8c1b110b9))))) (q (q (q (q (w 0x238444c81290e96 0x1d9407083b310e6 0x1dbc3ab858f0b16 0x134c27889050032) (w 0x35f203fc00700c6 0x1d8c1ea875b0d66 0x162c3b2858910e6 0x1d2e3b780630b1e)) (q (w 0x22643f484750eb1 0xd1c1d9807f11c2 0x643b787570e96 0x163c2c5890509e2) (w 0x1fe031800709a6 0x11521d9c1c50751 0x18f4660474b8106 0xdd41bd879c8eaf))) (q (q (w 0x6cc49788da8eb7 0x39e467587db082e 0x367c24b8517022e 0x134c278801900fe) (w 0x6ce3af82ef120a 0x21bc0d9840f11a1 0x24140708edd19f2 0x221a0d9c4d309e2)) (q (w 0x23223b2c00715ea 0x6cc3b2807f0766 0x6ce48280e10ebe 0x53c1ee83e1054d) (w 0x198c0218039007a 0x46c41987990a2e 0x17ac3408aa70f2e 0x13c400c8bfb046e)))) (q (q (q (w 0x36f437282fb09a6 0x24ba01ec90501ca 0x7ec01e88d518ba 0x1aac18a8edd10de) (w 0x1d7c37283730632 0xf6177890501c2 0x5043b283b30f1d 0x11842a28e75007a)) (q (w 0x1fc17d875f0366 0xf6031890501c2 0x6ce43480ed111d 0x19e43ac837d1cf9) (w 0x13c46e0876310c2 0x134c01e8063120a 0x181431e886c846f 0x125c24e81dd0c32))) (q (q (w 0xdf46cf8645060a 0x21ac33c86750eb2 0x103403f876310c2 0xf4269806309e2) (w 0x3142331c2371dba 0x367c24b85170236 0x6403f866301ca 0x8dc48284d309e2)) (q (w 0xff640d83fc8cc7 0x1d262178d090e92 0x1d2428b8e7907f9 0x11d43ac88611122) (w 0x6403f82370cc6 0x18c48284d309e2 0x1d8a11bcedd007a 0x241411b85451b82))))))) (q (q (q (q (q (q (w 0x1b9211bc03d00c6 0xdf42f983fd8ec2 0x198e43a85458eb2 0xd1c2a283b3111d) (w 0x18ec44043b38cc6 0x12740ee86190c0a 0x19d46cf8305092e 0x11d43728b2b0cf2)) (q (w 0x21fc3ac837d0c8a 0x8dc1d9840d10ea 0x38426984f1007a 0x1c031807f120a) (w 0x162436388988a8b 0xd1c48280e1007a 0x7c22a2c2370a8a 0x348c18286639df2))) (q (q (w 0xdf423a86e50cf2 0x8dc1d985450eb2 0x3842788019007a 0x18c00384d3120a) (w 0xe3c474403d80fe 0x4cc10e80638016 0xf5449783330272 0x221411bc2ef0d66)) (q (w 0x1d7c01e88e1000e 0x372c0e8848a8767 0x13cc07080ed10e2 0x238446583b3112e) (w 0x134c03f803d110a 0x13ca01ec589000e 0xf4269875f0bca 0x25340428916807b)))) (q (q (q (w 0x87c12e407f919a 0x15161eb871c8767 0x36ca363c1bf0bb5 0x11a23a4c6af07ae) (w 0xbb44824765947e 0x220c1a3848a8edf 0x3842c480070372 0x220a3b7c76f120a)) (q (w 0xdec4b647779abe 0x1dbe01e876e8ef3 0x3841a381291a9d 0x1dbc443826309e6) (w 0xf600384d3007a 0xcca3aec0eb0eb9 0x7d41e6800b0446 0xe945028a0b1bde))) (q (q (w 0x1dbe35386b305de 0x1d7c3c1c2371db9 0x1e3c0a08ce28f1f 0x18123c7c03d0aba) (w 0x40c1d447918c82 0x1e6e03d800a8f2f 0x5ac29b8d0f0bad 0x231a3d2c2910f43)) (q (w 0xccc10782250c3e 0x367c1ea8497093a 0xf429e85610d66 0x1c43e875f05de) (w 0x1dbc465461f8f1e 0x1c43e875f0c3e 0x24340ac461f8f1e 0x7443dcc537186e))))) (q (q (q (q (w 0x367c24b8d028f93 0x158429e892f022e 0x1f4e177875f007a 0x25da3eec1171a05) (w 0x1f8e1e983cd071e 0x3b723c7c78f0fa5 0x84e00388850426 0x84e109875f046d)) (q (w 0x84a11bc08519bd 0xf42a9861f0f1e 0xe6c30a42138b12 0xca639383290716) (w 0x6441c982d1016d 0xe2e04481850316 0x34921cdc0a1016d 0x84c44a4615844a))) (q (q (w 0x187e1a183288427 0x2434005806d1d41 0x7441a380f50202 0xf42ae88c88f1f) (w 0x4b609689808fa7 0x21ba3f7c0ed10dd 0xd4e10987ef06a6 0x172420984d51189)) (q (w 0x13d446585530b12 0xd4c43481b309a6 0x1f4c10982fb007a 0x372c245888486a7) (w 0x1b22245c141110a 0x1ce4174830706ea 0x135627a84130bc6 0x61c046816904e1)))) (q (q (q (w 0x2a364c3930316 0x221445388118f9e 0x4b417b8c58902f 0x6e41ea892f0916) (w 0x5044428dcb0252 0x69430a87208917 0x4a40dc83d5125a 0x20661a386cb0d66)) (q (w 0xd4c003848b1106 0x20621a9c5890fa6 0x343427a47d38b12 0x367c2cd84731036) (w 0x6fc194459b8a7a 0x6fc30f88a48653 0x7c240dcedd06a6 0x1ccc2f9827d0efa))) (q (q (w 0xc2c33c801b0dc6 0x46c08c8e4f060e 0x21bc40fc00701da 0x125c40d837d1a06) (w 0x1704109853d1b3e 0x206e01e856106a6 0xb9c05982770709 0xc2c3e0877b036e)) (q (w 0x5440681510612 0x127c3fc80130036 0x42cd84f50926 0xf426980ed0b92) (w 0x2ce1a985c10426 0xa9a0dbcbb910e1 0xdec3c4873d0432 0xb9c30c83e107ba)))))) (q (q (q (q (q (w 0x125c24f849d100a 0x54418488270616 0x6c0008e850aca 0x2cc2e484730026) (w 0x206c0db80ed09ea 0xf429e800709a6 0x2ce1a985c10426 0x84e43181d70c3d)) (q (w 0x36dc4c386150e39 0x86645383d50e4e 0x170410c8b771745 0xa9e56388768433) (w 0x33c21c2c1010751 0x17041c2890d1296 0xf543d081a0870b 0x145c08b85530b12))) (q (q (w 0x14f42698d9f092e 0xd4c05981c50b82 0x39b201ec03d0ac2 0x3af424543e18a6e) (w 0x2cc2c48007007a 0x3af4442403d86a6 0x7f46f740b3800e 0xf2c13843538d56)) (q (w 0x178c683448b87a2 0x166e0e88796893f 0xd0c2e4c1d707d9 0xf601e88de8c2b) (w 0x30ba22ec16908b9 0x172c00c80411cee 0x241406184f10a26 0x19c23bdc4d311da)))) (q (q (q (w 0x12cc34582cf1b72 0xe7c623891f0806 0x225c35983c30e4a 0x3b743c180871112) (w 0x21e3bd855d0aa6 0x1e0e3af83431111 0x13d2043cedd010e 0x134c3ae8e7902c6)) (q (w 0x21c43af876e8ebb 0x36223b7cedd10c2 0x1e263ae85cd0922 0x23b4289876f035e) (w 0x134c3bd855d010e 0xb5462b4087807a 0x1dee1e18afb0edf 0x3b40d481171272))) (q (q (w 0x1c6a58a9311da 0xb540c647979dba 0x6361e18403059e 0x6341ce8c4915f5) (w 0x21c41e186cb0e4a 0x31a449c88710c96 0x1c269821b0f2e 0x63210dc2fb1dba)) (q (w 0x1b2c1e38725073e 0x1732325c86310e2 0x39e44f287e71a4e 0x46c0d481510026) (w 0x27923cbc4d30a26 0x89452188a30036 0x1dec49f892d05ca 0x45c08d84f50f2e))))) (q (q (q (q (w 0x134c32580ed11da 0x156c2ae85551dba 0x192e01e80870436 0x5442e680571d4d) (w 0x104c4f288a28ef7 0x1e5e26989310c7e 0x20c0a881ad1099 0xd0c3cb845700ae)) (q (w 0x13d4289840d085e 0x24e447680ed0236 0x86c2aa855b0c96 0x3b7401e800709a6) (w 0x1704275850b0a72 0x390c786421b810e 0x134c28980411a96 0x3c34482464b91da))) (q (q (w 0x23b426985130082 0x1f061728ce08f43 0x21bc0d7878918d1 0x21c10d88ed0a26) (w 0x13ca043c03d09a6 0x50410dc4d31d6e 0x554024879a8f13 0xbdc27980e1039e)) (q (w 0x1acc1e18ecf0662 0x1c49c84d310ee 0x6a46b2479b8282 0x1e6c48280e10b96) (w 0x1c49c88ed022e 0x73c1e3479b8282 0x50449c8877110a 0xa8c0e7876e900b)))) (q (q (q (w 0x23b408b876f8786 0x1c40281411272 0x21c3cd855d114a 0x1504340479b807a) (w 0x25722a0c7430bde 0x16f423445ef8372 0x363c2a048058b6a 0x150627a8309060e)) (q (w 0x39fa10dc7a10435 0x225c35981030fc6 0x21d23d0c993110a 0x88c49647e39de2) (w 0x359408080f50016 0x1f8c08b81b91037 0x1e8608b89930f42 0x29610f80a500a9))) (q (q (w 0x50410d855d0f41 0x1c043803d11da 0x190426a88d0843f 0x12e424884551c0e) (w 0x144c21785cd070e 0xe1e26984f5081a 0x2141c381a91035 0x45c0a087d7068e)) (q (w 0x155426985130082 0x87c476855b0aba 0x50401e879b0436 0x1db2043c1b5010e) (w 0x1be210fc7ed09aa 0x84c43443878516 0x223c67c88c489ab 0xa460b382908edb)))))))) (q (q (q (q (q (w 0x23b408b82ef125d 0x19d46d3479b807a 0x10c46c0861b1b4a 0x2c449865d001a) (w 0x83c11182250e42 0xbdc2d7892d07aa 0x302c5b585130d32 0x23b408b811b0232)) (q (w 0x1e6c430888f0d66 0x3b74043803d09a6 0x1e6c3af88948f37 0x1e862f7887c8f37) (w 0x1e9240dc2bf12cd 0x1e840dc81030b5e 0x154c4768117000e 0x1e3c11b47898f12))) (q (q (w 0x223c43a8993046f 0x1c47681170f12 0x1e2601e80870f36 0x100439c84bf1229) (w 0x10c41b9801b123e 0x1a2c46383070612 0x24bc11282d505ca 0x227c1a18db70546)) (q (w 0x31a42a9800710fa 0x1e3e1ea84d309ea 0x3223cdc37d103d 0xc242a087a18036) (w 0x13d449782e5106f 0xb942a0489189a6 0x94c32080b5118a 0x5440d588528a83)))) (q (q (q (w 0x150422b80570106 0x23122a0c4f5081a 0x2242449c8c71a12 0xf543c7879b0a82) (w 0x46c08c8513085e 0x6cc63488ed022e 0x142c275853910d2 0x1e2417d803d09a6)) (q (w 0x6ce043800710fa 0x1dba2a0c9d71ac9 0x1c43e889f069e 0x504786476f9892) (w 0x1b8c2f980c88f1f 0x13d433c82e90036 0x224626983070616 0x245e020837d0f1e))) (q (q (w 0x1a2c23486570df5 0x24bc2da85bd06e6 0x1b2c0a088191a36 0x154c1a381170546) (w 0x13d441b84f29033 0x194c1d386fa906f 0x13cc40c84f49253 0x10448b88cb0f1e)) (q (w 0x1c43e84d30a26 0x21c0d9876f11da 0x84a0d9c03d0f12 0x1b741da421381da) (w 0x25fa1dac3070612 0x1b7608b893f0782 0xc241da801b1011 0x174c38e43b5860e))))) (q (q (q (w 0x29ac22b84551a4a 0xf5467081a504a2 0xd0c3cb81bf0b5e 0xed417286dd081a) (w 0x21c003855909aa 0x13cc2398041085e 0xf4476811709ea 0x6cc76e821309a6)) (q (w 0x16bc10c40878f12 0xf44768087022e 0x134c28981b31dba 0x3c344484087807a) (w 0x84e020837d0f36 0x10410cc0ed1e19 0x134c2e9c51309ab 0x1b763c4803d11da))) (q (q (w 0x144c10981b70365 0x21c269803d11da 0x94422a41b78f12 0x343c4978ce104a6) (w 0x13d4206883705ca 0x16bc1ea81a102d6 0x3b74269842f037e 0x144c1098041022e)) (w 0x6dc476811909a6 0x1e240d980870dba 0x87807a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,57180443811881),(4,8523422683936004055175),(7,77078356079875580388180116),(14,8412530502476195242009),(15,66498889919009148279898245),(16,846777897163235461),(23,604186074354943536044875022504),(29,105559626096665),(30,567510734029381717),(31,68726724984883),(34,563007134804353069),(37,7969961814927749488775),(38,67103500425300245289836694),(40,1107994922089595015),(49,6789217066326523265158),(57,936832844864536709),(63,76773578708540537441337440),(67,9408524094011444224085),(69,68725181653069),(76,255046176864339887379362463769),(78,1318976),(82,7305698876042572267655),(85,113260906021007),(86,141304358510688),(87,468430992672219143),(88,69827377356839),(89,77077322791938693284946005),(90,1148522370530853014),(99,572025876515348512),(100,30226281806164425760096260),(120,77380587534779238487163028),(121,37782953708079925550268453),(124,125908376821907),(132,8301994206005149507717),(146,65289927187903518518485139),(150,855785095612801159),(162,3689691126247949672454),(164,16617276999079299553541270503644381204),(173,109407246106646),(177,310765968152494085),(198,633902378359356468307539861665),(199,1004423673317326988),(202,563003285842878496),(217,9408848353184614899797),(218,92365956767829),(237,1139534413736378513),(243,1148544910921973926),(261,68010194880076613185478804),(264,1153061709118423212),(268,382835106928304134),(269,423388948346871832),(271,51839621072000249265243782189271018293797348335536817359825305606),(272,1040433780048076967),(282,9335079445719279796372),(283,1013411082570768534),(294,58337681405923517195878537),(305,76773431058011906800001106),(307,1112492474403037332),(308,109411541114962),(320,7383104135084900474332276611907596),(328,67103500276664414485250195),(331,8707709976289488437393),(337,1148519071593341078),(339,9408852879877274599464),(347,1040455223679320279),(358,8264880003536931782708),(364,58337681405931763935740049),(368,105564995911824),(369,1031423831812808851),(374,98966247743509),(394,846777897163456660),(399,77380587377133459514589337),(404,1148541612991119529),(408,104465954029718),(412,382835107532316694),(425,125906699329705),(428,141304359002208),(430,141304223744064),(431,556723056312691700120379156987992248582162),(432,637593731125625209642427021608107197331726561630100701188),(433,761192459464155270),(435,9298023808193998979227),(438,9076897086833086128283),(439,468430992873758767),(450,68009161731802446452432960),(451,9445872506202152607909),(453,5131994374424177701526197203173509),(454,77380587377136208495059104),(455,12685058222),(457,16980091054),(461,6494042131851214160008),(468,8301863588420205617300),(473,70124486727690471777304711),(474,170157136082905599366001029716966849789972),(477,12953575596),(478,140200686117036),(483,1148557006153908384),(486,17114325164),(496,8302034753243592204433),(497,3689740674640413638676),(502,9445872482560236658848),(510,563000534983155748),(534,71637415128356456358346950),(551,7268845915344198615188),(558,58337681405931763667304603),(559,58337607609948269775757472),(561,224306412503116),(567,53332622811168),(572,42540427881791579993033265004930138262),(578,108313439240333),(581,1564844),(589,58035228504513785098928192),(591,88859885128368867581952006),(592,69825297129531),(593,38387453479846891496267846),(607,1783494178157273166),(618,382845004546236437),(622,572024229395554336),(630,118210252128422),(637,8006846303025088307207),(638,1031445275444158597),(640,990910679573102740),(644,9261364524272049627284),(654,999917878962077846),(657,123709488226454),(671,1139544860438995108),(672,6789163015433339715718),(673,52232909922324),(674,1153061708313116847),(691,12839492372788973043793),(704,628949710585643654532501340305),(717,1013411083376205977),(718,4021840617514677665836),(725,140202833862860),(737,9076838520244573429910),(740,9445872500153026805929),(745,28412966877263662927765525),(750,9445746397715736682656),(752,1783457341564592145),(754,139100570427413),(758,31435797989182994966487072),(759,99517144965270),(767,9445872510600803426485),(770,1062977070777794724),(773,1153045212618522808),(777,454899300049461268),(778,1153060607928836265),(783,1148541612990996640),(784,17282012708760540060641942222846181380),(785,436900846203625504),(790,1071984270166769830),(805,37782510954693660796002357),(817,30225949706237499448532996),(866,69825297096763),(867,1153045214564942032),(868,9335043388883304874129),(873,633901772974109455108250345632),(874,9445746396616225063057),(876,37782953708079925550424114),(877,9500909268516295436917059639077431052427531010052),(883,106115691323561),(892,1153060608667254972),(894,382838957635182617),(904,1040437629546832022),(910,1153061708313116862),(911,125355601207437),(921,213856219611140),(922,999903581619536019),(923,216055242866692),(924,218254266122244),(925,9445602263833815408807),(926,213858904293420),(927,222652312633348),(928,3318039),(929,224851335888900),(930,7748447747163028619411),(931,9445602263833815359648),(932,1148555359436914863),(933,8560226107788530884753),(934,3318025),(935,88859885128367218314510359),(936,240188478356786131135161884676),(937,7231862348606625349765),(938,88255606532848564664836100),(939,9003051565391419875492),(940,563009333223759925),(941,1819489987679658030),(942,1012664271796683030155034304535),(943,833265443845890133),(944,67623992074276),(945,76168968148202393189228568),(946,1148538865353081036),(947,3252503),(948,99517144965268),(949,1153060608666992819),(950,8264902534729476866100),(952,9371594577066536214561),(953,3318043),(954,3763563672035219521540),(955,1013397887357452328),(956,222852783929048801469377454126),(957,534849946030915780637762986004),(959,3219749),(960,3252517),(961,55919054625095708865724468),(963,3350821),(964,9408406988325363818548),(966,3252519),(968,1062975419295539364),(969,3350823),(970,216057927548972),(971,21285258695216832979299913456096777089997919690758),(972,217707194990636),(973,309516445102771359614796767255),(974,222105241501740),(975,224854020571180),(976,247613700556319662654749818886),(978,68010268698571507338756244),(979,382828510462550021),(980,1153060608130326709),(981,1751932144374407186),(982,1769946542883889170),(983,1819486138784964626),(984,213861052039244),(985,216060075294796),(986,4612176961917619044372),(987,68723436593188),(988,8301863595017275383956),(989,108099036849946628),(990,232759024658543926704322306069),(992,140198873841715),(993,3187007),(996,1013411083376074900),(998,3350847),(999,12953395335),(1001,1148557004543041631),(1002,3252549),(1003,28412966877247718063005717),(1004,3318085),(1006,83018967064646),(1008,3252551),(1009,1139503074969550888),(1010,3318087),(1012,222657145061452),(1013,27204004159657838140555282),(1014,217709342736460),(1015,83568588398613),(1016,224307217989731),(1017,222108194734179),(1019,1837529677708247086),(1020,1567320846489067599),(1021,14429642884),(1022,3318097),(1023,486445941273698340),(1024,309514329740850469239978655765),(1025,7121289988698641997972),(1026,17114587340),(1027,1139516820744962208),(1029,3318109),(1031,999917878962077828),(1032,106114214674564),(1034,1031430429688086681),(1035,9297816611271299563560),(1037,105015239254048),(1038,1107991623957389462),(1039,309516445102771356866017697815),(1040,1040435979876663446),(1041,569517707998579925212902785177),(1043,54429382639636),(1047,3984965149811403989012),(1050,84122774061188),(1051,2555890644882552419282756357472262),(1053,3984965149812410720297),(1054,3837377668281373466665),(1055,117111210000518),(1056,1139534415078260870),(1057,18135842856281024290144260),(1058,18135842856281025699545094),(1096,37782141979264944403808262),(1097,8265033150663676952672),(1137,463924093772251215),(1138,101167217877125),(1139,1107989974287294614),(1140,846777897163497605),(1141,69827377741886),(1142,51682885672982),(1143,68726255427661),(1144,69825297276990),(1145,8523332619641111781512),(1146,77077323026176458423279776),(1147,1098984424098644121),(1148,1071984270166614182),(1149,123710025089228),(1150,15101321420),(1151,51682885394454),(1152,77380587534779240031101076),(1153,9445881522748330311893),(1154,50583374045204),(1155,69827377725500),(1156,846776246486589580),(1157,84122774159492),(1158,10268893316),(1159,9002984002601855647877),(1160,20771662115917615945649282286008549382),(1161,9445872512251077689564),(1162,1134995625105686592),(1163,378847434163305635111655350295),(1164,833250047998459944),(1165,534845713204365852970920181800),(1166,495453140528439366),(1167,9408979022452780179644),(1168,572010484829167686),(1169,83018967040070),(1170,9408979022453115945148),(1171,9076843046387410583687),(1172,9335178535359664062637),(1173,7932847631706153353351),(1174,140200081932438),(1175,140200082030742),(1177,977386682524008512),(1178,9003074083391570215081),(1179,101715093749800),(1180,101709120864280),(1181,9076843046387410722982),(1182,968378385838784662),(1184,1040450275608510614),(1185,69827377872990),(1186,572017632124526614),(1187,572017632124526662),(1188,9003024536647971258573),(1191,69827377872958),(1192,9445881522748867313852),(1193,837769048171552933),(1194,122060287959175),(1195,1148541614467235975),(1196,9334908288592877338778),(1199,828746454143238280),(1200,106115355779241),(1201,990910679573176468),(1202,69826371084375),(1204,139104663273524),(1205,84122639433780),(1206,3320765255823988736044),(1207,9076626844464413065351),(1208,1098981675520925843),(1209,125908847091925),(1210,118210855846020),(1212,9445872513898734166197),(1213,9445872513900343959613),(1214,9076901584935490994326),(1215,1148522370933604502),(1217,604183654732200676539210301577),(1218,47834460618772),(1220,1044962122311188646),(1221,5152351067382284725277410548424728),(1222,77380587606836832189685934),(1223,972861642084778119),(1224,1139529467276443796),(1225,101715093651496),(1226,70126110225840184721735812),(1227,105015844151461),(1228,118761685926023),(1229,999920626063032462),(1230,945853788350218387),(1231,115458788458643),(1232,14295416979),(1233,12013584516),(1234,139100570427540),(1235,855785096015585430),(1236,139102516584617),(1237,9297843613625530097688),(1238,14429986997),(1239,6641553030194527731764),(1240,468430992873914404),(1242,1153060607592603709),(1243,1013428677844189334),(1244,69825498669118),(1245,116010826121366),(1247,46733808001044),(1248,9445746396066468855963),(1249,1040432680804884615),(1250,1153060609606820021),(1251,8523292079546071957636),(1253,572008835561537558),(1254,968375086901149846),(1255,9445872482560236716185),(1256,118761551667348),(1257,631424986976067851716553605270),(1258,84122639843460),(1259,10268876934),(1260,628941247698974383220416757902),(1261,1044961022799683748),(1262,201766424133708),(1263,4095636601008770613294),(1264,743151116342337574),(1265,9408979015306290380975),(1266,17115717215089039464917264092310323204),(1267,2140029502323630850052),(1268,76171071437359852419358856),(1269,139100905971886),(1270,5172623582532897792158853896093766),(1271,3689754181594427990020),(1272,554002134774620196),(1273,572010484829143110),(1274,16980336855),(1275,76473561146694288360972484),(1276,71334740861516985945653381),(1277,9261094285200233324638),(1278,4575283473772683313201),(1279,468429892288651341),(1280,9076897063741395484820),(1281,9224471042172615540923),(1282,139100570427539),(1283,3837377660034230853670),(1284,12013912236),(1285,139100570427525),(1286,69827377856604),(1287,140204578291884),(1288,562985691106377760),(1289,1153027619828400288),(1290,140750441873584),(1291,414377898519330836),(1293,999903583431557270),(1294,184665178586136593),(1296,141295700901952),(1297,563017029805252677),(1298,1044962122311188649),(1299,1098981675520925860),(1300,604184562976222497390690885782),(1301,990895284665188492),(1302,104465954029703),(1303,67623992074260),(1304,4612100396326712680473),(1305,563000535318700052),(1306,563009333223923732),(1307,3099287204209620992004),(1308,106115557138606),(1309,563003285440069692),(1310,1126021967399051474),(1311,140202498285778),(1312,9002839869819446468756),(1313,382835108740366361),(1314,9076667380160198443158),(1315,9335097462319832473764),(1316,108307600261140),(1317,69825297104947),(1318,869298094524989600),(1319,74356280566222827522080855),(1320,13826097307),(1321,1126004373065261210),(1322,1153061709319823535),(1323,75318694191126),(1324,8560320698775009263749),(1325,8191210156570895892622),(1327,140204511707358),(1328,238708374114467845),(1329,990895282853150867),(1330,68725651243059),(1331,9224480056518695886995),(1332,1745043),(1334,9076811516241478590614),(1335,292766963879641105),(1336,1013430876867526816),(1337,990910679572062229),(1338,486445941139071012),(1339,77380587633871627382128813),(1340,1153027619828441104),(1341,77380587633871626778149068),(1342,9408839390520346411162),(1343,7674638264415596716168),(1344,8117414164280642797713),(1345,1148549312122667180),(1346,9445602264933326913686),(1347,3763487110841554223108),(1348,118761685827731),(1349,1148555359034204353),(1350,12953559214),(1351,9445881521099733999806),(1352,495453140528439334),(1353,563003286044188704),(1354,139654017376430),(1355,38387490413869084560539692),(1356,1071984270167023791),(1357,77380587534781988810170516),(1358,9445746396616225038496),(1359,9445872500154570481824),(1360,9076838540034976899143),(1361,105011884302430),(1362,1107986675349635095),(1363,2140056527769685770244),(1364,7969822190145161576581),(1366,563003284902903825),(1367,1031425481885761669),(1368,1071953480082833553),(1369,127005942497455),(1370,131400163344478),(1371,121504558719036),(1372,9335178535359395406012),(1373,1126004373065261234),(1374,1148524020201046182),(1375,9076843046387409870919),(1376,9076843046387410083975),(1377,122604070346814),(1378,1022418282630906004),(1380,9408852906269715513494),(1381,15301681193),(1382,8191210148874247389329),(1383,7674638256168319983748),(1384,8449437547608159715461),(1385,1108016912322150575),(1386,1107986675551035542),(1387,1040435979876737174),(1388,109407715909714),(1389,79169199677481),(1390,999900284091367574),(1391,9445602261634188050582),(1393,8117414159882596286597),(1394,56631627399206),(1395,140200686035094),(1396,6494006103054195196039),(1398,9335065929974743187604),(1399,139101174472878),(1400,959367887847833774),(1401,106115020144790),(1402,17114243225),(1403,77380587570812985120686244),(1404,140750441873553),(1406,117108257235078),(1407,2109620692289712716710386317246500),(1408,73751264213560905203613829),(1409,1139510222869659781),(1410,15435898981),(1411,65289927250955563173068932),(1412,454896551270432809),(1413,9445872513898734125235),(1414,9003002017000365129797),(1415,9002857885867424759941),(1416,105011884277854),(1417,140754603188319),(1418,4612172464368527310884),(1419,1139515171947372722),(1420,455616642962511951453179519044),(1421,130307430383781),(1422,382843355748802580),(1423,3837314625581896466439),(1424,9445881522749001416894),(1425,633901773084911518939671339176),(1426,752158315597078564),(1427,4575067281746565644332),(1428,106115355779217),(1429,68725584339004),(1431,12147925126),(1432,42041784839208411259169566986350002321),(1434,9261373529272213880982),(1435,387322213545590788),(1436,1148555356550946997),(1437,572024229395554366),(1438,7933045805483725848723),(1439,14429888659),(1440,1819489987478298665),(1441,108312969494662),(1443,81919321194564),(1445,14967038156),(1446,572010485097603104),(1448,140204712845505),(1450,722988418703555085364703068164),(1451,571992890025566240),(1452,9445872510600199241915),(1453,995413179688255574),(1454,139102651064468),(1456,4575283472122610548785),(1457,14295769269),(1458,37480722140567033904218156),(1459,1026918033095172228),(1460,4575211414528975290444),(1462,567488191557648428),(1463,1139548160517644476),(1464,1139529467276443853),(1465,67405289081771745413832844),(1466,936845490254913669),(1468,557140121031340012155456602132),(1470,8043699247229109936261),(1471,6494033124651959386247),(1472,134702322122836),(1473,869298094323663008),(1474,10805051408),(1475,1108007568553975958),(1476,135254830145749),(1477,17114521813),(1478,563003285440167968),(1480,2361457992901419450412),(1481,752158315127275528),(1482,76170591646364754410602656),(1483,923334691372802181),(1484,307038147393944827686363447316),(1485,968380035508904086),(1486,8412584591855373484132),(1487,314465183056012789434441646124),(1488,16980353230),(1490,972895730905170070),(1491,68725651243067),(1492,9408965508355497582782),(1493,69827176046639),(1494,69825296998447),(1495,122060287959187),(1497,9335151509363248971948),(1498,15053115190025522962517),(1499,405368501919383568),(1501,1098981675319459988),(1502,127008492937429),(1503,3837377657284981891077),(1504,3837377684775725842509),(1505,2361444477154332344336),(1506,3984965149810598518789),(1507,1824027674583752780),(1508,98967322140813),(1509,3099395315889445421062),(1511,9334921779597931872280),(1512,1783495277937418316),(1513,140202162454706),(1514,140754603188446),(1515,609136625549340423124380074134),(1516,119861197504711),(1518,2324523968508660645906),(1519,56631627014151),(1520,6789203551128319410278),(1521,3837386691975785865248),(1522,549493036112388155),(1523,633901773896676362166603358240),(1525,139101174407316),(1526,4949472500775113761823840770670740),(1527,127008023158934),(1528,1459212464192790532),(1529,1824002384541089808),(1531,1135029716073300092),(1532,486445941273698372),(1533,68725651284027),(1534,604186074244249544311061151885),(1535,139101174407332),(1536,7121258454154461823100),(1537,562985690770808864),(1538,1040453574210543766),(1539,468429892825489444),(1540,2515249074903823188992562502352900),(1542,1044953874766020741),(1543,70126110225840185393381574),(1544,1157564200911634496),(1546,140202162454709),(1547,123616465476733266517180420),(1548,139654017458350),(1549,31435871794158843363450912),(1550,1468220762757849127),(1551,4021840609817492029444),(1552,8560081976655523119113),(1553,9076653869361316356265),(1554,10773389459995748507652),(1556,563017030878896181),(1557,4021840609816753848364),(1558,76473560971029160861778068),(1559,108099036648620036),(1560,1153045214162182304),(1561,84122438541444),(1562,65288783476248604302295172),(1563,7969822201690503454853),(1564,76472859994754359898669204),(1565,122601385640006),(1566,9335065929974743072916),(1567,76473302878739515617616004),(1568,106113677393944),(1569,9076798002144061571225),(1570,855785096015429767),(1572,83019436843093),(1574,9335178535360133562461),(1575,99517815898244),(1576,3689691126247949647876),(1578,76473782561666368001269941),(1581,10134634628),(1582,1237124),(1583,8486470664935945076903),(1584,74357424264358696855126184),(1587,140204712829121),(1588,414377900465627161),(1589,9445881505702410076332),(1590,7121298999747664085137),(1591,1031448024491663570),(1592,557139516457641665558668968084),(1593,9445872506202488479932),(1594,563000535318634528),(1595,314467298897634611162333487129),(1596,9003002018649834406021),(1597,8818543570815791923350),(1598,120960776315013),(1599,9445872513900345000129),(1600,1148545463832297679),(1601,8449455562006065258644),(1602,8818579617206003564694),(1603,1031443076219551892),(1604,139104060448961),(1605,7969862735735947427976),(1606,468400752277233669),(1607,8449478083853298245780),(1608,1153061708313141438),(1609,1148557008569901229),(1611,1062977070777933988),(1613,9076770979996205965462),(1614,4685909894469454929945),(1615,9002984002601856114836),(1616,436884902143926289),(1617,463926291520200745),(1618,139654017573038),(1619,1153045214564942040),(1620,139102651064525),(1621,7969714099905612644487),(1622,118761685901447),(1623,1139548158973935725),(1624,15101255815),(1625,8302034753247350726816),(1627,184665178586120209),(1628,1031445275444158612),(1629,1031445275242569881),(1630,16913375373),(1631,7969822190145161576583),(1633,8302025743848535875744),(1634,9408852908469007327386),(1635,1153061706366836926),(1636,9335097462319832506541),(1637,127008022667411),(1640,9335151498367663227076),(1641,1062977070777794597),(1643,9076798003793396162710),(1644,1108005919353659542),(1645,8560329682881567031432),(1646,972878685320454279),(1648,140199679279254),(1650,968378385436033174),(1651,1648386740299874343),(1652,140204713033950),(1653,1040432680939102358),(1654,1031425481885646996),(1655,126459138875433),(1656,7969822195093433688214),(1657,3763397025106856566790),(1658,810740302977540228),(1659,1098981675319500948),(1660,125906229469332),(1661,4612122903329531928601),(1662,139654017433777),(1663,1031430430090764457),(1664,1040435979876712614),(1665,47834460635158),(1667,88859885128367218314510342),(1668,127008962560169),(1669,4095636601008636354566),(1670,1842018980395655174),(1671,15101280465),(1672,38386900045993434027507756),(1673,77380587633871626241040558),(1674,104464947396761),(1675,14832804046),(1676,563017029805056045),(1677,230282539526668469289428901894),(1678,8560068465856640852101),(1679,1013431976379072665),(1681,563000534513369133),(1682,16040902799),(1683,1468229559052197894),(1684,9076667380160198467753),(1685,7859141737249454235781),(1686,1148541614467629209),(1687,70124745022643199228035236),(1688,101166815166614),(1691,9002961468658854166676),(1693,9335097462319832539309),(1694,9445602264933595422873),(1695,125908511531156),(1697,70124486754715918436475046),(1698,8560329680133324923046),(1699,631423777755100336306609701014),(1700,572025879535558743),(1701,563003285574426644),(1703,828755250437603476),(1704,1013431976379072662),(1705,6789163015433339699335),(1706,436900847075663889),(1707,3468379737510098706453),(1708,1031445275242807444),(1709,1107989974488645798),(1710,8744783632612264771732),(1711,1013402835629580436),(1712,828750302635262088),(1714,6789163015433339715732),(1716,9445881522748867125436),(1717,9261364524271848161428),(1718,7674633757517434462344),(1719,572011034853392434),(1720,4685909891720273322016),(1721,137451705696443),(1722,69822476674246443893792855),(1723,436884902009765913),(1724,7969862722541807911060),(1730,59380540940324),(1731,1139516820744937641),(1732,1837521980522930254),(1733,77380587534779238151618708),(1735,454892702778163205),(1736,3837386660635610390535),(1737,1153060606586691772),(1738,9445746396616224669841),(1739,9297974247153862492224),(1741,25390246427772384673071110),(1742,423386199231766547),(1743,4649011904371877331020),(1744,9408839397120100843670),(1747,563017029469773901),(1751,1031445275242807317),(1752,9408884439712303276198),(1754,110016824845891428028088388),(1755,106114214838422),(1756,1148544911525953705),(1757,37270800848502419188366919999764112414396184584244),(1759,123709689569425),(1760,98961750958101),(1761,1022438075987951764),(1762,117107988676740),(1763,8560118009301034016903),(1764,126452360929359),(1766,37480131907821365780660300),(1767,1697280620208058318852),(1768,1108016365720871081),(1769,5132053815797784654266255417876630),(1770,9335183005970116976790),(1772,1475820599486753849348),(1773,2140029502325107515398),(1774,572017631654699070),(1775,454892702778335252),(1776,92918531563654),(1777,70124486732194071538974854),(1778,1071983716921057446),(1779,1067474069577007252),(1780,1107985025880760470),(1781,3542193746401240399948),(1782,454899300049502253),(1783,1098981675319500964),(1785,1783478785128718412),(1786,1648378493358686257),(1787,1031423832416788613),(1788,9408965512754617893036),(1789,990909029164458132),(1790,120960574496901),(1791,8117526774614708363397),(1792,130857387729065),(1793,563003285440184340),(1794,7969952807728964640918),(1795,3763541157889266212870),(1796,7969822190145161576595),(1797,7969822190145161552008),(1798,382835107062530056),(1799,7969961814928219381896),(1800,972878685320454280),(1801,1013411082570825881),(1802,8302034738402198470798),(1803,589329282504707858800415850583),(1804,6789122479188201242757),(1805,9408979019154983493822),(1808,9335065929974877429893),(1809,123707407409288),(1810,2048684319705305776743618332385286),(1811,1107989974287294630),(1812,468429893160902701),(1813,1842007985816510510),(1814,1108020211259736230),(1815,122060287959238),(1816,123709555400851),(1819,69521425837986203972141206),(1820,436884902143983641),(1821,161082346160172),(1822,68726725238869),(1823,1112492474403037348),(1825,4612122914324849532953),(1826,69827377856572),(1827,140213118581642789757407029574218696302598),(1828,2576175538225075449395465706487852),(1829,90713736257556),(1830,572010485164728400),(1832,810742502202318997),(1834,572024229798355023),(1835,97925795604661681705484313),(1836,38387896066580726705127440),(1838,727940178971597776978400575511),(1839,1432205708694642746),(1843,11732701256757736603712),(1845,288265014660677676),(1847,8302034753247149031569),(1848,314465183056003779485535461394),(1849,139103590605013),(1852,1842020078028251140),(1853,68726724976693),(1855,1107989974085869718),(1856,108307734503444),(1857,4612122919274128515097),(1858,4575224926977527496780),(1860,8302034753247149424800),(1861,4575224926977527496773),(1862,9445746397716004733073),(1863,123709958054101),(1864,1819524072808636460),(1866,1416234809803246058619917554695154723790725143),(1867,1013428677709955220),(1868,554003234286264358),(1869,756661917842055193),(1870,6789163015433339715717),(1873,468430992672546863),(1874,631425591586592153364990525630),(1876,7932928706946014584982),(1877,391835709247488007),(1880,1012661249297576467108089462788),(1881,9408875429213171417238),(1886,17114833121),(1888,8412706195644597207193),(1890,1148541614803132566),(1891,1842007436194955310),(1892,33551012250551835955814458),(1893,88859885123832280323784710),(1894,98531217857769513719308294),(1896,572025878461669447),(1897,572025877991931983),(1899,77380587521267341637304480),(1900,68726724984891),(1902,756688307261988949),(1903,37480242588286357860892692),(1905,15101305038),(1906,631424986976103888759909777558),(1907,77078245480481431733141654),(1910,6612379995671306050116424070217734),(1911,3880773413854803019972561787611271158955393030),(1912,16980025497),(1915,7305658333200229924999),(1916,1319609671501783044),(1922,17540038072324084650683347446289824522741265661975),(1924,292763115857453076),(1927,1837538475210555468),(1928,314474250221092894978391728190),(1932,1153027620096901280),(1936,30831187487404843432730630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755311 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c49b861f0709 0x21c0d9800703a2 0x144c48b80b2836f 0x6dc01e88ed09a6) (w 0x2ce3c481b3010e 0x21429b834702b9 0x23b40dc80b3022e 0x21e0d98087007a)) (q (w 0x9240fe81fb1329 0x36dc2178c010496 0x23b408b85131d06 0x1c44384d309d6) (w 0x93412784568167 0x6ce6db81bd0802 0x144c1e0840d085e 0x23b41cf811709ea))) (q (q (w 0x22642ae80ed11c2 0x233429c80b304c6 0xd0c269850b09d6 0x21c443803d10e6) (w 0x9145c140b3800e 0x8743418a39062e 0xf046db81cb1cfe 0x226417788ed022e)) (q (w 0x6de00388870686 0x1a3c12782450c0d 0xcd420088d50d06 0x27941728a8d0826) (w 0x17041a18559076a 0x10341e085130236 0x31a407684f508e6 0x236c10e81cb09a6)))) (q (q (q (w 0x23b408b8db7044a 0xf443980b3036e 0x6de0438007110e 0x23846088aef0c15) (w 0x45c6db821d036e 0xd0c05985c111da 0x22a40038887007a 0x73c45440b3810e)) (q (w 0x40407a8810836f 0x45c0db82139aca 0x221c1a7803d11da 0x2cc04388a9000e) (w 0x172c3ae8d888167 0x31d41b041b7835e 0x2c6436d840f0bc6 0x33e439c88d5097e))) (q (q (w 0x236c070814301d6 0x45c44c82ef19d6 0x28405c4249910e 0xe3c26780830497) (w 0x33e41a9885d0302 0x104c0a888d50356 0x11cc2ac89e50026 0x6fc12484f509e6)) (q (w 0x6dc46681190236 0xbbc67588db0862 0x221c08b88990ebe 0x23b42698513000e) (w 0x606043803d0166 0x7d46c286451ba5 0xd4c18b88d503ba 0xbbc67588db074a))))) (q (q (q (q (w 0x179427985530d4e 0x22643af818111c2 0x21c003888709a6 0x60601e88ed022e) (w 0x233429c81af0ef5 0x144c217850b09d6 0x21cc07684f5081a 0x193c6c2424989a6)) (q (w 0xdbc75183e505fa 0x1cfc41686130f3a 0x13d42398e790192 0x20dc173867d18d2) (w 0x46c08c879b01da 0x21c439818111da 0x93601e84d30166 0x6ac320874b10b9))) (q (q (w 0x4c209815111aa 0x14ec687824d081a 0x1704239842f1d0a 0x3b4003888709ea) (w 0x1e6c12485130862 0x23b40c084d318d2 0xf404388730166 0x2a1c24786728493)) (q (w 0x235431683d10826 0x3424112863f0676 0xb9412488db0d6e 0x3b43cd84f5106e) (w 0x464289842f0302 0x21cc47681170236 0x1c443803d09a6 0x33aa0c0c0b3010e)))) (q (q (q (w 0x353c443424985de 0x23b408b8181000e 0xd340818087007a 0x21c00388870302) (w 0x6040a087d6849b 0x21c126889911da 0x10c410f424f807a 0x155427a84730082)) (q (w 0x289210fc4d309e6 0x94631f8ceb0d3a 0x93c0a0864b043d 0x6041a3825111b6) (w 0x45c2698513085e 0x2cc126889911da 0x21c0038887007a 0x1c443834700fe))) (q (q (w 0xf447681170302 0x1a9c616403d810e 0x2c1798801110a 0x70c0aa807b00de) (w 0x3a6c2c888ed022e 0x38400388751dba 0x21f40ec87b880ff 0x21d476e80e100fe)) (q (w 0x1bc627407f800e 0x73c0aa88f700f6 0x221408b86a70206 0x3b742c88d4b11da) (w 0x80c04b4087800e 0xe5c76083150316 0x2de41f084c90206 0x30dc26984f30aa6)))))) (q (q (q (q (q (w 0x2ce76e81d90a6e 0x162447681171869 0x76429b8c370166 0x3b7403f808710fa) (w 0x21dc48c800710ea 0x1fe01e80071dba 0x21e4318bcf10e1 0x11bc73c849108c5)) (q (w 0x50c07585cd169a 0x23b443780b38b22 0x134c01e89f30b22 0x27945f58d968303) (w 0xe5c6478b9d0826 0x2694453421f89a6 0x45c043821f049b 0x77432285f6810f))) (q (q (w 0x2ffc6c38dd30bc6 0x21c4436886b0d4e 0x87e1cb83530492 0x134c6cb8e4711a5) (w 0x10b412a8452849f 0x361c37d865908fe 0x87c12786a717fe 0xe5c177835313f6)) (q (w 0x23b408b803d09d6 0x1c4005421f881a 0x1e5c50580fb08ae 0x1c10f8863114e) (w 0x170429c8087081a 0x10421784eb0a16 0x352c2c888ed13e6 0x15542a984f508e6)))) (q (q (q (w 0xf4269818109e6 0x6ca043c07f0f06 0x222444b839f0782 0x14e403f8783010e) (w 0x45c275850b0b82 0x27cc217859111da 0x60427a840d1a96 0xe0a043c03d09a6)) (q (w 0x105c32485eb17ca 0x1af42788a0d120e 0x291406b800a8303 0x61c18a826703ea) (w 0x6ce177839711d2 0x6ca10fc2251a01 0x1ce401981810aa6 0x1ec43f687bf0fa2))) (q (q (w 0x165c2ca84d30fd2 0x3ac07280e11b4e 0x1fc35e886f037a 0x39e45da4181807a) (w 0x2acc09980628367 0x1d0c45180330492 0x39407582ef182e 0x134c0c08863176a)) (q (w 0x61a031c03d00fe 0x25845c1418188ba 0xe5c0c3839702d2 0x134c279855300fe) (w 0x434408424f837a 0x18c127807f01f6 0x94e0b4845e849f 0x9c4005813915a9))))) (q (q (q (q (w 0x61c0fa816902ce 0x95618a826711d2 0x344445182eb182d 0xa6455986d90c92) (w 0x9541b9838f0dc6 0x134c67c88a10826 0x95617785530d7a 0x9c4131c1f51c7d)) (q (w 0xcc41e883cb071e 0x2c1118139066e 0xbbc12a80fb021a 0x93c44f8863037e) (w 0x18c27a84f3176a 0x369c043807f09a6 0x61a031c03d0d7a 0x18c44a424f84a6))) (q (q (w 0x25a031c07f0f06 0x60c200848905b6 0x7ec12983bb049e 0x2452127c31503ea) (w 0x1ca4369425397d6 0xa9e5f588ca84ab 0xbbc5228133102d 0x99c0fa81fb1872)) (q (w 0x2c0440b42eb862a 0x2bcc19981330d06 0x28e41df821d05de 0xa9c175c2eb0732) (w 0x2562129c00704a6 0x7ec005896101a6 0xf0417788070732 0xb3646582cd0f9e)))) (q (q (q (w 0x6f4166825511b9 0x21c031825384a6 0x3174198425580fe 0x33dc4f5821d07a2) (w 0x28b2166c6a71606 0x34c0d043618446 0x122c1b0800b01a2 0xbbc6f78b0f03ea)) (q (w 0x1a9c16681bf074a 0x1fc12a889f114e 0x9560318589010e 0xe0e44b87290b91) (w 0x1fc12a888f1112 0x1fc3c18063010e 0x1f1c25f8e6680c7 0x30c43780eb0e72))) (q (q (w 0x1c2424c88ed0082 0x134c01e85130d7a 0xd240de82ea84ab 0x9540708007054e) (w 0x95603f8063010e 0x1b6434086110fe5 0x1c243628ed906b6 0x1f2c72f42a78d7a)) (q (w 0x144c764870885d7 0x12643f482a709a6 0x156427a85130e12 0x1af447589050ac2) (w 0x94a1adc03d09a6 0xd6c03f8349010e 0x99a129c06304aa 0xcc473f821d071e))))))) (q (q (q (q (q (q (w 0x23ac47683ab022e 0x9c2126c0e1049a 0x2c10e80d306e2 0x122c6ea83610662) (w 0xbbc6f78b0f03ea 0x269a12ac2cd0d4e 0xe8c1c2c9eb0916 0x229c476811704aa)) (q (w 0x94c3c1824d06b6 0x936031807f007a 0x144c3e38dbb1ccd 0x46c73c8da70e72) (w 0x23ac47683ab022e 0x94e44484d30d7a 0x225c12ac7290c29 0x222407280eb04a6))) (q (q (w 0xd6c1c1425390c2 0x223c444878304a6 0xf40438063049a 0x70c127406380fe) (w 0x25841304087872e 0x9360fe8cff0c82 0x246403f8103010d 0xa42043c00700c6)) (q (w 0x164424d42538242 0x1fc0438103007a 0x21e03180071232 0x223c00389190751) (w 0x164403189af00fe 0x102a148c087007a 0x246a1adcd3d0dce 0x2c03681270a6e)))) (q (q (q (w 0x223c148810101ea 0x1fc01e8591010e 0x21e03180071232 0x1fc47681170bdd) (w 0x18e44a808700c6 0x164443e87c91db9 0x337203fc007007a 0x40c03f40878a6e)) (q (w 0x14dc655407f9dba 0x7142bf82528523 0xa440ab807b0016 0x264c03f42538a6e) (w 0x221203fcedd000e 0x3a6c10d855d0fc6 0x1f2210dcedd000e 0x86c43e81031326))) (q (q (w 0x1fe0038edd00fe 0xe3c24586831845 0x7ec47488e50636 0x104c758421b85de) (w 0xa4600384d309de 0x17e4075864903dd 0x178c14884f50bea 0x317412488c70132)) (q (w 0x134c5da87870436 0x165c2ca8063000e 0x164403f876d0ebe 0x31741c241ef807a) (w 0x1a9c5818cf71482 0xb340f788ca8707 0xf42c8807f0ebe 0x7be01e859110d2))))) (q (q (q (q (w 0xb3607280eb0e85 0x24140a4c2910291 0x369c2698bb50b2a 0xd7a148c03d0d7a) (w 0x3ac27789ef17f6 0x165c2ca829101ca 0x18c6d384d3176a 0x1eba1afc03d0d7a)) (q (w 0x28342f58681018a 0x6427789ef17f6 0x2a062c7e90d7a 0x4cc03f83858436) (w 0x30921d4c75f0272 0x178c2fc85f5002e 0xe3a1dac86b10da 0x59c0df818715ba))) (q (q (w 0xed41668033070a 0x134c06284f10aa6 0x165c2ca8589000e 0x1e1c35e8da703de) (w 0x33e401e8063176a 0xf2e03f875f0492 0xe3c1c2826712dd 0x10cc3a18add0182)) (q (w 0x21ac4368413037e 0xd7c1248cf905de 0x162403f83cb09ea 0x134c28b8bb503de) (w 0x3063af83a9007a 0xd7e177838310e1 0x9241c1c9a511b1 0xcc0058133070b)))) (q (q (q (w 0x134c1668c170753 0x234a1e5c21b01ca 0xea421b43e1934a 0x1f9c2318bc10bc6) (w 0x86c1f080eb0796 0x165c2ca84d306be 0x86e67c875f007a 0x2414239814908c5)) (q (w 0xf42cb859509ea 0x9d41f5414989a6 0x52410d807e8753 0x145c060875f06be) (w 0x30603f806309a6 0x2ed406287870769 0x165c2ca800709a6 0xf435e80631b4e))) (q (q (w 0x31407581b2818b 0x45c1248cf9007a 0x31603f875f0182 0x61c18a816912a5) (w 0x154c0df8add071e 0x7bc2c480c5120a 0x1fc3af80c1022e 0xf9c1ab87ac818b)) (q (w 0x1e2c38387010d02 0xe0c72e891d0bc6 0x1c269814307c2 0x52608c875f0a22) (w 0xd7c0a48b991209 0x1d7c67c8249018a 0x18c26980c1022e 0x165c2ca859100fe)))))) (q (q (q (q (q (w 0xe3c13140c1807a 0x6fc56e848b066e 0x1d7c1b082230272 0x3164348b2f05de) (w 0x526269829109e9 0x104c462858110a9 0x1b8c322879083df 0x7bc0fe835306e6)) (q (w 0x4c0a881a90356 0x1af406281491cf2 0x16241ec86ff0dae 0x118c20685530b22) (w 0x165c2ca890508e6 0xf426980e109ea 0x241423985911d0a 0x38427a85970b2a))) (q (q (w 0x18c060803d09a6 0x1da403f40c180fe 0x34520a4c0c1018b 0x27ac1a941ef8916) (w 0x122a10dc8cf11b2 0x40c0a4426383ea 0x12fc48840c18182 0x23ac08e83af0ece)) (q (w 0x144c02084a10d7a 0x47601e88ed09a6 0x39e2062c1030189 0x4742ac846301d6) (w 0x30c27886bd1b4e 0xf447684d309ea 0x134c28989430932 0x27f42fa411d807a)))) (q (q (q (w 0x10c436d85e31dda 0xe0c55383e10fce 0xd7c12480eb059a 0x45c250800719f2) (w 0x38427885130082 0x23b426984f50186 0xf4062807f0ebe 0x47603180c1023a)) (q (w 0x52606184ef1221 0x184434080cb1ce1 0x52448285591c0e 0x250c6d383af0932) (w 0x10425086bd11d6 0x18c47684d30a26 0x35bc04c40cb807a 0xe141f084310bc6))) (q (q (w 0x45c3dd84d319f2 0x13bc3af80e10082 0x23b426985130032 0x30c00c8aa7007a) (w 0x144c02084a100fe 0xf403188ed09a6 0x266060811d0196 0x86c3558c55134d)) (q (w 0x52612488cf11b2 0x21c443583a506a5 0x2094140421b8826 0x184434087ab17ba) (w 0xf741ef86c312ca 0x5447888e85075e 0x540a484310436 0x134c00984130036))))) (q (q (q (q (w 0x27ec23985530942 0x2034777401585de 0x12843a18aa70fce 0x52626985130082) (w 0x134c289801500fd 0x11cc0a480c5022e 0x23b40658099120a 0x47401e80630182)) (q (w 0x46443740158ebe 0x30406288ed002a 0x3243108c2e802b 0x6bc0a8407f89a6) (w 0xf6400984131e0a 0x262c3af89fa8197 0x45c1ec86ff05de 0x32c03f414991da))) (q (q (w 0x241400a81490232 0x104062811d0132 0x30447684d30a26 0x83200ac03d00c6) (w 0x96c5ba80bf051a 0x5600a889480c7 0x1adc6848a951ba1 0x6dc0d7862280ff)) (q (w 0x257a04cc4d30a26 0x21409484f501c2 0xf92060c34709a6 0x52062c70b1bea) (w 0x30426984f50fde 0x20c26780628183 0x3842a987a480c7 0x4a40e284f509e2)))) (q (q (q (w 0x134c0608edd10fa 0xf42c88589000e 0x122c50d82708183 0x2a3422e81a08197) (w 0x11720a4c3c1023b 0xd1c70941b7951a 0x2eac1f2421b838a 0x227c1be88908503)) (q (w 0x3844eb80330f9e 0xd1c00a81b91aca 0xf42c8821b0252 0x165c2ca8e8a8523) (w 0x353a166c03d0b22 0xa44166890501c2 0xa4606083470252 0x5208ecadd0239))) (q (q (w 0x21bc01e859118ee 0x105c006800a86af 0x1f4409c813306ae 0x165c35e8da70f62) (w 0x1d521abc03d0b2a 0x1b8c185827d0036 0x524431435f86fa 0x341c46b414995ba)) (q (w 0x395c172867d19d6 0xf8c000801b0a22 0xd5c0a48c77082e 0x1f443c985910b12) (w 0x16542cb8da70f62 0x2ed43c384ef06be 0x5406082910d7a 0x5260df8007007a)))))))) (q (q (q (q (q (q (q (w 0x31dc1f181170239 0x227c43483c1037a 0x1c277835f0292 0x1af414885910b12) (w 0xf45da8787002a 0x31a4437411d8182 0x134c00a8291023a 0x341c03f88a2823b)) (q (w 0x395c688867d0532 0x46c00d838106f2 0x228428881b3103e 0xd7c49c8c7707c6) (w 0x164400a86ff000e 0x1f445da87930f0e 0x165c35e8da70f62 0xd0c060803d0b2a))) (q (q (w 0x1d8c4314149823a 0xd0c0a480ed09de 0xf436b86bd023a 0xa44060801505f6) (w 0x47416680c0823b 0x2a541e88c7a823b 0x24120a4ca250c52 0xa4400a811d0fde)) (q (w 0x24dc0268876823b 0x4a42a984ef06be 0x1a042f589ee809b 0x283427982ff01de) (w 0x2ed43c3804d120e 0x5426986bd1b4e 0x3042cb85950b12 0x164443e8edd038a)))) (q (q (q (w 0x136003811d007a 0xb3427980e104a5 0x714094804d110a 0x30408e8edd10fa) (w 0x1c26985890b22 0x1ce425f404d807a 0x13d427880e701de 0xa9c1af83b08183)) (q (w 0x1ecc3f487810f8a 0x369c2778559097e 0x126406082a50d7a 0x134c28980411286) (w 0x39c07789e68183 0x241c2798d190d8a 0x250c02082a50182 0x1af447588ed0a26))) (q (q (w 0x5401e800709a6 0x174c27a4007809a 0x13400a84d311da 0x45c1a382368183) (w 0xc2a08ec04d11da 0x3240a8801b07ba 0x134c74a8119028a 0x6ce020847309de)) (q (w 0x17042398f1110de 0x134c2898015007a 0x237211bc04d11da 0x1c11b88a504aa) (w 0x94208ec11d0182 0x17344634237938e 0x3a4454b870e84a7 0xa441bd8d1a8523))))) (q (q (q (q (w 0x1502148c4730fd2 0x3c441d581b9025a 0xa42153c3470aaa 0x94a148c0410862) (w 0xc1c19883dd044a 0x1c2438786790756 0xa4470384910932 0x11cc27784a1054e)) (q (w 0x10408b83470282 0xd1c0e7821284a7 0x144c1298117114a 0x5401e84d311da) (w 0x4740608007009a 0x21a40d98f108427 0xf7468d41b388e6 0x124424c85cd0e1e))) (q (q (w 0x155404c82911c0e 0x10423984a10366 0x26647684d30a26 0xb9c5258ea30761) (w 0x279400d8a430cfa 0x10c46c487cd10de 0x10408b825111ae 0x144c21788c90aaa)) (q (w 0x1c04c88ed09a6 0x11cc109811d007a 0xd0c00a804d0182 0x540608099114a) (w 0x134003811d0426 0x1ef44764007807a 0x134c2798c69009a 0x1e0da8015000e)))) (q (q (q (w 0x560ac8aa913a9 0xf6183827b03e1 0x1360dc834f1ac9 0x2a3204cc11719c1) (w 0x3063a38a13059e 0x115208eca950c51 0x32f401841b3881a 0xcc415c8a94836b)) (q (w 0x8941288ceb1bca 0x23b405985128427 0x107422940b389a6 0x9fc5c842518992) (w 0xa4669281a284a7 0x93a153c1f9148d 0x283c59c424f872e 0x11fc2ed42cd84e2))) (q (q (w 0x1c8c2d78a7b0de6 0x1a45bf42ff8d96 0xd5e329827080d3 0xd7e081838f0629) (w 0x189a1b0c7391be5 0x20ac327438399fa 0x1c41d943858e7e 0xc5417889528767)) (q (w 0xb5c03443b58632 0xf2e1cf888880d3 0x3021f0c66f0e41 0xebc14040c183ae) (w 0xf9673c84628503 0x38417681d10eed 0x7fc2118604881f 0x108c0da842d8c82)))))) (q (q (q (q (q (w 0x6c58e41b583fe 0x1a0c347860688bb 0x12260d884c088bf 0x61a028c0510015) (w 0x114a0c0c1810326 0x16b405541938962 0x10040d0819d05b6 0x36dc4d38a8d036e)) (q (w 0x6de1a181d70782 0x126e4b083f31ab5 0x171a1e7c3cf1435 0xf4419d44bf9d9a) (w 0x1506112807f0a73 0x30ea060c3430181 0x6c27a4581885e 0x371a2e4c3090192))) (q (q (w 0x23e2096c12d07e6 0xfce68082f51506 0xc2e9c55b13dd 0x17ae2e484f509e6) (w 0xc1c184837b03e1 0x174e00085d28bdf 0x7c22fac2d104e1 0x1cfc748460b9c76)) (q (w 0x150635b85408c2b 0x13d427984130ea1 0x126c12f461f89a6 0xb6e16d8a4c8c43) (w 0xd6a311c63f19b5 0x6921adc1c3071a 0x1e84185438d896e 0x1b2c0c6464b963a)))) (q (q (q (w 0x37a0c6c34307da 0xe4c37b40df8d26 0x1b4e4bd83068c9f 0x1d1a36cc3bb0809) (w 0x324c1de46db837a 0x1c642598b208dbb 0x6b450e46e78d96 0x1d1e0d68cb68e03)) (q (w 0xcc23a5c3730615 0x26d44174751856a 0x17c427a47558616 0x9c376818a8ebb) (w 0x27623afc6070c02 0x70c78c47638576 0x1da666483ba8ecf 0x102a18fc1cf063d))) (q (q (w 0x3862202c4050ed2 0x4043af440b80f6 0x18aa3afc6a30846 0x1da61388443045a) (w 0x1db63008c3f0c0d 0x188635b82250c41 0x181a3b6c6a30ed9 0x1f9a3b7c423040e)) (q (w 0x134c27984bf1a1a 0x1a0c3438382897f 0x1aec0d486f7080e 0x377438485cd0756) (w 0x381c24784990922 0x12fc2a9855b0aaa 0x27cc476842f0082 0xe0e37f84d30b22))))) (q (q (q (q (w 0x1bda3bbcacb1105 0x30c423486cd0ad6 0x1a8c4648537153e 0x18c41c18c410eee) (w 0xe0e1cf800710de 0xe0c1adc34f06b5 0x258412f438390de 0xe0e1c188d68ef7)) (q (w 0x2c84373854908d1 0x247c4a884870dba 0x1ddc35188df0d5e 0x1b9e3358e1a8a93) (w 0x1ddc46f86dd15de 0x19ac31445498a92 0x235c1ad85488dbb 0xe0e003886f0706))) (q (q (w 0xc7a3c1c63910d5 0xe0c43788950696 0x10345a3844e863f 0x45c0e7875f0eda) (w 0x134c464859111da 0x18c41a282fb0e52 0xe0e39288df0eee 0x1a4c17887690015)) (q (w 0x34ec1a588f712e2 0x1ddc35185e70ede 0x179c1c188950c62 0x1bbc01742f18eee) (w 0x179c178839d0732 0x1ddc43786a311ae 0xbc618f80070c62 0xe0e07a81211ac9)))) (q (q (q (w 0xe0c0058c491d39 0x18c404286208707 0xbc418f886f069e 0x4b41c1444f800e) (w 0x4b61a78591039e 0x18c443688c711b6 0x1ca400382f1089e 0x1db2178c31f0e4a)) (q (w 0x154c20686fb0d2a 0x38408084f309ea 0xd6c441431f8d46 0x4b4464435b90de) (w 0x1ca4510888310de 0x1c318863706b6 0x294a096c2f10dae 0x2a62178c1690d9e))) (q (q (w 0xc9c1c6435b855e 0x18aa1c1c62b0c4e 0x2ca404b411d823a 0x361c1dd8d00812f) (w 0x113e1a482ef044a 0x2bbc1ce83bd0dcd 0x9c43b1862a877b 0xc8617a832111f2)) (q (w 0x1c22310c2e90191 0x27cc20885551a16 0x172406484f30cf2 0x189a208c4d3130a) (w 0x11a421d85ad071a 0xf0423c857b0ad6 0x1adc46885e70396 0x18dc31c863111ae))))))) (q (q (q (q (q (q (w 0x235c2a484111192 0x23b408b811b0232 0x18dc31c823301da 0x3845f5438d800e) (w 0x27ea23cc38d112a 0x45c4bc8699067a 0x134c27988ed0aa6 0x2b9c46f838d112a)) (q (w 0x225423c88ed022e 0x10ec1c1438d871a 0x26342bd856b08d2 0xf04202840706b6) (w 0x234435185e70396 0x15242c888c90d6e 0x18e4119863111ae 0xe342c480070c6e))) (q (q (w 0xd0c36d435b873e 0x31421adc35b1106 0x4641c1c98502c6 0xd6c096438d8236) (w 0x464208435b873e 0xbb42c888ed1d56 0x18e431b88951192 0x101644180070282)) (q (w 0xf041a182251ae9 0x10ee0038b051192 0x1c2430784111125 0x46421785c90cf2) (w 0x134c47685130236 0x16444644411800e 0x10146e088950822 0x1ca409684050876)))) (q (q (q (w 0x45c388440586b6 0x164405983e30782 0x18e431b88c911ae 0x113c3bb40b3800e) (w 0x101400385e9160a 0x220c1a988d08823 0x4b420280b30822 0xd6a059c35b0e52)) (q (w 0xe64059412d86ba 0x2ce452812d080a 0x1abc13882210db9 0x88620d89f6825b) (w 0xd6e34a82a71ba9 0x9c2202c22b0725 0x18d43ff44119ae6 0x1b342b986fa8877))) (q (q (w 0x1c241d68a96889f 0x7c67a44798e1a 0x131405c401f8316 0x15ee24585c28a93) (w 0x170e26185ad0ba9 0xab605c82ad05b9 0xc8231ac48b1041 0xc8631a848b0d3a)) (q (w 0x45236dc4bb0b99 0x624069816b16fa 0x6ec32b8289052a 0x1840d581508dbb) (w 0x1c464028bd48dcf 0x10421abc6cf06ad 0x104637d86530916 0x17ac27985d309e9))))) (q (q (q (q (w 0x19442c386f28ba7 0x1d8e02d814e8bd7 0x1da66c58a550725 0xe4c37b83570df1) (w 0x14e6115853886af 0xe1e3298387148d 0xd5a3c3c28b0c11 0x19ac54c47898afe)) (q (w 0x1bbc1d3802e8f1f 0x4a46428a5e8f23 0x23c246479787aa 0x194420d85870996) (w 0x1e860ef83048f37 0xe1c1ab83210af5 0xc8635b85e70d46 0x62c0c481670229))) (q (q (w 0xe9c5238205051a 0x20452384848af7 0x7e0c58157003e 0x13a2242c6b70a71) (w 0x280c1b880dd0a9e 0x14ac15b40dd85ea 0x13a62d88da0856f 0x388229cc2ef1bed)) (q (w 0xcfc124454f8a4e 0x16c62de8a7c8493 0x166a2ffc6ab0bfd 0x1aac3b7434d869a) (w 0x17ae35185ea8b37 0x37e23b7c27916c9 0x1ad45eb47a58d66 0x9361a4824c8f57)))) (q (q (q (w 0x6d2166c38f0599 0xd0c1f641b580fa 0xd5e351835687db 0x93a3c4c6a30f11) (w 0xffc24d424f8692 0x126e34c89fa87ff 0x18a0c6c7250319 0x6f40c0406383aa)) (q (w 0x75635184108303 0x512208c5ff0f51 0x6ec03441458072 0x93e0de824e80d3) (w 0xe2a0eac39303a9 0x278c689438b8376 0x15fc59145ff9642 0x165476f47a9874a))) (q (q (w 0x4a466e80148f5b 0x1adc0a440158372 0x1a6419d4149844a 0x12ac33947af8d1a) (w 0x15405284590c5a 0x37202ac443044e 0x27ac24582710d9e 0x179c2428d3b014b)) (q (w 0x1ee631d82ef0d4e 0x1eee2458acd0195 0x2cc23dec16b0341 0x18ec3c747bf874a) (w 0xf342f380dd04e2 0x16f41eb83e08f8f 0x1526051854887c3 0x11a2263c4c70bb5)))))) (q (q (q (q (q (w 0x18cc440444f889e 0x231a3e4ccef10fe 0x21b23e6c87d0c6e 0x217a3e7c85f0c6e) (w 0x18dc44147838f06 0x166c62e87b88faf 0x1ddc3eb88d70bce 0x18c4275850b06a2)) (q (w 0x1ee600380b307b2 0x1c3c10c83dd145d 0x124424c85cd0e12 0x164428a89f30082) (w 0x3c8425f47e389a6 0x1f8c26985150082 0x12fe269859113e6 0x1c2433c82190ba5))) (q (q (w 0x23b4020860f12ca 0x134c2c889f30fc6 0x194c2274219800e 0x1b2c35183930f8e) (w 0x142c640844f8f1e 0x18c42f3822109d6 0x1f5c46b87770d46 0x2b6431545d3800e)) (q (w 0x176411585890f1f 0x1c31884d30f12 0x1f1e2bf86b70bce 0x24344c280e1003d) (w 0x18c43af876d081a 0x179c0e887c70afe 0x237c25f88c90a6e 0x1ee41a085d3112a)))) (q (q (q (w 0x1ddc3eb88d70166 0x7443e38791000e 0x237c25f88c90a6e 0x18c41a088950ba6) (w 0x179c35187b90166 0x1c3bb87d711ae 0x15ac2d185d8803f 0x1e462618cc28ebf)) (q (w 0x1ee6347869d0669 0xae421787dd1041 0x1adc1158a990c56 0x1f1e2f380070c62) (w 0x7c3188789070e 0x237c25f88c90afe 0x1f5c46b85e70ba6 0x1c0598777112a))) (q (q (w 0x1bac3e381d4870f 0x23242bf801f0ca6 0x237c1c38895097e 0x1f5c46b87770ba6) (w 0x62a1c3c0070166 0xa2c146857b063e 0x6fc1c38603005e 0x15fc31884d309d6)) (q (w 0x174c46f84bf1192 0x22543eb88d70bce 0x1c05987770d46 0xc7e221800a805f) (w 0x13ac28587c70149 0xbc69d86a3003e 0x1ddc3eb88d70bce 0x340a00fc0070c62))))) (q (q (q (q (w 0x18cc46d402f885e 0xeac38740a591aa 0x18b434e865d0676 0x145421781170c56) (w 0xe1e2c886b713e6 0x21b22bdc60f0a25 0x26922e9c86b0c66 0x6ac0a546eb965e)) (q (w 0x514248861e8f13 0x156c0a889f30b9a 0x26140a585cb0232 0x187e2c884d3035e) (w 0x1a9c4f58b5904e1 0x4643e088368fbb 0x134c0a581170236 0x45c1128249112a))) (q (q (w 0x6bc30f88df0296 0x225419f85e48c3f 0x1b5c30f85e581da 0x187e437801f0166) (w 0x237a3e0cb0511a1 0x1f0430f88c91d7a 0x1a1c37b47e3800e 0x165452547ed8d2a)) (q (w 0xcec40683ab0aca 0x159617281171cf2 0xe43f9c597150d 0x15940a685151a06) (w 0x17c42098a4305d2 0x183436b87e311a2 0x1f0411286b70c3e 0x13d42798473003e)))) (q (q (q (w 0x1596269800710de 0xae460c805711e5 0x340c217862d029a 0x92468081171d7a) (w 0x159444a833f05de 0x134c11284f5081a 0x2324437801f0c62 0x159600387c10c3e)) (q (w 0x7c2b285e510dd 0x97c14181ee8acb 0x894042863119b6 0x1c2b283470f82) (w 0xbd409641ef803e 0x8941e68d010d3a 0x179615c807e8acb 0x89435b833b089e))) (q (q (w 0x113e6848e01095e 0xbd4184812d1131 0x774328844f05ca 0x45c1c387570c02) (w 0x142c4c28d03081a 0x89435184d309d6 0x1c31885e7054e 0x7bc00f8d09085e)) (q (w 0x12fe25f88da889f 0x86625f821911bd 0x21b41f181af0719 0x261426984f308e6) (w 0x27bc0d78162871b 0x15541c688e310de 0x11cc0f785e9089e 0x2cc4c284d309e6))))))))) (q (q (q (q (q (q (q (q (w 0xa8a0b1c2ed1192 0x1f4c47681171252 0x1a8c2f482190d96 0x154c00f834703de) (w 0x225426980b309e6 0x1fa1c6c163089e 0x1c31887c70aca 0x1c31885e7054e)) (q (w 0x113e00f834703de 0x6a43dc881b04c1 0xa8c6b282a703f2 0x7bc0428129068e) (w 0x7c00386310166 0x17a41c680e10432 0x58c227889503de 0x1eb20b1c8c90166))) (q (q (w 0x237c1ee8a4b0b2e 0x3af42e483830c96 0x1b5c1f1811b0232 0x11cc2e081ef0bd2) (w 0x2cc4c284d309e6 0x7e610d886e8167 0x22540b1801f0166 0x58c00f8233081e)) (q (w 0x58e2d084688167 0x1f7410e8d2f0665 0x181422f86ef0de2 0xe8c19f82ef03fa) (w 0x134c524821986a6 0x2cc0f7801f0c62 0x38467c421b800e 0x7c0f780b30436)))) (q (q (q (w 0x2ce1ba876e803f 0x1d520f7c2e70edd 0xba4184421b83ca 0xa9e271899c84c3) (w 0x184c18581ed1085 0xe3608d85148707 0x14c43b6802b1879 0x179c31d841f13b6)) (q (w 0x103e34f8ab287c7 0x113e07e84e31321 0x247a22fc06b1ded 0xac57144bf877a) (w 0x18ec20f89db0eda 0x26322b2c5e70b0a 0x237a2e4c40705a6 0x32742e5861f9626))) (q (q (w 0x7c45946ef8aa6 0xfac11c830a8eab 0x1db62c8849a8eaf 0xdcc37b86cb11be) (w 0x1bbc3aa86a50eae 0x22540a8814b022e 0x172c58988868ddf 0x29dc48147ad993a)) (q (w 0x1bca3e3c6a50d96 0x221c3b686f70526 0x18d43d685530f8e 0x21e4352814b022e) (w 0x7c1ec83510dde 0x172c2c8861e8ddf 0x1a9425f88de8c3f 0x29fc57744bf9166))))) (q (q (q (q (w 0x1a940e385c907ee 0x1eb61e088b310b2 0xcd43b6839d1615 0x7c1e087ad1042) (w 0x16442e684b90d6e 0x52c02b8117097e 0x229400f874702a2 0x12fe377861f0aa6)) (q (w 0x220a30fc4d913e5 0xbc459444bf897e 0xf04427839f080e 0x1bbe00f858505e3) (w 0x1eb642c839f0b91 0x7c17886a50782 0x6b40d4803b0dde 0x16143aa403b897e))) (q (q (w 0x141c2268c8085e3 0x2c0878c7908d2 0x2dbc32b872f147e 0x1a6434f82f7045e) (w 0x1ee419a8331074e 0x1a941a886b71042 0x12fc1ea872e897f 0x1d543e9c5c10ddf)) (q (w 0x52c08b803b05e2 0x225441788d085e3 0x1f8e2c88a208fbb 0x1ddc3ee47ff8b96) (w 0x22cc403c5651003 0x9cc1c24809803e 0x1bec34c84851766 0x6f4404864508ee)))) (q (q (q (w 0x1a942a986d7073e 0x4643ff801f1166 0x5440a5805f022e 0x220c1ec86d71d56) (w 0x1f4a139c03b05e2 0xbc600f889b0b0a 0x10841c9840f0a0d 0xe16044810f0316)) (q (w 0xbc409c81330016 0x213444d85850d4a 0x6bc0d4801f06a2 0x2ca405d42f1835a) (w 0x67425c816902f6 0x11a42c880a30b8e 0x161c2b9884f116e 0x103e00f85530b0a))) (q (q (w 0x1bec0f28b930f5d 0x159432288d10eee 0x15ce3528895100e 0x117e117844308bd) (w 0xcea2b9c1a90ae5 0x15cc3aa47d385ca 0x6a408b8147081e 0xe7c1e08725035a)) (q (w 0x51e01d827305e2 0x251426d8499150d 0x28842c885150a32 0x682178c60d0dae) (w 0x17c178440f8b12 0x3aac0d78147029a 0xee441803b04e6 0x62c087845f0015)))))) (q (q (q (q (q (w 0xeec11587d2828f 0xdcc1ce8aef060e 0x2c7c61742738d6e 0xee01d886e85e3) (w 0x22dc2b9c2c116ad 0x1cfc3ab8ebd0eb6 0x1b523e9c8ad1136 0x21742bb8531099e)) (q (w 0x8ec3ee46d5919a 0xeac51483e90ca6 0x1a643228335066e 0x1fb437b86f90d2e) (w 0x22943ab83730d6e 0x17c3e986a50b0a 0x46408b8351003e 0x8ee44181510236))) (q (q (w 0x21044d0810f0015 0x117e397885d08be 0x117c49283d5097d 0x201a22fc5850d4a) (w 0x126c37d8645037e 0x6fc73744bf8d4a 0x12fc2c487dd90b2 0xd4422f86ff0e5e)) (q (w 0x117e00f87d30b0a 0x227c0f283e31141 0x117c1b987570616 0x7c030805f0fa6) (w 0x54408d8119022e 0x225401d88830476 0x18e4417423b8296 0x1be4457864508bf)))) (q (q (q (w 0x9ac2bf83a706ae 0x200225fc8ad0c6a 0x1a6419b8a290ca6 0x1fb437b86450d2e) (w 0x15dc35286b718e6 0xb9420283368eaf 0x23243ab8373060e 0x10161a884bf0d6e)) (q (w 0x234225fc5850ddd 0x1a6418481d503ca 0x2c117833705ca 0x2164046818b021e) (w 0x268435b863504d6 0x15dc31a83a70ddf 0xd440d481ab097e 0xec20288b3114a))) (q (q (w 0x1d5e08b823b003e 0x26841d3808d028d 0x15dc31a884b028f 0x222c444888f0356) (w 0x7c01d81170eae 0x1d5e11d81a906a2 0x3a34044819b0171 0x4e4099857f0016)) (q (w 0x22b442784cf080a 0x15c11d81a90076 0x7c3ab814d00c2 0x1f4e2988d948337) (w 0x214c62e85850709 0x43c6f343858d4a 0x1b3c55982710016 0x1a9463986f70d32))))) (q (q (q (q (w 0x1fcc28b48018aee 0xc1c33f82e911fe 0x3af436a880106e6 0xe1430681390266) (w 0xd4401d819b080a 0x184755823b0352 0x7c3ab814d00be 0x4544fc84688337)) (q (w 0x5ac0b386dd0146 0x2340c4818b0172 0xab45ba4405874e 0x4e4099800b0112) (w 0x133c2bf84050c6a 0x6a400f88ad109e 0x15dc03086ee855b 0xd4425f8635074e))) (q (q (w 0x43c42044058352 0x43c0c544bf8016 0x1dd428b46d58112 0x1b7633f82e911fe) (w 0xe1409c8133097d 0xec0cd82ad080a 0x15c11d81a906a2 0x66e3ab814d00c2)) (q (w 0x23f428a84d116e1 0x14c426785d70b12 0x222c447884b0aee 0x1d5c0a680610336) (w 0x8ec0d4801f0076 0x15dc0a386348337 0x6446df80b8828f 0xe160c282ad82d6)))) (q (q (q (w 0x534044810f00ae 0x21240a3811718ba 0x21dc43e81ab0aee 0x7c01d819b10f2) (w 0x51e11d81a906a2 0x16b40cdc0a30349 0x268436a800a8477 0x179c31d89da880b)) (q (w 0x69425380bc897f 0x8ac3d746ef8146 0x1d5e20386f7131a 0x1d5a01dc03b1191) (w 0x45c1e0877584e6 0x1fce39485770d4a 0x7943e983e310a9 0x18402f86dd0612))) (q (q (w 0x15dc30687f3029a 0x1d5a36eceab0e52 0x1a9408b83c1073e 0x212a3abc7290aee) (w 0x1d5c0a680610fa6 0x1b7639485770dba 0x1bdc34b853118f1 0xe7c39485770d4a)) (q (w 0x1ca41e0877518ba 0x1b7443a86a50aee 0x51c3aa803b0396 0x33f412d403b90de) (w 0x1b761558270828f 0x18a451284851529 0x1adc37b87ed0d32 0x31e418f4757844a))))))) (q (q (q (q (q (q (w 0x1a7434f82f7144a 0x1f4e60c86288eeb 0x35aa3f9c48b0f5d 0x35740c586fb0052) (w 0x20062bb81bf021e 0xeec37a828f04b1 0x33ac198869907e2 0xfc61f682250686)) (q (w 0xc1c26e83af0ef1 0x19fc33b84d911e2 0x16441c384a108de 0xb9436985ca8ef3) (w 0x1b2c5ea8ce10b12 0x52c08b8779116e 0x222c456889b035e 0xafc61046d3803e))) (q (q (w 0x2332403c3eb02a2 0x52c0d783dd0e16 0x2a5415c87af022e 0x1aec3148a250cba) (w 0x1adc2c286f70fda 0x8943698d69044a 0x289413487569013 0x161437b87ed0d96)) (q (w 0x1b4c40483070cfe 0x1d462e46d3844a 0xe4c168848504b6 0x201c0d781ab10a6) (w 0xc1c18582e503ba 0x225411286d306e6 0x392c40346d3914a 0x96c1448b6e900f)))) (q (q (q (w 0xbd4184812d03ba 0x1b2c11282e50d3a 0x201a096c22519c2 0x15c459812d06e6) (w 0x6bc0a58151022e 0x15c0964809844a 0x20460a58151022e 0x4b4202869d1581)) (q (w 0x161411286b719c2 0x43c03a838a825b 0x6ac429812d18ba 0x1d62c288110352) (w 0x1d246d8867f0b01 0x1d41b98393060e 0x89400f8809115a 0x7fc52c40758d96))) (q (q (w 0x1d444a412d8bce 0x1d601d86d30e5e 0x197431688f9149d 0x19dc47887090756) (w 0xe1e35b8591070e 0x2ac2202c22506ba 0x101444f458185a2 0x1d601d86d300ea)) (q (w 0x1de40a58099116d 0x25a4456889b035e 0x7c03a868b0d4a 0x52203ac03b044a) (w 0x62437d81990d2a 0x96c106828d051e 0xeac40083e9057e 0x89435b833b0a82))))) (q (q (q (q (w 0x12bc0a34099837e 0x23e41848a2503ba 0x51e11282e50d3a 0x51c2bf80991165) (w 0x45c403837300ae 0x89400f814b02a2 0x2fc34a87d28133 0x96c147828d0df6)) (q (w 0x20c16b82250d6e 0xcec24288590916 0x5262bf82250d6e 0xbdc0a38ac11bc1) (w 0x5220a3c6b70d3a 0x5260a384850726 0x62412d81690be9 0x34741c580890056))) (q (q (w 0x2002015c84f0016 0x4cc09c800b025a 0x4e42bf82250056 0xabc1c9402b8266) (w 0x145c12d842f0c5a 0xc1c185867f03ba 0x53402b802b06e6 0x89400f8149022e)) (q (w 0x5262f28e008057 0x2640d481ab0055 0xec45288951d7a 0x18c427402b80ea) (w 0x2a5424281170f12 0x226c2578ebd19fa 0x1a943518629144a 0x1d401586870d16)))) (q (q (q (w 0xec11286b7003e 0x2240df82ac8057 0x1d63ad838280c7 0x2661d783dd0705) (w 0xae01d863f0055 0x33ac139868b07e1 0x6a41a1814b022e 0x2a940a6419987da)) (q (w 0xffc12f8057028e 0x89435b81990e4a 0xef40c641478686 0x223c1c38898831b) (w 0x63412a8225028e 0xae01d802b0c7e 0x17fa01dc0130bf1 0x1b2c35787230b5e))) (q (q (w 0x4e40388054828f 0xb9c18340558c7e 0xae015886e831b 0xeac317869d1a01) (w 0x2514478842f0cba 0x66635b85150a32 0xc2a139c0fd14c5 0x193a146c37b0752)) (q (w 0x2a6a147c6a50b0a 0x14c465c42ad8a62 0xe2e2bb82ad05af 0x24021d4c02b01c2) (w 0x111c28343bd8b0a 0x1a5434b83f1944a 0x56c51244058c7e 0x141c6e18e7909a2)))))) (q (q (q (q (q (w 0x29ec235841908c6 0x1a941de863f080a 0x296c190415b8b0a 0x52462e82bb0eae) (w 0x18f40968e0100fe 0x165c1d4858502b6 0x38428585890b2a 0x1a9401580e90dfe)) (q (w 0x1aec55a8e1680ff 0x1aec58886950d32 0x56e07082ac8293 0x3804217865d128d) (w 0x1a5c63742ad9a12 0x13443c742bb8aee 0x120c2838dc30c7e 0x1a942c286f314f6))) (q (q (w 0x8940a482ad0643 0x1fc01580e10d6e 0xab6212846880ff 0x232401583e302b5) (w 0x7c459815b80fe 0xe1c31e83208753 0x164435b82250292 0x35d41e8828e8643)) (q (w 0x20fa1c3c5910292 0x1a5c24d85070266 0xe1c117822b051e 0xa3e2c286a50b22) (w 0xac03f835101c2 0x1fe00f88b30752 0x38429880551081 0x1fc37f872f0dfe)))) (q (q (q (w 0x248c4dd40558056 0x1834019822f150e 0x384420438789a2 0x11a424783868753) (w 0x2bb420c84e10752 0x3a407085310a02 0x1bfc397857f01c6 0x15403f83510056)) (q (w 0x159a02ac01f1166 0x1f9c4068d270c3e 0x1bdc15d8d8a80ff 0x111c31342bb83ae) (w 0x2644384865d089a 0x1bdc34b86bb0a0e 0x1adc1cf85850fda 0x56c2c886a501c2))) (q (q (w 0x7c459802b00aa 0xd0c0c08db682b7 0x249c0054387844a 0x2644014844d088e) (w 0x1bec34a86970a0e 0x9cc0c585651aba 0xe7c35b86a5037a 0xe7c2c283870b0a)) (q (w 0xac070801f115a 0xef602a815b0e52 0x2dbc1dd83f51bcd 0x8941a181491aea) (w 0xf8e2c2839f0b22 0x2a1c28384fb1321 0x251442c84d10932 0x164438085150a32))))) (q (q (q (q (w 0x17321fac5850d4a 0x50c73c87ff00fe 0xf8c44183f50236 0x384306801f0dae) (w 0x16441ec80e301d2 0x7c1de88b3073e 0x15602a815b0056 0x1d8a03fc351051d)) (q (w 0x13645db415b8236 0x1c0428a89450932 0xaea147c5910a32 0xaee2c2839f0e52) (w 0xaea02ac0551129 0x138451e42bb81c2 0x17221dec5850d9a 0xeb45a043e3878a))) (q (q (w 0x1dd21fac3eb07ce 0x338434e869f07e2 0xe2a1f8c2250c7e 0x38446f88c906b2) (w 0x1da21acc02b00aa 0x15fc0a381bf0d46 0xd6445b88ad0e46 0xac02a80e1003e)) (q (w 0x15602a88de828f 0x370c26882691449 0x4e400584210a0e 0x1a9431f83f10266) (w 0x1b22134c0e10b0a 0xd6634f81bb1566 0xe2e117883f0a0d 0x26844bf83310d3e)))) (q (q (q (w 0xfc61ea85850d4a 0x1c04283835910b1 0x4e4441800b0842 0xd441f881170266) (w 0x161435280e104d2 0x154015814718ce 0x51e20c850680ab 0x15600f80551165)) (q (w 0xa601480250171 0x9a62ca84d90a29 0xd6623481bf0f21 0x140c61e84e10832) (w 0x1a9401580e10a62 0x15443288690aee 0xc8403f43f1803e 0x7c432802b01c2))) (q (q (w 0x17041ec872f00aa 0x1fe02a887307e2 0x2dbc34b838b0291 0xe1c13985651aba) (w 0x3842c281bd073e 0x15443286a50056 0x21cc1f88591003e 0xae02a807f10c6)) (q (w 0x21ba03fc1bb0d91 0x2a84289405580aa 0x2e20a4c8f10e1e 0x12a423443218136) (w 0xd3c6a9438788f6 0xe2e53a8b08869f 0x38458643f183ca 0x1a9410d883d080b)))))))) (q (q (q (q (q (q (w 0x20f4539830a888f 0x1e7c3fb444d83ca 0x12661a2876688f7 0x13ee18582e91795) (w 0x1a942b784e109fd 0x1a4434f83328a2f 0x1016202883a8a83 0x31fa2b7c4111131)) (q (w 0x11a22e4c6a50b0a 0x103441d45e58d9a 0x182472885068beb 0x187e29885c28bff) (w 0x29ea313c53516e1 0x75c07845e58bca 0x2344078c21b01c2 0x1a5c29884fe8c7b))) (q (q (w 0x22541cc89791b26 0x1a9444185e50c7a 0x187a2f2c7770aee 0x1114317461f8aee) (w 0x1752116c66d045a 0x19c438e44458986 0x2d0458f873e8c7b 0x19fc17382e90032)) (q (w 0x794584883d0616 0x19fc712464f8c72 0x55c2718c328cdb 0x19141c546c98a06) (w 0x1a9437b890306e6 0x1b221c5c6cb03ca 0x2434364c5351bfa 0xc046c246d39bfa)))) (q (q (q (w 0xc061f583830ede 0x1d5e42f81050da5 0x1044430896b0da5 0x161436947638d4a) (w 0x6bc4358767820a 0x1b223b4c6a50352 0x21da3b7c1b9020a 0xe7c4504775873e)) (q (w 0x1ddc1b983f10ef3 0xf2e3ba83cb0c8a 0x22541b984470ef1 0xf2c37986971106) (w 0xf2e1d287770d4a 0x23fc0a1801905e1 0x2c24185867f05d2 0xf2a00cc83d03ca))) (q (q (w 0x101410d42f18b0a 0xfc62b783cb8d4a 0x191446883cb1129 0x1bdc3bb86970df2) (w 0xbc444184110d4a 0x193c44a42f18b0a 0xfac441840591a2 0xbc41b984478822)) (q (w 0x193e35287568adf 0x234444a838b11bd 0x1d5e08285068717 0x193c20887770715) (w 0xbc42b781a9035e 0x1d9c42f438b8b0a 0x111c0d781a90d4a 0x193e20888948adf))))) (q (q (q (q (w 0x7c3b180190ed1 0x660d781a90b22 0x1ddc1b9856f088e 0xe2e178838b0b0a) (w 0x237a223c6a51ad1 0x23522b7c6a51ad2 0x191434b86cb07e2 0x161435286f90dee)) (q (w 0x193a1f8c8830eee 0x1a5c3bb88d10796 0x154c37c86f70c8a 0x164444186a50b96) (w 0xf7400c43cb87e2 0x1a9437b86bb0e1a 0xfc41e585850b22 0x1ddc178838b1106))) (q (q (w 0x84640282108033 0x842178c39f1151 0x240c32887c70d96 0xa1416e421185e2) (w 0x642c2821085bb 0x2292108c8df088e 0x107c3ab42f1873e 0x172c2a986f70d2e)) (q (w 0x6f43d6438b8d4a 0xeec6ac80e10e8e 0x1be437b86530d2e 0x164435285cb0aa6) (w 0x220c2c8838b10de 0x84600c821105e2 0x21642c283e306ad 0x1a9424c886f035a)))) (q (q (q (w 0x8b4234438b8352 0xbc41c58018845b 0x1512108c8a50422 0x17ac38842f18cde) (w 0xe2e00c88df0d96 0x11bc7488d7117e5 0xb1416483e70b9a 0x220c1b9859107d6)) (q (w 0x2e4033800a8797 0x5e42df84a700e6 0x122c4d0819d02d6 0xd5c05081290f76) (w 0x21bc42c8585074e 0xf2c0d481af0362 0x64285838b0dfe 0x14d464340198422))) (q (q (w 0xe9e094876e8717 0xf2e2c885cb0aa6 0x45c20883510ed9 0x1bdc1e5886f051e) (w 0x172c23785cd0aa6 0x164444183d90d4a 0x6610880190ade 0x6a40d7876710dd)) (q (w 0x6610886a50032 0x2322108c585074d 0x2dd456740198032 0x444007428f8376) (w 0x32bc6c2400f8b0a 0x2c2427d883c874f 0x19c0aa43cb83ca 0x16146ae8b6e80cf)))))) (q (q (q (w 0x846352821087bb 0x30221f1c05f1cf1 0x39e40a5814f00b6 0x104602f8a6087e3) (w 0x1efa223c4311239 0xd7400c44998222 0x6b45db44fb8b82 0x15165b485cb0b8e)) (q (w 0x12622b7cd710b99 0x111a24cc5850d4a 0x126401588d71b92 0x15bc0d481ad10b2) (w 0x3612223c86f0eee 0x235c0f28ca308ea 0x216424c802b112a 0x220c23781a9035a))) (q (q (w 0x281a2f5c21110de 0x361430b868103de 0x225446b81e50bc6 0x27cc1528b630056) (w 0x136436189b912ca 0x21bc22385eb0a8a 0x220c108801f0dae 0x13ec2e080190e4a)) (w 0x1f8c46888a50eee 0xae2e080190dae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,6980034645),(4,8523422683936004055175),(7,9408979013656217297056),(10,14497022105),(12,9445872499604613038167),(14,8412530502476195242009),(15,16979255381),(16,846777897163235461),(20,7674732831760427630725),(21,76472970765281992972623936),(23,109407246131222),(29,3837377684772436910085),(30,722987208043732520057752944644),(31,68726724984883),(34,563007134804353069),(37,7969961814927749488775),(38,869287647083937940),(40,9076694401757962453124),(42,1139537711398584407),(49,8301732974134400450693),(51,55616491349509745386070151),(52,95119098388615),(57,936832844864536709),(58,122105234316143551899140102),(63,1139531663681945745),(67,1013411081966788743),(69,68725181653069),(75,61662338081325388810788996),(76,314467297753792344709077827590),(78,1318976),(82,1144040764491153513),(85,113260906021007),(86,141304358510688),(87,468430992672219143),(88,69827377356839),(89,307042075775556673538286297134),(90,1148522370530853014),(96,140752589430953),(98,906210496653136089734894305340),(99,572025876515348512),(100,30226281806164425760096260),(101,999894786331902102),(110,5071206585475893846513996392792251),(111,9113637413006729183379),(120,42540427879315699914462457170292547625),(121,37782953708079925550268453),(124,125908376821907),(132,8301994206005149507717),(142,76775866388575340004229286),(146,65289927187903518518485139),(150,8560329707623531487365),(162,3689691127350883926025),(163,9003002017000365596820),(164,609136323133165828765366542398),(173,391835709717291015),(177,1148541615004565708),(192,66498041368794952853807252),(198,32989308690452),(199,1004423673317326988),(201,7969930302377627345032),(202,563003285842878496),(204,69822255232231323395088406),(205,8191286718314249896081),(217,1044949476047913029),(218,1135033011521355909),(219,123708011520150),(234,1139548160047939758),(237,1139534413736378513),(243,1148544910921973926),(252,15100878872),(261,68010194880076613185478804),(264,16980287641),(265,1144041311294529686),(268,9335097462317819273385),(269,633901772789241148365995319316),(271,1040435979876712617),(272,9335151507164830122189),(278,74357461319995124302078087),(282,9335079445719279796372),(283,1040432680334966916),(285,8301967182756507205777),(292,127005741097110),(293,7674633752568625463432),(294,1031430429688012936),(295,106115020169364),(296,8302007723402040770693),(297,4021678471983831351342),(298,139103321989289),(304,29139474219027),(305,105015508541605),(307,1112492474403037332),(308,69825095983126),(313,990909028627644563),(320,572024227247915055),(326,292763115857379348),(327,114361021644945),(328,8818579617206003564698),(331,8707709976289488437393),(337,1148519071593341078),(339,959364587232329875),(342,1031444175731146949),(347,127008694296791),(349,9335151503315465412629),(358,140199880671404),(363,1031448024491663508),(364,58337681405931763935740049),(365,7121289990348245041297),(366,864795044183654568),(368,105564995911824),(369,1031423831812808851),(373,1819515276648505402),(374,98966247743509),(376,1153061707239252143),(383,77078356151937575425900704),(384,1382786415427115132286943000059930974710136838),(394,846777897163456660),(399,127006948868228),(400,7674566190327542120583),(404,1148541612991119529),(408,104465954029718),(412,382835107532316694),(422,123707206213785),(423,7121204408760111628423),(425,125906699329705),(427,1153060608197492910),(428,1013430877068918988),(429,76473819401111317475827862),(430,141304223744064),(431,828761848916770969),(432,29319956398883712532529156),(433,761192459464155270),(435,9298023808193998979227),(438,9076897086833086128283),(439,468430992873758767),(449,30527775292244086690578438),(450,557139514502138156813596590216),(451,131406270963909),(453,1031441426750316692),(454,423386199231766535),(455,12685058222),(457,16980091054),(461,6494042131851214160008),(467,76473782422032231711940644),(468,1139534415078146069),(473,8560118008751278293127),(474,73751411801025943365296276),(477,12953575596),(478,139103120875733),(483,1148557006153908384),(485,257522056647699677509469937670),(486,17114325164),(487,1148539963320828054),(494,76473782489599975722582164),(496,1148555360443424943),(497,15089828488003660734473),(498,27204041026120535947534340),(502,1153060605781156000),(504,556722557203076941065802195634180407369732),(505,77077581330118790996132006),(506,14905541204448148529184),(510,563000534983155748),(511,9482734445509794406566),(514,68915412937749304132902953),(517,828750302635278469),(519,855771900466610271),(520,238713322386694149),(534,129757741392005),(541,486445391383175204),(546,9445746397716005191887),(550,544758907138607916221928480809),(551,139102718173331),(558,3136216737647807332357),(559,486444288650321940),(561,224306412503116),(567,53332622811168),(572,314473646016437503046470606892),(573,4095636594410358423596),(578,127005539819670),(580,101553347880813606199631905),(581,1564844),(588,76472970765289144563531921),(589,1130504671607119966),(591,88859885128368867581952006),(592,69825297129531),(593,38387453479846891496267846),(607,127008962683044),(611,77379554490089513927573649),(618,382845004546236437),(622,572024229395554336),(628,1148538315932745878),(630,118210252128422),(638,1031445275444158597),(640,990910679573102740),(644,9261364524272049627284),(651,1139531116745236676),(654,999917878962077846),(657,123709488226454),(668,125906229338245),(671,1139544860438995108),(672,116011228922022),(673,52232909922324),(674,307038449662293218941051961369),(676,932333093527847048),(679,1139534415213011077),(690,626467483794053319779574677664),(691,12839492372788973043793),(695,4685909895568966672416),(697,571992889958408224),(701,4095650118955552137298),(704,1071952929924366481),(717,1044961022799421573),(718,4021840617514677665836),(725,140202833862860),(728,1148531716178313370),(737,1153045214430691535),(740,1153060609606721729),(745,1035953268822188056),(750,9445746397715736682656),(752,1783457341564592145),(754,633901773084934050683180032168),(758,31435797989182994966487072),(759,722987208486467894123423760388),(762,7268503610982702424105),(767,332154806985943009991273135773549839351976),(770,1062977070777794724),(773,30225285519868054475153412),(777,454899300049461268),(778,38385793133245025526792196),(783,1153060607929000143),(784,247613700556247612757293187076),(785,1040432680335081608),(787,1139527817807634585),(790,1071984270166769830),(794,127005942448278),(798,77380661330763832964399278),(805,247613700556279139054196506630),(817,30225949706237499448532996),(822,2048728887662524715710651734220806),(866,69825297096763),(867,1153045214564942032),(868,73752592523239503688810644),(873,9003002016997009727636),(874,8117526762517664243845),(876,9445602263833815384224),(877,436900846203306001),(878,105015844151468),(883,292756517445337105),(885,139100570427526),(887,62568921720526574835605640),(892,1153060608667254972),(894,382838957635182617),(896,436871705521209361),(910,1153061708313116862),(911,125355601207437),(921,213856219611140),(922,999903581619536019),(923,216055242866692),(924,218254266122244),(925,9445602263833815408807),(926,213858904293420),(927,222652312633348),(928,3318039),(929,224851335888900),(930,7748447747163028619411),(931,436871705521192977),(932,1148555359436914863),(933,103907405889556),(934,3318025),(935,88859885128367218314510359),(936,1076464776895651990),(937,7231862348606625349765),(938,16980279383),(940,563009333223759925),(941,1819489987679658030),(942,3874271165776117669908),(943,9445872500154771898528),(944,67623992074276),(946,1148538865353081036),(949,1153060608666992819),(952,9371594577066536214561),(953,3318043),(955,15302197353),(957,70124818818631641123307656),(959,3219749),(960,3252517),(961,1026913084218613784),(963,73753182891143743202107565),(966,3252519),(968,1013430876934627488),(969,3350823),(970,216057927548972),(971,9408965503957450621081),(972,217707194990636),(973,139103590523025),(974,222105241501740),(975,224854020571180),(976,270245118056177705),(978,1148555359906676908),(979,382828510462550021),(980,77380587534781986662424744),(981,70126220933327874010955926),(983,138001461330070),(984,213861052039244),(985,216060075294796),(986,4612176961917619044372),(987,68723436593188),(988,124807321944214),(989,999893686014886033),(990,999919526551486614),(992,15436906601),(993,3187007),(996,126459139391593),(998,1035951070872674400),(999,1035920283473354776),(1002,3252549),(1003,11275149415),(1004,3318085),(1006,1013431976714739728),(1008,3252551),(1009,9482184953573193474112),(1010,3318087),(1012,222657145061452),(1013,27204004159657838140555282),(1015,83568588398613),(1016,224307217989731),(1017,138000253370518),(1020,1567320846489067599),(1021,14429642884),(1022,3318097),(1024,76473561128677689955680389),(1025,7121289988698641997972),(1026,17114587340),(1027,4705937501953285857870488042414100),(1029,3318109),(1031,999917878962077828),(1034,1031430429688086681),(1037,105015239254048),(1038,1107991623957389462),(1040,1040435979876663446),(1041,569517707998579925212902785177),(1043,54429382639636),(1047,3984965149811403989012),(1050,84122774061188),(1053,3984965149812410720297),(1056,1139534415078260870),(1057,18135842856281024290144260),(1058,18135842856281025699545094),(1138,101167217877125),(1139,1107989974287294614),(1140,846777897163497605),(1141,69827377741886),(1142,51682885672982),(1143,68726255427661),(1145,8523332619641111781512),(1146,77077323026176458423279776),(1148,1071984270166614182),(1149,123710025089228),(1151,51682885394454),(1154,50583374045204),(1155,69827377725500),(1156,846776246486589580),(1157,84122774159492),(1158,10268893316),(1159,9002984002601855647877),(1161,9445872512251077689564),(1166,495453140528439366),(1168,572010484829167686),(1170,9408979022453115945148),(1171,9076843046387410583687),(1173,7932847631706153353351),(1174,140200081932438),(1175,140200082030742),(1177,977386682524008512),(1178,9003074083391570215081),(1181,9076843046387410722982),(1182,968378385838784662),(1184,1040450275608510614),(1185,69827377872990),(1188,9003024536647971258573),(1191,69827377872958),(1194,122060287959175),(1195,1148541614467235975),(1199,828746454143238280),(1200,106115355779241),(1201,990910679573176468),(1202,69826371084375),(1206,3320765255823988736044),(1209,125908847091925),(1210,118210855846020),(1212,9445872513898734166197),(1214,9076901584935490994326),(1215,1148522370933604502),(1217,604183654732200676539210301577),(1218,47834460618772),(1220,1044962122311188646),(1223,972861642084778119),(1227,105015844151461),(1228,118761685926023),(1229,999920626063032462),(1231,115458788458643),(1232,14295416979),(1233,12013584516),(1234,139100570427540),(1235,855785096015585430),(1236,139102516584617),(1237,9297843613625530097688),(1238,14429986997),(1240,468430992873914404),(1243,1013428677844189334),(1244,69825498669118),(1247,46733808001044),(1248,9445746396066468855963),(1249,1040432680804884615),(1250,1153060609606820021),(1253,572008835561537558),(1254,968375086901149846),(1255,9445872482560236716185),(1256,118761551667348),(1257,631424986976067851716553605270),(1258,84122639843460),(1259,10268876934),(1260,628941247698974383220416757902),(1261,1044961022799683748),(1262,201766424133708),(1263,4095636601008770613294),(1264,743151116342337574),(1267,2140029502323630850052),(1268,76171071437359852419358856),(1269,139100905971886),(1270,5172623582532897792158853896093766),(1271,3689754181594427990020),(1272,554002134774620196),(1273,572010484829143110),(1274,16980336855),(1279,468429892288651341),(1280,9076897063741395484820),(1281,9224471042172615540923),(1282,139100570427539),(1283,3837377660034230853670),(1284,12013912236),(1285,139100570427525),(1286,69827377856604),(1287,140204578291884),(1288,562985691106377760),(1290,140750441873584),(1291,414377898519330836),(1296,141295700901952),(1297,563017029805252677),(1299,1098981675520925860),(1301,990895284665188492),(1304,4612100396326712680473),(1305,563000535318700052),(1306,563009333223923732),(1307,3099287204209620992004),(1308,106115557138606),(1309,563003285440069692),(1310,1126021967399051474),(1311,140202498285778),(1312,9002839869819446468756),(1313,382835108740366361),(1314,9076667380160198443158),(1316,108307600261140),(1317,69825297104947),(1320,13826097307),(1323,75318694191126),(1327,140204511707358),(1328,238708374114467845),(1330,68725651243059),(1331,9224480056518695886995),(1332,1745043),(1334,9076811516241478590614),(1335,292766963879641105),(1336,1013430876867526816),(1340,1153027619828441104),(1341,77380587633871626778149068),(1344,8117414164280642797713),(1346,9445602264933326913686),(1347,3763487110841554223108),(1348,118761685827731),(1349,1148555359034204353),(1350,12953559214),(1351,9445881521099733999806),(1352,495453140528439334),(1353,563003286044188704),(1355,38387490413869084560539692),(1356,1071984270167023791),(1358,9445746396616225038496),(1359,9445872500154570481824),(1361,105011884302430),(1364,7969822190145161576581),(1366,563003284902903825),(1367,1031425481885761669),(1368,1071953480082833553),(1371,121504558719036),(1372,9335178535359395406012),(1373,1126004373065261234),(1374,1148524020201046182),(1375,9076843046387409870919),(1377,122604070346814),(1378,1022418282630906004),(1380,9408852906269715513494),(1381,15301681193),(1384,8449437547608159715461),(1385,1108016912322150575),(1387,1040435979876737174),(1389,79169199677481),(1390,999900284091367574),(1391,9445602261634188050582),(1394,56631627399206),(1396,6494006103054195196039),(1398,9335065929974743187604),(1400,959367887847833774),(1402,17114243225),(1403,77380587570812985120686244),(1404,140750441873553),(1406,117108257235078),(1407,2109620692289712716710386317246500),(1411,65289927250955563173068932),(1412,454896551270432809),(1415,9002857885867424759941),(1418,4612172464368527310884),(1419,1139515171947372722),(1421,130307430383781),(1422,382843355748802580),(1423,3837314625581896466439),(1426,752158315597078564),(1427,4575067281746565644332),(1428,106115355779217),(1429,68725584339004),(1431,12147925126),(1434,9261373529272213880982),(1435,387322213545590788),(1437,572024229395554366),(1438,7933045805483725848723),(1439,14429888659),(1440,1819489987478298665),(1441,108312969494662),(1445,14967038156),(1446,572010485097603104),(1448,140204712845505),(1450,722988418703555085364703068164),(1451,571992890025566240),(1453,995413179688255574),(1454,139102651064468),(1456,4575283472122610548785),(1457,14295769269),(1459,1026918033095172228),(1460,4575211414528975290444),(1462,567488191557648428),(1463,1139548160517644476),(1465,67405289081771745413832844),(1466,936845490254913669),(1472,134702322122836),(1473,869298094323663008),(1474,10805051408),(1475,1108007568553975958),(1476,135254830145749),(1477,17114521813),(1478,563003285440167968),(1482,76170591646364754410602656),(1483,923334691372802181),(1485,968380035508904086),(1487,314465183056012789434441646124),(1488,16980353230),(1490,972895730905170070),(1491,68725651243067),(1492,9408965508355497582782),(1493,69827176046639),(1494,69825296998447),(1495,122060287959187),(1499,405368501919383568),(1501,1098981675319459988),(1502,127008492937429),(1503,3837377657284981891077),(1505,2361444477154332344336),(1506,3984965149810598518789),(1507,1824027674583752780),(1508,98967322140813),(1512,1783495277937418316),(1513,140202162454706),(1516,119861197504711),(1519,56631627014151),(1520,6789203551128319410278),(1521,3837386691975785865248),(1523,633901773896676362166603358240),(1526,4949472500775113761823840770670740),(1527,127008023158934),(1528,1459212464192790532),(1531,1135029716073300092),(1532,486445941273698372),(1533,68725651284027),(1534,604186074244249544311061151885),(1535,139101174407332),(1537,562985690770808864),(1538,1040453574210543766),(1539,468429892825489444),(1540,2515249074903823188992562502352900),(1542,1044953874766020741),(1543,70126110225840185393381574),(1546,140202162454709),(1547,123616465476733266517180420),(1548,139654017458350),(1549,31435871794158843363450912),(1550,1468220762757849127),(1551,4021840609817492029444),(1556,563017030878896181),(1557,4021840609816753848364),(1561,84122438541444),(1563,7969822201690503454853),(1566,9335065929974743072916),(1569,9076798002144061571225),(1570,855785096015429767),(1574,9335178535360133562461),(1581,10134634628),(1582,1237124),(1583,8486470664935945076903),(1584,74357424264358696855126184),(1589,9445881505702410076332),(1590,7121298999747664085137),(1591,1031448024491663570),(1592,557139516457641665558668968084),(1593,9445872506202488479932),(1594,563000535318634528),(1598,120960776315013),(1600,1148545463832297679),(1601,8449455562006065258644),(1604,139104060448961),(1605,7969862735735947427976),(1606,468400752277233669),(1608,1153061708313141438),(1611,1062977070777933988),(1613,9076770979996205965462),(1614,4685909894469454929945),(1615,9002984002601856114836),(1616,436884902143926289),(1617,463926291520200745),(1618,139654017573038),(1619,1153045214564942040),(1620,139102651064525),(1622,118761685901447),(1624,15101255815),(1625,8302034753247350726816),(1629,1031445275242569881),(1630,16913375373),(1631,7969822190145161576583),(1634,9408852908469007327386),(1635,1153061706366836926),(1637,127008022667411),(1640,9335151498367663227076),(1641,1062977070777794597),(1643,9076798003793396162710),(1644,1108005919353659542),(1646,972878685320454279),(1648,140199679279254),(1650,968378385436033174),(1651,1648386740299874343),(1652,140204713033950),(1654,1031425481885646996),(1656,7969822195093433688214),(1657,3763397025106856566790),(1660,125906229469332),(1661,4612122903329531928601),(1664,1040435979876712614),(1665,47834460635158),(1667,88859885128367218314510342),(1671,15101280465),(1672,38386900045993434027507756),(1673,77380587633871626241040558),(1675,14832804046),(1679,1013431976379072665),(1681,563000534513369133),(1682,16040902799),(1684,9076667380160198467753),(1685,7859141737249454235781),(1686,1148541614467629209),(1688,101166815166614),(1691,9002961468658854166676),(1695,125908511531156),(1697,70124486754715918436475046),(1698,8560329680133324923046),(1699,631423777755100336306609701014),(1700,572025879535558743),(1701,563003285574426644),(1704,1013431976379072662),(1706,436900847075663889),(1707,3468379737510098706453),(1708,1031445275242807444),(1711,1013402835629580436),(1712,828750302635262088),(1714,6789163015433339715732),(1717,9261364524271848161428),(1718,7674633757517434462344),(1723,436884902009765913),(1724,7969862722541807911060),(1730,59380540940324),(1735,454892702778163205),(1736,3837386660635610390535),(1741,25390246427772384673071110),(1742,423386199231766547),(1743,4649011904371877331020),(1751,1031445275242807317),(1754,110016824845891428028088388),(1756,1148544911525953705),(1759,123709689569425),(1761,1022438075987951764),(1762,117107988676740),(1766,37480131907821365780660300),(1767,1697280620208058318852),(1772,1475820599486753849348),(1773,2140029502325107515398),(1775,454892702778335252),(1776,92918531563654),(1777,70124486732194071538974854),(1779,1067474069577007252),(1780,1107985025880760470),(1781,3542193746401240399948),(1782,454899300049502253),(1783,1098981675319500964),(1785,1783478785128718412),(1789,990909029164458132),(1791,8117526774614708363397),(1793,563003285440184340),(1794,7969952807728964640918),(1795,3763541157889266212870),(1796,7969822190145161576595),(1797,7969822190145161552008),(1798,382835107062530056),(1799,7969961814928219381896),(1800,972878685320454280),(1802,8302034738402198470798),(1809,123707407409288),(1810,2048684319705305776743618332385286),(1811,1107989974287294630),(1812,468429893160902701),(1813,1842007985816510510),(1814,1108020211259736230),(1815,122060287959238),(1816,123709555400851),(1819,69521425837986203972141206),(1820,436884902143983641),(1822,68726725238869),(1825,4612122914324849532953),(1826,69827377856572),(1828,2576175538225075449395465706487852),(1830,572010485164728400),(1834,572024229798355023),(1836,38387896066580726705127440),(1845,288265014660677676),(1849,139103590605013),(1852,1842020078028251140),(1853,68726724976693),(1855,1107989974085869718),(1856,108307734503444),(1860,8302034753247149424800),(1862,9445746397716004733073),(1863,123709958054101),(1864,1819524072808636460),(1867,1013428677709955220),(1868,554003234286264358),(1873,468430992672546863),(1874,631425591586592153364990525630),(1876,7932928706946014584982),(1877,391835709247488007),(1881,9408875429213171417238),(1886,17114833121),(1890,1148541614803132566),(1891,1842007436194955310),(1893,88859885123832280323784710),(1896,572025878461669447),(1897,572025877991931983),(1899,77380587521267341637304480),(1905,15101305038),(1906,631424986976103888759909777558),(1907,77078245480481431733141654),(1912,16980025497),(1915,7305658333200229924999),(1916,1319609671501783044),(1924,292763115857453076),(1927,1837538475210555468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755311 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22520f7c0e1105d 0xfc4231444795ea 0x173c38084c087e3 0x118c1f887f51cf2) (w 0x12242e343f18f62 0x2d845e244898b96 0xfc402f8bbf02a2 0x11b42fd43f18c72)) (q (w 0x235a236c5cf08e2 0xf2c02a8373074e 0x18e400f82fb03ca 0x77456d8b24874f) (w 0xbbc5dd81bb016a 0x225408883a5001e 0x45c02083d5074e 0x151426c85130a2a))) (q (q (w 0x1a9400f86d710de 0x1b2c44182110c72 0x6401583d90e5e 0x126402a400f8b82) (w 0x247442c88d70376 0x173424884950976 0x21ba1d3c86f035e 0xe9c007846f035e)) (q (w 0x84444186390056 0x21bc0d783f0801f 0xac44182110dae 0x3e007858b0b1e) (w 0x7740f2853f1129 0x301c23643a78d4a 0x3c43781af074e 0xac44186390422)))) (q (q (q (w 0xae2c8856e801f 0x1992007c00f11a1 0x1b221d3c709054a 0x1cda1f8c105039e) (w 0xb9c1d887c50822 0x225446b86110d02 0x4640de8b630aca 0x1a941cf83f110de)) (q (w 0xfc60208117054a 0x14d4236c1050a01 0x144c1f885148933 0x136436189b912ca) (w 0x1bfc2b7872f1b9a 0x172c2e6855306ba 0x3c441801f0dae 0x1b5c3f185c10032))) (q (q (w 0x11ba1aec5c10032 0x6436b835d0fc6 0x1314234435d8b82 0x161423643f18996) (w 0x11b6007841f0a6a 0x145423481170ddd 0x134427083c505a6 0x1614352850700fe)) (q (w 0x5a45948ae8878b 0x6744ec8ef702ee 0x26c1e283c10272 0x9cc3cd800b00d6) (w 0x16141cf88590daa 0x28844378591035a 0x1c940d4850b0dae 0x3c20f85c10032))))) (q (q (q (q (w 0x7521e2c35d08da 0x11a43658ce90cde 0x1cbc2c28805077a 0x218c0d6884d0f36) (w 0x170400c846d078a 0x1c021aec35d001e 0xf162318bb71cf2 0x2164268879b0ec9)) (q (w 0x123c24884bb0a26 0xdcc56d83ea8923 0x19442468b6f011e 0x7541f08469055a) (w 0x12446e6853b0d66 0x1b5c441872f0d96 0x3c2e08019003e 0x172c2a9846f07b2))) (q (q (w 0x12462e684b906ba 0xf141648c8d0e8d 0x2da43fa85cf0982 0xf840ea43c58f62) (w 0xf1423584690d66 0x21bc3658585077a 0x170400f86d70e5e 0x162c2c7858907b2)) (q (w 0x6423684911106 0xf161ae800f0b82 0x11a2248c41f1bf5 0x1fc34884e107c2) (w 0x1e6c36585851ab2 0x8a409c892c8983 0x3f4005835103aa 0x1b2c260810f0222)))) (q (q (q (w 0x11b442385850e5e 0xf6400785c10032 0xd741e281b1035e 0x13061a08a00878b) (w 0xc3e350830f1ab1 0xc3c27dc4e108d1 0x8843008c810dda 0x179c35784bf00aa)) (q (w 0x1cbc46b841f0d96 0x64352846d0fae 0xd741ec800f0b82 0x33c2007c3c50c62) (w 0x661a381290a6a 0x14d4042864108b5 0x1a6c110430f883e 0x3c0dc801886bb))) (q (q (w 0x3a407187428033 0x68c0bb807e878b 0x21ba03fcd6d0172 0x107c22a446d8032) (w 0x143430c453b8c82 0x3a46ec453f8cf6 0x14540a5814f09b6 0x30222a2c5190866)) (q (w 0x14540a584d901d2 0x12ec01c846f0b96 0x17342a2814f0a32 0x15160388de08977) (w 0x19ec26c8be31b99 0x29840f6803a8acb 0x20b45f88db48077 0x178c01d87430fb6)))))) (q (q (q (q (q (w 0x26842a2853a8adf 0x45c25c842f11a2 0x12ec08d81190ade 0x1734237800f0466) (w 0x144c36b801f08da 0x11bc00f86d70aca 0x235c44a85cb0b9a 0x1d3a25dc01900aa)) (q (w 0x144473c8011104e 0x2da2288c14b02a2 0x144229dc58b0b1e 0x38c60b45118f26) (w 0x2342288c51101d2 0x11a433781d517f2 0x11cc23b8a5f077a 0x1b5c2a9853b08d6))) (q (q (w 0x1b2c25d8589003e 0x14fc673861c8a77 0x20c4288867b0a1a 0x1fa286c7b308c6) (w 0x161404181bb1a4a 0x12f442c83d514be 0x14ec2e784b90a1a 0x6402a800f0466)) (q (w 0x162c2c785910b12 0x237c365846d0976 0x235c44a84bb0b22 0x3c4d4801900aa) (w 0x1fe32089da8033 0xe7c1a182db10b1 0x3c45282db8352 0x11b400c81ad035e)))) (q (q (q (w 0x107c18f84568033 0x4b429a808501f2 0x259430789f2825b 0x18cc450431f89b2) (w 0xd74313446d9146 0x145c22b84a508d2 0x1a9429a8085061e 0x18c43e0886f083e)) (q (w 0x172c2378b68861f 0x1bec070874a86bb 0x12ee34a86a51b86 0x5bc6ac44bd8b0a) (w 0x100452283710d22 0x1fc138824505ea 0x1ee44d3833106b6 0xe7c2c283bb0686))) (q (q (w 0x52c0d682da848b 0x91408b818101c2 0xd0c3298585073e 0x6431887c1061e) (w 0x77425e4181801e 0x225435286010c0a 0x18c43e0841f0432 0x60600780190302)) (q (w 0x1fc2c2810f1b85 0x643e0841f03fe 0x36bc1844245801e 0x2d216dc2e50d3e) (w 0x1acc1e68a6718b6 0xcea1adc6a50d96 0xdc6348869717ce 0x201c1b987f30ded))))) (q (q (q (q (w 0x1a941b88d5901c2 0x316a1b8c2db035e 0x52c0708d5909c6 0x1cbc1b884bd822e) (w 0x77412382db06b6 0x161412285c100fe 0x22540c088a5035e 0xc3c318841f0432)) (q (w 0x643e08653001e 0xcec40d825a848f 0x2c08b80570446 0x38407e814b02a2) (w 0x1a3c34e85fd1b86 0xd5c10e837081fb 0x194c2e082a30e5e 0x3f403f81dd048e))) (q (q (w 0x22940d782450b0a 0x107c10c88950302 0x643e08631061e 0x161412284bd001e) (w 0x1f040c088a5035e 0x1fe00c800f061e 0x180430281dd0975 0x86444a858500fe)) (q (w 0x3c35287c1083e 0x27aa03fc0190c62 0xcfc6f782590556 0xcfc1778d0104c6) (w 0x18c4352821100aa 0x3c03f82250032 0x4b40fe8054801f 0x1e1c2ff4019897e)))) (q (q (q (w 0x3f6088823480ff 0x2322096c0270411 0x138451f4181801e 0x866082886a8413) (w 0x145c11acd0f08b5 0x328c121840d00ae 0x1792122c53103ca 0x91e0c088a50c3e)) (q (w 0x60412387291149 0x101423a80b2848f 0x328c122843b0582 0x220c36b82fb03ca) (w 0x91c3eb81810c86 0x3f444a40b391a2 0xcea059c1810166 0xf4411480fd8272))) (q (q (w 0x138c27e81d50016 0x31bc34886970d3e 0x6042bb85310166 0xba439b40b391ae) (w 0x1c1410b86810f16 0x1d7c76b42179d46 0x1ca429881cb0b86 0x91645281810aee)) (q (w 0x3e007821110d1 0x15dc35281bf05fd 0x3c0fc80b2848f 0x10cc33c8e24801f) (w 0xeb4548891d0e12 0x2f7c33641f9875e 0x98e30b85190a26 0x85c6ed80e90c25))))))) (q (q (q (q (q (q (w 0x2a4448e853f0866 0xebc1d685e30e0e 0x2f7c08c89e6842f 0x292c4e586611bda) (w 0x363a155c70f0942 0xaae52582ab01d2 0x23fc26d8ded0c29 0x11d418042db8a2a)) (q (w 0x7ac0a185f91b0a 0x1a04748875b00ea 0xb6c08c850f0e7e 0x1c0c131861d0866) (w 0xebc1d685e303f2 0xec074809883d7 0x373a04cc1eb0002 0x7ae548891d0866))) (q (q (w 0x7e608d84330a31 0x532131c4db1b39 0x10cc57280370752 0x7aa16dc0330236) (w 0x38c0748ab10cba 0xe4c1c1821d05a2 0x237a168c23306e6 0x262123c181048e)) (q (w 0x216204cc5e3042e 0xdcc16883e70356 0x136c08c80ce842f 0xbf40b2873f019f) (w 0x17dc3b9837503da 0x38432280750706 0x178c10b83dd16de 0x21642c0839280eb)))) (q (q (q (w 0x53c07081ab07ba 0x19741078037029a 0x46c21981eb15ca 0x8cc03a80050002) (w 0xfa40d587dc800b 0x594067407586de 0x1dcc39f830305fa 0xf9c1ba875b15fe)) (q (w 0x21640d5803b07d2 0x4e43d7848b00d2 0x2004139800b0446 0x15dc2f186a5042e) (w 0x1d416d81bf000a 0x165c2c481810aee 0x8cc04c82ab0b2a 0x26a444a40058dae))) (q (q (w 0x91c05988d1000a 0x1600787c1048a 0x145c34d822106b1 0x14c420f864118de) (w 0x140c085770d4a 0x152002c8d70166 0xc72007c0050422 0x27aa01dc6fb1636)) (q (w 0x106401d8841045a 0x1a5c34f869b09c2 0x1a945768c3d0d22 0x3f201dc5310aee) (w 0x44401d4069845e 0xee0c0800f000a 0x89419f86b71c4d 0x81c215860880eb))))) (q (q (q (q (w 0x343c22184508133 0x82c28b80ff0016 0x81c0c085770a62 0x180400c8653001e) (w 0x179c25f841f0c76 0x1635280050076 0x1894007c4af0ce1 0x1a5c3d78525056a)) (q (w 0x66359871b0e3a 0xee2d3852b0a35 0x2ce35c8a8b0d2e 0x1b92067c11315a1) (w 0x6c453740fd8aba 0x59609e852281ff 0x329a0c0c6451851 0xef445941eb8ad6))) (q (q (w 0x8461a189a68417 0x85e09483d10f79 0x15440d086891a25 0x4a410b816b0d9a) (w 0x28f210bc56b038a 0xe4c37b822d8d12 0xd40a842458d9a 0x9162b58244848f)) (q (w 0x8741598e1506a1 0x9ce1e8833b066a 0x8b62b586cd0459 0xaae33f82e90c95) (w 0x17a40a6830700b2 0xdcc746885114f6 0x7c43380ed0dee 0x271400f888d037e)))) (q (q (q (w 0x2712168c117027a 0x1a7c51e42db8d9a 0x8b416882db04e6 0x15ac1058217048a) (w 0x28f210bc4670d9a 0x15ac36682170d22 0x223210bc7290b3e 0x38b2116c88b003e)) (q (w 0xa2432c42458d06 0x21ea139c345139e 0x219c1f680ed08be 0x8b4322801f1176) (w 0x1bdc351827312f2 0x1b342e4856b073e 0x119c10b8c8903ae 0x7bc43c42898e52))) (q (q (w 0x1541f681870f92 0x82c45588af0a9a 0x8b435182730512 0x75c2e486f70c8a) (w 0x25e410b839f1912 0x1ca423386cd0ad6 0x82e00288b283df 0x1cec199868d1571)) (q (w 0x80c1dd840305be 0x2ffc17783990e52 0xcf43d4833d03b6 0x76e39486d71702) (w 0x26645ec8a890015 0x137c293854f1952 0x1a9415d421783de 0x21ec45d86390436)))))) (q (q (q (q (q (w 0x1ca42bb8217111a 0x18e439480f0842f 0x21e4445857f115e 0x3c610581db042e) (w 0x1be457b839d0259 0x132420d8651091a 0x1694222412d8e52 0x14ac394812d08d2)) (q (w 0x76c45581ef0afe 0x187a096c0f10416 0x1a5c03f42178e52 0x19443798c730d2a) (w 0x15dc10b82ad08d2 0x76c07886a3025a 0x1fe12a81ef0e52 0x1fe03f801f117d))) (q (q (w 0x25545d78c0d0015 0x169429584c30872 0x14ac2d285dc81e3 0x75c54f8469025b) (w 0x1fc29581ef0e52 0x146c34d862e80ff 0x1a0c48941db8d6a 0xee358803a83df)) (q (w 0x1bca10bc68d1669 0x7be10b81ef12fa 0x1e62104c5710411 0x1cba10dcc7517f6) (w 0x8b637c86fb0d96 0x1e8212ac3c11279 0x155c23142738702 0x13742c88c9d08de)))) (q (q (q (w 0x1e543e283b70d7a 0x1872144c1af0f3e 0x2f7c0a780370072 0x139c17b8b3c855b) (w 0xb4620d87768577 0x181216dc0071139 0xc1c0ee86790302 0x22b20c0c37d0616)) (q (w 0x37aa16fc01f000a 0x15f465942fd88ee 0xc0624b896c85ff 0x1ac425884b71a8d) (w 0x135c2794303834a 0xd5e2ba8a9c861f 0x18621acc373156d 0x1c621adc61b183a))) (q (q (w 0x157451a436f8e62 0xe662d38a6c86e3 0x33821d4c5690bb1 0x16541c643b7827a) (w 0x38c2b1873f09b2 0xe3640580e901da 0xcea1dec0370299 0xf7635c813d0782)) (q (w 0x133c0e4857f14e1 0x100e2678a7087db 0x1cfa202c13d0f75 0x2fba20dc0e501d6) (w 0x2340c14433827a 0x11162998e968877 0xd8a0f5c72303d5 0x38c39b436380da))))) (q (q (q (q (w 0x178c7518c1a88b7 0x12c6035832088bf 0xed225bca651611 0x29121dac3191a8a) (w 0x9e41f544bb9412 0xbd410f44bd84fe 0x87e1a182250ef6 0x55a16bc57905ad)) (q (w 0xd9c0c544bf921a 0x167c66b4367830a 0x111608284448987 0xc2a26dc5791d11) (w 0x173a27ec27704ea 0x55a045c55d0116 0x64c039450d8202 0x1482039c07b098a))) (q (q (w 0x32a45c385b317b2 0x144a0c9c13d09be 0x13fa287c943157e 0x1ae429244ff8b06) (w 0x112c2804511827a 0x145e35c8c428a2b 0x146609e81bd0341 0x266a148c2910e41)) (q (w 0xcac29244ab8956 0x14ac4db432b8d3e 0x14ee03d8c328a4f 0x152229fcb2916e9) (w 0x20822a6c0770112 0x24c24642d985b2 0xe9c386454f883a 0x10160dd8404874f)))) (q (q (q (w 0x1ae417b8137066d 0x2d2c20c84fe8acb 0x1104290851d0d06 0x4ee09d84df0a52) (w 0x2d2a27fc10f1b89 0x258c5a545218b06 0x152c06f45218a42 0x203c3fd8bd90a3e)) (q (w 0x137c09d84210016 0x10843fd40df8a42 0x37c28186830a3e 0x147a06fc52109be) (w 0x37c2828683027a 0x1fea06fc52109be 0x1a0c28f8501084e 0x137c06f8c9f0a42))) (q (q (w 0xec206fc0df0b06 0xa94362896d06fe 0x1f2c35e870d1286 0x83c57245058fd2) (w 0x37c09d84fe8a43 0x4ee04d80ba81bf 0xb4c5948a8d1455 0x37e29480de85a7)) (q (w 0x2fba2a5c2b90ce5 0x116a2b5c4210ff6 0xa1436e445b81d2 0x132c258428586ca) (w 0xcec055819c8adf 0x12322b8c2f502d2 0x4c20a458197fa 0x13d433f8308882b)))))))) (q (q (q (q (q (q (q (w 0x1adc22189268b0b 0xf342a586288b17 0x1adc06e83190646 0xc9c3a2458f85de) (w 0xcea2e1c2ef0632 0x1adc1158a990572 0x12bc1b2858e8573 0x179c35b89890676)) (q (w 0x1a5c13686ab05de 0x36c06a84e709c6 0xd9419183188b1f 0x120c32d432385de) (w 0xc441b2c6070c06 0x179c06e8ad70722 0x138c34b826d0d56 0x18a206dc0db09ce))) (q (q (w 0x35406d83230b1e 0x36e35585e70d6e 0x36c3508a0f0239 0x1aac35b85e705de) (w 0xd9206ec26d04de 0x170c0688ad70626 0x1b3c1b4836b01ba 0x9b406d86a106da)) (q (w 0x1aac17785e70d6e 0xa4c07d831c81b7 0x8ac13882030c06 0x36c35582ef0bce) (w 0x1a8438a854a81bb 0xbbc06880d50676 0x18a44c484af0d56 0x35635b85e701ba)))) (q (q (q (w 0x80c30182930639 0x4cc15c40dd8d56 0x36c06a80dd04e2 0x162a06ac2ef0bce) (w 0x166c06a800b0bce 0x10a430440d58bce 0x35206dc6ab040e 0x1adc03440d58c76)) (q (w 0x37617a899680d3 0x25b208ec5351c09 0xf9c374829d08e2 0x8ae63a8bfb07d6) (w 0x16fa129c35504a5 0x2772136c46508ce 0x241c37180c508ee 0x1af4372853d0d7a))) (q (q (w 0x3164a788eb093a 0xe62033c12700cd 0xd0c69441278d62 0x1c9c2d3863c84df) (w 0x1ae413783c31b72 0x23ac152894284df 0xc4e16980be8573 0x3a3a191c7d711ad)) (q (w 0x16840f543558b52 0x8461df821083d7 0x8ea110c6a30441 0x70c1a7423b8392) (w 0x2663558098869f 0x9521b2c5311291 0x7242014255827a 0xc0e2de83028393))))) (q (q (q (q (w 0x1eea1b4c3c10a31 0x129c255436b8376 0x74e0e982d286db 0xab2130c0e304c1) (w 0x25846a142ad8c66 0x89403a83b90776 0xb4017845685a7 0x45c0af80070c62)) (q (w 0x242c29b81d902ba 0x76429b815d1c16 0x2c0908e0882bf 0x14dc0af807b00de) (w 0x2612090c34503b2 0x3841948c190366 0x2c03880070c62 0x99c343862a82bf))) (q (q (w 0xb3c1c4815f076a 0x89c4e1877b0c5a 0x1c412687c10886 0xd2400386310016) (w 0x6ce16987c082bf 0x89e00386310692 0x3ee0af80fb049d 0x3ec03e824d044d)) (q (w 0x3441ff8de281f7 0x89435b82130182 0xca431887c10012 0x39e4017845482bf) (w 0x105c4f487db0992 0x7c006807d085a 0x17a420680070c62 0x5340a28d02805f)))) (q (q (q (w 0x261426984f308e6 0x45406881b6828b 0x134c2798473005e 0x13ac0af80e1130a) (w 0x21bc003812101f6 0x27ba017c3430242 0x5144768003092e 0x45c0db40d19a06)) (q (w 0x125c2a189ee822b 0x340c0a288ed0006 0x13d42798473022a 0xbb443785e909a6) (w 0x61a08ac12101f6 0x34040eb80c107de 0x89400580d701b2 0x4543e08009046e))) (q (q (w 0xbb427985530686 0x1c09080fb005e 0x7dc1dd400989a6 0x6d43e08623043e) (w 0x7c1a1800900fa 0x2601780070c62 0x237c0b3840f0a1d 0x341e08ec50016)) (q (w 0x45c08d81190192 0x154c239855901a2 0x3b44c281d709e6 0x35435b858b112a) (w 0x237443785e90bce 0x48400487770646 0x1c31884d3003e 0xbe74081808013)))))) (q (q (q (q (q (w 0x306003863101da 0x304064c0d51129 0x1ddc191801f11ba 0x1dda060c007114a) (w 0x35e00383230192 0xbe0038631005d 0x1d641fe864519a5 0x3661be840d09de)) (q (w 0x2f241b3828b0315 0x32f46f3836681f7 0x46622584be822b 0x175c3968c8102c5) (w 0xb4421181190bbe 0x154c07d81150c0a 0xbc07080d909e2 0x14dc06b82fb03a2))) (q (q (w 0x179c45280c110de 0x134c3bb832311ba 0x7c00480070c62 0x237206bcd5f0183) (w 0x229444a87c1005e 0x2c20684570886 0x38407a8101130a 0x1c318834d01ae)) (q (w 0x21429b801f0012 0x2372017c1c50182 0x46c06840d7803e 0x261423985f10556) (w 0x28c4595830b060e 0x2294437837d01da 0x2401780d7000e 0x1f0408b824881a3)))) (q (q (q (w 0x53401c8e0681f7 0x261427984730ab2 0x1f0430680d709a6 0x3ec68188ed092e) (w 0xbc43780d1112a 0x1cb208ac0070182 0x15647468d9f0dfe 0x103427885530233)) (q (w 0x216404184cf11e6 0x4862c485c111de 0x13c42a985610231 0x20c26788f3081a) (w 0x6a40d5812110aa 0x3945438039029e 0x162424b811501d6 0x3ec68188ed085e))) (q (q (w 0x21bc3e088950c1a 0x134c00385c1114a 0x30401780d7003e 0x2cba004c0d10012) (w 0xcfc67c838f0766 0x18c444a81fd06a6 0x2406880c1000e 0x15b42d186c68013)) (q (w 0x20e2bd8942805f 0x20e42318595074d 0x14f437240c19e1e 0xeec19940d18d7e) (w 0x2444e40e5867a 0x18ec49d40fb9136 0x15ba08ac6b50bce 0x3ac0a64119811e))))) (q (q (q (q (w 0x14458405f80be 0x16a4090c8bd003e 0x11a42528e2e828b 0x15fc0df89f50bae) (w 0x167c234415f8242 0x57e090815f0b4a 0x57c0a281bf05fd 0x5142958120828b)) (q (w 0x57e24b8ed0828b 0x58e24a84931285 0xea20c0c5911525 0x1ec28641878b46) (w 0x11442408c0e80f7 0x84e2bc8c7c836b 0x87e0b5856d0aa1 0x89e270856918dd))) (q (q (w 0x16ec095852f1809 0x1b440b58290846f 0xa2e1b98c6c849f 0xa4636885b50e35) (w 0xbbc08380f700a1 0xb463448d368557 0x4be097852f197d 0x542169c2ef1399)) (q (w 0x300a194c14b07c6 0x70c08e4349858a 0x391208ec129068a 0xae21a6c6491c52) (w 0x1ac45c443678b22 0xe4611482708713 0x4e4245833b0ae2 0xea65698c608733)))) (q (q (q (w 0x14141d9c4bd1c89 0x172c23782890aae 0x31c1b384dd11d6 0x94c3724289835e) (w 0xcd2129c6bd141a 0x280a1dac5891546 0x621dcc271141e 0x18943904019827a)) (q (w 0x59c15d43bf8a4a 0xf8e0df84da8577 0x2c1f7c5310425 0x173a1ffc1390266) (w 0x1acc4f6422b8456 0x171c23886e08807 0x10e4137440f8abe 0x2ce54580b30d32))) (q (q (w 0x31b2137c5af07c5 0x22521f1c18302d2 0x11cc51144239472 0x35606a8aca8853) (w 0x10b634486910981 0x112e54681d30735 0x2a17cc2f91575 0x1774234445580ee)) (q (w 0x43c48744678b56 0x12ae1c08a96892b 0x2a25fc0ed1a95 0x168c10f44c19962) (w 0x136e0028754843f 0x1762277c379174d 0x2445944f18af2 0x14362a984b68a0b))))))) (q (q (q (q (q (q (w 0x1402287c475183d 0x14062a986df0bea 0x55a28cc48f08d1 0x7ba03dc07b1866) (w 0x119a0f7c47d08fe 0x14f646480ad06ae 0x2a2a1c57512c5 0x49661b8125025e)) (q (w 0x14f44e085691989 0x20d229ec5c1015a 0x200c0fd804d069e 0xd3e0708d4a809b) (w 0x1d4a2a5c11910b1 0x345c63e455180ee 0x208a2b4c00b0ab3 0x2c17b8ccb09ce))) (q (q (w 0x14bc0978ea91552 0x6cc3bb412f8262 0x35e20d9c33d0c62 0x15b629a8cdd15fa) (w 0x2374464834f1ac9 0x22fc2b688b309b6 0xd3e09481c3025e 0x8bc20589a30669)) (q (w 0x1c1a783230d6e 0x22fc198856d1166 0xf040e1812f0252 0x1adc1918006869f) (w 0xf0412a8335117e 0x136c6a588dc84ab 0xc1c14588588adf 0x23241e080ed0e8e)))) (q (q (q (w 0x95417a82e51106 0x21bc12a82ef112a 0x1cac56f4255869e 0x2fbc5c5819318be) (w 0xf0419886b90a52 0x136c3958a848517 0x1d1c2a5800a8ae3 0x106428380e1021e)) (q (w 0x16d42de8d1708d2 0x2a3416c80aa8a97 0x2b740d28ee50cd2 0x1a7c17b854b14be) (w 0x1acc49786990d16 0x22cc14588bf0ae2 0xcc4464886f04aa 0x2741a788830782))) (q (q (w 0x14a40c9425587b2 0xa2e26d88dc8327 0xa8c16a8a8d1729 0x1caa151c211078e) (w 0xb542008409073a 0x15c445f86b90976 0x9540de82110546 0x6cc00342118782)) (q (w 0x1514695824d1166 0x1c7c1cd41b385de 0x2c3c18d8a3907f6 0x33e3568113019e) (w 0x22cc00380d50645 0x216453c8077019e 0xbbc0d988830e02 0xbb42b740cf90de))))) (q (q (q (q (w 0x2a341fd839a81ab 0x2be403b808907c6 0x118c6f986da8367 0x1643a18739049b) (w 0x6540a5814f01c6 0x6cc42c81ad155a 0x225406a88b3021e 0x3443783c1019e)) (q (w 0x2c04e84db11ba 0x4f409c8133117e 0xf641a78211022e 0x10a460f40599192) (w 0x285c27b8ddf03c6 0x19fc33b8d230dc2 0xec204ece030aba 0x1c2436282a50f86))) (q (q (w 0x105c2c98b3b0fa2 0x16e428840cf93de 0x27d43cd846917b2 0x19fc2688ddf11a2) (w 0x377c0678306829f 0x27bc3cd8518819f 0x39620d9c8d1032b 0x6cc31c8a0709fa)) (q (w 0xb9417384ed041e 0x33e4fa8859019e 0x1c3438486c505d5 0x47c2e2830b0e82) (w 0x402f87a703c6 0x1d1c45f80cf0006 0x6ca02fc5550ab6 0x19e45218ddf03c6)))) (q (q (q (w 0x156c2aa89f500be 0x237c0a784f309ea 0x216404e88dd16a2 0x21bc1ec82ed0e8e) (w 0xf041a188951106 0x16419e8345117e 0x29a42b4405f9192 0x14a426f89991936)) (q (w 0x1ae409e805f1166 0xa64546405f917e 0x11442c8bc30daa 0x1edc11f823d00c2) (w 0x1ddc19d81e5041e 0x141c6ac868b11a2 0x220c1ec8421021e 0x464528819c808b))) (q (q (w 0x1b7c41d409d8136 0x23443bb85cb0796 0x38439c8d591be6 0x1d1c0618a611b36) (w 0x6b43808061155a 0x220c019809d10b2 0x22cc26d88dd1a2e 0x1143418506819f)) (q (w 0x33c0058421021e 0x29a41a181bd0782 0x136c44a88dd1a2e 0x17c06a88b310de) (w 0x232402c8345067a 0x1dc044844a808b 0x1c0400588590daa 0x33e53481170272)))))) (q (q (q (q (q (w 0xad40d2871904d9 0x53e1fc8a8d0566 0x1d1c005809d10b1 0x2a0d9c0e1021e) (w 0x62c04980950722 0x11a40a78abb0366 0x1a5c34f84e10676 0x345c06780450d22)) (q (w 0xd0c44181bd0782 0x22cc4378a690a16 0xd1419e805f01aa 0x25a022c8c900b2) (w 0x16f43958407050e 0x119400580a7034a 0x1afc26c8546812b 0x69423185890aae))) (q (q (w 0x1c0455680a91cf2 0x24442c8271035a 0x5a404a800d0daa 0x232426d88dd02c2) (w 0x12d40ce4095891e 0x74c57440978342 0x216421e806b1dee 0x38408787470016)) (q (w 0x25c46480950316 0x155c00683e4812b 0x103c372800b0e02 0x2ec35e822910b2) (w 0x12cc25388df057a 0x2a40d285890b7a 0x5e41b98a8d07ee 0x136c46e83431106)))) (q (q (q (w 0x25c247834510de 0x30c1b040bb8782 0x2ab43a3815b0b96 0x2162061c1ad0e02) (w 0x3600680c30a7e 0x69442c85891aa9 0x3400580a70962 0x2542a9817b06da)) (q (w 0xf0404b81690176 0x29a41a18883037a 0x22cc43784db11ba 0x23241a2833d01aa) (w 0x2c2a68858801b 0x3408b81390e02 0x3544598a69008a 0x220c43781bd00be))) (q (q (w 0x16419e8343068a 0xcf444a400d9192 0x241f788b2808b 0x160432a839880b3) (w 0x343c348869f0d36 0x1aa420f8c6f08d2 0x23aa02fc579044e 0x328c1d884291a22)) (q (w 0x1e343ca8ecb0f8a 0x90c2f082c70586 0x23443bb81e50f6e 0x27442c806100be) (w 0x1e4400580330272 0x8cc1ec83c114d2 0x237c35e8579112a 0x22cc29881d70a7a))))) (q (q (q (q (w 0x17e03f88dd0012 0x1860048b631165 0x256029804908a5 0x17e02c806100bd) (w 0x25cc672852111a1 0x235c47585750756 0x16242178bd911be 0x2a2409389410986)) (q (w 0x237417b8137175e 0x18626f86b90a56 0x184005852b0425 0x14ac03f84df1332) (w 0x39ec71e84aa80c3 0x162432289431c8a 0x75c17f857d0a9e 0x23d446f84c908d6))) (q (q (w 0x132429581d70afa 0x235c4d6809d912a 0x29e459807f11ba 0x29c21f863b1819) (w 0x11a2053c52b0992 0x4f426140bb82ca 0x1ae429580a70176 0x27419e82d2814f)) (q (w 0x11442178ae5041e 0x130c23484c9083a 0x235c32180f1027a 0x14ac119807f11ba) (w 0x29c46888b30d72 0x4f4293409d80c2 0x27604e80a7887e 0x292205dc52b1c61)))) (q (q (q (w 0x339440e809505da 0x162435e870d0756 0x255434f84d111be 0x2ec005899912ae) (w 0x148c26184690992 0x184459809d0ff6 0x17c45f852b0d72 0x17e0a0807f11ba)) (q (w 0x2c17b83b5175d 0x1fec46f8b070882 0x2374059852b0d72 0x1002030c34300fe) (w 0x34c4b0850306b2 0x68204ac4e302da 0x72c04a809711f6 0x237c27183650a62))) (q (q (w 0xbdc19a897f0d06 0x237419882230016 0xf0400488b30686 0x317403f8061117e) (w 0x16445f40619106 0x220c03081b7027a 0x42441a405980be 0x22fc00488b30ada)) (q (w 0x7641a28087025e 0x17c02c886e80bf 0x3b450b400d801a 0x230c00488b680b3) (w 0x19142068cd280bf 0x124023833080c3 0x2562988542810f 0x25e45e80091161))))))))) (q (q (q (q (q (q (q (q (w 0x225204ec9ad1129 0x9f418540b396c6 0x30e1c08e450177 0x64a067c2df1171) (w 0x11d420a40d38d72 0x392206acd851362 0xdd437e40f18abe 0x15cc3ad83f48213)) (q (w 0x49e2da87bc821f 0x14020a7c6791851 0x79458a882f01c2 0x5961bf879e82c3) (w 0x11320a7c14f060d 0x7444a41698a1a 0x5b61c7818a803b 0x115c316838708b1))) (q (q (w 0x64e0958ba482f3 0x68a0d6c9f11851 0x10ea0d9c0a107ae 0x5ac3a482cd071e) (w 0x23416641b78da2 0x30320c1c1b30306 0x13c0bc41cb9a1e 0x7c44e4179808e)) (q (w 0x89c11a41d79136 0x3b8c0c541d9883e 0x2fc05080a305ba 0x6ec01680250052) (w 0xe5c44a40258112 0x16ec09a87348053 0x2252016c1bd0792 0x16f44e940bf961e)))) (q (q (q (w 0x78e2de819a826b 0x64a108c6851ad5 0x13da0c9c4390a5e 0xecc74842138be6) (w 0x8d62478434844f 0xa3a11fc1111129 0x40c44a425587e2 0x69c0b781a48207)) (q (w 0x11a45ec8ba482df 0xbcc44a426d99b2 0xa3e2ab85ca850f 0xa42088c11102d9) (w 0xd2c44a416d87aa 0x30a413a87608523 0x9d61bd84bd07d6 0x225214cc3a11129))) (q (q (w 0x7d444a42018402 0xa8e18b889483eb 0x2252161c31b1129 0x239c44a42c791ca) (w 0xb7618c889485b3 0x225216fc3951129 0xc7444a410b8216 0xbae18a889485cb)) (q (w 0x2252176c9091129 0x43444a42f391d2 0x3de07b8894821b 0x2252083c1071129) (w 0x1a9c44a41138226 0xc5e3568894862b 0x225218cc6ab1129 0xcfc44a41fb83f6))))) (q (q (q (q (w 0xc761a088948637 0x2252177c2ef1129 0x7f444a430d861a 0x80e101889483fb) (w 0xd42103c2071129 0xbec106432385f6 0xc461888894841b 0x225219ec3a51129)) (q (w 0x269444a433f8746 0xd2e51388948683 0x22521a7ca011129 0xe3c44a43519416) (w 0x86010889486b3 0x22521b0ca411129 0x2cfc44a4365958a 0xe1e4c1889486db))) (q (q (w 0x22521c7cb9b1129 0x2eec44a439197fe 0xe5e5c18894872b 0x22521cccaf11129) (w 0x305444a439b97da 0xe8665d8894873b 0x22521d1cb2f1129 0x320c44a43a598e2)) (q (w 0xece55788948763 0x22521dacced1129 0x37fc44a42e385c6 0xf266f48894878f) (w 0x22521ebc5391129 0x3bc444a43e39cfe 0xfd640a889487cb 0x2252124c2491129)))) (q (q (q (w 0xd4c44a42cd859a 0x99e133889486a7 0x22521afc35f1129 0x1bac44a43f7940a) (w 0x1d603a889487f3 0x15204cc0991129 0x200c44a405585f6 0x36e06d889485f7)) (q (w 0x2252072c0e51129 0xb4444a42d385a6 0xaae155889485a3 0x2252026c04d1129) (w 0x10b444a4125824a 0x6de0db889487f7 0x22520c1c1831129 0x26fc6c741118222))) (q (q (w 0x19fc52144078826 0x4e009801109ea 0x1026077845d0615 0xb32209c58308d1) (w 0x2e220ac3591502 0x121c304442980ee 0x109434f830d0a0e 0x5961bb8164861b)) (q (w 0x19a40ed832d0e41 0x1ad428d86970a3a 0x6cc1ac41db887e 0xc7416c41838306) (w 0x109663e8dc48367 0x22b2216c00d1149 0x32400e443981a6 0x145c09883fa8877)))))) (q (q (q (q (q (w 0x1a0c34982c28883 0x11361be8b5a8897 0x30a422cc4770c99 0x25b222ec37d0dca) (w 0x16c121446b89ba 0xb7434f838a88eb 0xa44243c10b0d52 0x123e44e8029113a)) (q (w 0x28cc1be80d91475 0xa1c15340d98aba 0xa9e085800b121a 0x70445c80ff10a1) (w 0x123c0858159038a 0xa9a0e2c48706e6 0x3fc42881c100ce 0x24340e285331172))) (q (q (w 0xdcc247810b040e 0xb441c54067890e 0x196a033c10b00ce 0xf1c14981c18de2) (w 0xc34168842b0132 0xc640fe83650586 0x714486895e838b 0x21ec1d882e306c6)) (q (w 0xb72033c10b00ce 0x24340aa41c5850e 0xa9e005806f0527 0x1edc73d81e508b1) (w 0x4141c542d184ca 0x182414a803085c7 0xff446e4205840a 0x1432d860903ba)))) (q (q (q (w 0x227214ac8bf0d52 0x15e4465430d889a 0x111444f436386fa 0xc3400289f306c6) (w 0x134446f8553052a 0x1e942488465085e 0x2c354869b040a 0x12bc21e84ad15fa)) (q (w 0x3e429d841f08a6 0xa5629a869709be 0x2bf414a83451915 0x14ec29a8453087a) (w 0xb9214ac41f01f2 0xa5410380990382 0x2bf40058491040a 0x1a7c3548465087a))) (q (q (w 0x14ec29a84530d36 0x1384209841f01f2 0x11a204cc41f0932 0xdf421641c1894a) (w 0x10b214ac1dd07fa 0x216c46585cf0362 0x81432d8609052a 0x13e42a984b90a76)) (q (w 0x107c34d84c51a1e 0x138423e84690d52 0x2a102c09901f2 0x14d427c8205131e) (w 0x107c24c80f90a76 0x115c23f81c0840b 0x107c3548641126a 0x14ec270869b0a6a))))) (q (q (q (q (w 0x22fa07cc09901f2 0x137c10281c1800a 0x39343b888a8840b 0x12e41fa88c90b9e) (w 0xc7403342958aa6 0x32844284067852a 0x1cc400280cf10f6 0xfd4398429587b2)) (q (w 0xeac14a848f000a 0x129c03387170e42 0x11f423484a9098a 0x343c07c82050742) (w 0x1a7c27084df0132 0x19e17186910d2e 0x30a04cc577019d 0x1fec1c740f981c2))) (q (q (w 0xca40ad83c4840b 0xb8e398871c852b 0x51c4978323047d 0x160c34286970d32) (w 0xc360788c9c828f 0x302113c22707cd 0x80417240c19d8e 0xd8e10182e48653)) (q (w 0x9e41b2c0c708d5 0xa041f5855f0aae 0xdf44838c29035e 0x163414742798d7a) (w 0x10e0218dda8717 0x9b6297812b04d9 0xe3e044810d0315 0xe8607687b500b1)))) (q (q (q (w 0xa6e5d5829b1d31 0x1ae427381370a49 0x6d632181b48763 0x101a1e3cd0f14e1) (w 0x16b426340ef81de 0xff6328846887eb 0x101e208873f021d 0x232446e81af1421)) (q (w 0x128a209c8a510de 0x58e0b1865f0b2e 0x4fc11483d119c9 0xd4e1a98882883f) (w 0x10ae45b801f1185 0x101a01dc43f0075 0xc032443d9b22 0x1cc41784065823e))) (q (q (w 0x2eac5ab42f1882a 0x1fa4231822702ca 0x1af40d88aad0716 0x120c23f8452844f) (w 0x7f60fe8882888b 0xa1e07b82870585 0xf220e2c0f70389 0x70c153444d8262)) (q (w 0x2d9c1cb42a78522 0x70c15381c50632 0x136026829105f6 0x70c02680211ac1) (w 0x1a010c0290522 0x40c01040298c6e 0x13603688828043 0x6b2036c25d1105))))))) (q (q (q (q (q (q (w 0xb143cf41ad83ca 0x38ac1f383eb075a 0x127423d41c38ae6 0xccc10e8358838b) (w 0x21b212ec31b05de 0xc5c1c34291888e 0xaa400380b710ca 0xb342e980a1043a)) (q (w 0x2c16383b30112 0x219c09c81330746 0xbbc1ce892f0666 0x100a153c3d50d66) (w 0x4f42dd8511085e 0x21ac00385e310ce 0x1a2418b831910ca 0x26c11842a987aa))) (q (q (w 0x16ec20281a504d6 0xad41b742fb87aa 0x51e2c181470222 0x219c0038865000a) (w 0x78c234808f05f6 0x1acc177833b024e 0x2da15ac7cf07aa 0x2de050808900ee)) (q (w 0x63e2de8d17031d 0x109c03b83110ea5 0x22468b84690316 0xb9401180b886df) (w 0xbc4398817d198e 0x63c0c1819106de 0x22443280050412 0x219c1d1800b000e)))) (q (q (q (w 0xad409e81390266 0xa9c18d87cf0552 0xa44223884707aa 0x6a417785c10362) (w 0x1dc031417d87b2 0x21920c1c1830323 0x4f443383ff0012 0xcea148c17d10d2)) (q (w 0xf5414883e31c6e 0x1acc0d482ef0b5e 0x5f6223817d10d2 0x24ba148c2ef1d65) (w 0xa4617782910636 0x23c00381471159 0x11a445c80cf0f9a 0x49c0f183e305f6))) (q (q (w 0xa4442983d519c2 0x1acc0d483d905de 0x5f40d781ab0282 0x2dc15782e2828f) (w 0xd6419440b787aa 0x63c05b8291859a 0x1f3400388ad062e 0x22408682ef019e)) (q (w 0x2de09e88b918ba 0x2dc18d825d05e5 0x1acc4298c5d07aa 0x974179800a816f) (w 0x63e1ea86b30636 0x11a477184c90bb5 0xa9c3378290854f 0x16bc5478c910d0a))))) (q (q (q (q (w 0x18c1704291821a 0xb341cd80a9057a 0xb941008023040e 0x64417042a7821a) (w 0xd6405482bd0b62 0x2a63428713054e 0x15e42e883190369 0x244100818b072a)) (q (w 0xb341ac84a9095e 0x43405483e10e42 0x16bc127829107b2 0x1dc42c40a98352) (w 0x62c188841d0062 0x2a42348ee30126 0x4340c782ef064e 0x4e4099800b049e))) (q (q (w 0x51c05b85af0d66 0x6a40be81ab035e 0x2162049c3d507b2 0x1a140d1838700c6) (w 0x31841d98a5f0566 0x43404983330752 0x4e4099818f0016 0x1acc17785af07aa)) (q (w 0x6ac0d78147016e 0x18e1ec81a902fa 0x219c00483ef10c9 0x44410887488127) (w 0x36fc01288b30af2 0x216400481b70112 0xbbc03483a30b5e 0x961ec83d500ea)))) (q (q (q (w 0x6ac012818310a1 0x4cc00583a30126 0x16bc1ea8069027a 0x18c0d482ef0252) (w 0x1d60d788c8804b 0x96223886f004a 0xb9477186850269 0x2c04882010316)) (q (w 0x32c1ac83a302ce 0x1a424285af0342 0x6a435982ef07aa 0x3a92048c063004a) (w 0x1c17288670d0a 0x160c00588650402 0x105423482ed1742 0x6c442381e3011a))) (q (q (w 0xf6443483a30f06 0xd6416681a9024e 0x80424085508127 0xbb4005810d071e) (w 0x214c0f1808d08d2 0xd6404981ab035e 0x1a42428127059a 0x6a4177809107aa)) (q (w 0x18c01282490192 0x244274025888e 0x1a0c1b0406390a2 0x21c024848b066e) (w 0xf241af406985de 0x41c0aa80230896 0x246094831d0352 0xfec034899f0015)))))) (q (q (q (q (q (w 0x6a418e810302aa 0x3112034c0910252 0x112c1e88b430272 0x8fc1cc8a690a0e) (w 0x1a4434182ef0af2 0x224011824a8123 0x6ac005884f1b7e 0x1a40d4886f0012)) (q (w 0x18a044c1330272 0x6ac0118027070a 0x4cc04488670016 0x8e03481a90272) (w 0x18dc47583df0479 0xcc44418589041e 0x9e0d489a715ba 0x122c0138ab70045))) (q (q (w 0x23741b9835903ba 0xd04133844b06c2 0x1a3410f868305de 0x17c35b80970d22) (w 0x8e35c80250122 0x11a40bb84cd0641 0xcbc024823b033a 0x26c348868d043e)) (q (w 0x23426784b0804f 0x18c01383310916 0x31741d1886f0356 0x1ae40488023021a) (w 0x22fa011c0690352 0x12645980278012 0xb741e8825d0749 0x15e418b823f0732)))) (q (q (q (w 0x12601182ef0092 0x122c16380511aa1 0x4f42d4836d05b2 0x8e17780230092) (w 0x1a4011807510dd 0x126034886e8047 0x136c45f81c910b1 0x17e2bf80490356)) (q (w 0x67a031c08d0961 0x1152034c1a3064a 0x59c0bd80b90962 0x16b405183f500d2) (w 0x10a40054069899e 0xe8c0c28167032e 0x11a42ed808f0232 0x133c01780691dc6))) (q (q (w 0x17c011872d0352 0x6ac42c83d9004a 0x1240d788c90092 0x96068828e8047) (w 0xbe26e838b173d 0xcaa024c6b302d9 0x6ec08c405f8d26 0x1d625f80d680d3)) (q (w 0xd5a044c18101ad 0x16dc0ed40918a62 0x25e17780e48127 0x492051c31d0555) (w 0xa7c14d40a98a5e 0x2e61be814e816f 0xefa065c1c70625 0x1af414040e58d5e))))) (q (q (q (q (w 0x4462188162821b 0xab2009c0eb0025 0x5840b440eb8bc6 0x49616a88828233) (w 0x220a09ac1f71105 0xb3c441414783ea 0x5863208882829f 0x220a0b1c63f1105)) (q (w 0x214441416d8686 0x1e603c8882810b 0x220a038c0711105 0xd1c441417783f6) (w 0x5f618d888282f7 0x220a0c0c21d1105 0x7fc4414183844a 0x1f603e8882830b))) (q (q (w 0x220a0c5c2231105 0x95c441418f84b2 0x65e12f88828323 0x8c20cec25b1105) (w 0x8cc191419f8466 0x68e0c1862a8343 0x68a0dac18b0015 0x60454641a38d6e)) (q (w 0x4f41e083310802 0x19fc58f41b782da 0x39aa0e3c3050796 0x56c20341db8186) (w 0x2d04168821a83c7 0x2114071873f0e72 0xa540ad8411105a 0x157c12641f586fa)))) (q (q (q (w 0x1d0c3d1821b0596 0x3a4071845b0e72 0x6bc1be80250706 0x8aa012ccfb053a) (w 0x172c2e7849301a2 0x534008830881a3 0x19fc310401181d2 0x13d4239841683ef)) (q (w 0x5ec042806c83f7 0x340409a83ba83ff 0x383209ac16d00da 0xb92100cbdf006e) (w 0x2ca45cb4211862e 0xf3c11780ab0016 0x6f418181a5005a 0x10fc288402d87aa))) (q (q (w 0x11a401683dd0d3e 0xda40de816b0606 0x5ae37f8bf707aa 0x86e20d830f0e7d) (w 0x8760c1816d1579 0x67a111c5a91155 0x14432409b8136 0x154090422590e2)) (q (w 0x1a740a4422b8a16 0x45c19883370756 0x52635b81830332 0x7c20ccc04d0015) (w 0xb9c3db8307002e 0x5e3bf879506f2 0x5740ac804b13a9 0x1040a6404b8262)))))))) (q (q (q (q (q (q (q (w 0xdf40b440398072 0xaec03d40418c72 0x5761e1820482b3 0x83413882f50269) (w 0x65c0368125029e 0xbaa09ac1630306 0x67a083c10702ee 0x4dc2b283350562)) (q (w 0x3740cb413785ee 0xed206ec331066e 0x18e4503416983fa 0x8361bc818c840b) (w 0x253a06ec0dd00d9 0xc02117c3af0cc2 0x1c2c48e89431d46 0x8c635e85e3152e))) (q (q (w 0x25a119c59103f1 0x25e16f84230302 0x26a051c0a30881 0x16b4234409b8142) (w 0x14c427840a1830e 0x8ee1c986fa830f 0x16ec3cb42498aa6 0x13403c800a8497)) (q (w 0x1e60a3834a809b 0x3de09180f7069d 0x93635985bb1dcd 0x5f40c5813f05a5) (w 0x5f419f8078827f 0xb6c44d4079862a 0x16ec1ea8018849f 0xdf42ae80d08033)))) (q (q (q (w 0x7c43c0882881a3 0xc0c093846883e3 0x95e0bd8e10824f 0x1641b8806109ed) (w 0x236202cc55d01da 0x5ec7074061828a 0x23c04f8468828b 0x117204fc13b017a)) (q (w 0x6e40a240bd83e2 0x24aa09dc52f010a 0x1034018800b0316 0x98426b81dd09ea) (w 0x69c59b816702e2 0x15c009803502de 0x5441268d250063 0xce41ea813d14be))) (q (q (w 0x1b2c43787ef035e 0x6202bc5bb0a16 0x15e02b81458e62 0x349419c803102a1) (w 0x1b2c1268a5f0352 0x641ea813d0e62 0x15c43180ed0b76 0x66464813b0a16)) (q (w 0x156c00d8ef90bdd 0xff2018c4f309ea 0x5cc0ea822d0cde 0x297c35189f502ea) (w 0x34940d386cb0b76 0xbfc093405794be 0x169c0df83d5027a 0x17cc33141278a56))))) (q (q (q (q (w 0xc2c58e856104fa 0xdf451880b90812 0x49c00c416781da 0x30ac05c40199166) (w 0x2f43db4127841a 0x49c0748b6d0d82 0x5c3d182cb155a 0x9d46bb83e7053a)) (q (w 0x6d200bc37d035e 0x554198840b01ea 0x2140bd83d50252 0x1c45f40bd8372) (w 0x22fc06c80d682df 0x5bc31887c11192 0x21412b416f8032 0x23720b8c53703a2))) (q (q (w 0x5c443381671d7a 0x59e00c816f0012 0x237405e805910c5 0x75c44f863108da) (w 0x640b380fb049e 0x5c07580248033 0x5e0d78a1104ea 0x341a00cc0191165)) (q (w 0x962f180eb086a 0x34b202cc1b90151 0x28e2d386b10146 0x60400582c70599) (w 0x24bc199804f0266 0x1acc177817d07aa 0xa140c840198032 0x3400c404f865a)))) (q (q (q (w 0x2a63ae80308033 0x60c0d1869d076d 0x2f600c843f02c6 0x65c14183cd07e5) (w 0x58c042817b03fe 0x3ae00c886f0306 0x232472180d7117d 0x2f645280bd01d6)) (q (w 0x72c27381790015 0xadc21f803b1592 0x640b188bf0a56 0x68a01dc0bd0012) (w 0x2a05ec21d0d3a 0x283c1388a8d05f2 0x4940a781850886 0x1abc0cb806d0c56))) (q (q (w 0x4940cb40eb8bce 0x19ac00583b900fa 0x1a7417b88f90886 0x87405e82450a82) (w 0x58c1e1816d0306 0xdc205ec03b0032 0x1f400540fb81da 0x60c0f3407180e2)) (q (w 0x2f400c82ef02fa 0x3ac09a407d9166 0x87417b816300e2 0x2f61e1816d0306) (w 0x9ac1e987510f49 0x2ea4007805e81d7 0x92a007c33112fe 0x3a02fc6cb0372)))))) (q (q (q (q (q (w 0xf5409e85bb01d6 0xf6403e805f0342 0x3e00f88bf0d96 0x22fa00fc3d90289) (w 0x1f400f88d70052 0x11245d7400f801e 0x1dc035800b0762 0x1ebc04d80aa803f)) (q (w 0x4f41268303034a 0xd140e7812e80bf 0x26e073830e80ef 0x17a007c00f0859) (w 0x169c0df805f87aa 0x39e007807d0157 0x3e0738027001d 0x1a7c49740e7846e))) (q (q (w 0x4f4357843f0a4a 0xf640d0800f0b76 0x392075c07d01ce 0xf545e9892d0d3e) (w 0x1b2c5a881a1027a 0x4f40b540e58b76 0x3c07580e5114e 0x11a2072c0e700fa)) (q (w 0x1c841ee8669005a 0x144427486970d3e 0x5141e0843f027a 0x1abc07286d70b76) (w 0x29c007402d801e 0x18ec110400f805a 0x364216402d8bce 0x23243188acb01b3)))) (q (q (q (w 0x22fc004800701ae 0xd8a007c07d001e 0x1f2072c3190532 0xb7c05f405f80be) (w 0x2fe0ae8c6b0d0a 0xa5a073c00f088d 0x3ae19e82030ca6 0x1b2c1ea813d00ad)) (q (w 0x21bc00e85bb00be 0x1f400788c90a16 0x21ba02bc0e7028a 0x3c02b843b088e) (w 0x3403e88c90a16 0x17e29680a280af 0x11a408b8a5704a1 0x25545d78ac90016))) (q (q (w 0x14ac21f82b70126 0x169c03e80230156 0x3c02b805f10de 0x2a2c02280be80bf) (w 0xbbc02f88a5015a 0x15c2d385c1001e 0x7ac54f8466808b 0x32446b40578e46)) (q (w 0x22fc00386371596 0x3e03e800f008a 0x40c1b6852f00f5 0x3c45940458372) (w 0x377c2ad8416801f 0x105c27a405f89ea 0x24e09881b280fb 0x28e2ae821306e1))))) (q (q (q (q (w 0x1b9437185611855 0x1b9413f86e08157 0xd2416081f4815b 0x39e0f281c6817f) (w 0x39ea097c389001d 0x4ba099c2650b3a 0x109428a412f8b76 0x115c228817908fa)) (q (w 0x1064294843f17de 0x53c09e84ba828b 0x16e4202415d824a 0x194432989f508d2) (w 0x1ae409b800a82cf 0x67c0298510826f 0xcd419b858907a2 0x1ae434b86990936))) (q (q (w 0x9cc5848c2a80a7 0x5be10681da82d7 0x1394261868d043d 0x23742ae88b282e3) (w 0x5d64d5886482e7 0xf1a0bcc1bd036d 0x5740bc417182e2 0x1e620aec16d0d72)) (q (w 0x11a20bcc3790702 0x61629585230986 0x28540de81250db1 0x23ac15c8e6a824b) (w 0x1a1428441918b2a 0x5b40388134832f 0x67e687826e826b 0x1af448382fd0dc5)))) (q (q (q (w 0x4940a78a8c8347 0x1340aa4125942a 0x5260bd8148809b 0x4a40dc8a690099) (w 0xcc2026c10502f6 0x155c277414f8316 0x69e0868844834b 0xc2a090c12111b1)) (q (w 0x186a0d9c6fd0c16 0xcca021c6190086 0xfc18341b58302 0x23ac0e2894e807f) (w 0xe3441541b79cd6 0x71e73d82d108ee 0x72e46d812f1179 0x73e470812f1181))) (q (q (w 0x3ca030c061118d 0x192472240f38fd6 0x2f441d341d18702 0x57445141d59066) (w 0x4bc44e41d7917a 0x4bc46641db9152 0x3cc09941e79172 0x1edc73d84ef0aae)) (q (w 0xebc71c40f385ce 0xdd40c640b7816e 0xe0405d803e8267 0xc1c33e80ae807f) (w 0x2c410240bb908a 0x52a058c6bd1756 0x159409a418d848e 0x5440c68064826b))))))) (q (q (q (q (w 0x4bc45d40658296 0x3444e41f191aa 0x1a742428ca483eb 0x262409e862d0f56) (w 0x22fc0b1843f0306 0x237a0ffc6ff11ae 0x81645f8203825e 0x33405441ff83fe)) (q (w 0x4c59b82e904c2 0x3444d40a9806a 0x16cc0a284688427 0x5420a2cbbd0b72) (w 0x6bc07683390152 0x7fc11588dc8153 0x67e104819e83ff 0x3840768b5d1161))) (q (q (w 0x15602a88be843b 0x7a0cdc5b90335 0x32c0c481d316e6 0x2e8423484cb011e) (w 0x4f41e089f50336 0x1d1c42b81bd073e 0x7fc451807f118e 0x33402f408f843a)) (q (w 0xd408f821b05d2 0x54445887410fb2 0x34c08784110296 0x8740478061035e) (w 0x152202fc50b03fe 0x7e2348b4b003e 0x12340f2840d0b09 0xb42c386571142)))) (w 0x18d41f8808d003e 0x213409e89f5170a 0x68444d80ed0e8e 0x1f801a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,16980287575),(3,6980034645),(4,15100207189),(6,193),(7,2089172),(8,238718269719232517),(9,382835107062423557),(10,14497022105),(11,2555893126203350733761984611024921),(12,140203169316904),(14,8412152194057900466201),(15,42041521135694703585851006408783634457),(16,12953264180),(17,4362502177),(18,54172004114181457149778607419490041881),(19,15101247573),(20,56630687997993),(21,572010484829118496),(23,21104030036372685446239567487525290016),(24,16617317551517594679460905620779343892),(28,39034340671495),(29,9408794346271694823464),(30,722987208043732520057752944644),(31,68723033874452),(32,65289853135170858824146985),(33,272378244514564304672924205096),(34,118207768870964),(36,17181958363),(37,7969961814928219381892),(38,14295441448),(39,57733181584610906826932264),(40,9076694401757962453124),(41,75868581651466972128337961),(42,1139537713680285749),(43,1148557008301654176),(44,118209849270324),(47,5132019147127315078695163259166745),(49,936843840987472007),(50,688374454119786140626445303824),(51,15369674905),(52,13758505095),(54,8560118003803140194344),(56,9799016488),(57,7969925792727800356997),(58,436896998315434009),(59,14429986969),(60,139099831173160),(61,7969714099905612644498),(62,97926681120450758465191940),(63,16980385985),(65,38388006931717495716503634),(66,10268778536),(67,104465953792135),(68,572010484829167648),(69,563003285440143392),(72,1153045213960839328),(73,1108003718585065524),(74,123709353992340),(75,1107991623889223720),(76,1139532216122646624),(77,50583239565331),(78,14429986868),(79,65894131807253458274287751),(80,77379554494590914934702240),(81,4612140935321770827796),(82,1144040764491153513),(83,15503990999),(84,259996727874278334870357082137),(85,309521885748574968614087933996),(86,68727664771117),(87,468430992672219143),(88,4686036000204541780009),(89,14295769140),(90,1148522370530853014),(91,38387232159455900179226649),(92,563009331411722260),(93,2109625632563709368708169052905492),(94,1148544911524929576),(95,309511306356237134212609867801),(96,2576118585728790972419823855157294),(97,572025875709927444),(98,4686036000755103023164),(99,572025876515348512),(100,15504023604),(103,139103255052384),(104,4612122914324849532960),(105,16980304085),(106,97926828775478587331739657),(107,8322211925),(108,8560320643241886785589),(109,8707894651364148551732),(110,74357498024303496445100072),(111,1761493),(114,1031422182813761588),(115,257522056758416179545309093929),(117,9335083922380335226932),(119,55531041890309),(120,314474553005990655443782287404),(121,2535541386819084692808203638317074),(123,9076897063739516411956),(124,671106171855609901),(125,4612172460519162552345),(126,563017030140862524),(127,436884902009708561),(129,10268876852),(131,6936804518167793008680),(132,382841706414252057),(133,117108257234996),(134,572025876515356719),(135,14905541204447678767136),(136,572025879065714767),(137,117107988668468),(138,127008962699430),(140,534854476883351222128501760041),(142,14295769241),(144,126458199507046),(146,140750441873448),(147,309515235771033296773925142548),(150,1153045214095073440),(151,2089175),(153,35738087759892),(154,571997214854532968455753605160),(155,8486470648990341824553),(157,14429659176),(159,118206560108584),(162,127558852731093),(163,95118829191208),(164,8523084882622097842216),(167,855785094337585192),(172,7969961801733610061972),(173,391835709717291015),(174,14429986856),(175,69827377619015),(176,15638241320),(177,15638257704),(178,1842040971433844782),(179,1139541013222318225),(180,1031425479670136872),(181,2535571094356827459098052686889001),(182,12953526312),(183,38388006747047918009958420),(184,8302025743849005252758),(185,138552692973661),(186,9298113859840010592280),(187,90718635196456),(188,1783494176009527342),(189,12416393256),(190,12415565864),(192,11745419304),(193,15503515688),(194,1108009217821343894),(195,1153045214564884640),(197,11208286248),(198,17593863929863),(199,8560118009300832780328),(200,38388006868658302826790956),(201,14430101657),(202,5132016672153672496612670026850308),(203,1130524467246309524),(204,689131016531509288),(206,8560081975006121230376),(207,17114603733),(208,864792843481686057),(209,38388006891177951573426236),(210,563003285842649141),(211,2576175524320841905651567187623942),(214,37782916828106973918961705),(217,16617074100696583481937785751116873732),(218,9076653869361316356136),(219,38388006918185253941395500),(224,16980295893),(225,15090008645184774283296),(226,4095636603756207259692),(227,21104029971998594219249193740591636501),(228,123709823836305),(229,126452293746774),(231,138546921832534),(232,572025878931218477),(234,119688342164338246664437836),(235,1035883995160117288),(236,8560320698225455177864),(237,105561572687936),(241,314463066513378650913555816466),(243,123153758814294),(245,1148557008301678808),(247,633901772642167154718786764950),(248,125352782102614),(250,14362001472),(251,30226281675577079130800132),(252,463922444504342535),(253,97926681156481205154250756),(254,125905154768936),(255,684615319926775848),(256,31133566480214698580189191),(257,1761406),(258,1032278),(259,125905155432500),(260,17114554581),(261,16979255380),(262,68723436593172),(264,7859159749997756579892),(265,14227767360),(267,1130522268155822230),(268,1026937823028871192),(269,14942277077601376845828),(271,137454054760658),(273,1013432525932642388),(274,684615318920396824),(275,4686035998007196393489),(279,572025879065534511),(280,2576175536109455283082613892792364),(281,4685936918815997894663),(282,1468287283748200454),(285,9335178535360133824686),(287,14295408692),(292,9335178535360133447773),(295,963886881375584320),(297,38388006873149258003284014),(298,119858579783825),(304,29139474259987),(305,51682885181459),(308,69825095983126),(310,135254360293529),(314,562985691106353184),(316,4686035998006323879961),(322,12819341489),(323,9002839860471919697972),(324,314474553411792001817958162457),(325,1015895),(326,292763115857379348),(329,6789122479188067025028),(337,9002857885867223318580),(353,9002839868169239298100),(355,101166680678452),(358,140199410892852),(363,125909182619796),(370,9002857882567748780084),(375,1466420),(383,1013431976446238880),(390,21104030009139818081420627422470307865),(395,16443416628),(396,16443547700),(398,12416393268),(399,4685945929314459148375),(408,104465954029718),(412,382835107532316694),(414,16980090932),(420,562985690569449504),(422,4686036001857030864941),(424,139100570034228),(425,125906698272808),(426,15101255893),(428,12685000756),(429,98531513050719486512644174),(430,37480279499791652702765088),(434,21104030036372685298665614897848877088),(435,572025878663061551),(437,122057334636689),(438,14429610036),(454,8214690355266556165292223898001429),(455,8117414157132810461236),(456,139101174267956),(457,16980091054),(460,959367887646474292),(464,4612176957519572533273),(465,10000318516),(478,175654130839355399),(482,1842001386330562566),(483,1013430877068910752),(486,17114325164),(491,125904350126132),(498,16979796020),(502,139103322169489),(503,15101239429),(504,14631444625),(507,139100570148916),(508,139100570042420),(509,950343644082241588),(515,314456416978594864540265103366),(516,46733271146501),(519,563017030140936269),(520,238713322386694149),(521,9298167925029462253616),(525,1824004580007124998),(527,118209446797447),(533,1144053407936053374),(534,64),(537,15503909077),(540,1139533865456238676),(542,21103604058719614348968641140684431378),(546,1067471872701546632),(547,17114013748),(550,1108003717578432564),(551,139102718173331),(557,1769943792292634630),(559,3837386693622905561120),(561,224306412503116),(567,53332622811168),(570,3837138962656105013255),(572,314473646016437503046470606892),(580,101553347939368098071150657),(581,1564844),(586,1098997070630109317),(591,88859885128368867581952006),(592,69825297129531),(603,4612140932571314167849),(608,123709487726724),(618,382845004546236437),(621,2072663),(622,572024229395554336),(630,118210252128422),(631,68725651234869),(637,117112150016204),(639,14295408774),(642,15101231191),(647,490947339595644932),(654,999917878962077846),(684,118761551675525),(691,12839492372788973043793),(693,127008023158981),(695,53332153114644),(697,571992889958408224),(718,4021840617514677665836),(725,140202833862860),(758,31435797989182994966487072),(759,722987208486467894123423760388),(777,454899300049461268),(873,9003002016997009727636),(883,292756517445337105),(896,436871705521209361),(921,213856219611140),(924,218254266122244),(926,213858904293420),(927,222652312633348),(928,3318039),(931,436871705521192977),(934,3318025),(949,1153060608666992819),(960,3252517),(966,3252519),(968,1013430876934627488),(970,216057927548972),(972,217707194990636),(974,222105241501740),(975,224854020571180),(979,382828510462550021),(987,68723436593188),(1002,3252549),(1004,3318085),(1008,3252551),(1010,3318087),(1016,224307217989731),(1020,1567320846489067599),(1022,3318097),(1029,3318109),(1057,18135842856281024290144260),(1141,69827377741886),(1142,51682885672982),(1143,68726255427661),(1154,50583374045204),(1155,69827377725500),(1157,84122774159492),(1158,10268893316),(1168,572010484829167686),(1170,9408979022453115945148),(1177,977386682524008512),(1185,69827377872990),(1191,69827377872958),(1194,122060287959175),(1206,3320765255823988736044),(1210,118210855846020),(1228,118761685926023),(1231,115458788458643),(1256,118761551667348),(1259,10268876934),(1263,4095636601008770613294),(1264,743151116342337574),(1274,16980336855),(1279,468429892288651341),(1283,3837377660034230853670),(1286,69827377856604),(1305,563000535318700052),(1307,3099287204209620992004),(1313,382835108740366361),(1332,1745043),(1353,563003286044188704),(1377,122604070346814),(1381,15301681193),(1389,79169199677481),(1394,56631627399206),(1398,9335065929974743187604),(1419,1139515171947372722),(1422,382843355748802580),(1426,752158315597078564),(1427,4575067281746565644332),(1435,387322213545590788),(1440,1819489987478298665),(1446,572010485097603104),(1450,722988418703555085364703068164),(1462,567488191557648428),(1466,936845490254913669),(1478,563003285440167968),(1488,16980353230),(1494,69825296998447),(1495,122060287959187),(1499,405368501919383568),(1507,1824027674583752780),(1520,6789203551128319410278),(1521,3837386691975785865248),(1556,563017030878896181),(1557,4021840609816753848364),(1574,9335178535360133562461),(1582,1237124),(1606,468400752277233669),(1611,1062977070777933988),(1616,436884902143926289),(1622,118761685901447),(1640,9335151498367663227076),(1644,1108005919353659542),(1650,968378385436033174),(1657,3763397025106856566790),(1661,4612122903329531928601),(1664,1040435979876712614),(1667,88859885128367218314510342),(1671,15101280465),(1679,1013431976379072665),(1688,101166815166614),(1695,125908511531156),(1700,572025879535558743),(1707,3468379737510098706453),(1723,436884902009765913),(1736,3837386660635610390535),(1772,1475820599486753849348),(1775,454892702778335252),(1793,563003285440184340),(1809,123707407409288),(1820,436884902143983641),(1825,4612122914324849532953),(1826,69827377856572),(1834,572024229798355023),(1849,139103590605013),(1853,68726724976693),(1864,1819524072808636460),(1877,391835709247488007),(1897,572025877991931983),(1905,15101305038),(1924,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755311 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x227a016c07f1191 0x10cc00f802d014e 0x1a942b58cd0803f 0x159a016c4df0a52) (w 0x173423785cb00fa 0x38e434086c30e0a 0x3346ef82390fe2 0xd420382e904c2)) (q (w 0x70c208814b02a2 0x6bc087880b0fb2 0x1fe07688b280c3 0x7fc00f802d00c2) (w 0xfb442c406180be 0x23e373808d9192 0x7c016806100fe 0x4bc46f81ff00be))) (q (q (w 0x154090401f91ba 0x78a00fc8dd003e 0xb62c881af04c6 0x17bc2f18be30049) (w 0x19408f805d05d2 0x1d043f287810f1a 0x6343ce87990e9a 0x4cc146814b02a2)) (q (w 0x2dc03f8025835e 0x7c21680d30a16 0x15405488b280ab 0x156216850b01a6) (w 0x334130845f0061 0x2a459b802505d2 0xce40a88013006a 0x15406988b701da)))) (q (q (q (w 0x6bc00f850b025e 0x3b40124031885a 0x70405b84db1156 0x15605488aa804b) (w 0x1644015831f06b9 0x704012805501ae 0xc400f842d035e 0x156007842a804b)) (q (w 0xc4012805d8382 0x18dc130843c804b 0x1cbc0b3876a8063 0xeac19a88d110b2) (w 0x2ec11c837307d2 0x1b9c0a58151022e 0x18dc0d783d90b82 0x1fc35c81e503be))) (q (q (w 0xf640d0803101a6 0x7c0d785730dfe 0x22fa018c025085a 0x942168031005a) (w 0x12544cc8136805b 0xc635284df0a52 0x156c2aa819503e1 0x26c4fa8ddf09ea)) (q (w 0x2cdc42e82e9019a 0x3b419c86e7031a 0x142c0978031116e 0x1740d784110c1a) (w 0xf6401281a1005a 0x290a012c01f085a 0xb607681f7007a 0x1f6410d80cd03f5))))) (q (q (q (q (w 0xb43be87850e66 0x804572402d81da 0x10d201ec0ed0072 0x1760218d070cbe) (w 0x408f80110cfa 0x1e743f287410006 0x609987950f16 0xe405783bd0c39)) (q (w 0x19f4174873f0007 0x1cf43be80010bde 0x532000c1330f3a 0x7a40018b371bb2) (w 0xc1c185867d05d2 0x4146837b0356 0x1e743f2805c8003 0x5c2001c7950f16))) (q (q (w 0x46295813d037e 0x9421c80398afe 0x16643f0881280bb 0x1b0c30c849706b6) (w 0xebc385870f0cea 0x184c001405f8cc2 0x42f1803d0007 0x17407680018212)) (q (w 0x94216850b00be 0x5840ec4061803e 0x4cc00140658a62 0x8d424f40038bc6) (w 0x27443c587df09f6 0xc070845b15da 0x2c01980651176 0x14c422783ef00e2)))) (q (q (q (w 0x82c21680cf1156 0xc105805e8007 0x17c0004003885a 0x33c001800901da) (w 0x7c012842d00c2 0x4c01a802c8003 0xe076814b02a2 0x17400181ab0119)) (q (w 0x43198025085a 0x136c45f4001803e 0xc445640018002 0x27d41e340138c1a) (w 0x4e01c8012805b 0x10b400980ed011d 0x4c10588be8027 0x68400980cf004e))) (q (q (w 0x9421683d90002 0xd5445b4001803e 0x252009c12f119a 0x343c2ea85ab02fe) (w 0x24940f5872300ae 0x1a9404c85311186 0x4c02a80cf000a 0x15fc0d4802c8027)) (q (w 0x20e43fc8666805b 0x1e7c021821b1016 0x3bc01e845f0f3a 0xc14686330bc6) (w 0xec21588cd005a 0x4c076813309d6 0x2172001c42d07b2 0x1b9c466857f0392)))))) (q (q (q (q (q (w 0x3b4001800f0856 0x10b4000801309d6 0x646e801f004a 0x14c40c380910141) (w 0x27a001c1bf0e5a 0x4e5ba800b00d6 0x227400fc16d0249 0x963958163028a)) (q (w 0x75c37f85c10dae 0x574455402d8002 0x6c28740319136 0x3ec1d084f70146) (w 0x30c01680310aba 0x940eb401b8002 0x1b5c00d80ed0062 0x6e37f80010b82))) (q (q (w 0x16440af8d570055 0x277c0d280c0804b 0x23ac207816f004a 0x6c2c883671a92) (w 0x413c80010d7a 0x4bc0a288b68037 0x45409a402b82c6 0x230a016c16d0306)) (q (w 0x72c0ed802d017a 0xac45f402d8036 0x72c01680011c86 0x3c45b402b8036) (w 0x29a4038819c805b 0x77446b81630306 0xa7415f8b6d0f6e 0x6bc67d8d7704ea)))) (q (q (q (w 0x1d4016842d06fa 0x6e000801b0056 0x3ca015c161192d 0x7c431985e317c6) (w 0x157c0ee86450056 0x13bc3db8e7b01c6 0x9e45b6802d041a 0x33ec6bb8275053a)) (q (w 0x10b41be81af1c86 0x241a015c01b0002 0x1ce423181790aae 0x103c0b780e9078a) (w 0x164413c826311d6 0x1af41198e5506ce 0xc400b842c8063 0x5e000801b0056))) (q (q (w 0x65c27d821f08d1 0x15e429880950f22 0x46c21b401b837e 0x165426c82690a26) (w 0x38400d402b88c2 0xee00488b3006b 0x1f9c406802b0ac5 0xec099803f0f3e)) (q (w 0x391423b810d0012 0xf6464837d120e 0xb4021c19f11bd 0x15e46480558012) (w 0x400b842d007a 0x16540fc8842807b 0xc2c61581ed12da 0x4441178133007e))))) (q (q (q (q (w 0xdf44838e4508ee 0x17401d88c880bb 0x10b400b803d00ae 0xbfc0c2403b8002) (w 0x1ae401ec1bf027a 0x15e45582230a56 0x17601d80ed006a 0x17e45c80df1159)) (q (w 0xec00b80ed00ba 0x17cc08681b280bb 0xfc05c8b1d0616 0x15a030c37d0812) (w 0x1bfc1ec86d70006 0x10b402e803b00c2 0x5c030805f0002 0x17401d8001085a))) (q (q (w 0xd540cf88c28007 0x28cc2a9801080bf 0x79c02f800f1186 0x10b401d805d0006) (w 0x22fa001c001002e 0x794093401186aa 0x158401f830b021a 0x5e1be80ed1466)) (q (w 0x16a401e403b80ae 0x7d401ec6b90a56 0x400180110076 0x9e406f88b88023) (w 0x5c216403b885a 0x10b200bc03b115a 0x4001801704f2 0x191c11840118022)))) (q (q (q (w 0x4643db81b70322 0x18e402080b103a2 0xdf40d3401783ca 0xd401f81268077) (w 0x241c614810d08ee 0x1af400b842d06fa 0xfc01d40178a62 0x3b4c0d140359d56)) (q (w 0x5ac0a1867f04d2 0xd41c681c7021e 0x241c614810d08ee 0x170435e821306fa) (w 0xc00880170012 0xd421640178002 0x277c3f0802a806b 0xc4012840f03aa))) (q (q (w 0x1af41b38d490b22 0x4400b80351192 0x814008c0030002 0x12dc23b80e6802f) (w 0x15400b4025835a 0x18e401240118022 0x6bc05f402586fa 0x1b5c1ec88c90826)) (q (w 0x4400b80030002 0xfc40094001885a 0x6000886e8007 0x4609e86b90309) (w 0x892009c4d30105 0x414000401781ae 0xc603380008057 0x1adc0c1812901b9))))))) (q (q (q (q (q (q (w 0x40b1808502f6 0xfe0268000806b 0x16442b784d511d9 0xac00d404d9242) (w 0xfc00c88de8057 0x1344584019806a 0x226c009824e80ab 0x3e40aa40138b22)) (q (w 0x155c0dc812908f2 0x4c1be89070abe 0xd42c88055010a 0x1af4000817b007e) (w 0x21471140138032 0x40bd80131192 0x4e45f800d0516 0x4e009813b0001))) (q (q (w 0x6609881b902b1 0x2e8437d40358002 0x216a01fc8b50726 0x173439781b103de) (w 0x13d420684530972 0x13442c4841f007e 0x111401d86890d3e 0x26644aa8069042e)) (q (w 0x275c4ba803300de 0x4c409780f50202 0x435c826d0326 0xd400980e11e12) (w 0x924453403f81be 0x134420f8e0309e6 0x85c22286890d3e 0x275c4ba806f1332)))) (q (q (q (w 0x9b409880f50202 0xd407080010d72 0xfe06f803f1136 0x232c20f85870475) (w 0x111401d86890d3e 0x25d40198999042e 0x3d408089d702a6 0x1ae41368131002a)) (q (w 0x4c0708f090002 0x5601f889f006a 0x172c1b98c4d039d 0xb240d883eb01a2) (w 0x1a4344858910ba 0x26644aa8217088a 0x22dc4ba846902a6 0x3d40808cad0096))) (q (q (w 0x4c4eb81b9020a 0x4c466c812f0a16 0x233401a86b90002 0x4bc285801503b6) (w 0x6200ac0010a5e 0x6600080150a5a 0x6407a81010981 0x200ac001002a)) (q (w 0x6a00ac01500ee 0x660a080670432 0x1562019c015117d 0x35201ac42100e6) (w 0xdc3cc8cf30faa 0x90c1bd83750542 0xb2407f8ca1140e 0x4c0f28033000e))))) (q (q (q (q (w 0x48c01a890a806f 0x41429a808102ae 0xdc42d8035839a 0x14464803111a6) (w 0xae01580010066 0x4033802510a9 0xcc1be80ff000e 0x96464802b0026)) (q (w 0x9601280350001 0x429980410031 0x66012802b0026 0x24cc0948a6900f5) (w 0x408e81b9020a 0x22cc00c8033000e 0x2b2a000c033000e 0x6600980010062))) (q (q (w 0x9646e84db0065 0x18c406c80191165 0xca012c0250002 0x6401288c90a0a) (w 0x2402688c8804b 0x9445788bb11aa 0x431c8019001e 0x2372000c013002a)) (q (w 0x70446e40139ce6 0x11c42ce40138026 0x411f82d6802b 0x96033886e8033) (w 0x63c0368285010d 0xae000818b02fa 0x40be823f02d1 0x8fc69f88be8063)))) (q (q (q (w 0x31c18640338002 0x4e405a40359a92 0xde00082ef0452 0x35dc15f825515b5) (w 0x2c103821106e6 0x237c1668049006e 0x235c01a8a690916 0x8fc17780e50192)) (q (w 0x400980230692 0x2cc36b85c10e62 0x9401880330026 0x6446440138002) (w 0x235a009c42d0026 0x4ac02240198c6e 0x402c40258002 0x219c010889c8063))) (q (q (w 0x163400a40218002 0x5626e85cb0b9e 0x22ca00fc72b003d 0x415140338026) (w 0xde00082c2806b 0xb9201dc001058d 0x411f403f8002 0x11600081128083)) (q (w 0xc62024c001062d 0x4177404b8002 0x15600081f2809b 0xd4202bc0010679) (w 0x41ac40598002 0x17e000844680bb 0xe42030c00106d9 0x459340658002)))))) (q (q (q (q (q (w 0x1a60008a3680cf 0xe6200ec0010039 0x41eb406b8002 0x1be00083e480db) (w 0xe8a038c00116a9 0x41fb40738002 0x1de00083f880eb 0x32203dc00101b5)) (q (w 0x4129407f8002 0x20e00083fa8103 0xc72043c0010139 0x4081408d8002) (w 0x246000810a811f 0x7f204ac001071d 0x40bb40998002 0x8e00080228137))) (q (q (w 0x51a04ec00102f9 0x4226409f8002 0x28e00082868143 0x5a2053c00106a5) (w 0x408340a98002 0x2c600080f6815f 0x4fa03cc00100f1 0x404b40b38002)) (q (w 0x2d600080ea812f 0x712000c0010125 0x23ac4a7837706fe 0x3c4614093818a) (w 0x2e60078872816f 0x12c03680a30015 0x1ca051c09d0132 0x1ce04e80a90166)))) (q (q (q (w 0x22401580a30171 0x2400388c90c62 0x22fc05380990026 0xae011803300e6) (w 0xeac198818100b9 0xdcc0a5811707ce 0x27405480e1014e 0x2292015c02b0046)) (q (w 0x22601580a7012e 0x1ae446e80651139 0xac04c80d70112 0x5cc482402b8066) (w 0x38400988c9117e 0xac36b809d0152 0x1cc01380730066 0x5450640278066))) (q (q (w 0xe4c32886f4802b 0x234050826d00a6 0x12c09e872f10de 0x1bfc03f86b907b2) (w 0xdaa015c8dd004e 0x1f2029c0b50b12 0x86c39f855b09ae 0x1c2032c7d90836)) (q (w 0x1e64032878100b6 0x9c2f482c51682 0x19474840718066 0x90411e805b04f6) (w 0x13b4107807107d6 0x1342f483ab075a 0x8c01987a70ae6 0x19202dc0270c6e))))) (q (q (q (q (w 0x17a45a08071042a 0x1282032c033004e 0xafc56d806500a6 0x1e9c2b9805b1c72) (w 0x18dc09e80230066 0x232446e802b004e 0x9c2015c07f11ae 0x184005841f162e)) (q (w 0xac1024053809a 0x1ec4ba402b8a16 0x14745d786510d36 0x1ae429580110a3e) (w 0xac46e85a9027a 0x1af42ae80148023 0x135c2b0807c802b 0xae20d873f0436))) (q (q (w 0x23240458bc71525 0xd2406385730f3a 0x16e01380330046 0x1b404680511a3d) (w 0xeac56186b9009a 0x12c04680010162 0x602d886f0d72 0x24a015c5e90055)) (q (w 0xac6c8847507b6 0x1e0402a87d50f3a 0x17a405587a70f32 0x15cc06383490d7a) (w 0x9c01180330002 0x80c013807f0032 0xa446d40018022 0x4c016802700fe)))) (q (q (q (w 0x445f4011801e 0xd2400a88c88003 0x35c01380230bd2 0xcc00480010066) (w 0x400980110002 0x15c24580528003 0x3400088a48023 0x4e0cc81548003)) (q (w 0x5645f80df1165 0xda00cc0af0015 0x9e02480450136 0x19a014c55b0bd9) (w 0x17400c402b84ee 0x2840478083133e 0x27435c886f0262 0x2eb401540198166))) (q (q (w 0xfa41f384a111d6 0x13409e83350756 0x2c92015c0230d72 0xeac0338ce503c2) (w 0x1341648ca101fe 0x116031800a8067 0x211c0dd80950022 0x15c31c80610066)) (q (w 0x15740ba84b910d6 0x172c2e6808d0aa6 0x4f4275802b0942 0x4600080230ae6) (w 0x15cc65083ad0065 0xfc4022402b8046 0x211c0dd809506d6 0x18e403089f50056)))))))) (q (q (q (q (q (w 0x2374037805710d6 0x409e85530aba 0x4012886a8067 0x1af40b286e4808b) (w 0x12c0158bb68097 0x11431c89ff08c6 0x16242c980330b9e 0x2d342b9813d0022)) (q (w 0x122a008c0190046 0x18419a800b0076 0x27435c804d027a 0x6600e800b8166) (w 0x232400080150022 0x23401888628023 0x4444f801910c6 0x243400940118002))) (q (q (w 0x5ec02b8075015e 0x2bc1494013811e 0x1af407e8373010a 0x23c0dc801311ba) (w 0xd92009c86702f6 0x2d3435e855d015a 0x6403788dc8033 0x4c31c85730052)) (q (w 0x22e401188bb10ce 0x31740a740138002 0x1e402c80770916 0x2eda014c09d0033) (w 0x23bc5c684dd044e 0x7401488dd0d7a 0x22e40118b4d0026 0x54008889d1176)))) (q (q (q (w 0x1bfc00f40118002 0x5604380108027 0x8445c801d0025 0x400883d9002a) (w 0x8445c801d0052 0x400883d9002a 0x237403780168023 0x1ff424440138022)) (q (w 0xd342078e9101e2 0x23ac4a183ad0cbe 0x1af42c886330bc6 0x235a00ac00111a2) (w 0x5443785910292 0x4e0088013114a 0x1ac04e81811a61 0x274026802718ba))) (q (q (w 0x27400c88dc802b 0x442c88288802f 0x5c00988a50d7a 0x4400288dc8027) (w 0x1600880d71166 0x103c1b38349005d 0x8c00bc5910d7a 0x6e436940198022)) (q (w 0x154c43180910092 0x250c47582a50102 0x4400980190b22 0x5c008401f800a) (w 0x4c00f88a5035e 0x18e41274017800a 0x5c00c80011142 0x4c008850b000a))))) (q (q (q (q (w 0x6a002c8c9001a 0xf445f400d8082 0x340024011800a 0x4400280091166) (w 0x1341e981b4800b 0x230a004c6b3013a 0x3c05280070016 0x143068015005a)) (q (w 0x134035400b8002 0x236c0078009013a 0x1446f4009800a 0x13c02384fe801b) (w 0x12404f8035006e 0x3404006800f079a 0x2c004818317c2 0x26002809d009a))) (q (q (w 0x32005c087016d 0xa844f0401180be 0x21ba009cb6d007e 0x323403440118022) (w 0x243a387010592 0xdcc1bb8012802b 0xc15f8e3907d6 0x29a410488590376)) (q (w 0xd240ad80150082 0x10b4565828b035e 0x1340068049003a 0x400280090022) (w 0xb400280431192 0x944394003800a 0x740f3400d800a 0x4600280090002)))) (q (q (w 0x32009c4eb0005 0x18e400380b70022 0x14009800311aa 0x1762006c0010012) (w 0xe4396812d1dc6 0x340df85a90a56 0x235431c8007016e 0x40048003000a)) (q (w 0x36009800f0026 0x4009800f11a9 0x1c0054001800a 0x2400180010c72) (w 0x9800d000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h56 h58 h59 h60 h64 h78 h79 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R u1 Z3 1),(R u1 Z3 1)⟩,Z926,Z1653,Z2588⟩,⟨⟨(R u100 Z185 100),Z4027,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1102 u150 150),(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u78 Z496 78),Z1296,Z2165,Z3225⟩,⟨(R u78 Z714 78),Z1518,Z2372,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u100 Z1753 100),Z2625⟩,⟨⟨(R u79 Z334 79),Z4071,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R u121 Z2945 121)⟩,⟨(R u79 Z539 79),(R u91 Z1369 91),Z2220,Z3263⟩,⟨(R u79 Z773 79),(R u78 Z1543 78),Z2411,Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3870,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1800 100),(R u100 Z2689 100)⟩,⟨⟨Z406,Z4131,Z406,Z406⟩,Z1187,(R (R Z2034 u36 36) u56 56),(R u57 Z3112 57)⟩,⟨Z565,(R u91 Z1423 91),(R u37 Z2284 37),Z3326⟩,⟨(R u79 Z808 79),(R u91 (R u79 Z1585 79) 91),Z2435,Z3604⟩⟩,⟨⟨⟨Z158,Z3923,Z158,Z158⟩,Z1041,(R u37 Z1879 37),Z2824⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,(R Z1233 u120 120),(R u121 Z2096 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z618,(R u21 Z1464 21),Z2346,Z3418⟩,⟨Z896,Z1620,Z2488,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z930 u81 81),Z1657,Z2592⟩,⟨⟨(R u78 Z284 78),Z4035,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1106 85),(R u101 Z1940 101),(R u121 Z2933 121)⟩,⟨Z500,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2169,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z721 78),Z1527,Z2382,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z979 91),Z1757,Z2642⟩,⟨⟨(R u79 Z346 79),Z4078,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u121 Z2980 121)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u91 Z1377 91),(R u100 Z2251 100),Z3306⟩,⟨Z777,Z1548,(R u79 Z2415 79),Z3551⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3900,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1018,(R u100 Z1853 100),Z2771⟩,⟨⟨(R u1 Z417 1),(R (R Z4137 u56 56) u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,(R u100 Z2048 100),(R Z3129 u53 53)⟩,⟨Z576,Z1431,(R u101 Z2304 101),Z3352⟩,⟨(R u79 Z812 79),(R u79 Z1589 79),(R (R Z2457 u44 44) u176 176),Z3610⟩⟩,⟨⟨⟨Z173,Z3931,Z173,Z173⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2849⟩,⟨Z473,(R u57 Z1245 57),(R Z2112 u97 97),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1482 85),Z2356,Z3427⟩,⟨Z900,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,Z942,Z1730,Z2606⟩,⟨⟨(R u78 Z290 78),Z4042,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1110 85),(R u37 Z1959 37),(R u121 Z2937 121)⟩,⟨(R u78 Z504 78),Z1325,Z2188,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z761 79),Z1533,Z2388,Z3505⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,(R Z985 u81 81),Z1782,Z2647⟩,⟨⟨(R Z375 u136 136),Z4117,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1166 85),(R u101 Z1997 101),(R u121 Z3037 121)⟩,⟨(R u91 Z548 91),(R u91 Z1388 91),(R u100 Z2260 100),(R (R Z3316 u120 120) u124 124)⟩,⟨Z797,(R (R Z1574 u15 15) u27 27),Z2420,Z3559⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u100 Z1865 100),Z2796⟩,⟨⟨(R u65 Z434 65),(R (R Z4144 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2064,(R u121 Z3143 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1446 u124 124),Z2325,Z3372⟩,⟨(R u78 Z816 78),(R u91 (R u79 Z1596 79) 91),Z2473,Z3632⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3938,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1908 37),(R (R Z2855 u117 117) u120 120)⟩,⟨(R Z480 u14 14),(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3204⟩,⟨(R u78 Z699 78),Z1496,(R u78 Z2362 78),Z3443⟩,⟨(R Z906 u17 17),Z1640,Z2557,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z960 u17 17) u27 27),(R u100 Z1749 100),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4049,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1129,(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨Z516,Z1337,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3259⟩,⟨(R u79 Z766 79),Z1539,(R Z2404 u15 15),Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1001,(R u100 Z1796 100),(R u60 Z2662 60)⟩,⟨⟨Z401,Z4124,Z401,Z401⟩,(R u85 Z1170 85),Z2011,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u91 Z1392 91),(R Z2272 u124 124),Z3321⟩,⟨(R u79 (R u78 Z804 78) 79),(R u91 Z1580 91),(R u79 Z2426 79),Z3599⟩⟩,⟨⟨⟨Z146,(R (R Z3914 u56 56) u120 120),Z146,Z146⟩,Z1037,(R u100 Z1869 100),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1222,(R u57 Z2076 57),Z3166⟩,⟨Z614,(R u21 Z1456 21),Z2335,Z3412⟩,⟨Z822,Z1606,Z2484,Z3639⟩⟩,⟨⟨⟨Z181,Z4023,Z181,Z181⟩,(R u21 Z1080 21),(R u37 Z1914 37),(R u57 Z2925 57)⟩,⟨Z489,(R u121 Z1280 121),Z2150,Z3208⟩,⟨(R u78 Z705 78),Z1507,(R u78 Z2368 78),Z3473⟩,⟨Z922,Z1645,(R (R Z2565 u58 58) u178 178),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,(R u1 Z5 1),(R u1 Z5 1)⟩,Z927,Z1654,Z2589⟩,⟨⟨(R u100 Z186 100),(R (R Z4030 u56 56) u120 120),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R u121 Z2930 121)⟩,⟨(R u78 Z497 78),Z1305,Z2166,Z3226⟩,⟨(R u78 Z718 78),(R Z1521 u14 14),(R u78 Z2373 78),Z3493⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z970 91),(R u100 Z1754 100),Z2627⟩,⟨⟨(R u79 Z335 79),Z4072,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1142 21),(R Z1983 u167 167),(R u121 Z2977 121)⟩,⟨(R u91 Z541 91),(R u91 Z1372 91),Z2221,Z3293⟩,⟨(R u79 Z774 79),Z1544,(R u79 Z2412 79),Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3871,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1801 100),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1188,(R u100 Z2042 100),(R u57 Z3117 57)⟩,⟨Z566,(R u91 Z1425 91),(R u37 Z2287 37),Z3327⟩,⟨(R u79 Z809 79),(R u91 Z1586 91),Z2437,Z3606⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3925,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1044 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2827 u53 53) u56 56)⟩,⟨Z462,(R Z1234 u120 120),(R u121 Z2100 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1470 u157 157),(R Z2351 u14 14),Z3420⟩,⟨Z897,(R (R Z1627 u28 28) u160 160),(R u57 Z2490 57),Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3747,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z932 u81 81),Z1658,Z2593⟩,⟨⟨Z286,Z4039,Z286,Z286⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R u121 Z2934 121)⟩,⟨Z501,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2170,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z723 78),(R u78 Z1529 78),Z2383,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z980 91),Z1758,Z2644⟩,⟨⟨(R Z349 u69 69),Z4114,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R u121 Z2981 121)⟩,⟨(R u79 Z545 79),(R u91 Z1381 91),(R u100 Z2254 100),(R (R Z3311 u120 120) u124 124)⟩,⟨Z794,Z1553,Z2416,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1019,(R u100 Z1857 100),(R (R Z2774 u53 53) u56 56)⟩,⟨⟨(R u1 Z420 1),Z4139,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1205 u56 56),(R u100 Z2050 100),(R u121 Z3132 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1432,(R u101 Z2311 101),Z3353⟩,⟨(R u79 Z813 79),(R u91 (R u79 Z1591 79) 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3611⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3932,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1060 85),Z1905,Z2850⟩,⟨Z474,(R u57 Z1254 57),Z2117,Z3186⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1488 85),Z2358,Z3428⟩,⟨Z901,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2547,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3753,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,Z1732,Z2607⟩,⟨⟨(R u78 Z291 78),Z4043,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R u121 Z2938 121)⟩,⟨Z505,Z1328,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3239⟩,⟨(R u79 Z762 79),(R u78 Z1536 78),Z2390,Z3506⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,Z989,Z1785,(R u60 Z2649 60)⟩,⟨⟨(R Z376 u136 136),(R (R Z4120 u56 56) u120 120),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 Z1389 91),Z2262,Z3317⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1576 u15 15) u27 27),(R u79 Z2421 79),Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1024,(R u100 Z1866 100),Z2797⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,(R u57 Z2067 57),(R u121 Z3144 121)⟩,⟨Z605,Z1447,Z2329,Z3376⟩,⟨(R u78 Z817 78),(R u91 Z1597 91),Z2478,Z3633⟩⟩,⟨⟨⟨Z178,Z3939,Z178,Z178⟩,Z1076,(R u37 Z1910 37),(R (R Z2856 u117 117) u120 120)⟩,⟨(R Z484 u14 14),(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3205⟩,⟨(R u78 Z700 78),Z1500,(R u78 Z2365 78),Z3447⟩,⟨(R Z908 u17 17),Z1641,Z2560,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3757,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z962 u17 17) u27 27),(R u100 Z1750 100),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u79 Z331 79),Z4068,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u121 Z2942 121)⟩,⟨Z521,Z1338,Z2217,Z3260⟩,⟨(R u79 Z768 79),(R u78 Z1540 78),(R Z2406 u15 15),Z3522⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1008,(R u100 Z1797 100),(R u100 Z2676 100)⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,(R u85 Z1171 85),Z2020,Z3105⟩,⟨(R u79 Z556 79),(R u91 Z1393 91),Z2276,Z3322⟩,⟨(R u79 (R u78 Z805 78) 79),(R u79 Z1582 79),(R u79 Z2427 79),Z3601⟩⟩,⟨⟨⟨Z149,Z3916,Z149,Z149⟩,Z1038,(R u100 Z1870 100),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,(R u57 Z2080 57),Z3167⟩,⟨Z615,(R u21 Z1458 21),Z2340,Z3413⟩,⟨Z823,Z1608,Z2485,Z3641⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4024,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1081 21),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨(R u78 Z491 78),Z1288,Z2154,Z3209⟩,⟨(R u78 Z706 78),Z1511,Z2369,Z3475⟩,⟨Z923,Z1647,(R (R Z2567 u58 58) u178 178),Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,Z928,Z1655,Z2590⟩,⟨⟨(R u100 Z187 100),Z4032,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1104 85),(R u101 Z1938 101),(R u121 Z2931 121)⟩,⟨(R u78 Z498 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2167,Z3227⟩,⟨(R u78 Z719 78),(R Z1524 u14 14),(R u78 Z2374 78),Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z971 91),Z1755,Z2639⟩,⟨⟨(R u79 Z343 79),(R (R Z4075 u56 56) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u121 Z2978 121)⟩,⟨Z542,(R u91 Z1373 91),Z2222,Z3294⟩,⟨(R u79 Z775 79),(R u78 Z1545 78),Z2413,Z3548⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3872,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1016,Z1810,Z2753⟩,⟨⟨(R u1 Z414 1),Z4133,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1193,(R u100 Z2044 100),(R u57 Z3118 57)⟩,⟨Z567,(R u91 Z1426 91),(R u37 Z2290 37),Z3328⟩,⟨(R u79 Z810 79),(R u79 Z1587 79),Z2439,Z3608⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3929,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1046 21),(R u101 Z1889 101),(R (R Z2829 u53 53) u56 56)⟩,⟨Z463,Z1235,(R u121 Z2102 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1475 85),(R Z2353 u14 14),Z3424⟩,⟨Z898,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,(R Z934 u81 81),Z1712,Z2594⟩,⟨⟨(R u78 Z287 78),Z4040,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1108 85),Z1957,(R u121 Z2935 121)⟩,⟨(R u78 Z502 78),Z1319,Z2181,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z751 79),Z1530,Z2385,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,Z981,(R Z1763 u97 97),Z2645⟩,⟨⟨Z353,Z4115,Z353,Z353⟩,(R u85 Z1158 85),(R u101 Z1995 101),(R u121 Z2982 121)⟩,⟨(R u91 Z546 91),(R u91 Z1384 91),Z2256,(R (R Z3312 u120 120) u124 124)⟩,⟨Z795,Z1557,(R u79 Z2417 79),Z3555⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3903,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1021,(R u100 Z1858 100),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u1 Z421 1),Z4140,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1206 u56 56),Z2052,(R u121 Z3137 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1434,(R u101 Z2317 101),Z3357⟩,⟨(R u78 Z814 78),(R u91 Z1592 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨Z175,Z3933,Z175,Z175⟩,(R u85 Z1062 85),(R u37 Z1906 37),Z2851⟩,⟨Z475,(R (R Z1256 u17 17) u27 27),Z2124,Z3198⟩,⟨(R u79 Z656 79),(R u85 Z1490 85),(R u78 Z2359 78),Z3430⟩,⟨Z903,Z1634,Z2548,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,Z946,(R (R Z1734 u33 33) u36 36),Z2610⟩,⟨⟨(R u78 Z293 78),(R (R Z4046 u56 56) u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1112 85),(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨Z509,Z1335,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3252⟩,⟨(R u79 Z763 79),Z1537,Z2394,Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,Z990,(R (R Z1787 u33 33) u36 36),Z2651⟩,⟨⟨(R Z377 u136 136),Z4122,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R u121 Z3039 121)⟩,⟨(R u79 Z551 79),(R u91 Z1390 91),(R u100 Z2264 100),Z3318⟩,⟨(R (R Z800 u14 14) u15 15),(R (R Z1578 u15 15) u27 27),(R u79 Z2424 79),Z3561⟩⟩,⟨⟨⟨Z139,Z3910,Z139,Z139⟩,Z1031,(R u100 Z1867 100),Z2798⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1219,(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨Z612,(R u21 Z1449 21),Z2330,Z3380⟩,⟨(R u78 Z818 78),(R u91 (R u79 Z1598 79) 91),Z2482,Z3635⟩⟩,⟨⟨⟨Z179,Z4017,Z179,Z179⟩,(R u21 Z1077 21),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨(R u78 Z486 78),(R u121 (R u91 Z1274 91) 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3206⟩,⟨(R u78 Z701 78),Z1501,Z2366,Z3449⟩,⟨Z920,Z1642,(R (R Z2562 u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3765,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u91 Z967 91),(R u100 Z1751 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z332,Z4069,Z332,Z332⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨(R (R Z533 u15 15) u27 27),Z1339,Z2218,Z3261⟩,⟨(R u79 Z771 79),Z1541,(R Z2408 u15 15),Z3524⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1798 100),Z2677⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,Z1180,Z2026,(R u57 Z3106 57)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 Z1421 91),(R u37 Z2278 37),Z3323⟩,⟨(R u79 (R u78 Z806 78) 79),Z1583,(R u79 Z2428 79),Z3602⟩⟩,⟨⟨⟨Z152,Z3917,Z152,Z152⟩,Z1039,(R u37 Z1873 37),Z2806⟩,⟨⟨(R u65 Z450 65),(R (R Z4163 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1230 u120 120),(R Z2086 u33 33),Z3168⟩,⟨Z616,(R u21 Z1461 21),Z2341,Z3415⟩,⟨Z883,Z1609,Z2486,Z3642⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4025,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨(R u78 Z492 78),Z1293,Z2158,Z3210⟩,⟨(R u78 Z707 78),Z1513,(R u78 Z2370 78),Z3488⟩,⟨Z924,Z1648,Z2574,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3743,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z929,Z1656,Z2591⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4033,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1105 85),(R u101 Z1939 101),(R u121 Z2932 121)⟩,⟨Z499,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2168,Z3231⟩,⟨(R u78 Z720 78),(R Z1525 u14 14),(R u78 Z2375 78),Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,Z1756,Z2641⟩,⟨⟨(R u79 Z344 79),Z4077,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1154 u151 151),(R u101 Z1986 101),(R u121 Z2979 121)⟩,⟨(R u79 Z543 79),(R u91 Z1375 91),Z2250,Z3300⟩,⟨(R u79 Z776 79),(R u78 Z1546 78),Z2414,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1017,(R u100 Z1846 100),Z2770⟩,⟨⟨(R u1 Z415 1),Z4134,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1194,Z2046,(R u57 Z3124 57)⟩,⟨Z570,(R u91 Z1428 91),(R Z2299 u173 173),Z3351⟩,⟨(R u79 Z811 79),Z1588,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3609⟩⟩,⟨⟨⟨Z172,Z3930,Z172,Z172⟩,(R u21 Z1050 21),(R u101 Z1891 101),(R (R Z2830 u53 53) u56 56)⟩,⟨Z469,(R u57 Z1242 57),(R u121 Z2106 121),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1481 85),(R Z2354 u14 14),Z3425⟩,⟨Z899,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,Z1729,Z2600⟩,⟨⟨(R u78 Z288 78),Z4041,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1109 85),Z1958,(R u121 Z2936 121)⟩,⟨(R u78 Z503 78),Z1322,Z2185,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z757 79),(R u78 Z1532 78),Z2387,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z982 91),Z1765,Z2646⟩,⟨⟨Z369,Z4116,Z369,Z369⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R u121 Z3036 121)⟩,⟨Z547,(R u91 Z1385 91),(R u100 Z2258 100),(R (R Z3315 u120 120) u124 124)⟩,⟨Z796,Z1562,(R u79 Z2418 79),Z3557⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1022,(R u100 Z1859 100),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R Z429 u137 137),Z4141,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1213,(R u100 Z2055 100),(R u121 Z3138 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1437,(R u101 Z2320 101),Z3359⟩,⟨(R u78 Z815 78),(R u79 Z1595 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z3936 u56 56) u120 120),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1066 85),(R u37 Z1907 37),Z2852⟩,⟨Z479,(R u121 (R u91 Z1265 91) 121),Z2135,Z3199⟩,⟨(R u78 Z698 78),(R u85 Z1493 85),Z2361,Z3441⟩,⟨(R Z904 u17 17),Z1636,Z2551,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3755,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z957 u17 17) u27 27),(R (R Z1735 u33 33) u36 36),Z2613⟩,⟨⟨(R Z296 u69 69),Z4048,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨Z512,Z1336,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3258⟩,⟨(R u79 Z765 79),(R u78 Z1538 78),Z2399,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,Z992,(R (R Z1788 u33 33) u36 36),(R u60 Z2656 60)⟩,⟨⟨Z400,Z4123,Z400,Z400⟩,(R u85 Z1169 85),(R u101 Z2000 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u91 Z554 91),(R u91 Z1391 91),(R u100 Z2267 100),Z3319⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1579 u15 15) u27 27),Z2425,Z3598⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,Z1036,(R u100 Z1868 100),Z2799⟩,⟨⟨(R u65 Z443 65),(R (R Z4150 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1220,(R u57 Z2074 57),Z3158⟩,⟨Z613,(R u21 Z1452 21),Z2332,Z3382⟩,⟨(R u78 Z819 78),(R u79 Z1599 79),Z2483,Z3637⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4019,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨Z488,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3207⟩,⟨(R u78 Z702 78),Z1504,Z2367,Z3471⟩,⟨Z921,Z1643,(R (R Z2563 u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,(R u100 Z1752 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z333,Z4070,Z333,Z333⟩,(R u21 Z1133 21),(R u37 Z1973 37),(R u121 Z2944 121)⟩,⟨(R (R Z538 u15 15) u27 27),Z1340,Z2219,Z3262⟩,⟨(R u79 Z772 79),(R u78 Z1542 78),Z2409,Z3525⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1799 100),(R u100 Z2683 100)⟩,⟨⟨Z405,(R (R Z4129 u56 56) u120 120),Z405,Z405⟩,Z1182,(R (R Z2032 u36 36) u56 56),(R u57 Z3111 57)⟩,⟨(R u91 Z558 91),(R u91 Z1422 91),(R u37 Z2281 37),Z3325⟩,⟨(R u79 (R u78 Z807 78) 79),(R u91 Z1584 91),Z2429,Z3603⟩⟩,⟨⟨⟨Z155,Z3922,Z155,Z155⟩,Z1040,(R u37 Z1875 37),Z2823⟩,⟨⟨Z455,(R (R Z4164 u56 56) u120 120),Z455,Z455⟩,(R Z1231 u120 120),(R u121 Z2093 121),Z3178⟩,⟨Z617,(R u21 Z1462 21),Z2343,Z3417⟩,⟨Z894,Z1614,Z2487,Z3644⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨Z495,Z1294,Z2164,Z3211⟩,⟨(R u78 Z709 78),Z1515,(R u78 Z2371 78),Z3489⟩,⟨Z925,Z1650,Z2586,Z3696⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
