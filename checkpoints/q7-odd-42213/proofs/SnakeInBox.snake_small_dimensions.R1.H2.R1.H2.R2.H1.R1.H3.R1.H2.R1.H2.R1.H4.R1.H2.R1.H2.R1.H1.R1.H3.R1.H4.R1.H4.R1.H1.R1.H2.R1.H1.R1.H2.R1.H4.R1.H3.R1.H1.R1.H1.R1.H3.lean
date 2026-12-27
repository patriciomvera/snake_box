import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274838056) (lf 57349) (lf 57349)) (lf 1044931881915957412) (lf 128106595147973) (lf 893035)) (node (node (lf 11342585993) (lf 139651399532616) (lf 11342585993) (lf 11342585993)) (lf 35737416572945) (lf 53331750363153) (lf 7852564565)) (node (lf 117110136348821) (lf 35738222026805) (lf 15101272277) (lf 3293455)) (node (lf 53330676293649) (lf 1614019) (lf 1843297) (lf 3309923))) (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 876635) (lf 139104127590573)) (node (node (lf 9961593105863934074886) (lf 125359358771296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3959857203) (lf 15101206673) (lf 2056315)) (node (lf 1946378259) (lf 106115557138605) (lf 1810525) (lf 3227943)) (node (lf 55528357437477) (lf 125907840344261) (lf 4280131071041755430980) (lf 3309947))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 7315497029) (lf 1958065)) (node (node (lf 7674638247921714299016) (lf 2064619) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 522450545680990228) (lf 522468140014780484) (lf 572024230805094462)) (node (lf 51131384569877) (lf 8523358271) (lf 123709890928797) (lf 3277117)) (node (lf 810742502202318980) (lf 47833655336967) (lf 4353927054535982596166) (lf 92369446043676))) (node (node (node (lf 891803995215036551) (lf 15436636262) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879702695) (lf 6375989319) (lf 679987)) (node (lf 46732801187861) (lf 4228358203) (lf 531476438915366934) (lf 139654889996480)) (node (lf 1812127759) (lf 35738289143856) (lf 69825498701903) (lf 3195211)) (node (lf 15503515783) (lf 7896134315035445444742) (lf 7047274537) (lf 12080021539)))) (node (node (node (node (lf 155655) (lf 117659019165736) (lf 155655) (lf 155655)) (lf 1044931881915941000) (lf 128106595147913) (lf 1941739)) (node (node (lf 7379454313395251101828) (lf 126458065109076) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318524493969) (lf 123709085573321) (lf 1040503)) (node (lf 5838659591) (lf 35738221977629) (lf 1794139) (lf 3326229)) (node (lf 15100813469) (lf 1613893) (lf 53332622934048) (lf 3244397))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 1794253) (lf 13503516619794991923246)) (node (node (lf 9346855575561) (lf 16913268832) (lf 9346855575561) (lf 9346855575561)) (lf 12550840499) (lf 5704933395) (lf 13946306040904549089338)) (node (lf 10404369013426366930962) (lf 139101174472861) (lf 53332555767885) (lf 3195179)) (node (lf 55528894341157) (lf 125908377247941) (lf 128108474179749) (lf 98965710602256))) (node (node (node (lf 1543577607) (lf 139650862661696) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 14027432133) (lf 1071986469257216176)) (node (lf 1543675923) (lf 103366241173668) (lf 117112149942421) (lf 17114587327)) (node (lf 121508719763613) (lf 12953575611) (lf 121510330736797) (lf 3350935)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 131407143297191) (lf 13087506460))) (node (node (node (lf 40134926016521) (lf 2064451) (lf 40134926016521) (lf 40134926016521)) (lf 11745419407) (lf 14027448519) (lf 2023635)) (node (lf 10537312403) (lf 4228341811) (lf 9076798002144061571270) (lf 3227907)) (node (lf 423355958903881742) (lf 35738154827808) (lf 6376087639) (lf 3342667)) (node (lf 22542605918217) (lf 1646665) (lf 7047028777) (lf 13422362659)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483375) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 112709673787525) (lf 139652204838996) (lf 112709673787525) (lf 112709673787525)) (lf 97318390276241) (lf 123709085556937) (lf 8523800663)) (node (lf 14563844233) (lf 11658630518499585720348) (lf 8255135771) (lf 3293467)) (node (lf 15101075617) (lf 46734143692805) (lf 15101304993) (lf 3244399))) (node (node (node (lf 10000343173) (lf 139650057355316) (lf 10000343173) (lf 10000343173)) (lf 3020201997) (lf 1794243) (lf 16040911023)) (node (node (lf 26940249612297) (lf 15772450916) (lf 26940249612297) (lf 26940249612297)) (lf 12550824083) (lf 14698586323) (lf 17114816731)) (node (lf 1286173) (lf 139100905906333) (lf 12839366271999406604316) (lf 3244337)) (node (lf 99517413531813) (lf 8412634141899923931268) (lf 1044961022799544484) (lf 109960827043856))) (node (node (node (lf 2617434119) (lf 14228676692) (lf 2617434119) (lf 2617434119)) (lf 3288719375) (lf 15906480325) (lf 1007735)) (node (lf 14161191059) (lf 103366241058964) (lf 990910679573217428) (lf 17114833089)) (node (lf 8117414157133615939732) (lf 17114325167) (lf 9298167940976811278492) (lf 3293509)) (node (lf 11745435815) (lf 113812943986823) (lf 9076843046387410583718) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 116561655005256) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 16040714439) (lf 2056371)) (node (lf 117110136283283) (lf 4501284810151336230938) (lf 1108007568621101254) (lf 3326211)) (node (lf 4362346525) (lf 106115557105825) (lf 8523604055) (lf 3342673)) (node (lf 468400752277372964) (lf 44535120453641) (lf 15638257865) (lf 15301640227)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 647245) (lf 15906676941)) (node (node (lf 112710479093893) (lf 14362173526) (lf 112710479093893) (lf 112710479093893)) (lf 12953460905) (lf 123709085556881) (lf 2089207)) (node (lf 14496825492) (lf 106115557187741) (lf 14832853147) (lf 3309861)) (node (lf 417827) (lf 97926090784102505085681668) (lf 15504023779) (lf 3252619))) (node (node (node (lf 11074117765) (lf 116561118134336) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 5436448837) (lf 9372022478413690945710)) (node (node (lf 2951695242168969052172) (lf 15772467302) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 29140480991253) (lf 14698569875) (lf 16980353213)) (node (lf 33537319477269) (lf 4362592315) (lf 121510733455517) (lf 3309875)) (node (lf 125906229469349) (lf 47834058006599) (lf 61029942616135) (lf 15771762704))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 1695823) (lf 1007699)) (node (lf 46731190509587) (lf 16510337202) (lf 1761367) (lf 2072801)) (node (lf 4228128795) (lf 35738356260897) (lf 6510338139) (lf 3227975)) (node (lf 15503532199) (lf 127008023109831) (lf 7047274597) (lf 15771861020))) (node (node (node (lf 110512261111943) (lf 126457259802696) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622097) (lf 1712209) (lf 1126035161941164210)) (node (lf 12147925125) (lf 16845889723) (lf 123709622509769) (lf 3293449)) (node (lf 6510092321) (lf 565315) (lf 140202833862871) (lf 3277149)) (node (lf 92919941079177) (lf 468418346611163144) (lf 15638241449) (lf 2064419))))) (node (node (node (node (node (lf 155653) (lf 13087604776) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 110514274869385) (lf 909419)) (node (node (lf 13490069641) (lf 117661971955796) (lf 13490069641) (lf 13490069641)) (lf 11215841098488869093392) (lf 12396644407632502292552) (lf 7852564533)) (node (lf 117110136283269) (lf 35738222026781) (lf 14564368585) (lf 3326223)) (node (lf 10625756967207516209168) (lf 1630403) (lf 53332690051153) (lf 3342691))) (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 12175328519692063703106) (lf 1957999)) (node (node (lf 113261375783055) (lf 126458870415456) (lf 113261375783055) (lf 113261375783055)) (lf 3557187603) (lf 1728595) (lf 8523833435)) (node (lf 3959660571) (lf 106115557138589) (lf 53332555817045) (lf 3309863)) (node (lf 29139809902597) (lf 125908377215173) (lf 4280131071041755430948) (lf 3342715))) (node (node (node (lf 7231862348606289805445) (lf 12885778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 5167947789) (lf 1941737)) (node (node (lf 7674638256168252850316) (lf 17046683755) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 522446697188851732) (lf 522468140014780436) (lf 572024230804963390)) (node (lf 3394471143134332141580) (lf 8523341883) (lf 123709890863261) (lf 3309885)) (node (lf 1026915284316102788) (lf 56629748359175) (lf 4353927054535982596134) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 1925187) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 7449731143) (lf 4501537042519412064306)) (node (lf 46732801122309) (lf 4094124083) (lf 531472590289027094) (lf 3162371)) (node (lf 4228079639) (lf 35738289143840) (lf 6510338127) (lf 3244363)) (node (lf 1035923583082487942) (lf 8486430125394151096454) (lf 7047258185) (lf 12885426211)))) (node (node (node (node (lf 286727) (lf 123156577386536) (lf 286727) (lf 286727)) (lf 385069) (lf 119310502109321) (lf 1958123)) (node (node (lf 1155085) (lf 14227955796) (lf 1155085) (lf 1155085)) (lf 11879702697) (lf 14027448521) (lf 974951)) (node (lf 1252047976952643590) (lf 35738221912093) (lf 6376104027) (lf 3227927)) (node (lf 106113677893777) (lf 46734412161093) (lf 53332622835744) (lf 3309933))) (node (node (node (lf 4630683653) (lf 12080472116) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 1925325) (lf 13503584176538449985582)) (node (node (lf 26939175854089) (lf 139653010145376) (lf 26939175854089) (lf 26939175854089)) (lf 12148170899) (lf 6107619411) (lf 17114833147)) (node (lf 102814874558611) (lf 103915996946589) (lf 53332555767837) (lf 3244331)) (node (lf 55528894275589) (lf 125907840311429) (lf 130307497435301) (lf 105562780467216))) (node (node (node (lf 2617319431) (lf 13422362691) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 14832771277) (lf 958563)) (node (lf 3422740499) (lf 103366241173652) (lf 119311307415701) (lf 9408965512754617893054)) (node (lf 103914386137229) (lf 12953575599) (lf 139103053717661) (lf 3178821)) (node (lf 56627600613383) (lf 98531217821735768159698950) (lf 9076870068535266394310) (lf 109961632350236))) (node (node (node (lf 9740061023700435124228) (lf 2064579) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 14966989007) (lf 2023603)) (node (lf 12147925139) (lf 8254906427) (lf 999917878962176198) (lf 3252619)) (node (lf 423372451980984334) (lf 106115691421857) (lf 8523604059) (lf 3178833)) (node (lf 26940786663433) (lf 44535120453701) (lf 15638257893) (lf 14227767331)))) (node (node (node (node (lf 1106053) (lf 15771959336) (lf 1106053) (lf 1106053)) (lf 483363) (lf 8560262138234951729288) (lf 1639370194860933196)) (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 14027432137) (lf 7986798679)) (node (lf 14563942537) (lf 11658630518499585654812) (lf 4501428942933745877018) (lf 3326235)) (node (lf 1008911880453062800) (lf 55530236715013) (lf 8302034753247350751392) (lf 3285391))) (node (node (node (lf 11074084997) (lf 12885450816) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 1925339) (lf 17114718415)) (node (node (lf 44533509398537) (lf 16913301604) (lf 44533509398537) (lf 44533509398537)) (lf 1482805) (lf 14295916691) (lf 17114816699)) (node (lf 33537051025429) (lf 9298023808194401697964) (lf 12839352759550854397980) (lf 3326257)) (node (lf 95119098552453) (lf 8412670170696942895236) (lf 1062975421309026468) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 14362001475) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 13758931085) (lf 974931)) (node (lf 945853788618653843) (lf 12819259559) (lf 972894631594852500) (lf 2089185)) (node (lf 8117414155484147122316) (lf 1144019871287689390) (lf 1826911) (lf 3342661)) (node (lf 96218610196615) (lf 127008023060679) (lf 9076870068535266164902) (lf 125354795368476))) (node (node (node (lf 110510650499207) (lf 117661166649416) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 13893165199) (lf 1859795)) (node (lf 10537312389) (lf 12819341499) (lf 1108007568553951430) (lf 3350935)) (node (lf 6509830173) (lf 12953559201) (lf 8523604047) (lf 3178845)) (node (lf 468396903785332744) (lf 44535120437257) (lf 15638257833) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 12080144436) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 745549) (lf 15906676909)) (node (node (lf 918828891648401540) (lf 15772336214) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879653521) (lf 15101206729) (lf 16577781975)) (node (lf 14496727176) (lf 103916399665309) (lf 14967070931) (lf 3326245)) (node (lf 811043) (lf 97926681079912863791333380) (lf 1053968771944571074) (lf 3187075))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 6241787981) (lf 1958125)) (node (node (lf 2951695242168969035784) (lf 16913317990) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 33538661720085) (lf 1744981) (lf 1139548160517701820)) (node (lf 51129505521685) (lf 69823350956091) (lf 139103053766813) (lf 3178813)) (node (lf 125905424130181) (lf 56630151028807) (lf 61029808365639) (lf 16912613392))) (node (node (node (lf 13355786375) (lf 15301640259) (lf 13355786375) (lf 13355786375)) (lf 7449600047) (lf 5436465223) (lf 1007667)) (node (lf 46732801122323) (lf 16510238886) (lf 47834326425623) (lf 2072769)) (node (lf 6375612443) (lf 35738356162593) (lf 53332690001999) (lf 3293511)) (node (lf 127004935774343) (lf 118211393151111) (lf 57731273498697) (lf 16912711708))) (node (node (node (lf 9731907717) (lf 13422649416) (lf 9731907717) (lf 9731907717)) (lf 35737416605737) (lf 53331750412361) (lf 958565)) (node (lf 14295408773) (lf 12550824091) (lf 15101272279) (lf 3326217)) (node (lf 35736342732817) (lf 581699) (lf 140202699612375) (lf 3342685)) (node (lf 97318121808009) (lf 468418346611146760) (lf 128108474212521) (lf 17046683683))))) (node (node (node (node (node (lf 286725) (lf 109962437656616) (lf 286725) (lf 286725)) (lf 1044928033423917192) (lf 128107668906183) (lf 876643)) (node (node (lf 110512261177481) (lf 123159530176596) (lf 110512261177481) (lf 110512261177481)) (lf 11215908654132681342992) (lf 12396576851988690042896) (lf 7852433461)) (node (lf 7822230220957683957892) (lf 33539064504349) (lf 15101272265) (lf 3178773)) (node (lf 10805813393) (lf 1728707) (lf 53332622934096) (lf 3178861))) (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 128655344124076) (lf 1695949) (lf 69826438291535)) (node (node (lf 113261375774854) (lf 15033262176) (lf 113261375774854) (lf 113261375774854)) (lf 11289668610479358230546) (lf 5839167571) (lf 8523833403)) (node (lf 6107144219) (lf 139101174472885) (lf 53332555816989) (lf 3326247)) (node (lf 55528894308389) (lf 117111478853765) (lf 4280113054993776934948) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 15772155968) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 7315628109) (lf 1941713)) (node (node (lf 7674638256168252850312) (lf 17047576702) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 522450545680875540) (lf 522464291522641940) (lf 572024230268092478)) (node (lf 3394471143134332092428) (lf 8523341871) (lf 139103322218653) (lf 3326269)) (node (lf 1026919682631049348) (lf 56630687948871) (lf 4353900032388126785574) (lf 105563585773596))) (node (node (node (lf 40134925950983) (lf 1597547) (lf 40134925950983) (lf 40134925950983)) (lf 11879702671) (lf 5302181903) (lf 2056439)) (node (lf 10182836931262867980292) (lf 4094124059) (lf 531476438915268630) (lf 3187075)) (node (lf 4228046863) (lf 292768064666468384) (lf 8523620447) (lf 3260747)) (node (lf 1384489) (lf 8486466154191170060422) (lf 7047258153) (lf 548899)))) (node (node (node (node (lf 548871) (lf 125355600674856) (lf 548871) (lf 548871)) (lf 368675) (lf 8560262142083443769540) (lf 1925347)) (node (node (lf 9887797121271134789636) (lf 15772319828) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702673) (lf 114912858284177) (lf 974935)) (node (lf 10805747849) (lf 33538661785629) (lf 8255152219) (lf 3244315)) (node (lf 12953329809) (lf 55530505183301) (lf 53332488618016) (lf 3342701))) (node (node (node (lf 4630814725) (lf 15772057652) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 1695939) (lf 17114718439)) (node (node (lf 44533509398543) (lf 126459138850916) (lf 44533509398543) (lf 44533509398543)) (lf 1532083) (lf 5839151123) (lf 16980599003)) (node (lf 119859250954395) (lf 139100905971885) (lf 53332555702301) (lf 3309867)) (node (lf 88255274378863047984037892) (lf 125908377182341) (lf 1062977070778040516) (lf 9664225296))) (node (node (node (lf 4764803079) (lf 13423370312) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 15906513101) (lf 958547)) (node (lf 3025491222364862709779) (lf 99517749035156) (lf 121510330671253) (lf 2089213)) (node (lf 6936696433977169445004) (lf 17114341567) (lf 139103053652125) (lf 3227973)) (node (lf 10846892702916925472774) (lf 118211393167559) (lf 9076870068535266394278) (lf 116558702215196))) (node (node (node (lf 9740205138888510980100) (lf 17046683715) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226767) (lf 14027448463) (lf 2056419)) (node (lf 14295408787) (lf 3959840795) (lf 1108007568621101266) (lf 3260675)) (node (lf 1318945) (lf 12953575601) (lf 69825364418639) (lf 3211601)) (node (lf 26940786647049) (lf 40136939708425) (lf 128108608659657) (lf 14362001443)))) (node (node (node (node (lf 1204357) (lf 16912810024) (lf 1204357) (lf 1204357)) (lf 876603) (lf 8560262142083443769480) (lf 1639370194860736556)) (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 11879686289) (lf 114912724066449) (lf 17114783975)) (node (lf 10738630792) (lf 11658617006051033448476) (lf 14967087323) (lf 3244321)) (node (lf 303139) (lf 55531042086981) (lf 6913040483) (lf 3309935))) (node (node (node (lf 13221568645) (lf 13087801408) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 1053962173398220994) (lf 140203773452495)) (node (node (lf 2951623176328392572936) (lf 139653278580836) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 33538661834789) (lf 14698602707) (lf 16846119099)) (node (lf 51129237069845) (lf 9298023808194401632412) (lf 123709890977949) (lf 3227955)) (node (lf 125905692598437) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 15906480269) (lf 974899)) (node (lf 1220629) (lf 12752142502) (lf 990909030104334484) (lf 2089153)) (node (lf 8117414157133615890572) (lf 1581121) (lf 53332690034775) (lf 3162439)) (node (lf 127005338443943) (lf 118210990497927) (lf 9076870067985174806694) (lf 126454307012636))) (node (node (node (lf 11342520455) (lf 123158724870216) (lf 11342520455) (lf 11342520455)) (lf 35737416622121) (lf 16040845519) (lf 1859763)) (node (lf 12147990677) (lf 12685107355) (lf 119311441764553) (lf 3178761)) (node (lf 4362346513) (lf 869299194305052832) (lf 123710025195735) (lf 3195229)) (node (lf 468400752277372936) (lf 468418346611163204) (lf 128108608430249) (lf 876579)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 876621) (lf 16980484301)) (node (node (lf 918828892453707908) (lf 16913186902) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460881) (lf 123709085524113) (lf 2023655)) (node (lf 14496825480) (lf 139100906021045) (lf 14967070875) (lf 3162407)) (node (lf 1351717) (lf 97926681115943859833552900) (lf 1876069) (lf 3219847))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 7315529805) (lf 16040960177)) (node (node (lf 6493974569610265067656) (lf 139653412798566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 270245118056103956) (lf 51132995624981) (lf 2089087)) (node (lf 51131384602653) (lf 4362592303) (lf 123709890928845) (lf 3195197)) (node (lf 125906229502117) (lf 43435608825863) (lf 56631493189671) (lf 139647641436176))) (node (node (node (lf 11208351879) (lf 15302418532) (lf 11208351879) (lf 11208351879)) (lf 7449468943) (lf 7449747535) (lf 811091)) (node (lf 29139004465157) (lf 16510337190) (lf 531476438915366982) (lf 16980385985)) (node (lf 2214780943) (lf 35738221944865) (lf 69825498701911) (lf 3342663)) (node (lf 11745419399) (lf 127008023044231) (lf 57731273498665) (lf 139648446742556))) (node (node (node (lf 11342520453) (lf 15772221512) (lf 11342520453) (lf 11342520453)) (lf 26941055115281) (lf 53331750412305) (lf 958549)) (node (lf 14295670933) (lf 16845856923) (lf 14564384969) (lf 3244301)) (node (lf 53328528777233) (lf 680003) (lf 140202699579599) (lf 3318163)) (node (lf 128104447385737) (lf 114912455614661) (lf 15638012073) (lf 98967321215016))))) (node (node (node (node (node (lf 548869) (lf 116559507521576) (lf 548869) (lf 548869)) (lf 1044931881915957384) (lf 119310502125705) (lf 1007723)) (node (node (lf 13490266249) (lf 125358553464916) (lf 13490266249) (lf 13490266249)) (lf 106114751783081) (lf 12396644407632502292496) (lf 2023543)) (node (lf 5838659603) (lf 35738221977645) (lf 1008925627905638600) (lf 3227925)) (node (lf 12953329821) (lf 1859779) (lf 436900847076114464) (lf 3195245))) (node (node (node (lf 1409392645) (lf 125356405981236) (lf 1409392645) (lf 1409392645)) (lf 1417261) (lf 1679555) (lf 69826438291503)) (node (node (lf 1187857) (lf 15772418144) (lf 1187857) (lf 1187857)) (lf 1482931) (lf 6107603027) (lf 8255135803)) (node (lf 6107389979) (lf 106115557073053) (lf 51133398294557) (lf 3162411)) (node (lf 55528088969221) (lf 125907571875973) (lf 4280131071041755185188) (lf 9663963152))) (node (node (node (lf 1006706695) (lf 16913006656) (lf 1006706695) (lf 1006706695)) (lf 15906349229) (lf 6241755149) (lf 1908945)) (node (node (lf 7674638256168252833928) (lf 17047715966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996881045) (lf 522468140014665748) (lf 572022031244836926)) (node (lf 103914386186381) (lf 11732696719620923932718) (lf 139103053717709) (lf 3244351)) (node (lf 1368103) (lf 56630687883271) (lf 4353927054535982366758) (lf 10469531676))) (node (node (node (lf 40134925950981) (lf 1925315) (lf 40134925950981) (lf 40134925950981)) (lf 12819226791) (lf 7449862223) (lf 2023651)) (node (lf 10182981046450943836164) (lf 8254890043) (lf 122610110881991) (lf 3195139)) (node (lf 6375858199) (lf 35738289045536) (lf 69825364451415) (lf 3293515)) (node (lf 26940786663461) (lf 8486466157489704943750) (lf 57731139051561) (lf 1597475)))) (node (node (node (node (lf 286739) (lf 126455112319016) (lf 286739) (lf 286739)) (lf 483373) (lf 7969930299079227113608) (lf 2056427)) (node (node (lf 86321394720901) (lf 16913170516) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 123709085573265) (lf 8523800679)) (node (lf 14563942549) (lf 11658630518499585720364) (lf 6241869851) (lf 3277083)) (node (lf 15100813457) (lf 55531042054213) (lf 15101321377) (lf 3211631))) (node (node (node (lf 9463472261) (lf 16912908340) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 1925327) (lf 16040911055)) (node (node (lf 18143082815497) (lf 15301697636) (lf 18143082815497) (lf 18143082815497)) (lf 1466515) (lf 14430150867) (lf 16980598971)) (node (lf 119859250946194) (lf 139100905971869) (lf 51132995575837) (lf 3326251)) (node (lf 88255274414894044026257412) (lf 7822338331541218279556) (lf 1062977070778040484) (lf 13087408144))) (node (node (node (lf 2617368583) (lf 14227767363) (lf 2617368583) (lf 2617368583)) (lf 4228259887) (lf 14832738501) (lf 958515)) (node (lf 12013707411) (lf 846776247694688404) (lf 990910679573217476) (lf 17114833121)) (node (lf 8117288054694580748428) (lf 17114325179) (lf 8265136760400524181660) (lf 3260741)) (node (lf 10847144907794593103878) (lf 127007486189767) (lf 8781695141208057757862) (lf 117658213859356))) (node (node (node (lf 9731907719) (lf 17047249022) (lf 9731907719) (lf 9731907719)) (lf 16040583343) (lf 14966972615) (lf 2056403)) (node (lf 117108525670547) (lf 8254873627) (lf 1108004270019068102) (lf 3293443)) (node (lf 2214830097) (lf 12953575585) (lf 6376054863) (lf 3293521)) (node (lf 216195324652584968) (lf 57729796874311) (lf 128108608659625) (lf 15033172003)))) (node (node (node (node (lf 1597573) (lf 139649252048936) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 8560262142083443753096) (lf 16980484325)) (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 106114751733905) (lf 15101206733) (lf 17114783959)) (node (lf 118757994430600) (lf 106115557187765) (lf 16846135515) (lf 3178789)) (node (lf 319523) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3342703))) (node (node (node (lf 10000375941) (lf 109964048269376) (lf 10000375941) (lf 10000375941)) (lf 3984766962290204639244) (lf 1679437) (lf 131407143362735)) (node (node (lf 2951695233922430500872) (lf 15435915366) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 33538661834773) (lf 14430134419) (lf 9372081034554964132026)) (node (lf 51131384569883) (lf 1564735) (lf 139103053766869) (lf 3277107)) (node (lf 99517145063557) (lf 1630279) (lf 1892455) (lf 125353990062096))) (node (node (node (lf 9597689991) (lf 15033172035) (lf 9597689991) (lf 9597689991)) (lf 3154436111) (lf 8707854109071898083468) (lf 1007715)) (node (lf 29139004465171) (lf 135252682358950) (lf 990910679573102740) (lf 17114603713)) (node (lf 2214813719) (lf 35738356260913) (lf 69825498701915) (lf 3211591)) (node (lf 11342766215) (lf 127007083520135) (lf 1908841) (lf 10469859356))) (node (node (node (lf 13490004103) (lf 125357748158536) (lf 13490004103) (lf 13490004103)) (lf 26941189333009) (lf 16040714383) (lf 1728691)) (node (lf 14295474325) (lf 12819325083) (lf 14564384981) (lf 3211529)) (node (lf 6509830161) (lf 1597507) (lf 123710025162959) (lf 3244381)) (node (lf 468400752277356552) (lf 468414498119122952) (lf 15638241481) (lf 1925155)))) (node (node (node (node (lf 106662426886276) (lf 109963242962996) (lf 106662426886276) (lf 106662426886276)) (lf 1532079) (lf 745551) (lf 139104127590605)) (node (node (lf 3154255887) (lf 139652339056726) (lf 3154255887) (lf 3154255887)) (lf 1466419) (lf 14027399313) (lf 2023639)) (node (lf 118757994430600) (lf 139100906021021) (lf 16846119067) (lf 3211559)) (node (lf 29140078370853) (lf 117111747322053) (lf 55531981545509) (lf 3277179))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 6241755205) (lf 1958097)) (node (node (lf 7674566190327676371080) (lf 2064491) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 522450545680990244) (lf 51132995510293) (lf 572024230805094494)) (node (lf 51129237020685) (lf 69823350956079) (lf 139103322218709) (lf 3244349)) (node (lf 125906229436549) (lf 56630687899719) (lf 61029808136231) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 4058562945784431820814) (lf 5436465167) (lf 811059)) (node (lf 46731190509573) (lf 135252682358950) (lf 423386199232135190) (lf 1843393)) (node (lf 4228128791) (lf 292768064666468384) (lf 6510338135) (lf 3162443)) (node (lf 15503581351) (lf 8486466157489772093634) (lf 7047274569) (lf 11274616867))) (node (node (node (lf 13490004101) (lf 16913072200) (lf 13490004101) (lf 13490004101)) (lf 35737416605713) (lf 53331750395977) (lf 958517)) (node (lf 117108525670533) (lf 1548349) (lf 123709622493385) (lf 3244303)) (node (lf 53330676293661) (lf 811075) (lf 1144037465621479630) (lf 3162467)) (node (lf 792726454291169416) (lf 119310502125765) (lf 1925227) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1372354c6070d51 0x156c26e48c9877e 0x19ac16e48cb878a 0xa9c16c42d585aa) (w 0x233625284e085bb 0x233e07980f50381 0x234632986590d85 0x137e272865309bd)) (q (w 0x137a272c3230595 0x19d42e648d3877e 0xbd409748d58cd6 0x130a46bc14f02aa) (w 0x1a5c27648d9894a 0x13ac33484f091b7 0x13c62bb83cd09d7 0x237608183a509a5))) (q (q (w 0x237e4178617104d 0x23864478617110d 0x1342471c5950b81 0x129426e48e581fa) (w 0x23a63ce876091cf 0x23ae43a85031109 0x23ac282850110e1 0x21d427e889291d7)) (q (w 0x13ec282887291db 0x19742d248ed91da 0x23c630b85ac91df 0x140c41c48f38746) (w 0x17ec2d648f5906e 0x23e61e984ee91ef 0x137447dc6590d7d 0x23fe2ae858a91fb)))) (q (q (q (w 0x14ac263c67d098d 0x240e1cf84ce9203 0x241641b85051079 0x241e44085051155) (w 0x6c40dc88b10449 0x242e1ea84ea9213 0x242a473c68d11cd 0x1764450490d8af2)) (q (w 0x1f0c07e87cc921f 0x244e33582ca9223 0x135a48ac28f0449 0x193c15e4917873e) (w 0x3f43fe42bd858a 0x3f440f42c5900e 0x195c2d2464f90e2 0x20c407e8890900f))) (q (q (w 0x246e34486c29233 0x108c396877d0ecd 0x75c16d491d842e 0x3c415582ca923f) (w 0x248e1ea801e9243 0xb62492c1b105a1 0x1bcc3974927866e 0x12bc268472f842e)) (q (w 0x24ae34c82d89253 0x1312496c1d705a9 0xabc16c492f894a 0x24ce0eb80609263) (w 0x1c2a49ac65f0b49 0x3dc410470b8f32 0xb2a488c91101ea 0x112420a4937854e))))) (q (q (q (q (w 0x8e411249398826 0x24f6157801e9277 0x40449fc32f0595 0x250e0e882d49283) (w 0x8924a2c29f0585 0xe0c4914947869e 0x25262ca85a49247 0x252e0c481871079)) (q (w 0x242a497c67d125d 0x1a8c361494d8aea 0x19a433b82da929f 0x254e34c82da92a3) (w 0x85a4aac6610989 0x76c103472d8e5a 0x24f416d49578bea 0x24f60ec869d07ae))) (q (q (w 0xb6a4acc2930411 0xa9c49f495b8d3e 0x17f414c8206927f 0x257e0d282bc92bb) (w 0x245a28bc5170cf1 0x20c08b49178a92 0x258e041811c92c3 0x47a4b2c0d50235)) (q (w 0xe8c2d8496781e6 0x1ad635a867892d3 0x1e3a4b5c6610581 0x23a6314842311d2) (w 0x5e44b6c34106cd 0x25c63cc86e892df 0x8924b9c0110e56 0x1d8a4bac31d065a)))) (q (q (q (w 0x25c6211801112e2 0x13724bbc7990ec5 0x16b24bcc6910aba 0x187c2d7497b8c3e) (w 0xc7c19882248c3f 0x25fe2b2858a92fb 0x34a378c6f30de1 0x19742d046f38556)) (q (w 0x6940f849818982 0x261615682249307 0x261e252869109b9 0x130a4c4c6ad0cf1) (w 0x262e342852b01c2 0x16924c6c19d0585 0x20da4c7c1a50bce 0xda24c8c83f071e))) (q (q (w 0xe3c260499384e6 0x1bac3748010932b 0xb0c33084c28dd3 0x265e25a86b48dd7) (w 0x266640f838f104d 0xb624cdc72f0f2d 0xeca4cec1df130a 0xa9c164499f8082)) (q (w 0xab417c86789343 0x268e0ef8225133a 0x1b024d2c1d50449 0x25cc10b49a7866e) (w 0x26a60de89a092e7 0x108a395c72b042d 0xc5c11247638ec6 0xcac18d82249357)))))) (q (q (q (q (q (w 0x1a144aa82c28637 0x26be12082ca935b 0x16ba4d8c08f02a9 0xe2426249b38c42) (w 0x26de32d86c2936b 0x424dcc5290981 0x130a371c6e50dc6 0x1622372c7db0a56)) (q (w 0x15744c349bb8a56 0x18a419d899a930f 0x266e35f86c304b6 0x7ca4dec3ad0b61) (w 0x30a4dfc1a50bce 0xa7c16c49c18126 0xa5614a80c29387 0x2716404855d102d))) (q (q (w 0x271e25982af0cf1 0x23624e4c16d0b15 0x1f6a4e5c6850a56 0x1ec05f49cd8a56) (w 0x272e07089ca939f 0x13424e8c12b06a5 0x5cc2c449d38a96 0x275e4c884c093ab)) (q (w 0x19e24ecc4af09d9 0x45217dc2fd05f6 0x23c4e742fd80c6 0x276e17a8332939f) (w 0xda24eec087023d 0xc844d549df8502 0x278612083349357 0x134a4f1c38909ad)))) (q (q (q (w 0xd0436149e5895e 0x197c2d149e78ae2 0x2924f5c2c313d3 0x49448e49ed84d2) (w 0x86c1a949ef8246 0x15d427449f18432 0x12dc27749f3896a 0xea426749f58d3e)) (q (w 0xc9446089aa93ef 0xc64193822493f3 0x27ee34084c48633 0xb6a4fec5950b85) (w 0x90c0aa49ff80be 0x1894313891c9403 0x281632e85c49407 0x78a503c5990b99))) (q (q (w 0x254416c8a0984ce 0x16408e4a0b8cee 0xb644ff8a08941b 0x259a504c4ef05b6) (w 0xc408c496780fe 0xbcc4f04a0f823a 0xb5a4f0c2cd0596 0xefc2e24a1183be)) (q (w 0xb5a50ac5951427 0x169250bc699069a 0x188c2e54a198712 0xefc50284dc9437) (w 0x17a42f08878940b 0x287e27d811c943b 0x24ea510c3bf09c5 0x16c2e8493b84c6))))) (q (q (q (q (w 0x233634688cc9447 0xb22512c0fd09a5 0x19d41664a278cea 0x28ae2578a249453) (w 0x42516c4550139 0x15e427546f18de2 0x17ac34d85d0945f 0x1a41fd4a318b32)) (q (w 0x28d60f082da9467 0xd4a4f3c69113cd 0xd444a34a3785e6 0x28e60df82cc928f) (w 0xb6a51dc26b05ad 0x28f615382dd04ce 0xb72508c69d1421 0x28f451b4a3f8d3a))) (q (q (w 0x26bc1664a4185ba 0x290e2bc88da935f 0x2102522c33705a9 0x251c16e4a47877e) (w 0x292e2ca85c49493 0x29361538a410595 0x2852524c6991491 0x1a6416e4a158d26)) (q (w 0xe8c0e14a4f869a 0x294e16684d314a3 0x286a29fc53f09a1 0x16642e54a1b876e) (w 0x295e01a84d294ab 0xe6c21189770e99 0x296633685b292ef 0x296e43f838f1165)))) (q (q (q (w 0x297601c82430385 0x1ada4f6c05d13d9 0x182c31c46b78c1e 0xf9e1c183e68c73) (w 0xf8a1efc38307bd 0xe1c2cd43e38706 0xf861c183e08b37 0xeba1dac3810769)) (q (w 0xe041d843af8702 0xece1c083b28763 0xf92278c4f909e1 0xe044cf43e58706) (w 0x28ae27b8a2a933f 0x184a272c0f509c9 0x180430a46138c02 0x7360cb81cc8c2b))) (q (q (w 0xa920e7c197039d 0xde41ce42a58332 0xe6e1bc839a873b 0xf221e5c37b0795) (w 0x180c31543c986f6 0xe661bc83988c57 0x165a314c6030c51 0x6540d645978c0a)) (q (w 0x6be0ca81ae835b 0x255a486c4f91219 0x6144e7495780f2 0x28562ed8a14939f) (w 0x232a52fc6931191 0x1a0c4c748cb8d26 0x267634e899c931f 0x24f2505c6691415))))))) (q (q (q (q (q (q (w 0x180c501493d8706 0x268e34e89a29407 0x42510c6931441 0x1b9c00846ef8dde) (w 0x4637680108dcf 0x85a376c727042d 0x1cd415242178e52 0x1ca639b82a48e4f)) (q (w 0x108a152c7390549 0x1d8421147358ebe 0x1ce63b284228e6f 0x108a3afc7670845) (w 0x1e0c2cb44238ed2 0x1d963c085968ec3 0x1aa22cbc77f0b2d 0x1e8c35447678f3e))) (q (q (w 0x1aa63d086a88ed3 0x1d5238ec79b0e39 0x1e6c37647558f36 0x1cd63cd87348ddb) (w 0x1cf22cbc79b0b2d 0x1e743ba473d8f3a 0x1dfe3ce87868eeb 0x85a373c79d0dcd)) (q (w 0x1e7439b42178f3a 0x1c1e3cc87068e6f 0x1d32390c7990e41 0x1e643ac474d8f32) (w 0x1c9e3cc87268eb3 0x423a7c7930e9d 0x1e4c39c40118f26 0x1be63be86f88e73)))) (q (q (q (w 0x1c42380c77d0e01 0x1df43a847118efa 0x1d6e3be875a8ea3 0x1bba3b7c77d0edd) (w 0x1df43af46ef8efa 0x1c0e3a487028ebf 0x1c4a38dc7490e35 0x1d2439247138e92)) (q (w 0x1bee3a486fa8e4b 0x1d12384c7490e11 0x1d2439947458e92 0x1d26433801e8e67) (w 0x7a216c42d003d 0xe0400f4385870a 0x1df63f3801e8703 0x7a3c0c865003d))) (q (q (w 0xe0c00f437786ee 0xe1e1c3801e8707 0x7a213c427003d 0x200c00f44318862) (w 0x1e1e42e801e8f07 0x7a3c9c84d003d 0x20d400f479990a2 0x1e76435801e8f37)) (q (w 0x7a3cfc86f003d 0x218400f47a190aa 0x1f9e42c801e8f47 0x7a401c81d003d) (w 0x1f2400f47af8f5e 0x7600e8434803f 0x10d200bc0170869 0x66c3b0401b8036))))) (q (q (q (q (w 0x1d860cd8764886b 0xb522cbc19b0b2d 0x1a7c5044765933a 0x207632f82c28f93) (w 0x169a41ac1a513d5 0x24d415f484d834a 0xc243ed4851834a 0x17a42f2887690ab)) (q (w 0xa8c150897290b3 0xaf416081a310bb 0x17dc1d1841690c3 0x70a433c49b10cb) (w 0x21ae16689af0066 0xda2428c68310a1 0x1a742e8486f8612 0xcd24f5c1d9133b))) (q (q (w 0xb342d782a90c36 0x17e40dc8a2905a2 0x81411c81c49413 0x28a60ed85f512ae) (w 0x1acc4d783350595 0xaac16646b38ce2 0x24aa531c1b914c3 0xd041b14a65928e)) (q (w 0x29a607084c494cf 0x29ae24d85fd0829 0x2472536c30914cd 0x1694300822d0882) (w 0xefc4144a6f8b46 0xf043744a71903e 0x29ce27084df095a 0x29d62b785690ebd)))) (q (q (q (w 0x29de45a838f1101 0xa9c53cc1b70599 0x22042f188b494f7 0x221c2f1887094fb) (w 0x25440eb838494ff 0x19ec33f88269503 0x207c2f188269507 0x22cc2f1887e950b)) (q (w 0xb5c1a7893a950f 0x17cc46a8207040a 0xd3e0ec86990c5a 0xafa544c1d90b99) (w 0x1352545c1a50d06 0x29740aa4a8d8712 0x129c4b84a8f85a2 0x6742d249718952))) (q (q (w 0x35432e82d11523 0x2a4e34084c70982 0x25ca4aac9550581 0x16224b9c1c90396) (w 0xcdc1ba4a958aca 0x253e2ab894e952f 0x7c254cc5590b11 0x108a54dc197032a)) (q (w 0x3542624a9d8a46 0x2a662918a98953f 0x1622550c5230981 0x2a8e29185578aae) (w 0x155a552c68b0b81 0xc2c1b445578a4a 0xf461e8840e954f 0x1e6a481c5471205)))))) (q (q (q (q (q (w 0x2aa600b801b003a 0x231400b801b0f3d 0x1aec29084c29557 0xd0e1a186c2955b) (w 0x1fc2557c6a50aca 0x2ac60ca819b0b46 0x1342559c5630b15 0xec1d84ab581aa)) (q (w 0x4040aa84d508a6 0x2ae619e8366956f 0x2aee1be83790981 0x2af612782530d8d) (w 0x1e1430a4abf850a 0x8b4560c6010e6a 0x2b1631486be9587 0x1daa563c02b0b4d))) (q (q (w 0x1852564c4850e6a 0x1bc43a94acb845a 0x2b361bc802b0732 0x198a567c6050b45) (w 0x6540f94ad18b2a 0x14c2e24ad3832e 0x94c12689fc95ab 0x2b662ca85a295af)) (q (w 0xe544b84adb8cf6 0x2b7655d84c3098e 0x119e23084670b81 0x2b7e19283230fb5) (w 0x2b52570c325126d 0x10e41cc4ad580a2 0x2b962ca85a095c7 0x1d8a563c1a7158d)))) (q (q (q (w 0xc944d04ae788f6 0x10fc22285a695d3 0x21a436d883295d7 0x2b2c397878c95db) (w 0x180c35f4aef8c02 0x1a9448d4af18c0e 0x1b6c4244af38676 0x1b544634af58d9a)) (q (w 0x2bd657a884715ef 0x172a57cc4450b41 0x18b42f88afb87a6 0x2bfe25784d495fb) (w 0x1afa525c68b1495 0x2c062b0858b08ba 0xfe2567c601159d 0x117c2c54b0388f6))) (q (q (w 0x2c1e0208380960b 0x1042584c48107f5 0x2c3624f8b0b8be2 0x1b0a587c69f05b9) (w 0x21145544b11866e 0x10e421e89809553 0x1e463c886289303 0x1682589c3671065)) (q (w 0x1b02300c6010c0a 0x113c2a84b158d4a 0x71c16f4b1789a6 0x2c6e00e83829633) (w 0x1cb258ec7970c51 0xd9a58fc27504f6 0x77c2e64b21867e 0x6c3d04b238c62))))) (q (q (q (q (w 0x2c9644d801d002e 0x1b0c362868f0c51 0x3c44d78a52964f 0x13ba46ec8dd0556) (w 0x2c9a529c69f07aa 0x24743c7833b0d4a 0x19443624b278e6e 0x1abc35d46c58d8e)) (q (w 0x17c41e984148d8f 0x134c22783b09653 0x540788b2b89a2 0x2cbe2b288c6965b) (w 0x2a82598c01b160d 0x745554aa1894e 0xf5458d4aab918a 0xa340614b1b879a))) (q (q (w 0x24e41da84129667 0x1cc24f8414966b 0x166e306859a966f 0x2ce620a80350819) (w 0x55259dc4b70709 0xc6c1654b3d812a 0x19dc16741018202 0xaac1674b3f94ba)) (q (w 0xfd4230858a9683 0x9e455c446188f6 0x2ae655d884e84f3 0x162a559c47b1565) (w 0x8a4141446788ce 0x117422d85c08507 0xb32233c4671577 0xfd44254b43833a)))) (q (q (q (w 0x2bf25a2c37b06f2 0x5fc4dd4afd8d2e 0x2d2632c8a5e968f 0x47407580770f05) (w 0x3e408f4b4b8232 0x1a7451a4b4d80fe 0x2d3e1c783f6946b 0x15dc5a8c05b07c5)) (q (w 0x288a5a9c4ed09de 0x16408d4a2380b2 0x19642704b5585b6 0x61c4dd87c096af) (w 0x2d6e03d811e96b3 0x13ba5acc16d16b1 0x1dc1c24b5d92a2 0x2d86155878296bf))) (q (q (w 0x13b45b1c46f07c5 0x154c4dd4b6589de 0x20142ef880e96cf 0x2dae2b289ba96d3) (w 0x1042528c3a514a1 0x1d2c1cd4b6d88f2 0x26bc0e14b6f8dc6 0x19f406a88d896e3)) (q (w 0x2dd60b6858896e7 0x16ba5bbc32706e9 0xbf25bcc61b037a 0xbf626283fb01aa) (w 0x5e45bdc55f0b15 0x2656340899496fb 0x4525bfc5990b5d 0x28ea5c0c0f300f6)))))))) (q (q (q (q (q (q (q (w 0x12bc2774a3b84de 0x2e161198ac09707 0x12bc2674b878b4a 0x2e2e1c785a49713) (w 0x1342195c32b1351 0x2d1a5c6c4cf007e 0x14044724b8f8aba 0x216c1d1884a9723)) (q (w 0x2e5653487c69727 0x16925cbc3cf0b95 0x6e41684b998bca 0xdf41bd89789737) (w 0x26604c88d6973b 0x25b246bc69b15f5 0x5c1bb4afb82ea 0xc241604b9f803a))) (q (q (w 0x17a41fb4ba181c2 0x2e625d1c37906f6 0x19fc1bf8379034a 0x2e9612281c09733) (w 0x2ae25d3c0870235 0x61c42b87c70a56 0x23e25d4c84f0322 0xe8c26948f98d36)) (q (w 0x2eb6525885e9757 0x212a5d7c4c5109d 0x1aea5d8c85f11f2 0x1a843314bb38a96) (w 0x5540178116976b 0x11bc277402f81e6 0x64408c4bb789da 0x134422784d29773)))) (q (q (q (w 0x2c5e58b84d09777 0xd9a5dec1790b11 0xf6c2754bbf8502 0x2f0e0bc83669783) (w 0x81a5e2c3a30b59 0x1ae41654bc780ea 0x3f451284d70cee 0x13d448146b98a06)) (q (w 0x3dc4e94bc9895e 0x2f2e25784f713a7 0xde41be8a9f022d 0x122c20b4bcd8cfa) (w 0x2f461ea8938979f 0x16125bac52116e9 0xe842074bd388f2 0x3544974bd58922))) (q (q (w 0x3f41d184d697af 0xaac25b80d297b3 0x253400d4bdb81d6 0x12cc268494d89e2) (w 0x2f7e043841697bb 0x2e7e431801b173d 0x25325e0c5771781 0x253603b83d517aa)) (q (w 0x2eaa5eac0d5022d 0x16642d84be18966 0xde41bd83f697c7 0xde41be8a9e97cb) (w 0x15d42bb8b9e97cf 0x2fae2fe880097d3 0xdda5f6c4b509d9 0x12dc47c4bef81da))))) (q (q (q (q (w 0x2fbe07d8bee97e3 0x1cfa5f9c08710d5 0x16642d647078e0e 0xe8c2064bf58746) (w 0x2fde1e6848b0bee 0x103a5fcc17f06c5 0x2fee275807708d6 0xdda5fec0770859)) (q (w 0x2f625ffc07500fa 0x5e41b14bd98a06 0x3f427b89289803 0x2e261d18b889253) (w 0x2e7c4fa8bfd0825 0x213a5fec8631636 0x3b4480c7c71202 0xabc06980d501d2))) (q (q (w 0x14745f4837710ae 0x2ff425a84ed14a6 0xb7a5fec69f06f2 0x124c20b4c03866e) (w 0x1f225fecbfd180b 0xddc15784b711f2 0x1f265fe808700ee 0x12445cf8be917d9)) (q (w 0x3ec4804bfd8d3e 0x215c08d80d501e6 0x105c209846917fa 0x1f261bc87c900fe) (w 0x472480c0fd175d 0x154c5f488571392 0x11e434f84b509da 0x11a423584ea975f)))) (q (q (q (w 0x1f1a5d7cbaf173e 0x1a453487ad139e 0x6fc400881b1746 0x213c1bb81bb0cfa) (w 0x12dc1ed84730b62 0x13b42758673095e 0x212c34f837906fa 0x185c43443db8f92)) (q (w 0x13bc33984738b5a 0xf6e34f83db08de 0x1f1c4e7c1850f59 0xdec1fa89bb0902) (w 0x24ea5d1c16d06f2 0x81c16d82d5055a 0x217c40081d9040a 0x2ff643185df0bd2))) (q (q (w 0x213a5e6cba31799 0x145442b8bcd099e 0x12d4276855317d2 0x2ff45d783db173e) (w 0xf6e34f87c91096 0x12bc267854710d1 0x2f3633985ac975f 0xdf44b2c9650989)) (q (w 0x2ebc427867d06f2 0xabc16d43db87b6 0x20040ec8bff17d3 0x301e2ef85e910be) (w 0x212c1ed806317ca 0x16b21edc69f0f92 0x1f2633985b1174a 0x215a5d2c49b082d)))))) (q (q (q (q (q (w 0x157c26e4c098abe 0x30361be837b1817 0x30464298c0f8d1a 0x21a2609c85707b6) (w 0x15c44364c158d9e 0x13746098c15182f 0xf6c429837b0d1a 0x35448043db86fa)) (q (w 0x217a480c37906fa 0x7641024c138d3a 0x2f860768be0982b 0x259260cc0770239) (w 0xde41be8be500c6 0x11bc5cf49658cfa 0x133c27784ed0a2a 0x2ebe34f84af175e))) (q (q (w 0x175c5d78965109d 0x10245ae496587b6 0x171406a81c70236 0xdf41bd867d098a) (w 0x1a7c2eb837f06f2 0x2ebe2f6885f0d16 0x134c52980fb06ed 0x2ebc42784af17c2)) (q (w 0x25961ed89651096 0x13725d7c5f707b5 0x4743d6818f1812 0xdec5f2806300d2) (w 0x17e4400868d06fa 0x2ebc42583db0bae 0x217a1edc96510a6 0x6041b449658bd6)))) (q (q (q (w 0x3026282884a975f 0x306e43189470ec9 0x16d260ec2450b59 0x166460d8c1d0c36) (w 0x1a2c42f868910da 0x3076345885f0bd6 0x11ce2f5859908e5 0x2ff260fc0d50229)) (q (w 0x15c426e4bfd980e 0x301a610c853180f 0x307a603c37d06f6 0x1a43d684c5031e) (w 0x2ea419b8b129847 0x12ec08a82d502da 0x1be43914b138cfa 0x7ac05981cd00d6))) (q (q (w 0x964589800d000e 0x17045a280d5038e 0x2f9403184c50b8a 0xdfc1bc837d06f6) (w 0x1e33e85df07d2 0xb52006c2590c55 0x303442941eb9622 0x13dc612c857181b)) (q (w 0x309e003884f0a02 0x212c28284fd1849 0x217c60e83db184e 0x71c2e243db88e6) (w 0x2eb60ec8bac88e7 0x2e644004c1d838e 0x214c27b89e4984b 0x2dd426749e5981e))))) (q (q (q (q (w 0x27945f7805b023a 0x12bc27684ef0aa6 0x303c429869f09ee 0x2dd61a682d493cb) (w 0x2ec62f185d91761 0x212c612c0871849 0x24fc031881b17ca 0x35443487c70236)) (q (w 0x2ec455c84c50a56 0x213c33d837906fa 0x1aec4be87c69763 0x148429588690c22) (w 0xde44318ab90b42 0x30a633d884f06fe 0x179442f81d91001 0x99c6148c2b8bb2))) (q (q (w 0x19bc33b895105b2 0x1f1a4a8c69f1762 0x354434881b127e 0x2ae42628b990a56) (w 0x213c33d837906fa 0x2ae45d688009573 0x2eb60e385e306f6 0x6740ff82731625)) (q (w 0x2ffc26285a501aa 0x2eb440082db055e 0xdfc1bc837d1572 0x212c2f1884f0cf6) (w 0x1a7c4f2895109fa 0xf6c42d8c0f10a6 0x200424d8bde93cb 0x216c2f185e51096)))) (q (q (q (w 0x2ae64f2885707b6 0x2c4e1ed8c2510b5 0x21bc5f280b31689 0x62441987ad0f8e) (w 0x215c0b68191031e 0x2e92059c84b13ca 0x2eb64f288571626 0x2cc5f280630239)) (q (w 0x2ae45d6884b1763 0x18c54f8114975b 0x212c2f18be50166 0xdf42808505109e) (w 0x19ec4f2885706f2 0x2ec2059c3db10b6 0x2cc5d685d707d2 0x21bc1408bea9763))) (q (q (w 0x62441987ad0f8e 0x4740b68191031e 0x2eb44f288571626 0x2ec442540b38166) (w 0x6245ca40b38166 0x2ae62eb8ab89627 0xb325cac1d905b5 0x302455c4bad81fa)) (q (w 0x215c1ed885b0bc6 0x2d0c2d249e593ca 0x19ec1bf83791202 0x206c15383db10b6) (w 0x21a2059c9e50166 0x64452686690a7e 0x3f44d781191492 0x27d21edc2a710c6))))))) (q (q (q (q (q (q (w 0x2d5408d8b070806 0x6444f8453f8d3e 0x24340eb8c190386 0x14fc0758b07129a) (w 0xb7405988630082 0x2406153869f05b6 0x30640c88a410591 0x243634f82a7121a)) (q (w 0x253601a803f0235 0x13245218a6710d9 0x20cc3e381050612 0x4740b681910312) (w 0x64059894d1036 0x16402d8b5c8993 0x10a42bf49e58d3e 0x2ae61bd8c1c9483))) (q (q (w 0x215a4ecc69f13b1 0x2d0e28084f71822 0x215c3d684811689 0x304c5fe4b55831a) (w 0x29b25d8c5d70bbe 0x2f2c6104a6d82e2 0xdf41bd8a6d0f8e 0x2ff64348beb8d12)) (q (w 0x206c5fe86cf10d9 0xf6e4348b4307b6 0x21a25a1c68d09b9 0x2fac4364bfd8d9a) (w 0x214a5f5c86917fa 0x21b452689790d3e 0xa9c07e89af1492 0xf6c42b8beb1036)))) (q (q (q (w 0xd541be886306f6 0x2fae07e8ae087b7 0x2eec2378537173d 0x12bc27684ef09a2) (w 0x2ff6434869f09ee 0x4742648b551095 0x2ff45f789e507aa 0x1a7c27b84af09de)) (q (w 0x2fac3448c0710a6 0x132643483db1066 0x20cc26486d110d9 0x17421edc86907b6) (w 0x217c4008675127a 0x30ac2ec85e505b6 0x212c1d183a510b6 0xf6c2eb80b31762))) (q (q (w 0x2ec42ec8b928993 0x2cc264869d10be 0x9bc11243db87b6 0x6d416d82d5055a) (w 0x452264c86303b2 0x2d1406a85831746 0x2f9403184c50982 0x213c33e837906fa)) (q (w 0x2d564258bb107b6 0x21a45c9c5210d75 0x9045cf86b10982 0xde41be8c1b0c6a) (w 0x16ac1ed884f0cfa 0x18d60598b550742 0x13f447c86770a7d 0x13144bc80d510a6))))) (q (q (q (q (w 0x2cc1bc837d06f6 0x21b41ed884f0cfa 0x214a29fcb550c6a 0xdec5aa83d3130e) (w 0x46a31ac3db109e 0xf4c201885317ae 0x213c059837907fe 0x112432443ff87b6)) (q (w 0x306c11c83ff075e 0x14fc2e5863510da 0x16ac2cc869d07b6 0x18c61144038166) (w 0xde41be8bb117ca 0x14fe1ed884f0cfa 0x7bc3d682811065 0x46403180830322))) (q (q (w 0x214c49780d50236 0x71c0f0837713ea 0x212c1ff85050ba2 0xf6c42783790a7e) (w 0x67420188570d3a 0x5041b144038b32 0x64426087c71066 0x35408c816d0312)) (q (w 0xb644298337125e 0x7841bb82af13ea 0x212c1ff85050ba2 0x19f41bc837d0a7e) (w 0x166434e83db109e 0x12dc5ce88528c6b 0x26cc60d89a310da 0xddc434859910c6)))) (q (q (q (w 0x16641ff85d103c2 0x1a7431a88570806 0xebc30f886887ff 0x2cc2cc83db07fe) (w 0x2ffc10243ff8806 0x173416d84c9055e 0x1a741ff880103b2 0x14fc42543ff8b32)) (q (w 0x10460a8801074e 0x100e05983ff006a 0xe9c2018b5510ad 0xb321ffc0b307fe) (w 0x102c4254403854e 0x2cc08c8115184e 0xa041af44c98d16 0x63c3e387ad0282))) (q (q (w 0x273a29fc16d0312 0x14ac1b387c70502 0xcdc419853f10ae 0x132416a816d1752) (w 0x13042e280d5038e 0xdf41bd85e1098a 0x213c33e837f06f2 0x303229fc68b07b6)) (q (w 0x2d54043811b09fa 0x35429f88010d16 0x19f41bc837d098a 0x187e42f83db109e) (w 0x18d60dc80eb0599 0x47230fc3ff0c3d 0x268e28286b1810e 0xf6c427867d17cd)))))) (q (q (q (q (q (w 0x273c58984c8939f 0xddc15786351036 0x213c33e837906fa 0x217c29f880107b6) (w 0x132630f885707fe 0x212c10285df08e5 0xdec01a83a70082 0x200434580b306fe)) (q (w 0x11ce1ff885f0a7e 0xd9c282816d0239 0xd2441980071096 0x81c19b82731276) (w 0x75c03a82d5040a 0x187c42b84730992 0x217c345853f1002 0xf6c427886307fe))) (q (q (w 0x25921ffc5f9000f 0x1c1ff88010a7e 0xf6c27e8950800f 0xffe608800710b6) (w 0x305a239cbf30235 0x13261bd88e70d9e 0x132442989011219 0x213c23980eb06ee)) (q (w 0xffc42b8505129a 0xa9c059800707b6 0x2c4c08c44c990d2 0x213c33e837906fa) (w 0xffc42b850507b6 0xdf454f84c91036 0xf6c427867d06f2 0xfc4cf840287ff)))) (q (q (q (w 0xf6c00383ff0766 0x62408a44c98166 0x206c53487c70a7f 0x19f41bc837d0992) (w 0xecc01f8035109e 0x2cc1ed800707fe 0x120414d87ac8993 0x178c55c8b4503fe)) (q (w 0x267c5cc88011096 0xffc1d9803510b6 0x215c05983db000e 0x100c40d44c98992) (w 0xecc4cf803f0992 0xf6c059800707fe 0x2ce1758360800f 0xda21d9c721039d))) (q (q (w 0x1dbc39143db82f2 0x6e420143ff890e 0x5c00e87988993 0x1e6230fc88d0036) (w 0x2cea3ccc0eb01f2 0x1a6c27584ed07ba 0x6e415482c88f5b 0x1f1e1e289868593)) (q (w 0x81a143c2871229 0xb5a429c1d50516 0x1a542e5485f8d3a 0x18b434a85d291cf) (w 0x243602081c09203 0x73248ac32f0f89 0x7362e085c504b2 0x1b1a4a6c59913d5))))) (q (q (q (q (w 0x1bc2363c22512fa 0x1bca4a8c0db01c6 0x7fa4b2c4b301e2 0xb02018c03d0062) (w 0x140c08f485d90ba 0x5dc2c5499f810e 0x3e44d749cf8902 0x464041850694d3)) (q (w 0x13ec2754a9f822a 0x25362f7894c9573 0xcce10c821f0665 0x1aa2589c45b0791) (w 0x2043ef4b3b8ebe 0x2b40b54b458f4e 0x1e9c4b683410252 0x1ce40c286a90e1e))) (q (q (w 0x116c21d87bf0ebe 0x2df42c489bb1532 0x129433e866309ba 0x84c0cd800f0332) (w 0x157c34687f50fca 0x2d5625989d28e1f 0x17643ef84c90fe1 0x3e451c4b998bc2)) (q (w 0x65c3498a12973b 0x13f43f44a138336 0x29e60818a78973f 0x2ae25d1c17106c5) (w 0x6545c54ba98af2 0x28ac3f64bb18336 0x169450987eb0712 0x1fa43f9867b1762)))) (q (q (q (w 0x17e42fe85f30fe2 0x2f5e2eb819b032a 0x3d4263852b0f7d 0x1fb434f8a4d01aa) (w 0x1fcc2e28a1307da 0x66c2fb85eb0fd2 0x65c0f983550d7a 0x1f7c2eb8689032a)) (q (w 0x1dfc37b4be597ae 0x2ec4220806d0c2a 0x2f943f88ab10b4a 0x65c54d81f30502) (w 0x66c0ca800b000a 0x19f45eb87df041a 0x1594468400b8bae 0x130c3f68b0f066e))) (q (q (w 0x3543df852b11b2 0x2c3f18ae109ca 0x2e3fc82a70cfa 0x5fc3bfc2ff14cd) (w 0x3f43df87e30596 0x2c3f5894117d6 0x1fea005c7f9054e 0x2e3fc800b0d9a)) (q (w 0x1fbc4a0c6d90ff1 0x3e453d400b8016 0x1aec3088ab0961f 0x176446c87f90a42) (w 0x81416381b90fe2 0x1df433e81d700ea 0x3f407580f90fd6 0x1fb4332800b01aa))))))))) (q (q (q (q (q (q (q (q (w 0x2ac634e87f30d3e 0x5b423c88ff0fdd 0x11cc08a84110a0a 0xe243f483b7010e) (w 0x65c2d28a130b8a 0x2c153819b032a 0x1fb434c87fb0d0e 0x1a743f98b990d3e)) (q (w 0x2ac426487f10cf6 0x8941a48a4c91ff 0x1fdc20181b11492 0x2ac647f82dd147a) (w 0x2f5e07580f90ef9 0x23fc16d81d71562 0x2b843fc48ff854e 0x192401c8a2c9563))) (q (q (w 0x45424f81850182 0xa0403187e90f4e 0x1f8c54d81f31426 0x9ac13482611562) (w 0x1f7c0058195032e 0xa9c166821911fe 0x1fcc5cc869f0fda 0x2e8c3df42698d3a)) (q (w 0xd2c3f187f9127e 0xbfc13482d5066e 0x9a651e82a70596 0x28f2135c1df140d) (w 0xedc0304a078d3a 0x9b40f985c500c6 0x3ac07c877d05aa 0x9a40cd8195032e)))) (q (q (q (w 0x281c3f985e10d16 0x2f5a5ccc8ff0fbe 0x9a61348b9903ba 0x1fa43f883d31461) (w 0x1faa5ccc5e90bca 0x23ce33e87f911e6 0xe8425b89890039 0x185c2d785ad160e)) (q (w 0x7842e5862f0ff2 0x1a743fb8b9907a6 0x1fcc2f287f10b32 0x26262f487e90bc2) (w 0x12945cccb930981 0xe8c11287eb0d5e 0x16bc2d681bd0712 0x1fb43fc89750c2e))) (q (q (w 0x9a415387f71312 0x1fc42cc800b11e6 0x1fa42f087f30bca 0x23ce47f87df0bd2) (w 0x275246cc67d11b1 0x15944ea49898a56 0x1fba5f3c52b17cb 0x293c3fd8be70dbe)) (q (w 0x12840c780c497cf 0xfb421c8ac897df 0x130c263858d094e 0x2fbc3f7852b02fe) (w 0x2f9c3f182810f4e 0x1a2c2e285c308c6 0x1fac3df87f30cfa 0x3f407a81e100ba))))) (q (q (q (q (w 0x1f940cd80d517ae 0x18c54d82730fea 0x23cc0ca819703e6 0xa9c16d88ff0fbe) (w 0xd8c17f82ca8fcb 0x1fd60b6818d0fc6 0x1e9c1408ab10fc5 0xcdc3f281150fea)) (q (w 0x18c54d82a705ba 0x23cc0ca819703e6 0x1faa3f2c8ff0fbe 0x139407e87bf17ce) (w 0xa9c3fb89ab126e 0x185c3f8426984d2 0x18442828adb0dc2 0x1e9c24f8649082a))) (q (q (w 0x188c13487e30502 0x17142e187e9076e 0x1a743f687f31426 0x1f9434386990d3e) (w 0x2a6c139800b0336 0x6540cb81f300c6 0x2e47f87df11e6 0x2bf2134c8fb09c1)) (q (w 0x279408e46878b32 0x1f9633b82cc8f4f 0x2eaa3fac1bd1365 0x1aea479c4af09ea) (w 0x11441d748fb85fe 0x23fe03181f288a3 0x16bc2d88619075d 0x2f5e23a801a9563)))) (q (q (q (w 0xb2246ec4b311b9 0xfac2c24be7862e 0x2fce03a811497df 0xb6c03e82af0ef9) (w 0x1a740ec8bf3022a 0xfa426c83e517fb 0x177c50943e597e6 0x1a142f18bb09427)) (q (w 0x27725d8c00b0fc2 0x25343f849dd8a0a 0x284c5d883e50fe6 0x1fa4043811487cb) (w 0x21c28343e587ca 0x462509c119022a 0x185c2cc85ad0816 0x17843f887e90fe6))) (q (q (w 0x7cc2eb85e50bd2 0x4540ca819700c6 0x65e3fc83e50fbe 0x5b40c3870f0fc5) (w 0x6540cc82c287cb 0x354205c00b0fc2 0x262c3df83e5032e 0x1a1425289410fde)) (q (w 0x1d020cbc00b0fc2 0xf96189839b0e9e 0x39a387c0d513c5 0x3c00283130e0e) (w 0x1622106c213041a 0x4e43fd82138aba 0x1f8c10686d10282 0x198a09cc1970ff2)))))) (q (q (q (q (q (w 0x664255820d8d46 0x2c3f0867f0336 0x1d0621d85328e0f 0x15743838b7d177a) (w 0x1c243bd86cd0ff6 0xafc09c830901ce 0x6644a087ef0816 0x1fe40ca800f000a)) (q (w 0x2c3f0867f032e 0x116c32c8978800b 0x1a74135400f9602 0x1634680048273) (w 0x65e23781d907c5 0x104a135c5d91495 0x2f5a383c3a700fe 0x23e42758939096a))) (q (q (w 0x1c1c5f8877d1446 0x1a6c2cc83d30b96 0x1fa400287ed0fee 0x1c1e2f285e90fe2) (w 0x23e2384c041075d 0x2ed435d47bf89fa 0x66c0cc8521097a 0x66e00587e10cfe)) (q (w 0x60408a8a9b1689 0x1fbc54a816d06ba 0xafc17f819b01aa 0x1fc430b8199032a) (w 0x1b6c3f1840b1762 0x1a2400587e10cfe 0x1fac27d86cd0ff6 0x12f600287ed09ee)))) (q (q (q (w 0x1f7c5fe816d1529 0x12f42ef85e90fe6 0x185c15f82ff0336 0x102c5d880d50fe2) (w 0x66436687fb0d12 0x2c3f0867f032a 0x13ec3f784f70fd6 0x2e7c3fc80050fda)) (q (w 0xb520cdc0050fda 0xb6a205c11d06de 0x27d415784ed032e 0x21c03e877d096e) (w 0x1fb434f811b13ca 0xb0c06a819b000a 0x1f8433f81950332 0x1c1c3f940058016))) (q (q (w 0x1f7c0cd85d70bc2 0x66c08d4197800a 0xb0c06a8ad300c6 0x66433f80050fbe) (w 0x65c0ca800b0fc2 0x2e1bf8760800b 0x165a0cac37f0869 0x3f43cc419786fe)) (q (w 0x66e27a8b888333 0x2fc21bfc50317c1 0x13fc433443589fa 0x13fe34f8b82897b) (w 0x214a2cbc69f123d 0x13d45fb47078be6 0x1df6341884c8ec3 0x2b6a359c6ab0d65))))) (q (q (q (q (w 0x1a7c5ae47998bb2 0x9e60ba82788fbf 0x25523f0c0131451 0x1a044c047e38d0a) (w 0x1fae34188348fd3 0x9a2279c69f09e5 0x199c2e942698d22 0xaac31a45cf8b9e)) (q (w 0x18d62598b2c8ba7 0x1fa23f0c0790fc1 0xfc59a47e98876 0x179445647ed8826) (w 0x6c457447ef8bc2 0x254454e84c08fe3 0x11fc23d806512e2 0x1407183f507ee))) (q (q (w 0x148c29484228fe7 0x69434185a48fef 0x7459847f98b2a 0x20d650e8b688ff7) (w 0xb02426c5d90ff1 0x6ac16148538cfe 0x247e0028b6e90cf 0x1fda49cc44f0e11)) (q (w 0x1a144ca84c512a2 0x16a41d84941800a 0xe124aacbbb0082 0x19dc019886b00ea) (w 0x278e1df85c09303 0x128c5464a238b2a 0x130a514c4dd07ea 0x2072546c65d0c96)))) (q (q (q (w 0x594178464b8c96 0x812093c6a7024e 0x205a40ec07503ae 0x1c140724a958bca) (w 0x6ba54dc0050dc6 0x3e45ad4a9d8452 0x2b6e075811895a7 0x2ba607e8b711759)) (q (w 0x2c062808191023d 0x135253cc2a714f1 0x109c21883810aa2 0x2cc61d884d4965b) (w 0x2cd62b2855f113d 0xdc40ff81d313f1 0x19dc5968075022a 0x3f42e981b9059a))) (q (q (w 0x2d16191832514f2 0x2cb403a83730229 0x3f416686770556 0xdce191832514f2) (w 0xb525aec3251181 0xc945408b2d03a6 0x29e45ae89ab0646 0x26ae07e811506d6)) (q (w 0x4b421485191661 0x26ac096c4b312ca 0xc5c2818a7901fa 0x2cb24b2cb450646) (w 0x4b44c0c0fd1302 0x2d141b9896500ea 0x3f419283170646 0x3f449b850314f2))))))) (q (q (q (q (q (q (w 0xdce0e981fe825b 0x46a4b2c34b1285 0x26ae09680fd00ea 0x29e41038bc71301) (w 0x26060dc8323064a 0x47e1b881fb023d 0x81c4c080870c69 0x3f4096811f0372)) (q (w 0xa1c1b98224823f 0x2c5c596843300ea 0xc5c19186770556 0xb441668321064a) (w 0x7ee0968a7901fa 0x46a18bc3851659 0x4b407e81fb03f2 0xec403a895c8643))) (q (q (w 0xaac5dd84d30702 0x29e407e82cb0cee 0xc840fd81b9025a 0xc5c4ae863486e3) (w 0xc8c08f81fd1356 0x6e41908371064a 0x3f453c812d03f6 0x5cc0bb87a4823f)) (q (w 0x3c45318634825b 0x7f602f84ea83f7 0x27ca18bc05b09d5 0x1afa190c69b07a6) (w 0xf221b8c6a30ace 0x19cc26a43738eba 0x162c21d85888c6b 0x266e002899a9303)))) (q (q (q (w 0x280a4d5c00513dd 0x1443049ef800a 0x25ce002897290c3 0x1b8a4f9c00514dd) (w 0x1400846e3800a 0x1b9e00286e68023 0x1bc24b8c00512e1 0x1437446f1800a)) (q (w 0x1bbe00286ee8dd3 0x1cba396c0050e59 0x14395472f800a 0x1bb600286ec8e57) (w 0x29ca10bc005042d 0x1456e4a03800a 0x29be0028b2694c7 0x2c7a48ec0051239))) (q (q (w 0x145664a73800a 0x2a060028aee94f3 0x254242ec00510b9 0x11ec48e4005800a) (w 0x195632a89b692a3 0x1d44dbc1d7040d 0x2b760d489ee959b 0x1d04577c7390ef1)) (q (w 0x2c9e1a08c00963f 0x2472596c5150afd 0x2604598cac904fe 0x2840b54b458b16) (w 0x2da608484e096bb 0x17325b7c8d505b5 0x2dc62cc81d90bde 0x2e2643f84810f75))))) (q (q (q (q (w 0x1fe42d184410c29 0x2e7e0d286830b2a 0x199433881d105b5 0x8925d8c6bb0d8e) (w 0x19c435782db03a2 0x185c5d84bb58cca 0x91411c86489763 0x1bd637186f4848b)) (q (w 0x2cea5e3c56d0d89 0x298e3318a630a1a 0x1d9c59dc55d0d89 0x6c3f347678cc6) (w 0x2f5e453801d002e 0xfd25f0c6f10845 0x13b25f8c47b0772 0x2ff625b8bf78d3e))) (q (q (w 0x22f25ffc1a50585 0x552603c6890d16 0x173a604c249048e 0xc5c08b4c0d934a) (w 0x19dc33482d8981f 0x15b41dc84dc9823 0x140ca4c138d12 0xafa60bc3bf0782)) (q (w 0x174260dc67f0352 0x307634d81db07ba 0x2a6a610c4fd12c1 0x1a444a74a9b8192) (w 0x309612986289847 0xb5453281d11309 0x1b2e4a386ca930b 0x2f825d0c6851741)))) (q (q (q (w 0x1a745ca4c278716 0x30a628184d6972b 0x2dc2615c3a501f6 0x17b45e24b718d3a) (w 0xf82616c60d0c12 0x1a745444c2f80b6 0x30c60d281f69513 0x30ce3b187590791)) (q (w 0x2f1261ac56517ad 0x16325e2c60d0c12 0x1b6c4604c378a56 0x30ee2b285849873) (w 0x19e2580c0fb1601 0x183430784af0d3e 0x1bc41b94c3d854e 0x23045d987d886e7))) (q (q (w 0x16bc48685ac987f 0x1834304821d1883 0x311607981149887 0x1aea498c9310e91) (w 0x183c46086dd0a9e 0x10ce30484330856 0x46a2a7c17112d9 0x1b644604c4781da)) (q (w 0x312e139896e9893 0x30e44228c49114e 0x3a41c14c4d918a 0x313e0c2811701e6) (w 0x3134628c6cd1181 0x2ba61538ae8989b 0x16ba629c2ff1765 0x88c11088b11212)))))) (q (q (q (q (q (w 0x2a22111c60d0c12 0x306a484c60d0c16 0x286426a4a89860e 0xbfc1848c3e9433) (w 0x1bc260dc6090c1e 0x31562118c3f820e 0x168a62bc2a705b5 0x21f262cc22f046a)) (q (w 0x17642ef88b1178a 0xc04183872e978b 0x3176041841498b7 0x229a62fc6f10eb9) (w 0x13f462e48a79892 0x31761c787f89893 0x1b2630c1a303ed 0x2f5426146f58dea))) (q (q (w 0x2d4408b4bd5894a 0x25cc0f84b5189de 0x31960ba836898c7 0xf8a633c05f09dd) (w 0x15742c24c6980be 0x31b607b811898d7 0x253a637c4a30985 0x189435f4c71866e)) (q (w 0x9ec0fb4c738ac2 0xe5c2d24c758342 0xf1c1354c77834e 0xa42d243c78396) (w 0x2c5619d8b1498f3 0x22c20acc1590a25 0x12742c94c2d985a 0x31ee15082f0893b)))) (q (q (q (w 0x16ca63ec5290b19 0xd8a63fc60d0c12 0x1a6c45c4c81866e 0xcfc19d872c9907) (w 0x30b6616887c990b 0x31fc184895f1161 0x3cc01e803f0fb2 0x118c2114c8781aa)) (q (w 0x2fac27284329913 0x1ee25f5c2a7064a 0x11e424f858b0302 0x9d45a24c8b914e) (w 0x25bc0bc84671846 0x1a3443185ff0682 0x22c42ca83e915e6 0x19242f888b90bee))) (q (q (w 0x3134453855d1916 0x323640986090c16 0x9ec13a898112a1 0x25bc0bc8b7d1846) (w 0x2bcc43185ff0682 0x1ee24a8c8a70aba 0x21f2647c58b0902 0x204c4628c8d12a2)) (q (w 0x21145f588c092a3 0x297c5a2495192a2 0x308c32b8abd08ce 0x279c4b7817911a2) (w 0x1a3443185ff0682 0x22e4453855d15e6 0x254446282a7172a 0x323607a8a1297d7))))) (q (q (q (q (w 0x47c4fc8433030e 0x8844a88beb108a 0x10ce45384d90b02 0x170a4a8c38f10a1) (w 0x117448e4beb8cae 0xc1c55e89811923 0x5e45be86c51846 0x2bcc1a08b2712de)) (q (w 0x157434688630bfe 0x10cc41688a7118a 0x324e61c88448867 0x3112219cc510866) (w 0x96c2e14c9580fa 0x5e44534c9784aa 0x326e49f88c09933 0xafc0f8829f1631))) (q (q (w 0x327607d811a9633 0x21144628b27114d 0x2e9a64fcc3918a2 0x3d464d4ca189fa) (w 0x223464c89bb0fb2 0x1ee261ec8a7187a 0x229c0b681811842 0x10cc61e889a9933)) (q (w 0x128c5564c3d905a 0x294a556c6090c1e 0x192c4c74c9b89fa 0x22c4651c1a5071e) (w 0x326c43e83af18fe 0x3a44678749155a 0x10ac10e80d5190e 0x10ae409888d0cfe)))) (q (q (q (w 0x183c64c8b930b11 0xbfc219889b0c12 0x233e4538c9f1182 0x71c0f882751501) (w 0x1fcc29483b70baa 0x22e432e864b0982 0xe3c62e898f0b4e 0x18342ff860b034a)) (q (w 0x1fce453867f10c6 0x1b144f78689129d 0x1b342f588c51172 0x16242c2835908fe) (w 0x183c62186bb0a42 0x229c17f88630c12 0x317464187f28c1f 0x10cc44d860f1162))) (q (q (w 0x230418083070566 0x30f464f8c1b111a 0x10ac467460f9026 0x230417f84331136) (w 0x327c60d83090fb2 0x2114307887d187a 0x7fc14f898c8857 0x19fc62681d70b2e)) (q (w 0x3cc074874900ea 0x1f64219889b01aa 0x24722cbc8450612 0x1ee4307c27908fa) (w 0x162c4c081850a46 0x21c64c81170b12 0x229c43185ff09fa 0xb540eb89308bff)))))))) (q (q (q (q (q (q (q (w 0xf8c36484f28fe7 0xabc0698b9513a2 0x10bc1108749096e 0x712110c69f0fe6) (w 0x2b340ff83e38bf2 0x874110807503ae 0x323a10ec2b3189a 0x886453816d030a)) (q (w 0x874217c07d0229 0x131a10ec87d0442 0x17fc10e42218722 0xc1c219889b0b2e) (w 0x223418487d90602 0x211461e8c9f1836 0x61c636421d8856 0x87661c821c8857))) (q (q (w 0x2312219c38f11dd 0x229c10e856518a2 0x13ce0c08bbe843b 0x165e5d086611315) (w 0x235c44d855f1915 0x17a445c887d0c92 0x182430588130bc2 0x8742eb8c4d0c1a)) (q (w 0x328444d45ff914e 0x1d243ec855f01d2 0x6ec0c085970b16 0x11e424f82090f72) (w 0x21f4324882d010e 0x17642ef88b10446 0x182c4848acd1172 0x8742eb8c4d0c12)))) (q (q (q (w 0x1ba2111c5ff114e 0x88c64945ff81c6 0x17942f48c2c8447 0x88c4468bc51172) (w 0x204a304c21d0bae 0x2f1445c86091212 0x8742eb8223111a 0xda41858c84843b)) (q (w 0x18260298a9a8447 0x129434688cd09ba 0x69c0fb460b800e 0xb40fb41a78046) (w 0x1d2662f8b128c1b 0x25dc3a88c85178d 0xd823dcc3790736 0x1f6615282e905c6))) (q (q (w 0x1302176c2ed0a25 0x198a3f9c39515f2 0x85630382150e52 0x27f413584630c55) (w 0x1e5c565879903ce 0x27ba394cad70f1a 0x204e4fe81f10342 0x1ce639c87790a61)) (q (w 0x1372416c41f0a61 0x181410a48459626 0x116c291876290c7 0x162c26e89810b12) (w 0x163243ec4a50d1a 0x2452446c7f70fd2 0xbb4152489b864a 0x293c3e242ed8cb6))))) (q (q (q (q (w 0xba415248a78fba 0x7dc12681ce85d3 0x1540f948b183e6 0x230634683709173) (w 0x1afa462c7730a61 0x22aa467c6bb0d42 0x82c0e748d78db2 0x22c454e81af03ea)) (q (w 0x242639288b091df 0x1aa433149158846 0x1c7c38c88ee9263 0x231a4c6c6e70dde) (w 0x2a740fa48d791ae 0xfb448f498f83e6 0x1a6445e4aad804a 0xd9a57cc2db0d3a))) (q (q (w 0x2bcc111ca730446 0x2e4e18482bc9627 0x16fc3624bc5834a 0x108621085309837) (w 0xaf2616c3c51239 0x322261cc3070352 0x321448d86c50a1a 0xc4a621c6ef187b)) (q (w 0x2d043cd4c4d8416 0x45c0aa807714ba 0x62407a889b005e 0x20dc3e28847120a) (w 0x279c40c8a5d907a 0x1674290850d0a4e 0x31d46424b41871e 0x5ec09e806d06c2)))) (q (q (q (w 0x1d7c37d8a731626 0x314657980070846 0x1a7416e8337178d 0x13741e2884108c6) (w 0x1bc421184a50d1a 0x13740298007020e 0x317e1cb84a50d1a 0x1c39a8c511189)) (q (w 0x73c0d081f0918b 0x2bcc3918c3d14e6 0x118c1a08bc6987b 0x10fc62f88c5918a) (w 0x129434684dd00a6 0x31461c78397119a 0x2d0462888c51031 0x137402984c3087e))) (q (q (w 0xe3c1cb88cd0d1a 0x231633e84a5098a 0x1bbc37887290fb1 0x1f662ca86630196) (w 0x82c12a831506c1 0xa040f881cf0422 0x1bec2cf88b100da 0x1d74331873d0e4a)) (q (w 0xdcc1e480cb0eae 0xc5602980070fb2 0x297421f868d09ba 0x20c23ecc59d0a42) (w 0x1f64412882f0d9e 0x19f420f850d0a4e 0xe3c1cb88cd094a 0x29760038c548fb3)))))) (q (q (q (q (q (w 0x18ac3cc81e713f9 0x10fc52e4ac39586 0x13141cb80530986 0x212252ec67d094a) (w 0x29225a0c8470d9e 0x126c2064c51843a 0x31b62828c5f8be2 0x48c09b8a7306bd)) (q (w 0x1dcc298817102d6 0xb7437786e3066e 0x22ec4638695020e 0x10fc0038b410db2) (w 0x129434684dd00a6 0x11943ec8397119a 0x13143ec8a5d078a 0x2334462867d0986))) (q (q (w 0x4de252868d09ba 0x26bc0f080eb0fcd 0xa9c6288af914d2 0xf1409b88a31156) (w 0x1a3426e88cd14ba 0x130c26288c50fb2 0x20a209bc4a50cfa 0x31541db83c518be)) (q (w 0x4dc41289990a0a 0x14c21f8389000e 0x1674466868d09ba 0x131446287d9072e) (w 0x4de252867d0986 0x3ac3ecc0770f39 0x14145a68119023a 0x23160c886dd14b6)))) (q (q (q (w 0x231452ec6db1151 0x1b6441748c58b3a 0x231463fc82518ab 0x3d41918a8e918b) (w 0x131446281368647 0x85209bc67d094a 0x181433180cb0022 0x1c1cb81370c0e)) (q (w 0x1374029867d098a 0x4de46684a50d1a 0xdc41e485bb0cc5 0x1b210ac41f0a1a) (w 0xf1458988ef02f6 0x1ddc10a89770a62 0x1c743aa871b0df6 0x1d2c3a987510e9a))) (q (q (w 0x1c48f839b0196 0x1a3426e8053087e 0x1c5c39088ee86e3 0x247a1e4c7350ec6) (w 0x1dde0038755820e 0xf22462c72511dd 0x23be1dc83ed077e 0x1f14641c0f5127d)) (q (w 0xf2440c8527190f 0x1d541dc83ed077e 0x3226029843f108e 0x65c0ca87171189) (w 0x143447783708e2f 0x14c21f800713ce 0x19f4644868d09ba 0x1a3426e88cd000e))))) (q (q (q (q (w 0x306c4204371894a 0xb5416d83370d3a 0x2064462c1c7054e 0x23be252868d09ba) (w 0x1c9c0e782151859 0x1d6c10b871f0e56 0x23bc579827b14e6 0xb40fb81f3049a)) (q (w 0xdc40018391004a 0x14c21f80070cfa 0x2334252868d09ba 0x14c21f8776842b) (w 0x198c28683c886e3 0xf264c680cb0e2e 0xdc41dc83ed077e 0x14c21f8007094a))) (q (q (w 0x1c5e5a0883c86e3 0x198c14f895311ad 0xce40b547278a1a 0x14c405081711356) (w 0x108c48e87730e06 0x652381c0070e6a 0x6560f985bd1212 0x5c419c812302d5)) (q (w 0x1c7c3ba82170a62 0x1c0c23283c51162 0x14c25281950e4e 0xa040f981c7049a) (w 0xb438b81f704f6 0x233433e8371004a 0x129434684dd087e 0xee45f04215842a)))) (q (q (q (w 0x85426243718722 0x4dc252867d0986 0x85636f8a5c826f 0x293c45586dd118d) (w 0x1c0c5ba88308e07 0x4de10a81368e07 0x2bc410ac6d31185 0x4de09b88a50d1a)) (q (w 0x211a393c6f11885 0xd6c5e3475b990e 0x247422d84630b16 0x24723bbcaf304ea) (w 0x1caa477c3c50392 0x2f1c19f83b38766 0x7d44778c3308c6 0x1d6c5798c750eee))) (q (q (w 0x129434684dd00a6 0x24262958523119a 0x1b23bbc27b0eed 0x23bc37d8c59175e) (w 0x16541e288130fee 0x148c003868d0cfa 0x1bec37c8c3c9027 0x2f1c0c0833f00da)) (q (w 0x30cc22d84630b16 0x1d6c57987771026 0x129434684dd00a6 0x24242958523119a) (w 0x19d416f46f9800e 0x17c45e385d1066e 0x30cc41484630d3a 0x31d40fa81c711de))))))) (q (q (q (q (q (q (w 0x137402983b7087e 0x1ea237dcaf30d1a 0x116c2c58181161a 0x18c4098c331052) (w 0x266457987770df6 0xe2400386f91032 0x137402983b7087e 0x148c46684a50d1a)) (q (w 0x1be61c783970b3a 0x1d7c61987951585 0x320c3ee46fb84ea 0x242622d8b7c9027) (w 0x26ae003868d0df6 0xc5435482e70165 0x2ce48480070ebe 0x14c346875b1356))) (q (q (w 0x1aa61738662862b 0x137421f867d0629 0x148c46684a50d1a 0x1be41c783970a56) (w 0x127c5858828862b 0x1bec3d488cb0106 0x1bee1db868d0502 0x266437d868d0165)) (q (w 0xe3c37c83151032 0x1c33e859d072e 0x1374029843f0712 0x148c46684a50d1a) (w 0xfb41e440b38a56 0x129452f83910772 0x25ba18ac053087e 0x9430643c98eee)))) (q (q (q (w 0x10fc29183c88c1b 0x1c252868d09ba 0x1be63ad88188793 0x21221e4c52b0792) (w 0x121237dc8470d9a 0xb45be81f70502 0x1cd44bb876b004a 0x1dae291843f000e)) (q (w 0xc541e486fb1212 0x1374003867d0166 0x2ce46684a50d1a 0x1fda1e4c4631865) (w 0x1f5237dc053187e 0x5b419b8323147e 0x116c231858b178e 0x129426e86fb1196))) (q (q (w 0x1dde2ce852b0a42 0xdd43b2823f119d 0x118c4148bc7066e 0x129426e86fb1196) (w 0x1f0c19481870a42 0x1ddc10e882f0a56 0x8fe466868d000e 0xb62191c1870645)) (q (w 0x1b443ee46fb869a 0x20c2191c3230fb6 0xc8c3bbc82f0da2 0x14842ce8397047e) (w 0x1d5211fc0b30a56 0xc8e00384dd00a6 0x1b1423185bf1865 0x7cc0e382d5066e))))) (q (q (q (q (w 0x1c1918025005a 0xc8e34684dd00a6 0xd5445382a709c9 0xc5419187770a56) (w 0x1c33e80b3047e 0x129434684dd119a 0x1f5a059c523087e 0x2cc41588bf1906)) (q (w 0x130c26281370a56 0x231a059c4a50cfa 0x7842e84137949e 0x1a8458882d8847f) (w 0xd2c11243158cca 0xc8e10e82d90692 0x37c293852f17c1 0x8c01481f68eab))) (q (q (w 0x1a741e288408eef 0x1c3ad8a4d0eaa 0x2cc064884301aa 0x129434684dd00a6) (w 0x306a453c6bd119a 0x1cac39088b10682 0x1ddc0f9827504f6 0x26ae02980230052)) (q (w 0x2a6c09d814114cd 0x229c5788af31356 0x137402980b3000e 0x229e46684a50d1a) (w 0x204c561c2a712a5 0x2c3656188c69617 0x7cc0e38b0b9616 0x2c4630580230052)))) (q (q (q (w 0x29cc0fa80b900d9 0x5ac19e8339039e 0x116c23283b9078a 0x1bdc38f88630eaa) (w 0x4d437386ef0022 0x2c4406f813b027e 0x14c06480070cfa 0x2334252868d09ba)) (q (w 0x181c30286629623 0x229c58887169683 0x2b7c49b48a78166 0x229c15980b301aa) (w 0x141443f4b758566 0x6443aa81190772 0x2dd436d88a9117e 0x229c06484dd00a6))) (q (q (w 0x1c252868d119a 0x229e15980b301aa 0x23fa589c1711625 0xefc482811b118a) (w 0xb3434e819d1082 0x2c4c35e82a7149a 0x4437782b310c6 0x1c34684dd00a6)) (q (w 0xfb44828bd4918b 0x137433e84c100c6 0x108a47fc4a50d1a 0x3544624b758716) (w 0x13040158a9b0192 0x13740298007114e 0xacc05988cd094a 0x1caa462c67d0d1a)))))) (q (q (q (q (q (w 0x354570427784ee 0x2ebe46282b30166 0x2f1e45883bf10fd 0x167452d4bd583ce) (w 0x14140318bd5131e 0x13040c88119022a 0x1a3426e80530cfa 0x263e45488cd094a)) (q (w 0x18c0fb819d0805 0x263c4548191022a 0x1c64373871f0566 0x1a3426e80530dde) (w 0x2ebc00388cd094a 0x324260802b118a 0x354252867d119a 0x229e45382b30166))) (q (q (w 0x23160cf83070579 0xaf40fb83570ca9 0x263e012802d0586 0xc1c0f882590e55) (w 0xd041b086c50576 0x36c37486ef14e6 0x1c9a5d7c00701c6 0x1314462843f131e)) (q (w 0x1bbc58947278cfa 0x14c00389ab1536 0x20ac40c8af30192 0x1a3426e88a70166) (w 0xaf24c7c8cd094a 0xd0a4d5c19f0456 0x2af439543438d4a 0x1a8c2114b139356)))) (q (q (q (w 0x2f5636286c308c6 0x7dc32f8c591559 0x1cac0cf82c3057a 0xd0c5898bd5068a) (w 0x19f426184c5087e 0x137402986f10dd2 0x1c46684a50d1a 0x306e3468af11627)) (q (w 0x9d41ab872f17a9 0x1a8c2318738985b 0x7d261ec91b0d8a 0xe6c1f683bf039e) (w 0x321439587510e42 0x2e846168c3d067e 0x41c60d4c2d95e6 0x1b6441e4c1b919a))) (q (q (w 0x130c60d80030e4e 0x137402980070cfa 0x1a3457888cd094a 0x214411a83129837) (w 0x2bcc5d74c438b4e 0xdc460b820c98eb 0x36c252838f0716 0x1b6463a883c841b)) (q (w 0x14c4c78af11836 0x2334252868d09ba 0xac1c7898c931f 0xaf411a8614931b) (w 0x2c4a60dc1a50fd6 0x45263ac8cd020e 0xefc4584c878322 0x2e437a4c8987da))))) (q (q (q (w 0x263e36d898e9917 0xe5c16182a31625 0x19f425284c5034a 0x263c453882e991f) (w 0x14c6168846914f 0x131421f88cd09ba 0x1a3457884a50986 0x2c4c151867d0582)) (q (w 0x1c0d181a5033e 0x211a616c68d15e2 0x30b416182a30e4e 0x1374029800715e2) (w 0x19f426188cd0d1a 0x149c1894c2d894a 0x1c8439d88b111de 0x9344d5872b0dda))) (q (w 0xaf40f981f70542 0x14c0d180250586 0x10fc466868d09ba 0x129433e84c3098a) (w 0x30b41aa8c750e77 0x211a616c8bf000e 0x14c45f8343175e 0x175f))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,222108194734179),(6,1648386740299874343),(7,38387748641262869798314016),(8,1805979735667294212),(11,1053962173398220933),(13,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(23,8117540273316546453637),(24,792726454291046533),(76,544759511306622050728527675525),(89,415979288739577498482359214100),(128,8634035592734449189021),(143,1008923427472842921),(147,3357577669831729274895),(150,85771571437601),(155,138551418593406),(156,1071984270167023791),(172,36875705900513246224834593),(202,257521754969624567618824372230),(203,213861857525859),(204,99515802632276),(205,1031445275377049801),(211,3837377657284981858309),(214,10773348923201055662084),(215,10773348927599370608644),(230,727944410248868925175312482310),(231,1324114368627269638),(245,747667365320114270),(253,7969952816526467080339),(254,999917878961823879),(262,95043462333967462457727414593742225031099345015054342),(265,572010485164728352),(266,15100526699),(267,1769972931565568044),(270,235),(272,414377899861377029),(273,1000293939048362536085582250013),(287,9076843046387410583687),(290,1071984268623061157),(308,572017632124526614),(309,56631627399206),(315,119687567112827634096349201),(316,4362461201),(321,11215841098488600633360),(323,1053948428160475305),(330,7674624745369370738828),(338,1819486138784964626),(350,32988905898004),(354,756686656652083240),(356,1031427681311695017),(362,1556646),(366,16510337205),(372,1819488887564034066),(374,1000283964893958988116212998162),(381,1108009767241474203),(382,396175875257396130599045505092),(394,1130501371528659038),(395,999917878961578119),(396,1053948428361777309),(397,1053946228801650845),(400,8523409192380991725769),(401,135252883685548),(405,125906229502109),(409,1135012671898681519),(417,69826907979835),(423,1148546563343458440),(440,144294679154210597108698960016868626284550),(441,252563344724350999821138575364),(443,80273342496835),(447,125908377215123),(448,108311694327940),(449,109411205955716),(450,116008275722372),(451,124804368744580),(460,11953868503918762827780),(461,11953940561512800755716),(462,11953940565911115702276),(471,954875284611965060),(472,1026932878649892996),(473,32040297616812779986280454),(474,1026937276964839556),(483,463926292795170823),(484,2251609940124593074095894045409286),(485,12027736550504854511622),(488,65289669037080275546341511),(493,53330676514864),(495,1035945575865450695),(496,963883583378350214),(497,8596993480850920480900),(498,16616891588725547927190913084222046212),(499,1035945575865442438),(511,10884011393588319059984),(513,12148048020),(517,118760209170568),(528,12839415813244776448028),(529,15053020595190753755202),(531,112709740839044),(533,118761551569053),(534,113809252466820),(535,92919471177861),(536,120406322233476),(537,35062686146501874832449572),(538,127008023060627),(552,1067469673342738564),(560,3837359659931050475552),(563,35667149065323536439697440),(569,8412688185644134318228),(590,68010268698602296885641361),(606,1031448024021803144),(611,50583239688212),(612,125906229469332),(623,51682885550102),(626,106115020243101),(629,122060287959238),(632,123709488226505),(633,436884902143926289),(639,118761685950662),(651,9076816019291618558130),(671,123705595429000),(679,69823350833181),(683,572010485097168925),(715,436895897461628957),(717,15436906723),(743,1071984270166769830),(745,125906229469331),(767,119989023840511190087385094),(768,522476387627212868),(772,21460868502579972841578500),(773,28412966877247168575610884),(774,468412297619251205),(775,17614238560735380151424584671998345233),(777,200118431940684),(778,200118431744044),(783,981901280825409620),(788,1648378493358686254),(789,1648386740299874350),(794,1022438075987951764),(796,1144045712428351662),(805,54429382639636),(807,900801844728102964),(810,69825297104947),(835,1148544913942175945),(852,35667591764654508822978610),(856,118760746066080),(857,9408969986663605567636),(858,9076816018191502762162),(859,1144052860663316666),(860,1139527817203581109),(866,69826371108926),(867,76473266007791356970631325),(869,77078245480485830585467052),(881,1751936540138848260),(882,76168082542343524180443156),(883,1769950938648330244),(884,1787965337157812228),(885,4280059002999135305748),(886,1751958533056086060),(887,1823994134176776196),(888,1842008532686258180),(889,945855437886095507),(890,21763099804354644795244548),(892,105557411659804),(893,140204242903218),(896,3318031),(897,869285996004114484),(899,127005338443912),(900,954875284611965093),(901,3252503),(903,990910679572062229),(904,3318043),(905,3350811),(907,105561572769856),(909,3350821),(910,3186983),(912,3252519),(914,3350823),(915,778587062877541667083582153164919909019811103223325016070),(916,8275535114846930514124937401606185),(917,1783483730447679532),(918,1819512527466643500),(919,1842030525603495980),(921,3350833),(922,14352044320389790793794),(923,14499618272979467206722),(924,262472305979671133941301526556),(925,144297005445185042417020184349843019431941),(926,3219773),(928,12839352759550854438940),(930,3350845),(932,252564251418715710793019604996),(934,3252549),(935,3285317),(936,3318085),(938,2150165700526935801809428260470790),(940,3252551),(941,105565263495196),(943,14942340130748496445506),(944,1031442526463713481),(945,14610298737421724516418),(946,128658364154028),(947,4460309672259348557865147680062196824651808818),(948,1837537925454839866),(949,1182081069604079708228341035570928116667260969),(951,3318097),(954,3219805),(955,468400752277233669),(958,3984965149812410720297),(959,103912372183072),(960,80273342496875),(961,756685010740740136),(963,1026900988382969956),(968,1783486482179801134),(969,900800198816596040),(972,59380540940324),(973,864771401797632064),(974,138548264091780),(975,1143994578694602878),(976,963850593599782998),(977,1035908187637710950),(979,118761685516423),(982,1040453574210543748),(983,657604719426961424),(988,1416247061962439190377446490332743188414300164),(991,127008023134409),(995,4685936918815998386255),(996,70126147096801536703266948),(1004,1135017616814973060),(1007,118761685827750),(1008,8523422693281852891271),(1009,382843355748802580),(1010,116010624778388),(1011,1008886589873487968),(1012,468429892288651341),(1013,3984965149811403989012),(1014,574473094970082794893888102536),(1015,126459138875433),(1016,1139516820744937641),(1017,35062686146509021792321613),(1018,9335097462319832539309),(1019,123314344747336099095494722),(1020,3837386693623106936873),(1021,8634058124478226407589),(1025,810728206269186100),(1027,4538421516870707871780),(1033,1144053405720756252),(1038,127554691563655),(1046,12839366271998668406812),(1050,126457260343401),(1058,6612357715470792687868834457649158),(1062,463926291520200745),(1064,3837377668281373466665),(1065,32988906012692),(1066,1134992872366907445),(1068,125357748199465),(1070,19275956037725488262696618093675855876),(1071,127006345150630),(1072,19275956037725488262696618095085256710),(1073,120896935915540699075215378),(1074,8449581680390435315848),(1075,4280099517803394138117),(1077,8412530547011919970441),(1079,292763116058705949),(1086,980480551227332701892322541600),(1094,67792777977970753722514664202713972768),(1101,1139514621720789020),(1107,3407759281619072626041672803188777),(1112,88859885123832280323784710),(1116,3837242545447534395399),(1120,69826371084375),(1122,292763115857453076),(1124,4353895523839958990921),(1125,463924093772251215),(1126,51682885672982),(1127,626468994619173821209320996958),(1128,69825297276990),(1129,463922444504735766),(1130,1071984270166614182),(1131,17046683744),(1132,50583374045204),(1133,1148539965267435730),(1134,7969952817076222886035),(1135,130304208306228),(1136,130306355789908),(1137,4353927054535982620742),(1138,990910679573217461),(1139,9408911461862038323398),(1140,274854729019115366590001463342),(1141,119303454752840),(1142,119303454769224),(1143,144296839210555928168030771995941166981159),(1144,1139538264443338948),(1145,1031442526463664276),(1146,977386677893398592),(1147,8707894651363880632489),(1148,1040450275608510665),(1149,1139548160517701693),(1150,4686004479957704302662),(1151,3894618813731380116101797733990409),(1152,1148545463832068262),(1153,9335025395928628043977),(1154,977386678698704960),(1155,1144033610820223048),(1156,436896997912928321),(1157,999917878962102407),(1158,887308094182588581),(1159,1026943867390058592),(1160,81919253839900),(1161,135802303979668),(1162,144297005607451744771218019579545409093638),(1163,7969952819276588228756),(1164,1143996227424780340),(1165,69827176415294),(1166,262470492037476332793191841836),(1167,247610980104290664207699984388),(1168,117110606307475),(1169,968384434159108228),(1170,846776247359185044),(1171,16510238783),(1172,120960709206197),(1173,17114316978),(1174,12752068743),(1175,47834460618772),(1176,8194405476432766531762872377622578),(1177,891805644482478215),(1178,4280113054991763529764),(1179,12617949332),(1180,995412079304810661),(1181,1053947328648847525),(1182,1040442028197224580),(1183,139100368904340),(1184,144296507045528899218114112860379381407750),(1185,12752117929),(1186,806208108530794516),(1187,140203437580460),(1188,4280113056093489889316),(1189,88521222914112),(1190,127008962560169),(1191,572022030372397118),(1192,31435797935129352399659049),(1193,17114218662),(1194,576945348160505239364827390100),(1195,1040442026653720711),(1196,1044930232648499336),(1197,14429864102),(1198,905329639316308104),(1199,454896551270359060),(1200,972888031169249425),(1201,118760745992337),(1202,12953444521),(1203,972888031169323141),(1204,8560320698775009566884),(1205,522463190534496276),(1206,69823350833184),(1207,69825498456112),(1208,262468981064678267941168398340),(1209,2150190453584585897409895756611588),(1210,1139539361270243502),(1211,2150183033198643116711202311913476),(1212,572010484829143110),(1213,9335097462319832735940),(1214,1139539361270186141),(1215,69825498578976),(1216,53332622811168),(1217,3837377660034230853670),(1218,1148546560592019625),(1219,572010484829167686),(1220,53332622876701),(1221,436895898602479645),(1222,1159777599653824388224422744613607238621265926),(1223,5131865615964304632960075677999145),(1224,8412616123095850721344),(1225,97311141625888),(1226,454914145604223049),(1227,9076816018191838306482),(1228,8412616116498780954676),(1229,2576168112700570624422407651729452),(1230,1044962122311188646),(1231,959377232891216020),(1232,12617949348),(1233,123708548391072),(1234,8634116660276118233255),(1235,860257356004376686),(1236,125906699329709),(1237,238717721305751572),(1238,382843355278901268),(1239,99517749108884),(1240,66497856775238581375606917),(1241,9335097462319832473764),(1242,887272903971323924),(1243,1044931881915711623),(1244,4280081520999218651204),(1245,436900846605959197),(1246,8560320698775009263749),(1247,3726571094801937383432),(1248,62870636653085369849487502),(1249,16510337075),(1250,9371909852130196578344),(1251,1126035161941188755),(1252,88517196365904),(1253,436896998315434013),(1254,1134992874514653269),(1255,53332622778385),(1256,76773873955536453938405523),(1257,1139529467276443805),(1258,53332622934045),(1259,564561111289186329257218555968),(1260,122060287959253),(1261,9298023808193998979227),(1262,1013420428419661972),(1263,292766963879641105),(1264,76169411045732989051043988),(1265,35667370430758769427931209),(1266,118761685328007),(1267,69827176357953),(1268,4280131071041755045924),(1269,1044962122311188649),(1270,13825794191),(1271,314470321470415540720478142508),(1272,139650863194285),(1273,157908300264026684373581145366796356141092),(1274,118761685827731),(1275,8449599696438547857613),(1276,106115557138606),(1277,454910297112084500),(1278,4353927054535982620710),(1279,135253286338695),(1280,66497856833789775383339156),(1281,982960057972650308992139182084),(1282,35667149065321336745304102),(1283,15503630511),(1284,76170776109298042581254292),(1285,126457998540934),(1286,118758464290951),(1287,14496825477),(1288,127006345150639),(1289,8265105231901711663252),(1290,463926292795432998),(1291,140200686010534),(1292,4462657538734169353754090167615524),(1293,9076843046387409870919),(1294,126457259827241),(1295,123709487841416),(1296,463918595878494230),(1297,35667370430758769629257801),(1298,972894631594852533),(1299,124807187701924),(1300,36558090403796683088152341383712677958),(1301,118211795779765),(1302,1067447680156934276),(1303,1148541614534877382),(1304,1040457422433992870),(1305,3837283095438514528273),(1306,15503605895),(1307,1144019871287713966),(1308,1031423832416747653),(1309,135255970693295),(1310,16510263471),(1311,15503704245),(1312,1144037465621381325),(1313,1148541614534877394),(1314,1359935),(1315,8486367012868504215616),(1316,140203437498540),(1317,468430992873930790),(1318,1144049558168707220),(1319,17114341557),(1320,7859218307238809895077),(1321,972895731106521223),(1322,9076870068535266418886),(1323,7969952822021810364549),(1324,1130533264211607716),(1325,1135032463845400645),(1326,15033966688),(1327,463922444504809545),(1328,99516809379987),(1329,6328041973976251728512961566516774159148225327319818633789444),(1330,140203437473964),(1331,69823350931488),(1332,99517749108869),(1333,8302007721203017785480),(1334,69823350874141),(1335,21103644601263457654040081686669410348),(1336,8486403092793753395252),(1337,14905446628855839596585),(1338,14942340133497879494722),(1339,9371972920119111884869),(1340,25390246441303524251942918),(1341,99517144924293),(1342,1144039663100477545),(1343,1026937276695650388),(1344,4021732513529488326700),(1345,15302295669),(1346,1026930678283706420),(1347,138553767559273),(1348,454899300049502253),(1349,454896551270432809),(1350,54432000286740),(1351,564567155771003225575670390932),(1352,6087948019062310453316),(1353,56826191711672146827321412),(1354,1144006672785416293),(1355,869298093987987519),(1356,53332421550112),(1357,19949194611138482535448580),(1358,10773348927599706152964),(1359,8265105231901107585169),(1360,522470889196527684),(1361,572010485097603104),(1362,495453140528414790),(1363,292760367078309917),(1364,981897982156210240),(1365,1144034165945630846),(1366,247610980067397176060280905734),(1367,69826908004411),(1368,70126147164364328548991108),(1369,53331616145440),(1370,990910679573217301),(1371,4624934147632914851794182187778205),(1372,123709958054086),(1373,4353900032388126875727),(1374,572022030170726447),(1375,752705931634138946563052240912),(1376,4021795574921199894572),(1377,17114243238),(1378,906210496653208160525018054702),(1379,35062833733974056664997893),(1380,262470492148165809933201719312),(1381,200118431744049),(1382,127555161366663),(1383,522476387627212836),(1384,36876591452321773685194802),(1385,972877036052947077),(1386,4353900032388126400519),(1387,4353900032388327940143),(1388,4280131071041889673252),(1389,118759403815059),(1390,21103746035597721608254844369900052517),(1391,106115557138460),(1392,139101174407316),(1393,11953868506667541897220),(1394,4280131071041889673284),(1395,980480551227314684194674253890),(1396,1026937825176912004),(1397,4280113054993441464356),(1398,548928),(1399,12876304794493026664514),(1400,69826908086366),(1401,69825297129531),(1402,1032256),(1403,16913014910),(1404,97867675975782),(1405,69823350833169),(1406,1148544913740849353),(1407,990910129817288852),(1408,1013427027099844741),(1409,3837359659931050491912),(1410,436900846203305999),(1411,108312969494662),(1412,3837359656632179630088),(1413,99516943417372),(1414,138550613164158),(1415,12148088965),(1416,246385371101296419590376248674654487912469),(1417,172881056776384247379142413425118890049540),(1418,572022031244599355),(1419,623989487689483388551901184148),(1420,4989943214775925330632181058707492),(1421,70730204196258027646017668),(1422,1837529677708247086),(1423,2150165702038314504837535380291612),(1424,571992890025566240),(1425,1108013067185963183),(1426,981902380337037398),(1427,69825498456124),(1428,8523368657784785150088),(1429,68916741670855888258367620),(1430,1144037465621504206),(1431,139654888955999),(1432,144294679032498808326202026140991415001134),(1433,7674633752568625479820),(1434,139652338819167),(1435,8560262138234951311495),(1436,8560262142083443769477),(1437,572017632325853246),(1438,66498484090639526938181777),(1439,68916557090809215412502669),(1440,531488534885449778),(1441,51682885648454),(1442,1182071540700742911102716243291304700766699552),(1443,436900846606229533),(1444,553999385324347465),(1445,65289410665551508943175720),(1446,972888032578633861),(1447,3837377677628094857224),(1448,4990042280206309504228332823380116),(1449,609136020865042665328319463561),(1450,1139529467276009619),(1451,554007631661555734),(1452,58336869627547496718442536),(1453,972865490375549061),(1454,5476483349289677751891024563798022),(1455,950370032092782724),(1456,6678527591384127406120),(1457,1035950523265114246),(1458,74357424381469331744686214),(1459,1004356048922083357),(1460,531476438915366919),(1461,572010484694515741),(1462,8560194582591139020881),(1463,1108016365787996326),(1464,130857387729065),(1465,81919790997589),(1466,1010191111911886874112713859138),(1467,7121298993149721706653),(1468,1044961022799421613),(1469,53332153073696),(1470,53332153073729),(1471,1062977070912282788),(1472,87971467501701),(1473,1108004270019092678),(1474,4021795574921199894565),(1475,19276016979050135353452984489724117058),(1476,1135017066924613713),(1477,35062686146509021792247844),(1478,990910679573217413),(1479,4685909891720541642781),(1480,1013430876733325493),(1481,292763115253374996),(1482,15503605929),(1483,74357719601440902302261449),(1484,626473226449838276720609345604),(1485,1031427680908943508),(1486,125906229543045),(1487,110016086971624876998492201),(1488,382841706011574301),(1489,35738289143837),(1490,8560302678878136598664),(1491,118760746066068),(1492,140202833797318),(1493,8449581680390569533588),(1494,117110136520868),(1495,2810155252976541811512151817896482213942452245),(1496,626468390488449555948310438045),(1497,9335178530960543547549),(1498,1139548710138904745),(1499,1108004270019068111),(1500,123709555220628),(1501,972894631594926228),(1502,53332622934081),(1503,292768063391268881),(1504,1013428677844263047),(1505,53330676531248),(1506,3726535066004918345748),(1507,48854240507523229545677081432228429830),(1508,1139528917520589001),(1509,139102651064477),(1510,1062977070777917636),(1511,8560262141533687939208),(1512,70125667499474967975755911),(1513,114905475432540),(1514,8275537590727082831315641160974398),(1515,1008926177124515936),(1516,1031445275242733749),(1517,118209647952019),(1518,990910679572709523),(1519,8560262142083443753129),(1520,262470492037476332790507159556),(1521,1044962122512498852),(1522,69825498677277),(1523,1031430430090764457),(1524,16510140563),(1525,4538430527368699109414),(1526,1108007568822436055),(1527,3579091739247060246597),(1528,3837359664329499680836),(1529,92919471177863),(1530,8707908164913421000905),(1531,122060287959250),(1532,436884902144081949),(1533,65289927291497307614773383),(1534,122060287959187),(1535,4280099517803394310164),(1536,53330676531260),(1537,135251876954175),(1538,8560262140434176311432),(1539,17047535735),(1540,8744747577974843482260),(1541,531478088182808646),(1542,589330189420618157237992784041),(1543,8191327264454791561351),(1544,1728702),(1545,572004986935435337),(1546,1044962118485704840),(1547,2028486098790218399601680219283477),(1548,118760745992327),(1549,110016086962603933848379412),(1550,8560329705974398263431),(1551,10738532373),(1552,968384431541878929),(1553,572010485097619518),(1554,1648378493358686257),(1555,17614096571487847391846150224063021060),(1556,990909029500354708),(1557,120960574890117),(1558,41873257990765059618023357736733188116),(1559,963883583378350217),(1560,3837377660034230853640),(1561,2150187984958800258232302042628102),(1562,8265123243004034801759),(1563,436895898468089885),(1564,454899300049461268),(1565,69825498677328),(1566,21103644606216427290403542375573471260),(1567,15089828501747421724676),(1568,71335183677961894102401192),(1569,430136187703625782319672357830221831110684),(1570,87971467427973),(1571,118761551192200),(1572,8560257638483816398993),(1573,97315302678593),(1574,11658630518499585679388),(1575,7969889742489767706758),(1576,17114243244),(1577,9335178530960543293501),(1578,15100969012),(1579,16510263462),(1580,4280113054993776877613),(1581,15089914069593136472110),(1582,31435871794169839217975337),(1583,8523409190730717511876),(1584,3837161484502867968005),(1585,144297005627674727207321776929832091926532),(1586,35738154827793),(1587,9076770979996205637767),(1588,1035941177416278183),(1589,572010485164728400),(1590,1040455222471213252),(1591,950323299224297492),(1592,860257355735769179),(1593,4686022498754864357455),(1595,35062686146509021791985669),(1596,35062686146509020650971141),(1597,4501284810151336255514),(1598,436895898468458528),(1599,12080382004),(1600,105007723020320),(1601,16980025501),(1602,14905541226988472623148),(1603,123708011348104),(1604,5963285941298592584784126486544390),(1605,108902321805420258307988355889296650059780),(1606,67707742059745419619205277),(1607,21103644626025583576096987814044180500),(1608,2251609936497483573855380341899308),(1610,92919471251589),(1611,4353900032388126728239),(1614,118761551102085),(1616,118210990252180),(1617,3726625148993387438100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c21d86a30ec5 0x83460b84c107f6 0x1414031887f0772 0x22a40c88119022a) (w 0x36c37480d5094a 0x69415c800701c6 0x2ebc02988bf0cfa 0x129446684dd185a)) (q (w 0x18c5e34c758d1a 0x64408c81150a0a 0x1c7c5d78c751152 0x35407180db0dce) (w 0x13740298007185a 0x229c34688cd094a 0x1c8445848a7931e 0x23be0f9872b11de))) (q (q (w 0x1b144c7c15f0b15 0x232c52f85bf1592 0x2f5422d898e975f 0x1c7c3928737131f) (w 0x23bc13e8baf1162 0x2a8455e85290686 0xa43bb81f30982 0x262430580230056)) (q (w 0x13740298af1000e 0x2334252868d0cfa 0x25da5d7c8a70166 0x1b0a4bbc8cb14be) (w 0x1b125e3c6a505c2 0xc4c0fa8c8504b2 0x24743a283ed157a 0x2bc43fb8c330ebe)))) (q (q (q (w 0x30b65e385290a46 0x118c1dc87b907c9 0xb044bb8bc7185a 0x68c0cf8b130546) (w 0x233426e8053000e 0x14a429184c51316 0x2bc425284c3191e 0x2c4a1f2c68d0cfa)) (q (w 0xb0c15187270e76 0x2bc400384c307ca 0x1a3433e84dd00a6 0x1fda1f2c8cd094a) (w 0x1c9e5788529131e 0x1cee0af843917a9 0x1c9c26085890b0a 0x2bc400383e5000a))) (q (q (w 0x1a3433e84dd00a6 0x229c5d788cd094a 0x18b42cc88e687cb 0xcf41b047b98bd6) (w 0xa8415a872b14e6 0xdc4005850d0cc6 0x1ba4377891f077e 0x1c25281a3034a)) (q (w 0x7da453c053087e 0x29cc13c8c890dea 0x1b9c377872b0e3e 0x239e02980070dd2) (w 0x1c0420f850f16b9 0xa041ab835d11de 0x7cc0fb824d14e6 0xaf415088e7004a))))) (q (q (q (q (w 0x1c46288a70586 0x2bd4380c053087e 0x137433e84c3098a 0x229e46684a50d1a) (w 0x1cd43a783b90735 0x10fc29887730ef2 0xefc3af800a931f 0x120c05c4b138772)) (q (w 0x24c2036c1f500da 0x24c61dc8b130ebe 0x229e4668107114d 0x2cc45382151149) (w 0x5d41af421587ca 0x1cac0fa833d0dea 0x1c37786e914e6 0x229c19c82f0914f))) (q (q (w 0x198c60b800b0b7a 0x1bbc252850d0a1e 0x694071800701b6 0x2ebe15d82b9033e) (w 0x229e0038973114d 0x198c180850d0ed1 0x10742104c2d857e 0x31d634c82de8843)) (q (w 0x212445589071771 0x251e10e8946991f 0x210a13bc27d04ed 0x324e45288c30dae) (w 0x326630b85f70b69 0xadc5398237114d 0x326e00386ef0542 0x23fa64fc18316b9)))) (q (q (q (w 0x1f1247fcc75069a 0xa7c1a688ff1296 0x7dc33e82bf1632 0x23fe34c81f1038e) (w 0x9dc12686f503e5 0x2c6600386e90e56 0x8441738ad1039d 0x31d637a88b095a3)) (q (w 0x329619c833d0e55 0x27c12b86f503e9 0xc0c099872b02d6 0x1ba4652817106be) (w 0x11940b54133800e 0x4d609d81350eaa 0xd7e1df83ed1319 0x20624c6c7030df1))) (q (q (w 0x241462f4ca79586 0x32a641e88371082 0x20944cc8c6d1051 0xe246548a4f0712) (w 0x10ec0f683fa98db 0x2ebc652853106c2 0x1dec070819f0576 0x32a625f8007000a)) (q (w 0x7c41b0833d039d 0x32ae15082b714e6 0x142528ca9185a 0x108460b83bf000e) (w 0x38400380050ef6 0x18ac5f582f0985b 0x29cc0ab83731953 0xd8c20c81e704ea)))))) (q (q (q (q (q (w 0x2ebc652853106c2 0x1ba40cf82b90576 0x1e5c06480e30dde 0x1c002877b0842) (w 0x20b25d7c0e100a6 0xadc1b4482d8832 0x1bd42de81750cc6 0x32b600381f703e2)) (q (w 0x29cc652830118f5 0x14342878cad04f6 0x31ee00386ef0dd2 0xc1c1808a7318c5) (w 0x111c2228c9b057e 0x10843778c7b0a62 0x2ebc003882d06e6 0x1a3433e84a5185a))) (q (q (w 0x1dec37786e901c2 0x38c373871f000a 0x108600380c900a6 0x214457583070c29) (w 0x12fc21081a50efa 0x14c002878d0cfa 0x29cc1b04421800e 0x198c1b88ca50d4e)) (q (w 0x67c15c82bb1682 0x129460b838b1912 0x1b9c38f86ef0dd2 0x55c6544baf81c6) (w 0xd841b1821103ce 0xae415d8ca5114e 0x1c06486e9033e 0xc1c18088e6914f)))) (q (q (q (w 0x229c64d82bf11cf 0x1074220844306e6 0x38c5d7891f0832 0x1c00287970192) (w 0x29cc656441d80a6 0xafc32d82a11956 0x6944ca8acf11ce 0x129421084c1083a)) (q (w 0x1c7c377868d0cfa 0x32402980e30dce 0x1a464f441d800e 0x844175843b07f6) (w 0x14343b482ef0a62 0x95c0b544218ef6 0x93c0b5425784aa 0x229e12b81f104a2))) (q (q (w 0x239e453834716b9 0x60c473850f0251 0xa8415c88b100d2 0xefc60b84210cc6) (w 0x1425284dd0772 0x1c5438686ff0e8e 0x38c373871f0dd2 0x108625f80e1000e)) (q (w 0x27c036815f04bd 0x1b9c37b81f50dea 0x60c0b54b5d800e 0x94613b8251049e) (w 0x23438a872b16ba 0x2d7600386e90dfa 0x120c5d7c0b50509 0xbc40af806d03da))))) (q (q (q (q (w 0x16ec5ae8211024e 0x143428786630b7a 0x1cc437e8531011a 0xdcc37386f70dd2) (w 0x1b60038053105a 0x27c12f815f0171 0x94400381f50dea 0x1cac09486630b76)) (q (w 0x1c54386876912e6 0x27e00380530dd2 0x55c093cc8b03e9 0x198c17885bd02c2) (w 0x2da12fc053000e 0x28205bc18302ba 0x7a405b816b0176 0x97c32b82ef0b86))) (q (q (w 0xdcc37487150dfe 0x286108800700a6 0x198c37a85bd03e9 0x57c0b282eb0172) (w 0x14c1b9862b0142 0x170a050c211000e 0xbc205dc2110c56 0xbc20abc15f02ae)) (q (w 0x55c05a816502c2 0x7b405d8657050a 0x27c10880a103ce 0x106c223843b013f) (w 0x67c15c82bb00da 0x1ba439887970ee2 0x14c3bd882d06e6 0x7c2036c0c9000e)))) (q (q (q (w 0x28600389731632 0x2bc05ac613046d 0x5ac05480b4815f 0x1c0fb86f5015e) (w 0x9dc0c188e68153 0x82c1a380a9015f 0x1d1c15082b70142 0x324c37487150dfe)) (q (w 0x5aa054c00706e6 0x2c4055827705c2 0x6542de86f503e2 0x143c05482bf0cc6) (w 0x324c37485310a1a 0x2a6003882d06e6 0x4a405080af046d 0x1bfc3a382a1056e))) (q (q (w 0x1c37487150e1a 0x16f40f840af9926 0xc4c3b4822b0cc6 0x2c4055816a816b) (w 0x16f437a81f10163 0xb841728663032a 0xafc05a80bb85ce 0x106c2238445015e)) (q (w 0x20b41b9806d0152 0x1ba439f878d0ef6 0x324c00380530192 0x2a605b825680db) (w 0x38c002842100d9 0x107402980070192 0x1294346867d09ba 0x7d2036c0e1119a))))))) (q (q (q (q (q (q (w 0x1a9c39582510152 0xae404686630a22 0xe2c6448371033e 0x12941f683eb182e) (w 0x1ba438a86fd01c2 0x14c07186e70e3e 0x27a046c0070192 0x1e5c0cf82b90576)) (q (w 0x14c1b986e90e62 0x2d204fc0c9000e 0x2ec00386e90e7e 0xdcc04f80af057e) (w 0x106c21c84410886 0x1304046891f0832 0x14c071800500da 0x107464980070192))) (q (q (w 0x1294346867d09ba 0x327a036c0e1119a 0x1a4287821105c2 0x22c457585311886) (w 0xefc1c7899512a2 0x1c5437f84a50772 0xdca046c1a50e7e 0x38425f87f9105a)) (q (w 0x27e002877b01c6 0x7c447f8c4d039d 0x1cfc45886f504ee 0x27c06a8c8f034a) (w 0x1c7c20e8c93011a 0x1ba4002877b0dce 0xf9403680e101c6 0x233406484dd00a6)))) (q (q (q (w 0x12943468007042a 0x8b447f40a98cfa 0x6943cc80a1046a 0x23404f80d5191e) (w 0x1b9c38f841d1926 0x38c37480050ef6 0x14c1f2806d01c2 0x85446680c909ba)) (q (w 0x19f4252868d000e 0x2c437a409f8152 0xb84172898303e6 0x27c15082bf15a2) (w 0x107403681a5011a 0x1ba4373877b0e3e 0x1c07080e3000a 0x14c10a80c907ca))) (q (q (w 0x1294346867d09ba 0x10ec1ff406d919a 0x1ddc1fd88b10502 0x1d5430580230052) (w 0xd7c2608b111056 0x129433e83b9077e 0xc0c1b1408d800e 0x1ba40998ca514e6)) (q (w 0x27e0b880070dde 0x27c050c27b154d 0x182c008817110c6 0x137402980c9000e) (w 0x2334252868d0cfa 0x14140c78960813f 0x2c44412881f0f52 0xac3bb84c10502))))) (q (q (q (q (w 0x3541f2808d013e 0x137402982150192 0x2334252868d0cfa 0x1d54260408d80da) (w 0x27e25283b906be 0x2eba054c007024d 0x18542d340af83da 0xbac331800b015e)) (q (w 0x2a41278347041e 0xf141748703038e 0x1d5409a845b08ca 0x1c5c09f852f0276) (w 0x1bc43c686ef097e 0x27c37487310e8e 0x14c305801110c6 0x32434684a509ba))) (q (q (w 0x2a633e8007119a 0x5bc05c81610285 0x198c2de81f50dea 0x10e415283730ed2) (w 0x8bc11884190836 0x1bc40d7891f041e 0x14c00386ef0e32 0x9740b7816a815f)) (q (w 0x7d44fe86f504b6 0x107c092837312e6 0x2c600386e90e56 0xedc05ac3c518d9) (w 0x2e63538662816f 0x2dc21182ed0162 0x16740d0859f072a 0x218c37786f1015e)))) (q (q (q (w 0x129400380530022 0x293c6438824815f 0x7c403181c7194e 0x2be64780af03ee) (w 0x2b5c17680b90e55 0x1ba437883730846 0x2d400888630dde 0x2a742ce859f072a)) (q (w 0x1c641db84a50452 0x198a058c0070dde 0x9dc37a8769032a 0x1bbc37486f1054a) (w 0x2d6003801110c6 0x1c37487310509 0x198c0558194816f 0xb8417182e702d6))) (q (q (w 0x48c05b816f0286 0x110c05a820f0422 0x2ae003891f0836 0x1c378872918d9) (w 0x2c405583950b3a 0x323c05484c1015e 0x182c0088863013e 0xedc06480d5000e)) (q (w 0x1a3433e84dd00a6 0x263204fc8cd094a 0x8c01481f3038e 0x8541f2809f01be) (w 0x247a036c08d00da 0x23626184c5087e 0x2df204fcb750981 0x1b3445f40a987d6)))))) (q (q (q (q (q (w 0x143fb80ab9186 0x210c36888be815f 0x2bc26240b19186 0x1c252867d0152) (w 0x1302054c3b900a6 0x19f405480af97de 0x1aa416040a9894a 0x2c4c1b882a31262)) (q (w 0x1a5437d40b5894a 0x2d0442188b7053e 0x2d426240b79186 0x148c29487f7000a) (w 0x2bc05ac3b9094a 0x1c33e80a9016e 0x233434684dd00a6 0x1d9a054c4a514be))) (q (q (w 0x1d3c1808359032e 0xe6c160858b0e96 0xa8c465845b08c6 0x19f4380876b0006) (w 0x2334252868d09ba 0x2ac25f85290a46 0x2ab463040af8152 0x25dc00540b7923e)) (q (w 0xc4c1738b410cc6 0x1d4c3a8819f0e8a 0xa8c1cd82c10586 0x285c42140b98006) (w 0x71c12688ef1186 0xb0c0f9829f0542 0x2ab405b81a31356 0x12fc05780b9123e)))) (q (q (q (w 0x14c4c580070cfa 0x2334252868d09ba 0x2be29485230152 0x2de374817910f9) (w 0x14c00380c901c6 0x2e6252868d09ba 0x2bc26288cd0156 0x73a05dc67d094a)) (q (w 0xae409481f1114e 0xbac0b541238542 0x48c331876905de 0xae410887668247) (w 0x1bd40fa81f7039e 0x44091815f02ee 0x1b9c38f86e90e1a 0x119400580070192))) (q (q (w 0x32437788cb08c6 0x1c34684dd00a6 0xae413b8c748023 0x1b9c38f86e90542) (w 0x5dc1424123800e 0xbac107821102d6 0x48c331876905de 0x1bbc00586e90e62)) (q (w 0x119400880070192 0x2ec05887f71196 0x2bc26280e3000a 0x262c003867d0a46) (w 0x129434684dd00a6 0x20fa005c0a9119a 0x10e42c240118db6 0x130406480e3123e))))) (q (q (q (q (w 0x1c33e800b0986 0x129434684dd00a6 0xf9403680a9119a 0x2a6366882e8017) (w 0x71c58580af9062 0x182c011802903e6 0x2cc036852b07ca 0x10e42c340b18016)) (q (w 0x1c1af891f02e6 0x182c029802b0192 0x233426084dd0056 0x1b4252868d0cfa) (w 0x2e058800b0166 0x130426e802b0c11 0x1294346867d119a 0x306a058c989000e))) (q (q (w 0xe5c15186f10f1a 0x130c26282c30a52 0x2ee33e81a5000e 0x1a3426e8053016d) (w 0x2de00388cd094a 0x36c05b83e515e9 0x233402980bb01c6 0x694567868d09ba)) (q (w 0x2c33e84a500da 0x1e1438e81ce816f 0x165412680531596 0x69c63b8ac703e6) (w 0x14ac30580230052 0x2c036867d0a52 0x137446680b70166 0x182a05dc4a50d1a)))) (q (q (q (w 0x2ec26083971312 0x2cc005806d0cfa 0x22a2005c4a5016e 0x1b62af86cd0da6) (w 0x231c36c855f1155 0xf041b8406d80da 0x42400240b38716 0xe2c059842309c6)) (q (w 0x15bc2b480db094a 0x1b6036800a816f 0x424271804d1171 0x1b42b8800a8177) (w 0x1b64e880d28017 0x1b64091c6db1079 0x49e08484e2824b 0x4ce0f882b50cc5))) (q (q (w 0x22a209ac6dd1155 0x4fe46388470dae 0x50e36886cf1079 0x4d60a181351091) (w 0xb020abc06303e9 0xc3415e415d91f6 0xa8c3784161833e 0xf0403283f682cb)) (q (w 0x65636688c28307 0x33609081070199 0x49a090c6d91049 0x1b3446b41278782) (w 0xa9c4d78a48832f 0x69e10e882f118e 0x1d520d7c66d0b59 0x17ac2d641e981b2)))))))) (q (q (q (q (q (q (q (w 0x83e01183fa83db 0x7b2108c6210381 0x20a446f81ed8b32 0x8741124215904e) (w 0x8c610e8764844b 0xc6a128c21d12f9 0x87418c425d843a 0x9de10e893a84bf)) (q (w 0x2992142c21d12e9 0x8741a742a5843a 0x5e10e8016856f 0x7200dc21d0035) (w 0x874080401d843a 0xae610e8b1a8203 0x1b1a143c21d050d 0x8743fd42e1843a))) (q (q (w 0xb9610e86ca85c7 0x2692173c21d1819 0x8744c242e9843a 0xbb610e8bb485d7) (w 0x83a10ec21d1761 0x6443e8420f8876 0x5c40142ef830e 0x2e0f2800a8633)) (q (w 0x131218dca3b05c9 0x28ec142434783d2 0x1aac4d782cb05ca 0xb9645582a70d32) (w 0x22aa1a7c1890231 0x743ce435f8d9a 0x7400d87a286e3 0x17cc4804373802e)))) (q (q (q (w 0x17f45d243c183b2 0x14145d343e5810e 0x7400d831887db 0x6d430d85ae8633) (w 0x136459a43ff8bf2 0x107656a81cc8837 0x2f8a20fc0810f61 0x6c1b844218bde)) (q (w 0xc1c3964371802e 0x2dcc1f644438602 0x111e005881514b6 0xedc1df83c11175) (w 0x14140438a6a88cb 0x167422384c08907 0x157c454867d094a 0x22cc5b984c8888f))) (q (q (w 0x111e0058815088e 0x6244ee80b710fd 0x130406a80e10fb6 0x22a4223882f0986) (w 0x12942af881510d2 0x111e005868d0cfa 0xc6a1f2c50507c9 0x202a18dc6ab0d32)) (q (w 0x144600588170d9e 0xb965b986cf05c9 0x265453b890708e5 0x129426488b50982) (w 0x2dcc298c2a70cfa 0x154c2af851105ca 0x1b3422342e5888e 0x277405b8880888f))))) (q (q (q (q (w 0x1f7459a88ab0312 0x130c26080d501c2 0x111c40b886d1062 0x19f425284d905ca) (w 0xa1205bc00b0d1a 0x1fc3c142e58636 0xa6c2fe82068637 0x6e42fd8204888f)) (q (w 0x10860dc84208a23 0x31422b4c3891322 0xcb4172459f8362 0x202c2cf88a91342) (w 0xa9c2af85530016 0x167e282811885cb 0xd444a3825d1249 0x18260eb89528b7b))) (q (q (w 0x2c305c6cf1029 0x3e4304879c8c43 0x188415381a701d6 0x29c2172c2e50d9e) (w 0x20ba353c3b7129a 0x157c354c8250d9e 0xce448e42e585ca 0x3a407987e68d57)) (q (w 0xa2c14982248d8f 0xb041808a628d97 0xe5c2ca86e90546 0x1b3445446f5898a) (w 0x247237fc55f0dfb 0xd8c1508229067a 0x3845d082bd06d2 0x1f12380c1710612)))) (q (q (q (w 0x20da381c1910312 0x1f6a386c9050d62 0x127238ac1890d9e 0x1b3c43f449d8a0a) (w 0xfd436784648e2f 0x35430589dd0e2e 0x1ce421d843f098a 0x2c33e84a50ade)) (q (w 0x1c5400385810a16 0x1c02232c0b70dfe 0x1ffa305c0070ade 0x211a38ac8150da2) (w 0x182c37f86cf0dae 0x2dc28584650a5e 0x6e44d042e585ca 0x241c358888088cb))) (q (q (w 0x1b5e4a688bc8c17 0x41c2718a21076e 0x21b41c88a770dd2 0x1294346812707d2) (w 0x4d62af813489c7 0x220220dc2e50835 0x3540f483ed024e 0x49e436868d094a)) (q (w 0x184244826d0145 0x144445a40a3881e 0x28c1db81cd0b2a 0x1e7c02281d7125a) (w 0x220404383ed01d6 0x13141c484e3120e 0x22ac346867d094a 0x205c1538b95117a)))))) (q (q (q (q (q (w 0x2c3c09381cd8016 0x1d8c0c7800b102e 0x29d4391850b0ade 0x204c297841b1156) (w 0xb9443680b7118e 0x131427188808a23 0x19f425281cd093a 0x1c84455800b102e)) (q (w 0x14842a98763024e 0x106c455886d0a16 0x2c3c05b88130a5e 0xb940058817118e) (w 0x1c02093c56f0a22 0x1f742b7849d8a5e 0x22ac436850b0312 0x4d409388310836))) (q (q (w 0x138e05b82e5118e 0x182c21d843f05f9 0x129424e886d0e72 0x106c436850b0cfa) (w 0x231c09a81271062 0x2dc172800b102e 0x2dda05bc56f09c6 0xe3c05a4127851e)) (q (w 0x236209ac68d0cfa 0x4dc41740b18162 0x14ac37c86d1026f 0x17f4208428f8162) (w 0xfac41b808705cb 0xbf623c8389076e 0x46402c831b0a0d 0x3543e08187022a)))) (q (q (q (w 0xb5415784c31316 0x1ffc34c834d0df6 0x19f425284d90976 0x284a18dc00b0b02) (w 0x3542c4841b82da 0x160426c84bb11b2 0xbae4a382ea893b 0x49a18dc49d0635)) (q (w 0x1f6c1a682eb030e 0x49e00587150da2 0x49c1a6c6cd108d 0x2dc147831b0a56) (w 0xee409a8940824f 0x1a3433e84a5016a 0x3d42de82dc816b 0x20543ed882f0d32))) (q (q (w 0x1f0464187fc826b 0xcb40d889a0851f 0x1b3409a431b98a2 0x7400d801e826b) (w 0x2c09a432d802e 0x2dc0938bbd0a56 0x2b043cc88b2826b 0x824465819d036a)) (q (w 0xadc2fe82931176 0x21c00382eb044e 0x148c005881510fe 0x233402980b50a52) (w 0x4d4252868d09ba 0x1c05b8127177a 0xfb44eb40b58d9a 0x129446c80d50992))))) (q (q (q (q (w 0x15a452341278cfa 0xade1538608826b 0x1f43db85d30f5d 0x22a2271c0750102) (w 0xc6e005880b0636 0x69a288c1d70f39 0x69e05a831b0d9e 0x3e436785111619)) (q (w 0xc6c31081a701d6 0x2cc1a341a7816a 0x149c33e84a50772 0x2d40d386a88637) (w 0x228c4a688a0834f 0x1f443638a12868f 0x32941b1451185de 0x15be05a86fc8ad3))) (q (q (w 0x182652d894d1175 0x4fa310c2af1729 0x329205ac0b50286 0x5d41b4836304fe) (w 0x6240c787a4827f 0x1aa636688148287 0x1f2c1df83c10fa9 0xf061db818907da)) (q (w 0x4fe13c8443027d 0x45404086cf0f76 0x35400586a90782 0x38c37486ef01c2) (w 0x137400380db00a6 0x2dc46684a50d1a 0xf060d3856f016a 0x624368c6d90fb5)))) (q (q (q (w 0x23461c85688df7 0xaf4059802d0dd2 0x2e8418485270546 0x14c003816d0df6) (w 0x19f425284c50986 0x15a600586a8811b 0x1b3c354c9a310fd 0xefc36786088df7)) (q (w 0x13141db86fb07d2 0x13740468569094a 0x15bc05b88cd0d1a 0x69c05a84a50782) (w 0xd24112408d8cfa 0x204c29580b0816b 0x14ac3ee40b19062 0x22ac05888c6834f))) (q (q (w 0x22f2058c08d016e 0x1a341538b951192 0x2c42c081910c16 0x205c05b84a51062) (w 0x2c604688490016 0x12940c3898b0fb9 0xe5c5f043499092 0x17ec45e88b51196)) (q (w 0x41c2838acd12ae 0x1d4496811d06da 0x131426e879f00a6 0x14a43ee80f301d2) (w 0x129446c85230a56 0x354436868d0cfa 0x22ac46683491426 0x2c40b80b70162))))))) (q (q (q (q (q (q (w 0x12ec26c808d1092 0x19d42f989ea8163 0xefc45e8349972a 0x13740058817076e) (w 0x2dc305868d094a 0x212405885810322 0x2c6046800b102e 0xfa41df86d714ed)) (q (w 0xa9c5ca436d876e 0x2dc5de85308783 0x2c40b80d50162 0x12fc2d24531811a) (w 0xf0445e85950a62 0x132416688b5033a 0x205c33e80d5054e 0x2364298c00b011a))) (q (q (w 0x14ac40988c68ad3 0x1d8c39181cc8adf 0x129426e83c50ebe 0x22f4298886d0d1a) (w 0xfb407c818f0782 0x1f7429785271102 0x2c40b860b0312 0x23405b856f1156)) (q (w 0xf0445e88c90ad2 0x205c05b868d094a 0x1e7a0e6c00b011a 0xefc03e88bd0c42) (w 0x6244408bf3022a 0x1f7405c88ab07da 0x2c40b80d501c2 0x73441884dd119a)))) (q (q (q (w 0x129434680b1011a 0x2db45be40b9816e 0x1bd445a85318bf6 0x21b434683c50ec6) (w 0x10fc1c48053076e 0x130c2918881098a 0x27aa2b4c4a50cfa 0x15be2fa8b950cea)) (q (w 0x22f404380b90ad1 0x13741db88810ade 0x20c446684a50d1a 0x205c05b80b1039a) (w 0x22aa058c08d0016 0x2c40b80b10906 0x129434684dd076e 0xdb40468881016e))) (q (q (w 0x205c26e80b9098a 0x19f425280b7011a 0x2052046c00b0d1a 0x35400587fd15c2) (w 0x1fc03b8b608163 0x3d40c3811509ca 0x19f4261852b0f82 0x2d2a05bc00b094a)) (q (w 0x202c0c88505169a 0x2c3fe80b1016e 0x141c5ac81188163 0x136425d85810aba) (w 0x15c404640b78016 0x202c36e88148173 0x23400580d5016e 0x1954066831a816f))))) (q (q (q (q (w 0x28fc27283370f82 0x12942618801054e 0x14c1df880f0cfa 0x2dc2b888cd09ba) (w 0x1ffc3fe80b1100a 0x234005868d094a 0x67430885a28163 0x3360ec885e816f)) (q (w 0x1f6a0e6cae11151 0x1b2c103436d95c2 0x7a4378809e8ad3 0x6dc155879a813f) (w 0x27a0f4c2d10596 0xdb204fc0df01b2 0x7340c3849d0a56 0x75c4ae40d98322))) (q (q (w 0x1e9400f89cf0f96 0x61c0c6849d0a56 0x2d61a580b4839b 0x22a41b6c7f1125a) (w 0x3e408681cd0fce 0x2c40c880d901d6 0x1b6c3ed40d98172 0x12742958c8d039b)) (q (w 0x182e26c84bb0b02 0x6c448982a70645 0x25944fc46d785a2 0x1f9a36bc0b10dae) (w 0x182c454860b06da 0x21fc1df860886db 0x1e7403a811d0a0a 0x129426284dd076e)))) (q (q (q (w 0xdb436e868d0cfa 0x1b5c06a80eb01f2 0x36605c80b101b2 0x49a1b6c52b0939) (w 0xfb426e88370636 0x129446681070212 0xdb441e80070d1a 0x182649b81279136)) (q (w 0xe241db80a31321 0x1374232892d03ae 0x1a3433e84a5098a 0x7fc13189428147) (w 0x28c163828503a6 0x1e6c1b6883d031e 0x3e4087810d0f8a 0x182406a80f501d6))) (q (q (w 0x36405c80b1108e 0x20f41b686f88147 0x49c5f981e883a7 0x2e406c80a3108e) (w 0xfa409a41278162 0x129438684c509ba 0x49c06a868d0cfa 0x36405181d30b02)) (q (w 0x81a051c0b90162 0x2062058c1ff07c6 0x49e41780d98db6 0xe4461340a38146) (w 0x2e3c1478814826b 0x74e04680a30016 0x20142cf816d14cd 0xbfc34e880f077e)))))) (q (q (q (q (q (w 0x1af415382cb149a 0xc2c4f741e986aa 0x2cc1b184631866 0xd0408381710d8a) (w 0x13143e08527087e 0x7a406a80f511b2 0x137402981d31016 0x200405c8af3119a)) (q (w 0x234051800b094a 0x1f520e9c68d0cfa 0x1f4a0f4c8bb127e 0xda2147c8b3127e) (w 0xfb4450436d8452 0x83c61e43e390ee 0x4d404f84c11536 0xdec4f383410d46))) (q (q (w 0x233406484dd00a6 0x1a3433e84a51826 0x27e05180b9011a 0x12044f3880709c5) (w 0x46c0b680290b16 0x141c5098a9b097e 0x27c2c08b8f177a 0x14c1bd84d90976)) (q (w 0x74c05c88cd09ba 0x19f405184a507d2 0x30f204fc08d0d1a 0xdec1a081070636) (w 0x106c2c5420f80a6 0x10fc1f5820f0b02 0x12ec04f88d9098a 0x19f425284dd09b2)))) (q (q (q (w 0x28c05c88cd0d1a 0x137204fc1d3011a 0x131421f88cd041e 0x236433e868d094a) (w 0xfac5be808d01aa 0x137404f80d5098a 0x19f405184a50172 0x13241f1409f8d1a)) (q (w 0x1bc40158c78841f 0x118c10787f30846 0xd0432b86a30d8a 0x14c1bd81d313ce) (w 0x1a3433e84a509ba 0x2e446680c9013e 0xa3a1f1c08d0146 0xa3e1b282ff1736))) (q (q (w 0x195c0b585a5015a 0x279c1a08129090a 0x1fdc39b87130eda 0x5b4014858b08b6) (w 0x148c5098a9b097e 0x16045c78bbd0a52 0x136425d80c907c6 0x1374029837b15e6)) (q (w 0x2334346867d094a 0x74c04680a30172 0x1bc45ea43e3813e 0x83c1cb8341020e) (w 0x1a3426e805306f6 0xd92107c43f094a 0x27bc5a2841b98b2 0x138e2ca86c50c4e))))) (q (q (q (q (w 0x138c3138b45051d 0x116c61983410d8a 0x148c509816d0b16 0x10fc1078581171e) (w 0x12ec1f188d9098a 0x14c1bd8af309b2 0x1a3433e84a509ba 0x23405180b9119a)) (q (w 0x1aa2107c09f03a6 0x17ec566428f8db2 0xf8e43a88a10fce 0xa3c0c784830f61) (w 0x9cc13f83e3076e 0xe5c4f7830b06ca 0x118c0b886f11866 0x1a8c3628c3d17aa))) (q (q (w 0x2bcc4f38341020e 0x129426e805306f6 0x10fc04688cd0d1a 0x1aec32282e4851f) (w 0x24cc18a826d050a 0x7c04382a7125a 0xa3c5c787cb0fb6 0x236426285210712)) (q (w 0x35407a80eb01f2 0xedc0e9809f041e 0x28c25280b909ba 0x27e346867d011a) (w 0x246a0e9c5950fe5 0xb542d283370cae 0x2a6c0ec88270052 0xfa418d8a710d4e)))) (q (q (q (w 0x14c04f87fd1036 0x131406484c109ba 0x233433e868d094a 0x83e005808d0172) (w 0x89c11b82ff0439 0x184c4f780ad104e 0xd04362816b09c6 0x9c3c581290f52)) (q (w 0x1d7c38981850052 0x1fdc2c587c31536 0x1f1c5c785290a46 0x454414882502da) (w 0x207c043856f07da 0x2c3fe881b041e 0x137402983b715e6 0x233426280c901aa))) (q (q (w 0x1a3404684c10a42 0x2e4417867d094a 0x2662013c09f0146 0x127441240ad8d4e) (w 0x1ff406a84bf07da 0xe5c61f420f8016 0x120c41287f700a6 0xedc2b78829078a)) (q (w 0x83c46c881b119a 0x1a3425284dd015a 0x2e4013800b0ffa 0x14c4413420f813e) (w 0x21c2418825041e 0x13740568389076e 0x1ff434680a3094a 0x2e4013809f0016))))))))) (q (q (q (q (q (q (q (q (w 0x4600888b2804f 0x2e5420382ad0ad1 0x27e2fe81d90ade 0x1b7c051c6d9108d) (w 0x3a409580d2815b 0x19a44d187930f96 0x250c16c8511044a 0x107a107c2ef125a)) (q (w 0x50c21d811507f6 0xd0409f8bd500d6 0x22ea035c3ed000e 0x50e0ec88410dba) (w 0x50c1df820f106d 0x1cac1138225055a 0xcdc1a282d51286 0x20da107c58109b2))) (q (q (w 0x10ec1fd86a90db6 0x18c03e820f17aa 0x1bdc0358703022a 0x1bbc37486f10686) (w 0x38c02983ed0dce 0x137406a80db01c2 0x129425d88cd098a 0x234005868d0cfa)) (q (w 0x1ae00380b9004e 0x1ed2107c483106d 0x1f444a58185027e 0x1bbc37486f10e4e) (w 0x38407180531426 0x131426e80d501b6 0x129426c84bb119a 0x9c046868d0cfa)))) (q (q (q (w 0x1ae03580070172 0x38c02986f10e4d 0x233426284dd01b6 0x1a3433e84a5000e) (w 0x87605c8027011a 0xde453683411879 0x1a3426e8581087e 0x1a8c0f54237894a)) (q (w 0x16041bc898f0286 0x50c083831a8287 0x1a341c8838f077e 0x1c320a1c05306f2) (w 0x7ae2c086a90dba 0x50c0f58191041d 0x233426e83b7046e 0x9c046868d094a))) (q (q (w 0x20da0a1c06b0172 0x24f42b7420f87ca 0xa3e2c588a2846f 0xd1c29181070165) (w 0x1ac1bc838f077e 0x1a3426e83b70286 0xb9605c88cd094a 0x3214177c9ef0d89)) (q (w 0xc6c1838b268637 0x10fc1bc87390ebe 0xd1e35189e68637 0xa3a18dc3c50635) (w 0xb0416a835903b2 0x1afc362865b066e 0xc6c619845b08c6 0x19f45798a6d068e))))) (q (q (q (q (w 0x10fc25f83790d1a 0xd2443c428f80a6 0x210436d88ba86b3 0x21fa1acc3590ade) (w 0xf8e41b83978db6 0x104424f81770f55 0x20f417e85fd0b16 0x101e04383b70712)) (q (w 0xf43ed80e90f39 0x162c0b68a130db6 0x824566841108f2 0x1ce404382990bfa) (w 0x10442918a5c8823 0xd641e283e3080e 0xde41c484d90976 0x22a21acc3b7087e))) (q (q (w 0x12941ac898b024a 0x233426e82e5051e 0x9c046868d094a 0x1ae0a1806b0172) (w 0x50e18d89091865 0x50a147c7210ec5 0x148c21f837915e6 0x144a0a1c0530a56)) (q (w 0x4d45ea865b02c6 0x13041c58c13041a 0x1374029800501b6 0x129433e84c30d1a) (w 0x45409f841e82c7 0x58c3e5818903d6 0x137402986e90dde 0x2e404688cd07da)))) (q (q (q (w 0x36c06a868d000e 0x19f426180e301c2 0x58e013806b094a 0x1ed437486ef027d) (w 0x13740c2894b00a6 0x3840718a130fa2 0x236424e80d501b6 0x1c26c84bb119a)) (q (w 0x58c252868d004e 0x2052035c06b0172 0x2c035813f8db2 0xb0411781ac82c7) (w 0x1fdc151871b0586 0x304c1c8838f0166 0x12fc291867d094a 0x6b636d87fe8167))) (q (q (w 0x87440a80b30286 0x1a3426e8801011a 0x58c40580b9119a 0x2c0358027094a) (w 0x1614002873a8167 0x2cc26084c30b12 0x23433e81631016 0x13740298801004e)) (q (w 0x1ac46684a50d1a 0xfd2013c0b90016 0xcdc066406b8876 0x1a344f186c1116e) (w 0x23630286030c0e 0x181c34685710d7d 0x22da059c0270c06 0x180c0e381d90b86)))))) (q (q (q (q (q (w 0x1a3416d80b98c0a 0x230c34c800b1022 0x20ac15380b3019b 0xf9445240b3804e) (w 0x23443d41438abe 0x62436789dd1186 0x3842af87d7114a 0x2c40888bf01aa)) (q (w 0x18143038663053e 0x129433e868d0166 0x278c57c40b3804e 0x2e414f8603011a) (w 0x181425286070cc6 0x9c00588110cfa 0xe240a1408d8d1a 0x2c40880b3098a))) (q (q (w 0x23443d84a50cfa 0x1afc066400b804e 0x198c14f86030016 0x19f425286070d1a) (w 0x2932005c0270c0a 0x9e15389af0646 0x26ca046cc2f040d 0x21422340b3836a)) (q (w 0x3362af8bbc8173 0x50e30b85f90b5d 0xeba0b1c9b30449 0x289c0b141eb889e) (w 0x82413082850592 0x21c2fd8163840a 0x62c1ba420d8372 0x1f403a879c8317)))) (q (q (q (w 0x98622885ae843b 0xb2607a825d05a1 0x11420b1c1b902c5 0xb962d885af007e) (w 0xc6e333866b059a 0xb4415481b10449 0x19042e742a98596 0x76e0ed895707ae)) (q (w 0xd6629a85430039 0xca63e183291031 0xe1a1e2ca3d0509 0x58c0a1807d00ea) (w 0x58e0dc85d30bf2 0x101e30c83a10b69 0x232208c5990285 0xab446a84710d96))) (q (q (w 0x2360ec8b950692 0x17ec0dd83a70b69 0xb601687e2883f 0x171221dc9ff0705) (w 0x1612228c3f70096 0x17d460a4471908a 0x138e07087dc893b 0x168a283c4811465)) (q (w 0xbfc15e4511834a 0x4d61bc81348a27 0x173a1bcc16110c1 0x8442d845318c5e) (w 0x76410342118b5a 0xe9c0df85b08a6b 0x11c4002875c8ad3 0x19f434684a50986))))) (q (q (q (q (w 0x202c2f288a088e3 0x167e54a88b48adf 0x16d641385e50ff9 0x84a208c1b90821) (w 0x8c2109c52b02e6 0x14c3a44605816a 0x23342c280c901be 0x19f425284c312f2)) (q (w 0x54a064c52b0aba 0x5dc3e285890a42 0x15c417b883d1316 0xf4020885f041e) (w 0x1eac0e282ad0072 0x81c22382930d96 0x176442081d9182a 0x2c2eb84a50b3a))) (q (q (w 0x37e41b80871032 0x2c20a9c3cf0a61 0x944198828b03a2 0x83e1d0897a8163) (w 0x89417486370b99 0x199435686af1552 0x83610687fe879f 0x17943ff85e301bd)) (q (w 0x262c3e240df8016 0x37c043870704a2 0x2bd441b8841024a 0x17942f185d90ffe) (w 0x1b6c40c800b094a 0x14c1e488ce81bf 0x25e446685210a52 0xe2419884c11542)))) (q (q (q (w 0x16643e285ad1882 0x17a42f088410192 0x210c41984a503ca 0x2c2eb867d0d1a) (w 0x1b6c06f883f0c2e 0xcc657a81250aba 0xf2633e84a50981 0xa2c32483fd05cd)) (q (w 0x1f14128831f0c62 0xf24290852b0d76 0x16b41c483a1079e 0x2c2eb85990166) (w 0x1ffc41f8617024a 0x1612173c6db106e 0x233c29084c105fa 0x1a3425289790b72))) (q (q (w 0x157436d867d0016 0xbb217ecaf5024a 0xbf2176c66d0166 0x21043ff883f0c2e) (w 0x1b6c06f833105ce 0x2c44e587c485cf 0x20dc20f808705ce 0x37c41f86171032)) (q (w 0x1b6c19887ff024a 0x18c4145864885cf 0xebc227844905c2 0x2cc0a185ad0376) (w 0x272c42087c50b32 0x1ffc17383e90bbe 0x12ec09286170662 0x20fc40c800b0bae))))))) (q (q (q (q (q (q (w 0x1e6a059c6db01be 0xb2c16d80eb03c2 0xf1406fc69d054e 0x21042cc85690d3a) (w 0x17942f08837107e 0x1b6c00585d70bd2 0x76c3cd41438166 0x1c1c15480f901d6)) (q (w 0x21042eb87ff010e 0x76e005883f0bb2 0x17640ed80c91135 0x2cc0058833107e) (w 0x20dc57a81250286 0x2cc41b820d0db6 0x2102064c6db0286 0x178c2ef883f0822))) (q (q (w 0x1ffc059800b0192 0x2aaa059c6db0286 0x2c8a064c62d0c5e 0x1a7435d82e10cda) (w 0x76e34e8b6e8287 0x2b62106c62f172d 0x8e42d742e78bba 0x14ec35d42fd9882)) (q (w 0x2c8c112431f8d5a 0xf1633686af0663 0x2dfa125c24b04a1 0x5fc1b443c98bd6) (w 0xff6150891c879f 0x26c2208c1850229 0x1474097444781e6 0x113e03281f48893)))) (q (q (q (w 0x2762190c4f90641 0xa9c5ce453189ee 0x101e2fb84068c13 0x311a0a9c5f102a5) (w 0x1a74591460b89ee 0x8362f8820c8c27 0x2a0231bc37d12e1 0x1a0c433422d845a)) (q (w 0x19ae3498a228c8b 0x31ca353c5e718b9 0x1a14375468f8d1e 0x1b5e3498a048d9f) (w 0x169236ec37b1865 0x17745cf46e78d02 0xc5633883148bbb 0x266a046c5f30119))) (q (q (w 0x176c33546eb95e2 0x1bd61c789fa8cd7 0x1bde4518b8f0fa9 0x1aea37dc1c70dad) (w 0x6be2908389035e 0x105237fc5f711e1 0x122400b470180ee 0x286c36244898922)) (q (w 0x138e27188308923 0xa1436581d1040d 0xaa2381c937063a 0x176440742a9850a) (w 0x130a386c7ef101a 0x175c252892f035e 0x228a0d7c67d0016 0x1f4a389c80b0bc2))))) (q (q (q (q (w 0x15bc5c787c10bca 0x178445e47158016 0x24244bc4717902e 0x148c36e4719894a) (w 0x138402984710a52 0x2032238c68d094a 0x11c238dc5e30bd2 0x12942ae89790e32)) (q (w 0xc7c271892e8e33 0x2204106820f1556 0x16b41c488170bd2 0x2c2eb8c410482) (w 0xc7e30b83c90b32 0x25e446784630dd5 0x2cc34684a50aba 0x2f5a271c6bb0d42))) (q (q (w 0x1c762cc820d041e 0x2aaa393c6a113cd 0x1ca633286ad041a 0x1cc630b867d1731) (w 0x16e439cc3410d89 0x2c252855d12f2 0x1c6464185b48e77 0x15744bc8af106f6)) (q (w 0x1c6c252856f0e2a 0x1a34005870d0b6e 0x1b342cf86d90166 0xf14398459f8016) (w 0x16b41c487f5050a 0x1664309869d0c2e 0xc7e366831e8e1b 0xc7c12086650e61)))) (q (q (q (w 0xe241e484a51882 0x167c30b85990b5a 0x21d218fc00b0bae 0x83c39447158bd2) (w 0x17a419788810e62 0x14ac36688170fba 0xe2418f835f0982 0x19f425285990b5a)) (q (w 0x167c30b800b0bae 0xc7c3668716863f 0x1c7438a431f8016 0x138c33286ad1016) (w 0x16dc11382410e62 0xe2426085210792 0x167c30b85990b5a 0xc7c252800b0bae))) (q (q (w 0x1c3462044e38cfa 0x167c30b859909c6 0x138e252800b0bae 0x118c2dc84711051) (w 0xb62332c37b0016 0x1cc2386c6670cea 0x16bc62083890482 0x185c18a870d0b5a)) (q (w 0x175c33286c5066e 0x25e441a83e90b3e 0x138c389855d15e2 0x1a34252831f0016) (w 0x35416381ae8e2b 0x32642d68667004e 0x1af42cf86170bae 0xc7c00584e3106a)))))) (q (q (q (q (q (w 0x17843e041af8e2a 0x1cc406a832f03d2 0xc540d78389125e 0x1c4c2ae8b8f0b3e) (w 0x2cc18f800b09c6 0x6be38a868d094a 0x16641e482411881 0x6be36c81ae83d3)) (q (w 0xd042b8849109b9 0x137422d8470858f 0x20c459a85e316fa 0x136445a88c310da) (w 0x22ac005868d094a 0x1b642db80b30d9a 0x22d42ec88bc862b 0x209c2ec8828863f))) (q (q (w 0x260422d86dc865f 0x2df454c84dd16d2 0x22dc451855f02f2 0x1a3425285e30bb2) (w 0x1b3418f44718016 0xc5600583150923 0x1b12271c90f1145 0x19d431182df066e)) (q (w 0x25e41db85d10b9e 0x2e522cfc55d0d3a 0x1a3425282c70cea 0x6bc005869d0bae) (w 0x22822e7c0b3062a 0x173c23888ad0e76 0xc5636c80b3062a 0x1364238c2370119)))) (q (q (q (w 0x185c0d783c90376 0x2c435d45cf862a 0x107c04382ed0a42 0x177c0bc88810b12) (w 0x136445e8b350fba 0x185c00585d70166 0x1b342e781af062a 0x21c4ac40b19396)) (q (w 0x2bc058835e85db 0x1b141f786648163 0x25e4578834116fa 0x1a3400584a50aba) (w 0x16e426e43158166 0xd042b886c5083f 0x2c25283151146 0x2c42e780b30d1a))) (q (q (w 0xc5636688bc8163 0x1242058c6d90161 0x2c40d7800b0782 0x2c41e081ae8923) (w 0x21c38382a88b73 0x1bdc2ec87d28b9f 0x138c0598b8f1906 0x16e424880b10016)) (q (w 0x2c605881af02c6 0x2ce2f185d910f1 0x2cc43b85df1159 0x2c636c80b08167) (w 0x21720d7c3b71815 0x1a0c61c82bd0356 0x138e25589788923 0x270a2dcc30114e5))))) (q (q (q (q (w 0x19961b182c1066e 0x22c2333c2751641 0x3fc0aa46dd8346 0x17b44b440ff811e) (w 0x15c45ab46f78b32 0x98c112470793ce 0x1c5e11685a28e2b 0x1c662cc81bb1379)) (q (w 0xcdc31188d505bd 0x167c32c88d10d7e 0x27aa2cfc69d0aba 0x1cb238dc3870706) (w 0x1cb2181c3030616 0x24d2182c305061a 0x19160d586450726 0xdb6183836d0579))) (q (q (w 0x23f2341c68317fd 0x25345b883b70c46 0xa040fb471d8d22 0x6c00e83808e53) (w 0x21421d6c3ad0752 0x7642cf47318712 0x1d1e2f9873b8d22 0x9a450184630f21)) (q (w 0x1cea134c69109be 0xcec53947498bea 0xda219dc36906c6 0x151c18c474b8886) (w 0x1c1407347518a6e 0x280a073c0070dc6 0xafa371c6e90212 0x1d5607380298052)))) (q (q (q (w 0x26042c5855715cd 0x1d9e53687d08ecb 0x1da607680fb0fcd 0x1b0c32a86a102b9) (w 0x1dae53687c082bb 0x27c11b807f0239 0x1444450409f811a 0x1d5211bc6110c2e)) (q (w 0x8dc35d815d05fe 0x41c08486a10cae 0x29b438389e70caa 0x17a433f83410ae2) (w 0x27c40580b111d6 0x152c3b3415d89b2 0x26a0aec15d0a23 0x4bc229806f0436))) (q (q (w 0x135c08b84b10fce 0x2d54017815502a2 0xc243e880f713a6 0x1c3c15e409b85fe) (w 0x22842b781a510a2 0x19bc55a456f9016 0x7a40ce86bb057a 0x15bc30b85eb0792)) (q (w 0x27c0ae85110136 0x1cbc58e409b89b2 0x234426e8abd08c6 0xd042b8896d0d8a) (w 0x299c0b68301060e 0x22942db809b02da 0x1a3436c88ab024a 0x1b64442409b8242)))))))) (q (q (q (q (q (w 0x26e058809b013f 0x2eaa0aec6db1071 0x185c1d185f7179a 0xaf41518a788a23) (w 0x14dc25884ce8adf 0x1c3e043895c8e0f 0x7a630b85eb03d1 0x1d56251865d1431)) (q (w 0xb2a3b8c50311c9 0x151c5eb477b81fa 0x140c48147838a6e 0xe3462c8ac08f23) (w 0x6944268a8b0f32 0x1bba3d1c5950bc6 0xa8c0158a730176 0x214415e86610542))) (q (q (w 0x17940d28acf1516 0x1e8a015c67f0d1a 0x19ac33084ab0c4a 0x1b8a3dbc67f14be) (w 0x1e8a3e1c0d701ba 0x5962b3842302ca 0x201452f865913cd 0xc24015886e8acf)) (q (w 0x14b42c6402b82fe 0x1d7c11147a388fe 0x297c37542238aae 0x1dea3e3c4ab0d46) (w 0x1f5e1538a6705fe 0x1f5a394c0690e51 0x2d7a3ebc7d102e2 0x30ac26881170966)))) (q (q (q (w 0x30ac57447f18a06 0x1c0628187008fe7 0x13cc1b48c970605 0x5fc3af8ac90502) (w 0x10e421e85a08ff3 0x179433d85950ff2 0x3e346800e8873 0x11ca21ec347163d)) (q (w 0x1fe628180fd054e 0x1f723fdc52113a9 0x5cc3e2480782e6 0x20b628184ce901f) (w 0xdee1bd837d09b9 0x20b2194c89b0651 0x78442f437d8746 0x1d7c3e38484905b))) (q (q (w 0x2604642800f0ede 0x9ec14083630b16 0x12162ae868d06d2 0x21ba3b7c5031755) (w 0x1b3440b47c782e2 0x6a44f48a889067 0xd8c127822d190a 0x211633d830910de)) (q (w 0xb14153877f0595 0x9fc564477f8ffa 0xda41b185e3190a 0x1d7c3bf8309108a) (w 0x2bcc4c0858b001e 0x2c4419855d0aae 0x5fc40688111002 0x3c21e477f835a))))) (q (q (q (q (w 0x2604406c5890b16 0x205c40888010162 0x5e426c86cd138a 0x306a3bfc77f035a) (w 0x1e2c3b185e50f86 0x26042c5800f0ebe 0x1f0e34685570aba 0x1b8e50181070dc5)) (q (w 0x1f0c40c8ae90042 0x162c00787630efe 0x155c2ae898115da 0x210c57a868d107e) (w 0x37457147c38db6 0x2062422cc1b10a2 0x1f0c41b88450fe6 0x14843bf85e50162))) (q (q (w 0x1d343af878b0b12 0x155c2c5800f0ec6 0x15744c08aed1086 0x1f0e36d883f15ea) (w 0x31643cc86571589 0xc3c10581a1046a 0x1f0c5e381411836 0x1d7c3a1878b0f2a)) (q (w 0x26042c4858b001e 0x15744218aed0aae 0x1dfc2f2867b15ea 0x5cc34686db107e) (w 0x2adc59f81548343 0x21440c283291032 0xfa424083eb0f56 0x1f1407b854b107e)))) (q (q (q (w 0xe2442886f88417 0x2c410588f509ae 0x1f1407b854b107e 0xc440d488b08417) (w 0x1e5c39e82170e4a 0x297c1f886290f1e 0x13844bc80530bca 0x14e2ae868d178e)) (q (w 0x19bc38086431765 0x30ac5aa89d30f36 0xbfc029883711ea 0x25e412d83b70416) (w 0x2c7c2558c231182 0x16242c58479001e 0x210c57680b11302 0x1dfc2f28af50aba))) (q (q (w 0x6843e2854b107e 0x2bbc29940538db6 0x82e0af8c228353 0x2452187caeb0351) (w 0xc3c2c2847f07e2 0x20dc52f8c130416 0x2ec4bc84e10fe2 0x5b437c81a50eaa)) (q (w 0x1f142a580f700a6 0x210c57680b10342 0x179433d8af50aba 0x1a3436d883f0efe) (w 0x4f409d82bc80a7 0x343 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,6980034645),(6,1648386740299874343),(7,4685909891720273322016),(8,15301640256),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(19,139654486990996),(20,4279914870218671955973),(21,250093207596803212425663160349),(22,3136216737647807332357),(23,8117540273316546453637),(24,792726454291046533),(41,76472970765281992972623936),(53,3837341644433029382212),(54,5152252032179510946872818614304915),(70,127007955943593),(76,544759511306622050728527675525),(77,9372085527155850346583),(79,139102448779348),(80,292758717542432797),(81,15101067328),(84,17114234932),(85,1032299),(86,1843264),(87,12080627764),(88,16979255381),(89,126459139653737),(90,12953575596),(91,8744499848655498158178),(92,110512261349521),(93,35667148993257142550298631),(100,1076487319165960318),(102,53332488675393),(108,139100301033524),(111,8523260556548508778560),(115,3099179116718851145732),(127,66498779238544706290983045),(128,959366238379032733),(143,1008923427472842921),(144,139100301295668),(145,139103254085696),(146,16979329088),(147,12080119860),(150,85771571437601),(153,166077403523372832852725389191122885353510),(154,262470492295739760873408970758),(155,138551418142772),(156,1071984270167023791),(159,15100870696),(161,626468995062089384894315987101),(169,127007486189734),(171,617050326775963686),(172,36875705900513246224834593),(174,139102448681024),(176,238715522013962260),(177,139103590326441),(178,778594545948712870216976986505005108297854172054415261700),(193,3837314620635906121735),(197,7121298999746992775313),(202,16979574891),(203,16979574880),(204,99515802632276),(205,1031445275377049801),(208,418863904819781661),(211,9371648620262064889941),(212,262471399174598936929398964252),(214,139099495727144),(215,896281203543040082),(230,12953288732),(231,1324114368627269638),(233,35062686155517870314504269),(237,130857454854310),(244,9335092958717722132648),(245,995412079304810628),(246,129757876101316),(253,7969952816526467080339),(254,999917878961823879),(262,1108012517094449353),(263,9335097462319832735945),(264,626467786025566774630070681732),(265,572010484829167645),(266,882804489857040436),(267,1769972931565568044),(270,138549807693961),(272,414377899861377029),(273,172881056634367762747076662126202952351773),(274,12483674284),(278,490934144717955118),(280,15503704236),(283,5132036481006619898981534918942761),(287,9076843046387410583687),(290,1071984268623061157),(293,139100905775151),(296,139100905914525),(299,423364206113587226),(302,103915996954781),(303,106115557081245),(304,574473397570472579475550011524),(308,2576118587844743184629051171192836),(309,56631627399206),(315,105015844151461),(316,4362461201),(321,11215841098488600633360),(322,139100905971886),(323,106115355779241),(327,10884056434532395089986),(330,7674624745369370738828),(338,17114218668),(340,1139510223205376148),(347,140199880630407),(348,8043748802220925706372),(350,32988905898004),(354,756686656652083240),(355,4990047236500343923826758267846721),(356,99517480599709),(362,1556646),(366,16510337205),(368,9335115471767049961629),(369,981897982156251301),(370,70126147164364328548991125),(371,4280131070491999150116),(372,1040433780048076967),(373,17114169513),(374,1044945626079764644),(375,2576121063724932449364843182899244),(381,1108009767241474203),(382,71335183677961894102442152),(385,14905446628856040898589),(386,14905446626656480772125),(394,139103656984678),(395,999917878961578119),(396,981897982156111924),(397,74659729681894429093699748),(399,1144040764491153513),(400,1040455223679312073),(401,135252883685548),(405,125906229502109),(406,981897982155915292),(407,1035953270701236276),(408,9076843046387410485420),(409,1135012671898681519),(413,122106193731489567527477280),(417,69826907979835),(419,69825095983169),(420,15503769769),(422,17114333248),(423,123709554925716),(428,1013431426018943123),(431,139103254331488),(438,292763115857379348),(440,138553096519884),(441,1035947774888738918),(443,80273342496835),(444,19275956037725488262696616445012508678),(445,64877494984771),(446,1031445275242807497),(447,125908377215123),(448,108311694327940),(449,109411205955716),(450,116008275722372),(451,124804368744580),(459,13423353928),(460,11953868503918762827780),(461,11953940561512800755716),(462,11953940565911115702276),(470,1031444175731146949),(471,954875284611965060),(472,1026932878649892996),(473,32040297616812779986280454),(474,1026937276964839556),(480,15503630505),(482,9335183040059004477612),(483,463926292795170823),(484,129757876101284),(485,12027736550504854511622),(487,436884902009765917),(488,65289669037080275546341511),(493,53330676514864),(495,1035945575865450695),(496,963883583378350214),(497,13422362688),(498,123708548612265),(499,1035945575865442438),(502,123708548391060),(510,2150158270771006118239079124811820),(511,125909249401001),(513,12148048020),(515,125907840344228),(517,118760209170568),(520,86321596080264),(525,2353017036080757928150957761601568),(526,727944410248868925175312482327),(527,35667407328750516205969490),(528,1040457421158785193),(529,15053020595190753755202),(531,112709740839044),(533,118761551569053),(534,113809252466820),(535,92919471177861),(536,120406322233476),(537,35062686146501874832449572),(538,127008023060627),(540,10779756655024049787268693789066049598712973697053),(541,1107994921686679684),(542,172881056553260409671582217383524205862940),(545,14905446628856040955950),(547,8117414157133615865989),(548,122608030015634),(551,3837251556495415623687),(552,292185285143130397319258210311),(560,3837359659931050475552),(562,125906699329705),(563,35667149065323536439697440),(568,127007955689604),(569,8412688185644134318228),(577,123708548628649),(578,2576128492271751800856476037488672),(580,1013429776953188485),(584,2150185501824687082370019671310342),(590,1040442026183917704),(606,1031448024021803144),(611,50583239688212),(612,125906229469332),(623,51682885550102),(625,572010485097619526),(626,106115020243101),(629,122060287959238),(632,123709488226505),(633,436884902143926289),(639,118761685950662),(643,3837359656632179826705),(648,9335083944373252595860),(649,103907405889556),(651,9076816019291618558130),(664,14899929301),(666,1044962118955507848),(671,123705595429000),(679,69823350833181),(683,572010485097168925),(691,495226795284512841551718129704),(692,8560320698774204096645),(695,1703910595355922367403968960954374),(715,436895897461628957),(717,15436906723),(719,70126220681077910997311575),(730,1026919682362122292),(732,122105418783588687511167017),(734,9408699764637844086932),(743,9335092943324022382740),(745,125906229469331),(750,13429693611951067070505),(767,119989023840511190087385094),(768,522476387627212868),(770,15503728812),(772,15369412741),(773,118211795378312),(774,468412297619251205),(775,17614238560735380151424584671998345233),(777,127558852821167),(778,200118431744044),(783,981901280825409620),(784,15503532179),(788,1648378493358686254),(789,1648386740299874350),(794,1022438075987951764),(795,32039670540121858879045636),(796,1144045712428351662),(802,35062686146495275748982789),(805,54429382639636),(807,900801844728102964),(810,69825297104947),(818,74353217843691759545352212),(819,571992889958408224),(821,495452590638293065),(833,454892702778335252),(835,1148544913942175945),(839,572024229798355023),(851,3800484189480675614761),(852,1135030812498198600),(853,2150158270771006118245676999884844),(856,118760746066080),(857,9408969986663605567636),(858,9076816018191502762162),(859,1144052860663316666),(860,1139527817203581109),(866,69826371108926),(867,1008892638194090080),(869,12483698857),(871,414377898519330836),(872,15100772380),(875,3837386689776091471910),(878,727940178934488086356751859717),(881,119990241451739539671891972),(882,76168082542343524180443156),(883,3837377684775725727780),(884,1787965337157812228),(885,314473646569875856253933592620),(886,1751958533056086060),(887,1823994134176776196),(888,1842008532686258180),(889,945855437886095507),(890,454910297112125460),(891,1040457422299799716),(892,105557411659804),(893,6161680951611394547785),(894,17114595424),(895,1139536614974365892),(896,8560248631284561657991),(897,9335097435927727997064),(899,1139531116745236676),(900,954875284611965093),(901,3252503),(902,1859774),(903,110513871986854),(904,3318043),(905,1035951070872674400),(906,105015844151468),(907,2353017036080757977688354706538532),(908,8560329707623531487365),(909,8560329674633686073476),(910,8523427179285736833111),(912,3252519),(914,3350823),(915,137997232824385),(916,3837251565841264443409),(917,1783483730447679532),(918,1819512527466643500),(919,1842030525603495980),(920,7268485594932174037033),(921,3350833),(922,14352044320389790793794),(923,14499618272979467206722),(924,69826371108929),(925,8560329674632410701911),(928,12839352759550854438940),(930,3350845),(931,1040424431178752087),(932,8523301078496170483799),(933,122105418783584289129087008),(934,3252549),(935,3285317),(936,9335047913926496256052),(940,3252551),(941,105565263495196),(943,14942340130748496445506),(944,1031442526463713481),(945,14610298737421724516418),(946,8032148671856153285989410246230045),(947,8264843976389180268597),(948,1008923424519667808),(949,6198808640131630014504),(951,1031441426750709908),(952,990909030104375477),(954,3219805),(955,468400752277233669),(957,117110606307506),(958,3984965149812410720297),(959,9335079414377560596520),(960,80273342496875),(961,9335061429123894853728),(963,1026900988382969956),(968,1139527817807634633),(969,900800198816596040),(972,59380540940324),(973,864771401797632064),(974,138548264091780),(975,1143994578694602878),(976,963850593599782998),(977,436891499951816733),(979,118761685516423),(982,1040453574210543748),(983,657604719426961424),(987,2576121065840700257186478375215145),(988,140203236565190),(991,127008023134409),(995,35737685065757),(996,70126147096801536703266948),(1003,67707705026631937037172801),(1004,1135017616814973060),(1007,118761685827750),(1008,8523422693281852891271),(1009,382843355748802580),(1010,116010624778388),(1011,1008886589873487968),(1012,468429892288651341),(1013,3984965149811403989012),(1014,574473094970082794893888102536),(1015,126459138875433),(1016,990909029500059796),(1018,9335097462319832539309),(1019,123314344747336099095494722),(1020,125358621401269),(1021,121502545199133),(1025,810728206269186100),(1027,1144000075715584033),(1030,172881056634407380153543930565879056826396),(1031,864776896872185889),(1033,1144053405720756252),(1038,127554691563655),(1046,127006345150599),(1049,139099496235048),(1050,126457260343401),(1062,463926291520200745),(1064,3837377668281373466665),(1065,32988906012692),(1066,1134992872366907445),(1068,125357748199465),(1070,19275956037725488262696618093675855876),(1072,19275956037725488262696618095085256710),(1074,8449581680390435315848),(1077,8412530547011919970441),(1079,292763116058705949),(1094,67792777977970753722514664202713972768),(1112,88859885123832280323784710),(1120,69826371084375),(1122,292763115857453076),(1127,626468994619173821209320996958),(1128,69825297276990),(1129,463922444504735766),(1130,1071984270166614182),(1133,1148539965267435730),(1134,7969952817076222886035),(1136,130306355789908),(1137,4353927054535982620742),(1138,990910679573217461),(1140,274854729019115366590001463342),(1141,119303454752840),(1142,119303454769224),(1145,1031442526463664276),(1146,977386677893398592),(1147,8707894651363880632489),(1148,1040450275608510665),(1157,999917878962102407),(1158,887308094182588581),(1160,81919253839900),(1163,7969952819276588228756),(1164,1143996227424780340),(1166,262470492037476332793191841836),(1168,117110606307475),(1169,968384434159108228),(1171,16510238783),(1172,120960709206197),(1173,17114316978),(1174,12752068743),(1175,47834460618772),(1179,12617949332),(1180,995412079304810661),(1185,12752117929),(1186,806208108530794516),(1187,17114325164),(1188,4280113056093489889316),(1189,88521222914112),(1191,572022030372397118),(1194,576945348160505239364827390100),(1197,14429864102),(1199,454896551270359060),(1200,972888031169249425),(1201,118760745992337),(1203,972888031169323141),(1205,522463190534496276),(1206,69823350833184),(1207,69825498456112),(1209,2150190453584585897409895756611588),(1215,69825498578976),(1216,53332622811168),(1217,3837377660034230853670),(1219,572010484829167686),(1220,53332622876701),(1221,436895898602479645),(1225,97311141625888),(1226,454914145604223049),(1227,9076816018191838306482),(1228,8412616116498780954676),(1230,1044962122311188646),(1231,959377232891216020),(1232,12617949348),(1235,860257356004376686),(1236,125906699329709),(1238,382843355278901268),(1239,99517749108884),(1242,887272903971323924),(1243,1044931881915711623),(1244,4280081520999218651204),(1245,436900846605959197),(1246,8560320698775009263749),(1247,3726571094801937383432),(1248,62870636653085369849487502),(1251,1126035161941188755),(1252,88517196365904),(1254,1134992874514653269),(1255,53332622778385),(1257,1139529467276443805),(1258,53332622934045),(1261,9298023808193998979227),(1263,292766963879641105),(1264,76169411045732989051043988),(1266,118761685328007),(1267,69827176357953),(1270,13825794191),(1271,314470321470415540720478142508),(1272,139650863194285),(1273,157908300264026684373581145366796356141092),(1274,118761685827731),(1275,8449599696438547857613),(1276,106115557138606),(1279,135253286338695),(1280,66497856833789775383339156),(1283,15503630511),(1284,76170776109298042581254292),(1285,126457998540934),(1286,118758464290951),(1287,14496825477),(1288,127006345150639),(1289,8265105231901711663252),(1290,463926292795432998),(1294,126457259827241),(1295,123709487841416),(1298,972894631594852533),(1300,36558090403796683088152341383712677958),(1301,118211795779765),(1302,1067447680156934276),(1303,1148541614534877382),(1304,1040457422433992870),(1306,15503605895),(1307,1144019871287713966),(1308,1031423832416747653),(1310,16510263471),(1311,15503704245),(1312,1144037465621381325),(1313,1148541614534877394),(1314,1359935),(1317,468430992873930790),(1318,1144049558168707220),(1319,17114341557),(1320,7859218307238809895077),(1321,972895731106521223),(1322,9076870068535266418886),(1323,7969952822021810364549),(1324,1130533264211607716),(1325,1135032463845400645),(1327,463922444504809545),(1328,99516809379987),(1331,69823350931488),(1332,99517749108869),(1333,8302007721203017785480),(1334,69823350874141),(1335,21103644601263457654040081686669410348),(1337,14905446628855839596585),(1339,9371972920119111884869),(1340,25390246441303524251942918),(1341,99517144924293),(1342,1144039663100477545),(1343,1026937276695650388),(1345,15302295669),(1346,1026930678283706420),(1347,138553767559273),(1349,454896551270432809),(1350,54432000286740),(1351,564567155771003225575670390932),(1352,6087948019062310453316),(1353,56826191711672146827321412),(1355,869298093987987519),(1356,53332421550112),(1359,8265105231901107585169),(1360,522470889196527684),(1361,572010485097603104),(1362,495453140528414790),(1364,981897982156210240),(1365,1144034165945630846),(1367,69826908004411),(1368,70126147164364328548991108),(1369,53331616145440),(1372,123709958054086),(1373,4353900032388126875727),(1374,572022030170726447),(1375,752705931634138946563052240912),(1376,4021795574921199894572),(1377,17114243238),(1380,262470492148165809933201719312),(1382,127555161366663),(1383,522476387627212836),(1385,972877036052947077),(1387,4353900032388327940143),(1389,118759403815059),(1390,21103746035597721608254844369900052517),(1391,106115557138460),(1393,11953868506667541897220),(1394,4280131071041889673284),(1398,548928),(1400,69826908086366),(1401,69825297129531),(1402,1032256),(1403,16913014910),(1404,97867675975782),(1405,69823350833169),(1406,1148544913740849353),(1407,990910129817288852),(1408,1013427027099844741),(1409,3837359659931050491912),(1410,436900846203305999),(1411,108312969494662),(1412,3837359656632179630088),(1418,572022031244599355),(1419,623989487689483388551901184148),(1423,2150165702038314504837535380291612),(1426,981902380337037398),(1427,69825498456124),(1428,8523368657784785150088),(1429,68916741670855888258367620),(1430,1144037465621504206),(1431,139654888955999),(1432,144294679032498808326202026140991415001134),(1433,7674633752568625479820),(1434,139652338819167),(1435,8560262138234951311495),(1436,8560262142083443769477),(1437,572017632325853246),(1438,66498484090639526938181777),(1441,51682885648454),(1442,1182071540700742911102716243291304700766699552),(1443,436900846606229533),(1444,553999385324347465),(1447,3837377677628094857224),(1448,4990042280206309504228332823380116),(1449,609136020865042665328319463561),(1450,1139529467276009619),(1453,972865490375549061),(1455,950370032092782724),(1457,1035950523265114246),(1458,74357424381469331744686214),(1459,1004356048922083357),(1461,572010484694515741),(1468,1044961022799421613),(1469,53332153073696),(1470,53332153073729),(1472,87971467501701),(1473,1108004270019092678),(1474,4021795574921199894565),(1475,19276016979050135353452984489724117058),(1476,1135017066924613713),(1477,35062686146509021792247844),(1478,990910679573217413),(1480,1013430876733325493),(1481,292763115253374996),(1482,15503605929),(1485,1031427680908943508),(1488,382841706011574301),(1489,35738289143837),(1491,118760746066068),(1492,140202833797318),(1493,8449581680390569533588),(1494,117110136520868),(1497,9335178530960543547549),(1499,1108004270019068111),(1500,123709555220628),(1501,972894631594926228),(1503,292768063391268881),(1504,1013428677844263047),(1505,53330676531248),(1506,3726535066004918345748),(1507,572022030170824763),(1508,1139528917520589001),(1509,139102651064477),(1511,8560262141533687939208),(1512,70125667499474967975755911),(1513,114905475432540),(1516,1031445275242733749),(1517,118209647952019),(1518,990910679572709523),(1519,8560262142083443753129),(1522,69825498677277),(1523,1031430430090764457),(1524,16510140563),(1525,4538430527368699109414),(1526,1108007568822436055),(1528,3837359664329499680836),(1530,8707908164913421000905),(1531,122060287959250),(1532,436884902144081949),(1533,65289927291497307614773383),(1534,122060287959187),(1536,53330676531260),(1537,135251876954175),(1538,8560262140434176311432),(1539,17047535735),(1540,8744747577974843482260),(1543,8191327264454791561351),(1544,1728702),(1548,118760745992327),(1550,8560329705974398263431),(1551,10738532373),(1552,968384431541878929),(1553,572010485097619518),(1554,1648378493358686257),(1556,990909029500354708),(1557,120960574890117),(1560,3837377660034230853640),(1562,8265123243004034801759),(1563,436895898468089885),(1565,69825498677328),(1568,71335183677961894102401192),(1570,87971467427973),(1572,8560257638483816398993),(1573,97315302678593),(1575,7969889742489767706758),(1576,17114243244),(1577,9335178530960543293501),(1578,15100969012),(1579,16510263462),(1581,15089914069593136472110),(1583,8523409190730717511876),(1586,35738154827793),(1587,9076770979996205637767),(1588,1035941177416278183),(1589,572010485164728400),(1591,950323299224297492),(1592,860257355735769179),(1598,436895898468458528),(1599,12080382004),(1600,105007723020320),(1601,16980025501),(1602,14905541226988472623148),(1608,2251609936497483573855380341899308),(1610,92919471251589),(1612,1139536613296603300),(1614,118761551102085),(1616,118210990252180),(1617,3726625148993387438100),(1618,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x694545856f10a1 0x3e007858a8417 0x10e4335800d1429 0x1a74526400d8d1a) (w 0xac4188355061f 0x1e3c00688bd000e 0x162429289810e6e 0x230c003817f0b16)) (q (w 0x22042518770801b 0x3422d847b09ba 0x1c01589191062 0x5fc2c485210b16) (w 0x3c111400d8d1a 0x2604578802b95e6 0x32111c68d02fe 0x1c11180b10d9a))) (q (q (w 0x332006c77f00a6 0x1c02980b10352 0x95c1164223801a 0x21444df81f70602) (w 0x143c41881a50efa 0xfc40bc80cd1026 0xda212bcb7d07d6 0x1c04140864318a6)) (q (w 0x6141c2866f0f7a 0x30ac5aa89d302da 0x95c44085030fe2 0x152c07b8b7d08f2) (w 0xedc36685e50fba 0xd1c34684ab09ba 0x343bf80530446 0x95e57888c28447)))) (q (q (q (w 0x88c188c1791301 0x1a34366825700a6 0x1ef40c287f08447 0x2df423d847d1102) (w 0xca63ee854b01ee 0x1b341948179001d 0x360298223001a 0x32111c50313a5)) (q (w 0x1574015400d8abe 0xc24242402b82fe 0xac3bf434782fe 0x22d442d88af00a6) (w 0x20321f5c00d0d9a 0x216c45780530162 0xfac36688b50aba 0xfae0298179001a))) (q (q (w 0xfaa21cc55d001d 0x1b3445a855d0622 0xde2006c00d00a6 0x12b418286e90052) (w 0x234c0e480510cc2 0xa633f86d714be 0xbf446786230c91 0x185c2f5859903d2)) (q (w 0x30ac3e484ce80a7 0x20dc47a83a30bee 0x206402988410052 0x2bb4006868d0162) (w 0x2bd42ae86db1086 0x71c52288d08053 0x1574182c6d714be 0xa121f5caf50623))))) (q (q (q (q (w 0xf240df80df0c26 0xfac42085eb0b32 0x1d7c0148bd9106e 0x185c0d685570ec6) (w 0x1b6c4218aed001a 0x11e42c48521001e 0xa657a855d0b16 0x37e41b88f50a21)) (q (w 0x1924122828d05c1 0x1eac42085eb0792 0x188c06f848114be 0x2c7c07b84ab1182) (w 0x185c05880290f8a 0x1b6c4218aed001a 0x11e42c48521001e 0xa657a855d0b16))) (q (q (w 0x37e35f825b0c51 0x135a146c65911a2 0x157c4c044ad81ee 0x2fd442040298052) (w 0x17a436d8617106e 0xa42eb84e18bc2 0xa32014c00d035a 0x28a41dc875f0f2a)) (q (w 0xb0440c80fd07d6 0x148409e813b0a5a 0x2bd442180070b0a 0x4ee255864d0cc2) (w 0x1d7c3ca83eb0519 0x12ac09d847f08f6 0x2bd442180070d1a 0x206407e81148277)))) (q (q (q (w 0x16141fd81a100c6 0x71c2cf413d82da 0xe2409e83f103e6 0x16641e485ad033a) (w 0x2d0c52f88410bd6 0x4ee57a868d0276 0x19c1df84db04d1 0x1afc12d83fb1452)) (q (w 0x13541c488d10cb2 0x57c469413d8946 0x11fc3af8795051a 0x13541c48bf1027a) (w 0x1a3425184ab11a2 0x18fc2e5413d800e 0x2bd43ad869d00a6 0xedc42085990bd6))) (q (q (w 0x3dc09e8b4314be 0x185c09d87c50a96 0xa4006868d15ea 0x157c36d8843035a) (w 0x1f140d089d48277 0x67407e80f71032 0x23d41d18c990a22 0x2bd42ae86db106e)) (q (w 0x4ec014800d0162 0x140c2a584ac8053 0x4ee44087dd0746 0x175c36d84e10ffd) (w 0x18aa014c00d0052 0x1b5c32e85c10392 0x1b1209eca5f077e 0x159c1a0854f184a)))))) (q (q (q (q (q (w 0x6741e4415f902e 0x4f403388bd1162 0x1b8c000815f0056 0x1d7c3b187230f2a) (w 0x11ec36682570c2e 0x157c0668b7d0a4a 0x4f63d180070d1a 0xefc32e841d09bd)) (q (w 0x4f4006415f94be 0x14942c4413d8052 0x1b3444041a18aaa 0x21ec4c0802b04b7) (w 0x1c09e88050abe 0x17dc3e4402b8052 0x1484615837d17b2 0x218209ec3a30b12))) (q (q (w 0x9a6437836d04ea 0xac146c55f0279 0x24c0a1402b801a 0x3dc0c285eb02aa) (w 0x1f743de88bd03d2 0x297c30b89e71026 0x11ec58f84ab0a1a 0x1c00680b10902)) (q (w 0x1a3412b89810056 0x162c01485890a42 0x16fc2dd81328287 0x19fc242887906ae) (w 0x320c26e881f00a6 0x12ac2868c231182 0x4ec3e58439163e 0x148423c8143100a)))) (q (q (q (w 0x16242c5898104ae 0x1c006868d0162 0x157c01486cd0056 0x30a2015c00d051a) (w 0x5e401540538746 0x281c142402b8052 0x1ff416282a70596 0xfa441a80b10ed6)) (q (w 0xa436688170056 0x4cc09e88048267 0xa400687c102fe 0x193c187881e8267) (w 0x20d443d8881068e 0x50e2f4800706aa 0x1f2a09ec13d0019 0xa4058813d0286))) (q (q (w 0xac09985e90d9a 0x1f545fa87ca827b 0x17842f4813d02fe 0xac2eb80290266) (w 0x2eca099c00d0c2e 0x185c64181e90e4e 0x20d43668029102e 0x4cc2a580f700a6)) (q (w 0x1baa09ec00d0056 0x31045d982270d42 0x1a3421c8c8303d2 0x16dc30b85d70052) (w 0x3dc02988350b32 0x4f42f4813b0a96 0x4cc09886cd0056 0x157c0148179001a))))) (q (q (q (q (w 0xa606e8644801b 0x2202015c3450d89 0x1d8a099c7dd0446 0x22d412b80290dc6) (w 0x1c7c3ba87408053 0x4f652f815f0956 0x19fc34681a10051 0xa62c5847b1302)) (q (w 0x4f445e85f30a69 0x1ef414d80810052 0x79434680b10d9a 0x12042c48007001a) (w 0x3b43cf40298b16 0x2bd40bc80288287 0x7a640988308053 0xaa417f8c811285))) (q (q (w 0x1b344188919126e 0x2bd401480b102f2 0xc144204029801a 0x2af418142238e8e) (w 0x1d7c5788a6712da 0x1a3457880070aae 0x260421e8981001e 0x1c007858b0b12)) (q (w 0x88c0bc868d15e2 0x1b6c00680b10052 0xa3636688b48053 0x19742488a790b41) (w 0x137c26e81070212 0xa340ca8b3108b6 0x1c0588339045a 0x6844c0858b0cfe)))) (q (q (q (w 0xd8c346886f049e 0x41e0148af50612 0x2b3c30081ab15c5 0x1d3c2ca84670e6a) (w 0x4263a087730ef2 0xb6449586690265 0x2b5c11687988267 0xcdc1b18367056a)) (q (w 0x198c14f82a10266 0x165408484ab0a1a 0x19fc003868d0162 0x4262c589810b12) (w 0x1b3412b8329163d 0x162c003868d0162 0x2bd408385891302 0xedc1a483148267))) (q (q (w 0x42409984ab09ba 0x2bd4006868d051a 0x2bd40bc81070052 0x4263668830820f) (w 0x2204153850308e5 0x41c08480fd0d9a 0x12ac56e41078052 0x165426e88e30b4a)) (q (w 0x105c42083b70712 0x21c2fe8749082a 0x1c41f883711ea 0x4ce2c584791302) (w 0x29b41a08c230351 0x2bc400383430266 0x26042c4800f0d1a 0x3f438141338cfe))))))) (q (q (q (q (q (q (w 0x206404385fd032b 0x2af459841ab906e 0xd0c1a0896f1846 0x4cc0d5822d95e2) (w 0x2c4007858b1302 0xa436d8007001a 0x1ac2083c68d020e 0x5b40bc883711ea)) (q (w 0x340588029020e 0x20420840298db6 0x2102083c7b10f96 0xa0a099caf50e3a) (w 0x3741b182bd049e 0x20a20d5c30910de 0x6ac3714283811a 0x1ccc0af81330506))) (q (q (w 0x95c21187630e4a 0x120429286db0d9a 0x162c2c4898108f6 0x1c0f2868d09b2) (w 0x340b9816307d2 0x88c57a41338052 0x6ae04688bc82bf 0x188c18389930c91)) (q (w 0x57c0d588c10dd6 0x1b3412b81a90a1a 0x11ec09e86db0506 0x162c2c4898108f2) (w 0x79434680b109b2 0x185c2fc83e9000e 0x1b6c0af413d82c6 0x3409e8179001a)))) (q (q (q (w 0x2f7a099c1330052 0x1b6c41b88f50746 0x4f605884790bf2 0x140c04385fb082d) (w 0x1f2c23c815f8746 0x58e290854b0b0a 0x1254383848d0659 0x1e941d1850302be)) (q (w 0x320449641ab8f96 0x3b432787930612 0x29b412d422381f6 0x207c2c5847902be) (w 0x4f405882230992 0x4cc2c5847902be 0x8b2111c00d0052 0x1a34366813b001e))) (q (q (w 0x3e4c0858b000e 0x342c5813d0446 0x41a09dc1330052 0x5dc0d580f700a6) (w 0x4cc09d817302c6 0x2e9a014c00d0052 0x193c26440538a06 0x140c3584107903e)) (q (w 0x151c554413382da 0xa62af80288277 0x199209ec673041d 0x3f42e7416381aa) (w 0x21042ec883e8357 0x20fc2f188368447 0x96e2f187d2845b 0xf9c00d813d0f21))))) (q (q (q (q (w 0x57c383841308d2 0x4f61d18503010e 0x57e01486db0445 0xa0e42085df106d) (w 0x13640af813d0db6 0x57e01485d7001a 0xa36255841f1181 0x2c1c61587070275)) (q (w 0x1c3c24e87e10f36 0x140c04381ab02a6 0x13640ec8621011a 0x11c209dc00d02be) (w 0x57c09d81538e32 0xa42eb800d09b2 0x207414981c48277 0x3b41c0815f959a))) (q (q (w 0x11e4615811b082e 0x15742c4858b0a42 0x140c2eb86cd063e 0xa40598133010e) (w 0x340438195001a 0x2ce01480b30bae 0x4ce45e85df1101 0x2d120caca6d1051)) (q (w 0xda455e8af3051a 0x177c083887b0612 0x1a340bf8439032a 0x41e099855d000e) (w 0x26041f784e3163d 0x157421c85890b16 0x2c42ef88b702f2 0x656003813b0052)))) (q (q (q (w 0x41c0ca8179001d 0x1b34099855d0162 0xa4006813b0166 0x1aec06a8512801f) (w 0x3a083c66d0c6a 0xa42eb84d9027a 0x802007c00d0166 0xc7414286cb03a2)) (q (w 0x2cc00781b908ca 0x3e01485d7001a 0x2ce2eb873b14f9 0x30ac4cf854b0325) (w 0x1f8405c871b01f6 0x175c2c086210166 0x76409d83550052 0xf04006800f0d9a))) (q (q (w 0x3c0a9800d001e 0xa42eb800d09b2 0x592007c125001b 0x21d43db83930ada) (w 0x11041e388a510ae 0x213433f81a505ce 0xcfc31386c08053 0x2ecc3c286a10dda)) (q (w 0xc0418387d10bba 0xfa410582ff0612 0x8dc17384410052 0x16540d2884d078e) (w 0x19fc00688a50162 0x15c45a440298d1a 0x2e643a80b393ce 0x4ee0068125032e)))))) (q (q (q (q (q (w 0xaf406a88eb0a21 0x41c2a587d10612 0x17dc64c85ad033a 0x185c09d83e90746) (w 0x2c441280291142 0x3409281971016 0x1ae44d78a508053 0x4ec15380fd175a)) (q (w 0x3445187130052 0x3ec3e440298db2 0x46c0af8768820f 0x4ee04385fd1856) (w 0x46c3c184cd179d 0x23ac2fe80870276 0x2c415980b310ea 0x2e209dc00d032e))) (q (q (w 0x65c09d88250ff2 0xc245d1413b801a 0xa409d800e82a7 0x17ec09e413b8db2) (w 0x57e0068196827b 0x2e2091c00d0245 0xa400684d9027a 0x1b64007815f0276)) (q (w 0xa636c88a2801f 0xd7a007c00f001a 0x1af404d40b9801a 0x3e007800d0172) (w 0x340078c830fad 0xd82006c0b90246 0x1b64006400f867e 0x22bc0d28ace801b)))) (q (q (q (w 0x2e61c786e68137 0x3272091cc6905a9 0x17842e0413b80fe 0x57e2f08aa4827b) (w 0x22920b2c1031471 0x154c27684fb0aca 0x95c34f82d90cee 0x181c4d386890d7a)) (q (w 0x277a0cac6890c06 0x12dc5a941ab8302 0xa363178a54846f 0x2ae44c81950155) (w 0x9120cac96b0985 0x86421284930c72 0x135c08384ce848b 0x22cc25e887e820f))) (q (q (w 0x1f8a154c8a9111e 0x208a15ac0e10612 0x2b92162c8210162 0xae462f42e7871e) (w 0x7400b83730702 0x13ba182c4f90036 0x2c430f430f8d3e 0x19cc2744315964a)) (q (w 0x13bc28d857e863b 0xa1c1a9432989d6 0xb5416d8263055a 0xa1e29e84ce84c7) (w 0x34a196c2f50669 0x13a21a2c4b7055e 0x20ea1a3c383070a 0xc2459343498016))))) (q (q (q (q (w 0x8c413781da86bf 0x1c6a118c21903be 0x764102881d00fa 0x3444243738c42) (w 0x3416243c18162 0x185c1e442c59046 0x12ac2858b42878f 0x1ae21f806a8793)) (q (w 0x13ba1f3c5530a61 0x12bc34f853116c6 0xeec1fa43eb89ee 0x5d43d743ef9576) (w 0x104606d85fe87e3 0x130a20fc3c30dd1 0x13ec61a44398952 0x109c2168431068e))) (q (q (w 0x90450043478aa6 0x134a21ecc090b66 0x3e43d0443f81f6 0x3d429f445b81d6) (w 0x1ec03787a088e3 0x1d403e87a088e7 0x12461408c64890b 0x10ce34084330981)) (q (w 0x134a146c3d90519 0x11b405e449d92aa 0x18642d6446d818e 0xeb41438aaa895b) (w 0xa1e25785770aea 0x12bc1bf8a530f3d 0x2244479803d09ea 0x2e4c2058848897b)))) (q (q (q (w 0x1a7c27f8c6700b6 0x1e7c3ee84af09ee 0xf4076891901ee 0x13360ce889101aa) (w 0x224427b82870a61 0x5b41f38588850f 0x13dc2688521022e 0x22ac44884cd095e)) (q (w 0x145417143e7850e 0xedc32484eb08ea 0xfec1fb827308f2 0x13440ce881703ee) (w 0x16ac1c4849d1776 0x220425784f709a6 0x18c44884bd099a 0x2c243de42e387ce))) (q (q (w 0x134c1c482e30102 0x133444084af09ee 0xa1c4558891097a 0xeb2143c3e700c6) (w 0x1eb4277851508de 0x10414381330d36 0x12bc27b84d309a2 0xa1e26684bd1122)) (q (w 0x2522171c9491179 0x67447c88bd063e 0xe2445a867b095e 0xf9e02084af1656) (w 0xf9a171c67b05c5 0xf740a143e789ee 0x104257869b09de 0xb8a020c3e70996)))))))) (q (q (q (q (q (q (q (w 0x22d40ce8041063e 0x10644882870712 0x1b6c4248b931231 0x133c06a854b0fba) (w 0x12bc0ce88c709a6 0x224427b88910082 0x55428c812e8083 0x53c4ed8154825f)) (q (w 0x53e00688c68287 0x1064488041113e 0x802143c57517d9 0xf4c62f42e38532) (w 0xe961d2843e87cf 0x134221fc53909a1 0xaf223ac4b301e2 0xe0a24ec22b0452))) (q (q (w 0x2efa067c03d019e 0xf3400b44bd82ea 0x150c04c42b98572 0x9c405240998852) (w 0x10a6162882e84e3 0x13fa265c3c307ed 0x147c35b44cd87ba 0x34a17dc2fb0cf2)) (q (w 0x1a6c14640d38562 0xac630c81ec851b 0x1a6c40183dd09dd 0xbfc533881889ab) (w 0x5cc41786bb0db6 0x136e25d84d11222 0x2082138c47704e1 0x13ec28088230016)))) (q (q (q (w 0x138627e8bf688ef 0x20c2271c3bb0269 0x25fa274c6cd12fe 0x11e424f87a902ee) (w 0x120c0438415104a 0xf4c2da85d709fa 0xcbc3668831058a 0x13fe31d86ba865f)) (q (w 0x127c3d4818109d1 0x209436d881908f2 0x159439c44e98db2 0x206436c88250a1b) (w 0x188c36688310db6 0xcbc30b84e90c92 0x166441444e98bae 0x175c3fe82fd0bc2))) (q (q (w 0x143e4b6810885fb 0xa6c3d481210302 0x2064274827305fa 0x60619786170db6) (w 0xb140cd87610ea1 0x1b640bc88248337 0x2cc422e850c85fb 0x2bcc4c0858b157a)) (q (w 0x143c1f4882b1036 0x1b3441886891546 0x208436c882505fa 0x1b3441885650336) (w 0x66e06c86d9104a 0xbf61e984fd09d5 0x2902197c07f16bd 0x2cc420d445d884a))))) (q (q (q (q (w 0x26042c5894f13de 0x20c42b283410686 0x119c2e282590d9a 0xfa4415881b11c6) (w 0x1a2c1db8a830302 0x209c1e988290b2a 0xb1409081770336 0x25ba20dc0d90f52)) (q (w 0x171430885a303ce 0x2a0c36688310b2a 0xedc0cd88270242 0xf4c41481810d16) (w 0x1b6c40c87fd058a 0xb1425a84e088cf 0x16345518ac889c3 0x115c063852102da))) (q (q (w 0x10dc5e480911042 0x2ff440184e10572 0x192420284090802 0x20ac40d8c4b08ce) (w 0x127c05383d507d2 0x1b3441886250836 0x209c09088e30c46 0x60434583b70336)) (q (w 0x206416283d31052 0x2dc10140a78db6 0x17f414d80850c92 0x171431181c7014e) (w 0xedc541818111c6 0xf4c41485950d16 0x127c0cd8827058a 0x2a4410140a78836)))) (q (q (q (w 0x2de042829b0bfa 0x165405b81c71495 0x17f404284170712 0x66c54188270302) (w 0x127c1e98829076e 0xb1405384e70836 0x2604598897e810b 0xae4284817912de)) (q (w 0x2bcc1f4882b1036 0x189431380a70aa6 0x1ff436d8819027a 0x209c2ca83b7010a) (w 0xf4c414868b0336 0x11743668831058a 0x4842c080a70d9a 0x29e17f8b26810b))) (q (q (w 0x2de29487e91875 0x214162869f0651 0x42409086bd0b02 0x2eda09ec2c509fa) (w 0x4f4162869f09fa 0x2a845c38ae48803 0x13f4197840f0712 0x2084414859503a6)) (q (w 0x19cc25b84af041a 0x122c20086690946 0x214090813d08b2 0x6040cd88271506) (w 0xbba042c2c51036 0xe2c4dc413d95e6 0x66e2f5828c8303 0x1a9440c833f0e5d)))))) (q (q (q (q (q (w 0x118c36286bf0db6 0x158423d878d07ea 0x20ac40d8ac10c2a 0x2dc042881f0d12) (w 0x2a845c585a10466 0x2de042881f0bc6 0x160c06fc0df0d85 0x39400483cb07ea)) (q (w 0x1cdc38287590f1e 0xfd2004c7350ec6 0x158423d86bf08c6 0x8c1e583f681cb) (w 0x1d8c00487590002 0x265437a852b01ca 0x195c32e85950302 0x206c4cc8aa1016e))) (q (q (w 0x1a2416284d91056 0x207c54188270bc6 0x5cc2ab4009810a 0xfbc2d282331582) (w 0x10dc414859515ca 0x24441c483b109aa 0x13442678b8d01da 0x208425784f70ea2)) (q (w 0x207c2f1881b0012 0x2a0c1628827010a 0x2de08481210d12 0xfd41fd804d0795) (w 0x158423d85848303 0x12a425384e283a7 0x2a3426184c70b8a 0x17bc60e42338cfa)))) (q (q (q (w 0x1a7c5f4428d8b32 0xcfe07d8a5685df 0x10060c6829d018d 0x1a5c5db80b7105d) (w 0x10162ce84af09ee 0x134c26787fb1221 0x12ec2028827075a 0x290c4128697176e)) (q (w 0x13dc46d857b0aa6 0x27dc05b4405895e 0x136c09044098a8e 0x2dc18c86170d5a) (w 0x13dc25787510812 0x12bc34f8bb7105e 0x2de202883109ee 0xd9a090c22f0b4d))) (q (q (w 0xdd2117cc85157a 0x61404e431984be 0x262202c0c1018a 0x560c4801501e6) (w 0xee01d8453075d 0x4f4185827f06c9 0xbcc11d87148133 0x96012839884ff)) (q (w 0x137c26e865d0839 0x1a741eb823e8617 0xe6625c851686cb 0xebe2f6859916f1) (w 0xdc411284b90d69 0x186434e820d0c26 0xd942b4879d054e 0x10261d785ed0b32))))) (q (q (q (q (w 0x16640de83af1561 0x4e413782de875f 0xb2a09cc69d03be 0x34451f82a705e6) (w 0x19e417c8a3e81a3 0xa9c2cc869d01a2 0x77c5bc822481a3 0x1a7462b80d10b32)) (q (w 0x16bc12382ce81a3 0xb9451c4247837a 0x16b2137c1bf0ad2 0x185c1e284ff03d6) (w 0x7842e68139050a 0x1fd4153869d06ca 0xe042d641398b32 0x166413781390c2e))) (q (q (w 0x20b209cc0d1054e 0x3441d7879d016a 0x7ae2cc82a704de 0xfc17283650701) (w 0x16640de82470b62 0x2672123c0d1054e 0x166434e81e113fe 0x4e4068879d054e)) (q (w 0x12b400d41398c12 0xbe433c84b1075a 0xa9c2e483e105be 0x16643098b79044a) (w 0x9be317869d0272 0xb3e2d889bd0701 0xb3c0df86170f39 0x34413785d103c2)))) (q (q (q (w 0x16b434e81390b32 0x17440f082cf160e 0x4e4068859904de 0x6fc167426f8d3a) (w 0x17342e581e10706 0x1a7409c80d10b32 0x16b430b840885bf 0x4e416f826f0746)) (q (w 0x2c1c51541398b32 0x166409c80d1059e 0x1a741ee823e84df 0xeac3178016847f) (w 0xd1c35f42cf8702 0x19e406486a10d12 0x16c40df8427070a 0x91c1128997059e))) (q (q (w 0x17442e581df0c46 0x9bc06882a70d3a 0x3262cc8139047e 0xeac00b89970661) (w 0x91c1c181bf0b62 0x9bc06882a70d3a 0x3241ec8599047e 0x26a2064c5eb0272)) (q (w 0x2932068c0b513f2 0x4e615389af054a 0x9da0dfc1750f69 0xb541038247855a) (w 0x17d41b98087172a 0x4ee281813a84df 0xe0c1c085f10825 0xb3e1cf8c0484ef))))))) (q (q (q (q (q (q (w 0xf1a137c1d904dd 0xb7e30b81ed1272 0x28242e681d504b9 0x6e4172831b1736) (w 0x111a0eac5f30b32 0x13e41f342e5830a 0x3461a580d085f3 0xb9a18dc5e3169d)) (q (w 0xe3c21942e78d02 0xd1e1bd86e28663 0x167a1bdcbb716a1 0x1a4416343818d22) (w 0x2fc13280a4858f 0x177c45d4265818e 0x176445943ab90fe 0x20741c143af9176))) (q (q (w 0x120c30485d30372 0x2f9c17482e2878b 0xb8e2cc8b790372 0x129436f82c7108d) (w 0x166434e800b0bae 0xe8415842c78162 0xba636988c68563 0x1f6a163c0b1058e)) (q (w 0x211c53686a90312 0xfa41e286df105e 0x20542eb86d3118e 0x2c16388bb0bc2) (w 0x3541f642c78162 0xf161f28389125e 0xf8645985e51029 0xb1c00580b1078a)))) (q (q (q (w 0x1f2c2ef87d4858f 0x10840dc8260878b 0x136404642618b32 0x17a440a408d858e) (w 0x32440f43e590fe 0x17a406487fc87cf 0x2341f243e787ce 0x23600580b1058e)) (q (w 0x16bc01a863d0411 0x10840dc826103aa 0xeaa0eac2e30b32 0x2c05882c7011a) (w 0xc841d08304811b 0x9862db82f90336 0xb1e1c18385061d 0x31f2171c0b1110d))) (q (q (w 0x3bc5ee42f988fe 0xc162508b3281df 0xc3e058800d1111 0xfb624785770b25) (w 0x892187c30f112d 0xffe33a82ad07fe 0x13ec447808d1139 0x179c61844098a02)) (q (w 0x107652d83fa8837 0x188c3208a971675 0xedc0c3825f0b96 0x20bc4c589870fb6) (w 0x12ec34e81eb0c26 0x22a446385d7094a 0x22ec2cc808d0dc2 0x2c1f088150bc2))))) (q (q (q (q (w 0x22a410988c683d7 0x1e72109c7db011a 0x284c074821d136e 0xa641098187192a) (w 0x12ec26c86e103d6 0x7ae00585d7011a 0x84e07c80eb0f39 0x8e41754421856e)) (q (w 0x8e63ce881d159a 0x175c1b982ed0755 0x8e431083ae85db 0x175c17681b3036a) (w 0x8e60f5800b05d6 0x178445d81af0f71 0x7ac11c881507c2 0x22a4252868d0016))) (q (q (w 0x3d437241af811a 0x1fc3ec41eb81aa 0x24844d7832c8473 0xbae25982ab0de6) (w 0x29ec4f0892d0f39 0x6bc44782eb054e 0xcb62048bb885db 0x6bc44782ed023e)) (q (w 0xbb602c82d4823f 0xbb43ce837f0111 0x21ac165816506d6 0x63408d81af111e) (w 0x2e242c341658232 0x1e74290807706d7 0x19dc155833f11ca 0x5b40c6855f02ca)))) (q (q (q (w 0x6bc44781190236 0x27220b2c32d1152 0x594281818d1712 0x157c0d7888f023e) (w 0x21aa19fc32d1152 0x2dea1b9c0c9054e 0x5f63dd8b8902fa 0x157445d86fb05a9)) (q (w 0xacc09b837301a2 0xaac43583e510fe 0x5f4037807b0f3a 0x594281833f022a) (w 0xcb445481af111e 0x462068c7db023e 0x1bc3ce41378a06 0xf45d5407b80f6))) (q (q (w 0xf5c1b8879d0962 0x8e420b84130916 0xe8c37b850306fe 0x22ec0d7888f0562) (w 0xf841f288150bc2 0x13f4206403d8bae 0x1efa0b2c3a10926 0x66c0b28371096a)) (q (w 0x22ec01e889d07a6 0x175c1f083e50bc2 0x1ca43dd403d902a 0xf408c887f031e) (w 0x211c0ce8a51102a 0x3445d689af023e 0x140407e84d7069e 0x24a444e8b910cee)))))) (q (q (q (q (q (w 0x3f408c411f9152 0x47c2c8811882cb 0x47e07e88a90a02 0x46c02988dd0471) (w 0x13cc3dd405381fa 0x24840a482ea82fb 0x145418b414988ea 0x12bc01a8b170112)) (q (w 0x34444e89291456 0x47c2c0818d030e 0xd607e811b02ca 0x3f40fd821d0235) (w 0x2cbc5c4858a83f7 0x26bc0a482a500f6 0x7ec153811b006a 0x5b408f80fd00a6))) (q (q (w 0x2e242c6403582ca 0xa9c053877a80a7 0xa94463811f108e 0xa9c4d784e5014f) (w 0x344053411f81fa 0x227415389af023e 0xd607e803509ee 0x28d445d868b0465)) (q (w 0x10843ce803d008a 0x4e453480d501d6 0xb6c0e382a5117e 0x223c0d7889d0d2e) (w 0x10ea01ec2a7006a 0x29e15380f901d6 0x2a3c40a818502f9 0x3d412e85bd0656)))) (q (q (q (w 0xa94290852b0fb6 0xa9c16c8337147a 0x223c0d7889d0d2e 0x2ca450540d1806a) (w 0x154c0418bf703fa 0x11e425e85890f76 0x13f40bc88150b1a 0x22742108ca0823f)) (q (w 0x47c01a888f035e 0xcdc068803d10fe 0x211c15382d905b6 0x223c0d7889d0d2e) (w 0x7541d5403d806a 0x34601a85d7150e 0x2e2407a818502a1 0x16242c587db0a42))) (q (q (w 0xbcc01a888f168e 0x28f44f8822505ee 0xfa4153869f05b2 0xd444781af113a) (w 0x231c2b2884702f2 0x2cbc5a3411f807a 0x6bc650889c8293 0x2f4a0b2c035111e)) (q (w 0x17f445484150a56 0x3d43ed808714d6 0x1e741ea84eb0aa6 0x227407c84fd01d6) (w 0x59401a888f035e 0x59408f887e82cb 0x7561aa8af482fb 0x7ee08d8a610439))))) (q (q (q (q (w 0x75646381d50079 0x8745c485d30839 0x21fc06880630102 0x8ce01a888f02ca) (w 0x2cbc0be898915bd 0xd444781d50d7a 0x2e2461b87da83ab 0xac60ea82d08473)) (q (w 0x7ec27d81d51151 0x223c0d7889d05a2 0x61c11c41d5806a 0x21fc08f816d031a) (w 0x47e01a888f02ca 0x7ee08f82330229 0x13ec08d81f905dd 0x6dc3ce81fb1152))) (q (q (w 0x223c0d7889d03aa 0x61c4e641d5806a 0x6e4459817d0662 0x21fc06882b1033a) (w 0x13ec454811502ca 0x22740ea80750236 0x34601a888f035e 0x6bc44e8c6f1485)) (q (w 0x19f4068810f01aa 0x47c4548035111e 0x23442b9863682fb 0x131c261838b0722) (w 0x22fc0be88c70682 0x21fc33e804501aa 0x1e7401a888f02ca 0x211c06880f901d6)))) (q (q (q (w 0x5f608f88a90322 0x128c468855317ed 0x17e410241d58682 0x22ec04c855303fa) (w 0x1bd445981b9051a 0x354434834103aa 0x5b410e81af113a 0x3ac3ce816510fe)) (q (w 0x644423810f01f2 0x47c454818f0f76 0x1f6c0be85270a5e 0xd444780d101ea) (w 0x26608f88a905d2 0x22a401ec6d50079 0x26408e84fb023f 0x227406880eb043a))) (q (q (w 0x5f601a888f035e 0x75625384a90269 0x231c0f584c703a6 0x22a4295867d02fa) (w 0x11404c811d09f6 0x3ac3ed821d0f3a 0x34406a80f501f2 0x227445f816510fe)) (q (w 0x26601a888f035e 0x34626381d50985 0x1ec5c48b2f0b09 0x74c06880d5022a) (w 0x64463867d117e 0xd4447887f008a 0x22a427d87a682cb 0x223c0d7889d02ca))))))))) (q (q (q (q (q (q (q (q (w 0x13f460c4165806a 0x1f6c29588a882fb 0x45408e80f509f6 0xd444781af113a) (w 0x756153895a83a7 0x5f40b281d300b2 0xd444781af113a 0x74e019879c82cb)) (q (w 0x594109869f004d 0xd444781af113a 0x594369811f02cb 0x12dc0e987e4823f) (w 0x1f6a0b2c4ed062e 0x63c0c288a90292 0x231c4b682810f76 0x205401e814982da))) (q (q (w 0x211c01a888f023e 0x29c09c403d8132 0x13ec0a48697145e 0x2274423803d1152) (w 0x205401a888f035e 0x59201ec099023e 0x1f6c0b6811b16ce 0x6bc44e8697030e)) (q (w 0x47c01e81911152 0xdaa04cc035111e 0x236c277855307aa 0x5b410981eb0946) (w 0x61c3ed852b031a 0x19f40d7889d0d2e 0x47c01e81911152 0x26604c8035111e)))) (q (q (q (w 0x227404c84fd00a5 0x14ac0c6816d035e 0xd444781870fb6 0x47c01e81911152) (w 0x14c597858880a7 0x61c45487db0a56 0x47c0b6803d0322 0x18da01ac035111e)) (q (w 0xe3c26386f5088a 0x14e042882e807b 0x2c0a04cc18d12c5 0x20c62740a78772) (w 0x11ec2c5411f87aa 0x59604982948293 0x2ae20e9cb151239 0x74a0f5c3d90aee))) (q (q (w 0x2434230822711d2 0x2a8c10a83c70712 0x206c415866705f2 0x20840f286890b6e) (w 0x5e42ce8085103e 0x794042800907ce 0x20bc63f88311042 0x2dc2144085824e)) (q (w 0xffa042c085024f 0x20c42f980090462 0xb145ca80b71042 0x2641780850ffa) (w 0x200c03e80310235 0x1a743ef826307ba 0x2143fe81d90c42 0x10a4004882508ee))))) (q (q (q (q (w 0x8c41ff8a848013 0x242eb826f172a 0x2605480850ffa 0x4f2018c1271041) (w 0xd044b78b270456 0xbe454c881b0212 0x14c40f8179105e 0x315441280091052)) (q (w 0x242b280ae8013 0x2d6a004cc55104a 0x24018405381e6 0x28b2004c82f01b2) (w 0x2cd44c440318492 0x162c1158c90810b 0x2af44a783431302 0x5e41b38a670a1a))) (q (q (w 0xc9400440a98682 0x2de295888e815f 0xb8a06cc6690271 0x1acc0044109801a) (w 0x4f61538bac824f 0x74e44e81af111d 0x7e634b857b17d9 0x7ee44f808d1121)) (q (w 0x2363e7808d0f99 0x5320fecb6b1101 0x21fa097c327025e 0xd400442138d9a) (w 0x6a210ac6db006b 0xf04449421d9302 0x42608488948457 0x1e644a484410049)))) (q (q (q (w 0x199c221833a804b 0x8ce1a58a108463 0xe120d7c0b1035d 0x8e608b805300de) (w 0x10fa124ca930011 0x122459c42638962 0xa3600b838484df 0x31405f823d0139)) (q (w 0x20e4058883a813b 0xa3600d828c847b 0x245a077c54101dd 0xf345fd429581ee) (w 0x9be190826e8563 0x160c39b878f01bd 0x159405442c588f6 0xe8c08340a98d12))) (q (q (w 0x156c0a441078a06 0x3d607a80088293 0xb02155c2ab0011 0xda4127836d07fa) (w 0x34445424f86c6 0x5cc3e642e3917e 0x6c60d8800885d3 0x22166c2cd0011)) (q (w 0xb2c00442dd85ba 0x3f607e80088597 0x412168c2d10011 0x3ac00441058566) (w 0x3c6078800881d7 0x2207cc0f90011 0x6dc00441038206 0xa9e1538008836f)))))) (q (q (q (q (q (w 0x220dcc1b90011 0xacc0e041bd837a 0x71615981c48383 0x22175c9a10011) (w 0x293c004425d84ba 0xc5e512800885e7 0x22190c9af0011 0x29340044285850a)) (q (w 0xcae6288008864b 0x22196c9370011 0x2f6400441018202 0xcfe5ed80088677) (w 0x220ccc1990011 0xacc1994343975a 0xd2e37980088667 0x221a7c4c90011))) (q (q (w 0x174c004436b8806 0xdce56d800886e3 0x221c2cad30011 0x18240044391947a) (w 0xf0664180088773 0x221ebcac30011 0x11940044027804e 0xb26164800887b3)) (q (w 0x22108c2b30421 0xacc0a143e188e2 0xade15b80088287 0x2209cc1390011) (w 0x75400440c98192 0x4f609e800883ab 0x221f2c45b0011 0xacc083400981b2)))) (q (q (q (w 0x38c01682bc81b3 0x41e3288bea805b 0xe12130c261107d 0x86c09742b3831e) (w 0x6563428194825f 0xe1607980e9084d 0x22721f3c0fd0659 0x2be41d83e7015e)) (q (w 0xb321f3c19d0171 0x2f43d943fd833a 0xd3a1ffc2730502 0x1a6444f434f81fa) (w 0x300419b834105ba 0x224c28081188807 0x102605780fd0806 0x3f420482ff0659))) (q (q (w 0x63c24887b28813 0x102405784031126 0xcb417f834f1012 0x1b6444940af81fa) (w 0xbac0de832b010a 0xcb407a87cf113a 0x6f617f80af1106 0x5c408a80f50f9d)) (q (w 0xa9c495432d82da 0x299c1b1889f066e 0xdc424281bd065a 0x7cc15583fc869f) (w 0x18e08a806308e6 0x1f3c0e3815707c1 0x224c19b817b05aa 0xa040d5836106d2))))) (q (q (q (q (w 0xb54136830482af 0xd2c12e8147038e 0x24165806308e6 0x3d40c28115153e) (w 0x55c3d982a706aa 0x202406488970bc2 0x18e05781bd069e 0xd2c17a86d90669)) (q (w 0x282c54f82cb0642 0xd54037847307ca 0x17840ab87b3054e 0xd3c40480c9112e) (w 0x51e03180af037a 0x17416a832d1901 0x1094247809c80bb 0x67438685b2813b))) (q (q (w 0xc41b081f1066e 0x31405f82730076 0xf7c03081c70942 0x225c2f08505013a) (w 0x22c1ff4031823a 0x5fc2958369028a 0xf9402e80311126 0xee40a3811501aa)) (q (w 0x17840ab87b31106 0xd3c40480c9112e 0x18c3e780af037a 0xcdc49580848063) (w 0x5b40c783631126 0x1ecc03187cf0062 0x32444b85e102ae 0x6f41a78809054e)))) (q (q (q (w 0x2272018c0af1106 0xc402ec83b0db6 0x18607b876e8063 0xdfc197850310c9) (w 0x112c245828c80c7 0xdfc2588063010b 0x22c2fb80d88117 0x1134234828c8117)) (q (w 0xe8c2fd88f70826 0xcbc25886730a06 0x22e045806306fe 0x18c04580850675) (w 0xf42031c37f0962 0x1dc1c14085891a 0x1632045c417081a 0x6c29b82a9025a))) (q (q (w 0x12ec1f4859d00ee 0x112c23c852100c2 0x22c245849f06fa 0x18c1bf83a50bee) (w 0x84204ec3a30a06 0xe1c2098551010e 0x126c04e83830862 0xe942fb808b0896)) (q (w 0x18c18b806106fa 0x1861d1837f0a06 0x1bc2031c0730109 0x152459e4073809a) (w 0x200440880a8810b 0x2054419813f1016 0x452045c815035a 0x3840ca406f80de))))))) (q (q (q (q (q (q (w 0x15ac2b98422813b 0x1a1420880d0815f 0x31611a8120817f 0x1d5c32b82c50301) (w 0x2b0439b82e70b42 0x1e2206cc5290d02 0x16841de86150822 0x39423d865707ea)) (q (w 0x366294868101b2 0xc6a072c5e9089d 0x22a090c04b00aa 0x176c173413f87b2) (w 0xfd40118072828b 0x1cfc189402387f6 0x2de05b87da80e7 0x2c644880b1113d))) (q (q (w 0xed20a3c2090115 0x55e15884150bee 0x22a0c0c2990115 0x28c450e41ad8372) (w 0xaac16641b990b2 0x7f43e541bd81d6 0x84612d87ca83fb 0x1ed211ac0b70b11)) (q (w 0x5be09687d102de 0x102a03ac0750115 0x1a7c30582c718ce 0x9764e787a484b7) (w 0x9da102c2050115 0xc72136c4fd086a 0x9de34a8afd07a6 0x1f440058a1f0f9d)))) (q (q (q (w 0xb242eb81710f9a 0xa440d882090686 0x2040b682a70432 0x10ba104c1790656) (w 0x4e210cc16d01f2 0xfc4075828d8d32 0x82415b83550432 0x1f445d4808c8413)) (q (w 0x17c08a80f501fa 0xe441eb81e300b2 0x5b40bc820902e2 0x5e40df405f8d32) (w 0x1a6407a8138837f 0x8660b8808c8413 0xd54146429989f6 0x3ac0b8801e851b))) (q (q (w 0x824146801f81f2 0xd54153805f146a 0x826280829880bf 0x862146c16d0231) (w 0x3f400f8a0d03aa 0x7e0b68209051a 0xd2104c0f50649 0x224a00fc01f0782)) (q (w 0x1a7c43a88a30166 0x45410480830d3a 0x6fc3e888ab01ea 0xd5400f817102f2) (w 0x1aea00fc05f02da 0x13dc163405f94b2 0x1a7c60141718f42 0xf601e8144837f))))) (q (q (q (q (w 0x5c63ce800d02e1 0x1e6a104c5fd0115 0xddc3c080a90db6 0x1e74366879f0f3a) (w 0x1f9c27d82c68433 0x10c40b883150432 0x5c621684270f3a 0x1be210cc1af05c5)) (q (w 0x614029428d842a 0xa660c28b8080a7 0x47a004c2150011 0x61411c411f89fa) (w 0x1b6157806c8473 0x22a154c6930615 0xa4c04542918522 0x6ce0d9808a8527))) (q (q (w 0x22a0d8c1b10115 0x17e40454297852e 0xac62f7808a8557 0x22a15bc5fb0115) (w 0xa6c04542c58be6 0xa2e145808a8537 0x22a144c2890115 0x21c04540818102)) (q (w 0x1f603e808a810f 0x22a038c0710115 0x6dc045407980f2 0x7460e8808a836f) (w 0x22a0ecc1d90115 0x6ec04541b5836a 0x75e0eb808a8377 0x22a100c2010115)))) (q (q (q (w 0x81c04541ff83fe 0x22e101808a840f 0x70a0f1c1e503c5 0x7940e041c383ca) (w 0x2260f280888383 0x1020f2c181040d 0x75c3cd42038d32 0x43608681468593)) (q (w 0xb8e0c380b50631 0xb9e139841b0301 0xafc10586610175 0xbd633e84388417) (w 0x5c2154c3bf0551 0xce019830585de 0xf2182c07d0609 0x75c0b8403d8776))) (q (q (w 0xa4c14582248617 0xc660eb87de862f 0xc6e04382090829 0x15e06380570185) (w 0x46201cc0390381 0x1f458040c381da 0xc96280842a863b 0x784112812b02e1)) (q (w 0x1d40b841e183be 0x19c36e432b823a 0xcb639083470002 0x5c2197c00d10e1) (w 0x283c3d3833581d2 0x2d9219dc1870232 0x1a7c16a8c1118ce 0xd1e0eb82d48687)))))) (q (q (q (q (q (w 0x12bc5c18bb70245 0x20408e41238d3e 0x4644f283348697 0x3b40b84335823a) (w 0x24ac1a881e2869f 0x5c421a82af05de 0x46c03f808700ee 0x34e09580d286e3)) (q (w 0x3272095c90b03c5 0x114c060437780fa 0xa6c103841713da 0x64c24a84250412) (w 0x4c4f2825a8183 0x9140e0437d895e 0x81c1568316848b 0x17dc602431792b6))) (q (q (w 0x11bc634437f8742 0x3e40db82d08707 0xe8e0ec8304870f 0xbbc16c826703c5) (w 0x91c10341e3855e 0x892123c2d505b6 0x251c15682d503a2 0x6b41b54267854a)) (q (w 0xdae11588a8854b 0xb1410343a589b2 0x17944c143b583b2 0xf5e123820487a3) (w 0x1bfa1ecc1d700f2 0xfbc5c243df8b32 0x5162ca81451292 0x7921f0c52b0329)))) (q (q (q (w 0x1e603c820903ae 0xebe1d780610755 0xf961da80750745 0xe0e4fa838317f9) (w 0x1f4089830502e2 0x740b8411380ea 0xcaa00bc0170036 0x14040c880c3063a)) (q (w 0x1d403e8170803b 0x11b44f680bc80fb 0xa440a382070486 0x6cc18540bd8102) (w 0xabc03e4207848e 0x91e07581388487 0x1c60eb807103fd 0x20e2148c1d703a9))) (q (q (w 0x12fc011430b8692 0x514459402381b6 0x51c1c482ab1542 0x3cc04b81b30086) (w 0xd1c157807d02e2 0x99c14980071256 0x61415580bc8087 0x9e456b87bb1166)) (q (w 0xc0454c8ab3123a 0x10c19b836306ce 0x1c33e88bb0fb6 0x99c11382f90b2e) (w 0x1b3445d868b10fe 0xd2021c00b0156 0x5e402180978d9a 0x10c36683aa8087))))) (q (q (q (q (w 0x516366888e8087 0x10e37e834d0086 0x74a0d9c59507cd 0x1b4c021431d8db2) (w 0x5c403e8c448087 0x10e36a80428657 0xae21a4c5df10e9 0x81c3f680e90182)) (q (w 0x824149810d036a 0x4741b8826703f2 0x10c27e80870d2e 0x30636688ba8087) (w 0x74a021c6d30085 0xc3c45d410d8d9a 0x10e021810c840f 0x14140c480870239))) (q (q (w 0x6860bf81a08527 0x10a0c5c2970315 0xe8c1eb40438daa 0xac42cc823f03b2) (w 0xb140ec81da8563 0xc3e02181db8c5a 0xd361b385b906c5 0xce419e8a730e95)) (q (w 0xf9e06d82f486e3 0x21721f7c1851679 0x17b410743f18822 0x1ddc110420f8b32) (w 0xbe4559875e8443 0x1a0c1cd43f59532 0xc25480cb098a 0x1444c0810b0822)))) (q (q (q (w 0x1d34385800702ce 0x1a0c294839a80a3 0x12a41f382a3098a 0xe33e800301b6) (w 0x32e36682771175 0x25cc02781690aa6 0x18344d6404f8dde 0x13a1fdc1a301c6)) (q (w 0x2ac00383f500a2 0x171c45d404f835e 0x158c36682770c56 0x13402381690aa6) (w 0x13f402781f50092 0x1cbc3cb86bd0426 0x1c443e38a990252 0xfd400183fb0dde))) (q (q (w 0xce419e872d02f2 0x32943a6867d000e 0x43418781af0156 0x40e740478dfa) (w 0x6bc055872d009e 0x1efc3f7404d8e42 0x131400b84a3080e 0xe6c0ce82bb08b2)) (q (w 0x16244c081ef0fee 0x19f40b3804903f2 0x13f418785e50bd2 0x117c0b4810b0002) (w 0x154c2c4858b0fee 0x4a427e804d0196 0xc1b48a990426 0x1cbc00381790b2e)))))))) (q (q (q (q (q (q (w 0x1c44652874d0e16 0x2ac19c833d0e5a 0x17a42f0867d035e 0x11c37e810d061e) (w 0x26041cd84c48003 0x7c42a981a30576 0x13f402680cb07a2 0xc094867d0426)) (q (w 0x32943a6800707ea 0x5e41b483091532 0xcf43968711061e 0x11e0d780ab0672) (w 0x12618785e90425 0x1794026c6cd1165 0x1a1c060404f861e 0x4340238049009e))) (q (q (w 0x4329868b0dfa 0xf6c37e4001812e 0x60008097060e 0x11e18483cf0df9) (w 0x4024c6bd15e9 0xcf41f88ca48003 0x14617a86ee809f 0x1bf2000c6d30001)) (q (w 0x1b4c02480011786 0x13434382128003 0x32e18785e50bd2 0x42e19c83f50e59) (w 0x127c27e8c4f0829 0x11410985f70106 0x1f6c3dd804f0216 0xd6c1ab802d0d9a)))) (q (q (q (w 0x9ec13a82810156 0xd32016c597000e 0x2c055804f87ea 0x3122085c30f000e) (w 0x21fc2fb849f023e 0x1f6c3dd81790216 0x1bf42cb802d0d9a 0x4140800b0cfa)) (q (w 0x5e4027402d861e 0x2c140b5404f800e 0xb404b41678ac6 0xe5438b402d8092) (w 0x2a2c428865f0542 0x22343af4169834a 0x1c4454c812902ce 0x165c0bc810b0006))) (q (q (w 0x110c1808357000e 0x19f40b48c5b0ea6 0x2ac000830f04ea 0x1bf404b804d0016) (w 0x60868049005a 0xc3c00085e10181 0xc065810c8007 0x60a286d30002)) (q (w 0x48a001c1a50415 0x182c491402d89ee 0x12bc043813b09de 0x6ec0a3404d89ea) (w 0x3062988000812f 0x5c2065c0f707dd 0x76416a40fb81f6 0x30400086c9005a))))) (q (q (q (q (w 0xeb457f410b87d2 0x13dc07e8bba821b 0x1cc44594123895e 0x32c08684d705fe) (w 0x32e27b801701ee 0x54c05082750d55 0x32c3ed8525008e 0x5e42c48ab30a42)) (q (w 0x22fc4e787bb0092 0x1b3421b85790aa6 0x3042be857b002e 0x42c2f480070002) (w 0x12607b8bba808f 0x5c00080470245 0x1bf4060857d0af6 0x21fa023c0c10af2))) (q (q (w 0xb3a065cbcb052a 0x21fc27b8209010e 0x15ec00b80010d9a 0x42e02380c10afa) (w 0x3544af83a910ed 0x151c1848bbb099e 0x43641b887f0f96 0xda419e83390e2d)) (q (w 0x1efc45d859506c6 0x22cc42a85e5034a 0x4345e48061108e 0x5c21b84af0196) (w 0x11c060857d0af6 0x42c00084f70cfe 0x5e440740cb8daa 0x5cc02487ca8217)))) (q (q (q (w 0x5c27b8047095e 0x4060857d0af6 0x45c048834e808f 0x125420783d504ca) (w 0xe7c14a812d0106 0x5c00084f7008e 0x5b4060857d0af6 0x5c00081230196)) (q (w 0x1bf4060857d0af6 0x1f72023c0c10af2 0x12642488910b2e 0xf2048c1a71121) (w 0x3cc3cf403d8786 0x7f443840c181d2 0x170c0ce864a8197 0xed406088bd00e2))) (q (q (w 0x9340408185022a 0xd9c3de827304a6 0x93c221833d04f2 0x11c461875f0cfe) (w 0x1fdc0118af5021b 0x11c461858d0a52 0xc5c177807c8247 0x301c094c2c503b2)) (q (w 0x158c0914145808e 0x48e0a2858d0a16 0x2fc02280c10229 0x61446185590ec6) (w 0x11ec2c187bd0102 0xbe402381230902 0x51460f810c8247 0x1ef4040818515ea)))))) (q (q (q (q (q (w 0x1624240847b0a46 0x224417c81230b16 0x5c2086c007008e 0x1594086412381e6) (w 0x1a241178a6e828b 0xf0c22841538ebe 0xafc32d865f01be 0xda400284bf0452)) (q (w 0x16240a9830706da 0x11ec3af87950846 0x1a2417c8aa30b16 0xaac0e241538cfe) (w 0xb24038831702cf 0x20408a80e902e2 0x24c0b5c29b030a 0x61414d80c7011e))) (q (q (w 0x62a047c7ab0102 0x24c08a814b016a 0x1b6c3dd80810802 0x11e4047814b830e) (w 0x162c24081530b16 0x1c023814504ae 0x2a2047c10d0d12 0x1b6c44741459116)) (q (w 0x23c0a2818b9072 0x2242047c007021a 0x213c44580470152 0x1b6c0548836821b) (w 0x220443d884b10fe 0x122047c08f008e 0x12602388c70db6 0x1f120d3c08f0aca)))) (q (q (q (w 0x95c4dd8153039a 0x1c0248689034e 0x1f32024c08f008e 0x574023889106be) (w 0x32c0478049111e 0xcaa024c047011e 0x1a7c1a382d9055e 0x32e0bc8048811f)) (q (w 0x5aa091c0e90245 0x23c3d589f10532 0x54e0b6804702ee 0x1eec05a86470179) (w 0x1b6c0bb808f0296 0x124065816d02a6 0x2f60da8146811f 0x1594065c047100d))) (q (q (w 0x1f120a5c049011e 0x2dc29581538db6 0x2344157892682bb 0x35401b84c3020a) (w 0x1a7c0408115018e 0x5b4096810b052e 0x57433f858508f2 0x23c06581790296)) (q (w 0x12404782e90092 0x12634d82b0806f 0x206023813314fa 0xf5c08a81d70245) (w 0x2ac054408f8d3e 0x32e00384d9018f 0xa0a082c0370102 0x48e34f822d0562))))) (q (q (q (q (w 0xe8c096c6db0755 0x48c0c3808f00ea 0x80203ac0370bae 0x41403a40338066) (w 0x84402483c480eb 0xf9409640498b2e 0x1d402481230302 0x213c0a24049806e)) (q (w 0x60401981e480eb 0x76411f810d1072 0x29fc2ef88890b32 0xdc2eb804910e2) (w 0xde00380a88067 0x6fc32a40498156 0x2a43e2408f853e 0x5e41fa8370820b))) (q (q (w 0x2bd426c80ab009e 0x17a027c033000e 0x19b401d843d0072 0x55201cc6bb02aa) (w 0x8fc01d8251070a 0x16642f581ed0c26 0x694198403b8c3a 0x1c054804e821b)) (q (w 0x7b2091c4d90156 0xf1c30b803b0e12 0x1b6c3dd403b85be 0x92c48e412d8f56) (w 0x4ce0ce819f00be 0xb9402f82270381 0x4cc15e82ff0626 0x67c189405f8262)))) (w 0xe244d687e30267 0x1fdc3a2802300be 0x14a429185210262 0xbf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089172),(1,160632553102242524999815262751938297897001),(2,15089819494550180372486),(3,67),(4,14161182772),(5,6980034645),(6,16980287575),(7,571992890830880815),(8,15301640256),(10,123708816728197),(11,14631420108),(13,119860593524871),(14,123709353893928),(15,4362502177),(17,8295763047532366175352370523185173),(18,6571787945108127219751975408402441),(19,139654486720564),(20,139103656788064),(21,69826371108911),(22,1035946126091026622),(23,8117540273316546453637),(24,125908443381812),(25,7933054824773782511656),(26,2064436),(27,69826102698049),(28,2821365532222111227716827901162580808235917353),(29,626467483794062340174311063709),(30,262474421894980843974458245124),(32,139649050722388),(33,140203169316904),(35,2089175),(36,69825498628161),(38,1108003720128962600),(39,532378297340418229921770971189),(40,122407133819733020048932868),(41,118757793079429),(43,7674638256168252833927),(46,14362001472),(47,852705409618133829602459596423327184215106728740929166043028843307049),(48,15369674953),(49,7969925795479465107591),(53,468425493705203782),(54,628937015646912955181771686035),(55,87970863521927),(56,792723704102576168),(57,14610109570293113913372),(58,954832946501156929),(60,110513871708200),(61,138548264181897),(62,9799016488),(64,968383879504011304),(66,64382863906313925882445969),(67,13490004008),(68,7379346223155702169641),(69,8560081975006121230376),(70,1013427578130890780),(71,968365187873357875),(72,9371900838335818244189),(75,8560320671282050932776),(76,118760746262673),(77,8412237773999182356521),(78,414377898989232157),(79,139102448779348),(80,292758717542432797),(81,15101067328),(83,3837359664329499680776),(84,572015433302425665),(85,876630),(86,1843264),(87,15053115179580162408514),(88,1144053407936053374),(89,572013783363952705),(90,12953575596),(91,1135023664799686749),(92,3837377684775725768740),(93,35667148993257142550298631),(94,8560320671284533985320),(95,8052379083746471807875246555832326),(96,1144000627015204990),(97,118761551298707),(98,4280113054991763611693),(99,572010484761903169),(100,15504023604),(101,118206023606337),(102,53332488675393),(103,896314743211597958),(104,287234129043011769866463117318),(105,945858736622305427),(108,6378258780376274103783398777757384804017788303307751060504597),(111,110621398517237324282839118),(114,328789163828887559),(115,3099179116718851145732),(117,10000425012),(119,1013428677709635731),(120,117107988783156),(122,10537312308),(124,10000310324),(125,117107988775046),(126,14295408692),(127,66498779238544706290983045),(128,959364588843016244),(129,117107988668468),(130,58034195297668631068426268),(131,554003234286264358),(132,139103523487844),(133,105563586043937),(134,31435797966661147733434409),(137,8486470657788246827048),(143,968384434159198353),(144,454910296507867143),(145,532378297340287618934702088245),(146,16979329088),(147,9408969986661927780404),(148,15503908904),(149,569519521424225362647801192489),(150,9664200720),(151,58337054090517623159799948),(153,782397449892238182713804496924),(154,262470492295739760873408970758),(155,117111478550676),(156,135252816330804),(157,14295834757),(158,14295531572),(159,125906698272808),(161,5111711971772292256281481385705525),(163,1044931881580167208),(164,436896997912944672),(167,139652271947863),(169,139098690420764),(171,294039692322463433646375140678487245906052),(172,36875705900513246224834593),(175,495452590436827177),(176,238715522013962260),(177,74354435558486954620657696),(178,7674624745370176069774),(179,8596957448203126874152),(180,2353017036080278290282095441199145),(183,123155772473377),(184,9798992004),(190,118210990178439),(192,12953460776),(193,3837314620635906121735),(197,14227767360),(202,414377898989232148),(203,16979574880),(204,81922609545268),(205,127008962699471),(208,436899197473005597),(212,262471399174598936929398964252),(213,436884902009708561),(214,125905154768936),(215,712789),(216,95118829191208),(217,6087893975317026086985),(219,90718635196456),(220,7933000780483373375529),(221,125905155432488),(222,11007057972),(224,774709854475821097),(225,1026915284114505769),(226,1026915284114505781),(232,11745419304),(233,16913187028),(234,14429765684),(235,11208286248),(236,15503515688),(237,17114652712),(240,8523170473009478852740),(241,9076834030386760695849),(244,1144053402029162524),(245,127008694264015),(253,1144038014773264510),(255,792724804889280552),(256,1044931881714614312),(257,135800760025172),(258,1044926384022028328),(259,15436791910),(260,15638011944),(262,1108012517094449353),(263,1139537714687353033),(266,1581108),(267,1769972931565568044),(268,876631),(270,17614238570642527759756376763237924892),(272,31435465893736024822325253),(273,1035953271506542656),(274,12483674284),(277,139103255052384),(280,122106193731489567057715232),(281,127006546477231),(282,9298113862039033856032),(283,609136020865042665327647940745),(284,7969943785685497561233),(286,1139528367697559616),(287,1044962122311327879),(289,12013609000),(290,5152306513026551402355797151621161),(291,135252816322612),(292,56823350899569048402034740),(295,157908632347869603129126486432674708979732),(301,65289927318523852845285508),(302,5756032722676344234012),(303,106115557081245),(304,69823768085962437826478144),(305,986407079945412756),(307,17114169384),(308,157908631861059581364281974464574323326982),(309,56631627399206),(310,8523364146483743998084),(311,574474001996506921287833665669),(312,16040190086),(319,12819341489),(321,1035937878343753792),(322,139100905914420),(323,1108009218089877719),(324,97318524297256),(325,11879702568),(326,4295393308),(327,10884056434532395089986),(328,118206560108584),(329,123708548292648),(332,10537279621),(333,11879456808),(338,125904013918248),(339,1466420),(340,88859885128365020432375848),(341,15638241320),(345,1013428673146036276),(346,382843356084346909),(347,128108474212392),(348,981902929958609095),(350,32988905898004),(354,15638257704),(355,972895726811005060),(357,103366039601204),(358,97867541938228),(360,103365100077108),(362,1556646),(366,16510337076),(368,9335115471767049961629),(369,869291496784101533),(371,7121240405116168085512),(373,12617809972),(374,12751806599),(375,14429765779),(377,17114341428),(381,76776087812551869449257115),(382,127008492937417),(385,14905446628856040898589),(386,968365188544774184),(389,963886881375584320),(392,4685941425714831745097),(394,9335034403677772824780),(396,972895730300674088),(397,972891882211819560),(398,15101247700),(399,1144040764491153513),(400,97868145918004),(401,135252883685548),(402,123709353894045),(404,76775866352538295910121670),(406,8052408797934819377209528872771625),(407,1139520662726672456),(409,1135012671898640437),(410,972895727750717572),(413,118761685786781),(415,118207835955252),(417,1035946675981058238),(418,118207835963539),(419,12751790120),(420,1008916274741043296),(421,118757994405928),(428,1013431426018943123),(431,572010483352510493),(434,1044962122311213191),(437,15034138720),(441,118757994422324),(443,118761551077416),(444,19275956037725488262696616445012508678),(445,609136020532996765652469678228),(446,972895731307782279),(447,1031443075682607240),(448,8560329672983143260247),(449,8486475169636828897427),(450,112710479159430),(451,103363018915880),(456,16510214196),(459,13423353928),(460,9076816019291618295955),(462,11953940565911115702276),(466,15033172055),(469,138553901777001),(471,138553901883497),(472,1026932878649892996),(473,32040297616812779986280454),(476,15369019444),(480,16979828788),(482,1035937875927834652),(483,139103724937380),(484,51133398310982),(485,12027736550504854511622),(491,1108013062823149608),(492,1108013065171951656),(495,1139537714687320260),(496,3579051189256885346324),(497,13422362688),(499,50583239565331),(501,1035946126091026566),(502,68010194893611054184792209),(503,8117490733720443977873),(504,540387674626535049003241433035461971984388),(514,515044718053547153251739172996),(515,125907840344228),(527,119989687954832939647385604),(529,15053020595190753755202),(538,127008023060627),(541,1107994921686679684),(545,14905446628856040955950),(548,122608030015634),(558,139653010940109),(584,35738154770449),(590,29140346839060),(606,35738288988177),(611,50583239688212),(613,3837386678229943779335),(614,1040450275608535175),(629,122060287959238),(632,123709488226505),(633,436884902143926289),(643,3837359656632179826705),(664,14899929301),(715,436895897461628957),(717,15436906723),(770,15503728812),(775,17614238560735380151424584671998345233),(777,127558852821167),(794,1022438075987951764),(795,32039670540121858879045636),(810,69825297104947),(819,571992889958408224),(839,572024229798355023),(851,3800484189480675614761),(859,1144052860663316666),(866,69826371108926),(867,1008892638194090080),(871,414377898519330836),(872,15100772380),(887,1823994134176776196),(888,1842008532686258180),(916,3837251565841264443409),(917,1783483730447679532),(919,1842030525603495980),(921,3350833),(930,3350845),(934,3252549),(943,14942340130748496445506),(945,14610298737421724516418),(946,8032148671856153285989410246230045),(947,8264843976389180268597),(963,1026900988382969956),(977,436891499951816733),(988,140203236565190),(991,127008023134409),(1009,382843355748802580),(1011,1008886589873487968),(1013,3984965149811403989012),(1015,126459138875433),(1019,123314344747336099095494722),(1064,3837377668281373466665),(1065,32988906012692),(1066,1134992872366907445),(1068,125357748199465),(1072,19275956037725488262696618095085256710),(1079,292763116058705949),(1122,292763115857453076),(1130,1071984270166614182),(1136,130306355789908),(1142,119303454769224),(1157,999917878962102407),(1166,262470492037476332793191841836),(1169,968384434159108228),(1186,806208108530794516),(1189,88521222914112),(1191,572022030372397118),(1200,972888031169249425),(1203,972888031169323141),(1206,69823350833184),(1209,2150190453584585897409895756611588),(1216,53332622811168),(1217,3837377660034230853670),(1220,53332622876701),(1238,382843355278901268),(1242,887272903971323924),(1245,436900846605959197),(1248,62870636653085369849487502),(1251,1126035161941188755),(1255,53332622778385),(1257,1139529467276443805),(1266,118761685328007),(1270,13825794191),(1271,314470321470415540720478142508),(1272,139650863194285),(1273,157908300264026684373581145366796356141092),(1279,135253286338695),(1286,118758464290951),(1294,126457259827241),(1307,1144019871287713966),(1321,972895731106521223),(1327,463922444504809545),(1331,69823350931488),(1334,69823350874141),(1339,9371972920119111884869),(1349,454896551270432809),(1350,54432000286740),(1356,53332421550112),(1361,572010485097603104),(1367,69826908004411),(1369,53331616145440),(1373,4353900032388126875727),(1375,752705931634138946563052240912),(1376,4021795574921199894572),(1401,69825297129531),(1402,1032256),(1403,16913014910),(1404,97867675975782),(1405,69823350833169),(1411,108312969494662),(1430,1144037465621504206),(1431,139654888955999),(1435,8560262138234951311495),(1443,436900846606229533),(1470,53332153073729),(1473,1108004270019092678),(1476,1135017066924613713),(1488,382841706011574301),(1499,1108004270019068111),(1503,292768063391268881),(1504,1013428677844263047),(1506,3726535066004918345748),(1507,572022030170824763),(1512,70125667499474967975755911),(1522,69825498677277),(1526,1108007568822436055),(1532,436884902144081949),(1534,122060287959187),(1543,8191327264454791561351),(1548,118760745992327),(1552,968384431541878929),(1557,120960574890117),(1589,572010485164728400),(1592,860257355735769179),(1617,3726625148993387438100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18941dd865702bd 0x185c02f41458d1e 0x27bc015891c80bf 0x211c4a283228057) (w 0x8c008812d00be 0x72c0f940238fee 0xfcc0fb405f80ca 0x17c002849d135a)) (q (w 0xac113819f0046 0x1a9c2b28aaf139e 0x1c3fb85290a46 0x1a7c34484d90156) (w 0xcc02781450246 0x67c02f40238cfe 0x2fe3b1802b017e 0x129c3518159129d))) (q (q (w 0x16142c4847f017e 0x5140118565155e 0x13640558033000e 0xb0a011c04f0d12) (w 0x2afa05fc2c10266 0x141c0f981f5033e 0x1403283f700aa 0x196c35280bf097e)) (q (w 0x1ccc3ca856501be 0x2ac3fb875f0e8a 0x14a4291813109b2 0xec36d884080ab) (w 0x5c40748154817f 0x8fc19382990126 0x22ec2cc85eb0c0a 0x214206fc0bf108e)))) (q (q (q (w 0xe3c65180d9018a 0x5dc09640c58a46 0x5b4062801101be 0x1542b0847b0b16) (w 0xcc003867f0a42 0x13c34484d90156 0x13a02ac0230246 0x9c4324404f8aca)) (q (w 0x181411f861b02ca 0x22ec14e85990bd6 0x4b400880bf108e 0x162423c848102da) (w 0x154086804f0b0a 0x4601981230046 0x8e02380371101 0x1364055801107c6))) (q (q (w 0x14ac06381528023 0x1c0238091016e 0x2bd2027c01109b2 0x32c02ac7dd0b2e) (w 0x1f1205bc0470022 0x1f6a05fc6db17ca 0x13c05b80bf17ca 0x46023801100aa)) (q (w 0x3082027c6710d75 0x58448e4055830a 0x22e0dd808a816f 0x2fe2478499002d) (w 0x5a062c18f0695 0x31e27c84f1050e 0x1f206cc3d304dd 0xadc05e40df81da))))) (q (q (q (q (w 0x101c03f8244817b 0x832086c5f706fe 0x13f43df83290ce6 0x1f2091c3d30d36) (w 0x4b608e811901d2 0x4c61bd84b70471 0x13f424583cd0635 0x52e27d8bc08267)) (q (w 0x8ca0a9c11f09dd 0x97c31881df11aa 0x24c05a837482b3 0x90c1eb415d853a) (w 0x1a7416281d905b6 0x3b607680fa82bf 0x3b2045c2ab0115 0x29207dc11b07b2))) (q (q (w 0x8ec04989c100ae 0x15e0aa81430666 0x1404077823909a1 0x18445940a581ee) (w 0x50e10e858881df 0x21fa0b0c04502e1 0x4444840ef81de 0x1f6c00687ce82cb)) (q (w 0x69e36d883a82d7 0xb5a0adc15b05e1 0x72c2e341b583a2 0x53c0fd41bb8786) (w 0xcc44b414f89b2 0x4444f41bf9146 0x73600088911156 0x73e46380471139)))) (q (q (q (w 0x223a04dc67f0135 0x11c41d41df8022 0x11c45541e59092 0x25402b41ed9126) (w 0x214a04ac01700af 0x17120f7c3010542 0xa445d41f5883e 0x7e636d81ce8053)) (q (w 0x21c20fdc2190155 0x22620fec873035e 0x4058420b8432 0x7e60fc81e48163) (w 0x1afa108c32f10e5 0x41e31381c9020e 0x72643980471101 0x84e3ee80470f9d))) (q (q (w 0x210210cc0011121 0x8762f085e504c2 0x8a61b586d91139 0x712014c0290252) (w 0xa2c08a81ff01e6 0xab4157835300fa 0x4a616a82db13e2 0x37e08c80df0239)) (q (w 0x61c0c6855f04b9 0xf240a4828e8233 0x3340bc82a91302 0xefc0fd80070abe) (w 0x714369836a838b 0x81c42388c710fe 0x716006815f0756 0x3ea0fdc0ed0235)))))) (q (q (q (q (q (w 0x1a6410480870a06 0x3ee00681c5118e 0x3ee07d800d15ed 0x3ec44f86cd1139) (w 0x21c03c81fa81f7 0x2cc07d41c58a06 0x1b820fdc15f040e 0x3407d86bd0b02)) (q (w 0x8be53687da845b 0x21fc116836b0526 0x3407d884703f6 0xc440e2887e83f7) (w 0xebc0fd801d06d6 0x3ec0af800d040e 0x71644c8036803b 0x74114801d01f6))) (q (q (w 0x224200ec01d00ba 0x57c00e8043035e 0x7ee2ef831081f7 0x8f4105803701f5) (w 0x21c2116c01d03a6 0x57c10380fb0166 0x740e9823d035e 0xa4c536808c8167)) (q (w 0x8f4116822b0166 0x23607d801d03a6 0x2341aa81af0315 0x71444f408d803a) (w 0x57c00e8043011a 0x23402e808d0452 0x10e0038104803b 0x10c1af89bb1071)))) (q (q (q (w 0x13426c80ab0aca 0x21c08e816d0d3e 0xc6202ec01d09fa 0x3a407982c71246) (w 0x23627e80870236 0x23402e86d10fa1 0x49442340b3803a 0x23402e80b314da)) (q (w 0x16a4038405d803a 0xd4c1d881930512 0xab422e84cf01ee 0x27fc596811b07ae) (w 0xddc5db811303ae 0xfac01685311706 0xcc27b84af01be 0x1a7c023815f0b02))) (q (q (w 0x27c40b3402d803a 0x75c1a381ff07ae 0x3cc363827300e3 0x252c0c4811b12da) (w 0x11c096816d0226 0xb400e869f02be 0xaac09440b380ba 0x45436381d707ae)) (q (w 0x37e00e869f008e 0x1a7c023801300e1 0x7441a94013803a 0x12dc17780d305b2) (w 0x2282038c69f055e 0x22e04581ff0366 0xf204bc2ab012d 0x165405c826b0576))))) (q (q (q (q (w 0x22c0e380971142 0x4c03887e70042 0x43c4b6836304e6 0xa405580df02da) (w 0x13dc44284d911da 0xb427d883d0682 0x7402380b300ba 0x1f408880708027)) (q (w 0x2cc009801d008e 0x863b3883c8027 0x5d41b186d910a9 0x3141a08a6d0f4a) (w 0x57c11b807c807b 0x28a038c01d0d3e 0xb40098021007a 0x4c01084fb00ba))) (q (q (w 0x4e02e802d003a 0x47408d816d02c5 0xf600e869f0cfe 0x13ec02ec1890259) (w 0x1364046802d03da 0x13dc01e408b803a 0xabc5d0807d1122 0xc2400e8047053e)) (q (w 0x1ef427d80c4807b 0xd8c5fc817b03da 0xc2401e82d9066e 0x4c0f2808b0426) (w 0x7434f804709b2 0x23b402e88748027 0x23401680290bbe 0xf6009801d09b2)))) (q (q (q (w 0x27b404b80bd0809 0xdfc099829b093e 0x10c0c9835f0446 0xf426c80ab02be) (w 0xb404383d7023a 0x4c2eb801d0d3e 0x2ff2021c03d0042 0xe8401f87870b1e)) (q (w 0x126c08e811b082e 0x175c04380c707b2 0x160401485d90d3e 0xf12014c01d09b2) (w 0x10c014828314da 0xfe01e801302be 0x13f40df802d0691 0x13640af84fb09ee))) (q (q (w 0xf82016c013003a 0x46c44888ab01aa 0x21c02680290612 0xfc0f280810426) (w 0x1364009803d005a 0x4e00e869f008e 0xca4067836f05b1 0x6041048133028e)) (q (w 0x21c08d811d0d3e 0xdbc08e402980f2 0x57c02380290686 0xc12016c013003a) (w 0xb44f2807d0706 0x740af80470052 0x21c03840298026 0xa40098191023a))))))) (q (q (q (q (q (q (w 0x4e36d80128053 0x22a2016c59b0cf1 0x13ec27e80330026 0x4e00e802909ee) (w 0x147461583451245 0x3b4298857f165a 0x2edc5c1804714a6 0x3dc131401d895e)) (q (w 0x7634f801c8053 0x1f1406a8981016d 0x142401484d10216 0x1c2bf8b2d155e) (w 0x5142a986890026 0x2ac0238841020e 0x2edc009868909b2 0x14c42a9869f095e))) (q (q (w 0x76065801d106e 0x3b4014cb2d09a1 0x2edc00e84cd0067 0x1a7c02384af0a62) (w 0x23c00282c2803b 0x67c0f881c70396 0x48c420802b04fa 0x16244c0847d0fee)) (q (w 0x1c0bb8aa30b16 0x159426c80ab008e 0x4c33f8689155e 0xb1c4da8062800b) (w 0x35407483290946 0x15408f815300a6 0x26243e280050f56 0x19fc34f80470aca)))) (q (q (q (w 0x1600e80cb1072 0x4600880a91071 0x2ac003801d000a 0x116400d400589b2) (w 0x61419a401d81a2 0x8425e87b500a6 0x1441e80130682 0x4c13a800e800b)) (q (w 0xf1c55d88a2801f 0x73a010c3bd07f2 0xae26c84af13a6 0x1c2c589810c1d) (w 0x10dc15c403d82f2 0x158c2758bed0ebe 0x110c54c803d0aa6 0xda419e8339060e))) (q (q (w 0x1543de828106ce 0x1c01581651122 0x5e4055869f0026 0xae02388ab09b2) (w 0x12bc2988bb70051 0x272014c0470d3e 0xc2401488910122 0x22ac26c802b0426)) (q (w 0x11ac0ab4029808e 0x1dc485832908ba 0x3a407981651246 0x22ac34f80c101ee) (w 0x9a2015c029008e 0x1c33f80ed008a 0x35426c80ab0026 0x2440ca403d8612))))) (q (q (q (q (w 0x84c184803d1122 0x5e401480d50056 0x79402388ab09b2 0x42002c4d9000a) (w 0x13f40e680ab000e 0x4600284d909ee 0x2a340d181e703e9 0xe429086cf07ce)) (q (w 0x22a401d86171146 0x299c4b6872b05fe 0x1a2405580070cce 0xd0425e87b5030a) (w 0x23140f784d9039a 0x4c4428ca31142 0x61430b80388053 0x20f41a084bd0f6a))) (q (q (w 0x221465188a11152 0x964072402b8026 0x116431b86c1123a 0x5c1c58659094e) (w 0x14ec26384c30442 0x22a401585210a9a 0x1c33f82ff06ba 0x7bc1a088850d12)) (q (w 0xae009883d118a 0x1cbc32a838b015d 0xac00782c10fc6 0x19fc0f788c50052) (w 0x23b400980ab000e 0x4441e8341110a 0x1427b84fd039a 0xec450402989b2)))) (q (q (q (w 0x17c0f988a30242 0x1bbc15d88a900ca 0x2ac003823114ce 0xd0425e87b5030a) (w 0x36c00984d9039a 0x1302015c88501c6 0x19641e5813500d6 0x1b042b9856b015e)) (q (w 0x1bc412c875d0d8a 0x7dc4b980650766 0xc041ae82bb03e2 0x2ac003867f060e) (w 0x36c1a080130d12 0x194265403981c6 0x1a940ad8af2807b 0x121a01fc3410542))) (q (q (w 0xf41fc86250716 0x1db403283c30376 0xfc395821707e2 0x22a4450803b1146) (w 0x3c1b0827b02d2 0xa4071802b0072 0xd0425e87b5030a 0x1a2405580070cfe)) (q (w 0x20f400984fd039a 0x4444284d911da 0x82014c00509ee 0x149c450891d00ca) (w 0x22a41c58379033a 0x197c15088c5178a 0xad400782bd032a 0x19fc1848ba101c2)))))) (q (q (q (q (q (w 0x860098689000e 0xb6435781dd06a5 0xae02786bb05b6 0x328c45088a90c2e) (w 0x14ec00e40398026 0xe402285210a9a 0x1f4406a86c71152 0x7641e867f0042)) (q (w 0x1c33f800f10c1 0x72007c013118a 0x1b1c022800f05fe 0x843e8802901aa) (w 0x4441e88ed110a 0x1427b84fd039a 0x11c26c869f0156 0xfb41f78016800b))) (q (q (w 0xb82007c18909f6 0x6c10d821f08aa 0x640a58c0f0892 0x5540a8800f0112) (w 0xb2008c545005e 0x6600986b7021a 0xabc25b80d30db2 0x1dc4b382c7086a)) (q (w 0x45c1438047018e 0x1434f818909f6 0x3c0f583588037 0x12f43dd813100f6) (w 0x1a7c14380130682 0xbfc0c484fb022e 0xa1c00982ff0022 0x62427d81170d3e)))) (q (q (q (w 0x7ac1ac8094801f 0x1eec05f813100f6 0x45c34f82870922 0x6c007818909f6) (w 0x1436c8013000a 0x16040cb81ce801f 0x3c00284d90023 0x62427d8334801f)) (q (w 0x8bc00780f3000a 0x136400880050db2 0x10d400c400f800a 0xabc25b80d3018e) (w 0x11c00981710112 0x13ec08b869f050e 0x1b6400788468023 0x10d40f14005800a))) (q (q (w 0x1a7c009807f02e2 0x1dc02c81b8801f 0x2a200cc01300b6 0x6e45188bd116e) (w 0x105423583290d36 0x11c00383d509d6 0x6400985e10bae 0xf740cd8328803b)) (q (w 0x7450e88590d36 0x6a00ec0470026 0x5c421a801b800e 0x4c2f0804700fe) (w 0x1fc21a81708043 0xa406c826c8053 0x4c2f0801a8053 0x105423583288037))))) (q (q (q (q (w 0x8400d83d305fa 0x6e2eb8047003a 0x662eb801917a1 0x64014810d0fdd) (w 0x4c2eb8047018e 0x6634f801b0d3e 0x150c1c280570021 0x29b43e58189002a)) (q (w 0xa1c36c8017092e 0x2ac34f802310ea 0x66c26c85e90392 0x175c42c8599047e) (w 0x140098019143a 0x23b405481c88023 0x1c055801109fa 0x4c00285e909b2))) (q (q (w 0x210402381228023 0x17a441b821d0bc2 0x160088013000a 0x464548b2f0469) (w 0xdf409d800f04b5 0x3e00284fd095e 0xcec0b786db0021 0x3c00284fd0132)) (q (w 0x1b7c002400f808e 0x2edc019400f801e 0x13dc257853106fa 0x1b6c0ef40118d3e) (w 0x1402385810022 0x1b6c0024011801e 0x1436f80111152 0x442f483968023)))) (q (q (q (w 0x160098005001e 0xa8c1c980bb01cd 0x2a2c42882bd0cc2 0x8a2007c013034a) (w 0x7141b54011800a 0x227402481a6802b 0x227a00cc00506d6 0x1444e80190d9a)) (q (w 0x1401b836a8033 0x7603081088037 0x6600c85810021 0x861b581c50161) (w 0x22fc011c037118d 0x64006800506d6 0xedc3dc82068053 0x6a425583c914be))) (q (q (w 0x2df42af847f08f6 0x2c0028007019a 0x167407780290032 0xdac00c800d117e) (w 0x1d340124029800a 0x954025872b0766 0x260c0fb83070602 0xa040d584f30e52)) (q (w 0x6433f88bf0016 0x2582012c013034a 0xb60c280f70a06 0x8e002802306d5) (w 0x18cc10381e10ba9 0x5c52f83b70c6a 0x12ac1e483b10126 0x3fc0aa81510a12)))))))) (q (q (q (q (q (q (w 0x5e455985210286 0x21400380cd0abe 0x8c34c818501ee 0xb443f800f05fe) (w 0x22cc01287bb0016 0x140b5836b0052 0x64006868d117e 0x1b4c57d814e802f)) (q (w 0x1eec00982810032 0x15040528019001a 0x5e002816b002e 0xb4c09784b305f5) (w 0x5741ba82e3029a 0x184c4e787bb053a 0x17ac2cc838102b2 0x15740fd82070d3a))) (q (q (w 0x3bc08c8af50daa 0x5c0068005108e 0xdac2ce80f70032 0x61c09b4023800a) (w 0x3407b884710fe 0x31c41ba40258032 0xb9c17f8c6b0352 0x3c57a838d014e)) (q (w 0x2e2408c850700d2 0x1c42387bb1166 0x64346809b0016 0x3401283e90026) (w 0x211a014c019002e 0xb600b8019001a 0x2d4196822700e5 0x7ec17f8bc706ea)))) (q (q (q (w 0x2bd414e800f0aba 0x4c346800b1166 0x940c28019001a 0xdac0168029002e) (w 0x5c2007c023000a 0x30c08e8c1900fe 0x3c0b540238a06 0xc94423400f800a)) (q (w 0x640068017001e 0x3c002816a801f 0x197c15089f2801f 0x6940018a8b0832) (w 0x5fc43780ef04ea 0x2c00381a10612 0x34009867f0d1a 0x1faa00bc019001e))) (q (q (w 0xc18681411582 0x162c4c0852508fa 0x6343dd855f0b12 0x3bc43f802302da) (w 0x1a340058007108e 0x3c00680130cfe 0x141b580170032 0x2a2c1ce81828007)) (q (w 0x37406b82a10de2 0x1d8c127891d0e9a 0x2840a482750846 0x5fc45f886f0f46) (w 0x2c00381a10612 0x3c00680130cfe 0xc00c800506d6 0xdac2af8018802f))))) (q (q (q (q (w 0xcb43b24023800a 0x4c346800702e6 0x8c57a81fb0032 0xc00c836b001e) (w 0xe002820b002e 0x3c3698a6d029d 0xc05680190006 0x400d88908007)) (q (w 0x6400580031116 0xc2c0809e801f 0xc44780190016 0x62c00780190016) (w 0xe00c800b0006 0x17a4002801d0421 0x12ec00980030bca 0xc2f285e901de))) (q (q (w 0x17a40fe400f8026 0x1400780130006 0x1b6c010823c802f 0x66002800f0b02) (w 0xabc35683990d75 0x70458383150482 0xf7c1e3820d074e 0x83c2f281af11c2)) (q (w 0xd9434e800f03a6 0x1410380170b32 0xc2eb80130bc2 0x5c00c8010802f) (w 0x46007800503a6 0x3c008810903a5 0x4c00280030bca 0x11c34f80268007)))) (q (q (q (w 0xc2002c00301fa 0xc0028035001a 0x3e0018034800b 0x852008c0030061) (w 0x9fc17640138006 0x5e0eb8201040a 0x3e4075816101a1 0xb3200cc00301aa)) (q (w 0xc165401b8006 0x8600182d0803b 0x3c2011c00301d5 0xc07c40258006) (w 0xa60018102804f 0xbaa016c003054d 0xc190402f8006 0xce00182848063))) (q (q (w 0x49a01ac0030491 0xc08040378006 0xee001833e8073 0xee201ec00306e5) (w 0xc0f4403f8006 0x11e00183c08087 0xbca024c0030519 0xc09c404b8006)) (q (w 0x13e00180fc809b 0x752029c0030191 0xc09e40558006 0x26001800880af) (w 0x3d202cc0030331 0xc159405b8006 0x17e00181ac80bb 0x7a030c003036d)))))) (q (q (q (q (q (w 0xc0d8401f8006 0x196001839080c7 0x4fa034c0030379 0xc152406b8006) (w 0x1ce001838680e3 0xa4203bc003048d 0xc16e40798006 0x1ee002818a8007)) (q (w 0x5a03ec001113d 0x1ac02f80590556 0x1a40b8405980e2 0x1e4034c05f007e) (w 0x175c00b806880e3 0x44035805f0016 0x221200bc05900e2 0x213c26c80ab0152))) (q (q (w 0x1b6400286cd1122 0x105202cc005111e 0x17dc041849f0876 0x1ed401f807711da) (w 0xb41a080a9097a 0x1364055869f06aa 0x17e1f48007002e 0x10ec0be8b370325)) (q (w 0x11c03b84fd02e2 0x17dc34f802d007e 0x1484033805080d3 0xc0c022802b03e6) (w 0x5c406a819d038e 0x7401780550fa2 0xfc02380770c2e 0x2a4533887505fe)))) (q (q (q (w 0x2ac34f8355005a 0x16435e866709b2 0x17c0038017003e 0x7600780170bc2) (w 0x1c00e80a91145 0x7602984d90156 0x7242c6847b0031 0x10c034852b009a)) (q (w 0x2ac34f801f06aa 0x433e84d903da 0x740e78059000a 0x1b64007401989b2) (w 0x2a410c40198032 0x1c00281af1116 0x1e00c836b0022 0x1c00c80050639))) (q (q (w 0x26ea00cc07b000f 0x159402d80490216 0x1c009883d009a 0x1c05640198032) (w 0x46008869f0032 0x4c42085e10615 0x5c029800509b2 0x1c0fc4005800e)) (q (w 0x160028011000a 0x1e01480610035 0x1c0b880250099 0x4634f802d00f2) (w 0x8417b80630449 0x1cc0b880230076 0xbf40958054802f 0x6634f806509fa))))) (q (q (q (q (w 0x9c01789f10385 0xc032804d0066 0x3a00dc0050d3e 0xc03c80170066) (w 0x5c200ec69f00ca 0xa64004806f00da 0x194001805b030a 0x6c00740098d3e)) (q (w 0x20ea00dc6bd003a 0x56009801b002a 0x3600a800d001d 0x6bc00680751071) (w 0x52006c013002a 0x3636c800d074a 0x3a00aca0d02e1 0x28dc00b400d801a))) (q (q (w 0x1e434f800300ca 0x99c44f40178026 0xb4008804f0062 0x5c03e4011801a) (w 0x341aa80110002 0x5c401b89c68023 0x15c101804c802f 0x6e00684bb009e)) (q (w 0x864000831f0015 0x16dc1aa80110036 0x6d2008c00d000a 0x7634c802d06a2) (w 0x5e34c80ed002d 0xe400b81d705b5 0x7434c802d000e 0x22f400d8000800f)))) (q (q (q (w 0x76457c4017801a 0x44006802d002e 0x4c424401186aa 0x1a008c00d0022) (w 0x8640ed859b0096 0x1e00680050022 0x4400384bb0001 0x340208056800f)) (q (w 0x44366800e8023 0x12ec008c00d0432 0x2d1c02188c6802f 0x4400680190aa6) (w 0xcc01a4019800e 0x1940048091001e 0x29dc28387bd0d3e 0x21240f680191102))) (q (q (w 0x22d42f2800b00fa 0x1c00680170022 0xf400a4009800a 0x2efc3de818f00ba) (w 0x1a7c0018055066e 0x1f442484fb003e 0x2445a85e50016 0x4400b8007001a)) (q (w 0x4c00b8001000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h60 h62 h64 h75 h76 h81 h91 h92 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4020,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u92 92),Z1847,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z184 76),Z4113,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1199,Z2029,(R u57 Z2954 57)⟩,⟨Z504,Z1501,(R u76 Z2262 76),Z3388⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2435,Z3773⟩⟩,⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R u85 Z1068 85),(R u37 Z1885 37),Z2797⟩,⟨⟨(R Z323 u5 5),Z4133,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1242 57),(R u120 Z2057 120),Z3105⟩,⟨(R u15 Z619 15),Z1537,Z2329,Z3501⟩,⟨Z896,Z1750,(R Z2562 u178 178),Z3871⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z402,(R Z4159 u62 62),Z402,Z402⟩,(R (R Z1311 u28 28) u154 154),(R (R Z2138 u44 44) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨Z690,(R u15 Z1563 15),Z2368,Z3602⟩,⟨(R Z930 u81 81),Z1774,(R Z2615 u179 179),Z3943⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4090,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1156 85),(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨Z478,(R u21 Z1449 21),(R (R Z2193 u44 44) u171 171),(R u128 (R Z3313 u124 124) 128)⟩,⟨(R u15 Z735 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2390,Z3663⟩,⟨(R u91 Z982 91),Z1813,(R u60 Z2656 60),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4024,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1041 u92 92),Z1854,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z190,Z4117,Z190,Z190⟩,Z1214,Z2042,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u15 Z530 15),Z1512,Z2276,Z3420⟩,⟨(R u76 Z816 76),Z1712,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R Z2829 u56 56)⟩,⟨⟨Z354,(R Z4139 u62 62),Z354,Z354⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R Z3129 u62 62)⟩,⟨(R Z643 u5 5),Z1542,Z2340,Z3519⟩,⟨Z901,Z1755,Z2583,Z3901⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4078,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u101 Z1932 101),(R u120 Z2908 120)⟩,⟨(R u1 Z408 1),(R (R Z1336 u92 92) u122 122),Z2152,(R u128 Z3247 128)⟩,⟨Z713,(R u91 Z1580 91),Z2373,Z3613⟩,⟨Z943,Z1788,Z2639,Z3948⟩⟩,⟨⟨⟨Z160,(R Z4099 u62 62),Z160,Z160⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R u121 Z2937 121)⟩,⟨(R u76 Z486 76),(R u21 Z1458 21),Z2217,Z3321⟩,⟨(R (R u15 Z746 15) u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2395 15),Z3670⟩,⟨Z992,Z1818,(R u60 Z2667 60),Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1050 21),Z1867,Z2753⟩,⟨⟨Z286,Z4123,Z286,Z286⟩,Z1220,Z2048,(R u57 Z3011 57)⟩,⟨(R u76 Z606 76),(R Z1523 u62 62),(R u37 Z2296 37),Z3447⟩,⟨(R u76 Z822 76),Z1727,(R u128 Z2477 128),Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4049,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1082 21),(R u101 Z1898 101),(R u120 Z2839 120)⟩,⟨⟨Z370,Z4143,Z370,Z370⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨Z671,Z1546,(R Z2353 u62 62),Z3547⟩,⟨Z920,Z1761,(R Z2591 u122 122),Z3906⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4082,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1132 21),(R u101 Z1937 101),(R u57 Z2919 57)⟩,⟨(R u65 Z441 65),(R (R Z1340 u92 92) u122 122),(R Z2166 u122 122),(R u128 Z3294 128)⟩,⟨Z720,(R u91 Z1597 91),Z2379,Z3639⟩,⟨(R u91 Z967 91),Z1798,Z2644,Z3952⟩⟩,⟨⟨⟨Z173,Z4103,Z173,Z173⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨Z495,(R Z1470 u157 157),(R Z2221 u75 75),Z3327⟩,⟨(R u15 Z780 15),Z1646,(R u15 Z2401 15),Z3696⟩,⟨(R (R Z1011 u28 28) u148 148),Z1825,(R u120 Z2679 120),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1873 37),(R u120 Z2791 120)⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,(R u120 Z1226 120),Z2052,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R (R u76 (R Z614 u75 75) 76) u92 92),Z1529,(R u101 Z2311 101),Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),Z1734,(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u37 Z1906 37),Z2858⟩,⟨⟨(R Z377 u136 136),Z4149,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1296,(R u121 Z2109 121),(R u128 Z3200 128)⟩,⟨Z683,(R u15 Z1556 15),Z2362,Z3560⟩,⟨Z924,Z1770,Z2600,Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),Z1958,(R u57 Z2924 57)⟩,⟨Z466,(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2170,(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u15 Z727 15),Z1609,(R u15 Z2386 15),Z3645⟩,⟨(R u91 Z971 91),Z1808,(R u60 Z2649 60),Z3956⟩⟩,⟨⟨⟨Z177,Z4107,Z177,Z177⟩,Z1190,Z2011,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u76 Z499 76),(R u85 Z1488 85),Z2254,Z3357⟩,⟨(R u15 Z787 15),(R u37 (R u1 Z1666 1) 37),Z2414,Z3746⟩,⟨Z1018,(R (R Z1843 u44 44) u164 164),(R u120 Z2686 120),(R Z4013 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4021,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,Z1848,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u76 Z185 76),Z4114,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1205 u56 56),(R Z2032 u56 56),(R u57 Z2955 57)⟩,⟨Z505,Z1503,(R u76 Z2264 76),Z3390⟩,⟨(R Z803 u12 12),(R u101 (R u65 Z1698 65) 101),Z2437,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4134,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u57 Z1245 57),Z2064,(R u57 Z3117 57)⟩,⟨(R u15 Z621 15),Z1538,Z2330,Z3505⟩,⟨Z897,Z1752,(R Z2563 u178 178),Z3872⟩⟩,⟨⟨⟨Z87,Z4073,Z87,Z87⟩,(R u85 Z1108 85),(R u37 Z1912 37),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,(R (R Z1312 u28 28) u154 154),(R (R Z2140 u44 44) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z695 u142 142),(R u15 Z1569 15),Z2370,Z3603⟩,⟨(R Z932 u81 81),Z1775,(R Z2616 u179 179),Z3944⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R (R u57 Z2929 57) u185 185)⟩,⟨Z479,(R u21 Z1452 21),(R (R Z2194 u44 44) u171 171),Z3317⟩,⟨(R u15 Z736 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2391 15),Z3665⟩,⟨(R Z985 u81 81),Z1814,(R u60 Z2661 60),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4025,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1044 21),Z1859,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z247,Z4118,Z247,Z247⟩,(R u120 Z1215 120),(R u120 Z2043 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z536 u12 12) u27 27),Z1514,(R u37 Z2278 37),Z3425⟩,⟨Z817,Z1723,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),(R u101 Z1892 101),(R Z2830 u56 56)⟩,⟨⟨Z359,Z4140,Z359,Z359⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨Z650,Z1543,Z2342,Z3521⟩,⟨Z903,Z1757,Z2586,Z3903⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,(R u101 Z1933 101),(R u57 Z2916 57)⟩,⟨(R u1 Z420 1),(R (R Z1337 u92 92) u122 122),Z2158,Z3263⟩,⟨Z714,(R u91 Z1584 91),Z2374,Z3632⟩,⟨Z946,Z1791,Z2641,Z3949⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4100 u62 62),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R u121 Z2938 121)⟩,⟨(R u76 Z488 76),(R u21 Z1462 21),(R Z2218 u75 75),Z3322⟩,⟨(R (R u15 Z748 15) u143 143),Z1635,(R u15 Z2398 15),Z3689⟩,⟨Z995,Z1819,(R u120 Z2674 120),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1053 21),Z1868,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,(R u120 Z1221 120),(R u120 Z2049 120),(R u57 Z3013 57)⟩,⟨(R u76 Z609 76),(R Z1524 u62 62),(R Z2299 u173 173),Z3449⟩,⟨(R Z827 u79 79),Z1728,Z2483,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4065,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u101 Z1901 101),(R u120 Z2840 120)⟩,⟨⟨Z372,(R Z4146 u62 62),Z372,Z372⟩,Z1288,(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨Z677,Z1548,(R Z2354 u62 62),Z3551⟩,⟨Z921,Z1762,(R Z2592 u122 122),Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4083,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u57 Z2921 57)⟩,⟨(R Z455 u75 75),(R u91 Z1378 91),(R Z2167 u122 122),(R u128 (R u120 Z3298 120) 128)⟩,⟨Z722,(R Z1603 u79 79),Z2382,Z3641⟩,⟨Z968,Z1799,Z2645,Z3953⟩⟩,⟨⟨⟨Z174,Z4104,Z174,Z174⟩,Z1182,(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨(R u76 Z496 76),(R u85 Z1475 85),(R Z2222 u75 75),Z3328⟩,⟨(R u15 Z781 15),(R u128 Z1648 128),(R u15 Z2402 15),Z3742⟩,⟨(R (R Z1013 u28 28) u148 148),Z1831,(R u120 Z2680 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u37 Z1875 37),(R u120 Z2792 120)⟩,⟨⟨(R Z296 u69 69),Z4128,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1227 120),(R u120 Z2054 120),(R u121 Z3039 121)⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z1532,(R u101 Z2313 101),Z3496⟩,⟨(R u21 (R u1 Z849 1) 21),Z1735,(R Z2537 u81 81),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R Z379 u136 136),(R Z4152 u62 62),(R Z379 u136 136),(R Z379 u136 136)⟩,Z1305,Z2117,(R Z3209 u122 122)⟩,⟨Z684,Z1557,Z2365,Z3598⟩,⟨Z925,Z1771,Z2606,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4087,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1144 21),(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨Z469,(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2185,(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u15 Z728 15),Z1614,Z2387,Z3649⟩,⟨Z972,Z1809,Z2650,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4108,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1193,Z2016,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u76 Z500 76),(R u85 Z1490 85),(R u76 Z2256 76),Z3359⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),Z2420,Z3749⟩,⟨Z1027,(R (R Z1844 u44 44) u164 164),Z2689,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4022,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1039 u92 92),Z1852,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z186,Z4115,Z186,Z186⟩,(R Z1206 u56 56),(R Z2034 u56 56),(R u57 Z2956 57)⟩,⟨Z510,Z1506,(R u76 Z2267 76),Z3412⟩,⟨(R u76 Z814 76),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1889 101),Z2823⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4135,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1256 u27 27),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨(R u15 Z622 15),Z1539,Z2333,Z3506⟩,⟨Z898,Z1753,(R Z2565 u178 178),Z3896⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,(R (R Z1314 u28 28) u154 154),(R (R Z2141 u44 44) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z697 u142 142),(R u15 Z1573 15),Z2371,Z3604⟩,⟨(R Z934 u81 81),Z1782,(R Z2618 u179 179),Z3946⟩⟩,⟨⟨⟨Z151,Z4093,Z151,Z151⟩,(R u85 Z1158 85),(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨(R Z480 u12 12),(R u21 Z1455 21),(R (R Z2195 u44 44) u171 171),Z3318⟩,⟨(R u15 Z741 15),(R (R Z1630 u64 64) u160 160),(R u15 Z2392 15),Z3666⟩,⟨Z989,Z1815,(R u60 Z2662 60),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4026,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1045 21),Z1865,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z272 u5 5),Z4119,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1218 120),Z2044,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u76 Z602 76),Z1517,(R u37 Z2284 37),Z3445⟩,⟨(R u76 Z820 76),Z1724,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R u120 Z2837 120)⟩,⟨⟨Z363,Z4141,Z363,Z363⟩,(R u121 (R u91 Z1274 91) 121),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1544,Z2344,Z3524⟩,⟨Z906,Z1758,(R Z2588 u122 122),Z3904⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R u57 Z2917 57)⟩,⟨(R Z429 u137 137),(R (R Z1338 u92 92) u122 122),Z2161,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z718,(R u91 Z1586 91),Z2375,Z3635⟩,⟨(R Z957 u27 27),Z1796,Z2642,Z3950⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4101,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1169 85),(R u101 Z1988 101),(R u121 Z2939 121)⟩,⟨(R u76 Z489 76),(R u21 Z1464 21),(R Z2219 u75 75),Z3323⟩,⟨Z777,(R u128 Z1641 128),Z2399,Z3690⟩,⟨Z1001,Z1822,Z2676,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4032 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1057 21),Z1869,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z288,Z4125,Z288,Z288⟩,(R u120 Z1224 120),Z2050,(R u121 Z3036 121)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R Z1525 u62 62),(R u101 Z2304 101),Z3471⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,(R u57 Z2490 57),Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4066,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),Z2849⟩,⟨⟨(R Z375 u136 136),Z4147,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1293,(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨Z678,Z1550,Z2359,Z3557⟩,⟨Z922,Z1763,(R Z2593 u122 122),Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4084,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),(R u101 Z1941 101),(R u57 Z2922 57)⟩,⟨Z459,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R Z2168 u122 122),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z723,Z1606,Z2383,Z3642⟩,⟨Z969,Z1800,Z2646,Z3954⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4105,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1187,(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨(R u76 Z497 76),(R u85 Z1481 85),Z2251,Z3351⟩,⟨(R u15 Z785 15),(R Z1653 u92 92),Z2409,Z3743⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2683,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u37 Z1876 37),(R u120 Z2793 120)⟩,⟨⟨(R Z298 u69 69),(R Z4131 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1228 120),Z2055,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z1533,(R u101 Z2317 101),Z3498⟩,⟨Z883,Z1737,Z2541,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4070,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),(R u37 Z1908 37),(R u120 Z2889 120)⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,(R (R Z1309 u28 28) u154 154),Z2124,Z3211⟩,⟨Z687,(R u15 Z1561 15),Z2366,Z3599⟩,⟨Z927,Z1772,Z2610,Z3917⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1145 21),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨Z476,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R (R Z2191 u44 44) u171 171),(R u128 Z3306 128)⟩,⟨(R u15 Z729 15),Z1620,Z2388,Z3651⟩,⟨(R u91 Z979 91),Z1811,Z2651,Z3960⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4109,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1194,Z2020,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u76 Z501 76),(R u85 Z1493 85),(R u76 Z2258 76),Z3375⟩,⟨Z792,(R u37 (R u1 Z1677 1) 37),Z2425,Z3756⟩,⟨Z1031,Z1845,(R u120 Z2692 120),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4023,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1040 u92 92),Z1853,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z187 76),Z4116,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1213,(R Z2035 u56 56),Z2999⟩,⟨(R u15 Z525 15),Z1511,(R Z2270 u124 124),Z3415⟩,⟨(R u76 Z815 76),(R u101 (R u65 Z1704 65) 101),(R (R Z2457 u44 44) u176 176),Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1076,(R u101 Z1890 101),Z2824⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,(R u121 (R u91 Z1265 91) 121),(R u57 Z2070 57),(R u57 Z3124 57)⟩,⟨(R u15 Z634 15),Z1540,Z2336,Z3517⟩,⟨Z899,Z1754,(R Z2567 u178 178),Z3898⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4077 u62 62),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1111 85),(R u37 Z1914 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z405,(R Z4167 u62 62),Z405,Z405⟩,Z1331,(R (R Z2143 u44 44) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨Z705,(R Z1575 u27 27),Z2372,Z3609⟩,⟨Z936,Z1785,(R Z2619 u179 179),Z3947⟩⟩,⟨⟨⟨Z157,Z4094,Z157,Z157⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨(R Z481 u12 12),(R u21 Z1456 21),Z2201,Z3319⟩,⟨(R u15 Z743 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2394,Z3668⟩,⟨Z990,Z1817,Z2663,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4027,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1046 21),Z1866,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z284,(R Z4122 u62 62),Z284,Z284⟩,Z1219,Z2046,(R u57 Z3010 57)⟩,⟨(R u76 Z604 76),(R Z1522 u62 62),(R u37 Z2285 37),Z3446⟩,⟨(R u76 Z821 76),Z1726,(R u128 Z2471 128),Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4048 u62 62),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),(R u101 Z1896 101),(R u120 Z2838 120)⟩,⟨⟨Z364,Z4142,Z364,Z364⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1545,Z2347,Z3525⟩,⟨Z908,Z1760,(R Z2589 u122 122),Z3905⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4081,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u57 Z2918 57)⟩,⟨(R u65 Z440 65),(R Z1339 u122 122),(R Z2164 u122 122),(R u128 Z3293 128)⟩,⟨Z719,(R u91 Z1592 91),Z2377,Z3637⟩,⟨(R Z962 u27 27),Z1797,Z2643,Z3951⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4102,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨Z492,(R u21 Z1467 21),(R Z2220 u75 75),Z3325⟩,⟨(R u15 Z779 15),(R u128 Z1642 128),(R u15 Z2400 15),Z3694⟩,⟨(R (R Z1010 u28 28) u148 148),Z1824,Z2677,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4033,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1870,(R u120 Z2790 120)⟩,⟨⟨Z290,Z4126,Z290,Z290⟩,Z1225,(R u120 Z2051 120),(R u121 Z3037 121)⟩,⟨(R u76 (R Z613 u75 75) 76),Z1527,(R u101 Z2310 101),Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,Z2511,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4067,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1102 u150 150),Z1905,Z2851⟩,⟨⟨(R Z376 u136 136),Z4148,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1294,(R u121 Z2106 121),Z3155⟩,⟨Z681,Z1553,Z2361,Z3559⟩,⟨Z923,Z1765,Z2594,Z3910⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4085,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1141 21),Z1957,(R u57 Z2923 57)⟩,⟨Z465,(R (R u91 Z1389 91) u92 92),(R Z2169 u122 122),(R u128 Z3300 128)⟩,⟨(R u15 Z725 15),Z1608,Z2385,Z3644⟩,⟨(R u91 Z970 91),Z1801,Z2647,Z3955⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4106,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1188,(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨(R u76 Z498 76),(R u85 Z1487 85),(R u76 Z2253 76),Z3352⟩,⟨(R u15 Z786 15),Z1659,Z2413,Z3745⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),(R u120 Z2685 120),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4038,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1066 85),(R u37 Z1879 37),Z2796⟩,⟨⟨(R u15 Z308 15),Z4132,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1235,(R u120 Z2056 120),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R (R u76 Z617 76) u92 92),Z1536,(R u101 Z2322 101),Z3500⟩,⟨Z894,Z1749,Z2551,Z3870⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z401,(R Z4158 u62 62),Z401,Z401⟩,(R (R Z1310 u28 28) u154 154),Z2135,(R (R Z3232 u64 64) u191 191)⟩,⟨Z689,Z1562,Z2367,Z3601⟩,⟨Z929,Z1773,Z2613,Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4089,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u151 151),(R u37 Z1962 37),(R u57 Z2927 57)⟩,⟨Z477,(R u91 (R Z1393 u75 75) 91),(R (R Z2192 u44 44) u171 171),(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u15 Z730 15),(R (R Z1627 u28 28) u160 160),(R u15 Z2389 15),Z3661⟩,⟨(R u91 Z980 91),Z1812,(R u60 Z2655 60),Z3981⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4112 u62 62),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1196,Z2022,(R u60 (R u57 Z2950 57) 60)⟩,⟨Z503,Z1500,Z2260,Z3385⟩,⟨Z793,(R u37 (R u1 Z1678 1) 37),(R Z2432 u79 79),Z3765⟩,⟨(R Z1036 u92 92),Z1846,Z2700,Z4019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
