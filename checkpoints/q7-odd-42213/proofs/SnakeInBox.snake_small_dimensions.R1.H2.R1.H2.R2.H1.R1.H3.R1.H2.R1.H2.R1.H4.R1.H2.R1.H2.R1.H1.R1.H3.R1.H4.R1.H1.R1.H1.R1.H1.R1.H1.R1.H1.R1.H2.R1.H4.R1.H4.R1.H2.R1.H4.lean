import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772418144) (lf 57349) (lf 57349)) (lf 7315267629) (lf 53331750363153) (lf 1007725)) (node (lf 112709673787525) (lf 30239925518358) (lf 53332555702301) (lf 3178813)) (node (lf 14429642899) (lf 17248559265) (lf 61029808136231) (lf 10469269532)) (node (lf 417827) (lf 468418346611163144) (lf 140203773452463) (lf 116560447045686))) (node (node (node (lf 1089541) (lf 139654620758136) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 5839167571) (lf 17249018049)) (node (lf 97316510998665) (lf 532539) (lf 1008927826794610844) (lf 3293511)) (node (lf 87970997764232) (lf 46734143692805) (lf 66527500755045) (lf 12080021539)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 811091) (lf 126456722931776))) (node (node (lf 1105927) (lf 106114751766673) (lf 1098999269653364932) (lf 3178773)) (node (lf 29139004465171) (lf 35738356244535) (lf 2089167) (lf 3228003)) (node (lf 990879889489035404) (lf 7822338331541218279556) (lf 16712016101) (lf 15033172003)) (node (lf 127005875364007) (lf 7315497029) (lf 1859763) (lf 1925315))) (node (node (lf 1122313) (lf 12282388627) (lf 1810651) (lf 3309861)) (node (lf 12147990677) (lf 12953575599) (lf 59930430971973) (lf 85771570872336)) (node (lf 12953329821) (lf 127007486189767) (lf 15906676941) (lf 12080144436)) (node (lf 385069) (lf 5302181903) (lf 16577781943) (lf 125358553464916)))) (node (node (node (node (lf 548871) (lf 15301697636) (lf 548871) (lf 548871)) (lf 11879686309) (lf 114912858284177) (lf 2089087)) (node (lf 112710479093893) (lf 1581239) (lf 6241820701) (lf 3244351)) (node (lf 12282159239) (lf 581699) (lf 495453140528185382) (lf 105563585773596)) (node (lf 1466531) (lf 128106595147913) (lf 16040927409) (lf 126456051843126))) (node (node (lf 2483200005) (lf 11745419407) (lf 5839151123) (lf 3187075)) (node (lf 7674638256168252850316) (lf 4362510381) (lf 15101255887) (lf 3244363)) (node (lf 12550643867) (lf 97926090784102505085681668) (lf 8121032807) (lf 12885426211)) (node (lf 1026915284114751620) (lf 1925325) (lf 2023669) (lf 139650862661696))) (node (node (lf 2617434119) (lf 864788446912544912) (lf 9003002017000365523092) (lf 3211543)) (node (lf 46731190509573) (lf 69823350956079) (lf 53332488618016) (lf 3244397)) (node (lf 1564827) (lf 1630279) (lf 893035) (lf 15435874339)) (node (lf 1035927981531652258) (lf 15906513101) (lf 16712114389) (lf 17047249022))) (node (node (lf 4899020805) (lf 3557187605) (lf 2056411) (lf 3260711)) (node (lf 14295670933) (lf 17114325179) (lf 468429893160960036) (lf 100065222246416)) (node (lf 1843361) (lf 127008023109831) (lf 1957999) (lf 117659824472116)) (node (lf 483375) (lf 1712335) (lf 17249018101) (lf 136353669906516)))) (node (node (node (node (lf 1204357) (lf 15435915366) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 14027432137) (lf 8523726910)) (node (lf 1215997189231337478) (lf 2039989) (lf 121510733455517) (lf 3178821)) (node (lf 14429642899) (lf 1630403) (lf 131407143297191) (lf 117658213859356)) (node (lf 3020201989) (lf 1044945627757707400) (lf 1153052362330144944) (lf 139650191573046))) (node (node (lf 11074084997) (lf 3288719377) (lf 14698602707) (lf 3260675)) (node (lf 1543675923) (lf 532525) (lf 1843407) (lf 3178833)) (node (lf 1286173) (lf 125907840344261) (lf 7047258185) (lf 1335363)) (node (lf 6912598055) (lf 1794243) (lf 2007219) (lf 14362001475))) (node (node (lf 11208302727) (lf 3557187603) (lf 5839142934) (lf 3326231)) (node (lf 10182981046450943836164) (lf 11732696719620923932726) (lf 17248821469) (lf 3244399)) (node (lf 1318945) (lf 47833655336967) (lf 1941739) (lf 1335403)) (node (lf 3288653833) (lf 15906611405) (lf 16443416757) (lf 125357748158536))) (node (node (lf 110510650499207) (lf 12148056213) (lf 6510321755) (lf 3195179)) (node (lf 117110136283269) (lf 1581121) (lf 9003074085041039229124) (lf 116557896908816)) (node (lf 15100813469) (lf 8486430125394151096454) (lf 13503516619794991923246) (lf 12080472116)) (node (lf 1433773) (lf 13893165199) (lf 1040507) (lf 126458199326806)))) (node (node (node (node (lf 1597575) (lf 16643981419) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 15101206729) (lf 17249067257)) (node (lf 927837190414786694) (lf 8254906427) (lf 121510330736797) (lf 3293509)) (node (lf 14429905047) (lf 46734412161093) (lf 9076843046387410583718) (lf 10469859356)) (node (lf 6778298373) (lf 745549) (lf 1153051262549885104) (lf 116561118134336))) (node (node (lf 11074183301) (lf 11215908654132681342992) (lf 50583239802948) (lf 3350935)) (node (lf 12013723795) (lf 434205) (lf 2089179) (lf 3178845)) (node (lf 720662262378037388) (lf 125907571875973) (lf 128108608659657) (lf 14227767331)) (node (lf 56628540203047) (lf 5436448837) (lf 2023603) (lf 15302418532))) (node (node (lf 11208417415) (lf 12282405043) (lf 14430036119) (lf 3244321)) (node (lf 99516339626131) (lf 12953575611) (lf 106993846205060452603936802) (lf 3342703)) (node (lf 1297071879269613584) (lf 98530627489893313900199942) (lf 1941613) (lf 17046683683)) (node (lf 57177826181156) (lf 1695823) (lf 17114783975) (lf 136352864600136))) (node (node (lf 13490004101) (lf 30239992635415) (lf 53332555767885) (lf 3326251)) (node (lf 1252030384766599174) (lf 35738289045536) (lf 9003074083391570215076) (lf 126453501706256)) (node (lf 15101075617) (lf 40136939708425) (lf 16040911023) (lf 105565330604086)) (node (lf 1925307) (lf 53331750412305) (lf 8523833403) (lf 139652339056726))))) (node (node (node (node (node (lf 155653) (lf 136354475212896) (lf 155653) (lf 155653)) (lf 368677) (lf 12396576851988690042896) (lf 1007709)) (node (lf 95118293082253) (lf 34088551759894) (lf 6510321693) (lf 3244349)) (node (lf 1237127) (lf 1153027620231053472) (lf 495453140528414790) (lf 10940022812)) (node (lf 811043) (lf 468418346611146760) (lf 9372022478413690945710) (lf 117659958689846))) (node (node (lf 1409359877) (lf 4058562945784431820814) (lf 6107603027) (lf 17248821441)) (node (lf 114908697043081) (lf 3959857181) (lf 15101288663) (lf 3342663)) (node (lf 1269787) (lf 55530236715013) (lf 57731273498697) (lf 12080930868)) (node (lf 125906229436549) (lf 1695949) (lf 811059) (lf 12885778496))) (node (node (lf 1543577607) (lf 12953460909) (lf 990909030104334484) (lf 3227925)) (node (lf 46731190509587) (lf 69823350956091) (lf 1144037465285902542) (lf 3309923)) (node (lf 1319067) (lf 8412634141899923931268) (lf 15638241481) (lf 15033720928)) (node (lf 127005338427527) (lf 7315628109) (lf 1728691) (lf 16643981379))) (node (node (lf 1140924423) (lf 12550824083) (lf 16846135515) (lf 3326245)) (node (lf 14295474325) (lf 140200686117039) (lf 59930162274341) (lf 9663963152)) (node (lf 15100813469) (lf 127008023060679) (lf 15906676909) (lf 13087703092)) (node (lf 368675) (lf 7449731087) (lf 16577650871) (lf 126458065109076)))) (node (node (node (node (lf 286739) (lf 15772450916) (lf 286739) (lf 286739)) (lf 11879686285) (lf 15101206735) (lf 8523825262)) (node (lf 112711552966797) (lf 2039991) (lf 105180088500219139439820828) (lf 3277119)) (node (lf 14429642887) (lf 680003) (lf 131407277777063) (lf 13087506460)) (node (lf 1859747) (lf 114912455598217) (lf 17248886993) (lf 12214689846))) (node (node (lf 4630683653) (lf 16040452263) (lf 14430150867) (lf 3195139)) (node (lf 7674638256168252850312) (lf 4362510365) (lf 17114603735) (lf 3260747)) (node (lf 14698127515) (lf 97926681079912863791333380) (lf 7047274569) (lf 12886237248)) (node (lf 1026919682161262724) (lf 1695939) (lf 2056437) (lf 13423370312))) (node (node (lf 4764917767) (lf 1466419) (lf 1098999269653250196) (lf 3227927)) (node (lf 46732801187861) (lf 69823216705591) (lf 6510313504) (lf 3309933)) (node (lf 1564823) (lf 47834058006599) (lf 909419) (lf 15436374118)) (node (lf 1035923583015338118) (lf 14832738501) (lf 16712114357) (lf 116561655005256))) (node (node (lf 4899086345) (lf 3557072917) (lf 1794203) (lf 3309863)) (node (lf 99516339626117) (lf 12819292335) (lf 486445941139210276) (lf 105562780467216)) (node (lf 12953329809) (lf 127007486173319) (lf 69826438291535) (lf 123157382692916)) (node (lf 483363) (lf 14027448463) (lf 17249018089) (lf 139652204838996)))) (node (node (node (node (lf 1335429) (lf 15772467302) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 114912724066449) (lf 69827176546366)) (node (lf 9731956871) (lf 2040001) (lf 123709890928845) (lf 3195205)) (node (lf 118209782145171) (lf 1728707) (lf 9076870068535266394310) (lf 123155772080156)) (node (lf 6778363941) (lf 1044949476249747592) (lf 1071986469257216176) (lf 12885450816))) (node (node (lf 13221568645) (lf 4362477613) (lf 14430134419) (lf 3293443)) (node (lf 5570207763) (lf 532509) (lf 2089185) (lf 3211601)) (node (lf 2214830107) (lf 112713432342661) (lf 8121032777) (lf 1597603)) (node (lf 3691307015) (lf 1925339) (lf 2056439) (lf 14362894422))) (node (node (lf 13355786375) (lf 3959873587) (lf 47834259308566) (lf 3293467)) (node (lf 10537312403) (lf 11732696719620923932718) (lf 1153045214430625952) (lf 3260783)) (node (lf 53328528777233) (lf 56629748359175) (lf 1958123) (lf 1925283)) (node (lf 7046832167) (lf 14832738445) (lf 17114800375) (lf 126457259802696))) (node (node (lf 13490004103) (lf 1098977826827436180) (lf 53332555816989) (lf 3244331)) (node (lf 1237015) (lf 4362592305) (lf 9003074085041039229092) (lf 117657408552976)) (node (lf 106113677893777) (lf 8486466157489704943750) (lf 13503584176538449985582) (lf 15772057652)) (node (lf 1925293) (lf 1958095) (lf 1007707) (lf 14362173526)))) (node (node (node (node (lf 1335443) (lf 16644923512) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 14027399313) (lf 17249067233)) (node (lf 1187857) (lf 1126004372998078618) (lf 1008927827197329612) (lf 3342661)) (node (lf 118209782145159) (lf 55530505183301) (lf 9076870068535266164902) (lf 15771861020)) (node (lf 55528894275589) (lf 745551) (lf 1007715) (lf 117660629778496))) (node (node (lf 13221666949) (lf 106114751783057) (lf 50583239802900) (lf 3178761)) (node (lf 12013756563) (lf 368669) (lf 17114521807) (lf 3342685)) (node (lf 8117288054694580748428) (lf 125908377247941) (lf 16712016103) (lf 14228414548)) (node (lf 56628540137479) (lf 6241787981) (lf 2056419) (lf 15436636262))) (node (node (lf 13355901063) (lf 12550840499) (lf 1108003719927611542) (lf 3293473)) (node (lf 117108525670547) (lf 140200686117051) (lf 15504023779) (lf 3252619)) (node (lf 1297089473536073756) (lf 98531217785703672605851654) (lf 7315693645) (lf 17046986878)) (node (lf 57177155076104) (lf 5436465223) (lf 17114783959) (lf 139651399532616))) (node (node (lf 13490069641) (lf 34638307581975) (lf 6510321749) (lf 3178801)) (node (lf 1252047976952643590) (lf 17248559295) (lf 9003074085041038983332) (lf 15771762704)) (node (lf 1335331) (lf 44535120437257) (lf 17114718415) (lf 12214362166)) (node (lf 1053944579064430754) (lf 53331750395977) (lf 17114816731) (lf 125359358771296))))) (node (node (node (node (node (lf 286725) (lf 139653010145376) (lf 286725) (lf 286725)) (lf 7315234853) (lf 12396644407632502292496) (lf 893021)) (node (lf 112710479126669) (lf 9076653868811560468630) (lf 6241820749) (lf 3162431)) (node (lf 1499287) (lf 1597507) (lf 495453140528414758) (lf 98966515908636)) (node (lf 1351843) (lf 114912455614661) (lf 16040960209) (lf 123157516910646))) (node (node (lf 2483101701) (lf 11879702695) (lf 5704933395) (lf 1157564758855778496)) (node (lf 6493974569610265067656) (lf 483381) (lf 17114603739) (lf 3162443)) (node (lf 1270046982634954770) (lf 55531042086981) (lf 7047274597) (lf 12214255651)) (node (lf 810742502000967812) (lf 1679555) (lf 679987) (lf 15772155968))) (node (node (lf 2617319431) (lf 11879686289) (lf 1098999269653364884) (lf 3277077)) (node (lf 46732801122323) (lf 35738356211759) (lf 1843297) (lf 3342691)) (node (lf 1564833) (lf 8412670170696942895236) (lf 16712016073) (lf 15301640227)) (node (lf 127005875298439) (lf 14027432133) (lf 9224480056518695862450) (lf 16644595832))) (node (node (lf 4899020807) (lf 6863008549520194945170) (lf 14832853147) (lf 3211559)) (node (lf 12147925125) (lf 17114341567) (lf 486445941139456068) (lf 10939924496)) (node (lf 1319057) (lf 118210990497927) (lf 15906480301) (lf 109963242962996)) (node (lf 483373) (lf 495439944778039310) (lf 2039929) (lf 14227955796)))) (node (node (node (node (lf 9518817198302440767492) (lf 136354743648356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 14027448465) (lf 69827176546366)) (node (lf 918828891648401540) (lf 1581237) (lf 123709890978005) (lf 3309887)) (node (lf 14429905047) (lf 811075) (lf 128108608413863) (lf 109961632350236)) (node (lf 1351717) (lf 1044949476249747652) (lf 17248886961) (lf 15772074038))) (node (node (lf 4630814725) (lf 1450033) (lf 14698586323) (lf 3227907)) (node (lf 7674638256168252833928) (lf 532533) (lf 1843415) (lf 3293515)) (node (lf 102814874558611) (lf 97926681115943859833552900) (lf 66527500738633) (lf 548899)) (node (lf 1368103) (lf 1794255) (lf 2007267) (lf 14227767363))) (node (node (lf 4765048839) (lf 3691421747) (lf 1761367) (lf 3277079)) (node (lf 46732801122309) (lf 69823216672815) (lf 6510215200) (lf 3342701)) (node (lf 1564815) (lf 56630151028807) (lf 876643) (lf 876579)) (node (lf 2617548809) (lf 15906480325) (lf 16443547861) (lf 117661166649416))) (node (node (lf 9740205138888510980100) (lf 29140413874196) (lf 1810525) (lf 3326247)) (node (lf 117108525670533) (lf 17114325175) (lf 128108474179749) (lf 13087408144)) (node (lf 10805813393) (lf 127008023044231) (lf 69826438291503) (lf 125356405981236)) (node (lf 876603) (lf 1695943) (lf 1153058410315284712) (lf 123159664394326)))) (node (node (node (node (lf 1597573) (lf 136354877866086) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 15101206733) (lf 17249067259)) (node (lf 11745239183) (lf 136352328237236) (lf 123709890928797) (lf 3227973)) (node (lf 12282159239) (lf 1859779) (lf 9076870068535266394278) (lf 125354795368476)) (node (lf 3557072901) (lf 1044949476249731208) (lf 1153052362329948336) (lf 13087801408))) (node (node (lf 11074117765) (lf 3288702993) (lf 1744981) (lf 3318163)) (node (lf 3422740499) (lf 3557138461) (lf 17114554583) (lf 3293521)) (node (lf 1946378261) (lf 125908377215173) (lf 15638257893) (lf 13422362659)) (node (lf 6912663591) (lf 1053962173398220994) (lf 2023651) (lf 15033172035))) (node (node (lf 11208351879) (lf 3691405331) (lf 5839044630) (lf 3178785)) (node (lf 12147925139) (lf 11732696719620923899950) (lf 1859683) (lf 3285391)) (node (lf 53330676293661) (lf 56630687948871) (lf 1925347) (lf 16643981347)) (node (lf 3288637449) (lf 15906480269) (lf 16712130791) (lf 13422649416))) (node (node (lf 9731907717) (lf 1499191) (lf 6241869909) (lf 3260715)) (node (lf 47832446984211) (lf 4362592289) (lf 8707908163813707907236) (lf 123154966773776)) (node (lf 123708011454621) (lf 1646665) (lf 17114718439) (lf 136351522422836)) (node (lf 1532079) (lf 1712209) (lf 1007675) (lf 15772336214)))) (node (node (node (node (lf 1597587) (lf 17046683755) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 15101206673) (lf 17249067201)) (node (lf 2951695242168969052172) (lf 4362559541) (lf 1008927827197329564) (lf 3211591)) (node (lf 1237129) (lf 42336097181701) (lf 9076870067985174806694) (lf 136349911810076)) (node (lf 88255274414894044026257412) (lf 876623) (lf 1007699) (lf 123158187999296))) (node (node (lf 13221798021) (lf 12953460911) (lf 46734747664404) (lf 3244301)) (node (lf 7748434236364146507923) (lf 11658630516849915559964) (lf 1761487) (lf 3318163)) (node (lf 990879889489084564) (lf 117111747289221) (lf 15638257865) (lf 14362001443)) (node (lf 88859811120685952352403462) (lf 7315529805) (lf 2056403) (lf 1925187))) (node (node (lf 13356032135) (lf 12148170899) (lf 8255152219) (lf 3178789)) (node (lf 117110136283283) (lf 12953575607) (lf 1876069) (lf 3187075)) (node (lf 1319069) (lf 98531217821735768159698950) (lf 7315693613) (lf 100067638165556)) (node (lf 57177826181128) (lf 7449747535) (lf 17114783927) (lf 117661971955796))) (node (node (lf 9887797121271134789636) (lf 34088551858214) (lf 53332555767837) (lf 3260721)) (node (lf 1237139) (lf 12953460897) (lf 1892455) (lf 136349106503696)) (node (lf 303139) (lf 468418346611163204) (lf 17114718383) (lf 13087719478)) (node (lf 3288703013) (lf 44535388905489) (lf 17114816699) (lf 126458870415456))))) (node (node (node (node (node (lf 155655) (lf 126459138850916) (lf 155655) (lf 155655)) (lf 892973) (lf 14027448521) (lf 8188166236)) (node (lf 112711552868493) (lf 1499317) (lf 51132995575837) (lf 3211583)) (node (lf 1761431) (lf 565315) (lf 468430992672604198) (lf 100066027552796)) (node (lf 1368227) (lf 110514274869385) (lf 16040960177) (lf 125356540198966))) (node (node (lf 4630585349) (lf 12819226791) (lf 6107619411) (lf 3162371)) (node (lf 7674566190327676371080) (lf 483357) (lf 1843419) (lf 3195211)) (node (lf 10537361555) (lf 55531042021381) (lf 66527500755017) (lf 12215148598)) (node (lf 1026919682631049378) (lf 1794253) (lf 67076786634802) (lf 136352327729216))) (node (node (lf 4764803079) (lf 12953460881) (lf 1098995421161226388) (lf 3326229)) (node (lf 29139004465157) (lf 69823350956087) (lf 6510313552) (lf 3178861)) (node (lf 1269903) (lf 8412670172895966150788) (lf 1925227) (lf 15302156388)) (node (lf 819750800901554310) (lf 14832771277) (lf 16712114405) (lf 17046683715))) (node (node (lf 40133315338245) (lf 1482805) (lf 1794259) (lf 3227943)) (node (lf 14295408773) (lf 12819325111) (lf 486445941139456036) (lf 98965710602256)) (node (lf 1581217) (lf 127007083520135) (lf 1067481769849749676) (lf 116560312827956)) (node (lf 385059) (lf 14027448519) (lf 16712130793) (lf 15772319828)))) (node (node (node (node (lf 1106053) (lf 139653278580836) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 123709085556937) (lf 8523825214)) (node (lf 918828892453707908) (lf 16711688373) (lf 123709890977949) (lf 3350935)) (node (lf 12282159251) (lf 1614019) (lf 127008828350631) (lf 116558702215196)) (node (lf 3557138469) (lf 936859236700815496) (lf 1153052362330144976) (lf 136351656640566))) (node (node (lf 10000343173) (lf 4362477615) (lf 14295916691) (lf 3252619)) (node (lf 1204243) (lf 4362444829) (lf 17114603727) (lf 3342667)) (node (lf 12550627475) (lf 117111747322053) (lf 8121032805) (lf 1597475)) (node (lf 3691372583) (lf 1925327) (lf 2007251) (lf 14228676692))) (node (node (lf 10134560903) (lf 3959857203) (lf 5839142982) (lf 3293463)) (node (lf 10182836931262867980292) (lf 11732417495893935570990) (lf 53332488618016) (lf 3211631)) (node (lf 855771900466610318) (lf 56630687899719) (lf 1007723) (lf 1925155)) (node (lf 7046750245) (lf 13758931085) (lf 16443547829) (lf 123158724870216))) (node (node (lf 9731907719) (lf 12148170917) (lf 53332555817045) (lf 3162411)) (node (lf 117110136348821) (lf 17114325167) (lf 130307497435301) (lf 109960827043856)) (node (lf 12953329821) (lf 7896134315035445444742) (lf 13503584176538450182190) (lf 126455917625396)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 2056315) (lf 125358687682646)))) (node (node (node (node (lf 1335431) (lf 139653412798566) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 14027432081) (lf 9445881521099734106302)) (node (lf 13892722831) (lf 516155) (lf 123709890863261) (lf 3260741)) (node (lf 14429642887) (lf 1613893) (lf 8781695141208057757862) (lf 126454307012636)) (node (lf 6778429477) (lf 647245) (lf 1153052362061512880) (lf 109964048269376))) (node (node (lf 13221601413) (lf 4362477585) (lf 51132995510293) (lf 3326211)) (node (lf 12013707411) (lf 434221) (lf 1794263) (lf 3342673)) (node (lf 2214830101) (lf 117111478853765) (lf 136904835916005) (lf 13423108168)) (node (lf 6912532487) (lf 1679437) (lf 2023635) (lf 15033983072))) (node (node (lf 13355835527) (lf 92484965266054652776169490) (lf 14430134471) (lf 3211553)) (node (lf 14295408787) (lf 11732696719070832541742) (lf 6913040483) (lf 3309935)) (node (lf 53330676293649) (lf 56630687883271) (lf 2056427) (lf 16644333688)) (node (lf 26390829498376) (lf 8707854109071898083468) (lf 16712130775) (lf 15772221512))) (node (node (lf 110510650499205) (lf 34638307680279) (lf 51133398294557) (lf 3309867)) (node (lf 47832446984199) (lf 4362477601) (lf 9003056068993060733092) (lf 125353990062096)) (node (lf 12953329809) (lf 44535120453701) (lf 16040911055) (lf 139650057355316)) (node (lf 1925295) (lf 53331750412361) (lf 8523833435) (lf 136353804124246)))) (node (node (node (node (lf 873787397950718084) (lf 17047576702) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 1728595) (lf 17249018081)) (node (lf 79724190736521) (lf 4362559517) (lf 1008927827197264028) (lf 3227975)) (node (lf 1220745) (lf 55531042054213) (lf 1908841) (lf 139648446742556)) (node (lf 99517413499013) (lf 876635) (lf 1007667) (lf 125357211287616))) (node (node (lf 7231862348606289805445) (lf 11879702673) (lf 50583239688212) (lf 3211535)) (node (lf 1220629) (lf 1564735) (lf 2089175) (lf 3162467)) (node (lf 990878240020267148) (lf 125908377182341) (lf 136904835915977) (lf 14362632278)) (node (lf 100617059360903) (lf 6241755205) (lf 1859795) (lf 1597547))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 549489738181656602) (lf 3227941)) (node (lf 10537312389) (lf 140200686117047) (lf 59930162520101) (lf 3219847)) (node (lf 10805813393) (lf 118211393167559) (lf 13429720636300764741676) (lf 105565196386356)) (node (lf 57177826164744) (lf 7449731143) (lf 16577781975) (lf 123159530176596))) (node (node (lf 86321394720901) (lf 34088551858198) (lf 6510321741) (lf 3277107)) (node (lf 12282159251) (lf 17248559281) (lf 61029808365639) (lf 139647641436176)) (node (lf 319523) (lf 468414498119122952) (lf 140203773452495) (lf 109963377180726)) (node (lf 401453) (lf 53331750395921) (lf 1144052309766652090) (lf 15033262176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x113a411c34f089d 0x17c4307482586aa 0x20a62108450904f 0x10e2415c20f0271) (w 0x7ea416c6070b3a 0x183a16dc2db05c6 0xf3c046482f8b3a 0x20c61a78454811b)) (q (w 0x13d627a85ad09f5 0x7bc16681af04f9 0x34316862f0ce6 0x12c425383b489f7) (w 0x112c2d784429067 0x112e126827e8887 0x4e241ac4210875 0x7a41bc12701b2))) (q (q (w 0x19a241cc0fd0206 0xb840fd46698daa 0x3a422242d985b2 0x20ee210844e85c3) (w 0x17b241ec6df0d4d 0x1684274483f8b92 0x210e1b1845a9083 0x2116227859d0c15)) (q (w 0xb82423c32f0881 0xb1c30742e18ba2 0x212e32480f89093 0x1c3a426c15d029d) (w 0x3ea427c70501d2 0xcbc22148518c92 0x215620c84d290a7 0x193a42bc24d04d9)))) (q (q (q (w 0x3a43f546358c6a 0x1af4356464f8eee 0x21660f783a10cee 0xf8e1f083e31089) (w 0x19e2422c365003d 0x111233cc1ef0c72 0x574090485b8856 0x192e36d864a90bb)) (q (w 0x213c07080e30ecd 0xe441e28392909f 0x194631c865090bf 0x1f163ab87c5003d) (w 0x21863b581790ebd 0x10f2422c3111089 0x5c409048638842 0x219e2fb860e90cb))) (q (q (w 0xed233bc67703dd 0xfb4434c4610796 0x1ecc41c486b89a6 0x214a41cc1070e7e) (w 0x35c00f486d8932 0x1ec090486f81ce 0x111c434844490e3 0x18542ff486990de)) (q (w 0x17fe0fb81f508d2 0x1d9a437c42b10d1 0xa443ae48738522 0xb1c13e48758516) (w 0x21e623584c290ef 0x13da43dc14f07da 0x10441ca487d866a 0xe8441e86ce90ff))))) (q (q (q (q (w 0x762440c571107b 0x18642f64883831a 0x21dc2cf8848910b 0x22260ab84cc910f) (w 0x19cc445c6db0c59 0xd241be488d801a 0x3444586a8911f 0xb40ed488b8742)) (q (w 0x224e36d86a89123 0x11ec44ac31f0871 0x2266126827c912f 0x18da44dc19709d1) (w 0x97405e46378c72 0x227605f843e8c73 0x139244fc5590c0d 0x1712450c4390b42))) (q (q (w 0x65c0ec48a384be 0x229e1638898914b 0x163a454c1610605 0x22ae2f886070ab2) (w 0x13a2456c59f04f9 0x1e5a457c1970a62 0xed2458c79f063e 0x165c2c883e70aca)) (q (w 0x8342c748b38622 0xbb430b420d8b2e 0x185c2d585ec916b 0x163c1068566916f) (w 0x22ee11281c69173 0x165a45ec5fd03f5 0x14c40ed48bf87ce 0x230e2f886069183)))) (q (q (q (w 0x1de244fc89f09e5 0x18b400648c5855a 0x171c44f462d8c5e 0x227e2d2843a8c5f) (w 0x10fa463c5c709e1 0x227c13648c9863e 0x165c1e48566913f 0x3cc14148cb8b22)) (q (w 0x1d9418f876c919b 0x234633c86d8919f 0x234e3c3831f0efd 0x7ba46ac3c10c0d) (w 0x1004267488d911a 0x236630c877691af 0x9f2339c67303dd 0x167430348db8b46))) (q (q (w 0x167c30348dd8876 0x23862cd84e491bf 0x207a354c6a90741 0x2ec13248e38c32) (w 0x23962cf860e8177 0x189e31486270019 0x132a314c47d0875 0x221c46c48e788fa)) (q (w 0x22f62ab88bc91b3 0x114a45dc1871175 0xb0c46848e98842 0x182c30782210ae2) (w 0x23ae126828091a3 0xa02460c1971181 0x13da476c4530b4a 0x49c09e48ef867e)))))) (q (q (q (q (q (w 0x23ce1e8844091e3 0x110a444c4011111 0x11a426148f5867e 0x2f230ac3ed0c2a) (w 0x23e606d88f7824e 0x1d7a47dc42f04c2 0x1d405348d991b2 0x23fe095813c91fb)) (q (w 0x232a480c127029d 0x1c22481c1c703e2 0xae442687071092 0x115c2ff85c50176) (w 0x71c0fa8229044e 0x99c02e81870526 0x21243cd40bb8be2 0x17c405d87830526))) (q (q (w 0xd242ea883b0516 0x1e6205dc5e90a1e 0x21bc3c082931092 0x221c3cc4457830e) (w 0x119c43487810526 0x61c0d684570986 0xfb4262805d0622 0x115c0fb81c688af)) (q (w 0x17a402e81870516 0x71a05dc0bb0be2 0x3f42e2826503ea 0x18542618467020a) (w 0x1740c3845907da 0x131428785d50176 0x1ea205dc5e904ce 0x115e1498265855a)))) (q (q (q (w 0x1fc47e40bb8176 0x8a611480988a1f 0x2ea2f4c2b90e11 0xa4c46c40bb8c32) (w 0x2ec0d688750522 0x17fe0b286fe8177 0x17430ac187038d 0x17b42e388ca90d3)) (q (w 0x21a40f881f7044a 0x143428880bb0516 0x171c48140bb8baa 0x207c2f6828b1176) (w 0xa2c0e34869830e 0x61c43488b7044e 0x144428685d500ba 0x2ec30f8804838f))) (q (q (w 0x10ac223450d838e 0x71c30c850c8a23 0x9b42d184e6838f 0x21a624488348a1b) (w 0xf242c8486f8196 0x25405543c98b2e 0x232e244843a916f 0x116a46cc58103f5)) (q (w 0x44e2f181130866 0x142e2ca850b0b31 0x1a4a47ec31709f1 0x15b442c46938dbe) (w 0x168428349038ad6 0x241e26d8514920b 0x20ce3b187731065 0x1472484c49709a5))))) (q (q (q (q (w 0x2414229490b8692 0x243e094829a921b 0x144a488c317071d 0x4a409e49138ad2) (w 0x14cc29487d2922b 0x24660298518922f 0x147248dc0e9088d 0x10ac48d491d8bbe)) (q (w 0x18dc006491f8ba2 0x24862ec85148c6f 0x136c29a85df0a31 0x249603583829247) (w 0x2aa493c34f0a11 0x135c28249298126 0x24b601a81409257 0xd3c497c4d70a0d))) (q (q (w 0x24ce45e86169263 0x24d620c853d0725 0x244a2f7c5ef0b89 0x32c46549138692) (w 0x24de26d85129197 0x183249cc033088d 0xd9c49a493b8be2 0x24f61598706926b)) (q (w 0x1a5249fc2b30e19 0x1a5619583a11126 0x224e01a820f0351 0x8a2046c0370119) (w 0x614449422980aa 0x7260c381c89127 0xdca2c1c5530b05 0xc441b843738622)))) (q (q (q (w 0xdbe188836e86e3 0xd021a3c30f068d 0xc3c1a14341861e 0xd1618783448687) (w 0x159a0e5c1870395 0x6140d445678aa2 0x6960c281a48353 0x69a0d5c1850355)) (q (w 0x15242af41a7830a 0x6f60bf81bc8abf 0xcb212bc18104ad 0xc1c195432d860e) (w 0xd6618483588657 0xd6a1aec30906b9 0x152c2b9435b8612 0xca618383288ae7))) (q (q (w 0x15c22b7c54b0add 0x153426c45718a96 0x6760be819c89b3 0x143a43ec5cd10f9) (w 0x1734477450f82da 0x246e2e8891a91df 0x21aa291c5231261 0x7cc459486b861e)) (q (w 0x240e2a589029167 0x3227dc17d09f5 0x18ac00646338c66 0x36318800c8c57) (w 0x7ba318c66f03dd 0x19d40f7466f8ce2 0x95e33f825683df 0xe82338c6a50741))))))) (q (q (q (q (q (q (w 0x1aac1d046758d4e 0x1a9635683a08cff 0x13621d0c6af0741 0x1b1426c46a78d82) (w 0x1ab636184d88d57 0x1a1226cc6bf09b1 0x1b7431846858dba 0x19c636e86708c63)) (q (w 0x18aa26cc6dd09b1 0x1b7c337462b8dbe 0x19d636f86748cdf 0x197a321c6db0c85) (w 0x1b6c333465f8db6 0x1a7e36d869e8ccf 0x1b4a353c6db0d4d 0x1b5434b46af8daa))) (q (q (w 0x19f636a867c8d2f 0x7ba006c6d50019 0x1b5433f41ef8daa 0x194e35e86528cff) (w 0x1a6232dc6bd0cb5 0x1af435046998d7a 0x1ad635e86b48d43 0x1a92319c6bd0c65)) (q (w 0x1a3c33146a58d7a 0x19b6347866c8cc7 0x7a323c68f0c8d 0xeac00f468f8f82) (w 0xc4e189801e8757 0x7a187c30f003d 0x1efc00f46bd8e5e 0xc16182801e8d7f)))) (q (q (q (w 0x7a188c311003d 0xe9400f4315862a 0xec61d8801e874b 0x7a360c7b9003d) (w 0x1ebc00f46c38f56 0x1b4e3ca801e8d8b 0x7a36ac7c9003d 0x1df400f46db8f66)) (q (w 0x1b7e3dd801e8dbb 0x7a397c7b7003d 0x1bb400f47638ec6 0x7e385801e8ddb) (w 0xed200ec01d0769 0x541da470b8e66 0x6600c83b4802b 0x1a3a1dac7530e15))) (q (q (w 0x5ec35e468f8ea6 0x1afe3a886be8d7b 0xc52182c7310609 0x60c35543158316) (w 0x1ab60c186ac8d57 0x1a9a26cc18309b1 0x1d1c36046a78306 0x1b0e39b86c28d83)) (q (w 0x1b4a362c73b0d89 0x1d6c36a46d38e56 0x1b6e39f86da8dab 0x1b7a36ec7270db9) (w 0x1d0c39746df8e96 0x1c9e39187628e17 0x7a372c6e50dd9 0x65c286401f8e06))))) (q (q (q (q (w 0x42407f86d28a1b 0x1c0e0cb84ea8ddb 0x1f42395c0731269 0xe52397c5330a5e) (w 0x1f12399c543066a 0x206c00a8019003a 0x42407f830e8ec7 0x158420a858e8efb)) (q (w 0x129425780188f2b 0x1d941a7876e8f57 0x203c18f87da8f5f 0x1ede15987048f67) (w 0x10bc18747b9855a 0x1c9a3ddc44305c2 0x11223dfc10901fe 0x166c30347c1862e))) (q (q (w 0x108c44547c989ce 0x6dc446488b884a 0x8ec0fd49318362 0x364362423b8482) (w 0x24d60da892a8483 0x7624a0c25b121d 0x2f24a1c17f02fa 0x974088c4330222)) (q (w 0xe8206cc0d9024e 0xd8c28e494588de 0x25261e0843e928f 0x10e24a5c25504fd) (w 0x7a416a446f88de 0x11b426542d185a2 0x253625a876285ab 0x141a239c4730995)))) (q (q (q (w 0x254626b894f836a 0x1d8a4a9c0ef0889 0x1b4a4aac4bd096e 0x255e00a8019003a) (w 0x1b524acc1b30501 0x256e40f80150032 0x257603f80770159 0xc0a4afc0711251)) (q (w 0xd8c38b496185ca 0x1a0415e49638e1a 0xb4c0f7868a8d03 0xdc1a14965852e) (w 0x5042248967879e 0x181a4b4c5d101de 0x86c306496b8a9e 0x5844b0496d8432))) (q (q (w 0x46422d496f8c3a 0x6340ed49718bc6 0x85c456896c92e7 0x18744b048ad8432) (w 0x8e4318867a92c3 0x25d601584ea8cf7 0x9f2358c6710d61 0x139a4bbc2530596)) (q (w 0x168c28349798a9a 0x25f610c827c92f7 0x169a4b5c54912d5 0x5f40ed497f89ae) (w 0xc94450498182fe 0x14f42c949838ab6 0x5ae0b58960930b 0x156c1dc88e10c0d)))))) (q (q (q (q (q (w 0x261e025850691c3 0x262610d82171255 0x261a4c5c4d709cd 0xac27449878092) (w 0x263e2ba8596931b 0x25d24c8c4d709c9 0xf0c27549758332 0x46414243c3877e)) (q (w 0x153c2a5860a8233 0x26562cd860a9327 0x265e16185f90c1d 0x14f44ccc3630a25) (w 0xf74305499b8aea 0x15244bc499d899a 0x1744215895292f3 0x268625f8790933f))) (q (q (w 0xc3a4d1c3f70701 0x181427549a5807a 0x26a601481da934f 0x5400e80190d81) (w 0x26b621588429357 0x2692494c2471251 0x1e944ab49a5830a 0xee41de88a092af)) (q (w 0x15242a684e4935f 0x25c20680a89363 0x26d600e83109367 0x26de1dc83bd1059) (w 0x26e635286cb0abd 0x1b024ddc6d90ae1 0x57c20d895d12be 0x14f42ba851492bb)))) (q (q (q (w 0x8bc119867692bf 0x26fe16482f8937b 0x27062bc81c10a29 0x7400a80190db5) (w 0x1a2c16b49c38fea 0x271616282f885af 0x178c1b2811b08b5 0x27264cb8858938f)) (q (w 0x10e209ac13508bd 0xb6c49949cb8846 0xb6e30e8243047a 0x13a2499c32306fd) (w 0x1b5c2b849cd89ae 0x27461de8606939f 0x149449a83df0a0d 0xf224e9c1b509ae))) (q (q (w 0xb6c4eac53d0aea 0xe4a4ebc61d0aea 0x1d8a4ecc53d06c6 0xd0a4edc4070822) (w 0x277622284470796 0x29a008c01101ba 0x25c206849f02be 0xb1c41349df875a)) (q (w 0x278e00c89a493c3 0x27124f2c4830995 0x167c43b49c5845e 0x27a61fb84cc93cf) (w 0x9f2237c42308dd 0x744ad49eb84a6 0x12fc3f5495b903e 0x27be25f87c693db))))) (q (q (q (q (w 0x255a4f8c47b0995 0x25424f9c4b7097a 0xffc26749518a4a 0x90c11e81fa87ff) (w 0x3bc078801e847b 0xd7c1b289b481e3 0x9cc44981388487 0x3c606e80f0936b)) (q (w 0x1464289822b0c29 0x5fc0c088768457 0xe4c019838c93eb 0x27e606e844693ef) (w 0x6344fdc1b503b1 0x27fe2f8860a93fb 0x2212500c0850281 0x138421c48858ba6))) (q (q (w 0x26264c482f89407 0x139618d855b09c9 0x1b2a502c04d06b1 0x1b2e2af832b0d32) (w 0x281e21d82070056 0x20b2270c4e11395 0xa02192c55b064a 0xf6c2814a098376)) (q (w 0x28362668a0b87ba 0x283e2ba853d0a25 0x14524cdc5db1335 0x174c3048513038e) (w 0xfb422c836e838f 0xe9c24e405b80b6 0x55447344598942 0x12862e48446893b)))) (q (q (q (w 0xb6e2ec857505b5 0x13d2508c05306e1 0x14448c4a138ab2 0x28562b085989233) (w 0xdc250bc0730625 0x286622d837187da 0x286e31386910655 0x208a50ec0830159)) (q (w 0x6842794905920a 0x2ec28a4a1f8ac6 0x136c27940bb8a26 0xfdc32383a09443) (w 0x14dc26d88c69447 0x289e215845a944b 0x2ea514c1ad0a45 0x28ae2ea853709b6))) (q (q (w 0x11021f1c3e307c9 0xcd422043e58856 0x46e08d8a26945b 0x28be0bf818104f9) (w 0xa02518c5f10f8d 0xcdc2214a33836a 0xc242274a3581da 0xd842894a378616)) (q (w 0x28ee2ec857f1473 0x37c51ec0750241 0x290612685a6947f 0x1ec24ccc5df1331) (w 0x177c22d47b1946e 0x169c25f8a30946f 0xc2c3b0824d061a 0x8440d24a31851a)))))))) (q (q (q (q (q (q (q (w 0x210e2ef88429487 0x116a522c335088d 0x5944384a4787da 0x292e2a288849493) (w 0x111a526c5d50bd9 0xbe2527c4450796 0x14fc42f4a51846e 0x14ec2f64a5386c6)) (q (w 0x14dc52645ed8baa 0x293624984428a6f 0x624f7c9e113dd 0x217c22d83e90862) (w 0x14402c85d70726 0x295e20a84d294ab 0x13c20e3c575038d 0x6d44434a59866a))) (q (q (w 0x29162e68a44910f 0x1e4a180c3010241 0x1ec43bd8a3113de 0x1ec61fa84c68ef7) (w 0x27be07483350885 0x2912518c42f0889 0x1840904a5b885e 0x297e219884294bb)) (q (w 0x175c1158a550a31 0x216a29fc53f06c6 0x2b252ac5c901c6 0x298e20b8a61810a) (w 0x1a0a532c4070b2d 0xd841c946438c86 0x29a630a851494cf 0x216a535c47b0871)))) (q (q (q (w 0xcd41f24a6d81d2 0x29be15f828487cb 0x16fc27b8a4309e1 0xab43b04a438b5e) (w 0x1dec14482870f26 0x296e06b8a5a8f27 0x19aa538c20f0349 0xa12335c4050d6a)) (q (w 0xe3a35ac5dd05da 0xf341a3407780ee 0x1b121a3c38d13ee 0x1f9c00c8015003a) (w 0x22f41748940879b 0x91411f81fb1283 0x34c06f86c493ef 0x29d62ec851294e7))) (q (q (w 0x145428b85df06dd 0x26b62ef89ac94ef 0x146a451c5e11145 0x216253cc5750bb2) (w 0x69253dc2cb059a 0x33431b4a7d807a 0x37431c4a7f818a 0x17341f240dd885e)) (q (w 0x18e6081885c87cb 0x2562423c493108d 0x19dc319895981ee 0xa0402684529503) (w 0xf6c1ad4a8381ee 0x2a1e1568720950b 0x169a544c2b90e01 0x5544f24a8b8842))))) (q (q (q (q (w 0x2a3620c859293cb 0x248a0e0c1c1120d 0x136c4cd490786c6 0x266e2158a449247) (w 0x1d22547c3c106f9 0x6045454a918a52 0x11ec41a4a8b8306 0x14cc1798942906b)) (q (w 0x1c941488755145e 0xb541704a93850e 0x2a2c2d38739083e 0x132a54ac1810306) (w 0x292254aca950c06 0x55c38086e301c2 0x2a4c39a8a9502aa 0x5fc0c0828101e6))) (q (q (w 0x1d62549c2870e4a 0xa1c39289f50966 0x1d623a0ca930e82 0xa1c39289f5097e) (w 0xb823a0c7410e7a 0x1ca24fac42b092a 0x210a3a0c741051a 0xfcc00c4a93820e)) (q (w 0x145c1f38a76952b 0xdde1bb84c687cf 0x1d0439080e31511 0x139c2ad8328952f) (w 0x60c0be800509d2 0x14bc14987549533 0x34432286971532 0xab415c872904da)))) (q (q (q (w 0x5f400580050302 0x29143a287410e42 0x1a5e39c8a970e6a 0xfbe28a83ef06dd) (w 0x26044a1806b0471 0x78c14987550a66 0x1c920f1c72903ce 0x19f40f142398512)) (q (w 0x9b415c80d10c8a 0x2c0028697055a 0x1c842d3841f02fa 0x78e0c081830e82) (w 0x2992322c741150d 0xab4394467d8af6 0x1a141698a2e8d2f 0x34414486410e4a))) (q (q (w 0x140c0826d0572 0x7ac0f3817d0016 0x1ca42f887410e42 0x2a42005c1e30c8a) (w 0xa4c34b41e385b6 0x1d22342c7410e42 0x15cc4b7850505b6 0x1a4c357832b072e)) (q (w 0x10e427386870d16 0x1804380875905a6 0x232c2f887290c06 0x5ec0bf8a8b0c8a) (w 0x60c0be80050e9e 0x1d0439081eb03ce 0x25ba002c00b0842 0x17c4394875903c6)))))) (q (q (q (q (q (w 0xae43808a8b0c8a 0x1d04390874f02f6 0x28bc1ba80050016 0x113a002c6850eaa) (w 0xc6433f81e38696 0x180c16984390d16 0x2a2c32285f10be6 0x79c51780050e6a)) (q (w 0x10843a6872d03d6 0xa2439440058016 0x14392800b8c8a 0x79e23d843a800b) (w 0x134a0f5c5bd0891 0x17840e045bd87d2 0x71e29d81c68383 0xce619c80790721))) (q (q (w 0x2a52300c10114bd 0x2464421885f0862 0xce430086bd0216 0x177c26d83630a26) (w 0xce6002873d0e9e 0x3cc08682810e49 0x1439e818102fe 0x1d1419c87348d17)) (q (w 0x1a143aa852f0a66 0x1a5e01e83408673 0x8b417988a90e51 0x17344b342f3857e) (w 0x1abe22281410886 0x14cc3a488430e69 0x28bc17989430a52 0x1c04083800b0e4a)))) (q (q (q (w 0x17c42d3841f0572 0x1439e81830302 0x1d0439086850eaa 0xb6c5488942800b) (w 0x28bc15f8303045a 0x1a143aa874f02f6 0x143ac86450e52 0x1632287290472)) (q (w 0x1c84002816f1511 0x1632287290e82 0x147c29483390e91 0x1b8a005c6850eaa) (w 0xaac11b870102da 0x1a2c18081210e52 0x2604030817f03b2 0x604002826d017e))) (q (q (w 0x2c0be87410e42 0x2e18686ac800b 0x1aaa0bdc30d0d4d 0xc3426c417d861a) (w 0x6062e4885a82ff 0x24ba0c1c5d114d9 0x148449542398a42 0x5ae123816a85e7)) (q (w 0x28b205dc5d50175 0x178c08d43018b9a 0x462e880108237 0x1eea186c4850649) (w 0x17644eb432581d2 0x136629289348673 0x146a322c3a313bd 0x4228bc5170b6a))))) (q (q (q (q (w 0xea419c4011885e 0x146e24289828673 0x23822dac3bb135d 0x12144db46858776) (w 0x14a429788068d17 0x1aae0cb88568d4f 0x222c53f89450871 0xdfc1fd83f700ca)) (q (w 0x1ab600280cd06fa 0x278a35ec4d71135 0x148435e46e3803a 0x2c44c3888c8e03) (w 0x7641368219052e 0x6d412688990502 0x7fc0ec4721800a 0x1c860da87210e4b))) (q (q (w 0x934390802304d9 0x76c390c2750ef6 0x135c0da85250e53 0x13642a5872d832e) (w 0x13642a587208e6b 0x135c0da852503b6 0x18dc0be85a68e43 0xd441a780f504ee)) (q (w 0x1dec2278451104e 0xc8439cc00504ea 0x108421c8421063e 0x1d060cd826c8e7b) (w 0x286a3a2c4211129 0x6d42914749800a 0x1d3e14b89ea8e9b 0x86c10c88db0a09)))) (q (q (q (w 0xf427683428eab 0xd3c28144ed949e 0xdf420f87c08eb3 0x202c4d547bb889e) (w 0x12540ba84d28f83 0x1b520bac6230832 0x10e242dc10b0202 0x1d24446c3a108ea)) (q (w 0xa0244dc0050c6e 0x10e2454c0f504aa 0x33a46dc48511aa 0x238600286270c82) (w 0x10120fec1fd0339 0x19740ce492f846a 0x10040a984ce926b 0x3f438549438906))) (q (q (w 0x154c46c49458206 0x1b9246cc5d90a3a 0x1bec00c8015003a 0x3d407b88e09303) (w 0x9f402480fa9307 0xcdc03b49ab84fe 0x26be2fb860a80ef 0xdf24dbc6a306b5)) (q (w 0x16fc22449d78a5a 0xeec26549df8b5a 0x1446849e3899a 0x240e002890291a3) (w 0x189a498c0051261 0x140064627800a 0x18ae002862a801b 0x18da445c0051115))))))) (q (q (q (q (q (q (w 0x143164637800a 0x18ce00286328c5b 0x19e233bc0050ced 0x143394679800a) (w 0x18c600286308ce7 0x7ba337c0050cdd 0x144e441ef800a 0x216600288589393)) (q (w 0x19ea4dec0051379 0x144b2467b800a 0x286e0028a7a92cb 0x2a02516c00514fd) (w 0xfdc42c4005800a 0x34c06f87c4945f 0x29962a1887c94bf 0x1b42536c6330ced))) (q (q (w 0x8242c946d18c5a 0x189c31d4a7b8422 0x5400c870a8c77 0xe8253fc801003a) (w 0x2a1e1ed8a818c6e 0x2a2623d826b087d 0x2a2e0dc82cd1131 0x4fe09f81430281)) (q (w 0x134a0a1c19704d9 0x1ae42454a9182f2 0x28b40be46b98ce2 0x212a54ac34f06a2) (w 0x7bc16b484b8c56 0xb5e05888e083df 0x15c254bc3f71115 0xc64540421b8436)))) (q (q (q (w 0x21a421c80c90186 0x2a661a8834b0842 0x2a6e19b80e70885 0xa6e2dd85c10535) (w 0x15442a984190b1d 0x13c434b84f2953b 0x1a5e2aa85510752 0x296254fc1ad0a39)) (q (w 0x15542a885cd0a72 0x2a86029836e94b3 0x1452551c06b03bd 0x65c0ef4aa58a6a) (w 0x145402e8512954f 0x2aae2aa85531553 0x2ab6354869f06b5 0x3843f388690e35))) (q (q (w 0x9f2557c0bf01d2 0x17c439e4ab1836a 0x2ace0da81dc8e7b 0x13c2558c24d1561) (w 0x15542a883350b9a 0x13cc1478a7c956b 0x7cc2e38541118e 0x133a147c5550aa2)) (q (w 0x29fc38d815308fa 0x1f9c1d983a9075e 0x23f60c688fc918f 0x2a74463849b0281) (w 0x1a5c53e827107ea 0x154c0f984f30b1e 0x15542a883b30752 0x6d4144878c8d2f))))) (q (q (q (q (w 0x1f5c03581dd118f 0x23434b8543156f 0xecc1d7898103e6 0x2a8c3eb46978752) (w 0x13c427c8543031a 0x15542a886971547 0xea41d983af1302 0x15441168aa28d2f)) (q (w 0xebc12389810aaa 0x1a3a551c3a90766 0x1e344e1811b0226 0xdfc0da8349069e) (w 0xecc1d783a903ba 0xcd419f87d700d6 0xbf434b8aa3062e 0x91c4c0822d05fe))) (q (q (w 0x14a41d483b3075e 0x131a17ec28f1036 0xfd453f869788f6 0x154c2a1858f153a) (w 0x15441d983af0752 0x17343f382ff156e 0xa3c40d852905fa 0xea411682471302)) (q (w 0xa3e40583b3075e 0x65c17ec28d0ee5 0x76254ec22d03b2 0x14941168197118e) (w 0x185a147c2fd051e 0x18dc4db42fd8bb2 0x26de33c89ba918f 0x2a9a01dc03b0681)))) (q (q (q (w 0x14d43eb87c100d6 0xebc1d4851f0a7a 0x16a427949bb8766 0x6340cb85151016) (w 0x2a8e0ee81df035a 0x1544116853300d6 0xa4c40d82471302 0xecc2aa828f1026)) (q (w 0x2a9e2a983a9075e 0x15542a885531545 0x13cc53e84f09547 0x15542a881f314fb) (w 0xe1417f858e956f 0x1f9a17fc5510aa6 0x2fc17f84471076 0x26643fa81cd10ae))) (q (q (w 0x154c2aa8aa70fae 0x2a741a4828f1026 0x17843c68ab70f82 0x145428b85a90b6e) (w 0xecc2aa8aa304ce 0x204c2a983a9075e 0x185217fc22d051e 0x16a44cccaab0512)) (q (w 0x6340cb880b09e6 0x8b417f81ad03b2 0xa3c409855103ee 0x266428a42ff8aaa) (w 0x14bc4058ab70b52 0x206c13381f705fe 0x155414788130526 0x10a42d342ff8aa6)))))) (q (q (q (q (q (w 0x91c4dd89809333 0xecc1d783a9045a 0xa3e17f828f1026 0x77217fc0f508a1) (w 0xa3c3b9498180d6 0xc7c405428f851a 0x187c20e858e9377 0x15442a980bb1002)) (q (w 0xab43b94a9d8aaa 0x2a9e14787a51547 0x10842e285d10fcd 0x2ae62aa8557083e) (w 0x185455dc287154d 0x155428a81f71556 0x27843c64abd8aa6 0x1e9455e85e1157f))) (q (q (w 0x10742c7861b103e 0xa3c12485530aa2 0x1dca55ec1f703e6 0x96455c4ac1850e) (w 0x177c2614ac38ee6 0xebc2a9851314ea 0x2b1655e85550766 0xecc1d7844d0985)) (q (w 0xdb45344ac7957a 0x154c56387f50bbe 0x29a6562855503ee 0x2adc27a85cd0075) (w 0xa1c3b981971016 0x63408681650242 0x14cc0ee81d900c2 0x15441d483630fae)))) (q (q (q (w 0x92454e881b045a 0x2b1414781f703e6 0x29a42f08515035a 0xebc26185530aaa) (w 0x2b0a01dcabd0766 0x202c29781d9032e 0x113c21087e714b2 0x206c1d7844d06de)) (q (w 0x6b45558349153a 0x154c2aa85d90a2a 0x37c069831094d3 0x1c6a55ec16d0242) (w 0x1840868abd0566 0xd8c3eb853303ba 0x6b430a8a690fea 0xec2ec85151556))) (q (q (w 0x154c54e881b158a 0x1e9411685550ea6 0x7dc14781f30492 0xa3c15987a48077) (w 0x2a761438aa294d3 0x121c3544ac38f4a 0x151c31688e108ee 0xb1c40f4ac58f7a)) (q (w 0x9540d6827f11b2 0x1d4c0f988a901ea 0x2b12563c55503f2 0x10e41a58ac7055a) (w 0xc7c210883b087a 0x482562c06900ca 0x29a438d816d01c2 0x7dc14781f30492))))) (q (q (q (q (w 0x1640cb877314d3 0x14740d6861503b2 0x18456287f50bbe 0x147c11685550aa6) (w 0x1e343d2853d0fae 0xec29a880b1576 0x9ca02cc1f7051e 0x16a42dc843d017e)) (q (w 0x16d428e87731116 0x6340cc819707b6 0xdfc1c181ad0366 0x154c02c81dd03be) (w 0x8b43de85550a8e 0xc7c55d878d0a3e 0x14d4405853d0fae 0x16c53440598076))) (q (q (w 0xd2418f837f00c2 0x1f5c29a880b00b2 0x1dcc01d851f0a7a 0x16614787a5055a) (w 0x1fd402dc349089d 0x6bc02f8859084e 0x1a3c34283f7035a 0x28403f84c704fa)) (q (w 0x1fd4400824b08da 0x26d406e813d0272 0x5240a684bf0966 0xbf415f814b028a) (w 0x1ef42a385530aae 0x14f43eb851f0492 0x3bc15082b10ba2 0xab43b982b30e36)))) (q (q (q (w 0x2aec3c680590fce 0xec2c685351016 0xa3c3d281f703e6 0xec4f0881e8077) (w 0xa3c3d28abb0f1a 0x166070871a8077 0x28616384bf103d 0x207c25984cd1001)) (q (w 0x139a0a5c2c705ea 0x1f5a0a6c203040e 0x1484293880b156a 0x20be41788228d0b) (w 0xe4a4dac61f1001 0x11b43d84a6980f6 0x2a7654e878c956b 0x17342794abb836a))) (q (q (w 0x1e944f08a9c958b 0x21da564c28f158f 0x2a8a565c1b512f6 0x65c405425984b2) (w 0xa3c12c87a4959b 0x2b3e315885084b3 0x16c43b98ab71599 0xa1255bc285050e)) (q (w 0x1774176810504b2 0x163a12ccac9103e 0x154c20e8acd8c36 0xd3c428441d8aa2) (w 0x168c12a85070c56 0x1ef415f828304fa 0x168e3c6803b1026 0x1fd2428c34f1209))))))))) (q (q (q (q (q (q (q (q (w 0x1e340da8851097e 0xec409852904b2 0x21c212ccac9103e 0x1dcc079871b01c2) (w 0x2264141815102aa 0x1e9411680a105f2 0x18ec0364905851e 0x18ee14180f700db)) (q (w 0x24361ab80f71219 0x24143fa88a900da 0xec409809b0f7a 0x2ada482c0250fae) (w 0x1e342ee82ed020a 0x8b40ec81dd120a 0xec409852904b2 0x2b2440f841d1002))) (q (q (w 0xa3c0fb81f30492 0xec40987a51576 0x1a5c3f34259851e 0x163c1fa85d3107e) (w 0x206c2a985510c32 0x207c20e880104b2 0x7dc0f982491592 0x1a42d14259851e)) (q (w 0x1e340da8ab300ca 0xec409822d05da 0x168e0da8850883b 0x176c2ee87f50f1a) (w 0x10742a985570c2e 0x96428f803b1026 0x2acc48281d8883b 0x17742e9c78d036a)))) (q (q (q (w 0x7dc0f98249045a 0x176e147803b1026 0x176c30b82ed0ba5 0x155c0f98249083a) (w 0xa3c11681f70aa6 0x96428f803b1026 0x1660aa8058883b 0x96612c858d0839)) (q (w 0x10762f984750c0d 0x174e0da897b04f9 0x96612c84b31001 0x1e9401d88871025) (w 0x2a7412c881f051e 0x48212cc28f0f4a 0x212a2edc45b1422 0x1440e54905818a))) (q (q (w 0x72402e811a92f7 0x6b44284a9d8396 0x113a55bc52704b2 0x2adc3eb4abb8b42) (w 0x1fd255bc03b1026 0xec0fb8ab7153a 0x1c045604ab784b2 0xe3c18b83351016)) (q (w 0x92420d81c912f6 0x2adc0e5805d03e6 0x204c147825903ee 0x19e436c42498076) (w 0x13e42e78aa28e03 0x764007818d0682 0x15441d481f70396 0x9640d6822d0aaa))))) (q (q (q (q (w 0x1f5c293828f0f4a 0x72e124803b1026 0x15442e7888309e5 0x9640d6822d0aaa) (w 0x14a40e58543154e 0x22920e5c03b1026 0x148412c81ad045a 0xec40981cb1016)) (q (w 0x1dcc14381c88397 0x96401d81f70396 0x7dc14581c88397 0x72c40d803b04b2) (w 0x15442a985908077 0x92631081cb8076 0x1dcc0da88a711c5 0x204c14582910f1a))) (q (q (w 0x72c2aa85530176 0x72c4da82490f4a 0x92623889028397 0x1d6212cc1830fcd) (w 0x10e2147c8230b42 0xc8c27445918842 0x2ac43c646218332 0x204c14582910ee6)) (q (w 0x207c30b82bf0a76 0x155c0e585eb0bce 0x2ac440945e78aa6 0x72c2f382c70a76) (w 0xa443b982930f4a 0x131a0e5c28b0f1a 0x15ac30545e788e2 0x220e23a89ca8bd7)))) (q (q (q (w 0x109c22748a7863e 0x1b1a4bdc34f11c7 0x14040ed49b58c62 0x64c11981de8a03) (w 0x101635884049547 0x10bc130810f11f1 0x66419384e88d63 0x6dc1ab823891f3)) (q (w 0x296652c880a954f 0x2ade33981b30c59 0x17742a985571169 0x29643eb48b5903e) (w 0x86e41e821a94b3 0x77407b80250c59 0x236a41ec8a903b2 0xa1c55f4ac18842))) (q (q (w 0x26ec1bf4abf8f4a 0xa3455f49bb8a6a 0x2b262f08284957f 0x77a568c0ed11e9) (w 0x18cc0308677115a 0x9ac06280cd0242 0x22b63de8547017e 0xb427d80f51051)) (q (w 0x1ef42a3885710c6 0x108454182a5056e 0x8741404ad3849a 0x18cc079867704fe) (w 0x2b4c06280cd115a 0x1ef42a384211506 0x22b615282b7049a 0x1a3c569c06f0c71)))))) (q (q (q (q (q (w 0x5040938037011a 0x12540718443027a 0x22b43f3408d83e6 0x5e415c871b011a) (w 0xa243c68abf0ee6 0x23425687f4811b 0x1452046c801158e 0x2acc40988d90712)) (q (w 0x7cc03d86fb046e 0x15540fc87530aa6 0x23f440548ad80c2 0xd3c29181db06fe) (w 0x2a8428e8813036a 0xebc2a988ad0fae 0x18422685550aa2 0x234259881e8a47))) (q (q (w 0x14cc40d408d9002 0x154c54648ad8396 0x147c400803b0aa2 0x23445687d7011a) (w 0x13340ab86fa811b 0x200604683f50836 0xecc1d784c50985 0xe02456c08d089a)) (q (w 0x187456148fd80d6 0x22d64568609116a 0x176413989fd1025 0x1e3445685a90b72) (w 0x20044c249fd916a 0x200601d85510aa6 0x15c2c5c58b0155 0x236428a852306de)))) (q (q (q (w 0x7e43a9855303e6 0x113401d8555075e 0x22b42ec88b50f1a 0x2aac02a858a83f3) (w 0x20040fc861500a2 0x22b401d81f70bb2 0x1ec0554055916a 0xfe40a387d70df6)) (q (w 0x11c442c813d07ee 0xfd426589e308da 0x151c16282f50296 0x22d43c6803b0f7a) (w 0xac4150808d155e 0x52e159871b02ba 0x2ae43f388971015 0x2342d885d10b9e))) (q (q (w 0x131c236813c83f3 0x165417e83f50292 0x20043eb81f900aa 0xec2a885530aae) (w 0x5740468aaf115a 0x764012863a8293 0x6d455988a910a2 0x1bec4fe81491026)) (q (w 0x1e343de815705ee 0x1c6c0468aaf116a 0x28320a4c14b0566 0x15422788130b42) (w 0x1bec2e8859507b6 0x1f9c1fa847110b2 0x132c4f18237045e 0x52417c89f1099a))))) (q (q (q (q (w 0x1ef42a885470aa6 0xac4150808d0076 0x52c159871b02ba 0x11fc1ff40558ee6) (w 0xa3402a87a48293 0x3dc31640558ee6 0x7e613382948297 0x15645a81cb00aa)) (q (w 0xec1ffc16712c1 0x243202ac055115a 0x88428241bb8376 0x3643474523843a) (w 0x26ac006864c8aaf 0x1a3c480871a8b17 0x1cc03c81530132 0x7dc43881210df6))) (q (q (w 0x2660a8808d075e 0x195c16582cd0cdd 0x1c6c23e87e683ef 0xd244dd43af8996) (w 0x204c2ef851d0a2a 0x15542a981ad036a 0x1c6a31dc0550fea 0x2340a8816f11ce)) (q (w 0x38402c83ae8ea7 0x251a02cc08d01d2 0x6b40da88130bbe 0x2321d7c5550aa6) (w 0x21c437d480193e2 0x225e046815102ae 0x132c400846d04b1 0x1dcc02c808d112e)))) (q (q (q (w 0x50455a80ac84b3 0x1c6c06c868f00fe 0x1bec1b6815102aa 0x1ac2ef851d05f2) (w 0x18ec409806103a2 0x15542a981ad036a 0x1e34050808d0076 0x16402a87f5050e)) (q (w 0x1940348ace83a3 0x95440082f703ba 0x1ef40e8828304fa 0x1dcc143878d0142) (w 0x155a050c0550fea 0x1c6c37d803300de 0x5440aa81570242 0x247c0c1846d0996))) (q (q (w 0x9643eb80a10fce 0x16404680550fea 0x1543fa81070ee6 0x23da02cc7a5055a) (w 0xc8421f40a184c2 0x966146805883a3 0xe3a130c28900b1 0x2a24263831707ea)) (q (w 0x34c347836508f6 0x23408f80550fea 0x1c6a2abc2590ee6 0x37c2ab47a58572) (w 0x93405f826d0f4a 0x2a5a2abc2590ee6 0x2a24263843b0632 0x151c2ab87d708f6))))))) (q (q (q (q (q (q (w 0x1a3c02081950f7a 0x9b43d280df01a6 0x1dcc046824d017e 0x2644f8455784b2) (w 0x1fd41d78899057e 0x9843c6855700aa 0x26612c8773011a 0x17c450d842308bd)) (q (w 0xfdc091861d103e 0x1c6c263813d07f6 0xae423d82b70936 0xecc1d482bf0606) (w 0x131401d87bd0a8e 0x2343a98557086a 0x48e02c82590ee6 0x1ab421b837b098d))) (q (q (w 0x177c28e88570692 0x6b431d8813039a 0x1f5c09188991562 0x15542a385530132) (w 0x1e3402a87f50f7a 0x9643b9808d04c2 0x694532880a8133 0x7cc05f80e70d56)) (q (w 0x1ca2091c7730aaa 0x202c0f9c19709ae 0x1e341d78123148a 0x151c42188130512) (w 0x2643f3842b00b2 0x9643b980550fea 0x1dcc07187a48247 0x53c04f813884c3)))) (q (q (q (w 0x1d417d868f024e 0x100437d859500de 0x48423684c707ea 0xae438d816f0d5e) (w 0x154c09187d704c2 0x164046803b0aa2 0x1f9c21582590ee6 0x41c02a87f50132)) (q (w 0x210202ac0550fea 0x294202cc895063e 0x334316409982ae 0x164c1fa8696813f) (w 0x147c01d85510aa6 0x296201dc08d00aa 0x1a14409852f0a66 0x72c40d803b0fce))) (q (q (w 0x77201dc0550a3e 0x1361ad8047009a 0x113c02ac04b05ad 0x2363c984211052) (w 0xbe2091c02d03bd 0xd5c22941cb826e 0x7b412b85a684b3 0xcac44641ed8a9e)) (q (w 0x11742d342578d36 0xbee1ef89fe84c3 0x229c1ad4357889e 0xea631b86a30742) (w 0x1364454854b1501 0x85c0de43af836a 0x255a1d9c1db03be 0xb4a2a3c48f092e))))) (q (q (q (q (w 0x7840de45518d0e 0xecc0fe819d03ba 0x1556163860c8aa7 0x18cc33286610aa5) (w 0x7f40ed45578c56 0x231c33081b51566 0x7f40ee463b8c66 0xde43a441fd83b6)) (q (w 0xab43d14685804e 0x264c1ef88588d1f 0x209c110830913fe 0x1a844e746ad93fe) (w 0xa1c3bc46a186b6 0x1bee0c981d88d5f 0xd6a38dc2870f09 0x18dc34f80b512fe))) (q (q (w 0x17c41ef83a10d52 0x1e4c23a804b13fe 0x20a4227843b077e 0x108421e831f064e) (w 0x14f420c838c8e53 0x1dce30185a68ea7 0xd541d08637016a 0x205a3c6c04b09ae)) (q (w 0x137418b87b30ea6 0x1ef6143877e8f4b 0x21543a981710e2d 0x1e343d287bd0c36) (w 0xc5c23687930842 0xc7c1938349077e 0xd5425987a48faf 0x1f5c07a86370742)))) (q (q (q (w 0x12c1a483bf0f26 0xc9c4148421089e 0x1f5e25987768f4b 0xe323d2c4750f4a) (w 0x14f425c8a7f0822 0x1e3455687fd07b2 0x21a43d287cf100a 0xc5c3c9872908ea)) (q (w 0x12c1a4843b077e 0xc7c1938829089e 0x231a394c421087a 0x2d400681ed075e) (w 0xe741cf854d0b4e 0xc9c18f87290a9e 0x10ec21e83bf0f26 0x20a4210844f0096))) (q (q (w 0x19743338552801b 0x154a0f6c6710d52 0x1a541bc834f0e72 0xe8433686630be2) (w 0xb42808aac873b 0xf7c1ce8321004e 0x154a338c47513fe 0x5fc0be865d0cda)) (q (w 0xefc3c986708aa7 0x20a4210844f0096 0x169c22e81ec8ce3 0x7b62ab80b50aa6) (w 0x1176354864b01f1 0x1f6a2a9c63501f1 0x29e231ac8170ea6 0x1f3c40287fd0a72)))))) (q (q (q (q (q (w 0x1abc3af47298ff6 0x1ce60ce81d88d5f 0x2d4348817f0ee5 0x1a543a4832b06aa) (w 0x21623b9c04b077e 0x19ba3c6c4750542 0xd541d986650542 0x76c10b82330f1a)) (q (w 0xefc013802d03be 0xde41a781ec8f1b 0x1abc3c687730696 0x11d402583bf0842) (w 0x6d4448874883db 0x2a023b9c685069e 0x18d23c6c3210696 0x76c0d687290966))) (q (q (w 0x1dcc3c68749005a 0x11d40f680f50d0a 0xefc18b87930ce2 0x12c1a4843b087a) (w 0x344148421089e 0x18d6144875c83db 0x14041ad4671851a 0xe7434f8321005a)) (q (w 0x12c4ff83df0d52 0xc864148421089e 0xd6e14687d70ed5 0x11d41df87930642) (w 0x1a1407a86708643 0xefc3c981ed0642 0x113c025843b087a 0x7b600688290842)))) (q (q (q (w 0xa1c0ed82790f15 0x1c640708273031a 0x92c2e7882910d2 0x153c210854d0b4e) (w 0x20242d380b50d0a 0x7b42a7854d0ee2 0x10f41df8793001a 0x1084227804b0876)) (q (w 0x6c442c400d9052 0x1bec33941ed86aa 0x48e01381228643 0x108421d847b0019) (w 0xe760e28518801b 0x32423b84871501 0x121e01189a888ef 0x1224413808d04f6))) (q (q (w 0x3441482870ef2 0x1a16064884a8a03 0x1a7e011802903bd 0x11d4356808d0466) (w 0x14044cb8489090a 0x1406210844f001a 0x2c434f85531379 0x1ea22a9c84b0096)) (q (w 0xe0a37dc79d0966 0x1dfc202c34b080a 0x1c1c0b8861b10aa 0xa1c3c587910f0a) (w 0x1a7c11b848508ea 0x11b43c9808d0046 0x1a14210844f086e 0x113c02580b10f26))))) (q (q (q (q (w 0x1f6a3d2c8290842 0x121423a84051492 0x169a3f3c81d0dfe 0x29e23fac54f0a9a) (w 0x1ff43e788018a7a 0x11d43fa84050966 0x9e40da87e7090a 0x1a7c0ed8237035a)) (q (w 0x1e4c04680230052 0x20a40798437017e 0x1e94210844f0692 0x140437d8489080b) (w 0x10de133828d001a 0x1406227804b1095 0xe6c2fb85710c25 0xb1c4de81ca8fcf))) (q (q (w 0xe82405c993132e 0x88433948138632 0x27fc41382a70576 0x20a421085009037) (w 0x1e8c40d45018f26 0x18b416b85011016 0x10dc21c802b0c66 0x1e4c133800d0162)) (q (w 0x20a4210844f0096 0x14061188672886f 0x1f9a21bc28d086d 0x7f43c681af04f6) (w 0x1b6418f8319069e 0x12c31986610c6e 0x7f64148421089e 0x1e4c405c0cd1209)))) (q (q (q (w 0x12c3c985529037 0xa522a9c9970162 0x1d7c2a9881f84ea 0x10dc2f2800d0ee2) (w 0x154e4148421089e 0x1f9a420c7931095 0x13ec3c681e90596 0x63c36c87490ee6)) (q (w 0x3d442b8637032e 0x20a4227804b049a 0x108421d843d077e 0xac18f85568ee7) (w 0x6d41ef85708aaf 0x94c2fc827d0c26 0xe320f4c1e90596 0x7f2309c4190a86))) (q (q (w 0x7f6210844f06f2 0x1dce42b81950ee5 0x1f9e1bc834f0765 0x77c04ec09d00d9) (w 0x9340c784fa9097 0x2236144878489f7 0x121c31b83a902f9 0x9ec13b85a709fe)) (q (w 0x27fc46d83df0c6a 0x2c42a985f1104e 0x10dc3c9800d0ee2 0x20a4210844f0096) (w 0x11d415286ac8753 0x10f41df844f031e 0x1ab221bc4210876 0x9b41278475056e)))))))) (q (q (q (q (q (q (q (w 0x10f41df844f086e 0x1e4c40584210876 0x20a4210844f0096 0xadc1668672886f) (w 0x24c02f44ff904e 0x1b640f484fe80bf 0x1dcc0668a2d0c5a 0x264c21b81e981ea)) (q (w 0x20a4227804b0752 0x1a121d4c7930842 0xeca21bc0b10f26 0x193433a8669104a) (w 0x199c1d944ff8c92 0x7b60ed867303da 0x11bc23c84ff01f1 0x8c01580290872))) (q (q (w 0x264c3c98437011a 0x2c4210844f0096 0xee420144379052 0x131c0a981fd07b6) (w 0x11f447386b70872 0x264c3c982d70c6e 0x2c4210844f0096 0x86a0fec4371052)) (q (w 0x6d423c861107be 0x76c21c846f04f6 0x8c01580290d3e 0x1e4c006843703fa) (w 0x264c210844f1052 0xa5c30741fd8752 0x202c41a421b8bf2 0x1084227804b0f26)))) (q (q (q (w 0x7f40f482d79052 0x113c02589930f26 0x7a61d488290842 0x14d42ba84db14e9) (w 0x1d2423a878c83fb 0xefc3c98195032e 0x1d24302850c8753 0xefc31586650fce)) (q (w 0x113c025843b087a 0x7b221bc8290842 0x77c0ff821708ea 0x93c21b802703b6) (w 0xefc3c983a904da 0x113c025843b087a 0x2a0f6c8290842 0xd2c1a7824f8d4a))) (q (q (w 0x1a441aa817e8753 0x169c1d4832b0d2a 0x1e420bfc3bf0c06 0x11d40bf43a98512) (w 0x9b40cb87930842 0x10f40f6800304a2 0xe210844f0876 0xc3c582890d1d)) (q (w 0x5c442a4003801a 0x7b61d487a882ff 0x10de24284750d51 0x1e8a11ac2350a01) (w 0x1b40ed44798512 0x18b43398235042e 0xde42ab42178f26 0x19c435744ff869e))))) (q (q (q (q (w 0x1e5c3a987a08a03 0x1d4c3b745538f3a 0x155e18b876b119e 0x76204ec09d03b9) (w 0x180e3c98931042e 0x113c025881b0005 0x19aa308c8290842 0xe0c1d982370776)) (q (w 0x23401180290d3e 0x10e43d2877108ee 0x10841a5834f09fe 0x2c442043b38f26) (w 0x1084227804b09ff 0x292437346359052 0x10e411b87a50eca 0xecc31a802b0d3e))) (q (q (w 0x2c407980bf03d2 0x1084227804b0006 0x272001c6111052 0x19b40de409d8f26) (w 0x6f61a5834f0742 0xe00186110a01 0xefc3c6800b04c1 0x215c21d843d032e)) (q (w 0xd3c210824d0fea 0xece0d7867284c3 0xefc3a4450183b2 0x215a21ec43b087a) (w 0x10f2308c0cd032a 0x18cc21086ab04c2 0x26f428042618c22 0x10e221ec2a9053a)))) (q (q (q (w 0x169c21b85f31026 0x108412687f5152a 0x10dc44a45018696 0x9343fa834b0a02) (w 0x184431686370842 0x140607a80f704c2 0x27231ac7931095 0x169c03e85f50766)) (q (w 0x2a14005839707c2 0x1a8c31987f5118e 0x1e4c316863d0c6e 0xa9415b82170c06) (w 0x1fd4156815b04d6 0x18b432c8421049a 0x18d2005c0cb0f26 0xa940ad83e1042e))) (q (q (w 0xadc4638a8500fa 0x65c390830d087a 0x98406585010016 0x18cc351863d0cb2) (w 0x1fd430886370c5a 0x3d43c98421049a 0x26c423b400b81ee 0x19ca03ec31f112a)) (q (w 0x94c13b82790446 0x56e2b984d8813b 0x88e13e82990b4d 0xebc09ac5f30269) (w 0x155a130c44f118e 0x9841aa8553051a 0x3dc07a844f0692 0x146c26e87931052)))))) (q (q (q (q (q (w 0x2342448439062e 0x1d3c11a42618842 0x231c31d81b500da 0x1e4c3168749072e) (w 0x1224210813484ef 0x6d415d8738826b 0x1d2413b8397009a 0x10e44b581351532)) (q (w 0x2c006808d0912 0x18dc3518421089e 0x1e4c07a86330cc2 0x136001882901ee) (w 0x1f6210834b00f9 0x9ec16282c10641 0x1f431682610396 0x1e4c07b848912d6))) (q (q (w 0x113c046882901ea 0x237c13e41cb8842 0x6bc10c84e304c3 0x8d44de867b042e) (w 0x25ac15381cb03fe 0x13403e84890872 0x1e4c046862d0c66 0x2c00680f701ea)) (q (w 0xc4148421089e 0x17d44978678809b 0xe8433a85a70d66 0xeec21b847502f6) (w 0x1a7c3c9834b0706 0x6d40d7802b0872 0x8c0ed82790fea 0x2c006804d0052)))) (q (q (q (w 0x10840018829089e 0x10143eb872880fb 0x72e210844f0692 0x1f40e5835b0df5) (w 0x76c0da81ad0192 0xac21c80290046 0x113c005800d009a 0x108400181e91052)) (q (w 0x1084302843880fb 0x134015807d12ea 0x20a4227800b001a 0x10e2001c4210006) (w 0x1084227847b06ee 0xf6c1dc82568017 0x25ac26380cd145a 0x2c23d843b0872))) (q (q (w 0x1084414844f0096 0xa005c0030f26 0xac27f404d88f6 0x54c036407d8096) (w 0xe5c1dc863b0992 0x1f41bb87930e92 0x113c015804b011a 0x108441480b10872)) (q (w 0x134005800d0006 0x113c01580548017 0x1e4c21088290872 0x2a141528602809b) (w 0x1f2444a84c70aba 0x28b406286a308f6 0x113c02581e7019a 0x10840cb882912f2))))) (q (q (q (q (w 0x15600580030f26 0x131c1938135150d 0xc344b58439009a 0x2c4227804b08f6) (w 0xc3c984211052 0xe02a800d0016 0xbf2005c03514e1 0xf042af400d8aea)) (q (w 0x136c2ba8aa4809b 0xa243af40558bb2 0x202402a881c80db 0x14d4278407d9022) (w 0x4d607a894a811b 0x1db43bb80550edd 0x7a614687a88397 0x1dda10bc5e50529))) (q (q (w 0x136c04641e983d2 0x7ee01d81fa811b 0xb6211ac03b10d5 0xec45c42578076) (w 0x5601d801484ef 0x6211dc03b0475 0xec00e40198076 0xa6601d87aa803b)) (q (w 0xb6a11ec03b0479 0xec12142d98076 0xb6e01d853e8487 0x1b8a190c03b13ed) (w 0x94c111403b8076 0x1d6c02a874a8447 0x1ff2193c1870e8e 0x8b40ec435b80aa)))) (q (q (q (w 0x1c6c3b54377831a 0xece00a8726875f 0x24ea1f0c2c50ced 0x1a02202c21f043a) (w 0x7436e44378c62 0x6436f443d802a 0x2a0a23bc015003a 0x641d944c9849a)) (q (w 0x10c1c04501803a 0xbbe17781fa8a37 0x5f229fc07f007d 0xaa433b45538cf2) (w 0xd44229429d853a 0x5a438942a981ee 0x594370445382ba 0x5c4384455782ba))) (q (q (w 0xb9c0fd45f582f2 0x16c448742e785d6 0x12e4260895685d7 0x18ee04a884c8c6b) (w 0x10f22f9c5f308bd 0x8842b8443d8032 0x3140668a6c8ae3 0xeee1dd837c8c7b)) (q (w 0x146232cc2b30e39 0x81c21b43ef87de 0x1f12332c2210cc3 0x1d8a333c0fd0206) (w 0x25040fd448f891e 0x19ae0ab88d68cd3 0x1d8a336c4b10ec5 0xef41be46718972))))))) (q (q (q (q (q (q (w 0x1a0607e86dc8ceb 0x132a342c47b0e79 0x3f436046ad82ae 0x1b8e07e87268d6f) (w 0x225237dc47b0e89 0x27843bb471b88da 0x1ca61fa888e8e43 0x13d2247c497091d)) (q (w 0x19c239cc5610662 0x15a428b46718982 0x1d4e1a88a808e7b 0x1b52340c1030d01) (w 0xe3a3b9c10301fa 0x8744b2478d87e2 0x157a3d5c2810f4b 0x10543b147d7936a))) (q (q (w 0x1f9e26985bd094e 0x71a207c40f12ad 0xd2439e480b8b5a 0xf8616083e08e7b) (w 0x1b4a409c4010701 0x10f240dc0fd0206 0x1c7a21ec4b90982 0x65427d48258196)) (q (w 0x96607b825889f7 0x249202bc05706dd 0xa2c3bc484b8802 0x139a447c29310d7) (w 0x1d7a44bc4d7032e 0x2592456c2930522 0xa4c3d148b5835e 0x231e2bb85169173)))) (q (q (q (w 0x114246bc34906fd 0x14bc40748d981ee 0x2416297876c9203 0x1b0a486c3610a2d) (w 0x249600e80150032 0x18aa497c361118d 0x15dc4ad49318042 0x8fc45b49418aea)) (q (w 0x251e2bb8a38916f 0x262a44bc525112d 0xb1c558494b8a4a 0x29f410484f292eb) (w 0x182c161890292ff 0xba417749858c1e 0xbbe29a8a2085d3 0xa724c5c3f90999))) (q (q (w 0xa2c3c2429d8c66 0x12e426089249353 0x7062c081c0924b 0x1f12032c06503b9) (w 0x38c539458180de 0x1a0608286809363 0x24ba39cc5430e71 0x171c29b492f8a7a)) (q (w 0x1af629286bc8a6f 0x251a4dac5e11381 0xc2c44549478a7a 0x23863c988e09117) (w 0x2aca3a4c3070e91 0x14bc0ec49bb8a52 0x1a5618386949383 0x1d524e7c3091559))))) (q (q (q (q (w 0xd440de47558372 0xd464c988d0837b 0x23c244dc88b1135 0xc240de48d181a6) (w 0xc26253866c837b 0x1dda1c9c0730725 0x32c38a466d904a 0xa6400e83b2904b)) (q (w 0x205a14cc4af094a 0xf141a043b38a52 0x14843a54385870a 0x15d449044a58e8e) (w 0x24860c3818b0eb6 0x23da371c1030dc5 0xe422149f7885e 0x8ee11d80a893fb))) (q (q (w 0x288626d853910f9 0x28e604b83e90155 0xa7e14f82af0ced 0xabe21385f708bd) (w 0x117e15182b50ced 0x77a2fbc0db11e1 0x7418748f1846e 0xcfc19d83b50032)) (q (w 0xe0418d875294a3 0x63c00247538706 0x1613a877b049a 0x3420c7c42708a1) (w 0x3463c986270c82 0x114217fc42905fd 0x13fe06884ff0852 0x190616681af1131)))) (q (q (q (w 0x13ea52cc093014d 0x9344ac885705fe 0x29c6144879c94db 0x117c06080c70c65) (w 0x29ce14987a888bf 0x28ca063c0c70e81 0xfb41b74a75849a 0x248428e853d14f3)) (q (w 0x29f600b81870316 0x53a540c52b0b45 0x21e604a8a3910f2 0x2a0e0cb853103bd) (w 0x23f2543c28d0eed 0xc5c38148fd8802 0x188629886209513 0x1122546c34f102d))) (q (q (w 0xed41894a958b6e 0x7ce0da81f2952f 0x7ca54cc2cb0ced 0x1e5a550c19712f2) (w 0x2aae3bf8aa58512 0x12061fd8481099d 0x23c214fc9c5053d 0x10bc50b48f180d6)) (q (w 0x271654d84450242 0x110c08180fd061d 0x7ea4e2ca9b138a 0xbfc068423f847e) (w 0x2abe03d838e955b 0x207255ac07b0729 0x15c43054ab99326 0x114402589ce8ae3)))))) (q (q (q (q (q (w 0x38c2214abf889e 0x2b1e31386909587 0x1c9a3dec7bd0ec9 0x3d40a54ad581ce) (w 0xdf4013832c8297 0x10245334ad78702 0x9401384ea95b3 0x1e84290879e95b7)) (q (w 0x205c29387da95bb 0x1dbc293876495bf 0x2b8e1c3844695c3 0x290a420c4291081) (w 0x4541424a4381ce 0x2b9e028828495cb 0x2b9256cc07b15b1 0x14b439b4ae5838a))) (q (q (w 0x242c1bf4ae98e8e 0x2bae14987969217 0x1e3a576c45f0285 0xb2c3074aef8512) (w 0x119424d45f98bf2 0x126e086884288cb 0x26d428988b303f5 0xbf42dd85fb0bfa)) (q (w 0xb7c30e857505b2 0x11ec1f287e485bf 0x25e22fec96b08da 0x2212459c809032e) (w 0x140a405c80b0a76 0x1a3c3b849798a52 0x26d63c582870512 0x15342a585290a09)))) (q (q (q (w 0x24de2bb893695e3 0xe8c208858314f5 0x940ec458383e2 0xa4c159875e804b) (w 0x2ade0d78ab694f7 0x290e2218a430881 0x24aa505cabb1415 0x16ac17541b98372)) (q (w 0x16cc2dc890e85d7 0x243e14487808b67 0x2a42495c5bf0a39 0x1cf42274a91882a) (w 0x914056473d93fe 0x1ec3b24abb8836 0x3f43724af38dce 0x15257ac07b00f2))) (q (q (w 0x110257bc1fd00ba 0x170c5274af98926 0x2ab427f4afb8b62 0x2ab623883a089ff) (w 0x27fa57ec0030f35 0x146205dc0bb0ad2 0x177c1b181870316 0x187c2f645198e7e)) (q (w 0x1a74111866e8bdb 0x762111c3591116 0x8060c9894b0402 0x1b3c14082530cdd) (w 0xc1118573130e 0x62c0c3891c8447 0x5c156872686b3 0xa44369801b0026))))) (q (q (q (q (w 0x1d5c00d8013002e 0x1b7416389209117 0x62400d82bf0232 0x61c2ef80170026) (w 0x15a449d8920923b 0x61c0c585df0a2a 0x24ec193491d923a 0x2bfe52883429297)) (q (w 0xfba48ec91d0e95 0xfbe0c58187002e 0x17843ad89e10db9 0x1b4c48e83ef0bb2) (w 0x6c00b80130e96 0x213c2e8827287df 0x62415682b30e46 0x6c00986c5030a))) (q (q (w 0xefc1dd491d802e 0x1b743408ac88777 0x2472340c2bf058e 0x1b4c39f8ac98006) (w 0x147c00d80170026 0x12fc36a43ef87de 0x6c00988271603 0xb1c5804b03802e)) (q (w 0x2c1615f81190dba 0x1b4c0c381891606 0x2c0e00b80130036 0x2c160c381891609) (w 0xfbc3a585df1605 0x14f4564851887df 0x62400d86809607 0x1a060c380170026)))) (q (q (q (w 0x1d2c581852f1295 0x252c34089209297 0x6c3698b030a3e 0xfbc3a580170026) (w 0x4c58286da8d03 0x14624a5c0170036 0x15a43404b038a7a 0xd661b183588d03)) (q (w 0x1d1c510883b0e75 0x1cfc0c28ac90a5e 0x2c161a4874b06b2 0x145a564c51f1591) (w 0x1cfc0c38ac9160a 0xfbc340874b06b2 0x5c009801b0da6 0xfbe24a814086b3))) (q (q (w 0x6c36984351239 0xa340c0170026 0x1a0439d891d8a52 0xc39d468186b2) (w 0x62c0c28ac49593 0x1a06340888a958b 0x147c293887d0e6d 0x9ca43ec18b030a)) (q (w 0x62639181850312 0x6c36982b3003d 0x1c8c07080170026 0x116c4a588cc960b) (w 0x1b040da82390692 0x6242d485af0b9e 0x1b4c36d86dd160a 0x1a0400b80130036)))))))))) (q (q (w 0xa1c44583590e46 0x12ec1da41898e46 0xab43694359896a 0x6c00b80130d03) (w 0x85e13382169117 0x93406280cd0b15 0x129439c87368b17 0x233627e81850a4e)) (w 0x27a0c4c88b0311 0x109421d409f818a 0x12dc1da488b818a 0x94b897a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,2150150837085366486082543669100548),(5,12080947341),(6,1153061709118496958),(8,1026937826452086931),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,468400752075808773),(29,981897982156251301),(38,1639370194458026028),(42,140203236565158),(43,963883583378350223),(44,3837377681477190885412),(45,13355376722),(47,7305658333200229924999),(50,468414496642482183),(54,100617394061364),(59,7859249834636969386117),(62,747666814557536356),(70,1099008066954502340),(76,53330676531217),(78,8032106581893267862889342724923406),(79,14647097636781151133702),(80,7748456756011550802067),(93,9187523510829667311713),(99,454892702778236933),(104,3099179116718851145732),(108,118209647976595),(110,959366236768223379),(120,959366236432547868),(136,968371786755506323),(137,118210789040275),(140,9076766462650871070886),(141,968391031162069127),(145,57179235549189),(154,47832917008403),(159,120956816359564),(161,55528894382100),(164,53331481591825),(165,14647106643980540108804),(166,57181383442477),(173,110621361538171436483928110),(181,17114341521),(186,1013427027637182621),(189,218259904036963),(190,224307217989731),(191,1153045214430568605),(192,1121517267924459668),(193,120960709206197),(196,1573027),(199,6107619350),(206,10773348927599370608644),(210,98967590576260),(211,125356406571173),(212,125355869642884),(213,125356406513796),(220,4058752127208975163439),(221,468430991934283783),(222,2150158273491089243907087965470759),(224,9408884439714383716527),(227,140204444541154),(228,126456052433063),(229,6641575533349660557364),(232,414377899861377029),(241,47834259382345),(243,53332018872340),(244,139646432968756),(245,9261364524271848161428),(246,139646432968758),(247,38085074311363111413989420),(249,3911178174619298750517),(251,10662790090035141468204),(252,136352328237109),(253,102266259734690),(254,140203236565190),(256,468430992873725990),(262,1153052362061512877),(267,105565331071029),(269,1040443),(273,51839470470605192897086062602406794460996067511730340284512649220),(276,113260906021007),(277,74357498236005667501949062),(282,9445746390018014355616),(284,544992186539229222),(285,515041393876433066745964642444),(286,106115355779234),(287,837766849014022289),(288,64079746868077093224218708),(289,65894390187793823386845316),(292,2576140873485902440565880637571116),(295,262474119626695511910847709250),(299,106115691282594),(300,463918595878346759),(304,486439341452091430),(306,139650862661685),(315,9445804950009255952588),(327,495453140528324681),(332,1148541613729284148),(333,124807321968794),(334,262463238002839705312464781316),(335,14905446628855638130717),(340,391858252457369607),(343,572007736318550042),(360,1432213955031851062),(362,14831853600),(363,436896998315442229),(364,1148544911525945506),(365,9187519004480523280566),(367,77078097843478995083387042),(368,120960574963893),(371,105015642783906),(372,140200551743650),(373,134702926618781),(375,1099008066954502308),(377,544996034964398118),(381,8523472967),(382,9445881521099197178046),(383,5838921747),(384,1031445275242807497),(386,80273342496835),(388,136354543009912),(390,6778691661),(391,887298196832829572),(392,896305396087570564),(393,950348591616016516),(394,124804368744580),(400,9408654726442077364369),(402,8117526758669507674244),(403,89618654216292),(404,11953868503918762827780),(405,11953940561512800755716),(406,11953940565911115702276),(412,9408879921819226218658),(416,954875284611965060),(417,1026932878649892996),(418,1026937276696404100),(419,71637415128354257066598598),(424,4686022489957093351468),(427,69824827506767),(428,140202162618531),(429,9408870925062982385760),(430,12027736550504854511622),(439,963883583378350214),(440,126457260597382),(441,1035945575865442438),(443,97317852872742),(450,954878033323925636),(457,1044949476249747591),(462,74357498236005667501957255),(464,15053020595190753755202),(466,923326993851793540),(468,139650929770550),(469,932334193106534532),(471,123151745204276),(472,986377388634980484),(473,1144040757646008425),(474,119860593524899),(477,468425493705203782),(481,468429892825489444),(484,1153052362061488304),(486,981901280825409620),(496,14905446628856175190060),(497,4685968438515362029638),(498,1031445275377049801),(499,589329584920792349826102902918),(503,8301994187861395669132),(511,17114341552),(514,8523210791),(519,68010121075104613750276160),(526,7248502869),(539,32038895664266476729499676),(542,140201424240694),(545,120960574849172),(549,34088551882774),(553,10805313564),(555,139654687866933),(556,123160135106716),(558,2150158270771006118239627001348102),(559,32038969428721473754931206),(562,1008927826794610843),(567,53332421550148),(569,53332421115933),(571,1035947774888738918),(572,12281798720),(576,436891499951816733),(579,57177154953221),(583,9150598491985956544632),(589,1040449725517078711),(590,53332018733085),(592,1121513419298078868),(594,1035953269560516713),(612,391858251249393671),(620,60480052568119),(624,4021863141561068118101),(626,468429893161033801),(630,604185166959516967586600624276),(634,1062977070777794724),(637,2576128482901506738140630264987654),(639,3210111786588733227012),(640,981897982156111924),(645,9445795942258902958247),(646,486445941139087380),(647,936835043887792261),(648,1098996520874180756),(651,1071984270166769830),(652,1044962120633180246),(653,3837283095438648598535),(657,468430992672546863),(667,140754200355045),(671,59243416400319521383055493),(675,8302030241949530955840),(680,14462814842529937571886),(681,32040297805993102333558828),(682,572024230267854903),(683,10804756496),(687,1639370194458083372),(691,130307430383788),(695,1648386740300070958),(696,13503588686185122873407),(697,1648386740299874350),(704,9150242665829321703544),(705,76775349870719781553152165),(709,212951378866001689299296362502),(712,50583374045252),(721,468430991934431287),(729,135802438246557),(730,468429892288651341),(734,1153045214430617760),(745,468430990793490487),(749,4990042279903893563866238705385620),(755,6510305360),(756,105563585773621),(757,69827176489039),(758,136905574113505),(759,9076897086833086054523),(761,50583642456090),(762,123705863176220),(763,990909026748571795),(764,8523309111),(766,1031442525657587809),(767,139648782286864),(768,127008023060627),(769,17614380569786325987261424743542210564),(776,46732935602181),(777,1031448023216472260),(778,100067236438150),(784,55531914469381),(787,1751936540138848260),(788,436895898602283028),(789,1769950938648330244),(790,1787965337157812228),(791,75264192591709437846044764),(792,1751958533056086060),(793,1823994134176776196),(794,140201424322624),(795,1842008532686258180),(796,86321596006535),(797,7010550964266418225297),(798,2150145887743171664255145149112326),(800,69822679785519),(801,2597141),(802,8265136754348713410696),(803,3350805),(805,3252503),(807,1143996227424780340),(808,3350807),(809,3318043),(812,136349911810113),(813,3318049),(815,3252517),(816,32947139582504536914640924),(817,3350821),(818,274855635860936928313701990428),(819,136349576364152),(820,9408654724793481052317),(821,436899746289295377),(822,9371756723147742289941),(823,1769972931565568044),(824,140204377211000),(825,1783483730447679532),(826,4021858624766025973828),(827,1819512527466643500),(828,1842030525603495980),(829,32038895664264827462058000),(830,9445881511201511907504),(831,14794766178158820032578),(832,864771401797632053),(834,4685909891720541708343),(837,5704917069),(839,12885778485),(841,3219781),(842,262473514794756239832910438404),(843,6510256208),(844,3318085),(847,57177826041861),(848,33551454981417354465230854),(850,14942340130748496445506),(851,126459139006569),(852,14610298737421724516418),(853,55529028624404),(854,53332488495121),(855,105557411676212),(856,117110270566547),(858,1148518522240155798),(859,1026903737162039396),(860,2150173130585465956269840052797468),(862,56631627382837),(863,80273342496875),(864,1026900988382969956),(865,900800198816596040),(866,954843394345042004),(869,32946918275626545650696196),(872,1652857348336697348),(873,864771401797632064),(874,1143994578694602878),(877,963850593599782998),(878,819735405523927094),(879,1035908187637710950),(881,98966181019700),(882,657604719426961424),(886,864791743903596608),(893,454916894517534793),(896,1652879341253935148),(897,486445941139210293),(901,1008886589873487968),(909,995351048691007561),(912,1144013265761132596),(914,57177624854564),(915,810728206269186100),(916,941361730507317316),(917,127008694149255),(918,477438192128548917),(919,125357748330601),(921,1031441426616492168),(922,56631627276341),(924,125907840344228),(926,8560329672983143178322),(928,454892702778163205),(930,454914145738465353),(932,30225949719762040749342724),(934,463926292795433015),(935,3959873574),(937,1182081069770091215976833608105109136569597956),(938,468430989786751023),(940,4058752127208774099017),(945,1117012568181407864),(953,139648111247486),(957,1491011),(958,887309742778802308),(966,7674777890300112265352),(969,67),(970,9445804950009323200717),(978,4649056923323908587559),(981,311992928795602615398981533718),(983,8486403092793753395252),(984,14026547292),(985,9371972920119111884869),(987,98966516015156),(988,12080873537),(989,4949452701289053749911101880475718),(990,109955995058228),(991,824257697989820468),(992,1026940575633997924),(994,1116972980930379896),(996,486445941139406884),(1003,32947139744644019507281964),(1011,9445849982156701696120),(1018,7181320242),(1024,1148544912062988454),(1029,17114800359),(1033,3837359656632313847816),(1037,105563250786368),(1039,136352328220727),(1041,56630687973449),(1042,8412417914134711410709),(1043,1040446),(1044,5839167510),(1045,6383316631413488566420),(1046,59379802611780),(1047,572013783363952702),(1048,56630687899670),(1049,123708749807668),(1050,53332153114644),(1051,815239504021577868),(1052,10134519894),(1053,5839167558),(1054,982955826473932655269106728983),(1055,1153058410315186389),(1056,3210107297282891235332),(1057,1040449725517078678),(1058,7933005284632488460420),(1059,9003024534998502449353),(1060,69827176177719),(1061,468427692459982865),(1062,855770251199168654),(1063,81919253839900),(1064,468430991934431270),(1065,990909029768831124),(1066,1153045214430568608),(1067,30240126828564),(1068,262470492037476332793191841836),(1069,1144032512986611838),(1070,86321730322568),(1071,1044947826982305928),(1072,810736450055700532),(1073,47834460618772),(1074,1013396237888684168),(1075,8523571262),(1076,47834460299284),(1077,136902083084342),(1078,959379434061930644),(1079,47834460495901),(1080,905311496099233937),(1081,136903425425460),(1082,16710549556),(1083,571992890495352870),(1084,42207532655818064223487422742362464392),(1085,628941247698974383220416757902),(1086,8449568142097923252327),(1087,1044947826982289544),(1088,274854729019115366590001463342),(1089,6107603012),(1090,140204444647656),(1091,69825901109303),(1092,53331213426705),(1093,50583239565331),(1094,123158255108150),(1095,16710631478),(1096,468412296947892229),(1097,15302172813),(1098,454914145604223049),(1099,59380540940341),(1100,34088551882790),(1101,17614299395583884019244364937715302404),(1102,81919790981188),(1103,414377898519330836),(1104,3984965149814021595204),(1105,75566866777478066511241399),(1106,468429890140897318),(1107,55531444805705),(1108,47832447107091),(1109,9445804950007913111644),(1110,16710631476),(1111,454917443333685301),(1112,8412616123095850721344),(1113,125351507066933),(1114,38085074315869459887521831),(1115,936844940499099784),(1116,16710983744),(1117,100067437764742),(1118,1148555905367113890),(1119,9445804950007846592688),(1120,454903698095915016),(1121,8523710556),(1122,105565330522165),(1123,1044962121036120230),(1124,454914145604149268),(1125,46734747541533),(1126,923327541929648231),(1127,8412616116498780954676),(1128,120957017759891),(1129,8412616117598292582454),(1130,67076383940677),(1131,896273505350877192),(1132,47834259185671),(1133,67075914219597),(1134,59379802611732),(1135,7248511027),(1136,1918587496001439842308),(1137,6107619398),(1138,8523333683),(1139,53332018462749),(1140,47834460635158),(1141,30240126844950),(1142,391851654179504150),(1143,8560320698775009263749),(1144,468414497783316497),(1145,9003078578194030895300),(1146,1031445275242299525),(1147,7748434238013413949587),(1148,468429893161099269),(1149,959367336481177747),(1150,468427692459999249),(1151,990912325283455124),(1152,1144039658134380649),(1153,314470321470415540720478142508),(1154,1026919679208005684),(1155,1040457422434017446),(1156,9445746390018416705693),(1157,4990062091780815524022745003753480),(1158,8781695141206782714022),(1159,116561185243190),(1160,936859236700323909),(1161,9076843046387409870919),(1162,990894733097410708),(1163,126457259958377),(1164,9076843046387410083975),(1165,117112082825397),(1166,66527366406229),(1167,118211795779765),(1168,127558852305022),(1169,1148544913942175945),(1170,140201424388168),(1171,4058752127208035786790),(1172,7674714817361918099591),(1173,9076870067984168173734),(1174,8117310574342186369157),(1175,127007486189734),(1176,1769987775509184518),(1177,3837377671030823256069),(1178,14315123789751604518916),(1179,9076843046387611984070),(1180,9002970490149545255045),(1181,8523726910),(1182,100066027642934),(1183,109961632350273),(1184,1076487319165960318),(1185,53331213131793),(1186,123155436830816),(1187,1108012517094449353),(1188,490942942623146004),(1189,14430077091),(1190,9408956488510785290360),(1191,468430992672604215),(1192,56631627399223),(1193,9003002017000365400221),(1194,136353871921272),(1195,981897982156210240),(1196,47832447205383),(1197,1144034165945630846),(1198,68916188101871350077071460),(1199,9408947490108965724326),(1200,140200685994144),(1201,7932996253789706584092),(1202,4649056923323908603948),(1203,125357748953229),(1204,564567156693471051243937071261),(1205,876636),(1206,69827176046639),(1207,140200685994141),(1208,118211594469559),(1209,90716688924680),(1210,572013781887410229),(1211,69822948237350),(1212,544996034964373574),(1213,56630956449865),(1214,247725470584791078),(1215,73753182904656193364852913),(1216,468414496642482193),(1217,215421516141055859897210675204),(1218,314473646016419480950708641836),(1219,468430992672219143),(1220,31435871794158843363450912),(1221,53331615809553),(1222,3837377684772437008389),(1223,9445881511203122577584),(1224,486445941273698372),(1225,1040491),(1226,8523726947),(1227,8523358267),(1228,549493036447842323),(1229,1031442526463664276),(1230,572024229395554336),(1231,990910129817165981),(1232,118209714831414),(1233,3837359659931050491912),(1234,108312969494662),(1235,468429892825415716),(1236,136904230830134),(1237,10256777048639016419346),(1238,1040449725718405270),(1239,8523726939),(1240,86321663098964),(1241,932341890627543180),(1242,876598),(1243,33551602663459632861003820),(1244,269902968788186869195566759980),(1245,544992183452041224),(1246,1819512527936503857),(1247,571992890025566240),(1248,544991083470569508),(1249,981902380337037398),(1250,73752592523262044281241748),(1251,968389382095954055),(1252,2576128490155799620174094574927916),(1253,50583642480708),(1254,468430992873914404),(1255,262474119257666047147497807878),(1256,67076383973453),(1257,56631627472951),(1258,9445881510651621875888),(1259,4464566973385440542788),(1260,1040449725382860936),(1261,1117012568382709880),(1262,73752887671172173986431108),(1263,1022438075987951764),(1264,8523358263),(1265,6510190624),(1266,6510092317),(1267,572024777003687974),(1268,53331616145440),(1269,34088820334630),(1270,118211728097364),(1271,1031445275242733749),(1272,6510256160),(1273,118211191767104),(1274,1013428127954018461),(1275,7859114702455671259283),(1276,9002970490152766840979),(1277,468430989786742820),(1278,990909029164556421),(1279,1040494),(1280,8117490718327281189009),(1281,4021863141561068068946),(1282,12027664488512367419431),(1283,269901155104287026273338327109),(1284,463901001544548359),(1285,3837386685927398170694),(1286,3837386691975785865248),(1287,9408947490108965724358),(1288,1035941177416278153),(1289,1044961020786016365),(1290,9445777926760882086064),(1291,7785431311700773118084),(1292,74357424376962982666748038),(1293,2576128490155799620174094440783916),(1294,62870636653085369849487496),(1295,9003056068993060610221),(1296,1040457422299799716),(1297,685850821877394178768682688578),(1298,1121526065091354820),(1299,1108003720128938134),(1300,752157769398411337),(1301,1121527164602982497),(1302,15089819494550180372486),(1303,17614238560735380151456110419145769004),(1304,1098999269652856979),(1305,56628540227606),(1306,990909029500035205),(1307,1040449725517054102),(1308,932341890627543176),(1309,9408884439714182586569),(1310,720658413684662405),(1311,720662262109577349),(1312,549493036112338997),(1313,73753035317187856131719348),(1314,1031441426750709908),(1315,1108003719927685270),(1316,110510986133649),(1317,140204444647625),(1318,1013427027905642644),(1319,1098995421161300116),(1320,1031444175731146949),(1321,9187518998432538239112),(1322,1121517267924459677),(1323,1153045214430601376),(1324,7674566190327542120583),(1325,125908377215123),(1326,87970997764105),(1327,1116979029250982008),(1328,62871706577752443885592712),(1329,7563957791726800871560),(1330,1031448573777617060),(1331,8560329696078257004680),(1332,1044949476249747601),(1333,53332018872388),(1334,314468809722737115787904327700),(1335,9076622340864584368191),(1336,123157584019520),(1337,139654687866944),(1338,56628540252182),(1339,589329584920792348176835461254),(1340,117661167575174),(1341,136901277679645),(1342,9076870067984369213566),(1343,1008926177124515936),(1344,56630687899703),(1345,454903698095996936),(1346,12027736547755672788998),(1347,139650929770548),(1348,887268507200036917),(1349,572013781216305199),(1350,9371981886633819054151),(1351,4021858626415561875526),(1352,1153045214430601409),(1353,127008023134409),(1354,9113790571682171748500),(1355,65894242622850078675615876),(1356,122106193731488467680346156),(1357,120960574890117),(1358,1035946126090813607),(1359,9076870067985174806567),(1360,468430992873807925),(1361,468429890946179080),(1362,109963444289600),(1363,544992186539368455),(1364,9076870068535266394247),(1365,109955995140150),(1366,123314344747336098625716290),(1367,936859236700815505),(1368,56629010030645),(1369,468430989786742792),(1370,1044949476249731217),(1371,262463237744594294381683556356),(1372,2080875),(1373,7416370328337436999816),(1374,60150036978055297937506438),(1375,262474119257706582843081719880),(1376,67076048461901),(1377,120960574849181),(1378,1062977070777933987),(1379,1463706163987136516),(1380,954852739321233495),(1381,4685941425713019625527),(1382,9408911464061128679632),(1383,3173137230899041058820),(1384,1031445275242373253),(1385,86321596080263),(1386,7859123705256610938932),(1387,802216581217963559589350285382),(1388,1044962121036144785),(1389,486445941138726917),(1390,8486529200182671515712),(1391,9371981927318366920809),(1392,8486403092796035375156),(1393,73752334255334215948337289),(1394,9076838520244908998791),(1395,74355948493304302285168775),(1396,1026930677142986857),(1397,136902620020800),(1398,262473816140654823666065055750),(1399,136352394838070),(1400,66527634972710),(1401,810723254305456144),(1402,905306547424378896),(1403,140203236565127),(1404,9003024534998502449348),(1405,117111747141780),(1406,7896071221203576725568),(1407,65894316409826377138217092),(1408,968354193227153534),(1409,127007083225174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1684211852310b1 0x80c0f387510e62 0x1cc6126826d052e 0x1b94582c401098d) (w 0x2c1e00b80130036 0x132c3ad81f702b1 0x6241788751097e 0x11ec15b8b070136)) (q (w 0x233439880cb0d86 0x4c36d894b076e 0x1d1a04dc0170036 0x233404d81f30e72) (w 0x1b6c3a881851296 0x26e00980170036 0x26c0f9c2930ead 0x1b6c0c484ad0e86))) (q (q (w 0x2ac400980170036 0x13f443e84a48137 0x62c0c28a6483ef 0x294447984f8894b) (w 0x173425b84bd1296 0x62e215818b030a 0x7dc0c58aa10d81 0x4c0c482930f8a)) (q (w 0x26c36280170036 0x5c009801b0db6 0x62e15c801e8137 0x5c009801b1362) (w 0x6543aa800489f3 0x76c4dd88a90e9e 0x7dc27c8a5d036a 0x10d40c481670ea2)))) (q (q (q (w 0x13e6149818883ef 0x7de0fb87318eae 0x26c0fb80f314e9 0x1cec48e81f283ef) (w 0x26e0c4809b03ee 0x26c0f9c2890db9 0x62400b80130036 0x26c14687228137)) (q (w 0x247439f409b8312 0x1d464ca850483ef 0x1b7404d856b036a 0xa4c3e285290512) (w 0x5c00d80130312 0xd640fb873a8eaf 0x274c3a38739094a 0xa4c3e2809b030a))) (q (q (w 0x1b540c482890dba 0x4c00b801b0eae 0x15842ca41f78e6e 0x1b941ac8247082e) (w 0x113c30e806b0db6 0x15a41ee85a10702 0x274c28485070e8e 0x1d5c36a81f7069a)) (q (w 0x1f1436e81b50a52 0x6c04d82930512 0x26e0c480170026 0x7de2828a050a05) (w 0x14e45108ac90a31 0x12542214359830a 0x124c24683b48a07 0x142607384468a0b))))) (q (q (q (q (w 0x146607f81090db5 0x1cee03a806f0db5 0x148e26b85231311 0xe02038c07114b1) (w 0xa443bb47578a66 0xda61b4893690fb 0x2082276c4ed088d 0xf44fe487d90fa)) (q (w 0x25c20680a6919b 0x191632286fe91e7 0x29605683eb0149 0x12821f5c4571041) (w 0xfac43e44a18856 0x294457c895a87d7 0x173421584a90946 0x1b544e3879090fb))) (q (q (w 0x6343278a5b10ae 0x266c01c80bf0856 0xa243d449378fd6 0x1e42155c2ab1297) (w 0x38c38f82ab10ae 0x6343f580bf0c9e 0x21f643e87ea8557 0x54426784010bfd)) (q (w 0x216c222846d0242 0x17342158447007a 0x1fac49b82ab0fb6 0xea2ffc87d100a) (w 0xfd42c983f308c2 0x6340ef8383045a 0xc5c2768a4f088a 0x1734215844709de)))) (q (q (q (w 0x1fac49b82ab0fb6 0x294201dc5ff00c2 0x17fe22d846107da 0x216c01d8adf0bbe) (w 0xfac2238445007a 0x24dc3f585cd0856 0x10ac2ff403b8556 0x124400a42ab8bbe)) (q (w 0x273440b45ff8932 0x247c4ee83171086 0x6ac13385d10c9e 0x2404407842b031a) (w 0x1fac1f5803b020e 0x4642858a9c90b7 0x5140b382950c4a 0x11841f6895b078e))) (q (q (w 0x111c2d485b108b6 0xc42158121119a 0x8241088039007a 0xf448f81a703e2) (w 0x41c2f284c510b6 0xee3f583eb0076 0xee01d84ad1009 0x295a01ec5d113f1)) (q (w 0xa9455b41198926 0x69e3688572828b 0x2320f7c21d03dd 0xecc29987db066a) (w 0x1b52104c9010b9a 0x17340d543b380e6 0x256a192c325088a 0x142e24c84911366)))))) (q (q (q (q (q (w 0x38c28581270275 0xc403786d502da 0x1f6c29981df045a 0x4ee030818d00f6) (w 0x13bc31280a30b31 0xc9401e84ed092a 0x4ec449800b0b9a 0x14cc21781df045a)) (q (w 0x1ec03787db0daa 0xbc42f2818d0eb6 0xf6018806101c6 0x24043ed8a5b0765) (w 0x18411b81df0a66 0xc401e86ff0147 0x574468403d831a 0xc963b981208277))) (q (q (w 0xb540a043b381c6 0x125446642d5806a 0x5741d982d5100a 0xacc38f80e3007a) (w 0x191201ec3eb0fd6 0x1244402895b02ae 0xd446684950932 0x54419242d58062)) (q (w 0x77a192c2d501c6 0x14cc01e818d05ee 0x28c37f807b0fb6 0x63416a832500c2) (w 0xf601e83eb0fd6 0xf4051c2b30e3d 0xb563d5827e807b 0xc5c3ab808d1519)))) (q (q (q (w 0x1f6c37f884b0802 0x49c36a807300de 0x1734108882b0412 0xae40d581a50e3e) (w 0x484543806104ce 0x1fac01e87a9100a 0x6ae01d87f907d6 0x34445488b50269)) (q (w 0x215c12682b712b2 0xa243bb87910572 0x20740d58021051a 0x1fe401e87a9031a) (w 0xae438f403b8076 0x1fac327813581c6 0x93415b82d48357 0x1ea440e83a901e6))) (q (q (w 0xf43d48a87007a 0x1ea40b381ab0076 0xf40f4403b807a 0xae41f7871e83d3) (w 0x4d4133800b02f2 0xf43d4803b03d2 0xee4196403b8fd6 0x7a631184d2807b)) (q (w 0x1112104c3370a11 0xcfc29f43258922 0xea60718502865b 0x21ec43c822500bd) (w 0x186c4c743b38126 0x11ec34584ce8773 0xfbe039872687d7 0x127a276c10108b5))))) (q (q (q (q (w 0x521d6c3a3075a 0x1402121c24306be 0xd7e23083e9078e 0x120c277c84f0889) (w 0x2932281c43508da 0x278443a433b8676 0x14262598777115a 0x1c9a285c0df0241)) (q (w 0x143a080c10b0202 0x102603c84090f1a 0x26ea287ca4b0eed 0x12b43b4459980d6) (w 0x46e1b6811a8c8b 0x10da327c2930ee9 0x1da2368c2cb059a 0x17445d47578e9a))) (q (q (w 0x113a02ec5130a2a 0x1a823adc9ff1226 0x209c07b83df059a 0x1084414844f13fe) (w 0xb8c2fd86168d43 0x27542ba86150a02 0x176416c8af71476 0x1d7435087770396)) (q (w 0x1d943b784db0512 0x14bc48285330a52 0x193c39180030a3e 0x1dbc2cc86e68397) (w 0x1c8c11682d9048e 0x12fc3b442e38c9e 0x28522ccc7770396 0x98c05e46a18822)))) (q (q (q (w 0x1dce23d866a84c7 0x17123c6c5330ec9 0x171205bc0b708d2 0x111c23182ab0172) (w 0x173421580b7088a 0xda205bc4db0bbe 0x158404640b98bbe 0xe321b4ca510557)) (q (w 0x1dba231c36306be 0xcd41f284630a52 0x4021f2c51f0f1a 0x12dc28041019536) (w 0xf961f2890488c7 0x69423680390891 0x13dc2ac85631186 0x14d426d85cd011a))) (q (q (w 0xe2c2e683428073 0xe2e2218445078a 0x11a60fe8af706dd 0x16942128ab70501) (w 0x1b4616386d08b8b 0x1e363bb89e10eb9 0x118a2b1c5630119 0xfa42d48441065e)) (q (w 0x10ac1af810108b6 0x1eae4c38a0888c7 0x20a625b84bd0a01 0x2922415c02b0d29) (w 0x1e450b485b820e 0xccc04483d690f3 0x2e629a80b88113 0xdf2199c5710c1d))))))) (q (q (q (q (q (q (w 0xf7e1fb860b07be 0xd722b8c06f14b1 0xd761be8383008e 0x27fa305c3f7098d) (w 0x209c14b86070cca 0xdb451b46658be2 0x2f4235824290fb 0xcbc391810109da)) (q (w 0x11142d885a90886 0xcbc41441018856 0xd940398463071e 0x39c49c44638eca) (w 0x224e3dc875e88d7 0x2f409781470475 0x1d439380d715f6 0x1d7c373816700de))) (q (q (w 0xf4c38287b91286 0x10ac39188290932 0x293a11dc10706be 0xd2427688290b52) (w 0x6d43b684d70a0e 0x1c9c3b78a5b01ae 0x1d9423180791086 0xf94083842b0476)) (q (w 0x126444945078eba 0x44c23082430512 0x1c9c06b81010a0e 0x1c8c3b2846300f2) (w 0xc5c46b845a8203 0x10ac22284430b52 0x1dac080823b023e 0x40603083e5095a)))) (q (q (q (w 0x293c230838715fd 0x1c9c06b81810942 0x11ac22d8a4700a6 0x4043ba85c90bae) (w 0x24a2080c1070856 0x250c26386e707ea 0x35c56a848308c6 0x1d7c0b38121109e)) (q (w 0x10d4256876b13c2 0x1ddc3ae81070202 0x38c4324113897e 0x1c14427885c8303) (w 0x40421a82b30477 0x406089810700da 0xb3a089c11710f9 0x88410d88590562))) (q (q (w 0x1a342f8860f13fe 0x188c08c41178d4a 0xe1e04980a88487 0xd02231c2c70131) (w 0x282a01bc037079e 0x3fc362434187b6 0xe2450843db8212 0x257a1c4ca4708b6)) (q (w 0x1c2283c5ad0b52 0x8a40a740718826 0x8a612f8129050a 0xccc10d82210e01) (w 0x86e2f889af104e 0xe7212fc0270651 0x1c3a194c5e106ce 0x9ca1b3c7990566))))) (q (q (q (q (w 0x1f6a209c5cf0342 0x173c50f45d78a66 0x17841b6839c8e03 0xe762f08ae486db) (w 0x1da242ec2b90e21 0x21963b387750006 0x2892449c00b07ad 0x228245ac3d5079e)) (q (w 0x11d42f948a1863e 0xab411d48cd8846 0x235e03988d18566 0x158e2e683350ac5) (w 0x234447d80790e4d 0x235c47dc2ad0f72 0x235e0828435050e 0x23b2330c2970cc1))) (q (q (w 0x14da022c047008a 0x2b6c1c148ed8c3e 0x169415449138646 0x24a629e89208553) (w 0x132c2668471145d 0xc7433a44cd93c6 0x19dc1dd86331186 0x109c18ec56d1206)) (q (w 0x209c16582ff1046 0x1dec2a5834f0376 0xc8c1be467584ea 0x152c35283dd0abe) (w 0x24dc1cb89b6926f 0x152c33c86cd0cee 0xf744898ad6872f 0xe5c46183bb0d4a)))) (q (q (q (w 0xb3433b86990c66 0x152c07b831d104e 0x10a400182750ef6 0x230c1de8a8e863b) (w 0x146c31643978776 0x10a442c893707ba 0x27fc22a844f084e 0x19dc33c86730d9a)) (q (w 0x146e11089fe8777 0x43428c4699904e 0x244e0278af48a33 0x13b2350c5430d41) (w 0x177416f44ed8866 0xcb6076832c85bf 0x26da2eec5490cc1 0x149410046618a96))) (q (q (w 0x24de2e68a428403 0x162a2edca470bb5 0xc2c2e2458b8f26 0x45e4c981168617) (w 0x5021dcc4190771 0x224c39c400b8016 0x25ac41545c58ac2 0x232415c4390876)) (q (w 0xcc415548938ab2 0x257e55c8abe9273 0x2b0430484fd06ea 0x262621083570be2) (w 0xe7c20e82070435 0x13f421083571312 0x107450389ca873f 0xe66210839908ea)))))) (q (q (q (q (q (w 0x6400a831103f9 0x12c44adc95b003a 0x164a4c4c39f1252 0x232c38f499580ba) (w 0x125c4ca85750eee 0x24e42d485cf0b8a 0x10844c483310ac2 0x136c20c80030a3e)) (q (w 0x19b421d48cb873e 0x19b42ba8acc8cdb 0x15842e2846d092e 0x17844a3895b0662) (w 0x147c21088cb050e 0x24a426d84190006 0x118442a439f873e 0xe7a2e2c62302f2))) (q (q (w 0xd5c415439f894e 0xf6455f466d9582 0xcc421c8477090a 0x113c1a48613062e) (w 0x13741ba84210732 0xe7c48e8811094e 0x10742708398873f 0xa270c00308ea)) (q (w 0x230a309c39f0d4e 0x257a42ac82b1406 0x13842f883571582 0x184c27e83750842) (w 0x16c1a348cb8c12 0x24042ba861b0b1e 0x147c21084351196 0x184c1cf84190006)))) (q (q (q (w 0x22f41128514868f 0x169a1cfc5d90b76 0x1e5a127c7f5049e 0xa340e545158a66) (w 0x147c39e41cb8c46 0x72a2c7c0030842 0x14cc3ea889b019a 0xd5c2f88ac10082)) (q (w 0xc1a387930842 0x184c4f085148c27 0x13742c781ad1152 0x75a2c7c003068e) (w 0xb401389bd04f2 0x226c28a86a511d2 0x14cc0e587d5139e 0x93c126825304aa))) (q (q (w 0x163c431843b08ea 0x137402084fd0f26 0xd1c1ab85f11582 0x1ef20e5c4210006) (w 0xb741ce42798a66 0xab428a85330efe 0xc1c23a824f0496 0x137427e88630876)) (q (w 0x10841ab85f11582 0x169a16ec00304f2 0x1e4c516817d04d2 0x17c40e5827905ba) (w 0x137402084fd0842 0xc2eb8003068e 0xc39784b3068e 0x2d4474417d868e))))) (q (q (q (q (w 0x72e35489cf0c5a 0xa16ec6d90665 0xa183c3470e5e 0x9a4067439d8a66) (w 0x93c323848910c6 0x2b0416e882b0d2a 0x1f6c1cc85f106ae 0x12cc210839d0faa)) (q (w 0xc1c26e84fd068e 0x600080070012 0x1c34010813b0d85 0x93c23684890396) (w 0x17c41ab8ac110aa 0xe743ea87db0732 0x108400180010f26 0x5f427e83470966))) (q (q (w 0xd1c48b830709ba 0x64439240018006 0xc4c4b886dc800f 0x15941eb40098622) (w 0x43cd40218116 0x762045c7a70f32 0xf74330417d92fa 0x27fc26389030442)) (q (w 0x2140384191904e 0x36e06d8a3080e3 0x144c0d183851329 0x23417784db0bbe) (w 0x27fa0e5c5cf0a6a 0xf41bf424f87ba 0x17242f6403d8702 0xb7648c863884d3)))) (q (q (q (w 0x22ba183c0790a15 0x20c55d4347862e 0x23645168142870b 0x8aa1ccc24d0842) (w 0x14f41b9422b86de 0x116021804486e7 0x263a1cec45f10ad 0xd8c53443d78c3a)) (q (w 0x10b424682e088eb 0x123626083b28913 0x2252285c5211321 0x121627284850b42) (w 0xe8450d86511355 0x108e2d28423084a 0x1d943ba85c91495 0x41446844e58ece))) (q (q (w 0x1cc47d45158eba 0x1d7408287670a2a 0x1d74144875f0eca 0x179417882948a2b) (w 0x148628a827509ca 0xd7c1ca8373071d 0x1b8c19b80791536 0x1db22b2c1010206)) (q (w 0xe3c2a183490472 0xd7c1c5458f872a 0x141c57188008717 0x26ec0ee876f035a) (w 0x6640d3450780c2 0x76c55384d913a6 0x14f41eb41a7836a 0x8c43af81a70ede)))))))) (q (q (q (q (q (q (q (w 0x1da43b0822d046e 0x145428386090202 0x296c3b689050716 0x1c9c057842f01ae) (w 0x18403c807315e6 0x2be3b384e50eca 0x35e10983d50acd 0x19920d3c2431065)) (q (w 0x11c415784cb0266 0x1eec241884e8427 0x9ec07c42af898e 0x193436b8573105e) (w 0xd041fd867f0d4a 0x261c3ac821f055e 0x21442d084270852 0x1d843b8882308aa))) (q (q (w 0x1172157c34f0ece 0x149c1cb856b1092 0x10a4213859d069e 0x186c08c82988717) (w 0xf560b4876a8533 0x76a22ec34b1345 0x18840cc84d5153e 0xcf422145078a62)) (q (w 0x8a40df81fa8a2b 0x45608a82e7050a 0x24220dfc245047d 0x12fc390422982c6) (w 0x8fe2f2864f0ebe 0x8fe11f828b0eb9 0xa161b2807b1579 0x1d9a1b2c9e10a1d)))) (q (q (q (w 0x143e2e485c7119e 0x16422cec8850f19 0x175e3b3859188f6 0x1d7c14584e50f19) (w 0x10d41ba85e50c9e 0x1676145859c89cb 0x10842848a6b0ed5 0x139411f87690ece)) (q (w 0x191e1a4883a8c27 0x1da430983170722 0x13943b38545047e 0x1504442461380c2) (w 0x1d143b6864d8b8e 0x11ec43a86850eee 0x8fc3b485090ed6 0x1d7a332c6130eca))) (q (q (w 0x17242f2864f0b3a 0x1d5a2cec6650ece 0x21d43098765047e 0x150429d876d0ede) (w 0x171c1b2459d8b3a 0x1d9443a864f0ebe 0x191c3b343658bca 0x8fc3b484e50722)) (q (w 0xd7c09e43918a8a 0x1dbc40587208c27 0x184c1c6834912a2 0x47c03c8727024e) (w 0x1d7c0ae839100e6 0x1d942a288750c9e 0xd961b2876d0bca 0xd9418b84e50bad))))) (q (q (q (q (w 0x1da4284876b0eca 0x1db21b2c705047e 0x143c44285410e9a 0x1dbc3d7852b06fe) (w 0x167411f87691016 0x1c841b2837510ea 0x21d42f2864f0ebe 0x157c20e423f94f6)) (q (w 0x230a1b2c6cd0742 0x173417743918bba 0x1396256876a883b 0x4ec56889190e4d) (w 0x136c382823b092a 0x41429a82b30ece 0x8fc3ba80010bc2 0x1dac272876900da))) (q (q (w 0x13961d487b88277 0xc5c1bf834b06a1 0x17c4090806109ca 0x1424159884e8a13) (w 0x1d7c15888d70eca 0x1da408281690512 0x241427e84350202 0x1dd43bb876b0276)) (q (w 0x12b44324509847e 0x1dac09d89050a12 0xd4209dc23f0eea 0x14263b288cf07be) (w 0xc1c2df836d0e4d 0x142424d853d0c02 0x1ee40ae810509fa 0xdb63bb813b0be2)))) (q (q (q (w 0x1b1c41382c90c61 0x2e428083b70abe 0xdb426e87770ee2 0xac41508865096e) (w 0x8fc3b3847b1186 0x1d6a1b6c13b0eee 0x1c9c30087690842 0x9e426d83070652)) (q (w 0x5741b6851f120a 0x178413a87b9020a 0x8fc3ba87770ece 0xbd4266427980da) (w 0xac44cb88270d32 0xa243af88d70eca 0x1d843b8813b04f2 0x1a4499413b8eee))) (q (q (w 0x14bc46b886484f3 0x113a194c23f0eea 0xf5414c436d883e 0x1a41a485068533) (w 0x170435a427984f2 0x8ea1eac5e10a3a 0x1ac4393810500ea 0x8dc4c0449b8e0a)) (q (w 0x6b40e2849b0dce 0x1154420844e838b 0xf5453c83490082 0x41413c82b3038a) (w 0x178413a83290eca 0x21942ba87690006 0x4ec11f87750a5e 0x22f4451404180da)))))) (q (q (q (q (q (w 0x136c2e6856303f6 0x1d9a0e0c5390382 0xd241b681c11076 0x1da409d872303fa) (w 0x7f20e0c0410eda 0x4ec0e2caf714f2 0x106020876d0382 0x706304861d0b31)) (q (w 0x10602084bf0275 0x10cc27682851431 0x5743918a3f0e4e 0x9e60ab89f08277) (w 0x105c04285710275 0x1c140ae82790dce 0x12b4414876b093a 0x10d402088650bc6))) (q (q (w 0x1dd42948105047e 0x4ee020876f047e 0x208c2d089870715 0x1dd43b087711062) (w 0x1dd43b28ae1047e 0x1d9c0808769047e 0x9e6020876f0276 0x1c42d880210229)) (q (w 0x1c9c4198847065e 0x1ac40b18a350962 0x9e420c87b9092a 0x4ec3b3872313fe) (w 0x8ec18383ee80e3 0xe2a08ac70502ba 0x20c4428844f0092 0x4543b28ae10f5e)))) (q (q (q (w 0x1d84020876f0d62 0x1da44f287050ee2 0x1dd409d87670202 0x13ba0b1c9ff047e) (w 0x1c42d48705092a 0x4ec3b381630ed6 0x1d92038c1050566 0x58e020876f1062)) (q (w 0x1d9c38286b10229 0x58c1ba85208477 0x4043b480710eee 0x3e20b1c13b0ece) (w 0x208c32880490852 0x25ec1fd83a110a2 0x1dbc13a87610ee2 0x1d9c08087690082))) (q (q (w 0x58c26383f70276 0x8fc3ba8ae10eca 0x4ec08282b30476 0x28a43b640f98082) (w 0x1dbc2d885cd0d6a 0x11b415741638082 0x1d94570816301f2 0x1043b782b30476)) (q (w 0x4043b480710eee 0x8fc3ba813b0ece 0xd041d040f9820a 0x3e607c876a82c7) (w 0x1c43bb84c50531 0x1c609d876701f2 0x2a6c19b835f071d 0x9e60c087b681f3))))) (q (q (q (q (w 0x1ebc43c80f90f7e 0x10bc02087230692 0x1d9c038842b0ed2 0x21e413c40f98276) (w 0x1d9c038842f0e46 0xc5c27242858276 0x1d9413c806106fe 0x1043b78529050a)) (q (w 0x4ec3b3823f0eea 0x1dba07cc10501f2 0x1da420f80411046 0x4ec3b380710856) (w 0x2794079823a8083 0x1d943b4841f08a2 0x1d9c038842b0082 0x10607c876b0276))) (q (q (w 0x1c623f89d1098d 0x2252020c04100d9 0x183a036c9b90846 0x81c3b880f98da2) (w 0x17c43b3847b0c0e 0x3e209dc0410eba 0x1043ae87710262 0x54c127840281f3)) (q (w 0x1acc03888e7098e 0xa9c41382cd0cde 0x81c3b880f90e0a 0x1d9c23d85f10c0e) (w 0x17ca07cc0410eba 0x239c03684230266 0x17c4303820700e2 0x3e409d847b0c16)))) (q (q (q (w 0x1d7422687610ee2 0x1dac02081c10eee 0x138455f406d8ece 0x17c407cc35711b6) (w 0x108429485330267 0x1ddc036876910ca 0x1dd43b387710382 0xb14318406d847e)) (q (w 0x10411f82948277 0x2b1a036c06d0383 0x2b5c022806905fe 0x1402022c34b08ba) (w 0x130439183390972 0xcbc057858e8477 0x6d425c85010822 0xdd4260823b0ede))) (q (q (w 0x1043ae823f0eea 0xb8c1ff40af886a 0x2bc020875d0eca 0x8fc14a877700da) (w 0x6d410040af8082 0x23da11dca1b1102 0x1c1442781150b62 0x107c26384830a06)) (q (w 0xf641ab83dd0aca 0x10d43b087710476 0x1c441389ff0d32 0x1043ae81010ed2) (w 0xe43b741158be2 0x17c41ab85eb083e 0x18da11dc1010ed2 0xe840da81bb000e))))))) (q (q (q (q (q (q (w 0x1d8411d8a1b1102 0x209c17f89ff0d32 0x1db419a85f100e2 0x1da44f08213022a) (w 0x1dc4020875d0202 0xc740a68044800f 0xd2c1fb85a108aa 0x1d942d1888103c6)) (q (w 0x84c2fc8071000e 0x1da44f0869913fe 0x1dc405781010be2 0x1dd43b5875d0ec2) (w 0x1b421a8041047e 0x16dc20f875a800f 0x136c3b480af0072 0xf943b78765066a))) (q (q (w 0x147c2948533120a 0x8fc3ba806d000e 0xe62b08592800f 0x69a020c5691155) (w 0x13140e082f110c2 0x43224045800e 0x8fc3ba80450ece 0x6bc0be4007800e)) (q (w 0x1b61468006808b 0x2be39c83770d41 0x1832080c3bf11a9 0x45616381b513ce) (w 0x5f626d85350e01 0x207a0d3c2a912b1 0x70613382f10bca 0x1b0211dc1030d6d)))) (q (q (q (w 0x49c0fd87c1091a 0x1d1c42681290256 0x214041823b02be 0x1e1c4f0880e847f) (w 0x95c17382e90f3e 0x172422242578e8e 0x129c25887c084f3 0x12f425b87c0850b)) (q (w 0xa5624888fe851b 0x8fc093806f0d81 0xa34142815f029e 0x53e03f823b010a) (w 0x1b0423380d304c5 0x24c0a387c103f6 0x20c3a38097012a 0x25603f823b010a))) (q (q (w 0x20c04a8257029d 0x57c06981388107 0x2532041c1270106 0xa1c00340958976) (w 0x8ee1ab8abe829f 0x10fa11fc3170d79 0x161c4bf4257809a 0x236404f8834850b)) (q (w 0x2b042af42878842 0xadc14386c90c0e 0xa3623d87930be2 0x22a406682cb0c05) (w 0x6d429286ab0c1e 0x1144b24299832e 0x149444b8ab10aba 0x131a154c24d032e))))) (q (q (q (q (w 0x1a8c14c883b150a 0x1e4c1cc82b711b2 0xa662f8847b0842 0x286a157c9030cc1) (w 0x17c415b882700e2 0xb9e1e086ca85c7 0x11b43028a890885 0xb427186ca863b)) (q (w 0xca642b88dd087e 0x2662197c49310a5 0x1184269425184a2 0x1fe400087ea8683) (w 0x1c44000870e86bf 0x270c00083cc86db 0x7c60f8856686ef 0xed21c5c46d1185))) (q (q (w 0x43f143418682 0x1a1c16743998fe2 0x58448a823c859f 0x84c0388190877f) (w 0x120c2f882bb054e 0x84e2b4893a8323 0xb3a124c47f0491 0x1742cb42cf8cde)) (q (w 0x143405f831c879b 0x19e218ec1970f92 0x16ec17e43d58562 0x1a17ec1c70aea) (w 0xa2c1488293118a 0xa44156800687bb 0x18540f8859287cb 0x3ac12041f19176)))) (q (q (q (w 0x119409c42418e1e 0xfde148800687df 0x17fc28a440388ae 0x1242c54457802a) (w 0x119e405840288cb 0x93413f846504f9 0x129c20a895688cb 0x1e5c38d84d30b7a)) (q (w 0x108429b879f02d2 0x124e2a385e8891b 0x124c26984a7081d 0x5a424684b1115a) (w 0x103c1348798881f 0x1e74256879b0c3e 0x9a61ee8403058e 0xa4c13482bf05f9))) (q (q (w 0x9a614982690c32 0xbf614983e50f39 0x17b20d9c1b30c79 0xbf415680070b96) (w 0xadc15281b2881f 0x1dec32088990286 0x100c3cc824d04ea 0x14ec30f880b107e)) (q (w 0xf743d182690baa 0x6ce14982fd081e 0x103c0d988ed0f3d 0x103c456829305fa) (w 0x1144ac8aec8367 0x65c12682750ef6 0x1dec15b814484d3 0x47c005414584ea)))))) (q (q (q (q (q (w 0xae4384816d015a 0xf2c1488007050a 0x158415588b509e6 0x6cc2e384db1456) (w 0x162005c4170a76 0x11d43cb853108f6 0x119a142c1970a76 0xa143cd86fb0532)) (q (w 0xa161ee87a30366 0x21406d85710749 0xae4384816d0932 0x62414287990b92) (w 0x103e005879f082e 0x128455a85bf0455 0x39c19e85c9088e 0xa142078799001e))) (q (q (w 0x105c005879f115a 0x14ec1ee82750baa 0x16fc16e400b8746 0x36c2228457074a) (w 0xae4384849901c6 0x14ec2ea85c9115a 0x100a142c3a70746 0x1bec3cb82991496)) (q (w 0xb761ee87a30366 0x294c2df811d08b5 0x9d42ea82db06c6 0x14c442543a787ba) (w 0xe9c207c7971162 0x2c37582dd0f36 0x6cc0c482850f32 0x137420742dd89ba)))) (q (q (q (w 0xb6c14c879a874f 0x71c20183a706ea 0xf7413a82dd0b5a 0x1e6400586eb0f46) (w 0x71e0d98189050a 0x24e43cb84010d2d 0x1bac0e3879f0b8e 0x62414287990016)) (q (w 0x100a005c8ad0366 0x71e1ee86850c6a 0x1c240718347088d 0x135426d879f0572) (w 0x100c05d87970b7e 0x1e642e4880b115a 0x14ec0d98797038e 0x6ca0e3c79b0016))) (q (q (w 0x14ec40584030176 0x7c61c981f08177 0x101c142c361125e 0x9e424889570aee) (w 0x136c15c870901c6 0x2c13a80bb0b7e 0x14ec0e38291000e 0xa6414640bb87ba)) (q (w 0x100c00380bb0f32 0x71c1ba880b0522 0x1e8c0d983dd0f36 0x2ec00589f28177) (w 0x146028892a8017 0x512005c2930015 0x16205dc0c5019a 0x10b419241b3832e))))) (q (q (q (q (w 0x9e60b28570838f 0x2a146cab704f9 0x219c42c400b87ca 0xa6600a8a968523) (w 0xb6e3cd82b30e21 0x2ac053820b011d 0x29e1fe83a0811f 0x8aa105c0190531)) (q (w 0x29fa115c4db001e 0x5141404299896e 0x125406d4145849a 0x4ee160813a81b7) (w 0x298216ec0e310d9 0x25ba0b9c173048e 0x16ac0f54325847a 0xd1e271843e83d7))) (q (q (w 0xa521c9c24f098d 0xcd449b43a782c2 0xee629e83b887bb 0x1a1fec9f5000d) (w 0x38400340ef81de 0x100e0b28a3c81c3 0x132a12ec25d000d 0xc5c2c8440f88e2)) (q (w 0xda62e6836888cf 0x1a23ac2b900d9 0x3a4003419f833e 0x9ce139800681d3) (w 0x1a246c837000d 0x35400340eb81d6 0x396072800681ab 0x1a138c271000d)))) (q (q (q (w 0x173c00344938ba2 0x9be13780068937 0x1a12dc25b000d 0x68c00341a18342) (w 0x69613381a48347 0x1a170c2e1000d 0x247c00344a19236 0x36606c800689c7)) (q (w 0x1a272c969000d 0x3c400340118022 0x13b64cf800681e3 0x1a277c9ef000d) (w 0x60c00340dd81ba 0xc8619080068307 0x1a280c669000d 0x1c0400344138826))) (q (q (w 0x122624480068a07 0x1a0e5c1cb000d 0x5f400342418482 0x1e4a9800682fb) (w 0x8a2133c26707b9 0x129c4e183dd882a 0x1b4311885d0962 0x93c17d8380882b)) (q (w 0x215c05d81da8a0f 0x143606f853e8a13 0x9ca27dc2cb09f5 0xa841ea425b84b6) (w 0x2adc032863287ab 0x143e07388f480cb 0x24ea28ac1890011 0x40419445219436))))))))) (q (q (q (q (q (q (q (q (w 0x14de2f8847b087e 0xca646e89490651 0x2b3a29dc1530291 0x169421282810f56) (w 0x15061b6871c8a7f 0x1622a2c53100b1 0x13c22b1c31f134e 0x159619885610a86)) (q (w 0x15c6039810b0241 0x37e06f80d30749 0x27722c3c2930f35 0xf943fb458b885e) (w 0x16662d0853e8b1f 0x161e3fb858f0b0d 0x163e10f82211131 0x27da2cec0e310b9))) (q (q (w 0x1d419645a384ba 0x95407d432d8346 0x174c43b82830096 0x198432581b50a52) (w 0x25822d5c2c70ce6 0x270a2d6c73f05b2 0x6343e687390972 0x8b44dd81d900d6)) (q (w 0x1fbc0b589610de6 0x1fc40da85290e6a 0x1b42c384c10b5a 0xa243c1416b82ce) (w 0x29120b5c79b02d6 0xae438345ad81c6 0x129443c87328b77 0x150c13345bd94b6)))) (q (q (q (w 0xf1c203820a84cf 0x296c21685bd0b7f 0x16fc277426784ce 0x296c21685bd04ce) (w 0xe34039831084cf 0xae4389438d872a 0xf1c2308018872b 0x150c1c684070602)) (q (w 0x129452d85cd0412 0x127a230c33504ce 0xf1c20c84610762 0xc041048543071a) (w 0x129452d82670b5a 0x82a104c3350b9a 0x18da105c42f085a 0x1fc4d94267808e))) (q (q (w 0x146c43343018642 0x182c36389b90c62 0x183219ac6050abe 0x126450043c78b1e) (w 0xa5c1038334885b 0x209c23d88c300e2 0xab40a743358be2 0xc641fd837c88c3)) (q (w 0x127e2b6893a8633 0x12644c80490895 0xfba225c3171125 0xfbe22c80370796) (w 0x7da22cc89d04e5 0x7de34e86cf0ae6 0x11de3b1800b08ed 0x9d43bd80650ced))))) (q (q (q (q (w 0xf1a032c2c50582 0x15ac1f143c7859a 0xbc28843e3849e 0xdf40118266805f) (w 0x11c47042678706 0x11e1c1837d0046 0x442277c47b11b9 0xadc54c451b824e)) (q (w 0x11ec3c0458f859a 0xfbe1f781408b5b 0x1e143c080010f05 0x10c621885ee8b7b) (w 0x26fa2dfc14f0f05 0x103c1d083d512da 0xf562f881570292 0x1d2a2e3c16b0ff1))) (q (q (w 0xe4c21145cb8136 0xa40eb43938f26 0xc8450e85008053 0x14bc00145cf916e) (w 0x174e36086c50ba3 0x1d2a2eac9290b95 0x1eea2ebc09b1242 0x125c54845dd849e)) (q (w 0x1e1c104877e8bdb 0xa941358a6c8bdf 0xd3c3fe81fd100a 0x1ffc13a877b0692) (w 0x113c2f9c1970ff6 0x28cc243814a889f 0x180e13a877b036a 0x15d423482d9117d)))) (q (q (q (w 0x11a629a861d03fa 0xeec46188e30915 0x1aec0018805072e 0x25ba1ddc7ff0cf2) (w 0xcca245c74305b2 0x20141dd85f10696 0x1b6430187fd0916 0xe7433c86730e26)) (q (w 0x215c02282a50f3a 0x1ffc13a877b055a 0x93415b89590a66 0x1e7423488048777) (w 0x75444c806509f6 0x253c01e87fd039a 0x10a431385f30d22 0x65c22787fb0b42))) (q (q (w 0x256415b83bb032a 0x9d43bd844d0006 0xdd412687430ffe 0xfa453f403d8a66) (w 0x1d0c16c83c907ae 0x176417286170bf6 0x1b20eac61d0aea 0x1f3c1448785007a)) (q (w 0x12fc3f681d50a7a 0xa620eac00b1006 0xea41ed4299897a 0x3fc084801f0efa) (w 0x142a07fc5190002 0x1772080c55b0202 0x106c55741098696 0xc3c58185ca8697)))))) (q (q (q (q (q (w 0xf2629a85ca8777 0x7a21ebc4f9061d 0xf141e5818902ce 0xf9c2e541e9861e) (w 0x61c18a8ac50b0a 0x7a420c8343061e 0xc3c20c83430792 0xf2418743c583d2)) (q (w 0x8d4463850487b7 0xf6c2e5817909a6 0xf14311830f030e 0x1b74134806c846b) (w 0x7c3e2852f0512 0x1b041a181750526 0x12b436d86bf046a 0x5d6187818903d2))) (q (q (w 0x5d436280010e61 0x5d618784ad0db6 0x1c2a0f4c3bb0689 0x7a4362817508ce) (w 0x50423a801e83d3 0x212c05f86e502ee 0x2ba41e583cf0286 0x9343e286c30686)) (q (w 0x1b40f982931606 0xc3c18b81890b96 0x5de36081750e16 0xd0c425842d0dc9) (w 0x5bc21a89b10d86 0x5d438582b9003e 0x1b418b86c10a5e 0x6240f482930f8a)))) (q (q (q (w 0xd5c10d41e9861e 0x7a41ba85d50476 0x13a4103855b0b42 0x1f1429781970e06) (w 0x26c0c4806d0526 0x1b0418783170d7e 0x103c4e4417782ee 0x14cc36141e9933a)) (q (w 0x1cc40bb830f094a 0x17c43174235861e 0x5d438586c508f6 0x8ee18a89a502ee) (w 0x1d2c39b85911605 0x8ec3e285290a66 0xc3c18b82350d8a 0x175c28f81750e16))) (q (q (w 0x172a11ac30f0a3e 0x11ec416855905de 0xd6401b83ee8477 0x1b4c00f85cb02de) (w 0x10fc15682b9017e 0x1b1423d823b0936 0x5d438589a5062e 0x5dc1eb87c5046a)) (q (w 0x178c537423b861e 0x11c434c885884d3 0x156446182a508fe 0x10742f882b707be) (w 0x6242e5806d064e 0xc5c18286bf0136 0x1b0c26e8235134a 0x5dc187823b094a))))) (q (q (q (q (w 0x9020bac1750e16 0x12b414c40f181e2 0x8d60b68a3e82ef 0x115a050c10f0141) (w 0xe8c1b440ed81da 0x1e2498006821f 0x14320b9c41702e5 0x15243eb423b80ea)) (q (w 0x20e041895c8483 0x22820dcc56d0371 0x152c44042998a5a 0xc060098300861f) (w 0x121a2c35507c5 0x149c33a4005832a 0xd663c98ace86ab 0x16aa10dc39b0435))) (q (q (w 0x230c36a436984a6 0x29fc19a86d48737 0xc1435f84ad097e 0xeee1d583b1074a) (w 0xae400f80e3088d 0x1734271831302ea 0x13740ba83bb0d8a 0x178c28c845a8777)) (q (w 0xf1622683130622 0x88430382070481 0x209c03885f908f6 0x1b742f8817713fe) (w 0x1b141d284dd078a 0x156446f43c58412 0x1b0c1e28b008797 0x8440d243bb8776)))) (q (q (q (w 0x1e62108c4f709e2 0xf163cf87970412 0x1b6a1ebc5d9141d 0x14a400183db897e) (w 0xc5418883d70dbe 0xf8e14486d287bf 0xf9e39a82ad0dba 0x1b1410486c10942)) (q (w 0x5d41eb86df07be 0xf5e1888313062a 0xcca1efc2ad07c5 0x1b641d4870b0c16) (w 0xae43028679003e 0x11418e82a50e6a 0xf6c36a85f1056e 0x9340ba86bf032e))) (q (q (w 0xf24108431d83e6 0xc7436085cd0776 0xc7636d831502ea 0x1b0439a8a930dbd) (w 0x10ac18e86c30412 0x1b0a18ec6db03e6 0x14bc29986c10412 0xf2418e86808793)) (q (w 0xf7c54086dc863b 0x173410885350dbe 0x824361831502ea 0xea40c543db863a) (w 0xf9c360418b82ea 0x24bc1da43df87b6 0x1ec41c643b5830e 0x11b4248853d076a))))))) (q (q (q (q (q (q (w 0x38c0ba8ac310da 0xed61138614871b 0xb6428e83030512 0x1b544a0861d0bb2) (w 0xec41d28311062a 0x156c305830e8607 0x168427343e38f92 0xf8c330860503c6)) (q (w 0x86e34c89ff0436 0xc0c2ec857514f9 0xe34361821b0daa 0x7c0b783df0dbe) (w 0x1c2c15282b9056e 0xf2435f83050316 0x65c340831d089a 0x111a00fc3db0d82))) (q (q (w 0x124c03681890626 0x7e0ba801f01d2 0x13742e984ad0db5 0x11a10dc01f0317) (w 0x2cc15980cf1446 0x229c46488950332 0xc3423d831f00b2 0xd2c23186e4808f)) (q (w 0x1b0c1eb86d50a2a 0x1b6c10d870b008e 0xc1426e852f0ba6 0x7c36281750d7e) (w 0x1b436981890622 0x15640fe839a808f 0x147c29484f10dbe 0x1b6c385800308f6)))) (q (q (q (w 0x1b0424d83bb06ee 0xe941d883ab008e 0x5d403681890622 0x11e00f86c5062a) (w 0xc9c1eb40598d02 0x52c36d40b38daa 0x3141dd81450ce6 0x14dc0c28641019a)) (q (w 0x156414484f50dba 0x2cc46182b7054a 0x14a429986c300b2 0x5d435f83050a3e) (w 0x1b1423d86c1008e 0x284c4614059803e 0x26c2e583270a6a 0xc36d83bb030a))) (q (q (w 0x1b140ba847b00b2 0xd0202cc6c1003e 0x13d453b85610b0a 0x14d405c81790c46) (w 0x61c2e58189120e 0x436d83bb030a 0x5d436080590e16 0x16600f86c5062a)) (q (w 0xd6204dc01f0316 0x14240a280b38086 0x31415686d303e6 0x1c2c23d889f019a) (w 0x14bc0cb85d30136 0x1b1435f805909ba 0x1b4a00fc047003e 0x7c3e2829307ca))))) (q (q (q (q (w 0x11e2498272803f 0x16600582930f41 0x7400c8015003d 0x662ff8a34802b) (w 0x21b400ec4b914fd 0x3f400f409b81c6 0x10cc05040c58206 0x3f609682628143)) (q (w 0x1442096c371144d 0x160c0d24145867e 0xcc42a1887e82eb 0x61e19f84e2830b) (w 0x62609081f901c9 0xba0c5c053144d 0x13c0c5402f8066 0x13e15987128067))) (q (q (w 0x26a400589750ff9 0x221c23087848317 0x1f3a10dca7103e7 0x82431981db00d2) (w 0x22a43fd858f09f6 0x6d439a81bb1562 0x1e74036821b0f0a 0x1ed400187df03e6)) (q (w 0x14a417e88030ffe 0x1e720ddc2fd1006 0x53c14481f3855a 0x86c01e87848437) (w 0x8243e782fd1006 0x10341e642638fbe 0x1e72181c4db0a6a 0x98c182c06d1092)))) (q (q (q (w 0x98e10d87850be2 0x86c3c285f10609 0x290415285528623 0x108418882b7078e) (w 0x17c43ff84dd04c6 0x98e10d87850376 0x19e436c85f10665 0x17c41e382b70ffe)) (q (w 0x6ee10d87850376 0x14bc3a0819b1319 0xbec2d084550296 0x1ffc33981bb06ae) (w 0x93415b82630ff6 0x1e143da85f1078e 0xa9417e88030436 0x17c410d8785060a))) (q (q (w 0x1f7c2e887fa8337 0x92c13980470936 0xbf440181af04fa 0x6bc4e087fa8377) (w 0x14040c681a1045e 0x20143a182c50376 0xbf440182150336 0x6860a78785009e)) (q (w 0x3843ef88690e25 0x6840ddc0bf01d2 0x86e29788a48343 0x6863ce82ad0341) (w 0x8be0cd81d51009 0xbcc3fd42638342 0xbce3fe82fd1006 0x8243e78527124d)))))) (q (q (q (q (q (w 0xbcc3fe82fd1006 0xbcc48e87de85e7 0x87417e88030ffa 0x66c40281d50442) (w 0x2264446421d8342 0x1b413187fd0362 0x215a0d0c21d0342 0x154210ec02d0056)) (q (w 0xa9400242638cde 0xf43e7400590ae 0x1e1439a87fb0412 0x14a400187df0512) (w 0x200c11787fd00da 0x163430b403d85fa 0x251c00e422f8b12 0x126c2ec84db0aca))) (q (q (w 0x14cc3fd87fd0f9e 0x66c402852f0a52 0x128200ec2fd1006 0x2adc0cc84e9062e) (w 0xa0413f82b10582 0x169420f85a10852 0xf43ce87ff0f6a 0xbf440180030fbe)) (q (w 0x9fe1d7801d08a2 0x1f3c497809b009d 0x1354485404f8fbe 0x13c310832300d2) (w 0x1f3a027c5750bb2 0x8dc03486f51492 0x13c0d689c103b6 0x29740ee404f8332)))) (q (q (q (w 0x1bd4159823708a6 0x9f204dc7cf1492 0x7640c98065013a 0x26f41f089ea813b) (w 0x1ac04842f38466 0x26c17981dd013a 0x18b431980f30ffe 0x2463da862b0c7e)) (q (w 0x24415082b1156d 0x13c31b86d90ade 0x9fc07980f501ee 0x20143ff87b50ffa) (w 0x1e740dd81a10336 0x200c00e8003007a 0x1b3a027c3af05fa 0x26c2b989451262))) (q (q (w 0x1d3426c89d31152 0x1ed40278aa7036a 0x1e740dd81a10336 0xbf4401801d007a) (w 0xac40ce404f875e 0x18cc32e82f303b2 0x69c3ff87b50c4e 0x1f7c3fd82090f9e)) (q (w 0xbf440188a90006 0x1ff2048c03d0f3a 0x26e1a4834f03fa 0x14d40d6897309ed) (w 0x24204ec05509b6 0x2743fe81b51122 0xebc249837f062e 0x1f7c10487cf0136))))) (q (q (q (q (w 0xbf4401801d0006 0x66c402804f0ff6 0x6b40da835a8137 0x1f3c04d80690122) (w 0xebc02787fb0412 0x200c00e80030fbe 0xab40cd880505fa 0x127a00ec03d0f3a)) (q (w 0x240c4ff403d8592 0x24625f8804809f 0x26e0ed80630cf5 0xe740608ab7114a) (w 0x50c02282b50546 0x30612680c7032e 0x65c065847d113d 0x32e106839e818f))) (q (q (w 0x5207bc5fb0029 0x5c00f41a1895e 0x52009c01b0026 0x6e25380178962) (w 0x12a425185ed0029 0x5e408c801a8377 0x9fe57e8798841b 0x1e0a179c01d0fd9)) (q (w 0x5217ec7810006 0x2fc1f7430594c6 0x11ec18b8037087e 0xc4625c8014806f) (w 0x52189c2b70651 0xc7625e8315896a 0xc9e25c84c10029 0x1162194c41b0b9d)))) (q (q (q (w 0x13d427983170b82 0x19ca1a0c5590936 0x1e4c445862d054a 0x7640c6825a8697) (w 0x89e0d6822703f6 0x3ae075892d04e5 0x7421abc1070805 0x19603281d18d3e)) (q (w 0x9344ac80d10009 0x9601281dc81a3 0x1e1a1acc27b1079 0xd6e3bf87891246) (w 0xab40a786091341 0xd842b2801486e3 0x7f426d849b0972 0x14bc3c4877f0f0e))) (q (q (w 0x53c17e85290a66 0xdc6156837106ff 0x1de21c6c2890f41 0x1b43cf439b80da) (w 0x9ac3d281d6873b 0xfac0ac82b700c6 0x25ac066809f0656 0xae43c988350b22)) (q (w 0xc297853308f6 0x1a24349865b06fe 0x5ac16886870d1a 0x18e1b88609097e) (w 0xc168c4bf0fd9 0x1e740ea87fd0a52 0x24d2031c37100c6 0xbd4265413b8276)))))))) (q (q (q (q (q (q (w 0x23e411141d588f6 0x274c26b82390402 0x2ca111c1b509b2 0xc4a1cfc88b0c22) (w 0x7740eb853304d6 0xadc55b88eb073e 0x1dec30882a51116 0xe7e23d896b04ea)) (q (w 0x95e23d825709dd 0xaf412b81370995 0x198c32f86cd0d06 0x1e940ec819d833a) (w 0xe9614b847b12d6 0xeae091869f087d 0xd1e23d834709dd 0x2c612a80b10501))) (q (q (w 0x33e15e8643019d 0x2c4067813711cd 0xa5c3d281d9068e 0xeac1cf896b074a) (w 0x56426740cf88f6 0x131a09bc37b00d6 0xaf619582558d16 0x1a34349865b026e)) (q (w 0x77c41682d30d0e 0xeac10182bb040e 0x80e0f081e508f6 0x80c0c9855d0f91) (w 0x672067c47b019e 0x10fa0cec52f08f6 0x80e23d84ef05ce 0xa0421c82e711bd)))) (q (q (q (w 0x80c05880b30616 0x25ac3d2819d03ae 0x14bc14b839f08f6 0x95a058c0cf0a66) (w 0x18c421b86c70192 0xb401381d68167 0x10fc0118028804f 0x2c405981af004e)) (q (w 0xe7c23d896b052e 0xaf2011c0cf0a5e 0x20b416986870d26 0x14cc23d8609040e) (w 0x9e0f081e50a5e 0x81c277802b1059 0x11340678023004e 0x11ec0ea80630c12))) (q (q (w 0x256412a8748804f 0xb9c45488df0053 0x11ec4b586090f4a 0xac001852f0a66) (w 0x1142016c8350b22 0x78416986890296 0x1644015802d03ca 0x9c0b58421106a)) (q (w 0x9d43bd860903aa 0x74168802780c6 0x248c1794027804e 0x1ff4031c7cf0ff6) (w 0x2c629485330a5e 0x32a013c4b3004d 0x15d400683b90a7a 0xe643e684190c36))))) (q (q (q (q (w 0x4c29485330956 0x326037801e8167 0x2264152888b156d 0x11ec4b582750ef6) (w 0x33e03687a08197 0x67602a8af70769 0x298c042848d0e75 0x1c441568321064e)) (q (w 0x2640a881550de6 0x12fc0b587ed05f2 0x75600180270026 0x5aa0ebc2070c0d) (w 0x12cc0ea41e1897e 0x14bc230835a83ab 0x7960ea85330a52 0x7960f282ad06fd))) (q (q (w 0x80e294838d0f11 0x7f400683ed01ed 0x1dfc3c3861d0672 0x16c0fe400d8ef2) (w 0x147c00682df0f3e 0x6743c3400d8842 0x14cc009800d05da 0x80c25f816b0a5e)) (q (w 0x16e0ea81e5001b 0x1c5c156807b0651 0x14a400989170df2 0x237c46d824081ef) (w 0x8542cf85a503cb 0x2bdc0d6861504fa 0x20a10ac27500aa 0x1cbc38a86f70642)))) (q (q (q (w 0x852041c52f0026 0x6b43a7847b0562 0x3dc156808300aa 0xbe404c815102aa) (w 0x754058852f004e 0x2ec42b408380b6 0x204444c81cf01ef 0x9c3d0806d0a52)) (q (w 0x20c02d81d50a52 0x73c03e80f682a3 0x9c3048899035a 0x16c0ea852f0a52) (w 0x72c2b0831c80fb 0x3de297839d0aea 0x6b404683cb04f9 0xc9a0e5c0550936))) (q (q (w 0x72c397879f0672 0x5ac2c8847b062e 0x20c0a8807d01ee 0x4c02d82750162) (w 0x9e0ea852f004e 0x75429484ab0731 0x6743f7407d804e 0x16c13a807d0956)) (q (w 0x14bc01380010166 0xbdc265402783aa 0x118417e405b88f6 0x1f600184bf02d6) (w 0x14a4101805b0ff9 0x98a03ec02700fa 0xa940658219055a 0x11ec0ff896b0c22)))))) (q (q (q (q (q (w 0x2ce25f87f08107 0x7920a8c05b004d 0x6762cf85a504a6 0x1d540ce896504f9) (w 0x11ec0ff896b036a 0x23e429f8894833b 0x67418684d70446 0x54406781b50eaa)) (q (w 0x182423d896b0106 0xc13a877b004e 0x33e03e800305a2 0x187433e86a10629) (w 0x14a4353805b0f42 0x245c28f8027045a 0xac173826082a3 0x5ac41a8591005a))) (q (q (w 0x7fc02d8151005b 0x14bc0e980b108f6 0x9c03e80cf0a66 0x9c02d81e080fb) (w 0x2c600182d10006 0x32048c0910fd9 0x2592006c0b106e2 0xb2067c8990432)) (q (w 0x7fc02d80cf01ee 0x11ec006827512d6 0x14bc299807d0c12 0x18c01380b103a6) (w 0x1f405885330a5e 0x1d4182400d8966 0x27b43ee40278602 0x1a92016c00d0c12)))) (q (q (q (w 0x19cc1ac818f1316 0x52415082c507c2 0x18e15882370132 0x18a03ecad3003d) (w 0x51c09c406382ae 0xe1c05480f10163 0x130400a8417010a 0x1bc40af83210972)) (q (w 0xb41b3813100c6 0x1eb43f28013055a 0xdc400687df05e2 0x104401c402d8966) (w 0x185411284b9002a 0x1542ba851f08c2 0x1f840fe836115ee 0x1f8c29987cb0a5e))) (q (q (w 0xb6006802d0a52 0x3401682890f31 0x15604481a48073 0x226006860913d9) (w 0x1cb43f080af064d 0x1e6430e87e500da 0x6d4294800d005a 0x2243ee8a810f96)) (q (w 0x343f180390f02 0x4c16c83fe8073 0x3401c802d0f32 0xb62e68144801b) (w 0x293a01cc16d14c5 0x226249842b01d2 0x2be48b810f0e5d 0x52067c2ad0bd1))))) (q (q (q (q (w 0x15544da40f1881a 0x239207bc54f0a96 0x7b2087c24b04d2 0x25e209cc4bf055a) (w 0x17ac2b5834d0b36 0x51e0d98334828b 0x4e44da879308f6 0x1dfc1568aa48273)) (q (w 0xa2438441398272 0x54617881f88293 0xadc04180230195 0x25ac0a38611089a) (w 0x4e43c9847b0382 0xb1c024829c8047 0xf041c940498c82 0x10fc21d82b709de))) (q (q (w 0x9ac04d834a8107 0x20c15b839f0176 0x124320844d0596 0x1f6c23d888b0faa) (w 0x1263c98611097e 0x11ec02484650625 0x8e09c844d0046 0x8c156890f0f31)) (q (w 0x11142d485da8093 0x10ac071810702ba 0x16c428d801e8107 0x111452384b701da) (w 0x10ac07181070226 0x20e041809b8bbe 0x1c5a010c02100a9 0x8439c405581c6)))) (q (q (q (w 0xc1c00f40218662 0x5b443840bb8ae2 0x128c1ee80148197 0x1e7209cc4a90c3e) (w 0x5ae3cc814788f6 0x17da0cec47b0fd5 0x26c40a416182c2 0x173418b880d0d7a)) (q (w 0x10ac07184450886 0x11ec24187e90e3a 0x26e256846d1006 0x1c220d2c6230375) (w 0xa4c156879d0906 0x29540b541b38136 0x26c149846d0366 0xa4c06741b3855a))) (q (w 0x26e04d81b30272 0x4e624c84910029 0x6ce15282b70ce5 0x271c25e8019003d) (w 0xddc42b0d62 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,66527433515093),(2,32039744200983618242379794),(3,990909030104014900),(4,7932829615108083712054),(5,2040039),(6,17114497145),(8,1026937826451808308),(9,163),(10,14631420108),(11,15101280460),(12,959379983817744517),(13,1843404),(14,15033172055),(15,9798992004),(16,584376917663376681140766351413),(17,64987142046908537987833909),(18,57177826181125),(19,631415312986687513696110944308),(20,136129065524021388285428445540391101546500),(22,1031442526463230085),(23,1098996520873697413),(25,1108003720128438407),(27,554661218047874865082946822229),(28,923334691171475592),(29,139649050722388),(30,69825901109295),(32,9445777915210573406300),(34,468404601172123684),(35,959364588171853876),(36,532378297340395715772729966645),(38,1639370194458026028),(39,38387195207409412799414316),(40,74357719596926305678991495),(42,1035945022283628572),(43,963883583378350223),(44,16710942784),(45,53332018733105),(46,74357719601440902302056625),(47,7305658333200229924999),(49,262474723978870798392637186065),(50,144297005404615267822745345146314331357202),(54,1581108),(56,8188076109),(59,7859249834636969386117),(62,707146515156705412),(65,990910129817321629),(68,118211795853364),(69,9150598488138068787264),(70,1099008066954502340),(71,515044717463179285298995593348),(72,123153758814294),(74,1148554258851397752),(76,53330676531217),(77,118205553811509),(78,77078024051998001306861576),(79,14647097636781151133702),(80,968374535735902355),(81,139648446742593),(82,7637744768020833730696),(83,1010191111911868859714204352529),(87,8043739795571359031401),(88,720662261975343244),(89,140203168415830),(91,8523427206779434082451),(92,127008962699471),(93,64987179116066211489808530),(96,262474724126350174289956085789),(98,1237124),(99,454916894383054877),(100,80274080735364),(101,905309846831792273),(103,12886179893),(104,2150150844943384313577632700710916),(106,10000425012),(107,15906668685),(108,118208037281844),(109,1099002018432000147),(110,959351393092788276),(111,923326994590113926),(112,10537312308),(114,10000310324),(116,14295408692),(117,73752592365613516999139380),(118,981901830580838533),(119,117108525670452),(120,119860794851473),(123,8523702337),(124,2576168113607264989129531711963208),(126,7748474770410060284051),(127,68008829591320030394392604),(128,549505681905721421),(132,4949452701289053853503239628644425),(135,7932924201696448471091),(136,968371786755506323),(137,127008023134343),(138,572017632728326199),(139,4685878361574743752758),(140,1153045213960839328),(141,1040449725718257799),(145,57179235549189),(150,74357424376964631934189702),(153,314473343895699090979789881416),(154,1144031413340717109),(155,713082782474034403372184076297),(156,121510330744989),(157,2150183025642303247210969714434052),(159,120956816359564),(161,55528894382100),(162,572023680042393673),(163,1008911875889078336),(164,100615783448604),(165,14647106643980540108804),(166,57181383442477),(167,1499188),(168,136351656190005),(173,110621361538171436483928110),(176,990909028963164307),(177,8275485593014081778220100504617026),(181,1008922877649199168),(185,923344037020311688),(186,628943666140936450482885394485),(187,14430077024),(189,218259904036963),(190,127008962355252),(191,1153045214430568605),(192,1013427024684040328),(193,120960709206068),(194,125907840344200),(195,1031442526463107124),(196,74960485185574416478699653),(197,9187487424849319043125),(199,6107619350),(200,314468810091766577252920623133),(205,123153825923159),(206,1144030862041161821),(207,95118829854772),(208,140202833821900),(209,125905155432500),(210,123709488111773),(211,47833655205895),(212,125355869642884),(213,139647976980564),(217,217710416273454),(220,4685941425715099918383),(221,968391031363395741),(222,2150158273491089243907087965470759),(223,102266460979345),(226,1148544913942167752),(227,1098998719897116820),(228,126456052433063),(232,3837337145231448342533),(235,8188035117),(241,47834259382345),(243,53332018872340),(244,21103969149529792569968304199181893664),(245,1130524467044843668),(247,38085074311363111413973031),(248,4827787958763772459760363322654887),(249,123158187999285),(251,7951016556957226502676187510800430),(252,136352328237109),(253,102266259734690),(256,56631627194406),(260,15369674953),(261,117112150016204),(262,140752589594817),(264,73753035317191153525227573),(265,16040058942),(267,105565331071029),(269,544991083806195750),(270,37936842579973),(275,4949380888375986784322324756070448),(276,1153045213625295005),(277,4990047236500454996152754202132613),(279,9408965512754282086577),(282,86321730297989),(284,544992186539229222),(285,882795697455374469),(286,106115355779234),(287,108308808376373),(288,4021840609816753848364),(289,1013427027905618080),(292,314470321470447075263718572076),(295,8523489359),(296,549493036447866899),(300,463918595878346759),(301,1098981124422664244),(302,12013690932),(303,11953868503918762827785),(306,139650862661685),(307,1012666387158558897180176982034),(311,12013838388),(312,11074183220),(313,1098976176620339252),(315,9445804950009255952588),(316,114358941220999),(319,7896161332229927927872),(322,4827787959671204712251981032923318),(323,119989466656962146497650741),(326,2150098844812753009199468085657604),(327,495453140528324681),(328,2576128486528948329315716445880364),(330,986405427121201300),(332,4464598510128979419209),(333,124807321968794),(335,14905446628855638130717),(340,38085074491530736679968821),(341,1099005318041018564),(343,2576140869556192473976843096408108),(359,32038895686787773938122796),(362,38085074315865061505466390),(363,436896998315442229),(364,1148544911525945506),(365,117660630351958),(366,117111747322013),(367,9408884439711967797410),(368,120960574963764),(369,314468810091780094649006743605),(371,4021840607618468773892),(372,140200551743650),(373,134702926618781),(375,1099008066954502308),(377,15034138720),(381,8523472967),(382,7896161326732369788982),(383,5838921747),(385,633899657833711636950239592593),(387,905311496569012357),(388,136354543009912),(390,6778691661),(391,33551455035463848864268334),(392,17114448076),(396,3837359663229853835334),(400,9408636703796895031348),(402,1148524020335132829),(403,2089164),(406,8449568138800999211060),(407,1013427027905683604),(409,1648387290794082382),(410,38387305932921397477711938),(412,9408879921819226218658),(413,1031448024021835924),(416,70126146885084519554785332),(417,1026932878649892996),(418,69825901289551),(421,262471096758536963352227266564),(424,4686022489957093351468),(426,314473344080171035315707240492),(427,118207433285765),(430,807168341448901064183173947460),(431,9371959417022582866041),(434,1010191112280821755587106193452),(436,172883549220882921580418994887790216724524),(438,8301998720048258031644),(439,963883583378350214),(441,8597146621932096512134),(443,68010121097625910757654649),(450,7416370328338242347144),(452,74357535124984168784773257),(453,14832099436),(454,126456118952000),(456,38386789261939053112442908),(457,21103644608691702647850617573237776428),(458,123155772080181),(459,572014332448677958),(461,100059853537332),(462,125351036977204),(464,15053020595190753755202),(467,986405429335793812),(468,123709353918621),(470,123160135065756),(473,42207532655818064186526375102639046791),(479,8117436684477937197204),(481,468429892825489444),(482,864746109674258496),(483,572024226576769071),(490,38387305919400151960002577),(507,2039860),(510,1013428127953821748),(514,8523210791),(516,7637857377803532640389),(521,1031422182813761588),(522,123709421002838),(529,21103644581454906052675932435790618668),(534,7859236301295347466385),(536,74357940935341591244456059),(539,32038895664266476729499676),(542,140201424240694),(549,1099005318040232005),(558,3837359664329499680776),(559,32038969428721473754931206),(561,572010483352526865),(565,1098995421160743045),(567,53332421550148),(569,53332421115933),(571,981897982155620454),(572,12281798720),(576,436891499951816733),(578,468429892288618569),(579,57177154953221),(580,123709756710964),(583,9150598491985956544632),(585,16443416628),(589,16443547700),(590,53332018733085),(612,391858251249393671),(614,262472607473148177262026522656),(620,60480052568119),(624,544985588530061384),(625,118211795779636),(626,564567156693471051242527760436),(630,990910129816969268),(639,3210111786588733227012),(640,9408623198495906701364),(641,1044961022799355956),(643,572014332582895624),(644,32040371525391213169770504),(647,125908847075461),(648,1098996520874180756),(650,7932964723096904826934),(651,1071984270166769830),(656,2576138398512259912545276376047660),(657,3837386693622905561120),(667,314466089565883026525785522196),(669,53331481567249),(671,17282053276055325211179734345282011140),(672,9150598488138068492316),(674,454914145604149284),(675,8302030241949530955840),(682,572024230267854903),(683,10804756496),(687,1639370194458083372),(689,468429892288585764),(690,1099004218328064201),(691,130307430383788),(696,968384431541878919),(704,9150242665829321703544),(707,14362280022),(709,73752887671166672938623108),(712,53332153114692),(716,2109625640422907954469257880059908),(718,963887428245569589),(721,7859020123015071555636),(725,172883549220882921580418994889439752601644),(726,954863183070994486),(729,135802438246557),(730,468429892288651341),(733,100066027552821),(734,7896161326732369723446),(735,117653515976756),(738,123709756612801),(739,117656200593472),(743,631412290155629643059306758196),(749,609136020496080754006671147156),(755,6510305360),(756,105563585773621),(757,69827176489039),(759,959366782899519542),(762,123705863176220),(764,8523309111),(766,1031442525657587809),(768,127008023060627),(773,53332488609865),(776,46732935602181),(778,100067236438150),(787,1751936540138848260),(788,436895898602283028),(789,1769950938648330244),(790,1787965337157812228),(792,1751958533056086060),(793,1823994134176776196),(794,140201424322624),(795,1842008532686258180),(796,86321596006535),(797,7010550964266418225297),(800,69822679785519),(806,17114800357),(809,3318043),(812,136349911810113),(813,3318049),(816,4095636594410358423596),(819,136349576364152),(821,436899746289295377),(822,2576168107259887873275469148864584),(823,1769972931565568044),(824,140204377211000),(825,1783483730447679532),(827,1819512527466643500),(828,1842030525603495980),(829,32038895664264827462058000),(834,4685909891720541708343),(839,12885778485),(844,1040431),(847,57177826041861),(850,14942340130748496445506),(851,126459139006569),(853,55529028624404),(854,53332488495121),(855,105557411676212),(856,117110270566547),(860,2150173130585465956269840052797468),(886,864791743903596608),(916,941361730507317316),(917,127008694149255),(919,125357748330601),(922,56631627276341),(924,125907840344228),(925,963850594338021462),(934,463926292795433015),(935,3959873574),(936,572017632795746342),(937,1182081069770091215976833608105109136569597956),(938,468430989786751023),(940,4058752127208774099017),(945,1117012568181407864),(953,436895897998598161),(957,1491011),(969,67),(970,9445804950009323200717),(984,14026547292),(985,9371972920119111884869),(994,1116972980930379896),(1011,9445849982156701696120),(1033,3837359656632313847816),(1037,105563250786368),(1042,8412417914134711410709),(1043,1040446),(1046,59379802611780),(1050,53332153114644),(1052,10134519894),(1057,1040449725517078678),(1058,7933005284632488460420),(1061,468427692459982865),(1064,468430991934431270),(1069,118210990080145),(1071,1044947826982305928),(1077,136902083084342),(1079,47834460495901),(1081,136903425425460),(1083,571992890495352870),(1084,950370033166598281),(1085,628941247698974383220416757902),(1086,1040449725516660871),(1089,6107603012),(1091,69825901109303),(1092,53331213426705),(1093,50583239565331),(1095,16710631478),(1097,1099005318040944749),(1098,454914145604223049),(1100,34088551882790),(1108,47832447107091),(1112,8412616123095850721344),(1113,125351507066933),(1115,936844940499099784),(1116,16710983744),(1118,1148555905367113890),(1120,454903698095915016),(1121,8523710556),(1126,6107602970),(1129,8412616117598292582454),(1132,47834259185671),(1133,67075914219597),(1137,6107619398),(1139,53332018462749),(1141,30240126844950),(1143,8560320698775009263749),(1144,468414497783316497),(1145,932333093527847048),(1150,468427692459999249),(1158,8781695141206782714022),(1160,936859236700323909),(1161,110511053152272),(1163,126457259958377),(1170,140201424388168),(1175,127007486189734),(1181,8523726910),(1182,100066027642934),(1183,109961632350273),(1184,1076487319165960318),(1185,53331213131793),(1189,139650258681920),(1194,136353871921272),(1196,47832447205383),(1200,140200685994144),(1201,7932996253789706584092),(1202,4649056923323908603948),(1203,125357748953229),(1205,876636),(1206,69827176046639),(1210,572013781887410229),(1211,69822948237350),(1213,56630956449865),(1217,215421516141055859897210675204),(1218,314473646016419480950708641836),(1225,1040491),(1230,572024229395554336),(1232,118209714831414),(1238,1040449725718405270),(1242,876598),(1245,544992183452041224),(1248,544991083470569508),(1249,981902380337037398),(1250,73752592523262044281241748),(1251,968389382095954055),(1254,468430992873914404),(1259,4464566973385440542788),(1260,1040449725382860936),(1261,1117012568382709880),(1262,73752887671172173986431108),(1263,1022438075987951764),(1264,8523358263),(1266,6510092317),(1268,53331616145440),(1272,6510256160),(1273,118211191767104),(1277,468430989786742820),(1279,1040494),(1286,3837386691975785865248),(1293,2576128490155799620174094440783916),(1299,1108003720128938134),(1308,932341890627543176),(1315,1108003719927685270),(1316,110510986133649),(1319,1098995421161300116),(1320,1031444175731146949),(1327,1116979029250982008),(1329,7563957791726800871560),(1331,8560329696078257004680),(1337,139654687866944),(1344,56630687899703),(1345,454903698095996936),(1349,572013781216305199),(1354,9113790571682171748500),(1357,120960574890117),(1361,468429890946179080),(1362,109963444289600),(1363,544992186539368455),(1364,9076870068535266394247),(1365,109955995140150),(1366,123314344747336098625716290),(1368,56629010030645),(1369,468430989786742792),(1370,1044949476249731217),(1371,262463237744594294381683556356),(1372,2080875),(1381,4685941425713019625527),(1385,86321596080263),(1387,802216581217963559589350285382),(1388,1044962121036144785),(1390,8486529200182671515712),(1395,74355948493304302285168775),(1397,136902620020800),(1399,136352394838070),(1400,66527634972710),(1410,53332488560657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ea0e0c4b70029 0x4c45e41cb8026 0x74e0098338839f 0xb620eac0130479) (w 0x4c19041e18026 0x7b6009850083cb 0xb7a0fdc0131389 0x4c17441fd8026)) (q (w 0x85600988788407 0x6fa004c0130011 0x4c1df41bf8026 0x8f600983248447) (w 0x211206fc01301bd 0x4c07f424b8026 0x95600985ce81ff 0x2082009c013044d))) (q (q (w 0x39c0164227897e 0x39e15c871c805b 0x61439c807902e9 0x8544ec40798a86) (w 0x41c25b884313b6 0x12644aa41758c02 0x5644f840838106 0xb2c3378657160a)) (q (w 0xadc0c2ca8b1562 0x1fa409888190136 0xa243c788150106 0x89c3ec87a701ce) (w 0x1f12041c803055a 0x47e039811f0142 0x1aac4aa80791019 0x1e9c144878f017e)))) (q (q (q (w 0x14940ed42278106 0x25542b2880d032e 0x49c08885b10b82 0x15c409087c500c2) (w 0x5bc0838307044e 0x1e9c144878f036a 0x12fc40a808301ce 0x92c11f838e8223)) (q (w 0x47c406812101a6 0xc1c4ed876300f2 0x39c0ae84bd096e 0x20844ba878f021a) (w 0x12fc40a80830222 0x1e9a041c0e7034a 0x20e04180d3855a 0x26c4018b050fb1))) (q (q (w 0x2a452f80b08223 0xe420b808500de 0x2160ae824712aa 0x39c04281110df9) (w 0x20a042c4ad01a6 0x33a041c08502ea 0x17244f98a4f01c6 0x612042c2930856)) (q (w 0x1e843d182b70572 0x1e5c04287990016 0x1ea4149886b0526 0x1e72042c2ad0526) (w 0xa4c25688050316 0x1e7a042c4bf010a 0x12dc00a80790e6a 0xa4c00587a1097a))))) (q (q (q (q (w 0xa2c1498779010a 0x26c04184bf055a 0x21ec1f880568017 0x20e04b808e80af) (w 0x19c2042c52b10a1 0x2a0440a408f83a6 0xcfc54a822a812f 0xe9c528409b8b9a)) (q (w 0x136c2e6809b0422 0x286c1ec84c28137 0x209c41088190f86 0xa5415b847108fe) (w 0x1fa415c871d01c6 0x208426287d90d0a 0x132a054c00b0fee 0x19dc32d8b0502b2))) (q (q (w 0x1f6440c8827059a 0xa9415b80a91042 0xa243c781670572 0x78404b40a98f4e) (w 0x5bc144878f12c2 0x1f6405482b90e3a 0x25e3d3800b0fee 0x1d8c1ec87350665)) (q (w 0x38c16e880d052a 0x2a6410816f0412 0x1f0c05482870fd1 0xae438e80970f4e) (w 0x19e436c86730be2 0x2c3fb88210d32 0x2bbc1528819056e 0x4e411140a98f4e)))) (q (q (q (w 0x2c607189610982 0x159440640cf82de 0xa6c40a82a90ce2 0xb94047812905d6) (w 0x1e3c3048819047a 0x1c7405487a70512 0x1602047c0970572 0xab4047409780ea)) (q (w 0x21e04380ac811f 0x1dc1d683731569 0x1de20d8a9b066e 0xc22054c57f1219) (w 0x23c40181790486 0x125c18440e783f2 0x1e9c31181710fce 0x200c437871d055a))) (q (q (w 0x1fdc07387e9011e 0x14ac559408f8016 0x23c14480d281cf 0x34e22f826c811f) (w 0x201a088c2930f3d 0x824407411f8412 0x2a043bc41298fb6 0x23c02c82930516)) (q (w 0x5be156800b0b0e 0xf120bac58b003d 0x23c14980590e6a 0xab44474179855a) (w 0x5e60b7808f02f2 0x10ea0c2c4b10a8d 0x183c1658673013e 0x17c412c8a8b056e)))))) (q (q (q (q (q (w 0xa2c326877914e6 0x1e4c45c80590222 0x11ec04782930842 0x5e40058587003a) (w 0x27c0d94111855a 0x1e4c34c88d90d56 0x5e445c81110842 0x1de40058587011e)) (q (w 0x62e04782930516 0x1640c582a910d5 0x44404782931172 0x6140bf4059855a) (w 0x5e4575886f0e12 0x5bc149800b0b0e 0xab402c808f0c3e 0x2c01187ea8017))) (q (q (w 0xd7413386a280b3 0x44647186b8811f 0x205a0b7c2cf104d 0x8c3fc40b38166) (w 0x2c00687eb100a 0x5fe4d0878282f3 0x61600580230fc5 0x62e2f8899d0665)) (q (w 0x1e6a0f0c0230f01 0x20720fcc7a9097e 0x1a92111c7f3097e 0x89e240847313d2) (w 0x17c440982fb0665 0x89e0aa82268457 0x148211ec56b06c9 0xd3c1cb834506aa)))) (q (q (q (w 0x8fe005852712f6 0x8aa121c5690f29 0x1b3c0c5815900d6 0xae4320866f0cae) (w 0x8ae0058533054a 0x2c4b684050435 0x1ac0ac421b8be2 0x1984337845d0cae)) (q (w 0xae44ff82a5099a 0x2c29987930d32 0xe5c152804e848f 0xd3c005853312f6) (w 0x2b5c4718162809f 0x1a6c1a7800b0006 0xae409b41638cf2 0xfec23f837d0702))) (q (q (w 0x1e4c33b865b02c6 0x4de1a7800b0a66 0x1fba027c2b7009d 0x1f2a0b1c80f097e) (w 0x1d4212bc00b0046 0x1f6a0d8c56d0362 0x1c4212cc7cd097e 0x1faa130c71f097e)) (q (w 0x11fc5564263801a 0x6a134c4cb04cf 0x10543cd401b865e 0xadc152816e84db) (w 0xfe4157416f8436 0x131c4ff88cd02b2 0x18c432a87930996 0x836311820c8437))))) (q (q (q (q (w 0x93e17d824f13ad 0xe0a13ec9670281 0x992033c40100ce 0x3e2132c00b001a) (w 0xab43cc879b0842 0x2c34782650be2 0x99616b878081f3 0x6820e0c4bd0381)) (q (w 0x186c0b484a70232 0x68610b800a8233 0x145210bc0e30c71 0xa1e13a86b101da) (w 0x6ec08780d30e11 0x8e40d881ad036e 0x26b41e287a1032e 0x9d44da879306ea))) (q (q (w 0x289c1a484350016 0x34e0d0810d0bc6 0xad415182cf0521 0x27cc10b83b70e12) (w 0x1e8401981b1028a 0x9d44da8793025a 0x6842f1810d0016 0xce15680d30f2e)) (q (w 0x46c25b82870bd1 0x10ac52382ad0066 0xce0d0810d0bc6 0xc1c2b880a10011) (w 0x26086827502ba 0x1bac384815311cd 0x260868a490012 0x37c4e3841f03cd)))) (q (q (q (w 0x1e2050c0bf0382 0x31c20f879f1086 0x2fc05087090c52 0xab43cc81c10012) (w 0xcc0d0810d097e 0x2c13a80488013 0x7cc0d080330012 0x2415681f88013)) (q (w 0xae41304009889a 0x2625680088067 0x10ac43e811f122d 0x42c00585290a5e) (w 0x210c2d785648093 0x28626d81070382 0xab43cb879f0f42 0x24299852f0a52))) (q (q (w 0xe9c00a40098016 0x1c52063c2dd01c6 0x31c15c87170e6a 0x34e25e80090412) (w 0x209431486110b31 0x6d439a87e10e2a 0x1e40e040df8f26 0x50c3f04079897e)) (q (w 0x4fa085c24d0a6e 0x10442c980d707a2 0x27fc00a83890ad2 0x2f40ea84b70b72) (w 0x7c219812701fa 0x15c403c84bd060e 0x41c00481670242 0x2f406f8716817b))))))) (q (q (q (q (q (q (w 0xadc15c810b017e 0x1e41ba844d01a6 0x2f40b78786817b 0x1e4459800905e2) (w 0x1ff439a87fa817b 0x2f603c80bd0f0a 0x5fc39a807902c5 0x12fc22680bd102e)) (q (w 0x1fec0f387e0817b 0x2fc20f89ad0d56 0x14e400481670242 0x41c421821510be) (w 0x34e0e083630c02 0x1e143c085ad0875 0x85409080bf01a6 0x180442189ad083e))) (q (q (w 0x240b38107017a 0x34e15c8716817b 0x1a9a05ec4ad0179 0x217a03cc00b00f2) (w 0xd8c42181c1042a 0x41c28f80790c02 0x1e414480bc80f3 0xedc12040798012)) (q (w 0x12dc13380151186 0x2bc41658679097a 0x6d455887350bd6 0x190400582b70f26) (w 0x212c0ac40bd8be2 0x1b3c288818b062e 0x19dc33785a90cb6 0x204402a82a50bb6)))) (q (q (q (w 0xbc415c80bd0fa6 0x41c32082b700f2 0x156215800902ce 0x173422082410715) (w 0x5dc3fd8a51076e 0xb2c25684bd096e 0x190415b8ab10e6a 0x1ff206bc0550856)) (q (w 0x15602a80d7095a 0x2f603c80bd0309 0x27fc3ef83b70479 0xb2c33c84ad02ee) (w 0x6d4558873515e2 0x190400582b70f26 0x1ff40d280d281af 0x2402a80bd01ae))) (q (q (w 0x173409a851080ab 0x12f425b817914a2 0x1e425f844d095a 0x15440b873502c6) (w 0x2a02ac4bf089a 0x1c1a05ec07903c2 0x2f415c8785034a 0x12f400a40d38012)) (q (w 0x176c2d481c7149e 0x15415c870701c6 0x240b3810700f2 0x15602a80d30856) (w 0x3b409c8161003d 0xae4115896281a7 0x34c019800905e2 0x12dc5238a271572))))) (q (q (q (q (w 0x2422682b7020e 0x44c2ef84fd097e 0xe52019c0550856 0x12dc2568a4701a6) (w 0x10ac0898033020e 0xce02a85df0012 0x95c02a84fd0455 0x2417880230fca)) (q (w 0x1e40198059056e 0x1f7a011c00b097e 0x5cc37a4059895a 0x158a06bc06100d6) (w 0x35c2838365032e 0xedc41382cb0cf2 0x1ffc15b80090f26 0xae438980790f9e))) (q (q (w 0x5dc25f88050c82 0x12b4019802300b2 0xce25687848047 0x12dc25e811301a5) (w 0x2f415c842b0e0e 0xcc004802300aa 0x8e00482890046 0x7c10880b714a1)) (q (w 0x147c024802d0b9a 0x245c39780b909b6 0xb603c800b0046 0x230c1e380710481) (w 0x11ec1528049856e 0xae438681a50f9e 0x96400485f10a5e 0x1e401687cb089a)))) (q (q (q (w 0x2aac00580230a66 0xbc403c80230a66 0xbca004c00b0012 0xef41c14023841a) (w 0x99c461855f009a 0x1332016c7930a0e 0x1b1c016806b02b2 0x19dc31886790cb6)) (q (w 0xb615c8793054a 0xa544e183d90665 0x82416e87ef0e6a 0x1b3c38885f10b3a) (w 0x190415c82a50cde 0x13615b80090fe6 0xadc01687350455 0x1fcc02687cd0c82))) (q (q (w 0x240b385c70012 0xbec171402d85e2 0x121c13d818f08aa 0xbfc33980050c5a) (w 0x19044138993054a 0x9344ac82b70f26 0x824058870c809b 0xb7400a405582ce)) (q (w 0x1f4402cc4c10972 0x15609480550e2a 0x1c7c40b892f018d 0x6b411689610fb6) (w 0x25940a588990d3e 0x1aac02281b305aa 0x59c02a81970e6a 0x13415b824d0f26)))))) (q (q (q (q (q (w 0x15615c82f1005a 0x87434f80670cf5 0xb5407a814b000a 0x9343c982a50366) (w 0x9a2033c04d056e 0x774035815913d2 0x18dc31382190caa 0x1144548899032a)) (q (w 0x25643c98067035e 0xb402a82b9049a 0x714408404585e2 0x22cc10487d50eb2) (w 0x1142a5854d103a 0x8c004802d009a 0xe0c053867a8047 0x874034869f0a0e))) (q (q (w 0x169c00280d1084e 0x19cc33c817b04a2 0x17c4320824d054a 0xb63c982b7047e) (w 0x8e00480230341 0x1e4c02782b7048d 0x1140b785ee808b 0x1e2c0d082f105e6)) (q (w 0x83400480230f06 0xadc09b404f8342 0xa3c042821f054a 0x68406785ba80ab) (w 0x8e011804f0f22 0x86c13583190a6d 0x10c02581250a12 0x2adc1a5865311d6)))) (q (q (q (w 0x1844320888b0cee 0xab415c847b054a 0x1e4c3f987dd0ff2 0xbf417982b7001a) (w 0x10e00580090046 0x10c001804d0fd5 0x8c17e800d05e6 0x9b2021c00b0012)) (q (w 0x12e0048043055a 0x150c1bb824313fd 0xd7c3e585c50962 0x188c004800b001a) (w 0x13415c802c809b 0xab404587e50fc2 0xd7c17e804b0006 0x8c0048043001a))) (q (q (w 0xdda016c00b0bca 0x171420c84b10452 0x188c004800b0f96 0x19e0348506809f) (w 0xc2f884ff0666 0x19bc367804f0016 0x1aac06082a506da 0x1f94045802d0e6a)) (q (w 0x12c0018959055a 0x10c1af8641056e 0x93400685e50f26 0x2c004802305fa) (w 0xb6144879a8047 0x6619b84090031 0x8c016c2ad0059 0x12c410540438012))))) (q (q (q (q (w 0x38c2e6833b088a 0x10b400a404b892a 0x71c528404f852a 0x2b9c0c040698b9a) (w 0x3fc00f85b70b86 0x173419f80db088a 0x12541d480e30016 0x824552802280f3)) (q (w 0x1160228042810b 0x29e022894b0045 0xe3202ac0550085 0x8c00480a7038a) (w 0x8c23c84dd00aa 0x2417982ad010a 0x1cc00f40558412 0x41435883070242))) (q (q (w 0xa240ae80e30f2e 0x8c40de40858046 0x179c54188c11026 0x212c200806b0636) (w 0x8c13a86eb0f3e 0x8a021c0431166 0x21402180a78512 0x643764043855a)) (q (w 0x38c3cb807b0242 0x66011828902da 0x1143d4842d064d 0x640b688b301c6) (w 0x2417980550086 0x8c0a480a7055a 0x6c3cb4019855a 0x64011828901c6)))) (q (q (q (w 0x209c3d44043855a 0x1e403482bf095e 0x8c14483a901c6 0x9f2022c2ad0032) (w 0x1254021804506ea 0x642fa80e30752 0x8343844043855a 0xae402182ad0032)) (q (w 0x8c144827e8033 0x2c00c82ad0012 0xf64236809a8033 0xf1412086611186) (w 0x2415682b7054a 0x245c21a85290a3e 0x17c4038869913fe 0x14bc15c870d01c6))) (q (q (w 0x2c00c85330412 0x41402b85128047 0xafc0ae80230bc2 0xae441385690e1a) (w 0x147c004860913fe 0x245c26d8533098a 0x8e00c800b0412 0x4a2021c2ad0789)) (q (w 0x82448b8023038a 0x6429785330012 0xf6406340238016 0xadc15283c50cc2) (w 0x1cbc21a8529055a 0xae438a869913fe 0x6429780230a66 0x17940a840458016)))))))) (q (q (q (q (q (q (q (w 0x74c19340558016 0x1cbc21a8055078a 0x14cc29780450252 0x6400580230d4e) (w 0x1540fe804280ab 0x8c35380450252 0x14bc29984350a3e 0xf12011c00b0032)) (q (w 0x14cc21a82ad041a 0xbcc00580190a5e 0x122011c0090046 0x1e0c23d82a50be2) (w 0x6429787dd0ff2 0x240058023001a 0x15842088020808b 0x11b409e812b002a))) (q (q (w 0x2fc04f88c30e1e 0x14339824107b2 0xbfc2fc80710cc2 0x93407c895902ce) (w 0xadc32082b913fe 0x1e4c4c982650be2 0x64294852f0a66 0x114004800b0046)) (q (w 0x222c1268028800b 0x6743c886110b22 0x14cc02280050fd6 0x8c00680190a5e) (w 0x402640058016 0xbcc156826d0116 0x14cc00485e5000a 0x1600580230032)))) (q (q (q (w 0x1f543ed84210265 0x14a429987cd0f96 0x2c011800d0032 0x11ec1a540218012) (w 0xadc26482f30d32 0x1e1c21080010c22 0x1f8440487ef101e 0x3400c852f000a)) (q (w 0x84004800b0046 0x86004802d000b 0x14bc29982890085 0xa600580050032) (w 0x33417388c31295 0x11ec41a8591056e 0x14cc0108029055a 0x8c00680190a5e))) (q (q (w 0x22a00cc0050016 0x641798289055a 0x2400580230bca 0x261fb8005800a) (w 0x192411980250c55 0x94c05a80fb0b56 0x15b443b828306a6 0x4542b581b51596)) (q (w 0x2e16385330f26 0x1e3a00cc005029d 0x140c84021829e 0x1e6c04489f28047) (w 0x168a012c00513c2 0x4c2d94029800a 0xdac11681bf0a2e 0x13c1f983031472))))) (q (q (q (q (w 0x1429a817d0936 0xb639485168027 0x11b42388109061d 0x2a0416680710722) (w 0x14cc0c8882713fe 0x27843d383c50f46 0x1dec21a849b09ba 0x1407485f104ea)) (q (w 0x5e24480168087 0x11600280e90676 0x1b401280430336 0x1f437f4025800a) (w 0x3a425f818701b2 0xe40784043800a 0xa439d803984aa 0x12e40f280271072))) (q (q (w 0x3a402187f90de6 0x4ea021c00502ba 0x8dc47882b10246 0x98402180991096) (w 0x7e411184dd0566 0x82412c853300da 0x1400b4043800a 0x3a402180910676)) (q (w 0x1bc01c4017800a 0x9c0628029003e 0x12e40ae80e903ca 0x2bc4924039800a) (w 0x1f5401c86ef00c6 0x1dec159870d0972 0x1b4104879704ea 0x5c26e8129000a)))) (q (q (q (w 0xe437c4043804a 0x204438b881700c6 0x272024c2750ef6 0x1ac425881d062e) (w 0x9d43bd849b00c6 0xb2026c0050a66 0x15e400f85970386 0x6fc0e583170052)) (q (w 0x23bc12d84f7018a 0x126c01d86250dfe 0x136c03680e9086a 0x1c7c002853502fa) (w 0x2a04024804d038a 0x131422682090566 0x1e82016c533002e 0xb43d48a81038a))) (q (q (w 0x5c226820900da 0xb60128043000a 0x5c01680450039 0x22404a4017804a) (w 0x39a016c0050b0e 0x1962021c06b046e 0x208402186fd0072 0x10e002806d0f4e)) (q (w 0x1f6402181c51029 0xb4104844d1042 0x5e01280171042 0x96002893d0735) (w 0x1a2016c0050b7d 0x3a42718025097a 0x5c00c8005005a 0x17c00981c88087)))))) (q (q (q (q (q (w 0x15c074806f0766 0x4e002820902ba 0x7a022c0050659 0xa437480450026) (w 0x209c31282bf1112 0x14cc03680e90c12 0x113417982b30e0e 0x10c26e85ef0736)) (q (w 0x23f2009c005002e 0xe43c486e9069e 0x14cc0098791038a 0x113417982b30e0e) (w 0x13742f782090736 0x4e00280170086 0x114236866b0dd1 0x1c1c00980c50a1e))) (q (q (w 0xe6c22682f30566 0x5c02184dd0bde 0x12c49e4013800a 0x1400b839b0026) (w 0x5c01040138032 0x4e00480050026 0x10ac00384bd0271 0xd044614007800a)) (q (w 0x1e0444387e2802f 0x1ce40e040218fd6 0x11629489fa8087 0x1c5c23180cb0df1) (w 0x9c441c80450166 0x14021818d0346 0x216c1ea86e88097 0x1c1c2f880e10bd6)))) (q (q (q (w 0x16c025878902fe 0x4c15985fd0042 0x8600280a10ef6 0x3640ae8571003d) (w 0x1c7407080430346 0x8601080050566 0x1f943e5800b0fc5 0x17ac2d540438fd6)) (q (w 0x17c408a803d0562 0x2aa01ec2a112d6 0x8ec00f80930f62 0x1bfc12d8037037e) (w 0x19ac07080d902ba 0x63401e825904c2 0x126c4dd804500c2 0x10c02d847b098a))) (q (q (w 0x2ca01ec0050026 0xf6159803d13c2 0x5413784310c0d 0x23415584f70ab2) (w 0x9843358557006e 0x27843f58259033a 0x136c2ef80b90a6a 0xacc262849b007a)) (q (w 0x1dfa01ec0050026 0x1e043c5817f066a 0x1dec00984dd007a 0x236c2d28876807b) (w 0xac430382410be2 0x6d42aa856d0542 0x10e2f8847b09ba 0x126c177856112a9))))) (q (q (q (q (w 0x84c5544045800a 0x14d402281a3003e 0x10c40a84db0bbe 0xb1c159871d01b2) (w 0xf43f4878f1042 0x8600280130042 0x3840ae80d90175 0xa7a01ec005020e)) (q (w 0x82021c155044e 0x10449d4021897e 0x106c262862508f6 0x118c37982c70a86) (w 0xbc400687f90f06 0x843fb80130fba 0x11ec44988c28083 0x1314009849b006e))) (q (q (w 0x10c3f88711000a 0x59402087cd0016 0x343fc84630de6 0x1fdc3c187dd0fe6) (w 0x2e3bd80130042 0x4c3cc816b002d 0x7e200bc005098a 0x902010c00500da)) (q (w 0x1d5421b867b0a76 0x81c0c681d90e9e 0x14a40da88c3002e 0x2843d187a102d6) (w 0x150c26284dd00da 0x5e01080050026 0x1e643cb87a30669 0x14036801309ba)))) (q (q (q (w 0x1dec010839b002e 0x1b43cd4017800a 0x30c0474021800a 0x5c0104037887e) (w 0x1b43d340178016 0x1400580170083 0x14cc270866c8017 0xbf42d684210be2)) (q (w 0x4c26e89e10f02 0x260c2284017889a 0xacc21c88350056 0x1fac3c8847b0842) (w 0x4c006877b002e 0x104a00bc0050016 0xae00285030b82 0x164c0df86ad0df9))) (q (q (w 0x12e433889db0ac2 0xac0f681f50afa 0x150c4f2871d01c2 0x1400987e908f6) (w 0x7b4101863a8057 0x199c12e81270826 0x12e45698027003e 0x140ae80e103ca)) (q (w 0x4c3b987e8804f 0x9c32c40438fb2 0x208401580430dfa 0x5e00b878f13c2) (w 0x10e4461844b0f41 0x1ea413f849b0a52 0x1e640a38421001a 0x4c226806d098a))))))) (q (q (q (q (q (q (w 0x10400b800b000a 0x952005c005002e 0x21ca00bc00502be 0x2a013c0050026) (w 0x2784131400b8012 0x14009806d0f32 0x89426885968057 0x102c395892f0c2a)) (q (w 0xac3f440418aee 0x67a013c013004e 0x14139402b800a 0x11600280ee8087) (w 0x392025c00501a9 0x14249404d800a 0x156002849a809f 0x138a02bc00510e5))) (q (q (w 0x1406c405f800a 0x1a600284e480c3 0x13b2008c0050021 0x1406e406f800a) (w 0x1f6002818280f3 0x1aba042c00503c9 0x1421b408d800a 0x25600283fc811f)) (q (w 0x122204dc0050721 0x14170409d800a 0x28600280e0813f 0x96a053c00501d1) (w 0x1403640af800a 0x11e002804680db 0xe6a058c0050739 0x1407540b5800a)))) (q (q (q (w 0x160028088816f 0x1b43ce88870121 0x322044c00b003a 0x2e60508121046a) (w 0x15ac43b82b106d1 0xd7c04581150ada 0x17940068af10002 0xacc2a040bd836a)) (q (w 0x2425988208183 0x4c03680bd13c2 0x9e0138089095a 0x12b401380090115) (w 0x9e009806d0112 0x1b43ce89e10121 0x12b4044c00b003a 0xd7c4f0808a817b))) (q (q (w 0x4c2f2800d017a 0x502045c06d0112 0x123c23b82ab079e 0x5c4004881500aa) (w 0x30425884a70142 0x2401384ad0026 0x243d3808b0112 0xca013c06d0116)) (q (w 0x1e3a019c0270016 0x4c01985bd0012 0x1fa2005c00b004e 0x343fc401384c6) (w 0x7404840278fee 0x2e00c800a8067 0x1c5a02ac06d0f31 0x41c2158843000e))))) (q (q (q (q (w 0xbc2ab81888113 0x221c04483430132 0xacc02f8005020e 0xbe00582c7009e) (w 0x1e01780070049 0x1e00389e10f01 0x1e00389e10f05 0x1e643cd800513e5)) (q (w 0x140bb4007800e 0x6400387df0fda 0x18405080ba800b 0x93c08b4007820e) (w 0x234c3bf846f061a 0x1dec383815d000e 0x278424e800b0f0e 0x27843c24007800a))) (q (q (w 0x27843c74007800e 0x75c1c94007800e 0x5ac2f8830d0872 0x1e7c3ce87a3086a) (w 0x1de401e88b10016 0xbe0058007000a 0x13421f824b1221 0x216c03d80bf0096)) (q (w 0x131c0a983f50dd6 0x14fa025c47d0996 0x16d41c18037039a 0x8140cc84df0846) (w 0xa642a288950c16 0x14bc02587971162 0x1dec017870908fa 0x1e743d187790f3e)))) (q (q (q (w 0x2c00280070f4e 0x27843cd40058032 0x16002802d000a 0x209c4ff82cd0cc1) (w 0x240368004800f 0x534124809a800b 0x8c4ff81b90596 0x1e8c3d38add104e)) (q (w 0x13f413a877b000a 0x11a016c00b09ae 0x643c7402f831a 0x1a6415881e8806f) (w 0x209c17a85f100e2 0xda025c7931326 0x4243cb403793c2 0xb4187815d03f6))) (q (q (w 0x1c438480a7009e 0x26c238846d0be2 0x8c4ff88270442 0x1e9c3d1879f0a5e) (w 0x2c00287930096 0xbf2011c04b011a 0x278400c87870a5e 0xdc0058005089a)) (q (w 0x1e9c297827e805b 0xb401bc00b0f3e 0x24002844d0046 0x74002402380da) (w 0x643c340058046 0x2c4f080b0803b 0x9200ec00b003a 0x278400c8783012a)))))) (q (q (q (q (q (w 0xf449e4023800a 0x93c44183a0804b 0x943bf88d3090a 0x209c16482c30cf2) (w 0x2c07b82b10f02 0x8c3c989e10032 0x16f2012c01d0a5e 0x94016c9e10032)) (q (w 0x8e0118005098a 0x8c2c384ad0009 0x1425680208047 0x25ec4c240218046) (w 0x17c415880210202 0x29c00d4023803a 0x8c1a84025800a 0x17c415884950212))) (q (q (w 0x840538005009e 0x2784012877f127a 0x1e4c00c801d0a5e 0x1422684c5005a) (w 0x97c4e640238042 0x1a6c319819903b6 0x25dc012c6790cee 0x6d40a68af11152)) (q (w 0x1d3455381b90202 0x14bc002800109ae 0xb62f88021003a 0x2702025c5f9011d) (w 0x12c0d7896d005e 0x1254022809f0b86 0x742f880050262 0x12e0368708805f)))) (q (q (q (w 0x14f40fd80410029 0x5a43cb87a1065e 0x13c03680a7013a 0x1c03386328083) (w 0x74297867705fe 0x69c34c82a70042 0xbc0258021005a 0x1b43d140078f26)) (q (w 0xde40f18110805f 0xf0c0ef85a10576 0x75c0ff814d09d6 0x104003855d0326) (w 0x426280b5005a 0x8400e852f000a 0x8c01787930be2 0x1b401b40018032))) (q (q (w 0x8c010844d0002 0x11c10781a88003 0x1140278141016e 0x27843d340058016) (w 0x64000878f00da 0x1a42e180048003 0x60048000800b 0x10a003c06d0f4d)) (q (w 0x40fb401d8062 0x8e01e82608043 0x82016c13900dd 0x148c50680218cde) (w 0x165201bc4d70542 0x12ec016403d8ace 0x10603687a8805b 0x20740318157006d))))) (q (q (q (q (w 0x203c0da82010a5e 0xf201bc00b0002 0x5b403d81bf070a 0x13642b480370dfe) (w 0x2084159871f05ba 0x1b43d48009101e 0xde000800b0fb6 0x205c29e894104ed)) (q (w 0x71c00a8407006e 0xacc38f82dd015e 0x243d487910c4a 0x6ac036804f0032) (w 0x20143ed87eb0076 0xde000800b0f26 0x4e00080570025 0x7ec37b846d0d59))) (q (q (w 0xacc38a803902ba 0x13c3cf87d1014e 0xb04010403d8016 0x32c3794021858a) (w 0x84141809901e6 0x1fcc26b81b50402 0x7c2010c52f0f9a 0x14f4142404386c2)) (q (w 0x101c2bd80210166 0x71c16e801507b2 0x13c0fc87f70f9a 0x4005802d008a) (w 0xb616e86348043 0x4840398029003d 0x4c42ab8045060e 0x167c08080248053)))) (q (q (q (w 0xa0c14082c50582 0xb4031802901e6 0x6d4454820115e2 0x1bba012c525154e) (w 0x1e5c031802d8072 0x6d42928af1004a 0x19bc367815a804b 0xbe415082c50562)) (q (w 0x55c00082371032 0x11c01c86fc808f 0x71c16e801507b2 0x1e4c01280070fb2) (w 0xf40108045009e 0x1f5403140258026 0x299a023c0590f2e 0xa402489130a7a))) (q (q (w 0x71c00a84070262 0x416e8045009e 0x1bac29e8ad88053 0xb7400a80290f42) (w 0xb4022804f038e 0x2a2014c52f008e 0x14f44ed80150086 0x20540e382dd0aea)) (q (w 0x8401280290fb2 0x11401e804f0f26 0xb6a010c00b0026 0x1da012c037097e) (w 0x292406280298206 0xacc38c80630dc2 0x132a016c0a7089a 0x10e384848302a6))))))))) (q (q (q (q (q (w 0x1bac52480291035 0x11343c9802d0086 0x1e5a014c52f014e 0x1a014c029127e) (w 0xcc01e80290cb2 0x401280370026 0x401980370042 0xb7421e400780da)) (q (w 0x2d43bf82b30e0e 0x2401b8013000e 0x6ac00d40078032 0x6e00080070fb6) (w 0x4c00d84b3000d 0x5c53180f0800f 0x1bfa00dc15f010a 0x2774236866b06ae))) (q (q (w 0x13c1ba842b00fa 0x3b2010c00b0002 0x5d408e807f014a 0x440e38ad30172) (w 0x2bc0df800b009e 0x18c38f85570dfe 0xdd401087f90566 0x20143e3881d009e)) (q (w 0x43c8880f0a62 0x401d81ab0016 0x1c00c80010082 0xe444486f28023) (w 0x8625f82b30e22 0x12e406284c101d9 0x27740298050804b 0xa6005804f02ea)))) (q (q (q (w 0xa423585c30039 0x11402780250242 0x1242ba85d902ba 0xcc15983750e5e) (w 0x17200ec0010016 0x2ac0f589df045e 0x29c13c8093079e 0x9620b85750bb2)) (q (w 0x11240df83cf0159 0x7c2178079025e 0x29c062804f004a 0x4bc03c4025882e) (w 0x9e4056801f037e 0x5420b802507a6 0x21a00ac0c50972 0x80c1888245082e))) (q (q (w 0x10340414015802a 0x29c01480150746 0xfa00ac5750bb2 0x1d4193833d0102) (w 0x145a00fc0a7002a 0x2b430a81cf045e 0xdbc1888417116e 0x80c00785750bb2)) (q (w 0xc401a802b11e6 0x155c007c01f002a 0x1c6438b80630dc2 0x1cbc25f8a81003a) (w 0xcc01082b306ea 0x400380110f26 0xa840f740158016 0x8dc04c8aa303ba))))) (q (q (q (q (w 0x1c1c01c86e900d6 0xacc00a878b0f0e 0x1c1ba872f0066 0x5600580010022) (w 0x11b4002c00b0009 0x2437e80330cd6 0x41ba803902ba 0x3e0b2800e803b)) (q (w 0x5400e80090cb1 0x5600c8011000e 0x179c19182ff0ea5 0x1ac200884b08ba) (w 0x14c406780390dd6 0x7600580b1005e 0x1b43d0800f0dd5 0x1d3400e804b1286))) (q (q (w 0xdd425f80330b8e 0x405880b50ef6 0x5400880070016 0x9d4036808c801f) (w 0x3e0098015001e 0x28c0b484950009 0x1c3f5800106ea 0x4a002c001001e)) (q (w 0x1600780050232 0x15408c80010081 0x10d4002c00f000a 0x14bc0018022800f) (w 0x2c0028001101e 0x194146400f93ca 0xa842ae85a5084a 0x16c416889503a2)))) (q (q (q (w 0x5fc002852f08f6 0x1f6c3d9852f0006 0x1f1c40787a9001e 0x140058001103a) (w 0xc01380910032 0x14410880f0a5e 0x3e0058001000e 0x14bc00184ad004d)) (q (w 0x2c000880f1042 0x60078007000a 0xe03d841b002d 0x1bf40ab89f10009) (w 0x1964003800d0006 0x1e9c3ec8007001a 0x1c000800d1006 0x12e404b801a8007))) (q (q (w 0x1bf2007c007001a 0xc7c030800f1096 0x4006880d0a62 0x19640058007000a) (w 0x1c000800d0f4e 0x1c000800d0fee 0xc000800d1006 0xc18f8591000e)) (w 0x40068803101a 0x12cc0058007000a 0x3680090002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h15 h20 h28 h30 h44 h58 h59 h62 h64 h76 h79 h92 h108 h111 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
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
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4136,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),Z2029,(R u62 (R u30 Z3167 30) 62)⟩,⟨Z286,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2344,Z3598⟩,⟨(R u76 Z542 76),(R u92 Z1651 92),Z2613,Z3941⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1843 u44 44) u164 164),Z2850,Z4054⟩⟩,⟨⟨⟨Z35,Z4166,Z35,Z35⟩,(R u21 Z1144 21),(R u57 Z2067 57),(R u120 Z3308 120)⟩,⟨Z391,(R u62 (R u30 Z1504 30) 62),(R Z2381 u126 126),Z3649⟩,⟨(R (R u76 Z613 76) u108 108),Z1727,Z2649,Z3983⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4072⟩⟩,⟨⟨Z88,Z1222,(R Z2164 u108 108),Z3412⟩,⟨Z465,Z1554,(R u111 (R u79 Z2428 79) 111),Z3769⟩,⟨(R Z723 u94 94),Z1760,(R u120 Z2684 120),Z3999⟩,⟨Z980,(R u37 Z1911 37),(R u121 Z2943 121),Z4094⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R u111 (R u101 Z2304 101) 111),Z3495⟩,⟨(R u76 Z497 76),(R u79 Z1587 79),Z2553,Z3896⟩,⟨(R u79 Z806 79),Z1797,(R u120 Z2791 120),Z4036⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),(R u121 Z3040 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4142,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1103 85),Z2044,Z3211⟩,⟨Z291,(R u92 (R u76 Z1426 76) 92),(R u62 Z2348 62),Z3609⟩,⟨(R u76 Z546 76),(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u59 59) u179 179),Z3946⟩,⟨(R u85 (R u65 Z873 65) 85),Z1854,(R u120 Z2892 120),Z4058⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1167 85),(R u57 Z2080 57),Z3318⟩,⟨Z403,(R u30 Z1511 30),(R u111 Z2413 111),Z3665⟩,⟨(R u79 Z647 79),Z1734,(R u20 Z2656 20),Z3987⟩,⟨(R Z932 u84 84),(R u101 Z1892 101),(R u121 Z2930 121),Z4078⟩⟩,⟨⟨(R u1 Z102 1),(R Z1229 u84 84),Z2168,Z3424⟩,⟨Z477,Z1562,(R (R (R Z2457 u44 44) u47 47) u176 176),Z3813⟩,⟨(R u111 (R u79 Z766 79) 111),Z1765,(R u37 (R u21 Z2710 21) 37),Z4003⟩,⟨(R Z984 u84 84),(R u101 Z1934 101),(R u121 Z2975 121),Z4102⟩⟩,⟨⟨(R u20 Z157 20),(R u30 Z1294 30),(R u111 (R u101 Z2316 101) 111),Z3503⟩,⟨(R u76 Z501 76),(R u79 Z1595 79),(R (R Z2565 u58 58) u178 178),Z3902⟩,⟨(R u79 (R u76 Z810 76) 79),Z1808,Z2806,Z4040⟩,⟨(R u21 Z1050 21),(R u111 (R u101 Z1986 101) 111),(R u92 Z3091 92),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u120 Z2049 120),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R (R Z321 u5 5) u15 15),(R u92 (R u76 Z1436 76) 92),Z2362,Z3632⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1698 65) 101),Z2639,Z3951⟩,⟨(R u20 Z895 20),(R Z1868 u108 108),(R u120 Z2907 120),Z4064⟩⟩,⟨⟨(R u65 Z64 65),(R u20 Z1188 20),(R u121 Z2102 121),Z3323⟩,⟨(R u1 Z408 1),(R u62 (R u30 Z1515 30) 62),(R u111 (R u79 Z2417 79) 111),Z3689⟩,⟨Z671,Z1750,(R u20 Z2663 20),Z3991⟩,⟨(R u20 Z943 20),(R u101 Z1898 101),(R u121 Z2934 121),Z4083⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3430⟩,⟨(R Z481 u12 12),(R Z1576 u15 15),(R u111 Z2464 111),Z3821⟩,⟨Z777,Z1774,(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨(R u20 Z995 20),(R u101 Z1939 101),(R u121 Z2982 121),Z4106⟩⟩,⟨⟨Z174,(R u92 Z1328 92),(R u62 Z2332 62),Z3519⟩,⟨Z505,Z1606,Z2588,Z3907⟩,⟨(R u76 Z816 76),Z1814,(R Z2829 u56 56),Z4044⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R u62 (R u57 Z3106 57) 62),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u120 Z2054 120),(R u120 Z3295 120)⟩,⟨(R Z349 u69 69),(R u21 Z1462 21),Z2373,Z3639⟩,⟨(R u79 Z557 79),Z1723,Z2644,Z3955⟩,⟨(R u20 Z899 20),(R u37 Z1875 37),(R u120 Z2911 120),Z4068⟩⟩,⟨⟨(R u65 Z69 65),(R Z1206 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328⟩,⟨(R u65 Z446 65),(R u62 (R u30 Z1519 30) 62),(R u111 (R u79 Z2424 79) 111),Z3742⟩,⟨(R Z718 u94 94),Z1754,Z2676,Z3995⟩,⟨Z954,(R u37 Z1906 37),(R u121 Z2938 121),Z4088⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),(R u111 Z2214 111),Z3471⟩,⟨Z491,(R u79 Z1582 79),Z2511,Z3825⟩,⟨(R (R Z798 u12 12) u15 15),Z1787,Z2753,Z4015⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),Z1958,(R u121 Z3036 121),Z4111⟩⟩,⟨⟨(R u76 Z182 76),Z1355,Z2340,Z3525⟩,⟨(R (R Z533 u12 12) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2592,Z3911⟩,⟨(R u76 Z822 76),Z1822,(R u120 Z2839 120),Z4050⟩,⟨(R u85 Z1073 85),Z2020,(R u57 Z3118 57),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4138,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u30 (R u21 Z1081 21) 30),(R Z2034 u56 56),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z287,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2345 62),Z3601⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1656 u94 94),(R (R Z2615 u59 59) u179 179),Z3942⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1844 u44 44) u164 164),Z2858,Z4055⟩⟩,⟨⟨(R u1 Z37 1),(R Z1154 u151 151),(R u57 Z2070 57),(R u120 Z3310 120)⟩,⟨Z392,(R u30 Z1506 30),(R u111 Z2409 111),Z3651⟩,⟨Z618,Z1728,Z2650,Z3984⟩,⟨Z929,(R u101 Z1889 101),(R u57 Z2927 57),Z4073⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1223 120),(R Z2165 u108 108),Z3415⟩,⟨Z466,Z1557,(R u111 Z2429 111),Z3773⟩,⟨(R u111 (R u79 Z754 79) 111),Z1761,(R u120 Z2685 120),Z4000⟩,⟨Z981,(R u37 Z1913 37),(R u121 Z2944 121),Z4097⟩⟩,⟨⟨(R u20 Z147 20),(R u121 Z1280 121),(R u101 Z2310 101),Z3496⟩,⟨(R u76 Z498 76),Z1588,Z2560,Z3898⟩,⟨(R u79 Z807 79),Z1799,(R u120 Z2792 120),Z4037⟩,⟨(R u21 Z1045 21),(R u37 Z1974 37),(R u121 Z3041 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4143,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1105 85),(R u120 Z2045 120),(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z293,(R u92 (R u76 Z1430 76) 92),Z2351,Z3610⟩,⟨(R u76 Z547 76),(R u37 (R u1 Z1677 1) 37),Z2627,Z3948⟩,⟨(R u85 (R u65 Z875 65) 85),Z1857,(R u120 Z2902 120),Z4059⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1168 85),(R u121 Z2093 121),Z3319⟩,⟨Z404,(R u30 Z1512 30),(R u111 Z2414 111),Z3666⟩,⟨(R u79 Z648 79),Z1735,(R u20 Z2657 20),Z3988⟩,⟨(R Z933 u84 84),(R u101 Z1894 101),(R u121 Z2931 121),Z4080⟩⟩,⟨⟨(R u1 Z103 1),Z1235,(R Z2169 u108 108),Z3425⟩,⟨Z478,Z1566,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3816⟩,⟨(R u111 (R u79 Z769 79) 111),Z1770,(R u37 (R u21 Z2716 21) 37),Z4004⟩,⟨(R Z985 u84 84),(R u101 Z1936 101),(R u121 Z2976 121),Z4103⟩⟩,⟨⟨(R u20 Z160 20),(R u30 Z1305 30),(R u111 (R u101 Z2317 101) 111),Z3505⟩,⟨Z502,(R u79 Z1596 79),(R (R Z2567 u58 58) u178 178),Z3903⟩,⟨(R u79 Z811 79),Z1810,Z2823,Z4041⟩,⟨(R u21 Z1053 21),(R u101 Z1988 101),(R u92 Z3096 92),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4149,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),Z2050,(R (R (R Z3237 u47 47) u59 59) u191 191)⟩,⟨(R u79 Z331 79),(R u92 (R u76 Z1439 76) 92),Z2366,Z3633⟩,⟨Z554,(R u101 (R u65 Z1703 65) 101),Z2641,Z3952⟩,⟨(R u20 Z896 20),(R Z1869 u108 108),(R u120 Z2908 120),Z4065⟩⟩,⟨⟨(R u65 Z65 65),(R u20 Z1193 20),(R u121 Z2106 121),Z3325⟩,⟨(R u1 Z415 1),(R u62 (R u30 Z1516 30) 62),(R u111 (R u79 Z2418 79) 111),Z3690⟩,⟨(R u30 Z674 30),Z1751,(R u20 Z2667 20),Z3992⟩,⟨(R u20 Z944 20),(R u101 Z1901 101),(R u121 Z2935 121),Z4084⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3447⟩,⟨(R u76 Z486 76),(R Z1577 u15 15),(R Z2487 u108 108),Z3822⟩,⟨Z792,Z1775,(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨(R u20 Z996 20),(R u101 Z1940 101),(R u121 Z3026 121),Z4107⟩⟩,⟨⟨(R u76 Z176 76),(R Z1339 u94 94),Z2333,Z3521⟩,⟨Z512,(R u30 Z1608 30),Z2589,Z3908⟩,⟨Z817,Z1817,(R Z2830 u56 56),Z4045⟩,⟨(R u85 Z1064 85),(R u111 (R u101 Z1998 101) 111),(R u62 (R u57 Z3111 57) 62),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4157,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R u120 Z2056 120),(R u120 Z3298 120)⟩,⟨Z353,(R Z1496 u94 94),(R Z2376 u126 126),Z3641⟩,⟨Z558,Z1724,Z2645,Z3956⟩,⟨Z903,(R u37 Z1879 37),(R u57 Z2923 57),Z4069⟩⟩,⟨⟨(R u65 Z70 65),Z1216,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3351⟩,⟨(R u65 Z449 65),(R u62 (R u30 Z1520 30) 62),(R u111 Z2425 111),Z3749⟩,⟨Z719,Z1755,(R u120 Z2678 120),Z3996⟩,⟨Z956,(R u37 Z1907 37),(R u121 Z2939 121),Z4090⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),(R Z2220 u108 108),Z3473⟩,⟨Z492,Z1583,(R u121 Z2516 121),Z3854⟩,⟨(R (R Z800 u12 12) u15 15),Z1788,(R u62 Z2770 62),Z4016⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R u37 Z1959 37),(R u121 Z3037 121),Z4113⟩⟩,⟨⟨(R u76 Z185 76),Z1358,(R u62 Z2341 62),Z3545⟩,⟨(R (R Z534 u12 12) u15 15),(R u92 Z1639 92),Z2593,Z3913⟩,⟨Z830,Z1831,(R u120 Z2840 120),Z4051⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2022,(R u121 Z3143 121),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4140,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1083 21),(R Z2035 u56 56),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z288,Z1393,(R u62 Z2346 62),Z3606⟩,⟨(R u79 (R u76 Z544 76) 79),Z1659,(R (R Z2616 u59 59) u179 179),Z3944⟩,⟨(R u85 (R u65 Z862 65) 85),Z1845,(R u120 Z2888 120),Z4056⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1156 85),(R u57 Z2074 57),(R Z3313 u126 126)⟩,⟨Z400,(R u62 (R u30 Z1507 30) 62),(R u111 Z2411 111),Z3661⟩,⟨(R (R Z639 u5 5) u15 15),Z1729,(R u20 Z2651 20),Z3985⟩,⟨(R Z930 u84 84),(R u101 Z1890 101),(R u57 Z2928 57),Z4074⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1224 120),(R Z2166 u108 108),Z3417⟩,⟨Z469,Z1558,Z2435,Z3774⟩,⟨(R u111 (R u79 Z760 79) 111),Z1762,(R u120 Z2690 120),Z4001⟩,⟨Z982,(R u101 Z1932 101),(R u121 Z2945 121),Z4098⟩⟩,⟨⟨(R u20 Z151 20),Z1282,(R u101 Z2311 101),Z3500⟩,⟨(R u76 Z499 76),(R u79 Z1589 79),(R (R Z2562 u58 58) u178 178),Z3899⟩,⟨(R u79 (R u76 Z808 76) 79),Z1800,(R u120 Z2795 120),Z4038⟩,⟨(R u21 Z1046 21),(R (R Z1983 u47 47) u167 167),Z3052,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4145,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R u120 Z2047 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z296 u69 69),(R u92 (R u76 Z1432 76) 92),Z2356,Z3611⟩,⟨(R u76 Z548 76),(R u37 (R u1 Z1678 1) 37),Z2630,Z3949⟩,⟨Z883,(R Z1865 u108 108),(R u120 Z2903 120),Z4060⟩⟩,⟨⟨(R u1 Z45 1),Z1182,(R u121 Z2096 121),Z3321⟩,⟨Z405,(R u62 (R u30 Z1513 30) 62),(R u111 (R u79 Z2415 79) 111),Z3668⟩,⟨Z650,Z1737,Z2661,Z3989⟩,⟨Z936,(R u101 Z1895 101),(R u121 Z2932 121),Z4081⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),Z2170,Z3427⟩,⟨Z479,Z1571,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3817⟩,⟨(R u111 (R u79 Z770 79) 111),Z1771,(R u37 (R u21 Z2719 21) 37),Z4005⟩,⟨(R u20 Z992 20),(R u101 Z1937 101),(R u121 Z2980 121),Z4104⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3506⟩,⟨Z503,(R u79 Z1598 79),Z2583,Z3905⟩,⟨(R u76 Z814 76),Z1811,Z2824,Z4042⟩,⟨(R u21 Z1057 21),(R u111 (R u101 Z1995 101) 111),(R Z3099 u108 108),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4151,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R u120 Z2051 120),(R u111 Z3240 111)⟩,⟨(R u79 Z334 79),(R u92 (R Z1442 u84 84) 92),Z2368,Z3635⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1704 65) 101),Z2642,Z3953⟩,⟨(R u20 Z897 20),(R Z1870 u108 108),(R u120 Z2909 120),Z4066⟩⟩,⟨⟨(R u65 Z67 65),(R u20 Z1194 20),Z2117,Z3326⟩,⟨(R u1 Z420 1),(R u30 Z1517 30),(R u111 Z2420 111),Z3694⟩,⟨(R u30 Z677 30),Z1752,(R u120 Z2674 120),Z3993⟩,⟨(R u20 Z945 20),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4085⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3469⟩,⟨(R u76 Z488 76),(R Z1578 u15 15),Z2488,Z3823⟩,⟨Z793,Z1782,(R u101 (R u85 Z2745 85) 101),Z4011⟩,⟨(R u20 Z1001 20),(R u101 Z1941 101),(R u121 Z3027 121),Z4108⟩⟩,⟨⟨(R u76 Z178 76),Z1341,(R u62 Z2335 62),Z3522⟩,⟨Z528,(R u30 Z1609 30),Z2590,Z3909⟩,⟨Z819,Z1818,(R u120 Z2837 120),Z4047⟩,⟨(R u85 Z1066 85),Z2011,(R u62 (R u57 Z3112 57) 62),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4160,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R u120 Z2057 120),(R u120 Z3299 120)⟩,⟨(R Z377 u136 136),(R u30 Z1501 30),(R Z2378 u126 126),Z3644⟩,⟨(R u92 (R u76 Z599 76) 92),Z1725,Z2646,Z3958⟩,⟨Z908,(R u37 Z1880 37),(R u57 Z2924 57),Z4070⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1217 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3375⟩,⟨Z455,(R u30 Z1521 30),(R u111 (R u79 Z2426 79) 111),Z3756⟩,⟨(R Z720 u94 94),Z1756,(R u120 Z2679 120),Z3997⟩,⟨Z962,(R u37 Z1908 37),(R u121 Z2940 121),Z4092⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),(R u37 Z2284 37),Z3488⟩,⟨Z495,(R u79 Z1585 79),Z2541,Z3866⟩,⟨(R u79 (R u76 Z804 76) 79),Z1791,(R u62 Z2771 62),Z4034⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),(R u37 Z1961 37),(R u121 Z3038 121),Z4114⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2342,Z3548⟩,⟨(R u79 (R u76 Z539 76) 79),(R u92 Z1649 92),Z2594,Z3915⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1839 u44 44) u164 164),(R u120 Z2841 120),Z4052⟩,⟨(R u21 Z1077 21),Z2024,(R u121 Z3144 121),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4141,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u30 (R u21 Z1085 21) 30),(R u120 Z2043 120),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z289,(R u92 (R u76 Z1423 76) 92),Z2347,Z3608⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u59 59) u179 179),Z3945⟩,⟨(R u85 (R u65 Z868 65) 85),Z1848,(R u120 Z2889 120),Z4057⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1166 85),(R u57 Z2076 57),Z3317⟩,⟨Z401,(R u62 (R u30 Z1510 30) 62),(R u111 (R u79 Z2412 79) 111),Z3663⟩,⟨(R u79 Z645 79),Z1732,Z2655,Z3986⟩,⟨(R Z931 u84 84),(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4076⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1228 120),(R Z2167 u108 108),Z3420⟩,⟨Z476,Z1560,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3810⟩,⟨(R u111 (R u79 Z765 79) 111),Z1763,Z2700,Z4002⟩,⟨(R Z983 u84 84),(R u101 Z1933 101),(R u121 Z2974 121),Z4101⟩⟩,⟨⟨Z154,Z1288,(R u111 (R u101 Z2313 101) 111),Z3501⟩,⟨(R u76 Z500 76),(R u79 Z1591 79),(R (R Z2563 u58 58) u178 178),Z3901⟩,⟨(R u79 (R u76 Z809 76) 79),Z1801,(R Z2804 u126 126),Z4039⟩,⟨(R u21 Z1049 21),(R u101 Z1985 101),(R u92 Z3087 92),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4147,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),Z2048,(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R Z298 u69 69),(R u92 Z1433 92),Z2359,Z3613⟩,⟨(R u79 Z550 79),(R u101 (R u65 Z1692 65) 101),Z2636,Z3950⟩,⟨(R u20 Z894 20),(R Z1866 u108 108),(R u120 Z2906 120),Z4062⟩⟩,⟨⟨(R u65 Z63 65),(R u20 Z1187 20),(R u121 Z2100 121),Z3322⟩,⟨Z406,(R u30 Z1514 30),(R u111 Z2416 111),Z3670⟩,⟨(R u79 Z656 79),Z1749,(R u20 Z2662 20),Z3990⟩,⟨(R u20 Z941 20),(R u101 Z1896 101),(R u121 Z2933 121),Z4082⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3428⟩,⟨(R Z480 u12 12),(R Z1574 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u79 Z771 79),Z1773,(R u37 (R u21 Z2720 21) 37),Z4006⟩,⟨(R u20 Z993 20),(R u101 Z1938 101),(R u121 Z2981 121),Z4105⟩⟩,⟨⟨(R u76 Z172 76),(R u92 Z1316 92),Z2330,Z3517⟩,⟨Z504,(R u79 Z1599 79),Z2586,Z3906⟩,⟨(R u76 Z815 76),Z1813,(R Z2828 u56 56),Z4043⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),Z3105,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),(R u120 Z2053 120),Z3259⟩,⟨(R u79 Z335 79),(R u30 (R u21 Z1449 21) 30),Z2370,Z3637⟩,⟨(R u79 Z556 79),Z1712,Z2643,Z3954⟩,⟨(R u20 Z898 20),(R u37 Z1873 37),(R u120 Z2910 120),Z4067⟩⟩,⟨⟨(R u65 Z68 65),(R u20 Z1199 20),Z2135,Z3327⟩,⟨(R u65 Z440 65),(R u62 (R u30 Z1518 30) 62),(R u111 (R u79 Z2421 79) 111),Z3696⟩,⟨(R u30 Z683 30),Z1753,Z2675,Z3994⟩,⟨(R u20 Z946 20),Z1905,(R u121 Z2937 121),Z4086⟩⟩,⟨⟨(R u65 Z127 65),Z1256,(R u111 Z2207 111),Z3470⟩,⟨(R u76 Z489 76),(R Z1579 u15 15),(R u57 Z2490 57),Z3824⟩,⟨Z797,Z1785,(R u101 (R u85 Z2746 85) 101),Z4012⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),Z1957,(R u121 Z3028 121),Z4109⟩⟩,⟨⟨Z180,Z1353,Z2336,Z3524⟩,⟨Z532,(R u30 Z1620 30),Z2591,Z3910⟩,⟨(R u76 Z820 76),Z1819,(R u120 Z2838 120),Z4049⟩,⟨(R u85 Z1068 85),Z2016,(R u57 Z3117 57),Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4161,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),Z2064,(R u120 Z3307 120)⟩,⟨Z380,(R u30 Z1503 30),(R Z2379 u126 126),Z3645⟩,⟨(R u92 (R u76 Z605 76) 92),Z1726,Z2647,Z3960⟩,⟨Z926,(R u37 Z1885 37),(R u57 Z2925 57),Z4071⟩⟩,⟨⟨Z87,(R u120 Z1218 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3384⟩,⟨Z459,Z1553,(R u111 (R u79 Z2427 79) 111),Z3765⟩,⟨(R Z722 u94 94),Z1758,Z2681,Z3998⟩,⟨Z979,(R u37 Z1910 37),(R u121 Z2942 121),Z4093⟩⟩,⟨⟨Z139,(R u121 Z1274 121),(R (R Z2299 u47 47) u173 173),Z3491⟩,⟨(R u76 Z496 76),Z1586,Z2548,Z3868⟩,⟨(R u79 Z805 79),Z1796,(R Z2776 u56 56),Z4035⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),(R u37 Z1970 37),(R u121 Z3039 121),Z4115⟩⟩,⟨⟨Z284,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 Z2343 62),Z3559⟩,⟨(R u76 Z541 76),(R u92 Z1650 92),Z2606,Z3917⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1842 u44 44) u164 164),Z2849,Z4053⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2026,(R Z3155 u126 126),Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
