import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2743596 : Store4 := (node (node (node (node (node (lf 57349) (lf 47834259308566) (lf 57349) (lf 57349)) (node (lf 10268893319) (lf 13503584176538449985582) (lf 10268893319) (lf 10268893319)) (node (lf 10994736881380318609442) (lf 3219847) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 680003) (lf 1032294) (lf 680003) (lf 680003))) (node (node (lf 2617434119) (lf 6376087639) (lf 2617434119) (lf 2617434119)) (node (lf 1318945) (lf 8188166204) (lf 1318945) (lf 1318945)) (node (lf 7449485359) (lf 116558702215196) (lf 7449485359) (lf 7449485359)) (lf 5436399685)) (node (node (lf 86321394720901) (lf 6174670880) (lf 86321394720901) (lf 86321394720901)) (node (lf 1351717) (lf 3178789) (lf 1351717) (lf 1351717)) (node (lf 32988906012692) (lf 11275272232) (lf 32988906012692) (lf 32988906012692)) (lf 6241787981)) (node (node (lf 99516339658901) (lf 7047274537) (lf 99516339658901) (lf 99516339658901)) (node (lf 10846892702916925472774) (lf 3162443) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11658617006051033448476) (lf 125358553464916) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 663631))) (node (node (node (lf 1597575) (lf 4501428942933745877018) (lf 1597575) (lf 1597575)) (node (lf 17593863946260) (lf 1007667) (lf 17593863946260) (lf 17593863946260)) (node (lf 4094042157) (lf 9664552976) (lf 4094042157) (lf 4094042157)) (node (lf 6778626117) (lf 1032312) (lf 6778626117) (lf 6778626117))) (node (node (lf 11208302727) (lf 8523604055) (lf 11208302727) (lf 11208302727)) (node (lf 270353) (lf 69827176546366) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 10469965852) (lf 12819243183) (lf 12819243183)) (lf 57179973926920)) (node (node (lf 7674638256168252833928) (lf 486445941139456068) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 88255274378863047984037892) (lf 3309863) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12617949348) (lf 12080431156) (lf 12617949348) (lf 12617949348)) (lf 7315628109)) (node (node (lf 117108525670533) (lf 15638241449) (lf 117108525670533) (lf 117108525670533)) (node (lf 11342766215) (lf 3293515) (lf 11342766215) (lf 11342766215)) (node (lf 12685058205) (lf 14228111444) (lf 12685058205) (lf 12685058205)) (lf 5839167571))) (node (node (node (lf 1409359877) (lf 6241869909) (lf 1409359877) (lf 1409359877)) (node (lf 972865490711134356) (lf 67076786634802) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11879686309) (lf 116558433779736) (lf 11879686309) (lf 11879686309)) (lf 1026932878448541828)) (node (node (lf 22541666164741) (lf 1040479) (lf 22541666164741) (lf 22541666164741)) (node (lf 10805813401) (lf 3187075) (lf 10805813401) (lf 10805813401)) (node (lf 11879686289) (lf 1335382) (lf 11879686289) (lf 11879686289)) (lf 12175328519692063703106)) (node (node (lf 29139004465171) (lf 495453140528414758) (lf 29139004465171) (lf 29139004465171)) (node (lf 125905424130181) (lf 3309867) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228358203) (lf 704579) (lf 4228358203) (lf 4228358203)) (lf 6375989319)) (node (node (lf 1677910035) (lf 1007723) (lf 1677910035) (lf 1677910035)) (node (lf 468400752277372936) (lf 3178861) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 8523341871) (lf 983126) (lf 8523341871) (lf 8523341871)) (lf 102157552558725185994768402))) (node (node (node (lf 4630814725) (lf 761885) (lf 4630814725) (lf 4630814725)) (node (lf 8117414157133615890572) (lf 8523833435) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8707709976289488437388) (lf 10201423896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5839052807)) (node (node (lf 84122371432583) (lf 8523604055) (lf 84122371432583) (lf 84122371432583)) (node (lf 319523) (lf 3293443) (lf 319523) (lf 319523)) (node (lf 3959857203) (lf 1335416) (lf 3959857203) (lf 3959857203)) (lf 1794243)) (node (node (lf 29139004465157) (lf 7047274597) (lf 29139004465157) (lf 29139004465157)) (node (lf 8412526040113556504708) (lf 3350935) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094124061) (lf 1597560) (lf 4094124061) (lf 4094124061)) (lf 7449731087)) (node (node (lf 47830433718279) (lf 15906676909) (lf 47830433718279) (lf 47830433718279)) (node (lf 1044928033423917192) (lf 3285391) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1564861) (lf 15301853284) (lf 1564861) (lf 1564861)) (lf 50583239688212)))) (node (node (node (node (lf 548871) (lf 51682885550102) (lf 548871) (lf 548871)) (node (lf 1253401) (lf 1908945) (lf 1253401) (lf 1253401)) (node (lf 1053944579064430754) (lf 85771570872336) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 811075) (lf 1925240) (lf 811075) (lf 811075))) (node (node (lf 4764917767) (lf 8523604059) (lf 4764917767) (lf 4764917767)) (node (lf 2214830105) (lf 8188035132) (lf 2214830105) (lf 2214830105)) (node (lf 4228243495) (lf 10469687324) (lf 4228243495) (lf 4228243495)) (lf 5436399625)) (node (node (lf 95118293082253) (lf 6913040483) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140078370853) (lf 3309861) (lf 29140078370853) (lf 29140078370853)) (node (lf 29140413874196) (lf 11275321384) (lf 29140413874196) (lf 29140413874196)) (lf 7315529805)) (node (node (lf 117108525703317) (lf 8121032805) (lf 117108525703317) (lf 117108525703317)) (node (lf 10847144907794593103878) (lf 3195211) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12685107381) (lf 14227914836) (lf 12685107381) (lf 12685107381)) (lf 663629))) (node (node (node (lf 1597587) (lf 14832853147) (lf 1597587) (lf 1597587)) (node (lf 17593863946248) (lf 811091) (lf 17593863946248) (lf 17593863946248)) (node (lf 7315267629) (lf 9664659472) (lf 7315267629) (lf 7315267629)) (lf 6778691653)) (node (node (lf 1122313) (lf 778327) (lf 1122313) (lf 1122313)) (node (lf 2214830105) (lf 69827176415294) (lf 2214830105) (lf 2214830105)) (node (lf 1369121227842879504) (lf 10470015004) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 57179973910536)) (node (node (lf 84672462880915) (lf 486445941139456036) (lf 84672462880915) (lf 84672462880915)) (node (lf 125905692598437) (lf 3326247) (lf 125905692598437) (lf 125905692598437)) (node (lf 12617949332) (lf 12080578612) (lf 12617949332) (lf 12617949332)) (lf 5436465223)) (node (node (lf 117110136348821) (lf 893035) (lf 117110136348821) (lf 117110136348821)) (node (lf 1384489) (lf 3342667) (lf 1384489) (lf 1384489)) (node (lf 12684992669) (lf 15301640278) (lf 12684992669) (lf 12684992669)) (lf 6107603027))) (node (node (node (lf 4630585349) (lf 761941) (lf 4630585349) (lf 4630585349)) (node (lf 972865490711134344) (lf 1040507) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685025453) (lf 10201251864) (lf 12685025453) (lf 12685025453)) (lf 5839118407)) (node (node (lf 1677795333) (lf 69825364451415) (lf 1677795333) (lf 1677795333)) (node (lf 10805813393) (lf 3195139) (lf 10805813393) (lf 10805813393)) (node (lf 11879653521) (lf 835619) (lf 11879653521) (lf 11879653521)) (lf 1679555)) (node (node (lf 29139004497941) (lf 468430992672604198) (lf 29139004497941) (lf 29139004497941)) (node (lf 125906229436549) (lf 3326251) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819341499) (lf 1597526) (lf 12819341499) (lf 12819341499)) (lf 7449731143)) (node (node (lf 47830433718291) (lf 7315693645) (lf 47830433718291) (lf 47830433718291)) (node (lf 468400752277356552) (lf 3309933) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 1564859) (lf 1032278) (lf 1564859) (lf 1564859)) (lf 1744981))) (node (node (node (lf 11074084997) (lf 121510733455517) (lf 11074084997) (lf 11074084997)) (node (lf 4228128795) (lf 8523833403) (lf 4228128795) (lf 4228128795)) (node (lf 1433647) (lf 10201530392) (lf 1433647) (lf 1433647)) (lf 6912794631)) (node (node (lf 92919001325703) (lf 6308986960) (lf 92919001325703) (lf 92919001325703)) (node (lf 811043) (lf 3326211) (lf 811043) (lf 811043)) (node (lf 3557187603) (lf 1335422) (lf 3557187603) (lf 3557187603)) (lf 1925339)) (node (node (lf 83418980732527781374738436) (lf 57731273498665) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1368103) (lf 3178821) (lf 1368103) (lf 1368103)) (node (lf 4094074925) (lf 1032259) (lf 4094074925) (lf 4094074925)) (lf 4058707078566841466894)) (node (node (lf 5838659603) (lf 69826438291535) (lf 5838659603) (lf 5838659603)) (node (lf 1044931881915957384) (lf 3342703) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 104466222547104) (lf 876646) (lf 104466222547104) (lf 104466222547104)) (lf 120960574849172)))) (node (node (node (node (lf 9518817198302440767492) (lf 1777876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 13745439023113) (lf 1007715) (lf 13745439023113) (lf 13745439023113)) (node (lf 1417261) (lf 9664380944) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 1032299) (lf 1614019) (lf 1614019))) (node (node (lf 4765048839) (lf 778331) (lf 4765048839) (lf 4765048839)) (node (lf 270365) (lf 7248511036) (lf 270365) (lf 270365)) (node (lf 7449468967) (lf 10469818396) (lf 7449468967) (lf 7449468967)) (lf 57179973926980)) (node (node (lf 1187857) (lf 1876069) (lf 1187857) (lf 1187857)) (node (lf 29139809902597) (lf 3211559) (lf 29139809902597) (lf 29139809902597)) (node (lf 32988905898004) (lf 116560312827956) (lf 32988905898004) (lf 32988905898004)) (lf 6241755205)) (node (node (lf 99516071190661) (lf 66527500738601) (lf 99516071190661) (lf 99516071190661)) (node (lf 11745435815) (lf 3244363) (lf 11745435815) (lf 11745435815)) (node (lf 12685107357) (lf 14227955796) (lf 12685107357) (lf 12685107357)) (lf 5436448785))) (node (node (node (lf 873787397950718084) (lf 1810525) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 17593863929864) (lf 811059) (lf 17593863929864) (lf 17593863929864)) (node (lf 7315234853) (lf 9664708624) (lf 7315234853) (lf 7315234853)) (lf 6778560517)) (node (node (lf 1677795335) (lf 8523604047) (lf 1677795335) (lf 1677795335)) (node (lf 2214830097) (lf 69826371108926) (lf 2214830097) (lf 2214830097)) (node (lf 11879702697) (lf 14228414548) (lf 11879702697) (lf 11879702697)) (lf 647245)) (node (node (lf 1220629) (lf 468429893160960036) (lf 1220629) (lf 1220629)) (node (lf 99517145063557) (lf 3162411) (lf 99517145063557) (lf 99517145063557)) (node (lf 12148048020) (lf 12080627764) (lf 12148048020) (lf 12148048020)) (lf 6376005711)) (node (node (lf 117110136283269) (lf 909419) (lf 117110136283269) (lf 117110136283269)) (node (lf 468400752277372964) (lf 3277139) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 1564735) (lf 876630) (lf 1564735) (lf 1564735)) (lf 6107619411))) (node (node (node (lf 2483200005) (lf 6241820701) (lf 2483200005) (lf 2483200005)) (node (lf 119859250954395) (lf 1007707) (lf 119859250954395) (lf 119859250954395)) (node (lf 12684992677) (lf 125354526933016) (lf 12684992677) (lf 12684992677)) (lf 6912860231)) (node (node (lf 2751537157) (lf 6376087639) (lf 2751537157) (lf 2751537157)) (node (lf 10805780625) (lf 3227907) (lf 10805780625) (lf 10805780625)) (node (lf 1450153) (lf 1335398) (lf 1450153) (lf 1450153)) (lf 1794253)) (node (node (lf 29138736029701) (lf 1908841) (lf 29138736029701) (lf 29138736029701)) (node (lf 6641602578041397330052) (lf 3178801) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548349) (lf 835651) (lf 1548349) (lf 1548349)) (lf 5302181903)) (node (node (lf 1677910023) (lf 7315693613) (lf 1677910023) (lf 1677910023)) (node (lf 792726454291169416) (lf 3211631) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1564847) (lf 15301656676) (lf 1564847) (lf 1564847)) (lf 50583239802948))) (node (node (node (lf 11074117765) (lf 121510330736797) (lf 11074117765) (lf 11074117765)) (node (lf 4228128791) (lf 8255283293) (lf 4228128791) (lf 4228128791)) (node (lf 3288719399) (lf 10201579544) (lf 3288719399) (lf 3288719399)) (lf 56630687948871)) (node (node (lf 92918464454789) (lf 6308986912) (lf 92918464454789) (lf 92918464454789)) (node (lf 1351843) (lf 3350935) (lf 1351843) (lf 1351843)) (node (lf 1482805) (lf 11274993704) (lf 1482805) (lf 1482805)) (lf 1053962173398220994)) (node (node (lf 99516071190675) (lf 8121032807) (lf 99516071190675) (lf 99516071190675)) (node (lf 56628003282983) (lf 3293509) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094074909) (lf 1597566) (lf 4094074909) (lf 4094074909)) (lf 14027448463)) (node (node (lf 5838659591) (lf 69826438291503) (lf 5838659591) (lf 5838659591)) (node (lf 1044931881915941000) (lf 3252619) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 565315) (lf 1925222) (lf 565315) (lf 565315)) (lf 51682885648454)))) (node (node (node (node (lf 1597573) (lf 6376104027) (lf 1597573) (lf 1597573)) (node (lf 18143619751945) (lf 1007699) (lf 18143619751945) (lf 18143619751945)) (node (lf 3288703013) (lf 9664512016) (lf 3288703013) (lf 3288703013)) (node (lf 1613893) (lf 1925246) (lf 1613893) (lf 1613893))) (node (node (lf 10134560903) (lf 6376054863) (lf 10134560903) (lf 10134560903)) (node (lf 270361) (lf 69827176546398) (lf 270361) (lf 270361)) (node (lf 7449600047) (lf 10469859356) (lf 7449600047) (lf 7449600047)) (lf 57179302821896)) (node (node (lf 6493974569610265067656) (lf 59930162520101) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 55528894308389) (lf 3227943) (lf 55528894308389) (lf 55528894308389)) (node (lf 103366241058964) (lf 12080300084) (lf 103366241058964) (lf 103366241058964)) (lf 7315497029)) (node (node (lf 117110136316053) (lf 8121032745) (lf 117110136316053) (lf 117110136316053)) (node (lf 96218610196615) (lf 3260747) (lf 96218610196615) (lf 96218610196615)) (node (lf 12685058221) (lf 14228062292) (lf 12685058221) (lf 12685058221)) (lf 663569))) (node (node (node (lf 1089541) (lf 761947) (lf 1089541) (lf 1089541)) (node (lf 720660063086346376) (lf 679987) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7315365933) (lf 85772107743256) (lf 7315365933) (lf 7315365933)) (lf 97926681115943859833552900)) (node (node (lf 2751537159) (lf 778319) (lf 2751537159) (lf 2751537159)) (node (lf 88521223381137) (lf 3162371) (lf 88521223381137) (lf 88521223381137)) (node (lf 1450157) (lf 704547) (lf 1450157) (lf 1450157)) (lf 647235)) (node (node (lf 29138736029715) (lf 495453140528414790) (lf 29138736029715) (lf 29138736029715)) (node (lf 125906229469349) (lf 3244331) (lf 125906229469349) (lf 125906229469349)) (node (lf 12752044182) (lf 14228676692) (lf 12752044182) (lf 12752044182)) (lf 7449747535)) (node (node (lf 1237015) (lf 876643) (lf 1237015) (lf 1237015)) (node (lf 468396903785332744) (lf 3318163) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 8523341883) (lf 1925206) (lf 8523341883) (lf 8523341883)) (lf 5839151123))) (node (node (node (lf 4630683653) (lf 761933) (lf 4630683653) (lf 4630683653)) (node (lf 33537319477275) (lf 1007675) (lf 33537319477275) (lf 33537319477275)) (node (lf 11611185293) (lf 10201382936) (lf 11611185293) (lf 11611185293)) (lf 6912925767)) (node (node (lf 2751668233) (lf 69825364418639) (lf 2751668233) (lf 2751668233)) (node (lf 303139) (lf 3252619) (lf 303139) (lf 303139)) (node (lf 1450129) (lf 983075) (lf 1450129) (lf 1450129)) (lf 1925325)) (node (node (lf 46732801155093) (lf 66527500755045) (lf 46732801155093) (lf 46732801155093)) (node (lf 8412490009117514285188) (lf 3178813) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094124085) (lf 1597542) (lf 4094124085) (lf 4094124085)) (lf 7449862223)) (node (node (lf 5838675991) (lf 13429720636300764741676) (lf 5838675991) (lf 5838675991)) (node (lf 1044931881915957412) (lf 3244399) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12819341473) (lf 15301697636) (lf 12819341473) (lf 12819341473)) (lf 50583239802900))) (node (node (node (lf 4764803079) (lf 121510666272924) (lf 4764803079) (lf 4764803079)) (node (lf 6375612439) (lf 8188166236) (lf 6375612439) (lf 6375612439)) (node (lf 4228259887) (lf 98966515908636) (lf 4228259887) (lf 4228259887)) (lf 56630687883271)) (node (node (lf 92919001391241) (lf 6308888608) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368227) (lf 3178773) (lf 1368227) (lf 1368227)) (node (lf 32988906012708) (lf 11275124776) (lf 32988906012708) (lf 32988906012708)) (lf 5436448837)) (node (node (lf 117110136283283) (lf 66527500754985) (lf 117110136283283) (lf 117110136283283)) (node (lf 56627600613383) (lf 3342661) (lf 56627600613383) (lf 56627600613383)) (node (lf 4094009373) (lf 14227783764) (lf 4094009373) (lf 4094009373)) (lf 1712209)) (node (node (lf 10268893331) (lf 13503516619794991923246) (lf 10268893331) (lf 10268893331)) (node (lf 483373) (lf 3187075) (lf 483373) (lf 483373)) (node (lf 581699) (lf 983142) (lf 581699) (lf 581699)) (lf 51682885648406)))))
set_option maxRecDepth 65536 in
private def p2743596 : Prog := (q (q (q (q (q (q (q (q (w 0xaaa1c5c19703f9 0xa1c155438d8526 0xe460b4814a871f 0x7fa1c9c2170479) (w 0x7a40fb4395851e 0xe5e14982a283ef 0x93a029c0530281 0xc0417143998486)) (q (w 0x7f414382a68737 0xc7c0338320873b 0xd340338368863f 0xb4417782e8873f) (w 0xe721d0c1010362 0xb4a0eac1d503b2 0x9320ecc101057a 0x18c1a242d3851a))) (q (q (w 0x3218fc31f00c2 0x53a19cc33906b2 0xb44080434581ca 0x20403f800c85a3) (w 0x574151435986ba 0x8ac0fe439d8432 0x6c41cd82f48747 0xbf415a439b84fe)) (q (w 0x92a1d2c005059e 0x8a40fe43a7850a 0xeae063824c8753 0x22a15dc2bd0575) (w 0xaf601b80a700ee 0xad615b82b50009 0x40215bc1c7053d 0xb3c08043a5874a)))) (q (q (q (w 0xeb601b81a6859f 0x40a172c2e50361 0xa1c15143af82c6 0x121d9c1f50763) (w 0x8f2157c2b1055e 0xdc04542b1842a 0x23602a808c876b 0xe721dbc2890545)) (q (w 0x8c41c643b98526 0xef611882028777 0xeba1dfc0a50479 0x8ac11e416782ce) (w 0xf060508048875f 0x93a1dec1970779 0x40a1e1c2010516 0xe820b2c16502d6))) (q (q (w 0x94a0b5c27b04fa 0x5b41c643c58516 0xf260cb8202878f 0x8021e5c2390719) (w 0xaec00243cd832e 0x34e069814c8577 0x94a1e7c16d029d 0xf4e0cb83d18486)) (q (w 0x35a1eac2930551 0x35e05e801d022e 0x3520c8c1850321 0x2f406c40d5817a) (w 0xf5e030839081b3 0x38213bc26b04ed 0x2e407140e18172 0x7c60c081f081c7))))) (q (q (q (q (w 0xa020c7c17d031d 0x9b413f428184da 0x2de05b80c884ff 0xf4a064c33b06b1) (w 0x1dc1de435984b2 0x75611b81d487a7 0x5aa1dfc219077d 0xae4002416b84da)) (q (w 0x1615980048573 0x6c2080c2cd0201 0xb8c0d842b385c2 0xb8617381b0859b) (w 0x6c2171c2e90361 0xbb40f841b185d6 0x40617f810083e3 0x12159c2ff0565))) (q (q (w 0xc0416640058602 0xb1e17e82c6859b 0xb72170c2f905c1 0xbbc15c42dd85de) (w 0xb8e17782e28573 0x32165c2d90595 0x6cc0064185830a 0x6e60dc800c8367)) (q (w 0x3216cc34f0019 0xd4c00642e786ba 0x361ab800c85d3 0x6f2005c00b0379) (w 0x240de4007800e 0x6f619682d88013 0xba216cc33b05cd 0xcd400642e78662)))) (q (q (q (w 0x31c169813e801b 0xba6067814c85a7 0x80c0f781990569 0x62c1bc42eb83fe) (w 0xbbe066814c85db 0x2620c3c18703f5 0x93206bc14701ae 0x13414581470182)) (q (w 0xe920a3c1f903ea 0x5ea06fc0dd01be 0x89411e41f982da 0x9360b782aa844b) (w 0xbe613582710541 0xa8a0b0c2d702c1 0xbf60ac82d7852e 0x47e08f81210551))) (q (q (w 0x486095810105a9 0xa42095c26f0495 0x29c11e4247848e 0x8401182528497) (w 0x9c413682a68047 0xa4601b81a884e3 0xa82095c26b0255 0x91a084c2750212)) (q (w 0xe9c0844247853a 0x4dc186410984ea 0xb8c1798276853b 0x9fa17fc10f05ab) (w 0x1ac0a5430185f6 0x6340d3432d82d2 0x51c0aa83b2869f 0xd4e14982a6828f)))))) (q (q (q (q (q (w 0x6260c482730491 0x8be0f0822f047d 0x9260e781cb049d 0x51a1abc2f50501) (w 0xefa0c5c2630316 0x97419f435d8462 0xe9e115823a874b 0x36c1d9c3c50715)) (q (w 0xf240b6806f029e 0xf160cb825d071a 0xbac03980790575 0x76a1ecc2e50362) (w 0x5fc1d441d583aa 0x5fc10041db8302 0x5fc0d343db8302 0x5fc1d1417d82fa))) (q (q (w 0xa021eec3510302 0x19c0a643df824a 0xf8e08b80d487c3 0x3821f2c25d049d) (w 0xf9e1278253024a 0xa8a025c05f0095 0x2a411f43e982b6 0x1dc0ff43eb83ce)) (q (w 0x81404843ed83d2 0x4fc08682a48123 0x19406943ef82b6 0xfce0cb825287e3) (w 0xbba05cc0bb0172 0x5b41e540bb80da 0xfd60e381a485df 0xa9a0f8c2e103e1)))) (q (q (q (w 0x8ea170c2930452 0x97405c41a18342 0xeba05cc3370666 0x4d40bd4333814e) (w 0xebe053823e866f 0xf4205cc0b9065d 0x41c084432f84ae 0x42612183aa820f)) (q (w 0x8021d2c2670749 0xeae0cb81ef00e6 0x90c127c197049d 0x61e0c381a487a3) (w 0x8640f380ad0481 0x87e10f81fa83cf 0x6160d981b9030a 0xdca0d9c19103f5))) (q (q (w 0xc920dcc2310456 0xefc0b483230792 0xba20fdc06f0372 0x64410f42e980ce) (w 0x5a403381b70376 0x614073814e8323 0x2ec0c8816702d2 0x5dc17483e1017a)) (q (w 0x39e03381fb011e 0x2540da820b0365 0x19c073804b8096 0x7ec0b481630176) (w 0x19c0c2409585d2 0x25401d804b017a 0x5a40fd82e907c2 0xee05d806702c6))))) (q (q (q (q (w 0x52a025c1b90479 0x52a01dc0670076 0x8d40ff409580ce 0x2e40b540bb80ee) (w 0x37e05c80de817b 0x12073c0b9055d 0x2e415d40058172 0x5ae05c82b482c7)) (q (w 0xb420bbc0b90571 0x2e40ec41858172 0x6ce05c82ce8323 0xbaa080c0b90201) (w 0x2e41d041b58172 0x48605c8120836f 0x6da05cc0b907b1 0x5dc16141bb83c2))) (q (q (w 0xb1c07041d9816e 0x58c0d840e18366 0x50400a81d883f7 0x5041a64015827e) (w 0x76615182890526 0x82e11b819303f9 0x87e0a7806f0779 0xc0211ac293053d)) (q (w 0x4ec06f42af8322 0x65c1d942b58272 0x1bc1e7838e8573 0xb3e14982a08577) (w 0x5de1f381770591 0x62a164c0c7027d 0x8a41e2418b8426 0xe0c1be836f05a3)))) (q (q (q (w 0x13c0fd42e9870e 0xc0609c813e85d7 0xdbe116827b054d 0x65c0f6823303f9) (w 0xbc608082f086fb 0xa7a1c1c0370355 0x58a1c3c295040e 0xa82039c07300f2)) (q (w 0x94214bc29702ae 0xac2128c123024e 0x67c10042b1814a 0xd4a1c7c07302c6) (w 0x47407143a183a6 0x3ba1d9c0ef01e6 0x8ac1f64025804a 0x1840b480d6877b))) (q (q (w 0xa6c12640d78162 0xf1608580f2849b 0xa6e14d81510555 0x38a155c1570601) (w 0x64c0cb81b10596 0x71e0e382a481c7 0x7f410981a103e9 0x7c01241a183d2)) (q (w 0xf8a00fc07d0402 0xba40814025803a 0x59e17481668207 0x1a0b2c2e902c9) (w 0xba4004400785d2 0x2e174800a8013 0xcaa0d0c22b0341 0x2c419541e98722))))))) (q (q (q (q (q (q (w 0x49409183d483eb 0x58608081608247 0xf9a100c2890541 0xa2409f42e98046) (w 0xf7c19743018546 0x33c0a4432f8732 0xb1412183e68723 0xe6614a8208858b)) (q (w 0xc0a0b9c1730205 0x5d40b9430387d6 0xf3e086813e82e7 0x5820e0c1c10349) (w 0xf560938161821e 0x9da0fcc15503f1 0x6740fd42f185e2 0x814049419f833e))) (q (q (w 0x7ee061813e8127 0x2ea084c25b0211 0x5fc0cf40bb83da 0x38e0cc80e2833f) (w 0x38a102c25907a1 0x36c15c40e382fe 0x96e062814284b3 0x97e1a1825f0701)) (q (w 0xe021bac25d06e9 0x98c1ba43d184ba 0x296052830e86eb 0x2621d9c0c50765) (w 0x40a034c04100d2 0xa6410441038252 0x502094c23303da 0x2141ed42098272)))) (q (q (q (w 0x5fc0c081fc8467 0x21e04381aa8303 0x69a0d5c2db031d 0x7b40ff4299837e) (w 0x39c15f805a85b7 0x1f40da43d987ba 0xa2c0fe407d82d6 0xf8e08e812087bf)) (q (w 0xf241c580db0575 0x29206dc2290572 0x22a052c23d0666 0x1ec03e40a38146) (w 0xc4046407b836a 0x1f613883848063 0x65c14582e90405 0x5c4156408d8716))) (q (q (w 0x9b4102837a836b 0xb34092835684e3 0x816138820506b2 0x6a40d28013031d) (w 0x8fc0d182028027 0x9c603b83c88347 0xb7a156c1970759 0xe7c18e407380e6)) (q (w 0xaee019834e8573 0x5de0cb83ab02ed 0x28a199c285049d 0x31c09540a380ee) (w 0x1b4069412b86ee 0x9bc13683e481a7 0x9240e683de84df 0x1c403a81628493))))) (q (q (q (q (w 0x4404440718362 0x56c0fd40118116 0x22612c814e80eb 0x58e0f6820703f9) (w 0x5ea0e0c1c50381 0xbbc10f41fb826e 0x2fe05f833b0662 0x7f2103c1550761)) (q (w 0xb9a0fec1ed070e 0xb9a02ec05d00ca 0x12032c07f0102 0xedc1644005809e) (w 0x12e10c804a843f 0x8c1e642ef8142 0xd6c122801507a2 0xfca00ac38101d6))) (q (q (w 0xd0c1c0825f01be 0xa8c142835b070a 0xe8a011c2a5021a 0x541bc8273033e) (w 0xa1414483850702 0x4341518295050e 0x1640288023054a 0xbf4180813d03b2)) (q (w 0x5da00ac21902ba 0x902011c033005a 0x11a028c1e3042e 0xcda023c04903ba) (w 0x68c045405982e6 0x22e03b822b014e 0x45c02c40df86e6 0xfc02440598132)))) (q (q (q (w 0x8f40ef830d0142 0x44408b823b07d6 0xf4412c40a181b2 0x32c0b9814f0702) (w 0x8ac19d80c90142 0x77c1e0830c8143 0x8ec1f5823d053a 0x8ac050801b003a)) (q (w 0x1bc1e48380803b 0x1640b28179068a 0x86419580630162 0xec19d801d041a) (w 0xbbc0fa401d8456 0xda400e837280b3 0x7606f831d0712 0x8f40ab80a90241))) (q (q (w 0x3bc106811d0602 0x45412f809901e6 0x9406a832b020a 0x3041c2813d002a) (w 0xefc19540258686 0xac012834d07ae 0x28601a83d8804b 0xc740dc8025011d)) (q (w 0xdcc1c4801d01be 0x7400d808e803b 0xcaa00dc0df063a 0xdcc15c8063002a) (w 0x37c18e838906d2 0x37c064831c803b 0x6640f783d8804b 0xe5410181ff0286)))))) (q (q (q (q (q (w 0x54012800f0372 0xdcc03780df0182 0x81c0ff40158712 0x7a40dc814b0432) (w 0x541a6806f06e6 0xc7402c801d0036 0x6fc0c7401581be 0x7604f838c8037)) (q (w 0x96019802d02d5 0x69202cc231075d 0x8b40f082a703a6 0xa7c1ea8352813f) (w 0xa4c1c6839702a2 0x30611883ea8153 0x92a064c0ab0151 0x94415440cb8462))) (q (q (w 0x326064823c81ab 0x15400240d98432 0x37e0e58248800b 0x3ae040807f0379) (w 0x40e0a981130205 0x4160f582110731 0x6ea088c15102c1 0xe4c11e823f041e)) (q (w 0x8d40e183f48227 0x49c1a941158382 0x9841564117871a 0x4461358110823b) (w 0x1ea090c26d055d 0x8ac052407b8302 0x8e01b8022814b 0x48209ec25d0649)))) (q (q (q (w 0x8ec05e8127039e 0x14a0a8c38d06a6 0x7441d0405382ba 0x73c0e6835282a7) (w 0x6a400d81a682c3 0xe5c04b80a88037 0x8a41078129047a 0x2a61148116812f)) (q (w 0xb3401282990351 0x4a614082f505ee 0xa4c11a81110545 0x5ae13382908223) (w 0xa7a0bbc0df0361 0x5e610b823b0386 0xd2c1a482d10699 0xac41914181868e))) (q (q (w 0x59e0b381808333 0xb5a0d1c1c5056d 0x8641db41bb82ae 0x53a029c05302ba) (w 0x412013c029004e 0x8f40bc81510136 0xa4c118838d0536 0xa61098235021e)) (q (w 0x5120dec32d0301 0x56c167810d821a 0x25c0bc8150838b 0xa4c1cb815f02b2) (w 0x7e41cb40978432 0x8641904151871a 0x15417541598426 0x72e11082da82bf))))) (q (q (q (q (w 0x6aa0a3c213028d 0xf3c15041ab8566 0x5a40c041cd82b6 0x25604a818082d3) (w 0xa61098029072d 0x26c0b08105036d 0x8ec0bc810f02e2 0x8d41c682a3047a)) (q (w 0x8c412682130526 0x1ae03581808137 0x732030c0610301 0x5340c04105851e) (w 0x19e0338180829b 0x60202fc05f0301 0x3340c0406d80da 0x33e0678180819b))) (q (q (w 0x6020a4c1490301 0xec0c0414b8296 0x7361f881808077 0x6020c5c18b0301) (w 0xf5c0c040d781ae 0x7461c88180839f 0x602069c0d30301 0x1740c041d387c2)) (q (w 0x51e0a3818080bb 0x6060b081530351 0x96a0ecc39706e5 0x42c16741dd80aa) (w 0x3b6061815b01da 0xdc2085c3eb0615 0x30c1e241df8342 0x7260e482768187)))) (q (q (q (w 0xc8c0aa821903b1 0x19204ac09502d2 0x5540a541cd839a 0x17401c809283b3) (w 0x73405a80950122 0x8d417f82a28073 0x88c12081e50526 0x66410a80ad045a)) (q (w 0xdcc1a8836d0646 0x2541af8245039e 0x72201cc039060a 0x3fc1558297018e) (w 0x246114809680bb 0xcf41a182d1067d 0xa241f740938682 0x25e1e48370812b))) (q (q (w 0x58413d823703a9 0x6661ee809a815b 0xa20e4c1d10125 0x7641cb402987ba) (w 0xdcc014835f00ce 0x86406b8322839b 0xd7c01d8039041a 0x35e0e683730052)) (q (w 0x24a07ec0fd0125 0x33c0494135826a 0xc340f3832a819f 0x2fe05f8334839b) (w 0xda20c3c161030d 0x5a40ac8155072e 0x73e06b81a10296 0x520e8c3970029)))))))) (q (q (q (q (q (q (q (w 0x74410c832501b6 0x5a40aa80d7074a 0x73c0e9803b03e6 0x864194403b8296) (w 0xa8c149838881b7 0x5a401d80db02aa 0x2441b4403b8296 0x19c1b2831f07ba)) (q (w 0x7da06dc0d70076 0x19c030804d02b2 0xee06b80db0076 0x462026c0f90125) (w 0x64c0c34061825e 0x2ec00880b880cf 0x4605380770456 0xe6a05dc26b05e1))) (q (q (w 0x9ac16a40d784da 0x14e02980d881b7 0x2b206cc257065d 0x4b404940ad833a) (w 0x466099809281f3 0x24a096c2690125 0xf4049403f807e 0x3360668092807b)) (q (w 0x24a072c0e50125 0x3a404940d181a2 0x3de07b809281d3 0x24a07ac0f50125) (w 0x9b4094409381f6 0x56c06182ce81f7 0x4a610782248187 0x352049c1350125)))) (q (q (q (w 0xb4417340d584fa 0x3619c800d05b2 0x3cc077810707c5 0x44053822e81df) (w 0xe3c17d401182f2 0x65c10280d903da 0x9c41b840d98756 0x41e167837281e7)) (q (w 0x1ec00080350765 0x8e40464035858e 0xdf408a81b10596 0x236068800c80f7) (w 0x822068c03f011d 0x37c06c412f82ae 0x8c0c482bb0352 0x8e121825d032e))) (q (q (w 0x2c00480070019 0x7b40ee80b8800f 0x3d2004c38b051e 0x494070400b804e) (w 0x7bc0bc819e8173 0x7fc101800f050e 0xd9403780eb0396 0xa8c087829e801f)) (q (w 0x3ae01d831481b3 0xed4117805100e1 0x29c01880a70252 0x1c616e80128063) (w 0xa5a012c025034d 0x5ea07ac0ff01b6 0x6d40db410f8162 0xb2405d40bd817a))))) (q (q (q (q (w 0x63c04f413380ea 0xbcc06280db05ba 0x55c02e82ab0592 0xa4c07f8139052e) (w 0xc5a04fc20f042e 0x57a062c32500c6 0x24a07fc1950336 0x59402480e50506)) (q (w 0x2cc0348041007a 0x1a01ec0bf026a 0x59a003c21d0436 0x2fc0b24041817e) (w 0x1a605f81728093 0x182049c0bf0205 0x3cc1bf406184f2 0x2ce1b8822b0636))) (q (q (w 0xdc4115809706fd 0x23c01f810a812f 0xd7419480b100c6 0x77c1b3822b00de) (w 0x25c1c483710166 0xf1c13080888167 0x2cc1c4837f0452 0x2261b8809700de)) (q (w 0x4dc021806902f5 0x2ce0928252812f 0x2fe11082270409 0x6a079c23302f9) (w 0x8040a0407380e6 0x1ce04280728207 0x35a00ec09d0039 0xe341078161024e)))) (q (q (q (w 0x32c02c817906a6 0x91a02cc2930462 0x9d4167408583e2 0xd5402c409d82b6) (w 0x47c09180f080b3 0x9b417040cb8526 0x16602c838081e3 0x8c409480510179)) (q (w 0x29e149836f014e 0x1640e2812f06da 0x94c06a80e0817b 0x2f40bf80030306) (w 0x22412e812f038a 0x2f602c836d0526 0x78c02881a3010d 0x83c04280f480a3))) (q (q (w 0x4e415582970376 0xb940d58024810b 0x2741f4820f01fe 0x13c02a805706de) (w 0x22412e829300a2 0xdbc1b68085014e 0xa4c028804f00ae 0x2f41a8808904ba)) (q (w 0x6a012c37300b2 0xb0c07382dd005a 0x8405c401b8582 0xa3c1278253079a) (w 0x97405b8143051a 0x86044819704de 0xa3412780b904a5 0x640a2814302b6)))))) (q (q (q (q (q (w 0x9740008033034e 0x224097819704de 0x56c08681028003 0x8c000801b0042) (w 0x9740d08197025e 0x61e980890756 0x7b40eb80b301f5 0xf241e683c30516)) (q (w 0x2241d5819704ba 0x1cc00282c48033 0x402a801900f2 0x9740d0819707a6) (w 0x71414040018112 0x49416580e105f6 0x93c12982e9025e 0xc0c183db01e6))) (q (q (w 0x65c1378001035e 0x22402c825d004a 0xdb41ee80308003 0x8a400440038002) (w 0x37c1ee811d037e 0x65c137825d02d6 0x1dc00c40058112 0x400183dd000a)) (q (w 0xe18b800180b2 0x1ea002c0010625 0x65c18c83dd015a 0x224001825d000a) (w 0x26000831d0002 0x78c10b81c70349 0xa4c08283a88033 0xafc06581008037)))) (q (q (q (w 0x5c1ec805b005e 0x4fc0a282d30276 0x22413380c70556 0x99c04f81ba802f) (w 0x7410140218112 0x84089812102a6 0xf74054822905c2 0x840c2401d8342)) (q (w 0x45417181a10152 0x224133837d015a 0x7f40bb4023832e 0x65c0d080bb0026) (w 0xe9a009c19105be 0xf7400981e3042e 0x1c2012c08904ce 0x17406d82f301be))) (q (q (w 0x6ec14b81c102c6 0x65c04482670342 0x65c00d8022805b 0xa8c14083328047) (w 0x6440d681c105f6 0x224133802d0026 0xad2009c023032e 0x4241ac82c9031a)) (q (w 0x8c18e40138026 0xc6400480050006 0xfa2000c00107ba 0x46407e4003812a) (w 0x8ac1814005807e 0x2600080b1016a 0xfac03780d10619 0x403181b90792))))) (q (q (q (q (w 0x2fc1bc402d8702 0x641d8812d0716 0x73410c815d000a 0x65c00083dd0656) (w 0x2c401640058702 0x40f98015000a 0x161b9808907a2 0x834107806701ad)) (q (w 0x31409a81510033 0x49c1dc81790012 0x20c1ee83cb06a6 0x2611482930002) (w 0x43c0a780e50091 0xfc1f58306805b 0x232018c2290002 0x23c07e807f0102))) (q (q (w 0x4f406280b10062 0x9541ba813506ba 0x22400080830012 0x26002808905a2) (w 0x544032820d0079 0xc140b68119005a 0x2c40dc83eb0776 0x400283b90646)) (q (w 0x6841b440058012 0xd8a018c0050013 0xc4002837b0332 0x3c01683208067) (w 0x141e5816d0772 0xc40008229026a 0xdca007c1a10066 0x14016c35f0052)))) (q (q (q (w 0x7c1ec4005801e 0x514147813b031a 0x20c06382c905a6 0x38a007c0050002) (w 0x6c07683e9041e 0x141ee8023003a 0x82a00dc0a90526 0x6cc13f8075051e)) (q (w 0xf74011803505ee 0xe340b78353022e 0x3041b9401d800a 0x4ec01780a0803f) (w 0x2ec09981c50186 0x5c40bd8155020e 0x8c41dd817902da 0x8414983230162))) (q (q (w 0x20c1ee800506e6 0x7c18281370002 0xc1200fc1f3048a 0x5541f5816d03f6) (w 0x27400b82310776 0x20c0f9801f06d6 0x4058837306da 0x5e01680050646)) (q (w 0x5e00b83b906e5 0xfac184801d0619 0x6a00ec0170456 0x5c149822902f2) (w 0x25c03080688037 0xa3c03a401f82f6 0x5c1ee80130716 0x12408d8381000a))))))) (q (q (q (q (q (w 0x5414e801f02aa 0x2bc02280170342 0x8ac03e801b0002 0x1a009c017003a) (w 0x10c0988099008e 0x3bc0bd802b00d2 0x31c00782ab02aa 0x18c0d0813706f2)) (q (w 0x11400280170256 0x7400d8001015e 0x600280130256 0x4193801b0655) (w 0x9406e82528003 0x1e0028017032e 0xa1400383b90701 0x87c00181bb073a))) (q (q (w 0x40ae82f90432 0x6c1b44001800a 0x5c0d0800106ca 0x6044800504ce) (w 0xe41894003837a 0x1ac00c40058002 0xb840bc830f0222 0x8a41e580910152)) (q (w 0x1e00083190526 0x3e000805f0299 0x36c0e181a30705 0x99c149823501b2) (w 0x5e000803a8027 0xc18782190149 0x4a002c005002e 0xdc0c080c90446)))) (q (q (q (w 0x9a009c00104ce 0x3a407b804d0126 0x34c007800d025a 0x6600080cf0392) (w 0x91410c801306e5 0xdb4001832307ba 0x1404580050032 0xca200dc3710027)) (q (w 0xdc00d81bd0146 0x400280130032 0x401d8312800b 0x66000814c8027) (w 0x52200dc00100d9 0x4020401d8002 0x86000818a803f 0x51a011c00103a5))) (q (q (w 0x406740258002 0xae00080cc804f 0x3aa016c0010391 0x39407b40018002) (w 0x9c0968135003e 0x140044027805a 0x1400b83108013 0x5c18e40298052)) (q (w 0x141af40298052 0xdb41a8809a800b 0xaf40134005800a 0xb61de8366804f) (w 0x1600280270051 0x16002800906e6 0x2600d802b0031 0x4c1b681b900a5))))) (q (q (q (w 0xdaa009c0030646 0x14009835f0042 0x98c003401386e2 0xf7418d800105a2) (w 0x42000c005002e 0xa4c11481db01e2 0xc42000c0130002 0xd82003c0170342)) (q (w 0xd8a008c005077a 0xb416880110042 0x60098001000e 0x2a003c2ed0049) (w 0x7c07480f902ea 0x2400e800f001a 0x260008369002a 0x241bc80210711))) (q (w 0x12a004c0050002 0xc74001832b0156 0xda400080150046 0x99400340038002) (w 0x4001838906f2 0x50012 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2743596 : (runProg 5 (evenMask 217) (s2743596,get4 s2743596 0) p2743596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h36 h44 h48 h58 h59 h62 h64 h91 h92 h100 h120 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u126 := (R u62 Z3158 62)
  have u96 := (R u128 (R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127) 128)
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
  have u32 := (R u96 Z1606 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743596 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z546 91),(R Z2830 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3868,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4153 u115 115) u127 127),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u1 Z102 1),(R u48 Z2383 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z777,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z777,Z777⟩,⟨(R u21 Z1133 21),Z3950,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u36 Z1819 36)⟩,⟨⟨Z284,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z284,Z284⟩,⟨Z883,Z3488,Z883,Z883⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z4031 u124 124),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,(R u37 Z1907 37)⟩,⟨⟨Z497,(R u36 Z2657 36),Z497,Z497⟩,⟨(R Z957 u27 27),Z3661,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1521 u32 32),Z4116,(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R u48 (R u36 Z2016 36) 48)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2299 u173 173),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u57 Z2925 57),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),Z3912,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u36 Z1724 36),(R (R Z4166 u124 124) u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩,⟨⟨(R u65 Z117 65),(R u48 Z2388 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u48 (R u15 Z786 15) 48),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u48 (R u15 Z786 15) 48),(R u48 (R u15 Z786 15) 48)⟩,⟨(R u85 Z1157 85),(R Z3958 u124 124),(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R (R (R u36 Z1843 36) u44 44) u164 164)⟩,⟨⟨Z405,(R (R Z2562 u58 58) u178 178),Z405,Z405⟩,⟨Z906,Z3505,Z906,Z906⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z4043 u115 115),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,(R u37 Z1913 37)⟩,⟨⟨Z503,(R u120 Z2686 120),Z503,Z503⟩,⟨(R u91 Z970 91),Z3668,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u96 Z1538 96),(R Z4123 u127 127),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u57 Z2067 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u62 Z2335 62),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z614 u92 92),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u85 Z1103 85),Z3929,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R Z1761 u100 100)⟩,⟨⟨Z155,(R u48 (R u15 Z2392 15) 48),Z155,Z155⟩,⟨(R u96 Z815 96),Z3318,(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u120 Z1224 120),(R Z3998 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u37 (R Z1888 u5 5) 37)⟩,⟨⟨Z465,(R (R Z2616 u59 59) u179 179),Z465,Z465⟩,⟨Z925,Z3524,Z925,Z925⟩,⟨(R u21 Z1449 21),(R Z4083 u107 107),(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u37 Z1969 37)⟩,⟨⟨(R u15 Z513 15),(R u37 (R u21 Z2720 21) 37),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1014 u28 28) u148 148),Z3810,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u15 Z1573 15),(R (R Z4130 u107 107) u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2086⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 (R u48 Z2345 48) 62),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z723,(R u57 Z3117 57),Z723,Z723⟩,⟨Z1128,Z3934,Z1128,Z1128⟩,(R u36 Z1774 36)⟩,⟨⟨Z172,(R u15 Z2401 15),Z172,Z172⟩,⟨(R u21 (R u1 Z842 1) 21),Z3325,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1242 57),(R Z4012 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u101 Z1898 101)⟩,⟨⟨Z476,(R u36 Z2650 36),Z476,Z476⟩,⟨Z934,Z3613,Z934,Z934⟩,⟨(R u62 Z1510 62),(R Z4098 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u37 Z1974 37)⟩,⟨⟨Z521,(R u120 Z2792 120),Z521,Z521⟩,⟨(R Z1039 u92 92),Z3823,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z4147 u127 127),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z565,(R u128 (R u120 Z2902 120) 128),Z565,Z565⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3896,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4157 u124 124),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u1 Z103 1),(R u48 Z2385 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u15 Z778 15),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u21 Z1140 21),(R Z3951 u107 107),(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u36 Z1825 36)⟩,⟨⟨Z287,(R u57 Z2490 57),Z287,Z287⟩,⟨Z894,Z3495,Z894,Z894⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z4033 u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u37 Z1908 37)⟩,⟨⟨Z498,(R u36 Z2661 36),Z498,Z498⟩,⟨(R Z962 u27 27),Z3663,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u96 Z1527 96),(R Z4117 u115 115),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u48 (R u36 Z2022 36) 48)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z2311 101),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u57 Z2926 57),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1080 21),(R Z3915 u124 124),(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u36 Z1726 36)⟩,⟨⟨Z141,(R u48 (R u15 Z2389 15) 48),Z141,Z141⟩,⟨(R u48 Z790 48),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z3960 u127 127),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,(R (R (R u36 Z1844 36) u44 44) u164 164)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R Z2563 u58 58) u178 178),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z922,Z3506,Z922,Z922⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z4047 u124 124),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,(R u37 Z1959 37)⟩,⟨⟨Z504,(R u37 (R u21 Z2710 21) 37),Z504,Z504⟩,⟨Z989,Z3670,Z989,Z989⟩,⟨(R u96 Z1540 96),(R Z4125 u107 107),(R u96 Z1540 96),(R u96 Z1540 96)⟩,(R u57 Z2070 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 (R u48 Z2341 48) 62),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z616 u92 92),(R u62 (R u57 Z3106 57) 62),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u85 Z1104 85),(R Z3930 u107 107),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u36 Z1770 36)⟩,⟨⟨(R u36 Z156 36),Z2394,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u96 Z817 96),Z3319,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u96 Z1225 96),(R Z4003 u115 115),(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R u101 Z1890 101)⟩,⟨⟨Z471,(R (R Z2618 u59 59) u179 179),Z471,Z471⟩,⟨Z929,Z3525,Z929,Z929⟩,⟨(R u85 Z1475 85),(R Z4084 u107 107),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u37 Z1970 37)⟩,⟨⟨Z516,(R u62 Z2770 62),Z516,Z516⟩,⟨(R (R Z1015 u28 28) u148 148),Z3816,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z4132 u107 107) u127 127),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,Z2117⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2362,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z727 15),(R u57 Z3118 57),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1129,(R Z3937 u124 124),Z1129,Z1129⟩,(R u36 Z1775 36)⟩,⟨⟨Z175,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z175,Z175⟩,⟨(R u21 (R u1 Z849 1) 21),Z3327,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u57 Z1245 57),(R Z4016 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u101 Z1901 101)⟩,⟨⟨Z481,Z2651,Z481,Z481⟩,⟨Z936,Z3632,Z936,Z936⟩,⟨(R u62 Z1518 62),(R Z4101 u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z1983 u167 167)⟩,⟨⟨(R u15 Z525 15),Z2823,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1040 u92 92),Z3825,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u96 (R Z1653 u92 92) 96),(R Z4148 u115 115),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,(R (R Z2168 u105 105) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z2270 u100 100) u107 107) u112 112) u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z567,(R u57 Z2923 57),Z567,Z567⟩,⟨Z1076,(R Z3908 u107 107),Z1076,Z1076⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4160 u127 127),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u1 Z104 1),(R u48 (R u15 Z2386 15) 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u48 (R u15 Z781 15) 48),(R u48 (R u15 Z781 15) 48)⟩,⟨(R u21 Z1142 21),(R Z3954 u115 115),(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R (R (R u36 Z1839 36) u44 44) u164 164)⟩,⟨⟨Z353,Z2541,Z353,Z353⟩,⟨Z897,Z3500,Z897,Z897⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z4039,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,(R u37 Z1910 37)⟩,⟨⟨Z499,Z2662,Z499,Z499⟩,⟨(R u91 Z967 91),Z3665,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u96 Z1529 96),Z4118,(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u48 Z2026 48)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2329,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u57 Z2927 57),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1083 21),(R Z3917 u127 127),(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u36 Z1728 36)⟩,⟨⟨(R u36 Z150 36),(R u48 Z2390 48),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u48 Z792 48),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u96 Z1213 96),Z3996,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u37 Z1873 37)⟩,⟨⟨Z459,(R (R Z2565 u58 58) u178 178),Z459,Z459⟩,⟨Z923,Z3517,Z923,Z923⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z4049 u127 127),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,(R u37 Z1960 37)⟩,⟨⟨Z505,(R u37 (R u21 Z2716 21) 37),Z505,Z505⟩,⟨(R (R Z1011 u28 28) u148 148),Z3703,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1553,(R Z4127 u107 107),Z1553,Z1553⟩,(R u57 Z2076 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u48 Z2342 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z668 u69 69) u79 79),(R u62 (R u57 Z3111 57) 62),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1107 85),Z3932,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u36 Z1771 36)⟩,⟨⟨(R u36 Z157 36),(R u15 Z2395 15),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u96 Z820 96),Z3321,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4004 u115 115),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,(R u101 Z1891 101)⟩,⟨⟨Z473,Z2647,Z473,Z473⟩,⟨Z930,Z3545,Z930,Z930⟩,⟨Z1500,(R Z4089 u115 115),Z1500,Z1500⟩,(R u37 Z1971 37)⟩,⟨⟨(R u15 Z517 15),(R u62 Z2771 62),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1036 u92 92),Z3820,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z4141 u115 115),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2373,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z730 15),(R u62 Z3166 62),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u21 Z1130 21),(R Z3939 u127 127),(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z1782⟩,⟨⟨Z179,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z179,Z179⟩,⟨(R u85 (R u65 Z862 65) 85),Z3328,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1288,(R Z4024 u107 107),Z1288,Z1288⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨Z488,(R u36 Z2655 36),Z488,Z488⟩,⟨Z943,Z3639,Z943,Z943⟩,⟨(R u62 Z1519 62),(R Z4102 u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u101 Z1988 101)⟩,⟨⟨(R u15 Z530 15),Z2824,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1041 u92 92),Z3854,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4149 u115 115),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u37 Z2278 37),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z576,(R u57 Z2924 57),Z576,Z576⟩,⟨(R u21 Z1077 21),(R Z3911 u115 115),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1712,(R Z4161 u127 127),Z1712,Z1712⟩⟩,⟨⟨(R u65 Z116 65),(R u48 Z2387 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u48 (R u15 Z784 15) 48),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u48 (R u15 Z784 15) 48),(R u48 (R u15 Z784 15) 48)⟩,⟨(R u21 Z1144 21),Z3955,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R (R (R u36 Z1842 36) u44 44) u164 164)⟩,⟨⟨Z400,Z2548,Z400,Z400⟩,⟨Z898,Z3501,Z898,Z898⟩,⟨(R (R Z1335 u89 89) u92 92),(R Z4040 u107 107),(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩,(R u37 Z1911 37)⟩,⟨⟨Z501,(R u36 Z2667 36),Z501,Z501⟩,⟨Z968,Z3666,Z968,Z968⟩,⟨(R u96 Z1537 96),(R Z4121 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u48 (R u36 Z2029 36) 48)⟩⟩,⟨⟨⟨Z35,(R u62 (R u48 Z2332 48) 62),Z35,Z35⟩,⟨(R Z612 u92 92),(R u57 Z2928 57),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u21 Z1085 21),Z3918,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1737⟩,⟨⟨(R u36 Z151 36),(R u48 (R u15 Z2391 15) 48),(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z814,Z3317,Z814,Z814⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z3997 u107 107),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,(R u37 Z1878 37)⟩,⟨⟨Z462,(R (R Z2615 u59 59) u179 179),Z462,Z462⟩,⟨Z924,Z3521,Z924,Z924⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z4082,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,(R u37 Z1961 37)⟩,⟨⟨Z512,(R u37 (R u21 Z2719 21) 37),Z512,Z512⟩,⟨(R (R Z1013 u28 28) u148 148),Z3756,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u15 Z1569 15),(R Z4128 u107 107),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u57 Z2080 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u62 (R u48 Z2343 48) 62),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z674,(R u62 (R u57 Z3112 57) 62),Z674,Z674⟩,⟨(R u85 Z1108 85),(R Z3933 u115 115),(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u36 Z1773 36)⟩,⟨⟨(R u36 Z161 36),Z2399,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3322,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4011 u124 124),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,(R u101 Z1892 101)⟩,⟨⟨Z475,Z2649,Z475,Z475⟩,⟨Z932,Z3598,Z932,Z932⟩,⟨(R u62 Z1507 62),(R Z4090 u115 115),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u37 Z1972 37)⟩,⟨⟨(R u15 Z519 15),(R Z2776 u56 56),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1037 u92 92),Z3821,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u96 Z1635 96),Z4142,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2379 u112 112) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z731 15),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u21 Z1131 21),Z3944,(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z1785⟩,⟨⟨Z184,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z184,Z184⟩,⟨(R u85 (R u65 Z868 65) 85),Z3412,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z4027 u115 115),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,(R u37 Z1906 37)⟩,⟨⟨Z495,Z2656,Z495,Z495⟩,⟨Z946,Z3641,Z946,Z946⟩,⟨(R u62 Z1520 62),(R Z4114 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2011⟩,⟨⟨(R u91 Z541 91),(R Z2829 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1046 21),Z3866,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4151 u115 115) u124 124),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2743596 ok2743596)
