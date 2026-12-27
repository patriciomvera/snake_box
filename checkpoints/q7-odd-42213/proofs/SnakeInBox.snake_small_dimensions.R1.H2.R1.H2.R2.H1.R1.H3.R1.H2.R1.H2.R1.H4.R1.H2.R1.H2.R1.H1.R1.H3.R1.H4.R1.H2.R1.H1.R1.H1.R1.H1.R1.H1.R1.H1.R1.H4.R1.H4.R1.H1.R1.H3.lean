import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087801408) (lf 155655) (lf 155655)) (lf 1532067) (lf 132506252353743) (lf 210014908956734)) (node (node (lf 11342585993) (lf 138553901154406) (lf 11342585993) (lf 11342585993)) (lf 8855301943827497320616) (lf 139103322218701) (lf 3375413)) (node (lf 18143619751945) (lf 16980123837) (lf 13208364209366475784230) (lf 3506533)) (node (lf 319523) (lf 8486466157489704943750) (lf 132507192058031) (lf 116558433779736))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 6107619411) (lf 1157563658807279808)) (node (lf 7674638256168252833928) (lf 12752191654) (lf 6376087639) (lf 3547567)) (node (lf 1270064576834265106) (lf 35738356260897) (lf 136904835915945) (lf 3408241)) (node (lf 95119098552453) (lf 1794253) (lf 9445818464107210014928) (lf 1597475))) (node (node (node (lf 1543626759) (lf 125358553464916) (lf 1543626759) (lf 1543626759)) (lf 16040452263) (lf 1540282755446259734) (lf 3383707)) (node (lf 10182836929063844724740) (lf 136902151184565) (lf 1585320401457348688) (lf 3178833)) (node (lf 990895282853150860) (lf 9445602264933327044768) (lf 1958123) (lf 3473789)) (node (lf 15503581351) (lf 15906513101) (lf 2039989) (lf 2031651))) (node (node (node (lf 13745036271621) (lf 126458870415456) (lf 13745036271621) (lf 13745036271621)) (lf 62125695639569) (lf 53332555817045) (lf 3211559)) (node (lf 47830433718291) (lf 35738221977645) (lf 106993846205060452603936802) (lf 3178845)) (node (lf 35736342700049) (lf 13758931077) (lf 139104127590605) (lf 13087408144)) (node (lf 128104984289417) (lf 14966989007) (lf 2072701) (lf 16644374568)))) (node (node (node (node (lf 1335429) (lf 125357211287616) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 14027432081) (lf 141304224751841)) (node (node (lf 11611021453) (lf 2031851) (lf 11611021453) (lf 11611021453)) (lf 33538661834789) (lf 16980353237) (lf 3506485)) (node (lf 1261021641035644936) (lf 4362592315) (lf 130857454854310) (lf 3424615)) (node (lf 1368227) (lf 15637995657) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 51132995510293) (lf 3195139)) (node (lf 10134659219) (lf 12953526453) (lf 778327) (lf 3342661)) (node (lf 119859250946194) (lf 11806208975238779502624) (lf 15638241449) (lf 3539313)) (node (lf 8412490009117514285188) (lf 1925327) (lf 9445818464106941382832) (lf 14228414548))) (node (node (node (lf 9597689991) (lf 131955623329876) (lf 9597689991) (lf 9597689991)) (lf 26941189333009) (lf 14899929238) (lf 3178773)) (node (lf 12147925139) (lf 136901614182553) (lf 1585320401323032608) (lf 3391829)) (node (lf 6375858199) (lf 581699) (lf 62129722662957) (lf 3383707)) (node (lf 26940786663461) (lf 15906480269) (lf 1876181) (lf 98967321215016))) (node (node (node (lf 9740061023700435124228) (lf 16644833376) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030849705) (lf 68725987057749) (lf 3408169)) (node (lf 5838659603) (lf 11658630518499585720364) (lf 59930162274341) (lf 3375457)) (node (lf 10805780625) (lf 1630279) (lf 9298226494919463764140) (lf 126453501706256)) (node (lf 8560118009301034123400) (lf 13893165199) (lf 1711436586065690684) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 131954281152576) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 16175079633) (lf 141304224555201)) (node (node (lf 918828891648401540) (lf 138554572243056) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387141674136125476) (lf 6510338139) (lf 3326269)) (node (lf 101715094446217) (lf 532543) (lf 132506789404901) (lf 3178861)) (node (lf 29139809902597) (lf 127556637982856) (lf 1657386792662171728) (lf 16644243480))) (node (node (node (lf 11074183301) (lf 16107044931) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 12544200348022960848916) (lf 3293443)) (node (lf 1220629) (lf 12953526441) (lf 123160269373654) (lf 3293511)) (node (lf 14832378005) (lf 106115691389105) (lf 16712016041) (lf 3252619)) (node (lf 25841275035655) (lf 1679437) (lf 1007667) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 125358687682646) (lf 11208351879) (lf 11208351879)) (lf 62125695688721) (lf 6241869907) (lf 3473689)) (node (lf 14295441557) (lf 94905178124558541550665754) (lf 141302345375905) (lf 3539285)) (node (lf 10551960982613844475918) (lf 1630403) (lf 68726792429613) (lf 3506559)) (node (lf 1333091880732508196) (lf 6376005711) (lf 16712016057) (lf 116559507521576))) (node (node (node (lf 11342520455) (lf 15772450916) (lf 11342520455) (lf 11342520455)) (lf 132503030833321) (lf 12839492374438441861196) (lf 3522857)) (node (lf 10268893319) (lf 12953559227) (lf 1603340847750348836) (lf 3490145)) (node (lf 15100813457) (lf 12027736546106338197510) (lf 62129856897071) (lf 138548129792016)) (node (lf 876591) (lf 53331750412305) (lf 17249050861) (lf 125356405981236)))) (node (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 8855446076609906966672) (lf 141303419248833)) (node (lf 113261375774854) (lf 1387141674136010772) (lf 6510338135) (lf 3440961)) (node (lf 828746454143238280) (lf 12953575599) (lf 136905372803303) (lf 3285391)) (node (lf 55528894341157) (lf 745551) (lf 1657386792527724592) (lf 12080021539))) (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 1761367) (lf 3449251)) (node (lf 29138736029701) (lf 16711622825) (lf 1843297) (lf 3244363)) (node (lf 990879889287708812) (lf 7121298999747529801888) (lf 909419) (lf 3375485)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 1666398938913718322) (lf 1335403))) (node (node (node (lf 7305658333200028598407) (lf 131955757547606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605713) (lf 14967087323) (lf 3277083)) (node (lf 14295408773) (lf 1548349) (lf 9445746397716005126304) (lf 3473751)) (node (lf 6509830169) (lf 11953868503918561476612) (lf 139104396091621) (lf 10939924496)) (node (lf 92919941079177) (lf 7449731143) (lf 8389615707) (lf 126455112319016))) (node (node (node (lf 10268778629) (lf 15435915366) (lf 10268778629) (lf 10268778629)) (lf 106114751733905) (lf 14832853205) (lf 3309867)) (node (lf 14429642887) (lf 106115557138605) (lf 1612349146651181126) (lf 3375461)) (node (lf 123708011454617) (lf 14430036103) (lf 7449927727) (lf 98966247473176)) (node (lf 1925293) (lf 12396644407632502292496) (lf 1153060608667254972) (lf 131953475846196))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116561118134336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 123709085573265) (lf 210014103650366)) (node (node (lf 11342651529) (lf 16107044971) (lf 11342651529) (lf 11342651529)) (lf 3959857203) (lf 15101305037) (lf 3391797)) (node (lf 10330320810210796666888) (lf 16980091053) (lf 128108608413863) (lf 3539301)) (node (lf 417827) (lf 14027382981) (lf 1080995317913796814) (lf 117657945423896))) (node (node (node (lf 4630683653) (lf 15301640259) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 5839151123) (lf 1157561459784024256)) (node (lf 1543675923) (lf 12752191638) (lf 6376087639) (lf 3178821)) (node (lf 12550627475) (lf 11806208975238779502624) (lf 15638257833) (lf 3441009)) (node (lf 99517145063557) (lf 1925325) (lf 9445818464107210014896) (lf 1335363))) (node (node (node (lf 2617434119) (lf 126458065109076) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 122609976533143) (lf 3178761)) (node (lf 10268876947) (lf 106115288604825) (lf 1585320401457348640) (lf 3211601)) (node (lf 4228128791) (lf 9445602263833815416992) (lf 1941613) (lf 3506557)) (node (lf 15503515783) (lf 14832738501) (lf 2072805) (lf 2031779))) (node (node (node (lf 22541666164741) (lf 15033262176) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446929) (lf 68725987057755) (lf 3227943)) (node (lf 1677910023) (lf 68723839311925) (lf 1876069) (lf 3277149)) (node (lf 53328528744465) (lf 14295801989) (lf 130307497500845) (lf 116557896908816)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 68727732019293) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 132506252353741) (lf 141304224751809)) (node (node (lf 13758505101) (lf 16912449643) (lf 13758505101) (lf 13758505101)) (lf 33538661834773) (lf 16980353229) (lf 3522869)) (node (lf 1261025489527685128) (lf 4362592315) (lf 127558852591782) (lf 3457383)) (node (lf 1351717) (lf 127557309087940) (lf 62129856946257) (lf 10201423896))) (node (node (node (lf 11074084997) (lf 1925187) (lf 11074084997) (lf 11074084997)) (lf 3288719375) (lf 1531274456545771588) (lf 3227907)) (node (lf 10403094675) (lf 12416622761) (lf 778319) (lf 3162439)) (node (lf 10805797013) (lf 1441187619047604256) (lf 16712081641) (lf 3359091)) (node (lf 8412526037914533249156) (lf 1794243) (lf 9445818463007429755056) (lf 14362001443))) (node (node (node (lf 10134560903) (lf 16644735060) (lf 10134560903) (lf 10134560903)) (lf 62125695688745) (lf 14430027926) (lf 3375385)) (node (lf 14295408787) (lf 9150449853405299277976) (lf 141302345490653) (lf 3424597)) (node (lf 10551960966120767406094) (lf 680003) (lf 68727060930637) (lf 3408255)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 1876149) (lf 105564391079976))) (node (node (node (lf 9731907719) (lf 138553498501216) (lf 9731907719) (lf 9731907719)) (lf 106114751783057) (lf 68725987057741) (lf 3424553)) (node (lf 5838659591) (lf 11658900736126696767532) (lf 1603340847750594628) (lf 3408225)) (node (lf 12953329817) (lf 56630687948871) (lf 1957999) (lf 15771762704)) (node (lf 8560118009301034107016) (lf 16040714383) (lf 1711436586065559612) (lf 116560312827956)))) (node (node (node (node (lf 1335443) (lf 16644571200) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 15101206673) (lf 141303956250849)) (node (node (lf 1140973575) (lf 16913465468) (lf 1140973575) (lf 1140973575)) (lf 1387141674136125460) (lf 6510338139) (lf 3350935)) (node (lf 6789122479188201341064) (lf 516155) (lf 136904835916005) (lf 3309933)) (node (lf 55528894308389) (lf 127557309087880) (lf 1657386792662171696) (lf 138548666662936))) (node (node (node (lf 13221666949) (lf 16107724912) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 1531274456545656852) (lf 3326211)) (node (lf 29138736029715) (lf 12953526425) (lf 123160269373646) (lf 3342663)) (node (lf 12684894349) (lf 106115691323553) (lf 9150666052579048063144) (lf 3449251)) (node (lf 56628003282983) (lf 5436448837) (lf 811091) (lf 15301640227))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 35737416605737) (lf 6241869851) (lf 3490073)) (node (lf 99516071190661) (lf 12685107355) (lf 1153045214564942032) (lf 3359063)) (node (lf 1318945) (lf 1613893) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 1333088032240467976) (lf 7449747535) (lf 141303956185273) (lf 117659019165736))) (node (node (node (lf 84122371432581) (lf 131956697071716) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766673) (lf 12839492372788973043788) (lf 3162411)) (node (lf 118207768879239) (lf 139101174472891) (lf 1062977070777794724) (lf 3514795)) (node (lf 15101075617) (lf 14430101703) (lf 7584211023) (lf 10200834072)) (node (lf 10994736881380318609442) (lf 62128917192781) (lf 17249050845) (lf 126455917625396)))) (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 12684992677) (lf 5839167571) (lf 1157563659344281824)) (node (lf 7674566190327676371080) (lf 846777897163456660) (lf 6510338127) (lf 3473729)) (node (lf 828750302635278472) (lf 105565935583406) (lf 16175145191) (lf 3309935)) (node (lf 55528357404677) (lf 12175328519692063703106) (lf 141303419363537) (lf 12080930868))) (node (node (node (lf 1543577607) (lf 16913031292) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 1540282755446358086) (lf 3482023)) (node (lf 46730922074117) (lf 16711622809) (lf 53332690051153) (lf 3260747)) (node (lf 990895282853200020) (lf 9445602264933595545776) (lf 876643) (lf 3391869)) (node (lf 11745435815) (lf 7315497029) (lf 2072825) (lf 1925283))) (node (node (node (lf 1122313) (lf 16644751446) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 14967070875) (lf 3326235)) (node (lf 7822230218758660702340) (lf 35738222026805) (lf 1153045214564843680) (lf 3490135)) (node (lf 4362346513) (lf 11953940561512599404548) (lf 132507057823917) (lf 92368640737296)) (node (lf 101716705222823) (lf 7449862223) (lf 8389615675) (lf 11275165736))) (node (node (node (lf 11342520453) (lf 15772467302) (lf 11342520453) (lf 11342520453)) (lf 132504104607913) (lf 16980353243) (lf 3326251)) (node (lf 963853893275631750) (lf 12953559221) (lf 1612349146651181094) (lf 3391845)) (node (lf 123708011454609) (lf 15503777927) (lf 7449731119) (lf 105563317338136)) (node (lf 1433763) (lf 12396716465226540220432) (lf 7449862207) (lf 16644472884))))) (node (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 15101206733) (lf 1720442135247568958)) (node (node (lf 6198790635083801870468) (lf 16108052592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3557187603) (lf 16980386013) (lf 3424565)) (node (lf 10330320810210796666888) (lf 9298023808194401697964) (lf 131407143297191) (lf 3359079)) (node (lf 811043) (lf 15638077639) (lf 1080995317913600174) (lf 123155503644696))) (node (node (node (lf 4630814725) (lf 15302418532) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 1744981) (lf 3162371)) (node (lf 1812127763) (lf 12349390998) (lf 778331) (lf 3227973)) (node (lf 14698111123) (lf 1441187619047702576) (lf 16175145189) (lf 3457393)) (node (lf 125905424130181) (lf 1695939) (lf 8892402629997261095088) (lf 1597603))) (node (node (node (lf 4764917767) (lf 14227955796) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 14899929286) (lf 3211529)) (node (lf 99516071190675) (lf 136902151184553) (lf 12986944728738600452128) (lf 3293521)) (node (lf 6375858209) (lf 1597507) (lf 68727060930661) (lf 3539325)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 2072789) (lf 16912449571))) (node (node (node (lf 22541666230281) (lf 15772418144) (lf 22541666230281) (lf 22541666230281)) (lf 91882494582086001678942224) (lf 68725718605909) (lf 3326247)) (node (lf 5838675991) (lf 68723839311917) (lf 59930162520133) (lf 3293533)) (node (lf 53330676293657) (lf 15369543813) (lf 8855504637150434525356) (lf 123154966773776)) (node (lf 8560118009301034123428) (lf 14966972615) (lf 68726792364093) (lf 105565196386356)))) (node (node (node (node (lf 1204359) (lf 12885778496) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 123709085556881) (lf 141304224686305)) (node (node (lf 13758472325) (lf 16913358972) (lf 13758472325) (lf 13758472325)) (lf 29140480991253) (lf 1826911) (lf 3391803)) (node (lf 1261025489527668744) (lf 4362592303) (lf 1071984270166769830) (lf 3506535)) (node (lf 29140078370853) (lf 114362498449544) (lf 62129856716849) (lf 15771828248))) (node (node (node (lf 13221568645) (lf 1597547) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 1531274456545771540) (lf 3252619)) (node (lf 10403111059) (lf 12416622745) (lf 123710025195735) (lf 3211591)) (node (lf 12684894363) (lf 1441187618913386528) (lf 136905372803241) (lf 3391859)) (node (lf 8412526040113556504708) (lf 1925339) (lf 1007715) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 35737416622097) (lf 1794139) (lf 3408153)) (node (lf 10268876933) (lf 4228358203) (lf 141302345490641) (lf 3473749)) (node (lf 10551960982613844508694) (lf 811075) (lf 68727060930605) (lf 3441023)) (node (lf 26940786663433) (lf 1695823) (lf 1745077) (lf 11274838056))) (node (node (node (lf 92919001325703) (lf 126459138850916) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607919) (lf 68725718556749) (lf 3457321)) (node (lf 10268893331) (lf 11658900734477227950124) (lf 1603340847750594596) (lf 3440993)) (node (lf 15100813465) (lf 56630687883271) (lf 7584211047) (lf 131951059927056)) (node (lf 385069) (lf 1712209) (lf 14020088513050138345532) (lf 117659824472116)))) (node (node (node (node (lf 1597587) (lf 138551351017536) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 16174948497) (lf 141303956250817)) (node (lf 3154255887) (lf 1387137825643986964) (lf 53332690001999) (lf 3375425)) (node (lf 720660063086346376) (lf 516143) (lf 15638257893) (lf 3342701)) (node (lf 55528088969221) (lf 127557309071496) (lf 13577312605488510795824) (lf 11274616867))) (node (node (node (lf 13221798021) (lf 2031683) (lf 13221798021) (lf 13221798021)) (lf 7449468943) (lf 121510330671253) (lf 3350935)) (node (lf 46730922074131) (lf 16711688377) (lf 123160269340878) (lf 3162443)) (node (lf 14832377997) (lf 141300197744817) (lf 1925227) (lf 3187075)) (node (lf 56627600613383) (lf 6241787981) (lf 811059) (lf 15302156388))) (node (node (node (lf 13355901063) (lf 14362173526) (lf 13355901063) (lf 13355901063)) (lf 26941055115281) (lf 6107586587) (lf 3522841)) (node (lf 117108257235077) (lf 12819325083) (lf 1013431976714698912) (lf 3408215)) (node (lf 2214797329) (lf 55531042086981) (lf 110016824881924623630434348) (lf 83572547584016)) (node (lf 1333091880732508168) (lf 5436465167) (lf 140754200363192) (lf 123156577386536))) (node (node (node (lf 9731907717) (lf 16644866148) (lf 9731907717) (lf 9731907717)) (lf 132504104607917) (lf 139103322218715) (lf 3195179)) (node (lf 14429659287) (lf 12685107381) (lf 1892455) (lf 3539297)) (node (lf 106113677861009) (lf 15503843527) (lf 7584210991) (lf 10939990040)) (node (lf 1433773) (lf 53331750395921) (lf 16980484317) (lf 12080472116)))) (node (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 6107603027) (lf 1157563659344281792)) (node (lf 7674638256168252850316) (lf 12416508055) (lf 6510338127) (lf 3506497)) (node (lf 828750302635262088) (lf 1581121) (lf 132506789404841) (lf 3342703)) (node (lf 55528894275589) (lf 1695949) (lf 141303419363505) (lf 12885426211))) (node (node (node (lf 2617319431) (lf 117661971955796) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 1540282755446358038) (lf 3514795)) (node (lf 46732801155093) (lf 106115288703145) (lf 53332689952801) (lf 3293515)) (node (lf 990895282853200012) (lf 9445602264933595545760) (lf 1007723) (lf 3416479)) (node (lf 11342766215) (lf 7315628109) (lf 2040037) (lf 16107044899))) (node (node (node (lf 13745036271623) (lf 138552827412566) (lf 13745036271623) (lf 13745036271623)) (lf 35737416572945) (lf 122060556427418) (lf 3359007)) (node (lf 1237015) (lf 68723839311931) (lf 1153045214430625952) (lf 3539287)) (node (lf 6509830161) (lf 14295867589) (lf 139104396091597) (lf 98965710602256)) (node (lf 97318121824393) (lf 7449731087) (lf 1007707) (lf 15771959336))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607889) (lf 139103322218709) (lf 3178801)) (node (lf 1253401) (lf 12953559213) (lf 1612345298024710182) (lf 3424613)) (node (lf 1335331) (lf 127008023109831) (lf 110620845065368920025317422) (lf 10201096216)) (node (lf 1532079) (lf 15101206735) (lf 210014909087838) (lf 138550545711156))))) (node (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 16174948557) (lf 141304224751857)) (node (node (lf 9731940485) (lf 2031723) (lf 9731940485) (lf 9731940485)) (lf 1482805) (lf 14832804045) (lf 3473717)) (node (lf 1261025489527685140) (lf 1564735) (lf 130857454854342) (lf 3408231)) (node (lf 1351843) (lf 14027382921) (lf 1076488969238724782) (lf 125354526933016))) (node (node (node (lf 9463472261) (lf 15435874371) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 51132995625029) (lf 3187075)) (node (lf 5570224147) (lf 12752044182) (lf 6376054863) (lf 3293509)) (node (lf 14698373275) (lf 1441187619047702560) (lf 16712016101) (lf 3482023)) (node (lf 8412526040113757855906) (lf 1794255) (lf 9445818464107209818288) (lf 14227767331))) (node (node (node (lf 4765048839) (lf 15772319828) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 122060220711062) (lf 3326217)) (node (lf 117108257235091) (lf 136902151184537) (lf 1585320401457250336) (lf 3375445)) (node (lf 4228079639) (lf 565315) (lf 62129722662989) (lf 3359103)) (node (lf 1384489) (lf 14832738445) (lf 2072757) (lf 16912769148))) (node (node (node (lf 9739988966106397196292) (lf 131956428636256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 106114751783081) (lf 53332555767885) (lf 3375401)) (node (lf 47830433718279) (lf 68723570810925) (lf 59930162520101) (lf 3318163)) (node (lf 53330676293649) (lf 8412670172895966150788) (lf 9298240007368015970476) (lf 125353990062096)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 1711436586065690716) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 15772155968) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 132505178579089) (lf 141304224686273)) (node (node (lf 13758734477) (lf 16644964464) (lf 13758734477) (lf 13758734477)) (lf 33538661720085) (lf 53332690034775) (lf 3178813)) (node (lf 84122774184073) (lf 4362592303) (lf 130857387475110) (lf 3539303)) (node (lf 55528357437477) (lf 1044949476048404616) (lf 62129722499121) (lf 131951596797976))) (node (node (node (lf 11074117765) (lf 1925315) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 1531270608053633044) (lf 3260675)) (node (lf 84672462880915) (lf 16711622837) (lf 123710025162959) (lf 3227975)) (node (lf 14832378011) (lf 141300197744829) (lf 16175145129) (lf 3506547)) (node (lf 1368103) (lf 1053962173398220994) (lf 1007699) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 62126769446959) (lf 6376104027) (lf 3424537)) (node (lf 12147957909) (lf 8254890043) (lf 141302345490593) (lf 3490133)) (node (lf 10551960982613844508686) (lf 1614019) (lf 68726792429645) (lf 3473791)) (node (lf 10920688686960707141640) (lf 5436465223) (lf 17249018041) (lf 13087604776))) (node (node (node (lf 10268778631) (lf 15301697636) (lf 10268778631) (lf 10268778631)) (lf 106114751766697) (lf 12839366271999406669900) (lf 3506473)) (node (lf 118207768879251) (lf 106115557187765) (lf 1603336999258325028) (lf 3473761)) (node (lf 12953329809) (lf 12027664488512300269574) (lf 62129856897103) (lf 16644177936)) (node (lf 483375) (lf 62128917192783) (lf 1711436585126035516) (lf 123157382692916)))) (node (node (node (node (lf 873787397950718084) (lf 14227767363) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686285) (lf 132506252353681) (lf 141303956119745)) (node (lf 113809185431687) (lf 11363464594523139899412) (lf 6510338135) (lf 3408193)) (node (lf 828750302635278484) (lf 12953575611) (lf 128108608659625) (lf 3211631)) (node (lf 29140078338053) (lf 647245) (lf 1657386792661942320) (lf 11275624488))) (node (node (node (lf 7231862348606289805445) (lf 2031811) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 120960574849172) (lf 3416479)) (node (lf 46732801122323) (lf 12416524441) (lf 122610177982670) (lf 3195211)) (node (lf 846764701211852940) (lf 141300197744801) (lf 893035) (lf 3219847)) (node (lf 10846892702916925472774) (lf 7315529805) (lf 679987) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 62125695672361) (lf 104576584825608357357961242) (lf 3244315)) (node (lf 12147925125) (lf 104466222637210) (lf 1153045214564941984) (lf 3424599)) (node (lf 4362346521) (lf 55531042021381) (lf 110016824868412175078228012) (lf 9663963152)) (node (lf 1333091880732491784) (lf 6375989319) (lf 1024123) (lf 125355600674856))) (node (node (node (lf 92919001325701) (lf 138553766936676) (lf 92919001325701) (lf 92919001325701)) (lf 132503030833297) (lf 15101305051) (lf 3244331)) (node (lf 14429642899) (lf 16980091067) (lf 61029808365639) (lf 3228003)) (node (lf 123705863905425) (lf 15503909063) (lf 7449927759) (lf 92369177608216)) (node (lf 1532077) (lf 62128917192721) (lf 16980484285) (lf 15772057652)))) (node (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 5704933395) (lf 1157563659344150720)) (node (lf 7674638256168252850312) (lf 104465954029718) (lf 794719) (lf 3522881)) (node (lf 1269787) (lf 35738356260913) (lf 16712016103) (lf 3375473)) (node (lf 99517413531813) (lf 1679555) (lf 132507057660081) (lf 12886237248))) (node (node (node (lf 4764803079) (lf 123159530176596) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 1540278906820018198) (lf 3547567)) (node (lf 46732801122309) (lf 106115288703129) (lf 53332555735073) (lf 3342667)) (node (lf 990895282450497676) (lf 9445602264933595480224) (lf 1941739) (lf 3441021)) (node (lf 15503532199) (lf 14027432133) (lf 2040021) (lf 16107462768))) (node (node (node (lf 22541666164743) (lf 125359358771296) (lf 22541666164743) (lf 22541666164743)) (lf 62126769446953) (lf 1810525) (lf 3522847)) (node (lf 1677910035) (lf 68723570860085) (lf 6913040483) (lf 3391835)) (node (lf 6510092321) (lf 15369609413) (lf 139104396091565) (lf 105562780467216)) (node (lf 128104984289447) (lf 14027448519) (lf 1007675) (lf 131952670539816))) (node (node (node (lf 10268844169) (lf 16644882534) (lf 10268844169) (lf 10268844169)) (lf 7084346957107568115856) (lf 15101305045) (lf 3211569)) (node (lf 18143619768341) (lf 139101174472877) (lf 1612349146650951718) (lf 3457381)) (node (lf 303139) (lf 127008023044231) (lf 132507192058063) (lf 13087473688)) (node (lf 1925295) (lf 16174948559) (lf 210014909087806) (lf 12885450816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22561b584950875 0x225e32787330dd9 0x2f423481070986 0x35c0d1829a9133) (w 0x22762eb86009137 0x4da44fc41b0879 0x10aa10dc21b043a 0x1802450c5e70b5e)) (q (w 0x1e400b48a38b5e 0x1cf437d48a580de 0x1102454c721114f 0x42c32586410da6) (w 0x22b624c84409157 0x1b4a457c0bd0525 0x1cf439d48b18e92 0x179c45ac6eb1167))) (q (q (w 0x153c23588b78986 0x22ee2b685fe9173 0x4e40a082d30251 0x22fe458864a917b) (w 0x16dc21e48c1887a 0x231620d842c9187 0x1ce4463c7490e8d 0x12a42f586011193)) (q (w 0xdcc22348cb8bae 0x22cc39048cd895e 0x23462c885e7119f 0x1812456c0e51159) (w 0xb243e548d38b5a 0x1d2c30148d59026 0x17042e3889291af 0x182c304880691b3)))) (q (q (q (w 0x21ac30b881491b7 0xb0c08d48db91b6 0x237e26f84f891bb 0x238636987490d8d) (w 0x1a5a469c8d309f1 0xb1c46a48e38e7a 0x239e39b86b691cb 0x235447282c30fc1)) (q (w 0x23963a486e891ab 0x23ae26388e98e8e 0x1cae320872b0b71 0x1a5432087470c01) (w 0x23be399868491db 0x1b62478c7370ce9 0x1752479c70b0e4e 0x1cf436448f58a62))) (q (q (w 0x1dea47cc6eb11ef 0x23ee46a87770562 0x10ec472c8e50da5 0x23fe1bb850a91fb) (w 0x1a74480c6f30de1 0x241647186829207 0x241e31b86830529 0x17f2484c3770895)) (q (w 0x1ccc365490b8bae 0x18f43448294921b 0x16bc2fe490f8d9e 0x244e47586009223) (w 0x1a5248ac5d70bfd 0x1a5419549178e92 0x17fc48cc7470c82 0x24763a487389237))))) (q (q (q (q (w 0x247e34c88ef0531 0x14ac2ea49218646 0x249613782049247 0x1c7a493c41109b9) (w 0x24ae38289298e92 0x1704496c5bb0ff9 0x15662ac85f8925f 0x16ec498c5c51095)) (q (w 0x24d639e87209267 0xe6c33c86e70d79 0x16ec3fd493783e6 0x6f415249398b8e) (w 0x24f61bc80169277 0x19ea49fc3070545 0x237233dc1f30c6a 0x237640187d102d6))) (q (q (w 0xa7a4a0c3790895 0x16d42774943837a 0x33c06887ea928b 0x25262b68602928f) (w 0xefe1c883bf0725 0x1a0a10ac2150409 0x20dc00b494b8e7a 0x15742fc48378f86)) (q (w 0x1bcc344494d8916 0x243c217494f8d9e 0x1bfc39386cc92a3 0x2556277842f12a7) (w 0xd7424380cb086d 0x255e48b874686bb 0xcb24acc9190c05 0x15b4468495b920a)))) (q (q (q (w 0x1b3a4aec5d70a8a 0x11a43c9495f8de6 0x24f61a8893c92c3 0x258e0c3818903cd) (w 0x1c124b2c5430bf1 0x177430049678e92 0x25ae2d8860092d3 0x10ba4b6c0c3002d)) (q (w 0x19e40f9496f8b6e 0x24a649487468cf3 0x25ce30189718b2e 0x161a4bac9290bfd) (w 0x49422e497787ce 0x18042d8829492f3 0x190438284f892f7 0x22ea4bec4df0ada))) (q (q (w 0x33c08e497f9232 0x624152498182d6 0x3c407680169307 0x5ac1808342930b) (w 0x23be477873e930f 0x17aa4c4c7330e7d 0xa624c5c29911de 0x256e0c9825f12b6)) (q (w 0x4524b6c0cd12d9 0x175c2f5498d80fe 0x9140a9832c931f 0x264e03f811a9323) (w 0x265615d82af0ef1 0x210430a85451091 0x17ac2f484691006 0x238e471873a932f)))))) (q (q (q (q (q (w 0x1cf43344999864e 0x33408e499b8d06 0x3b44c288a5133b 0x45c06188a4933f) (w 0x1a624cfc99f0236 0x10ea4d0c66b0e66 0x190436989a3892e 0x269e0af84c2934b)) (q (w 0x239c38b49a9892e 0x1b5a38bc57d0736 0x26ae3a688e78e66 0xc4419549ad8876) (w 0x1dea4d8c15f135f 0x1cc431549b3856a 0x26de0018677136b 0x1c8c4dcc7330cd5))) (q (q (w 0xc4da86b89377 0x19ac0e749b58736 0x17aa376c6ed0c72 0x1cc435c49bd916a) (w 0x27064d286c6937f 0x8124e1c08b0135 0x262181c2f70606 0x64c277423f847e)) (q (w 0x271e4748600938b 0x57c489c49f1225 0xc4448949c98622 0x18ce31a86329227) (w 0x1bec21585b309d5 0x130231ac6370d92 0x1ce24e5c7511202 0x162c2fe49cd9162)))) (q (q (q (w 0x1ce43a684c10bce 0x1b5c32086390dd2 0x1b6a4e7c43b0da6 0x64c0e849d18de6) (w 0x17ac190889c93a7 0x1ba439c874d0986 0x1b4c36b86410c72 0x11a42eb841b0876)) (q (w 0x275e2eb85e693ab 0x10ac14584e50b71 0x175c2f585e7085a 0x16f43c9878708d2) (w 0x190439c86c70b76 0x1b5431b872d0da6 0x106c1b484970876 0x1de24ecc5bf0f02))) (q (q (w 0x13c24ecc9d90b82 0x22d426449db8326 0x277618b833c916b 0x27664ec83770f05) (w 0x277e2618903064d 0xc9a47ec8fd0985 0x278e14989e1920a 0x16824dec9bd0985)) (q (w 0x16842b485a90432 0x279e47185e893cb 0x244a4f4c2e3065a 0x1952489c5a907da) (w 0x175c48946558c7e 0x97c2a289e89227 0x27b6224883c93d7 0x1bc4263848d092e))))) (q (q (q (q (w 0x1a742d0863d07da 0x9144f4832d0a86 0xa744f588491226 0xad4401816505c6) (w 0x21042eb81bf0fa2 0x17042df85bd0fd6 0x1bc64ec85050a06 0x42a489c24513a5)) (q (w 0x58c03282a301ba 0x9f41028763062e 0x20f24f4c84704ea 0x16cc21d89eb86ee) (w 0x179c2cc84ed0976 0x19444f488490a8a 0x1b4c37d873b0e46 0x190431b86390c76))) (q (q (w 0x199c334866b0cda 0xda412282371226 0x1f440c981af0312 0x19ae1fb84c68c77) (w 0x1bc637885030ba9 0x10b237dc90d0e7d 0x1cfc36785eb0b5e 0x1a1434486390c7a)) (q (w 0x18b431580028c7b 0x18e4365842c8c57 0x17ac149873f0b6e 0xad42ea462d8c7a) (w 0x10b2365c8050d0b 0x1b2a367c41b1382 0xda4367850306ee 0x11a42eb862d05c6)))) (q (q (q (w 0x8f411b833a8d97 0x27a62db842c9227 0x1b2a4f7c1af03a5 0x1b2e37889d9017a) (w 0x130a4f8c3ed0b41 0x13a40e949f3893e 0x10ac26185e70202 0x199c36386e90e72)) (q (w 0x1b3c4d186d30c82 0x175c3f6841b092e 0x16f43e487f106ee 0x11a40d783690b82) (w 0x1bc40df86cb0203 0xb8c31646cb93b2 0x19ec38e46f1817a 0xfb42a185a493eb))) (q (q (w 0x27e61dd85e693ef 0x1a2a338c63f0ce1 0x26dc0f9463f8c7e 0x16c431e8292936f) (w 0x1bc417180bd0c7b 0x19de33b81f28de3 0x27ee2f386fb0859 0x1ce421685af0bcd)) (q (w 0x16dc4fd49fd8d8e 0x1ae41cd49ff8b62 0xbbe17782048d73 0x1cec21585af0bd5) (w 0x1c92500c6370d92 0x280e37787258e4e 0x1932502c4c90b32 0x274a503c6830e7a))))))) (q (q (q (q (q (q (w 0x2f414a4a0984be 0x283604381409417 0xa8a507c6990655 0x23dc3264a11855e) (w 0xa50ac42f1427 0x21da312c6270c4a 0x189e2de892f0326 0x1b2631b86c90859)) (q (w 0x1944336c7270cd9 0x28661b489a2942f 0x190432580e5020d 0x20540b28a190da6) (w 0x286605e841b056a 0xda450dc41b1345 0xc1c24b8600943b 0x56408380dd0546))) (q (q (w 0x1a043a68a0b0b62 0x1b5c32086390c96 0x28644d180bd0da6 0x24bc0df87e30c4e) (w 0x27641b4885d0836 0x2f4367463986ee 0x125c4ea4a1988d2 0x40250fc7e513ab)) (q (w 0x4060df83691432 0x27fc3a2863f1415 0x21642eb85450bce 0x1bc40c988050c2a) (w 0x1fb43e98851017a 0x170423481bf0202 0x284c08341018b7a 0x60c5054a13885a)))) (q (q (q (w 0x4043654a1982fe 0x4064ec83770c72 0x40231cc3530855 0x1ccc32741018b76) (w 0x23f2510c6990c9f 0xad44024a23892e 0x15f418589f4944b 0x289e2fe86010466)) (q (w 0x28a60868a070529 0x130a48bc9170da5 0x1cec2f34a2b892e 0x16f44204a2d8c6e) (w 0x16ec4268545145f 0x27444564a318202 0x125c183889d0ea2 0x1d8c03288aa9467))) (q (q (w 0xa8c0a9816f01ba 0x210431d8a330672 0x200c15a84970b7a 0x1f442f482d905c6) (w 0xda42dd884d037e 0x276408085c10fd6 0x22b44ec463b9462 0x1ce432086d306d2)) (q (w 0x16ec42685d70c76 0x173c151463b8202 0x28c605c810c9157 0x28ce44e83071155) (w 0x131c2f4824513ed 0x1a543748739065a 0x110406e8a3293ef 0x27dc32086d30e8e))))) (q (q (q (q (w 0x59417185d7092e 0x18ec42486151006 0x2764282850306d2 0x213436585c10fd6) (w 0x4044f585bb0202 0x1416044809c8203 0xa4c31dc5b10bd5 0x18de31b86830e76)) (q (w 0x131a320c697064d 0x402341c44111ca 0x5a404f41018b7e 0x1dc40b4899e813f) (w 0x1d2433389d304c2 0x6240d78a1b0da6 0x9744d746cb8576 0x267c0a981690ee2))) (q (q (w 0x205436987490d2a 0x1b2c44886151436 0x1f8c43b82bb0312 0x16ec2de884d10ba) (w 0xd441b483770baa 0xaec2df81bf125e 0x199a365c5030202 0x1a544d849d98e92)) (q (w 0x26f24f5c6d30e92 0xfea4fbc2e302be 0x15f438d86e70d8a 0x57418a83d30b16) (w 0x18042fe8537076e 0x1d342f384c30982 0x1d2439987390dd2 0x175c22086d30dae)))) (q (q (q (w 0x54c4cf46c5893e 0x1cec39e86eb0986 0x185442c85450bce 0x27dc362880510a2) (w 0x127c2eb835106d2 0x502362c0f501ba 0x5ac16c811d004e 0x18041888803132e)) (q (w 0x1d2439987390e9a 0x25b422086d30dae 0x1b1422f8469107a 0xda406e80f5130a) (w 0x9e24f85d706a2 0xc6c16a80af1149 0x25b408b811902d6 0x9c2e783511156))) (q (q (w 0x173c2df85bd09ea 0x1b162a285e6804f 0x15c0c481c1004d 0x27d2013c6cb0202) (w 0x8cc2dc857d030a 0x162c16f828b07a6 0x17f444e85370426 0x1cbc2f385eb0982)) (q (w 0x1bcc39c86e90e9a 0x1b5c36d87490e66 0x106c50d86cf0da6 0x1b5e24b84690bae) (w 0x1c6e2a682e70bd1 0x472169c2d30609 0x1cbe16483058106 0x2752452c25d0659)))))) (q (q (q (q (q (w 0x16fc3f586cb06d2 0x25b601383770fda 0x1fe42eb8497139d 0x106c4b687e50c2a) (w 0xda43f687eb08d2 0x16fc1bb80270d96 0xbbe17c82ee804f 0x812013c5c1004d)) (q (w 0x164a178c2f105fa 0x1b2e2fe82fd9252 0x17524b6c5750496 0x40428189858576) (w 0x1b5c50f4027804e 0x265e1a984368203 0x1be24cfc67103a1 0xc4430049cf8e92))) (q (q (w 0x13b24fbc4a913eb 0x28ce14a8a1f8b6a 0x1a84399868b0dfa 0xa52345c7450e7e) (w 0x13b427885b50852 0x1ce434086f90bce 0x168a51ac5450326 0x164a51bc5a90782)) (q (w 0x16cc27c497592ea 0x15b42fe4a39887e 0x1d1e4e787469477 0x1d324b8c9710bf9) (w 0x23c433049cf8e66 0xc6a330c1b903e6 0x3ea478c1f503ee 0x1bf251ec007000a)))) (q (q (q (w 0x28fe2f489899312 0x1112520c1730681 0x3dc2254a43895a 0x291e07b8836948b) (w 0x1b4a524c5ad0bcd 0x238421646d393b2 0x1bcc38648e1913e 0x1c1236dc6db09fe)) (q (w 0x151427d85e9123a 0x15c152491d89be 0xf9c2c2405780aa 0x15dc2bc89369497) (w 0x164c3998722949b 0x8f40e247238e12 0x1c8e39184fa949f 0x13408d4a518a8a))) (q (q (w 0xa8c02b8a4e94a7 0x293e07a844b054a 0x24762eb856d1239 0x294252ac56d0c09) (w 0x164a528c4df0ada 0x15b427c4a579152 0xd0c18c82f094b3 0xbc44ee4a5b8682)) (q (w 0x296c13a826d040a 0x29762b6859293bb 0x1b6e2b686db0875 0x137252fc5ad09f1) (w 0x17b2530c481080a 0xd542a784310df6 0x1bf639986fc8df7 0x63c2f6898909d9))))) (q (q (q (q (w 0x14ac44245ed8aa2 0x29964a984ea94c7 0x136a4e7c9cf0e11 0x175c4b84a67891a) (w 0x1c2e393870a92e3 0x293c4c1c0f51305 0x100425784da949f 0x29ae24184dc94d3)) (q (w 0x29b6256847709ad 0x2122382c9d90e09 0x1e44ce49d98a56 0x29c62a285e894df) (w 0xa92539c4a910b9 0x3d4281c44b0a06 0x1bfe39386fe94eb 0x1c9e08d8029022d))) (q (q (w 0x184c53bc5190ba9 0x29ee11b834094f3 0xc5c18c82750409 0xa8253ec33d0686) (w 0xc5c1024a7f8382 0x2a0e1a9838c9503 0xa6a542c9ab113d 0x141a543c0290056)) (q (w 0x15b44214a898ad6 0x8e410a4a8b9092 0x8e6027850a842b 0x2a3624686d50875) (w 0xcf2319c6330005 0xbba547c2d9060e 0x29ec1504a9184da 0x70c1524a7b8632)))) (q (q (q (w 0xd0418c82ee9527 0xc444654a958686 0x2a6612082a0952f 0xe4a54dc4df09f5) (w 0xc1c14f4a9d86f6 0x24d42c94a9f835e 0x9743b6473b8e76 0x1a8434f493584be)) (q (w 0xca63a983290d3f 0x10f2550c4170141 0x26ae25489f71356 0x2a9606e8aa38bae) (w 0x2a9e3b882611121 0x2aa63b182611091 0x1c22555c9cf0c05 0xbcc10247098e66))) (q (q (w 0xda4544473385fe 0x238620d88e09513 0x2ab63af82611021 0xc442eb832913ed) (w 0x197e350865e8653 0x1a92350c5d713ed 0x26fe1ad839b137e 0x2462557c5450a96)) (q (w 0x29f248cc6a10622 0x2272548ca951522 0x8740d44a958952 0x14411f41a9805e) (w 0x6a60c381a880a3 0x160a11fc5410b0d 0xd441c045838a82 0xd9e1a783668703)))))))) (q (q (q (q (q (q (q (w 0x16120e2c1890389 0x14fc2b245858a82 0x159e29f85668acb 0x6aa2b4c53f0ad1) (w 0x61c0d641ab830e 0x69e0c381a6835b 0x189a2c3c54112ed 0x61c10a46278b76)) (q (w 0x25de2a08a4a842b 0x155a525c6131245 0x14dc2aa45578a6e 0x154e29b85528aab) (w 0x6e20dbc181036d 0xd1c1ad41b98302 0xdbe1a4836e86b7 0xd621b8c34906e1))) (q (q (w 0x14e42be4359868e 0x138629d84e08afb 0x1bea4c0c2bf1301 0x14dc55746fb88da) (w 0x293629c8a4c955f 0xa318c6310005 0x18bc00146298c52 0x18be33981f28007)) (q (w 0xb420f9c67503e5 0x1ad41cd42d18d1a 0x19d635b839a8ce7 0xe6a346c6bb0735) (w 0x1afc1cd46b58d7a 0x115e36f84568737 0x16e2270c6f709c1 0x1d2432e45b98e5a)))) (q (q (q (w 0xb4639e82d08cbb 0x16e222bc73d08ad 0x1bcc32945b98e7a 0x1aae39a86aa8ca7) (w 0x19ca317c7350c5d 0x1cdc31446738e6a 0x7ce39b81f28c53 0x198a33ac7370ce9)) (q (w 0x1cc435246638e62 0x1abe39886ae8d4b 0xa270c73109c1 0x1c6434640038e32) (w 0x1a9e37386a68d1b 0x1b92358c6e70d61 0x1b9c31846b78dce 0x1ad637386b48c63))) (q (q (w 0x199232dc6930cb5 0x1a4c32346658d26 0x1a4634986908c8f 0x5a349c82f002d) (w 0xd3c00b43a5874a 0x1aee3d08016869f 0x5a35ec82d002d 0xd4400b4345868a)) (q (w 0xe7e1cf801686a3 0x5a1d5c3ab002d 0x209400b46bf8f9e 0x1b9640c80168dbf) (w 0x5a373c801002d 0x20cc00b46f39076 0x1c6640e80168def 0x5a396c829002d))))) (q (q (q (q (w 0x208400b47318efe 0x1cde3f480168e6b 0xeba00bc761002d 0x1e941d74015802a) (w 0x2e00583ae8e7b 0x1cf2008c011075d 0x1eec34943af8f76 0x5f60be86ba8d27)) (q (w 0xd1235dc7b90d79 0x61427043458f46 0x1af63cb86be89c3 0x1b9235fc7b50dbd) (w 0x1e7c37346df8f52 0x1b9e3e386f28dcb 0x1c62379c7bf0ded 0x1edc39646f78f5a))) (q (q (w 0x1cb63ba87308e33 0x1cda398c7b10e69 0x1d6400b47358f36 0x1cde1a38aae802f) (w 0x1b9239ec1931465 0xa423a4c0f101da 0x26da3acc193128a 0x6443b0c2850506)) (q (w 0x1d623bfc2990526 0x20da3acc94b114e 0x22240058011002a 0x10441b283948f3f) (w 0x3b41a745258a4a 0x18dc34b47a181e2 0x3c407688368f47 0x1bf450f82908f4b)))) (q (q (q (w 0x17a43a2873f0c7e 0x142a3ddc1930a8a 0x15b43f947cf837e 0xd441c847e98ff2) (w 0x1e8607680f10f42 0x1cd2400c40109a5 0x142240cc0f101da 0x26ec2cc481d837e)) (q (w 0x209637f84ec9043 0xa442d688298d0e 0x20b62a281930f76 0xcf413582731501) (w 0xc641a0482f8686 0x1eec2d8882c9067 0x20b635183588f77 0x13b42758673032a))) (q (q (w 0x1764234846b07de 0x29c42f785990b5a 0x1a6c45388b30e4a 0x97c2a2832d0d2e) (w 0xf426f86609077 0x7440eb84ed061e 0x1a7c33886fd0656 0x175c2f387450e7e)) (q (w 0x22cc52484ec8cc3 0x1f043304945914e 0xb74172825f0a8a 0x221c41a81651076) (w 0x107c20e89b48cc3 0x164c119867a9077 0x1a7c392839b0656 0x26ee36886cd0bb2)))))) (q (q (q (q (q (w 0x287e2a383f31409 0x63c11782cd126d 0x754196832b083a 0x19b434c842d03ae) (w 0x1934328864f11ee 0x26ec3954a33821a 0x18c02f883b085a 0x97c4fe89ff1466)) (q (w 0x25bc14949bb8a8a 0x18b24fec94b11ee 0x6d44db462d8c7a 0x9ac102463d8366) (w 0xc1c19c49ff84e6 0x25a624889689467 0x29261f783f30735 0x180a540c5470b21))) (q (q (w 0x124c261458d8b1a 0x165c2fd84c68927 0x2ac612f832c955f 0x2ace29b85390b25) (w 0x2ad60c0817f03a1 0x2aba55bc6550e51 0x155a557c6f50e52 0x130a55cc6b50e26)) (q (w 0x12444b48abb91d2 0x38c3194abd88c2 0x43408580bb016a 0x37c0834abf8caa) (w 0x11842494ac1816a 0x2b0e22f89648927 0x23dc46388a30859 0x2b1626186eb0dd2)))) (q (q (q (w 0x18c02f8ac10c55 0x124c35c8a49157e 0x2b1e1f983ef0caa 0x296250fc467143d) (w 0xddc43f8a5989be 0x543724ac986d2 0x282565c00b0022 0x1d40504acd810e)) (q (w 0xfcc2644acf810e 0x2b4e189860095a3 0x42a56ac5df093e 0x1eca56bc05f01c6) (w 0x6160bf818509da 0x2b663a9865f0299 0x20e456dc54509d5 0x2b761a3834d1046))) (q (q (w 0x14dc29e85e91115 0x2b862eb8a7095bf 0xba2571c84d1082 0x19ec5244ae58d1e) (w 0x179c26485d9059e 0x186c1a14ae78bde 0x1514234894495d3 0xb3c3398ae495d7)) (q (w 0x179c1f783f30bb2 0x15140c785990bde 0x11a455988b315d6 0xcac1198ae695db) (w 0x1514576818f0b26 0x11a455988b315d6 0x2bb6186832a95cf 0x2ba2577c5db0bd5))))) (q (q (q (q (w 0x12e417d816f0552 0x9843b782450b12 0x2bc62e3825f1026 0x242a4ebc54513ad) (w 0x2b1c3814af3918e 0x1f0457584ed0dd6 0x20d444385ad0a8a 0x2bd40c782e895eb)) (q (w 0x17bc1678287063a 0x179c2ec8a490d22 0x15140ac8a05110e 0x1a6c57342e9906a) (w 0x19a433686f50e52 0x17c0d881d5157e 0x65433d80b50c66 0x204c33082e51376))) (q (q (w 0x17641678a4905d2 0xa1c2f785e70b5a 0x287c41a88870f82 0x15140ac8a0507de) (w 0x240456341b19126 0x28140d887450e86 0x20d444387c102b2 0x291a0d8c8930a8a)) (q (w 0x173442542cf81f2 0x171c43a81b105d3 0x11a417441b195e2 0x171c44981b105d3) (w 0x8a411685fe8363 0xd2c1a3842a8cc3 0x28160ac89f29377 0x1c442aa4a1f9202)))) (q (q (q (w 0x1b02523c5370ce6 0x111255fc3fb0ce6 0x8342aa4ac786ee 0xd6431986a895cf) (w 0x13b2354c3470046 0x3dc3734af18a76 0xb745774af581f2 0x2be602284fc95ef)) (q (w 0x8b611682271535 0x2bee03180bb0219 0x10b421983551075 0xf6c27c4afd9376) (w 0x10c57c4aff87ae 0x2c061d9835895f3 0x53a581c4df09d5 0xef42784b058242))) (q (q (w 0x19ec38a4b078772 0x17f2573c53715ce 0x1802584c53d0a72 0x13aa585c30b0bbe) (w 0xddc2834b0d877a 0x2c4620a838e961f 0x126c26383d30bf9 0x2bc629b8af09627)) (q (w 0x1caa58ac30b064d 0xd3a273c5e309ce 0xb7458a4b17806a 0x2c161158b04962b) (w 0x29e05a80a70859 0x2c00a80110d7d 0x2c6e32981069633 0x43450bca1703ad))))))) (q (q (q (q (q (q (w 0x2c7e2d68b12963b 0x41a58bc187162d 0x123422341498292 0x2b2e4078aca9643) (w 0x18d61d983b70c69 0x17fa590c3691641 0x541a84b238bbe 0xecc1db88a0964b)) (q (w 0x1ad438985529143 0x15f638e857c964f 0x26da38ec3ed0725 0x94c33c49b785ca) (w 0x7042844b29848e 0x4437b4b2b8b02 0x2cb642b80150016 0x75258ac69f1629))) (q (q (w 0x22724d0c32b1342 0x1a7c46389af063e 0x130c4de86f50dd2 0x204c17485d7093e) (w 0x15ac2a189f0935f 0x2cbe167844893e3 0x2cc61bc80f90895 0xc9a599c69f064d)) (q (w 0x2c2c49b4b3591da 0x193c34c83269617 0x2886510810c966f 0x236259cc65515f5) (w 0x62c4f749af935e 0x2c406e829b054a 0x1954338810d0216 0x130c4de86f505b2)))) (q (q (q (w 0x13aa4f7c2a905d2 0x153c1d985e71312 0xc4c18a86789677 0x179c30086310aa2) (w 0x195445988c71582 0x130c37a86eb0dd2 0x183c44985d705d2 0x212c41a88870f82)) (q (w 0x5bc54842e98b9a 0xaa444487c305d2 0x1dbc02f806310ea 0x27ba174c88f00ca) (w 0xba617488d90bae 0xba24f7c369088d 0x6c624f89af0362 0x1e7a174c39d0965))) (q (q (w 0x6c24d7c3ff080e 0x26644c741b182b2 0x2aee55d889c9333 0xa8259ec3d10985) (w 0x2bec3154b3f8636 0x26f256bcad71582 0x2d0e24f8b418bae 0x1ad24f3c9e7064d)) (q (w 0x1ae25a2c49b0922 0x130a5a3c49b0922 0x11a426149039206 0x2d2e2348ac49693) (w 0x9b613a826d0409 0x131a13ac16f0685 0x2c9244bc10d112e 0x1bca592c37306f2))))) (q (q (q (q (w 0x2d3644280150022 0xe4a5a7c8e30659 0xd9c1c84b5180d6 0x193c50743bf877e) (w 0x1ac20a8392941f 0xe4c016838a96a7 0x2d5e1b3838a96ab 0x2d66188849f12b1)) (q (w 0x2d6e26188f90859 0x1d41b084090719 0x25fe2eb897e96bb 0x13b454d81c90b25) (w 0x229c3848b5f8e4a 0x17f43a5874d0e9e 0x15b426f85d7093e 0x3e42234b618a8a))) (q (q (w 0x23a42fe444786f2 0xd9c1c648e98986 0x6c62e081b096c7 0x16125b2c7090d31) (w 0x9345764b6787c6 0x2da6116832a95db 0xdba57fcaff098d 0x1a9c3894b6b808e)) (q (w 0x1322389c55306b6 0xf3c27c4b3d967a 0x2bfe57f8b6d87a6 0x10ca24ec49d098d) (w 0x17a25b7c3570176 0x18542ea4b7185c6 0x13125bac52b16e7 0xff426d43f587ea)))) (q (q (q (w 0x15b42eb88d096ef 0x15b42eb86ca96f3 0xe025bdc5450d97 0x175c4ba4b7d87ca) (w 0x34c08e49758a8a 0x123421d4b7f80f2 0x1ccc13688329703 0x45a136ca7d05e6)) (q (w 0x13411c4a7d81ea 0x2e0e458843c8473 0x13408c4b858dd2 0x2e142614b87854a) (w 0x2e2607a8448970b 0x472136c60f04d9 0x3d42254b8b80e6 0x2de61fb8b78971b))) (q (q (w 0x2e3e08b804b0239 0x2e464de85af1709 0x2e4e31286a306b5 0x24da45ac8b50bdd) (w 0x18041ec85750bbe 0x22c4463843b0c06 0x30c06686bc972b 0x141c0138508972f)) (q (w 0x2a661218a989733 0x2e0a5cdc3071529 0x131c4e486e90b5e 0x150c1f685a69393) (w 0x2e0e02981c48b4f 0x2e624e3c9c70985 0x2f421645138a26 0x2e7e2b985fc973b)))))) (q (q (q (q (q (w 0x23ce22088f309f1 0x164256dc4df15b5 0x15b451d89299252 0x22c44b38a389743) (w 0x2e8e20885aa9473 0x13b2532ca65085d 0x10845c24ba589be 0x136a5d3c463091e)) (q (w 0xb5410a4ba98822 0x1a2216ac343067a 0xb8c3dd4b1b9636 0x2eb630b84d69757) (w 0x41a4cec0771339 0x11a44dd4baf8caa 0x144e2b585129377 0x134a5d8c15d0cd5))) (q (q (w 0xd8c21b4bb38822 0xdd428340d981b2 0x2ede1f684d4976b 0x1352046c08d1179) (w 0xd1245ec4af07fa 0x27125dcc0150016 0x17e25ddc34d068e 0xb5414d4bbd8602)) (q (w 0x23c2b1822285ab 0x158e5aa8b56811f 0x131a4cfc99f0e05 0x1ba43a8832b0b1a) (w 0x1b7445889d10d3e 0x136a2c6ca1b092e 0x18fc3814b578806 0x11241f2844a977f)))) (q (q (q (w 0x1cac34082929783 0x2f1633481d69787 0x2f1e163816b022d 0x17525e4c25d0655) (w 0x29c25e5c2c70c2e 0x208c3f38bcd85c6 0xcaa5e7c5bd0b82 0x25f437c4bd182ae)) (q (w 0x14c225497d95ba 0x16425e9c37f0a16 0x10ba275c4eb1152 0x22a61a3834b017a) (w 0x4725eac48d09a5 0x58c3354bd782da 0x2f6e1f684c097b3 0xc9a5eec40509a9))) (q (q (w 0x5b426e4bdf82ae 0x20ac0088bb897c3 0x149603c85249773 0x11725f1c2d90275) (w 0x12bc5dc4be5895a 0xddc2864be7895a 0x1cfc37e8adc97d3 0x2fb624184d297d7)) (q (w 0x20c2063c0c70689 0x97c2cb4bef8a5a 0x2fce392859497e3 0x180a5fac2e30521) (w 0x3540634bf791d6 0x35604580a0818f 0x62c2794bf9881e 0x5ac067813a97f7))))) (q (q (q (q (w 0xba61d082e88277 0xe525f3cbe70891 0xaec41a4bfd8822 0x30060df81e697ff) (w 0x3c4601c06f0235 0x301e2de8834980b 0x45a5c3c0f1170d 0x254c4dd4c0982da)) (q (w 0x254e2dd883915ba 0x20e2605c5bf102d 0x16fc40b89bb0b76 0xd2c1a489a50d8e) (w 0x20e430a8100934b 0xd242dd85d50b82 0x209c28c85bf102e 0x30364d288348203))) (q (q (w 0x10dc22c84871771 0x3d4224844b07ca 0x12ca5dccc0d1036 0x15c0634c0f88b2) (w 0x2ffc07a844b1772 0xa8a063cc0d1036 0x2f6c1ca4bb981ea 0x23dc29880830dd6)) (q (w 0x9c4dd8469038a 0x112c41c848d00ae 0x8f407a85bb0892 0x206c5ff88351772) (w 0x3d41528817181a 0x31c606881b17fe 0x26ee46386a0818f 0x2f6e1a3834b085d)))) (q (q (q (w 0x2eec56e8bef0f99 0x2c46044bbb9046 0x2f6e15d8bdb17df 0x3b41a2816d14dd) (w 0x1c044af8bdb01e2 0x31c40f85bb1776 0x17043f38c070576 0x29c25ddc5bf102e)) (q (w 0x20c417185d717d6 0x17545e586130ffe 0x20e42e087e71776 0x301c41182bb0b76) (w 0x31e41a80c7103e 0x4625ddc1bf0549 0x2e32016c02d0066 0xe84259404f809e))) (q (q (w 0xdcc2de85bf06ce 0x3d40168a450892 0x231c4fb4bdb8576 0x301e2df883497d7) (w 0xb45ed89410689 0x10ba5edc0c701ea 0x2b74380895f17de 0x292c4188be706be)) (q (w 0xd2c07a8bdb0b76 0x301c40b80c7068e 0xd244be8822818f 0x16ec52588310b7a) (w 0x31c4d2881a8e03 0x207a380c701103e 0x31c40d81010c26 0x1c04413851f0baa))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc2eb8bce818f 0x207c37f8bcb0e82 0x31c418895315ba 0x209c28f85bb1072) (w 0x301c40b85bd0e02 0x20c08d40c7906a 0x1c060a9811a8203 0x6e24a9c16d0225)) (q (w 0x2ffc063497d8cc6 0x49609280ae818f 0xc9a4d2c12305ad 0x1d41c64add85c6) (w 0x2d541e28366979f 0x5436f43c58716 0x2f6e42380110016 0x2f9e06180cd0dbd))) (q (q (w 0x286a5f7c23b0b09 0x99c4924bff86d6 0xcc21a8366924b 0xef4227839a886b) (w 0x11a42eb88b6980f 0x13f411881b6981b 0xae447a4c1189f2 0x11a42eb88e89827)) (q (w 0xc0430785f8982b 0x2dc05f8632982f 0x306e2348a009833 0x2c00880150e59) (w 0x11d45f24c1d8f1a 0xff4202801097cb 0x22140058b4c983f 0x1d863b08292969b)))) (q (q (q (w 0x2fd2610c07f0225 0x19aa5fac17f0306 0x1e540ae82610dda 0x5f403980770eae) (w 0x16c0bf818101da 0x3d43d584970096 0x1ef40b58117023a 0x185c16386150f5e)) (q (w 0xb8c4f08bf482fb 0x57c18885c10f32 0x1f43ca46ed8f3a 0x2786131825f0eae) (w 0x1f43ca83111341 0x308e02d81530302 0x73c4d08671155d 0x20c3ca817f0302))) (q (q (w 0x54c611875707ee 0x4644f0805b022e 0x181c3de80b10576 0x5f43ce86ed0f8a) (w 0xaec60446ed8162 0x1bb605886ed0f5e 0x1a024f0c5c10f31 0x16ec3e28bf51376)) (q (w 0x5f43ce80f50f56 0x5f605886ed13c2 0x41a376c41b1545 0x151427647ab966e) (w 0x6144c485e693c3 0x293a557c7b30a8a 0x17043e04a7594ea 0x308e07c893a966f))))) (q (q (q (q (w 0x10f255ac2611569 0x5bc19c49119222 0x309e032810c984b 0x13ea614c04f0235) (w 0x123451d4aab9556 0x175c24b85fc9857 0x30be23488c4985b 0x6163d985450309)) (q (w 0x1ece078806d0225 0x30c659b8bf50f31 0x249a515c1591455 0xb644b24c3382da) (w 0x30de15b8304986b 0x2b4261cc0830225 0x5f43b94ad188ce 0x5fc0c18a19052a))) (q (q (w 0x265a0becb370f32 0x20c08a49978162 0xf861f084dc9877 0x268a239c3b508e5) (w 0x30f658983cf0b5e 0x30fe1de83b50b31 0x26465d1899109b9 0x11a42a187af0822)) (q (w 0x1d144c785e908be 0x2fd44a5863f0d2e 0x1e6417185bf0f4e 0x1f142eb852b166e) (w 0x18fc6184c418b76 0x1ebc23485eb0e8a 0xb8c2eb8c410c26 0x16fc2dd87a70f8a)))) (q (q (q (w 0x1e72618cb370f32 0x1e7415a8c3116e6 0x28643cc4c319862 0x14ac6184a19966e) (w 0x2abe2eb8aae9863 0x1f12620c4690c59 0x1ef42de85bb030a 0x310e34386ff1862)) (q (w 0x310c2df817d0f4d 0x16fc50c87a682fb 0x2fd43e24c459886 0x2cdc3cc8bf58b76) (w 0x5d41a14c479886 0x2ad416c82450eae 0x14c43ca829103a2 0x1f140c287030ce2))) (q (q (w 0x60416385bb0b7a 0x30c43de817f0306 0x5f46218b370f32 0x1dca0becc470f3a) (w 0x16fc3d3817d1432 0x11a4557417d9886 0x2f2c3e287af0b7a 0x1ef462287730b76)) (q (w 0x5f42df87a71862 0x5f45fa879c82fb 0x5f659b87991886 0x5fe16180770239) (w 0x45a0c0c0ef1211 0xac419c41838566 0x1d5e4e78a3a830b 0x1df20bec17d0f81)))))) (q (q (q (q (q (w 0xd3427040c7818e 0x10d61e18434869b 0x4ea270c8a9018d 0x14dc603413b85f6) (w 0x1df615b87b28ee7 0x2a423cac15b15d9 0x14dc55c47998552 0x1e9e1da8b3a8f3b)) (q (w 0x27223d7c15f16b1 0xe9c25a47b3892e 0xed431a44b18962 0x18d623688a0896b) (w 0x1ef61c88033077d 0x1f063f080810edd 0x1f163f08071106d 0x228623084670735))) (q (q (w 0xa52454c4df1389 0x5f45c949c5833a 0x253e4a782989393 0x286621180e1087d) (w 0x2a4614a8bbf09dd 0x22fe08388bf113d 0x17f431885750cf1 0xa542d882850506)) (q (w 0x2abe0be854909d2 0x10f255ac8711631 0x5cc26e4ab981c2 0x1864208847f15db) (w 0x1b40de81e69633 0x3841b589b4966f 0x26d60be889f0876 0x27241cd84650855)))) (q (q (q (w 0x10aa59dc17d0c66 0x22cc47b846d13f2 0x17ac01189b696b3 0x22cc47b842d0856) (w 0x192406049b782fa 0x2e2a060c17d0c4a 0x31408b40d381a6 0x125c42d40c581de)) (q (w 0x2e4e15b8bba8c93 0x440058015002d 0xf8426b4bbf8ed6 0x1304472889e87c3) (w 0x120c26c4bf588d2 0x16bc5cf44d98816 0x301e453873c973f 0x16442cb820d0f39))) (q (q (w 0x23ae4758a3a9863 0x13b41dd8549126d 0x290a621c17d09de 0xd8c5e74c4586ee) (w 0x140358b62979f 0x177425085fc96c7 0x394251843c988f 0x1ace35983708947)) (q (w 0x31263a2869f0649 0x130a457c283115d 0x289a625c4c7076a 0x5f45264a2782fa) (w 0x1dfe0be877e949b 0x189231ec17d0c79 0x5f4001462582fa 0x18a60be86288007))))) (q (q (q (q (w 0x18ca41dc17d1075 0x5f4315463382fa 0x18c60be86308c57 0x19ea33cc17d0cf1) (w 0x5f433b467b82fa 0x18be0be862e8cef 0x2bf20f9c17d03e5 0x5f45854afd82fa)) (q (w 0x24de0be89369617 0x2b5a594c17d1651 0x5f43544ad782fa 0x2b9e0be8ae68d53) (w 0x1d825cac17d1729 0x5f460c476182fa 0x2f7e1888bde82fb 0x20da60cc8f10359))) (q (q (w 0x278a626c0c3019a 0xc4424f896b02be 0x534020814e989f 0x2dc0be81210083) (w 0x19cc32d86e108e6 0x131c62583d30736 0x1a5432e85390986 0x2c3a239c69d1202)) (q (w 0x20d42394c518a2a 0x2274301815f064e 0x127c30085df12d2 0x19e2629cc4f0622) (w 0x96449b4c558c62 0x3ac21e4259957e 0x23dc2708c0a98af 0x314c193869708e6)))) (q (q (q (w 0x25a430085df189e 0xc44301815f113a 0x3d45c94473893e 0x313e05e89e29817) (w 0x314e42881930fa5 0x11cc599cb330ea5 0x2aaa239c15f0622 0x190a62cc4df0ada)) (q (w 0x1a603486438c4a 0x18ac33c86571609 0x198c0db4b058c62 0x129c3014c5b8cee) (w 0x317e24b8ac498bb 0x3186247846116b5 0x1cc2631c4970c05 0x219400a800b0022))) (q (q (w 0x16e414580c098cb 0x8c27280a3008a 0x17ac2f3843b113e 0x22cc473842d0856) (w 0x30b43a5874d11ee 0x125c20d80c70bae 0x319e319839a89cb 0xd540518045079e)) (q (w 0x10ec44f84c10046 0x239c480842d0856 0x1d2c3a6875111ee 0xcfa634c4970836) (w 0x3dc2244c6b82de 0x31be0c9829498db 0x792638c54f126d 0x11ba639c1e90056))))))) (q (q (q (q (q (q (w 0x22fa237c6730dc2 0x31d60ab86e181ca 0x269a060c0a30181 0x39421e49a788d2) (w 0x147c2ea4c778952 0x222419a833118f3 0x20762a0881c98f7 0x31f635c86af06e1)) (q (w 0x31fe08d80a90239 0x320607680f10d25 0xa9402681e10389 0x22242ea8c810236) (w 0xcd4199833103fe 0x2dec53141e198f6 0x16ec2de888d156a 0x22241d683a90746))) (q (q (w 0x32062ea888896f7 0x3d442b84a916f6 0x31ec43d8335048a 0xcc419981e10e4e) (w 0xcc6531888883c3 0x231c199c5d71175 0x320e2b6897496f7 0x31ec43d8307048a)) (q (w 0x22742528a4c990b 0x84c1aa8c878bfe 0x22a427685b10506 0x229c4638a0b0532) (w 0x75c33486671296 0x1fdc4238193017a 0x1f7403285c10b7e 0x221413e827b177e)))) (q (q (q (w 0xc1c4158245190a 0xea41d681e1183a 0x31ec43d84df0746 0x78644485bb111a) (w 0x78463dc5bd10e1 0x55408541e19112 0x32260d782a0990b 0x25c2645c5bd1111)) (q (w 0x19540844c8d893e 0x27be4f784fe991f 0x2962648c54d126d 0x3d408d4c9386d2) (w 0x325e0c98298992b 0x2e0e1508b830545 0xad427a81e103fe 0x32240e841e19112))) (q (q (w 0x267e4cf84ec9913 0x222264cc2b103c1 0x222264dc88d0b76 0x32660f08c9911ea) (w 0x185c63283f71919 0xe8c1d683a9177e 0x91444488850ada 0x326c0f0827b04f2)) (q (w 0x9414c41e19932 0x1a121d4c9bf0747 0x78443d83ad8a3e 0x147c5cc88650c2e) (w 0x7860f0887b0a82 0x2222342c6330d65 0x15142c941e183c2 0x1a4e06686928d67))))) (q (q (q (q (w 0x44a5dfc4230b71 0x14c5294113819a 0x294e1598a7c80a7 0x7e428d85230501) (w 0x168253ec1e103fe 0x2e644328613082e 0xa04444853f0a82 0x7840ff81f904fe)) (q (w 0x3340618350991b 0x323264cc169022a 0xc445e84c8d94fa 0x323453e881c97a3) (w 0x323602a838094fb 0x326e107821309d9 0x327616d82e10cf5 0x80c0ff82b9167d))) (q (q (w 0x24164828324967f 0x222264fc5bb1119 0x1eba59fc1e1167e 0xae41504ca18ada) (w 0x1fc1c94ca3860e 0xa0c142863c994b 0x32a623486f0994f 0x105c446884710ca)) (q (w 0x173c2d085bb0b7e 0xaec157878d0fee 0x9fc407853f0a82 0x7fc0f081f90502) (w 0x173c18d8b828b9f 0x7fc0f08a7d0406 0x10542d045cf967e 0x173e2e78888967f)))) (q (q (q (w 0x327a321c64300cd 0x11942f34c9f88d2 0x39444f4cab8bb2 0xa042c48a62995b) (w 0x173c0ff81e103f2 0x173e44485cf0a62 0x712657c63d03a1 0x24da0eec04d03ba)) (q (w 0x17044444cb18ae2 0x47463f86929967 0x6f40ff8a7d03ba 0x7760a985cf03b6) (w 0x80c07a831b1155 0x80e44481ff03c2 0x16ec44682e30651 0x1fdc0f0880f048a))) (q (q (w 0x215c0ee88891966 0x77c44485d50406 0x32020eec5cf03b6 0x76e2e781df03b6) (w 0x21943098a511109 0x16fc44688471952 0x76c64588710b76 0x32cc3fb81dd0f1a)) (q (w 0x21ec0f0880f048a 0x22242e781af14fa 0xa042c4833083b7 0x7840ed81ff03f2) (w 0x184c239886483bb 0xa042dd888d05c6 0x22240ff81db03f2 0x77459f81e1101e)))))) (q (q (q (q (q (w 0xa0413f853f0a82 0x7fc0ed81e103f2 0x76c2e087f683b7 0x1c1454d41db9112) (w 0x2eac44641dd93a6 0x168c44285bb03bf 0x203c29f854103b6 0x1f742e087f7056a)) (q (w 0x24da0f0cc7b0572 0x17520fcc333045e 0x324c65241e183c2 0xfdc39c876b12ce) (w 0x11a446885e707da 0x16fc43888470a8a 0x22342eb878d0b7a 0x2e6443d856d0c16))) (q (q (w 0x22142a0861710ca 0x13ea0ffc1e10c2a 0xb9c16f841d03f2 0x18b44fd8967118e) (w 0x2f439c83f307de 0x137c3fb85e711a2 0x16f443885c10a8a 0x7fc2df884708d2)) (q (w 0x22342eb882b0a6a 0x2e6443d856d0c16 0x22142a0861710ca 0x26d20fcc1e10c2a) (w 0x80e21781ff86ae 0x2234198c2e308e5 0x1fdc0fc880f0b76 0x6bc65145358b82)))) (q (q (q (w 0x207443d891d0666 0x175c5388739118e 0x203c2e087f705c6 0x2194309888503f2) (w 0x7842dd888d0a6a 0x14fc3dd87dc8a7f 0xb8c0f08613110a 0x14d443285c10fee)) (q (w 0x7e440785bb111a 0x7e628f81e198f6 0x13ea29aca6303c1 0x229c3848ba50392) (w 0x259c37e8b5e8a7f 0x137c39c873f0e82 0x173e18383328a83 0x1504349c5310fb9))) (q (q (w 0x14d42a2856d0bce 0x327c0fc887b0bae 0x22340f085bf108e 0x231c2e7476b8b76) (w 0x76e0ed8a408b9f 0x64c5d28b7b0df1 0x76c18385310fba 0x7e443d85350a8a)) (q (w 0x219430b85c10fee 0x16ec44681e10ed6 0x76c293887083b7 0xc7c45d41db83c2) (w 0x1c7c3a78a710b26 0x1c1c4b3870b1166 0x7e62eb856d0a8a 0x180a3b5c0bd13f9))))) (q (q (q (q (w 0x1a4c0f0478d8622 0x1f7606881168d27 0x1fda40ec9030659 0x203c2e085bb03be) (w 0x21c429a869303b6 0x24da0edc1e10a4e 0x25fa0efc5490a8e 0x288419645358622)) (q (w 0x1fde4d68a3a8d27 0xa42407c1f914b1 0x255c192482b8326 0x76a42bc333108f) (w 0x27820edc1e10ba2 0x22220f0c4df0326 0x6bc54d41db83b6 0x21c652685fc90cb))) (q (q (w 0x17f243dc2830521 0xd62442c49b0aee 0x18bc38848898172 0x240e31e84fc911b) (w 0x26b60ca835709dd 0x2c8a4f0c4a70735 0x12d42cc4a418616 0x2b5c35c44b58a8e)) (q (w 0xf442b9859694a3 0x298e20984d487a3 0x179a528c49314a1 0xa5253ec5d9089e) (w 0x118c5244b3f9186 0x18ca5afc4c3098e 0x18aa63dc0e101ce 0xb7c2f44c8180c6)))) (q (q (q (w 0x324e49b8c8b8bb6 0x28ea64fc3ef126d 0x29242634ca38bae 0x2b760b28adc9967) (w 0x1a3634686e308e1 0x1a32371c3b50b2d 0xc2c33c4cb58772 0x297c45d4cb7861e)) (q (w 0x2d6620d8b589973 0x2ef630884851779 0x28ec65dc5ad09f5 0x1a3c1754cbd8ada) (w 0x118c49b4cbf8c5e 0x44e03b81129983 0x330e117823309f5 0x2f223eec16b0fb9))) (q (q (w 0x2fc3154cc582ce 0x17c0738108998f 0x332e3188cb69993 0x31ec319836d087d) (w 0xd54586842a999b 0x10ec1ec890a961b 0x15442f44ccf894e 0x334e1aa842a99a3)) (q (w 0x74c0eb82270371 0x11dc2418aca8373 0x335e03281d699ab 0x74a66ccc7b1141) (w 0x176c2f44cdb808e 0x337600f89c88bb7 0xa6266fc28305d5 0x25aa670c2e10332)))))))) (q (q (q (q (q (q (q (w 0xb946684ce38642 0x339e306892699cb 0x2d32674c51b0715 0x6cc49b4ceb880a) (w 0x25f433b4ced86d6 0x32f454f894899df 0x33c631988a0953f 0x812679c1c30a15)) (q (w 0xa9418b83190312 0x75a67ac1db0546 0x164267bc01b0042 0x19da67cc3cf07b2) (w 0xb8414c42498492 0x177c5694cfb831a 0xf642ee839a95a7 0x19ec67ec6030c02))) (q (q (w 0xa64109855499ff 0x180a2aac1930e7a 0xb343004d018aea 0xf3c2634d038bbe) (w 0x95c12586769a0b 0x34261de85569a0f 0x342e23684650d71 0x32ba124c2550491)) (q (w 0x74a12ac2e105b6 0x19dc12482270c86 0x21ea124c0c70c56 0xc3433b487b85be) (w 0x9240e843098612 0x2722124c0c70c7a 0x32be216842f0772 0xa6a686c5b10bcd)))) (q (q (q (w 0x12146194d0f857e 0x10fc01f8cda9a23 0xeec2cc4d1381d6 0x113c61f868c9a2b) (w 0x34541cd43d187a2 0x18f427d4c3f9492 0x34562da82850506 0xa8268bc2890e55)) (q (w 0xa0c1244d198312 0x347607886e69a37 0xc0a102c1db0409 0x76c177430383b6) (w 0xbc60ed82f085df 0x296a4f2c1db13c9 0x76c3cc4a5b83b6 0x8560ed82148f33))) (q (q (w 0x2a399c1db0e65 0x76c417400b83b6 0x27fe0ed89fe905f 0x52008c1db0021) (w 0x76c136401583b6 0x27760ed89dc84db 0xb52592c1db1649 0x76c49242d583b6)) (q (w 0x76e0ed8c1e924b 0x1cd23ccc6190f31 0x3ac0604c1f8016 0x18bc57240c1818e) (w 0x347e00a86e695cb 0x10141fe81db0016 0x20c2978bfc83b7 0x307e0088c1e9a43))))) (q (q (q (q (w 0x5435e4d23802a 0xc5c4924d258016 0x20ca693c343067a 0x349c1798733124a) (w 0x17be17185ee85e7 0xa42399c03f087d 0x4468f48338b62 0xb8433c49258016)) (q (w 0x2f43f74d1f85b6 0x20cc2f54d298f0a 0x34ae26f84ee9067 0x34b63c780bd0ff1) (w 0x13c2697c0bd0f0d 0x20c4a944f18a8a 0x17602e810a92a7 0x1cc24a1c0f11285))) (q (q (w 0x33d2698c0c3019a 0xbca699c29b033e 0x115a69ac2b102e6 0x14bc2d444578bb2) (w 0x946574d378822 0x34960088d249a73 0x319a69dc3170409 0xf3c1cd4d3d86ae)) (q (w 0x131c2498c4b18f6 0xd2424b80ff0176 0x35060df82a09a7f 0x34ea69ac6111a69) (w 0x2ec3194d3b8632 0x15d42ff40b5816a 0x23dc26f8b0c9a87 0x17743464b0d914e)))) (q (q (q (w 0x6b26a2c36b1476 0x18644ee4d478112 0x352e33083249a93 0x31526a6c5750b25) (w 0x1ae26a7c0b7017e 0xbc26a8c1b70cc6 0x349e6938a5b04ce 0x17043e14d5382d6)) (q (w 0x7e454d4d558f36 0x14226abc7f90fd2 0x280c2cb4d5992ee 0x229c695887e9ab7) (w 0x1d2c5dd83570042 0x27dc06e80e50182 0x172c43a841b1546 0x862e388930bae))) (q (q (w 0x1bac05182dd136d 0x2d245c289bd0af2 0x11a42eb841b182a 0x224a051c9d506da) (w 0x30606e85c71546 0x3c407685bb0dcd 0x862e08020936f 0x1fe2552c41b1549)) (q (w 0x1fcc1838c591496 0x2eec15187f1035e 0x12a455285bd054a 0x1fec49780210ff6) (w 0x1cbc3bc4d5d8042 0x1fcc051815302ca 0x1f3a051c7e70162 0x27541b480a30a42)))))) (q (q (q (q (q (w 0x1f9e12189768147 0x240444f8d3f0875 0x24ba69fc41b13a2 0x12a46ae87ef0146) (w 0xe32010c0210ff6 0x3ea051c40506c2 0x6ec0de8205134a 0x1d4444e83070542)) (q (w 0x3743d2889f13a2 0xa6c44d819f19ea 0x171c449843905f6 0x12a4058881306c3) (w 0x1cba4d2cd550b82 0x185c6934d5d82d6 0x84c5724d5f82e6 0x179c166823315cb))) (q (q (w 0x11a444e890b0bd6 0x1d444978d618bae 0x357c3f78d3f0e86 0x2c42548d5d0ef2) (w 0x35544d287fb0fca 0x5b418240218042 0x54c1888c5e860b 0xc144348c3908d2)) (q (w 0x171c449841b0182 0xc160728aa28183 0x224c06089a58f22 0x306010841b0b8e) (w 0x180c1ee84531969 0x1d440a8814d085e 0xc440ab865f11ee 0x1b7436a89d11546)))) (q (q (q (w 0x106c06e88e1113e 0x12e425482a5106a 0x2a0c217414d837a 0x1b543d988f707da) (w 0x3740258055113e 0xa940b284970836 0x20dc0de814d10d2 0x33c06480d70f22)) (q (w 0x317a025c0210182 0x12a060c16508d2 0x12a41b0404b8b82 0x2e6c150414d8f86) (w 0x227c4e8875111b2 0x32441b81bd0952 0xbec44d80dd029a 0x32449d8836829b))) (q (q (w 0xbec44d814d1a66 0x12e02585c11026 0x19aa0a6c46911c1 0x24ba1b0c89f11ca) (w 0x1fec06e841b1546 0x226e15283dd8096 0x402472cd570fe5 0x3045a5877902a6)) (q (w 0x239452587ef092e 0x24bc15187f1060e 0xf740d787fb0b7a 0x12c44d81bf0042) (w 0x231c3a18d608183 0x11a421686c712be 0x357c25487ef125e 0x3043f2879b0836))))) (q (q (q (q (w 0x86010804b0ff6 0x28ec2fe85130fe5 0xae415587fa8097 0x29c2010c0210183) (w 0x160428442ab919e 0x144e23b879e87bb 0x226e201840d0f3d 0x233e24c815f1709)) (q (w 0x2e1220bc41709b9 0x15b452f48e582b2 0x2a0e1d084b694bf 0x14b45a5c6130ba9) (w 0x1dc03686e698bf 0x34fe5bd87389a67 0xe741ef83670729 0x12dc2694d55877e))) (q (q (w 0x35863308d4c9aaf 0x164a647cc8f0db9 0x16c0844d638412 0x359e2348a129acb) (w 0xe3c33283691821 0x2bfc1a983ed1142 0x1c2c374842f098e 0x1b5436c88b111ee)) (q (w 0x291c65b8b948ccb 0x255453286c70336 0x26d435a8357085e 0x125c233866517fe) (w 0x137c0b2841b18c2 0x19962a58c908337 0x304623b84830029 0x310a472c49911c9)))) (q (q (q (w 0x1ef408c4c918b5a 0x29bc63f87349ad3 0xfb44b94d6b82da 0x16641e985929adb) (w 0x283e507810a9adf 0x2744385875111a5 0x129c2bb843b0db2 0x5cc69348d386d6)) (q (w 0x144e24185129a4f 0x307e23b8c11183d 0x16e4217828d09dd 0x1dca146c8f7114e) (w 0x227c14284a7199a 0x1b54363819d09ce 0xa34217895514ca 0x2f426f85d70836))) (q (q (w 0xa642748b7089cf 0x1b7436a863f1166 0x27844da4a6585c6 0xa343a586a09ae3) (w 0x137c2eb80210836 0x29942328d70851b 0x2f437880e718f6 0xd5c1aa8d210f22)) (q (w 0x106c376828d06a6 0xa362eb88350042 0x10fc253803f18f9 0x193436a8109113e) (w 0x5b40804d718836 0x1bb406e8bba9ae7 0xa3643a828d10fe 0x1d846a5c30f1a95))))))) (q (q (q (q (q (q (w 0x18fc14c8ce1033a 0x27f434b874b0da2 0xadc4d24d75885e 0x224c30e828d0836) (w 0x374080428d863a 0x106c6bbc16d1546 0x29c45f587389af3 0x35325f5c02105c6)) (q (w 0x139c6b84d4d849e 0x106c2eb86fb13fa 0x194c6b244e788ca 0xa641b486890722) (w 0xd4c53284e9087e 0x175c378841b09ce 0x1dcc4da443f85c6 0x21f41838ccd11a6))) (q (q (w 0x20c420d8bbb1156 0x35d41ab8a650c26 0x10fc06e80e101ce 0x1bc4232841b0df6) (w 0xb8c41885d70a62 0x278221fc6130042 0x106c6b8889f199a 0xc1c2bc8c5c89cf)) (q (w 0xa8c3b0839b10fa 0x3740738c7b1776 0x231c149828509ce 0x6740cc863f1162) (w 0x1a2c3a287391166 0x1bec232843f0bd2 0x20c43c785d70de2 0x184c143841b1a5a)))) (q (q (q (w 0x1ce221fc02105c6 0x175c5f544e79376 0x10fe15c8d79087e 0x46c60480c31a65) (w 0x5b44ce89b702da 0xe541ef83808df7 0x29cc63a43df8722 0x1e4c01080bd0872)) (q (w 0x10fe146843f0df6 0x10bc4aa8d170d8d 0x129c1b588f28df7 0xa3415c843e91e7) (w 0x35e41828786887f 0x10fc43b82b90836 0x14943d2428d851a 0x106c30e89a51ae6))) (q (q (w 0x10fe449828d063a 0x1e44182c41b0609 0x10fe21f82b71126 0xa32292c4050f3d) (w 0x25c2146c43f0b7a 0xc7430f443f848a 0x273444f461f851a 0x2696234849f131e)) (q (w 0x20c08c893b1a61 0x24ee01083310592 0x24ea4dac3310041 0x24ee552861f051a) (w 0x24ec14683050f09 0x8d449b493b936a 0x1ecc0a8860307a6 0xb8416d846708c2))))) (q (q (q (q (w 0x57c188865f0ea2 0x1b744e88473119e 0x20e420d80dd113e 0x15c1a849b5892e) (w 0x4643de80cd0186 0xb243e384250106 0x84310852d136a 0x24ec146886b063a)) (q (w 0x125c45f49b58c3e 0x59401080bd01ba 0x24ec43589b50f26 0x22c410149bb851a) (w 0x434326864b11ee 0x71c233819b00b6 0x22fc073841b18c2 0x59401080bd092e))) (q (q (w 0x14b424b888116b6 0xc7420d86211776 0x8405e88771072 0x21ac4da879302ca) (w 0x187c15c828d1276 0x2ebc387419b9376 0xa361708a4c8407 0x66e30f85bd0335)) (q (w 0x5e4080899d0f49 0x71c46a88691026 0x1d240b6899c8c3f 0xc1c6a0493b8c2e) (w 0x1d4451d8a9510c2 0x175c254889f13a2 0x24ec403861510ce 0x30c372493b81ba)))) (q (q (q (w 0x16f43de8952936b 0x1fdc1b485310106 0x2e4c40585d70952 0x109430b86131022) (w 0x254e0e388d50836 0x35a24ddc2f10671 0xda429880830b7a 0x175c43084a90fee)) (q (w 0x201c30a8bbb10ce 0x109430f893b12a6 0x66c0e388d50836 0x23564da81168c3f) (w 0xc5449dc573126d 0x1c6c54a85fd15a6 0x11b423288b30ea2 0x227c47086d513a2))) (q (q (w 0x254e2eb80bd0952 0x26d62368465126d 0x223c4a9c0e512a5 0x20d440987910c32) (w 0x254c40849cd8042 0x66c30b87ff0c26 0x273430b877b0042 0x254c43349cd8336)) (q (w 0x207c40387850c2a 0x8430f89cd10d2 0x236c449461f8336 0x28ca30fc19b0c3e) (w 0x254e2f5889d05b2 0x2f4459875111f6 0x9ec0a986d513a2 0x186c5c2889f11c2)))))) (q (q (q (q (q (w 0x71c20d85d7092e 0x224c23488130972 0x1e942918c72939b 0x27324f0c2b1037e) (w 0x187c0cd802101ba 0x231c3a18952939b 0x2c421686c712be 0x5ac2eb841b1872)) (q (w 0x12e430d849704f6 0x23ec3c8889308d2 0x66c409861f038e 0x54c0c24953939a) (w 0x17ac5a4830705b2 0x175c24b889d04f6 0x231c40984b90c36 0x1d0c47b86eb0d8e))) (q (q (w 0x11a405e842d12be 0x844a9841b1126 0x154a4a9c61f0336 0x54c3974553911a) (w 0x106c4708b850162 0x232a446c49708d2 0x2022465cb430286 0x11a427289cd8b7a)) (q (w 0x22740a184c29467 0x1b1c47b88c70dd6 0x19e431880bf085a 0xb7c1738a330af2) (w 0x202c07480eb1196 0x1ffc010841b1776 0x71c47d849708d2 0x22363bd888d01ba)))) (q (q (q (w 0x223405e80e511c1 0x11a44a98021092e 0x66e30f819b102a 0x1dc3b682791599) (w 0x1bcc0a9815d07da 0x3c40768b8517ea 0x1de234841b01ba 0x125c03b816b0201)) (q (w 0x1de30a82c50f1e 0x175c616858b0bcd 0x1b544e888b30ea2 0x37424f889f17ea) (w 0x28ec3c4488d88d2 0x1d443978bbb0bae 0x2e1405889d102a6 0x106c24b88e1113e))) (q (q (w 0x1a12465c469058a 0x2c46ae4a338ae6 0x30b42c589fa94cb 0x1304234841b0bae) (w 0x1b1c47b88c70dd6 0x106c5328acd885a 0x187c23489530336 0x2dc05f8b3a94cb)) (q (w 0x11447b8b59085a 0x1fdc1b584e50e96 0x175c3c4856d1476 0x232c24b8a651776) (w 0x8420d8077111a 0x31c4a9819b058a 0x2b3203bc61f08d2 0x3472272c4690836))))) (q (q (q (q (w 0x5ac16280ed133a 0x1dc3c989530336 0x40419b88aa911b 0x1dc3c9888d058a) (w 0x139203bc9530336 0x1bac51544e5892e 0x106c234842d11ee 0x351c0f5488d817a)) (q (w 0x9e40b780a109c6 0xfb41f78771137e 0x131c335805b003e 0x14c451e8159020a) (w 0x195447b86e9085e 0x1b54458846708c2 0x37444f88e10dba 0xb14143841b0872))) (q (q (w 0x224441c80bd01fa 0x185403b888d092e 0x187c01089530336 0x1c2c3a88a9e8cd7) (w 0x32b4465c6d913a2 0xb143358bbb1102 0x1dc44684971122 0x187c4a9819b0c2a)) (q (w 0xcd415040778042 0x106c15b8d768337 0x1e4440988691126 0x8444988130662) (w 0x19ae13186928c3f 0x204c30f83051125 0x23ec3e18d528c3f 0x1e4418e81c70d27)))) (q (q (q (w 0x10b447c84c0911b 0x1dc446861e91f3 0x13042b585a6911b 0x175c24b8c2d0bce) (w 0x23dc375895f0e86 0x2f421686c7118e 0x169e43484690836 0x181418382b10681)) (q (w 0x12a444f89d10ea2 0x9ec2eb817301ca 0x181613d8d370ad6 0x169a4a9c4070b55) (w 0x1dc13d88930c0a 0x169e010888d0c3e 0x1dc3e182b11a4d 0x62c60046058c3e))) (q (q (w 0x181427288688c3f 0x223405e85a7111e 0xc9a2d3c8930042 0xb2462f46059442) (w 0x28ae2418c1c911b 0x304a51ec3691701 0x41a03bc5a700ee 0x125c47045a782ae)) (q (w 0x2b3624c8c7494cb 0x357a47ac2c511e9 0x56445f4b59858a 0xdb41b58c669703) (w 0x148c30f8c42975f 0x16b42ee85730aea 0x27dc569860310fe 0x274445387511292)))))))))) (q (q (q (q (w 0xc4425488350daa 0x227c06e8d728c3f 0x223c04184a90c3e 0x184430688130c3f) (w 0x8d458549f780ee 0x1d440a8860307aa 0xed436e89d10cbe 0x106c3d988cf113e)) (q (w 0xc440af8abd092e 0x250c60c8b3687ab 0x46406680c3106e 0x11cc17083d501ba) (w 0x138c0418835050e 0x188c297802110d2 0x3542467c9f7063a 0x23cc623836d045e))) (q (q (w 0x2c3452c8949197a 0x71c20d84df0ada 0x1d4436c870b0daa 0x2782586c89f13a2) (w 0x2c3443f81bf0336 0x223c24b883501ba 0x33c20cdc0770c1e 0x23dc4aa842d06ae)) (q (w 0x25240f1874b0316 0x250c0de8307066a 0x20dc62b889501d2 0x30c26f88cb161a) (w 0x44c61c887f0162 0x106c0b5819b1776 0x21a424b8083106a 0x204c307888f13ee)))) (q (q (w 0x10ba074c077119e 0x23dc14a8caf004a 0x170c43a419b9296 0x1e4403b80e9119f) (w 0x3a415b879081d3 0x250e1aa8d3c81d3 0x32ca4f0c4e90b25 0xb84190867b18c2)) (w 0x125c43449f78836 0x35d2586c8130c22 0x250c2da85b10df6 0x6fb850a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(16,761166616981053492),(19,1121523314164293729),(22,887310291930628229),(32,10551960982613844508679),(37,7748497031952146771630088902131764),(39,118207768764551),(40,13825794191),(41,828754151395762311),(43,13356171399),(46,10330320810210796642311),(52,19948751844240868136501252),(59,1135000021944164437),(70,66498963782546636447826053),(71,8449532127048491180196),(79,7674638252319962153096),(81,1013422629388877957),(83,12544200348019135275027),(90,15089819494548301324294),(96,12416524340),(98,7932928713543084351635),(99,548888),(105,6789217058628868120709),(106,7674768869354546274440),(108,14765695109),(116,77682634256467101393526808),(128,828755250907390102),(137,6789163015433339715717),(146,120406590783635),(157,990898033041555609),(164,10330604557878713065492),(166,37782510954693660795650068),(190,15089819494550180372486),(191,7121204408760111628421),(192,127008022667411),(193,869282699281612948),(194,7121298999746992873632),(205,69288037731723697135179020372218626054),(211,1026919682631073957),(212,125355601207437),(213,1026919682362613892),(214,1026919682631049348),(216,1026920227352682521),(219,1324083581899038726),(220,89471357796387604540751878),(226,1035923583082487942),(237,1135030815786934396),(238,33249260523574189116170278),(239,2292182188181463838263381710028846),(240,107599010140683813456879657),(249,1769972931565568044),(252,13245325257006199382081),(255,255924466300163609241788862052647153520837195420868614),(257,1616809860089954324),(258,102266259734690),(266,105015844151461),(269,779213455983067284),(278,1612345298225864751),(284,127558852092039),(287,131407076245678),(292,402911936794567094396327479338964495679492),(298,3300654586221255948571070830489630961832181764),(300,152464114477142015958780054190553332850734),(310,9335137974922450845856),(314,9445602263833815416977),(326,2251602508857063349096448023543861),(341,13614260143428863828028),(359,136353871487108),(360,126035017979635242799349786),(361,9298023808193998979227),(362,633883637721715640168799756436),(372,15034212557),(375,869298644079460514),(376,106115557081250),(377,77380587377133458709299360),(382,1724940787072729136),(385,139100905914530),(386,562997787881906201),(388,1783483730917580844),(404,4612077867333123964960),(408,68725986828341),(409,1720443784716410942),(418,80273342496835),(422,218259904036963),(423,887298196832829572),(424,896305396087570564),(428,1459212463857246212),(429,1459221259950268420),(430,14295867539),(432,279803768798001342641057480721),(435,1026937276964839556),(439,1468220762757849094),(440,1468229558850871302),(448,1035945575865442438),(461,15053020595190753755202),(463,923326993851793540),(465,11363505130768278126597),(466,932334193106534532),(468,419245490346004150271289601012829079904276),(469,986377388634980484),(470,140754200355009),(471,119860593524899),(479,8560316187477793636484),(482,8744801651410431770822),(488,7464233777429623036575461338005552),(490,262472607989742584118135586838),(494,1085495069048692902),(495,8560325195776425787526),(496,1153045214430617760),(506,106389051217826614702506001),(523,9445818456959310102673),(538,125359158239381),(543,6530710414176392298576),(547,14899929223),(555,126035128804232467466305562),(567,262472305979671137239970709570),(569,53330676514869),(585,1585320401255964704),(590,1585320400517718048),(593,1540281106178916377),(600,15034212566),(602,126044094007425630628061232),(620,9445818456959444689056),(624,186922681524277),(626,4612194978517433884692),(627,209465354412097),(629,34156213174253781957345348),(632,13134644792563807584292),(641,1049465721200246934),(642,7674638263316085088398),(649,136354543149262),(658,1117016417277452494),(666,4612194981814492069920),(671,8539926918379562255679575762018345),(672,115154353777909426801123369),(681,277331515939669825596911108140),(682,60487095108641117244522027164792856596),(683,13429788191944442740780),(684,9445872508951536042172),(689,8560316187478465282246),(690,1080994217999302828),(691,1135039063399170220),(692,1135037413527748780),(702,15053047628335000698926),(705,131957436235982),(706,131957436039342),(707,131407076188334),(710,279803768539737910165746728992),(723,1261043631469543444),(732,1878068121400131634),(743,1860091657854001255),(749,1711436585125773371),(758,309521885785527021148983107625),(759,14020088505352482988085),(770,19647332235236435579535368),(783,337599989389442277070698649955146324942913),(786,1751936540138848260),(787,136897519493157),(788,1769950938648330244),(789,1787965337157812228),(790,4612100396326377136148),(791,1751958533056086060),(792,1823994134176776196),(793,1842008532686258180),(794,14021056788617746849869),(795,15385147558008749203476),(796,1531332181376016466),(797,1711436584052031539),(798,2150190453584585897409895756611588),(799,3547445),(800,1873533183275270176),(801,19948161548430509430849540),(803,3350793),(804,136353803935839),(807,3449113),(809,3514649),(810,3547417),(813,3350811),(814,3383583),(815,3547423),(816,210014908588079),(817,3252519),(818,2535581007852476998544656895000622),(821,279794096136818097629750763528),(822,3481897),(824,3547433),(825,14352044320389790793794),(826,14499618272979467206722),(827,1783483730447679532),(828,1819512527466643500),(829,1842030525603495980),(833,29319919505397767626555414),(834,30830486412040401280090116),(837,14056905428455328612372),(838,307041169819187842248950251586),(840,3350845),(841,633900260636135212663030743064),(847,3547457),(848,210015110225985),(850,3252549),(851,3318085),(852,3099395315889445421062),(853,3187015),(855,3252551),(856,3318087),(857,13577366650333441073200),(858,14942340130748496445506),(859,3318109),(860,14610298737421724516418),(861,80273342496875),(862,756685010740740136),(863,1026900988382969956),(866,14020088513050473963612),(868,1878051627853299732),(869,4612194984565821653040),(871,3579082729299831734292),(873,2810153),(875,37782695435645196773670965),(877,34155954856778657585217574),(879,954843394345042004),(880,3468379745756368805908),(881,13577312605487504138288),(882,864771401797632064),(883,1134987379439861884),(886,562997787881906198),(888,4612100396326712680473),(889,1080944183911415920),(891,963850593599782998),(893,1182076984553898246082989165493461736971468806),(894,3449189),(895,3481957),(896,828746454143139873),(898,2941225),(900,3449191),(901,3481959),(905,33853944789819434383802372),(907,2271904730338006202848682145497134),(908,1035908187637710950),(909,14020088513050473570349),(910,127556637491281),(913,34156213174254881468710950),(914,3481969),(915,828750302635278469),(917,1860053722890649650),(918,684627416702812184),(919,1121489226686472340),(920,1008886589873487968),(921,12617964804666367746055),(922,810728206269186100),(923,37783101318059662709923844),(925,1715933587817988144),(926,107605761626495690282967060),(931,3137893),(932,864775251229179968),(939,1616859344019447902),(940,15385039458423552778281),(944,51177427936563469212387987540404125700),(949,15384967400829514850329),(953,15053034108739421585474),(958,761196308224704647),(959,51177427936563469212387987541813526534),(966,210014103650369),(970,175926222905361),(972,8892344059559182352544),(974,307042076661112988414421516332),(975,136354073264332),(976,8560018917463640047748),(977,11843372695856515293204),(978,136349710737540),(979,4612235513113841639501),(981,19647332235236435579551764),(983,60479649620016),(985,3579060207452061696022),(989,4612194980714644938793),(990,8560316187477793742984),(992,136348636086288),(994,1116972981131706408),(999,127558852591785),(1006,959372835851280534),(1011,131957435982015),(1012,1080990366486618164),(1019,36876406926329292692013126),(1024,9445818456959444811983),(1031,4612194981816908169281),(1036,810732055700734004),(1038,29319919527907518755242016),(1040,1337631218984419376),(1042,1914089222039158820),(1044,1391671665264181284),(1045,11363649245956354228265),(1046,1747442840008957956),(1047,77378373745326614956474513),(1049,114859316620739711664037924),(1051,136349240836228),(1053,262468981064678267941168398340),(1059,1724914395572043824),(1067,37783101291024319976538160),(1074,1612380483202375781),(1080,7748182557097831983063236356816940),(1085,1387177408666705956),(1090,1720442134777831503),(1092,97926090784100854744162325),(1094,1121528813467279513),(1098,12618036870511105556559),(1099,29319919473846178935898120),(1100,309514329740841444447195701270),(1101,1117016417277452433),(1102,210015110283326),(1103,1540282755446382614),(1104,123314344747336099095494722),(1105,210013029818430),(1106,11806208974137992675345),(1107,3416421),(1108,13134545706772720951337),(1109,141303955832982),(1110,1540284404713701401),(1111,11363577188362718978073),(1112,3383639),(1113,3416445),(1114,37782916796576829731733536),(1115,37783433354953239219109920),(1116,37783433323428041827393568),(1117,1720442135448969278),(1118,1013430876867518624),(1119,28412966877236173258014740),(1120,1265563178176757782),(1121,1540282755446104086),(1122,1531274456680013844),(1123,3383679),(1124,3137917),(1125,12655295179367144808542),(1126,123709488226454),(1127,16980574308),(1128,37783433377478385121067088),(1129,463918595878543422),(1130,475424591576935535305710141504),(1131,228705801322558),(1132,1482876),(1133,1157562001754161216),(1134,64078713818876617916153896),(1135,1612349146651205702),(1136,3468402264857574031380),(1137,3121473),(1138,3579082729299630039062),(1139,3449175),(1140,4501501003276764282912),(1141,36876406926330942429200416),(1142,176479804309566),(1143,3121461),(1144,12886466733),(1145,4058747620859629395990),(1146,140754200043689),(1147,3416405),(1148,29319919527918515348176916),(1149,101709120864280),(1150,29319919527919614859722784),(1151,127558852731046),(1152,3514721),(1153,487301963791058876397327476192998517260292),(1154,1391648023146627120),(1155,1878030185027371028),(1156,15503909014),(1157,210015110414430),(1158,3449173),(1159,1535756613347213332),(1160,14094852763866106617878),(1161,9445602263833815408807),(1162,210015110414398),(1163,2810177),(1164,562997786539589664),(1165,4501500985682430394400),(1166,4612194981816908087334),(1167,1445688469291827220),(1168,160950945671151468505186172948),(1169,140754200436920),(1170,1135026966690889852),(1171,1153054010859290784),(1172,1724940787072729168),(1173,3023207),(1174,136901278269492),(1175,16711122996),(1176,16980574292),(1177,2072660),(1178,1080943079768596521),(1179,262470492037476332793191841836),(1180,2072628),(1181,2292187139941215088357867306467372),(1182,968383332164452484),(1183,12349259839),(1184,14429634695),(1186,15385147566807594008612),(1187,84122639433780),(1188,1720437186975481918),(1189,3416373),(1190,1153060609002676412),(1191,1535760461839237140),(1192,25692699239112873404039188),(1193,9445818463007429730480),(1194,30528992889958886600376340),(1195,3137857),(1196,4058707070319363227680),(1197,279804976653788186213557207060),(1198,4612194981816908349520),(1199,3514709),(1200,9297843613625530097688),(1201,1044936279962443912),(1202,1153060607593250925),(1203,3383655),(1204,210013231210558),(1205,210013029646387),(1206,4501514520122959978537),(1207,1531270607113969684),(1208,4612194985664729186352),(1209,4169459608299785142320),(1210,4612194985665198800944),(1211,131957435981998),(1212,122060556427411),(1213,115463779390918944658587668),(1214,1787985130246430726),(1215,37783101291024319976439840),(1216,106115020038280),(1217,118209849352345),(1218,140754200363161),(1219,9445872482560236716185),(1220,3121509),(1221,37783433282875301464145940),(1222,720660063086346385),(1223,208915598639164),(1224,53174312725013603862994049607857086524),(1225,828750302635278481),(1226,136901613223960),(1227,120960573808661),(1228,4612100385331395133472),(1229,2531625),(1230,828755250907390085),(1231,32644723813277031559643172),(1232,19647332181198188725927944),(1233,1540284404713799750),(1234,4612122915425703395350),(1235,12987070831177568526401),(1236,1585320401323089985),(1237,549486988798468118),(1238,13134536697925339521029),(1239,136355616866513),(1240,175928370536496),(1241,1121498022241894424),(1242,2535563671855448907461402672087084),(1243,1121480429989298300),(1244,3449129),(1245,58337681387912967446872224),(1246,37783433305411993916112928),(1247,262473514794756239832709087236),(1248,1535780805086429254),(1249,7674768860557446594696),(1250,11363649242107861958661),(1251,4501442454832206561312),(1252,30225949706249592599789572),(1253,1724931989905834064),(1254,136902083379264),(1255,3137895),(1256,3514711),(1257,10920927384338698674214),(1258,4612122915425703477313),(1259,1711436585461653596),(1260,1121524414547886164),(1261,13134568224770857803817),(1262,9445818439364708155552),(1263,29319919527907518889558048),(1264,111225344864158031410495525),(1265,19647332235247982129446932),(1266,633901471333153050184327495884),(1267,37783433354935644885319712),(1268,1531274456545517588),(1269,188572754255920),(1270,999915675575828564),(1271,108207052178234428816678950),(1272,9445818460800285515857),(1273,193520556802080),(1274,210014908956737),(1275,2157838287861430990707775815834360728180639118827907825684),(1276,14020088513049064480837),(1277,37783433354950489835978772),(1278,15384967400829514850324),(1279,869296994543485073),(1280,15385147558010427047996),(1281,3023201),(1282,193520556802073),(1283,2531609),(1284,89464680070542517336350758),(1285,11363577184513824161817),(1286,8117414157133011886213),(1287,19647332181193240051105800),(1288,136901949825174),(1289,27808430166941764950343700),(1290,1265558230038773780),(1291,1265537886321934344),(1292,1540278906014343187),(1293,1540284404713824326),(1294,1540340480477945941),(1295,235851754471449),(1296,1445673074249859080),(1297,3579082729299630407712),(1298,1121513967375269952),(1299,7748182559818357853107012967604268),(1300,16020111946448387969286152),(1301,8302030248547540205592),(1302,1878069772278399068),(1303,136903425556564),(1304,10330415389651463372805),(1305,279808000333445830982183731204),(1306,1020100375804530819952653279273),(1307,9445818464106941358256),(1308,15237506057473788264470),(1309,1720442135448969310),(1310,1540353681462583378),(1311,1607853794636169276),(1312,210014103412795),(1313,123709756727494),(1314,14430027923),(1315,307042983687519092713074475052),(1316,123314603042287727034376258),(1317,136905372737720),(1318,33551491928950896100589612),(1319,1035946124144607385),(1320,479164097754709432659233210419005488365593),(1321,968380033495408788),(1322,14093861973597956587582),(1323,1607847196761096240),(1324,1612350795918647366),(1325,9445602261634255175840),(1326,1657386792527913008),(1327,1612356294147891270),(1328,1153060607928934560),(1329,1013431976714305681),(1330,3579082729299831341076),(1331,1153045213624926303),(1332,9445818456958974943392),(1333,1153045213625295008),(1334,1153045214363574432),(1335,101165808427141),(1336,14020088513050473963580),(1337,138552827412575),(1338,1049456923026718873),(1339,1153058409979633848),(1340,1121528813870391480),(1341,1153027619828392096),(1342,1711436585126060123),(1343,127006345199791),(1344,13577312605488041033805),(1345,122609909481677),(1346,1724930340168572950),(1347,846777897163235461),(1348,127558851878983),(1349,1080990368634101844),(1350,1873620046371766342),(1351,9445602261633180622909),(1352,30528992813381748808515604),(1353,127005942268039),(1354,210015110225982),(1355,563000536795193404),(1356,16040525999),(1357,1612349146651205670),(1358,1044962121102721159),(1359,115465624470698664615796830),(1360,72846082459336082153635976),(1361,562997787680579606),(1362,680112269048848449),(1363,9298239956233342033961),(1364,8855391997672062066729),(1365,4058747620860099018790),(1366,8855301925678172479529),(1367,34896786059861623617969037133244302518922451664900),(1368,11806425149670160670752),(1369,202317723689008),(1370,1026940575633997924),(1371,3023129),(1372,12617996332616565071891),(1373,4612122919274463871008),(1374,436899197338763296),(1375,277330608654923736974124138512),(1376,1261054627055607827),(1377,1153060605445120093),(1378,29319919527918514005606420),(1379,15503966423),(1380,13208985767694482415717),(1381,981897982156210240),(1382,3579060210200840708116),(1383,936845490254913669),(1384,12987016787981436035104),(1385,25636356155),(1386,25636380731),(1387,119996218156275477900427289),(1388,14130629332913497522198),(1389,13134644792563942072388),(1390,96718677692073663508422681),(1391,208924121587772),(1392,1711436585461653564),(1393,114857251049340192068108348),(1394,32947139582506186584784942),(1395,307042983687456031321362907180),(1396,5111781310923520682971924176175264),(1397,126035128889805808591347748),(1398,1153045214430625985),(1399,1711436584052031547),(1400,195720251220004),(1401,227057540644958),(1402,1135025313731870844),(1403,1711436584052072507),(1404,1612345298024325127),(1405,10330559509787811454981),(1406,6896281739058667973788143892611076),(1407,108211847827261846859669536),(1408,1459212464192790532),(1409,1603340847884836932),(1410,26125523834746536901935366280785028205212256485380),(1411,1603336998922854436),(1412,25636462686),(1413,63472786966907651102848931733105393708),(1414,9482766000938252165184),(1415,130857454854359),(1416,8892375587506359509128),(1417,14094897806459651350560),(1418,1950127362490720288),(1419,108312969494662),(1420,132506252386497),(1421,1391629878721429524),(1422,14508622630536774728974344),(1423,14094897793815267631136),(1424,118207567093831),(1425,210014103388219),(1426,8043748802220791185540),(1427,2271899778577775274351287710793772),(1428,14905446628855839596585),(1429,132506722295983),(1430,981902380337037398),(1431,136354341773444),(1432,1761415),(1433,1724914395572043808),(1434,4501428928088392564768),(1436,15975263196342934249477),(1437,3791296842547965798877896812522907600360095748),(1438,1585320401323024416),(1439,846844077627690162641904517140),(1440,4612122919274463854624),(1441,563003285909766176),(1442,14942340134597927993410),(1443,14610298741271156064322),(1444,12987070831177568526368),(1445,1121528813937500344),(1446,1080983771162443888),(1447,1715907196182986784),(1448,1044949476047986823),(1449,1085495066833854599),(1450,127557309087877),(1451,9445746397715132317841),(1452,1121520015226773666),(1453,29319919527918515347783700),(1454,112713230590085),(1455,8276094665860639745236720700375072),(1456,4612194981816908390441),(1457,68916594074382001775976583),(1458,2941249),(1459,131957436063918),(1460,886461785994385625646570528800),(1461,1468220762757849127),(1462,1612345298024800335),(1463,12544240884268098854917),(1464,14020088513050138124341),(1465,1121528813937238200),(1466,136905372475576),(1467,1153045214564835488),(1468,37783101313563211183390737),(1469,1860055373164896318),(1470,1035950524204638342),(1471,828761847977156741),(1472,29319919505400513385644052),(1473,1035932380249309352),(1474,29319919527919614859411478),(1475,101165338624135),(1476,14899929241),(1477,6789122479188067098757),(1478,14430027929),(1479,828750302635262087),(1480,309514329740872988338164072470),(1481,127004935659670),(1482,562165247648998981496703378317034425663532),(1483,756688860038086696),(1484,1121527164670107745),(1485,210019539722327),(1486,12544200348022960726041),(1487,1720437186371412047),(1488,4501514520123564343376),(1489,9445818463007429894320),(1490,1603340847884836900),(1491,4612122917624860639254),(1492,1153054010859307168),(1493,4612194980714980483113),(1494,9187491980684071280800),(1495,2150190460839210870385628521054212),(1496,1585329197751713809),(1497,1153054010859307228),(1498,130857454854351),(1499,1013431976714305617),(1500,118210252177561),(1501,127005942423702),(1502,139104060448961),(1503,15385134050510213890067),(1504,14430101654),(1505,36875853429412795251048468),(1506,1873523836016951304),(1507,1121502420356219028),(1508,11806208975237504303121),(1509,1121523865665151129),(1510,114852565098909482709688373),(1511,959381083127947397),(1512,175926222913561),(1513,127558852731015),(1514,1153045214430625887),(1515,1013411081496985736),(1516,12987016787982039588881),(1517,981901280825409620),(1518,1013431976714674336),(1519,175926223011865),(1520,1153045214430625945),(1521,990879889287708733),(1522,1139534415481462938),(1523,954847243642388564),(1524,1071984270166909094),(1526,1153045214564843725),(1527,131957436039345),(1528,13577312605486631624745),(1529,15680241429891399680048),(1531,4058720597062372016160),(1532,8892253978219376681096),(1533,1062977070777794597),(1534,1085495068646211720),(1535,12618036870511105581135),(1537,828750302635278471),(1538,101165808427143),(1539,126041880375618785197236244),(1540,1013411081497002132),(1541,127008022798489),(1542,4612172460519766794272),(1543,123160269398222),(1544,123709890871443),(1545,17181909161),(1546,4612181467719021535264),(1547,1139543212715376833),(1549,15385147560759206117436),(1550,981897982155882520),(1551,8302030241950336450612),(1552,6789122479188201341073),(1553,118209849401479),(1554,7121298999747529801873),(1555,10330361346455935025169),(1556,7932928701997742473351),(1557,1720497661390233703),(1558,1720443784515035223),(1559,12544348973408069525524),(1560,61147003104704680988997221355635703874),(1561,1153054010859290777),(1562,1153060607592603709),(1563,92919471218836),(1564,6789163015433339715732),(1565,761196308224721044),(1566,945892588104166460805685567520),(1567,67798091991571342324599619614803509296),(1568,4612122914324513988628),(1569,484580867991042345405566264820243863289892),(1570,127008694296791),(1571,210014103625815),(1572,1715907196317302832),(1573,1585320401457225760),(1574,136349710721158),(1575,210469454010749894714980565017),(1576,130857387729111),(1577,8412679160296561352741),(1578,262463237744553761983627837444),(1579,1540282755446358023),(1580,4169428086951623770150),(1581,32038674249289998237229062),(1583,1121528813467402409),(1584,29319808824936074953621524),(1585,1720435537305329726),(1586,1008926177124515936),(1588,7768425352015874300990411751727170),(1589,9445602264933595480209),(1590,14899929235),(1591,11363649242107862130708),(1592,20771398479259925572409333558976823340),(1594,3468379745758583398420),(1595,188022327492633),(1596,140754200355000),(1597,15089828501747556081668),(1598,262474119257666047147430658054),(1599,828750302635253896),(1600,119988322751631005075972102),(1601,4612194981816908103728),(1602,1261021641035620360),(1603,7748189990480797316851808493584428),(1604,10921328276723546267684),(1605,1711436585125765173),(1606,1035945575865442455),(1607,1544748417559986184),(1608,484582529668026324083056306060420844994596),(1609,517249969098023311461261407400700556984364),(1610,968375085693083784),(1611,11363649245956354154516),(1612,60150036960040899428024454),(1613,1603336999258267693),(1614,15089914069593136472110),(1615,18777495616067495222851165422361100332),(1616,508963389251788848),(1617,1720443784716410974),(1618,1044949476048052369),(1619,2150190453584401461496005454520324),(1620,4612122914324849532953),(1621,1711436585126027349),(1624,18777597050402363529304283675741339692),(1626,307041169819187842248950194242),(1627,1819512527936544812),(1628,115465624150921100168577086),(1629,1612356293946564646),(1630,14094924823110016024614),(1631,37480611406061045989883948),(1632,20771337609745775615891122542405337132),(1633,1612345298024652847),(1634,11806353092076256960529),(1635,119989023840511190087385094),(1636,10330568516986596392967),(1637,262463238002884740209226858500),(1638,8296352310013454361379438493581316),(1639,14094852772111974023247),(1640,14020088513049668321325),(1641,12544240884268099321933),(1642,1013431426019229760),(1643,10920688686960572833809),(1644,17614238568164834107961725334996574212),(1645,10920792269752002215943),(1646,30225949706249592599814150),(1647,95509714830349899584135212),(1648,11363649248705133256724),(1649,14093735846417292222497),(1650,14020088513049668362285),(1651,1139543211977179296),(1652,1085494517749563588),(1653,8855450585157538005104),(1654,144296839210555928168030771995941166981159),(1655,32040297616812779986280454),(1657,127558852591751),(1658,106115221520534),(1659,1333091880732368901),(1660,1657386792527716423),(1661,11363487112520941248532),(1662,1010274528383776625181474701374),(1663,63472786966903419604180825303293476908),(1664,1720437186371239983),(1665,210013029638203),(1666,12986944728737727963168),(1667,14610330271413866733609),(1668,13429788191944442880044),(1669,119688268305299409180672066),(1670,1711436585126035507),(1671,7121289988698641997972),(1672,1153060609002840217),(1673,103374078441400680801665031),(1674,59485184138905807599756631675460984836),(1676,12752191651),(1677,3300654586220992242578763881274199464782905348),(1678,9297848146915528573052),(1679,14905446628856040955950),(1680,1085491218409136281),(1681,981897982156111924),(1682,981897982156013608),(1684,8264952076524132671509),(1685,1603338098971279396),(1686,8855247886883912065045),(1687,8412399899736201928725),(1688,1008890439170834528),(1690,1139534413736255650),(1692,56494218272293881969218881507607855110),(1693,106115691282594),(1695,1715940185089040446),(1696,127006345199785),(1697,1720442135448633391),(1698,4259611131750837436435789586578192525781688386),(1700,8892344059559383679136),(1701,14094753691269427855407),(1702,1657386792527601711),(1703,2150145887743171664255145149112326),(1706,8560316187478397616260),(1707,77379554481081215631360206),(1708,8855482117501083828390),(1709,1589832798251384880),(1712,14094969864054763257903),(1713,13577312605488510509093),(1715,309514329408786528776199782420),(1717,68008866565874070886334516),(1718,7711247990047933710384),(1719,1657386792527716400),(1721,1013411082570768534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193436a87330211 0x32d4216473381ce 0xd5c66c4943885e 0x2cde20d842f085a) (w 0x204c01080bd18e9 0x12a403b88690c22 0x341450d4beb81d2 0x2f45668bea97eb)) (q (w 0x19ca566c02101d2 0x13a434785910ae6 0x282c681820f05d6 0x612175c0bd0526) (w 0x9e4175896b060e 0x54c0b184bf0ede 0x1c943a8842f117e 0x1b644e8863f11ee))) (q (q (w 0x119c23086dd0daa 0x2f441a88e1113e 0x12a40748beb0602 0x223c2f0841b0042) (w 0x1dc56688130c1e 0x22fa0c2c0e901ca 0x26fa175c0bd02ca 0x414263801f07de)) (q (w 0x23dc374842f02b2 0x1b7436a88b10caa 0x223c44f846708c2 0xbac409860f11c2) (w 0xbae20d80bd106a 0x131c02d83690e39 0x22c4375810d1436 0x1b4436388f70caa)))) (q (q (q (w 0x61407282ea89d3 0x8407484a917d6 0x12043cf40e980ee 0x2c461b418588ea) (w 0xbae3c8886902da 0xadc1a98d210c3d 0x227c36a88f7085e 0x12a43c882eb0836)) (q (w 0x5e417942eb90d2 0x71c175881311f6 0x1e4407487c300ee 0xadc6b942eb90d2) (w 0xbac434879101ba 0x11cc17083d485d7 0x1206010883507ab 0x9ec3b78bb1111d))) (q (q (w 0x22c4374898704f2 0x120440988fb113e 0x1e440748077038e 0x53a240c2eb0952) (w 0x187e09086950cba 0x19e432b80950f2a 0xb6c55e86310c56 0x11cc18880eb05c2)) (q (w 0x20d40a981690ede 0x2c461d80bf016e 0x46a04ac02101ba 0x30e4061883700da) (w 0x2934555406d8226 0xa9443f81af09be 0x2b1423388351726 0x11cc18882e105b6))))) (q (q (q (q (w 0xadc036815318c2 0x374010841b012a 0x1b4349881280db 0x71c25482eb0902) (w 0x2522036c79101d2 0x1b446740958622 0x12a463a406d80ee 0x1b4175c0bd0227)) (q (w 0x34e414c44818042 0x195e4a588f713fa 0x204c347c7c31a69 0x32fa349c0770902) (w 0x1c76166820f841e 0xcea349c69310d1 0x9ec2af8aab9a76 0x117c44785f90562))) (q (q (w 0x5bc3b788e106c2 0xac417981530602 0x2f407284970f86 0x1b424088130d26) (w 0x1b603b802101d2 0x3a603685bb00ed 0x33f2179c2b91775 0x3942d3436198d2)) (q (w 0x164450184c68b4f 0x280e2a18bf28d27 0x2a7a487c90f0859 0x231c21e8acd81ba) (w 0x1fda5c9c8b112ce 0x2eee2d88285175e 0x3014537874911a9 0x2f40728b8091ab)))) (q (q (q (w 0x252c45385549703 0x30060b18c2697d7 0x227a60cc5b512a9 0x198c6834c37991e) (w 0x4220dcc1b903ae 0x1bfc39e4a17942e 0x30e636886cd0c7e 0x244e15089131705)) (q (w 0x18fc45385430e79 0x117c36e86d50bf2 0x30ee20d88e1087a 0x1d442178aaf0e79) (w 0x17c31f88f7114e 0x1b7436a89d100c6 0x2f420d843d186e 0x1b7431f8298955f))) (q (q (w 0x64c61d889f05b2 0xa6461a873c986f 0x31762bf850c986b 0x1e7c4d7857f0b41) (w 0x1e4223dc47b0bea 0x319e2dd85f58566 0x117c47b8cd31729 0x131c2fc86eb0dd2)) (q (w 0xfdc1038219157a 0x1dbc1838d3b02ba 0x9b4417833d111e 0x1f0c20d816b130e) (w 0x31c1808987892e 0x31a663385bb0f22 0xd0c69d82191779 0x8660bc87c3067a)))))) (q (q (q (q (q (w 0x31a43c888690602 0x16ec4678c670b76 0xfbc2ba8936977b 0x2b4c4b4860306aa) (w 0x1ba43a8842b0982 0x1b5445889d111ee 0x15d42b98c9098d3 0x2b4e56986030c02)) (q (w 0x9cc04381a7006d 0x10ac0ae83530ede 0x23dc20d8287170a 0x1dba0d3c89f0daa) (w 0x117c0a080871762 0x33445886e9034e 0x3743d2889f00f2 0xd820d3c3390546))) (q (q (w 0x5f434283970732 0x25a45694273817e 0x1b1c36688c70dfe 0x268c05b827286c3) (w 0x106c634842d18ae 0x3340d5822284e7 0x9843b78c210112 0xfbc67c89730a86)) (q (w 0x10f463e80dd0ae6 0x1d344738c571346 0x2e5437c871f15a6 0xd84139846708c2) (w 0xc1c19a8d3b040e 0x21a43e1841b034e 0x1f840c984e3050e 0x5ac18088cf00da)))) (q (q (q (w 0x2c346338791018e 0x2ef4308860f111e 0x258a0d3c9390b76 0x6ae3ba82c30106) (w 0x69a103c6eb0981 0x261a0d3c5bb110e 0x8644344273910e 0x1e442fa80c704e6)) (q (w 0x30fa10cc5bb119e 0x914470842b02fa 0x50419c88f308be 0x21c0da83070b5a) (w 0x252462385fd019a 0x1c2c3a887a5197a 0x227c36c89d11196 0x221c03687e10ada))) (q (q (w 0x2e4c363871f02d6 0x37408d417d8836 0x2ec43b7807f02fa 0x106c0b58b930dd2) (w 0x18444348791018e 0x5f6307888f0bea 0x9ce4b388c71979 0x2c340be85c70ff5)) (q (w 0xc040d385bb0432 0x1b603687e082fb 0x229c2168ac30e79 0x142a0d3c94b11ee) (w 0x2e043fd42199ab2 0x18444348b0d02fa 0x2f461d88ce8587 0x16ec0be80e50ff6))))) (q (q (q (q (w 0x221c03685c70952 0x171c2dd82c30b76 0x281c14c406d8602 0xb0e1ba8c5c82fb) (w 0x1b62dd806d1025 0x2c242708d05166d 0x231c4af89011346 0x22fc34086891162)) (q (w 0x106c0c980bd0532 0x44c0364361892e 0xd860b283608733 0xa6434486530b4d) (w 0x11cc03644c1817a 0x2562342c2d90beb 0x2ca465b86790af6 0x2cdc21783570c62))) (q (q (w 0xb6c27480e701c2 0xd840b288bf05c2 0x20d4443841b017a 0x8d430f44e9892e) (w 0x19e432c87af1362 0x3ac31880031652 0xf5417082db157a 0x125c188847302be)) (q (w 0x1172001c0b7017e 0x15fc5da4235824e 0x814258823488bb 0x11ec3cf85f90abe) (w 0x1f0c21c84b9129a 0x11ee595845d0b76 0x1b468882eb0f21 0x11ec43485bb1272)))) (q (q (q (w 0x168a175c51b0b76 0xc0c2c083dd046e 0x1f0c28d82eb0bee 0x5a406a42378b76) (w 0x1ebc12e876f00fe 0x270a175c56b0b3a 0x14413f807f02d2 0x1e7c17585090b4a)) (q (w 0xc741028235135e 0x2b3a028c45d0f86 0x25e43b783ab02d2 0xbac3d7879f04ba) (w 0x1f0c2b5859b0b3a 0x18fc3a8897a846b 0xda421d86dd13a2 0xa9c0e182350a0e))) (q (q (w 0xf5406e805111e2 0x2cac25883110006 0x221c18e841b0872 0x125c22e8193106a) (w 0x21d443484e90f22 0x8dc30685f30be2 0x1b428d85bb1272 0x2f40b28b5a80a3)) (q (w 0x333438a8554846b 0x1b34142863f0dfe 0xd5c216890f0da2 0x64c26f895506aa) (w 0x25aa11bc0bd0836 0x1b540ff427f92ae 0x255463080e708ce 0x59445f8235034e))))))) (q (q (q (q (q (q (w 0x64c036841b017a 0x291c5d241ff89be 0x243c34384610dfe 0xb6c1248285052a) (w 0x25541aa835705c2 0x17d411ac4df0326 0x1b543838af9112a 0x106c0d38c370cd2)) (q (w 0x1b40ff84df0bc2 0x16240368003092e 0x267a0ffc835110e 0xa14318863d1652) (w 0xa6467d8a0b05b6 0x150c5d287030c7e 0x178411b845f0bf2 0x344c26f895506ae))) (q (q (w 0x69c33481930daa 0x1e4211bc41b00da 0x162411b82499a22 0x8de4348835110e) (w 0x8dc124c0bd0491 0x7720ffc1ff10d2 0x293431e86311652 0xb8416d80e701c2)) (q (w 0x5941b088bf18c2 0x25541aa8357092e 0x8de26f841b0326 0x1cf42168461148d) (w 0x19a44a588f7114e 0x268c44a8045046a 0x64c4aa83550bc2 0x1b417084df0836)))) (q (q (q (w 0x2be41428624846b 0x2fac38582950e22 0x1b7436a86d90c7e 0x19a175c4df0326) (w 0x8d4239406782ce 0xd541ab85e105d6 0x137c20d819312aa 0x291a11ac06d046e)) (q (w 0x1cf416d8a4d11e6 0x18fc453829919f6 0x238436e86d508c2 0x25541aa8235113e) (w 0x64c03685e10836 0x21a4001849709be 0x221c2c4806d0c1a 0x9744904003906a))) (q (q (w 0x54c0bb83110ede 0x117c1cc879119ce 0xa64344895f085a 0xb640c9806d0836) (w 0xc0ff868510d2 0x1fec43a805110fe 0x1a1443482490b76 0x21d43fd800303fe)) (q (w 0x170c02885bb10fe 0x1462dd87e08007 0xa0c48140038006 0x33ec3bf41ff850a) (w 0x125c6718b5a846b 0x106c21686c7118e 0x1b4431f8299121e 0x13f211bc41b085a))))) (q (q (q (q (w 0x3282124c9d30e0a 0x1c842c942eb84be 0x11431f877e86c3 0x1b3c47086d1031a) (w 0x125c20d842d046e 0x69c2a183608733 0x295c5d241a78bf2 0x2c243a38af087ab)) (q (w 0x165c2b98c7c87bb 0x19b439289a31a26 0x12fc34086871162 0x64c12f895b0532) (w 0x2ffc1858c4288bb 0x1a1c4588b950dfe 0x15245dd82950d02 0x7741ea83570366))) (q (q (w 0x106c26f856d12aa 0x119c24b83dd04be 0x11ee0c9823708c2 0x12c603281611639) (w 0x243c47b87330df5 0x1284253841b085a 0x1c844538b0689d3 0x128427483d10d1a)) (q (w 0x13a603685e1094e 0x346a2aac6311a3d 0x199c3408295050a 0x19a436a8d128b3b) (w 0x17c62ba893a8b47 0x13822f9c64d1801 0x17d620d83491382 0xc9467d830f0efd)))) (q (q (q (w 0x6d41b686da8bef 0x268c36981ce8c3f 0x10e02280430076 0x29243778d0917e5) (w 0x27dc6308b5b0e22 0xc3c190862f0cf6 0x17d424b85e10836 0x196603682db05c2)) (q (w 0x25643a584bf0d91 0x97c2b6894912e6 0x15cc4508b5a8d0b 0xb8432c83210cf6) (w 0xc2c2fa84970836 0x1e72190c06d061e 0x17d65f88593076e 0x18c468f85750f5d))) (q (q (w 0x2f406380b7017e 0x1b2602f810a8cb3 0x18fc3928cfb0be9 0x17d612f86d10d9a) (w 0x1b4e25384a11286 0xc2236cc24f1a3d 0x32c2184c30d12fa 0x22541d4430d8ade)) (q (w 0x1a5c458894b13fa 0x106c630832d0d2a 0x1b6e04583ca8753 0x15841af848b0812) (w 0xb8401e83088813 0xcb41958a0903ae 0x97c34f8671007b 0xa3c12a43098326)))))) (q (q (q (q (q (w 0xb6c2f881a684ab 0x118422e82d905c2 0x64c11b845f08ce 0x69e036825f0836) (w 0x125c2c68a8912b1 0x21d428a815f0622 0x20d444384f5034e 0x12e4311888f04be)) (q (w 0x30c20d3c06d063a 0x22c439284bf17fe 0x118434086870752 0xc841cc823508ce) (w 0x11ec30f8685061e 0x125c0d3887f0ada 0x20d444385e10836 0x69e036888f04be))) (q (q (w 0x15d421d84b519fd 0x1b7439487530d2e 0x106c184832b12b2 0xb8418884a904be) (w 0x25c541423585b6 0xdec0e1805916c6 0x16603f8115189a 0x1e9404bc0cd1419)) (q (w 0x1dbc2098a6300b2 0x109416c823502b6 0x13d441a88870872 0xa6202cc16d09c6) (w 0x121402c41c3920a 0x44c18887910386 0x21a4447825f0326 0x1fec3f0806d034e)))) (q (q (q (w 0x278a089c5bb0006 0x44c46741c384fe 0x347c14c41138b76 0x2e4c07086810c62) (w 0x7740d981b5155e 0x25541ab825f0ada 0x13a40c9841b09be 0x20d418e87910596)) (q (w 0x1b412f8193110e 0x16ec44787e10ff6 0x290467642358006 0x259c4638a59188e) (w 0xd5c11a80fd0b3a 0x25540da85490a8e 0x64c26f81dd07aa 0x97c41a88870836))) (q (q (w 0x1f843fd806d034e 0x223c089887f0ada 0x1b4a11ac0030b76 0x8de03685e10836) (w 0x10ec623836b0be9 0x15b436388b1118e 0x155c17e8c4684ff 0x18bc35b871108e2)) (q (w 0x752165c30f196e 0x1c4402d862f0366 0x164c1b48557071a 0x19c447387250876) (w 0x1d4c3a6874f07da 0xee4165894912e6 0x9fc217842d06a6 0x106c17082db046e))))) (q (q (q (q (w 0x15b4036825f0bc2 0x231c6a2843a8597 0x1a042fb42fd9162 0x10b41dc82fd0d2a) (w 0x8dc30f827f085e 0x1b412f85e10836 0x21fc11a82cb0ada 0x20d444381a70226)) (q (w 0x16ec44787fb0fc2 0x27ac21e41138006 0x221c20d86590086 0x1b4147849704be) (w 0x223c3f0811308e6 0x16ec03687fb0006 0x2f402c87908087 0xc44787e1119e))) (q (q (w 0x10c434848500da 0x1662dd87fb0226 0x231c4a5896b0521 0xc4419286950d2e) (w 0x28cc30141a78952 0x22c44638c570876 0x12a418883250d2a 0x20d420d84f500b2)) (q (w 0xc44787e104be 0x44c05b80bf00da 0x2fc202cc5bb0ff6 0x9cc394848d176e) (w 0x95431e86670ce2 0x15b412f82e105b6 0x32dc4238948846b 0x12a412f861f0c62)))) (q (q (q (w 0x21fc11a81a7031a 0x21a4242816d00b2 0x2fc05b87910086 0x221c20d8113017a) (w 0x223c12f87fb106a 0x16ec3f0806d0006 0x10e22d81288007 0x231c4a5896b0525)) (q (w 0x16619286950d2e 0x3445f341138622 0x69e28d82c28253 0x2ea211ac2c90201) (w 0xd2c41d42378c26 0xa3e1068ae684ff 0x2722161c4210945 0x31c32142cb868e))) (q (q (w 0xc261a48cdc85fb 0x2ec2190c1731a91 0x57c3d9434b893e 0xea61a389be8733) (w 0x199222ec34918f9 0x14dc0ef44718a6e 0xd261a48bae83bf 0x3182186c5390619)) (q (w 0x2c24513447b8842 0x128e1a38c3e8917 0x9521e8cab307a1 0x9fc59d425599ee) (w 0xfe01f830884ff 0x128a184c0e511c9 0x123411b44a39566 0x1fd401044b582a6)))))))) (q (q (q (q (q (q (q (w 0x13a61a484fc8043 0x221c03684810005 0x1e42001c5c70b76 0xff4005406d82ae) (w 0x64414a4481880a 0x1586626811689fb 0x10d608e84350719 0x283a0e1c1c3064d)) (q (w 0xe3a2c6c06502c2 0x3944d5438f80b6 0x171e48b889e8b3b 0x19ea2faccbb1175) (w 0x70a2fbc25b049e 0x64c514461f8622 0x252c4538c348c87 0x230408346598326))) (q (q (w 0x38458d82948ccb 0x2c4c2454685850a 0x108c07086648917 0xa640ce87608ccb) (w 0x252c60346b799c2 0xcac11789d28da7 0xd8636983608df7 0x131a382c0031265)) (q (w 0x16042d447119ab6 0x1cce61e84c68b53 0x32dc19386d90655 0x64c2468b3e8db3) (w 0x1d8612d8cb68e8f 0x1ada3cec3510f9d 0x1d8419647b39a3e 0x7c2774761864e)))) (q (q (q (w 0x1d840f68d1e9077 0xa0c14946d98db2 0xda42b5850e908f 0x22c446384411222) (w 0x22ee20983948a1f 0xcb2460c0cb106d 0x232e17082990412 0x1b22472c0031261)) (q (w 0xc2c59446c981ce 0x1552478c32d064e 0x63433b4555845e 0x97c131875a9207) (w 0x183423e8926921f 0x1d644cb829888fb 0x15f633d857c922f 0xa62493cd3b0545))) (q (q (w 0x1dfa49dc1d71336 0x241441540398072 0x22c446182928eff 0x41c326864b1296) (w 0x19642f9876e920b 0x5f60be810c8be7 0x2f124a1c35313b5 0x91c195496380ca)) (q (w 0x16bc5c94973861e 0x18c63d49799476 0x25f60318a3092f7 0x15be2b7836b11bd) (w 0x1cce46388b10e65 0x11724c3c6a918dd 0x265e21d843d008a 0x180a4cdc56d188d))))) (q (q (q (q (w 0x2cc319499f862a 0xa245d249a38172 0x25e646389789357 0x20ee518819d1075) (w 0x101e1ff84070015 0x11024dfc0b90c61 0x2ae24e0c0e706da 0x5c453144238846)) (q (w 0x39c1b68a389387 0x27ae1308cd69393 0x204a16bc31705ad 0x19f218bc6070c1e) (w 0x242233ec2650c5e 0x148c28549f781ea 0x11a44314a0786ee 0x30c02786ba941b))) (q (q (w 0x5b40c187270236 0x14f429b8b71101a 0x12343014a0f81ea 0xa7e14f8449060e) (w 0x2832513c2bb1771 0x283629e86c5141e 0x203450686151105 0x21bc3fa884516e2)) (q (w 0x22cc2de85c10b7e 0x14f429b86030e96 0x289c18382bb0a72 0x1122506c5bb1116) (w 0x283607a8a0d091a 0x28342ea853114e9 0x1112506c8870576 0x13e443c4a0f86e6)))) (q (q (q (w 0x1d1434f8bde944f 0x28ce5b882e31453 0x14ec29c8377144d 0x14ee39c896706d2) (w 0x289e29e85370bce 0x1fd251cc1731759 0x2b7a523c5c105c6 0x28e44068a470a76)) (q (w 0x11144458a2708be 0x5140a4453b910e 0x52629d8854828b 0x52429dc5bb110d) (w 0x64c5ac87da8293 0x1ee42e087f507ba 0x28cc40685bd10de 0x14f429b85c10fea))) (q (q (w 0x221c3c5853b1116 0x21545068149091a 0x273c24f8b088293 0x14ee2e0888687bb) (w 0x21bc29c83dd11bd 0xddc43c83690b7a 0x14f62df884487bb 0x14f443cc0bd020d)) (q (w 0x1d4c32a844b01ba 0xf7424f81591612 0x218c29d87f5110e 0x2154506878b0292) (w 0xf7628f85068293 0x2dca29dc5451819 0x150c5b8453d856a 0x21ac30988908feb)))))) (q (q (q (q (q (w 0x1a844648ae2941b 0x329c1484a278bc2 0x4ac01b41d183a2 0xe1c1a88221043e) (w 0x111422385650706 0x2b409685f90b86 0x1f0c42d8be50892 0x135c1d084110b76)) (q (w 0x24cc001847509a6 0x157c17f85f8806f 0x12b430880368257 0x87e382885a825b) (w 0x4b609682ff8b76 0x31ba1c1c5bb0d1d 0x16ec42d43879052 0x1596032810888eb))) (q (q (w 0x27a22fcc4af141d 0x23dc32c8c6f08be 0x554086864d1296 0x170c49c8875017a) (w 0x24cc30880650b76 0x137232cc5bb0ede 0x4b444d817b0c22 0x1f8424285bb0cb2)) (q (w 0x16ec3c885bb0706 0x19662578b768707 0x74a347c0651909 0x2e345964829994e) (w 0xd442e28bdb0006 0xf841d780150016 0x18446028a61090a 0xe0c1598179025a)))) (q (q (q (w 0x2cb40018bda825b 0xf862578b568707 0x10ca01bc4ad006d 0x195405d810d003e) (w 0x184637588f70dea 0x24ce07c80f7069d 0x6e085801b020d 0x28e620a82770141)) (q (w 0x41c086803b15f9 0x14fc3a64a4796de 0x328c2b686cb0e96 0x1d7229fc54509be) (w 0xacc1904a5780fe 0x9341278abe94c3 0x298e07b80ae849b 0x2f7a541c3510889))) (q (q (w 0x1c542ab4a898d2e 0xfcc54045578cf6 0x1c562dd884c8cf7 0x17043f5847305c6) (w 0x25b416f8cc09503 0x2b8c2f3871b0cf6 0x1d3c3e888b30e4a 0x30b41e687cf0e96)) (q (w 0x2a642c289770a8a 0x16f45cc88410ad6 0x127c2dd884d0bae 0x211440b80f5107a) (w 0x147c2e087eb0576 0x5ac2824aaf8b12 0x200c1228aa9124e 0xc1c5d583eb12ea))))) (q (q (q (q (w 0x21042b5858516ce 0xaec2de8b990546 0x162428f85c10fd6 0x1ea455782f30fa2) (w 0xfac0e082a487d7 0x70638a82bb155e 0x289c3e88c0b1079 0x200c42082e31756)) (q (w 0x16ec5e5884d0b7a 0x17043f581c1107e 0xcc440141c18a3e 0x1fac28f853d07d7) (w 0x20fc2dd884d0b82 0xaec0e0884914f2 0x141630a89dc8383 0x1d8c0ad825d0651))) (q (q (w 0x267408e87d100e6 0x3b436f80f5107a 0x213417180f10252 0x17043f582bb0b76) (w 0x5b4239883e8253 0x16ec42682e30252 0x1412094c5c10fd6 0x200c282c2bb02d6)) (q (w 0x1412094c7a90252 0x1fac38a83eb0f52 0x5b402943eb8b82 0xa8c152823d038a) (w 0x20fa3d4c2bb111a 0x70409487a907d6 0x71c54088dc8253 0x5b441f43eb8106)))) (q (q (q (w 0xaec041811b07d6 0x123425489ec87d7 0x23761718324911b 0x1f44493c53f145d) (w 0x223409488431092 0x70638a81c107d6 0xaec401816b14dd 0x70407680f10dbe)) (q (w 0x223612f885687d7 0x213417185bd144d 0x3d441e83eb0b76 0x1fac09488490382) (w 0xbc419e41298b82 0x2a407d41c182e6 0x267615a82a092eb 0x28ca4f6c1611149))) (q (q (w 0x13ca513c5d70a8a 0xa4c0c585b10fea 0x142a0c5c2e30532 0x1fd63d683770312) (w 0x3462540c477075d 0x8040fd82bb0636 0x2a023e1c7750f86 0x120c5ee4a818906)) (q (w 0xf5e1eb8936955f 0x6aa559c0b7198d 0x2dd255cc7c30a62 0x14fc3e34ac3858e) (w 0x16ec35e87bf0d7e 0x12a455c8ac30b7a 0x1f0c15989830f5a 0x1dd4009800f0012))))))) (q (q (q (q (q (q (w 0x3c0098009106e 0x260e5bd86948eeb 0x1dd43db851f0431 0x13e255cc1fb0312) (w 0x20da569c4fb16d6 0x2b7e00780090026 0x2b7a412c5ad1049 0x151435f4ae78b76)) (q (w 0x2400987c70b7a 0x2c72578cadf001e 0x1b7a57cc16504be 0x5646068afd8b7e) (w 0x16ec3e38af1093e 0x2b7c00780090026 0x2c1e2e0879a95e3 0x162456f8af11571))) (q (q (w 0x2b7e30b88f49573 0x78437c85cf1a31 0x16ec3e38adf0d7a 0xad42ea851f0e32) (w 0x4c55c87b10c2e 0x1afc583800f0012 0x16f400780090026 0x6242c482189573)) (q (w 0x164a0c4c51f03f6 0x15142b685d70556 0x231c1838b2283f7 0x1ce415c8d1918b6) (w 0x29c4113825b008e 0x175c48e81fb11be 0x1c643dc81f90ada 0x2eac3cb82e30312)))) (q (q (q (w 0x240098ab90dca 0x1f1c2e08735001e 0x62600780090026 0x16ec0c485bd0f69) (w 0x98c0b0832c8313 0x1e5e0b08c268557 0x4c0048189106d 0x2e3460e4189801e)) (q (w 0xe941a883ab02ae 0x2a0a3dac189073e 0xe941d584b90966 0x15ac1ee44b38312) (w 0x97c4bf89590e32 0x1e723dcc18906a2 0x2f3439a479d8a42 0x22cc2de85c10d7e))) (q (q (w 0x1e7438c80950e96 0x1b9c2eb87b90d7a 0xc44222848d0b76 0x20dc3da818906a2) (w 0x141c12085848f3b 0x17c64045078a16 0x74c14282831a0e 0x1ed60c98c6f13a6)) (q (w 0xe94283851f106d 0x1ee62c4818906a2 0x2b4a4bfc5c1106d 0x2192541c6b90d5e) (w 0x1d3415a82a10e12 0x123437386bf1946 0xd4422285bb0b7a 0x15b4183879d1596))))) (q (q (q (q (w 0xe7c1d287b90e32 0x1ee641b81890756 0x231c4a4851f0e31 0x1af2432c5d7146a) (w 0x1b7c35f886516b2 0x12342ea85bd0e6a 0x185c2e085bf0dce 0x12cc632812d088a)) (q (w 0x1e745658351056a 0x6241cf83ab074a 0x8541a144b38f72 0x12cc41b4215867a) (w 0x231c5cd833c8f3b 0x7843dd86f905b2 0x147c29387190d7e 0x2cb40bc8bcb0c2e))) (q (q (w 0xeac1cf83a50f3a 0x16f455a47b98312 0x1ee4432c6e51756 0x6241cf83a50756) (w 0x1ee416388648f73 0xe7c1d283ab0f3e 0x16f441b47b98312 0x1374209801690cb)) (q (w 0x10b4334845f13d6 0x106c05e86d31872 0x1e7c30b85bf0dbe 0x64c5d58acb02e6) (w 0x1cb443286bf0a8a 0xe943ce8b2d0f72 0x1ee60c483ab073e 0x1ee437385c50705)))) (q (q (q (w 0xeac1cf83a50f3a 0x209436647b98312 0x1662366c42d13f6 0x1fc00b83f704c2) (w 0x3074163816b023a 0x1c8436680b1017a 0x64c5d58aeb1596 0x16f423486bf0a8a)) (q (w 0x1b7c1c1841b0dce 0x1ee4632879d165a 0x6241d5839f074a 0x34342d683868d9b) (w 0x15140c9868b0d8a 0x20dc2df86cc8b5b 0x1ee62df88368d9b 0xe2c1c880810831))) (q (q (w 0xaac0b08a208833 0x5c37280bd05c6 0x20c0408adf0e5a 0x14c41c8841900b6) (w 0x1b7c1c186e70f3e 0x162436686bd0f72 0xeac3ce8351069e 0x5e0c4839f074a)) (q (w 0x5c1c1c97f0e69 0x10660ad8918802f 0x1b3607680f10ded 0x1e7626f8cc316d1) (w 0xdd628f83750ac5 0x252c459863b1055 0x20960b388a48c77 0x20ae4a588b31065)))))) (q (q (q (q (q (w 0x20ce12e815b0659 0x229605981930d09 0xbc24bfc46b0991 0x97c46e4a2184d6) (w 0xa442d88a7091bb 0x1c0c37f863f0e82 0x2a55ac545174a 0x2a4255cc48708f2)) (q (w 0x2b409b4acb89be 0x1741324aeb8152 0x7cc318867f01ce 0xcb419382290cf2) (w 0x4e4169814080bb 0xb4e1598c288273 0x112233cc1931595 0x184c2694acb895a))) (q (q (w 0x82414c4af18802 0x16ec467420b8416 0x2c1e0ad8bc8919f 0x2a584c4971681) (w 0xdd2586cb2506e6 0xf74283839d07c6 0x7ec5478c8287bb 0xc1c69f85e883f7)) (q (w 0x9141a1834105b2 0x7ee2eb854503f6 0x348a1a1c53f0fe5 0x232201c40d0806) (w 0x452046c3a10906 0xc444cc4a8f819a 0x2c6e30b81fa9333 0xaec03c80051ad5)))) (q (q (q (w 0x2cb634f8b06964b 0x1cd259bc4831a45 0x5b460480c3180a 0x2c9440c80fd132a) (w 0x20662b989b48e6b 0x1ea24cac25d0831 0x30c60447a994f2 0x2d1c2ee8a3a964b)) (q (w 0x2cee35686af0cea 0x2a0e5688aff1505 0x2c8c2c981b303bd 0x259c46387251536) (w 0x1a5434d84a50956 0x55c188832b12b2 0x102c69141df84be 0x2ec58e44018802))) (q (q (w 0x12b42014195832a 0x2cda201c4d709ba 0x5c4201847707c2 0x135a201c75d07c3) (w 0x136653484d9183e 0x135c26e84ad0801 0x10042568b368803 0x10060b98a6909b2)) (q (w 0xddc28f85f90a0d 0xda446f44d98b12 0x1c242de84450fe2 0x1fa449683330e9a) (w 0x244a3f4c7f30b12 0x1fc448e853105b2 0x26742ea85bd035e 0x1fcc3f48307056a))))) (q (q (q (q (w 0x123426c892d0c2e 0x1fc23f4c92d0a7e 0x1f243f987e90b7a 0x267630b84008fd3) (w 0x1fe459bc17303f5 0x185c3f985d1133a 0x174649685bd0fe2 0xb143f484010ff1)) (q (w 0x100630b85d10baa 0x17463cd82b50641 0x862df80210fd5 0x24b43fc84a90a7d) (w 0x10043f680210f92 0x17443f985bd0fe2 0x1b1402587f08043 0x1bac37488b3118e))) (q (q (w 0x127c48483428097 0x1fc456187f9125a 0x2de43ae43438b7a 0x8d43f5817508d2) (w 0xd0c3f987c90b7e 0x1fc42a280f51212 0x2b0c3fc892d0b7a 0x1bc06180168687)) (q (w 0x100608d8727022e 0x12e49685d70095 0x17461fb815d0989 0x4740588a65128d) (w 0x37402585d114ae 0x1fb424b816b0802 0x12e56187f90686 0x12c23485bf0fd5)))) (q (q (q (w 0x106c5ad404b925a 0xbc419f434388d2 0x100615a87fa867f 0x1fc22e8c61514ed) (w 0x16fc2de87eb0a76 0x24b4025877902b2 0x12e200849f0ff6 0x1fec0258b750ff1)) (q (w 0x2cec569404b8802 0x14ee4b388c70803 0xeb2184c41b0611 0x1fbc010879b8c2e) (w 0x20ba010c7fb0096 0x24da025ca5b1442 0x231c65c47e9912a 0x1e32417c56d12ce))) (q (q (w 0xda427c478d893e 0x142a4a3c5b3088a 0x16141bb85150482 0x124c54145838b06) (w 0x288613e8c6a933b 0xa921bfc37f0895 0x11a41844a5781ee 0x24ae49585908613)) (q (w 0x27d253bc1f911bd 0x16fc3fd49f5918e 0x12b42578d229507 0x161612185849677) (w 0x5b400380cd0119 0x2544e78a58811b 0xdbc35586c0939f 0x11c1e7826307f2))))))))) (q (q (q (q (q (q (q (q (w 0x13ec53b8ba10d96 0x175c26f856d03f2 0xb243c9436f8a8a 0xef435a46ab8fc6) (w 0x17a42f584a7196e 0x1d14623890b0bfe 0x175c340863f118e 0x1cce24b873294ef)) (q (w 0x2cfe06f80e31995 0x2d0606f80e30c55 0x10bc21683b90595 0x16dc2d98a90968f) (w 0xdec6794a91885e 0x16162c2850896af 0x1efa379c0170de5 0x12a44ac41898312))) (q (q (w 0x32406b86f28f7f 0x1f4400187d296b3 0x2ab649a8aac96c7 0x2d9e425800310b5) (w 0x115e20e846508ad 0xd3c379851b0721 0xb34572434f86a2 0xc9410685e895cb)) (q (w 0x8cc485420d85ca 0x253c21745e9913a 0x6ae0d587c2929f 0x25a366c0f50d99) (w 0x14dc2ab409782d2 0xb4e07882d28aaf 0x15f2572c53715c9 0x15dc479457d8a72)))) (q (q (q (w 0xdd61ce837491e7 0x1632258c25d0961 0x2cc342458d84ba 0x7c60f8824c8d0b) (w 0x9620cac0630329 0x2a1454a41f183e2 0x2f43fe424d8952 0xac46a042598f26)) (q (w 0x49c16b4a859a76 0xd4c1c7412785e2 0xe3e00586f285af 0x21825b4c3511719) (w 0x2f7a5b5c85f1152 0x105a5b7c6a112ae 0x34ec15044178c26 0xaec3d44b738552))) (q (q (w 0x277615a89dc8f53 0x1efa5bbc3111669 0x59403347bf8622 0x2de6241892480cf) (w 0x11140b9838509b5 0x7121c2c2b50baa 0x110c02b82a50a06 0x19b44148a0a8a07)) (q (w 0x40c32686511296 0x24942028a6a9053 0x1f8a535c4ad095e 0x151c35a4b818572) (w 0x1a5437c86d91606 0x273c41784ab094a 0x13345aa46f98622 0x55c37c8369088a))))) (q (q (q (q (w 0x222c61180f70966 0x16f443b892f1072 0x17545068adf102a 0x1e4a37cc4b90a62) (w 0xe5237cc6f901ea 0x1346041872f09a2 0x20bc131869517a1 0xe4420983690ee2)) (q (w 0x12cc188807b072a 0x13443c98c2301ee 0x175450686f906a6 0x205429884b91702) (w 0x3a2259c7e315be 0x3a62df884d1116 0x1f8c25984d190ba 0xcc07a83de8967))) (q (q (w 0x2a43de80550dce 0x16fc2de8793021e 0x12cc27a87e30a62 0x2a6c5b28bd0821f) (w 0x28340d782450ada 0x17540f381eb11b6 0x36c01480311702 0x12cc054810f01fa)) (q (w 0x21dc2df88d90972 0xa63f185310b7a 0x6fc6a086130b09 0x13442fc8c130572) (w 0x1f8c01488810a62 0x2832018c9090053 0x17540d7830718b2 0x220415c82a50546)))) (q (q (q (w 0x12e4224848d0062 0x1f8c29885bd10ee 0x35541c040298052 0x217407487e28063) (w 0x20bc34a40298052 0x36e5be84348153 0x10d422183e51919 0x1fc26d84dd0236)) (q (w 0x31e42de81770826 0x136c06d84dc81d3 0xc1c6b68c790b7a 0x3d40d78a730542) (w 0x1b9c5bf87fd03ba 0x16f443b8c7f0236 0x31e444088910ada 0xa452580e9154e))) (q (q (w 0x43e2468b8881b7 0xc443df895910ba 0x36c0a98179102a 0x31e444088910ada) (w 0xa452580e9154e 0x2174246844681b7 0x205418887bf12b2 0xe062b6815302f2)) (q (w 0x141c08d1d0235 0x31e444080db001a 0x292c0748aa71122 0x26dc592400d8052) (w 0x3403c806f0dce 0x1c9c373400d8576 0x1dc42e38b0681b7 0xaec60280da81d3)))))) (q (q (q (q (q (w 0x47403980e881b7 0x21745398311019a 0x236c15d80f5136e 0x37401484b9001a) (w 0xda465240e982da 0x1e454743818ee2 0x12ce15d82a4886b 0xcac0a98b2501b5)) (q (w 0x19b434d82bb04be 0xa425981af1412 0x283446d85bd10ee 0x236c18884b9001a) (w 0x24bc074800d0972 0x36e2df884c801b 0xf0c2b1400d801a 0x97c5e840e98716))) (q (q (w 0x340ab87928787 0x13461dd85568967 0x116407483e516f1 0x16f42088417046e) (w 0x5c4448852b0b7e 0x31bc4d681fe81d3 0x199c4a588a712ce 0x220426f81d70cd2)) (q (w 0x20e4445836906ee 0x29145aa86e683ff 0xc4449082e103fe 0x9643fe84111662) (w 0x21dc2df884d0b82 0x1940ab86270b7a 0x1dc412e800d0f26 0x14f440a802901d2)))) (q (q (q (w 0x134a074c8910a56 0x117c4a588b10e8e 0x169c509864d0c96 0x3a442e841b01ca) (w 0x1ff412c887702ae 0x17042de884d102a 0x16fc29584110a7a 0xa425c8891141a)) (q (w 0x2542074c00d0f26 0xf4421d41ff9832 0x23dc4588729085a 0x75c33486670ce2) (w 0xe541c5805b06d2 0x64c20d81ff06a6 0x1a5c36c43e584be 0x77220bc0e91116))) (q (q (w 0x33843d98ca70ae2 0xa1431884171296 0x106c0ff83571116 0x104c1f2851f1102) (w 0x20e425c84b10ee2 0x97c2598b1d00be 0x343c9819301d2 0x252c20b43e58052)) (q (w 0xf9445286311416 0x97c2598b1d00be 0x1e4c0ff83571072 0x3a40c9841b001a) (w 0x231c52a43e58052 0x1ed4183866714e6 0x16c416c8ca71226 0x1b4c63782990a92))))) (q (q (q (q (w 0x71c41c888b1296 0x227a20bc8810326 0x394209817b14ce 0x19a436a89eb0ee2) (w 0x236c15a8c79082e 0x7fc1ab83e5102a 0x343c984b90836 0xa40c980e910ba)) (q (w 0x16f443b417b81b6 0x15b40ef417b82f6 0x5ee0bd892e87cb 0x112c67a81f50a05) (w 0xc440548bd0882f 0x97c006879306d2 0xe2a054c0e90052 0x290c0ed892506be))) (q (q (w 0x2a629385f90152 0x15b405481df10ed 0x3a400687931072 0x3a2054c17b0052) (w 0x152441441db89b2 0x1dc4553806507aa 0x29ac00c8b5d02a6 0x249406e8af50886)) (q (w 0x12b4257884d082e 0x16fc31385d510ee 0x236c15a85bd070a 0x23643fe80a9102a) (w 0x71c25c88391116 0xa42c4800d0f26 0x5ec0ed88810ada 0x11fc06c40a981d2)))) (q (q (q (w 0x236412c80da81d3 0x28c2006c0a9001a 0x2a60318357142a 0x192c32a86f50e65) (w 0x1b7437a8bf481b7 0x31bc3fe417b892e 0x224c5a380691422 0x16c4183842f003e)) (q (w 0x27443a88b1318c6 0xf4c1f886c71436 0x20e42638733079e 0x5ec31f84970836) (w 0x1ff463787e283b7 0xfc4498a1105e6 0x17f418385b1085e 0xf3c1ec888117ee))) (q (q (w 0x22c44638a1b112a 0x76c37586e911ee 0x125c20d817b0c7e 0x5ee0068892807f) (w 0x1b2457d80e10595 0x23dc327842f10f2 0x76e20d86970d32 0x1b5457d83491435)) (q (w 0x36c57d41df8c9a 0x33ec5a382db126e 0x77c4a588f70cae 0x119c07381db12e6) (w 0x2d6c23d88bf0cca 0x76e24b841b02ca 0x254436385b113e9 0xfc08641df885e))))))) (q (q (q (q (q (q (w 0x39c06e866501b6 0x5ec4358497117e 0x31ec59c86dc807f 0x119c01f839b132e) (w 0x5945ad847b117e 0x125c20d88391116 0x2872165c17b10d6 0xd4c3a6838b11ce)) (q (w 0x15ac18881df0c06 0x2e6449786270b36 0xb2c3c982bb0baa 0x220424b88930836) (w 0x286a0efc17b10d6 0x1a7c4738cc50702 0xc4430187530e9a 0x17545cc859b0ad6))) (q (q (w 0x21ac24b88930576 0x2f4370438182f6 0x12ce4978892870b 0x1b840bd815910d5) (w 0x21ac24b84b3017a 0x30c5e3450382f6 0xad4393453d8dce 0xad460245579126)) (q (w 0x155c29e45719126 0x1dc229ec5711126 0x1ba41a580cd1716 0x3b468e889f1162) (w 0x224c15a853d01ba 0x5ec4358891092e 0x2054281879302d6 0x140c3e385048a07)))) (q (q (q (w 0x277229ec8151126 0x230a2abc6150f8e 0x252c4588c6f0932 0x394083864d0c96) (w 0x1e4c2de8877017a 0x140c29e855702a6 0x21ac44987e3102a 0x140e449892f02f6)) (q (w 0x119c054803f19b1 0x22fc0ef8b5b03b6 0x222c3c9825902ca 0x5ec435841b1072) (w 0x1f8c28184b3050e 0x2e1a01fc8930a56 0x71402b804d0f7a 0xaec45582a5047a))) (q (q (w 0x2cb455f404d8b7a 0x227c1cc84670dba 0x2af402680dd170a 0x220418888d302be) (w 0xfc15d89230702 0x106c21288391116 0x140c2c4817b10d6 0x125c449852b0fc6)) (q (w 0xbf201fc17b10d6 0x75c02bc255104a 0x229c34f86710b46 0x2f405f80b70e06) (w 0x64c20d81ff1a56 0x2f405b80568153 0x1914033847a80af 0x76e31986290946))))) (q (q (q (q (w 0x191c68f806712b5 0x10b423088a10d6a 0xa1414a868912be 0x22540d9805703b6) (w 0x1b5439089d303ae 0x64c20d86970cd2 0x97c054835706aa 0x118418681dc80af)) (q (w 0x31bc2168283194e 0x2e942a488f71296 0x742033c193114e 0x24044d441d184aa) (w 0x2dc21481d10cde 0x229c5d2854900ce 0x64c20d80571296 0x97c054835706aa))) (q (q (w 0x6d41b6824880af 0x220402bc4df00ae 0x20e444588770a3e 0x97c0bd886b1126) (w 0x1f8c281803f1122 0x19e44984b30a4e 0x21da054c5bd1125 0x20e444580a900ae)) (q (w 0x1f8c448825f10d6 0xfc28185c10ffa 0xb2a02bc89302f6 0x224c2e0879304b2) (w 0x261402b87e30a06 0xc7431080671126 0x1dc0bd803f0a06 0x3cc60140579116)))) (q (q (q (w 0x41c4bd810c80cf 0xe6c524897e80ef 0x2a65af8495091e 0x4720bdca830fd5) (w 0xf242b441d181a2 0x125c2f441db8442 0xc2c62485da83bf 0x5d44c9422185ba)) (q (w 0x926339882c82eb 0x1bca12ac37b16a1 0x46c5378c7f00aa 0x5ee234817a8597) (w 0x1de42df83050fd5 0x24b401087e50e6a 0x10ec1b4850685fb 0xe0620d859c86f7))) (q (q (w 0x1de42c680dd1199 0xc4417e87ed0e6a 0x27921ccc0210fca 0x14b422285bd07ce) (w 0xe643e443c98c26 0x11dc3ae8d230792 0x134c49685e107c2 0xbf43f686131676)) (q (w 0xf2615c8c5e8733 0xbf43f68b070805 0xc4447680210fca 0x1f9449685d7091a) (w 0xf243e48bed0042 0xe6620886130732 0x350c44e84ab1369 0x12341d8836e87c3)))))) (q (q (q (q (q (w 0xda452184451a46 0x17e42de87f1101e 0x24b425c80210fca 0xe643fc84d90fe6) (w 0x271a17ec2fd0fda 0xe660af836f893e 0xbf43f7817b1259 0xe66188839882f7)) (q (w 0xbf43f783e78bae 0x24b40bd80210fca 0x5ee2a78a4c8043 0xbf61bc807f1931) (w 0x1d4a201c6550d1d 0x10ee5858937162a 0xb941298b4f19c9 0x1a74480873288f7))) (q (q (w 0x106c215448f8d2a 0x11a41cc442b88d2 0x8601087fa8733 0x281224ac0e50881) (w 0x6c1a444a388d2 0x56445680e50846 0x11a44f9401b8932 0x140e231871689b3)) (q (w 0xebe1f483af1619 0x27e2177c2ef0041 0x8c12443e98772 0x422e8a188047) (w 0x24dc6a18b268003 0xf6e44e85ff07b6 0x27ec47b858b040d 0x1bca103c469085a)))) (q (q (q (w 0x297c51d437f86fe 0xbee17d802088bb 0x60c39380c30de5 0xb1c0b58c051586) (w 0x3b453786f28a0f 0x5ac6028ac30a0e 0x15c42642c7858e 0x1704010450790ba)) (q (w 0x64c05e8a168a7b 0x276412280e500ca 0x296c2df876d10e6 0xad402585bd0baa) (w 0xb1c3c781890a7a 0x155e56f87df0c2e 0x33aa2b8c4771699 0x196426b84dd095a))) (q (q (w 0x161424185708b0b 0x185c2ab88590cb2 0xc1c0ac836e8aaf 0x29ec2eb84691706) (w 0x16ec2df88911092 0x21f21b7c4f5056a 0x1e3c47a836f075a 0x128c424436f90ce)) (q (w 0xeb634489010b7e 0x2122251c4690859 0xeb444845718b7e 0x155c433836f0c16) (w 0x28121d6c2c70f1e 0x128c47b85858dd6 0x16f44398c6f0b6e 0xeb42b88469017a))))) (q (q (q (q (w 0x2244433878f0fbe 0xb1c2ab836f0c16 0x293443e43ad8a7a 0x10cc13783e9150a) (w 0x23dc4598339182a 0xb6416f8307083a 0x2b145ad82130dd6 0x6246068b49137a)) (q (w 0x11a405e85d71062 0x56416285bf1092 0xeb43058891093e 0x1e3c2ab886706de) (w 0x31021b7c53d058e 0x1a2c2f343ad817a 0x128e15a8b7487d3 0x2f4470436f86de))) (q (q (w 0x162e24f8ac48aaf 0x30bc47b86eb09b1 0x19342db890689b3 0x163605e88791ace) (w 0xb7c119804518a9 0x2dc05f89c705ce 0x175c5848c15170a 0x106c24b84d91446)) (q (w 0x5cc433404588d2 0xc26c88908b3b 0xdbc2b88153017a 0x8416384a30f1e) (w 0x128c1b7859d0b82 0x175420b844889b3 0xcdc1514417856a 0x15c220bc2b5082e)))) (q (q (q (w 0x219c20b80dd0b1a 0x54c3ef819302e6 0x16f443985bb1122 0x2d6c20e8a4c882f) (w 0xb9c16f88e91172 0x175c43e8b43093e 0x21246a080bd08d2 0x23d42df8867066e)) (q (w 0x21cc448841715be 0x136442c85bd0b76 0x20c41b78153056a 0x8416384a30f1e) (w 0xeec38943378b82 0x17944a1843686df 0x2cf4523441788be 0x16bc637819a886f))) (q (q (w 0x2b5c35c8b130b62 0x124c24f8c4b1582 0x66e0ac810701c6 0x1c9c3798181149d) (w 0x136607a80670202 0x2efa154c2a90041 0x3dc379458d850a 0x3b4379459d81f2)) (q (w 0x171e19b888e8b4f 0x176e28d837716a9 0x116626d845909b9 0x3dc49983510715) (w 0x2b2c58645fd81f2 0x2eca305c0f7148a 0x146c3fa4627895a 0x17362e680208c53)))))))) (q (q (q (q (q (q (w 0x2b92322c2110531 0x117c06c46478466 0x19964638c2c8caf 0x1eba337c5d71465) (w 0x19943634673848a 0xb6c45746e1985e 0x25cc68f88f08df3 0x1cbe09487808e27)) (q (w 0x1cd6261882b0dd5 0x1e3c4488ca91091 0x1d7632a8ad68e8f 0x30ba3bcc29d0895) (w 0x182401b47b3817a 0x1efe006886a8f7b 0x2dba3e3c003109d 0x2dbc41e47c985c6))) (q (q (w 0x26543aa47e58f02 0x1f3c3f385088fd7 0x6fc15c85210542 0xc1618288508a43) (w 0x175c60680ff13f5 0x2d1436c40ff88d2 0x139e2738ae08db3 0x1f3e130882113d5)) (q (w 0x251436980b1082d 0x24da20bc193114e 0x103426e47e792da 0x1fb630b8c78881b) (w 0x2da23f7c2bb1365 0x29d45e98727164a 0xaec290818901ea 0x62427387d28313)))) (q (q (q (w 0x1752273c52102ee 0x29d45c48189099e 0x1d6c48784190fa6 0xb8c5d5852109ce) (w 0x14845d587770576 0x1d2459241898a7a 0x5b420cca6f0dca 0x62428f87ed16ae)) (q (w 0x139c3f6877a89cf 0x6260c487ef0312 0x2a4c3938b25002d 0x5c076816d0576) (w 0xaec0b68a6f180a 0x6262de81890f0e 0x5a182c4390609 0xddc12a8b55148a))) (q (q (w 0x214412ac51f0826 0xc162df8841060a 0x139e0b080650cd5 0xb8c27383050ecd) (w 0x1f5c2df8841017a 0x1e6c4044305944e 0x33240dc44e7860a 0x2a441a9839500b6)) (q (w 0x9544028193017a 0x1e6c406875f0826 0x193433489eb0a3e 0x13d40c98c390da6) (w 0x1e6c3e541b9817a 0xc1416f81b904ab 0x16f429084e70a8a 0x1eec12a41b98312))))) (q (q (q (q (w 0x148427383050372 0x200a0dcc1890b7a 0xc140dc82558b7e 0x1e6c2de85210312) (w 0x6e62df87d08313 0x320c4c1890a79 0x6260c483058b76 0x1db40b6807f0595)) (q (w 0x147c15d83dd132a 0x16ec006879b1022 0x135451e838a89cf 0x1db422f81710826) (w 0x194c4af8797085a 0x1a0434483531162 0x1e3c6968299129e 0x21cc0c9841b09ce))) (q (q (w 0x2044171851f1092 0x16ec00680210f36 0x19ae1bb83dc89cf 0x1f7c28f84e710b2) (w 0x64c4a5891689cf 0x1e5c22f863a8f2f 0x17042df84e68f2f 0x62629085bd0312)) (q (w 0x15c218cc31914fd 0x16fc3a344e78006 0x171c408457181fa 0x8443385710f37) (w 0x15c627381890b82 0x11a44d3863b0dd5 0x4a23f6c49905c6 0x20443f687f18b7e)))) (q (q (q (w 0x21cc2b8878f0b8e 0x170401087df10ce 0x148427388910312 0x16741bf44e78b7a) (w 0xddc5c6874686ff 0x170401088670b7e 0x204427388590312 0x19aa273c5c70b76)) (q (w 0x1c143c945718a3e 0x1e1c3f787831756 0x1f8c65481b88b8f 0x1ddc3e587d30e0a) (w 0x8415a82bb0a42 0x16fc283466b855e 0x2eac3fac7050fe7 0x16ec42e47f98042))) (q (q (w 0x845d587f90ff7 0x18cc05447f9855e 0x1a7432789010d92 0x21dc1718ab10d32) (w 0x1fe443788510e0a 0x8405980b902ca 0x1c1441c47f9855e 0x84411881b1756)) (q (w 0x2a603b80a88ffb 0x1a6434e864f1202 0x2eac171886f1562 0x1ff40b280210fea) (w 0x66c1ac464f855e 0x31bc2a385b509de 0x231c4a588a70da6 0x66e0a486950d2e)))))) (q (q (q (q (q (w 0x66c277cb3f0655 0xb840a4825f020e 0x2be4031816512b6 0xcac14285548337) (w 0x19b434e8c6f0f6a 0x193432886531296 0x17c031895b04be 0x19b434b86fa8aab)) (q (w 0xa1414a86871296 0xb6c12f86250c5e 0x13ba328c95b05c2 0x1a8c0cd86f50d3e) (w 0x17c2aa81070ca2 0x52412f8af900c6 0x21440b2895b05c2 0x1ff43fc864f18a6))) (q (q (w 0x8427385210b7a 0x2a20cdc66b055e 0x1b4c32686eb02b2 0x20542a287ff101a) (w 0x2024512870509ce 0x19ac15780210b7a 0x952054c19b056a 0xad40cd80a9017a)) (q (w 0x19ac2e382af0042 0x8415d84e70b7a 0x19a401e40a9855e 0xf612f81930d2e) (w 0x16f40cdc5bf0ae1 0x6c401040a98152 0xb6c185877e8363 0x2eac42e42558506)))) (q (q (q (w 0x81c33244ef900a 0x106c3d980bd0d8e 0x2d52103c5d7092e 0x25dc1ee455587da) (w 0x147c5cc8a990a3e 0x2a605485bd0b7e 0x20fa1eec41b13f5 0x3b45e345c78b7e)) (q (w 0x5ac5378d31002e 0x2eac403851f16ae 0x217c2e080210faa 0x342c000862a8a3f) (w 0x15c44278cc9199e 0x13d42788357084e 0x19342128863103e 0x32ac369874b0daa))) (q (q (w 0x64c34589d708da 0xf82000c85f0a8a 0x1ed40d782a1060e 0x275c00087030c7e) (w 0x1eec64582e70bae 0x1b4c34586690e96 0x151428f87851a52 0x840c98863103e)) (q (w 0x63ea885f0b82 0x171c00085bb10d5 0x6242de852109ce 0x55c3c240018152) (w 0x1c140cd884e87c3 0x844038bab10d6 0x1f5400082af056a 0x62427380a910be))))) (q (q (w 0x1cc2000c5bd0a42 0x1d945a9841516aa 0xa644a5869713da 0xddc3df8a4505c6) (w 0x64c28c80bd0b76 0x2a44fb87848153 0x42de885f0b8e 0x2f448f89ec8153)) (w 0x71c4ca803e8313 0x16fc41f819b8006 0x157c4150eca 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16712073447),(1,16979255381),(5,119860593524869),(6,138555177050236),(8,119860593524871),(10,119860593524883),(11,80273342496881),(13,6937277362911205783909408464011289),(16,1474612),(17,262470492258846274375257702421),(19,1121523314164293729),(20,1135044010395533352),(22,887310291930628229),(24,4706088549381926692652158079254660),(27,1153060607929049303),(28,51178016225478991900676069276831260692),(30,8437762201608271202782193664729120),(31,9298244473027109249109),(32,10551960982613844508679),(33,122608030015634),(34,309517049934625066598818816032),(37,9445602261633315635345),(38,636376444385281666639310561430),(39,118207768764551),(40,16979918888),(41,828754151395762311),(43,138546787311701),(44,28412155116929533650272276),(46,1961803823414759016182111563419314597774636487886028029956),(51,968375085693083783),(52,19948751844240868136501252),(54,136349642924065),(59,1012719580152844817852717539348),(70,123708816695429),(71,8449532127048491180196),(74,1720437186975481921),(75,990895282383364229),(79,7674638252319962153096),(81,1013422629388877957),(83,12544200348019135275027),(84,616563963295311793457287569449),(90,15089819494548301324294),(96,12416524340),(98,7932928713543084351635),(99,548888),(105,6789217058628868120709),(106,7674768869354546274440),(108,14765695109),(109,1265564827444174880),(116,15101239429),(127,309517654397566399111871275031),(128,828755250907390102),(135,14429659231),(137,3468280652822080782356),(146,120406590783635),(147,986394433817002146),(148,136903425990740),(149,9445872508950931841197),(150,16980385985),(156,623988277804270929959900577932),(157,990898033041555609),(162,1261060126694121492),(164,876630),(166,37782510954693660795650068),(186,869295893421146257),(189,2535576056092209226105308012036140),(190,18135842811238431282331656),(191,7121204408760111628421),(192,127008022667411),(193,869282699281612948),(194,1139547060267884750),(196,210469453936931386624741416977),(197,7708078290577981584557795260669972),(202,30528513107957241534947333),(205,8891722503429191704593),(211,132506654990502),(212,125355601207437),(213,127554691555352),(214,1026919682631049348),(216,1026874044844417049),(219,1324083581899038726),(220,136900472635432),(224,77379554359468630516023458),(225,28412155116929533650141204),(226,1035923583082487942),(232,959367886438342792),(237,138554371768461),(238,33249260523574189116170278),(239,1720443783642538031),(240,107599010140683813456879657),(248,18611342099260499994968268333807779889),(249,1769972931565568044),(252,13245325257006199382081),(253,633883637574033570398586331237),(255,30528513261094473681895444),(257,1616809860089954324),(258,102266259734690),(259,37783101264014818383667225),(261,1387137825576951828),(262,114859759342613973703311405),(263,37480611406061045989883941),(266,77378373745327715944538272),(268,1080991469421314214),(269,779213455983067284),(271,16980574422),(272,563009331411771440),(278,1612345298225864751),(282,1121489226686472342),(283,1121528813467713696),(284,127558852092039),(287,131407076245678),(292,262470492258846274375257702404),(294,562997787881881622),(298,3726535069304258691113),(300,9297969744653746610197),(310,9335137974922450845856),(313,1860048775423967270),(314,9445602263833815416977),(319,462804790350093481308189430282135533568004),(326,2251602508857063349096448023543861),(327,37480832969660160073408558),(335,14094280847400193146990),(340,12953526324),(341,11806425149670160539665),(343,616566985609833808433936605225),(353,188022595969049),(355,16711688345),(357,8855333472872239931528),(359,136353871487108),(360,126035017979635242799349786),(361,968380033495408775),(362,633883637721715640168799756436),(363,1044949476047364105),(372,15034212557),(373,508963389251788841),(375,869298643609600052),(376,106115557081250),(377,136904701190294),(381,12953559092),(382,7932996257091664658577),(383,2072790),(385,139100905914530),(386,16711950460),(388,563003285574426649),(390,279808000370424893023302664236),(395,141304224686144),(396,127006546526383),(400,1085491218207932578),(404,4612077867333123964960),(408,68725986828341),(409,1720443784716410942),(411,16711688304),(415,77378373754329416970027168),(417,37782510954693660795731988),(418,80273342496835),(420,262474421489161483201370275844),(421,193521630584849),(422,218259904036963),(423,8523125425466923597956),(424,896305396087570564),(428,1459212463857246212),(429,1459221259950268420),(430,14295867539),(432,279807698323486957053413761044),(435,1026937276964839556),(439,4132561619850535206916),(440,1468229558850871302),(442,9187519005579833639119),(445,846823530980706680752644481106),(447,1080990918591529092),(448,549486988999794713),(449,80273342496820),(450,3468379745757778149401),(451,267425577478387965482737369108),(455,8855419053362740609158),(460,563017030140862529),(461,15053020595190753755202),(463,923326993851793540),(465,11363505130768278126597),(466,932334193106534532),(468,32040223973969267557703684),(469,986377388634980484),(470,4612122914324513988633),(471,981902929958592655),(479,8560316187477793636484),(481,1441214007527940121),(482,8744801651410431770822),(484,136905372737705),(488,911161349783844494285801537584),(490,34156213174254881670037540),(491,2150170653798176453410861072367660),(493,4259612494375747470105333765986047986839797804),(494,37783433354950489970221076),(495,8560325195776425787526),(496,1008889885857685537),(498,34155954888292308963631129),(499,68725987049537),(500,309521886043794948979329105940),(501,1121512865716142144),(506,106389051217826614702506001),(512,4259929636046356571905761915381018138847576130),(513,1950081180317696017),(515,132505782591621),(516,139103590523025),(518,9445746396615486472337),(523,1032506372676074090985997901865),(524,68009161731797498180190272),(529,1540282755445891091),(533,12544348973408069525572),(538,87971199107205),(539,479174070493839378320782106385083955093524),(541,170158797638182737394189352317741663879200),(543,6530710414176392298576),(547,14899929223),(555,15385147559110341468186),(556,1153045214363517088),(558,14094924823110016024646),(567,262472305979671137239970709570),(568,309519165997544756919495245870),(569,53330676514869),(570,16980295766),(573,37783433323410446352719904),(574,1139543211977121952),(576,123709689569413),(581,63477776509001441591300705135129624608),(583,1445708812538994720),(585,1585320401255964704),(586,1540282755446259737),(590,1585320400517718048),(593,16712081601),(600,2398261396959851085841),(601,16912449588),(602,1121528813466673185),(608,26297272815877679858614297),(616,37480722248659472879042604),(620,1080982120418246809),(624,186922681524277),(626,4612194978517433884692),(628,59485103001838242485684987619474292740),(629,34156213174253781957345348),(631,623986464415239727803475075113),(632,13134644792563807584292),(638,11363433067675876753413),(641,170159794904020160678759362092146545410094),(642,1121528811319738521),(643,138552828133500),(647,15238051027663786270742),(649,136354543149262),(658,1117016417277452494),(666,4612194981814492069920),(669,562165247730158334401667718816080211836994),(670,2039860),(671,4612194981816908365865),(672,115154353777909426801123369),(681,277331515939669825596911108140),(682,127556637466705),(683,28413151353713248545480726),(684,9445872508951536042172),(688,9150413810862572880006),(689,8560316187478465282246),(690,10330361342607443001361),(691,1135039063399170220),(692,1135037413527748780),(695,13208377720165559361615),(702,33854018585804027250196524),(705,1080995317578129614),(706,228704928890905),(707,131407076188334),(709,3579082728198776291348),(710,15385134050510213914643),(718,131955824976004),(721,15348082927576656674823),(723,1080948033342980228),(724,77380144830941916288123055),(726,37783101282031963524636692),(732,1878068121400131634),(742,1744948),(743,1860091657854001255),(744,1121528813870129336),(749,1085494518219407493),(756,210015110283311),(758,309521885785527021148983107625),(759,14020088505352482988085),(760,279808000481105357465559973932),(761,348491185592990003398932198676129231609876),(762,115465624150921100168511526),(763,15089945617330784911409),(764,15101255887),(766,8560257638481198768260),(770,19647332235236435579535368),(773,1013428127349883027),(776,13023815693936053395461),(783,3468280652822080651284),(786,1751936540138848260),(787,9445818456959310586071),(788,132506654629974),(789,1787965337157812228),(790,4612100396326377136148),(791,1751958533056086060),(792,1823994134176776196),(793,1842008532686258180),(794,14021056788617746849869),(795,15385147558008749203476),(796,1531332181376016466),(797,126035128835757662777286697),(798,2150190453584585897409895756611588),(799,3547445),(800,1873533183275270176),(801,250079908047615781915729231880),(802,11363685274753373151252),(803,4095668111911504289844),(804,136353803935839),(809,3514649),(810,3547417),(811,14295277661),(812,1153045214095073440),(813,3350811),(814,3383583),(815,3547423),(816,210014908588079),(817,3252519),(822,3481897),(823,563009331411722265),(824,3547433),(825,97314161827905),(826,14499618272979467206722),(827,1783483730447679532),(828,31133566403653505653219348),(829,13577312605488041173069),(830,277330607474187983474303238160),(833,29319919505397767626555414),(834,3209972179399069605907),(837,14056905428455328612372),(838,307041169819187842248950251586),(839,1261030437330010129),(840,3350845),(841,34156213174251582665654304),(847,3547457),(848,210015110225985),(850,3252549),(851,3318085),(852,3099395315889445421062),(853,9298280511169976664088),(855,3252551),(856,3318087),(857,13577366650333441073200),(858,14942340130748496445506),(859,51177428023221085793878941840464576518),(860,14610298737421724516418),(861,80273342496875),(862,756685010740740136),(863,1026900988382969956),(866,14020088513050473963612),(868,10330568516987066195975),(869,4612194984565821653040),(870,84122774044758),(871,3579082729299831734292),(873,15385071001762416369684),(875,37782695435645196773670965),(876,53171412006154455839760145351451254816),(877,8707854109071898083473),(879,954843394345042004),(880,4612181467718551773204),(881,13577312605487504138288),(882,864771401797632064),(883,1134987379439861884),(886,562997787881906198),(888,4612100396326712680473),(889,131951194325124),(891,963850593599782998),(892,11363577191111498047513),(894,3449189),(895,3481957),(896,828746454143139873),(898,2072663),(900,3449191),(901,3481959),(904,34156213124710336557350944),(905,122113314174702018944639008),(906,136903425753172),(907,2271904730338006202848682145497134),(908,1035908187637710950),(909,14020088513050473570349),(910,37480611406062145702838309),(913,34156213174254881468710950),(914,3481969),(915,828750302635278469),(917,1860053722890649650),(918,684627416702812184),(919,136903425425432),(920,1008886589873487968),(921,15238595925285077114912),(922,309514329740872973494287368224),(923,37783101318059662709923844),(925,1715933587817988144),(926,107605761626495690282967060),(931,623994323171112632275012427829),(932,864775251229179968),(939,1616859344019447902),(940,15385039458423552778281),(942,130880867070920388507861017),(944,122113314206249757130063904),(949,15384967400829514850329),(953,15053034108739421585474),(954,10939588632),(956,118210789056679),(958,761196308224704647),(966,210014103674945),(970,175926222905361),(971,126038375570805974517588009),(972,8892344059559182352544),(973,16107044928),(974,108210667235642776568061984),(975,136354073264332),(976,8560018917463640047748),(977,11843372695856515293204),(978,136349710737540),(979,4612235513113841639501),(980,1121528813467148438),(981,19647332235236435579551764),(983,60479649620016),(988,117107787350148),(989,4612194980714644938793),(990,1139547610023682263),(991,138555176222816),(992,136348636086288),(993,12886237208),(994,1116972981131706408),(995,1139533865389129813),(996,562997786539630617),(999,34156139261143708042731537),(1006,959372835851280534),(1010,64685353453485782171394108),(1011,1360499282686944387093446715847649129130197033),(1012,3813571725788089097428966604677465285943738412),(1013,45944494370646923529232408),(1014,309515538777350548312283324457),(1015,136901613322264),(1016,16711360596),(1017,138555176960124),(1019,36876406926329292692013126),(1021,136903559970902),(1024,9445818456959444811983),(1036,20771479621279251839931340023090495532),(1038,29319919527907518755242016),(1045,15385147558008749203492),(1047,1860048775423770686),(1049,1441187618913329169),(1051,136349240836228),(1053,881497936505247464562423439365),(1059,1387141674538803220),(1067,37783101291024319976538160),(1074,125903880372356),(1080,7748182557097831983063236356816940),(1084,10330559516384881221654),(1085,1387177408666705956),(1090,1720442134777831503),(1092,97926090784100854744162325),(1094,37783101291024319976538153),(1099,29319919473846178935898120),(1100,309514329740841444447195701270),(1101,1117016417277452433),(1102,210015110283326),(1103,1540282755446382614),(1104,123314344747336099095494722),(1105,210013029818430),(1106,30528586917451534510006291),(1107,3416421),(1108,13134545706772720951337),(1109,141303955832982),(1110,1540284404713701401),(1112,3383639),(1113,3416445),(1114,37782916796576829731733536),(1115,37783433354953239219109920),(1116,37783433323428041827393568),(1117,1044958821762605192),(1118,1013430876867518624),(1120,1117009815576559748),(1121,1540282755446104086),(1122,1531274456680013844),(1123,3383679),(1124,3137917),(1125,96725429056282854917668884),(1126,123709488226454),(1127,2072676),(1128,37783433377478385121067088),(1130,864792294263562304),(1131,228705801322558),(1132,1482876),(1134,96718677764131257546350633),(1135,1612349146651205702),(1136,3468402264857574031380),(1137,3121473),(1138,16980574295),(1139,3449175),(1140,4501501003276764282912),(1141,36876406926330942429200416),(1142,176479804309566),(1143,3121461),(1145,463924643528040470),(1147,3416405),(1148,29319919527918515348176916),(1149,101709120864280),(1150,29319919527919614859722784),(1151,127558852731046),(1152,3514721),(1153,119687567112829833253822501),(1154,232759023736076107084845989908),(1156,15503909014),(1157,210015110414430),(1158,3449173),(1159,756683909819277361),(1160,14094852763866106617878),(1162,210015110414398),(1164,562997786539589664),(1165,4501500985682430394400),(1166,4612194981816908087334),(1169,140754200436920),(1171,616558217244753934062461812777),(1172,1724940787072729168),(1173,1616854396015837264),(1176,16980574292),(1178,1080943079768596521),(1179,262470492037476332793191841836),(1180,2072628),(1181,18135842865286575351300104),(1182,968383332164452484),(1183,12349259839),(1184,14429634695),(1187,13208868674098198011987),(1188,1720437186975481918),(1189,3416373),(1190,1153060609002676412),(1192,25692699239112873404039188),(1193,9445818463007429730480),(1194,30528992889958886600376340),(1195,3137857),(1196,4058707070319363227680),(1198,4612194981816908349520),(1199,3514709),(1200,9297843613625530097688),(1201,15347907264650865221649),(1202,1153060607593250925),(1203,3383655),(1204,210013231210558),(1205,210013029646387),(1206,4501514520122959978537),(1207,1531270607113969684),(1208,4612194985664729186352),(1209,1441187618040913952),(1210,963853893275656326),(1212,15237839329344845758551),(1214,10330415394599735599109),(1216,106115020038280),(1217,1445724207446810686),(1219,51177326569086128661915355073256505350),(1220,3121509),(1221,37783433282875301464145940),(1222,720660063086346385),(1223,208915598639164),(1224,53174312725013603862994049607857086524),(1226,562997786539532305),(1227,6936846558568276579038940627583052),(1228,563000535318757408),(1229,1720437186975457367),(1230,3992312526887182991684210175118659438808416288),(1231,210014103650351),(1232,19647332181198188725927944),(1233,15089733919008555704326),(1234,4612122915425703395350),(1235,12987070831177568526401),(1237,107598382906348208862437427),(1238,13134536697925339521029),(1239,136355616866513),(1240,175928370536496),(1242,2535563671855448907461402672087084),(1244,3449129),(1245,58337681387912967446872224),(1246,37783433305411993916112928),(1247,122406174444903459155230726),(1248,12618036868861837647879),(1249,123709958094993),(1250,11363649242107861958661),(1251,4501442454832206561312),(1252,15237506057473787895815),(1253,1724931989905834064),(1254,136902083379264),(1256,3514711),(1257,10920927384338698674214),(1258,4612122915425703477313),(1259,1711436585461653596),(1261,13134568224770857803817),(1263,29319919527907518889558048),(1264,111225344864158031410495525),(1265,19647332235247982129446932),(1266,633901471333153050184327495884),(1267,37783433354935644885319712),(1268,1531274456545517588),(1269,10920981420936351916049),(1271,108207052178234428816678950),(1272,9445818460800285515857),(1275,15503909017),(1277,37783433354950489835978772),(1278,15384967400829514850324),(1279,869296994543485073),(1280,15385147558010427047996),(1281,15680799877894595280944),(1282,193520556802073),(1283,127008022798502),(1284,89464680070542517336350758),(1285,11363577184513824161817),(1287,14899929295),(1295,235851754471449),(1296,9445818439365111021713),(1298,1121513967375269952),(1300,209461327659033),(1301,8302030248547540205592),(1302,1878069772278399068),(1303,136903425556564),(1306,1020100375804530819952653279273),(1307,9445818464106941358256),(1308,8892109854234201129096),(1309,1720442135448969310),(1311,1607853794636169276),(1312,210014103412795),(1314,14430027923),(1316,123314603042287727034376258),(1317,136905372737720),(1318,33551491928950896100589612),(1320,479164097754709432659233210419005488365593),(1321,968380033495408788),(1323,118209849376915),(1324,1612350795918647366),(1325,9445602261634255175840),(1326,1657386792527913008),(1328,1085491218207752345),(1329,118207835963539),(1330,3579082729299831341076),(1332,9445818456958974943392),(1334,1153045214363574432),(1335,101165808427141),(1336,14020088513050473963580),(1339,6267574085787558647063809985314860),(1340,1121528813870391480),(1342,1711436585126060123),(1344,123709890871459),(1347,846777897163235461),(1348,228702781145113),(1349,1080990368634101844),(1350,1873620046371766342),(1354,210015110225982),(1355,563000536795193404),(1357,1612349146651205670),(1358,1044962121102721159),(1359,115465624470698664615796830),(1360,72846082459336082153635976),(1361,562997787680579606),(1362,680112269048848449),(1364,8855391997672062066729),(1365,77378373745326615896096930),(1366,1080969473349263401),(1367,123709957972128),(1368,11806425149670160670752),(1369,14647097636781151133702),(1370,37783101291044111051563044),(1371,3023129),(1372,121510330744965),(1373,4612122919274463871008),(1376,1261054627055607827),(1377,136905372475545),(1378,29319919527918514005606420),(1379,15503966423),(1380,13208985767694482415717),(1381,123709756727446),(1382,115465624470678322979520535),(1383,936845490254913669),(1384,12987016787981436035104),(1385,108210888628097960200814670),(1386,25636380731),(1387,119996218156275477900427289),(1388,14130629332913497522198),(1389,13134644792563942072388),(1390,96718677692073663508422681),(1391,136904298733737),(1392,1711436585461653564),(1393,114857251049340192068108348),(1395,2072739),(1396,5111781310923520682971924176175264),(1397,846764701010518156),(1398,1153045214430625985),(1399,1711436584052031547),(1400,9187564039927511089359),(1401,227057540644958),(1403,1711436584052072507),(1406,1121476580557750356),(1407,108211847827261846859669536),(1408,1459212464192790532),(1410,26125523834746536901935366280785028205212256485380),(1411,1441187619047546897),(1412,4612122918174616682528),(1414,981902929958592674),(1415,130857454854359),(1416,8892375587506359509128),(1419,108312969494662),(1420,132506252386497),(1421,5050877122664404275556220410847333),(1422,14508622630536774728974344),(1423,14094897793815267631136),(1424,118207567093831),(1425,210014103388219),(1426,1013411081497002131),(1428,14905446628855839596585),(1429,132506722295983),(1431,136354341773444),(1432,1761415),(1433,1724914395572043808),(1434,4501428928088392564768),(1435,633893309312739967149812801637),(1440,1787965337627713540),(1441,563003285909766176),(1442,14942340134597927993410),(1444,12987070831177568526368),(1445,1121528813937500344),(1450,127557309087877),(1451,15571148935),(1452,131953543258246),(1453,29319919527918515347783700),(1456,4612194981816908390441),(1457,1139528367697362984),(1459,139104865665236),(1460,7932829618957179732100),(1461,881482829618542753614930550825),(1462,1612345298024800335),(1463,562997786539687961),(1464,14020088513050138124341),(1465,869294245428904098),(1467,549490835948273696),(1469,1860055373164896318),(1474,29319919527919614859411478),(1476,14899929241),(1478,14430027929),(1479,828750302635262087),(1480,309514329740872988338164072470),(1483,756688860038086696),(1484,1121527164670107745),(1486,12544200348022960726041),(1487,1720437186371412047),(1488,4501514520123564343376),(1489,9445818463007429894320),(1490,1603340847884836900),(1491,4612122917624860639254),(1493,4612194980714980483113),(1494,9187491980684071280800),(1497,1153054010859307228),(1504,14430101654),(1505,36875853429412795251048468),(1511,959381083127947397),(1512,175926222913561),(1513,127558852731015),(1514,1153045214430625887),(1515,1013411081496985736),(1516,12987016787982039588881),(1519,175926223011865),(1520,1153045214430625945),(1521,990879889287708733),(1524,1071984270166909094),(1527,131957436039345),(1528,13577312605486631624745),(1531,4058720597062372016160),(1532,8892253978219376681096),(1533,1062977070777794597),(1534,1085495068646211720),(1538,101165808427143),(1540,1013411081497002132),(1542,4612172460519766794272),(1543,123160269398222),(1544,123709890871443),(1546,4612181467719021535264),(1547,1139543212715376833),(1549,15385147560759206117436),(1552,6789122479188201341073),(1554,7121298999747529801873),(1557,1720497661390233703),(1558,1720443784515035223),(1559,12544348973408069525524),(1561,1153054010859290777),(1564,12581165902558564524052),(1570,127008694296791),(1573,1585320401457225760),(1574,136349710721158),(1575,210469454010749894714980565017),(1576,130857387729111),(1577,8412679160296561352741),(1580,4169428086951623770150),(1581,32038674249289998237229062),(1590,14899929235),(1591,11363649242107862130708),(1592,20771398479259925572409333558976823340),(1595,188022327492633),(1596,140754200355000),(1597,15089828501747556081668),(1599,828750302635253896),(1601,4612194981816908103728),(1603,7748189990480797316851808493584428),(1604,10921328276723546267684),(1605,1711436585125765173),(1609,517249969098023311461261407400700556984364),(1610,968375085693083784),(1611,11363649245956354154516),(1613,1603336999258267693),(1614,15089914069593136472110),(1615,18777495616067495222851165422361100332),(1616,508963389251788848),(1617,1720443784716410974),(1618,1044949476048052369),(1619,2150190453584401461496005454520324),(1620,4612122914324849532953),(1621,1711436585126027349),(1627,1819512527936544812),(1631,37480611406061045989883948),(1633,1612345298024652847),(1636,10330568516986596392967),(1638,8296352310013454361379438493581316),(1639,14094852772111974023247),(1640,14020088513049668321325),(1642,1013431426019229760),(1645,10920792269752002215943),(1647,95509714830349899584135212),(1648,11363649248705133256724),(1650,14020088513049668362285),(1652,1085494517749563588),(1655,32040297616812779986280454),(1658,106115221520534),(1661,11363487112520941248532),(1664,1720437186371239983),(1665,210013029638203),(1667,14610330271413866733609),(1671,7121289988698641997972),(1674,59485184138905807599756631675460984836),(1682,981897982156013608),(1684,8264952076524132671509),(1686,8855247886883912065045),(1687,8412399899736201928725),(1688,1008890439170834528),(1693,106115691282594),(1697,1720442135448633391),(1701,14094753691269427855407),(1702,1657386792527601711),(1703,2150145887743171664255145149112326),(1707,77379554481081215631360206),(1712,14094969864054763257903),(1713,13577312605488510509093),(1719,1657386792527716400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc08e81531231 0x31fc0a983288067 0x1fc3d88033069e 0x91404c809e8067) (w 0x1d9403f83950066 0xdd40cd8b571656 0xabc28c87850576 0x401f82e30b7a)) (q (w 0x213c41f8003038e 0xfc17184c10152 0x213c0e3883f0006 0x16f442f81930152) (w 0x1e12019c5bf0002 0x128c403403f96de 0x281a019c0010066 0x1bb4094409f837e))) (q (q (w 0x213c01f80dd0b7e 0x1efc171809f05e6 0xfe01987d50b76 0xae401f85d1100d) (w 0x14f400080330faa 0xfe53c80008067 0x1c20885db01f5 0xfc15d8001000a)) (q (w 0x30445408350807f 0x154208861309a6 0xe540b88084813f 0x12dc1d0845906ce) (w 0xaec3098411013e 0x15fc1bb80550572 0x16fc2de850b0a12 0xa740008519007e)))) (q (q (q (w 0xfe01980011496 0x1560008a4b0065 0x2dc422f85431321 0x18fc34b8745131e) (w 0xb8c2eb84111296 0xb8c05e87e4810b 0x2dbc629409f8042 0xb8c042809f0532)) (q (w 0x12341c2409f8042 0x335426e84d302a6 0x8404f8803144a 0x14642df841106ea) (w 0x184c2dd800d0b7a 0x170401f87a90002 0xae415a80010066 0x55c30f409f80aa))) (q (q (w 0x27a07dc0bd0153 0x137204fc03f1212 0x1faa0cdc4591456 0x24243c1819b02e2) (w 0x16ec006841106ea 0x16f404f87770fde 0x184c2df803f0f52 0x15415c80010066)) (q (w 0x130c45c85028067 0x125c61681df0e66 0x240439c88c70bae 0xae42ea403f8e86) (w 0x201202ac0010a32 0x11a465480bd14ca 0x2f43708804813f 0x20ac3a5419b9952))))) (q (q (q (q (w 0x1fbc0c98c2d05c6 0xaec3bb87870f06 0xa7615a84690336 0x1c4c36489bf0531) (w 0x229434f86550c7e 0x59417181930ea6 0x20f440187d1185a 0x1cbc4208845102e)) (q (w 0x141c63c82b5053a 0x1542e080210b7a 0x2e642b585bb0b7e 0x15600085190066) (w 0x23fc01980270ef1 0x154000851918f2 0x1bac3a5848a804f 0x23e44f880fe80ab))) (q (q (w 0x2f420d809f0336 0x27e24b843908d2 0x1b945aa859b1731 0x14641bb8a451662) (w 0x401386150066 0x2054184880281ff 0x3fc40280330c0e 0x16fc00080270c2a)) (q (w 0x23dc31c838a853b 0x30b436b874b06d2 0x15ac2cd80210836 0x3fc5cc85c1100a) (w 0x4a4234851909ea 0xcc14e877b0b7e 0x9c30a8607102a 0x4a619880ff8002)))) (q (q (q (w 0xa7656e89571139 0x1b2402e42af892e 0x17605c80b30c62 0x434482803b0d6d) (w 0x10ec24780db00ba 0xabc187830b196e 0x339423180551296 0x59445c803f137a)) (q (w 0x211440b8841092e 0xb8c2eb883d0e5e 0xfe19885068077 0x1e4a02ac33110b9) (w 0x17f4484405d8662 0x17040948020821b 0x181c08685070066 0xcc5cc859b0b7e))) (q (q (w 0x9c30a87c30a32 0x176c01f41298002 0x16fc07f86070252 0x2e642cd85c10042) (w 0x9c00085190066 0x141c0cd803a807f 0x176c31485fc8077 0xfc01d84391212)) (q (w 0x2e64010856b0b36 0x13d407f85c10b7e 0xcc28c85890b7a 0x401386150c0e) (w 0x9e31a89368003 0xce0018c2f00ad 0x17c201dc71b1925 0x26244eb403f85c2)))))) (q (q (q (q (q (w 0x4a643d8d4e81ff 0xfa2157c7c7107d 0x2a72179c1930a8a 0x33c01042398472) (w 0xca62408b54819f 0x11dc1a7c011071d 0xd3a1a8c4831822 0x5c4206434f802a)) (q (w 0xdd62b9847086cf 0x20f21c5c2db13c5 0x184c042438f9952 0x109e202834e881b) (w 0xece4ed83b30b31 0x9d221dc497107d 0xfb43e7427584f2 0x11c6369866888b3))) (q (q (w 0x328c240c8c915c1 0x11c1138c5a8917 0xed418644b78d96 0x2e8a186c5930b32) (w 0x161c11d81f50ad2 0x1306208856313ca 0x164c3588209196d 0x1c945698333174a)) (q (w 0x1d045b688c70dfa 0x275c46887390e7e 0x15142b681f909be 0x173c15042098bae) (w 0x247453881af0e72 0x16f4010878705c6 0x43c482b90b82 0x362dd800d0bae)))) (q (q (q (w 0x5b453787a10469 0x8d616480830a62 0x3629881ab001a 0x5b453787490201) (w 0x343bd88fb15be 0x1e3a006cadf038e 0x6ac00682350792 0x260c5ef400d8a62)) (q (w 0x6ae43981018622 0x24da080c2e30201 0xfcc29d4235883a 0x151436288d10e72) (w 0xf262eb84df0ada 0x275a20eca1f0e85 0x1002273c8b3136a 0xf2423584bb1256))) (q (q (w 0x175c26f8ca3110a 0xd9a1e4c56d0a8a 0xd8c1ef43678906 0x10142568d248803) (w 0x140e32c84dd09ae 0x1f8a160c2c10041 0x2cdc3eb4519825a 0x146430b82b50b7a)) (q (w 0x43ec84a30fbe 0x147e4e58ca28a33 0x148628c81590fa9 0x474039815d0eb5) (w 0x54c28c87d5019a 0x19c47087d280e7 0x47406e80170162 0x12f403f817518fe))))) (q (q (q (q (w 0x14643ea84a30fbe 0x127c28f411d82a6 0x1cc0ae875b023a 0xc74290877711f6) (w 0x128c3ef80010fb2 0x1ce28c87d508d2 0x15b42eb849f11d1 0x1f7c00087d9023b)) (q (w 0x14643ea84690946 0x275a039c1b900e6 0x26720bac3c91192 0x192c32a89670dea) (w 0x16ec3f141b98ada 0x16bc474407380e6 0x5bc13e80d48793 0x115e22b8936897b))) (q (q (w 0x1f8228cc51b17d1 0xd74305452180e6 0xca662283288a77 0x158e2a48d6309d9) (w 0x2bc22b4c5bf0fc1 0xf9c3e54571895e 0x1f443f1846900e6 0xa0c11487e88aff)) (q (w 0x118c56e832d0b6e 0x22c434e82931196 0x192c329894b0c6e 0x161e0b282e30c9a) (w 0x19342c3846b0c6d 0x15fe2df857e8b0f 0x164e2ec84631379 0x166e3ec815b0a69)))) (q (q (q (w 0x17062ba86610b2d 0x82095c60f0255 0x67c01042bf857e 0xbe617c8020833f) (w 0x8214dc29b0041 0x32401040d781ae 0x171e2e580208193 0x8215ec2bd0041)) (q (w 0xab401041a38346 0xbd617a8020855b 0x820d6c2870359 0x260401045cb91b2) (w 0x174654380208b9f 0x8216ac2d50041 0x314010413b8276 0x34e0698020818b))) (q (q (w 0x34b22ecc2871a51 0x1e6401045db850e 0x17f668780208be3 0x96209cc2870271) (w 0x2d640104259850e 0x865b98020850f 0x182e1ab896f1389 0x7421785b71415)) (q (w 0x4421401d803e 0x30c0c1401f9096 0x29bc60286cd0dee 0x15b4569442f82f2) (w 0x63414c461f89be 0x10be159842e831b 0x13f2314c31d1449 0x1a7c36c44fd8172))))))) (q (q (q (q (q (q (w 0x10be217884e8c6b 0x109a31cc7a31561 0x149426e442787fa 0x149632c851314da) (w 0x193e17381991569 0x14ea328c0d91181 0x3a43dc453b8026 0x321a074c53b1662)) (q (w 0xc02b453b8bae 0x60e3d2818280af 0x616534818509b9 0x2f5a217c42f1009) (w 0x196603c80cd0576 0x1b3427787a910b1 0x214432c87d30b76 0x3f400644ef863a))) (q (q (w 0x216c29e885b09de 0x1206240833289df 0x16f425c84ef085d 0xbfc02a442f90b6) (w 0x2014217884f0a7a 0x141442c405590b6 0x6bc1838c5905ff 0x1eb415282a3093e)) (q (w 0x10bc427800110a6 0x16f442880550592 0x5ac0bf44ef90b6 0x15602a84ef0d9a) (w 0x15427780cd0d99 0x5fe234817480ab 0x213c23485bf1079 0x213c1f3885b085e)))) (q (q (q (w 0x11d442e44ef885e 0xbfa277c4ef08eb 0x216c27788050f5a 0x13be2e4883c85ff) (w 0x21540bf85bd10a1 0x216c00088531036 0x5fe217884f05fe 0x5fc2778b6110a1)) (q (w 0xbfc3e9842f109e 0x216c000885300aa 0x2a5a02ac85b0ff6 0xf042b3417f85c6) (w 0x1dc36489a285ff 0x6e161801a80ef 0x231c45884971221 0x72c65382948783))) (q (q (w 0x29dc3a2871a8397 0x2cca217c5d70c7e 0x1f82277c6a10622 0x243c5e845058b7a) (w 0x231c04a456782e2 0x11e0238c5a8cb3 0x3402332c5210f95 0x43f0430f861e)) (q (w 0x93c2cb466b8fb2 0x1d6c131859a8d63 0x411b89c30fbe 0x251a11bc0730f96) (w 0x166e2b685af1856 0x349435bc0f51199 0x13223bc48308ee 0x140c1c487e10ad2))))) (q (q (q (q (w 0x45435e8181148a 0x5b45cb80f5086a 0x174c3f0404d88ee 0xde40378067077e) (w 0x11dc281804d000a 0x136282856902da 0x6063f085bb0afd 0x2f52026c04d0faa)) (q (w 0xb8c26080a90906 0x14f42958613017a 0x1f4428287e10002 0x1f2c02687770ad2) (w 0x6043ea84110a42 0x2672028c0510fc6 0xbb20c0c9671202 0x1a443b085631482))) (q (q (w 0x2d1434f871f0e9e 0x259c38580bd1492 0x10dc26484c30e1e 0x15b42498ad1133a) (w 0x229c47b84df0372 0x19ec2b189368373 0x1e7452084910936 0x259c46380950e4a)) (q (w 0x1bd437486ef0d3e 0x1f5c26f87cd0fb6 0x24da176c56d0a0a 0xe2624d84bb0d62) (w 0xe241878c9f098d 0x1c7c3a785631482 0x26740dc89670e16 0x229c176849315a2)))) (q (q (q (w 0x15a43e887cd0fb6 0x15b428287d709be 0x1bac383899c8373 0x178426f856d0372) (w 0x1f84000857f0fb2 0x14143eb87cd0fb6 0x1f4402887df0872 0x199402687770ad2)) (q (w 0x6e6026877702b2 0x1f2c5b8853d0fc1 0x14143eb85450a42 0xbb62eb80510fbe) (w 0x1f64651848d046d 0x231c2b387e10002 0xbb43a287390d3e 0x1443ef804d0eee))) (q (q (w 0x14843e581b90faa 0x82433542378fc6 0x1f6c3f1823708be 0x1f7c21c85050fae) (w 0x8de29087cb00a2 0x134c34a848d0cb1 0x1f6428184270ace 0x1ddc00086090f7a)) (q (w 0x14843e587df009a 0x1f5411b848500a2 0x182a026c7e10372 0x14ac2604051817e) (w 0x13020dcc0010c26 0x15a40dc42378742 0x120c6ab41b98a0a 0x14ac11b81b9073a)))))) (q (q (q (q (q (w 0x45b185050822 0x1342b487e10c26 0x96c16e84e68373 0x15bc11bc74b049e) (w 0x15b448586cb0916 0x12a402b854503f2 0x1f643e581b90fbe 0x1f6c3f0800100e6)) (q (w 0x1f4c28287d70f9a 0x1ce2b487d1009a 0x1cc3ea857f0fc1 0x1362b4804d16c6) (w 0x1e7a039c47d16cd 0x68c14d41b9895a 0x1d5c52c425b857a 0x25f43188712857b))) (q (q (w 0x259c46385f485db 0x6bc62c430f8ada 0xe8628d8b0e8713 0x13ec27c824f008d) (w 0x10d622f8a96849f 0x5f221bc7471021 0xd6a23bc0b900c6 0x119c4a88a4d1536)) (q (w 0xc2c12981cd0d4e 0x124c14280a7083e 0xbb4193832d0e26 0x259c0be805f08ee) (w 0x1a5c480895f0d02 0x1a2432981071296 0x1ca2053c1650532 0x97c5f887110c6a)))) (q (q (q (w 0x7361e48b5a82fb 0x1802176c9290bfd 0x101c1c6432795b2 0x7ae0f5804c8793) (w 0x20da203c7750f6d 0x1dba033c067018a 0x17442e740c581a6 0x20da069c2bf05f6)) (q (w 0x19a077c0ef01e6 0x15406982bf02d6 0x10ac02b40678a7a 0xf64119845681a7) (w 0x1bac1098313028e 0x2e1447e8b091172 0x2d2460689c711d2 0x11a441a888702a6))) (q (q (w 0x3ce24b85d70836 0x6a41e382750121 0x7dc09d8137005e 0xafc2e3821505aa) (w 0x186a017c16b0bfa 0xbe49c802f0a7a 0x96c3be85a719e9 0x5e415f85fd033e)) (q (w 0x171c0d44091805e 0x45c01586f315d6 0xafc04885cf171e 0xae01781790bfa) (w 0x21a442580f310e9 0x30543238b08805f 0x2462348abb181a 0x308420a8acf0f49))))) (q (q (q (q (w 0x2440ae876f04fa 0x21a4017884b093e 0xafc18e85cd0b8e 0x172c0158ac300ce) (w 0xbc0bc85f0805f 0xbec2fe81870056 0x1eec026402b819e 0x79c026400d801a)) (q (w 0x19e1668b22805f 0x32fc14a85b51935 0x44294091841e 0x316062883681e7) (w 0x45a09bc15f07c1 0x4ee06782ad02a6 0x14f40a9815b0189 0xab409d80f101da))) (q (q (w 0x1d540b28764818b 0x5840b387848277 0x55c29e8790828f 0x14fc43a40c5818a) (w 0x586447889310fe 0x1b9a0b3c337106d 0x16ec3cf417995ce 0x5e41cf83ab074a)) (q (w 0x14bc02641798dce 0x6a62088426830f 0x4ea014c5bb0051 0x275402b413b828e) (w 0x49e1008126828f 0x270a0f3c40f0979 0x2d2402b420188fe 0x12e0b7804a841f)))) (q (q (q (w 0x15a109c34300ad 0x81c02b42158612 0x8ce29b8552840f 0x92212dc5390e2d) (w 0xd1c0114249868e 0x9d62ba83748047 0x352a022c04500ad 0x151c1d942bf8bae)) (q (w 0x7605d801c859b 0x13205dc4170f2d 0xb562ea82c98592 0x132184c52d0099) (w 0x9c4026426f84de 0x6860d0804c84e3 0x1320cfc19f0099 0x9e4026426784ce))) (q (q (w 0x9ee13d804c84f3 0x1321a1c5310099 0x14a402643478a2e 0xe7e28e804c86eb) (w 0x1321d2c5230099 0xb1402642b98572 0xac6158804c858b 0x132134c2690099)) (q (w 0x204026407d80fa 0x20e041804c8103 0x132038c0710099 0xadc02641a38346) (w 0x306060804c856f 0x1320ddc1bb0099 0x69402641bf837e 0x1ee03d804c834b)))))))) (q (q (q (q (q (q (q (w 0x1320ecc1d90099 0x79402641bd837a 0x78e0f1804c83cb 0x712026c1e90099) (w 0x71c14041c5838e 0x71e0e3853283d3 0xf6a140c2e30b0d 0x6fc28543ab8a6e)) (q (w 0x61c0408b108767 0xf6669d89ba878f 0xf6e16483091695 0x11a416383e70dc9) (w 0xf6c39885bf0dbe 0xf6e0bc86f3106e 0xca1f0c2bb106d 0xafc20d85a30252))) (q (q (w 0x1bdc2f6863f121a 0x1d1439f86970e96 0x18ec5b4819309be 0x16f417186bf131e) (w 0xb1c37286bb068a 0x11a438c85d707b6 0x420385bf0dbe 0x1754309873101fa)) (q (w 0x5e441b86f307c2 0x20dc29588370a7a 0x103439840338de6 0xcdc29586e51952) (w 0x1cb43798179002e 0x1b92094c8370066 0x4a414c82e302ce 0x2f40bc80170326)))) (q (q (q (w 0x1afa094c0330e5a 0x1b92094c12910ca 0x5e400b8ca9066e 0x175200bc0330e5a) (w 0x59e30980338572 0x4a418480170e62 0x2bf400bc8370de6 0x5e60dd82f08253)) (q (w 0x292a15fc129106d 0xafc1c143458572 0xe0e0b88aa0857f 0xbc15081a11a75) (w 0x167c17f43db8562 0x221c19b880c85ff 0xcdc2dd881487c3 0x16dc2d9838687cf))) (q (q (w 0xe1e0c98c39085a 0x43c482c71015 0x9c41348204880f 0x9c618b855884d3) (w 0x10363a8870d08b9 0x2e32207c4690bdd 0x3d408c8c4d06f2 0xd6a1bcc2b70106)) (q (w 0x10021adc54b0a8a 0x12bc0dc4401800a 0x38c06f8b048373 0x212c028849310f2) (w 0x23dc48089b10b8a 0x1a7c32a865f0c7e 0x221c3a9874b0ea2 0xcc44498311106a))))) (q (q (q (q (w 0x14623982e105b6 0x1ce420bc8b10585 0x284024809c884f 0x46c07882be8093) (w 0x2241ec442b98fe 0x9e40f180a10376 0x143c06e82a483c7 0x6940f243d9837e)) (q (w 0x117606182be88af 0x5ac529872705a6 0x2ea169c0f50566 0x13c22e447d8a8a) (w 0x13e07a811b022e 0x2d5415f41178e4e 0x14542c183e30472 0xa5208dc37718a2))) (q (q (w 0x36211cc0b3050a 0x48c05743e39572 0x4644a08d30815f 0x358418980468247) (w 0x1d2c27c84fb0666 0x175c2b687070e42 0x231c2cd872a8667 0x6bc4f7445d92ce)) (q (w 0x231c54f829f091a 0x6b214fc56d12ce 0x134017826f07b6 0x20ba017c3a5037e) (w 0xf6e46389491642 0xda41df80350721 0x1340f581af0a02 0x71611e81c4806b)))) (q (q (q (w 0x1cc407682a50546 0xaec000806f00f2 0xb4552805680df 0x1420083df107e) (w 0x416388070872 0x161a180830592 0x6f42df8031077d 0xd0c04180010b7a)) (q (w 0xd0c00287a1054a 0x10e43d882c90106 0x13bc06e8700800b 0x15c20d82e31546) (w 0x201c2df853d107e 0xaec002806f058e 0x3c407682be800b 0xc62b6842e805b))) (q (q (w 0x132002c00510d1 0x274a037c1bf073e 0x3b612586b30462 0x13a2078c2df108d) (w 0x178c5e18285194e 0x2e94216855108ca 0x1a244b386ff12be 0xd541ab86810d0e)) (q (w 0x137c0c989550532 0x24ea118c0570836 0xf5a11ec0630322 0x17fc46f890b1986) (w 0xd5e2eb84df149a 0x28fc2a8819909d9 0x820ccc2e70aa2 0x8617c82ef0376)))))) (q (q (q (q (q (w 0x2002177c18712a5 0x4b440142f9895e 0xcfe0b9833e8723 0x54008800b057d) (w 0x6f407c82a48017 0x1442740118182 0x3e62fb839a802b 0x1e4a1cfc2b71929)) (q (w 0xfbc24e43bf825a 0x1a43ca867687af 0x7456080e31682 0x2f446586f909c2) (w 0x1a6537842a803b 0xf7e0b68083056e 0x100623285e50619 0x32ac6b780270b31))) (q (q (w 0x10ae0ac8792804f 0x132217c2791849 0x9e4040842f02f2 0x99c0e041798562) (w 0x6a0e0c1730682 0x211421d81591896 0x543c2401b907e 0x99e0d484dc802b)) (q (w 0x5a1a0c40b0015 0x5e03a806b18da 0x2942035c1c91415 0x71a03acad107ae) (w 0x31419541c78812 0xeec11941c991ba 0xf5e05881388467 0x102607a82fd1949)))) (q (q (q (w 0x103c60d8af70465 0x8ce17188b308d2 0xa6221dc2df15dd 0x2dac0c9863b0852) (w 0x11fe42f88a705c6 0x4c004800f057d 0xdd40d281ea8013 0x1674151400f80f6)) (q (w 0x12461bb8ce88027 0x10bc050821d1a75 0x127613c81e383c6 0x5440a780a50241) (w 0x183c1808a20814b 0x29344cf89368243 0xa4c38e8294829f 0xae415b879082a3))) (q (q (w 0xe2e141838a856f 0x18fc47b801d10f1 0x1bd4375869f0caa 0x59405e84c7112e) (w 0x25641f780f8803b 0xe2c0e1803f17ee 0xfc2dd8834807f 0x2f40b2849f0622)) (q (w 0x10e40a4846708c2 0x16ec1bc8790897b 0x223a25ec4bd0993 0xea225ec4bd0b76) (w 0x197c05243a9804a 0x53c4ac87530456 0xea2052c1ed0af2 0x252c4fe829919c2))))) (q (q (q (q (w 0x1d4c58f8afe8457 0x19021d4c6f50e1e 0x228449b8c9d0456 0x13861c5846708c2) (w 0xf4c1f882650f5d 0xb840f9867f003a 0x1624270849b0386 0xc441c58835110e)) (q (w 0x16ec0af84c9017a 0x15ac28c4265897a 0x7c443f87af037e 0x196c24f801d014a) (w 0x162423384611142 0x57c1c58835110e 0x233a052c4c9017a 0x126c2bd860300a2))) (q (q (w 0x13241888265014a 0x29625e85bb02be 0x25641f882e10cf9 0x126c2bb8bf70386) (w 0x16520e1c38b09c2 0x15d4392830312ca 0x138407c869b044a 0xe2c24d84bb0db2)) (q (w 0x119c230845f007e 0x29449842658012 0xcc444940a58b76 0x18840194303814a) (w 0x12e418e83d38686 0x140224dc303014a 0x1d3426f83cf0e12 0x1e3443b81f1044e)))) (q (q (q (w 0x70c52685bd0f5e 0xc4400e82e105b6 0x222c41c849f08e6 0x2f4233846102ca) (w 0x16fc42680011102 0x19cc01a401d8b12 0x29343c6874d0e12 0x137c23982e105b6)) (q (w 0x213443b846108ce 0x1e4c2df85bd0106 0x20e4440801d0d56 0x424d83090662) (w 0x224a00ec0a50606 0x29619880358b8a 0x20d44438311007d 0x2f4233846102ca))) (q (q (w 0xfe44780a51096 0x188c13285fb02f9 0x20d444384b9063a 0xfc25d888f08ce) (w 0x29442580bd02ca 0xfe00e83311126 0x25ac0ff82d70c85 0x5940c980511146)) (q (w 0x105424f8311017a 0x233c0c984b10ede 0x21fc28d8377017a 0x224c052884b007e) (w 0x19da01fc01d0662 0x1e3412387530eba 0xb8416d8a4d0f5e 0x74028c16508e6))))))) (q (q (q (q (q (q (w 0x119c2308835110e 0xfe01f80a51096 0xcc401ac0351095 0x5f608d8874814b) (w 0x21fc01f89f70f21 0x89e0b4898c8387 0x25c07782fd0895 0x29343d7825d0ede)) (q (w 0x11cc16c82e105b6 0x7422f8009106a 0x119c230803f0f22 0x45a01fc1c3014a) (w 0x16ec44040978576 0xfc0008331014b 0x25e07a8096822f 0x6cc31f83a9126d))) (q (q (w 0x65458e81dd0396 0x235a0caca4d0326 0xa3c18f8b450da6 0x29340ca82471652) (w 0x59405382e105b6 0x118402840a78326 0x16fc38a405188ce 0x70e198803f032b)) (q (w 0x1e4c445883900a1 0x16dc0ff40518b76 0xa320e5c1930cf2 0x97423987af04aa) (w 0x31c04b81690ee2 0x16ec2de887701fa 0x70c233846100a2 0x74198803f022e)))) (q (q (q (w 0xfe0548786803b 0x2f42028c6130c4d 0x1940eb866d0d36 0x2c1b3876304ba) (w 0x184c420819300a2 0x20fc3c085bd0ae2 0x1441a041178b7e 0x20fc2b8861317c2)) (q (w 0x59c41f41c38b7e 0x70c08b83090b7e 0x44e1718112822f 0xfe24682e3007d) (w 0x1e220b3c0a90f1d 0xfc0b3848b0152 0x212201fc48d05c6 0x16fc00f87810202))) (q (q (w 0x16ec3f887bf022e 0x18ca00fc01d08be 0x1dcc4a589fd0746 0x12ac34b80e301be) (w 0xc440548bdf0f56 0x1efc17181370cde 0x16ec3c285d9103e 0x11fa08bc01d003e)) (q (w 0x20cc34b85bd1296 0x5a43b2800105c6 0x20c0914137812e 0x45c09b80f50592) (w 0x7c00e85bb0f7e 0xb8c2eb8b76822f 0x134c26e8153091a 0x184c028800b0816))))) (q (q (q (q (w 0x4de22f81238ae2 0x1e3c0c489c30ed9 0x59e17181931756 0x1e3c0c4c3111119) (w 0x77607d87888387 0x12340ee80fb0385 0x62a07dc2e30002 0x4a44a588b306ca)) (q (w 0xcb463684470d2e 0x270c293893502ae 0x3ec17181c3017a 0x153446383aa81f7) (w 0x19bc1c581298d2a 0x97c0ab831117a2 0x209c3c4887d017a 0x175c00084e301f6))) (q (q (w 0xfc0b381aa81f7 0xfe17181c3017a 0xfc4368bab10f9 0x117c09b800101f6) (w 0x16ec3df846d08ca 0xfe08b801f003a 0xfc04bc16d012d 0x191429d403f822e)) (q (w 0x1a5434b88c71296 0xc443378bdf0716 0x20c42ed878f02ae 0xc4424040fb85c6) (w 0x3ec2de81010f0e 0x151409440fb85c6 0xc443378bdf0716 0x1e2443e80bd02ae)))) (q (q (q (w 0x42eb80fb104e 0x325207dc12305c6 0x5b416481238106 0x11b408b803f01f6) (w 0x7c2dd87bf08ca 0x325a00fc01d08be 0x3a4425403f810a 0x21600e801f10d2)) (q (w 0xc8c1a9876b0d2d 0x1dbc099825d0796 0x102c1b382d9030a 0x1e7c188894d0aba) (w 0x1e4401b82f900da 0x9a417740fb8c1a 0x1e7c4a6855d05ee 0x24306803705f2))) (q (q (w 0x25207dc0fb006f 0x25aa04ac25f07a2 0x29140be8c6f07a2 0x1c9404a887f06ee) (w 0x1a5c34d88c71296 0x20d41888bd10d2a 0x97c2f08791017a 0x21a404280fb111e)) (q (w 0x25600f845f003a 0x1f043b7817101a9 0x25640d4824504c6 0x35624684ad0372) (w 0x12ac39286e30d19 0x2f444ac869b089e 0x3544e1876f04c6 0x20d4443886908be)))))) (q (q (q (q (q (w 0xe9458741178622 0x45c2b5856d10fe 0x223c2f0879100da 0x74434808501f6) (w 0x25604a801f08be 0x84452683a110fd 0x252c48a82990ad6 0xe2c34a8697118e)) (q (w 0x1b4188866f17be 0xb8c3c880bd106a 0x224c042846d08ca 0x245208bc01f012a) (w 0xe2c34a8275118e 0x1b4188866f17be 0xb8c2328117111e 0x2f441a80951126))) (q (q (w 0x21600f8791010a 0x2563b7815b1669 0x61426b840b0371 0x7d409c41178c1a) (w 0x12404e81110132 0x44a04cc08b17f2 0xc74122827707ae 0x12404c8560813b)) (q (w 0x224c18e808b013a 0x175c18880ef012a 0x12bc0dc808d0816 0x45c44982e3091a) (w 0x21404acb8902da 0x7c22f801d10d2 0x16405882268133 0x2340778311091a)))) (q (q (q (w 0x21400e88690372 0x7c04c888f04be 0x7f40f48048813b 0x2ac0218c4d03ee) (w 0x27416c813d0282 0x117c042816d063a 0x22c256889b0132 0x7c00e88690372)) (q (w 0x10c03e839e8087 0x21400e886902da 0x2acc4814043803e 0x252c02c829105a2) (w 0x33bc50488ce80b3 0x10402c82e105b6 0x1a3442585dd08a6 0x20d444385e10b8a))) (q (q (w 0x15d434b81b90762 0x1a644dc865d0ae6 0x56c13189590ada 0x2c1c34a88c712d6) (w 0x223c18880430ede 0x74434848d0132 0x18742924041803e 0x5b418e80410087)) (q (w 0x26400e8869010a 0xadc0274041803e 0x6e4046804101fa 0x74434808502da) (w 0x760428b89003e 0x7e07e82b70245 0x1062df84a31005 0x11a440a404f803a))))) (q (q (q (q (w 0x13c19b8059900e 0x13e2c4801d0b76 0xbb203ec0591005 0x16fc03e40858ada) (w 0x11a4424408d803a 0x11a442140999122 0x240403a409d9102 0x1d63a987510caa)) (q (w 0xa5434081810d11 0x10ac03a8a3b0b62 0x21dc05e84df0326 0x5242b6884d1072) (w 0x14fc42040ab8872 0x127c2de80ab08d2 0x1e02055c001013a 0xc1c1c440ef92c2))) (q (q (w 0x20413c8179009a 0x11c20641118012 0x177c18a854904e6 0x2fdc34986e91202) (w 0xfdc1a5811391d6 0x10ac1a181110ee2 0x2742b685bd10ee 0x10e40a482c50002)) (q (w 0x2a6c16f84b68223 0x21045718545057a 0x22cc384871b0b7a 0x11a4651874b0e9a) (w 0x2742b681110bae 0x10e40a480990002 0x18fc0a8409d893e 0x3bc055809c8223)))) (q (q (q (w 0xb9c0c640998132 0x2ae2558936813b 0xb7c4b388c706ad 0x217c3dd864f146a) (w 0x218440f88630b7a 0x11b423285d70002 0x11e116804681df 0xaf454d82df0802)) (q (w 0x1c6c2de885f0916 0x1d3c45987090e4a 0x218c651874b0e9a 0x4430856d103e) (w 0x1cea08bc5d710ce 0x48e2a6871b0416 0xec64586610619 0x1c2c459871f0e9e))) (q (q (w 0x2964255833312ce 0x15140cc844506d2 0x12342de885f09be 0x218440f8863022e) (w 0x11b423285d70002 0x20fc3df886701de 0x16ec04685bf0132 0xd0c2ea404f809e)) (q (w 0x21e4566887e811b 0x19544b388c7005e 0x225c37a86e900b6 0x223c42580bd098e) (w 0x127204cc0090562 0xfdc3b787c102de 0x223c04c80ef87da 0x127c0ac80090562))))))))) (q (q (q (q (q (q (q (q (w 0x7440988690602 0x295c03d87c48133 0x45e00481bf005e 0x3bc2b68113098d) (w 0x223c443811710fe 0x262077c00910ea 0x13c2e287910b86 0x13c24f88688133)) (q (w 0xa0c2e080908227 0x1c9463782990b62 0x1bbc31f88a7118e 0x131c37a86eb0dd2) (w 0x152466f40918326 0x252c3698c6f0532 0x1ae43488ad70c9a 0x7404883ef1492))) (q (q (w 0x11842f08835110e 0x21d40c9888f08ce 0x44c2e18159017a 0x171442587910132) (w 0x2aaa048c04f10d2 0x4ac180827b0562 0x4842f940998012 0x9c443a80991a76)) (q (w 0x117c04883170256 0x212c1808791017a 0x13c40988690b8a 0x212a048c009003a) (w 0x2cbc44984690cae 0x266027809110d2 0x24f4089c1251619 0xb3c2258b310ca2)))) (q (q (q (w 0x117c04c82e901b2 0x24444984691096 0x13e004804f10d2 0x2142c88ab70289) (w 0x9bc17f40918ada 0x6941b2800f09e6 0x111c26a8c6d057e 0x5cc22f82b106ea)) (q (w 0x26600e8813025a 0xdf415f8bef08ad 0xecc5e98a570a12 0x26402740d9837e) (w 0xfb40488ba08133 0xac408b84d510fe 0x117c04c88750a8a 0x2f40b9888f0bae))) (q (q (w 0x224c3c880e91096 0x13c00e8813025a 0xcd40ec808e8123 0x4c52b8d3b065e) (w 0xd7c1ca807b0f8a 0x5cc29283750352 0x204c15881b9095a 0x26d2009c009003a)) (q (w 0xb7c1e78709045a 0xaf45d086cb0e9a 0x21fc3278ca30916 0x4c43a8545022e) (w 0x212c048848d0562 0x175c41a888701d2 0x204c0968893111e 0x362009c04f003a))))) (q (q (q (q (w 0x6cc055408f868e 0x18fc0ea809d01e2 0x25c42cb87290ce2 0x11b41f6806504c2) (w 0x13543b780bd08ca 0x15b42e489c31096 0x20d4443845f10fe 0x224c44780130f22)) (q (w 0x744098173025a 0x15d440c4091809e 0xec47780f08133 0x92c12b858f126e) (w 0x160c58740ab8bae 0x117c04888bd0a2a 0x13c00e881302e6 0x150c36d876e8123))) (q (q (w 0x175c4b88ba104c2 0x1ac27f40d98ada 0x2ac5b683cf0b6a 0x3452035c56d017a) (w 0x1ac2008293047a 0x1c9404e80f101b2 0x1d343a7863f0e12 0x21fc2b68a3b0ea6)) (q (w 0x10141af858318a2 0xec442580bd08ca 0x123425781b90b92 0x20d4443845f0122) (w 0x223c2eb80130f22 0x74409812d1126 0x11643b7406b809e 0x5cc22f89c309aa)))) (q (q (q (w 0x204c09688930a8a 0x2460c9888f003a 0x212c51a809915e5 0xb9c048848d01d2) (w 0x1ac43a87bb05be 0x1e4441a88870bae 0x74409812d1126 0x4e009888f009e)) (q (w 0x1ae00482b10641 0x186422f841115d9 0x13c00e88130026 0x296c1378d3a8027) (w 0x5cc0e080918012 0x13c0098617058a 0x16ec3df40ab8012 0x13c1828012824b))) (q (q (w 0x29640aa82028253 0x1114224836901ba 0x270c3af85bd1012 0x202c2df8803017a) (w 0x4ce22f88110002 0x2a6c3658c8b008d 0x16f44048545057a 0x1d3445987090e36)) (q (w 0x4cc2468ca30e96 0x20442b681290bae 0x2ac406877b1016 0x13c0098001003a) (w 0x2a2c5548970808f 0x29b40d440ab9092 0x4c30b817309ba 0xd82094c04f08be)))))) (q (q (q (q (q (w 0x2ab42de88090a8a 0x4405856d1386 0xc142df8803017a 0x2732099c77b1022) (w 0xc14099848d0a7e 0x11c094880b1022 0x13c0098001003a 0xc24019404788be)) (q (w 0x150c23881d68067 0x64c51b85a1048a 0x2e8c22183c48267 0x904121823b054e) (w 0x14ac099c133047e 0x1940748803017a 0x20241b3875f0066 0x102c26981290ef6))) (q (q (w 0x15c430980510016 0x4c00080470b7a 0x4e00e845f009e 0x74023c2d31025) (w 0x116c3cf404f8026 0x1f2028cbc10892 0xb1c00e85bf0b76 0x13c04b8013009e)) (q (w 0x28ec43f40138026 0x1ba404785af118e 0x127c50280ef16b6 0xac405e888f0026) (w 0xc042e2884b02b2 0x47200ec8690f22 0x21fc0ac888f0026 0x21d42a288b6809f)))) (q (q (q (w 0x223c04785d7093e 0x13c0ac82b10026 0x21a43c8801d1126 0xafc0de82a4803b) (w 0x88c53181a1059e 0x157c0988135025e 0x9b419d8d3b0256 0xc7418083170562)) (q (w 0x13e004801d04f6 0x1f624384790015 0x25e16f82e70ced 0x1692077c2b10545) (w 0x53c2b5844d135e 0x22e443f888511d2 0x20d44438875022e 0xb9c16f82b104f6))) (q (q (w 0x175c45b85431686 0x4760c3849f0026 0xb3c562830701dd 0x4742e4800f1096) (w 0x1ba446382b104f6 0x4c0ac849f140a 0x212c2e4811c801f 0x1ba4463800f017a)) (q (w 0x3e0ac8013140a 0xe7417483e3165d 0xe9c1b983c881df 0x4761f1807b06c6) (w 0x74027800f1125 0x130a007c8690f22 0xfcc34f89010db2 0x17bc45a87450e86))))) (q (q (q (q (w 0x224c43a82e30a8a 0x221c00985c50b92 0x204c4478165106a 0xc442c5401d90d2) (w 0x4a605e8165009f 0x204c009801d1096 0x764348791001e 0x112c065835d0225)) (q (w 0x47459882cf057e 0x2f402741138012 0x59400981131096 0x21a43c8801d1026) (w 0x564262400f801e 0x2b1c278848d1602 0x1a2c43f86fd0172 0x10e44eb81750e7e))) (q (q (w 0x109441a88870026 0x1a942e488750a8a 0x1bac39080ed012e 0x224c23e87bb0cd2) (w 0x172443a81930b8a 0x3c4348791110e 0x27a4637401d911e 0x442089c94b11ee)) (q (w 0x2d6c37a83150b6e 0x221c24f8a05158a 0x21a4009884b017a 0x5642f08791003a) (w 0xe1a088c79110d2 0x9fa08ec8750a8a 0x152c20f80e311ee 0x22643758611173e)))) (q (q (q (w 0x281403a88b716b6 0x4742718159093e 0x221c08888930bae 0x4c42580bd106a) (w 0x3c00e8869111e 0x4a443440758f22 0x1e4400e884b0026 0x64167401d80ea)) (q (w 0x22a43cf83591782 0x25c2be844d0d4a 0xc541f8890b126e 0x179c4b584c50a9e) (w 0x22cc46386f518de 0x192c32a894b114e 0x109441a88870c9a 0x262c17382df093e))) (q (q (w 0x1d600981930bae 0xf8c3288a63057d 0x11245e08051181e 0x40a028cb3101de) (w 0x2f3c02d876f00ea 0xd8c1b983ff071a 0x14406e82cf07c6 0x5642e2889301de)) (q (w 0x21a43c885c910ea 0x1d600e8589001e 0x1d2c0e98ad50c79 0x19740a540e38cd2) (w 0x74c04984550cce 0x18f401186a90b72 0x21ec454828b0a9e 0x252c453863b0176))))))) (q (q (q (q (q (q (w 0x1dbc26f819901c6 0x12445e7805b10fe 0xf341b983ff0792 0xb3c1f18363074e) (w 0x56424f805101ba 0x21d444981930bae 0x221c00985c90b8a 0x2e42128869106a)) (q (w 0x3c3c880750166 0x13f41b74023803a 0x10b421985e70b6e 0x2f44a588f71166) (w 0x21d4089858480a3 0x1d605e80130b86 0x175c375811300a1 0xeb417380bd140a))) (q (q (w 0x3c00980751126 0x212c434801d0b12 0x21d2007c7910046 0xdd45fd401d8b5a) (w 0xd4c43a85431416 0x10cc4eb85e70b6e 0x252c47b88b3085a 0x78a011c5d7017a)) (q (w 0x5543b782790826 0x5cc084810700b6 0x45a028c0090562 0x123451d887f011e) (w 0x2b2c28981a909aa 0x1d2c02880dd119a 0x5cc15880230c9a 0x223c009862d05b2)))) (q (q (q (w 0x1e44074884b017a 0x204c09688930bae 0x2b2c0054023801e 0x24102400b919a) (w 0x1d600482f080a3 0x27fa047c00914b5 0x2469d40938012 0x38e00483208177)) (q (w 0x12a077c00914c1 0x2417e404b8012 0x436004810c8207 0x702088c0091279) (w 0x2419f41178012 0xbe004802e823b 0x82094c00904d1 0x2420440218012))) (q (q (w 0x129425587368013 0x231c2cd8a3b0862 0x193432588f712ce 0x49c1d7412f8bae) (w 0x9ac043809b071a 0x104c56780170126 0x28b200bc173155e 0x1dbc2b2864d025e)) (q (w 0x641b2887f002e 0x2c15f811b01ba 0x175c557844718da 0x212c05e8173003a) (w 0x224c447879101d2 0x5e0078013025a 0x75406f81910c79 0x1dbc032856513d6))))) (q (q (q (q (w 0x150c2c783cb0116 0x22cc078809d0bce 0x1d2c32a86710c7e 0x21fc06c8ca30ea6) (w 0x13342c1835f18a2 0x123425781b90996 0x14942eb801d002e 0x20d4443801302e6)) (q (w 0x2f4447812d1126 0x1e4400780e91096 0x2ff200bc8130046 0xafc03d81eb162e) (w 0x5cc292401d830e 0x204c00b80238c32 0x28a44c74017801e 0x10c41aa8936810f))) (q (q (w 0x252c47b8d4319c2 0x12ac2d885b7118e 0x313c34a8697094a 0xc445ef80a90716) (w 0xfb45014093817a 0xcac1ca84f30d36 0x98c03d8365034a 0x111c636876f057e)) (q (w 0x21fc2b680d51386 0xdd42fc858318a2 0x1214447831100da 0x10c204dc017001e) (w 0x23dc3928a0b13c2 0x16bc34b869b1296 0x98c48d832b0b62 0x15b406a89c30ede)))) (q (q (q (w 0x2f400983a510fe 0x1e4400780e91096 0x2b242aa40a9802e 0xca206cc56d0b2e) (w 0x36443f80df86ee 0x1a5434d89670e4a 0x1dbc15f82630656 0x3664e1844718da)) (q (w 0x21fc1bb81bf0a19 0x36406a856b0ada 0xc4404d88750152 0x3c00b848500da) (w 0x5c4021409b911e 0x18dc34b82ab0ede 0x223c04d889305c6 0x2f400b831d0026))) (q (q (w 0x1e4400780e91096 0x3c24280368137 0xb8c04340378136 0xdc04dc893010f) (w 0xde3c880170026 0x29740d984d10861 0x314443f830f0b36 0x1c9467d85f90b06)) (q (w 0x259c463894b11ee 0xe2c34a86970d36 0x1784036831117a2 0x3a442580bd0026) (w 0x223c12f8791001e 0x2a62718037002e 0xb8c31c81530085 0x5c18e80131126)))))) (q (q (q (q (q (w 0x3c074884b017a 0x10e44780370f22 0x16c402f8d4319dd 0x26e46378a0903ae) (w 0x1a5c34c88c71296 0x24c5e882e10d2a 0x954036831107ca 0x10c05488750326)) (q (w 0x221c009888f04be 0x212c05e8017106a 0xdc3c8800f01d2 0x5c24280fa806f) (w 0x3c01b80e91096 0x4c3c880170136 0x5e49f896a801f 0x3a01bc047001d))) (q (q (w 0xfd40a7404386f2 0x15dc463890112d2 0x2c1c3d786950d3a 0xc4424f815f04ba) (w 0x1dbc081844a808f 0x11cc17082db008e 0x221c41a801301ea 0x21fc021800f10d2)) (q (w 0x5b400f4043806e 0x2200fc00f0086 0x6a4583876f038e 0xf6c565800b0d2a) (w 0x149430e831101ea 0xdc18e800f02da 0x7c43f888f0086 0x25435b85128013)))) (q (q (q (w 0x3c02180370012 0x263c47188dc8013 0x22005c2e30622 0x732004c00f13ee) (w 0x3e0ac856d093e 0x34bc3c3886d10e6 0x127c0ac81cc803f 0x10e05e800e806f)) (q (w 0x2460b98091022d 0x25616280938c2e 0x26e0cc88b30665 0x2102005c00b0f7d) (w 0x1e1a054c84502ea 0x117439c40d582ea 0x3662eb84df13ae 0x2204436841d13ad))) (q (q (w 0x213207dc001080e 0x2a2021c7930086 0x151404d40a9902e 0x7c04dc4df13ae) (w 0x10e40a480010bae 0x16f407d80430152 0x3ee2dd85bf0872 0x26a081c5bb07a5)) (q (w 0x2184435885f0bae 0x5242dd80fb0b7a 0x202207dc0010872 0x20342eb85bd0136) (w 0x16ec3df80951016 0x26e00080fb0972 0xf4c07dc5bb0011 0x4c004809b063a))))) (q (q (q (q (w 0x20604088ba822f 0x44218209145d 0x16f43b3411b8292 0xd4c04087690412) (w 0x2f414985b70862 0x1a7c0a480010556 0x1cfc48687450c7e 0x12e43df82e3131e)) (q (w 0x1e1a040c3430b76 0x46a097c00d0b7a 0x16ec25c87bf0102 0x16ec3df82e3025e) (w 0x26c08b84b901d2 0x20600480130872 0x2404083370205 0x176c31b8a888137))) (q (q (w 0x16ec3df884905c6 0x26c25c810381d2 0x4c040878f0f36 0x16fc42140818012) (w 0x64c2a283e9017a 0x22042de85d710da 0x26e00084070b76 0x16fc04d85bb0085)) (q (w 0xbcc00f40438f36 0x175c2de80a9017a 0x1e6c04d80010872 0x35200fc0430b7e) (w 0x31c2dd87930b7a 0x26c00f84390292 0x10e092801f8f36 0x21b404dc0bd05e5)))) (q (q (q (w 0x218407485bd1086 0xd4413340a98002 0x185c2fc817314da 0x2c6a06ac2f310be) (w 0x20fc420811782e6 0x175c15a80d5017a 0x200c04d880881ab 0x2a42de85bf01aa)) (q (w 0x7c02185d70f36 0x1e1c07f81e08087 0x1dec3c285bd077e 0x1e6c00f80430f12) (w 0x20400480010026 0x210c05e8112803f 0x21b40b2803d0b7e 0x10e40a480010f12))) (q (q (w 0xf612f85bd1942 0x29a021c5bf0011 0x44c1dd86eb0926 0x17842ed83870396) (w 0x21cc02184371092 0x21f441881650b7a 0x4009803d0f1e 0x10e400480810292)) (q (w 0x2a01ec01f063a 0x24040801301f6 0x219a005c01f007a 0x4c005878f0206) (w 0x2e01e8009003e 0x151414582890d15 0x202406c89d7001a 0x1802006c79b080e)))))))) (q (q (q (q (q (q (w 0xc4439c88c7021e 0x3417185d7131e 0xb1c07e86210052 0xb242dd808d0b7a) (w 0x340ba8806803f 0x16f440485bb102a 0x101c3cd80c70872 0x36163880d01fa)) (q (w 0x22014c2e30311 0x2eac052403d8b7a 0x34000887d10da 0xa7c34a4081803e) (w 0x202046c25f065a 0x26e006801f05d6 0x54c04682e30249 0x26c07a82bb09b2))) (q (q (w 0xf4040800d003e 0x23600980090016 0xb6c0b480470ed9 0xaec26c847305c2) (w 0x7c00680fd018e 0x5b426c400d9106 0x23400688670576 0x4c004800b0102)) (q (w 0x21c3df400b807a 0x210c6548880801b 0x15441898234803f 0x2b145ad85770af2) (w 0x56401b8c0d1172 0x10c40180bd093e 0xf84009803d1012 0x440585d70ffe)))) (q (q (q (w 0x2c2c483e7066e 0x19409940378012 0xd9c241875f1766 0x130405e85f9068a) (w 0x16f430988031012 0xdc40380e90822 0xcdc29585bb0002 0xde004800b0b12)) (q (w 0x5944268259009d 0x342dd85bf0662 0x242dd8013006e 0x1dec2dd805c801b) (w 0x227201bc589066e 0x1e141888999096a 0x17ac39c88c7006e 0x1dec3c985d705c6))) (q (q (w 0xcdc2dd8013001a 0x36004800b0b12 0x46406180cd0221 0xb2404180f5171a) (w 0x22ac0e282a48027 0x3d415d89231282 0x2c00680130002 0x11ac3f340098012)) (q (w 0x2e2eb849708c6 0x216c006c7051125 0x18ca01ec0090027 0x1954453858d1076) (w 0x1d2c1b684bf1492 0xaf426f8ba10ea6 0x221c41a887f1476 0x216c23184970bae))))) (q (q (q (q (w 0x1f02021c5450012 0xf6401786e917b2 0x212c2e484970562 0x11e004885b040e) (w 0x212c2e488750086 0x223c004885b040e 0x27240db84fa8087 0x198c01d873912ce)) (q (w 0x8bc5bd404f8d72 0x94418687230e3e 0x175c02781ef03da 0x13e232846d0ada) (w 0x18fc0788123126d 0x216a02ec03b0e8a 0x31da040c0090952 0x21e651874d11ce))) (q (q (w 0x1724425841b0102 0x1fda046c00910b6 0x13aa04dc36b094e 0x212052c3b9076a) (w 0x1dbc1fc842f060e 0x89403a804f0562 0x11bc36180bd00ba 0x216c44388350cea)) (q (w 0x137c05285d70012 0xaf2027c56d0a8a 0x1762eb836b094e 0x1d2c45389ab0b71) (w 0x1284228899b0916 0x151426f805d009e 0x2442d808d10ea 0x862027c5d71026)))) (q (q (q (w 0xe9415881bf0632 0x86c0f2408590fe 0x2ec19a8975015a 0x1f1403882a1054a) (w 0x6fc048802f00f6 0x5cc1d280090562 0x10c0278084805f 0x1e44447803d1026)) (q (w 0x106c25480868087 0x1c62e4884b009f 0x2941ea824b0075 0x1740c9844f0a82) (w 0x21d40b0854509be 0x20d443f856d011a 0x1784004885b110e 0x26d201dc5d7111e))) (q (q (w 0x1d44078809d0bd2 0x265c36e89d10c7e 0x13d444388350102 0x2442d841b017a) (w 0x1724425846508da 0x1d34473837a8103 0xf342b984a71216 0x1454425841b0102)) (q (w 0x223c004885b0b92 0xdc402f8cda8103 0x2424a885a80bf 0x804356848d00be) (w 0x27ac076876f03e6 0x11f433486d50e42 0xb9c00588690326 0x216c2a287bb05be)))))) (q (q (q (w 0x2e41a88870012 0x2644da824b06c1 0x20d4005884b017a 0xb9c16f8545110e) (w 0x22244ed400b8f76 0x1a8c45386d3146a 0x242c317874b118e 0xe5c2b984a712da)) (q (w 0x1eec16f82e70016 0x13d404088750a8a 0xf42eb80430076 0x216c4478791110e) (w 0xef4052400b8012 0x65c36a8ccc8077 0xa1442b8cb70456 0x1be4149829901f2))) (w 0x106c05e82e30062 0x18c39b0d6a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,16979255381),(2,123155570753623),(4,1761333),(5,9150666008039631880245),(6,16644014167),(7,34155954870292205447356436),(8,118206560108584),(9,16644751484),(10,123159664394264),(11,1720476222792384563),(13,7140255016105331658526279252738073),(14,72846082495373675332681768),(15,623991300856338407472222347289),(16,106115556081704),(17,1117025213840285889),(19,34714767686530264434085719270672340702952971157548),(20,4612194981814492110889),(21,12953264180),(22,10268893316),(23,614088083364360074825591857192),(24,11419241678048235239229715412050531309771534278681),(25,140754200436776),(26,16644014164),(27,9187563999786946699288),(28,51178016225478991900676069276831260692),(29,4169459612149284053069),(30,16644014133),(31,348489191426490146024691182704304222183444),(32,136905371582528),(34,32040113279997874037760032),(35,614088082072583533724455731225),(36,7674638256168252833927),(37,140750441873553),(38,8560118009300832550952),(39,4612194981815968768025),(40,12483674284),(41,828754151395762311),(42,14362550358),(43,8322211925),(44,9298167925025503092800),(46,4612194981816908308559),(51,210014103380027),(52,101165808427144),(53,132506252222504),(54,136349642924065),(55,8892371076208808493096),(56,74961849987904850547630105),(57,9335169526510873395360),(58,12953559214),(59,1012719580152844824450391343129),(61,9195003944),(62,14832804046),(65,10268778536),(71,1153027619828400288),(73,1121520015226896424),(74,136904298733608),(75,14610384314609596538926),(76,2535581008456939921866618655162412),(77,4501514517373711433807),(78,11363757328498583478292),(79,42540184500293999265374862395813830681),(81,1013422629388877957),(85,4868347821372853841544004621697065),(87,102814404739219),(90,15089819494548301324294),(93,12953575596),(96,12415565864),(98,4362502177),(99,548888),(100,10000425012),(103,10268876852),(105,1531277205459083332),(107,10000310324),(109,1265564827444174880),(111,1044962122244219013),(113,132506252222648),(116,15101255893),(118,911213334036886345598858813481),(119,132506252222617),(120,1387177408666705940),(121,136903559790678),(128,4612194981814492110873),(134,1044962121573073028),(139,616562148762744643301225062501),(142,9445746381771072995502),(144,1139543209829449873),(147,120409476784302),(148,132503634845736),(149,1139543211641413805),(150,16980385985),(151,616562147249845910278400024600),(157,1008889889078911009),(163,436896998315573313),(164,876630),(166,37782510954693660795650068),(167,63472786989191781178536261776373661740),(189,2535576056092209226105308012036140),(191,563000536795193397),(193,9150454343259219198084),(195,16175145000),(202,16711123028),(205,529896369865665727575628357657),(207,95118829191208),(209,90718635196456),(211,132506654990502),(214,1026915284114505781),(216,1026874044844417049),(220,1117016417613045964),(221,11745419304),(223,15503515688),(228,96718677764131257546309673),(232,959367886438342792),(237,138554371768461),(239,1720443783642538031),(242,8560118009300832780328),(243,1085480223091335304),(245,8560118009300698333224),(248,18611342099260499994968268333807779889),(252,13245325257006199382081),(253,633883637574033570398586331237),(259,4169401057656674099225),(262,114859759342613973703311405),(263,12986944728738264948768),(265,3579091736499086163988),(266,53332153114649),(268,1080991469421314214),(271,16980574422),(272,563009331411771440),(280,17614360282429496646496306924706144276),(281,69288544858817991858380675735959748652),(283,521333357602486624365884522174080256286769),(284,1387137824704372755),(292,32039855012066195602448388),(294,562997787881881622),(295,487303127007551872439725161050508020252712),(301,277332120254960645426268094510),(317,132504104607784),(319,462804790350093481308189430282135533568004),(320,382498151756759435198178190410558245904404),(323,131951395651636),(333,846777896022474804),(334,37782510954681564624494617),(340,12953526324),(342,12416393268),(343,1139533865390080096),(344,12953526312),(348,16711622696),(351,9798992004),(352,136902151184436),(353,188022595969049),(355,16711688345),(357,8855333472872239931528),(358,911231467481404650877782196265),(359,136353871487108),(362,1153058409375014952),(378,12685107252),(381,12953559092),(388,136905372803112),(396,127006546526383),(403,4501428926437111578646),(408,68725986828341),(411,16711688304),(417,16712015912),(418,136905372737576),(420,262474421489161483201370275844),(422,218259904036963),(423,131956026753228),(424,131956496638158),(428,1459212463857246212),(429,11954053171846933159940),(447,1080990918591529092),(448,549486988999794713),(449,8892344050210917417096),(450,3468379745757778149401),(455,529902414494705247877689942041),(456,1139534415010627648),(460,563017030140862529),(461,15053020595190753755202),(469,519972228317351984283084773371408185507884),(470,4612122914324513988633),(480,1860047125753815062),(481,1441214007527940121),(483,1085476375001964584),(494,37783433354950489970221076),(495,15100747816),(496,7517069376),(501,1121512865716142144),(513,1950081180317696017),(515,136896043286552),(519,114852565035850290759737397),(523,227055258755097),(524,68009161731797498180190272),(529,1540282755445891091),(531,209463072710681),(538,995364242964619324),(541,1711436584052023349),(543,6530710414176392298576),(569,53330676514869),(570,14362312790),(571,18135842833758628912242693),(573,37783433323410446352719904),(581,4612194981816908365884),(583,1445708812538994720),(593,16712081601),(601,16912449588),(626,4612194978517433884692),(643,138552828133500),(649,136354543149262),(655,37783101291041914310328400),(658,1153057859149947040),(666,4612194981814492069920),(670,2039860),(671,4612194981816908365865),(672,115154353777909426801123369),(683,28413151353713248545480726),(689,111234309995293603084910637),(713,4612122919274396745760),(721,15348082927576656674823),(724,77380144830941916288123055),(739,1876020),(741,1015860),(742,1744948),(744,846777894210412596),(764,15101255887),(770,19647332235236435579535368),(783,108210888641608759284252750),(786,1751936540138848260),(788,1121513967912951894),(789,1787965337157812228),(791,1751958533056086060),(792,1823994134176776196),(793,1842008532686258180),(799,3547445),(804,136353803935839),(810,3547417),(816,210014908588079),(824,3547433),(827,1783483730447679532),(833,29319919505397767626555414),(834,3209972179399069605907),(839,1261030437330010129),(847,3547457),(848,210015110225985),(850,3252549),(855,3252551),(860,14610298737421724516418),(866,14020088513050473963612),(869,4612194984565821653040),(871,3579082729299831734292),(873,15385071001762416369684),(888,4612100396326712680473),(894,3449189),(898,2072663),(901,3481959),(905,122113314174702018944639008),(906,136903425753172),(914,3481969),(917,1860053722890649650),(919,136903425425432),(922,309514329740872973494287368224),(926,107605761626495690282967060),(931,623994323171112632275012427829),(940,15385039458423552778281),(973,16107044928),(975,136354073264332),(978,136349710737540),(979,4612235513113841639501),(989,4612194980714644938793),(991,138555176222816),(994,1116972981131706408),(996,562997786539630617),(1006,959372835851280534),(1014,309515538777350548312283324457),(1015,136901613322264),(1017,138555176960124),(1019,36876406926329292692013126),(1021,136903559970902),(1038,29319919527907518755242016),(1080,7748182557097831983063236356816940),(1090,1720442134777831503),(1102,210015110283326),(1103,1540282755446382614),(1107,3416421),(1108,13134545706772720951337),(1110,1540284404713701401),(1112,3383639),(1113,3416445),(1116,37783433323428041827393568),(1121,1540282755446104086),(1122,1531274456680013844),(1123,3383679),(1130,864792294263562304),(1138,16980574295),(1139,3449175),(1142,176479804309566),(1145,463924643528040470),(1147,3416405),(1148,29319919527918515348176916),(1149,101709120864280),(1152,3514721),(1157,210015110414430),(1158,3449173),(1164,562997786539589664),(1165,4501500985682430394400),(1169,140754200436920),(1171,616558217244753934062461812777),(1179,262470492037476332793191841836),(1180,2072628),(1189,3416373),(1198,4612194981816908349520),(1199,3514709),(1201,15347907264650865221649),(1203,3383655),(1209,1441187618040913952),(1212,15237839329344845758551),(1219,51177326569086128661915355073256505350),(1223,208915598639164),(1226,562997786539532305),(1229,1720437186975457367),(1232,19647332181198188725927944),(1234,4612122915425703395350),(1235,12987070831177568526401),(1238,13134536697925339521029),(1242,2535563671855448907461402672087084),(1248,12618036868861837647879),(1249,123709958094993),(1256,3514711),(1259,1711436585461653596),(1261,13134568224770857803817),(1263,29319919527907518889558048),(1267,37783433354935644885319712),(1277,37783433354950489835978772),(1280,15385147558010427047996),(1287,14899929295),(1303,136903425556564),(1308,8892109854234201129096),(1309,1720442135448969310),(1314,14430027923),(1318,33551491928950896100589612),(1323,118209849376915),(1330,3579082729299831341076),(1335,101165808427141),(1342,1711436585126060123),(1350,1873620046371766342),(1354,210015110225982),(1355,563000536795193404),(1357,1612349146651205670),(1373,4612122919274463871008),(1383,936845490254913669),(1386,25636380731),(1389,13134644792563942072388),(1392,1711436585461653564),(1396,5111781310923520682971924176175264),(1403,1711436584052072507),(1411,1441187619047546897),(1412,4612122918174616682528),(1420,132506252386497),(1426,1013411081497002131),(1434,4501428928088392564768),(1440,1787965337627713540),(1459,139104865665236),(1480,309514329740872988338164072470),(1486,12544200348022960726041),(1489,9445818463007429894320),(1490,1603340847884836900),(1491,4612122917624860639254),(1493,4612194980714980483113),(1494,9187491980684071280800),(1512,175926222913561),(1521,990879889287708733),(1538,101165808427143),(1540,1013411081497002132),(1547,1139543212715376833),(1558,1720443784515035223),(1561,1153054010859290777),(1570,127008694296791),(1573,1585320401457225760),(1574,136349710721158),(1592,20771398479259925572409333558976823340),(1595,188022327492633),(1597,15089828501747556081668),(1599,828750302635253896),(1601,4612194981816908103728),(1604,10921328276723546267684),(1617,1720443784716410974),(1620,4612122914324849532953),(1636,10330568516986596392967),(1639,14094852772111974023247),(1640,14020088513049668321325),(1658,106115221520534),(1665,210013029638203),(1667,14610330271413866733609),(1702,1657386792527601711),(1712,14094969864054763257903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e4400487c910b5 0x2312005c00b007a 0x21a2021c84b017a 0xbe3c8802f008e) (w 0x172443a87bb0b92 0xd643528096808f 0x1cf44ed80ed0172 0x1bf43928047005e)) (q (w 0x1cfc3a086710c7e 0x21d42a286c50e8a 0x1e4444384250b92 0x18c31940478bae) (w 0x8640df8cc9039e 0x8bc39582850512 0xeac1128661069a 0x17ac49b86b90736))) (q (q (w 0x1d0c28a8ccf0876 0x195433888b1118e 0x1b44363895f10ea 0x27ec21685450a9a) (w 0x11c42580bd0836 0x216c3c88887106a 0x175c447800b0012 0x223a023c87f007a)) (q (w 0x1eec017c5c9005e 0xf42e48875111e 0x16cc2d1862a80bf 0x13b411c8d070172) (w 0xbc0c982cd0e7a 0x172443a805f05be 0x216c3c88887106a 0x18fc459887f0012)))) (q (q (q (w 0x1c9439f86fd0e8a 0x11c2a585e70e82 0xf42eb888f1026 0x2f41ee402f8016) (w 0x11c2a5802f1096 0x2c3c8800910b6 0x204c01e85d7111e 0x24213885a805f)) (q (w 0x17e5ce884a808f 0x172443a80470d89 0x105c36340478bae 0x11c42580bd085a) (w 0x216c3c8802f0842 0x223c01e800b0012 0x1e9c0128248805f 0x137c4ae8adb174a))) (q (q (w 0x10942e488750a8a 0x129c02185d7110e 0x231c48686fd1946 0x2442d87390e7e) (w 0x275c0388874804b 0xf40178791004a 0x223c004885b0016 0x21d42e4805e804b)) (q (w 0x1d2c47b88b313ae 0xbc01284211336 0x2c004885b0f22 0xf40bf888f007a) (w 0x2e004885b0016 0x142012c281020d 0x16a408e402f824e 0xb9c0a740438c32))))) (q (q (q (q (w 0xdac41a829715aa 0x12646258349033a 0x2e4004885b110e 0xb0c2118c4b0692) (w 0x231c37a88ad1186 0x192c32a894b1162 0x56407288870c9a 0x216c43f84990f22)) (q (w 0x11e43a80090026 0x6b40b7821d1471 0x16c03081eb0ede 0xd2400c80b9020a) (w 0x108c21e85af1172 0x39444388ad0586 0x61c24c879102b2 0xac442d887f04f6))) (q (q (w 0x21d400480131026 0x6600585c9008e 0x2b5452682e719a1 0x2e9c62585d7185a) (w 0x274445986e90ea2 0x21d400c86d51162 0x56407288350b92 0x216c43f84990f22)) (q (w 0x53200cc0090026 0x4c00c884b017a 0x216c24c879101ca 0x87409f40138012) (w 0x1f403a80bb015a 0xc6415082a50196 0x1ec3e280451096 0x6fc03781a703ca)))) (q (q (q (w 0x61c13d80130562 0x204c0058887106a 0x1e440ac800910b6 0x1c0c201876e8027) (w 0x150c05d8ba50242 0x662448c170256 0x2704461854f130d 0x229c45888a9174a)) (q (w 0x64c326864b1296 0x23cc45c839a808f 0x11c03b8ba70bae 0x64c34280191126) (w 0x212c2e4887509be 0x221c41a887f070a 0x56407288130016 0x2442d84990f22))) (q (q (w 0x77c12d40198026 0x192c06d88c70782 0x16942c0802e808f 0x2843cf808903b6) (w 0x9f40b781e7079a 0x16c3b7839b082a 0x11c085868f00ee 0x212c2e488751172)) (q (w 0x224c2eb8045174e 0x6427a87050a36 0x20d40ac84990026 0x204c0058589110e) (w 0x1e44004885b01ca 0x4c03588688027 0x2ea00cc00b1026 0x144402185ab0ab6)))))) (q (q (q (q (q (w 0x3c4438402f8c32 0x274431f8751013a 0x31dc23684650dba 0x3942eb84a90aae) (w 0x212c021c0bd0836 0x20d443f80191632 0x2c3c8800910b6 0x4c434812d1126)) (q (w 0x76c1c140199026 0x4245d1802f00b6 0x1b743b7865504fa 0x2f41c2889f02aa) (w 0x146c2548b191096 0x216c07284110032 0x2c30c87910012 0x204c0098869025a))) (q (q (w 0x4e0b280248017 0x224a00cc009043d 0x216c00580190f92 0x742005c7910012) (w 0x1f7200cc2b302d6 0x6403c80258f4a 0x244498b670033 0xbe409800b0566)) (q (w 0x212a023c2b30015 0x2432440518fba 0x96537802480b7 0x216c4d280191095) (w 0xbc023800b0012 0x11c40940199026 0x224c3ee8b66808f 0x17e00480dd0016)))) (q (q (q (w 0x1f72028c46900a1 0x112030c00b01ba 0x2274030884b0286 0x1442f58739118e) (w 0x20d424b805f0bae 0x2c004885b110e 0x11c00c80dd1026 0x22405d83388033)) (q (w 0x3440a0404784fa 0x83c262884b08be 0x227410b87511202 0xc1c05d83f702ba) (w 0x2ba4025833d0ede 0xb6425c861b0566 0x16c004885b111e 0x64017816b0bc2))) (q (q (w 0x92017c00b1026 0x11c05040258566 0x1dbc03f841504fa 0x94425804502ba) (w 0x216c44388350566 0x5ac01782d90012 0x6600588130032 0x175c12f88ed0391)) (q (w 0xcc40228034804b 0x216c443883502be 0x8ca00cc0190012 0x1bac11482530326) (w 0x83c4ef881d0e6a 0xbe02b82e308d2 0x189420786a306b5 0x2fc07588b31402))))) (q (q (q (q (w 0x84c5c886eb016e 0xb8c234815f134e 0xf7c005403580ae 0x204a023c01910d2) (w 0x60a028c893025a 0xacc6028a6f189a 0x87c44989951026 0x11c004885b02da)) (q (w 0x1dbc00c88690016 0x204c188802480b7 0xf425480690566 0x2442d8047111e) (w 0x21a402d817700fe 0x3132012c00b0032 0x1e9408a80b10072 0x8341228247159e))) (q (q (w 0x1a7c31f88b3064a 0x1a8418887530e96 0x175c077881305c6 0x5dc01280731126) (w 0x20d402d841300fe 0x11c004885b110e 0x2e00c88690016 0x203200cc19108ed)) (q (w 0x2022012c78b058e 0x1e0201cc787058e 0xd0c16a403d87d6 0x1543c140478c42) (w 0x1fec02b819480b7 0x2a02fc0090016 0xe3c42740618b7e 0x7e00f886080c7)))) (q (q (q (w 0x3a01ac4970069 0x4429805f08d2 0x24030883d017a 0x3e004884f0016) (w 0x192c37488e70035 0x125c61689790e9a 0x200c15a88430ada 0x17c00582070002)) (q (w 0x218200dc00f00c2 0x6c41f8001009e 0x18402f800b001e 0x22cc4eb827e801f) (w 0x1d2c1f9836d11ee 0x2dc05f851f0fee 0x139424b809b185a 0x11a420d85d70ada))) (q (q (w 0x18401e8025080e 0x17c063800900b6 0x2400780150016 0x2424b8062801f) (w 0x6e02f800f00c2 0xb8c00d848b145d 0x18400085e1003e 0x2c02f800f1952)) (q (w 0x175c04d80308037 0x1bc4232846d0836 0x6c40f8863107e 0x40048063003e) (w 0x3c03085e10016 0x1cbc005401b80be 0x5402d803500c2 0x3c00d80c70012))))))) (q (q (q (q (q (q (w 0x2a00dc79b001f 0x6c3a3831d008e 0x18402f85e110ce 0x1fb4439401f801e) (w 0x212400d801f0b7a 0x24007885910ce 0x3e030805f0016 0x6e00780950015)) (q (w 0x12341f684130155 0x185c0008bad09ba 0x136c2468926803f 0x6c00f835107fa) (w 0x210c40181730c2e 0x18402f800b0002 0x18a4049401b801e 0x3c0058009100a))) (q (q (w 0x404a880a803f 0x7c005800f009e 0x13200fc05f0036 0x12a41f68053087e) (w 0x31fc1c982bf0ada 0x5b453780830596 0x202c00f88fb0ef6 0x241a18095100a)) (q (w 0x3c02f800b0002 0x16f40fd8850803f 0x20140b986290c2e 0x2c000800910a6) (w 0x258a018c00f00be 0x1da42a281930da6 0x23c025886d048a 0x5cc30b82b50b7a)))) (q (q (q (w 0x2f402780011016 0x2c00f801b00be 0x101a00dc031001e 0x106200fc7ef022e) (w 0x7c3bd816d180a 0x6c3f785bd0072 0x6e007805f0016 0x4429810100bd)) (q (w 0x1543c1801b0016 0xf7c097401f8012 0x2c00f87c905c6 0x7e02f801b001e) (w 0x2eac00085bd10d9 0x2c00d801f0052 0x10c04a401b80be 0x2044000887d1062))) (q (q (w 0x216403088490f92 0x17c007801b0012 0xb4592401f8016 0xaec6028a6f057e) (w 0x6c00f878f02da 0x20f2007c00f0016 0x201200dc00900c2 0x3c2c48009066e)) (q (w 0xd14031401f8016 0x2c3fd800f003e 0xa600d84250012 0x14ac2de803f10a1) (w 0x7c17180630c26 0x6c21280bd0052 0x3c00580090ff6 0x2c020800e8037))))) (q (q (q (q (w 0x2c251800e803f 0xc2404f88068053 0xa400d8057001e 0x2c1a2800b003e) (w 0xae400b4029801e 0x37427b88c70e56 0x1b3c24b819b0d8e 0x202c2eb842d14ca)) (q (w 0x184c30a8059100e 0x15c20d80bd0052 0x4004801f0006 0x5e00d800f0016) (w 0x7e0058033001d 0x7c30380090fe5 0x6a00fc00b001e 0x5e00f80170f92))) (q (q (w 0x1d44196888503e1 0x110436e89d10d3e 0x2e405983490d06 0x11ac2c985d70026) (w 0xa7418582e31612 0x123c3894013892e 0x11ac63d839b0c62 0x164c00c80e101ce)) (q (w 0x59417180131612 0x18bc3604013892e 0xedc1fd82df05ce 0x58c2bc8577075a) (w 0x66c2eb89fb11f2 0x106c05e804508d2 0x202c3ff880300ae 0x184000800907c2)))) (q (q (q (w 0x162419b801b092e 0x1c5200cc00b001e 0x210c42288170026 0x125c00c8165005e) (w 0x3c2c4800b0002 0x4e030801b002e 0xe0018391055d 0x202c3ff80431005)) (q (w 0x3c2c48001066e 0xc283800b002e 0x184004801b0026 0x16ec3e485068007) (w 0x184005801b0012 0x2c39780038006 0xd4c069401380c2 0x4ec39f83c7121a))) (q (q (w 0x51c022898f06d2 0x1e2c063801508d2 0x162419b877b05c6 0x4c02b800b001e) (w 0xd14004800300b6 0x3a00bc00b001e 0x66001800b006e 0xc3c385bd0015)) (q (w 0xd243ac8a8c8037 0x11b4232842909a6 0x2dc20d805708be 0x184c2088a97017e) (w 0x5c1188019002a 0x1e2c3bd82e30036 0x15c06380010f12 0x24001805b0026)))))) (q (q (q (q (q (w 0x2c0078589066e 0x54c3f788d4802b 0xcdc00980c7008a 0x16c00780050b12) (w 0xc01280150012 0x11cc00240178016 0x15c00b82e3002a 0x24001805b0026)) (q (w 0xc3f78922800b 0x14007800b0c26 0xb8c21a8c32802f 0x16c0098057002e) (w 0x1430980090006 0xe0058015001e 0xc6a002c0f719e9 0x295c05782a30376))) (q (q (w 0x2e00189388013 0x171a007c0030b99 0x14d442940138006 0x600180c50002) (w 0x97c00180c51231 0x5e00182fa802b 0xaa200cc0030581 0xc14d401b8006)) (q (w 0x96001853c803f 0x172a014c00305e9 0xc2e8402d8006 0xc600181b0805f) (w 0x322019c0030965 0xc15640358006 0xe600180ce806f 0x35a01ec003050d)))) (q (q (q (w 0xc015403f8006 0x10600181a28057 0x302021c0030189 0xc0cf40458006) (w 0x460018010808f 0xafa001c0030041 0x1efc4494021807e 0x12e012884a807f)) (q (w 0x216a026c02510fd 0xac409405381e6 0x3c42540558f22 0x127c2348aba80b3) (w 0x10c00588930622 0x2e02c881310d2 0xf415f8041003d 0x10400282be807b))) (q (q (w 0x1600882b1008e 0x7c010c0350041 0x5c0088005800a 0xc00240178562) (w 0x21a401880168007 0x2c015879110b6 0x1812002c0250026 0x26d41cd82dd016a)) (q (w 0x12005c46d08ca 0x212a00bc89311ca 0x3c40985d70732 0x1e4200bc025002e) (w 0x85442540318056 0x5c002800f0062 0x944344005804a 0x6c0714005800a))))) (q (q (q (q (w 0x4c0128874802f 0xdc01c8c088063 0x1e4201ac00501ea 0xd602d8035004a) (w 0x4a40208029003d 0x76010801d057e 0x8400e80f70011 0x760088045000a)) (q (w 0x104428d80df0219 0xc9c08f8be2803f 0x123426584cf166a 0x8c4094029800a) (w 0xb3c00482be8047 0x260088021008a 0x76002806b0039 0x117c57b817b0bcd))) (q (q (w 0x227424684a509a6 0x1a5434b88c71166 0x1dbc12e8b071236 0x1441a852502e2) (w 0xe618885d708f6 0x1060028a0f0a25 0x179a005c0650015 0x12940058af718e2)) (q (w 0x15dc46388b3113a 0x1a5434b81b3036a 0x97458389a11236 0x1044e1876f00ca) (w 0x14074884b106a 0x2e18885d708f6 0x22c01480490041 0x19dc3b782451682)))) (q (q (q (w 0x25cc5838bd1135a 0x1d2c16e869f114e 0x133c3008b350ea6 0xe4005848d0372) (w 0x20d42eb847b0622 0x137c00280e91096 0x104400f887f0046 0x204c036801d000a)) (q (w 0x3f40188005002e 0x940a4802d006a 0x2c012885a8017 0x2c012888e8017) (w 0x1e441ef80048017 0x3c1c0884a803b 0x74006c00d0bae 0x1ac409401d8016))) (q (q (w 0x1a200ec005003a 0x5b43c8803700fe 0x204c00289950ede 0xcc00587910056) (w 0x7600e800b11ca 0x1400b800d1025 0x223c012801d0016 0x1c01e400b804a)) (q (w 0xc444f382d90012 0xc742c480450022 0x21d42a285d70086 0x9a003c0130016) (w 0x22cc392884b1a9a 0x1a5c34d80e911ee 0x11ec41a80050786 0x97c11085d70086)))))))) (q (q (q (q (w 0x2c43a8545000e 0xd40a4802d0026 0x2623a8007804a 0x320c16e82e5049d) (w 0x6bc150830713ce 0x15b426f81f91536 0x242eb854500a6 0x2154428800b008a)) (q (w 0x360098043000e 0x97c004800110b5 0x60058007001a 0xbc05185f9069d) (w 0x31141bb8a4506fe 0x1d40058589000a 0x9402840078632 0x204a004c001000a))) (q (q (w 0x114001800d804a 0x32001c0010022 0x19c4da400d8002 0x1c7c3a785631ac2) (w 0x1c1c4b3870b114e 0x175c074861f0096 0x137c005856d0a8a 0x1ae435780050062)) (q (w 0x12ac57089d70076 0x137c29f854114fa 0xc2a281490ada 0x9441a80310016) (w 0x1c02640038012 0xe006801b0006 0x2c42881170011 0x201442d801900a6)))) (q (q (q (w 0x4c00180050002 0x12e42e2803e8003 0x1400080571096 0x1b2c11b80548007) (w 0x12a4027848b1476 0x15142eb8835110e 0x21d4001800100ba 0x3c42580130016)) (q (w 0xc1268000800b 0xa9406e800f1096 0x1140df82a1060e 0x2a002c00510fe) (w 0x140018001002a 0x63c12b8c88800f 0x2a544858099060e 0x1d4457089d71a06))) (q (w 0x1b544e886711166 0x39444f801b0dba 0x12a400380551026 0x21d441a88870002) (w 0x212c00580050006 0x128013001e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h63 h64 h78 h91 h100 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4066,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1069 85),Z2045,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u100 Z186 100),Z4152,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1230,Z2369,Z3563⟩,⟨Z576,(R u78 Z1542 78),(R Z2620 u59 59),Z3782⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,Z2839,Z3929⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4086,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R Z3314 u127 127)⟩,⟨Z405,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u63 Z2394 63),Z3620⟩,⟨(R (R Z643 u5 5) u14 14),Z1609,Z2682,Z3827⟩,⟨Z921,(R u101 Z1891 101),Z2906,Z3990⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1168 85),(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨(R Z480 u14 14),Z1433,(R (R Z2456 u44 44) u64 64),Z3689⟩,⟨(R u78 Z723 78),Z1657,(R u101 (R u85 Z2742 85) 101),Z3877⟩,⟨(R u91 Z980 91),(R u101 Z1934 101),(R u122 (R u121 Z2976 121) 122),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z152,Z4134,Z152,Z152⟩,Z1201,Z2330,Z3500⟩,⟨Z516,Z1511,Z2511,Z3742⟩,⟨Z794,(R u100 Z1751 100),Z2796,Z3905⟩,⟨Z1034,(R u101 Z1986 101),Z3158,(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4071,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),(R u100 Z2050 100),Z3302⟩,⟨⟨(R u78 Z287 78),(R Z4157 u60 60),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1293,(R u78 Z2374 78),Z3569⟩,⟨(R (R Z589 u28 28) u44 44),(R u15 Z1556 15),(R (R Z2642 u113 113) u123 123),Z3787⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1854 100),Z2859,Z3933⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),Z2135,Z3319⟩,⟨(R u65 Z434 65),(R u91 Z1421 91),(R u63 (R u15 Z2401 15) 63),Z3641⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1630 u64 64),(R u100 Z2689 100),Z3832⟩,⟨Z932,(R u101 Z1896 101),Z2910,Z3996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1188,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3412⟩,⟨(R u78 Z491 78),Z1440,(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨(R u15 Z743 15),(R u37 (R u1 Z1672 1) 37),Z2766,Z3881⟩,⟨Z990,(R u101 Z1941 101),(R u122 (R u121 Z2980 121) 122),Z4017⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4138 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1215,Z2341,Z3509⟩,⟨(R u15 Z525 15),(R Z1521 u14 14),Z2560,Z3758⟩,⟨(R u78 Z814 78),Z1765,Z2804,Z3911⟩,⟨Z1040,(R u101 Z1997 101),(R (R Z3180 u58 58) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4075,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),(R u100 Z2054 100),Z3306⟩,⟨⟨(R Z296 u69 69),Z4163,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R u63 Z2385 63),Z3604⟩,⟨Z605,(R u63 (R u15 Z1563 15) 63),Z2674,Z3810⟩,⟨Z897,(R (R u100 Z1868 100) u108 108),(R (R Z2880 u52 52) u64 64),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4095,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R Z2142 u58 58),Z3325⟩,⟨Z459,(R u91 Z1425 91),(R (R Z2431 u79 79) u127 127),Z3649⟩,⟨(R u78 Z710 78),Z1637,(R u100 Z2693 100),Z3854⟩,⟨Z942,Z1905,(R u57 Z2925 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,(R u37 Z2281 37),Z3436⟩,⟨(R u78 Z498 78),Z1470,Z2481,Z3715⟩,⟨(R u15 Z749 15),(R u101 (R u65 Z1698 65) 101),Z2771,Z3885⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1960 37),(R u122 Z3093 122),Z4023⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4143,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1221,(R Z2353 u14 14),Z3515⟩,⟨(R u91 Z546 91),(R u78 Z1529 78),(R (R Z2567 u52 52) u58 58),Z3762⟩,⟨(R u78 Z818 78),(R Z1788 u36 36),Z2813,Z3916⟩,⟨(R u21 Z1052 21),Z2020,(R u122 Z3195 122),Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4082,Z35,Z35⟩,(R u85 Z1106 85),Z2061,Z3310⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1314 u28 28) u58 58),(R u15 Z2389 15),Z3616⟩,⟨(R Z615 u108 108),(R u91 Z1584 91),Z2678,Z3823⟩,⟨Z901,(R u37 Z1879 37),(R (R Z2885 u52 52) u64 64),Z3983⟩⟩,⟨⟨⟨Z88,Z4099,Z88,Z88⟩,(R u85 Z1157 85),Z2170,Z3333⟩,⟨Z473,(R u91 Z1429 91),Z2435,Z3665⟩,⟨(R u78 Z719 78),Z1653,(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨(R Z962 u27 27),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4007⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,Z1196,(R u101 Z2304 101),Z3446⟩,⟨(R u78 Z503 78),Z1500,Z2485,Z3721⟩,⟨(R u15 Z784 15),(R Z1734 u36 36),Z2790,Z3899⟩,⟨Z1018,(R u37 Z1970 37),(R u57 Z3111 57),Z4027⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4148,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1225,(R u78 Z2362 78),Z3524⟩,⟨(R u91 Z558 91),Z1537,(R (R Z2615 u52 52) u59 59),Z3775⟩,⟨Z822,(R u100 Z1800 100),(R u63 Z2824 63),Z3923⟩,⟨(R u85 Z1064 85),(R Z2033 u36 36),(R Z3208 u125 125),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4068,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),Z2046,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u100 Z187 100),Z4154,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1242 57),(R u78 Z2370 78),Z3564⟩,⟨(R Z586 u28 28),(R u78 Z1546 78),Z2630,Z3783⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1845 100),(R Z2853 u127 127),Z3930⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4087,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R u57 Z2080 57),(R Z3315 u127 127)⟩,⟨(R u1 Z408 1),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u15 Z2395 15),Z3632⟩,⟨(R u78 Z650 78),(R Z1627 u28 28),(R u100 Z2683 100),Z3828⟩,⟨Z923,(R u101 Z1892 101),Z2907,Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),Z2214,Z3351⟩,⟨(R u78 Z486 78),Z1437,(R (R Z2458 u44 44) u64 64),Z3690⟩,⟨(R u15 Z730 15),Z1658,Z2753,Z3878⟩,⟨(R u91 Z982 91),(R u101 Z1936 101),(R u122 (R u121 Z2977 121) 122),(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z155,Z4135,Z155,Z155⟩,Z1202,Z2332,Z3501⟩,⟨(R u15 Z517 15),Z1513,Z2541,Z3746⟩,⟨Z795,(R u100 Z1753 100),Z2798,Z3907⟩,⟨Z1036,(R u101 Z1987 101),Z3166,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),Z2051,Z3303⟩,⟨⟨(R u78 Z288 78),Z4158,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1294,(R u78 Z2375 78),Z3570⟩,⟨(R (R Z590 u28 28) u44 44),(R u63 Z1557 63),(R (R Z2644 u113 113) u123 123),Z3789⟩,⟨Z883,(R (R u100 Z1865 100) u108 108),Z2862,Z3934⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1132 21),(R (R Z2138 u44 44) u58 58),Z3321⟩,⟨(R u65 Z437 65),(R u91 Z1422 91),(R u63 (R u15 Z2402 15) 63),Z3642⟩,⟨(R u78 Z698 78),(R (R Z1631 u28 28) u64 64),(R u100 Z2690 100),Z3833⟩,⟨Z933,(R u101 Z1898 101),Z2911,Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4121 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1189,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3432⟩,⟨(R u78 Z492 78),Z1446,Z2464,Z3710⟩,⟨(R u15 Z746 15),(R u37 (R u1 Z1677 1) 37),Z2767,Z3882⟩,⟨Z992,Z1957,(R u122 (R u121 Z2981 121) 122),Z4019⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4139,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1216,Z2343,Z3510⟩,⟨(R u15 Z530 15),(R Z1524 u14 14),(R (R Z2562 u52 52) u58 58),Z3759⟩,⟨(R u78 Z815 78),Z1782,Z2806,Z3913⟩,⟨Z1041,(R u101 Z2000 101),(R (R Z3181 u58 58) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4076 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1085 21),(R u100 Z2055 100),Z3307⟩,⟨⟨(R u15 Z305 15),(R Z4165 u60 60),(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1311 u28 28) u58 58),(R u15 Z2386 15),Z3613⟩,⟨Z612,(R u63 (R u15 Z1569 15) 63),Z2675,Z3816⟩,⟨Z898,(R (R u100 Z1869 100) u108 108),(R (R Z2881 u52 52) u64 64),Z3938⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),Z3327⟩,⟨Z462,(R u91 Z1426 91),(R (R Z2432 u79 79) u127 127),Z3651⟩,⟨(R u78 Z711 78),Z1640,Z2695,Z3861⟩,⟨Z943,(R u37 Z1906 37),(R u57 Z2926 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1193,(R u37 Z2285 37),Z3437⟩,⟨Z499,(R u85 Z1481 85),(R Z2482 u108 108),Z3716⟩,⟨Z777,Z1712,Z2776,Z3886⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1961 37),Z3096,Z4024⟩⟩,⟨⟨⟨Z178,Z4144,Z178,Z178⟩,Z1222,(R Z2354 u14 14),Z3517⟩,⟨Z547,Z1530,(R Z2590 u113 113),Z3763⟩,⟨(R u78 Z819 78),(R u100 Z1796 100),(R u63 Z2814 63),Z3920⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2025,(R u122 Z3196 122),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1107 85),(R u57 Z2067 57),(R Z3311 u127 127)⟩,⟨Z401,(R Z1335 u89 89),(R u63 Z2390 63),Z3617⟩,⟨(R Z616 u108 108),(R (R Z1603 u79 79) u127 127),(R u100 Z2679 100),Z3824⟩,⟨Z902,(R u37 (R Z1888 u5 5) 37),Z2893,Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4100,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),(R (R Z2191 u44 44) u59 59),Z3335⟩,⟨Z474,(R u91 Z1430 91),Z2437,Z3666⟩,⟨(R u78 Z720 78),Z1654,(R u37 (R u21 Z2719 21) 37),Z3874⟩,⟨(R u91 Z967 91),(R u37 Z1911 37),(R u122 (R u121 Z2973 121) 122),Z4008⟩⟩,⟨⟨⟨Z141,(R Z4130 u60 60),Z141,Z141⟩,Z1197,(R u101 Z2317 101),Z3449⟩,⟨Z509,Z1501,(R Z2486 u108 108),Z3722⟩,⟨(R u15 Z785 15),(R Z1735 u36 36),Z2792,Z3900⟩,⟨Z1020,(R u37 Z1972 37),(R u57 Z3112 57),Z4028⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4149,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1226,(R u78 Z2365 78),Z3525⟩,⟨(R Z560 u79 79),(R u78 Z1538 78),(R (R Z2616 u52 52) u59 59),Z3776⟩,⟨Z823,(R u100 Z1801 100),(R u63 Z2826 63),Z3925⟩,⟨(R u85 Z1065 85),(R Z2034 u36 36),(R u63 Z3231 63),(R Z4047 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2048 100),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z188,Z4155,Z188,Z188⟩,(R u57 Z1245 57),(R u78 Z2371 78),Z3566⟩,⟨(R Z587 u44 44),Z1548,Z2639,Z3784⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1850 100),(R Z2856 u127 127),Z3931⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2117,Z3317⟩,⟨(R u1 Z417 1),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u63 (R u15 Z2398 15) 63),Z3635⟩,⟨(R u78 Z651 78),(R (R Z1628 u28 28) u64 64),(R u100 Z2685 100),Z3829⟩,⟨Z925,(R u101 Z1894 101),Z2908,Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3352⟩,⟨Z488,Z1438,(R Z2459 u64 64),Z3694⟩,⟨(R u15 Z734 15),Z1659,Z2764,Z3879⟩,⟨Z985,(R u101 Z1937 101),(R u122 (R u121 Z2978 121) 122),Z4013⟩⟩,⟨⟨⟨Z158,Z4136,Z158,Z158⟩,Z1205,Z2335,Z3506⟩,⟨(R u15 Z519 15),Z1515,Z2547,Z3747⟩,⟨Z796,(R u100 Z1754 100),Z2802,Z3909⟩,⟨Z1037,(R u101 Z1995 101),Z3178,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),Z2052,Z3304⟩,⟨⟨(R u78 Z291 78),Z4159,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1296,Z2382,Z3591⟩,⟨(R (R Z591 u28 28) u44 44),(R u15 Z1561 15),(R Z2645 u123 123),Z3791⟩,⟨Z894,(R (R u100 Z1866 100) u108 108),Z2869,Z3935⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4093,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R (R Z2140 u44 44) u58 58),Z3322⟩,⟨(R u65 Z443 65),(R u91 Z1423 91),Z2409,Z3644⟩,⟨(R u78 Z700 78),(R (R Z1632 u28 28) u64 64),Z2691,Z3835⟩,⟨Z934,(R u101 Z1901 101),(R u57 Z2923 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1190,Z2276,Z3433⟩,⟨(R u78 Z496 78),(R u21 Z1449 21),Z2469,Z3712⟩,⟨(R u15 Z747 15),(R u37 (R u1 Z1678 1) 37),Z2768,Z3883⟩,⟨Z995,Z1958,(R u122 (R u121 Z2982 121) 122),Z4020⟩⟩,⟨⟨⟨Z175,Z4141,Z175,Z175⟩,Z1217,Z2346,Z3512⟩,⟨(R u91 Z541 91),(R Z1525 u14 14),(R (R Z2563 u52 52) u58 58),Z3760⟩,⟨(R u78 Z816 78),Z1785,(R u63 Z2811 63),Z3914⟩,⟨(R u21 Z1044 21),Z2011,(R Z3183 u58 58),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4077,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),(R u100 Z2056 100),Z3308⟩,⟨(R u15 Z308 15),(R (R Z1312 u28 28) u58 58),Z2387,Z3614⟩,⟨(R Z613 u108 108),(R u63 (R u15 Z1573 15) 63),(R u100 Z2676 100),Z3817⟩,⟨Z899,(R (R u100 Z1870 100) u108 108),(R Z2883 u64 64),Z3981⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4097 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1145 21),Z2161,Z3328⟩,⟨Z463,(R u91 Z1427 91),(R (R Z2433 u79 79) u127 127),Z3661⟩,⟨(R u78 Z712 78),Z1641,Z2700,Z3866⟩,⟨Z946,(R u37 Z1907 37),(R u57 Z2927 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1194,(R u37 Z2294 37),Z3439⟩,⟨Z500,(R u85 Z1487 85),(R Z2483 u108 108),Z3718⟩,⟨(R u15 Z782 15),Z1729,Z2777,Z3895⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1962 37),(R (R Z3103 u108 108) u123 123),Z4025⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4145 u60 60),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1223,Z2358,Z3519⟩,⟨(R u91 Z548 91),(R u78 Z1532 78),Z2594,Z3764⟩,⟨Z820,(R u100 Z1797 100),(R u63 Z2815 63),Z3921⟩,⟨(R u85 Z1060 85),Z2026,(R u122 Z3201 122),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),(R u57 Z2070 57),(R Z3312 u127 127)⟩,⟨Z403,(R u91 Z1375 91),(R u15 Z2391 15),Z3618⟩,⟨(R Z617 u108 108),Z1606,Z2680,Z3825⟩,⟨Z903,(R u101 Z1889 101),Z2894,Z3987⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4114,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),(R (R Z2193 u44 44) u59 59),Z3337⟩,⟨Z475,Z1431,Z2444,Z3668⟩,⟨(R u78 Z721 78),Z1655,(R u37 (R u21 Z2720 21) 37),Z3875⟩,⟨(R u91 Z970 91),(R u37 Z1913 37),(R u122 (R u121 Z2974 121) 122),Z4009⟩⟩,⟨⟨⟨Z146,Z4131,Z146,Z146⟩,Z1199,(R (R Z2325 u105 105) u125 125),Z3460⟩,⟨Z512,Z1504,(R Z2487 u108 108),Z3724⟩,⟨(R u15 Z786 15),(R u100 Z1749 100),Z2793,Z3901⟩,⟨Z1021,(R u37 Z1974 37),(R u63 (R u57 Z3117 57) 63),Z4029⟩⟩,⟨⟨⟨Z184,Z4150,Z184,Z184⟩,Z1228,Z2367,Z3545⟩,⟨Z565,(R u78 Z1540 78),(R (R Z2618 u52 52) u59 59),Z3778⟩,⟨Z830,Z1808,Z2829,Z3926⟩,⟨(R u85 Z1066 85),(R u100 Z2042 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u100 Z2049 100),Z3301⟩,⟨⟨(R u78 Z284 78),(R Z4156 u60 60),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1288,(R u78 Z2373 78),Z3568⟩,⟨(R (R Z588 u28 28) u44 44),Z1553,(R (R Z2641 u113 113) u123 123),Z3786⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1851 100),(R Z2858 u127 127),Z3932⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4089,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),Z2122,Z3318⟩,⟨(R u1 Z421 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u63 Z2399 63),Z3639⟩,⟨(R u78 Z654 78),(R (R Z1629 u28 28) u64 64),(R u100 Z2687 100),Z3830⟩,⟨Z931,(R u101 Z1895 101),Z2909,Z3995⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,(R (R Z2218 u105 105) u108 108),Z3359⟩,⟨Z489,Z1439,(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨(R u15 Z736 15),(R u37 (R u1 Z1666 1) 37),Z2765,Z3880⟩,⟨Z989,(R u101 Z1940 101),(R u122 (R u121 Z2979 121) 122),Z4014⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4137,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1213,Z2340,Z3508⟩,⟨Z521,Z1518,Z2548,Z3756⟩,⟨Z797,Z1763,Z2803,Z3910⟩,⟨Z1039,(R u101 Z1996 101),(R (R Z3179 u58 58) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1081 21),Z2053,Z3305⟩,⟨⟨(R u78 Z293 78),(R Z4162 u60 60),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1305,Z2383,Z3598⟩,⟨Z593,(R u63 Z1562 63),(R (R Z2646 u113 113) u123 123),Z3792⟩,⟨Z896,(R u100 Z1867 100),Z2875,Z3936⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),Z3323⟩,⟨(R (R Z455 u89 89) u105 105),(R u91 Z1424 91),Z2413,Z3645⟩,⟨(R u78 Z701 78),Z1636,(R u100 Z2692 100),Z3840⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1191,(R u37 Z2278 37),Z3434⟩,⟨(R u78 Z497 78),(R u21 Z1456 21),Z2471,Z3713⟩,⟨(R u15 Z748 15),(R u101 (R u65 Z1692 65) 101),Z2770,Z3884⟩,⟨(R Z1010 u28 28),(R u37 Z1959 37),(R u122 Z3091 122),Z4021⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4142,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1219,(R Z2351 u14 14),Z3514⟩,⟨Z542,Z1527,(R (R Z2565 u52 52) u58 58),Z3761⟩,⟨(R u78 Z817 78),(R Z1787 u36 36),Z2812,(R Z3915 u60 60)⟩,⟨(R u21 Z1050 21),Z2019,(R (R Z3184 u58 58) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4081,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1105 85),Z2057,Z3309⟩,⟨Z333,(R Z1313 u58 58),(R u63 Z2388 63),Z3615⟩,⟨(R Z614 u108 108),(R u91 Z1580 91),Z2677,Z3820⟩,⟨Z900,(R u37 Z1873 37),(R (R Z2884 u52 52) u64 64),Z3982⟩⟩,⟨⟨⟨Z87,(R Z4098 u60 60),Z87,Z87⟩,(R u85 Z1156 85),(R (R Z2165 u105 105) u108 108),Z3331⟩,⟨Z469,(R u91 Z1428 91),(R (R Z2434 u79 79) u127 127),Z3663⟩,⟨(R u78 Z718 78),Z1642,(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨(R Z957 u27 27),(R u37 Z1908 37),(R u57 Z2928 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1195,Z2299,Z3445⟩,⟨(R u78 Z502 78),(R (R Z1496 u89 89) u125 125),(R Z2484 u108 108),Z3719⟩,⟨(R u15 Z783 15),Z1732,Z2778,Z3898⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1969 37),(R u63 (R u57 Z3106 57) 63),Z4026⟩⟩,⟨⟨⟨Z181,Z4146,Z181,Z181⟩,Z1224,(R u78 Z2359 78),Z3521⟩,⟨(R u91 Z554 91),(R u78 Z1536 78),Z2606,Z3769⟩,⟨Z821,(R u100 Z1799 100),(R u63 Z2823 63),Z3922⟩,⟨(R u85 Z1062 85),Z2031,(R u122 Z3202 122),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R u57 Z2074 57),(R Z3313 u127 127)⟩,⟨Z404,(R u91 (R Z1388 u89 89) 91),(R u63 (R u15 Z2392 15) 63),Z3619⟩,⟨Z618,Z1608,(R u100 Z2681 100),Z3826⟩,⟨Z920,(R u101 Z1890 101),Z2901,Z3988⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4115,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R (R Z2194 u44 44) u59 59),Z3339⟩,⟨Z479,Z1432,Z2450,Z3670⟩,⟨(R u78 Z722 78),Z1656,(R u101 (R u85 Z2736 85) 101),Z3876⟩,⟨(R u91 Z971 91),(R u101 Z1932 101),(R u122 (R u121 Z2975 121) 122),Z4010⟩⟩,⟨⟨⟨Z149,Z4133,Z149,Z149⟩,Z1200,Z2329,Z3467⟩,⟨(R u15 Z513 15),Z1507,(R u57 Z2490 57),Z3735⟩,⟨(R u15 Z787 15),(R u100 Z1750 100),Z2794,Z3903⟩,⟨Z1022,(R u101 Z1985 101),(R u63 (R u57 Z3118 57) 63),Z4030⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4151 u60 60),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1229,(R u78 Z2368 78),Z3546⟩,⟨Z566,Z1541,(R (R Z2619 u52 52) u59 59),Z3780⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2838,Z3927⟩,⟨(R u85 Z1068 85),(R u100 Z2043 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4065⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
