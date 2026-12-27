import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (lf 8707709976289488437388) (lf 8560226109437932765320) (lf 132506789404901)) (node (node (lf 95117487743109) (lf 105565330604086) (lf 95117487743109) (lf 95117487743109)) (lf 12148170899) (lf 62128917192721) (lf 1144045712428351662)) (node (lf 14496825480) (lf 139100906021045) (lf 123709622509769) (lf 139105067180221)) (node (lf 10847144912193109417990) (lf 46734412128261) (lf 140202833862871) (lf 3244315))) (node (node (node (lf 13221568645) (lf 98965710602256) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 6241755205) (lf 68727060930661)) (node (node (lf 2951695233922430500872) (lf 131954281152576) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 34638307581975) (lf 132505178579089) (lf 9445818464107209818288)) (node (lf 761917) (lf 11732417495893935570990) (lf 14967087323) (lf 69826371108926)) (node (lf 26940786663461) (lf 1026932878649892996) (lf 123709890896033) (lf 3195179))) (node (node (node (lf 10134610055) (lf 1638472) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 5436465223) (lf 139104396091565)) (node (node (lf 12013756563) (lf 138552693194836) (lf 12013756563) (lf 12013756563)) (lf 8254890043) (lf 14295916691) (lf 2056371)) (node (lf 29139809902597) (lf 1581121) (lf 6510321749) (lf 141304224686273)) (node (lf 8560081976655523119240) (lf 113812943986823) (lf 55531981545509) (lf 3309887))) (node (node (node (lf 9731907719) (lf 125355600674856) (lf 9731907719) (lf 9731907719)) (lf 132504104607917) (lf 13893165199) (lf 13503521126143398363182)) (node (node (lf 14429642899) (lf 139653278580836) (lf 14429642899) (lf 14429642899)) (lf 68723839311931) (lf 52232641372183) (lf 8523833403)) (node (lf 125905692565637) (lf 141300197728417) (lf 1135030266232520908) (lf 3350935)) (node (lf 7315267629) (lf 44535120437257) (lf 61029808365607) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 647245) (lf 132506789404841)) (node (node (lf 1216014783430647814) (lf 123157516910646) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 837769598330101906) (lf 101553901350691461298487312) (lf 62129856716849)) (node (lf 14631002258) (lf 139100905971885) (lf 15101272277) (lf 1153060609606910172)) (node (lf 100616656707719) (lf 11953940565911115702276) (lf 1008928926708973774) (lf 3244321))) (node (node (node (lf 882795696314450053) (lf 116557896908816) (lf 882795696314450053) (lf 882795696314450053)) (lf 16040452239) (lf 7315496973) (lf 68727060930605)) (node (node (lf 7674566190327676371080) (lf 117661166649416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34088551759894) (lf 132506252353681) (lf 1007699)) (node (lf 6509830161) (lf 11732696719620923899950) (lf 16846151899) (lf 9445881521099734106302)) (node (lf 216195324652584968) (lf 56630151028807) (lf 9445746397716005191840) (lf 3326251))) (node (node (node (lf 13356032135) (lf 1867876) (lf 13356032135) (lf 13356032135)) (lf 62126769446929) (lf 7449731143) (lf 130307497500845)) (node (node (lf 5704687635) (lf 126458199326806) (lf 5704687635) (lf 5704687635)) (lf 8254873627) (lf 1744981) (lf 1126035161941164210)) (node (lf 55528894341157) (lf 292768064666468384) (lf 68725718556749) (lf 1157564759124345024)) (node (lf 385069) (lf 127008023109831) (lf 55531914428452) (lf 3227973))) (node (node (node (lf 110512261111943) (lf 139649252048936) (lf 110512261111943) (lf 110512261111943)) (lf 132503030800529) (lf 8781650092566125265038) (lf 132507192058063)) (node (node (lf 118209782145171) (lf 138554572243056) (lf 118209782145171) (lf 118209782145171)) (lf 35738221977645) (lf 51682885550102) (lf 16980599003)) (node (lf 1026919682631049348) (lf 1153027620231151776) (lf 69825498701915) (lf 3326217)) (node (lf 7315365933) (lf 43985364631560) (lf 60480052543526) (lf 3293521)))) (node (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (lf 4228243471) (lf 1695949) (lf 128108474212521)) (node (node (lf 113811198697607) (lf 138550679928886) (lf 113811198697607) (lf 113811198697607)) (lf 12617949362) (lf 132506252353743) (lf 508967238280806448)) (node (lf 221197) (lf 1564735) (lf 1794139) (lf 1153060608667254972)) (node (lf 127005875364007) (lf 125908377215173) (lf 53332690051153) (lf 3260709))) (node (node (node (lf 4764803079) (lf 126453501706256) (lf 4764803079) (lf 4764803079)) (lf 26941189333009) (lf 14027432077) (lf 68726792233005)) (node (node (lf 7674638256168252833928) (lf 131954818023496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1107989974220161190) (lf 1728595) (lf 679987)) (node (lf 12953329809) (lf 106115691372719) (lf 53332555817045) (lf 9408965512754617893054)) (node (lf 97318121824421) (lf 56629748359175) (lf 1859683) (lf 3326257))) (node (node (node (lf 40133315338247) (lf 2080894) (lf 40133315338247) (lf 40133315338247)) (lf 132503030849705) (lf 7449731087) (lf 1957999)) (node (node (lf 5704687621) (lf 125359358771296) (lf 5704687621) (lf 5704687621)) (lf 12685107355) (lf 990910679573217476) (lf 16577781975)) (node (lf 99517413531813) (lf 35738154827808) (lf 123709890978005) (lf 3187075)) (node (lf 1433773) (lf 1035945575865450695) (lf 130307497435301) (lf 3211591))) (node (node (node (lf 13490004101) (lf 116560312827956) (lf 13490004101) (lf 13490004101)) (lf 3691421747) (lf 62128917192783) (lf 132507191861423)) (node (lf 14563942551) (lf 68723839311917) (lf 8191327264458147414166) (lf 16846119099)) (node (lf 56628003282983) (lf 1613893) (lf 69825364451415) (lf 3293455)) (node (lf 12685025453) (lf 128106595147973) (lf 128108608413863) (lf 3318163)))) (node (node (node (node (lf 565253) (lf 3309947) (lf 565253) (lf 565253)) (lf 11879702695) (lf 1679437) (lf 1049465172316979368)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 132505178579145) (lf 132507057660081)) (node (lf 761889) (lf 69823350956087) (lf 8255168603) (lf 69826438225983)) (node (lf 1035927981531660455) (lf 117111747289221) (lf 53332622934048) (lf 3227943))) (node (node (node (lf 2582715319200744800263) (lf 1376296) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 35737416605737) (lf 15906611405) (lf 139104396091621)) (node (node (lf 3422740499) (lf 123159530176596) (lf 3422740499) (lf 3422740499)) (lf 9076653868811560468630) (lf 6107619411) (lf 2023635)) (node (lf 123158188531856) (lf 140200551833775) (lf 6241869909) (lf 141304358904033)) (node (lf 128104984289445) (lf 12027736546106405347334) (lf 15436906723) (lf 3326259))) (node (node (node (lf 40134926016521) (lf 109962437656616) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766697) (lf 16040730831) (lf 69826572574799)) (node (node (lf 47832446984199) (lf 139653010145376) (lf 47832446984199) (lf 47832446984199)) (lf 9224227824150620029082) (lf 120960776315076) (lf 8523849851)) (node (lf 125906229469349) (lf 106115691323553) (lf 139103322218709) (lf 3260675)) (node (lf 1417261) (lf 1646665) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 126455917625396) (lf 110512261177481) (lf 110512261177481)) (lf 3691405331) (lf 62128917192781) (lf 140203773255855)) (node (lf 118757994446984) (lf 8389107765) (lf 9076798001593970114710) (lf 68727664902204)) (node (lf 56628540203047) (lf 55531042054213) (lf 12913288357382577635406) (lf 3227927)) (node (lf 15906218149) (lf 128106595131529) (lf 8781695141208057757862) (lf 3228003))))) (node (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (lf 1433647) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 112161729937549) (lf 109963377180726) (lf 112161729937549) (lf 112161729937549)) (lf 12550856883) (lf 101553901350691461298487368) (lf 1974385)) (node (lf 1270064576834265106) (lf 106115557138605) (lf 15101272279) (lf 141304224653501)) (node (lf 100617059377319) (lf 55531042021381) (lf 140202833862863) (lf 3277083))) (node (node (node (lf 11074117765) (lf 100065222246416) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 7315497029) (lf 62129722662989)) (node (node (lf 2951695242168969052172) (lf 138551351017536) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 34088551858214) (lf 132506252353737) (lf 9445818464106941382832)) (node (lf 414364153214615564) (lf 96114251527134608856891438) (lf 16846135515) (lf 141304358756543)) (node (lf 22542605918217) (lf 1026937276964839556) (lf 141302345474209) (lf 3244331))) (node (node (node (lf 11208351879) (lf 1736788) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 6376005711) (lf 132507057627309)) (node (node (lf 945853788618670227) (lf 139652204838996) (lf 945853788618670227) (lf 945853788618670227)) (lf 4228341811) (lf 14698602707) (lf 1859795)) (node (lf 55528894308389) (lf 35738356260897) (lf 68725987057741) (lf 141304224555201)) (node (lf 1044928033423917192) (lf 127008023060679) (lf 59930162274341) (lf 3326271))) (node (node (node (lf 110510650499207) (lf 126455112319016) (lf 110510650499207) (lf 110510650499207)) (lf 132503030833297) (lf 16040845519) (lf 13503584177088541343790)) (node (node (lf 12282159239) (lf 131956831289446) (lf 12282159239) (lf 12282159239)) (lf 4094124085) (lf 51682885648454) (lf 8255135803)) (node (lf 125906229436549) (lf 141300197630113) (lf 1135028616763703500) (lf 3178761)) (node (lf 4094009381) (lf 43985364631620) (lf 56631493189671) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 745549) (lf 128108608430249)) (node (node (lf 96216999387271) (lf 125356540198966) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 123709085573321) (lf 62129722499121)) (node (lf 14631256219) (lf 864795044787683500) (lf 14564368585) (lf 1153060609606910140)) (node (lf 127005875314855) (lf 117111747322053) (lf 1144037465621479630) (lf 3178789))) (node (node (node (lf 1105927) (lf 117657408552976) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 14027432133) (lf 62129722466349)) (node (node (lf 7674638247921714299016) (lf 123158724870216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617327796375) (lf 8265082710607389065360) (lf 1007667)) (node (lf 6510092321) (lf 11732696719070832541742) (lf 16846119067) (lf 9445881521099733975230)) (node (lf 22542538801160) (lf 43435608825863) (lf 9445746397716005126304) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 1884262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91882494582086001678942224) (lf 5302181903) (lf 1080994217999302828)) (node (node (lf 434181) (lf 131955757547606) (lf 434181) (lf 434181)) (lf 4501284810151336230938) (lf 6241820741) (lf 17114783975)) (node (lf 10773132750418941878276) (lf 35738289143856) (lf 6241820749) (lf 1157564758318907584)) (node (lf 483373) (lf 118211393151111) (lf 59380406452260) (lf 3293509))) (node (node (node (lf 9731907717) (lf 100067638165556) (lf 9731907717) (lf 9731907717)) (lf 132504104607889) (lf 1712209) (lf 132507192058031)) (node (node (lf 118209782145159) (lf 139654083887216) (lf 118209782145159) (lf 118209782145159)) (lf 4362575925) (lf 122610110881943) (lf 16980598971)) (node (lf 1368103) (lf 9445602264933595480224) (lf 53332690001999) (lf 3326221)) (node (lf 7315234829) (lf 43985364615176) (lf 56631426072614) (lf 3342673)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 1794253) (lf 132506789159081)) (node (node (lf 95667176464518) (lf 139650191573046) (lf 95667176464518) (lf 95667176464518)) (lf 12148162724) (lf 123709085573265) (lf 62129789599792)) (node (lf 499739) (lf 35738356244535) (lf 6376104027) (lf 2089087)) (node (lf 127005338427527) (lf 117111478853765) (lf 53332689952801) (lf 3309861))) (node (node (node (lf 2617434119) (lf 131951059927056) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 14832738501) (lf 13429734148748914294828)) (node (node (lf 1204243) (lf 138551887888456) (lf 1204243) (lf 1204243)) (lf 1107989974220161174) (lf 5839167571) (lf 67076786634802)) (node (lf 15100813457) (lf 140200686117047) (lf 68725987057755) (lf 141304359002353)) (node (lf 92919941079177) (lf 56630687948871) (lf 6913040483) (lf 3227955))) (node (node (node (lf 40134925950983) (lf 98967321215016) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783057) (lf 4058707078566841466894) (lf 69826572574823)) (node (node (lf 1243039680132431876) (lf 126458870415456) (lf 1243039680132431876) (lf 1243039680132431876)) (lf 16845873339) (lf 120960776315090) (lf 16577781943)) (node (lf 95119098552453) (lf 106115691421873) (lf 139103322218715) (lf 3195139)) (node (lf 1532077) (lf 963883583378350214) (lf 1062977070778040516) (lf 3227975))) (node (node (node (lf 110512261111941) (lf 117659824472116) (lf 110512261111941) (lf 110512261111941)) (lf 3959857203) (lf 53331750412305) (lf 140203773452495)) (node (lf 14563860617) (lf 8389140541) (lf 9076798002144061571222) (lf 2072701)) (node (lf 30239321546759) (lf 46734412161093) (lf 69825364418639) (lf 3326229)) (node (lf 15906250925) (lf 114912455614601) (lf 131407143297191) (lf 3342687)))) (node (node (node (node (lf 4630814725) (lf 3342715) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 5436448837) (lf 1080992019110232232)) (node (node (lf 26940249612297) (lf 123158187999296) (lf 26940249612297) (lf 26940249612297)) (lf 34638307680295) (lf 114912724066449) (lf 9445818464107210014928)) (node (lf 6241624097) (lf 69823350956079) (lf 6376087579) (lf 69827176546398)) (node (lf 1035923583082487942) (lf 125907840311429) (lf 53332622835744) (lf 3309863))) (node (node (node (lf 10134560903) (lf 1474612) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 14832738445) (lf 132507057823949)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 5839151123) (lf 2023603)) (node (lf 1351717) (lf 864796144299327662) (lf 8389369947) (lf 141304358904001)) (node (lf 128104447385737) (lf 12027736550504854511622) (lf 1876069) (lf 3162431))) (node (node (node (lf 9740061023700435124228) (lf 116559507521576) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318390276241) (lf 14027448463) (lf 69826572574767)) (node (node (lf 1252030384766599174) (lf 126459138850916) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 1548349) (lf 1761367) (lf 8389615707)) (node (lf 125905424130181) (lf 141300197744801) (lf 139103322218701) (lf 3293443)) (node (lf 3288703013) (lf 44535120453701) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 13490266249) (lf 131953475846196) (lf 13490266249) (lf 13490266249)) (lf 11289668611578937106450) (lf 62128917192777) (lf 1144046262788341966)) (node (lf 14496825494) (lf 8389107757) (lf 123709622509781) (lf 68727664771132)) (node (lf 56628540137479) (lf 46734143692805) (lf 123710025195735) (lf 3277079)) (node (lf 12684992653) (lf 128107668971721) (lf 9076843046387410583718) (lf 3309923))))) (node (node (node (node (node (lf 141838207991812) (lf 3162479) (lf 141838207991812) (lf 141838207991812)) (lf 3288719399) (lf 8560262142083443769480) (lf 128108608659625)) (node (node (lf 112161729912964) (lf 116560447045686) (lf 112161729912964) (lf 112161729912964)) (lf 12282388627) (lf 101553310987325458780586000) (lf 62129856946257)) (node (lf 120409073868947) (lf 139101174472885) (lf 14564384969) (lf 141304224522429)) (node (lf 96218610196615) (lf 11953868503918762827780) (lf 140202699612375) (lf 3326235))) (node (node (node (lf 13221601413) (lf 105562780467216) (lf 13221601413) (lf 13221601413)) (lf 12819226767) (lf 5167947789) (lf 62129722662957)) (node (node (lf 114910844690577) (lf 139650862661696) (lf 114910844690577) (lf 114910844690577)) (lf 34088551858198) (lf 123709085524113) (lf 9445818463007429755056)) (node (lf 1318945) (lf 11732696719620923932726) (lf 14832853147) (lf 140203773386943)) (node (lf 26940786663433) (lf 1630279) (lf 9445746397716005191888) (lf 3260715))) (node (node (node (lf 11208417415) (lf 1753174) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 7449747535) (lf 139104127590605)) (node (node (lf 434195) (lf 123159664394326) (lf 434195) (lf 434195)) (lf 4228341787) (lf 14430134419) (lf 1859763)) (node (lf 55528088969221) (lf 35738356162593) (lf 6510321741) (lf 141303419248833)) (node (lf 1044931881915957384) (lf 118210990497927) (lf 59380406698052) (lf 3350935))) (node (node (node (lf 11342520455) (lf 131952670539816) (lf 11342520455) (lf 11342520455)) (lf 106114751733905) (lf 14966972559) (lf 13503584176538181550126)) (node (node (lf 14429642887) (lf 138553901154406) (lf 14429642887) (lf 14429642887)) (lf 68723570860085) (lf 51682885648406) (lf 13946306041455445753914)) (node (lf 810742502202318980) (lf 869299194305052832) (lf 1826911) (lf 3211529)) (node (lf 3020201997) (lf 360328107062231048) (lf 61029808136231) (lf 3342667)))) (node (node (node (node (lf 9798992004) (lf 3309935) (lf 9798992004) (lf 9798992004)) (lf 3154436111) (lf 745551) (lf 132506789388489)) (node (node (lf 113809185431687) (lf 126456051843126) (lf 113809185431687) (lf 113809185431687)) (lf 32988906012708) (lf 132505178595529) (lf 62129789829200)) (node (lf 270363) (lf 1135012671898730668) (lf 15101272265) (lf 1153060609606779068)) (node (lf 127004935774343) (lf 125907840344261) (lf 1144036915530088654) (lf 3195173))) (node (node (node (lf 1543577607) (lf 123154966773776) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 14832771277) (lf 68726792429645)) (node (node (lf 7674638256168252850316) (lf 125357748158536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105015642742935) (lf 8855378520966094717072) (lf 811091)) (node (lf 53330676293649) (lf 106115691405495) (lf 9224371956933029675162) (lf 9445881521099197104318)) (node (lf 26391030841352) (lf 56630687899719) (lf 9445746397715736690848) (lf 3211569))) (node (node (node (lf 1122313) (lf 1966192) (lf 1122313) (lf 1122313)) (lf 91882494649641645491191824) (lf 7449862223) (lf 1135039063399170220)) (node (node (lf 696325) (lf 138552827412566) (lf 696325) (lf 696325)) (lf 12819341499) (lf 50583239802948) (lf 17114783959)) (node (lf 10773348923201055662084) (lf 35738289143840) (lf 8389369941) (lf 1157563658807279808)) (node (lf 483375) (lf 127007486173319) (lf 130307766132901) (lf 3342661))) (node (node (node (lf 110510650499205) (lf 105565196386356) (lf 110510650499205) (lf 110510650499205)) (lf 8855234388183685070992) (lf 53331750412361) (lf 140203907735759)) (node (node (lf 963870385950048390) (lf 139654889193596) (lf 963870385950048390) (lf 963870385950048390)) (lf 68723839311925) (lf 119311441649815) (lf 17114816731)) (node (lf 30239724216359) (lf 1153027620231053472) (lf 69825498701911) (lf 3211535)) (node (lf 3984766962290204639244) (lf 114912455614661) (lf 60480052314150) (lf 3211615)))) (node (node (node (node (lf 4630585349) (lf 3195259) (lf 4630585349) (lf 4630585349)) (lf 7449468943) (lf 1794255) (lf 1080992019110461640)) (node (node (lf 113259362508934) (lf 109964048269376) (lf 113259362508934) (lf 113259362508934)) (lf 103366241173668) (lf 132505178595473) (lf 62129655382064)) (node (lf 761883) (lf 69823350956091) (lf 6241869907) (lf 69827243663455)) (node (lf 127005875298439) (lf 125907571875973) (lf 53332622934096) (lf 3326245))) (node (node (node (lf 4764917767) (lf 138548129792016) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 15906480325) (lf 13429788193594314162220)) (node (node (lf 188435) (lf 139651399532616) (lf 188435) (lf 188435)) (lf 1107986125593821334) (lf 6107603027) (lf 2056439)) (node (lf 15101075617) (lf 140200686117039) (lf 6510321755) (lf 141304359002337)) (node (lf 128104447402149) (lf 56630687883271) (lf 194620404039779) (lf 3277107))) (node (node (node (lf 40133315338245) (lf 100066832859176) (lf 40133315338245) (lf 40133315338245)) (lf 132504104607919) (lf 14027448519) (lf 62129856897103)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 12819325083) (lf 118761551708356) (lf 16577650871)) (node (lf 125905692598437) (lf 106115691421857) (lf 139103053766869) (lf 3227907)) (node (lf 1532079) (lf 1035941177416278150) (lf 1062977070778040484) (lf 3260743))) (node (node (node (lf 11342585993) (lf 123157382692916) (lf 11342585993) (lf 11342585993)) (lf 3557187603) (lf 53331750395977) (lf 140203773452463)) (node (lf 14563942537) (lf 4094074925) (lf 9076770979996205891734) (lf 68726792364093)) (node (lf 56628540153895) (lf 55530505183301) (lf 12913153249393756520526) (lf 3162391)) (node (lf 12684992677) (lf 128106595147913) (lf 9076870068535266394310) (lf 3162467)))) (node (node (node (node (lf 9463472261) (lf 1179664) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 6241787981) (lf 1080992018976014504)) (node (node (lf 44532435656713) (lf 125357211287616) (lf 44532435656713) (lf 44532435656713)) (lf 34638307680279) (lf 132506252353741) (lf 9445818464107210014896)) (node (lf 499725) (lf 69823216705591) (lf 8255135771) (lf 69827176546366)) (node (lf 1035927981531652230) (lf 125908377182341) (lf 53332488618016) (lf 3326247))) (node (node (node (lf 11208302727) (lf 1490998) (lf 11208302727) (lf 11208302727)) (lf 62125695672361) (lf 15906480269) (lf 132507057823917)) (node (node (lf 12013723795) (lf 126458065109076) (lf 12013723795) (lf 12013723795)) (lf 4228358203) (lf 14430150867) (lf 2056419)) (node (lf 29140078370853) (lf 1144019871287689390) (lf 53332555767885) (lf 141304358772929)) (node (lf 792726454291169416) (lf 118211393167559) (lf 59930162520133) (lf 3211583))) (node (node (node (lf 9740205138888510980100) (lf 117659019165736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132503030833321) (lf 14966972615) (lf 69826438291535)) (node (node (lf 1252047976952643590) (lf 131956697071716) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 35738222026805) (lf 52232641470487) (lf 8389615675)) (node (lf 99517413499013) (lf 106115557105825) (lf 139103053717709) (lf 3318163)) (node (lf 4094042157) (lf 40136939708425) (lf 1892455) (lf 3195211))) (node (node (node (lf 7379454313395251101828) (lf 138550545711156) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282405043) (lf 53331750363153) (lf 1080995317645164718)) (node (lf 14496743560) (lf 106115557187765) (lf 119311441764553) (lf 563017030879117372)) (node (lf 10846928735012546469894) (lf 55530236715013) (lf 140202833862875) (lf 3293463)) (node (lf 15906349229) (lf 8560262142083443769540) (lf 9076870068535266164902) (lf 3342691))))) (node (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 1216014783430656015) (lf 117659958689846) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12550824083) (lf 101553901283135817486237712) (lf 62129856946225)) (node (lf 12483518610) (lf 139101174472877) (lf 123709622493385) (lf 139104127525053)) (node (lf 127005338443943) (lf 11953940561512800755716) (lf 140202699579599) (lf 3211553))) (node (node (node (lf 13221798021) (lf 109960827043856) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 7315628109) (lf 68727060930637)) (node (node (lf 6493974569610265067656) (lf 116561655005256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 30239925518358) (lf 132505178546321) (lf 1007715)) (node (lf 4362346513) (lf 11732696719620923932718) (lf 14967070931) (lf 9445881521099734106334)) (node (lf 26391030841380) (lf 47834058006599) (lf 8302034753247350751392) (lf 3309867))) (node (node (node (lf 13355901063) (lf 1835104) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 6375989319) (lf 139104127590573)) (node (node (lf 696339) (lf 125358687682646) (lf 696339) (lf 696339)) (lf 8254906427) (lf 14698569875) (lf 1728691)) (node (lf 29140078338053) (lf 35738221944865) (lf 8389402717) (lf 1157564759124345056)) (node (lf 1044931881915941000) (lf 127007083520135) (lf 59380406698020) (lf 3178821))) (node (node (node (lf 13490004103) (lf 138549740404776) (lf 13490004103) (lf 13490004103)) (lf 132504104607913) (lf 16040714383) (lf 140203907735783)) (node (node (lf 14429905047) (lf 139653412798566) (lf 14429905047) (lf 14429905047)) (lf 8389107771) (lf 47834259308566) (lf 17114833147)) (node (lf 1026915284316102788) (lf 1153027620231151792) (lf 53332690034775) (lf 3293449)) (node (lf 7315234853) (lf 40136872591368) (lf 60480052543558) (lf 3211601)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 181425459019852) (lf 132506789388457)) (node (node (lf 113811198713999) (lf 131953610063926) (lf 113811198713999) (lf 113811198713999)) (lf 103366241173668) (lf 114912858284177) (lf 62129789829168)) (node (lf 4093911067) (lf 1135011022429913260) (lf 1008925627905638600) (lf 1139548160517701820)) (node (lf 100617059360903) (lf 112713432342661) (lf 1843297) (lf 3227941))) (node (node (node (lf 2617319431) (lf 125353990062096) (lf 2617319431) (lf 2617319431)) (lf 35737416622121) (lf 15906513101) (lf 68726792429613)) (node (node (lf 7674638256168252850312) (lf 126457259802696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 855784546461073558) (lf 8855446076609906966672) (lf 811059)) (node (lf 1297089473536073744) (lf 140200686117051) (lf 1810525) (lf 9445881518900173848766)) (node (lf 26391030824968) (lf 47833655336967) (lf 9445746396616225063072) (lf 3244337))) (node (node (node (lf 22541129293831) (lf 2064508) (lf 22541129293831) (lf 22541129293831)) (lf 106114751783081) (lf 6375989263) (lf 1135037413527748780)) (node (node (lf 696373) (lf 139652339056726) (lf 696373) (lf 696373)) (lf 12685107379) (lf 121510599237829) (lf 17114783927)) (node (lf 10773348927599370608644) (lf 35738289045536) (lf 8389369933) (lf 3162371)) (node (lf 163831125229612) (lf 127008023044231) (lf 128108474179749) (lf 3162439))) (node (node (node (lf 11342520453) (lf 109963242962996) (lf 11342520453) (lf 11342520453)) (lf 1466419) (lf 62127843434569) (lf 140203907735727)) (node (lf 10805764233) (lf 4362575917) (lf 9076798002144061571270) (lf 17114816699)) (node (lf 25841275035655) (lf 1153027620096835744) (lf 69825498701903) (lf 3244303)) (node (lf 11879686309) (lf 119310502125765) (lf 131407277777095) (lf 3277151)))) (node (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (lf 4058562945784431820814) (lf 14631420108) (lf 1080992019110461608)) (node (node (lf 113261375774854) (lf 116561118134336) (lf 113261375774854) (lf 113261375774854)) (lf 12617949348) (lf 123709085556937) (lf 132507192107185)) (node (lf 499745) (lf 35738356211759) (lf 8255152219) (lf 69827243532351)) (node (lf 819750800968704134) (lf 125908377247941) (lf 436900847076114464) (lf 3211559))) (node (node (node (lf 4765048839) (lf 139647641436176) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 13758931085) (lf 13429788191944442740780)) (node (node (lf 417811) (lf 117661971955796) (lf 417811) (lf 417811)) (lf 1107989974220062870) (lf 5704933395) (lf 2023651)) (node (lf 123708011454609) (lf 140200551866551) (lf 68725718605909) (lf 141304359002305)) (node (lf 97318121808009) (lf 12027664488512367419398) (lf 15504023779) (lf 3309875))) (node (node (node (lf 40134925950981) (lf 105564391079976) (lf 40134925950981) (lf 40134925950981)) (lf 132503030849681) (lf 14966989007) (lf 62129856897071)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 16845889723) (lf 120960574963908) (lf 2056315)) (node (lf 99517145063557) (lf 141300197744829) (lf 123709890928845) (lf 3252619)) (node (lf 12483674284) (lf 1035945575865442438) (lf 1044961022799544484) (lf 3293511))) (node (node (node (lf 13490069641) (lf 125356405981236) (lf 13490069641) (lf 13490069641)) (lf 3959873587) (lf 62127843418185) (lf 131407143362735)) (node (lf 10738647176) (lf 68723570810925) (lf 9076798002144061472918) (lf 68727664902236)) (node (lf 56627600613383) (lf 42336097181701) (lf 12913288357932669026382) (lf 3211543)) (node (lf 11611185293) (lf 128107132035269) (lf 9076870068535266394278) (lf 3195235)))) (node (node (node (node (lf 11074084997) (lf 92368640737296) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 7315529805) (lf 1941613)) (node (node (lf 44533509529617) (lf 126456722931776) (lf 44533509529617) (lf 44533509529617)) (lf 30239992635415) (lf 123709085556881) (lf 8892402629997261095088)) (node (lf 761869) (lf 69823216672815) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 1384489) (lf 954875284611965060) (lf 141302345474257) (lf 3162411))) (node (node (node (lf 13355786375) (lf 1572928) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 1695823) (lf 139104396091597)) (node (node (lf 14161207443) (lf 131955623329876) (lf 14161207443) (lf 14161207443)) (lf 4094124083) (lf 14698586323) (lf 2056403)) (node (lf 55528357437477) (lf 1144019321196298414) (lf 68725987057749) (lf 141304224686305)) (node (lf 1044931881915957412) (lf 127007486189767) (lf 59930162520101) (lf 3277119))) (node (node (node (lf 9740205152083120300036) (lf 123156577386536) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 106114751766673) (lf 16040714439) (lf 69826438291503)) (node (node (lf 12282159251) (lf 138553766936676) (lf 12282159251) (lf 12282159251)) (lf 4362575931) (lf 47834326425623) (lf 8523833435)) (node (lf 125906229502117) (lf 141300197728433) (lf 1008927827197329612) (lf 3326211)) (node (lf 3288702989) (lf 44535120453641) (lf 61029808365639) (lf 3244363))) (node (node (node (lf 9887797121270329483268) (lf 139650057355316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550840499) (lf 62127843385361) (lf 1144046262788145326)) (node (lf 118757994446984) (lf 139101174472891) (lf 14564384981) (lf 68726725247036)) (node (lf 10847144907794660253702) (lf 55531042086981) (lf 123710025162959) (lf 3326231)) (node (lf 15906218125) (lf 7969930299079227113608) (lf 9076870067985174806694) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xada477c3ad09c5 0x105a157c2af0d76 0x9f415942b78b0a 0x23ce36c871e91e3) (w 0x133247ac4b309c9 0x75a47bc6f70d52 0x1c7a47cc32f066a 0x1cf42d748fb8d52)) (q (w 0x1b342c384ee91fb 0x17ac35782a691ff 0x240e1d684e89203 0x73c18f816d0545) (w 0x1d5c3c587a3029a 0x143a787550ea2 0x1aec36285f6920b 0x2426329871c920f))) (q (q (w 0x105c042808d0155 0x1ae435f8726811b 0x243625f84d29217 0x1392487c6ab0549) (w 0x1afc26949118d62 0x9c415249138e12 0x245e3738708922b 0x1bea48cc6cd09e5)) (q (w 0x1ae427b491b8db2 0x15fc1de84f189e2 0x24761c984d489ef 0x21ec43e863910ed) (w 0x248635a8708923f 0x21c2491c5b30bcd 0x1c32492c86f0a16 0x245a493c6e70e6e)))) (q (q (q (w 0x228444e89298c72 0x2182495c8a3114a 0x219443488671252 0x24be40b87dc925b) (w 0x1c32498c135108d 0xc1449349338dce 0x24de39e85a8926b 0x1cd437383090e19)) (q (w 0x22ac28588b89273 0x143428488a69277 0x1414462493b9276 0x1434454493d9156) (w 0x20fa49ec93d0a06 0xf14025493f826a 0x250e35685c89283 0x251644a850b112d))) (q (q (w 0x40a4a3c3c30bf5 0x13d2164c51d0592 0x1b6438d451d8786 0x252e354871a9293) (w 0xe2c268494d89c6 0x2254286889a929f 0x22d428688d892a3 0x2104286884692a7)) (q (w 0x255e36c871c92ab 0x13c24acc6e70e15 0x142c442495b878a 0xc6438f495d9106) (w 0x258639a893292bf 0xa424b1c15103ad 0x1ddc06e49658d76 0x25a612c81d692cf))))) (q (q (q (q (w 0x836108820d0545 0xdba108c38b09b1 0x128c2d7496b84ce 0x25be188834e92db) (w 0x1aac139871b0655 0x25ce31c871092e3 0x1f8a3aec75d0ef9 0x73c20787a70fe2)) (q (w 0x25d633781d68efb 0x25324bbc2810521 0xd9a228c44b08a2 0xf14006497984ce) (w 0x25f6182870c92f7 0x1ea60e787610f51 0xaca4bfc4bd09a5 0x62415749818d9e))) (q (q (w 0x54447c83669307 0x1abc2e44985860a 0x262637581d6930f 0x10123bcc8110ef1) (w 0x166a4c5c4030856 0x1d843bf498d8aca 0x263e0f781d68eff 0x75a4c8c63f0e21)) (q (w 0x26342794993866e 0x21d409a886c931b 0x231409a8898932b 0x266613381c6932f) (w 0x256a4cdc5b30b91 0x1b7c38f495b8af6 0x1ae436382b4933b 0x2686374852c933f)))) (q (q (q (w 0x73a4d1c6cf0569 0x15644b047a78f4e 0x269e3298720934b 0x26a6166821f067d) (w 0x105a4d5c45f0d01 0x194c2f349ad8866 0x71a4d8c5b3135f 0x5440e349b384ba)) (q (w 0x23ec27249b584b2 0x394070800c936f 0xad24ddc8451373 0x37c00649bd8daa) (w 0x7124e0c0e3137f 0x224a4e1c61304ce 0xbe437d49c59382 0x1bfa4e4c547138f))) (q (q (w 0x148c36449cb8c42 0x273e0928350939b 0xa8a4e8c2431039 0x1bc436449d38632) (w 0x103c49788068de3 0x69a4ebc66113ab 0x1aac4af49d98276 0x27762b689d313b7)) (q (w 0x1d524efc6e70e4d 0x143d189e19022 0x175c0fc864c93c7 0xc240eb49e58ba6) (w 0x27a629784d693cf 0x1f7a4f3c30113cd 0x2786207800513c2 0xa324f5c2f30df5)))))) (q (q (q (q (q (w 0x20443ef49ed84e2 0x27c635385c693df 0x174a4f9c56d09c5 0x19142ea49f58c8a) (w 0x27e613882a293ef 0x1d7a4fdc1430b91 0xa04061475f8ec2 0x133435685c48ec3)) (q (w 0x27fe14186c893fb 0x75a500c143034d 0x12cc2714a038506 0x281e36c86f6940b) (w 0x1b22504c31913f1 0xde444a4a0b8dd2 0x18844474a0d913a 0x11ec2ce4a0f9116))) (q (q (w 0x115432184169423 0x1a6a509c6a30d3a 0x193c50ac6a303e6 0x1bbc0eb4a178d36) (w 0x286e17683509433 0xd4250ec6290df1 0x1be250fc6a3045a 0x12042cd4a218d0e)) (q (w 0x28961bc84cc9447 0x1bda513c46b0b39 0x1d540024a298c3e 0x8641b347558eae) (w 0x10bc3274757843e 0x1bea515c69d0d46 0x130c3784a2d85b6 0x21bc1bc8876945f)))) (q (q (q (w 0x28ce3d4880e9463 0x28d644583791105 0xaca51bc4230ded 0xa3a51cc1911406) (w 0x11ec1f44a3b84fa 0x278e4f181ce947b 0xf8a51fc47d0b39 0x1e8c0e74a4188f6)) (q (w 0x290e35782a28f47 0x103a522c6a70b89 0xbf40eb47df8fbe 0x292635486fa948f) (w 0xde41f14a4b899a 0x293e0fa8290949b 0x294623d8481104d 0x1c7a529c6470ba9))) (q (q (w 0x14f42664a558d56 0x1d443a7800494af 0x1d462a085988e9f 0x166252cc0d509d1) (w 0xa0c16c4a5b8aca 0x297e373872894bb 0x84c33083151465 0xa9a530c71b0e3e)) (q (w 0x4842cc4a6384e2 0x299e29784d294cb 0x29a627386b1054d 0x1bda535c39d0bad) (w 0x1aac37d4a6d8c42 0x21742b6886894df 0x29ce25e84f294e3 0x29d631482f70df1))))) (q (q (q (q (w 0x24be207892f0fd9 0x1ec08045798af2 0x29e606a84e694ef 0x138a53dc24306a1) (w 0x18844244a7d8d52 0x2a0623d884c94ff 0xc32523c303148d 0x196c38d4a8383ea)) (q (w 0x14bc09285aa950b 0x2a261b884d8950f 0x1352545c61f0d1d 0x4941a64a8d897a) (w 0x2a4635785c6951f 0x2a4e351842f0d39 0x179a54ac221012d 0x2a662738a978d5a))) (q (q (w 0xdb41b48253148d 0x1b040f7828e9537 0x1c6a54ec1f30e16 0xcc40eb4a9f8ca6) (w 0x19d40eb4aa1865a 0x8740f8826c9547 0x13ba552c36d06d2 0x194c3494aa78afe)) (q (w 0x130c2bd84ee9553 0x3a426284f49557 0x7bc14b4aad8daa 0x16043954aaf86de) (w 0x17a2558c6d50666 0x153437d4ab38b66 0x12415a4ab58db2 0x4ec14b4ab7808e)))) (q (q (q (w 0x2aee2b185a49573 0x1df255ec45f0cfd 0x17aa55fc65d0cbe 0x16dc2fb4ac18d5a) (w 0x40400f82929587 0x2b1e12a836c958b 0x16ba564c6a70bcd 0x16b2565c55b092e)) (q (w 0x15fc2d64acd8922 0xbe455a4acf8922 0x2b4e31086f895a3 0x2b5632883a50bfd) (w 0x2a0a56bc6210b95 0x2a0e1498291059a 0xfaa56cc0470bfd 0x8641b64adb88fe))) (q (q (w 0x2b7e360829095bb 0x13342978ae18e1a 0xcc413081d695c7 0x2b961b4836f065a) (w 0x17aa573c1910561 0x179a574c5b3075a 0x2b042734aeb8ca2 0x2bbe297891a95db)) (q (w 0x75a578c3a50bd5 0xccc1584af3865a 0x13ec5394af58d9e 0x2be61b885c895ef) (w 0x2ac257dc01f052d 0x2b042714ab18e7a 0x1140cb4afd875a 0xab610f82ad15ff))))))) (q (q (q (q (q (q (w 0x22f2580c6390e15 0x139a581c8bf0ca6 0x86c4c74b05875a 0x2c1e01f85fa931f) (w 0xa4414b827f131d 0x41c2964b0986de 0x2c36362828e9617 0xa4a587c6cb0bf5)) (q (w 0x8743944b118d8a 0x2c5621785ae9627 0x13c23afc75f0009 0x1b442fd4b178b02) (w 0xfaa58cc5b70c02 0x9545234b1b80b2 0x2c7e23f8694963b 0x2c861988add0561))) (q (q (w 0x291a591c1950569 0x2c961b7836d0662 0xcf2593c3ad0bd9 0x199c0cd433d859a) (w 0x1b3c39482b10cde 0x264e19c89929653 0xa4a595c1d50619 0x19443944b2d82c6)) (q (w 0x2cc611182b0965f 0x1b3c37383390e52 0x23c410f82b49667 0x11fc5544b3584fa) (w 0x2b9e3698ae69553 0x138a59bc6d311e1 0x2cd419e4b39874a 0xf1c202433d91e2)))) (q (q (q (w 0x293e52782929677 0x3b259ec5811231 0xaba59fc009000e 0x1c845a0c16b0622) (w 0x2d16329868e9687 0x1cc255cc2db1571 0x90c4194b478ca2 0xbcc55a4b49848a)) (q (w 0x2d36179891a9697 0xaba2d1c5a30201 0x264c4784b4f8432 0x2d4e2d985ea96a3) (w 0xcf613e833d0521 0x23c25a8c6cf16a1 0x279a5aac3330d9e 0x1ca2599c27d1666))) (q (q (w 0xe440b34b579432 0x2d6e14984d516b3 0x2d764148247117d 0x2d7e25186070809) (w 0x2d864588247104d 0x134a5b1c6211099 0x15942d44b658ab2 0xc1c17f81d696cf)) (q (w 0x7440ea830e96d3 0x2da410e8a5e96d7 0x2dbe2db85f496db 0x2d3e1988b4f06d9) (w 0x2d7a5b8c02109a9 0xbcc53d4b73878e 0x224253dc84f103a 0x19bc50c4b7585e6))))) (q (q (q (q (w 0x23925bbc72f0e56 0xbcc4594b7985e6 0x103c4f787c896f7 0x189c5bec38713df) (w 0x2c745724b7f8c42 0x9841b74b1d964a 0x1af42ec4b258606 0xda25c1c7091703)) (q (w 0x1cba584c3051612 0x237a396c72d0d6a 0x3b2397c8b306f2 0x59a5c2c27d0502) (w 0x2a525c3c02303ee 0x140427b40438086 0x2a5627f8a8c89ef 0x28e254ec3091539))) (q (q (w 0x15cc2284a398da6 0x2db61af8b6c88a3 0x124b8c27112e1 0x1d4c002475b8eb6) (w 0x163ac80048ea7 0x73a3acc79f039d 0x1e940e7479f8f42 0x1e863d9827a839f)) (q (w 0x9ea3d2c7b504f5 0x1ee413d47b38f6e 0x1ed63ed840e84f7 0x103a3dbc7dd081d) (w 0x1f8c20747b98fc2 0x103e3f2840e8fb7 0x16d23eec7f90b69 0x1fdc2da47e18ffa)))) (q (q (q (w 0x1f963fd85b48fc7 0x1b922dac7f50b69 0x205437247f59036 0x1b9640c86e48fef) (w 0x1dd23ddc8130f75 0x204c3e747759026 0x1fe640988048f9f 0x1ed23acc8130eb1)) (q (w 0x204c2da47b59026 0x1e3640b878c8b6b 0x1e7a3a9c8170ea5 0x205c3db479f902e) (w 0x1f8e40b87e28f6f 0x1e3a3fbc8170fed 0x20443cc478f9022 0x1f2640887c88f33))) (q (q (w 0x1e823e9c8110fa5 0x20443ee47a19022 0x1e4640587908fbb 0x123eac80b0fa9) (w 0x202c0e740059016 0x1ee640587b8839f 0x1dc23b3c7f10ecd 0x1fc43e547718fe2)) (q (w 0x1f5e3f887d68f97 0x1d6a3f4c7f10fd1 0x1fc43ed475b8fe2 0x1f0e3e287c28fb7) (w 0x1e123cac7c50f29 0x1f143ce47858f8a 0x1da63e287688f3b 0x1daa3b9c7c50ee5)))))) (q (q (q (q (q (w 0x1f143d8476b8f8a 0x9ee3e2827a8f63 0x2db23e2ca39055d 0x1c04647f186a6) (w 0x242c3368416811b 0x1bfc30f85d88ff7 0x135429786c30ffb 0x50c2e5480589b2)) (q (w 0x50c4c3828c9017 0x204e2c184169023 0x244c25f863f0ff6 0x2dca3fdc55909a6) (w 0xe4c006481580ce 0x134c26c84c1102f 0xe4420348198ab2 0x59a40dc4a30c1a))) (q (q (w 0x261e1498a4f003e 0x18342518395080d 0x2db617583509473 0x62c5c4c6d30bf5) (w 0x1bac12e830a9717 0x18e438887090d4a 0x127434d4b8d8c1e 0x15f44094b8f8c76)) (q (w 0x194c5a18ab29027 0x2e460fe870c9687 0x10d435f8b938c96 0x156448984d309b2) (w 0x293c1868290972b 0xa4a5cbc6c10dde 0x26025ccc1590502 0x188458f4b9b9326)))) (q (q (q (w 0x184c2024b9d8492 0x108c3be4b9f8946 0x2e862e385c903c2 0x2e8e43783ad10f1) (w 0x277c39582270675 0xebc3aa4ba58dce 0x139427484bb174f 0x21ec32988789753)) (q (w 0x23841bc88b49757 0x2ebe124834e975b 0xa4a5d8c0e30019 0x2ed613e8bb382ae) (w 0x16925c9cb930e11 0x325dbc5830922 0x263a5dcc4d30982 0x7140e182b1066e))) (q (q (w 0x1b3c3338609120e 0x50c1464bbb8316 0x1fc419a836c977b 0x97c57947f196d2) (w 0x2bce1b7836904a6 0x94c5dfc33106d9 0x135a5e0caf316d2 0x1fc41b44bc386e2)) (q (w 0x2f163558bbc8fe3 0xb6c1a84bc795a6 0x86c11280a69793 0x171c35386f69797) (w 0x12dc25a89e0979b 0x2f4623d83ea979f 0x17225e9c4790b39 0x133435682970276))))) (q (q (q (q (w 0x2f5e0fc864a97ab 0x159427c4bd98872 0x1c340f9898897b7 0x1b9c39549898e22) (w 0x2f7e13f829097bb 0x2f8612f825303ad 0x17a25f1c31106c9 0x2f962d9865302ea)) (q (w 0x103a5f3c5691339 0x147a5f4c47108f2 0x1d7c5f44beb8dbe 0x2fbe35f84f497db) (w 0xcaa5f8c1751565 0xd42195c79f0f7a 0x2f844114bf3848a 0x2fde002877a97eb))) (q (q (w 0x18da5fcc73710a1 0xa925fdc7db1002 0x16f43594bfd84f2 0x30060b687a297ff) (w 0x1662298c5310999 0x6040d34c038ad2 0x25644284c058b82 0x30263668bdc980f)) (q (w 0xc9619281cd0651 0xca641e833310a1 0x1c2c605c4390c95 0x303e35882a4981b) (w 0x1c32608c04d035d 0x14f45e94c138dd6 0x300e29a8c0297a7 0xa4260ac4370109)))) (q (q (q (w 0xbbc1a84c1784fa 0x306e01383a09833 0xffa60ec1750bd5 0x307e00684170782) (w 0x23fa610c4390e19 0x15744a74c23877a 0x309635582a2929f 0x309e15481730ebd)) (q (w 0x2f72614c173054d 0x187c3464c2b8e6e 0x30be2a0859c985b 0x1672618c673082d) (w 0x18842e24a6794ce 0x213c29f859c9867 0x30de36c8ad2986b 0x30e6310853f1799))) (q (q (w 0xc9c61dc1cf0f7d 0x1aca61fc2bd187b 0x1b7437d4c4184ee 0x1e4a622c2e71887) (w 0x1b343984c478eb6 0x195c0b885e89893 0x81c104871c9897 0x313e3a0884c989b)) (q (w 0x314610382090e41 0x3022629c73712b1 0x1d04629864111f2 0x315e3db87e698ab) (w 0x121a62cc64111f1 0x1ffc31a4c5b98ae 0x78420f8c5d8f6a 0x31860f08c5c98bf)))))))) (q (q (q (q (q (q (q (w 0x81c1028c251899 0x9343ac87aa984b 0x319600c85ca98c7 0x13ba633c31d0545) (w 0x18d2634c6d10786 0xef420b4c6b83c2 0x319e13b8c6698db 0x641c2875f0f99)) (q (w 0x12f427e84f298df 0x31ce39989de98e3 0x223a632c14518c9 0x1f6262ac89318aa) (w 0x11f444a4c758ebe 0x31e63998c0898ef 0x31ee3ad83130f4d 0xccc1b3830316ed))) (q (q (w 0x1abc2f54c7d8e76 0x3ac074800c98ff 0x81c10282a89903 0x321615f86b29907) (w 0x1bfa643c2070545 0xdfc4fe4c8983ba 0xb846214c8b8c5a 0x323e6228c62991b)) (q (w 0x18b420d8a450ded 0x324e01a85ea9923 0x325610482051565 0x171a64bc3050529) (w 0x291c14b4c998b66 0x327622685e69937 0x324a64fc305182d 0x106c1c24c938066)))) (q (q (q (w 0x328e18882a29943 0x1a8a652c2c7064d 0x16cc2e24ca78cce 0x32ae23687de9953) (w 0x105a656c3051475 0x315429084390b0e 0x224c182892712b2 0x223a62ac8911102)) (q (w 0x32be44888810e82 0x32c621084270b95 0x32ce14a86c10e19 0x200a65ac5450ef9) (w 0x1c7a635cc6b0f52 0x32e618a8cb78dc2 0x32ee39987371141 0x32ec452874111d5))) (q (q (w 0x32f62658c6e9977 0x23a4451873b11d9 0x109c2e24cbb9976 0x3306333872c997f) (w 0x181c661c3c30be9 0x1ccc4264cc58cce 0x332616d834c998f 0x1c22665c2df0699)) (q (w 0x111438d4ccd8c3e 0x1be2667c56f0b36 0xd32668c62f03ba 0x291437c4cd3862a) (w 0x335e013800c99ab 0x334266cc6f50b95 0xae2668c62f13e2 0x19040b34cdb8322))))) (q (q (q (q (w 0x337e00b81aa99bb 0x1d32644c1e11911 0x338639587310cce 0x338e25e84fd0a39) (w 0x6b2672c6d511e1 0x4ec0d74ce782d6 0x33ae12a81d699d3 0x171435382cb0f45)) (q (w 0x33be2b284f099db 0x27f2678c13b0b95 0x33ba679c41b083e 0x33d606a8cef874a) (w 0x1c7267bc8090cc1 0x10cc2b04cf98dc2 0x277a67ec4d519f7 0x19044ac4cff8cda))) (q (q (w 0x95c0eb4d018612 0x24ce39989329a07 0x341606a816b0571 0x341e20d841f11ed) (w 0x34263ed88010c65 0x1bea685c80f0cc1 0x199c2fb4d0d8db6 0xb846694d0f8c0e)) (q (w 0x8bc11c87a699a7 0x344e18d834e9a23 0x345633581910bed 0x2dda68bc7331a01) (w 0x1b3c1998c7d04c2 0x1b0c2fa4c7d8e76 0x181c1e1866709f2 0x346e35e87309a33)))) (q (q (q (w 0x24741408a4f16b5 0xf1407584f496b7 0x264c3954d1d8daa 0x1b9c3998d011a3f) (w 0x44e089851e9a43 0x1c3a691c4b50999 0x276c1524d258dd6 0x1cec47c8b7693b7)) (q (w 0x95447c8b569a4f 0x6aa5abc73b04c2 0x11242f54d2982ea 0x34ae0ba85b317e2) (w 0x31a627e84bd18d1 0x1012696c3a509e1 0x10cc1d04d2f8786 0x24698c4d309aa))) (q (q (w 0x34d6375870a9a67 0x75c4f386410e15 0x34e61b883e69a6f 0x166269dc16f0359) (w 0x26b426a4d3d8a8e 0x151c4f549ad89a6 0x2bc657884f89a7f 0x35062b785690fb5)) (q (w 0x1a52298c4b50a61 0x14bc2cc4d438c42 0x351e22f87309a8b 0x166a675c26119d5) (w 0x11f44144d4988fa 0x340668088f89a97 0x13e26a6c6c10525 0x22426a7c0d5074a)))))) (q (q (q (q (q (w 0xa743594d518a7e 0x2f5416d8a4a9aa7 0x14fc31089fc9aab 0x356625e891c9aaf) (w 0x1bda6adc38f080d 0xbc41a84d5d8db6 0x35861e184f09abf 0x358e4c583a30805)) (q (w 0x65a4edc31913b5 0x35962fd85f50446 0x18e03184a70809 0x359e202898b095d) (w 0x35a6202802107f9 0x69a6b5c3a307f9 0x89c33e4d6d82ea 0x302660489df1adf))) (q (q (w 0x35c627880d50551 0x1b41c7849b07fd 0x126e3288ab280db 0x13c26b9c6531095) (w 0x326bac3c501d6 0x19b450b4d77898a 0x18fc2ae89169af3 0xf8c223859a9af7)) (q (w 0x1b5c5164d7d88da 0x32761d48c9c945b 0x35fe1ba862d0b89 0x20026c0c4350741) (w 0x360e31983870f96 0x361618b81790545 0x179a6c3c17b054d 0x198a6c4c4450882)))) (q (q (q (w 0x60c1584d8b900e 0x363e2c284ee9b1b 0x33126c8c1e70295 0xbb437c4cc58d9a) (w 0x365622f83d49b27 0x155c6cbc551082d 0x1d643ff86329b33 0x143bd80da9b37)) (q (w 0x2bc00e80849b3b 0x4ac3a8401d815a 0x368618c834c9b3f 0x5ac6d1c0d5055d) (w 0x1dc04280b09b4b 0x36a624585ac9b4f 0x326d5c45d07ad 0x1c40804dad80ce))) (q (q (w 0x23e41818aae9b5f 0x1d0c5844aaf8e7a 0x36ce3678a5e9b63 0x138a6dac73f0e11) (w 0x156426c4db78aca 0x36ee31c87089b73 0x1fc26dec1f304d9 0x1c423f8c3330d9e)) (q (w 0x2efa6dec36f1b7a 0x2b9417f8b6919d6 0x35561bc8d549b7f 0x3352591c6d31645) (w 0x2d5a6e0c3790c42 0xf9a6e1c6cb0cce 0xf45834dc586f2 0xad401e80fc960f))))) (q (q (q (q (w 0x372607384f29b8f 0x314a6e5c0d509c9 0x19bc5b483670d2e 0x63c1574dcd94be) (w 0x1fc639b87f0831f 0x36fa6e7c73714bd 0x11ec2cd4dbf8e82 0x374e03581009ba3)) (q (w 0x3756073899f09e9 0x326ebc4810d29 0x11741ea4dd98502 0x326eec4f31bb7) (w 0x23e41b44ddf80d6 0x296a6f1cb251bc3 0xeb41f14de5824a 0x3ec01d81009bcf))) (q (q (w 0x4041b082969bd3 0x2d626f5c021004e 0x2c442eb4b598726 0x37be06a88f49bdb) (w 0x37c63a787c7070d 0x37ce1498a4f02cd 0x1df26fac1250b31 0x1c7c224865b0dc2)) (q (w 0x23ba6fbc4e30e42 0x354157816b1582 0x23cc560c9030622 0x57c2ea4df9875a) (w 0x11ec2ca4dfb8c7a 0x37fe2db85d49bfb 0x13d2598c2271661 0x2d6426c4e01897a)))) (q (q (q (w 0x38166808dcc9c07 0x1a3a703c0450335 0x1c6a704c651045a 0x79c62e4e0b8cb2) (w 0x114622884529c1b 0x1342229c659074e 0x12f42684e0f86e2 0x1cac5988a189c23)) (q (w 0x1722709c9930e5a 0x141c7014e1586f2 0x8640cd4e038526 0x1c4270cc2af1c2f) (w 0x128c3524e1b8ab2 0x2f0609b8bc09c3b 0x387e1788c8906a1 0x335a710c4a30b59))) (q (q (w 0x388e14b82910502 0x288438e4e2589ae 0x389e337872c9443 0x1692714c50909a5) (w 0x16aa715c4a30a02 0x17d2716c73f0952 0x1b2c3398e2f877e 0x38ce0ac82969c63)) (q (w 0x1b2c71ac6670e4d 0x38e63688cc29c6f 0x1cb271dc491082d 0x38fe3368e3d8b06) (w 0x13d2720c04d07cd 0x1ec07e4e438da2 0x1476368851c9c8b 0x35aa723c39109a9))))))) (q (q (q (q (q (q (w 0xc1c3854d6b9ad2 0x1c3a724c6470dce 0x124c2d64e4b8c8a 0x13cc22e84f49c9b) (w 0x134c21984d49c9f 0x33f667e84d29ca3 0xd3a729c3c911fd 0x1b644af4e558486)) (q (w 0x39662ab84d89caf 0x396e277804709e5 0x17521e5c3cb09e1 0x11427a4e5d8c72) (w 0x1c9c6b7872a9cbf 0x395e2b68e569adf 0x2016146813b1009 0x253a730c0650389))) (q (q (w 0x37d2731c4bd09fa 0x1afc3864df58a5e 0x1ad435f8e5a9ccb 0x2c5658a87109ccf) (w 0x39a63a181350b51 0x39ae24b838d07fd 0x1a92736c65312ad 0xe4426c4e6f84ce)) (q (w 0xa0426280c29ce3 0x256c20b4e7381c2 0x49c1a8495b89ee 0x34d631c8d349ceb) (w 0xf2a73bc21b0d41 0x39e62bf83cb81ca 0x256a51cc0711471 0x19c07283c51cd6)))) (q (q (q (w 0x39ae2608e4692b7 0x25f24d0c57b1341 0xc641a54e7b8e86 0x15f4376852c9cfb) (w 0x115c22c872c8a5b 0x134435f87089cff 0xffa740c42b085e 0xf0c2fe4e8380e2)) (q (w 0x4d42d64e858da2 0x28761788a1c9d0f 0x3a2613883190549 0x3a2e124847f0d25) (w 0x396a746c1fd0c99 0x9143494e8f8986 0x3a4e176828c9d23 0x261a74ac4c50a39))) (q (q (w 0x19c434e498780f6 0x3a660cf86189d2f 0xd3274dc3bf0809 0x115c1ff4e9d8256) (w 0x3a7e07284f100ce 0x1484750c3d509dd 0x3a8e7288561082a 0x39c2752ce7f0d41)) (q (w 0x14fc2664e718a16 0x3aa606a82a69d4f 0x38424bfc4ff12fd 0x130c2794e118722) (w 0x3ab636185d29d57 0xd32757c4a3080d 0x62c0e14eb185d6 0x3ad603380fe9d67))))) (q (q (q (q (w 0x38c6e34eb781c6 0x3ae639f89729b8f 0x1b9c31c87330e11 0x3af610786629d77) (w 0xaba75fc16b0bd5 0x15642684ec18666 0x156439a89169d87 0x3b1e0c582b49d8b)) (q (w 0x3752764c02101f9 0x375636a803d007e 0x162a765c24316d9 0x8b41a54ecd8826) (w 0x29ce36a8a729d9f 0xa4a768c5650b4d 0x261c07e4ed384fa 0x33fe2c18cfe930f))) (q (q (w 0x60276ac2c70695 0xb1c1a64ed78f32 0x3b6e0ac8ed29db3 0x35e276ec2ed0699) (w 0x35e639c84110922 0x35da76fc911054d 0x1b4427884f3079e 0xc4c05a89e29aef)) (q (w 0x3b861518d85054e 0xa3a771c21d0cfd 0x25a2772c15904fe 0x9440e24969849e) (w 0x1b4c1584ee7830e 0x3bae36585f49dd3 0x17dc2fc86d107a5 0x338e3688ce29ddb)))) (q (q (q (w 0x1df24ffc6d313fd 0x592777c31d063e 0x83c0be4165804e 0x2e2a778c5e70bd6) (w 0x4b440e4ef38b6e 0x324068875e9deb 0x3be629f8a4a9def 0x26823b0c4c10ec1)) (q (w 0x105a4d0c5530986 0x36ca77dc48b092e 0x24441524db39326 0x7f416681d69dfb) (w 0x363a77fc70d0e12 0x27226c7c6cd0986 0xbdc37d4f018db2 0x3c1628581009e07))) (q (q (w 0x140c2784f0780f6 0x18147794f0981ce 0x364614814c9de7 0x1e9c3d1875b0f1e) (w 0xa340f386fe9e17 0xdc2734f0d85ee 0xee2787c0d9054e 0x15b44db4f118882)) (q (w 0xcc46c64f138632 0xb6c57784d69b1b 0x13f46ac4f158522 0x3c5e0958d3c9ab3) (w 0x260278cc5811e11 0xbcc1a6496f92de 0x3c763108bcc9e37 0x139278fc50b1239)))))) (q (q (q (q (q (w 0x2b0a790c7310aca 0x1f4c4044ac38322 0x252e4a584e49e47 0xa4a792c55912fd) (w 0x192c3854f278d8e 0x13f47234f298ab6 0x1b2c52f4f2b897a 0xb6c3874f2d8cce)) (q (w 0x1a541a8852f0c3e 0x12040968f2f8b3a 0x16dc6614f318492 0x3cce21183e29987) (w 0x1cb279ac3191211 0x3ce63288f378aca 0x3cee39886bf09f1 0x23e279ec13506d9))) (q (q (w 0x15b438d4f3f8606 0x35427c4f418db2 0x3d1609a8f069e87 0x28aa5adc4c116b5) (w 0x3b927a3c73b0cce 0xf6c2ca4f4985fa 0x291c47c8ac69e97 0x198a563cde3164a)) (q (w 0x117c1e94b2593aa 0x19407b4de38bee 0x3d3e328868c9e9b 0x2e2a7a8c39109ad) (w 0xf1c2fd4de39bc6 0x54c0e34f53831a 0x25b6286896c9eab 0x143a53bc50d14ed)))) (q (q (q (w 0x143e07d80f700f6 0x2d927abc66f16d1 0x399628485591cca 0x16627acc4570b5d) (w 0x141c2d74f5b8ada 0x1aa44f94f5d8946 0x2b0a667cccf0882 0x11ac2cd4ac38da6)) (q (w 0x13a456a894a9ebf 0xabc15880d50d8a 0x192a7b0c56d0da6 0x1bc0804f6383e6) (w 0x3a560708e949ecb 0x1a927b3c027073d 0x14727b4c63f093a 0x156c58a451d8a0a))) (q (q (w 0x3dae69685ea962b 0x12a609984a90b59 0x3db607f835b055d 0x3cb2724c7371c91) (w 0x13f47084f2d8e66 0x39ae2858e6a9c23 0x206a74ac5051d29 0x143440a481b8a0e)) (q (w 0x2ede39c8bb6902b 0x28e2740c42d1d01 0x18247734a398a1a 0x3dbe2aa890c9dcf) (w 0x2e5a40cc5071031 0x1b3468c4b978dce 0x322e2a48c8a9a33 0x24aa4adc50512b5))))) (q (q (q (q (w 0x1cdc4c24f719976 0x1fee39c87fa930b 0x348262accaf18a9 0x1b346044d218d9e) (w 0x2b1e39d8ac69813 0x2f02680c73b1a01 0x76c6684bc18e86 0x3dce1208d5e99a3)) (q (w 0x384a229c57308a5 0x1b2c6704e138d9e 0x381639d8e0499c3 0x380a6e6c7371b99) (w 0x1adc2fe4e03949e 0x130469945f98bf2 0x33ce20e8cf28bfb 0x341a648c41d1921))) (q (q (w 0x11bc2294d078a92 0x27ee2d989fa88a7 0xaf405a8c9313c5 0xa9c0d3828d040e) (w 0x34ce0ba827113f2 0x34cc0d381dd0519 0x6ac008817504e2 0x34ce0a185b302ea)) (q (w 0x20243d186250cc5 0x3dde39a89de9eeb 0x20027bcc175054d 0x10d43884f7b8fd2) (w 0x3dfe2198f669efb 0x3e0615e82bf0545 0x81c521ca430bd1 0x173c1d04f838412)))) (q (q (q (w 0x173e26a8e51004e 0x179a7c2c0650019 0x2fc442f4f87875a 0x3e1a7c4c88911a6) (w 0x12c45e14f8b8b66 0x1b227c6c4e307c6 0x1c427c7c6e70d9e 0x105a184c6410612)) (q (w 0x3e4e2a98f918ab6 0x3e5625185070b49 0x3e5e2c085030951 0x15da7ccc02f02f9) (w 0x16727cdc7b70fda 0x188c2e24f9d8a5e 0x134a7cfc6ad06ea 0x13e21f7c4d707de))) (q (q (w 0x13327d0c6cd0986 0x1d7c6f8840f0a6e 0x35c13c82a69f47 0x152451b84cc9f4b) (w 0x3ea610786649f4f 0xe9c502844307d1 0x3eae0ed814e940b 0x4027d6c0e101f5)) (q (w 0x3ec62848faf826a 0x6f452381871d45 0x134c07e835d167e 0x1aec03780070202) (w 0x55c14b830504fa 0x3a8e5d986c71e3e 0x133c014843b0105 0x21046f3884a8877))))))))) (q (q (q (q (q (q (q (q (w 0x1854350846b108a 0x193c52381870446 0x135c1b8839d0732 0xd840de81c70876) (w 0xc0c037813106ba 0x3c7c0ab8297060a 0x10ee27f8bb30d8e 0x11f4267c1290b39)) (q (w 0x88c0de4fb38a8e 0x3ede52389691f6b 0x3dc5d9827d167d 0x1bc75184ff0876) (w 0x3a8e2b084d68877 0x6f40e182670c29 0x3402280470bfe 0x2c4435d82811f6e))) (q (q (w 0x135a7dbc2fd0526 0x23cc4284fb98742 0x3ef62b688509f77 0x3eec4274fbf908a) (w 0x21342a38f1c9f77 0x21427e0c84f1092 0x151c5638fc39236 0x4ec7e0884f05b6)) (q (w 0xc14285843b1f6e 0x6f27dbc0f301e2 0x564006804512d2 0x10ec0798fb71732) (w 0x6145234fb785fa 0x19407b835d037a 0x2e640ac8fc5801a 0x3f127e3cfb70876)))) (q (q (q (w 0x3f1621d82930502 0xc147e4cd3d109d 0x3f363948fcb9f7e 0x12c2f7845f07a1) (w 0x6147308fcd0452 0x3f3635c86bf001a 0x8a433883d10095 0x104c2908fb89f9f)) (q (w 0x1cb47e54fd18b12 0x3f3c11580911fa2 0x2132048c1850c2a 0x3b9c7e04fcb9ba2) (w 0x340c28e610122 0xc1427f850b1f9a 0x10ec4b48a470276 0x4947e38fc505fa))) (q (q (w 0x3edc07b836106aa 0x104c2928fb88123 0x1d8626087610216 0xbf4285843b0122) (w 0x3a8a048cfc71f6e 0x151c41a4ea38742 0x1943b0800c906b 0xbf47db8fc70122)) (q (w 0x32048c50b0876 0xa4414087619cc2 0x6140064e61849e 0x1cc27dbc2910502) (w 0x15947df8fb98cea 0x3f062cc8fbf11f2 0xd94076822715b1 0x3ee43a34ad981ee))))) (q (q (q (q (w 0x10d4208870f1fa2 0x3f0429784d70742 0x185456c812506b6 0x93c7db8e610376) (w 0x38cc27f850b0876 0x1b1436086bb182e 0x54414882810d8e 0x9fc0eb8091052e)) (q (w 0x24414b81510522 0x39864b4836e95b3 0x1664297897d1f75 0xd9c18888f91f7e) (w 0x1b04730812512d2 0xa5c0a8829104fe 0x2b6656c84ff0122 0x3eea730c8f3109d))) (q (q (w 0x13fc39d8fbf0e82 0x3ede13383650622 0x166c23e85471165 0x4940988599106a) (w 0x1d0439d8fbf1f6e 0x24456c84ff0a16 0x104420a8ea2906b 0x3a8e006804b07a2)) (q (w 0x14bc7dbcfbf0b31 0x8947738ea312fa 0x49407880f511f2 0x20d44b583670eae) (w 0x54456c826703ae 0x1b04363828104fe 0x2447198291052e 0x24627f850b0876)))) (q (q (q (w 0x2b4a41ac1850379 0x24442349f193e2 0x1d8621d87608123 0x2b661ae81b70201) (w 0x7143b0807b0bf9 0x1d860488ad902b2 0x75a56cc3d71acd 0x340328969106a)) (q (w 0xa4c18182fd0502 0x2b6241ac43b052e 0x75c11181871456 0x17f40708cfd082a) (w 0xbf41b0800d0982 0x5440ac843b060a 0x40409881b50362 0x20d40d980fd008a))) (q (q (w 0x2a545c241b18122 0x1140d882911c46 0x20d404881b301fa 0x21245b18bcc8363) (w 0x134c297813b109e 0x39440ac83a11386 0x135400680650362 0xa4414080910d8e)) (q (w 0x3eda0d9c8350876 0x192c07281b318a6 0x1944e1812501fa 0x341d0852f1bd2) (w 0xa0472884d509a6 0x24421d82910d8e 0x20d40a88159108e 0x120442641b38362)))))) (q (q (q (q (q (w 0x3efa0dac59d103a 0x1afc35c85650e56 0x13942a388cc95b3 0x14bc26984b115b2) (w 0x34f44664b63836a 0x173c2588ad909ca 0x211c0728b631386 0xd540988125060a)) (q (w 0x3f406a810106c2 0x6c40d987610376 0x6d22e7c091106a 0x3429785fd1386) (w 0x49409885cf1772 0x6cc3b081bb0202 0x211c41a81590362 0x2072048c43b0122))) (q (q (w 0x2a8c2ff41b18252 0x11f445841b38d96 0x3d642d441b58902 0x1b342c084f88877) (w 0x81410786928b9f 0x20d63548e0a8ec3 0x1a3434981e117f5 0xa8c01980dc9547)) (q (w 0x2e642fe4b63854a 0x11402484f09acf 0xec01f84f09c17 0x108c312877c9d47) (w 0x2aaa773c5c90b8e 0x1c6a7acc6d10786 0x1c727dcc6df0ae2 0x1f641dc4fbb921e)))) (q (q (q (w 0x15c42b9877c9f83 0x127c24984169f8b 0x166c20e85989f8f 0x3f3e29085889f9b) (w 0x3f4632c865d11c5 0x11747e9c5210b15 0x180c6614fd589ea 0x316c11f877c9987)) (q (w 0x3f6648382b49faf 0x16dc0c586050bed 0x231c0a1885c9fb7 0x3f7e3a787629fbb) (w 0x5f2623cc470299 0x1a4a7f0c7a30f32 0x126434d4fe388f6 0xc4c6884fe58c7e))) (q (q (w 0xf8a7f3c34d06a2 0x2df27f4c46d074e 0x1abc2f44feb88f6 0x3fbe0ba8fed854e) (w 0x131436a80e909e5 0x3df62198f7c9fe3 0x1c2c38886e90abd 0x3d5e7ab8dce9fe7)) (q (w 0x16ba7fac6c10e11 0x25027fbc1350a06 0x3fe60728e0b1d46 0x1b1c35c80e70565) (w 0x29ce0738a729ff7 0x311e1468017188d 0x1ac5f08081014d 0x7f40f9836a9ffb))))) (q (q (q (q (w 0x1c6c221868c9fff 0xe9c27150018cb2 0x52414650038ae6 0x15ac2b387dea00b) (w 0x40261048660a00f 0xabc5cd81831405 0x40364c98730a017 0x2782807c1ff0105)) (q (w 0x133406680c706e6 0x40461d783a70966 0xe7c809c0210201 0x3b1e3698ec6a02b) (w 0x405e1c9850b09b1 0x3f6a80cc39309b1 0xfc1e94fdb8da6 0x407630085f6a037))) (q (q (w 0x135280fc143035d 0xa4471190218d8e 0x1242fa50239bd2 0x1f4c1dc50258bee) (w 0x5d457450278fbe 0x40ae07382b4a053 0xa8a2f0c5e10545 0x5d40d6502d82ea)) (q (w 0x40b6138902ca05f 0x17b2818c0d913c1 0x18a43be4d2d9a5a 0x40d60ba8a00a067) (w 0x381e1588e070565 0x3ec281bcf1f1be5 0x18846eb503980e2 0x3d167a280909baf)))) (q (q (q (w 0x3f0281dc6cb0e51 0xe9452c4fc18ebe 0x5942e94a598572 0x12ec35941658baa) (w 0x40fe38b86b2a07b 0x373a820c0d709c9 0x4c407f50438d96 0x411e07080fca08b)) (q (w 0xa8a824c27d1be5 0x267c279504b94aa 0x40161749004a09b 0xaa257ccaf909ad) (w 0x41465a9904f89c2 0x171a829c0170295 0x1ea282ac1e303d2 0x101282bc2dd05d2))) (q (q (w 0x31fc4e9505980ee 0x31d41db4c7f82ea 0x4166282905898eb 0x9e44b3c75312cd) (w 0x3f7e7ef805ca0b7 0x2bb61da80d915d9 0x1bda82ec78f0f45 0xd2a82fc6db0a6e)) (q (w 0x5d44ee506185e6 0x418e07382ae93bb 0x368a832c5652095 0x413c8254da38622) (w 0x413e0ba831918fe 0x198a72fc0491cbd 0x1241ea50679466 0x41ae0a18c98a0d3))))))) (q (q (q (q (q (q (w 0x39b2836c6d90df1 0x15b42ca506f8632 0x18407f507188f6 0x41d609d85d8a0e7) (w 0x37e283bc53f1aa9 0x5ac5594df98ada 0x17246c885c4a0f3 0x41ee139828c9b23)) (q (w 0x1c6a83ec2770545 0x348a83fc56f0cba 0x6ba840c3790a6e 0x1222841c13f0472) (w 0xe0c2e4448998ae 0xed45a94c57828a 0x32fc2ce508582ee 0x33e2843c47506ea))) (q (q (w 0x20d42715089862a 0x1a144ab508b8882 0x423e10581aca11b 0x42463d181730ea9) (w 0xc44849c2450695 0x1b6c28986f6a12b 0x1b7417286f8a12f 0x426e188872ca133)) (q (w 0x1df284ec65b0f45 0x11c1e9509f83ba 0x428e120834aa143 0x1672852c1e10d19) (w 0x1e7c3cb50a78a7a 0x42ae188834ca153 0x189c37b841d0d19 0x110c22383e2a15b)))) (q (q (q (w 0x42a6854817ea15f 0x42c618d83150f4d 0x42ce3298ac91211 0x136285ac4b31f4d) (w 0x76c14650b78042 0x42ee35385e8a173 0x1a7285ec653153e 0x4ac2ce50bf8c26)) (q (w 0x430e06c8754a183 0x17a2862c17b15d9 0xa32863c20b0426 0x9c41a589f90342) (w 0x2fde5fb8b62a193 0x391269cc04d1a71 0x11ac1ff4e458a0a 0x250e1bc8942a197))) (q (q (w 0x1a4a866c12d1ca9 0xdc0d650cf8892 0x1a4a868c3b90062 0x42c2869c44d0886) (w 0x435e1a890d585de 0x1a3c67986251f89 0xc5418d87190d26 0x43663f7857699e7)) (q (w 0x3ee4359865b1809 0x1edc3ce80b90dbe 0x43443e887d90ea6 0x6c0d74c05806a) (w 0x434478890cea1b7 0x138c01a875f0fb2 0xd2a867c4b311ea 0x139a86ec34f022e))))) (q (q (q (q (w 0x5cc3a950df888e 0x23d406b90cea1c3 0x438e06c875ea19f 0x348a872c73517b9) (w 0x1f3420783870a26 0xb0c15f834aa1cf 0x32fc26650e98f66 0x145c3594cbf86fe)) (q (w 0x43ae22489488a2f 0x138a876c57309c6 0x402467c50ef9e22 0x43c63d190b10ae6) (w 0x1be2879c5371a19 0x3e944f050f58c5e 0xb0c3d950f782ea 0x6bc1028180a1f3))) (q (q (w 0xdc0d550fb8356 0xc143a18ae0a1fb 0x440636e86f8a1ff 0x53c0d681c90301) (w 0x16720c0d0fb1f56 0x179438e50fb8836 0x34441a281ab0dc2 0xd2a881c7931f56)) (q (w 0x53c35981e30e2e 0x6b40d790e90bc6 0x1d6c7e087932206 0x177c64245e3888e) (w 0x42c43708cf9069a 0x1aca642c2391a22 0x1e4c0c050e98dca 0x440e3a9875b0f2e)))) (q (q (q (w 0x5cc20783731f81 0x15c418c904f0552 0x441625984e7088e 0x6aa883cf4f0e61) (w 0x1e4c0ba902f1f56 0x6b2884c75b1f82 0x1cb2885c1ab1f56 0xdcc2074f4f9e9e)) (q (w 0x541ee8df0a21b 0x435e86b834ea21f 0x1d6c3d951119a22 0x1b6485a840e8f67) (w 0x43d2889c5710ae6 0x4fc0d350f585e2 0x445e39f896ca22b 0x2aca88ccacb082d))) (q (q (w 0x198c88dcc990342 0xff288ec24518c2 0x14341fec6070946 0x28d4447888d223f) (w 0x448e748887aa243 0x1cbc892c50d01f5 0x3e22893c13521fe 0x2d0e2ee8b430ca6)) (q (w 0x1e9c206831d1bed 0x1d6c7e08c51047a 0x305c44480d7219e 0x23643a088d51686) (w 0x235c182893515c2 0x138c01a80d5224e 0xe0c2dd88f50966 0x433c602440d86f2)))))) (q (q (q (q (q (w 0x23d434984490ca6 0xde41c184b309c6 0x30162be84169687 0x20841238b4310fe) (w 0x16bc21d846b094a 0x1d0c7348acb10f6 0x21f44ca850d222e 0x16ec20688751462)) (q (w 0x1e740c0440d8682 0x2d0e2da87e10f16 0x1d763cd875d01b5 0x44027c4c14f034d) (w 0xe9c4f050cf85c2 0x1d0c1b7437b86f6 0x4d44279101860a 0xdbc79f836ca22f))) (q (q (w 0xecc0b8877c9e7f 0x3b5e76b87a2a24f 0x447288ad1150f45 0x8bc3ed9027101a) (w 0x1b941608ed4a23b 0x1a9c0d085c69dab 0xd1c13b82cb0546 0x1aca894cd11068a)) (q (w 0x17043d3834b0582 0x6bc0b682a1053e 0x420c31a9129035a 0x420e00a90da8c6b) (w 0x30b622084491859 0x269a86dc3330565 0x17ea894d0bd1682 0x2a84159512b832a)))) (q (q (q (w 0x32cc30f8cf0a25b 0x152c4f04cb38e22 0x337a678c0cd0a72 0x3346ce4cdf8022) (w 0x4400b81aea25f 0x23b413e89a2a263 0x2d489751339122 0x12cc2718035225f)) (q (w 0x4647f3513591ea 0x44de066875b0242 0x1f8289cc1331039 0x33c43d1813f0766) (w 0xa8437281a70d66 0xd241898317053a 0x14e409081190966 0x1d6c3aa875f0a9a))) (q (q (w 0xd2601a80b5019a 0x138c01a80b5226d 0x20fc89a88f50966 0x1104224868ca26f) (w 0x23546168cf0a277 0x1b043a187410e1e 0x14bc182829115c6 0x2b8e25984e30996)) (q (w 0x3ec1d3850d1165 0x2b8c46b813519e2 0x2d427180350a9a 0x12cc47a913701aa) (w 0x30b601a8d9c95c7 0x344486e513d89c6 0x44f441f8cb90632 0x133400c80b50eb6))))) (q (q (q (q (w 0x12cc271803515c6 0x84c3d1513f91ea 0x23cc62282fb2283 0x44f28a1cab51292) (w 0x36c289ec8f50966 0x327c4449145826a 0x452611887a2a28f 0x211c8a5c1352201)) (q (w 0x3dc09a88d2a29b 0x86402681750bfe 0x9b40d781a7043a 0x8b467581ef17c2) (w 0x1aec362827f229a 0x451c14b82910276 0xe9447a80d5060a 0x7be89f84b309c6))) (q (q (w 0x23cc6228c892281 0x450c46b426d9292 0xdec150899ca283 0x1e4c1bc83732216) (w 0x12cc27180350eb6 0x9b4459499d91ea 0xd43aa84cd133a 0x9b647a84b309c6)) (q (w 0x22cc0d682a111e5 0x1434026899d04da 0x35409a80fb01ee 0x450425984cd11ea) (w 0x1d5489f81ef227a 0x13342718019006a 0xa2c25988f5016a 0x103a0f7c83b15c6)))) (q (q (q (w 0x1c8438f84490dbe 0x2b8e0f081ae84db 0x440a0f7c0cf03dd 0x2672881c01906f2) (w 0x267625984e307ba 0x6bc89ec0a31fbd 0x450618e8cb6a27f 0x50c138813d1209)) (q (w 0x3c445f28486a287 0x2674220841b1be2 0x1fac26685950252 0x1d7c2a087510fb2) (w 0x2d425984e3006a 0x40224ced13511ea 0x1ea43ed823d101a 0x1c7c13684490dc2))) (q (q (w 0xa840ba853d0e42 0x6ac266853118a2 0x4400c80172262 0x138c47a9135133a) (w 0x7be06781ef0966 0x180433385b71dd5 0x14f636790da84db 0xeb44cec7db0fc9)) (q (w 0x1f6c8744c51874e 0x1aca86dc3a718a2 0x4d407d50e98fca 0x453e45288d912a6) (w 0x454611e82330f45 0x1f7a8a9c4270c6d 0x45228aac5490a6e 0x18342ed423b8476)))))))) (q (q (q (q (q (q (q (w 0x3f7c0d551498c72 0x1d543d1823b040a 0x4566172907aa2af 0x440e1d683dd2205) (w 0x456e36e82e70df9 0x457613e8b330521 0x225444f895107f9 0x21e24a8c89b1142)) (q (w 0x21d443d8a31223e 0x4484444511f86e2 0x25441b8911f16aa 0x44f40d6511f86e2) (w 0x44f667884cca243 0x367260cc2391831 0x1b8c359515f816a 0x300660081a6a2c3))) (q (q (w 0x17628b1c1751dc1 0x443426651658e0e 0x459e21186fea21b 0x1d548aa8fa3099a) (w 0x213c494884ca2ab 0x45942db884a9253 0x16dc8b251699602 0x6bc1ee913ca2cb)) (q (w 0x45ae36d9010a27b 0x3da8b6ccf11449 0x37c420d9121024a 0x33c40ba804d099a) (w 0x3547e091090112 0x1d543b784b309c6 0x45be47a80d901ae 0x195c3d1827722c1)))) (q (q (q (w 0x213c73d883aa2c3 0x21d449a88d6a2e3 0x1b5c8b8917391b2 0x1334359852f107e) (w 0x3f7c0d785c30b7e 0x46405145bf8966 0x35407b40a3823e 0x20fa8b8c04d11ea)) (q (w 0x2fc2206c0cf081a 0x1d7c4078fc10cc6 0x45de16386b2a2eb 0x6842e091798546) (w 0x3e4c427517b84ee 0x21d48a688d6a2fb 0x45f4206514d9136 0x1bf2206c0cf229a))) (q (q (w 0x69c36d85c30226 0x138c7e0817521ee 0x5b48ad87a2a2fb 0x6bc0d6813f0b86) (w 0x460649880f6a2ff 0xecc4a8917f009a 0x138c1d280d522fa 0x23d406c80d70eaa)) (q (w 0x153426683711916 0x32548ba517d8966 0xb24091517f9f82 0xa7c1a586b3025e) (w 0xf6c88580a10542 0x22467884cd07ba 0x53c0f181e50392 0x1e243c0876f227a))))) (q (q (q (q (w 0x1dbe3ad87930eaa 0x1acc68886e306f5 0xf741b9910b053e 0x1e4c1a09137099a) (w 0x1d6c1d687e50ede 0x36427180cf074e 0x12cc89a88f501ae 0x460e0978122a27b)) (q (w 0x1e8c11d81dd03be 0xa7c35982c90dc6 0xdcc1bd910b02da 0x44f467884cd07ba) (w 0xe9c1d687e50ede 0x1e0425984e3019e 0x1d6c3c987550f12 0x44d447a80d901ae))) (q (q (w 0x5d40e48f8883bf 0x10242128fc122de 0x1e4c25984e31be2 0x23d406c80d70eb6) (w 0x1acc0e587f48edf 0x44fc3f2829f029e 0x110422583b32242 0x47c29c811919e2)) (q (w 0x12cc271876f099a 0x35c3ad87930ebe 0x37c23b7c8f501b2 0x44dc88484cd0812) (w 0x35c1a082431fbe 0x33c0ef876f01b2 0x44d447a84b309c6 0xb14091478183de)))) (q (q (q (w 0x8ec13b8f810546 0x44240ba8fdf0136 0x37c420484251f82 0x20ea04dc7550996) (w 0xb168a6883f222e 0x77c3b7822d0f02 0x77e89a81ef019e 0x12cc87986db0225)) (q (w 0xbec7c441138a9a 0x1024868915502ea 0x44c8088df10136 0x33c0ef854d099a) (w 0x1d7c3ec84b309c6 0x36406b875b0f26 0x45b204dd13511ea 0x147a0efc4b3074e))) (q (q (w 0xa8c89086ab0222 0x45d42418213042a 0x2fc40ba875f0fd6 0x45c409291611f82) (w 0x40bc87b81a7027e 0x3f040ba8bf10b66 0x35c06c81df0eaa 0x23d425984e30996)) (q (w 0x26c1bf81ef226a 0xc5c18991148223 0x3ea10ad0dd0542 0x8544a8893112aa) (w 0x110422483b30d26 0xe9406a83710222 0x138c04d81df0eaa 0x23d406b80d90966)))))) (q (q (q (q (q (w 0x16fc6764111a26a 0x5b4150829f027e 0x112c0519121227e 0x4641a48cf10882) (w 0x1334090811f022a 0x26c0ef87550222 0x12cc27181ef019e 0x44d447a80d701b2)) (q (w 0x1e8c8bd8c988147 0x2fc464a823d0d0e 0x4463aa8fc122fe 0xb7c1a6810d0c69) (w 0x9146888fdf0626 0x1d7c401875b0486 0xdfc088843f081a 0x138c0f7809b03be))) (q (q (w 0x23d406b80d90966 0x47e051822d226a 0x48408c8fe70589 0x28c116811f099a) (w 0x36425980cf0eb6 0x28e89a88f501ae 0x1d5410a869322f9 0x103c224844103be)) (q (w 0x23d406b80d90ebe 0x12cc2718c8b0226 0x47e35586f68227 0x81c2e182158546) (w 0x3444631915702da 0x44c64491510476 0x28c2a684cd188a 0x1d543ad809b03be)))) (q (q (q (w 0x12cc27180d901ae 0x26e066913511ea 0x28e44a91491141 0x21dc43e8ebb10f5) (w 0x150404d411390fe 0xd400c915e83bf 0x44c4be892a858b 0x4a47ef41139976)) (q (w 0x102420d91090b2e 0xd41628f4b1be2 0x2d426684e30032 0x33c04d84b311ea) (w 0x44481742c583be 0x4a42208f111fbe 0x1f6489a85990b2a 0x289426683830ebe))) (q (q (w 0xb1404d81ef03be 0x12cc2718035016a 0x1ccc46a409b91ea 0xfa41c341118e6a) (w 0xdcc1d7837a83bf 0xb162868e2083df 0x43f21a4c6e9082d 0xb40d5440d8062)) (q (w 0x103620684e70066 0x112e39f87411135 0x30aa241c2e90695 0x23622dfc6cf0666) (w 0x18d641f87370e86 0x1dbe39b87351135 0x3efc3c0c737107d 0x1fae13a875e8f13))))) (q (q (q (q (w 0x3f02495c0d709cd 0x254627082a702ea 0x40ea051c0a31139 0x344469d4ced8cce) (w 0x2df43ed877d00a6 0x1ffc11787589a77 0xb40198633035a 0x110c22684e71d22)) (q (w 0x407269dcd3b088e 0x388636585b70cce 0x3c4636783330e55 0x43cc37f84231a75) (w 0x139a69dc4b3191a 0x103c3bd844701b6 0x3442598ef7000a 0x14c1f3477b8192))) (q (q (w 0x5d42f64ef7875e 0x2c141ee81809e97 0x15ac423418189ce 0x404686a834e9f13) (w 0x4076121812721ad 0x435638a865321d1 0x1e4a86bc1e7035d 0xfa488583870f96)) (q (w 0x110c273802d0066 0x139a874c001088e 0xebc029910b0066 0x43a43ed8b7d0f26) (w 0x91479750fd8002 0x442618890dc9e5f 0x2cb452789c116a1 0x237c44888ed04fa)))) (q (q (q (w 0x1e6c0c0511590fa 0x21320c0c0b50f26 0x440c27351179a42 0x440e00c84b31b3a) (w 0x445441d91171079 0x4424395511790a2 0x442639a86e70d9e 0x20f289bd1031be1)) (q (w 0x91442888472212 0x442688a8565222e 0x21ac43686e71e21 0x4574452511790fe) (w 0x18d488b91471102 0x44262b291152212 0x43f43ed81812205 0x606259801906e6))) (q (q (w 0x174a89ec01916fa 0x32140d7514d8d7a 0x139c02e83b90bc6 0x36743b187d1203a) (w 0x10343a787530eb6 0x15cc14980c70276 0x640c084b304fa 0x60641e85710ae6)) (q (w 0x10342f1c0c719e1 0x9f425982930276 0x20f425984cd190b 0x20ec88485730302) (w 0x20ec8a3883e8303 0x26c42781812213 0x106c8604181819e 0x132c2b3856b227a))))))) (q (q (q (q (q (q (w 0x45562a084cca28f 0x20fa8a3c4b3228e 0x20ec8a3883d193e 0x21b439b9116a28f) (w 0x451c427511790fe 0x606067809b0302 0x3dda08dc11b069d 0x451e4f386cb0cea)) (q (w 0x1c344248dbb11c6 0x36ec46a51618dce 0x1b9c088916111a2 0x45b630085d2a2c3) (w 0x23ac2db916f8c72 0x45c68b088e111ce 0x3d2c8b8824521a5 0x45d62b28447089a))) (q (q (w 0x227a5fec0d717f9 0x451e49a8961228e 0x40fe13c903f17f9 0x1c2444e86391141) (w 0x540d5517b92fa 0x6e7d2875f0036 0x112c46a914b1141 0x91486e514ba2f6)) (q (w 0x21e4710887aa2f7 0x3f028bec87710fe 0xfaa8bfc01903de 0x4d458451858022) (w 0x18d446c88a5230f 0x4d45578368a313 0xa4435d8c2aa317 0x226c724830511f2)))) (q (q (q (w 0xc148c5518d91a2 0x4646018910aa31f 0x4644273519382e6 0x1e343a980d902e6) (w 0x4656067883aa323 0x45848cbc2450d29 0xee28ccc3db160a 0x464c00d87cf02ea)) (q (w 0x439c1c387950f8e 0x187c8cc47cf8816 0x238a873c6e70e12 0x4ec8b4829522ca) (w 0x34448bd81af1092 0x442c13782770536 0x1d6c3f0878b0d66 0x641b8875f0e9e))) (q (q (w 0x439c06387350dce 0x12cc58283af0e6a 0x187c83a50e787ba 0x41d61228695035e) (w 0x16dc83a916f11d5 0x211a83ac8e711c2 0x2c141ee907521ce 0x12cc27087cf07b6)) (q (w 0x146400c83710aca 0x1acc14e917aa0eb 0x1cb214ec7e122c2 0x17ac32886af1946) (w 0x2e92873c1751e96 0x1c1c42485d90d6e 0x69c09d82950602 0x9bc13b829f1a22))))) (q (q (q (q (w 0x439c3f0829d0d66 0xdc41a082990e6a 0x6405a875b0ebe 0x1a540f381a6a2cb) (w 0x1abc1f0824522c6 0x439c2f5910b0222 0x1762088c01902ea 0xa7c3228d1113b2)) (q (w 0x1acc2af85b704ee 0x4443f0829d11a6 0x1594264916511a2 0x1d6c3af83710136) (w 0x2d43a7878b019e 0x6425984e701b2 0x2d406c8df110a2 0x144428c907509ce))) (q (q (w 0x33c04d84b30816 0xdcc1dc41118032 0x139c0ba8f9b053b 0x1f5400180d71f4a) (w 0x15dc3f687ef2322 0x33c04d84b30222 0x3e4c42341118032 0xdc4088843f22ea)) (q (w 0x4468ca809b0302 0x144c223854b1f35 0x1fb4066919093b3 0x139c05a85130aee) (w 0x41d625984cd13b2 0x3d2c748916110a1 0x276483a8443089a 0x12cc08884cd0a5e)))) (q (q (q (w 0x26c06781810aca 0x309c8824111a32a 0x43c24ecc31917fa 0x1d6c86e822f0472) (w 0x276406c917b0eaa 0x12cc00c9191100e 0x309e827831917fa 0x41d609081190699)) (q (w 0xc6461390f1899a 0x44442751058966 0x26c0678181220a 0x1b2c6188f768223) (w 0x30c48c7889e9863 0x46248c6855b220b 0x458631a917d22e2 0x45848a890d70d21))) (q (q (w 0x5ac0b68fa90f46 0x1e2c359910b04ee 0x1d7c3aa874f0fc2 0x1f3c1d783db07ba) (w 0x201c2bb85110a32 0x159425991910fda 0x462443f469186e2 0x640638690a1af)) (q (w 0x143e790d88d23 0x5d41da8b051f4a 0x6425984e10d22 0x156c882883a8d23) (w 0x48a089c6e70226 0x69c0a781e503c6 0x211c097811322a2 0x9dc14f910b00b2)))))) (q (q (q (q (q (w 0x146428d8df10d66 0x1e2c2bb840b0a22 0x1d3c3c387ed0fc2 0x3648c8875f0eaa) (w 0x1a4427390e7016a 0x6426585650966 0x451a089d0d70c6a 0x439c423883b1f26)) (q (w 0x435c089843f088e 0x45b2089c5650c6a 0x247c43d81e58b6e 0x318a28dc87710f2) (w 0x1e3c641823b03b6 0x10348c990d104ee 0x1f448bf81ef1e1e 0x1a4600c84b32322))) (q (q (w 0x1f943eb829d0fb5 0x12cc3488003207e 0xa7627085730ae2 0x434413b878f22a1) (w 0x247e3e88f0f2326 0x12cc8c8917f03de 0x18ac34741ef8032 0x1f743d191510fb6)) (q (w 0x5b438c831d0fca 0x7bc7d28bfd207e 0x15cc2b884b3053a 0x24d441d429d8226) (w 0x14bc86b883f0fcb 0x60404d8113099a 0x33c37981110966 0x2d46784113833e)))) (q (q (q (w 0x44c2b984e701b2 0x1bcc0c084cd0136 0x3102678c4b3033e 0x1f5c3d387e30dc2) (w 0xee4641823d0fa2 0x3f0281fc0012262 0x247e81f9191123e 0x3eea81fcef70bc5)) (q (w 0x1b5c33086b30536 0x1f5c8a587e3101a 0x6ac1168c830fa2 0x4400b91310772) (w 0x76c3d150d98002 0x434413b878f1906 0x1f44787840d2326 0x247c86c91911f82))) (q (q (w 0x14bc0898573207e 0x33c427084b3099a 0x33c37981810222 0x247e063819f0136) (w 0x39a4286903f10dd 0x14bc48f887510da 0x33c2b284b3099a 0x44c2b986f30222)) (q (w 0x454248fc19f0136 0x1a3434a90d504ee 0x694633823a99e3 0x460a633c7551fbe) (w 0xb248ab823b03ba 0x442c14f86b30dc2 0x1e0c3aa8fab18ce 0x43663a7878b000a))))) (q (q (q (q (w 0x1e9c89f811703d9 0xa8c0b681a30112 0x1d6c35986e10e2e 0x4ec64b80a283db) (w 0x1c5e137829f034e 0x22409180a1025d 0x6b4482816d03c6 0x7b437082c9035e)) (q (w 0x33c486c87170d66 0x106c1b98423084a 0x1d7c2658371081e 0x143c1875b0eaa) (w 0x33c2044c019016a 0x146c207841b0846 0x1db43c387e10112 0x46443af87550eb6))) (q (q (w 0xa7427380b501b2 0x12cc48f83710032 0x1bcc08880cf0302 0x26c08985730ae2) (w 0x1c647a54089833e 0xa5413789510546 0x69c09d80a3060a 0xdcc2118c6719e2)) (q (w 0x444259840f0836 0xdc408985730ae2 0x442c3ad87550036 0x3e94576874f0f16) (w 0x33c00c808902ea 0x67c37981810136 0x33c4162887a8143 0x106c1b9842310de)))) (q (q (q (w 0x21b44ca8743081e 0x1d543ad80a110ea 0x159425980190036 0x15cc2b88111019e) (w 0x2bb47d2809b0226 0x1bcc0c0808902ea 0x178c26640a1833e 0x2240ba8aed0142)) (q (w 0x26c25981130ae6 0x2260cf86f30302 0x1aca050c27722f1 0x2843fa823b0e2e) (w 0x1d7c379910b1fbe 0x28e3a7878b0eaa 0x4a47ef824d035d 0x72c160814f0246))) (q (q (w 0xa7c35987f50592 0x1d7c37980a302da 0x1d3c3c580050f06 0x1a541048664800b) (w 0x108c21280050d1a 0x103c273841b06e6 0x15ac3af917f0fc2 0x26c04485670ada)) (q (w 0x201c3d684cb06e2 0x1bcc0c080192322 0x16259819f019e 0x36427381ef0d21) (w 0x60406784b3000a 0x2242b3856b0de6 0x1aca002c19f0136 0x1f8c3e180a3994a)))))))))) (q (q (q (q (q (w 0x436a089c7d10fb2 0xee41b98c5122ee 0x2ff4273816d0226 0xc06b80b71f4a) (w 0x33c259883b000a 0x15b42b586f30302 0x67c04d80890ace 0x1abc10982a2800b)) (q (w 0x5d47a585eb0cc6 0xdcc2678fde8227 0x159c2b5840f0836 0x6c265809b0112) (w 0x2bb43a7878b2216 0x640ba80cf1f4a 0x140cf86f30302 0x1604484b322aa))) (q (q (w 0x1d7c09590fb081d 0xd14868412f8032 0xaa420d83730b3a 0x3640b990fd09ce) (w 0x12cc8c887d1025e 0x15ac3798181019e 0x140cf809b0ace 0x7b600c84cb0112)) (q (w 0x7be3f187f70d65 0x1f441dc837321b5 0x2ff4273831303de 0x7b400180d7016e) (w 0x15ac37981810966 0x26c04485670ada 0x12cc8aa8005033e 0xf846f841ed8112)))) (q (q (q (w 0x13342ce910b0836 0x1d3c2a0812b0f16 0x5d47d28aed19be 0x604044800503da) (w 0x67c06784b30de6 0x2dc0518bfc800b 0x6400d875f02da 0x1f7487e801b8f86)) (q (w 0x15b42b5840f200e 0x45c2ce40898ace 0x108c42780a38dfe 0x22426580050836) (w 0x67c067809b0966 0x106c21180a28113 0x2240c0913d0147 0x26c2b3856b019e))) (q (q (w 0x2132044c4cb033e 0x79c0a741ed958e 0x224753884e83df 0x1e92044c0050966) (w 0x1e442da86b3057e 0x425c87981ef0f16 0x640c0913d0a32 0x33c874840d0006)) (q (w 0x8ee259819f0136 0x139c35983dd1685 0x12cc88180b5016e 0x1aca14ec019019e) (w 0xe1c05b87c70b6a 0x44f428c829d1f46 0x604067809b0966 0xa7611d8019033e))))) (q (q (q (q (w 0x8ec14e915f21bd 0x12cc0cf80190136 0xa76016910a8477 0x3eac86884e70066) (w 0xee427342bf881a 0x1f5415f915f0583 0x15dc3f687ef0f1a 0x102c1b98423140e)) (q (w 0x26c259823b0812 0x132c0cf8181019e 0x1a5211dc0890032 0xb2634686650466) (w 0x8ec1eec54d0999 0x6060cf84b30302 0x43f427383af0f9d 0x33c04d84b301b2))) (q (q (w 0x7a4319423b833e 0x69a212c6f721e6 0x10948a882c903de 0x33c14f910b07c2) (w 0x9dc0cf809b0a32 0x1bf40f38ae2884b 0x442c0b687a705f6 0x9dc21284e7221e)) (q (w 0x103c3c585190d66 0x37c440191130fc2 0x1d7c3aa874f0eb6 0x4644403809b0476) (w 0x8ee259819f019e 0x28140269181107d 0x43a42738df101aa 0x12cc063823b088e)))) (q (q (q (w 0x2240cf809b019e 0x213c00c84cb0302 0xafc00d423b800a 0x1fcc3c687e30faa) (w 0x642bb87ed0fde 0x6c503884e8037 0x102420583730846 0x33c04d84b30476)) (q (w 0x6040448005033e 0x874523401b8996 0x1cf409a918b06da 0x142a6884e8113) (w 0x6e259801b099a 0x18ca0c0c6dd1881 0x1a9c37b86fb05f6 0x14c3ff8c93147a))) (q (q (w 0x1ed43af8b05075a 0x31c051840f16fa 0x67c04d85670ad6 0x12cc75380190a7e) (w 0x4ec11681a68147 0x6a11dc29706ca 0x28e002884f0146 0xca411d82db21e5)) (w 0x23b9262 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1139465687145291817),(13,3763586198833946165289),(14,62871669684270893737582734),(33,13825794191),(49,72846340893919642727358599),(54,7969916788280344584325),(68,9408915961610824564917),(70,539804728798110070748749037703),(72,1008923427472842921),(77,756656420283916329),(80,441397847418920998),(81,3689785711740225847337),(136,415985333590077034011120115753),(137,906210194052750808203372453929),(141,418870503634608176),(143,68726725247027),(151,240188176235980161777615912966),(178,71335183677961894102401192),(192,563003834994483255),(199,855784546259615879),(216,9664471073),(217,77077544414117043620905126),(218,1080973868241920017),(231,220455974060076),(239,802215371554238147716746117124),(242,1085497268072390852),(246,1148524019999572080),(247,10773389486384832880644),(262,30239925592079),(264,990910679573176521),(266,4612172457768839995430),(285,32071296826448028760114602669227974694),(310,1148550411634647238),(317,15089697890763104739346),(334,722987208006798498413236248580),(342,105014636109975),(343,104465886920854),(347,1148540514956067020),(352,807167736432570919158875865094),(354,9445818456959444656288),(356,906210194089666827543739220009),(388,9445872508950931742893),(402,1432213955031851062),(404,106115690905654),(405,4648863265240792809516),(414,9372053980518184034454),(420,139105066926284),(445,1825632291587963895034968969199622),(485,999917878962151559),(494,68725181661252),(503,990909030104375495),(510,72846304040972138493558980),(518,391858250309730311),(519,224306412503116),(541,9445746396616225054880),(549,1157564208629153856),(552,38387453479846891496267846),(553,572019280922140745),(577,292768064196706349),(580,33853465129440271045066768),(589,131398552559654),(596,9445818456959444779153),(615,53332488618001),(632,999917878962077846),(635,1013428127551529110),(647,8265105231901711663254),(651,441403896880578610),(654,1040449725517078678),(662,9408852908469007302810),(664,53332421550148),(670,1148524020133937302),(700,4649007398023202455628),(721,1157548814125170824),(735,1148557008100139191),(743,9408852905719624155286),(752,4095641109555126394930),(753,51132995584006),(764,1071984270166769830),(766,1026939476592099475),(794,1157564200911634496),(882,14905536733288342437946),(888,9076816018191502762162),(918,1153061708313116862),(919,9298185943824139460677),(935,213856219611140),(936,53332622876704),(937,216055242866692),(938,218254266122244),(939,1153027620096827559),(940,213858904293420),(941,222652312633348),(942,1328591578431897606),(943,224851335888900),(944,62127776063527),(947,3318025),(948,3350793),(949,3350797),(951,1157565308946088000),(952,3318031),(953,3350805),(954,3186967),(956,3252503),(957,235235811505279897966119133190),(958,3320765255823988736044),(959,3350807),(960,141304359002176),(962,3350811),(964,9482765982246688776256),(966,3219749),(967,3252517),(970,3350821),(972,3252519),(974,3350823),(975,216057927548972),(976,14646976032994075500562),(977,217707194990636),(979,222105241501740),(980,224854020571180),(984,3350833),(985,17531416866987303042596868),(986,213861052039244),(987,216060075294796),(988,220458121805900),(989,3187007),(993,3350847),(994,1040435979809554582),(996,3252549),(997,3318085),(999,9135444642592312081245971531685912535772162236420),(1001,3252551),(1003,3318087),(1005,222657145061452),(1006,218259904036963),(1007,217709342736460),(1010,1148557007965921332),(1012,3318097),(1013,1842001388075270148),(1016,1148557006153900192),(1020,3187055),(1021,9408979020803848470741),(1022,69219341984054532276715580),(1026,567041827846159105529970335794),(1029,486444289657053225),(1032,454900949786730537),(1033,140202833862860),(1034,1085494518890438791),(1035,959377234770149510),(1036,1139534415078695046),(1037,8892362091552025682056),(1050,572019281391935567),(1143,463922444504809545),(1144,1107989974220185750),(1145,69827377741886),(1146,51682885672982),(1147,563009333223923780),(1148,140200686117036),(1149,69825297276990),(1150,77077323026176458423279776),(1151,9408812373322977894598),(1152,463909248217432086),(1153,463922444504735766),(1155,1071984270166614182),(1156,572024230469492798),(1157,1153061708313116883),(1158,120960977666261),(1159,67624126308374),(1160,51682885394454),(1161,9445872506202152960213),(1162,34088551882774),(1163,1153061709319864540),(1164,9408839395470833500310),(1165,69827377725500),(1166,972894631594893445),(1168,1153060609405583580),(1169,60480052568134),(1170,977380080823631924),(1171,1148557007965921468),(1172,9445881509553116250224),(1173,391858252256043027),(1174,633891797232867035849656401960),(1175,192970331111500),(1176,12953329760),(1177,1148557009375428796),(1178,1148557007965921461),(1179,77077323035185857238147232),(1180,9408979012007419617453),(1181,119303454752840),(1182,119303454769224),(1183,15100813376),(1184,64987179143083960426365063),(1185,454910297179234340),(1186,977386677893398592),(1187,74357498236005668642955430),(1188,69827377872990),(1189,572017632124526614),(1190,572017632124526662),(1191,9335025395928628043977),(1193,1144033610820223048),(1194,14563409992),(1195,69827377872958),(1196,1153061709319864508),(1197,1031448024156020871),(1198,977381180335259702),(1199,572024229194113079),(1200,1148557008301686972),(1201,837769048171552933),(1202,16577429685),(1203,387322213545590788),(1204,106115355779241),(1205,9445818439364976648352),(1206,9445818456959310438560),(1207,77075773310486788989911072),(1208,96113661366432238636785710),(1209,9445872508951536042172),(1210,1148550412171165868),(1211,12617949331),(1212,9445818439365111021737),(1213,968384434159108228),(1214,9445872513898734166197),(1215,14765711573),(1216,1148522370866495638),(1217,855784545856962695),(1218,77078355922228152618000549),(1219,8412688185644134318230),(1220,9445872497403912134830),(1221,8560262140434176327816),(1222,609131789255712075312540549152),(1223,105015844151461),(1224,9445872508950931939516),(1225,140200551833772),(1226,810736450055700532),(1227,963858837386477632),(1228,8892375584755768656008),(1229,56631627382820),(1230,3763586205431351590988),(1231,116010759012502),(1232,1139534415481462938),(1233,1148518522240155798),(1234,1148557008301629628),(1235,572019281996005438),(1236,1144019321397624999),(1237,1144045712428294318),(1238,981903480318476494),(1239,572019281996038214),(1240,572019281996062790),(1241,8892375573760652378248),(1242,8560158544446727987336),(1243,572008835561537558),(1244,14429642884),(1245,10134519894),(1246,968374537145335958),(1247,100615448477828),(1248,12282159236),(1249,8892235973167320187016),(1250,1143997327339405366),(1251,68727664771125),(1252,68727664812085),(1253,563012082607030332),(1254,9076816019291618558130),(1255,88515048603696),(1256,79169199677481),(1257,571992890495352870),(1258,201766424133708),(1259,33854018585810625662386222),(1260,21103421477425145446304637160251375620),(1261,572008834085085206),(1262,38387195238940657437827113),(1263,9445881522749001547998),(1264,3320765255821304053764),(1265,2140029502323630850052),(1266,76171182117838041390874820),(1267,139100905971886),(1268,117112082825309),(1269,68727664771137),(1270,32989040255012),(1271,178676679950412),(1272,4612194984565687156772),(1273,572010484829143110),(1274,9335097462319832735940),(1275,9335097462319832735908),(1276,34088551882790),(1277,463926291520200745),(1278,486444291267928132),(1279,9224412492627606724791),(1280,454892702644117542),(1281,100617327853740),(1282,391859902127611912),(1283,69827377856604),(1284,571992890495377446),(1285,9335160511064878760114),(1286,8412616123095850721344),(1287,8855464076159572877366),(1288,508960090381426720),(1289,633898146676441616215547707565),(1290,9445818464106941382829),(1291,633901471333153050184327495884),(1292,140204578291884),(1293,562985691106377760),(1294,563017031214440493),(1295,633898146676441610708996030496),(1296,38388007008284184792236081),(1297,508960090515308561),(1298,454914145604223049),(1299,114905475416096),(1300,130300517498972),(1301,633901471333153050184327233708),(1302,138001393885276),(1303,9076816018191838306482),(1304,8412616116498780954676),(1305,201764276387884),(1306,8412616117598292582454),(1307,563017029805252677),(1308,1085493419378811013),(1309,103366375415972),(1310,508960089106333704),(1311,436899746289025041),(1312,508960089106333764),(1313,495452588020785190),(1314,67627213692996),(1315,106115557138606),(1316,68725651431484),(1317,563000536661000252),(1318,454910296977907782),(1319,12148162733),(1320,900799097895395409),(1321,9335097462319832473764),(1322,69825297104947),(1323,436895898602676292),(1324,609126650398519927660924878935),(1325,122602056810528),(1326,9224227824150620070042),(1327,9445881522749001547966),(1328,314473646348514927369418973228),(1329,30240126844950),(1330,53332622680096),(1331,7969952822018387345440),(1332,391851654179504150),(1333,8560320698775009263749),(1334,563017031214735452),(1335,68725651243059),(1336,9371909852130196578344),(1337,999917878962200759),(1338,563017031214342189),(1339,123708548391072),(1340,83018967040070),(1341,1134986275296976928),(1342,67626274054214),(1343,125352715100269),(1344,131947905556553),(1345,1135012672032907442),(1346,572024230469419055),(1347,9445746397715198877729),(1348,120960776314949),(1349,130299712094256),(1350,118761685950660),(1351,88515048620092),(1352,59380406312996),(1353,9445818464106941358256),(1354,14430150852),(1355,60480052420678),(1356,495452589698629654),(1357,9445602264933125587089),(1358,1153060604975915181),(1359,572024230469492830),(1360,106115691372716),(1361,307043285955912527111399260236),(1362,633897844481704544924962390160),(1363,74357239914028594649227462),(1364,4685981958109867147281),(1365,9076811514592278274246),(1366,972895730301067411),(1367,9408852893623721042080),(1368,9408965501208202059959),(1369,60480052568102),(1370,69827377668156),(1371,1107994922022486151),(1372,12147204133),(1373,5192920848324896149784143857320140),(1374,1144046262788087982),(1375,38387490413869084560539692),(1376,55312156700034667538595903),(1377,8781695141208258961583),(1378,972877037261029509),(1379,1148550409084117152),(1380,67627347927110),(1381,77380587521266241387438240),(1382,77380144799411771631329440),(1383,77380144799408473029337248),(1384,69827377668149),(1385,563017031214735420),(1386,9076838540034976899143),(1387,563012082606833700),(1388,9445696852070775922783),(1389,508946894630821896),(1390,9445602264932722991264),(1391,16845865141),(1392,1153060607593250997),(1393,490917101146767368),(1394,9445818439364976763040),(1395,1040435979809603759),(1396,463926292795432998),(1397,131398552535110),(1398,463918594066268167),(1399,121504558719036),(1400,609133602644441497256705409062),(1401,9445602263833748177041),(1402,1148524020133937318),(1403,9076811516241478590614),(1404,8117526774608332341284),(1405,103366240837765),(1406,463922444504735782),(1407,819750800968704151),(1408,9445872513900143747260),(1409,8855473099851636269140),(1410,463918595878494230),(1411,9076843046387410083975),(1412,1153060605781254304),(1413,75566055071195379099189394),(1414,124807187701924),(1415,9408884439714182512806),(1416,15235195044),(1417,77380661420849018577494191),(1418,77380587521266241387331744),(1419,9408852906269715513494),(1420,8892371100950437871782),(1421,360328106927792145),(1422,9445818439364641202336),(1423,508966136420106257),(1424,77380329122715877623849120),(1425,1040432131183132807),(1426,38085295888482371839295534),(1427,495452589698654246),(1428,5192928283521619084813092766679174),(1429,1135012671898640556),(1430,125906229543045),(1431,9445881521099733713007),(1432,1108016912255041711),(1433,9445881522745175892149),(1434,1107986125795221654),(1435,1040435979809628310),(1436,109407715909714),(1437,70126220906302428157116551),(1438,9408852906269715611798),(1439,117659959222405),(1440,100615380787239),(1442,572019282331623472),(1443,9408965512753543889007),(1444,1080943079768596521),(1445,69827377668161),(1446,69827377725505),(1447,9445602261084432236694),(1448,1148518522441531542),(1449,56631627399206),(1450,1148524020133961878),(1451,9408947495607329104049),(1452,7859218307238809895077),(1453,7969952817076222886035),(1454,8855391997672062066729),(1455,72846304040972138493558920),(1456,8855337954475728314409),(1457,10256777048639016419346),(1458,1139534415280120018),(1459,9445746396616224669791),(1460,139101174472878),(1461,138551150149807),(1462,35737685065760),(1463,9076870068535266418886),(1464,972894631594369157),(1465,72846304040972138493051015),(1466,1135007166018068534),(1467,77380661402831873436532908),(1468,1135033556780195901),(1469,1135017062092513341),(1470,30226466255621554296102916),(1471,309519165997544756919897989124),(1472,1130533264211607716),(1473,77380587570812985120686244),(1474,963869838073323654),(1475,125355601207437),(1476,8560329705973257527462),(1477,8560329705973257527465),(1478,5192923329040936262423042153939113),(1479,77380144857964065217847501),(1480,9445872513899875238061),(1481,77380587633869427754893516),(1482,77380587588826834210062549),(1483,140204578439349),(1484,125906229469331),(1485,1148518522240204950),(1486,4612194980715517452305),(1487,72846082639502610793832584),(1488,250093509938992619872183500836),(1489,8486403092793753395252),(1490,633902378470275642222282490038),(1491,14647106647829904506884),(1492,14647138180724011745284),(1493,8855473082259450224692),(1494,9371972920119111884869),(1495,508942496181780497),(1496,100615448576132),(1497,99517749076101),(1498,100617462030469),(1499,9408924968811891458255),(1500,990910679572594820),(1501,9408924972107942928520),(1502,454896551270432809),(1503,9445602261084499468448),(1504,1139534413736370321),(1505,120960574963781),(1506,553998283530739753),(1507,4612194980714644938793),(1508,103908211294240),(1509,7047444454062500708488),(1510,563009333827960868),(1511,3136320334185749331972),(1512,508960089106317320),(1513,508960089911697440),(1514,6936790978778857381956),(1515,1080994217999302821),(1516,1080994217999442085),(1517,9076766473646993752159),(1518,9445881522749001416894),(1519,12617998517),(1520,106115355779217),(1521,869298093987987519),(1522,4685981958111746252841),(1523,69825498669118),(1524,1837530776884428881),(1525,4685896383670841393178),(1526,34155733477832071730741252),(1527,9261373529272213880982),(1528,495452590638030889),(1529,508942496047636512),(1530,7121280982050014674960),(1531,25994192765705135744663556),(1532,141304224292990),(1533,37480722248671019093557292),(1534,47832917008403),(1535,4501496501875354673202),(1536,119685796211885209341468708),(1537,69825498669088),(1538,1148541615004565708),(1539,1153060608666992766),(1540,633902378470248625024578281678),(1541,1080994217999442092),(1542,633901773896658352168154661036),(1543,45633893752854),(1544,75319768064036),(1545,1153060607593251003),(1546,108313439215748),(1547,12617965749),(1548,35737148137504),(1549,1026932878649893029),(1550,463924642386993193),(1551,4422100146564705233573334823796868),(1552,9445872513899875115196),(1553,9408812373322977894601),(1554,69822679752751),(1555,21103522909280809386446478865194188841),(1556,247725470047715335),(1557,9408979023552426025150),(1558,319785261900906500),(1559,53332018855968),(1560,77078356093389130801299660),(1561,563012082607079492),(1562,1134960438116220960),(1563,572025879736918076),(1564,4612194980717128228900),(1565,175375997321260),(1566,4648867771589467684908),(1567,4648867771589669011500),(1569,68725651243067),(1570,8389361723),(1571,247606143699950350403966746630),(1572,9408965508355497582782),(1573,508963389318750249),(1574,69827176046639),(1575,141304224292976),(1577,1148557009039663292),(1578,532369229695794860247216554038),(1579,454917444138770437),(1580,9408979020804653588671),(1581,33853243727977340482420752),(1582,37480832969667857997201452),(1583,37480832969667858198544433),(1584,37480832969667857997201457),(1585,33852284393686771224117264),(1586,59380406231045),(1588,1040453574143418569),(1589,307042983687456031321362907180),(1590,981902929958609095),(1591,3099395317541934088198),(1592,9076798001594171465878),(1593,9408979023553701462238),(1594,25994783138088232987705348),(1595,7379562373944026071057),(1596,9408979020803647135934),(1597,160951247718107404027761311748),(1598,9408924967160811806901),(1599,4685936903971114770473),(1600,118209782145156),(1601,30239858483222),(1602,55315034387606567406649385),(1603,247725470584791078),(1604,68725651152941),(1605,68726255427661),(1606,68725651284027),(1607,309518863138783445221504286736),(1608,68726255394893),(1609,56631425687559),(1610,56631627227183),(1612,59380540940324),(1613,106115020210340),(1614,463924644064911433),(1615,139101174423733),(1616,11953868506667541897220),(1617,105007051849766),(1619,77380661380308928101482672),(1620,59380540940356),(1621,14610258205025279508553),(1622,1139516820879220900),(1623,9482446177196128600118),(1624,55531578957860),(1625,77380587498732848476364868),(1626,29319882625419318772744236),(1627,69825297104955),(1628,69825297129531),(1629,1157494381789184064),(1630,3431436710868706017286),(1631,454917444139106381),(1632,9445881516150925017278),(1633,9076870067985376272585),(1634,9408924972110828986569),(1635,141304359002224),(1636,103908211408928),(1637,35738289135648),(1638,1153060609606778989),(1639,4685909891720273322016),(1640,68726255132717),(1641,572025876515348512),(1642,563009333827764284),(1643,108312969494662),(1644,4612140933121606918180),(1645,74357461157846294518423702),(1646,76473450488747290592059524),(1647,2751774725),(1648,631425591586592153365460287678),(1649,1040449725718405270),(1650,968378385771700374),(1651,91812442480648),(1652,90712930852872),(1653,132504104681649),(1654,9445881521099398504638),(1655,972895727079120967),(1657,2576145824641522858286720779542576),(1658,972895723387936791),(1659,14610325770565971460142),(1660,69826370846779),(1661,1135030266232520901),(1662,9298167939327409692882),(1663,77380661434359820882550991),(1664,9408979020801700782261),(1665,1085469776657350801),(1666,9076653868811559428119),(1667,68725181653069),(1668,33853944789827131569438764),(1669,15053047628335000698926),(1670,68725651497020),(1671,77078097884011393944461478),(1672,1819489987478298665),(1673,571992890025566240),(1674,74357830281905344559374511),(1675,1148557009375109293),(1676,77077913371529712034717846),(1677,9408947493957323702462),(1678,7969961829224622252167),(1679,77380661420849020725026988),(1680,9408979020803646873781),(1681,50583642480708),(1682,1139540462862303419),(1683,9408947495606255362220),(1684,463901000940683272),(1685,463926292258414633),(1686,67103352950408152362049574),(1687,70126220906306276918108296),(1688,8412688192243150422148),(1689,463926290647785513),(1690,9445872508951535780027),(1691,77380587633869974691815598),(1692,108311089848390),(1693,11419096708230192896311613370872914966651284283396),(1694,68725987065888),(1695,68727664812097),(1696,1824027674583752780),(1697,563012082606932016),(1698,121502545199136),(1699,77078245480477032680317118),(1700,436900845800652817),(1701,7822068058931142991945),(1702,16845807780),(1703,9076798001593969074199),(1704,9297978721614351212598),(1705,4501446951832817950743),(1706,6678284360167790911561),(1707,4612194980717128228932),(1708,118211795820677),(1709,70125667467949770584162437),(1710,68726725247067),(1711,562985690770808864),(1712,8523395679932774949014),(1713,574473094970082794893887996036),(1714,609136625549358428175966994566),(1715,7969952816526467080339),(1716,8560262142083443769477),(1717,574473094970082798742581878982),(1718,463901001410486308),(1719,633902378359595187678180262094),(1720,67103352950434537419497510),(1721,126452360945775),(1722,8191327264457543311495),(1723,8523395679932774531204),(1724,77078319244940828349309135),(1725,9445881522748665798861),(1726,436892599463739424),(1727,563005485335814217),(1728,1067478469435760772),(1729,277331515718200808123054522372),(1730,463906499438460975),(1731,463901001544548359),(1732,56631426162767),(1733,14462814868921438027822),(1734,9076667379610442653865),(1735,1148538315999994054),(1736,88255311515560969450618884),(1737,563017030878896181),(1738,1076486768202145926),(1739,1013431426489106636),(1740,123709890928846),(1741,33853944789819433645621292),(1742,243207025469734916),(1743,53332622876737),(1744,571992890830938144),(1745,100616454529047),(1746,104465885880343),(1747,515044718975902386180341244036),(1748,77379554490087314904653984),(1749,1035950524204638342),(1750,110510717608068),(1751,118760745992325),(1752,1139534413736353952),(1753,9445881522748464226476),(1754,9335178533710866424028),(1755,122601385640006),(1756,1139534415280120004),(1757,9445872513900143747292),(1758,42540427909024748703890405990354649232),(1759,1139543209829392544),(1760,4612194980716322824252),(1761,1148550411634352305),(1762,454910296508121096),(1763,1108004267871322247),(1764,9076798002144061571255),(1765,83019436843090),(1766,9408979023553701093566),(1767,9408979023553499766974),(1768,508960090515644448),(1769,118757994406021),(1770,972895729294057607),(1771,4612194980717127925777),(1772,99517815898244),(1773,1035950523265114246),(1774,4990042280206309504225034221305990),(1775,80274080735366),(1776,9445881489759759859872),(1777,40878466961410820634091620507504132230),(1778,122606351818844),(1779,463918595744276548),(1780,14496825479),(1781,9482599339721070387333),(1782,1044961020786155684),(1783,83019436843093),(1784,30225949719762040749342724),(1785,1026920232789540996),(1786,121506840191070),(1787,2576145822525718206518734099038252),(1788,55313042283370591749333065),(1789,8892375604550803300525),(1790,508960090515800137),(1791,1062977070912282788),(1792,9076770979996407218326),(1793,68010194880092556976603304),(1794,9408979023553701093557),(1795,74357424264358147099312296),(1796,131403518713964),(1797,999917878961823879),(1798,37480832969667857997201445),(1799,990910679573217349),(1800,1031445275377049801),(1801,9445881505702342967468),(1802,454917444139032612),(1803,1035925232349929606),(1804,69520245214845237038596230),(1805,9445872506202488479932),(1806,77380144848956865694474416),(1807,563000535318634528),(1808,1148550411634647206),(1809,108314513285254),(1810,8117526774614171492486),(1811,9445881516150320775343),(1812,123709823819986),(1813,77380144799411771899830473),(1814,76473450434700800018350225),(1815,74357719601440902302261449),(1816,9408884439714182586569),(1817,125906699329705),(1818,77380661420849022000488670),(1819,9445881521099398504670),(1820,8781695141208057897161),(1821,1085491219885859020),(1822,9445881514501254799550),(1823,9445881516150522241214),(1824,75321446023236),(1825,8523368657784919343254),(1826,118210990252182),(1827,1031443076219551945),(1828,1148557008569901229),(1829,9335178527112722751676),(1830,77379554490087314904318097),(1831,9076770979996205965462),(1832,118761551708365),(1833,9408879927867479834831),(1834,292768063391268881),(1835,4686035998007800373303),(1836,1013428677710028996),(1837,9076798002144061571207),(1838,9335137996365948010660),(1839,9076770979996205637767),(1840,138546988695614),(1841,1139528917520589001),(1842,1153060607929000124),(1843,1130525566757953671),(1844,9335065933273747882177),(1845,125908377215123),(1846,572025879736934462),(1847,77380144848956864553558185),(1848,125908847075529),(1849,118209647952019),(1850,35738154827793),(1851,77380144857966262831538351),(1852,1013428677844263047),(1853,9335178524913699397813),(1854,571992890830938160),(1855,1153061706366836926),(1856,9445872495206566863053),(1857,7969930299079227113605),(1858,8781695141207319584934),(1859,9445746397715736690881),(1860,571992890495377430),(1861,508967235931873297),(1862,1135039063399170237),(1863,9076798003793396162695),(1864,508967236401635369),(1865,562985691106394148),(1866,127008023060627),(1867,77380144848956864486310063),(1868,1049465172316979241),(1869,70126220906302428560302216),(1870,53330676531260),(1871,65289927291497307614773383),(1872,4990042282019735149658621567631494),(1873,999917878961578119),(1874,633902378027517763353822347440),(1875,563003285440184388),(1876,83016819294246),(1877,9076798003793396162710),(1878,1062977070777917636),(1879,72846340934460285912645768),(1880,35738289086496),(1881,8560329682331811217544),(1882,972888031169265799),(1883,972888032712851591),(1884,9335137994716412084412),(1885,1148557009375502556),(1886,13503584177088541343783),(1887,91816133935174),(1888,1148524020133838998),(1889,9335065929974743187652),(1890,1148557009039925461),(1891,1040432131183288470),(1892,118760477474949),(1893,292763115588943889),(1894,1144037465621381325),(1895,97311141642300),(1896,8302025743848535490655),(1897,12282405028),(1898,122106156919098101251711024),(1899,30829748465705265861550086),(1900,553978492321488928),(1901,125906363785385),(1902,562985691710398496),(1903,423386197419933718),(1904,255035295166724126634533765124),(1905,1144046262788145329),(1906,1031427681311695017),(1907,279804977871408416812245041188),(1908,1040435979809603750),(1909,9408911461862038323398),(1910,589329584920792348176835461254),(1911,38386715538020300621275180),(1912,88859848212345678522023942),(1913,1040457421293019305),(1914,79171347292193),(1915,391853304319385607),(1916,563003285440069692),(1917,123709689569481),(1918,423386197889835030),(1919,9445872513898734149806),(1920,69827377766453),(1921,563017029805056045),(1922,117111478550664),(1923,117111478624416),(1924,1013431976379072695),(1925,16617114660564635238629881849370001412),(1926,563000534513369133),(1927,391858251249369095),(1928,9445881521098123124919),(1929,4685909891719199383574),(1930,64383048409795006278131837),(1931,68725987065921),(1932,1148541614467629239),(1933,68723839320096),(1934,563012082607030308),(1935,117112082866309),(1936,631424986976139899957829845014),(1937,3006791),(1938,139103322169557),(1939,14161453220),(1940,5192923331761425220963724221186220),(1941,125908511531209),(1942,1148557009375518910),(1943,626473221911529387229417119776),(1944,9335178463332792803345),(1945,490936345016475718),(1946,4686022496006085025847),(1947,1153061708312854623),(1948,1153061705090981983),(1949,631423777755100336306609701014),(1950,1153045212618539184),(1951,9445881489759290130592),(1952,572025879535558743),(1953,9076798001593970114583),(1954,959377234502000809),(1955,5172638443557316751253578446143660),(1956,1031430430090764457),(1957,495452588557656105),(1958,92919471194247),(1959,77380661294717437517594704),(1960,1031445275242807497),(1961,74357498236005667703169159),(1962,8560081978854747472005),(1963,77078356160951919358492861),(1964,8523409192380991725769),(1965,572010485164728352),(1966,77380144799410671918325920),(1967,114905475432480),(1968,69822476669742844266422359),(1969,1080994217999302833),(1970,118758598508677),(1971,954875284611965093),(1972,77380587593332632860598448),(1973,67103352950408151892246566),(1974,77681453772975111538917512),(1975,139102919524565),(1976,66498004196050639363276864),(1977,563012080190726176),(1978,980486596373007170792585642030),(1979,9408979023553500029150),(1980,463901001544704022),(1981,2990417),(1982,1153060606586691772),(1983,995412079304810661),(1984,33539064520742),(1985,463901001477644326),(1986,92918531563652),(1987,495452590436966473),(1988,123151678365775),(1989,495452590638293065),(1990,66498778815166203975770182),(1991,9408979012556504359090),(1992,1139534415615705294),(1993,139103322218702),(1994,77380144799411771899814089),(1995,9445881516150522306705),(1996,10846928735012546469897),(1997,4649011904371877331020),(1998,121502545084448),(1999,508962288800735305),(2000,9408839397120100843670),(2002,47832447107091),(2003,563017029335531597),(2004,13503584176538181550119),(2006,118761685516435),(2007,123709555220616),(2008,123709353894024),(2009,68725986893841),(2010,8818336396986193051784),(2011,1144031959606591520),(2012,69826371084375),(2013,572017629976780822),(2014,139644487065687),(2015,139652338819167),(2016,30830486416546749686530052),(2017,139646366089276),(2018,38386900045993434027507756),(2019,123709689569425),(2020,138544975429664),(2021,1080917243191697440),(2022,53332622811168),(2023,1008928926910300366),(2024,1080990362929848399),(2025,1144037465621504206),(2026,5152341173534926836468239774138518),(2027,18611017558423014092934938014148599854),(2028,74357719601440899416244374),(2029,1071983720276615337),(2030,8412679160296561352741),(2031,2656412220204165152772),(2032,17531416839961858464342022),(2033,508967237542551600),(2034,77380587593335931865243849),(2035,14905261978522136944672),(2036,436896997912944708),(2037,2292159902540267738383500297412612),(2038,495452587550883862),(2039,495452587550908438),(2040,999917878961954963),(2041,77380587570810235804811452),(2042,1153060608667254963),(2043,9445746396616157954241),(2044,8191327264457542975623),(2045,118211661512887),(2046,58337533764411983830040709),(2047,9445800424966601416864),(2048,572024230469533775),(2049,572004986935435337),(2050,454899300049502253),(2051,1783478785128718412),(2052,13503521126143398363185),(2053,9408695262137929769110),(2054,77078245480485829779841196),(2055,130305819279501),(2056,14905541204448215695392),(2057,118760477556869),(2058,7969948315127138263200),(2059,120960574890117),(2060,990910679573143685),(2061,963883583378350217),(2062,1819524072808456209),(2063,454892702644117512),(2064,118761551593651),(2065,972894630118334624),(2066,9076870068535266394247),(2067,30830929165428868883472390),(2068,3800484190580187258921),(2069,1108003718115508390),(2070,463904850171043881),(2071,463901001410486280),(2072,222855504085979446974875844612),(2073,309519165997544756920166334510),(2074,3800484172986658979881),(2075,68916630976875698041798824),(2076,1013427027637182597),(2077,9445881521099197178046),(2078,549493036447842323),(2079,28110735422357807953379369),(2080,423386199232012307),(2081,9408979019154983493822),(2082,972883632451625096),(2083,118761685409928),(2084,1026921332502495364),(2085,572008833883758630),(2086,74357129233564150579642518),(2087,4685936913316963606569),(2088,31133566525269388095316006),(2089,1315079681447624741),(2090,55531914371117),(2091,1842007985816510510),(2092,8560257638483816398993),(2093,3173087706696638316548),(2094,161082346160172),(2095,68726725238869),(2096,68723839320112),(2097,118210252169382),(2098,1004372540053184550),(2099,38085295888475773427105836),(2100,1035941177416278183),(2101,486445391383273513),(2102,69827377856572),(2103,4686036006804967137335),(2104,4685981954812607651913),(2105,972865490509766791),(2106,6241656894),(2107,6678284360168126455881),(2108,91816603738213),(2109,32989308690468),(2110,34088820334630),(2111,572024229798355023),(2112,563005484866117705),(2113,37936372719621),(2114,463926292795170823),(2115,3726683708984293662752),(2116,69826370871355),(2117,4685981953163004616783),(2118,4686036006805369921598),(2119,283753167957860360),(2120,143617668984422448746939432964),(2121,508942496182009897),(2122,860249655597301801),(2123,68726725271643),(2124,68726724976693),(2125,1153061708313116735),(2126,14610393325660497461292),(2127,27203708975711765798461486),(2128,963883583378350231),(2129,508942496182009901),(2130,508967236401504301),(2131,436895898468458528),(2132,30829748429675369062522886),(2133,105007723020320),(2134,563017031214809165),(2135,52232104517700),(2136,1819524072808636460),(2137,572019281995808830),(2138,563017029469773901),(2139,990910679572619397),(2140,270245118056210477),(2141,67627347927078),(2142,572019281996005414),(2143,77380144857966262361653417),(2144,53332488618049),(2145,14647106637931078631428),(2146,56630687752199),(2147,56631426015279),(2148,2398355985748178935849),(2149,7969898772232433369169),(2150,436884902143926289),(2151,68726725025851),(2152,98531217785703672605704233),(2153,62128782958640),(2154,1000293939306824141793743487026),(2155,9372085469425852481588),(2158,4362584112),(2160,14499388562457818710020),(2161,15089828495700107870212),(2162,9408979023552627589310),(2163,77380661294669605875671081),(2164,16617276991650148049874006127336038407),(2165,572025878461669447),(2166,572025877991931983),(2167,807167736690847856388574085126),(2168,382851052867166270),(2169,68725584339004),(2170,563017030409134125),(2171,2089311044680208033113542966165508),(2172,14905252968024146075666),(2174,16617276999079299553541270505456476167),(2175,1139534415548391605),(2176,9335065917328211706016),(2179,631424986976067842365536960592),(2180,1139463486578278452),(2182,123313828206972439588618313),(2183,30225949715258441121996806),(2184,14905541204448014311456),(2185,15053115190025522962517),(2186,9297726534879094947892),(2187,76472749255711228795732020),(2188,633901772974222062692798636192),(2189,4058770141607484596265),(2190,1405115744344751100185138006473791084282847238),(2191,23295224899442457648096036723265724606231785947188),(2192,108902321440319556095613549205903391113220),(2193,72542190500184229759320105),(2194,123708548317334),(2195,2089311044680134223620899460161575),(2196,6752183940748373975134),(2197,74357498236005667501957255),(2198,9076667379610442629270),(2199,46732868247558),(2200,3221561349),(2201,76169005104756330836492342),(2202,51682885673014),(2203,136127403847022550397793906633824574423044),(2204,15100813328),(2205,62129655373895),(2206,136128733176457622849378271202510285209641),(2208,69825297080375),(2209,2576009637333004807194080471728132),(2210,139103321989301),(2211,631425892895669318738854592576),(2212,9335137994714801275044),(2214,1130533264413204676),(2215,9371621598664233386048),(2216,1783487578738401321),(2217,13429788191944442880044),(2219,1460477107318442163061161361195012),(2220,68723436593188),(2221,68726725247035),(2222,1153061709319430325),(2223,29688357502980),(2227,563000536124137532),(2229,37783470176378294438010951),(2233,67707963335075671623598132),(2237,62126769553449),(2242,43985364615173),(2243,1153060607928836277),(2245,9445881507352281579701),(2248,7971234588540125643039092055883780),(2250,1474645),(2251,508966136890007593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e6c11d8177226d 0x31c0cf80cf0136 0x12cc2a684cd019a 0x5dc14e84e68477) (w 0xa763c68753076a 0x26c2bb840b0475 0x31c066829d0fda 0x8ee259819f019e)) (q (w 0x111c874915f09cd 0x8ec41f429d8812 0x133414e80a30036 0x26c06780cd0a9a) (w 0x33c41d84b3033e 0xccc5908e068477 0x44f214ec27d0d9e 0x15c42b986d9216a))) (q (q (w 0x12cc2a684cd0476 0x8ee0cf80cf0136 0x22655780890e59 0xc9a15fc0d51609) (w 0x44c62282a30cae 0x3d2c2f5844d0d5e 0x1f3c2bb411382ea 0x28c0898447075a)) (q (w 0x464440387ed0f7a 0x133404d875f2226 0x67c0678cdf0a9a 0x6c0ba8fa515da) (w 0x1442784b30476 0x4bc70f8d3a800b 0x15ac063812b05e6 0x1429f809b0ace)))) (q (q (q (w 0x12cc7538019033e 0x108c87e91368037 0xbcc26690f30dfe 0x12cc06380cd0a9a) (w 0x140cf80cf0136 0x437415081a68147 0x139c3c58d1103de 0x3c3c223874f0eb6)) (q (w 0x1bfc3f686ab0aee 0xbcc8c890f30df6 0x31c066854d188a 0x67c067809b0966) (w 0x6e051801b000a 0x6c0518c2707b9 0x67c067809b0966 0xc5c3d3401b800a))) (q (q (w 0x31c87e812e8147 0x15042ce84cd0836 0x15ac06784b30256 0x6c088809b0ace) (w 0x316a002c005033e 0x139a00dc2330462 0x6c86881ad005a 0x1bfc0b781170b3a)) (q (w 0x103409f85c30efa 0x401c3e98755210a 0x6e622856b0ace 0x2f34088cab90dfd) (w 0x1ecc35941138c42 0x425c2e185bd081a 0x2654892416f8a32 0xb6c88f83d3052e))))) (q (q (q (q (w 0x4ec2e186ff0d1a 0x453c0159085081a 0x139c42380d522be 0x10fc2238443089a) (w 0x136c00d816f1f36 0x16ec0cf809b019e 0x289464580cd018e 0x311425984cd000a)) (q (w 0x281c13d8bfe8037 0x311400d86d92226 0x33c04d84b3099a 0x15340638005033e) (w 0x5be598900c8037 0x43740d3820b0f45 0x18bc20691570eaa 0x1bfc06380cd0b86))) (q (q (w 0xbcc6228a25099a 0x6c00284b30a9a 0x8c68ab8c008037 0x1d542de862f0302) (w 0x8c63aa82308477 0x8c435382fb0df9 0x103411d915b0b8e 0x170c84b87de8463)) (q (w 0x8c43aa809b1916 0x289426680c7019a 0x14259819f0a9a 0x153437f423b8036) (w 0x4484103821484f7 0x113c13d8117023a 0x1e8c0b6823b0886 0x60409f809b0eaa)))) (q (q (q (w 0x33411885c30b82 0x13340cf8a25018e 0x1400d854d0966 0x47408f8f0e823b) (w 0x31c06682310b86 0x12cc2a68a25099a 0xa5a00dc0050036 0x103441f813b060a)) (q (w 0x401c4278755222e 0x213a08ec5650ada 0x31c08e8215a212 0x33c04d838306fe) (w 0x12cc00d8005033e 0xb0208ec4b3099a 0x8c600180d721ee 0x4fc86882070f4d))) (q (q (w 0x421427382770552 0x3647878173081a 0x1f6c3e982310eaa 0x8c62b58567200e) (w 0x24c442786351611 0xe0c118883f1076 0x12cc51284cd06fe 0x33c00d811d000a)) (q (w 0x3f1211dc19f0136 0x9dc154813f063e 0x3647878173081a 0x15c42b987df0eaa) (w 0xe0c1bf80c70476 0x26c259811d099a 0x226a08ec005033e 0x150410a423ba2e6)))))) (q (q (q (q (q (w 0x85608e801b019e 0x213a160c5410239 0x14bc160823b21fe 0x20ec067801b023a) (w 0x315c87b43dd819e 0x16cc6959085197e 0x2292205c0050966 0xf7443688a3228e)) (q (w 0x6c2b280cf0476 0x85420582c10a5e 0x67c04d811d0a26 0xf7600d884e8477) (w 0x1034137813b051d 0x47425985e31e1e 0x26c11d8573042a 0x8561ee8305033e))) (q (q (w 0x14344378a31207d 0x85443a887d1cd2 0x6c2dd8565019e 0xb04002811d0a5e) (w 0x67c04d823b0ae6 0x3b54359411d907e 0x2dc88e90270b66 0x1f6c8af812f09ce)) (q (w 0x1b9416f8ed8842b 0x1e8487c8cca8477 0x1704095823b0d66 0x1f6c10a8003081a) (w 0x13341c1837f200e 0x1406784b3144a 0x159c2b6856b0036 0x150408e819f0136)))) (q (q (q (w 0xe0c1bf82308037 0x26c2598a25099a 0x150400d819f000a 0x128c24b864a8037) (w 0x1b9c49c85a50e12 0x457441e42158e6a 0x211c42882318e6a 0x403459889e68477)) (q (w 0x1b3c3738a4f0522 0xb0644488d904fa 0x8ee1ee801b0475 0x109623584a32245) (w 0x8ee067823b1075 0x1d52227c6531d21 0xa4c09d840d018e 0x1f7c1c1883d04fa))) (q (q (w 0x15c4266837f0ae6 0x26c00284b30476 0x146e067883b033e 0x384a2bbc6cf1a3d) (w 0x16d613e87351272 0x109628684250b49 0x914679811b0695 0x46e0cf80050136)) (q (w 0x32144118e2d111d 0x1f6c80e91390236 0x6c2b288470a96 0x15cc28d85130a5e) (w 0x47411d819f0136 0x46e067883b07ba 0x210211dc01b108d 0x15947c98955042a))))) (q (q (q (q (w 0x8ec51283dd0b76 0x13341bf8f9b087e 0x26c00d80050966 0x1094437451b833e) (w 0x214439a8f930a36 0x33c7cd843f089a 0xf7400d809b0aca 0x474266837f144a)) (q (w 0x8ec00284b3033e 0x194484d9050884b 0x159428dcbf102ea 0x8542ad8c308b7b) (w 0x16f44aa88411096 0x20ec2dd85650e6a 0x33c212851110a2 0xf7408d801b0136))) (q (q (w 0x12cc11d8005144a 0x1b2c5d2423b833e 0x1cd44b083011096 0x102c00d884710a2) (w 0xf7411d852f0a26 0x4741a0811b0532 0x20ec0cf809b0aca 0x40c44ec401b819e)) (q (w 0x15c4002838306fe 0xc645fe809b0ae6 0x46c0cf811d0036 0x46c00d831921e2) (w 0x52a002c4b3023a 0x188461c86ff03c6 0x26e3378a468037 0x46e39e873b11a9)))) (q (q (q (w 0x33406383b50ea9 0x12cc64587df09ce 0x78e0028838823b 0x5ac515849b1095) (w 0x184c4e189b51e8e 0x1cec133884100f6 0x213c2dd9077109a 0x1e3c00d884e8477)) (q (w 0x13341c1837f200e 0x78c14584b30476 0x24c40f6401b800a 0x7b4089884e83db) (w 0x9c4787401b8036 0x20fc00d919483db 0x8ee51288b48037 0xd9a00dc01b10a1))) (q (q (w 0x291c6f0409b8136 0xe0e79f824f04b2 0x2e7c07e83a514f1 0x3faa1eec50d00f6) (w 0x37b2205c59d17a6 0xe0a212c1590c1e 0x1aec693449b8e7a 0x56471982930606)) (q (w 0xdbc12c88f88a23 0xdc421245bd86d2 0x12cc42788491d4e 0x4d428888d08b83) (w 0x187c8834511958e 0x17641ab86bb0d82 0x5647198b110526 0x4942c983831092))))))) (q (q (q (q (q (q (w 0x13341b880190816 0x1594259856b0ace 0x1cf409a80888c6b 0x13341b887fc8113) (w 0x5647198b1105b6 0x12cc31a88d111ae 0x1442044c5650112 0x1594044884d0b82)) (q (w 0x214400d81e3232a 0x2c4416d87fc8037 0x144601683e88113 0x2260ac8089052d) (w 0x2dda00dc01b107d 0x25a231ac6cf1326 0xa5c148898504fe 0x34044bc4691860a))) (q (q (w 0x23e44b4836c8dcb 0x1cdc2de830705fe 0xc1439b86e48dfb 0x1c5e4ca86fc8dcb) (w 0x6c0f186912329 0x1e0e06790d68edb 0x26247a486eb1e51 0x25ac1278a9d12d2)) (q (w 0x25a2127c3052202 0x1e1e1b78369065a 0xbfc5b48969177d 0x3ef43c147878f0e) (w 0x6e41f801b0eda 0x1db635d827f1749 0x1cc23c1d15d0522 0x1e46360827f12ea)))) (q (q (q (w 0xd3c3aa80d91905 0x1e9a3d0c31717fa 0x1e843d2cc8d1c3e 0x1ece43388550f5b) (w 0x139c05a80d9025d 0x1ec3098401074a 0x20f43d087a50e5e 0xdc425987b3084a)) (q (w 0x324c778472f8032 0xe942d984e70f67 0x184c5dd84011096 0x1704512884100f6) (w 0x1e6439782991072 0x106c2c990070fb6 0x159c2b5800508d6 0x1d3425984cd06e2))) (q (q (w 0x6c86083410b1e 0x1e3c2e1814c8803 0x1aac803828d1e1a 0xbb437f86fb0846) (w 0xd44103834c8b83 0x213c176872f8f4a 0x106c2c987db1076 0x12cc26685670ad6)) (q (w 0x1f3e17686fe8f4b 0x243a3e9c86b1122 0x1f5685a86ff0686 0x6c20087a52181) (w 0x643d6884e8803 0x20f409584b3099a 0x159c2b590070fb6 0x22444547a58036))))) (q (q (q (q (w 0x108c3ea40899122 0x37b23d6c4b3099a 0x237c45981590c22 0x35404487ad0fab) (w 0xdcc2ce81250a1e 0x13243d2837f0836 0x13341b8858f09b6 0x1e960f184b30036)) (q (w 0x184c70981511365 0x44c420884d00f6 0x3b6c4278849144a 0x12cc0f187a504fa) (w 0xa32200c4010aca 0x170442747a58d56 0x6400284011076 0x3efc00d84b3099a))) (q (q (w 0xf74447440189b6 0x2242dd8113146a 0xdc400288551112 0x209a044c4b3099a) (w 0x3dc5028a7700ea 0x78c092805b0a1e 0x1d6c3b1872f024e 0x2d406c82f30e9e)) (q (w 0x132422384e701aa 0x133400c800509b6 0xbcc87945c18966 0x6c04485c11f36) (w 0x1bfa044c84f0802 0x12cc266842305e6 0xdfc1b887d50b83 0x1cbe25984cd06e6)))) (q (q (q (w 0x22439785c110cd 0x2232044c01b000a 0x11342ed85e70c0a 0x170c7cd888b088e) (w 0x1aac353828d0276 0xbb430f86fb21e6 0x1442a886b0fa6 0x22426683710802)) (q (w 0x311a397c4b30036 0xbb4786828d0b86 0x3240f682710f9e 0x1cbc41d84b3099a) (w 0x170400d8089000a 0x76c1a541ed8036 0x1e9a2e0c28d188e 0x21f2397c2dd05d2))) (q (q (w 0x22604481ed019e 0x1ec5dd811d11a5 0x12cc51288ab11aa 0x182c08e88e283db) (w 0x143403d83dd0806 0x1d8e25984cd06e2 0x4745cb8e35115d 0x7b43b188b10e72)) (q (w 0x15941d2844709c2 0x28940f184010682 0x1b3c00d81130966 0xf74471411d8112) (w 0x5ac5a988d3115e 0x139c06a8ec71346 0x78c13e8401023a 0x22408984b3144a)))))) (q (q (q (q (q (w 0x22d41ee88ea823b 0x2894089811d11b2 0x21240f184010966 0x47604481e31db6) (w 0x6c08e851913d5 0x7b63d286fa823b 0x1f3c17685198b86 0x272a3d6c8530ec7)) (q (w 0x28c41ee887b05e6 0x1d8c2dd84b310ea 0x47441d43dd8f5a 0xb43e581de8ec7) (w 0x110c0a684e70f26 0x3e6c786828d088e 0x1bec879877b0d56 0x1d8c3e782ed0846))) (q (q (w 0x133400c811d07ba 0x100400d80050966 0x22642780890532 0x476286807b173d) (w 0xb6c09d8ba106a1 0x1abc13b82910526 0x1e840978f0f04de 0x15ac00c812b018e)) (q (w 0x13341bf90070ace 0x77e41e84b30036 0x3645be83af09cd 0x31c2ce812f0836) (w 0x1442a812f8256 0x133400c85670ad6 0xf760ef801b0966 0x1094447812b0815)))) (q (q (q (w 0xf7409783711116 0x159c266801903be 0x4be00d84b30ad6 0x1ec53b85a107fd) (w 0x211c4aa8841042a 0x21020efc3a50b76 0x1cd44aa876d130e 0x77c27380d5108e)) (q (w 0x21442dd83410966 0x4bc044801b0aca 0x13341bc81e306e2 0x1db4149412f8966) (w 0x1c0c2ec41df82b2 0x56471981df1622 0x78c42883411092 0x4bc26683710aca))) (q (q (w 0x6e044801b0966 0x4be37386cf02dd 0xa4452789e71f7e 0x5be13e856509b6) (w 0x217c39a8a4f1c25 0x77e13e800510d2 0xa64160873522b9 0x2eb44a98986842b)) (q (w 0x3b6c47084cd144a 0x8544e2827d0966 0xa640b781df176a 0x6e04485650036) (w 0x4652044c37f1091 0x5be2a0801b8036 0x21020efc50f10bd 0x29dc07b804d140a))))) (q (q (q (q (w 0xa845d78928842b 0x212c49185ed1092 0xc045d286cb09ce 0x213c41f873512c2) (w 0x12cc09281352272 0x35410a88388583 0x14259844709ce 0x111c22688470582)) (q (w 0x20f42a6854b1f36 0x6c289852f0aca 0xb841a6421582de 0x5be0b788468583) (w 0x213a1eec54d0035 0x143407e44018b6a 0xf74200440b80f6 0x159400d852f02de))) (q (q (w 0x2ba4472401b842a 0x20ea0b7c16b0316 0x38c4c1401b8036 0x94412e81d6842b) (w 0x10063c5814c87bb 0x6a212c5bf107d 0x166200dc851019e 0x49428745a18256)) (q (w 0x163c26d84c90b32 0x297c23185888b6b 0x264c805476397ba 0x23d406a85b48ef7) (w 0x6c0f185b58a82 0x1a9410e89e68f43 0x18fc24c8fe50e16 0x1f4e50a89928f5b)))) (q (q (q (w 0x136c264849b0a1d 0x23d406a883f1262 0x126e00d87a103c6 0x1bec271916b10dd) (w 0xb6c2a684b314ee 0x1c5c39e887d0b7a 0x126c4ca886d10ea 0x126e3d0801b03c6)) (q (w 0xc5c86e82050545 0x37c431787a3225e 0x108c35586db06f6 0xbcc3aa86ff0df6) (w 0x133464680b5019a 0x23d425984e3006a 0x18142eb437b8a9a 0x2894424450f9622))) (q (q (w 0x143c42545bd9082 0x21042de83ad02b2 0xdc441c840b0966 0x23d406a84cd09c6) (w 0x1e8400284b3108e 0x23c2287c83b0036 0x1cd406a8b351dfe 0x219c47a86cf0dce)) (q (w 0x224238bc00510aa 0x5bc45947d59762 0x8c444891152266 0x35429787170816) (w 0xdec287884711ea 0x5be00d87a10936 0x2104118c3a70bc5 0x8b40de437b8816)))))))) (q (q (q (q (q (q (q (w 0xdec41c449b8d2a 0x23d406a80d909c6 0x14259884702de 0x20ec287801b0f42) (w 0x108c1c3401b819e 0x199c12e869c82df 0x127c20b437b8c12 0x6e00d88508a1f)) (q (w 0xd3a38bc27d1d8d 0x2e2a3d0c317046e 0x2db23f0cec70d8a 0x82c0bf47e38492) (w 0x1fbe30f85c68fdb 0x93e4278743049d 0x2b7c4be47f3908e 0x15342de47f5860a))) (q (q (w 0x12cc719884714ee 0xb6c55a45bd9262 0x6c2b685bd0fef 0x15b449887f28b7b) (w 0x44322dec5bd0036 0x71a3f9c5e30ebe 0x5647a4861112d2 0x16f62de81e28ffb)) (q (w 0x1fce06680c70fe5 0x16f641d85bd107d 0x16f40f185b51261 0xa5c0db836490fb) (w 0xc4406a80f70fee 0x21f400d88f311ea 0x77a482c1e30b7a 0x1426d84c91bde)))) (q (q (q (w 0x21f42da8905049e 0x20ec41f81e30b7a 0xee411884cc83bf 0x1edc3a987d70702) (w 0xdc0bf87970f36 0x3eec15485e5041e 0x4612118c4b309ce 0xe041dc866108ee)) (q (w 0x1edc3a987d7101e 0x5fc3cb879b0f3a 0x1b7c22485e5041e 0x257c06b87212096) (w 0x138c01a80050632 0x93e00d88f50966 0x8c21c0cedb1091 0x2ff42b98571000a))) (q (q (w 0x1c72002c01b0632 0x26fc38b42318cb6 0x1bc00645b59096 0x139c01683e68b7b) (w 0xed42da479b875e 0x102c42043b58056 0xed427380d5108e 0x1e6c41e83b5976a)) (q (w 0x15b425984cb0bc6 0x132e0f1801b0ae6 0x78c1bc83811079 0xe0625984cb099a) (w 0xed43af8089081d 0xe0441e84b31db6 0x132c2668019018e 0x15cc2b8856d0966))))) (q (q (q (q (w 0x2422044c1e30036 0x12cc3f943818d4e 0x102c46843b581b2 0x1844420440b915a) (w 0x102c0ac8b110bae 0x178c266837106fe 0x12cc066875f081e 0x78c2b680d901aa)) (q (w 0x141da831917fa 0x15c42b9808903be 0x2ebc89c40058036 0x44d200dc84d024a) (w 0x77c002824f000a 0xa32002c0cf1076 0x40241a5408983ce 0x3bcc42541df8e3a))) (q (q (w 0x93e626834a83c7 0x1f821dac65b0d1d 0x18e48a6440b8c12 0xc82259cdbb0c1e) (w 0x36f2265c79f0f7a 0x10741f145b596d2 0x178e55e85f6883b 0x125e24b838f07fd)) (q (w 0x9f4527912d0679 0x1f5e6c68a468f37 0x1f5a3f0c565168d 0x406c0e247d784fa) (w 0x21f60aa8a528fe7 0x28fa47ac66b0bed 0x6140e24905825a 0x26c396490f84a2)))) (q (q (q (w 0x1a8204dc73b04ce 0x107c1f1491f8ce2 0x24e639f8dba9253 0x254631c860f0ba9) (w 0x3b945868a5303ad 0x70c0e3821913ce 0x25565228a6c92a7 0x2e924b5c06f1f09)) (q (w 0x1aec14b8301060a 0x16342d249758526 0x1c242088413085e 0x5644a949839726) (w 0xed662683b492a7 0x258a4c2c6bb0525 0x258e148829704fe 0x2a8a4d1c6272065))) (q (q (w 0x111434749b38ca2 0x25ac4a949b58d2a 0x3b224a9cb990c1e 0x1b2c7bb496b967e) (w 0x87c39649bf8ce6 0x279c1ee866f038a 0x157a3c1c7830602 0x276621c89cb8a42)) (q (w 0x1fca502c3c1082d 0xa0c483845f07ba 0x102e0c58ec70816 0x17e2127c31b049d) (w 0xeb44d847f38ca2 0x28d633983d29463 0x3251fc6b70bad 0x8640ce4a45956e)))))) (q (q (q (q (q (w 0x152429b877c94f3 0x2ad616d8be28a6f 0xa9c55bc20b187d 0x2bb6877859495bf) (w 0x1a925a1c49d0b5d 0x1e648034b478932 0x278e0bd89e296fb 0x5323f9c3a50fe5)) (q (w 0x1e343b24b8ba0ba 0x2e5e23583e28f1b 0x28a5ccc60b1d65 0x264c3b140a38626) (w 0x2eb624e8416973f 0x45343844baf8922 0x450a5ddc645071a 0x187c4054bbf8282))) (q (q (w 0x3548944be38e22 0x11f458d4bff89ca 0x309e72488f89803 0x118c5ee4c318e56) (w 0x2622620c6e70e52 0x94c12f86eb181a 0x381a606c36b17c2 0x2562628c2b10eae)) (q (w 0x1a8a633cf2d18b2 0x58c2eb4c838cd2 0x19a420b4c85872a 0x105c24686a4992f) (w 0x174c3748ceb071a 0x1ec077840a994b 0x329265fc18b038a 0x18e45808d350d7a)))) (q (q (q (w 0x332e33a9042994b 0x249c5ee85210ec5 0x25625eec6cb184e 0x37c3e249d993b2) (w 0x8745614cdf9542 0x178e2f185fa843b 0x2da418388f91995 0x32963068ca49997)) (q (w 0x33aa678c6a7153d 0xb347744cf39a6a 0xdea680c3dd059e 0xe344fa437b8c82) (w 0x320e2468c8293eb 0x1c4468fc64103ad 0x1c3435e86eb1a2a 0x36363698fd89a77))) (q (q (w 0x105a6dec6691c5d 0x19c434d4ded8c7e 0x1fce0b587f29bdf 0x1c7c38d8315157d) (w 0x1bac68a81d69be3 0x18046ff4e138d7a 0x38b609583509bff 0x59233ec67d14bd)) (q (w 0xa32717c7090d7a 0x107c5fd4e35977e 0x3a9e2178b929c93 0xc2a33ecc410cf9) (w 0x3a9c3844eb3859a 0x3b1e09e828c9d4f 0x305276ac0530359 0x10f48074c15804a))))) (q (q (q (q (w 0x3b962808f589db3 0x330a778c5851f41 0x13fc5394cc38da2 0x3ca613e8b2c94e7) (w 0x33fa65ec4211979 0x1ce47cb4cff8e6a 0x3d1e39f8f689e7f 0x411a7a4c5051ff1)) (q (w 0x1b4c68a4f5989fe 0x36f63038dbc9a2b 0x4032635c1e118d5 0x1b548264f698d9e) (w 0x3e5e39e918a9f0b 0x1e423b6c27d0ed9 0x74409747918d76 0x3e0e0bc8f82825f))) (q (q (w 0x422a205c6090815 0xc48874fa18886 0x3eae0988ffc9f47 0x17d25b3c12516cd) (w 0x15c4f04fd988aa 0x347a7f2c47713c3 0x347e38687110dd6 0x3fae24686710d45)) (q (w 0x260a7fcc3112059 0xdba4c1c6e90aa6 0xae27b1c70b1ec6 0x42827fec6b50d82) (w 0x3f6c779840b08be 0x1dee023877a8817 0x3f02805c0670809 0x1a3a7e0c6590ca6)))) (q (q (q (w 0x3c8c330500d83d2 0xf8c7f283e69e47 0x308661089589fcb 0x402519ca330cc9) (w 0x1af452985d907f2 0x2a844c786470e16 0xfe61b78369065a 0x294e35b86c51641)) (q (w 0x1cb2807c30117bd 0x1a742af821b0a42 0x36ec31c860d0f5a 0x1b9c58089e70cde) (w 0x86c351455f8e66 0x33c435421b9dfe 0x4076067887e8f5b 0x712818c0cf10f1))) (q (q (w 0xc044f383dd0306 0x8dc3d45033982e 0x279c4b1503f8482 0x345c4c98f2c92c7) (w 0x412c3f98720a087 0x41362b689f3208f 0xfb61f6842b073d 0x128c4f3866f0d35)) (q (w 0x1b9c399855f1602 0x1b14159455f8c72 0x7d40b250518d6e 0x264a845c5b71bfe) (w 0xdee3998f2d06f6 0x194415c83110e41 0x3542fd85f90d8a 0x1b4c4f984e5074a))))))) (q (q (q (q (q (q (w 0x289c352509b8ada 0x105a513c351045a 0x42862a9855b19fe 0x42d614c8bb51389) (w 0x304e4f38c1303ad 0x435e0e582dd188d 0x36e286cc6e90e11 0x3ae286dc3910a0e)) (q (w 0x3ae630086392116 0x105a86fc0d51751 0x249a874c5550aba 0x94c4c450ef9996) (w 0x14421498986d6 0x1b9c5c88916a1ef 0x43e687788509723 0x2fa287dcccf0b35))) (q (q (w 0x2bb62ca8aed0972 0x15b42748fc11295 0x15946a28b909f83 0x1b9c7968e371326) (w 0x43f60c881d69a8b 0x344a6cec40d1b39 0x1ccc46c4d13845e 0x1b4c6f150ff8e7e)) (q (w 0x9048584de38316 0x17e44838a58a203 0x23ec38d83110ca2 0x1b4c2b6909b0d52) (w 0xb7c17787a694b3 0xd348808350a137 0x15c425c8beaa203 0xb8c17a87a697d7)))) (q (q (q (w 0x17fc3628ee8a207 0x23ec1d286510622 0x1b4c27284e91296 0x1fce3f9894aa20b) (w 0x41362b688fb2099 0x364153803709d1 0x11547e384ac806f 0x19444a651078856)) (q (w 0x25367798fdb074a 0xd445a4cb491071 0x44261cb84169fb7 0x1824885c18b14b1) (w 0x2ea42248cf6a21b 0xe225d4c4e91296 0x182c8854cf78f8e 0x139410988faa217))) (q (q (w 0x3c2a5d4cba91296 0x287a887c143027a 0x9148084a1f85b6 0x9c48875011a202) (w 0x2a2e1098a8aa203 0x443e20884130b11 0x2a601280210151 0x444e2b884b909c9)) (q (w 0xa3461281a102fd 0x1d4c3cb82eb21ba 0x4456504831904e2 0x1a54349862b2139) (w 0x42763ef915108ee 0x32aa820c4bb2081 0x32ae7e6859b1806 0x2ef288bc6b10519))))) (q (q (q (q (w 0x5b44fc511d822e 0x4474655511f863e 0x15b45d480d90eaa 0x2ea606280cb04e2) (w 0x159c10383131969 0xd342ce81db0ad6 0x4ac1468dd106a2 0x32d623d827105d6)) (q (w 0x16bc30f846b232d 0x2b5427151218e12 0x448e122883895ab 0x118c2d35125909a) (w 0x18742ff846b2212 0x134583803f07d6 0x1b4c071819501f2 0x142426c837107b2))) (q (q (w 0x4942de8100a25f 0x3ba46e38311069a 0x2db22dec6d30316 0x2d2609281331692) (w 0x2d2489790130019 0xbac2de84bf09b2 0x142436386c30982 0x211c2ac850909a6)) (q (w 0x3480b8840a027 0x448c86e512f81c6 0x340ca82b90622 0x448e26086c70da6) (w 0x44ce0108b4901f1 0x16f489991231099 0x1b1c6dc8559225e 0x24ec1758b650982)))) (q (q (q (w 0x16f642380052026 0x404e28486d31b8d 0x1b1c8098ec90019 0x14246dc8b650982) (w 0x1594734883ea027 0x354897c4e52247 0x14245b284b12026 0x1c822dec5bd0ab2)) (q (w 0x211a56ac8fb15aa 0x44e22dec83b0b7a 0x1f8e092884d0fc6 0xac06580c52229) (w 0x1774006883d10a2 0x2d946dc84c11d92 0x3ea015c5090b7a 0x20ec015893f0a12))) (q (q (w 0x130426d80ec8057 0x105a809c50916ca 0x169a88ac42b08b2 0x445427285650fc6) (w 0x404c02380450bfe 0x1ae425886c3097e 0x15642de8b651b72 0x16f601580d50a12)) (q (w 0x16f45b284b1225d 0xac06a85090ab2 0x364614402b9076 0x1c7c26e90d48b7b) (w 0xc743708cf9054a 0x9c42de8bbf0eb6 0xae01588469853 0x16bc21d8f6f1759)))))) (q (q (q (q (q (w 0x404e39f85090ab2 0x8b41a882db1a75 0x18248098125197e 0x4356369873f0ab2) (w 0x20e417589d106a1 0x27468098133024a 0x435601584db21aa 0x404c69d8d01197d)) (q (w 0x1cfc2ac86090316 0xb6c4084cbf8da6 0x36e473283711a03 0x32fc75c8857113a) (w 0x32fe39f85090ab2 0x32fc69dc1351b7d 0x32fe01584db21aa 0x24fc42882eb1b41))) (q (q (w 0x404c0928cbf107a 0x2a445de402b8056 0x187c65fc1431523 0x3ae66dd870911a2) (w 0x204286acbc31021 0x1ea4685512f9512 0x44ce55087c49a17 0x44d606280cb0eb5)) (q (w 0x44de41d802b108d 0x440a89ec0051086 0x24ec0805103a26a 0x105a49dc04d00b2) (w 0x9c45de51358876 0xdbc10f8b68a27f 0xd540c7514386da 0x39fc203418f96d2)))) (q (q (q (w 0x451e61383910c22 0x40de35c86bb206d 0xe443068ead1c8d 0x15545c94ead8c72) (w 0x16fc199910f0ec6 0x12ba2dfc6e70d9e 0xe448a384071d02 0x452e13a8c6ea28f)) (q (w 0x45362aa84bf09a1 0x1a82633cccb18cd 0x9c47bc4ccb88ae 0x453e2aa89269ef3) (w 0x31666298c5906cd 0x25ac38390bf0741 0x4ec26a84d312a2 0xb6c1388299051a))) (q (q (w 0x3d5c33786b70d72 0x1bf462c8b6906aa 0x21224a8cd7b04ce 0xb6c580896b9a66) (w 0x19bc79b8afca17f 0x2c047568b691082 0xc4485f8bbd1092 0x254441c8175205a)) (q (w 0x212c13886e709b6 0x3d5c8a74951907e 0xca441e86cf0ec6 0x3cde389858f09b6) (w 0x15543838ea50b11 0x254479b4ea58e5a 0x319c41f4951907e 0x1ec4e14f3792a2))))) (q (q (q (q (w 0x18e4300908a9387 0x1ae436382b0a117 0x139425884d2a17f 0x20dc24a86a0a29f) (w 0x212c57e8840a2ab 0x360401381bd02d6 0x245c2b28ebb09ae 0x19bc35c872d1d4a)) (q (w 0x142c2c784db1b9a 0xbfc4b488f916d2 0x213418386fd01ea 0x21341338c589b9b) (w 0x27ec4254dcd9b9a 0x135c1b888491072 0x3d5c75286b91d76 0x2da447c8ceb0cde))) (q (q (w 0x163c26d830705fe 0x20c423e88ae9d4b 0x207423e8840a2af 0x1cb42b2859722b7) (w 0x316413586970362 0x314c297864111f2 0x21342858ea5124e 0x319c42645979b9a)) (q (w 0x5d457e45978b2e 0x37365e1880a8d2f 0x2be625886ad15f1 0x20ea752c3051075) (w 0x42400481671936 0x33ac3b186bb05b2 0x316447c826704aa 0x19043738b0109b6)))) (q (q (q (w 0x249c2aa858f18a6 0x259441d42d99d4a 0x458628584d298b3 0x458e0e881d3067d) (w 0x3d5e18388f91ead 0x1b228b2c4bf0d91 0x2e442dc830b059e 0x1d8c2aa84bf1d76)) (q (w 0x1a828b4c6e71e5a 0x22028b5c64103e2 0x45a4386516d85d6 0x45a637387630aaa) (w 0x20ba8b7c45722d5 0x74c19d51718902 0x1ba4884517383a2 0x1362259cdbb0966))) (q (q (w 0x245c5c99175886a 0x41ac46951778dce 0x41ae43a885f11a2 0x3ae28bcc1352025) (w 0x202a75cd0d50d7e 0x187c6e6517d86e2 0x1c34388917f8d7e 0x440a75cceb905b6)) (q (w 0x447e138911f0b7a 0x1afc35787ef1b69 0x50c2ac90d5177a 0x386c8bf870c8fdf) (w 0x1fbe2ac87ef05b6 0x247a70dc4630d41 0x247e17f8b6919d6 0x45fe367899322d1))))))))) (q (q (q (q (q (q (q (q (w 0x1b3c6d9916f13bd 0x14247b7516f8cda 0x460e2be8e36a303 0x1b2c39686190435) (w 0x33fc2c1866d0a0e 0x86e2488559176e 0x461647087ef10d1 0x18fc8c084170436)) (q (w 0x245c8c2421b8e02 0x32ca10dc21b0ab2 0x25f435f83051786 0x14243fd88509787) (w 0x36e401382929967 0x4616284827d2092 0x18fc7018c1b0525 0x2d944898db90d8e))) (q (q (w 0x1afc7144c1b8ab2 0x347e5b48d1e9c07 0x21f41ee8e9703ad 0x183c31c86bd0dd6) (w 0x3a5e19a8e3c87bb 0x14247b78ded1225 0xb442964ded8ab2 0x2e4420b830b097e)) (q (w 0x156443f8d7b12c2 0x141c486858c8a5b 0x20263cc8808921b 0x2e442c18eb30e59) (w 0x21442ac89610cda 0x1b1c5d983a09d67 0x15642848e291b72 0x3ace2088eb31767)))) (q (q (q (w 0x3acc7ca845d0239 0xf742594eb38ab2 0x253e285894e87bb 0x462647786ad1f0d) (w 0x2a628c5c4bf09ad 0x4d447e518d9e72 0x1b9c75388fd8a12 0x32fc46e518f8ab2)) (q (w 0x14248bb519190ca 0x301473451778ab2 0x3b1432285590a12 0x260c7408416980b) (w 0x156428481350b5e 0x142409a843a9307 0x2da433c8e969cd3 0x38a274bc55912c2))) (q (q (w 0x14242d284591216 0xf342ff51938b06 0x16921e6c6770326 0x464c20b46778916) (w 0x1ae426b5181a302 0x15647348982a327 0xdd482a8c5c9307 0x50c4fd8bbd1932)) (q (w 0x160c4df50558b66 0x46561848c12937f 0x217c8ccc59712a1 0x466e63383410d06) (w 0xd04341919911a5 0x32747ba519d98ce 0x3e2c57488ef041e 0x9cc00c8c6f0eaa))))) (q (q (q (q (w 0xb6c5de86b1016e 0x171c211861f18a6 0x16cc0a1908513f6 0x23427bac713000a) (w 0x466c8ce8f752332 0x319e63383410d06 0x319e63382d9108d 0x32743314f75907e)) (q (w 0x3e2c477880702e2 0x64637875315d2 0xb6c5de86b1016e 0x3264211861f12b2) (w 0x140a1908513f6 0x1a0c41c85b30e26 0xbac5de40b79092 0x20e28ccc863193b))) (q (q (w 0x32761388849193a 0x187c20b916f12b1 0x1abc7c785c7097e 0x4664446814304de) (w 0x45be6bd85b910c6 0x25643208db322d9 0x10343ad519985b6 0x9cc13a80191a22)) (q (w 0x50c5de88110d62 0x46641a588392337 0x45bc79686670622 0x3dd405b8c9d18ce) (w 0x222c0958d4498cf 0x327463388d111b6 0x210205bcf75016e 0x24ca46dc8392052)))) (q (q (q (w 0x16641a6852f05b6 0x3cb42b283110256 0x319e373884b1c6e 0x36ca46dc84911b6) (w 0x210468b8f8b0ca2 0x211c46d883d1076 0x211c6338f75016e 0x457443b4c9d9eea)) (q (w 0x3dd446d8c9d1116 0x23ea05bc0b7108e 0x2bf448188ef0542 0x21644348a7111b7) (w 0x3276699885f09b6 0x20e44288ba91081 0x11d4236840e9753 0x43408c8beb0b2a))) (q (q (w 0x5c3af87551956 0x9c401b9041051a 0x2ea63418ba89a8b 0x32745d4913d11a5) (w 0x4c46df4ba98516 0x3dd60988836993b 0x1ac425c865d20a9 0x166a8b7c8ef1f16)) (q (w 0x36fc64e812522b6 0x20fc26d8fbf107a 0x103c3f59054993b 0x45bc211837d0ae2) (w 0x234c83589fb210a 0x43a446c913d087e 0x327442f88ab1d72 0x2dc34186f31752)))))) (q (q (q (q (q (w 0x2db23f5c8490516 0x2ea609582eb2336 0x3ae63f58c9d9072 0xbac38c919b0695) (w 0x44f4469916f1f16 0x3ae442f88ab11b2 0xa2c05b86830de6 0x2c223f5c8490fd6)) (q (w 0x3ae65e18df59bea 0x165282ac83b107e 0x15b482a506b8232 0x211c3f580b710a2) (w 0x421684d8fe6a0ab 0x11d48ccc5450b39 0xc5c117834ea337 0x1f6c8885085a10a))) (q (q (w 0x1ab44f951119806 0x76c2e585c707b6 0x1df484d835118d6 0x1f6c1848c130406) (w 0x166c2cc846d0a5e 0x32e40958c032336 0x136c379886914e2 0x11b488843098d06)) (q (w 0x4ac2b68fcd0b36 0xc24428856d1972 0x2dc3f590551076 0x166c66791108613) (w 0x4ac3f5cfcd07b7 0x22d42b68c139972 0x415405b830910b2 0x426c1a840b7908e)))) (q (q (q (w 0x2de05b88488613 0x134c07c84c11b59 0x31bc2978be298d7 0x2f8e0028fcd0b32) (w 0x333e428850b1e6d 0x245c16d861f1521 0x2a4637381430e1a 0x2d45f18c6f1a01)) (q (w 0x14bc57c84e5081a 0x50c0028fcd0b32 0x214416c886c95f3 0x20fa637cccf17c7) (w 0xb66428828b05b2 0x2ef2637c0b718de 0x31aa667c271223e 0x20f2635c50b202e))) (q (q (w 0x15b457c81251b7e 0x2be6667883f07b2 0x2be42b68eb91075 0x405c8244af99072) (w 0x31bc57c883e999f 0x2be64238849016e 0x34ac3314c6f993a 0x1e7c425880717e2)) (q (w 0xc4418982391e5a 0xb6c101834d06a2 0x21443418933232a 0x38dc28d884a9a03) (w 0x340429785990aca 0x20ec42886e70256 0x3406285900a8a37 0x1d8a28dc51b1071))))) (q (q (q (q (w 0x45fc4354eb9a2ca 0x1b3c13e8eb8a017 0x410c4c985b90dce 0x136c5c8900b107a) (w 0x345c5cf4eb98682 0x155441e883b0d9e 0x146c42884db1d72 0x426a28dcaf918de)) (q (w 0x90c8668351218e 0x2e7e09587db18b6 0x2e7c20d841f0b89 0x3c8c1dc4b9f8b66) (w 0x27cc2f2820f0892 0x23ec3908a550546 0x15b4789831901b2 0x16642978cce8773))) (q (q (w 0x15b442a88530256 0x15b465c87ea98b7 0xf641dc8c9d18b6 0x2dc28d812b0d06) (w 0x2de423884915f2 0x320a28dcd110611 0x1a0c2cb47eb8c0e 0x422c4a8883f0b2f)) (q (w 0x2f8c428863912b2 0xc7471a42d985b2 0x2be613885bd2082 0x12545f1c1b10b35) (w 0x240a62dc91f08d6 0x227c44a8afd1a0a 0x442457c8c5b1102 0xa2c26b908b0722)))) (q (q (q (w 0x1afc35a86391fea 0xc444b982db0dd2 0x15b46dd86d70e3e 0x2e8c5cb4c5b85b2) (w 0x18341b886a110de 0x422c71784d719d6 0x25cc31c8305060e 0x2e5e6dd86eb0d7e)) (q (w 0x135c35084952211 0x2e8e094882504ae 0x95c3068c771049 0x166c23586a10d36) (w 0x2e5c43691951746 0x1ba438d865118b6 0x18e46dd86bf0dae 0x2efa12bc2d90ada))) (q (q (w 0x2be414685bd196e 0x43a257cc2712082 0x33cc350491f923e 0x2c0436b871b0ca2) (w 0x7248fc639123e 0x20fa056c0ad03f6 0x14bc2ca846b123e 0x20e416c856d04ae)) (q (w 0x5ac7fe41fb816e 0x2bf4188885501aa 0x216438f895f1206 0x136c4968a7110c6) (w 0x68c88b42578dae 0xf9c7df8afd11de 0x136c47388b5075a 0x11ac11686a085b3))))))) (q (q (q (q (q (q (w 0x207242ac59b06a2 0x45ac185491f892a 0x194442a812d123e 0x95c16c856d0e36) (w 0x135c1b883912212 0x1a0c379828b2116 0x18e475d83410b76 0x1ba437586d70d7e)) (q (w 0x95e4b982db1b76 0xd44116824322a9 0x4ac26b91090ce2 0x1bcc496887f232a) (w 0x3aec31c85bb0d06 0xb6c6dd86e90d7e 0x4ac42a42d992e6 0xb642b6871b0ca2))) (q (q (w 0x25cc36b82db04ae 0x214212bc6391b76 0x11ac35084170cda 0xb6c1a8859d045a) (w 0x15742aa86390256 0x18e460382570a5e 0xb642b685a085b3 0x2dc0fd82570a5e)) (q (w 0x4c408040b7908e 0x22b4417850b00ee 0x32fc6e88a23113a 0x7ee2b682db2322) (w 0x20ec16d8cbf1091 0x21fa12bc61f1072 0xb66470886921aa 0x17dc2fa819307a5)))) (q (q (q (w 0x218c0c9c94f0c3a 0x215c20b8a9f16d2 0x23722d0c4db10ca 0xb6c0fd90d50d0a) (w 0x21ba0fdc56d0b36 0x21ec20b8dd1129e 0x1c6c32885a103f6 0x1ba416d82d90ada)) (q (w 0x1ad435e86bf0dae 0x215612b89170e12 0x222c44e8b2116d1 0x247e16d8af921aa) (w 0x105c5d5819316d1 0x2154092891f10da 0x15b438d86510b42 0x1afc36b86e905b2))) (q (q (w 0x1c247fa86b50d7a 0xb6c26d8257122e 0x2d14329911a8327 0x1686182883e84af) (w 0x720c9c0b70326 0x21565f0808f0262 0x288c2cd881f08d6 0x18742fa492d8822)) (q (w 0x23c00e8455091e 0x4a440f848f97c2 0x2da4431892d024a 0x219442b8a9f060e) (w 0x208240fc56d0822 0x12041838b6910aa 0x166c43d886d08d6 0x1c6c328881f03f6))))) (q (q (q (q (w 0xb6c35f82d90ada 0x1af436b86eb0dce 0x7ee2088b930d6a 0x2da4094848f1041) (w 0x247c4368bab060e 0x194440f81fb024a 0xb6c16c856d0e36 0x1b0435f86bd0d6a)) (q (w 0x2e4c37386eb0dae 0x2dc0c985a10822 0x2f84047801c8327 0x23e433c872c83f7) (w 0x3b9a16cc30716d2 0x2da435782730406 0x21fc4758143177a 0xb6c20b82d911c2))) (q (q (w 0x15b42b58567107e 0x2f8400e448f8aca 0x49416c84650362 0x3672375c30705fe) (w 0x9c413a89110196 0x207e0a18bbd0d62 0x105c37588e110fe 0x207c43646eb85b6)) (q (w 0x646ce481f913a 0x2ef435882751222 0x215657c88110286 0xc1c17f81fb16d1) (w 0x21ec240882103f7 0x7ec8b8486388d6 0x105c431885511ba 0x494235881f0dd6)))) (q (q (q (w 0xb6c24785990b2a 0x15542ae88390b42 0x64e05b81930a5e 0x21fa247c1311311) (w 0x187c35f8dcd1786 0x249c388870d11c2 0x4943738f628dd7 0x1d7a40fc59910a2)) (q (w 0x1ab4207840d018a 0x202c2e38c650836 0x21562b3856b0286 0x256430f88491076) (w 0x32fa431c4db1f7e 0x187c424883b022e 0x9c488e491f92b2 0x4a441b8c0d0652))) (q (q (w 0x49448f88e110fe 0x14bc40f88630b3a 0x207e41c86eb0aba 0x218e2cc81251611) (w 0x192c0fc81d11935 0x1bac40f855d12b2 0x37d426d8fbf1072 0x1bae41c86eb103e)) (q (w 0x45c2cc88550b39 0x1bac41f481f997e 0x288c247882e8dd7 0x208242ac56d11ba) (w 0x373443d8a23091e 0x1afc388861f10aa 0x1b5c2b6871f0622 0x3df426b48558e1a)))))) (q (q (q (q (q (w 0x21540928fff0c96 0x1c442b6871f0622 0xa4438686d70d7e 0x1bac41c870d0d82) (w 0xda242ac0b70326 0x37dc43d491f824a 0x171c2e281430836 0x11e46fb492d91f6)) (q (w 0x192c0ec892d11ba 0x1b5c353870b0c3e 0x15b438f8be711f6 0x192c188891e8c97) (w 0x218c2b685990b2a 0x20e442a852f0aba 0x2dc0c986eb0ada 0x2ce41ff4193907e))) (q (q (w 0x142c03b84b10c97 0x44941a846eb929e 0x4ac05b819305b6 0x1f6c84d48558326) (w 0x187c34782130a6a 0x3f3429784710e22 0xd3c1a885990b36 0x1f6c28d4863848a)) (q (w 0x465c34784790426 0x146e12287110c3e 0x1a3c30f89591f7d 0x91426d877d0426) (w 0x247e2b5856708f2 0x247a496c2130d1d 0x14bc2ce82bd05de 0x218c2b585670a36)))) (q (q (q (w 0x9141a8834f057a 0x146e0958839109a 0x3f348088c030fb5 0x64c42a851a90c7) (w 0xe448c54193816e 0x215605b884c8a37 0x9c42de80cb0ebd 0x142c268491fa082)) (q (w 0x23e41c88a5f0d72 0x2fa448f88811106 0x166c34786511b66 0x245c30f8b911ba2) (w 0x2fa24afc5990a6a 0x405c6d3491f923e 0x220441188830262 0x1d8c28d8b609313))) (q (q (w 0x146e36787f10262 0xc2e18582bb0ef9 0x2e444c489930a35 0xc2c11689170c8a) (w 0x8cc11e8b9109b6 0x37447e6895f123e 0x166c240847108d6 0x146e41d85990a6a)) (q (w 0x257e36789931881 0x146c1828e711129 0x3adc006451b9ba2 0x39ac80b850b0262) (w 0x14d448f889314bf 0x22d441b830510fe 0x3744240851b114a 0x1cb228dc5990b36))))) (q (q (q (q (w 0x82411e830b184e 0x1a3434a85450ca2 0x3145f6430b8b3a 0x20f413885bd0196) (w 0x15dc2b3856b0616 0x3fb2185c5650dce 0x1cb43288f4b09c2 0xc2c41d4a7182ea)) (q (w 0x2e4448b861f0b42 0x215428d84db1f7e 0xc2e05b81931072 0x146e41f82d9082d) (w 0x16647df85990aca 0x14bc2aa855d09b6 0x431c3d3430b8616 0x2bb435386e3205a))) (q (q (w 0x11ec48f84b90a3e 0x4f408681190b2a 0x1d4c3e8875f0eb6 0x16f414681412082) (w 0x3fe4396451f84e2 0x1a5432882090cca 0x15ac2c9880d0d1a 0x31428f875b0aca)) (q (w 0x9c414681410b7a 0x147e48b861f05b6 0x11ec3f88bf51311 0x4a408c859508d6) (w 0x168617f8b91024a 0x15942c983291e9d 0x20fc48b861f0b42 0x147e48b86450a3e)))) (q (q (q (w 0x214428f8ea5107d 0x3f3c0fd881c8a3f 0x43a42ae846b05b2 0x4a428d85650b2a) (w 0x1554297812509b6 0x147c428883f0aba 0x20e442a830b0326 0xb6603b83fe83f7)) (q (w 0x210422e83910a16 0x4a426d8fcf103a 0x14bc2b2859508d6 0x14bc2b2859508f6) (w 0xdac704872c8617 0x256430f830b184e 0xc2e09286e70e1a 0x2f746138a711095))) (q (q (w 0x15dc2b284db107a 0x256432385990aca 0x20e4373870d0a5e 0x146e41f819303f6) (w 0x64c0fd830b10a9 0x7ee428883f0a36 0x20f44208a5f1039 0x2a7c16383208617)) (q (w 0x2be418542c7934e 0x288c6e885990a5e 0xc2e42682db0ada 0x20ea28dc13106d9) (w 0xc2e18288390616 0x3d8228fc2530a35 0x2a8428f45778322 0x2da418381b1107a)))))))) (q (q (q (q (q (q (w 0x147e16d856d15f2 0x20ea2d0c6d71999 0xc2c18288390a3e 0xc2e05b819303f6) (w 0x1bac80b914d183d 0x251428fc0771cd6 0x1b8e44a8391000a 0x1bae54f86a917fd)) (q (w 0x372a185c30b107d 0x1aa4477480d8962 0x142c810491f953e 0x3d440da49898522) (w 0x1c7c188848f1066 0x14bc38686bf0dae 0xc2c2b685990b36 0x297e05b819303f6))) (q (q (w 0x29c62b6911f15f1 0x1afc7a8848f104d 0x1b5c38f83110e1a 0x1664511852f0e1a) (w 0x15b40c98a5f1ba2 0x6c20c9c30b03f6 0x29c441e812515e6 0x2c2441d448f9072)) (q (w 0x105a247c48f024a 0x5d485e4a5f879a 0xc2c24781fa95db 0x147a0c9c83f0326) (w 0x20e20fdc3910a16 0x215416d819317e6 0x1662185c1930256 0x187c297868f1e72)))) (q (q (q (w 0x123e37389590e1a 0x214228fc2130655 0x9141a78311091e 0xc2c0c988390256) (w 0x11c4431430b90aa 0x20e4095856d0b36 0x211c0c988550616 0x2a7c2d08b448327)) (q (w 0x1afc7a8861a8617 0x2d1430f87091c5e 0x5dc3af448f8bba 0x4f40d380c50196) (w 0x1a4c20f840f17f6 0x16863298b451f72 0x16cc0b88fb91dcd 0x194c7f748558ca6))) (q (q (w 0x2ffc26f894a90c7 0x2da226fc6531362 0x408a2bbc3570aee 0x90405149598a16) (w 0x4662579c351069a 0x1d0441f4af988f2 0x328259cc58f0326 0x2ee25cbc8110196)) (q (w 0x4845cb4ba39bd2 0x405c0988ba2972f 0x14bc45a88370a16 0x389458380b09747) (w 0x1b1c5f08b87115e 0xa5c4b28be50d8a 0xc144418291201e 0x209c4378c9f0262))))) (q (q (q (q (w 0x203463549658c3a 0x408a406c50b09a6 0x2e1e285883b060a 0x208414886c709a5) (w 0x142c5c3813106c2 0x1f245cb896592ca 0x14bc0028ba30fbe 0x20325c3c73708d6)) (q (w 0x2e1c456882f0262 0x21346e884710902 0x3f3441c858f0326 0x166c2cc85350a5e) (w 0x2132406c83f1672 0x452c4084b879672 0xbc08b8811977a 0x11ec3458a01035e))) (q (q (w 0x4642ca881f08f2 0x41ac406481f8286 0x22d41828958972f 0x408c41d495990fe) (w 0x259438288410a16 0x11ec41f873712b2 0x1440f8b9708d6 0x2ce441c858f0326)) (q (w 0x2e1c4068129024a 0x1cdc7df480d9092 0x1e2626d8788903f 0x3da4acc4db103d) (w 0x1e24406496580c2 0x438a406c58f0326 0x244401b4b87a082 0x2446820875f170e)))) (q (q (q (w 0x2e1e32a83b31245 0x2e7c7c58ebd15d1 0x16640908fe6972f 0x437c19e4b9f8256) (w 0x224c82486d3001e 0x2ea443f8341173e 0x2ee41e38d00973f 0x22d428590170c0e)) (q (w 0x201c5cb88e7173e 0x3f343db87db0fbe 0x11ac2cc85350a5e 0x45825cbc12b0b36) (w 0x11b427188b50962 0x14bc2cd8b970882 0xf6a5cbc12b0b32 0x1ccc5cb43db9972))) (q (q (w 0x2034609858f0326 0x1df25cbc84d1072 0xd3c373870f1516 0x1d2c16d82ef05be) (w 0x1a0c5f9824508e2 0x166c2978535172e 0x64c0958fcd0b32 0x20e440683410b1e)) (q (w 0x2e5e39988509517 0x64c26d87331f7d 0x21325cfca8b0b1e 0x2e8e373812b1e5e) (w 0x51402e800301a5 0x426c10581a7035a 0xd3c3ed87690ee6 0x120423c8be917e6)))))) (q (q (q (q (q (w 0x2e8c426824508f6 0x4ac5d48b9f0e96 0xd042c78193000a 0x159c2b58839101a) (w 0x15b41ed405d9516 0x17442440d38256 0x269c10582c680bb 0x84c3304145a17a)) (q (w 0x19c32542c78e36 0x20da1edc00d0962 0x20920fdc8b503f6 0x2bb40a2464b8dc6) (w 0x166c23887b90f7e 0xc820a2c5990a6a 0xc441b28be10576 0x1b8e35488fb150a))) (q (q (w 0x138c2728035204d 0x220c2bb86e28ed3 0x21bc457813114e2 0x166c2408dd1104e) (w 0xc144b28e248aef 0x3d4441385770262 0x1a2486884e901aa 0x1da435484b10e36)) (q (w 0x1edc3df87d1028a 0x192c39b81fb0f72 0x21346e8848108e2 0x166c297853508d6) (w 0x15c1c441458b32 0x7ee23d8a3d07c6 0xb2433281c917f5 0x1f1c40381fb075a)))) (q (q (q (w 0x11ec55187b50f6e 0x25643c0874a83f7 0x20e459c81450b1e 0x5162c7819300ba) (w 0x64c0a287891f99 0x11ec83541458b1e 0x176c2db861a8593 0x187c09d85778bb2)) (q (w 0x2c6c34a81af06e2 0x192e1ec824700b2 0x64c0a282c9189d 0x136c39b8fbf0b1e) (w 0x1a2641f858f0326 0xeb42588e0f07cd 0x12c426a46e391de 0x20723b9c50b0722))) (q (q (w 0x14bc2ca846b05b2 0x1dcc27183a51ce2 0x1a2442083910a16 0x207c0a2812900ba) (w 0x20fc2c7819309b6 0x17475d884c828b 0x1ecc27442d99ba2 0x23bc1d686ad0d13)) (q (w 0x20e406988508ee7 0x34e8cd814505b2 0x3aec41c81fb1099 0x1742dd80050de6) (w 0x159c2b5856d2336 0x136c0698fbf01a6 0x11ec6638fbe81a7 0x34c297859d0b32))))) (q (q (q (w 0x34e2c7819309b6 0x7ee2b385350b31 0x210216ccbfb1259 0x36b41ff40d381a6) (w 0x405c1ed8f508f03 0x16642cd852f08d6 0xf6e735850b0722 0x1e262c78cc70325)) (q (w 0x142c1a08ead0e95 0xbbc16c909a8f73 0x9145f987db069e 0x1ee43c48af91072) (w 0x7ec06983db0ad6 0x16ec2c781930de6 0x23ba02ec14500ba 0x4ac0a240d391f6))) (q (q (w 0x12fc20b405d80ba 0x12e45928f86828b 0x2bf447781790d5a 0xbbe2cb895085b3) (w 0xf6e3a0834111ce 0x1e26351866b1a3d 0x1ee613387410c12 0xb643dc83db10f1)) (w 0x3f34235846d0a5e 0x1a0c02e859b0b32 0x7b7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(13,1080987616432103486),(14,62871669684270893737582734),(21,5152358506811170767045388040593461),(27,423386197420032007),(33,13825794191),(46,1139527814988177495),(49,72846340893919642727358599),(54,7969916788280344584325),(68,490925348289396781),(70,539804728798110070748749037703),(72,1008923427472842921),(77,77077913330981370791895209),(80,441397847418920998),(81,1819489987813892140),(84,7674732831760427630725),(86,62871669742819887916654734),(91,77380587593328234008477783),(105,4685936917166730846270),(136,815220259279306789),(137,815220259614924892),(141,1157565304919687264),(142,1085491218744918185),(143,68726725247027),(151,9408979010355669123247),(162,117112150016204),(178,71335183677961894102401192),(183,11953981107103586623492),(192,563003834994483255),(199,76471679385118692879810695),(201,9445872499604613038167),(216,9664471073),(217,77077544414117043620905126),(218,1080973868241920017),(231,220455974060076),(239,7423676388582859890083266424193084),(241,1031433178601300070),(242,1085497268072390852),(246,563000534983155748),(247,10773389486384832880644),(253,53332421566496),(262,30239925592079),(264,990910679573176521),(266,104465886945415),(269,42540427911503047814804614752934805557),(270,8560329707621518287023),(280,572024230469156911),(285,76774168810667520975085650),(295,572024227247915055),(299,4685981960860659916841),(310,1148550411634647238),(317,68726725189692),(334,633902377621486702610177392800),(342,105014636109975),(343,104465886920854),(347,1148540514956067020),(351,680100174420918345),(352,562985691710447648),(354,9445818456959444656288),(355,906210496653181138927253831743),(356,508960090515644449),(364,2555860939762218633417543345840183),(375,348491518001453017123846387475971087794229),(388,1819489986807185440),(389,633901772789344737757850484784),(402,1432213955031851062),(404,106115690905654),(405,4648863265240792809516),(414,9372053980518184034454),(420,139105066926284),(445,9408979020804250853545),(448,572019281996046398),(449,9445881489759290073248),(474,572024230469533743),(476,38387527280333984679600183),(485,999917878962151559),(486,9076838540037728886919),(493,2821372335210445950606435828213763035493752864),(494,633901773933556344464890044585),(502,954878033323925636),(503,990909030104375495),(508,5192923325413679102656598655819936),(510,72846304040972138493558980),(512,14315123785353289572356),(517,72846304058985437424181417),(518,391858250309730311),(519,224306412503116),(526,418877101442646084),(530,1148557008100057152),(541,9445746396616225054880),(549,1157564208629153856),(551,4685981958110337048617),(552,38387453479846891496267846),(553,572019280922140745),(577,292768064196706349),(580,33853465129440271045066768),(583,23386847568271186673224159401634897503558663200816),(587,68010047270111171421732997),(589,51083240936415667466109008),(596,9445818456959444779153),(601,633901773564567414846898421929),(613,2361467000100808409132),(615,53332488618001),(623,55313042229327396489379927),(632,999917878962077846),(635,1013428127551529110),(647,1013429776953229457),(648,360328107061862407),(651,441403896880578610),(652,37782953708079374922121269),(653,1153027620231053457),(654,1040449725517078678),(655,4649079440771954163756),(662,42540427911502140677686522464705691700),(664,53332421550148),(667,37782363340203724858834988),(670,1148524020133937302),(687,631425893486010170043717460149),(699,72544257071514820376068260),(700,4649007398023202455628),(715,42540468506036744774760433804739534901),(720,21104009731681974697572196163562897449),(721,1157548814125170824),(730,5192923328738372644510174840881296),(734,391843407506776071),(735,42540468506036442949183450917614657719),(736,2028401911310838193864330094723078),(743,9408852905719624155286),(752,4095641109555126394930),(753,628947897750361596845895303334),(764,1071984270166769830),(766,1026939476592099475),(794,9445881516150320717996),(805,594280436058770428981498159121),(827,77379554490089514531938505),(830,633902378470275652120437309614),(836,727939876555643902987432542248),(840,1148557006153883817),(843,3800452665382795665449),(881,544758907138603408775822516232),(882,9408979020801700700329),(885,6752080350259691896919),(888,9076816018191502762162),(894,1148557006153785504),(907,1040432131384615062),(918,1153061708313116862),(919,1819489987679658030),(935,213856219611140),(936,53332622876704),(937,216055242866692),(938,218254266122244),(939,1153027620096827559),(940,213858904293420),(941,222652312633348),(942,1328591578431897606),(943,224851335888900),(944,62127776063527),(945,633902378470275643323539177662),(947,3318025),(948,252568181091784311385539313736),(949,3350797),(950,77380661434346623454322867),(951,1157565308946088000),(952,3318031),(953,88859848194340627136561192),(954,3186967),(956,3252503),(957,9408735794534576103559),(958,3320765255823988736044),(959,3350807),(960,65289669010057028514758788),(961,42540468506036745328203287868554420360),(962,3350811),(963,9445872482560169549984),(964,5192923329041046992433678455939248),(966,2400521),(967,3252517),(968,77077913330979720920457388),(970,3350821),(972,3252519),(973,1144049557564727446),(974,3350823),(975,216057927548972),(976,508942495712141344),(977,217707194990636),(978,67623992074276),(979,222105241501740),(980,224854020571180),(982,100067638419510),(984,3350833),(985,88859848212345678522023959),(986,213861052039244),(987,216060075294796),(989,3187007),(993,3350847),(994,1040435979809554582),(996,3252549),(997,3318085),(999,563009333223759925),(1001,633902378027517761154866208951),(1002,9297839136966555172918),(1003,9076667382909313130665),(1005,222657145061452),(1006,218259904036963),(1007,217709342736460),(1008,9408965512751395758175),(1009,1080987616432103477),(1010,1148557007965921332),(1012,3318097),(1013,9445818460256972906672),(1014,10847144917140509089798),(1015,633901773564549396592580796457),(1016,1148557006153900192),(1017,574473998380395573308752715798),(1018,1153060607593291957),(1019,103912372674645),(1020,3187055),(1021,9408979020803848470741),(1022,8449514115399096279176),(1026,567041827846159105529970335794),(1028,3006759),(1029,486444289657053225),(1032,250089278182088114108220383238),(1033,140202833862860),(1034,1085494518890438791),(1035,959377234770149510),(1036,1139534415078695046),(1037,8892362091552025682056),(1050,572019281391935567),(1066,21103786600416928800924230622212579364),(1073,4685981958108659130390),(1086,9335097462319832473769),(1133,4685936917166730846263),(1143,463922444504809545),(1144,1107989974220185750),(1145,69827377741886),(1146,74357830281905344559308966),(1147,563009333223923780),(1148,140200686117036),(1149,69825297276990),(1150,9408852908468604633281),(1151,9408812373322977894598),(1152,463909248217432086),(1153,463922444504735766),(1154,436899746289295377),(1155,1071984270166614182),(1156,572024230469492798),(1157,1153061708313116883),(1158,628941550262565268994353905865),(1159,8892375574860163776647),(1160,1842023930479960068),(1161,9445872506202152960213),(1162,34088551882774),(1163,1153061709319864540),(1164,9408839395470833500310),(1165,69827377725500),(1166,972894631594893445),(1167,4685981958111276752969),(1168,1153060609405583580),(1169,60480052568134),(1170,977380080823631924),(1171,1148557007965921468),(1172,490934695480574020),(1173,391858252256043027),(1175,192970331111500),(1176,12953329760),(1177,1148557009375428796),(1178,1148557007965921461),(1179,77077323035185857238147232),(1180,9335178533710396661980),(1181,5903390495333524054025),(1182,119303454769224),(1183,15100813376),(1184,64987179143083960426365063),(1185,454910297179234340),(1186,977386677893398592),(1187,74357498236005668642955430),(1188,69827377872990),(1189,572017632124526614),(1190,69823915515782242878865495),(1191,1139527817807634633),(1192,348491518001453017123957158012405892513845),(1193,1139543212245295273),(1194,4612194984565687418948),(1195,69827377872958),(1197,1031448024156020871),(1198,977381180335259702),(1199,9445881522746383851692),(1200,1148557008301686972),(1201,139100369043625),(1202,87970997739655),(1203,387322213545590788),(1204,106115355779241),(1205,1026877343580725289),(1206,9445818456959310438560),(1207,77075773310486788989911072),(1208,96113661366432238636785710),(1209,9445872508951536042172),(1210,77380661434346622783234212),(1211,12617949331),(1212,9445818439365111021737),(1213,968384434159108228),(1214,9445872513898734166197),(1215,14765711573),(1216,1148522370866495638),(1217,5192925808548198156435245430907073),(1218,16577372324),(1219,8412688185644134318230),(1220,959377234703384757),(1221,8560262140434176327816),(1222,609131789255712075312540549152),(1223,105015844151461),(1224,9445872508950931939516),(1225,140200551833772),(1226,810736450055700532),(1227,963858837386477632),(1228,8892375584755768656008),(1229,56631627382820),(1230,3763586205431351590988),(1231,116010759012502),(1232,1139534415481462938),(1233,37783101318059662709833774),(1234,1148557008301629628),(1235,572019281996005438),(1236,1144019321397624999),(1237,1144045712428294318),(1238,981903480318476494),(1239,572019281996038214),(1240,572019281996062790),(1241,591772819648234395010685583436),(1242,62129655373872),(1243,572008835561537558),(1244,14429642884),(1245,10134519894),(1246,968374537145335958),(1247,1148557008704381135),(1248,12282159236),(1249,1085478024068276390),(1250,1143997327339405366),(1251,68727664771125),(1252,68727664812085),(1253,1008928926910283980),(1254,9076816019291618558130),(1255,88515048603696),(1256,76473450434695848725585973),(1257,571992890495352870),(1258,201766424133708),(1259,33854018585810625662386222),(1260,633902378470176563582182523068),(1261,572008834085085206),(1262,38387195238940657437827113),(1263,9445881522749001547998),(1264,222852783929084819268595425286),(1265,255033179546521786635035754500),(1266,76171182117838041390874820),(1267,139100905971886),(1268,117112082825309),(1269,68727664771137),(1270,32989040255012),(1271,178676679950412),(1272,4612194984565687156772),(1273,572010484829143110),(1274,9335097462319832735945),(1275,9335097462319832735908),(1276,34088551882790),(1277,463926291520200745),(1278,486444291267928132),(1279,9224412492627606724791),(1280,454892702644117542),(1281,100617327853740),(1282,981896882443313287),(1283,69827377856604),(1284,571992890495377446),(1285,9335160511064878760114),(1286,8412616123095850721344),(1287,8855464076159572877366),(1288,508960090381426720),(1289,633898146676441616215547707565),(1290,9445818464106941382829),(1291,633901471333153050184327495884),(1292,140204578291884),(1293,562985691106377760),(1294,563017031214440493),(1295,633898146676441610717317570592),(1296,38388007008284184792236081),(1297,508960090515308561),(1298,454914145604223049),(1299,5192893616968946265236065999093792),(1300,130300517498972),(1301,633901471333153050184327233708),(1302,138001393885276),(1303,9076816018191838306482),(1304,4685981958111746515017),(1305,38085258954455229361668140),(1306,77077839584549018143350918),(1307,563017029805252677),(1308,1085493419378811013),(1309,103366375415972),(1310,508960089106333704),(1311,1112516666678870180),(1312,508960089106333764),(1313,495452588020785190),(1314,9076694401208206639236),(1315,106115557138606),(1316,68725651431484),(1317,563000536661000252),(1318,454910296977907782),(1319,12148162733),(1320,900799097895395409),(1321,9445755388969857966240),(1322,69825297104947),(1323,436895898602676292),(1324,70126220757660545743331415),(1325,122602056810528),(1326,9224227824150620070042),(1327,74357461319995124302078087),(1328,314473646348514927369418973228),(1329,30240126844950),(1330,53332622680096),(1331,7969952822018387345440),(1332,391851654179504150),(1333,8560320698775009263749),(1334,563017031214735452),(1335,68725651243059),(1337,122060220833975),(1338,563017031214342189),(1339,123708548391072),(1340,1035927981732978822),(1341,1134986275296976928),(1342,67626274054214),(1343,125352715100269),(1344,131947905556553),(1345,1135012672032907442),(1347,9445746397715198877729),(1348,120960776314949),(1350,118761685950660),(1351,88515048620092),(1352,77380661434345517834739753),(1353,9445818464106941358256),(1354,14430150852),(1355,60480052420678),(1356,495452589698629654),(1357,9445602264933125587089),(1358,1153060604975915181),(1359,572024230469492830),(1360,106115691372716),(1361,307043285955912527111399260236),(1362,633897844481704544924962390160),(1363,74357239914028594649227462),(1364,4685981958109867147281),(1365,9076811514592278274246),(1366,972895730301067411),(1367,9408852893623721042080),(1368,9408965501208202059959),(1369,60480052568102),(1370,869291495843684413),(1371,4648867771589668995111),(1372,12147204133),(1373,5192920848324896149784143857320140),(1374,1144046262788087982),(1375,38387490413869084560539692),(1376,55312156700034667538595903),(1377,8781695141208258961583),(1378,972877037261029509),(1379,1148550409084117152),(1380,67627347927110),(1381,77380587521266241387438240),(1382,77380144799411771631329440),(1383,77380144799408473029337248),(1384,69827377668149),(1385,563017031214735420),(1386,609136323133165828765366542398),(1387,563012082606833700),(1388,9445696852070775922783),(1389,508946894630821896),(1390,9445602264932722991264),(1391,311980235037594166445973274646),(1392,1153060607593250997),(1393,490917101146767368),(1394,9445818439364976763040),(1395,1040435979809603759),(1396,463926292795432998),(1397,131398552535110),(1398,4685981958111276490793),(1399,121504558719036),(1400,609133602644441497256705409062),(1401,14905478154053365456928),(1402,1148524020133937318),(1403,9076811516241478590614),(1404,62128917159968),(1405,103366240837765),(1406,463922444504735782),(1407,819750800968704151),(1408,9445872513900143747260),(1409,8855473099851636269140),(1410,463918595878494230),(1411,9076843046387410083975),(1412,1153060605781254304),(1413,75566055071195379099189394),(1414,124807187701924),(1415,9408884439714182512806),(1416,15235195044),(1417,77380661420849018577494191),(1418,77380587521266241387331744),(1419,9408852906269715513494),(1420,8892371100950437871782),(1422,9445818439364641202336),(1423,508966136420106257),(1424,77380329122715877623849120),(1425,1040432131183132807),(1426,38085295888482371839295534),(1427,495452589698654246),(1428,5192928283521619084813092766679174),(1429,1135012671898640556),(1430,125906229543045),(1431,9445881521099733713007),(1432,1108016912255041711),(1433,9445881522745175892149),(1434,1107986125795221654),(1435,1040435979809628310),(1437,70126220906302428157116551),(1438,9408852906269715611798),(1439,117659959222405),(1440,100615380787239),(1441,77380144799410672119685280),(1442,572019282331623472),(1443,77380144848956864352297136),(1444,8855450557666524930101),(1445,69827377668161),(1446,69827377725505),(1447,9445602261084432236694),(1448,1148518522441531542),(1449,56631627399206),(1450,1148524020133961878),(1451,9408947495607329104049),(1452,7859218307238809895077),(1453,7969952817076222886035),(1454,8855391997672062066729),(1455,72846304040972138493558920),(1456,8855337954475728314409),(1457,10256777048639016419346),(1458,1139534415280120018),(1459,9445746396616224137249),(1460,139101174472878),(1461,138551150149807),(1462,35737685065760),(1463,9076870068535266418886),(1464,972894631594369157),(1465,72846304040972138493051015),(1466,1135007166018068534),(1467,77380661402831873436532908),(1468,1135033556780195901),(1469,1135017062092513341),(1470,1328615222764298316),(1471,309519165997544756919897989124),(1472,1130533264211607716),(1473,77380587570812985120686244),(1474,963869838073323654),(1475,508963389520404559),(1476,8560329705973257527462),(1477,30225285519868054475153412),(1478,5192923329040936262423042153939113),(1479,77380144857964065217847501),(1480,1153061709319733421),(1481,77380587633869427754893516),(1482,77380587588826834210062549),(1483,141304224686206),(1484,8523301086195570999432),(1485,1148518522240204950),(1486,4612194980715517452305),(1488,250093509938992619872183500836),(1490,633902378470275642222282490038),(1491,14647106647829904506884),(1494,1085491219885859022),(1495,132506252427473),(1496,100615448576132),(1497,626466576952114665015452541097),(1498,100617462030469),(1499,9408924968811891458255),(1500,990910679572594820),(1501,77380587552798586611278025),(1502,454896551270432809),(1504,1139534413736370321),(1506,553998283530739753),(1507,4612194980714644938793),(1508,103908211294240),(1509,7047444454062500708488),(1510,563009333827960868),(1511,3136320334185749331972),(1512,508960089106317320),(1513,508960089911697440),(1514,6936790978778857381956),(1515,1080994217999302821),(1516,1080994217999442085),(1517,9076766473646993752159),(1519,12617998517),(1520,106115355779217),(1521,79171347529808),(1522,4685981958111746252841),(1523,69825498669118),(1524,1837530776884428881),(1525,572007736318550042),(1527,9261373529272213880982),(1528,495452590638030889),(1529,508942496047636512),(1531,25994192765705135744663556),(1532,141304224292990),(1533,37480722248671019093557292),(1534,47832917008403),(1536,436889300593090577),(1537,69825498669088),(1538,77078356084381930942480577),(1540,633902378470248625024578281678),(1541,1080994217999442092),(1543,45633893752854),(1544,75319768064036),(1546,13221855373),(1547,12617965749),(1548,35737148137504),(1549,5192923329040899391457292327493800),(1550,463924642386993193),(1552,9445881522749269713084),(1553,9408812373322977894601),(1554,69822679752751),(1555,1148557008569901247),(1556,21103786592985056144139077716493352964),(1557,9408979023552426025150),(1558,319785261900906500),(1559,53332018855968),(1560,633902378470293669817414828225),(1561,563012082607079492),(1562,1134960438116220960),(1563,572025879736918076),(1564,4612194980717128228900),(1565,175375997321260),(1566,4648867771589467684908),(1567,4648867771589669011500),(1568,9445881522749001294014),(1569,68725651243067),(1570,8389361723),(1571,247606143699950350403966746630),(1572,9408965508355497582782),(1573,508963389318750249),(1574,69827176046639),(1576,5192905994554511962466671706652840),(1577,1148557009039663292),(1578,532369229695794860247216554038),(1579,454917444138770437),(1580,16577429556),(1582,37480832969667857997201452),(1583,37480832969667858198544433),(1584,37480832969667857997201457),(1585,33852284393686771224117264),(1587,77380661434357062774300737),(1588,1040453574143418569),(1590,981902929958609095),(1592,9076798001594171465878),(1593,9408979023553701462238),(1594,25994783138088232987705348),(1596,9408979020803647135934),(1597,160951247718107404027761311748),(1598,9408924967160811806901),(1599,4685936903971114770473),(1600,118209782145156),(1602,8560320698774204096645),(1603,247725470584791078),(1604,68725651152941),(1605,68726255427661),(1606,68725651284027),(1607,309518863138783445221504286736),(1608,68726255394893),(1609,56631425687559),(1610,56631627227183),(1611,1085498917339742412),(1612,59380540940324),(1615,139101174423733),(1617,105007051849766),(1618,77380587593330981982445756),(1619,77380661380308928101482672),(1620,59380540940356),(1621,14610393316863263711264),(1622,1139516820879220900),(1623,9482446177196128600118),(1624,55531578957860),(1625,1139543211977121918),(1626,34155733464316877956636725),(1628,69825297129531),(1629,1157494381789184064),(1630,418874352394715142),(1632,9445881516150925017278),(1633,1071983720276877513),(1634,9408924972110828986569),(1636,103908211408928),(1637,77380144857966263838302384),(1640,68726255132717),(1641,572025876515348512),(1642,563009333827764284),(1643,108312969494662),(1644,4612140933121606918180),(1645,74357461157846294518423702),(1646,76473450488747290592059524),(1647,1040437629076996243),(1648,631425591586592153365460287678),(1649,1040449725718405270),(1650,968378385771700374),(1651,91812442480648),(1652,90712930852872),(1653,132504104681649),(1654,9445881521099398504638),(1655,972895727079120967),(1656,572019281996046430),(1657,77380587593330981445533873),(1658,972895723387936791),(1659,14315123807345938309124),(1660,69826370846779),(1661,1135030266232520901),(1662,9298167939327409692882),(1663,9408979023553701355727),(1664,8560248631284561657991),(1665,1085469776657350801),(1667,68725181653069),(1668,33853944789827131569438764),(1669,33854018585804027250196524),(1670,68725651497020),(1671,77078097884011393944461478),(1672,1819489987478298665),(1673,571992889958408224),(1674,8892375605650314944687),(1675,1148557009375109293),(1676,77077913371529712034717846),(1677,9408947493957323702462),(1678,7969961829224622252167),(1679,9445872508950931841198),(1680,9408979020803646873781),(1681,50583642480708),(1682,1139540462862303419),(1683,9408947495606255362220),(1684,463901000940683272),(1685,463926292258414633),(1686,67103352950408152362049574),(1687,70126220906306276918108296),(1688,8412688192243150422148),(1689,463926290647785513),(1690,9445872508951535780027),(1691,77380587633869974691815598),(1692,108311089848390),(1693,1139543211976958135),(1694,68725987065888),(1695,68727664812097),(1696,1824027674583752780),(1697,563012082606932016),(1698,314466089897991983743042510901),(1699,77078245480477032680317118),(1700,436900845800652817),(1701,7822068058931142991945),(1702,16845807780),(1703,9076798001593969074199),(1704,9297978721614351212598),(1705,4501446951832817950743),(1706,6678284360167790911561),(1707,4612194980717128228932),(1708,118211795820677),(1709,70125667467949770584162437),(1710,68726725247067),(1711,562985690770808864),(1712,8523395679932774949014),(1713,574473094970082794893887996036),(1714,609136625549358428175966994566),(1715,7969952816526467080339),(1716,8560262142083443769477),(1717,574473094970082798742581878982),(1718,463901001410486308),(1719,633902378359595187678180262094),(1720,67103352950434537419497510),(1721,126452360945775),(1722,8191327264457543311495),(1723,8523395679932774531204),(1724,77078319244940828349309135),(1725,9445881522748665798861),(1726,436892599463739424),(1727,563005485335814217),(1728,1067478469435760772),(1729,277331515718200808123054522372),(1730,463906499438460975),(1731,463901001544548359),(1732,56631426162767),(1733,14462814868921438027822),(1734,8781695141205171814550),(1735,1148538315999994054),(1736,88255311515560969450618884),(1737,563017030878896181),(1738,1076486768202145926),(1739,1013431426489106636),(1740,123709890928846),(1741,33853944789819433645621292),(1743,53332622876737),(1744,571992890830938144),(1745,100616454529047),(1746,104465885880343),(1748,77379554490087314904653984),(1749,1035950524204638342),(1750,110510717608068),(1751,118760745992325),(1752,1139534413736353952),(1754,9335178533710866424028),(1755,122601385640006),(1756,1139534415280120004),(1757,9445872513900143747292),(1758,9076883578784056991945),(1759,1139543209829392544),(1760,4612194980716322824252),(1761,1148550411634352305),(1762,454910296508121096),(1763,1108004267871322247),(1764,9076798002144061571255),(1767,9408979023553499766974),(1768,508960090515644448),(1769,118757994406021),(1770,972895729294057607),(1771,4612194980717127925777),(1772,99517815898244),(1773,1035950523265114246),(1774,4990042280206309504225034221305990),(1775,80274080735366),(1776,9445881489759759859872),(1777,574474002033391393988452622470),(1778,122606351818844),(1779,463918595744276548),(1780,14496825479),(1781,9482599339721070387333),(1782,9445872508951267549390),(1783,77380144848956864553672879),(1784,314473646016437503046470606892),(1785,1026920232789540996),(1788,55313042283370591749333065),(1789,8892375604550803300525),(1790,508960090515800137),(1791,1085497268072390820),(1792,9076770979996407218326),(1793,138003810582741),(1794,9408979023553701093557),(1795,74357424264358147099312296),(1797,999917878961823879),(1798,37480832969667857997201445),(1800,1031445275377049801),(1801,626473529050466816413817823404),(1802,454917444139032612),(1803,1035925232349929606),(1804,69520245214845237038596230),(1805,77380144848951916751347888),(1806,77380144848956865694474416),(1807,563000535318634528),(1808,1148550411634647206),(1809,108314513285254),(1810,8117526774614171492486),(1811,9445881516150320775343),(1812,123709823819986),(1813,77380144799411771899830473),(1814,53330676514864),(1816,9408884439714182586569),(1817,125906699329705),(1819,9445881521099398504670),(1820,8781695141208057897161),(1821,1085491219885859020),(1822,9445881514501254799550),(1823,9445881516150522241214),(1824,75321446023236),(1825,8523368657784919343254),(1826,118210990252182),(1827,1031443076219551945),(1828,37480722248671019294900268),(1829,9335178527112722751676),(1830,77379554490087314904318097),(1831,9076770979996205965462),(1832,118761551708365),(1833,9408879927867479834831),(1834,292768063391268881),(1835,4686035998007800373303),(1836,1013428677710028996),(1837,9076798002144061571207),(1838,9335137996365948010660),(1839,9076770979996205637767),(1840,138546988695614),(1841,1139528917520589001),(1842,1153060607929000124),(1843,1130525566757953671),(1844,9445746396616023728321),(1845,125908377215123),(1846,572025879736934462),(1847,77380144848956864553558185),(1848,125908847075529),(1849,118209647952019),(1850,35738154827793),(1851,77380144857966262831538351),(1852,1013428677844263047),(1853,9335178524913699397813),(1854,571992890830938160),(1855,1153061706366836926),(1856,9445872495206566863053),(1857,7969930299079227113605),(1858,8781695141207319584934),(1859,9445746397715736690881),(1860,571992890495377430),(1861,508967235931873297),(1862,1135039063399170237),(1863,9076798003793396162695),(1864,508967236401635369),(1865,562985691106394148),(1866,127008023060627),(1867,77380661434348274131263681),(1868,1049465172316979241),(1869,70126220906302428560302216),(1870,53330676531260),(1871,65289927291497307614773383),(1872,4990042282019735149658621567631494),(1873,999917878961578119),(1874,139101174472756),(1875,77380587633869427754893521),(1876,83016819294246),(1877,9076798003793396162710),(1879,72846340934460285912645768),(1880,35738289086496),(1881,42540427911503047814804624650150420606),(1882,972888031169265799),(1885,1148557009375502556),(1887,91816133935174),(1888,1148524020133838998),(1889,9335065929974743187652),(1890,1148557009039925461),(1891,270245118056177705),(1892,118760477474949),(1893,292763115588943889),(1894,1144037465621381325),(1895,97311141642300),(1896,8302025743848535490655),(1897,12282405028),(1898,328789163828887559),(1899,30829748465705265861550086),(1900,15905980557),(1901,125906363785385),(1902,562985691710398496),(1903,423386197419933718),(1904,255035295166724126634533765124),(1905,1144046262788145329),(1906,1040455223679312073),(1908,1040435979809603750),(1909,9408911461862038323398),(1910,589329584920792348176835461254),(1911,38386715538020300621275180),(1912,1148538315932745878),(1913,1040457421293019305),(1914,79171347292193),(1915,391853304319385607),(1916,563003285440069692),(1917,123709689569481),(1918,423386197889835030),(1919,9445872513898734149806),(1920,69827377766453),(1921,563017029805056045),(1922,117111478550664),(1923,117111478624416),(1924,1013431976379072695),(1925,16617114660564635238629881849370001412),(1926,563000534513369133),(1927,391858251249369095),(1928,9445881521098123124919),(1930,64383048409795006278131837),(1931,68725987065921),(1932,1148541614467629239),(1933,68723839320096),(1934,563012082607030308),(1935,117112082866309),(1936,631424986976139899957829845014),(1938,139103322169557),(1939,14161453220),(1940,125906363785349),(1941,125908511531209),(1942,1148557009375518910),(1944,9335178463332792803345),(1945,490936345016475718),(1946,4686022496006085025847),(1947,42540468506036744737866892880091021365),(1948,1153061705090981983),(1949,631423777755100336306609701014),(1950,1153045212618539184),(1951,1148550411231879313),(1952,572025879535558743),(1953,9076798001593970114583),(1954,959377234502000809),(1955,9335137996365679403184),(1956,999917328266281095),(1957,495452588557656105),(1958,92919471194247),(1961,74357498236005667703169159),(1962,8560081978854747472005),(1963,9408979023553701093565),(1964,118211795378312),(1965,572010485164728352),(1966,77380144799410671918325920),(1967,114905475432480),(1970,118758598508677),(1971,954875284611965093),(1972,9408965508355497320620),(1973,67103352950408151892246566),(1974,77681453772975111538917512),(1975,139102919524565),(1976,66498004196050639363276864),(1977,563012080190726176),(1978,1144020419029745680),(1979,9408979023553500029150),(1980,463901001746030614),(1981,2990417),(1983,995412079304810661),(1984,33539064520742),(1985,56628540219439),(1986,8191327264456335212694),(1987,495452590436966473),(1988,123151678365775),(1989,495452590638293065),(1990,66498778815166203975770182),(1991,9408979012556504359090),(1992,1139534415615705294),(1993,139103322218702),(1994,77380144799411771899814089),(1995,1148541612991152309),(1996,10846928735012546469897),(1997,4649011904371877331020),(1998,121502545084448),(1999,508962288800735305),(2000,572019280922157135),(2001,3689691127350883926025),(2002,47832447107091),(2003,563017029335531597),(2004,13503584176538181550119),(2005,7121280977100065587333),(2006,118761685516435),(2007,123709555220616),(2008,123709353894024),(2009,68725986893841),(2010,8818336396986193051784),(2011,1144031959606591520),(2012,69826371084375),(2013,572017629976780822),(2014,139644487065687),(2015,139652338819167),(2016,2576145823432301823178280070594564),(2017,139646366089276),(2018,38386900045993434027507756),(2019,123709689569425),(2020,138544975429664),(2021,1080917243191697440),(2022,53332622811168),(2023,1008928926910300366),(2024,1080990362929848399),(2025,1144037465621504206),(2026,5152341173534926836468239774138518),(2027,18611017558423014092934938014148599854),(2028,74357719601440902302277839),(2029,8855193839287182786592),(2030,8412679160296561352741),(2031,2656412220204165152772),(2032,17531416839961858464342022),(2033,508967237542551600),(2034,2292135137996457148764911801876486),(2036,436896997912944708),(2037,77380144830928721678827695),(2039,495452587550908438),(2040,999917878961954963),(2041,77380587570810235804811452),(2042,1153060608667254963),(2043,9445746396616157954241),(2045,118211661512887),(2048,572024230469533775),(2049,572004986935435337),(2050,454899300049502253),(2051,1783478785128718412),(2052,13503521126143398363185),(2053,2854842515467903101423572104531151557235228724),(2054,508967235126427693),(2055,16980074677),(2057,1139543211977121952),(2058,7969948315127138263200),(2059,120960574890117),(2060,990910679573143685),(2061,963883583378350217),(2062,139650057355349),(2063,454892702644117512),(2066,9076870068535266394247),(2068,3800484190580187258921),(2069,1108003718115508390),(2070,463904850171043881),(2071,463901001410486280),(2072,126455917625429),(2073,76473450466204554316030088),(2074,3800484172986658979881),(2075,9113718510239037694120),(2076,1013427027637182597),(2077,9445881521099197178046),(2078,549493036447842323),(2079,1842034374364053553),(2080,51682885427219),(2082,972883632451625096),(2083,70126220505419380433600567),(2084,1026921332502495364),(2085,572008833883758630),(2086,70126220505421030774784055),(2087,4685936913316963606569),(2088,124807321936022),(2089,1315079681447624741),(2091,1842007985816510510),(2092,8560257638483816398993),(2093,3173087706696638316548),(2094,161082346160172),(2095,68726725238869),(2096,68723839320112),(2097,118210252169382),(2098,1004372540053184550),(2099,38085295888475773427105836),(2100,1035941177416278183),(2102,69827377856572),(2103,4686036006804967137335),(2104,4685981954812607651913),(2105,972865490509766791),(2106,6241656894),(2107,6678284360168126455881),(2108,91816603738213),(2109,32989308690468),(2110,34088820334630),(2111,572024229798355023),(2112,563005484866117705),(2113,37936372719621),(2114,1819489987276906528),(2115,3726683708984293662752),(2116,69826370871355),(2117,76473450461726243993059496),(2118,4686036006805369921598),(2119,283753167957860360),(2120,143617668984422448746939432964),(2121,508942496182009897),(2122,860249655597301801),(2123,68726725271643),(2124,68726724976693),(2125,222105711386670),(2126,980486898678163469707078221865),(2127,27203708975711765798461486),(2128,9408979023553701355741),(2129,508942496182009901),(2130,508967236401504301),(2131,436895898468458528),(2132,30829748429675369062522886),(2133,105007723020320),(2134,563017031214809165),(2135,52232104517700),(2136,1819524072808636460),(2137,572019281995808830),(2138,9371770247693405970558),(2139,990910679572619397),(2140,270245118056210477),(2141,67627347927078),(2143,116011228913830),(2144,53332488618049),(2145,14647106637931078631428),(2146,56630687752199),(2147,56631426015279),(2148,2398355985748178935849),(2149,7969898772232433369169),(2150,436884902143926289),(2151,68726725025851),(2153,62128782958640),(2155,247607655078599311672366743558),(2156,1153060608667255003),(2157,1139536614907355337),(2158,4362584112),(2160,14499388562457818710020),(2162,9408979023552627589310),(2163,77380661294669605875671081),(2164,139103053717710),(2165,572025878461669447),(2166,572025877991931983),(2167,1148557008704340161),(2168,382851052867166270),(2169,68725584339004),(2170,563017030409134125),(2171,1736791),(2172,1139537714083274878),(2173,4685909895568966672416),(2174,1040433780786299047),(2175,1157564208629399648),(2176,1764713253186938012756388855562244),(2177,33538661793798),(2178,69822218338743175975985174),(2179,72543851193610550935871685),(2180,1031444175731146949),(2181,69822882498114115143999575),(2182,72846303851795110653861975),(2183,123160269340877),(2185,69825095983126),(2186,131406270963909),(2188,633901772974222062692798636192),(2192,42540427933785061643122802844414517289),(2193,9335065932173966827584),(2195,2089311044680134223620899460161575),(2196,6752183940748373975134),(2197,74357498236005667501957255),(2198,9076667379610442629270),(2199,66498890031566697129222185),(2200,3221561349),(2201,1040437629076996246),(2202,77379554481081215765545120),(2203,76776124638478873618284631),(2204,15100813328),(2205,62129655373895),(2206,9372085527155850346583),(2207,454896551404675113),(2208,69825297080375),(2209,9445872482559699771552),(2210,139103321989301),(2211,191585238111952045798677282174227264891467223188766856),(2212,9335137994714801275044),(2214,1139531116745236676),(2215,8117540287056012042262),(2216,1783487578738401321),(2217,13429788191944442880044),(2219,8486403073003550941265),(2220,68723436593188),(2221,109960827248721),(2222,1153061709319430325),(2223,29688357502980),(2225,139650796011693),(2227,563000536124137532),(2228,348491518001465399849191168227942816268468),(2230,864791188107345973),(2231,21104009729206094655926453907719888937),(2232,8412363878087015538769),(2233,105565935550637),(2234,1067474072463122637),(2235,77380661434356521475252437),(2236,1139543211977121985),(2237,62126769553449),(2238,887268506998317097),(2240,77380661434348274601074892),(2241,77380661420846272550281435),(2242,76472970819349933284827304),(2243,1153060607928836277),(2244,495452590168531017),(2246,633902376145341804362129260566),(2247,633902378470248623925267964097),(2249,135804451725508),(2250,9445872508950931742894),(2251,508966136890007593),(2253,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d40948597106d 0x1d0409280f701f6 0x3bf406a883b00ba 0xf6c092836d0622) (w 0x99c3a0858f0122 0x14bc3c443db80ba 0x1d042cd859908d6 0x165c092836c8b2f)) (q (w 0x212c304904d0622 0x99c3a083db11b6 0xd0417743db80ba 0x1a8a177c8510e82) (w 0x210430989c30446 0x1e2613387411a3e 0x4ec0928a650519 0x184c4e181c72286))) (q (q (w 0x20ec420827100f6 0x2443a0826707b6 0x21421edc05d0b1e 0x1d8a3dcc1250dfa) (w 0x2e4c20984352326 0x1b9c5c888f9122e 0x14bc428876389b6 0x163c1ed87b90b32)) (q (w 0xb246e8480d80ba 0x166429a8be8903f 0x2fe440648db8b36 0x236c0658910901b) (w 0x3fc06a8fc091b7 0x210403c850b0196 0x207c46d81250362 0x21348208271006e)))) (q (q (q (w 0x20ec02e83db101a 0x1e602e858f0122 0x1ee417786090b2d 0x212a2cbc05d04ce) (w 0x1dcc406c83d221a 0x1e240cf8cab0f32 0x166c2cc846b0a5e 0x2d400b8c2c8f13)) (q (w 0x23ec4db828d09c6 0xdb416d831114aa 0x165c3c4812506de 0x174133874100f2) (w 0x1742c780911076 0x223c2df88ea8b2f 0x208c09886fc8f13 0x16fc7ba48db9126))) (q (q (w 0x1e2424088db0f0e 0x271482245bf8b1e 0x142c03d9017106e 0x1cdc65d88b50902) (w 0x16642978fcb0b7e 0xd0426d86f30b36 0x16fe02e87b900ba 0x20bc88584df1061)) (q (w 0x1e265118823104e 0x1ee609287871079 0x22b2413c95d0201 0x1a142e248db9e0a) (w 0x1ab4065871b070a 0x1ed43e387690d52 0x137c7e6859b1806 0x1d4098882711b6))))) (q (q (q (q (w 0x43ec7e5884d0f12 0x1e2608c9070870b 0x212488584df1095 0x21343c4883d1082) (w 0x16fc02e8005070a 0x24441d80790b2e 0x214203cc05d0b1e 0x11b416c883f18ce)) (q (w 0x166c7e6868300f2 0x22944a28f3685b3 0x76c63d4385800a 0xd441a68017040e) (w 0xe141758271051a 0xde8208271006e 0x184c80b890f1771 0x21048ca850b00f6))) (q (q (w 0x17416c80371076 0x2e5c2cc852f00f2 0xb66095883e806f 0xb6201bc079006e) (w 0x2024330438580f2 0x83c477900302fe 0x412c39088fb01b2 0x67c41f831913b6)) (q (w 0xdc341807900ba 0x3641dc883e81b3 0xde3418079006e 0x240c01984bb0eb9) (w 0x36657e88ef0ee6 0x2294440837b113e 0xdc03c805d033e 0x20f4367916882ff)))) (q (q (q (w 0x1dcc47343b990a2 0xd3418883b889bf 0xa2c2c784db05d6 0x2e5c0bf803700f2) (w 0x22322cbc17f0256 0x1f7c79687990ee6 0xb6c599834d0622 0x1b9c5c8870d2016)) (q (w 0x1c5c26f45bf89b6 0x21fc3ef90b50f32 0x14d40cf85bf1126 0x2e5c236852f0b1e) (w 0xb642cd85991f9a 0x1e402e817f0b2e 0x364406417f806e 0xdc02e819f02fe))) (q (q (w 0x257c68b886c81b3 0x3dbc1bd841712a2 0x32ec4a288811af6 0x17400286f3114a) (w 0x1ccc1dc417f8d06 0xbac1a6831110a2 0x5fc1bdc58f09b6 0xa2c03c803701b2)) (q (w 0xdc06c817f0256 0x2e4480543b980f2 0x220a26fc87f0e66 0x19bc8ae86a30c26) (w 0x261a2cbc2510e66 0x22d413e90b50a16 0x137c4b185971126 0x166c2cc846b0a5e)))))) (q (q (q (q (q (w 0xee4095858f09b6 0xdc03c805d02fe 0x81c7eb417f81b2 0x300c1758b6d069a) (w 0x43ec341883f1972 0x40ca1dccfcd0b36 0x2204436807b0c26 0x16cc34444df912a)) (q (w 0x442c2028879074a 0x2494435807b0c26 0x165e0cf887710de 0x258c1018fd70611) (w 0x1f7c3ed87990b2e 0x3f3487d86831806 0x137c65c859b08d6 0xdc06c80050772))) (q (q (w 0xde0bf805d00f2 0x4940958f071129 0x1e402e80d9006e 0x1e8484d40379f96) (w 0x3f203cc7db15e6 0x36603d90171382 0x1ec8a780d501f9 0x14bc01b88410a16)) (q (w 0xde1c2805d0b32 0x20ea0bfc7411cdd 0x254c20789110196 0x37442368535109a) (w 0x1742cd85991f9a 0xbd47774309806e 0x19446a287211f72 0x11b4352869f1976)))) (q (q (q (w 0x4642ca846b08ea 0xf6c412886d04d2 0x1a0c307863912a6 0x4ac01b805d0de6) (w 0x2132134c3090252 0x227a134c269103e 0x16ec6578f71129a 0x21ac20588788613)) (q (w 0x92c4b890b8870b 0x2db41a682072012 0x1dcc184838505d6 0x1f0c3ce87b1100e) (w 0x5fc5c6840f0f6e 0x11b423e852f0a6a 0x166c2cc8fcd08d6 0xf640cf84db0de6))) (q (q (w 0x1a0c4a986390c1e 0x20fc3a087b88613 0xdc02e83090256 0x1dec475430984d2) (w 0x25347798de310fa 0x1dcc47185b70c0a 0x14d4447840f0f3a 0x16647e68dd108da)) (q (w 0xf640cf84db0b36 0x246048883a870b 0xc241c282c91099 0x9a6134803700ba) (w 0x2102164c611080d 0x1ec164430984d2 0xc24164c3910a16 0x17401b859b08d6))))) (q (q (q (q (w 0x11ac16488408613 0x17418481190b2a 0x21b201bc269006e 0x12ca134c9530122) (w 0x1a7423584591f3a 0x183c3a0826702fe 0x3b6c43d417f8c72 0x4947834309911e)) (q (w 0xee606b90c2870b 0x16cc0bc90871649 0xbba1edcae91f16 0x1cdc3b1440ba1f2) (w 0x12ce2c784db1f7e 0x102e01b856d0816 0xbbc3048c970d45 0x32ec426805d04ce))) (q (q (w 0x15742ce846b08f6 0x1bcc205852f0aaa 0xbbe41f80370ada 0xbbc205c091107d) (w 0x212a177c05d0b1e 0x1b9c3998e3707b6 0x159426d8fbf1092 0x1a0c2b3856b0ada)) (q (w 0x32d442643db806e 0x42a226fc3db05de 0x245415383170626 0x15764b1883a8a6b) (w 0x2ba43db820f1b15 0x426c57945979f16 0x466c344c7db0b7f 0x1d76426855d0406)))) (q (q (q (w 0x1d723b1d19b0b2d 0x159c17784df07b6 0xbbe02e80370ad6 0x2c0429782db144d) (w 0x1b9c75d873307b7 0x20fc7df84df8c72 0x17426d860f02fe 0x1cb20bfc2ef006e)) (q (w 0x309c23d919b1366 0x1bcc41f884d0e6e 0x541c447738b76 0xa9a3bdc3e907c6) (w 0x1dec27083ad1f52 0x1edc3e488071546 0x159c2b5856d200e 0x1814587478988f6))) (q (q (w 0x1dca3ccc16b0b6e 0x3efc2b3856b0aca 0x1e64425477389b6 0xe9427083ad054e) (w 0x11ec2ce842107c6 0x1e662dd884d0f12 0x245440383130f3d 0x90427083ad0cca)) (q (w 0x1a3434a83e3046e 0x15b43c484270842 0x1e62332c2710ad6 0x9c40bf80050de6) (w 0x1e2602e803705de 0x23ac23d86650b39 0x1bcc0bf87730f12 0x16ec01b856d000a))))))) (q (q (q (q (q (q (w 0x137c43f417f85de 0x163c307895304d2 0x9a43ae883e84d3 0x163c177817f0122) (w 0x159c2b5856d00ba 0x109441e417f806e 0x159426d8fbf04d3 0x1d8c42542ef806e)) (q (w 0x1ccc71b86831092 0x2df47cc44258dce 0x16cc32b83e9210e 0x11ec1d68f8b15d2) (w 0x1df409d907a8caf 0x8b411b8241037a 0x126a332cb6d05d6 0x199465886230276))) (q (q (w 0x1d432b884b0316 0x11ec798859d103a 0x67c41e8849109a 0x17421285670ad6) (w 0x159c2b5856d0aca 0x1b9c0bf82ef006e 0x157413e812e85df 0xbbc097c83d1076)) (q (w 0x17401b856502fe 0xbbe01b84db1f7e 0x401a212c60f09bd 0x108424dc77b0f92) (w 0xeb40f144df87c6 0x11ec2ce84df074a 0x20f41348425109a 0xdc2b2805d000a)))) (q (q (q (w 0x3ef417785bb02fe 0x1bf441f417f806e 0x174177c12b03c7 0xbba0bfc17f024a) (w 0x12ec49542ef824a 0x5402d87650ea6 0xeb486283e307d2 0x195e35e85fe89bf)) (q (w 0x5fe01b817f1f79 0x14bc2598611228d 0x207442684810b3a 0x49409887371e6e) (w 0x78c41f850b00f6 0xdc02e858f1082 0x1b0c4fa41e382fe 0x163c0f1840a8967))) (q (q (w 0x42ac56c41e380ba 0x1ccc49984d305b6 0x1f6c579440b89b6 0x2134332c2eb0a8a) (w 0x15ac2ce852f0816 0x210428581e30ace 0x2db2205c03702fe 0x16cc1b885c518be)) (q (w 0x38dc309884b080e 0x159437986830e66 0x142c37385670ad6 0x5fc01b884100f6) (w 0x2bca2e2c46b00ba 0x213423c87db05d6 0x15ac424840b0b8a 0x102e01b81e30ace))))) (q (q (q (q (w 0x11ac42686650b39 0x210420582c9084a 0xdc2b3856b00ba 0x78c09581e302fe) (w 0x1ec30987828817 0xd0439988411076 0x80c57c8688884b 0x174212855d109a)) (q (w 0xdc2b3856b0aca 0xbbc20581e302fe 0xdc26d8fbf00ba 0xbbe1888eb083c7) (w 0xa2c1a0856d06f5 0xdc2b281e304d2 0x6f483c884a86f7 0x5c09d814d1732))) (q (q (w 0x9cc398828d0ca2 0x401c3be83110f1e 0x8b411b8241069a 0x67c5b682eb15f2) (w 0x1b3c2b3856b0aca 0x20f403d837b109a 0x78c13486e71082 0x17401b856502fe)) (q (w 0xdee1c2884084d3 0x1741bd8269025d 0x78c0bf80370aca 0xde26d80371f7e) (w 0x1b9c31c83db1d75 0x105c259894e80bb 0xb248a6840308aa 0x4be1c8850b00f6)))) (q (q (q (w 0x265442b87ef1139 0x5fe225901322f2 0x2dc0f1d179107d 0x21d2134c0370896) (w 0x217c44488d11a66 0x40a4437437b91a6 0x214c435887910ee 0xdee01b837b13a2)) (q (w 0x22ac1d68c7f21fd 0x234c0c9885f1112 0x49450f4385806e 0x404c24886711cca) (w 0x46541c2873f1bda 0xdec1c285590e7e 0x5fc05b437b84d2 0x16321c2c0370896))) (q (q (w 0x24d412a86e91fd6 0xe148ca883f12fa 0x112c05b85591f2a 0x2de1bd803709b6) (w 0x217c444904f21fd 0xe1601b88d30326 0x12fc68083c10b19 0x141c71488190ff6)) (q (w 0x1cfc2ac8f950946 0x136c1bd80b7070a 0x64c1c2844a816f 0xdee0f18193806e) (w 0xb6c41e8da11965 0xe1639f81251cca 0x18641bd85591eba 0x2de0c9873f016e)))))) (q (q (q (q (q (w 0x2dc31c8e031b69 0x211a05bc1930ab2 0x18e44894193806e 0x306c2e8891286f7) (w 0x156428482931b72 0x20ba1edc27d0e7e 0x102e39f88210fde 0xd44212c2db1cc9)) (q (w 0x1cfc41c840b0486 0xdec8098133024a 0x64c39f85590a12 0x64c05b83db04d2) (w 0x9a68c78982816f 0x2a44452437b89b6 0x228444e886d1462 0x102e518884887b7))) (q (q (w 0xdee2ac837b07b5 0x136c1bd82691129 0xdec134889e86f7 0x20e40c980b709b6) (w 0xdc42588ec286f7 0x11ac2b283e311de 0x4d428485af0b52 0x30121edc3ad0ab2)) (q (w 0x187c86c44799d2e 0x11ac740868d082e 0x4d473485090b5e 0xf6c45a88b10ca6) (w 0x460223cc4790ab2 0x20fa259cec50c8a 0x2dc1bd884b08f2 0x1d0c41f437b8326)))) (q (q (q (w 0x39ea1bdc19306f6 0xdec0c985591c06 0x14245ca437b907e 0x273a23cc193016e) (w 0x1b9c4b0912105b6 0x3a041a4455d848a 0x156421d85af2242 0xd26284887f1692)) (q (w 0x3ee42e2c1d91c91 0x114c2478b451d22 0x9142ae83490ca6 0x15643798509109a) (w 0x17121a4c8390b76 0x2d147488fb90ae6 0x22d4329830b091e 0x22c412285090aba))) (q (q (w 0x1564379834910b2 0x64c1bd84790b76 0x1744149430b816e 0x38a44898db90d8e) (w 0x11e418585590a12 0x26c4434430b8326 0x31721a4c86510c2 0x15c438c8c610906)) (q (w 0x45bc64c83751fa2 0x23ac0a189fb1f16 0x36e223cc87b11ba 0x21fc28489fb06e2) (w 0x1bcc23c840b11c2 0x1cd41bd83ad0692 0x102e0c980b70616 0x2e1c42a86532111))))) (q (q (q (q (w 0x22d41228a010286 0x2164458886f115a 0x1cd41bd80b70816 0x224a205c1930616) (w 0x102c4709029230a 0xc2c39a83ad0692 0x222a23cc0b70326 0x11e48278a31230a)) (q (w 0x2dc1d68349109a 0x64c185873506f6 0x422489343498816 0x188c4d885e91f72) (w 0x16cc32982570c4a 0x216445888ad116a 0x1cd41bd80b70692 0x1eda12bc1930616))) (q (q (w 0x1e5c5a28693083e 0xc647f0817d0482 0xcc48483150636 0x2a642f68fb90d4e) (w 0x21a422986531f0e 0x23ba1a4c3ad10ca 0x1ab423581331da2 0x3a2c7c38e91106e)) (q (w 0x174c3618ec28817 0x465c1f1861f06e2 0x12ec64989e088f3 0x240c37186ad0972) (w 0x4cc2d3856511de 0x11ac23b847f106e 0x1424205865508f2 0x102e47583ad0ab2)))) (q (q (q (w 0x103c3bf80b501b5 0x3ee4748841f02ee 0x194c5a28a990bda 0x413c426824508a6) (w 0x1cd41d683490816 0xd4404e81ae81b7 0x1f9c0f481e7090a 0x107c7d087b717f6)) (q (w 0x9147dc8b451d22 0x216445888b50ca6 0x1cd412b85bb01b6 0x186c01b86f30616) (w 0x212c1bd8193016e 0x36e39a9176813b 0x1a4c2b98cf11b11 0x9a212bc6530b42))) (q (q (w 0x281468042698e86 0x36e425f8efb0716 0x156480b8e291772 0x185c04e81930a0e) (w 0x2740c990db016e 0x2de4988100813b 0x20fa185c1e30325 0xc2c0c984db04d2)) (q (w 0x3e2c38c89028617 0x1c5426e86b28693 0xdee2d98f8b01a6 0xdea205cc0f1609) (w 0xa7e574840b053e 0x3e6a1bdc4e11f75 0x240c58284b91f3e 0xee46c344798542)))))))) (q (q (q (q (q (q (q (w 0xc4c05187a30eb6 0x12167598dec8907 0x123e39f83410632 0x1cfc24784250699) (w 0x2ba2212d013024a 0x23ac45a8b8708f2 0x28c442044798632 0x3f2247c84d10a2)) (q (w 0x102c6dc80d51a72 0x157628488b5075a 0x194c4d8837b134d 0x11e42ae829f1162) (w 0xc64428429f806e 0xdec00d8a7686f7 0x27421280db053e 0x179a00dc1930616))) (q (q (w 0x212214fc6a709c2 0x1cfc242401b8036 0x3e546d5811c86f7 0x2ba46d28348884b) (w 0x212410a84251082 0x85626d8311107a 0x34c2b28baf0b49 0x1cfc2ac8f6f1082)) (q (w 0xf0448643498a12 0xd247ca811d084a 0x1cfc2ac809d09b6 0x156404e82150e26) (w 0xd0404e837b0e7e 0x47600d81930616 0x64c10ac0db10a1 0x1c4c2474349823a)))) (q (q (q (w 0x1564284883d01b2 0x6c08e83491092 0x105a00dc193013a 0x24e206cc48d0932) (w 0x4ba08ec55907ba 0x1cd4259412f8c22 0x64c42883498ab2 0xa842f643dd8036)) (q (w 0x472212c6531532 0x1094426444b8896 0x112c0978841075a 0xf7401b809d0036) (w 0x1d0c1ed44258326 0x220489186ea87b7 0x14242ac83db1142 0x6c225812f1082))) (q (q (w 0xf742128037013a 0xf6c45844258326 0x3e1c42043db9142 0xf6c329871d0d4e) (w 0x27400d844b025e 0xf740c98425006e 0x47639f811c87b7 0x3f141f183770eb5)) (q (w 0x15942d3846b0e5e 0x9c46c283ad01a6 0xba418c8bfd218a 0x242414f89a6884b) (w 0x435c21288b10ca6 0x43145fe87e30b82 0xa7e18c8e8904e2 0x3f8423582410d25))))) (q (q (q (q (w 0x17b42b280330b4e 0x223c329891f1532 0x10961d6831b062a 0x194c54c8da50bd9) (w 0x67c1d68425109a 0x109642083110a12 0x169c2358a8907c5 0x15641d680d30aca)) (q (w 0x1f8c21288410a12 0x14242ac819f053e 0xf6c1ee85bb025e 0x27400d8193023a) (w 0x1edc3158b44853f 0x5f47f087970482 0x114c54c85ed0066 0xc543298fb9075a))) (q (q (w 0xe047c3417d8636 0x2d940ac8f268703 0xe021eec50910fe 0xc6442683818ca6) (w 0x5647938e28884b 0x5f41c0444b90de 0xf7422584250612 0x67c09783db0692)) (q (w 0x64c08e8559053e 0x2d1200dc09d0036 0x27612082e90112 0x212a08ec1591075) (w 0xdec06d401b8036 0x5f61168e7c825f 0xf4a14fc32d14b9 0xc262fa85f70092)))) (q (q (q (w 0x21b4015876f1521 0x5fc1348857113a 0x6c2ac803709b6 0x86c296417f8326) (w 0x15644b087350e26 0x86e00d8193137e 0x16bc09281331fb5 0x258416d821b1d4e)) (q (w 0xdc89b86e70e6a 0x64c00d85090ab2 0xaa0bfc17f0682 0x78c134886d01b6) (w 0x64c00d803709b6 0x64c389812e8057 0x6c01b913d01b7 0xae015817f0682))) (q (q (w 0x1b0c35c860b1ea5 0x46141c29012825f 0x5fe18581930056 0x169a0f1c193042a) (w 0x441c22e82db151e 0x9c6b28417052a 0x1ae428480070732 0x38a425f86c30d8e)) (q (w 0x138a10ac3190c3a 0x4942d38565208e 0x10ac16d8319069a 0x8546c083a10e1e) (w 0x36e48c2801b03c6 0x38a425886bf0a12 0xc2c0c9802b0ab2 0x461441e817f0c3a)))))) (q (q (q (q (q (w 0x16320bfc1930056 0x1cfc7ca8dbd0ff6 0xa520f1c5090ab2 0x279a10ac70f17ae) (w 0x78c10a881914be 0x1b0c25f817f0716 0x36e435c86bf0d8e 0x6c26d85091c52)) (q (w 0x5fe0c9802b0ab2 0xd040bf80db10a1 0xb6c54740db8616 0x341488de903c7) (w 0x17f46dc86c70732 0x15642848e291766 0xc640bf802b0326 0x20f206dc30b01b6))) (q (q (w 0x1b1c1cc800d1b8e 0x2ecc2fe8db90d72 0x64c2ac85091c52 0xae06d817f0056) (w 0x141c5b2812f1031 0x64c00d817f0056 0x1c3c2e882948057 0x4be1ce85d881b7)) (q (w 0x6c01b8349226d 0xf344f340378056 0xe7488480db001a 0x1afc36384c1097e) (w 0x14247148db90d72 0x4ba06dc5590b6e 0x36c01b412f82c6 0x6e00d802b0326)))) (q (q (q (w 0x355a015c12d1a91 0x39c28e403786f2 0x160428084ee81b7 0x17d450981d6825b) (w 0x1af437686ef1a2a 0x1cec3338dc32076 0x41a4157417f8666 0x85603880fc8327)) (q (w 0x13ba10dc53f0df5 0x1c82134c4bd09f6 0xabc7c283110aca 0xd263348b6e8617) (w 0x69a1bdcd690019 0x5b484843818026 0x1d5429d87de870b 0x1fe214807e8743))) (q (q (w 0x230446f881b1165 0x108c31943cd91ae 0x110c35684e287b7 0x188434743dd9b12) (w 0x17d40248196884b 0x87c56e44298bee 0x11e639a8c088897 0x121605d82d1020d)) (q (w 0x2f24386448f8e1a 0x13c41f980fc8967 0x169437489a1091e 0x92425943f38aa6) (w 0x49437483f31196 0x169425180050b52 0xfcc4cb44b38aa6 0x14762a985a90b1e))))) (q (q (q (q (w 0x1472296c0051089 0x20aa259c0050966 0x169425284b307e6 0xf521f9c0050aa6) (w 0x121408384f10016 0x3aaa242c70d05a2 0x268424286d1091e 0x1ba420a83f30a5a)) (q (w 0x3dbc42143f38aa6 0x6c42143f387e6 0x123e0938eca890b 0x1c32252c0490571) (w 0x41e374810705a2 0x12ce5508cdb03ad 0xf5425983070e19 0x2ec08280c109f2))) (q (q (w 0x154c20a81070016 0x130c37486d51342 0x1d0c2bd83f30a02 0x190418387108177) (w 0x21c400288728183 0x41e0028484820b 0x2112242c57d1e21 0xda205dc1070176)) (q (w 0x32b4182815f1542 0x14762bf86768967 0x32a22aecf251089 0x42ec38e45a186f2) (w 0x117c35045c18ca6 0x35d47f8837a8b8b 0x15fc280848b077a 0x16dc87e85fe8917)))) (q (q (q (w 0x14042bf8da88c2f 0x2112322c4170c57 0xfe45b48b4f01ce 0x1428681350e86) (w 0x22f430181648ccb 0x1c1c5b4825714a6 0x22dc45f8b5d060e 0x18ac69d8bc107f2)) (q (w 0x230c20b885b10e2 0x2b2c3f880bb0de6 0x156428681350e86 0x1d0c25986650b76) (w 0x30440804257826a 0x20ac7ee824707f3 0x143442e88731196 0x191609a86448967))) (q (q (w 0xfe2259c0050965 0x216c45d8b5d0286 0x41469d8bc10966 0x2ec2868acb0c8a) (w 0x1d0c12b8b090ab2 0x4d43a18787026a 0x1d0c2868acb226a 0x1632082c1350176)) (q (w 0x2c545b48b4f01ce 0x16a421d85af095a 0x4d43f880bb0e86 0x2ee5e08d3b020a) (w 0x232c4158b1f1279 0x1ad45904257800a 0x95c30f8ff50e12 0xcc41b6822d1086))))))) (q (q (q (q (q (q (w 0x2f0405d85030b6a 0x1d0c2c78d3b0f0e 0x142405d4257826a 0x192c46340bb84ae) (w 0x11fc02c8adb06f2 0x2174465882b1152 0x2f0469d8105000a 0x95e09a87430f0e)) (q (w 0x20a489e8aa91179 0x229c45f885b16ba 0x22da1fcc0051186 0x2f048a283f904ae) (w 0x156469d87430f0e 0x4d43f881050176 0x39c07d40bb8b1e 0x2ee09a80bb0a06))) (q (q (w 0x2bfa082c07d0201 0x1b0c2ff42578896 0x13ba1fcc6d109de 0x175c51f844b8d86) (w 0x16363668f768967 0x21c445e90351109 0x16d645d885b16ba 0x33c429886310f5)) (q (w 0x16d43d69031203a 0x1634080801f0966 0x116412b83f90c36 0x2b3c2bf85ad08aa) (w 0x3540728105082e 0x2ec3a1901501f6 0x154c2ad8503026a 0x22ec6748b82820b)))) (q (q (q (w 0x10ac02c8b5d203e 0x20a4438849d085e 0x3fdc453841710b6 0x140c2d4857b0876) (w 0x33c12bc743026a 0x127c082c1051076 0x15ec21d8ff7082e 0x1d0c09a85030b52)) (q (w 0x124c7c9442b8992 0x16b42bf8416893f 0x156c3a18503026a 0x127c08244b38aa6) (w 0x10ac259842b0992 0x15fc72681048857 0x4d43a185591f26 0x3a0425641058a06))) (q (q (w 0x15ec28782572026 0x4147fb85a90876 0x140c09a87430856 0x3ea082c743230e) (w 0x3d9409a85031372 0x4160828503026a 0x446412bc57b07e5 0x4d4082862b0a06)) (q (w 0x1b3409641058e86 0x10ae35a8bee825b 0x127e17982fb187d 0x13c427a85270b15) (w 0x15bc32c87208967 0x19cc1e48eea8a1f 0x18a43108c468ab3 0x387c64687a28b6b))))) (q (q (q (q (w 0x1b342c090e48c37 0x1c3c373874a8c57 0x1dc40e46458e22 0x3882332c1011082) (w 0x3b1a33bc26d0092 0x4a469e468985ee 0x1b8e30f86fe8253 0x14543ee8d5309c9)) (q (w 0x196410989a30f46 0x25244798a9f2282 0xa92375c6290db2 0x1e9c13b818109ba) (w 0x1f6c1188e6d0fba 0x15cc2898eef0fbe 0x18a421386d90dd6 0x1bf6299840e8dd7))) (q (q (w 0x1c5635d86c709dd 0x221c397c0051109 0x1d8e00288988ebb 0x18da23fc47f0c95) (w 0x247a31bc7a91006 0xa0c675464b8ada 0x1dce703836d0ecb 0x1bec3c1c6db1345)) (q (w 0x1e0a3c3c547188a 0x15c447747838dba 0x6c45c47898972 0x161c15b4799800a) (w 0x141472f837a8f3b 0x1eb61e186d11d2a 0x2f3c3e880a10f3d 0x7840d340a1876e)))) (q (q (q (w 0x1e7a09fc13f1932 0x324c40382a704ee 0x28600280a10cc6 0xa8c01880b918e9) (w 0x3e0c863902f0552 0xbb41a547b182ea 0x1f0e31c8dfe8f73 0x10723f1c5030b59)) (q (w 0x1a2c3bd441d8842 0x24bc2ba47e78c42 0x16362c0858c8aeb 0x10923f7c3191f75) (w 0x14bc37f47f1848a 0x376c27a47fb89b2 0x12f436a80e714e6 0x170c3fd480989fe))) (q (q (w 0xea41f147fb86e2 0x4ac6d0480d9b12 0x1b9c3998b009033 0x207e32e85749037) (w 0x92a410c4470ef9 0x119c79d424b8f5e 0x13e23d7c6cd08c2 0x11541ea482787aa)) (q (w 0x39b46d18a9890a7 0xb6c57748558ca6 0x1cf42c087e290b3 0x217e18e8cf88fc7) (w 0x2bda430c5331ab9 0x15442d448638b02 0x288473e48658af6 0x29ba435c6d90632)))))) (q (q (q (q (q (w 0x11bc2ba486d8a5e 0x263c1b7486f88ee 0x5243d2487186d2 0x1df2439ca7505ee) (w 0x14ec17382fb076a 0x62c30e43b58a9e 0x138a43ac5ff0bea 0x165243bc4b9212e)) (q (w 0x396a43cc47b0ace 0x4d449b487b8af6 0x21fe35484e690fb 0x25221f9c73507e5) (w 0x1be246dd0d30cb2 0x24363d489a305f6 0x9f45aa804515e9 0x40041da8ad2921f))) (q (q (w 0xed631086d9140e 0x2ef2488c54d1aa9 0x250c266491394de 0x11d42a1859c922f) (w 0xd261e48348924b 0x29a495c02709b1 0x174a496c0b108b6 0x9140d3492f8c76)) (q (w 0x1ee612287b8926f 0x44b249cc2711d25 0x2c6447349439406 0x148422e9108928b) (w 0x1b4425e8d7709ea 0x1b441e48aa6929b 0x25466cc892a929f 0x419a4acc4f7082d)))) (q (q (q (w 0x16cc2f58923041e 0x257e2ab8b4292bb 0x2b3c4af8865082d 0x7a40f0835092c3) (w 0x25c6188891492c7 0x13524bec5b71711 0x18a437f49838982 0x110c243498785f6)) (q (w 0xa924cac59d0b32 0xe84686499795be 0x3aa407c49b18fbe 0xe224d9c04d0346) (w 0xbcc73a441b8836 0x26fe2bd8eaa936f 0x36824e2c4c109a5 0x1ce465349cf85e6))) (q (q (w 0x14fc683859c93a3 0x27863218b4693b7 0x15824fac0e109e9 0x12ba4fdc411082a) (w 0xe5c72c44af88ae 0x280e166833e872f 0x101a502caa50e51 0x2bbc2d54a13885a)) (q (w 0x17b40b58854943f 0x258627d896090ab 0xe12510c1310161 0x39fc2d64a2384ee) (w 0x1d963b28366944f 0x28211ec23d0d29 0x199c30c47b18f62 0x6c42cc4a318d4a))))) (q (q (q (q (w 0x9545b48cf2947f 0x11ce239859494a7 0x148c4a680bd0d91 0x1b4425e84d309aa) (w 0x1b441a445238b6e 0x148e00485228693 0x25366c78e8f07a9 0x13ba52ec12b1991)) (q (w 0x372252fc4bd09fe 0x29be2828a658daa 0x29c6136867707a5 0x38da542c6d114bd) (w 0x242c47f4a8b8e76 0x1c72547c45908aa 0x1f243bd4a918632 0x2a962d98c32953f))) (q (q (w 0x361a553c47b2181 0x1d045294aa99926 0x1b346138c4094a7 0x1cdc3668c309597) (w 0x2b2e39b8aca959f 0xaae36382ab09f1 0x17ea569c52f14b5 0xf0c2db86030446)) (q (w 0x19ee33d867f0da2 0x11e256cccd70805 0x1c46d644798b02 0xb2e13b82ca95bb) (w 0x31ca56fc4111d99 0x19b42c38af78d9a 0x2bfe00b814e95f3 0xd2252bc37314ad)))) (q (q (q (w 0xb1c38f43498c02 0x1c6c22483e2858f 0x1652584c56f08da 0x2c562b78b0f88da) (w 0x1a7c352873b0d01 0x2c663668d268d4b 0xad258dc3cf1c85 0x2c7e36a828501d2)) (q (w 0x105a590c6d109e5 0x5ac5a94b398aae 0x2d1e3a2895e9687 0x33025a4c6ed1add) (w 0x1ccc6bd4b4f8e76 0x3bfc11389de96cb 0x1ccc5b7c6e70e56 0x2e0e18c85c096fb))) (q (q (w 0x3b4a33fc2270cfd 0xe7a5c3cb5102be 0xac2012c025086e 0x10de36787310d82) (w 0x141474a83c315b1 0x1a9c55485b495b3 0x9c406286fb0dfe 0x11041ee45b585f2)) (q (w 0x12e425d8fe487bb 0x28743558688971b 0x138c35687b2943b 0xf3447447b389d2) (w 0xf4c22e8d46879b 0x1b4c1e3912a9723 0x273626389cc878f 0xae2263c4c70de1))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c0c88ac3044e 0x2b0e1668c168de3 0x2b0e56180bf166d 0x2b0c36482d3182d) (w 0x2b0e13e85b70da6 0xa5259bc2f3112d 0x2e4e0af85d503fa 0x9f42db819103ae)) (q (w 0x2cc40eb4b979586 0x2b0c5cb85f71726 0x2b0e13e85b70da6 0x2e4a5cbd0f71089) (w 0x105a5ccc27d0b6e 0x1b2425f9109125e 0xf4c02382b905ae 0x37ec0eb827d0be6))) (q (q (w 0x1b4c5cb85b71a2a 0x58c00642d78cd2 0x325cfc195125f 0x6545cf8ba394d6) (w 0x2b0c16b85fb173f 0xb5e3698b970b6e 0x2e8e00681631745 0x2b0c2db8b9f0bed)) (q (w 0x264a5cfc6d3172e 0x1bc415c8abd1726 0x2e8c0ca8b89008e 0x2e5c561827d0b6e) (w 0x32378cb9f0da6 0x1bc416b83c7190a 0xb5e56185b7173e 0xf1e36983cf2255)))) (q (q (q (w 0x105c18086690c99 0x335c1cd82950baa 0x175a378c5b7001a 0x75c51786f1125e) (w 0x17ec2fa81911732 0xf1c561827d0da6 0x1932378c5b705ae 0x1b240c888f50e02)) (q (w 0x105c51784c303ae 0x175c2ea839b052a 0x1b4c5cc800d02c6 0x16dc1e38ac304fa) (w 0xb5e16b86f10792 0x1762378c4c31415 0x32497c1630736 0x270415a4a0b963e))) (q (q (w 0x17c413e86d31e52 0x14ac08542d785ae 0x291c59886168a57 0x1b4c60b8a4f05fa) (w 0x3216bc2d704fa 0x57c51d45f19e52 0x2c8a30bcaa1148e 0x17c62f8827d01c6)) (q (w 0xcf255ec0eb1645 0xb5c36980df170e 0x2e6c19e42d78be2 0x217219ec27d149e) (w 0x2fca2f8c85b000a 0x6c44234a4f85e6 0x2c8e40183da9587 0x211a5c3d1090ba5))))) (q (q (q (q (w 0x144c4eb4b898256 0x1c741048687089a 0x364c213834b0e3e 0x1a1e176891b0db2) (w 0x263a5c9c2ed19a9 0x90c4db498f8506 0x2e7e28582149733 0x12661c58499080d)) (q (w 0x1bfc103841f0ef9 0x387c6468351069a 0xc40178a689747 0x7947bf87c2805f) (w 0x1aac4e94a698c72 0x77c21389d49753 0x144c36c891b0df2 0x23cc22686d90df6))) (q (q (w 0x376414841df92ae 0x17524eac29702c6 0x218a5d5c6390c1a 0x1fb415348638d9a) (w 0x2bac39847ed854a 0x24a2575c6d70d4e 0x10743ad8a0706ee 0xdde32f8abf0f4e)) (q (w 0xbc41a581e10df1 0x9dc2f081809253 0x102c2b8837709ba 0x43141d688f317fa) (w 0x23bc25c83768303 0x60418e87192082 0xf8a0c0c3ad218a 0x114c222863306fa)))) (q (q (q (w 0x107c79943778fb6 0x1d521bec41d140e 0x1df41bb84450a22 0x13a427184b90976) (w 0x1e8c7e288031292 0x25221bbc7a70f52 0x4182205c8f30426 0x7ac03f44dd8632)) (q (w 0x7ae2be83f280ff 0x1f8a1f9c1d31f55 0x1bb42424511826a 0x1476280851c890b) (w 0x21ea2f0c4650f5d 0x13144fa47198986 0x1f8e2c38a8e8f5f 0x329230bc3310c2d))) (q (q (w 0x1d0468f487b8e82 0x5fe367817e93eb 0x157a547c6b51c25 0xde448b455f8c1a) (w 0x21d63698874922f 0xb1223fc19f08fd 0x10a2162c745026a 0x10a634f85f70432)) (q (w 0x2ece39c86ed2305 0x8642fb4bbf90a2 0x2f0636586bd1432 0x1aca5e1c49108d1) (w 0x79c4f6499d933a 0x24325e4c2f720da 0x2caa486c40f0db2 0x144c37d4b2b83a2)))))) (q (q (q (q (q (w 0x1445d4bcf8db6 0x2f7623a90a697af 0x209a5f6c1db0b8d 0x209e36a800b01d2) (w 0x69a3b1c763112d 0x11146854bef990e 0x165455f82130d0a 0x325fac8f31292)) (q (w 0x180c4a34bf981ca 0x396a4a3c6d10b6e 0x10a25fdc6cd0b02 0x17d40b1815907da) (w 0x7946ff85b70da2 0x49c72a41598c02 0x1400d88bc87db 0x43aa5ffc8c90853))) (q (q (w 0x46448d4447888e 0x2522603c117180b 0x216a604c4450886 0x17b242dc8670036) (w 0xf9a433c20b0426 0x16b220dc3e90836 0x10b42d64c0d8fc6 0x5d45c145a98b52)) (q (w 0x303e0ba89009707 0x3d52608c5051ac1 0x56c0e34c1380e6 0x307e5b587569837) (w 0x1d7a241cd850905 0x37c3ea4c2d8282 0x30c630383d68fab 0x2b165b886c71589)))) (q (q (q (w 0xba3eac7d51121 0x440c4f6402f805a 0x310639d8ca69867 0x35a2627c3c320b1) (w 0x15447144c5b9df6 0xe946b84c5d897e 0x7c7934c5f98fe 0x2b040694c6196e2)) (q (w 0x3ad2069c3ad0ada 0x26f2560c0e50a0a 0x3eb400649bd84fa 0x14146d78ac118cb) (w 0x3842628b3c98cf 0x4947db4b3d8a06 0x1ab45124c6b9b7e 0x357a637cd7f0a92))) (q (q (w 0x10f43274c738472 0x43c48d443d83fe 0x15b42998beb0b32 0x2fae2b6840a821f) (w 0x1f862ca87e10d25 0x26da63ac7391f29 0x26e46bb42498492 0x31ee1b88ad698ef)) (q (w 0xdd61ba8c9107d5 0x381a641c39909b1 0x98c6814c879662 0x285e22f8a1684c7) (w 0x1f6a648c0731ab5 0x1ea45914c978a86 0x326e236859a9647 0x200c207863320bd))))) (q (q (q (q (w 0x328685b8fb0993b 0x1afc2588db70e61 0x329e39e8484994b 0x2ecc39c8b8f082d) (w 0x28644ff4b8f8cce 0x17cc39849ff83ae 0x3f146f845f389f2 0x32be1ee840e9957)) (q (w 0xbcc5d1cba30b39 0x2be48744cb38a8e 0x8242f64b7d96fa 0x32d6433834f040a) (w 0x1bda65bc54f0dfd 0x32e62a18595083e 0x306a65fcffb14dd 0x1ea464e4c1b80e6))) (q (q (w 0xa9c6a785ea9983 0x331e35884b10d5a 0xe1a666c3170eb1 0x1f245f48d230032) (w 0x16747b9861b0f52 0xb2a1c3c7a117a6 0x8f2165c6e1063a 0x18ec34f423d8c52)) (q (w 0x11c42b58594863b 0x186e0958cb288e3 0x1b8618c817518bd 0x672225c44b1c71) (w 0x10545a44be9807a 0x2bc21880849693 0x2160e882531796 0x2be1828bdf19d5)))) (q (q (q (w 0x2fba218cfbf11e5 0x160c5664bdf82da 0x2fbe563883a959b 0x154462fc57d10f9) (w 0x333e523883a9967 0x1c7251bc421146d 0x2ea618c81751752 0x37ea66dc01b109d)) (q (w 0x2192674c5b70c02 0x1bb4395486589f6 0x15044604cf18d96 0x14042254cf38a8e) (w 0xcf2225c6d10786 0x6c5eb4cf98d72 0x340658d800c97af 0x320a405c6211015))) (q (q (w 0x39458d4c838aae 0x3cc0778ac49637 0x288e13c8a22958b 0x340e18280af06dd) (w 0x85a682c5851691 0x1445f4217984a 0xb946214d1f8036 0x34e629789129887)) (q (w 0x108e2e184231b05 0x14bc37a917d09b1 0x195e32b87308deb 0x141474a83c30f01) (w 0xa9c10589e28f03 0x3aaa4f1c271122a 0x84269dc6cd0b0a 0x1672108c50d0aae))))))) (q (q (q (q (q (q (w 0x388c5464d458886 0x35260708e449a8f 0x314c49a8bd9052d 0x141407d4305860a) (w 0x9d481e493581ce 0x3244609864e84eb 0x99c3098e1d1836 0x2f6625187450176)) (q (w 0x250a31ac5810c69 0x1b5467282af183e 0xb3c7034c139542 0x3142167cb6b061e) (w 0x39c60947658eca 0x193a60dc0bb0e8a 0x9f41674c1f8872 0x38743508607190e))) (q (q (w 0x128c3a280bb06ba 0x181c1e18d68859f 0x122c34086a298a3 0x9a42b1448b8946) (w 0x104420a857f0a3a 0x11a228ec6811356 0xa2234c3bd0afe 0x105c55583f107ea)) (q (w 0x190c21e81f908d2 0x24c245851d0d42 0xd6455083330662 0x1c5728765026e) (w 0x314405d87450daa 0x4de2808bd90946 0xd4c0fe851d0d41 0x1d1405d8aa10662)))) (q (q (q (w 0x1dca1a9c6d50946 0x14721f8c25506ba 0x2ec35082cf03a2 0x1d141b686d50946) (w 0xfd60fe8c1a859f 0x1d141a983f1059d 0x1b0464342cf8daa 0xccc2c08ab10e5a)) (q (w 0xfd416743f18daa 0x31441f886d50eca 0x1d142808bd90946 0x122c3068136859f) (w 0xcb4198835319d6 0x2f643a283f1059e 0x4de251850118a2 0x2782167c2f920d9))) (q (q (w 0x30c424b435384c2 0x1c28680711d5e 0xfd609b838f0822 0xccc2428e3f082d) (w 0x154480c443d8e8a 0xff2234c507082e 0xd6470c43fd877e 0x1c6d582c486b3)) (q (w 0x141c1c9846907fa 0xff657d883a858b 0x213c48d82db05f2 0xffc29780bb10a2) (w 0x141c1c982c52032 0x230a162c43d0946 0x12164678469800a 0x4dc1fa82c5172d))))) (q (q (q (q (w 0x2c7441d4137909a 0xf401d82ae858b 0x122e2c7893087eb 0xc4437d82db06d1) (w 0x3ea24bc6d911e6 0x14bc2b284970faa 0x21442458f5d0b5a 0x128c3a280bb0532)) (q (w 0x21345cb843d0a0e 0x26fc636443d826e 0x1b5428080e9155a 0x3ac38c89588917) (w 0x3224bc6d50a02 0x4dc21e84970916 0xd4c6408c12887b 0x122e3a280bb0c26))) (q (q (w 0x181c35083f10d01 0x74413089e10c86 0x128c3a280bb1826 0xfc6640848b0822) (w 0x2e5a245cc7d1075 0x4dc21e83f10422 0x18ec30c4137909a 0x21021f8c6a30d42)) (q (w 0x34dc41d4137826e 0x121c7bd8632887b 0xb6c60b4487883e 0x125e36c883b0df6) (w 0x14764e2892b0019 0x125e4278547092d 0x43c5038cb917e9 0x1b6448d82fb05ce)))) (q (q (q (w 0x3a540cd410f8a8e 0x5760ae829685cf 0x16b64798ab51235 0x246a30ccfbf1a79) (w 0xb9c00646818a8e 0x4dc24b884685cf 0x25e46e18e16892f 0x1445c471986ce)) (q (w 0x39c67e88c50ee7 0x2ca435f852901e2 0x243c57a87190fae 0x46c5638c7d16aa) (w 0x9f446c86cf0666 0x15940928fc88237 0x1e7a3eacac718fa 0x198c40387b70c62))) (q (q (w 0x1b6c2f485eb0892 0x1bfc37d8c450d4e 0x1f5447688e70a8e 0x291c550820315ce) (w 0xb6c08d827d02d6 0x2bd4428411b8606 0x2bd208dc27d0236 0xccc39d890f0e32)) (q (w 0x213424b811b10a2 0x327c41d827d026e 0x123470d411b9076 0x1c7419444978b16) (w 0x1ba406c86a10ca2 0xc4414c870b0dae 0x2a84320832d19d6 0x2da442688410e82)))))) (q (q (q (q (q (w 0x1e64462432d8662 0x2c06f83588bd3 0xa7c4fa85250212 0xd9c3b28ceb0d6a) (w 0x1d0419689791b7e 0x150445b400b909a 0x35ac1d284e918d6 0x405c3888fbf0d32)) (q (w 0x270420985250bd2 0x42406a80e701e2 0x33ac66f87c5053e 0x21ec6df836704c2) (w 0x105a078c6070e82 0x1ba45478dbd06a6 0x181c36980f10d7a 0x1d0419681370016))) (q (q (w 0x252005c84d1082 0x1a8c15c8041094e 0x6443f586c50456 0x181c3698d150cd6) (w 0x25612a83668083 0x2c4268741065a 0x9543a080408017 0x231c7ee8c988083)) (q (w 0x32640a185f081e3 0x2ffc078801b17ae 0xa1410a800c81e3 0x39c2dc87010d92) (w 0x3fd2084c5050daa 0x64624b82b30a42 0x3fec073818f0212 0x36fc07886d5197e)))) (q (q (q (w 0x2da402082550e82 0x32fc07381908083 0x3c636a82550e82 0x4262f48f5f0d41) (w 0x1c6a0c7cbd7118d 0x646467885d178a 0x6c002894b1185 0xabc0c780d50322)) (q (w 0x3efc08486510446 0x36fc07881250bd2 0x210409b80410c3e 0x95416d832d0e82) (w 0x46c426800b16d2 0x1adc3628c868083 0x18e484581650d3a 0xa2c42080410c1a))) (q (q (w 0xc1c19687410236 0x21340058b6904aa 0x1040c189c28083 0x2134420800b16d2) (w 0x10626588f28017 0x105a078c4c7082d 0x15f467841098736 0x34142898082cb)) (q (w 0x1bd45e6418f9382 0xbc43d441918286 0x8ae69c912e842b 0x340212ac33115cd) (w 0x6544cf429f9902 0x377a0cac29f001a 0x3ec0808de901be 0xae631089f0853f))))) (q (q (q (q (w 0xcb653083a706ed 0xd4e33483c90bf1 0x193a1accd070ef9 0xa0414a441383fa) (w 0x125e2a386fe852b 0x20ea263c62112a9 0xc4c16044cb9bd6 0x17e488a84048583)) (q (w 0xc5c51945f18806 0x288c15445f98632 0x19cc71e4631854a 0x1bd66a3883a8dd3) (w 0xae2380cbd51075 0x1c6e3108cd50ff6 0x30e23cccb071675 0x44629f86210222))) (q (q (w 0x17c23e2c12b069d 0x37ca2f8c03b008a 0x22623eacd310d8e 0x2ae456b47d785e6) (w 0x277a3f5c3791b82 0x20ca45bc6730b0e 0x18a408f41b5836a 0x43ba4a5c2a50c62)) (q (w 0x80c2f14955a1d2 0x25662ee816b2152 0x33da078c28701e1 0x22437c42878f6a) (w 0x30144e7408985ee 0x104455d49ab85e6 0x5d449b49cf882a 0x27861898ccc926f)))) (q (q (q (w 0x13424f8c55509a5 0x189c3bd49f5a212 0x117c4ef4a238c42 0x23fe366858711fe) (w 0x1d54623862d0fbd 0x1b6c06280cb1e1e 0x3c3437d86ff0d52 0x29f2519c27105f2)) (q (w 0xbe451986fb0882 0x1a8436b8a28948f 0xa4441d4a298e4e 0x298635f84d48523) (w 0x243253ec6071d09 0x217c8568573063e 0x1b647dc894912ae 0x2aae1de8e9e951f))) (q (q (w 0x79242dc00510b5 0x1ca255ac6392212 0x326a55cc66f1cee 0x16144a64abb8ad6) (w 0xa0441d494d882a 0x2b1e29985988503 0x320a572c6b10111 0x31343494ae78a12)) (q (w 0x1d040604afb8cb6 0x364c0ed87a48183 0x1e96174896306a2 0x28de51b847707d5) (w 0x2e344ce80b909cd 0xf7c1f0875510ce 0x2bec84e90ad084a 0x1b6432d8c4d0462)))))))) (q (q (q (q (q (q (q (w 0x109602b805308a6 0x281c486c54f1219 0x109622984251346 0x1acc8cb86210fb9) (w 0xee43df80b90642 0x1e9c3d181cf0eb6 0x102c27283df047a 0x15c427188f3123e)) (q (w 0x14c36c84250972 0x1cf43f141cf80ae 0x39467143218a22 0x5460a8883a8817) (w 0x20ea144c28b0511 0xa4c41d428f851e 0x1096478883a8527 0x20ea17ec2fd1075))) (q (q (w 0xa5c41d43038606 0x55e0ab883a852f 0xc3a13ec27d1075 0x9fc41d430f8516) (w 0xc06180883a84ff 0x20ea0afc15f1075 0xa2c0b4416382c6 0x139651d883a82d3)) (q (w 0x20ea359cb551075 0x2a0c41d47bf953a 0x247e4f3883a91e3 0x20ea4f3cb331075) (w 0x2cb441d4a3b96a2 0x2a6e54d883a9507 0x20ea54ecb0d1075 0xa2c5b54afb9622)))) (q (q (q (w 0x2c1e5da883a8517 0x20ea586cb851075 0x339441d4b1198aa 0x2ca664f883a963b) (w 0x20ea596ccad1075 0x345c41d4b339a42 0x2d465ad883a9677 0x20ea557caaf1075)) (q (w 0x389441d4b559c0a 0x2da6719883a96b7 0x20ea5b5ce231075 0x3c5441d4b859ce6) (w 0x2ed6769883a971b 0x20ea5e2cd551075 0x3d1441d4bcd9ace 0x2f66824883a97ab))) (q (q (w 0x20ea59acb351075 0x41dc41d4bf59e52 0x304e7cb883a980b 0x20ea089c1131075) (w 0x26c41d479b8f36 0x1db63b6883a8137 0x20ea3c8c7911075 0x1ff441d429d853a)) (q (w 0x1c5e38b883a8ffb 0x20ea1c1c3831075 0x1fd441d4c179b62 0x1a46348883a8feb) (w 0x20ea372c6e51075 0x25d441d4985930a 0x254e4a9883a92eb 0x20ea60dd00f1075))))) (q (q (q (q (w 0x157c41d4c31990a 0x30e681b883a8abf 0x20ea4c4c9891075 0x25dc41d412f825e) (w 0x243e487883a92ef 0x20ea30bc6171075 0x24bc41d433d867a 0x31566fd883a925f)) (q (w 0x20ea4eac9d51075 0x56441d42d785ae 0x26f64de883a82b3 0x20ea635cd4d1075) (w 0x318441d4c7d9e4e 0x2446488883a98c3 0x20ea641cd031075 0xa5441d4c8599f2))) (q (q (w 0x5760ae883a852b 0x20ea562cac51075 0x2b8441d40af815e 0x321e674883a95c3) (w 0x20ea182c3051075 0x1f5441d41118222 0x1fae3f5883a8fab 0x6ba41dc5031299)) (q (w 0x11342ba4247848e 0x324636c871d11e6 0x327e604844707d1 0x1e9c1f483ab0eb5) (w 0x1bfc36e87830d16 0x1a0c23f4cad8df6 0xccc39e8a2688ff 0x313484f4a278b06)))) (q (q (q (w 0x40043479097057a 0x42b44a4895720da 0x151c5194cbf8db2 0x15ac52385949467) (w 0x20ba519c5471466 0x14046974a478492 0x1496292810a999b 0x27d627d84bd13e9)) (q (w 0x1e0210ac2e10429 0x1cc23c0c3c31d06 0x19cc30583f9055a 0x1b0c35f84f11c62) (w 0xab61e186d109de 0x33561c28ed50eb5 0x1884314905d03dd 0x18a609a8dae83df))) (q (q (w 0x308e25e84fd1845 0x1f6c74e8c192161 0x29fc1674cdf8256 0x12f428084d299c7) (w 0x105c07084f699cb 0x13de67285570aa2 0xf2c25e891d0019 0x105c27b85010afe)) (q (w 0x13de67285510aae 0x154e2a9855b18d9 0x255c479853b103d 0x153c48d45579236) (w 0x13a22abc2f30aae 0x30723f9cedf0fe6 0x2fb240fc2a30d5e 0xd6c3984bed83c2)))))) (q (q (q (q (q (w 0x24bc041435b8e4e 0x2bec09883031db2 0x1c41ca82970052 0x7b2041c1631b5e) (w 0x3bbc4ab492f85f2 0x15a40f48abf19cb 0x2fba674c91b140e 0x16143934cf78262)) (q (w 0x20fa67cc6cd0dda 0x213c423883d0176 0xa4a05dc31b063e 0x39c64247158e2a) (w 0x4cc6e94d0194ca 0x30362c08c0c9a07 0x12dc1538aa912cd 0x5d440f4d078d62))) (q (q (w 0x2b8e09e8ae2903f 0x1604288842d10f9 0xde466c891690fb 0x18ec30685d299b3) (w 0x109c319463b871a 0x345e4e086b29a2b 0x94e129813106c9 0x2d9a04ac73b0129)) (q (w 0x27842004b678a5e 0x83c10989f88803 0x1b743108b8a8427 0x2e2e37d8f0d0dfe) (w 0x348611982130d25 0x281663589851409 0x372697c7070c99 0x274c154803504f2)))) (q (q (q (w 0x342c3bc8175103e 0x345201ac3190f46 0x72c8ac90990286 0x1d964bc87648ef3) (w 0x3f24bcc50b1c8d 0x7fc0144b3f967e 0x2cfa014c1610bb2 0xbb448d41ff9ed2)) (q (w 0x217442b886910b6 0x239435789ae90af 0x4ec0f6828d079a 0x6c4f9864d0bb2) (w 0x18da1e6c4c90b76 0x2d1418d841f013a 0x246c74890890d5e 0x194c2f382452126))) (q (q (w 0xf3446488cb1132 0xbac44c409d8b76 0xbac49788a2879b 0x6c32685d90276) (w 0x2144297809d079a 0x12c41ec852f10ae 0x39c420883a50c1a 0x34361802903fe)) (q (w 0x180c22f83c108ba 0xb241c883ff080e 0x1afc25e8e6b15ba 0x6c4fd409d8a16) (w 0x12f404e88452072 0xffc1e0800d1ce2 0xe447358add0a16 0x4bc697828e813b))))) (q (q (q (q (w 0x39c4014809d02c6 0x1b1c20883c1001a 0x101c30683ff0d86 0xe447358add0a16) (w 0xf5c02380fc813b 0x101c30184bd013a 0x2b74285839107fe 0xbe4448409d9cd6)) (q (w 0x7fe2168560825f 0x7fa164c42f0c99 0x3bec73888450036 0x27625f84bd013a) (w 0x25e21c8c481099d 0x6c42ce409d813a 0x101e02384a4879b 0x212a217c2810d91))) (q (q (w 0x1adc68d44a582ea 0x12fe37185da8963 0x2142267c73b107d 0x37bc48f45db8862) (w 0x320458e45e78e0a 0x1bec3428ac88dc7 0x2a5c27146858dfe 0x138e2b586550766)) (q (w 0x38fa087c56d021d 0x84c38e48578e72 0x186c2218f1690b7 0x151c37d86db0b3a) (w 0x217677d85a48c37 0x90434781e90695 0x1a3e2a689ea8483 0x21a63be85371a19)))) (q (q (q (w 0x27b24bcc601171d 0x140c53249af83b6 0x366c226908893d7 0x81485d4a659a12) (w 0x42948694a97989a 0x197c4ab4add8886 0x27e40198914967f 0x165411b90d28067)) (q (w 0x1ed4401846d0c66 0x5343c587950eb2 0x1b740f68a570f9e 0x16ec10d86a90db6) (w 0x3c3211bc0d105da 0x86c11b8a578d56 0x309484d423785da 0xe547414b8f869e))) (q (q (w 0x146477c4c4d801a 0x146629f82ed0f9e 0x3712587d0af161d 0x364400080130776) (w 0x103c3db87950fa2 0xeee3568e15096a 0x11061f584411b89 0x2dbc2dc8a2f1f21)) (q (w 0x2ccc3b68667174a 0x16043668cff0b1a 0x1cd40f5885c896b 0x26420f5c5010b02) (w 0x41c422455b8ab6 0x30c17f810a8fa3 0x42e8b183668187 0x157217fc105172d))))))) (q (q (q (q (q (w 0xbfe17f885d8036 0x1c2a4c8c4591fb1 0xa5a517cb0119ba 0x23c0eb4cdd82ae) (w 0x1e9a00ec411003a 0x89c19f408f99aa 0xc05a85348823 0x12ec582400384e2)) (q (w 0x23a29ac4830542 0x439a047c3170626 0x27046424d0d875a 0x32165da8e291256) (w 0x302e3858c0b0e19 0x2a7a42dc31f10b5 0x114254fc7df0912 0x1146604865d0ae6))) (q (q (w 0x3c2a225c6070895 0x27b406581150596 0x1b6448d8bc910b6 0x1a1a68ac2f904e2) (w 0x1aa48784d1b8632 0x2212697c3191522 0x14fc4214d379aa2 0x34f684c87a69a73)) (q (w 0x17ea6a3c5411109 0x4b251ac5f7146a 0x19d419d412d8786 0x271e29789c69a9b) (w 0x3802239c56f08e5 0x247400689b9078a 0x2f5404e8c3916a2 0x2da2b7c4bd09fe)))) (q (q (q (w 0x12f427f8d3116e2 0x2e1205bc8450ade 0x2dac00682fd0a4a 0x15822b7ca9512fe) (w 0x38042908c591d4a 0x3f409a803f1d46 0x10cc27f80e51bd2 0x2da2b0c97f152a)) (q (w 0x2a542b0856f073a 0x2d5418240b7908a 0x71e0e38838923b 0x160439e8aaf0e55) (w 0x2dae2a68fc2955f 0x261455783fd05b6 0x213c421801f18d6 0x4d460b85030202))) (q (q (w 0x2de05b8845108e 0x2abe281813518c9 0x211a5b8cea50521 0x2de42280b7155e) (w 0x1b3458c8cf11691 0x1b8e30b86e2955f 0x314a5a4cfa71981 0x10e675287e50872)) (q (w 0x1e9a5eacc6b0e51 0x31c3ad8c45130e 0x1946948838982f 0x47441c4c39809a) (w 0x4d42818de898a7 0x2de42280b7108e 0x16542d6809f106d 0x8b403085470b32))))) (q (q (q (q (w 0x34035883698cb 0x16642ca85ad013e 0x15ba04fcd39045a 0x319404f8cc198c2) (w 0x2dac461409f9f5a 0xff416d85471236 0x15947518cc1001a 0x20da04fcfad013e)) (q (w 0x246c5b5c8b51f66 0x1ac16d854718cb 0x3346564d2987fa 0x333c622820318c6) (w 0x14fc644829105b6 0x230c45a80b30502 0x1982656c341001a 0x9340ba87ab0ff2))) (q (q (w 0x4ec38e86830356 0xdbc14b83110e8e 0x246c58a82db06ca 0x1bcc2c783411912) (w 0x210461286d9045a 0x1f404c8cad1a72 0x27c27f8d29009a 0x1b1c148424d9072)) (q (w 0x159462c84f90cc3 0x34e448d85ad05b6 0x934030803f16d6 0x8b404f84ff01e6) (w 0x20747d98840813f 0x27e04f813101e7 0x26342ce84bd19e5 0x93423e881c849b)))) (q (q (q (w 0x3d442086cd0de6 0x936092813101de 0x3be437f801902dd 0x44c45689d505b6) (w 0x45442b787c9114e 0x2d84426806100d6 0x5be5f78547188a 0xe9407084c517b5)) (q (w 0x11ec51e800d0b2a 0x1eae16d828e8b5b 0x4ec13786ab0df6 0x81410381ab0546) (w 0x16b46474205809a 0xd0404c806100d6 0x26664486cd009a 0xd046228fb318c5))) (q (w 0x29441e647f99912 0x5bc10280990ff2 0x25fc6794099849a 0x27c37980990a5e) (w 0x296c27940999072 0x494077800d098a 0x1c4366854718ce 0x27e04c80670a0a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,30830006724629745713348627),(2,712789),(5,9372085506265330876488),(13,16980287575),(14,62871780409773532097282193),(18,116561655931021),(20,8449626707038510841989),(21,436900845800923153),(23,47832446869511),(25,34088551882759),(26,172882053839338143530159276793478911459369),(27,4612194980717128228937),(32,314474552378625695109095997484),(33,13825794191),(46,5192928284428313638700532328046624),(49,72846340893919642727358599),(54,7969916788280344584325),(60,34155475169369098644021280),(63,1207024624592855044),(65,8449581673792358359092),(66,477902587829124466117000102020),(68,563017027187785773),(70,539804728798110070748749037703),(71,1480776852314290057359377903534084),(72,1008923427472744500),(74,9408924951217691918511),(76,35727059346535979521926084211534889009),(77,77077913330981370791796788),(78,15369674953),(79,42373503561604613661501478721705902129),(80,772461571086615318675224158595885870416136884858881622020),(81,1819489987813892140),(84,7674732831760427630725),(86,62871669742819887916654734),(87,1139543209829343284),(91,106109315235892),(93,572025328839942191),(96,1139543211641413805),(97,626463554084073225990867959955),(105,6752080344761731047497),(108,132505782591689),(109,1040449725517078711),(120,9076816011044274528403),(121,109960827478113),(130,139103322169537),(131,2072663),(132,1031444175261311109),(133,77380624270623806024188077),(135,69827377766487),(136,4612194980717128228916),(137,563012082607030324),(141,869295340913229876),(142,125905424130100),(143,68726725247027),(148,68725987065873),(150,9408879932815282159817),(151,1135007165749575733),(155,1013416031312281672),(159,463926289976598566),(162,117112150016204),(168,95119098552372),(171,92919806599220),(172,4888650045273899197649841059971124),(174,103365703934004),(175,125905692565556),(177,125905155432500),(178,9445881510652964200638),(180,1026915284114505781),(190,797206957395509303),(191,9408924972660920164535),(192,314474553005990649944881946668),(199,1148522370866135172),(200,534854476883351220476549963817),(201,69520835587228885514117270),(202,69823436044559212631703684),(216,9664471073),(217,77077544414117043620905126),(218,8855337954478413062225),(227,1044931881580167208),(231,314474553079705560948094083081),(239,38388006963242141405921340),(241,103914653884478),(242,1085497268072390852),(245,9408979012007419896009),(246,563000534983155748),(247,309519165997400627436425879556),(253,53332421566496),(255,1135030266232520913),(262,30239925592079),(264,123709353992393),(265,61026586763311),(266,1842040971433844782),(267,38387453335714109019439118),(269,563017030140862524),(270,8560329707621518287023),(277,65289853135170858488602665),(280,572024230469156911),(283,4644981313565899581563070233092136),(285,76774168810667520975085650),(286,563012081197359145),(288,508967235394977837),(291,508929300297293832),(292,68727060570129),(293,119687788433222472697184272),(295,572024227247915055),(297,869299194305044625),(298,1040437629077045423),(299,9445872500154771898583),(305,132503634845841),(308,9076811516241478590662),(310,1148550411634647238),(314,549493036447866899),(317,68726725189692),(318,12282388532),(319,12550823988),(320,12013690932),(323,30226466282644251840389124),(324,837769598262722613),(325,138551150108725),(327,103366039732276),(328,12617924660),(329,11946721332),(330,103365100068916),(331,12617809972),(334,633902377621486702609304911924),(335,118759538032785),(341,74357129229051205103542439),(342,77077544396112542662516937),(343,104465886920854),(347,1148540514956067020),(348,563012082606768164),(351,680100174420918345),(352,562985691509088288),(354,9445818439364641030196),(355,110621398517234025747955790),(356,1135039063399211180),(357,571990141984759834),(359,69827377856565),(363,127008962437172),(364,12885696545),(371,64987179179122654727684228),(375,105007722962976),(382,106115557187636),(383,16980385985),(384,139100906020916),(385,106115557072948),(386,9408979020254293794868),(388,609138438975003871660595593416),(389,65289927183391671882604654),(391,1135011022429847605),(398,72846562326921515114274992),(400,9408852906269715587265),(402,1432213955031851062),(404,106115690905654),(405,4648863265240792809516),(406,95044101807844200755873942023685154646499299877568556),(414,1107991073731559476),(420,1085494519158989007),(425,8892375605649576943782),(428,309512213788597724866498904108),(429,77078245480485829779923105),(442,563005483926495240),(443,21104030004183221446174349064369717292),(445,70125667467947571359662214),(446,572025877320769606),(448,216195324652363781),(449,9445881489758484693044),(450,17531453724441157293981700),(451,170159960834390842209610598082578957656096),(456,62128917282833),(459,1031448024223228109),(464,37782363308677425270931460),(474,69827377897573),(476,1787976884513071108),(477,138851988951687378464763212895256414945320),(483,8560329705974398378119),(485,999917878962151559),(486,79171347513424),(493,13429734148748914237484),(494,56630687965263),(502,35738288988177),(503,990909030104375495),(504,5192893617573335888028775853981864),(505,869289845570257029),(506,104465886683271),(508,71939609662750368669941926),(510,103363288014900),(512,247607655226182268162763169796),(515,9076694405056833142919),(517,1040449725718405255),(518,391858250309730311),(519,224306412503116),(520,1144045709810942134),(521,1135037413527748797),(525,97926681115942210632744964),(526,51132458672198),(529,33853944663714794848952324),(530,1107989974219931700),(532,139103656788055),(533,1130522268155822230),(535,9224480046622016954420),(536,9371909829592087273534),(539,9408911456361728368806),(540,1148557006959288372),(541,9445746396616225054880),(542,77380587633869974691758132),(544,3726625152293264719880),(547,69827377619015),(549,72846562322415717403254985),(551,4685981958110337048617),(552,4686036001306335371334),(553,572019280922140745),(564,139652204838999),(568,508960090381541455),(569,572010485164662801),(572,77078356133924276428005582),(575,1031386441974095889),(577,2089303610390326816050881071562756),(578,139652339761278),(579,277331515718223329419927584784),(580,33853465129440271045066768),(581,9408924967160811806772),(583,35737685008401),(587,68726725287996),(588,72846340893926240267346056),(589,2028481149447986733830678185058374),(591,567522276753776686),(594,126447528517671),(596,9445818456959444779153),(599,8855446084306689687696),(600,1148548762098712766),(601,628947897159993720095716720790),(602,5192928284428313620683942715195444),(607,70126147029229946415054908),(611,563012082607030340),(613,9482599339721069994036),(615,141304358903872),(622,572025876515315760),(623,31133049948873632766033936),(625,508963389251969103),(626,103366375276596),(632,999917878962077846),(635,123709488275657),(647,572019281593229374),(648,1148541614467711169),(651,441403896880578610),(652,4612140935321771057205),(653,1153027620231053457),(654,990910679572848774),(655,4649079440771954163756),(657,69823915677937673894011027),(658,14832582811),(661,16845848731),(662,1753173),(664,53332421550148),(666,17115575196125202663735135928985116676),(667,37782363340203724858834988),(670,1148524020133937302),(681,9335065932723656401095),(683,38388006922706447634014270),(684,9408884439714182652111),(685,9445872508951267483836),(686,139103322153046),(687,77078356138427325427032116),(688,968391030826131508),(695,7933059324527602860084),(698,3542202753600629358668),(699,72544257071514820376068260),(700,4649007398023202455628),(710,1148557009174143191),(715,2555860939762476901350322098241609),(720,486445391383535689),(721,1157548814125170824),(724,9445746397715736666272),(726,4990005117219089044294857495486472),(730,37783101291039162913693736),(734,391843407506776071),(735,14905478154053029838880),(736,572019281995743270),(738,77380144848943670346965168),(743,9408852905719624155286),(749,1144031961485680702),(752,9408807865323961368719),(753,628947897750361596845895303334),(755,5132046388157991812474359244103732),(756,139103255052384),(760,574474001738252496559116836999),(761,42374213577181429352227435052864430230),(764,274853519207739438184538759212),(766,1026939476592099475),(779,1031430430359216180),(780,1144031961485680672),(781,563003284097826848),(788,1013428676904624261),(789,1148557008301646014),(792,2287643987311497232388),(794,77380661380305078736838828),(795,37480722248663321169739820),(797,1085493419445952713),(802,76473413590753348012212412),(805,4685981958111478079561),(811,631423777755140872551546732710),(816,14161510452),(818,118757993807888),(827,1148550411634647175),(829,76775645059170552631640265),(830,633902378470275652120437309614),(831,1144046262788145343),(832,69827377766460),(834,37783101291039164658663484),(835,4686036000755103023157),(836,562979093835259945),(839,68727664713793),(840,1148557006153785396),(843,3800452665382795665449),(850,4888645092304779248445423617441966),(857,1148524020133707828),(880,549710667369639997507639894057),(881,8449577165794013380660),(882,9408979020801700601908),(884,9445881510652964102334),(885,314474553079804654985652396087),(888,9335160511064878801074),(890,7969961830873016877108),(894,15053106167432971141196),(896,6936430685860395515956),(906,8191327264457341829172),(907,1040432130579152948),(908,633902378027315076080547979398),(909,7969952775290217078844),(918,1153061708313116862),(919,116560447070262),(935,213856219611140),(936,53332622876704),(937,216055242866692),(938,218254266122244),(939,1153027620096827559),(940,213858904293420),(941,222652312633348),(942,117661972742198),(943,224851335888900),(944,62127776063527),(945,117661972824128),(946,633899657944387578000519430327),(947,3318025),(948,252568181091784311385539313736),(949,3350797),(950,77380661434346623454306356),(951,1157565308946088000),(952,3318031),(953,123159530176599),(954,3186967),(956,110016861775403971802210345),(957,97926681115946059326627910),(958,3320765255823988736044),(959,3350807),(960,8523368657784785150148),(961,4612240023311276949550),(962,3350811),(963,37783101318063511000547374),(964,572013783632502857),(966,2400521),(967,3252517),(968,77077913330979720786182196),(970,3350821),(972,609136625549358438073316745351),(973,1144049557564473396),(974,140202699579596),(975,216057927548972),(976,508942495712141344),(977,217707194990636),(978,562985691106353184),(979,222105241501740),(980,224854020571180),(981,97867541225524),(982,70126220901799928511668391),(983,1108004270018969747),(984,6328005190341552690588798599800251839134675065161369608568836),(985,88859848194340626935234600),(986,213861052039244),(987,216060075294796),(988,4612194960923569856553),(989,3187007),(991,1153060604707446836),(993,1139543212379906212),(994,53330676531248),(996,3252549),(997,3318085),(999,563009333223759925),(1000,2072790),(1001,633902378027517761154866208951),(1002,68916741670850388552613940),(1003,963875881762865213),(1005,222657145061452),(1006,218259904036963),(1007,217709342736460),(1008,5172633493306766826251792895574064),(1009,9445881502405955821775),(1010,1148557007965921332),(1011,6571810230749138735093132105924657),(1012,3318097),(1013,4612194980716322824244),(1014,88859811125191751070040070),(1015,572017630178107414),(1016,4612194985665198825513),(1017,70126220505419381507285014),(1018,1153060607593291828),(1019,103912372674645),(1021,65289853135170859092639781),(1022,8449514115398290702388),(1026,567041827846159105529970335794),(1028,8486470664937690030214),(1029,4612194980715181809705),(1030,463924642991120452),(1032,250089278182088114108220383238),(1033,140202833862860),(1034,1085494518890438791),(1035,959377234770149510),(1036,572010483352567863),(1037,1148557009375502524),(1039,463909248687333417),(1040,28715308972093318854197292),(1043,569519521387309359252769267859),(1050,572019281391935567),(1053,77078097834468499038855368),(1065,1035942826683719814),(1066,453124442385416930754709610566),(1067,1148550411231813822),(1068,121508719485053),(1069,572024226576769071),(1070,16980386005),(1071,69826370822199),(1072,68726725288027),(1073,1148541614467752086),(1074,9445746396066402181280),(1075,56629546967087),(1076,309510702373046261654355296300),(1077,4686036006802416959543),(1078,121504423968819),(1079,34155696606866874814832713),(1080,9445602263833949544608),(1081,563012082606710829),(1082,594283158466672309414565298359),(1083,563009333156831302),(1084,4169401060405856100425),(1085,9335137994714801250492),(1086,9408852906269715570881),(1087,67625804152854),(1115,77380661434359820211380431),(1133,572025879736737840),(1143,463922444504809545),(1144,1135012672032882740),(1145,69827377741886),(1146,74357830281905344559308966),(1147,563009333223923780),(1148,140200686117036),(1149,69825297276990),(1150,9408852908468604633281),(1151,77380661434343326463181007),(1152,463909248217432086),(1153,463922444504735766),(1154,436899746289295377),(1155,1071984270166614182),(1156,572024230469492798),(1157,1153061708313116883),(1158,314474553079732591893049458734),(1159,1148524020133584948),(1160,563005484463366196),(1161,4612140932571314167849),(1162,34088551882774),(1163,454914145604149284),(1164,9408839395470833500310),(1165,69827377725500),(1166,9408979023552828678196),(1167,139100905914420),(1168,1153060609405583580),(1169,60480052568134),(1170,563003284903239712),(1171,1148557007965921468),(1172,563017027993190445),(1173,990910679572848773),(1174,7637744768020833730696),(1175,68725651185700),(1176,12953329760),(1177,1148557009375428796),(1178,118210990366880),(1179,4169428067157797052452),(1180,562985691240636452),(1181,5903390495333524054025),(1182,119303454769224),(1183,15100813376),(1184,64987179143083960426365063),(1185,9076667379610174193814),(1186,628946386187182129598182703206),(1187,1040457422434017446),(1188,69827377872990),(1189,309519165370229344977742381060),(1190,77078097834465200302645448),(1191,8523409190731657134287),(1192,8302007727800624390277),(1193,1139543212245196852),(1194,9408979015305484943553),(1195,69827377872958),(1196,345767763420896643920313983711795510304774),(1197,1031448024156020871),(1198,311994743623349224523654709292),(1199,77380144799408472895103136),(1200,9445818456958974992544),(1201,59927746158624),(1202,87970997739655),(1203,387322213545590788),(1204,106115355779241),(1205,1026877343580725289),(1206,9445818456959310438560),(1207,77075773310486788989911072),(1208,105007051874326),(1209,9445872508951536042172),(1210,77380661434346622783094836),(1211,12617670708),(1212,9408924972111030395086),(1213,968384434159108228),(1214,8560329707622524969126),(1215,14765711573),(1216,1148522370866495638),(1217,118761551593619),(1218,16577232948),(1219,68727060791341),(1220,959377234703384628),(1221,8560262140434176327816),(1223,860288146155643045),(1224,9076843046387410673871),(1225,140200551833772),(1226,831929559901807477600748306448),(1227,38083524775852071021019158),(1228,8892375584755768656008),(1229,56631627382820),(1230,302088200883787143912926838834),(1231,116010759012502),(1232,1139534415481462938),(1233,37783101318059662709833774),(1234,1148557008301629628),(1235,572019281996005438),(1236,1144019321397624999),(1237,69827377504311),(1238,981903480318476494),(1239,270246217769164845),(1240,980486292923918516938743005188),(1241,65287897465019032538488841),(1242,62129655373872),(1243,68723839205393),(1244,14429642884),(1245,10134519894),(1246,968374536339898420),(1247,9076811514592278274198),(1248,12282159236),(1249,1085478024068276390),(1250,120960776315027),(1251,121504424476725),(1252,68727664812085),(1253,1008928926910283980),(1254,9076816019291618295955),(1255,633901470742785173434417152207),(1256,77077913376038260135559344),(1257,571992890495352870),(1258,125906698944564),(1259,33854018585810625662386222),(1260,633902378470176563582182523068),(1261,563003285440143392),(1262,38387195238940657437827113),(1263,9445881522749001547998),(1264,1751935993403334700),(1265,255033179546553311831286497284),(1266,76171182117838041390874820),(1267,9445881522745175892020),(1268,117112082825309),(1269,1013431976379170999),(1270,32989040255012),(1271,178676679950412),(1272,1139531116745236690),(1273,572010484829143110),(1274,69219305198682468769243342),(1275,9335097462319832735908),(1276,34088551882790),(1277,138553499295951),(1278,486444291267928132),(1279,77077544414123640489361580),(1280,454892702644117542),(1281,1144019321397625006),(1282,42540468473835795647178313205028094004),(1283,69827377856604),(1284,571992890495377446),(1285,968374536339767428),(1286,8412616123095850721344),(1287,8855464076159572877366),(1288,508960090381426720),(1289,70125851971419304699134088),(1290,9445818464106941382829),(1291,5192920853160968408155732638793927),(1292,140204578291884),(1293,562985691106377760),(1294,4612194960922965811241),(1295,633893310382759229058416877628),(1296,7674714826158011154568),(1297,802222928558244474498941788230),(1298,454914145604223049),(1299,77077323008157111104757920),(1300,42540468488705584999568901700238418012),(1301,633901471333153050184327233708),(1302,138001393885276),(1303,633901773896662833773992517764),(1304,42540468476325580070045336941196869800),(1305,4612122915423690072104),(1306,5172623585556725316543522345894022),(1307,4612235519709502054408),(1308,1085493419378811013),(1309,1148518521837371444),(1310,508960089106333704),(1311,79171347529820),(1312,508960089106333764),(1313,495452588020785190),(1314,9076694401208206639236),(1315,8412363884684957745217),(1316,68725651431484),(1317,563000536661000252),(1318,454910296977907782),(1319,563012080190693408),(1320,900799097895395409),(1321,1139543212245393585),(1322,69825297104947),(1323,563017579560869933),(1324,70126220757660545743331415),(1325,122602056810528),(1326,103910358917182),(1327,1108007568553976006),(1328,138003206545604),(1329,30240126844950),(1330,21103766332862303684425424588553699372),(1331,7969952822018387345440),(1332,76473450461726246140805320),(1333,8560320698775009263749),(1334,563017031214735452),(1335,999917328870744247),(1336,77077913371533560258347208),(1337,122060220833975),(1338,563017031214342189),(1339,123708548391072),(1340,1035927981732978822),(1341,1134986275296976928),(1342,8892402627247341117606),(1343,125352715100269),(1344,131947905556553),(1345,125906027847732),(1346,1040453574143418566),(1347,9445746397715198877729),(1348,120960776314949),(1349,9408965510005369061569),(1350,118761685950660),(1351,4686036006805437079607),(1352,572024230267854903),(1353,9445818464106941358256),(1354,14430150852),(1355,572017632728195119),(1356,495452589698629654),(1357,9445602264931716177972),(1358,124807187562548),(1359,18611220419660878860834362446597111824),(1360,106115691372716),(1361,307043285955912527111399260236),(1362,563012082741321796),(1363,508960090381426753),(1364,463924641380319239),(1365,7969961827575354916999),(1366,972895730301067411),(1367,633902377326455908614127730860),(1368,9408965501208202059959),(1369,60480052568102),(1370,76473450461726245939486926),(1371,4648867771589668995111),(1372,633902378359595188228338614447),(1373,436896997912944672),(1374,1040449723704950919),(1375,38387490413869084560539692),(1376,118210990178439),(1377,15033565217),(1378,959349742952816692),(1379,563003286044237856),(1380,67627347927110),(1381,9408979014206107541697),(1382,77380661380305078804144288),(1383,77078356178959722744570049),(1384,69827377668149),(1385,122610378350624),(1386,609136323133165828765366542398),(1387,563012082606833700),(1388,70126220901794977823129734),(1389,508946894630821896),(1390,508967237408383021),(1391,139653010940109),(1392,1153060607593250868),(1393,490921499461754888),(1394,563017029201076269),(1395,123709353992325),(1396,463926292795432998),(1397,77078097798420454123036742),(1398,4685981958111276490793),(1399,121504558719036),(1400,609133602644441497256705409062),(1401,14905478154053365456928),(1402,1148524020133937318),(1403,9408979020804720935127),(1404,1148557009375387855),(1405,15235055668),(1406,463922444504735782),(1407,1315106070263595045),(1408,9445872513900143747260),(1409,8855473099851636269140),(1410,463918595878494230),(1411,100616656429108),(1412,4686022487208381456452),(1413,75566055071195379099189394),(1414,963868736682508340),(1415,436899746692014148),(1416,532369227666643998339620061236),(1417,77380661420849018577494191),(1418,572010485164662857),(1419,9408852906269715513494),(1420,9408924967162288283820),(1421,1040450275608510599),(1422,968378385771446324),(1423,118209782268051),(1424,8523395679932775022742),(1425,33853944789815585354924076),(1426,38085295888482371839295534),(1427,495452589698654246),(1428,139101174423604),(1429,138551351550127),(1430,1139516820879081524),(1431,9445881521099733713007),(1432,1108016912255041711),(1433,9408979020803646873652),(1434,1107986125392363572),(1435,954868682508107837),(1436,1013431426824708302),(1437,1148557009375043636),(1438,140202833797267),(1439,572025879065509935),(1440,100615380787239),(1441,91816133959750),(1442,572019282331623472),(1443,72846082639509208333557920),(1444,20771662165439751099645084773223088172),(1445,69827377668161),(1446,69827377725505),(1447,9408924972110560370878),(1448,7969952817075350298676),(1449,56631627399206),(1450,9408979023553701093428),(1451,9408947495607329104049),(1452,7859218307238809895077),(1453,8117526774614171107380),(1454,8855391997672062066729),(1455,72846304040972138493558920),(1457,10256777048639016419346),(1458,1148557009375371469),(1459,9445746394409080692769),(1460,125906699231284),(1461,9371846788543220260961),(1462,35737685065760),(1463,9445881522749001416924),(1464,139101174382644),(1465,72846304040972138493051015),(1466,1135007166018068534),(1467,77380661402831873436532908),(1468,1135033556780195901),(1469,1135017062092513341),(1470,77078356160951921304854741),(1471,309519165997544756919897989124),(1472,1130533264211607716),(1473,4685981958109330333737),(1474,118207835955252),(1475,71335183677961896652873934),(1476,15032918049),(1477,20771479574223626224264158461368246276),(1478,64383048409793353588121652),(1479,122106193546840333605068832),(1480,631424986976031819071848169606),(1481,4612172462717045055541),(1482,77380587588826834210062549),(1483,1753300),(1484,68723839148049),(1485,1148518522240204950),(1486,4612194980715517452305),(1487,117111478468741),(1488,250093509938992619872183500836),(1489,309514329667076999896604573728),(1490,633902378470275642222282490038),(1491,14647106647829904506884),(1492,4685968447310448222249),(1493,9335137994716479037604),(1494,1085491219885859022),(1495,132506252427473),(1496,100615448576132),(1497,1148550411634614491),(1498,12282265652),(1499,9408924968811891458255),(1500,990910679572594820),(1501,77380587552798586611278025),(1502,454896551270432809),(1503,1085494518890586238),(1504,77078282337941882249027756),(1505,72846562295392469364818062),(1506,4612140932572992053300),(1507,4612194980714644938793),(1508,572025875844210733),(1509,7047444454062500708488),(1510,7969952816525661593652),(1511,68725852823612),(1512,508960089106317320),(1513,508960089911697440),(1514,77380661402830222021394484),(1515,139103522553943),(1516,1026921331629785140),(1518,436895898267099168),(1519,247725470450524196),(1520,106115355779217),(1521,79171347529808),(1522,4685981958111746252841),(1523,69825498669118),(1524,1035927981531652233),(1525,572025878663061551),(1526,55531914272813),(1527,1148550409083945012),(1528,495452590638030889),(1529,508942496047636512),(1530,125906363392052),(1531,25994192765705135744663556),(1532,118207634620548),(1533,9408852906269715611783),(1534,47832917008403),(1535,139103657705574),(1536,436889300593090577),(1537,69825498669088),(1538,4612140935321771122740),(1539,8523849761),(1540,69827377635407),(1541,77380587633869427754631340),(1542,77380661308242536896782496),(1543,463909248217456662),(1544,1040453574143320214),(1545,1148541612991152180),(1546,13221855373),(1547,37783101241495718117556228),(1548,35737148137504),(1549,16980074548),(1550,463924642386993193),(1551,1135037413527888044),(1552,9445881522749269713084),(1553,1148536116775346377),(1555,1148557008569901247),(1556,21103786592985056144139077716493352964),(1557,9408979023552426025150),(1558,15089675365617135403014),(1559,53332018855968),(1560,8560320698774203703348),(1561,247727119650816006),(1562,1134960438116220960),(1563,572025879736918076),(1564,617067372897296420),(1565,175375997321260),(1566,4648867771589467684908),(1567,4648867771589669011500),(1568,77077913376038258994585776),(1569,68725651234869),(1570,8389361723),(1571,247606143699950350403966746630),(1572,9408965508355497582782),(1573,508963389318750249),(1574,69218973103236599478632582),(1575,8560329699926614810769),(1576,72846304000439192561197189),(1577,125905154768936),(1578,8892375604550803234868),(1579,454917444138770437),(1580,16577429556),(1581,70125999554385140944257157),(1582,15101288661),(1583,9408852908469007352001),(1584,972894626695389236),(1585,33852284393686771224117264),(1586,76774168891745508742889532),(1587,14430052512),(1588,1040453574143418569),(1589,16845668404),(1590,981902929958609095),(1591,563005484463398985),(1592,9076798001594171465878),(1593,562985690569449504),(1594,77077913344508114606137545),(1595,1040453574210543748),(1596,9408979020803647135934),(1597,887277853652852772),(1598,14161313844),(1599,4685936903971114770473),(1600,118209782145156),(1601,9445872508949119631412),(1602,68010194893609953666719796),(1603,1085494519158644788),(1604,68725651152941),(1605,68726255427661),(1606,68725651284027),(1608,38388006891177951707627582),(1609,56631425687559),(1610,56631627227183),(1611,14942425702990713929806),(1612,59380540940324),(1613,436900846203641888),(1614,1010196855121254340687550840876),(1615,572025877454987272),(1616,8302025743848871305349),(1617,105007051849766),(1618,77078097870489597529219142),(1619,1148541614736023735),(1620,59380540940356),(1621,21103969142100037119945102567420575788),(1623,15053007084392475664460),(1624,55531578957860),(1625,9408852907919050186945),(1626,463909248888594464),(1627,68726725124156),(1628,563017030140936269),(1629,1157494381789184064),(1630,418874352394715142),(1631,572025879736991852),(1632,65289927318514503238336564),(1633,1071983720276877513),(1634,9408924972110828986569),(1635,74357129228998971589320742),(1636,103908211408928),(1637,77380144857966263838302384),(1638,70126220946838673564442760),(1639,106115557081140),(1640,68726255132717),(1641,572025876515348512),(1642,8214556646256115929675977248096260),(1643,108312969494662),(1644,4612140928723895951396),(1645,14295203927),(1646,103365435498548),(1647,314466089750377500406322790441),(1648,631425591586592153365460287678),(1649,1026890542418370613),(1650,314474552969038610054706028588),(1651,91812442480648),(1652,21104029989330963990360669931654561847),(1653,132504104681649),(1654,9445881521099398504638),(1655,972895727079120967),(1656,9445881510652762874046),(1657,138552692973661),(1658,972895723387936791),(1659,1148550409083822132),(1660,1153061708313092311),(1661,1135030266232520901),(1662,9298167939327409692882),(1663,9408979023553701355727),(1664,8191327264456939331636),(1665,123709554827397),(1666,77380661402831324217827543),(1667,255045269948591727323793113092),(1668,33853944789827131569438764),(1669,33854018585804027250196524),(1670,633902377325933420680554405929),(1671,77078097884011393944461478),(1672,1819489987478298665),(1673,571992889958408224),(1674,38388006909190698869104658),(1675,1148524020133560372),(1676,77077913371529712034717846),(1677,4686036000755102965813),(1678,7969961829224622252167),(1679,139104327958615),(1680,4169324478868675223593),(1681,50583642480708),(1682,1139540462862303419),(1683,9408947495606255362220),(1685,463926292258414633),(1686,67103352950408152362049574),(1687,4685968437415044980791),(1688,8412688192243150422148),(1689,463926290647785513),(1690,9445872508951535780027),(1691,9298113876332685008950),(1693,1148538315999994006),(1694,14905532220887924064300),(1695,68727664812097),(1696,1824027674583752780),(1697,563012082606932016),(1698,436901396831920160),(1699,954863183070994486),(1700,118210990252179),(1701,7822068058931142991945),(1702,77077839584536922911359158),(1708,118211795820677),(1713,574473094970082794893887996036),(1714,609136625549358428175966994566),(1718,463901001410486308),(1721,126452360945775),(1723,8523395679932774531204),(1724,77078319244940828349309135),(1726,436892599463739424),(1730,463906499438460975),(1734,8781695141205171814550),(1735,1148538315999994054),(1737,563017030878896181),(1738,1076486768202145926),(1739,1013431426489106636),(1740,123709890928846),(1741,33853944789819433645621292),(1743,53332622876737),(1751,118760745992325),(1757,9445872513900143747292),(1761,1148550411634352305),(1763,1108004267871322247),(1767,9408979023553499766974),(1768,508960090515644448),(1770,972895729294057607),(1771,4612194980717127925777),(1774,4990042280206309504225034221305990),(1776,9445881489759759859872),(1778,122606351818844),(1779,463918595744276548),(1780,14496825479),(1788,55313042283370591749333065),(1790,508960090515800137),(1791,1085497268072390820),(1792,9076770979996407218326),(1797,999917878961823879),(1798,37480832969667857997201445),(1800,1031445275377049801),(1807,563000535318634528),(1808,1148550411634647206),(1811,9445881516150320775343),(1813,77380144799411771899830473),(1814,53330676514864),(1819,9445881521099398504670),(1821,1085491219885859020),(1824,75321446023236),(1826,118210990252182),(1829,9335178527112722751676),(1831,9076770979996205965462),(1832,118761551708365),(1833,9408879927867479834831),(1835,4686035998007800373303),(1837,9076798002144061571207),(1838,9335137996365948010660),(1839,9076770979996205637767),(1840,138546988695614),(1841,1139528917520589001),(1843,1130525566757953671),(1846,572025879736934462),(1852,1013428677844263047),(1854,571992890830938160),(1855,1153061706366836926),(1859,9445746397715736690881),(1861,508967235931873297),(1862,1135039063399170237),(1863,9076798003793396162695),(1864,508967236401635369),(1866,127008023060627),(1868,1049465172316979241),(1869,70126220906302428560302216),(1870,53330676531260),(1872,4990042282019735149658621567631494),(1874,139101174472756),(1879,72846340934460285912645768),(1880,35738289086496),(1885,1148557009375502556),(1887,91816133935174),(1888,1148524020133838998),(1892,118760477474949),(1895,97311141642300),(1898,328789163828887559),(1899,30829748465705265861550086),(1902,562985691710398496),(1904,255035295166724126634533765124),(1905,1144046262788145329),(1906,1040455223679312073),(1908,1040435979809603750),(1910,589329584920792348176835461254),(1912,1148538315932745878),(1914,79171347292193),(1915,391853304319385607),(1916,563003285440069692),(1917,123709689569481),(1919,9445872513898734149806),(1920,69827377766453),(1921,563017029805056045),(1924,1013431976379072695),(1926,563000534513369133),(1931,68725987065921),(1932,1148541614467629239),(1933,68723839320096),(1934,563012082607030308),(1935,117112082866309),(1936,631424986976139899957829845014),(1938,139103322169557),(1941,125908511531209),(1942,1148557009375518910),(1944,9335178463332792803345),(1946,4686022496006085025847),(1948,1153061705090981983),(1949,631423777755100336306609701014),(1950,1153045212618539184),(1951,1148550411231879313),(1952,572025879535558743),(1953,9076798001593970114583),(1955,9335137996365679403184),(1956,999917328266281095),(1957,495452588557656105),(1958,92919471194247),(1963,9408979023553701093565),(1964,118211795378312),(1965,572010485164728352),(1970,118758598508677),(1971,954875284611965093),(1973,67103352950408151892246566),(1974,77681453772975111538917512),(1975,139102919524565),(1977,563012080190726176),(1979,9408979023553500029150),(1980,463901001746030614),(1984,33539064520742),(1985,56628540219439),(1987,495452590436966473),(1988,123151678365775),(1990,66498778815166203975770182),(1991,9408979012556504359090),(1993,139103322218702),(1997,4649011904371877331020),(1998,121502545084448),(1999,508962288800735305),(2001,3689691127350883926025),(2002,47832447107091),(2003,563017029335531597),(2006,118761685516435),(2007,123709555220616),(2008,123709353894024),(2009,68725986893841),(2010,8818336396986193051784),(2015,139652338819167),(2017,139646366089276),(2018,38386900045993434027507756),(2019,123709689569425),(2023,1008928926910300366),(2024,1080990362929848399),(2025,1144037465621504206),(2026,5152341173534926836468239774138518),(2031,2656412220204165152772),(2033,508967237542551600),(2036,436896997912944708),(2039,495452587550908438),(2040,999917878961954963),(2041,77380587570810235804811452),(2050,454899300049502253),(2051,1783478785128718412),(2054,508967235126427693),(2059,120960574890117),(2061,963883583378350217),(2066,9076870068535266394247),(2068,3800484190580187258921),(2069,1108003718115508390),(2070,463904850171043881),(2071,463901001410486280),(2079,1842034374364053553),(2085,572008833883758630),(2086,70126220505421030774784055),(2087,4685936913316963606569),(2088,124807321936022),(2089,1315079681447624741),(2091,1842007985816510510),(2093,3173087706696638316548),(2095,68726725238869),(2097,118210252169382),(2098,1004372540053184550),(2100,1035941177416278183),(2102,69827377856572),(2103,4686036006804967137335),(2105,972865490509766791),(2106,6241656894),(2110,34088820334630),(2111,572024229798355023),(2112,563005484866117705),(2113,37936372719621),(2114,1819489987276906528),(2116,69826370871355),(2118,4686036006805369921598),(2119,283753167957860360),(2121,508942496182009897),(2122,860249655597301801),(2124,68726724976693),(2125,222105711386670),(2128,9408979023553701355741),(2129,508942496182009901),(2132,30829748429675369062522886),(2135,52232104517700),(2136,1819524072808636460),(2137,572019281995808830),(2143,116011228913830),(2144,53332488618049),(2146,56630687752199),(2147,56631426015279),(2148,2398355985748178935849),(2149,7969898772232433369169),(2150,436884902143926289),(2151,68726725025851),(2158,4362584112),(2160,14499388562457818710020),(2163,77380661294669605875671081),(2164,139103053717710),(2166,572025877991931983),(2169,68725584339004),(2170,563017030409134125),(2171,1736791),(2176,1764713253186938012756388855562244),(2178,69822218338743175975985174),(2180,1031444175731146949),(2183,123160269340877),(2185,69825095983126),(2196,6752183940748373975134),(2199,66498890031566697129222185),(2200,3221561349),(2201,1040437629076996246),(2204,15100813328),(2205,62129655373895),(2207,454896551404675113),(2208,69825297080375),(2212,9335137994714801275044),(2217,13429788191944442880044),(2219,8486403073003550941265),(2220,68723436593188),(2221,109960827248721),(2223,29688357502980),(2227,563000536124137532),(2230,864791188107345973),(2232,8412363878087015538769),(2233,105565935550637),(2234,1067474072463122637),(2237,62126769553449),(2244,495452590168531017),(2246,633902376145341804362129260566),(2251,508966136890007593),(2253,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276c2cc8c4519d1 0x3a5423981251096 0x210c006853f1f5a 0x27c282881d10a2) (w 0x141403380771982 0x2dc422809900e2 0x3474a884a80ef 0xa4a04cc07100ce)) (q (w 0x3be09d809f8502 0x110c20f88691085 0x16642ce86dd03ce 0x151c0d886fb0dfe) (w 0x8403582db152a 0x3bc006416f87fa 0x6bc0d6816d02de 0x13e2077c839009a))) (q (q (w 0x455c2b286d118fa 0x184072859d0b32 0x1842a381b1007e 0x4ec817809901de) (w 0x1dc0268839035e 0x3203bc0b7108a 0xb6c14840999d2a 0x33dc14088931236)) (q (w 0x15bc03e800d1a6e 0x3ecc41140ef8de6 0x16b2102c06b02df 0xb6c48d88930d9a) (w 0x223c01b888b13aa 0x15bc0778d37110a 0x1343798883040a 0x2a84181829081df)))) (q (q (q (w 0x3bc13e80e7163a 0x26f40b7888281df 0x3bc0728061007a 0x2c7419882e6807b) (w 0x19c41e80e7137a 0x211403b803d00e2 0x39c07e403d816e 0x57203bc8450a0a)) (q (w 0x335c1ff40ef8606 0x39407085050e2a 0x24041d2859d08d6 0x49406a884b02ea) (w 0x14142a388391b5e 0x2d746eb88ba82bb 0x45c42ce416f9052 0x20e4426816f0222))) (q (q (w 0x5be48d88e08223 0xf403b815d1079 0x49452d80b7108a 0x2dc2828daf0a8e) (w 0x57642289b9108a 0x1b446b28ad915f5 0x181c08842058786 0x151c0928131040a)) (q (w 0x346ac80831b5e 0x141407080e502ba 0x211405b803d00ee 0xf4422850501fa) (w 0x14845578c6480ef 0xc0c1aa8cfd0262 0x151c265810105b6 0x12f42b086f50ade))))) (q (q (q (q (w 0x163c4bf8a9509fe 0x352c2ce40838de6 0x210a088c1250262 0x187c2bb40838106) (w 0xb6c52586ff06e2 0x2fbc4248163052e 0x2daa0aecc050a7e 0xa9448d83111536)) (q (w 0x2a0c14b826f05b6 0x301429f884902c6 0x8162c786f30e8e 0x246c0b581751289) (w 0xa5c13782db054e 0x81442481631506 0x20e4602800d02ba 0x39427688410a7e))) (q (q (w 0x3dc08080d501c2 0x29440da415d8106 0x57c0fc8a30836b 0xc0c13082971452) (w 0x456c2ce42058e76 0x14fc0ae81250262 0x3014424415d8106 0x2c7430b824d9082)) (q (w 0x20c0ae883d01ce 0x2dc422803d00ee 0xde42a08700807b 0x213c75288491082) (w 0x165203bc0b7007a 0xfc27c85650a82 0x58c00680e501ee 0xa5c62c86c70502)))) (q (q (q (w 0x20e0da8ea516e2 0x6d40418125185d 0x2dc01e884f00ee 0x10441f84083908a) (w 0xd9c5948a69085a 0x18e469a8ae11fe6 0x1dc0418741015e 0x213c75280b70b1e)) (q (w 0x320a03bc4c9007a 0xa045b840838e82 0xb9e13e829082bb 0x18419f808b0109) (w 0x75a042c131000e 0x3bc14b80231796 0xb9c042800d07fa 0x3a9460d8be106ca))) (q (q (w 0x213c03b813102ba 0x158437a4023807a 0x3a94421807789fe 0x21601e884f108a) (w 0x187c4248c991095 0xa4409d86c10e16 0x1d5c1138a7d052e 0x21ec1b38c1b067e)) (q (w 0x3a945948741015e 0x1674240881c8117 0x4c4045884d0a82 0x2140118c67024a) (w 0x211401e884f016e 0x272c567891c8047 0x1b343f286e70872 0x213c75280770046)))))) (q (q (q (q (q (w 0x2dc2c78845007a 0xd7c7da87308047 0x23e463584eb199e 0x55c0378f6519ba) (w 0x384072800d01de 0xf5201ec3830d9a 0x1cc427c86750cf2 0x159451f40778d9a)) (q (w 0x2142958076810b 0x131417e8ccf06ae 0x1de633800d170a 0x5440db88f906c9) (w 0x1bc03a8077052e 0x151c01e80f700ca 0xf61c18691109e 0x49403bc1b50b39))) (q (q (w 0xd540a882968117 0x1ca2077c03d11f2 0x333c1b0835d1f6a 0x340ab8cdd18d6) (w 0x1ec0778e4501ca 0xf4098808b1a92 0x1b34348884f0a8e 0x22e4bd8d62807b)) (q (w 0x184c4cc87fd02ae 0x3be6a4850500f6 0x33dc58c85470109 0xf4372884f02a2) (w 0x26c1aa8296810b 0x2fbc09285990aca 0x1b9442780850a8e 0x2dc0118845007a)))) (q (q (q (w 0x238411d88c2807b 0xa5a042c91b1492 0x2664307808505b6 0x151c01e884501de) (w 0x2dc2c780230122 0x210c5e28848810b 0x21408e85471082 0x21142c7809101de)) (q (w 0x20a2042c0b70046 0x26e2ce847d122e 0x254c07788491082 0x4c4092858f0122) (w 0x47609d884f0106 0x87c360827f0879 0x14bc08e81bd051e 0x3a943a083670fea))) (q (q (w 0x2dc4228085109e 0x32042c02304ce 0x3cc427411d82ba 0x163c04880ef023a) (w 0x211403a806f00ca 0x2160428023016e 0x337400680e51e99 0x210a077c15d1d4a)) (q (w 0x3ce2c780910a82 0x47666e8bf91c89 0x1da0aec15d1d4a 0x3cc03bc1250262) (w 0xf32077c0ef02ba 0x9940da826501e6 0x1de03b836e82bb 0x57403b82db1f85))))) (q (q (q (q (w 0x213c2c7874701e6 0x44c0b7407781de 0x1ff4426811d05b6 0x213c03b8d4900f6) (w 0xf404280f301de 0x8e05b88450046 0x1cc201ec0e71669 0x4c483940779b2a)) (q (w 0xfc33084f4810b 0xa4205bc0e501fa 0x33cc08940ef8d82 0x1445c88bb117e) (w 0x47687b802281e7 0x23e40eb8b1306cd 0x443c22b84aa82bb 0x212a0b7c35b0d42))) (q (q (w 0x2fc446941b79336 0x2624102423b9112 0x6dc2ce837108d6 0x1c9408e81250276) (w 0x21243338ceb06ce 0x1cec0ae815f02a2 0xa445f780ef04fe 0xa5c62c8b55109e)) (q (w 0x31645aa884f0a8e 0x212432886670476 0x5740af81511072 0x3164077827f0e76) (w 0xa5c609829104fa 0x5bc1fb8988836f 0x4740db869d0d42 0x1cec675815d03f2)))) (q (q (q (w 0x8c26d8bef19ee 0xa5c60980ef18b2 0x135a0b7c29104fe 0x44c0dbc52f18f6) (w 0x3cc0db8f1c840b 0x4ec0af8849109a 0x2d644c441b78de6 0x91c45c80591156)) (q (w 0x8c09d819f000a 0x2445b480f28477 0x8c609816f0de6 0x22e46798a3e84cb) (w 0x27442043558de6 0x6c44248dd106af 0xd6e0028355040a 0xd6c11dc23b1059))) (q (q (w 0x23e40eb82530276 0x304c363816f036e 0xa5c148827f0046 0x159442682651072) (w 0x8c0db88f90e62 0xa5c60980ef18b2 0xd860b782910d8e 0xc161828c271b9d)) (q (w 0x5bc1828361109d 0x91c418430598b2 0xa9a1b0c04d1872 0xd8402580d5094a) (w 0x136c04e83d1107a 0x4ec00381671072 0x212429781128097 0x210c02589d516b6))))))) (q (q (q (q (q (q (w 0x213c1328005109a 0x88c11486790e6e 0x75c0ae82530cea 0x8c14b80ef18b2) (w 0x9f413f86c704de 0x12e182816f0522 0x57c48e81b7109d 0x3164011804b0227)) (q (w 0xa4436382971826 0x44c47c404b82de 0xa44363816f0096 0xa5c62c80231826) (w 0x213c08380228097 0x1b1c10288488227 0xa5c09d80f30522 0x8c089884d0de6))) (q (q (w 0x8ec2b6835a81e7 0x9fc438813110a2 0x57c14888390d8e 0x1d1c42680f316d2) (w 0x4ec01181130de6 0x472079c04b052e 0x2c3414841138a12 0x8c26d8de901f6)) (q (w 0x3cc08980f3026a 0x211c26d843081e7 0x9fc67583650622 0x213c025829110a2) (w 0x20e01180f30106 0x49426d8619108d 0x44e011804b0106 0x6c5eb809b114d)))) (q (q (q (w 0x2c0429784db0bd2 0x213c00287410e1a 0xa5c09d80ef0226 0x20c098812501e6) (w 0x3c7c42140838046 0xcfc3ab89c3145e 0x2dc41b386c704fe 0x143a080af1652)) (q (w 0x8c0418113109e 0x3cc025829701de 0x21c413f82908097 0x3cc02581350e8a) (w 0x2d4408e404b852e 0x29dc6f48629001a 0x2b2041c50d026a 0x135472891090926))) (q (q (w 0x340c62e829302ce 0x2f8454d822521ee 0x3b458680bf199e 0xbf4181802309b6) (w 0x4d407d8de90096 0x2b628490f68137 0x1f204dc0230136 0x3ec42848c611bd2)) (q (w 0x26c08e807d826a 0xed4375409b8106 0x230c45f906d1236 0x8c03e8005110a) (w 0x12c752884f05b6 0x20c04d87450e7a 0x167c00e841680fb 0x1843ea8bb9072e))))) (q (q (q (q (w 0x3ec42848c5d00d6 0xd7c03e80051086 0xbf418180230136 0x7604181350096) (w 0x136c0768bcd21ed 0x4d46f480fb0046 0x8c0568083003a 0x1860028022803b)) (q (w 0x39fc255809d06a9 0x28ac54986a30aca 0x23e467b866f1c4e 0x3a944278303199e) (w 0x33ac030801d0096 0xd5203ec04b05fa 0x12ac29383fb09a6 0x159473f8fcf0b12))) (q (q (w 0x26145ea4083a21e 0x20c350864f0b9a 0x33dc3378e27221e 0x8c26d8ccf11f2) (w 0x12c752884f0606 0x33ac03e8061003a 0xe4203ec04b05fa 0x2134423881d0a8e)) (q (w 0xdb40988ea5109e 0x12c03e830311f2 0x24ec1234083803a 0x11c43c3409b905a) (w 0x26c056c5470dfe 0x213c16d8023109a 0x333c101801d1d4a 0x281409d88390096)))) (q (q (q (w 0x25a45f0807d06ba 0x18447c808305fa 0x176a030c04b0606 0x136c54d88470622) (w 0x12c752884f0046 0x1f60988061003a 0x3d6a041c4db0c31 0x20c011409b8a8e)) (q (w 0x1844238ea5109e 0x12c00e807d1586 0x7600e884680c3 0x213c16d80ad1099) (w 0x80c011801d1d4a 0x12c030873b199e 0x184340885080c3 0x3a9442782db003a))) (q (q (w 0x30247c6401d8096 0x1dcc01140618ae6 0x4445f788c280fb 0x2b445f811b1236) (w 0x7416d8ccf0406 0x3a9442785470046 0x8c03e80050096 0x3545988f2080fb)) (q (w 0x214436b86b30d9e 0x9f448d8a490df6 0x2a8416d80838a8e 0x3a9442780230606) (w 0x2be00e804b199e 0x3e343e38f890f69 0x1f401184c90ef6 0x23643298854817f)))))) (q (q (q (q (q (w 0x27445583ad1a2e 0xb6c15c88d117ea 0x234c0118bb50276 0x9f403e8ccf04aa) (w 0x213c05788d5003a 0x2362057c04b1d4a 0x213c57a90bf171a 0x1f41818aa11d4a)) (q (w 0x3b600e827d0096 0x2f6446880271686 0x234c1d68091176a 0x12c03e8ccf04aa) (w 0x2bc341811b04fa 0x3b2077c023003a 0x7841b881a902d6 0x41b402c8d0907ce))) (q (q (w 0x14ec03080bf0912 0x236448d837d0a5e 0x3bc2dd8bf51a2e 0x20e416d88d3075a) (w 0x3a944278bb50276 0x1f466782550122 0x1a0c08d827d0096 0x20c011801d015e)) (q (w 0x3a9442782db0046 0x12c66783031542 0xe0c14e407d803a 0x2b147d840838e7a) (w 0x7406f80e3001a 0xfd428e409180fa 0x14bc4218fb10a12 0x2a8416d8bb50df6)))) (q (q (q (w 0x7401180050606 0x3a9442786d900fa 0x24407d40af8096 0x24603e81350a12) (w 0x20c04880af1185 0x4d40028ccf04aa 0x12c00e827d00fa 0x19441c401d8046)) (q (w 0x2c422d80968047 0x4c40e8825f07e6 0x274441404b80d6 0xbe424b40659116) (w 0x23ac06088ec80fb 0x3f4c6e88fb31542 0x393c2b288b5055e 0x1b545398d1d1cbe))) (q (q (w 0x214449883711b2 0x2d94448408381ca 0x220c6e88fb3111e 0x3b044bd88891046) (w 0x380472784170aca 0x1b3469d89191cbe 0x3982048c00d01ca 0xabc18883311dfe)) (q (w 0x3f4c294883d1eda 0x397c72785650b16 0x21404880831cb6 0x39407f8125026a) (w 0x20f2041cf59001a 0x20e2041c0830daa 0x39407e40858386 0x14147ac800d0123))))) (q (q (q (q (w 0x156435e8a8a812f 0x262c20b40af8b0e 0x2fe0738a3a8163 0x12f473189f118d9) (w 0x3b613082008183 0x342a077c5030641 0x295454880f3889a 0x2ec11841118d56)) (q (w 0x44e20f86368177 0x2e5a08dcef5108d 0x207208ec5090a06 0x1ae006812700d6) (w 0x3ec6f4810101be 0x4765c4811d024a 0x14bc1a1908d140d 0x49423585ab143e))) (q (q (w 0x5be09d828e82bb 0x320438b41a9834e 0x156a0dbc839160e 0x1b9c61041c38e7e) (w 0x221c00d875c83c3 0x88e5e78ac6840b 0x20e2112c7ab1df1 0x1aec15542298c26)) (q (w 0x91e3668d048477 0x2aaa129c6cb116d 0x1b344a642558a0a 0x9962c382ac84bf) (w 0x25214ec50310f9 0x2742af4095866a 0xab626288268557 0x20ea17ec7390c69)))) (q (q (q (w 0x14143c043058d9a 0xcc600e8d008643 0x2a5a025c0070095 0x74642433f8412) (w 0xd563658a348687 0x17ca1adc8f9155d 0x1ae4652435d8d96 0x656640819486bf)) (q (w 0x179a127c6d9049d 0x1cd425a43618e0e 0xe0e1d9845086cb 0x1f9a1d9c1412201) (w 0x64411543cd8c4e 0x96612c88388323 0x20e212dc25b1071 0x54c41c425d84ba))) (q (q (w 0x5460a8883882a7 0x20e2133c2671071 0x181441c43d18c1e 0xfce308883887e3) (w 0x20e21fbc6091071 0x94441c43fb8c16 0x6e60dc883884a3 0x20e203ac0751071)) (q (w 0x1bc41c407b80f6 0x1a6034883880df 0x20e20abc1571071 0x61441c41838306) (w 0x61e0c38838830b 0x20e20c6c18d1071 0x55441c418b8316 0x56e0ad883882ab)))))))) (q (q (q (q (q (q (q (w 0x20e2039c0731071 0x62441c41bb8376 0x6fe0df88388313 0x20e20dec1bd1071) (w 0x70441c41c5838a 0x6660cf81988383 0x66a0cbc19f032d 0x67c0b3419b833e)) (q (w 0x67e0cf861c82cf 0x41b21fec2770069 0x712208c2f715c6 0x62c2fd443184ce) (w 0x141403d84028873 0x225404e88968807 0x1b3c4284451913a 0x11ce0c4800c88b7))) (q (q (w 0xc3a244c3330ec9 0x87c0cb4493859a 0xde41798ef8894b 0x10e636984388957) (w 0xa3440886b10819 0x9dc1078110881b 0x2e8a088c2a50552 0x83e2ce8443179e)) (q (w 0x12d64308a070af1 0xc6454890f50221 0x41c42741118db2 0x7e00f8a0a8997) (w 0x333226bc06f1415 0x1a6416444eb8946 0x13b636a902a8593 0x17d42ff819707ed)))) (q (q (q (w 0x147671b86670d7a 0x97612e825103ad 0x1012293c53f0f9d 0x2bd2294c07b0452) (w 0x41b4467452b8316 0x31468a455b919a 0x157e427884d076a 0x1d0c00e884510a2)) (q (w 0x268a2b0c73d0e8a 0x158441e456f8a76 0x246c29d890c8ac3 0x16260378fb08aef) (w 0x322cfc0df01f5 0x14242cf8ca11bd2 0xfd400645ad826a 0x35cc42643f58202))) (q (q (w 0x1b1456a45cd92ae 0x35415782b50622 0x176e369818b220a 0x167c08080230019) (w 0x1424498859f8b12 0x93c18a85768bcf 0x179c41f82ed0d0e 0x41c4278843108e)) (q (w 0x136c38985db1f7e 0xebc76b457788a6 0x189c1bb81cf035a 0x93c50e8315048a) (w 0x1b6417686871b26 0xdde083884f107e 0x14bc2d68f01108d 0x210c17c884f1236))))) (q (q (q (q (w 0x15dc1bb8107109e 0x157c41e43778532 0x141bb8683020e 0x2d021bbc84b1082) (w 0x2a642f685cd01aa 0x41c4278841075a 0xddc32985dd0d06 0x213c547883c875f)) (q (w 0xebc1bb8653020e 0x53600b814c86ef 0x6f21d7c15b037d 0x1bc07e455f82a6) (w 0x64631081908aef 0x64a2d6c0230121 0x1b5425e8e011c9e 0x173617490a28327))) (q (q (w 0x19ec22c879906f5 0x1b4466186030b6e 0xbb4115437b8786 0x260419c819a88b3) (w 0x3474a8285163e 0x3f4038807b00ce 0x354531433981ce 0x9946c780b08bcf)) (q (w 0x17a6705819a8163 0x1dbc49388ff21d1 0xbe417588d71136 0x134a2f6c4bd05b6) (w 0x12f42f9ce5321d2 0x1b045978ab28beb 0x1b3c760853d02d6 0x39c0c946038666)))) (q (q (q (w 0x2cac0cd82b08327 0x9f41738dc711e2 0x3122302c01d0d9e 0x307432886af1946) (w 0x6f2304c1751e96 0x4e2305c13b045a 0x183e07e80fb00ea 0x184607181891d81)) (q (w 0x38020cece5f0339 0x56c53546139bba 0x23420adc3f10b6e 0x3446b815b0e36) (w 0x23542f68f590bea 0x17d606788b88bdb 0x185e2978e1111a1 0xb3a30cc39d1519))) (q (q (w 0x5ac696461d8c42 0x194c894830b0aca 0x2466ea80908617 0x396c1e590e91241) (w 0x118c6654629897a 0x18e452986290b16 0x36c0c5899e8b17 0xa0c12e40db81ce)) (q (w 0x42ca314c4ed038a 0xdea31ac9a719de 0xe7454a437b9d2a 0x5d483286e08c9f) (w 0x19ee22e90688cc3 0x25ea340c157052d 0x12f43094691898a 0x1a6601f8e008c27)))))) (q (q (q (q (q (w 0x1a6234ec0211519 0x62c26b403b8076 0xa0462982928d33 0x87c0cd45fd8bfa) (w 0xa140748b1f0566 0x71c53c808481d3 0xad44c781c48337 0x60c0eb46b3855e)) (q (w 0x2e6c4c98283055e 0x1ae66298bb48307 0x1b9618c886b03bd 0x1bae0c583f70389) (w 0x14f2025c0810095 0x1bc2af4081850a 0xa144ff800d04b2 0x18440c586c50d8e))) (q (q (w 0x426461e453d8a56 0x103a2afc62110e6 0x268c3139159185a 0x3bdc3e483888e03) (w 0x189c38087df0002 0xfec5c840018c42 0x1b0436281b30bee 0x62c0e881d50cea)) (q (w 0x1b2c29e852b0c22 0x37c04041b38666 0x6ec04f800c8103 0x14d20ddc02300de) (w 0x28c83e41d58536 0x25f214dc2391a22 0x293a295c18b07e2 0x1acc0424535823a)))) (q (q (q (w 0xc6e18d8b3e8a7b 0x248c4a490c71041 0x1b642d98abf0e3a 0x18bc0a485c68e03) (w 0x171622a85c48b8f 0x28040d5804f18c5 0xb8c61980c5070a 0x44fc0a18bdf05ea)) (q (w 0x3d5a171c2710196 0x1c6415842f58d9a 0xac6199827d121e 0x1c2448f842d1571) (w 0x786373863f03c2 0x33e2216c81b0b71 0x78448f84170cde 0x225a31fcaf90d9a))) (q (q (w 0x3aec2aa8709819e 0x1c2e40d863f05ea 0x1c2c20b8b650e11 0x206c31f82f515f2) (w 0xf540708ef085eb 0x99c0a981c08c7f 0x1c2603982291632 0x16844cd880d1c19)) (q (w 0xf5477845a18b66 0x16142618a6f01ce 0x225c06781e08e17 0x23e2386c6cd16ca) (w 0x7d40b4471782a2 0x1c6667c841682d3 0x1c7633687e30d45 0x1c5e1b38717052d))))) (q (q (q (q (w 0x2c2a04ac28b0129 0x130c2c286ed0c7e 0xc1c085463f882a 0x2ab433d8ff08217) (w 0x1bc07a84d7001a 0x3c7c04b40f58046 0x15da04bc4bd00f6 0x6f4006816b0bce)) (q (w 0x23d2183c4ff1eb2 0x255226bc3f7030e 0xb34605457784a6 0x290a166c33b22e6) (w 0x3d24626433b82ea 0x3d1c7b345e7898a 0x1af412e85d31cba 0x18e44b98dbb05a6))) (q (q (w 0x90c81742d387a2 0x88404945d380b2 0x140c25483cb07f2 0x24e2bf83c91786) (w 0x2dba110c2ff112d 0x160436682531f26 0x3c642f382cc84a7 0x1f8c11386e701de)) (q (w 0x16347c9846711fe 0x7ac2a985010b02 0x3a6412e41eb8c56 0x562113c69b0d42) (w 0x273a1fcc63905ae 0x2fec75044678922 0x322a9c6cd0b02 0x66a2f3ca3912b6)))) (q (q (q (w 0x335c1c785630e16 0x1ec1e2897b1d5e 0x128c28082290a52 0x28545e0438f967a) (w 0xd9a2b1c66713a2 0x19d40eb8ccf04b2 0xd9e395872d0dde 0x105c256804b06b5)) (q (w 0x140c288829d18ee 0x2e02025c58101de 0x58632481610736 0x9a4396845f0aa5) (w 0xd6e2c084bd09f6 0x289c1fa8ae7082d 0xccc28481350102 0x4d41b7439b994e))) (q (q (w 0x134c7288d9686df 0x3bc182841687eb 0x242c2e740ef853a 0xaa41d2865101aa) (w 0x16040ba90e70676 0x257c6598416895b 0x16aa288c509026a 0x38ea2bec5510afa)) (q (w 0xfdc1338c411526 0x173a2d5c6671766 0x1b2c28e85ff008a 0x38dc35e86671216) (w 0x190c350451d8b02 0xf2420b849d0c93 0x1424743451d8a3a 0x3ac20385ce8ceb))))))) (q (q (q (q (q (q (w 0x1a9474c8161001a 0x1afc36082fd0c86 0x16045588e27055a 0x215c20b849d0d9e) (w 0x167a075cca70666 0x3ba20b0c509026a 0x3ec4141804d19ce 0x4d41b6822d19d6)) (q (w 0x6fc4d48f3c8507 0xfdc133836f02c2 0x55431e8dfe855b 0x223c6a38aa685fb) (w 0xdb644488811106 0x13b4391816b15e1 0x1b1436185b120a2 0x3e3a203c0e70d9a))) (q (q (w 0x322cfc285098a 0x71a2e7c02300de 0x3da0fcc1f303f2 0x3de073859f0b9e) (w 0x7dc4968043014d 0x1d412d81c7038a 0x1d3420380f68087 0x2aa053c84b107a)) (q (w 0x161c2f0823b10a6 0x18fc18881091302 0xb6c382800d069a 0x96c0de82010312) (w 0x3d409281d30272 0x60c0aa874d0c8e 0x2842055c02501ce 0x225c44a88a10a82)))) (q (q (q (w 0x17642fa81250156 0x185432381550b3e 0x101c07381830e9a 0x1acc0a984728157) (w 0x1c3c0da8f9c81ef 0x3dc0e381f104b6 0x7e436686e70b3e 0x1d3420380e70306)) (q (w 0x3d409280ab0bea 0x29e41e80a71096 0x2e5a055c2850b9d 0x54427240a7814e) (w 0x39c59a8a3b123e 0x37c19e40f58d9a 0x426367833c81ef 0x340a8c1570525))) (q (q (w 0x1b3c07b810901c6 0x29c0aac36d04fa 0x20fc0958eb0814f 0x60c0e8867d0622) (w 0x29c366883d01ce 0x222a053cb97108e 0x223c69b8037046e 0x220444188851122)) (q (w 0x213423d8c348313 0x14fc11b41f79082 0x10c420884f0c2a 0x60c0fb81250236) (w 0x62441f884301ce 0x231a021c847014e 0x14fc28c88a9046e 0x1d8c4278843000a))))) (q (q (q (q (w 0x5540538043108e 0x29e07381088087 0x3322084d03f081d 0x187c31b86450626) (w 0x113456e83790d1a 0x144c29785791afa 0x2f746e887a10b3a 0x46e095847b000a)) (q (w 0x213442781558e26 0x7de63587268313 0x624426853f154d 0x20fc02188431082) (w 0x36542774043908e 0x1cac39686bf1cce 0xc0421641898d9a 0x130c3b68ba50d92))) (q (q (w 0x1ccc0f084170b0a 0x1b343738af901ea 0x8de29885a08403 0x8ee2cc82f3041d) (w 0x17212dc84f0a7e 0x8da02ec73307a2 0x22a44638bdd06f2 0x17406782011192)) (q (w 0x96c00286830de6 0x105a021c12b0086 0x145428b405d83c2 0x1df418990748403) (w 0x80613890050402 0x211c41f80431085 0x8de09282ee8087 0x18ac2c686790599)))) (q (q (q (w 0x96e39a86e708f2 0xc8a142c7d1109d 0x314c38a42cd9876 0x11e42c6825b08be) (w 0x1604281884f014e 0x96e0678043050a 0x40407d806f1375 0x140c00282492272)) (q (w 0x96e021825b109a 0x1a9c6c28aa9182d 0x14b2177c0cd0d56 0x96e421883f04b6) (w 0x1c42191d0a116dd 0x1ce457c86411f26 0x75c16a89a086db 0x70c1b6866f082e))) (q (q (w 0x213c315858d15f2 0x3e4c16942d585b6 0x213c39c836515f2 0xd96067825b0086) (w 0x105c2d481251e35 0xc140c484670622 0x160412d87390a06 0x14b41b286f30086)) (q (w 0x1ce419140439086 0x20fa12dc6cd0b02 0x9646f040438086 0xc8e067801c860b) (w 0xbd442440438086 0x18ac42742f5909e 0xdb617f884e86cb 0x210a181c3030e2d)))))) (q (q (q (q (q (w 0x194462440438086 0x640088bd0880f 0x119e35f84ee885b 0x278a239c7af0019) (w 0x1cd40f544c381aa 0x139657c8f9283d7 0x140425189cf071d 0x160439c8e2b09ca)) (q (w 0x13960678842871f 0x213c27280f51079 0x1bfc00c8b7e8a27 0x110c5ba8ef921e6) (w 0x222469b85990b3a 0x319c19c81250de6 0x10c28983d90a0a 0x14563b686f08a27))) (q (q (w 0x7842dc84170b0a 0x1b3457c87330556 0x66c0ab800c8557 0x3f428bc0e501c2) (w 0xce22c6c07b0a0a 0x2134114858d0a0a 0x20fc28984e50086 0x3540bd80388673)) (q (w 0x3f43ad805f074a 0xdc406380cd07fe 0x1dc42358531010e 0x167422185790ece) (w 0xf642a08d9f0b7e 0x1e84282807b000a 0x3cc4633812517a6 0x212c3738713108e)))) (q (q (q (w 0xe619c8043109e 0x14fc63381250475 0x14fc646838680bf 0xe402f8846810f) (w 0xaac42640398086 0x1a4448c405f909e 0x141428b868109e2 0x159410782db00f6)) (q (w 0x2134114853f0b32 0x145c07f417b8532 0x5ec092807b0a0a 0x17c14c884d0452) (w 0x13940218039108e 0xe6296883f0672 0x9ea02fc1eb0085 0x92489c417b96ea))) (q (q (w 0x1a3a107cc6703d7 0x213a11dc54d05de 0x1604198420f841e 0x17c10780428493) (w 0x1a5202fc0390d06 0x83e82f89b506b2 0xaae30f8a9d0ba9 0x213202fc05f107d)) (q (w 0xe402f8043071e 0x10e3eb827a8073 0x12fa01cc0390a59 0xbcc02fca4b06e2) (w 0x94612881c684f7 0x210a177c54d00bd 0x4ac0fd40398072 0x214024819a83f7))))) (q (q (q (q (w 0xaae16d82aa8093 0xe642183230071 0x3eba191c62100f9 0x15e2198c07b0a1a) (w 0x37441bc90af0a62 0xce65e988411092 0x62c07386990a79 0xd661f885b7078e)) (q (w 0x311a129c73504a5 0x2621c3c4010066 0xf0c1fd8403072a 0x2c21c7c947031a) (w 0xf0c1fd807b0a0a 0x13142f8800c8163 0xf0c0968b1718b6 0x1c62096c5011dca))) (q (q (w 0x228c65d8af90e1a 0x100633386830e26 0x3663d68d8f01b1 0x199c53e83f70a0a) (w 0x12fe66286c30786 0xcdc2e7825d0dd5 0x241c6c68ee901be 0xcde33383f70316)) (q (w 0x1af42b185591759 0x2ecc39c85811c6e 0x33e40578416898b 0x12a057c6670e76) (w 0x12e39e85ab0162 0xa5a096c3fb0259 0x16dc62985d50e06 0x20f407a884e8a03)))) (q (q (q (w 0x301444540f5819e 0x144e44488830a1b 0x175c21a8e8d052d 0x16dc1f88c530baa) (w 0x1bcc0db85130a2f 0x3d607a80cf0072 0x175c30f837111ed 0x144e2db8c530baa)) (q (w 0x3d601c80b101e9 0x2be439981e10e31 0x167e13f82928b1b 0x321c62984d703ae) (w 0x220c28685a18b6e 0x213c25f81b71112 0x3d436586670b1a 0x25d207ac039019e))) (q (q (w 0x14042ac89f7056e 0x14062db83f118a6 0x237423d85412181 0x9fc147450d915a) (w 0xeea2acc91f03ae 0x4ac8cd84cd1afa 0x16a645883790a82 0x1a2c3ad83ab1499)) (q (w 0x14e41a88af300f2 0x31c09081191962 0xde448b85cb019a 0x14e408c8078819b) (w 0x1e3402d41218a96 0x11243128e8b0296 0x4c526913b0756 0x16e1bc844108de))))))))) (q (q (q (q (q (q (q (q (w 0x4845128f9f0775 0x23441bc80cd00b6 0x16e44d88d51156 0x14342d4812b0671) (w 0x140426d85dd0e26 0xe406782990162 0x3e7c85783ba819b 0x11ec2a08a250b2a)) (q (w 0x228444a889d141a 0x140426d85dd019a 0xe406782990162 0x2c4427850100b6) (w 0x136c06780390bba 0x210202dc0f50532 0x32066c7130236 0x1e2039c06900e6))) (q (q (w 0x2f4c2a08d9f1a8a 0x3d61f8851280f3 0x30143108b7b0dfd 0x46e29f86f30a1a) (w 0x28941bc8b0f0775 0x46c45888dd18de 0x3d4058853f09b6 0x14fc06780390bba)) (q (w 0xdc07a889c8237 0x2c444a40378a7e 0xe408d88a1006e 0xde423805b019e) (w 0x199c02dc58d109d 0x93208dc6cb0163 0x46c25f853f01ea 0x211c01c8037019e)))) (q (q (q (w 0xde067801d0a5a 0x199c1fb8a93015d 0x213a057c2670e76 0x3d601c803704a6) (w 0x19341cf802103f1 0x314c2ea85d7086a 0x94c09685b707e2 0x46e01c80cf006e)) (q (w 0x6dc4408a0f02f5 0xdc067811b04a6 0xd7208dc0f50072 0xa8c153831101aa) (w 0x9bc36086c702d6 0xe7c010828f0382 0x10d432681f303fa 0xfc462985d50bae))) (q (q (w 0x2132010c0390b6e 0x4b442488410fd6 0x94c07a811b0042 0x33c01c8581025a) (w 0x860028845006e 0x17639c8cff00b9 0x10a07ac6cb0b41 0x127434d861f000a)) (q (w 0x3d46bc84170e72 0x2ecc262805d109e 0x1b2c010866707ee 0x8601b80cf0072) (w 0xd9c47c82590605 0x8439e852d0b02 0xe436580cf006e 0x418c0d940219086))))) (q (q (q (q (w 0x14f201bc3330316 0x25f41aa803f008e 0x62c36585b707e2 0xfe21a8e8c8073) (w 0x13c435f83a50c11 0x354021c6cd09e6 0x11e207acf7900bb 0xfa208dc735181a)) (q (w 0x48623780530756 0xb94096c6dd0435 0x474073896e8297 0x74066417b84fa) (w 0x84122817b107a 0x3f7a066c0cf109e 0x35401882a704f2 0xc60ba80430c12))) (q (q (w 0xc4021c5651b3d 0x212c49b902f0026 0x14141ec82450dce 0x9140bd883d019a) (w 0x213c37380211e62 0x20f2018c847019e 0x33c010824502f6 0x213c00e8154819b)) (q (w 0x1b40218c7682ab 0x14141328d8f082e 0x20740aa88410786 0x33442786e71e62) (w 0xc642380cf0062 0xaa47f78311080d 0xc441f404382ea 0x6a2018c0cf003a)))) (q (q (q (w 0x29b4043832b0416 0x11ec39586c10dae 0x167416d83110aca 0x3dcc5f9834f0b32) (w 0x323412286cd0e26 0x83a036c12b0a7e 0x1d34036408783de 0x33c01886f30682)) (q (w 0x7441f40318042 0xc601880cf00db 0x21a066c11d1079 0x2fcc3d082f105c2) (w 0xc44234087848a 0x33846a687268063 0x105a0aac6c104fe 0x5ee35f86ed129e))) (q (q (w 0xc428182491079 0x94c08d41a9819e 0x20fc11d884a8237 0x6bc03580868383) (w 0x140c59e80f9009a 0x9140078007109e 0x252c063808e80d7 0x354420854d130e)) (q (w 0x914007884f00d6 0x46c42781c118ee 0x1604010801d0352 0x20fc06780310a06) (w 0x3e63380cf003a 0xfb453d83110c55 0x4940999139107e 0xc4067801d001e)))))) (q (q (q (q (q (w 0x10a007c84d0042 0xe94233403180ba 0x10e36690e70062 0x14b202ec5030491) (w 0x30ca007c843001e 0x2b2035c27117be 0x5047ef408785f2 0x2b6199851a811f)) (q (w 0xd3a08dc3810359 0x31e410241a9823a 0x211a0d7c00f1666 0x24ca0e0c2eb1c5a) (w 0x6bc1a882db13b2 0x211c427812b0e66 0x6be18881c1001e 0x21144278b3b017d))) (q (q (w 0x2114588800f000a 0x3c3418713000a 0x6be0d780bf819e 0x417c00983e10845) (w 0x15e40d381ad0a62 0x166419584430416 0x4742ce8e1f13b6 0x1a0c3898c8d107a)) (q (w 0x136c29f8021001e 0x706423852d035e 0x370c6768a2d06d5 0x7ce00e888083df) (w 0x1cec2458de50589 0x39c21241f9801e 0x20f40fc883e841f 0x704124c0cf0437)))) (q (q (q (w 0x6be42381af0a7e 0xb40d3813d1dc1 0x3448178f7902ea 0x3cb442741c184e2) (w 0x840e0824d9096 0x7060d78311001e 0xada129c0c90709 0x1ccc63c8af903c2)) (q (w 0xade42782658d9a 0x706188800f0382 0x149c77c86891645 0xb1617682710a32) (w 0x14fc77c83db0dfd 0x4fc62b80a08673 0x2fc469585b316a6 0xbcc71640a182ea))) (q (q (w 0xbd209fc52d0382 0x1442287131976 0x94a0e0c00f0d06 0x70489f8a01057a) (w 0x840d780d1027e 0x1d6c3e0832685eb 0x4f40d380c902e6 0x34417a81cb0392)) (q (w 0x4fc38981af0042 0x3c0028845056e 0xb44b342f58622 0x298c0d680c901a2) (w 0x52c0648689070a 0x2f7a064c0d104e2 0x200c3ac879515fe 0xce435586dd0ffe))))) (q (q (q (q (w 0x26521aec53f0df6 0x1d3c66a89db009e 0x1e4c3f480c7022e 0x69c0d6814f0f16) (w 0xd7415e853f156e 0x170c5ef8c3c809f 0x3be437f86ab0dba 0xa9a0a7c53f0df6)) (q (w 0x14c21aec279016a 0x110c25a85790b86 0x69c08b87510b3a 0x13c645814f156e) (w 0x13e29f91310192 0xc9c3de80c70ea5 0x1bfc0f381a702e6 0x7240e5853f2262))) (q (q (w 0x1c4c26d804f05f6 0x6bc010800f0d06 0x13e29682f5027e 0x1bec37c85491b35) (w 0x13e02788468193 0x13c08bc31106c9 0x1bea09fc005108a 0x53e1798351150e)) (q (w 0x105c24e86d7027e 0x1604366872b0dda 0x13c18888570e72 0x3aa09fc52d001e) (w 0x228c09b826107b2 0x1ce434180211122 0x1eec19240eb801e 0x1a0c37c86330ffe)))) (q (q (q (w 0x9407641378832 0x222c440863b1702 0x4ec4f586430d7a 0xaf4166820b034e) (w 0x1afc389813705b6 0x1cac37684170dae 0x1cb433380eb10ae 0x1ce4366858116ee)) (q (w 0x3c42283110c56 0x84027813f000a 0x2234158889e804b 0xb341058a011566) (w 0x153437d82db057a 0x19440108713004a 0x199c075872b0dae 0x1b342c08b770e5a))) (q (q (w 0x2114188862b0e72 0x13c09f8005001e 0x213c24e814e804b 0x1cac36b86ed082e) (w 0x1ce4366862b0b02 0xc44422800f10ae 0x22742f3818881d7 0x199c14e8b3d0a06)) (q (w 0x1cac37684170e5a 0x215c39c85810d9a 0x3b60078005108a 0x845f8829d113d) (w 0x105c39686670ca2 0x1604366872b0dda 0x215c39c8005108a 0x3ac076c0ed001e))))))) (q (q (q (q (q (q (w 0xc440278005004a 0x1b342c08b76804b 0x940ec88450e72 0x3c188804f000a) (w 0x943e28846804b 0x20fc7ab8488809f 0x32ec4278f2d107a 0x1b3400786830e26)) (q (w 0x4de027883e81d7 0x14fc06781f91079 0x13c0758137108e 0x4fe816884a826f) (w 0x3c4278f2d04ca 0x3cea0a7c021004a 0xaa432883a501aa 0x1b340ba833b103e))) (q (q (w 0xd2c179814e835f 0x9320a7c137004a 0xadc0078021205a 0x52c12941c9801e) (w 0x7444f41f993f2 0x336409d8224849b 0x187c0ac889d141a 0x1b5c44a86fb0dee)) (q (w 0x2d3c6708d190d82 0x3540fc824d0cce 0x211c29f91310c62 0x8414c800f035e) (w 0x4dc0a781c90de6 0x7e442341af804a 0xf7c3d8422581a2 0xcec40f84450bbe)))) (q (q (q (w 0x94e002902f02ea 0x212c41f873b03dd 0x16642ca812504a6 0x1a0c389853f2262) (w 0x15940108025001e 0x16142c384170832 0x53c0e481af108e 0x20fa09bc025026e)) (q (w 0x13c0a7c7130652 0x19dc25241af826e 0x4fc01041ef9c42 0x199c4ef884e827f) (w 0x1c4c65d86cd027e 0xcea09fc00f0d06 0x213c44f8af70ca2 0x2c40078021003a))) (q (q (w 0x2c6366800f027e 0x1a8423584a117c5 0x100447c8b570c86 0x84366902d1096) (w 0x3c34187131976 0x1614392841700b6 0x3c05885650b0e 0x170c7d140b18d9a)) (q (w 0x1aac08f8fa7099a 0xa8c0d38cc7018e 0x14fc8178175103e 0xa8c8708776818f) (w 0x133405a86b116c6 0x7bc68c801d141a 0x1400780c71096 0x14fc89882990d9a))))) (q (q (q (q (w 0x35401080250162 0x2d5c2358648818f 0x20fc2ca841711f2 0x1c8c2c385850e4a) (w 0x44c431880c70aca 0x3c058853f044a 0x8409b86cd004a 0x2114423804f035e)) (q (w 0x53c07540c7800a 0x14fc17b81ec81d7 0x4de010813d017e 0x2fc09b853f0435) (w 0x2fe063804f108e 0x72209bc8f9107d 0x2c600288450162 0x1bda09ec2710d11))) (q (q (w 0x93209fc6fb03d2 0x3c4228b1919c2 0x133c676414f8de6 0x5d409b800f1096) (w 0x4fc35586d70546 0x76401280b10a7e 0x2fc010804f018e 0xb541a5404f908e)) (q (w 0xbcc0278025001e 0x2fe29680250696 0x2114067805d03e5 0x31e02780bf000a) (w 0x228a09bc0bf107d 0x112c44a825b1222 0x4fe00785810cce 0x23e46e183350a39)))) (q (q (q (w 0x212c3338bb3026e 0x31c14c84ad01da 0x13c39c80bf108a 0x940078021000a) (w 0x47c7d38d9a804b 0x31e45698eba809f 0x3c06782b6817f 0x224452e881a818f)) (q (w 0x264c59d884e823f 0x211c0638311023e 0x3272063c0cf001e 0x276c2ce899508da) (w 0x1fa43ff8339068e 0x32343d387590f52 0x8e4423811f8a7e 0x3c34185bb045e))) (q (q (w 0x31c01280210486 0x4de29f8248818f 0x31e42380c701d6 0x163420b87250a29) (w 0x1ccc57c826503c2 0x3c06781af909e 0xd0406385b90d9a 0x1fa40668994818f)) (q (w 0x323464584ab1a22 0x8bc121853f023e 0x31c42380cd8472 0x9400786830042) (w 0x3ac09b8846818f 0x31e0028845018e 0xc441a280bf109d 0x84012800f205a)))))) (q (q (q (q (q (w 0x19bc48f40bf9096 0x213c366881b0b1a 0x212a05fc00f017e 0x16e40d7802112d6) (w 0xd0400786cd017e 0x2fe06388470a5a 0x31c0e08d331095 0x2c418882b70042)) (q (w 0x3c05f8845018e 0x30f2058c847000a 0x52c0fc8207058a 0x2fe29f8c8901a2) (w 0x322c25580a11095 0x3224121822f023e 0x3c34180250a7e 0x13a068c7130042))) (q (q (w 0x13e35586b104ee 0xa8c61e8c3f0259 0x32240ba8f83009e 0x341c512404f8a7e) (w 0x322c2d980a118ae 0x212c0ba8f83009e 0x1a0c389853f01a2 0x140108025001e)) (q (w 0x13e06380b1108e 0x3224121822f023d 0x33c02d40a18a7e 0x3c02786670d96) (w 0xc7202dc005108a 0x16142ca841708d6 0x33409b40b18aca 0x9400786830042)))) (q (q (q (w 0x4ac4ca40c780b6 0x1e9c64587e90956 0x90c11780a1191a 0x1bda066c53f1912) (w 0x2c430f814f0dae 0xd240f78c8702b2 0x199c2ee822d0c02 0x211414c853f009e)) (q (w 0x31c38980bf019a 0x1a0c010802500b6 0x2272058c005001e 0x81c63140d1803a) (w 0x6843588f810546 0x245c5128ef91802 0x362075c53f06f2 0x33141e185050d86))) (q (q (w 0x199c44a860714fa 0x2c406880eb003a 0x2fc64480cd108a 0x84389853f018e) (w 0x13c012800f0d06 0x13e423805b000a 0x3a02dc4a7189d 0xa14427804f04b6)) (q (w 0x199c5d9851c8163 0x208a05fc1d10e72 0x33c02e80c79e7e 0x13c00780250486) (w 0x10c418405d8042 0x3c39c8f3f0a06 0x9412185810042 0x10e010804f00ba))))) (q (q (q (q (w 0x105c24e854d1451 0x286410f85ff0792 0x38dc05f872d0d7a 0x8b402186671766) (w 0x94058800f0e72 0xa6402785810d9a 0x20fa021c52d00ba 0x33c2c0883d0916)) (q (w 0x13c0218005108a 0xc44076405d801e 0x10c4228739095a 0x840278005001e) (w 0x2c62010c05d1096 0x199c3968333017e 0x4fa02ec7390b02 0x180402e889d019e))) (q (q (w 0x2114012822d098a 0x13c002800f0086 0x1032010c8430042 0xbb486440258286) (w 0x1c1405b86f48087 0x299a027c4ff12fe 0x2204441812b08f6 0x13fc25e888f1112)) (q (w 0x297c72d807680bb 0x1de27f84bd0d9a 0x1dc058c0d512e1 0x1b34728879d09e6) (w 0x1b9c01084ff097a 0x1d3402e804f016f 0x13ca02ec0210d9a 0x12f436681890162)))) (q (q (q (w 0x4ac6e840b18042 0x13fc0588565109a 0x20fc42088470042 0x7da05fc83d00ba) (w 0x297c72d845f19ae 0x10cc2fe879d082e 0x17405f8a9512fe 0x13fc25e86cd04be)) (q (w 0x30452f405d8042 0x13fc3668e630f3a 0x336176871a817f 0x91c20b838b1529) (w 0x17461180bf0e9a 0x3e0c84d405d8042 0x3403483fe81a3 0x13444c181ff12f6))) (q (q (w 0xe2c27e84bd1ab2 0x1d341238069882e 0x8206ccc23017e 0x13fc0c940eb94e6) (w 0xec11b80fe81db 0x13fc07380ed014e 0x17436680211012 0xee01080d9107e)) (q (w 0x20f202ec6cd16f9 0x81c492877d0626 0x1e941a682231082 0x213c09582ed1436) (w 0x297c72d83d5087e 0x8425e86cd09fe 0x25fc12f8cfa814f 0x186a06cc4ff152a)))))))) (q (q (q (q (q (q (w 0x17406c40ed85e6 0xf8a07fc0210076 0x22344418b750d0a 0x2cf4006411f911e) (w 0x79c4ae412d873a 0x4de5528ca91336 0x1c4c09b812d1091 0x14bc6468a8d06e2)) (q (w 0x12f427d8bfb09a6 0x154c21f884b0042 0x213c01084fb097a 0x34327889c825b) (w 0x4b445084c7167a 0x134c546852f06e2 0x117c1d28f77109e 0x13ec2a98bfb04d2))) (q (q (w 0x8425e86cd0076 0x297c2d683d4825b 0x4fe366813789fe 0x224427f873711fd) (w 0x27ec544414b897a 0x13fc52f83a51482 0x2dc46b88e91166 0x84366813f0296)) (q (w 0x4dc010413f825a 0x13fc67e41378d9a 0x4dc20a8021097a 0x4b4077813f0de6) (w 0x4b400e802114e6 0x13e405e828881df 0x16e4197845f0d92 0x2b2c39b8c2b13be)))) (q (q (q (w 0x2f625e86cd0dce 0x8407780bf109d 0x274507807c825b 0x157c42441378042) (w 0x82c42683410e26 0x27406a891514c6 0x13dc01d81370042 0x1b34638812d0042)) (q (w 0x185a01dc0ef0042 0x235c17c85b50e36 0x2fc01d88d31112 0x8427b884d09fa) (w 0xee0108a7301de 0x25ec37685b9085d 0xec6ac80691e56 0x13f461180bf09de))) (q (q (w 0x12f436680ef09ee 0x13fc2f9403b8042 0xec0108069897a 0xdc45308ce0817f) (w 0x20f448a8a410622 0x3be420884d0042 0x226c46b80cd11a1 0x56c06a80ef11aa)) (q (w 0x297c63b84f3074a 0x31a425e86cd09fe 0x3be05f80210076 0x15da076c12b01d9) (w 0x4bc24b412d8e6e 0x105a09bc891141e 0xe64188836319e2 0x24ac26c8915060e))))) (q (q (q (q (w 0x6d409b859d0a5e 0x394c58d812d18d2 0x1b3425e84f301aa 0x404098812502b6) (w 0x13fc01d8c7700de 0x31dc03785ed0042 0x8425e84ff1636 0x195a077c0ef0076)) (q (w 0x2454531831102d6 0x19cc1e484f901aa 0x4b601084bd0d9a 0x222a09bc4ff18ed) (w 0x22444408a0f1726 0x1cc42f78084827f 0x2454531831102d6 0x154426c8371027e))) (q (q (w 0x56c4a8817b082e 0x3c9463b85cf15ce 0x1b34134804b167a 0xec25e84fb129e) (w 0x84077886301aa 0x31da025c02114e6 0x1b340aa84ff02a2 0x12c3a680210076)) (q (w 0x2fe025801d017e 0x12f427d894f07e9 0x12c0db80bf01df 0x212a01dc0210076) (w 0xd3418886fb15d6 0x12e2a382f90256 0x3147868c4513c5 0x220444f82710196)))) (q (q (q (w 0x213c42385470096 0x31c427780d5074a 0x12f436680ff09fa 0x12e010803b00ba) (w 0x8441e84ff0161 0x25ea058c03b0e76 0x13bc0ce870901c2 0x74405884fd18e2)) (q (w 0x12f4366804b1a4e 0x3bb2025c0210076 0x298c188816b0962 0x2c6c27980d5054a) (w 0x31a425e86cd09fe 0x2c609682710042 0xec1fb8667107a 0x174427404b8096))) (q (q (w 0xa044e68cfc817f 0x13bc2dc897b07de 0x1b3427e809d1ab2 0x12c07f805d097a) (w 0x349a07fc0210076 0x3fc133873b0606 0x12e025803b0d9a 0x213c07fc0ed107d)) (q (w 0xec025805d015e 0x4262025c8470042 0x12a057c1cb1a12 0xdbc8b9404b81d6) (w 0x17141e88c1f03fa 0x1c9c377825d0e3a 0x154c1ad866d176e 0x13ec27b805d097a)))))) (q (q (q (q (w 0x4fe39c86cd04d2 0x4fa0a7c3f70989 0xec025814f14e6 0x4254440403b8042) (w 0x2dc03b916d111e 0xec010884f0dce 0x52c7bc88e48097 0x13cc06a804b017a)) (q (w 0x396c52f83d50076 0x8425e86cd09fe 0x1bcc06c80208097 0x3840068f1f0096) (w 0x1b3427f84f31cb6 0x222a025c021097a 0x28f203bc88f0322 0x6444568fe3034a))) (q (q (w 0x298c0588651109a 0xe94034884f00ee 0x12f427980d514be 0x31dc30c819f0d9a) (w 0x12c634803b09fe 0x64446b40778042 0x186403b88d111aa 0x8427f806918ee)) (q (w 0x1d6a025c04b0076 0x1e1c06287a70242 0xbe42a3807d188a 0x12e075804a80ef) (w 0x227a058c7c70835 0x1bb44d640a7814e 0xc44053812d19c2 0x17441e80f5122a)))) (w 0x13cc06a803b0096 0x8427f84bd0d9a 0xf5474c871c80bb 0x14f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1393950400650569285392232411904550659040813074),(1,30830006724629745713348627),(2,712789),(5,9372085506265330876488),(7,17114726612),(13,16980287575),(14,1581108),(15,7932924201697455186054),(16,2089172),(17,9195020328),(18,250090185171618751255503347753),(20,8449626707038510841989),(21,436900845800923153),(23,47832446869511),(24,631424986090597118972938084393),(25,34088551882759),(26,172882053839338143530159276793478911459369),(27,1148544911525994536),(28,77077544427636639535652904),(29,140202632470568),(30,1108003718115483700),(31,1135039063399112893),(32,314474552378625695109095997484),(33,4611978786491718869033),(36,70126183936238790938525736),(37,9408920464662642483253),(39,9482765999846794633268),(45,8892375605649576894609),(46,5172569113172091797858808993947701),(47,70126146885093315647807548),(48,544757997271497792468873191494),(49,72846340893919642727358599),(50,959366782899519542),(52,1148557008704299221),(53,247727119315271686),(54,524340),(55,9195003944),(57,110510717607976),(58,9731907624),(59,2535581004224481887941124665188356),(60,34155733477834273908514848),(61,13490004008),(62,68726725287989),(63,1207024624592855044),(64,140200686051475),(65,534855084593347402508578881590),(66,1044926384022028328),(67,4612194978517433622574),(68,563017027187785773),(69,4706083593995028985776418560475268),(70,539804728798110070748749037703),(71,178279385437004310549113151494),(72,118761685704839),(73,77380144857963515193516239),(74,9408974517202073280565),(75,118211795820584),(76,1040449724912550020),(77,572025878663061536),(78,15369674953),(79,11007057972),(80,309518863434079988981044748329),(81,1819489987813892140),(83,2854842513473838011144682977816642598317637673),(84,7674732831760427630725),(85,100617327550504),(86,9445881489759424348305),(87,309518863434048459936100737077),(88,117269494229776277428043780),(93,4686031508153813434415),(95,9408924967162288447612),(96,9335025397028340965575),(97,626463554084073225990867959955),(99,77077913344504263764000784),(100,2535603291679657116643798167175212),(102,65289853135177458309931061),(104,14905433118057158860849),(105,6752080344761731047497),(109,1040449724912951336),(116,74357424376948135702872105),(117,140202632470711),(118,8389402689),(119,127008694264021),(120,9076816011044274528403),(121,33854018585813373099032620),(123,1107991073731534900),(127,12885925985),(130,139103322169537),(131,2072663),(132,34155475169369098644045873),(133,77380624540842532445487277),(135,69827377766487),(136,314474553042879642188718202902),(137,37480722248666069948809260),(139,1148541614467022911),(141,26391030841349),(142,12281454625),(143,343044507361628958513603960974566238986294),(148,68725987065873),(151,1135007165749575733),(155,1040453574143418500),(158,562980193548214313),(162,117112150016204),(166,1315106069726691365),(169,95118829854760),(171,90718635196456),(173,1040457422299242536),(174,5192853998652575074272923622055969),(175,125905692565556),(176,1013427027100229672),(177,125905155432500),(178,9445881510652964200638),(179,1026915284114505769),(180,1026924629963341877),(183,103366038814757),(190,797206957395509303),(191,9408924972660920164535),(192,314474553005990649944881946668),(193,1148518521837371432),(194,96218475716648),(195,127005338427432),(197,127005875298344),(198,127004801294376),(199,1148522370866135172),(200,65289853135177458309832745),(202,8523368657783106977924),(203,819750800901324841),(204,1035927981531652137),(205,70126183859667699789512744),(212,100609676525616),(216,9664471073),(217,9408879926766491590696),(220,128104984256552),(221,128102298976296),(222,792724804889280552),(223,1044931881714614312),(225,1139543211977056444),(226,1044931881714384936),(227,1044931881580167208),(231,314474553079705560948094083081),(234,2089303612808252278287980057387012),(239,38388006963242141405921340),(241,103914653884478),(242,1085497268072390852),(245,1013398435233931329),(247,77077913371533558714646569),(249,100059853537332),(253,53332421566529),(256,2048766034326921987777489109688366),(258,139102583701558),(262,30239925592079),(263,1108003718585311284),(264,123709353992393),(265,61026586763311),(266,1842040971433844782),(267,38387453335714109019439118),(270,8560329707621518287023),(272,1139534415010627648),(273,563003285842657312),(275,5192893617573557348049497091539130),(276,132506789158952),(277,65289853135170858488602665),(280,572024230469156911),(285,4612194981815834386487),(286,563012081197359145),(288,508967235394977837),(293,119687788433222472697184272),(295,572025876515356719),(296,8892375574859828232232),(298,968387732828618887),(299,9445872500154771898583),(300,106114751766568),(302,132503634845736),(305,132503634845841),(307,132504104607784),(308,9076811516241478590662),(310,1148550411634647238),(314,549493036447866899),(317,70126146885093315647807553),(318,12282388532),(319,12550823988),(321,5192893615457531258773838098784297),(323,30226466282644251840389124),(325,138551150108725),(327,103366039732276),(328,12617924660),(329,11946721332),(330,103365100068916),(331,12617809972),(333,14905261975772955222054),(335,118759538032785),(341,8560320664683168636980),(342,5192925804921088642680633773293608),(343,104465886920854),(348,563012082606768164),(351,680100174420918345),(352,562985691509088288),(355,110621398517234025747955790),(356,1135037412252459180),(357,571990141984759834),(359,69827377856565),(361,5192923329040936284947638702899240),(363,127008962437172),(364,12885696545),(369,4132525571261367492649),(371,12617965620),(375,8560320664684242575420),(382,1085494519158644776),(383,16980385985),(384,139100906020916),(386,77380661164111953107615784),(388,609138438975003871660595593416),(389,65289927183382874245963879),(391,1135011022429847605),(397,572025879065534511),(400,1040449725382860996),(401,563012082607071285),(405,4648863265240792809516),(406,95044101807844200755873942023685154646499299877568556),(408,123708548587560),(411,1148550411634270248),(414,1107991073731559476),(415,69825900978223),(417,8302025743848871223348),(420,1085494519158989007),(425,8892375605649576943782),(426,631419546256495281921452195974),(427,15369674824),(428,9076838541687533264936),(429,5192928282312287594472423474921662),(430,3691298835),(431,9408911450314413629510),(432,626470506219318860588716105780),(438,15101075580),(439,1153045212618522800),(442,563005483926495240),(443,900789752046477365),(445,76775645023141755679858889),(446,572025877320769606),(449,572025879065714767),(450,17531453724441157293981700),(451,136123747962921903470350786153729883258884),(455,1040457422434017320),(456,62128917282833),(459,1031448024223228109),(461,1148541614333370551),(464,37782363308677425270931460),(471,8560320671284064198696),(473,215419098289421144135301373970),(474,69827377897573),(476,1787976884513071108),(483,8560329705974398378119),(485,999917878962151559),(486,802222928558244474498472001585),(488,132506789388328),(494,56630687965263),(504,128108608659496),(505,128108474212392),(507,132506789404712),(508,626470506440724837014913581108),(509,128108608430120),(510,172882053839338143530159263280481006092329),(513,8560257634635324358696),(517,1040449725718405255),(519,224306412503116),(520,4686035973815725793288),(521,1135037413527748797),(525,97926681115942210632744964),(526,51132458672198),(532,139103656788055),(533,1130522268155822230),(534,62128917127173),(536,8892375584755567099944),(539,9408911456361728368806),(540,8560329705973257527336),(541,9445746396616225054880),(542,77380587633869974691758132),(547,69827377619015),(551,4685981958110337048617),(552,864746109674258496),(553,572019280922140745),(556,65289853135170858824146985),(557,16577388670),(564,139652204838999),(568,508960090381541455),(569,9076770979995400061060),(575,1031386441974095889),(577,2089303610390326816050881071562756),(578,139652339761278),(579,277331515718223329419927584784),(583,35737685008401),(585,1135012122142801973),(588,72846340893926240267346056),(589,2028481149447986733830678185058374),(591,567522276753776686),(596,9445818456959444779153),(599,8855446084306689687696),(601,628947897159993720095716720790),(609,373889023844109959390608637956),(613,1015895),(619,9076883578784056729640),(622,572025876515315760),(623,31133049948873632766033936),(625,508963389251969103),(626,1736757),(629,72846340961486832418758792),(630,118209782366374),(632,999917878962077846),(635,123709488275657),(647,572019281593229374),(648,77380661380305078602809537),(651,9298240004069144297512),(653,1153027620231053457),(655,4649079440771954163756),(657,69823915677937673894011027),(658,14832582811),(660,8892303535410215698472),(661,1040457421293019176),(666,824227458869370921),(667,37782363340203724858834988),(670,74357498019799896817729576),(683,38388006922706447634014270),(684,1139506374780420148),(685,9372081014205542219836),(686,139103322153046),(687,311998673001197845845612339246),(688,1157548813655220406),(689,633902378396466153429483135184),(695,37783101318061311977275438),(698,3542202753600629358668),(702,77380661308244186030014624),(708,1013427027099820072),(709,2854841154338435430052141143011107524448886919),(715,2555860939762476901350322098241609),(719,12550701108),(720,9076883578784257048616),(721,1157548814125170824),(725,77380661380308377942892584),(726,118761685311528),(734,391843407506776071),(736,572019281995743270),(739,563005485335617581),(742,508942496181952557),(743,9799016488),(745,3800358077694784905233),(749,8523219990610918957096),(753,628947897750361596845895303334),(756,69521425955105633276846121),(764,274853519207739438184538759212),(766,7969952816524184420392),(769,77380661164109202516140133),(770,77078319195392433333895209),(773,747672308222853157),(775,1008925076672921640),(776,1148524020133584936),(777,609136020532996767301737037958),(780,1031443076353794181),(782,572025879736918069),(788,72846340889406145347780648),(792,2287643987311497232388),(794,65289927034751441219412030),(805,4685981958111478079561),(807,125908511531141),(816,534855081420025466296696496169),(818,118757993807888),(826,9445746397715535364289),(827,1148550411634647175),(831,1144046262788145343),(832,103363018915880),(835,4686036000755103023157),(839,68727664713793),(843,3800452665382795665449),(844,8523364136588206456872),(846,972895731307323525),(860,125906362728488),(880,549710667369639997507639894057),(881,8449577165794013380660),(882,4686036000755103006775),(884,9445881510652964102334),(890,7969961830873016877108),(894,15053106167432971141196),(896,314474552710833739215743172652),(909,7969952775290217078844),(919,116560447070262),(937,216055242866692),(938,218254266122244),(940,213858904293420),(941,222652312633348),(942,117661972742198),(943,224851335888900),(944,62127776063527),(945,117661972824128),(946,633899657944387578000519430327),(948,252568181091784311385539313736),(949,3350797),(954,3186967),(956,110016861775403971802210345),(957,97926681115946059326627910),(958,3320765255823988736044),(959,3350807),(961,4612240023311276949550),(962,3350811),(964,572013783632502857),(967,3252517),(968,77077913330979720786182196),(973,1144049557564473396),(975,216057927548972),(977,217707194990636),(978,562985691106353184),(979,222105241501740),(980,224854020571180),(985,88859848194340626935234600),(987,216060075294796),(988,4612194960923569856553),(991,1153060604707446836),(993,1139543212379906212),(994,53330676531248),(996,3252549),(997,3318085),(1000,2072790),(1001,633902378027517761154866208951),(1003,963875881762865213),(1005,222657145061452),(1006,218259904036963),(1007,217709342736460),(1008,5172633493306766826251792895574064),(1014,88859811125191751070040070),(1015,572017630178107414),(1016,4612194985665198825513),(1017,70126220505419381507285014),(1019,103912372674645),(1021,65289853135170859092639781),(1026,567041827846159105529970335794),(1028,8486470664937690030214),(1029,4612194980715181809705),(1033,140202833862860),(1034,1085494518890438791),(1035,959377234770149510),(1036,572010483352567863),(1039,463909248687333417),(1050,572019281391935567),(1067,1148550411231813822),(1068,121508719485053),(1069,572024226576769071),(1070,16980386005),(1071,69826370822199),(1073,1148541614467752086),(1074,9445746396066402181280),(1075,56629546967087),(1078,121504423968819),(1079,34155696606866874814832713),(1082,594283158466672309414565298359),(1083,563009333156831302),(1084,4169401060405856100425),(1087,67625804152854),(1133,572025879736737840),(1143,463922444504809545),(1145,69827377741886),(1149,69825297276990),(1150,9408852908468604633281),(1153,463922444504735766),(1154,436899746289295377),(1156,572024230469492798),(1160,563005484463366196),(1161,4612140932571314167849),(1162,34088551882774),(1163,454914145604149284),(1165,69827377725500),(1167,139100905914420),(1172,563017027993190445),(1173,990910679572848773),(1175,68725651185700),(1176,12953329760),(1178,118210990366880),(1180,562985691240636452),(1182,119303454769224),(1183,15100813376),(1184,64987179143083960426365063),(1185,9076667379610174193814),(1188,69827377872990),(1191,8523409190731657134287),(1195,69827377872958),(1196,345767763420896643920313983711795510304774),(1197,1031448024156020871),(1198,311994743623349224523654709292),(1199,77380144799408472895103136),(1200,9445818456958974992544),(1201,59927746158624),(1202,87970997739655),(1205,1026877343580725289),(1206,9445818456959310438560),(1211,12617670708),(1212,9408924972111030395086),(1213,968384434159108228),(1215,14765711573),(1218,16577232948),(1221,8560262140434176327816),(1224,9076843046387410673871),(1227,38083524775852071021019158),(1230,302088200883787143912926838834),(1231,116010759012502),(1233,37783101318059662709833774),(1234,1148557008301629628),(1237,69827377504311),(1238,981903480318476494),(1239,270246217769164845),(1240,980486292923918516938743005188),(1241,65287897465019032538488841),(1242,62129655373872),(1243,68723839205393),(1244,14429642884),(1247,9076811514592278274198),(1248,12282159236),(1250,120960776315027),(1251,121504424476725),(1252,68727664812085),(1257,571992890495352870),(1259,33854018585810625662386222),(1262,38387195238940657437827113),(1264,1751935993403334700),(1265,255033179546553311831286497284),(1266,76171182117838041390874820),(1267,9445881522745175892020),(1268,117112082825309),(1270,32989040255012),(1271,178676679950412),(1273,572010484829143110),(1274,69219305198682468769243342),(1276,34088551882790),(1277,138553499295951),(1278,486444291267928132),(1281,1144019321397625006),(1283,69827377856604),(1284,571992890495377446),(1287,8855464076159572877366),(1288,508960090381426720),(1289,70125851971419304699134088),(1291,5192920853160968408155732638793927),(1293,562985691106377760),(1294,4612194960922965811241),(1296,7674714826158011154568),(1297,802222928558244474498941788230),(1299,77077323008157111104757920),(1305,4612122915423690072104),(1307,4612235519709502054408),(1308,1085493419378811013),(1312,508960089106333764),(1314,9076694401208206639236),(1315,8412363884684957745217),(1316,68725651431484),(1323,563017579560869933),(1324,70126220757660545743331415),(1327,1108007568553976006),(1329,30240126844950),(1330,21103766332862303684425424588553699372),(1332,76473450461726246140805320),(1336,77077913371533560258347208),(1337,122060220833975),(1338,563017031214342189),(1343,125352715100269),(1344,131947905556553),(1345,125906027847732),(1346,1040453574143418566),(1350,118761685950660),(1354,14430150852),(1356,495452589698629654),(1358,124807187562548),(1359,18611220419660878860834362446597111824),(1360,106115691372716),(1361,307043285955912527111399260236),(1363,508960090381426753),(1370,76473450461726245939486926),(1373,436896997912944672),(1374,1040449723704950919),(1376,118210990178439),(1380,67627347927110),(1382,77380661380305078804144288),(1384,69827377668149),(1387,563012082606833700),(1389,508946894630821896),(1391,139653010940109),(1394,563017029201076269),(1395,123709353992325),(1396,463926292795432998),(1398,4685981958111276490793),(1399,121504558719036),(1405,15235055668),(1406,463922444504735782),(1408,9445872513900143747260),(1409,8855473099851636269140),(1410,463918595878494230),(1412,4686022487208381456452),(1418,572010485164662857),(1421,1040450275608510599),(1423,118209782268051),(1424,8523395679932775022742),(1426,38085295888482371839295534),(1427,495452589698654246),(1429,138551351550127),(1430,1139516820879081524),(1435,954868682508107837),(1436,1013431426824708302),(1438,140202833797267),(1442,572019282331623472),(1443,72846082639509208333557920),(1444,20771662165439751099645084773223088172),(1445,69827377668161),(1446,69827377725505),(1455,72846304040972138493558920),(1457,10256777048639016419346),(1459,9445746394409080692769),(1462,35737685065760),(1465,72846304040972138493051015),(1466,1135007166018068534),(1468,1135033556780195901),(1469,1135017062092513341),(1473,4685981958109330333737),(1474,118207835955252),(1475,71335183677961896652873934),(1477,20771479574223626224264158461368246276),(1479,122106193546840333605068832),(1480,631424986976031819071848169606),(1482,77380587588826834210062549),(1483,1753300),(1484,68723839148049),(1485,1148518522240204950),(1486,4612194980715517452305),(1487,117111478468741),(1488,250093509938992619872183500836),(1489,309514329667076999896604573728),(1491,14647106647829904506884),(1492,4685968447310448222249),(1493,9335137994716479037604),(1495,132506252427473),(1496,100615448576132),(1497,1148550411634614491),(1498,12282265652),(1501,77380587552798586611278025),(1502,454896551270432809),(1503,1085494518890586238),(1504,77078282337941882249027756),(1507,4612194980714644938793),(1508,572025875844210733),(1512,508960089106317320),(1519,247725470450524196),(1522,4685981958111746252841),(1523,69825498669118),(1524,1035927981531652233),(1525,572025878663061551),(1526,55531914272813),(1529,508942496047636512),(1530,125906363392052),(1531,25994192765705135744663556),(1533,9408852906269715611783),(1534,47832917008403),(1535,139103657705574),(1537,69825498669088),(1539,8523849761),(1540,69827377635407),(1543,463909248217456662),(1544,1040453574143320214),(1546,13221855373),(1548,35737148137504),(1551,1135037413527888044),(1556,21103786592985056144139077716493352964),(1560,8560320698774203703348),(1563,572025879736918076),(1567,4648867771589669011500),(1569,68725651234869),(1571,247606143699950350403966746630),(1573,508963389318750249),(1576,72846304000439192561197189),(1577,125905154768936),(1578,8892375604550803234868),(1582,15101288661),(1583,9408852908469007352001),(1584,972894626695389236),(1585,33852284393686771224117264),(1587,14430052512),(1588,1040453574143418569),(1592,9076798001594171465878),(1593,562985690569449504),(1594,77077913344508114606137545),(1595,1040453574210543748),(1598,14161313844),(1599,4685936903971114770473),(1603,1085494519158644788),(1605,68726255427661),(1606,68725651284027),(1608,38388006891177951707627582),(1609,56631425687559),(1610,56631627227183),(1611,14942425702990713929806),(1613,436900846203641888),(1614,1010196855121254340687550840876),(1615,572025877454987272),(1620,59380540940356),(1621,21103969142100037119945102567420575788),(1623,15053007084392475664460),(1624,55531578957860),(1626,463909248888594464),(1627,68726725124156),(1628,563017030140936269),(1630,418874352394715142),(1631,572025879736991852),(1633,1071983720276877513),(1635,74357129228998971589320742),(1638,70126220946838673564442760),(1640,68726255132717),(1641,572025876515348512),(1645,14295203927),(1647,314466089750377500406322790441),(1649,1026890542418370613),(1650,314474552969038610054706028588),(1654,9445881521099398504638),(1657,138552692973661),(1658,972895723387936791),(1660,1153061708313092311),(1668,33853944789827131569438764),(1669,33854018585804027250196524),(1670,633902377325933420680554405929),(1671,77078097884011393944461478),(1673,571992889958408224),(1677,4686036000755102965813),(1679,139104327958615),(1680,4169324478868675223593),(1681,50583642480708),(1682,1139540462862303419),(1683,9408947495606255362220),(1687,4685968437415044980791),(1688,8412688192243150422148),(1689,463926290647785513),(1690,9445872508951535780027),(1694,14905532220887924064300),(1695,68727664812097),(1696,1824027674583752780),(1697,563012082606932016),(1699,954863183070994486),(1708,118211795820677),(1718,463901001410486308),(1723,8523395679932774531204),(1724,77078319244940828349309135),(1730,463906499438460975),(1740,123709890928846),(1741,33853944789819433645621292),(1779,463918595744276548),(1788,55313042283370591749333065),(1790,508960090515800137),(1791,1085497268072390820),(1797,999917878961823879),(1808,1148550411634647206),(1819,9445881521099398504670),(1824,75321446023236),(1829,9335178527112722751676),(1831,9076770979996205965462),(1832,118761551708365),(1833,9408879927867479834831),(1835,4686035998007800373303),(1837,9076798002144061571207),(1838,9335137996365948010660),(1846,572025879736934462),(1852,1013428677844263047),(1854,571992890830938160),(1863,9076798003793396162695),(1864,508967236401635369),(1866,127008023060627),(1868,1049465172316979241),(1869,70126220906302428560302216),(1870,53330676531260),(1879,72846340934460285912645768),(1887,91816133935174),(1888,1148524020133838998),(1892,118760477474949),(1895,97311141642300),(1898,328789163828887559),(1902,562985691710398496),(1904,255035295166724126634533765124),(1905,1144046262788145329),(1906,1040455223679312073),(1915,391853304319385607),(1917,123709689569481),(1920,69827377766453),(1921,563017029805056045),(1924,1013431976379072695),(1926,563000534513369133),(1931,68725987065921),(1933,68723839320096),(1934,563012082607030308),(1935,117112082866309),(1938,139103322169557),(1946,4686022496006085025847),(1948,1153061705090981983),(1950,1153045212618539184),(1952,572025879535558743),(1953,9076798001593970114583),(1955,9335137996365679403184),(1957,495452588557656105),(1973,67103352950408151892246566),(1975,139102919524565),(1980,463901001746030614),(1987,495452590436966473),(1990,66498778815166203975770182),(1993,139103322218702),(1997,4649011904371877331020),(2002,47832447107091),(2003,563017029335531597),(2008,123709353894024),(2009,68725986893841),(2015,139652338819167),(2017,139646366089276),(2018,38386900045993434027507756),(2019,123709689569425),(2024,1080990362929848399),(2025,1144037465621504206),(2026,5152341173534926836468239774138518),(2033,508967237542551600),(2036,436896997912944708),(2051,1783478785128718412),(2054,508967235126427693),(2059,120960574890117),(2061,963883583378350217),(2066,9076870068535266394247),(2068,3800484190580187258921),(2085,572008833883758630),(2086,70126220505421030774784055),(2087,4685936913316963606569),(2088,124807321936022),(2089,1315079681447624741),(2091,1842007985816510510),(2093,3173087706696638316548),(2097,118210252169382),(2102,69827377856572),(2103,4686036006804967137335),(2106,6241656894),(2111,572024229798355023),(2112,563005484866117705),(2113,37936372719621),(2114,1819489987276906528),(2116,69826370871355),(2119,283753167957860360),(2121,508942496182009897),(2124,68726724976693),(2125,222105711386670),(2132,30829748429675369062522886),(2136,1819524072808636460),(2137,572019281995808830),(2143,116011228913830),(2146,56630687752199),(2149,7969898772232433369169),(2150,436884902143926289),(2151,68726725025851),(2158,4362584112),(2164,139103053717710),(2166,572025877991931983),(2169,68725584339004),(2180,1031444175731146949),(2185,69825095983126),(2199,66498890031566697129222185),(2200,3221561349),(2201,1040437629076996246),(2204,15100813328),(2207,454896551404675113),(2208,69825297080375),(2212,9335137994714801275044),(2217,13429788191944442880044),(2220,68723436593188),(2223,29688357502980),(2227,563000536124137532),(2234,1067474072463122637),(2237,62126769553449),(2244,495452590168531017),(2246,633902376145341804362129260566),(2251,508966136890007593),(2253,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c7298cf91359 0x1cec6938261014e 0x384006861900ba 0x13fc52f84f31cb6) (w 0xec01084bd0d9a 0x3c7c006404b8096 0x13f46388e5b01c2 0x8425e86cd0096)) (q (w 0x238a025c84701d6 0xdc4520888f0062 0x13fc52f8a95074a 0x1b9c01d86cd0042) (w 0x1a44274031909e 0x8405f80310042 0xc60108a731082 0x13f427780c1109d))) (q (q (w 0x8425e86cd0062 0x211c025801d01fe 0x12e79288908063 0x35402581171229) (w 0x12e010803110c6 0x1864445812f0455 0x12f45fd8b3d001a 0x2c202ec6f309f6)) (q (w 0x24e44f081410346 0x13ec41f84c908b2 0x4f43668269074a 0x12c02e891514c6) (w 0xc4010886301aa 0x1ba44d640698076 0x1a439e835b02ca 0x12c02e89150622)))) (q (q (q (w 0x13ec25e84f70d9a 0x84018886301aa 0x31c08f404b8076 0x3202ec84f03e6) (w 0x20c459e81330152 0xf9c02c805d181e 0x14bc43180d509ee 0x2a341b8845508c2)) (q (w 0x105c4a78f25074a 0x12c26985511ca2 0x13ec366826917f6 0xec0188021097a) (w 0x8401884f71082 0x13fc010403181d6 0x12f472880208077 0x161c2c284170042))) (q (q (w 0x211a018c03b0062 0x1d4080403b81da 0x13fc09281b10097 0x12f427f8e5080bb) (w 0x8a403d849880d3 0x2a60188850814f 0x230a058c0cf1185 0x118c2ff40b78a82)) (q (w 0x13b44cf86c509f2 0xf2436880e70316 0x18a458f85ce817b 0x213a05fc3f70316) (w 0x84c39040c19e02 0x11ec22740c7863e 0x3a4428f87b881b3 0x19741d48ac881d7))))) (q (q (q (q (w 0x5dc0d540f5a0fe 0xe24584405380a6 0x20040a08d090f96 0xb943bc9159177a) (w 0x1b640e582732132 0x342a08bc5330a86 0xfc42ea411f8412 0x4b610c81988243)) (q (w 0x4be2bd857f13e9 0xf240068ee3075d 0x10e41e38b1f0bee 0xfc436a85b70316) (w 0x3ec07085ce827f 0x1d144b0414b8202 0x8343b08216829f 0xbdc3d14151863e))) (q (q (w 0x284c5dd415585ca 0x115c1904159871a 0x65460884b31d92 0xf0c368850501ce) (w 0xfcc0ac41659d2a 0x5de2e780fc82b3 0x9c406280cb17ed 0x24e334809282f7)) (q (w 0x141424683bd0a51 0x64e2818e788313 0x6560b8833f0359 0x4be2bf8b39025d) (w 0x67600680e51c9d 0x20620cfc12f14e5 0x2fa40e341a185d6 0x16dc09041a3837e)))) (q (q (q (w 0x17da0d2c61f0243 0x6be2db818b07e2 0x1a4c511865513dd 0x9ac05641b18d2a) (w 0xad4055853c815b 0x2ae36983f70316 0x2e1a0dac3b90c61 0x134436185d90372)) (q (w 0x317c21d82c92212 0x6de12c813511fa 0x225206fc0df0b9d 0x6e6450889f0c96) (w 0x22820e0c09d11bd 0x4cc02541c985fe 0x215c33687d28097 0x7862c8849a8397))) (q (q (w 0x7a62b3856b0b2d 0x41b20e0c1c11165 0x84c0a841a5834a 0x774806415184e2) (w 0x6be36981ae83bb 0x7b6119908f0461 0x23920fbc0311089 0x12e47cd41f997fe)) (q (w 0xeb48c6890283ff 0x10b46908076840f 0x21e203bc47b047a 0x334469e42098a66) (w 0xa1c3e48c95079a 0x543ef87db0362 0x3c9442741b187d2 0x84e1b6883e841b)))))) (q (q (q (q (q (w 0x54406386df10dd 0x88446040bb8176 0x121400d88ec818f 0x2e9c1f3415189b6) (w 0xd3210bc2870fbe 0x42a416e82cb021a 0xc642e680330176 0x267205dc27113a6)) (q (w 0x30a425d80d72226 0x41b44f686270282 0xbe45e386d904e2 0x3f14020410d88a6) (w 0x29d40e78a3703da 0x7fc27440418db2 0x3b541ef915f09ce 0x11bc23b820b035a))) (q (q (w 0x1ee450e80eb0656 0x2075c2452262 0x32fc54c8867016a 0x114c3c486531cda) (w 0x211205ac3ad000a 0xc444941418152 0x1b1455e41cf910e 0x10c40df801f078e)) (q (w 0x7e0c583f704ce 0x6fe47380311191 0x7b639f8a6905a5 0x7fe47680311199) (w 0x41b2105c18b14b1 0x226210cc2f70c5e 0x233a10dc8a50062 0x7e1fb817f003e)))) (q (q (q (w 0x1f6a0bfc2051121 0x466c6018d411936 0x115c7a142058256 0xf240b586a314c6) (w 0x87e36883530cd2 0x88617489af1cf9 0x302400c801107c9 0xb1c3d183b9088e)) (q (w 0x1b6442d91410fe6 0x1b647e2832c8023 0x8c62d985c6844b 0xdf41c1818119c9) (w 0x23ba11bc789075a 0x1aa41d08f87089a 0x2240a3841d0d4e 0x43144f680d71e1a))) (q (q (w 0x35e17b83ad04e2 0xd2c3aa81270495 0x3b840ea8bfd1dba 0x43146c28939002e) (w 0x41d20a3c2ed04e2 0x1e2448d87db2162 0xbb41d6838306fa 0x150c8b383e28487)) (q (w 0x2b944f9424788ea 0x21fc04442498db2 0x2261d6827101ae 0x310a06bc3491569) (w 0x30241f14117822e 0x7946848371088e 0x246c30f84270a76 0x79634182f9059e))))) (q (q (q (q (w 0x93c18a84270449 0x8960ef906d1236 0x124437481cb03dd 0x72e39c8a710c02) (w 0x145f581170f4d 0x1640ca877c822f 0x2be1be8a9f015e 0x2bc0a191590e01)) (q (w 0xe0c1be87db022e 0x2be1d680050f12 0x366c3bd8877195d 0x1ea43e683ad000a) (w 0x45c17c8246822f 0x3ce457e4117875a 0x16454f4195964e 0x2bc11884110492))) (q (q (w 0x143c4838306fa 0x5344f640af875a 0x8c677d8ccc829b 0x9264708031118d) (w 0x92e465803111d5 0x502126c0210909 0xc445a4253800a 0x84461425b9152)) (q (w 0x9862a186fc84bf 0x9962b583dd0b35 0x3662134ca571e05 0x8a404e8c751af2) (w 0xa06010885084d7 0xa162b9883521d9 0x50c4898cb10049 0x3abc5b988168513)))) (q (q (q (w 0x1ce283822900e6 0x2bb47bc8cf51e95 0x38c51c83d2853b 0x211c46580ab1382) (w 0x6bc295835908be 0x4ec0d240e38da6 0xa9613882ed051a 0x1d1479e849306dd)) (q (w 0x158c71b42b184ce 0x341cb80f0856f 0xbf425e81d71636 0x135c1a4850302b6) (w 0xdba078c6d10b6e 0x99c3a28f3d1406 0xaf468d883e857b 0xb1601886d109ae))) (q (q (w 0x56c09b857b025d 0x7b406788c0826f 0x194442f40f181e2 0xcc0b589590bee) (w 0x7b618c82211412 0x223c47481051142 0xc42db80f10496 0x4d40a740f18da2)) (q (w 0xdbc0b482ac829f 0x5a613387450b12 0x8861fb807b09d5 0xab605f8d1b1079) (w 0xb1e05f80cf1109 0xce18c803302f5 0x70c7a382db02f9 0x83401982c682f7))))))) (q (q (q (q (q (q (w 0xdba0bec0a9055a 0x99c3a282bd0516 0x20fc05fc0bf0062 0x33c063428b8de6) (w 0x5f60be828b041a 0x83603d83fb0461 0x212c422817d1099 0x30dc424417d908e)) (q (w 0x2c7c0bb423185da 0x5de281818b01ce 0x20f2106cee50419 0x2114425817782ee) (w 0xa2c05d88408517 0x5f44258231041a 0x41442740bb908a 0x2ec671883f0463))) (q (q (w 0x2114054817d108a 0x5f61768c368177 0x6f41e781530019 0x19fc2e7825910ea) (w 0x418c58f91330d8a 0x39c06d80bd09da 0x211a05ec0310316 0x160c15b40bb8176)) (q (w 0xab442640db8922 0x228416288808517 0x2fc42642ad8b6e 0x3c4379828b055a) (w 0x2ec1f880e3071e 0xc44258851108a 0xc1c340bf908a 0x5c090864d03b2)))) (q (q (q (w 0xbb41cb89ed0276 0x9c428485bb0de6 0xc40f681768007 0x38e2db86d107e2) (w 0x20fa078cad11085 0x2fc341884501c6 0x4dc07882310176 0x2a442588450176)) (q (w 0x2aa05dc847108a 0x2441e80bf9382 0x42fc269400980e6 0x86411240738316) (w 0x14bc039888b1106 0x24343891b0622 0x2ec423850905da 0x213405d801b109e))) (q (q (w 0x2605d80051086 0x21449582f915dd 0x5844e088a300de 0x142400d818b0156) (w 0x2202039c3f7108e 0x1c4c423807302d2 0x223c0b088a080e7 0x10c2039c84700e6)) (q (w 0xfdc0c580ab01be 0x1cc45f875d0ec6 0x2ec00284db0012 0x6c68d884e8013) (w 0xcc441f40738176 0xbc27087ec8157 0x447e2837506fa 0x9c43cf8797100e))))) (q (q (q (q (w 0x465e486d910b6 0xb9416581151885 0x2ec44e88950022 0x5a445180ab0012) (w 0x1c4c42383f700e6 0x213405d801b0012 0x2605d80051086 0x20f4008c161107d)) (q (w 0x212430e884e805f 0x210c00480bb0036 0x2142004c0bb000a 0x2efc20b4073866e) (w 0x1ec5af80a7077e 0x2ae002825f0a12 0x35e418486c31359 0x21445d986cb0cce))) (q (q (w 0x142426d83f70156 0x14004825f0036 0x2ae42680bb108e 0x213c4248b9d1081) (w 0x33442740e3903a 0x142400d80ab1092 0x211c002800904be 0x5a445240ab8176)) (q (w 0x1ce42d5883e81e3 0x3c6002825f01e2 0x54408ac2f90e35 0x97c28488e111d6) (w 0x228a09bc847000a 0x456284889d022a 0x1cf409a830506dd 0x212438d884e82a3)))) (q (q (q (w 0x213408a815105b6 0x142405580f1026e 0x14004825f0036 0x2fa004c0bb108e) (w 0xa9442740ab82b6 0x2ec00d80ab107a 0x8740e240ab8012 0x14ac2f1845f2036)) (q (w 0xfc4369818b035e 0xddc44740bf8b6e 0xddc47440f1813a 0x2ac05f80f1054a) (w 0x2404e801b09b6 0x20fa055c7130176 0x2400d82fd0562 0x2ae05580bb108e))) (q (q (w 0x27405583771099 0x25e2055c0bb0012 0x214406dc73901b6 0xe405f40f187e2) (w 0x2ac078883d0073 0x136c004809d108e 0x3c400140bf8176 0x211c00480ab017e)) (q (w 0xe05d801b109e 0xbf406d82b11149 0x11c2fd40db87e2 0x5ac1aa4047831a) (w 0x3ec06a804714c6 0x16dc1f888a50d96 0x19d2023c09d0a12 0x3c636585831322)))))) (q (q (q (q (q (w 0x22d44758adb106d 0x134c2a8841701e2 0x173c03a83710982 0xe5c7d889e5009a) (w 0x2fc49f80470ac2 0x2ac00180db0072 0x136c00d809d0a12 0x16dc1f880bb108e)) (q (w 0x2ec00288430012 0x29c409826a8007 0xc42540098a12 0x100c1c980988007) (w 0x21141fd83c30816 0x39c34c80fc808f 0x13fc25e8b1b107a 0xe205dc8450157))) (q (q (w 0x2ec26d883d00e6 0xe4105883c8073 0x2ec2ee800307e2 0x1d43058d428073) (w 0x38c176847b0572 0x213c4208849109a 0xc41e80730316 0xe405d801b0bba)) (q (w 0x8640be822480e7 0x222c441817f05da 0xe4039856d0bb6 0x2ec2ee800309b6) (w 0x4941168b6c8073 0x20f40c58101038a 0xe41fd807b0a16 0x1ce51980028073)))) (q (q (q (w 0x177400d80bb909e 0x36e0a08039017f 0x38e27f84bd1641 0xe42ee81a10005) (w 0x336c0a0403981b6 0x3c601c883e81b7 0x45623e805507d5 0x36c2ee80730281)) (q (w 0x20f40d9885080e7 0x36e26d807301e2 0x7c467813f0179 0x36c0e7821b006e) (w 0x213a00fc03900e6 0x3c0400f40379466 0x224201cc5dd0006 0x15b405f80390bb6))) (q (q (w 0x7c2ee80030036 0x26b2039c845003f 0xfdc3a08f6f043e 0x211427f84bd04ce) (w 0xe442780f1003e 0x14bc540859c8073 0x17405ec84109a6 0xe403984ff097a)) (q (w 0x7c02385dd0006 0x7c0558072803f 0x76c0a6401f89ca 0x1e3c82b89ed06a2) (w 0x11d40f49007081e 0x9c46c2847b0b26 0x80201cc5670ad6 0x241421081e10b66))))) (q (q (q (q (w 0x15ac01c84df07c6 0xe61d682711b0a 0xf7423d84751649 0x462401584b909be) (w 0x22cc6c2803911de 0x7c51981f91146 0xae00d82710992 0x3b845c581d520e9)) (q (w 0x361404490c5028e 0x24e400b82ed04e2 0x213c001883f1082 0xda015c02b0036) (w 0x6dc45640398036 0x2240a4852f116a 0x2cc00b89e31e1a 0xc3c2e789ed0576))) (q (q (w 0xda47d8825905b6 0x9c448a83111e7a 0x142407d80d50036 0xc441034047826a) (w 0x11c47688b3122a 0x142407d80d50ac2 0xe40018847026a 0x211414c801b0056)) (q (w 0x9a464684c28057 0x314092811901f6 0x3b740ed84828073 0x5c062803906a2) (w 0xbb4285827113da 0xac00d80bb107e 0x211a00bc01b109e 0x5c01580398662)))) (q (q (q (w 0x5e422801b006e 0xae08080df01f5 0x4ec3fd8e410379 0x1441f34037851a) (w 0x20140628371188e 0x14600f884a808f 0xdc15786b1057d 0x286c1a6822d0622)) (q (w 0x5ac41e802b024a 0xeb428482ed15d2 0xcac1618046806f 0xd3465a8849103a) (w 0x12c01581250f4a 0xbb41d68037107a 0x3fc42388410a12 0x213c00b883f00a2))) (q (q (w 0x5c41e40378036 0x260048850808f 0x2442680cd148d 0x142c025809d0036) (w 0xdc41f80ed108e 0x3ecc418400999b6 0xf444564037915e 0x5ac0fa8195038e)) (q (w 0x99c76089430c06 0xccc3b280810b9e 0x1ce367873b003e 0x1cc06a82071081) (w 0x1cec04a851b006e 0x2144133801f0666 0x11c0b088470036 0x3afc21b40378012)))))))) (q (q (q (q (q (q (q (w 0x2a642b286ad0ca2 0x21041d68903160a 0x1ce028833301aa 0x71c30a839d0051) (w 0x60c828825902a6 0xccc2e7800d00e6 0xa600f86110102 0x29040d8862700f9)) (q (w 0xeb4104847b09c6 0xa447388b511d6 0x211c264801f006e 0x213c004804702c2) (w 0xf5c86540298036 0x405c29789fb0b3a 0x1844040800d0726 0x584423807b003e))) (q (q (w 0xde285802b024a 0xdc7df8129106d 0x142c01581310036 0xa441e8161108e) (w 0x6c4278009002e 0x5e7808009908a 0x2254014c089046d 0xc4d580379102)) (q (w 0x90c6038962808f 0xbb4023888320da 0x2400b8003006e 0x1eda00bc01b109e) (w 0xdf43d987970f12 0x220c4a483ad0cba 0x7c2b68a33111a 0xbc0148840806f)))) (q (q (q (w 0x2401b8003108e 0x6c42780170682 0x244d5883e802f 0x28cc41e4029907a) (w 0x213c00b80290072 0x37e442040178036 0x207411f82428053 0x12c00883511082)) (q (w 0x142401582f9024a 0x240288029108e 0x49404d4029802e 0x211a017c50b0056) (w 0xa4004802f0022 0x14ec6554011802e 0x8d411f83150c5a 0xd441a6906d1236))) (q (q (w 0x4440e88490db2 0xc423804b05f2 0x2740158125005e 0x5c00480290a16) (w 0x2e5c422801b109e 0x20f2004c0a90007 0xcc41f40119356 0x20f400184db0012)) (q (w 0x5e26d80328013 0xa627280970005 0x305440e80751441 0x1674085846b08fa) (w 0x2f429782670e82 0x21042698a8d00ba 0x139427f84bd109e 0x2400180310052))))) (q (q (q (q (w 0xa600180a91e02 0xae4278105108d 0xa017c503108d 0xc01789310296) (w 0x3f2004c0090052 0xbe282802980f6 0x39c014403381ce 0x2022014c0030012)) (q (w 0x7c01484e50b5a 0x1392004c0090006 0xc004801f89fe 0xffc22b8fd28007) (w 0xf0c6348393202e 0x20fc00b883c8013 0x134a00bc4db0282 0x12f401880299fa6))) (q (q (w 0x1b5407384bd1c9e 0x7c272801714e6 0x46008884e802f 0x212407389bf033d) (w 0x246c421852f225e 0x4436a884f019e 0xc00b850305d6 0xde24780028023)) (q (w 0x5c0088f2509c9 0x4641f84db0282 0x1c40068e9501d1 0x26200bc6d50006) (w 0x274272403980e2 0x12e4b58002808f 0xa023c047107a 0x212a028c653053a)))) (q (q (q (w 0x330c1d14047808e 0x12cc56f846304aa 0x1c072840b1aee 0x1761e186d10a0a) (w 0x3a54006800909c9 0xc4282805d0072 0x271c4b64009808e 0x4400481350e8a)) (q (w 0x1414028884a8073 0x213c36c8039109a 0x20f40088009020a 0x3201cc4db0282) (w 0x3a54282881518a2 0x213a023cee51df6 0xc841b888491016 0x1414023884d06f6))) (q (q (w 0x4408280030062 0x2401c8ee51df6 0x2e7c00b80828013 0xa6428284bd0122) (w 0x211a00bc0e70022 0xc2c42540398182 0x14141ec80390016 0xc400480e70022)) (q (w 0x4409a89348017 0xc400580b08073 0x5940048039002e 0x2601880090072) (w 0x1ad435d80c31601 0x162c30c8613001a 0xc7bc804b01aa 0x3dbc25e81050062)))))) (q (q (q (q (q (w 0x212c00480110e82 0x2642784e509fe 0x44780814f108d 0x136c0a084e50012) (w 0x212c028884c8013 0x136c0a0801f0012 0xa40714009907a 0x12f436880311c9e)) (q (w 0x1aa005c4ff0012 0x5cc30c88490286 0x3540708a63001a 0x12f458d80030016) (w 0x2e2c784ff0012 0x5e005802b0021 0x21245a381911099 0x211c4df812f082e))) (q (q (w 0xc72780e31262 0x13fc00486d10022 0x7e00b800b097a 0x64443287451099) (w 0x18645738849082e 0x211c0068135129e 0xc008801f01c2 0x13fc00484bd1636)) (q (w 0x20f427280170016 0x29cc72780288013 0x39c36a84ff097a 0x24018858f09ca) (w 0x140c07d400b908e 0x39c008800b026a 0x336c42240098012 0x2262008c0090017)))) (q (q (q (w 0x5e0a080091356 0xc4c4f680c50765 0xc02182ed062e 0x20f40088017107e) (w 0x7e0048844802f 0x343a014c3571091 0x2144420884b0d96 0x640b585c90b62)) (q (w 0x265c61f83b913f2 0x34cc89f8bdf02aa 0x4f413880290286 0xd0400f8f010006) (w 0x454631402b909a 0x265c1dc80192262 0x4f413882e502aa 0x50c89f8bdf0006))) (q (q (w 0x165200cc2710006 0x18cc20f824709c2 0x1d7c1c2880314c6 0x1f406280cb1886) (w 0xac00c854705f2 0xc13885bd027a 0x661a0801f1e02 0xc00c80770051)) (q (w 0x12047d2808e8057 0x34840b68bdf035a 0xc13885bd0466 0x157c5fe8cbc8073) (w 0xac0a18ad71e3a 0xd0400c80770072 0x3c0400182710b7a 0xb8c0144019803e))))) (q (q (q (q (w 0x85a015c3410006 0x26cc29d854f193e 0x1ac06280cb1236 0xc13885bd05f2) (w 0xd04264802b05c6 0x644238509026a 0x432015c01f0006 0x64409e8029046e)) (q (w 0xac42385090006 0x1442015c01f0032 0x4d43a28851159a 0x64423884d0a12) (w 0xae00880170056 0xe645a809d11c1 0x32da021c7551361 0x106c1d380430c4e))) (q (q (w 0x32c4d9875f0f9a 0xa417c806b018a 0x7c2de81350992 0xc015819104e2) (w 0x5c00c88470a12 0x5e272883d0022 0x257a00cc131053d 0x1ce425488130266)) (q (w 0x257c2be84168057 0x1442023c739159a 0x9cc5d0404b944e 0x945de84090d5e) (w 0x2db40e0822f0286 0x7ec175812b01da 0x7c00d8003000a 0x20c41ee8486804b)))) (q (q (q (w 0x33b42b281290b2a 0x1cec19980ad0e56 0xe436b84510d9e 0x3c044e4828904d2) (w 0x4417c854700fa 0xc0028017109a 0x48a028c025003e 0x1dac2c9810300fe)) (q (w 0xccc3f087690f0a 0x8cc625840f0d9e 0xe436b86a70db6 0x292406580c50c4e) (w 0x11442388c430722 0x1f478089c9010e 0x4419182f90a8e 0x1400b802500a2))) (q (q (w 0x9600f88470006 0x1d7c5de83891ded 0x1f2406580c504e6 0x8bc20787df0efa) (w 0x2db48cd8c191576 0x140fd82eb0256 0x9400f88470006 0x45c0b885ea80a3)) (q (w 0x37fc44f806b875a 0x310c13480251142 0x2724353807d0c3e 0x244c44e892f0276) (w 0xc17c88470a8e 0x14400f801b1146 0x8cc76a804280e3 0x21c23886270ec2))))))) (q (q (q (q (q (q (w 0x314038804388f6 0xbe42a3807d0196 0x211c00d80031146 0x1460288025003e) (w 0x20c40ca8171022d 0x20dc6ff873b0666 0x3c040288017105e 0xbe448980251f66)) (q (w 0x1f430f8c4304d2 0x211c2a3892f0276 0x1c600f80030022 0x1ae001806b003d) (w 0x1ce4708dff11cd 0x1c4039873b0159 0x187c7808051002e 0x1ac497813b00fa))) (q (q (w 0x9a462189c90d4e 0xc17c85471226 0x1c642380250022 0xe744e08965031d) (w 0x16dc09883330bb2 0x238c46e883311d6 0x5c028806b00e2 0x244c0128fb31e02)) (q (w 0x187c621826905f2 0x4ec4e486a700fa 0x444238547125e 0x32c06280430006) (w 0x4417c854700fa 0x7c0018847004a 0x30646698d9a804b 0x246c127854f0232)))) (q (q (q (w 0x10e17c8003059e 0x94284822b0051 0x146001801105f2 0x93c46d83150add) (w 0x1ee417c82cf1236 0x2142035c003048a 0x94284822b0086 0x10e008800305f2)) (q (w 0xaa01bc0371039 0x10c01b802b8a12 0x7645504037804a 0x212c3a2828303ca) (w 0x8ac0288017107e 0xc17c80250a12 0xc0088051015e 0x2012021c037003e))) (q (q (w 0x23bc1f386b106e2 0x1440128509075a 0x2142038c2f9003e 0x142411588490086) (w 0xc00882f9004a 0x201443685a48087 0x1c41b8846b0aca 0xeb402c83e707d2)) (q (w 0x1424001889f104a 0xbe400f8051004a 0x142409a804a80b3 0x72c02c404b8e72) (w 0x1ce4015804b113a 0x5c00480370086 0x1424115805107b2 0xc00882f9004a))))) (q (q (q (q (w 0x310c0754009909a 0x942c780170532 0x1ac028801f0006 0x2fcc08c80090022) (w 0xc00882f90012 0x229400c8836806f 0x9d400040198a12 0x1f7c02087dd039a)) (q (w 0xa1405a86270a76 0xa6436c82cf1236 0x240288005002e 0xbe401285090456) (w 0xdc00f80030022 0x641cd883e8003 0x144001847f0002 0x9400b8009006e))) (q (q (w 0x22741cd88e08013 0x8ac01b80010012 0x94284801105f2 0x144218003002e) (w 0x2bec72e4001803e 0xe0008c5307a2 0x1982004c5650dc1 0x426c66f40118632)) (q (w 0x344c6018205002f 0x4ac014859d08ea 0x25fc874843f0a5e 0xc44288019909e) (w 0x742dd8003107e 0x672001c001109e 0x27462985fd130a 0x432784bd09fe)))) (q (q (q (w 0x236400888d2803f 0x35c001889b1112 0xc42aa8f2509fe 0x213c4bf90e9003e) (w 0x11ca001c001003a 0x963688b1b0792 0x6401c8aa711d5 0x66018897f0a5e)) (q (w 0x228423d82d90b39 0x25fc2978019112a 0x234a00cc001003a 0x222446c88d51706) (w 0x16ec00180191136 0x7c792809d003a 0x213c4bf90e9004a 0xc427f84bd0c9e))) (q (q (w 0x39c3cd40038002 0xc400180198daa 0x46c3a940038002 0x37401a87770472) (w 0xaa41d882770172 0x5d463f865f13a6 0xd618c8ba90cba 0xd3a001c0030015)) (q (w 0x2e102881901a2 0xc643f780d50c69 0x414740378ca6 0x10e00086b88083) (w 0x459681630dc5 0x41808d348097 0x342908e8e80a3 0x193c4c2809f082e)))))) (q (q (q (q (q (w 0x7c27f897f00d2 0x211400fc00118a6 0xf4462a830c80b3 0x6940dc406b8002) (w 0xb6c13f806b1cae 0x27457d82970526 0x462980030de6 0x11407e405980b2)) (q (w 0x7c40068023037a 0x135413f830d073a 0xa5c63e8293013e 0x314c00186f30a12) (w 0x16442380458002 0x1c6000801c80b3 0x1b6469f405980b2 0x2de2039c83f0006))) (q (q (w 0x23cc48d85650dc2 0x442203ac3190de6 0x2c6c0068523004a 0x193c54a84ff097a) (w 0x13fc4bf852f00ea 0x1f5c57740758006 0x20ac24881330b4e 0x142473685d31196)) (q (w 0x1de18c88f30aca 0x105c03b87d70dc9 0x22a42848c5d072e 0x1640018075118a) (w 0x1ce41f8073013a 0xa030c44700c1 0x9bc0b74075821e 0x342c0b689d3034e)))) (q (q (q (w 0x24a416d82e1023e 0x1b644ab904f03be 0x1a0c03bc0010632 0xe5c62e8417087e) (w 0x1a5203ec0030a12 0x39f40ae82e11346 0x15c432d8245069e 0x23cc4ab80770aca)) (q (w 0x1c4c379807d0e92 0xe5c62e8417087e 0xc03a88470a12 0x164039883f0632) (w 0x1ce17981de80b3 0x162030c06113ad 0xfc2eb405980e2 0xc37983f10242))) (q (q (w 0x213201fc00118a6 0x1bcc149827f00d6 0x746298afb052e 0xa1a03ac0010006) (w 0x137c12383e900aa 0x11ec1d684e31bce 0xd5c03a82091096 0xb6c42284c90b76)) (q (w 0xfc00f8045108e 0x74149827f00d6 0x2bec14b80030de6 0x1e0a02ac00118a6) (w 0x91a03ac6ff062e 0x201c40787b7042a 0x159c40f83170cc6 0x1a5c1d68b270ad6))))) (q (q (q (q (w 0x854130407782ea 0x1a7c30f86f90dee 0x65c36b8bc10406 0x199c21f84551722) (w 0x388433b81ef0d96 0x18046438a7104da 0x1dc42588510002 0x50426d809d0532)) (q (w 0x91a03bc6830006 0x198c40387b7093e 0x15ac2b3881f10ce 0x5d434b83ad164e) (w 0x27a42e8828e80fb 0x187c37c86f705b6 0x1e4436b8bc10d3e 0x117422a8b9106be))) (q (q (w 0x7bc3658667074a 0x1804538826d0cee 0x229403e889f190e 0x7414c868300ee) (w 0xc0a084db013a 0x28c0da40778002 0x2f443ef87db00ae 0x14bc7c6407d9fd2)) (q (w 0xa1c2b58471074e 0x465c313807d2106 0x91423d8209047a 0x1dc26485bb109a) (w 0x16402a814106ae 0x403640778006 0x214203bc07700db 0x14242e99139008e)))) (q (q (q (w 0x72c425407d8922 0x136c04e807d10a2 0x31742848397082e 0x1ce4686889e80fb) (w 0x1f445285830396 0x105c26d809d003a 0x462e8509072e 0x424c03a86fa80fb)) (q (w 0x3f1c2d3852f05e6 0xbcc8494075903a 0x11fc89c807480ff 0x10fc4288583109a) (w 0x31742848397082e 0x211c1ab807d0006 0x16402a814100ee 0x156000801d107e))) (q (q (w 0x19202cc001013d 0x19600085bb0d72 0x379c1238015050d 0x138c10483ad07d2) (w 0xfc447888d08f6 0x211c13f82db00d6 0x2ed4149829715f6 0x13242dd801d008a)) (q (w 0x462980030de6 0x5600f884500ca 0x73c2698b7515dd 0x7e00086f303e6) (w 0x20f400cc0010031 0xc602a88450062 0x2e8a01fc0551079 0xd3401c90b1192e))))))))) (q (q (q (q (q (q (q (w 0xb6c63982650446 0x22bc0af811d1736 0x11445fa89c105ce 0x16ec00e809d176a) (w 0xc13e82d70992 0x18201cc0150002 0x227c29785330a6a 0x15b4069891b1972)) (q (w 0x7436c8f4117d6 0x11600082e705b6 0x1b3c5cd80f71761 0x2fd40af804510a2) (w 0xb5c001801d176a 0x211c01c800104fa 0xc402a803f002a 0x18142978fc28063))) (q (q (w 0xb9c28482db0686 0xb5c01880010de6 0x15400a8003007e 0xaac50340038002) (w 0x167c12e401580be 0xf446298023038e 0x1bc0cd40318002 0x9ec4614039801a)) (q (w 0x16840188038807f 0xf44629809f130a 0x29425740318002 0x39420284f1008b) (w 0x56401c8049038e 0xe3c1f9807b18ce 0x14140008c53013e 0x1efc0c2855880ab)))) (q (q (q (w 0x401181c7010a 0x2140c3891e80bf 0x3401c806f0d02 0x17e000809f00be) (w 0x15a42a282df0211 0x143c2ce8fe3069a 0x11ec18c812b0e42 0x229c45f88851606)) (q (w 0x196095807880c3 0x4ac005406b9162 0x194005c31911c6 0x19618c8be700d6) (w 0x300c8cd847b1545 0x223c58a86530256 0x1946a3888d1106 0x19600185bb00c2))) (q (q (w 0x96c47580b7154d 0x17c1f8800300ca 0x2114629884f00aa 0x163c1a080310e96) (w 0x262c02240558002 0x2140248e0b080a 0x1ec6338039038e 0x314c04f838f07e6)) (q (w 0x52022c5050002 0x8ec47540158002 0x2a032c1cf037e 0x2dd45bc8b7b1e6a) (w 0x2e37986d91236 0x151c00580651185 0x15437985170006 0x163c4228031008a))))) (q (q (q (q (w 0xc4001800f0002 0xc6400488f28017 0x30c402e800c8013 0x430685b71d2a) (w 0x183400a8140801f 0xc6076884e802b 0x1f62022c0111095 0x324c1db80dd0efe)) (q (w 0xaa432e85df04f2 0x2ea401a8c7f13a6 0x421202ac31902ea 0x75a032c12b040a) (w 0x344c00b406f9a4a 0x4ac102919b1806 0x4ec6b6884a802f 0x213c29f80a1002a))) (q (q (w 0x3c42186830b76 0x5600180210b1e 0x344bd80e509e9 0x452435b86c3072a) (w 0x4282809f1756 0x26e402680fc80eb 0x212c28281750356 0x5403a813b02c6)) (q (w 0x163c0018021001e 0x502007c83d0002 0x22ba00ac68300aa 0x37fc00a81bf00ca) (w 0xd743ad40158c72 0x15412d805300ae 0x5d46b681ab0536 0x247c037404d9096)))) (q (q (q (w 0x13453483f90cd6 0x18e400a813b02be 0x3c00186830062 0x3d400b400f8002) (w 0x2c007883c802b 0xdec022400f908a 0x50400180210a0a 0x5e422800f0016)) (q (w 0x1aa022c0031085 0xc645f3804500ca 0x504007800b002e 0x212005c06d107a) (w 0x94448f400f830a 0x397401c8a9d0046 0x314c04f83d10f86 0x15b478b40178002))) (q (q (w 0x213c679803f009b 0x8462983d1002e 0xfe000800b0006 0xc64827904d0851) (w 0x213c4ee84290c02 0x136c001875d1cae 0xc26d803f049a 0xfcc030403f8016)) (q (w 0x213c002805f07e2 0x1340008c530006 0x136001802108d2 0x347c029c2450f89) (w 0x11a472b8319109e 0xfc3a5804d0e5e 0x841a0800b0b1e 0x743b1403f8006)))))) (q (q (q (q (q (w 0x2c000800309b6 0xc140400b807e 0x1360008296807f 0xa9c006826f1505) (w 0x15e00080d501ca 0x8c59b8ecf038d 0x5c04f8039109e 0xc642ee8c5307a2)) (q (w 0xc00e889704be 0x413c2ab40618002 0x140c00840658632 0x19442787d100d7) (w 0x2c45c825f00c2 0x4001801d112e 0x19ac1fc87d080c3 0x213c39f805103ae))) (q (q (w 0x1960008c870006 0x22f40328b3703bd 0x225c12f80610632 0xc45f88b9003a) (w 0xa4a00ec0010016 0x414840618002 0x1d6000827c80df 0xc0203bc00104fd)) (q (w 0x448f40798002 0x20600089e680fb 0x2e12041c0010879 0x45fa40858002) (w 0x2260008984810f 0xcf2047c00112ed 0x416b40918002 0x25e0008c60812b)))) (q (q (q (w 0x1bd204cc0011221 0x414a409b8002 0x27e0008360813b 0x55a050c00118a5) (w 0x41a140a38002 0xf6000803c814b 0xb9a055c0010375 0x434040ad8002)) (q (w 0x2c600080f6815f 0x145a059c00120a5 0x42d040b58002 0x13e000804e816f) (w 0xe2000c001041d 0x28402c83f312b6 0x1f4011800e8173 0x28402c804d0072))) (q (q (w 0x2ee18c9074801f 0x5ac0de822d21b9 0x15947b540bd8632 0xa8c82580570d5e) (w 0x28402c8319017a 0x140c00780ab0392 0x2c422801711aa 0x74002884f0bba)) (q (w 0x5e2828010801f 0x5c03580351155 0x2c00e8005108a 0x3e038883f001e) (w 0x3e00782530039 0x10416d80a105dd 0x8c0e3825d00ee 0x2842ee80590072))))) (q (q (q (q (w 0x5e00e800f07a2 0x2a2011c00b108d 0xd603685030022 0x19744e9892907f9) (w 0x1b6418c8ba90cbe 0x8400284850ec6 0xd4001807102ea 0x7400780170046)) (q (w 0x1ac413b8b48802f 0x274c18d84471252 0x1b640ba8c7f0632 0x41b48798a64806b) (w 0x331a01ccc9d042a 0xdf47d385e50112 0x197c7e889290072 0xc6447989570aca))) (q (q (w 0x2e4458824b0db2 0x23542ee85bb09b6 0x28403888a10016 0x3c00e8005108a) (w 0xd44754039802e 0x228400185bb0042 0x3c00b803900e2 0x194425400f803a)) (q (w 0x68c11684dc802f 0x13405b8b2b11ce 0x1bcc05083d10112 0xbc4079403580e2) (w 0x77c479895705c2 0x1bcc5bc81de8073 0x80c0cb40578632 0x19442fb90250072)))) (q (q (q (w 0x16dc30086d112ae 0x8401a831900ae 0x3c01180170006 0x20fc00e80050282) (w 0x74002884500e2 0x17c381804c801f 0x5e050812107e2 0x1c7c20b86d71c95)) (q (w 0x767c985650af6 0x2e5a007c00f1099 0x3c41e40358006 0x140c01b88bc801f) (w 0x136001800f0046 0x8c00180c7002e 0x2e40114003909e 0x225449e803680af))) (q (q (w 0x454c266405989b6 0x11dc1b987ff0d1a 0xea40bc877d0eb2 0x42cc2e086a90dbe) (w 0x217c18c82411212 0x16ec02c82130ca6 0x213c02b802305fe 0x212c0058003001e)) (q (w 0x132001c84f002e 0x1c441f86d90d1e 0xc37980b50006 0x212a001c00f0d06) (w 0xc6486e400b806e 0x1b4001800f048a 0xe41e803f006a 0x10ac041400f8086))))))) (q (q (q (q (q (q (w 0x2c4281803d148a 0x1b5403a80871382 0x5e39f80510006 0x1a4c5a281dd0225) (w 0x16ec5f98d132112 0x3c0018245023a 0x18c09c40238ca6 0x14140068a451582)) (q (w 0x1b5403a80870162 0x21341a0860d0006 0x211c00a8840806b 0x2544258035001e) (w 0x5a00ac03f0006 0x7201ac84f0682 0x3403e8f090326 0x2c401e8a450622))) (q (q (w 0xd0403a80870002 0xd447480030daa 0x5c0ff401d802a 0x5426d83410496) (w 0x8c4254015803a 0xfc00a8003012a 0x16ec17980c8802b 0x344c6698c730db2)) (q (w 0x3c001811d008a 0x6a41888000802f 0xc36a8017048a 0x211400a803f001e) (w 0x560028044801f 0x213a007c83f001e 0x3c025806f0fee 0x1140018075108a)))) (q (q (q (w 0x232001c03f002a 0x4e40cc812d03a2 0x3e56080671282 0x74c16881670139) (w 0xc4bf80850a4a 0xf2c232800e802b 0x123400a800d01ca 0x27a007c0691ab2)) (q (w 0x1aec09c8041092a 0x1c74c861301f2 0x34c434e8a95004e 0x25fc2aa90e9001e) (w 0x89a003c003097a 0x1c1c09c8671092a 0x40403e80790e0a 0x6246988097015e))) (q (q (w 0xc4bf90e9097a 0x40424a8138802b 0x3a6404d8097013e 0x1c00780e51a62) (w 0x25fc2aa90e9002a 0x2d32003c003097a 0x20fc4bf800f8a5e 0x98c09c4015909e)) (q (w 0x1c1c08084570d42 0x26c04b8a8500f2 0x9433483c9009e 0x43a400386d11636) (w 0x12f44bf84ff002a 0x16a003c845109a 0x1c42140158c0e 0x8145c78e9c800f))))) (q (q (q (q (w 0x6200bc3190256 0x28c03040198e26 0x211400c8006803b 0x346ac8840800f) (w 0x183c011c0e501c2 0x14bc16c8a1109fe 0x2f94425402592fe 0x3f5407140278052)) (q (w 0x13fc4bf84bd0da2 0xa4013883c8053 0x8c00380250e26 0x1594542884a8047) (w 0x29046fe80d9074a 0x9429783710046 0x210c003897f152a 0x6441f8847108a))) (q (q (w 0x23c0454007908a 0xc03d8505015e 0x9616d88188047 0x2102011c2290045) (w 0x940118017802e 0x5400b40238992 0x433402a881d1096 0x213441e83190046)) (q (w 0x1dd43c54007800e 0x12dc0f380b316c6 0x13344fe89170d62 0x322c648401586f2) (w 0x1c4234023a102 0x141402e800a800f 0x23c00680170e26 0x14a005c025015e)))) (q (q (q (w 0x20f4003800b0632 0x2122003c83f108e 0x1b54048400b8006 0x1e422800701ce) (w 0x1a00bc0a30019 0x188c4fe400780e2 0xf04006402586fe 0x14a426989c5028a)) (q (w 0x3628580a7202e 0x1a013ca17082d 0x336c0034029821e 0xa400380051086) (w 0xa63638d30800f 0x105a003c007108d 0x78c0e1403582f6 0x3e4c20b8baf0b5e))) (q (q (w 0x1240708016807f 0x8a403d802f078a 0x5e28184a30a52 0xc64003858f0aad) (w 0xc6442e884f00e6 0x1574427402f800e 0x12f427d801e8083 0x3c052401f910e)) (q (w 0xbc020801f0a12 0x2ec00a400f800e 0xa6400b88431082 0xd200ac0070632) (w 0x5412b809307ee 0x1c281884d0e7e 0x56427800b001e 0x95c4258093007d)))))) (q (q (q (q (q (w 0x4442685030e7e 0x5418c80070a06 0x20f2008c845109e 0x4642280110032) (w 0x210200ac221002d 0x5400588430132 0x8a00ac0070532 0x1b5415988410622)) (q (w 0x39c42180750066 0x54003858f107a 0x2114008800f0016 0x545a588be802b) (w 0x416a007c011001e 0x69c4e98013005a 0x444117816d035a 0x4418c80090072))) (q (q (w 0x17742f440098016 0xc4447980390aca 0x344c000803d056a 0x1d408e86d501ce) (w 0x2441e80070a06 0x3c00880070a06 0x1992000c06d108a 0x77c09281270302)) (q (w 0x1b644948957069a 0x210c427850905e6 0x1c0028319020e 0x216442740098002) (w 0x6c28480a5015a 0x2441e8843000e 0x60368001000a 0x32004c0270a51)))) (q (q (q (w 0x141c251807b0b46 0x128c62e82110012 0x2600185070452 0xc64003917b0419) (w 0x15d447d400d8002 0x9469184cd0cb2 0x21041bc80bb1a5e 0x210c01b884b001a)) (q (w 0x20f479285030632 0x1c2c78849108a 0x36001884f0002 0x23cc48d8b670699) (w 0x1f5c2ad400f800e 0x2de2008c8c70c42 0x1c28180af18ee 0x29fc8cb401385b6))) (q (q (w 0x4c122834f02ba 0x41bc00788f30aca 0x140c18c86f30002 0x1bcc3a48003000e) (w 0x1c4c1a080010d06 0x400686f30022 0x3e00187130682 0xb8417885371109)) (q (w 0x41b400f865b0cb2 0x1c5078a07197e 0xc00680010d06 0x64422400d801e) (w 0x1e0038213001a 0x600583b50001 0x600084cb000e 0x213c00d80078282))))) (q (q (q (q (w 0x1bc0578028801b 0x34140400f8006 0x442840118002 0x4040f5884c8027) (w 0x141c379807b0012 0x257422689028013 0xb0478d8bed0542 0xac40e8127136e)) (q (w 0x214416d871b109a 0x3e1c5748509001e 0x210400083ad0b66 0x4407688470012) (w 0x2c003800504be 0x45d2002c83d0002 0xc20981fd183e 0x270422d80908013))) (q (q (w 0xd040008075003a 0xfec74d4005800a 0x317420b8efb1096 0xec285807b0422) (w 0x8400d884f000a 0x1a6a008c013000e 0x1ce41fb8667175e 0x2124425871b109a)) (q (w 0x142462e800f0012 0x8400d884f05e6 0x1407688470006 0x1c00d884f0022) (w 0x1c441f80130042 0x26000825e800b 0x2400680ff108d 0x6c018400d80e2)))) (q (q (q (w 0x3e009884703ee 0x11c0028b992271 0x213c62e8509175e 0x4c00480070036) (w 0x1e426806d001a 0x36000800f04bd 0x3e00187351729 0x141c00582f30e35)) (q (w 0x1a0c283800f109e 0x2104009800d000e 0xc12440098012 0x217442740038002) (w 0xdc465488e6801f 0x233c2848a8d01de 0x7dc000800304be 0x97c00780030c42))) (q (q (w 0xe0008007001a 0x1c6c17885f900fd 0x26d43f890cf0a12 0x1481482450c42) (w 0x2dd438d4011801e 0x3c37980110a12 0x2400380030016 0xe000825f001a)) (q (w 0x213c39a80811349 0x2429a80048013 0x97c00680070026 0x132403680010006) (w 0x401080128003 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  intro h10 h14 h15 h28 h44 h52 h58 h59 h60 h64 h76 h79 h92 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1128,Z1867,Z2674⟩,⟨⟨Z285,Z4050,Z285,Z285⟩,(R u121 Z1271 121),Z2031,(R Z2858 u117 117)⟩,⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z1533,Z2254,Z3193⟩,⟨(R Z962 u17 17),Z1730,Z2414,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3901,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R u37 Z1910 37),Z2764⟩,⟨⟨(R Z376 u136 136),Z4075,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1358,Z2053,Z2909⟩,⟨(R u14 (R u10 Z690 10) 14),(R Z1574 u15 15),(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z990,(R Z1761 u97 97),Z2476,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3969 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1197,(R u37 Z1959 37),Z2794⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1456 21),(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨Z897,Z1606,(R u14 Z2342 14),Z3305⟩,⟨Z1038,Z1798,Z2551,Z3611⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4026,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1223,(R u101 Z1997 101),(R Z2829 u53 53)⟩,⟨⟨(R u76 Z542 76),Z4147,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1504,Z2188,(R u57 Z3118 57)⟩,⟨Z928,Z1648,(R Z2379 u78 78),Z3328⟩,⟨(R u21 Z1080 21),Z1831,Z2607,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1133 21),(R u37 Z1873 37),Z2680⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4056,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1282 u81 81),Z2035,Z2869⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1544,(R u76 Z2262 76),(R Z3205 u122 122)⟩,⟨Z970,(R Z1737 u33 33),(R Z2430 u79 79),Z3471⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3907,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1171 85),(R u37 Z1915 37),Z2768⟩,⟨⟨Z401,Z4104,Z401,Z401⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2057,(R u57 Z2924 57)⟩,⟨(R u14 Z792 14),(R Z1578 u15 15),(R u101 Z2316 101),Z3259⟩,⟨(R (R Z1012 u52 52) u148 148),Z1771,Z2484,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3973 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1202,(R u37 Z1970 37),Z2798⟩,⟨⟨(R u10 Z469 10),Z4126,(R u10 Z469 10),(R u10 Z469 10)⟩,(R u21 Z1467 21),Z2117,(R (R u121 Z2945 121) u122 122)⟩,⟨Z901,(R (R Z1627 u28 28) u160 160),Z2346,(R Z3312 u124 124)⟩,⟨(R u21 Z1044 21),Z1808,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨Z177,Z4033,Z177,Z177⟩,Z1227,Z2009,Z2838⟩,⟨⟨Z554,Z4163,Z554,Z554⟩,Z1511,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R Z934 u81 81),(R Z1655 u92 92),Z2385,Z3359⟩,⟨(R u21 Z1085 21),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3854,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1143 21),(R u101 Z1889 101),Z2689⟩,⟨⟨Z345,Z4063,Z345,Z345⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2045,(R (R Z2882 u52 52) u184 184)⟩,⟨(R u14 (R u10 Z676 10) 14),Z1553,Z2276,(R Z3210 u122 122)⟩,⟨Z980,Z1752,Z2437,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3911,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1188,(R u101 Z1935 101),Z2773⟩,⟨⟨Z405,Z4110,Z405,Z405⟩,(R Z1389 u92 92),Z2064,(R u57 Z2928 57)⟩,⟨(R u76 Z820 76),Z1584,Z2330,Z3263⟩,⟨Z1016,Z1775,Z2488,Z3551⟩⟩,⟨⟨⟨Z148,(R (R Z3980 u15 15) u79 79),Z148,Z148⟩,Z1215,(R u37 Z1974 37),Z2806⟩,⟨⟨(R u10 Z479 10),Z4133,(R u10 Z479 10),(R u10 Z479 10)⟩,(R u85 Z1481 85),(R Z2164 u122 122),(R u121 Z3039 121)⟩,⟨Z920,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2356,Z3318⟩,⟨(R u85 Z1060 85),(R Z1812 u97 97),Z2586,Z3644⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4039,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u57 Z1239 57),Z2019,Z2842⟩,⟨(R u76 Z598 76),Z1515,Z2218,(R u121 Z3150 121)⟩,⟨Z943,Z1712,Z2394,Z3388⟩,⟨(R u85 Z1104 85),Z1847,Z2630,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3871,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1156 85),Z1905,(R Z2697 u124 124)⟩,⟨⟨Z353,Z4069,Z353,Z353⟩,Z1341,Z2049,Z2901⟩,⟨(R u14 (R u10 Z684 10) 14),Z1560,(R u37 Z2290 37),Z3231⟩,⟨(R Z984 u81 81),Z1756,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R Z113 u131 131),(R (R Z3963 u15 15) u79 79),(R Z113 u131 131),(R Z113 u131 131)⟩,Z1193,(R u101 Z1939 101),Z2790⟩,⟨⟨(R u1 Z420 1),Z4115,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1393,(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨(R (R Z827 u78 78) u79 79),Z1597,(R u14 Z2336 14),Z3298⟩,⟨Z1028,(R Z1788 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3561⟩⟩,⟨⟨⟨Z160,Z4022,Z160,Z160⟩,Z1219,(R u101 Z1987 101),Z2814⟩,⟨⟨Z532,Z4140,Z532,Z532⟩,Z1496,(R (R Z2169 u74 74) u122 122),(R u57 Z3106 57)⟩,⟨Z924,Z1640,Z2367,Z3323⟩,⟨Z1076,Z1818,(R Z2592 u122 122),Z3651⟩⟩,⟨⟨⟨Z186,Z4043,Z186,Z186⟩,(R u57 Z1251 57),Z2025,Z2852⟩,⟨(R u76 (R Z613 u74 74) 76),(R u14 Z1519 14),Z2222,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z954,Z1726,(R Z2408 u15 15),Z3425⟩,⟨(R u85 Z1109 85),Z1860,Z2643,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1129,Z1868,Z2676⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4053,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u121 Z1274 121),Z2032,Z2859⟩,⟨(R (R Z644 u5 5) u15 15),Z1537,(R u76 Z2256 76),Z3199⟩,⟨Z967,Z1732,Z2416,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R u37 Z1911 37),Z2765⟩,⟨⟨(R Z377 u136 136),Z4077,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2054,Z2910⟩,⟨(R (R u14 Z695 14) u142 142),Z1575,(R u101 Z2310 101),Z3247⟩,⟨Z992,(R Z1763 u97 97),Z2477,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3970 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,(R u37 Z1960 37),Z2795⟩,⟨⟨(R Z455 u74 74),Z4123,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u21 Z1458 21),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨Z898,Z1609,Z2343,Z3306⟩,⟨(R Z1039 u92 92),Z1799,Z2560,Z3612⟩⟩,⟨⟨⟨Z174,Z4027,Z174,Z174⟩,Z1224,(R u101 Z1998 101),(R Z2830 u53 53)⟩,⟨⟨(R u76 Z546 76),Z4150,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u14 Z1506 14),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨Z929,Z1652,(R Z2380 u78 78),Z3351⟩,⟨(R u21 Z1081 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2610,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),(R u37 Z1875 37),Z2683⟩,⟨⟨Z332,Z4057,Z332,Z332⟩,Z1288,Z2042,Z2875⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1547 u78 78),(R u76 Z2264 76),(R Z3206 u122 122)⟩,⟨Z971,Z1749,(R Z2432 u79 79),Z3488⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,Z1180,(R u101 Z1932 101),Z2769⟩,⟨⟨Z402,Z4105,Z402,Z402⟩,Z1381,Z2059,(R u57 Z2925 57)⟩,⟨(R u14 Z793 14),(R Z1579 u15 15),(R u101 Z2322 101),Z3260⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1772,Z2485,Z3545⟩⟩,⟨⟨⟨Z139,(R (R Z3974 u15 15) u79 79),Z139,Z139⟩,Z1205,(R u37 Z1971 37),(R Z2802 u117 117)⟩,⟨⟨(R u14 (R u10 Z476 10) 14),Z4129,(R u14 (R u10 Z476 10) 14),(R u14 (R u10 Z476 10) 14)⟩,(R Z1470 u157 157),(R u10 Z2135 10),(R u121 Z3036 121)⟩,⟨(R Z904 u17 17),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u14 Z2347 14),(R Z3315 u124 124)⟩,⟨(R u21 Z1046 21),Z1809,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3639⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4034,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1228,Z2011,Z2839⟩,⟨⟨Z558,Z4164,Z558,Z558⟩,(R u14 Z1512 14),Z2203,(R u121 Z3138 121)⟩,⟨Z936,Z1656,Z2387,Z3380⟩,⟨(R u21 Z1086 21),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),(R u101 Z1891 101),Z2692⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4064,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2046,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u14 (R u10 Z677 10) 14),Z1554,(R u37 Z2278 37),Z3211⟩,⟨Z981,Z1753,Z2444,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3914,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,(R u101 Z1936 101),(R Z2776 u53 53)⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,(R Z1390 u92 92),(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z821 76),Z1586,Z2332,Z3292⟩,⟨Z1018,Z1782,(R u57 Z2490 57),Z3557⟩⟩,⟨⟨⟨Z151,Z4017,Z151,Z151⟩,Z1216,(R Z1983 u167 167),Z2811⟩,⟨⟨(R (R u10 Z483 10) u12 12),Z4134,(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,(R u85 Z1482 85),(R (R Z2166 u74 74) u122 122),(R u121 Z3040 121)⟩,⟨Z921,Z1634,Z2358,Z3319⟩,⟨(R u85 Z1062 85),(R Z1813 u97 97),(R Z2588 u122 122),Z3645⟩⟩,⟨⟨⟨Z183,Z4040,Z183,Z183⟩,(R u57 Z1242 57),Z2020,Z2849⟩,⟨(R u76 Z600 76),(R u14 Z1516 14),Z2219,Z3158⟩,⟨Z944,Z1723,Z2399,Z3420⟩,⟨(R u85 Z1106 85),Z1851,Z2639,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3872,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R u37 Z1906 37),(R Z2698 u124 124)⟩,⟨⟨Z370,Z4070,Z370,Z370⟩,Z1352,Z2050,Z2906⟩,⟨(R u14 Z687 14),Z1562,(R u37 Z2291 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z985 u81 81),Z1757,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3964 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R u101 Z1940 101),Z2791⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨Z883,(R Z1600 u79 79),(R u14 Z2339 14),Z3299⟩,⟨Z1031,(R Z1791 u33 33),Z2541,Z3606⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4023,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1220,(R u101 Z1988 101),Z2815⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4141,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1500,Z2170,(R u57 Z3111 57)⟩,⟨Z925,Z1642,Z2369,Z3325⟩,⟨(R u21 Z1077 21),Z1819,(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4046,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1256 u17 17),Z2028,(R Z2853 u117 117)⟩,⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R u14 Z1520 14),Z2250,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z956,Z1727,Z2409,Z3427⟩,⟨(R u85 Z1110 85),Z1861,Z2644,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3818,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1130 21),Z1869,Z2677⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4054,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u121 Z1277 121),Z2033,Z2862⟩,⟨Z663,Z1539,(R u76 Z2258 76),Z3200⟩,⟨Z968,(R Z1734 u33 33),Z2420,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3903,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1169 85),(R u37 Z1912 37),Z2766⟩,⟨⟨Z399,Z4078,Z399,Z399⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2055,Z2911⟩,⟨Z777,(R Z1576 u15 15),(R u101 Z2311 101),Z3257⟩,⟨Z995,Z1765,Z2482,Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3971 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,(R u37 Z1961 37),Z2796⟩,⟨⟨(R u14 (R u10 Z465 10) 14),Z4124,(R u14 (R u10 Z465 10) 14),(R u14 (R u10 Z465 10) 14)⟩,(R u21 Z1461 21),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨Z899,Z1614,(R u14 Z2344 14),Z3310⟩,⟨(R Z1040 u92 92),Z1800,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4030,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1225,(R u101 Z1999 101),(R Z2832 u53 53)⟩,⟨⟨(R u76 Z547 76),Z4152,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1507,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨(R Z930 u81 81),(R Z1653 u92 92),Z2382,Z3352⟩,⟨(R u21 Z1082 21),(R (R Z1840 u44 44) u164 164),Z2613,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3824,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1141 21),(R u37 Z1879 37),Z2685⟩,⟨⟨Z333,Z4058,Z333,Z333⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2043,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u14 (R u10 Z672 10) 14),(R Z1550 u78 78),(R u76 Z2267 76),(R Z3207 u122 122)⟩,⟨Z972,Z1750,(R Z2434 u79 79),Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3909,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,(R u101 Z1933 101),Z2770⟩,⟨⟨Z403,Z4106,Z403,Z403⟩,Z1384,Z2060,(R u57 Z2926 57)⟩,⟨Z797,Z1580,Z2325,Z3261⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1773,Z2486,Z3546⟩⟩,⟨⟨⟨Z141,(R (R Z3977 u15 15) u79 79),Z141,Z141⟩,Z1206,(R u37 Z1972 37),(R Z2803 u117 117)⟩,⟨⟨(R u14 (R u10 Z477 10) 14),Z4131,(R u14 (R u10 Z477 10) 14),(R u14 (R u10 Z477 10) 14)⟩,(R u85 Z1475 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R Z906 u17 17),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u14 Z2348 14),(R Z3316 u124 124)⟩,⟨(R u21 Z1050 21),Z1810,Z2580,Z3641⟩⟩,⟨⟨⟨Z180,Z4035,Z180,Z180⟩,Z1231,Z2016,Z2840⟩,⟨⟨(R Z564 u79 79),Z4167,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1513,Z2205,(R u121 Z3143 121)⟩,⟨Z941,(R Z1657 u92 92),Z2388,Z3384⟩,⟨(R Z1102 u150 150),Z1845,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3867,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1145 21),(R u101 Z1895 101),(R Z2694 u124 124)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4067,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R (R Z1339 u74 74) u122 122),Z2047,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u14 (R u10 Z678 10) 14),Z1557,(R u37 Z2281 37),Z3225⟩,⟨Z982,Z1754,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3496⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R u101 Z1937 101),(R Z2777 u53 53)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4113,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R Z1391 u92 92),(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨(R u76 Z822 76),Z1588,(R u14 Z2333 14),Z3293⟩,⟨Z1019,Z1785,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3559⟩⟩,⟨⟨⟨Z154,Z4018,Z154,Z154⟩,Z1217,(R u101 Z1985 101),Z2812⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,(R u85 Z1487 85),(R (R Z2167 u74 74) u122 122),(R u121 Z3041 121)⟩,⟨Z922,Z1635,Z2361,Z3321⟩,⟨(R u85 Z1066 85),(R Z1814 u97 97),(R Z2589 u122 122),Z3647⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4041,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1245 57),Z2022,Z2850⟩,⟨(R u76 Z609 76),(R u14 Z1517 14),Z2220,Z3178⟩,⟨Z945,Z1724,(R Z2404 u15 15),Z3422⟩,⟨(R u85 Z1107 85),Z1854,Z2641,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3897 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),(R u37 Z1907 37),(R Z2699 u124 124)⟩,⟨⟨Z371,Z4071,Z371,Z371⟩,Z1353,Z2051,Z2907⟩,⟨(R u14 (R u10 Z688 10) 14),Z1566,(R u37 Z2296 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z988 u81 81),Z1758,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3965 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1195,(R u101 Z1941 101),Z2792⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1449 21),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨Z894,(R Z1603 u79 79),Z2340,Z3300⟩,⟨(R Z1036 u92 92),Z1796,Z2547,Z3608⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4024,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1221,(R u101 Z1995 101),Z2823⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4144,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1501,Z2183,(R u57 Z3112 57)⟩,⟨Z926,Z1646,Z2372,Z3326⟩,⟨(R u21 Z1078 21),Z1822,Z2594,Z3663⟩⟩,⟨⟨⟨Z190,Z4048,Z190,Z190⟩,(R u121 Z1265 121),Z2029,(R Z2855 u117 117)⟩,⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z1527,Z2251,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z957 u17 17),Z1728,Z2411,Z3428⟩,⟨(R u85 Z1111 85),Z1865,Z2645,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),Z1870,Z2679⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4055,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u121 Z1280 121),Z2034,Z2863⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1541,Z2260,Z3204⟩,⟨Z969,(R Z1735 u33 33),Z2425,Z3470⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3906,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),(R u37 Z1913 37),Z2767⟩,⟨⟨Z400,Z4103,Z400,Z400⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2056,(R u57 Z2923 57)⟩,⟨(R u14 Z791 14),(R Z1577 u15 15),(R u101 Z2313 101),Z3258⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1770,Z2483,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3972 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R u37 Z1969 37),Z2797⟩,⟨⟨(R u14 (R u10 Z466 10) 14),Z4125,(R u14 (R u10 Z466 10) 14),(R u14 (R u10 Z466 10) 14)⟩,(R u21 Z1462 21),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨Z900,Z1620,(R u14 Z2345 14),(R Z3311 u124 124)⟩,⟨(R Z1041 u92 92),Z1801,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4032,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1226,(R u101 Z2000 101),Z2837⟩,⟨⟨(R u76 Z548 76),Z4153,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u14 Z1510 14),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R Z932 u81 81),(R Z1654 u92 92),Z2383,Z3357⟩,⟨(R u21 Z1083 21),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3690⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,(R u21 Z1142 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2686⟩,⟨⟨Z336,Z4061,Z336,Z336⟩,(R (R Z1336 u92 92) u122 122),Z2044,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u14 Z674 14),(R Z1551 u78 78),(R Z2270 u124 124),(R Z3209 u122 122)⟩,⟨Z979,Z1751,Z2435,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3910,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1187,(R u101 Z1934 101),Z2771⟩,⟨⟨Z404,Z4107,Z404,Z404⟩,(R Z1388 u92 92),Z2061,(R u57 Z2927 57)⟩,⟨(R (R Z802 u12 12) u15 15),Z1583,Z2329,Z3262⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1774,Z2487,Z3547⟩⟩,⟨⟨⟨Z147,(R (R Z3979 u15 15) u79 79),Z147,Z147⟩,Z1213,(R u37 Z1973 37),(R Z2804 u117 117)⟩,⟨⟨(R u14 (R u10 Z478 10) 14),Z4132,(R u14 (R u10 Z478 10) 14),(R u14 (R u10 Z478 10) 14)⟩,(R u85 Z1478 85),Z2154,(R u121 Z3038 121)⟩,⟨(R Z908 u17 17),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u14 Z2349 14),Z3317⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1811,Z2583,Z3642⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4038,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1235,Z2017,Z2841⟩,⟨(R u76 Z596 76),(R u14 Z1514 14),Z2217,(R u121 Z3144 121)⟩,⟨Z942,(R Z1658 u92 92),Z2390,Z3385⟩,⟨(R u85 Z1103 85),Z1846,Z2626,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3868,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1154 u151 151),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2695 u124 124)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4068,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2048,Z2889⟩,⟨(R u14 (R u10 Z683 10) 14),Z1558,(R u37 Z2284 37),Z3227⟩,⟨(R Z983 u81 81),Z1755,(R (R Z2457 u44 44) u176 176),Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3917,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,(R u101 Z1938 101),(R Z2778 u53 53)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4114,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R Z1392 u92 92),(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨Z823,Z1592,Z2335,Z3294⟩,⟨Z1027,(R Z1787 u33 33),(R u121 Z2516 121),Z3560⟩⟩,⟨⟨⟨Z157,Z4019,Z157,Z157⟩,Z1218,(R u101 Z1986 101),Z2813⟩,⟨⟨Z528,Z4139,Z528,Z528⟩,(R u85 Z1488 85),(R (R Z2168 u74 74) u122 122),Z3105⟩,⟨Z923,Z1636,Z2366,Z3322⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1817 u97 97),(R Z2591 u122 122),Z3649⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4042,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 Z1248 57),Z2023,Z2851⟩,⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z1518,Z2221,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z946,Z1725,(R Z2406 u15 15),Z3424⟩,⟨(R u85 Z1108 85),Z1856,Z2642,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R u37 Z1908 37),Z2753⟩,⟨⟨Z373,Z4072,Z373,Z373⟩,Z1355,Z2052,Z2908⟩,⟨(R u14 (R u10 Z689 10) 14),Z1571,(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z989,(R Z1760 u97 97),Z2475,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3966 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,Z1958,Z2793⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1452 21),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨Z896,(R Z1605 u79 79),Z2341,Z3304⟩,⟨(R Z1037 u92 92),Z1797,Z2548,Z3610⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4025,(R Z167 u12 12),(R Z167 u12 12)⟩,Z1222,(R u101 Z1996 101),Z2824⟩,⟨⟨(R u76 Z541 76),Z4146,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u14 Z1503 14),Z2185,(R u57 Z3117 57)⟩,⟨Z927,Z1647,(R Z2377 u78 78),Z3327⟩,⟨(R u21 Z1079 21),Z1825,Z2606,Z3665⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4049,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1268 121),Z2030,(R Z2856 u117 117)⟩,⟨(R (R u76 Z616 76) u92 92),Z1530,(R u76 Z2253 76),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z959 u17 17),Z1729,Z2413,Z3430⟩,⟨(R u85 Z1112 85),Z1866,Z2646,Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
