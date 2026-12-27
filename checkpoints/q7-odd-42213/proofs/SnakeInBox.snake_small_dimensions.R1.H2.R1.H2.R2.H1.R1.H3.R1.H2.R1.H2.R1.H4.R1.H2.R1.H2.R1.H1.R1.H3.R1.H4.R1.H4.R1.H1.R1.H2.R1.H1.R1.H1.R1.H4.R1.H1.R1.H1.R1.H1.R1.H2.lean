import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2505799 : Store4 := (node (node (node (node (node (lf 57349) (lf 91882494582086001678942224) (lf 15101321431) (lf 3227943)) (node (lf 12013707411) (lf 69823216672815) (lf 62129454243941) (lf 131951596797976)) (node (lf 12550627475) (lf 7449731087) (lf 508967238012370992) (lf 139653412798566)) (node (lf 100616656707719) (lf 9076798002144061571270) (lf 9445872513900345131196) (lf 100616656707719))) (node (node (lf 13221568645) (lf 8855301943827497320616) (lf 53332622934096) (lf 3342661)) (node (lf 172037) (lf 1613893) (lf 1941613) (lf 116560447045686)) (node (lf 122056529330318) (lf 53331750395921) (lf 811091) (lf 122056529330318)) (node (lf 1044931881915957384) (lf 6241869907) (lf 141304358887647) (lf 1044931881915957384))) (node (node (lf 13355835527) (lf 294932) (lf 1876069) (lf 3318163)) (node (lf 10256777027746147745798) (lf 118211393151111) (lf 139104127590605) (lf 139650862661696)) (node (lf 12953329809) (lf 5704933395) (lf 1859795) (lf 12953329809)) (node (lf 15906250925) (lf 8389369947) (lf 141303419248833) (lf 15906250925))) (node (node (lf 756683911430455428) (lf 8254906427) (lf 61029808136231) (lf 1179664)) (node (lf 118209782145159) (lf 7315496973) (lf 140203907735727) (lf 123159664394326)) (node (lf 125905424130181) (lf 8117540287063797563540) (lf 8389615675) (lf 125905424130181)) (node (lf 16040452263) (lf 139103053717709) (lf 3326217) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 106114751783057) (lf 140202699612375) (lf 3244331)) (node (lf 7748434236364146507923) (lf 4362584112) (lf 62129454243881) (lf 105564391079976)) (node (lf 6241345557) (lf 16040730831) (lf 132507191877809) (lf 6241345557)) (node (lf 127005875298439) (lf 9076798002144061472918) (lf 9445872510601273245884) (lf 127005875298439))) (node (node (lf 7231862348606289805445) (lf 483379) (lf 141302345441441) (lf 3342663)) (node (lf 117108257235077) (lf 125908377247941) (lf 68727060930637) (lf 126456051843126)) (node (lf 4362346521) (lf 132506252353743) (lf 2023669) (lf 4362346521)) (node (lf 1433773) (lf 4501428942933745877018) (lf 1153061709118554334) (lf 1433773))) (node (node (lf 1122313) (lf 30239925518358) (lf 486445941139456068) (lf 3309933)) (node (lf 118207768879251) (lf 181425459019852) (lf 69826572574823) (lf 1867876)) (node (lf 123705863905425) (lf 14430150867) (lf 16980549861) (lf 123705863905425)) (node (lf 15906349229) (lf 6510321741) (lf 3162371) (lf 15906349229))) (node (node (lf 11745239183) (lf 12550824091) (lf 495453140528185382) (lf 126453501706256)) (node (lf 13745371906056) (lf 14832738501) (lf 131407143362735) (lf 139652339056726)) (node (lf 30239724216359) (lf 9003002018649834291348) (lf 17114833147) (lf 30239724216359)) (node (lf 35737416622121) (lf 53332690001999) (lf 3326221) (lf 35737416622121)))) (node (node (node (lf 2483101701) (lf 97318390276241) (lf 14967038159) (lf 3211569)) (node (lf 172051) (lf 106115557105825) (lf 7584161833) (lf 123156577386536)) (node (lf 50579682574348) (lf 13893165199) (lf 9445818464107210014896) (lf 50579682574348)) (node (lf 22542605918217) (lf 123709622509721) (lf 69827243532351) (lf 22542605918217))) (node (node (lf 4764803079) (lf 12550856883) (lf 9445746397716005126304) (lf 3260747)) (node (lf 30238247673875) (lf 116561924366468) (lf 13429788193594314162220) (lf 1572928)) (node (lf 6510092321) (lf 123709085556881) (lf 2007219) (lf 6510092321)) (node (lf 1417261) (lf 14967070875) (lf 141304359002337) (lf 1417261))) (node (node (lf 22541666230281) (lf 135252212596902) (lf 9003074085041039229124) (lf 3285391)) (node (lf 100615582834823) (lf 14631420108) (lf 69826572574767) (lf 2080894)) (node (lf 3020234789) (lf 14430134419) (lf 17114783959) (lf 3020234789)) (node (lf 4228259887) (lf 8389369941) (lf 3252619) (lf 4228259887))) (node (node (lf 927837190414786694) (lf 105565801365676) (lf 131407143297191) (lf 100065759117336)) (node (lf 720660063086346376) (lf 1695823) (lf 1974385) (lf 138553498501216)) (node (lf 56627600613383) (lf 47834326425623) (lf 17114816699) (lf 56627600613383)) (node (lf 35737416605737) (lf 69825364418639) (lf 3244315) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 132503030833297) (lf 1843297) (lf 3326271)) (node (lf 5704458261) (lf 140750441906336) (lf 132506789388457) (lf 138549740404776)) (node (lf 87971266216078) (lf 1712209) (lf 9445818463007429755056) (lf 87971266216078)) (node (lf 468400752277372936) (lf 123159866687640) (lf 69827176415294) (lf 468400752277372936))) (node (node (lf 10134560903) (lf 3422855189) (lf 6913040483) (lf 3293521)) (node (lf 47832447000599) (lf 56630687883271) (lf 132507057823917) (lf 125357211287616)) (node (lf 53330676293649) (lf 1080978823360118928) (lf 2023603) (lf 53330676293649)) (node (lf 7315234853) (lf 68725987057755) (lf 141304358772929) (lf 7315234853))) (node (node (lf 92919001325703) (lf 1107986125593821334) (lf 9003074083391570215076) (lf 83572547584016)) (node (lf 118209782145171) (lf 7315529805) (lf 140203907735783) (lf 126458065109076)) (node (lf 6778298373) (lf 50583239802900) (lf 16577650871) (lf 6778298373)) (node (lf 7449600047) (lf 139103053766869) (lf 3350935) (lf 7449600047))) (node (node (lf 7674638256168252850312) (lf 35738356211759) (lf 9076843046387410583718) (lf 117657945423896)) (node (lf 972865490711134344) (lf 6375989319) (lf 62129856716849) (lf 138553766936676)) (node (lf 10847144907794660253702) (lf 47834259308566) (lf 8389607532) (lf 10847144907794660253702)) (node (lf 35737416572945) (lf 140202833862875) (lf 3227941) (lf 35737416572945))))) (node (node (node (node (lf 155653) (lf 106114751783081) (lf 140202833862863) (lf 3309863)) (node (lf 10403111059) (lf 11732417495893935570990) (lf 7047274597) (lf 138548666662936)) (node (lf 14698373275) (lf 4058707078566841466894) (lf 508966138500743216) (lf 138554572243056)) (node (lf 127005875314855) (lf 8191327264458147414166) (lf 9445872513900345000124) (lf 127005875314855))) (node (node (lf 11074183301) (lf 8855234388183685070992) (lf 53332622934048) (lf 3211591)) (node (lf 696341) (lf 55531042021381) (lf 68727060930661) (lf 117659958689846)) (node (lf 122056126677134) (lf 62128917192721) (lf 811059) (lf 122056126677134)) (node (lf 1044931881915941000) (lf 8255152219) (lf 9445881521099734106334) (lf 1044931881915941000))) (node (node (lf 11208417415) (lf 1499191) (lf 59930162520101) (lf 3309923)) (node (lf 10256777044238822162438) (lf 127008023044231) (lf 139104127590573) (lf 1736788)) (node (lf 15100813457) (lf 6107619411) (lf 1859763) (lf 15100813457)) (node (lf 12684992677) (lf 68725987057749) (lf 1157564759124345024) (lf 12684992677))) (node (node (lf 9887797121270329483268) (lf 549473243359494170) (lf 495453140528414790) (lf 116557896908816)) (node (lf 1253401) (lf 14027432133) (lf 132507191861423) (lf 125358687682646)) (node (lf 125905692565637) (lf 9003002018649834406036) (lf 8523833435) (lf 125905692565637)) (node (lf 16040452239) (lf 1826911) (lf 3178765) (lf 16040452239)))) (node (node (node (lf 9798992004) (lf 132504104607919) (lf 14967070935) (lf 3260715)) (node (lf 1220629) (lf 4362584096) (lf 7047274537) (lf 1376296)) (node (lf 6241394709) (lf 14027448463) (lf 132507057660081) (lf 6241394709)) (node (lf 1035923583082487942) (lf 9076798001593970114710) (lf 2089087) (lf 1035923583082487942))) (node (node (lf 1105927) (lf 417811) (lf 9445746397716005191888) (lf 3162443)) (node (lf 83572884127876) (lf 117111747289221) (lf 68727060930605) (lf 131953610063926)) (node (lf 6509830169) (lf 123709085573265) (lf 2056437) (lf 6509830169)) (node (lf 1532077) (lf 14967087323) (lf 1153061708850118878) (lf 1532077))) (node (node (lf 22541666164743) (lf 34088551759894) (lf 486445941139456036) (lf 3342701)) (node (lf 10268893319) (lf 1695949) (lf 62129856897103) (lf 1884262)) (node (lf 123708011454617) (lf 14698586323) (lf 16980549845) (lf 123708011454617)) (node (lf 15906218125) (lf 8389402717) (lf 3187075) (lf 15906218125))) (node (node (lf 13892722831) (lf 16845856923) (lf 131407277777095) (lf 131951059927056)) (node (lf 17593863946248) (lf 15906480325) (lf 140203773255855) (lf 125359358771296)) (node (lf 56628003282983) (lf 1761367) (lf 16980599003) (lf 56628003282983)) (node (lf 62125695688745) (lf 69825498701911) (lf 3162391) (lf 62125695688745)))) (node (node (node (lf 4630585349) (lf 132503030833321) (lf 17114587351) (lf 3244337)) (node (lf 5704425491) (lf 141300197630113) (lf 132506789404901) (lf 125355600674856)) (node (lf 10805797015) (lf 16040845519) (lf 8892402629997261095088) (lf 10805797015)) (node (lf 26940786647049) (lf 123709622493337) (lf 69826438225983) (lf 26940786647049))) (node (node (lf 2617434119) (lf 12282388627) (lf 9445746397715736690848) (lf 3293515)) (node (lf 47830433718291) (lf 125358017388676) (lf 13429788191944442740780) (lf 116561118134336)) (node (lf 35736342700049) (lf 132506252353681) (lf 2056439) (lf 35736342700049)) (node (lf 3288703013) (lf 16846119067) (lf 141304359002305) (lf 3288703013))) (node (node (lf 9739988966106397196292) (lf 135252212596886) (lf 9003074085041039229092) (lf 3252619)) (node (lf 118207768879239) (lf 1679437) (lf 69826438291535) (lf 117661971955796)) (node (lf 2751766533) (lf 1744981) (lf 17114783927) (lf 2751766533)) (node (lf 7449485359) (lf 8389369933) (lf 3260675) (lf 7449485359))) (node (node (lf 44532435656713) (lf 138551150198956) (lf 9076870068535266394310) (lf 105563317338136)) (node (lf 7969714099905612644488) (lf 5436465223) (lf 62129856946281) (lf 139653010145376)) (node (lf 56628540203047) (lf 52232641372183) (lf 1144052860663316666) (lf 56628540203047)) (node (lf 62125695672361) (lf 12913153249393756520526) (lf 3326235) (lf 62125695672361)))) (node (node (node (lf 9463472261) (lf 106114751733905) (lf 53332690051153) (lf 3350935)) (node (lf 1677893637) (lf 1153027620096835744) (lf 131957033582820) (lf 139649252048936)) (node (lf 999887088542466190) (lf 62128917192783) (lf 1007715) (lf 999887088542466190)) (node (lf 468400752277356552) (lf 123159866671256) (lf 69826371108926) (lf 468400752277356552))) (node (node (lf 11208302727) (lf 409636) (lf 194620404039779) (lf 3293523)) (node (lf 47832446984211) (lf 1468220762757849094) (lf 139104396091597) (lf 126456722931776)) (node (lf 10805780625) (lf 1728595) (lf 2056419) (lf 10805780625)) (node (lf 7315234829) (lf 6510321755) (lf 141304224686305) (lf 7315234829))) (node (node (lf 84122371432581) (lf 1531963) (lf 9003074085041038983332) (lf 92368640737296)) (node (lf 12282159239) (lf 6241755205) (lf 132507192058063) (lf 131955623329876)) (node (lf 10773348923201055662084) (lf 46734747664404) (lf 2056315) (lf 10773348923201055662084)) (node (lf 11879702695) (lf 123709890928845) (lf 3178761) (lf 11879702695))) (node (node (lf 1543675923) (lf 69823350956087) (lf 9076870068535266164902) (lf 123155503644696)) (node (lf 972865490711117960) (lf 7449731143) (lf 62129722499121) (lf 139653278580836)) (node (lf 10847144912193109417990) (lf 51682885550102) (lf 8389607516) (lf 10847144912193109417990)) (node (lf 62126769446953) (lf 15101321435) (lf 3309861) (lf 62126769446953))))) (node (node (node (node (lf 141838207991812) (lf 97318524493969) (lf 15101321423) (lf 3162411)) (node (lf 12013723795) (lf 11732696719070832541742) (lf 57731273498665) (lf 139648178307096)) (node (lf 119859250946194) (lf 14027448519) (lf 132507192107217) (lf 139654083887216)) (node (lf 127005875364007) (lf 9076798002144061571222) (lf 9445872513899808129212) (lf 127005875364007))) (node (node (lf 13221666949) (lf 1466419) (lf 53332622835744) (lf 3227975)) (node (lf 5704425477) (lf 1459212463857246212) (lf 62129722662989) (lf 123157516910646)) (node (lf 1318945) (lf 12396644407632502292496) (lf 679987) (lf 1318945)) (node (lf 385069) (lf 6376087635) (lf 1153061709118619886) (lf 385069))) (node (node (lf 13355901063) (lf 34088551858214) (lf 57731139018789) (lf 3342691)) (node (lf 10268893331) (lf 117661570228358) (lf 1080994217999302828) (lf 1753174)) (node (lf 15101075617) (lf 5839151123) (lf 1728691) (lf 15101075617)) (node (lf 15906218149) (lf 6510321749) (lf 1157564759124213952) (lf 15906218149))) (node (node (lf 112161729912964) (lf 12685107379) (lf 495453140528414758) (lf 117657408552976)) (node (lf 18143619768341) (lf 14832771277) (lf 140203773452495) (lf 126458199326806)) (node (lf 94569275629700) (lf 9002984002601856041108) (lf 8523833403) (lf 94569275629700)) (node (lf 1071953480082833550) (lf 53332690034775) (lf 3244301) (lf 1071953480082833550)))) (node (node (node (lf 872488965) (lf 132503030849681) (lf 17114587355) (lf 3309867)) (node (lf 1677893651) (lf 35738289045536) (lf 7584161893) (lf 116559507521576)) (node (lf 17593931038732) (lf 14966972615) (lf 132506789224625) (lf 17593931038732)) (node (lf 1384489) (lf 123709622509781) (lf 69827243663455) (lf 1384489))) (node (node (lf 1543577607) (lf 3959873587) (lf 8302034753247350751392) (lf 3195211)) (node (lf 116558232961156) (lf 125907840311429) (lf 68726792429645) (lf 138550679928886)) (node (lf 4362346513) (lf 132505178595473) (lf 2007267) (lf 4362346513)) (node (lf 1532079) (lf 16846135515) (lf 1148555360443678942) (lf 1532079))) (node (node (lf 13745036271621) (lf 100617327796375) (lf 468429893160960036) (lf 3211631)) (node (lf 12282175639) (lf 1794253) (lf 62129856897071) (lf 1966192)) (node (lf 123708011454609) (lf 14295916691) (lf 16443547861) (lf 123708011454609)) (node (lf 1433647) (lf 68725718556749) (lf 3195139) (lf 1433647))) (node (node (lf 113811198713999) (lf 139101174472891) (lf 131407277777063) (lf 138548129792016)) (node (lf 17593863929864) (lf 15906611405) (lf 1080995317645164718) (lf 126458870415456)) (node (lf 30239321546759) (lf 52232641470535) (lf 16980598971) (lf 30239321546759)) (node (lf 35737416622097) (lf 69825498701903) (lf 3277079) (lf 35737416622097)))) (node (node (node (lf 2483200005) (lf 106114751766673) (lf 17114587343) (lf 3211583)) (node (lf 1677893637) (lf 106115489988768) (lf 128108608659625) (lf 126455112319016)) (node (lf 10805797007) (lf 14966972559) (lf 9445818464107209818288) (lf 10805797007)) (node (lf 468400752277372964) (lf 123159866687700) (lf 69827176546398) (lf 468400752277372964))) (node (node (lf 4764917767) (lf 12550824083) (lf 9445746396616225063072) (lf 3342667)) (node (lf 30238247673863) (lf 1630279) (lf 139104396091621) (lf 117660629778496)) (node (lf 53328528744465) (lf 1080987069898670284) (lf 2023651) (lf 53328528744465)) (node (lf 7315267629) (lf 9224371956933029675162) (lf 141304358904033) (lf 7315267629))) (node (node (lf 9740061023700435124228) (lf 1107986125593821334) (lf 8707908163813707907236) (lf 3187075)) (node (lf 118209782161559) (lf 5436448837) (lf 69826438291503) (lf 123159530176596)) (node (lf 6778331173) (lf 51132995510293) (lf 16577781975) (lf 6778331173)) (node (lf 4228243495) (lf 123709890978005) (lf 3293443) (lf 4228243495))) (node (node (lf 44533509398537) (lf 35738356244535) (lf 9076870068535266394278) (lf 1245208)) (node (lf 972865490711134356) (lf 6376005711) (lf 62129856946257) (lf 126459138850916)) (node (lf 56628540137479) (lf 51682885648454) (lf 2072701) (lf 56628540137479)) (node (lf 35737416605713) (lf 12913288357932669026382) (lf 3178789) (lf 35737416605713)))) (node (node (node (lf 10000343173) (lf 132504104607913) (lf 53332689952801) (lf 3178821)) (node (lf 46730922074117) (lf 140750441808032) (lf 131957033582760) (lf 105565330604086)) (node (lf 122056529363094) (lf 53331750412305) (lf 1007699) (lf 122056529363094)) (node (lf 792726454291169416) (lf 1794139) (lf 141304358985967) (lf 792726454291169416))) (node (node (lf 13355786375) (lf 409620) (lf 15504023779) (lf 3211615)) (node (lf 47832446984199) (lf 1468229558850871302) (lf 139104396091565) (lf 131954281152576)) (node (lf 12953329817) (lf 5839167571) (lf 2056403) (lf 12953329817)) (node (lf 11879686309) (lf 68725718605909) (lf 141304224686273) (lf 11879686309))) (node (node (lf 92919001325701) (lf 4228341811) (lf 1892455) (lf 100065222246416)) (node (lf 14429642887) (lf 7315497029) (lf 132507192058031) (lf 138552693194836)) (node (lf 95119098552453) (lf 50583239688212) (lf 8523849851) (lf 95119098552453)) (node (lf 16040468655) (lf 139103322218709) (lf 3211529) (lf 16040468655))) (node (node (lf 10134659219) (lf 69823350956079) (lf 9076870067985174806694) (lf 125354526933016)) (node (lf 1269787) (lf 5302181903) (lf 508967238281003088) (lf 131956831289446)) (node (lf 100617059377319) (lf 135804653068487) (lf 8389492828) (lf 100617059377319)) (node (lf 62125695639569) (lf 123710025162959) (lf 3326245) (lf 62125695639569))))) (node (node (node (node (lf 1204357) (lf 132503030849705) (lf 17114603743) (lf 3195179)) (node (lf 12013756563) (lf 1581121) (lf 7584161895) (lf 100066832859176)) (node (lf 2214813717) (lf 14966989007) (lf 141303419363537) (lf 139654889193596)) (node (lf 127005338427527) (lf 9076770979996205891734) (lf 9335178535360133824700) (lf 127005338427527))) (node (node (lf 13221798021) (lf 450611) (lf 53332488618016) (lf 3293511)) (node (lf 117108257235091) (lf 1459221259950268420) (lf 62129722662957) (lf 125356540198966)) (node (lf 2214797329) (lf 12396716465226540220432) (lf 67076786634802) (lf 2214797329)) (node (lf 163831125229612) (lf 6376087579) (lf 1153061709118619870) (lf 163831125229612))) (node (node (lf 13356032135) (lf 34088551858198) (lf 59930162274341) (lf 3178861)) (node (lf 100615582834835) (lf 126457663250566) (lf 1957999) (lf 1835104)) (node (lf 106113677861009) (lf 12470404365078758055954) (lf 9224480056518695862450) (lf 106113677861009)) (node (lf 12684992653) (lf 68725987057741) (lf 1157563658807279808) (lf 12684992653))) (node (node (lf 9731956871) (lf 12685107355) (lf 468430992672604198) (lf 125353990062096)) (node (lf 17593863946260) (lf 15906513101) (lf 140203773452463) (lf 138552827412566)) (node (lf 1368103) (lf 9003002017000365523092) (lf 8255135803) (lf 1368103)) (node (lf 1450033) (lf 69825498701915) (lf 3293453) (lf 1450033)))) (node (node (node (lf 1409359877) (lf 106114751766697) (lf 140202699579599) (lf 3326251)) (node (lf 1677893651) (lf 4362469408) (lf 7047258153) (lf 117659019165736)) (node (lf 50579682574356) (lf 16040714439) (lf 9445818464107210014928) (lf 50579682574356)) (node (lf 26940786663461) (lf 119311441764505) (lf 69827243663423) (lf 26940786663461))) (node (node (lf 2617319431) (lf 3691405331) (lf 9445746397716005191840) (lf 3244363)) (node (lf 1237015) (lf 125908377182341) (lf 13429734148748914294828) (lf 139650191573046)) (node (lf 6509830161) (lf 132506252353741) (lf 2007251) (lf 6509830161)) (node (lf 12483674284) (lf 16846151899) (lf 141304359002353) (lf 12483674284))) (node (node (lf 22541666164741) (lf 100617260679318) (lf 486445941139210276) (lf 3244399)) (node (lf 14429659287) (lf 1794255) (lf 69826572574799) (lf 2064508)) (node (lf 1351717) (lf 14698602707) (lf 17114783975) (lf 1351717)) (node (lf 3288719399) (lf 6241820749) (lf 3227907) (lf 3288719399))) (node (node (lf 13892706439) (lf 139101174472877) (lf 128108608413863) (lf 139647641436176)) (node (lf 119307817394313) (lf 15906480269) (lf 1144046262788145326) (lf 131956428636256)) (node (lf 56628540153895) (lf 52232641470487) (lf 17114816731) (lf 56628540153895)) (node (lf 62126769446959) (lf 69825364451415) (lf 3326231) (lf 62126769446959)))) (node (node (node (lf 4630683653) (lf 132504104607917) (lf 9371954918371161194702) (lf 3277119)) (node (lf 204821) (lf 140750441906352) (lf 132506789404841) (lf 131952670539816)) (node (lf 14966595735) (lf 16040714383) (lf 9445818464106941382832) (lf 14966595735)) (node (lf 468396903785332744) (lf 119311374647448) (lf 69827176546366) (lf 468396903785332744))) (node (node (lf 4765048839) (lf 102266796662930) (lf 1859683) (lf 3211601)) (node (lf 47830433718279) (lf 56630687948871) (lf 132507057823949) (lf 123158187999296)) (node (lf 53330676293657) (lf 1008921229322190992) (lf 2023635) (lf 53330676293657)) (node (lf 3020201997) (lf 1810525) (lf 141304358904001) (lf 3020201997))) (node (node (lf 84122371432583) (lf 135252212498582) (lf 9003056068993060733092) (lf 3219847)) (node (lf 14429642899) (lf 6241787981) (lf 13503521126143398363182) (lf 125358553464916)) (node (lf 6778363941) (lf 50583239802948) (lf 16577781943) (lf 6778363941)) (node (lf 7449468967) (lf 139103322218715) (lf 3326211) (lf 7449468967))) (node (node (lf 7674638256168252850316) (lf 69823350956091) (lf 8781695141208057757862) (lf 116558433779736)) (node (lf 972861642219094152) (lf 7449747535) (lf 62129856946225) (lf 131956697071716)) (node (lf 10846928735012546469894) (lf 51682885648406) (lf 68727664902236) (lf 10846928735012546469894)) (node (lf 62126769446957) (lf 123710025195735) (lf 3195173) (lf 62126769446957)))) (node (node (node (lf 11074084997) (lf 132504104607889) (lf 53332555735073) (lf 3227973)) (node (lf 5704458261) (lf 1153027620096835744) (lf 131957033566376) (lf 1490998)) (node (lf 122056529363086) (lf 62128917192781) (lf 1007667) (lf 122056529363086)) (node (lf 1044931881915957412) (lf 6376104027) (lf 141304358953199) (lf 1044931881915957412))) (node (node (lf 11208351879) (lf 3355738132) (lf 15436906723) (lf 3293535)) (node (lf 10256632912558071889926) (lf 127008023109831) (lf 132507057627309) (lf 138551351017536)) (node (lf 15100813465) (lf 6107603027) (lf 2056371) (lf 15100813465)) (node (lf 12685025453) (lf 6241869909) (lf 141304224555201) (lf 12685025453))) (node (node (lf 92919001391241) (lf 4228341787) (lf 56631493189671) (lf 105562780467216)) (node (lf 14429905047) (lf 7315628109) (lf 140203907735759) (lf 139652204838996)) (node (lf 125905692598437) (lf 9003002018649834406084) (lf 8389615707) (lf 125905692598437)) (node (lf 11745419407) (lf 139103322218701) (lf 3227913) (lf 11745419407))) (node (node (lf 10403094675) (lf 69823216705591) (lf 1908841) (lf 126454038577176)) (node (lf 1270064576834265106) (lf 7449862223) (lf 508967238281003056) (lf 138553901154406)) (node (lf 127005338443943) (lf 122609976533143) (lf 9445872513900345131228) (lf 127005338443943)) (node (lf 62126769446929) (lf 140202833862871) (lf 3211559) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2635484870d55 0x93e127853904ad 0xdda12bc55d0b31 0x14742cc470b867a) (w 0x162429585848e1b 0x162604f823c8b0b 0x103c1c0470f844e 0x14b422d47118aa2)) (q (w 0x5a4122445588aa 0x18240ad81a70502 0x173c2e585d10bea 0x1c222dc0050b92) (w 0x150c23a471383c6 0x2e407347158a72 0x1c6626485968e2f 0xd8c25a80250565))) (q (q (w 0x152c2b5857f06be 0x147c123471b8696 0x1c7e29283768e3b 0xd861b4852f06c1) (w 0x15fa1b4c227048d 0xd62390c54b0ad2 0x15441c24723867a 0x15ea393c0cf0e4b)) (q (w 0x32c00547298aba 0xe22396c0c50e57 0x8f21c1c3830a6e 0x1cbe2928389812e) (w 0x1cc611982310209 0x1cce37881450d7d 0x3e239ac13f01f1 0x10e42314737827a)))) (q (q (q (w 0x15a42d985828e73 0x1cf632b862c8e77 0x10ba39fc5690b05 0x1d060a284070b72) (w 0x1d0e36383930d85 0x1b1c3a2c3910d89 0x4fc39b86b68e8f 0x154c129474981f2)) (q (w 0x1d362ac82528e97 0x8fa3a7c55d0b29 0x10041c24751844e 0x1d5628e85948ea7) (w 0xf141ae475786ea 0x1d662b4858086bb 0x6ba39fc5b10e7d 0x1654142475b841e))) (q (q (w 0x16123aec51f0452 0x34086475f896a 0x18343208632801b 0x6ba3b0c1a70592) (w 0x9b4137876389c2 0xbf418087568ecb 0xc0609e829c85fb 0x183e0d385d90c1d)) (q (w 0xd6a3abc181049d 0x148c2264767867a 0x1dae2b681ae8ed3 0x17ba393c4130e4d) (w 0x5f412745ef8bb2 0x1dbe20083828edb 0x1dc629b854504a9 0x9523b9c56b0769))))) (q (q (q (q (w 0x14941ad47758aa6 0x183630681a68eef 0x15fa3bcc4c90b35 0x1324231477b8a62) (w 0x87414e477d8872 0x51420381208eff 0x1e0e38683768f03 0x2a3c2c55904a9)) (q (w 0x15ea3c3c0d1018e 0x49414747898796 0x1e361db857a8f17 0xa3a3c7c27b0489) (w 0xec420b479183fe 0x1e4e292823c8763 0x135c164873d0c99 0x1e562b485a28c9b))) (q (q (w 0x18243cbc6530b9d 0x1e5c3174799800a 0x16b23cbc2c9000a 0x89c11d479b8a7e) (w 0x1e7e329862e8f3b 0xdd23d0c51b0895 0x89c12247a387d6 0x175e2ec85d68f4b)) (q (w 0x17661ab82a108a1 0x6ba3d3c1550329 0x15742bb47a98462 0x1eb613d87a48f57) (w 0xf143d7c0a306b1 0x1a9c25186aa8f63 0xc1425f82d08f67 0x143a25fc5170a22)))) (q (q (q (w 0x6ba287c5170382 0x12ac2bc47b58ae2 0x1ee619184248f6f 0x123ddc319084d) (w 0xa5a2e7c5d10b9e 0x14407545d183b6 0x1efe05780e68f7b 0x6143e0c7a904a5)) (q (w 0x1f160bf81ae8f87 0x69a3e3c09f0ea1 0x147c11e47998f32 0x18240d347c98af6) (w 0x1a2c0c1869e8c13 0x1f3628d84488f97 0x15ea317c62f0591 0x1f461ab87cf8a3a))) (q (q (w 0x1982043c087046d 0x130c22942378646 0x1f5628f85988fa7 0x17262e585c90009) (w 0x108a2e5c3c506b1 0x2bc1bd47d7878a 0x1f6e2b485a48fb3 0x1f7604583b706c5)) (q (w 0x3b23efc2af08ad 0x147c2bd47e18136 0x1a3c1f5869a8fc7 0x1f9e051823c8fcb) (w 0xe1208dc07f0235 0x9a42a347e98692 0x1cf431e426b84d6 0x15c42d6473d8592)))))) (q (q (q (q (q (w 0x1c60ef80708fd7 0xdd23f6c1f9051d 0x31408247ef8a3a 0x1652062c121023e) (w 0xa841b047f189a2 0x1fd61a483648fe7 0x112a3fbc3d10af5 0x1fee11f87f98a46)) (q (w 0x1ff605183d10e45 0x1ffe28b82e70a21 0x20061bc852108c5 0x1652401c06900f1) (w 0xf441ac48058992 0x20261fe8380900f 0x156406c8351070d 0x203602886609017))) (q (q (w 0x1192407c4070b4d 0x15743fb48118872 0x11402382549027 0x205e18784ee902b) (w 0x206626984d50ec1 0x10ca40dc52108cd 0x1004219481d8652 0xca41fe8432903f)) (q (w 0x76c068818a9043 0x15e2411c25104a6 0xad423e48258946 0x11b41284827898e) (w 0x7407a446d8b4a 0xedc1b0401d81f2 0x20ae0ed829c9053 0xde2416c18504a1)))) (q (q (q (w 0x154c128481b9036 0x20c61c687e8905f 0x1602419c48b0d95 0x204c36c4835896a) (w 0x20e601e8478906f 0x1241dc4c90e9d 0x20ac12845d78bae 0x124424786f69057)) (q (w 0x20fe0c48254907b 0x1c92416c5571059 0x59c127472587fe 0x210e26484fe9083) (w 0x482422c4c70b59 0x93a423c24f03be 0x10e4233484983b6 0x21363da85a49097))) (q (q (w 0x7f633681fd0e05 0xd8a427c1450539 0x7743da485187ba 0x9bc13681ae90a7) (w 0x201e051880690ab 0x9ce0d481ad04e5 0x11ca42bc53f0b49 0x212414e4859887a)) (q (w 0x3ec01083649093 0x216e29b85290152 0x16ac2d384e10f69 0xb243cf861e90bb) (w 0x1b3242fc2a70f3f 0x153c42e48618922 0x15fc29d845890c7 0x219e3da85a690cb))))) (q (q (q (q (w 0x16a62d485330b55 0x1c22d5c3170e25 0x9a40434071807e 0x36e06d8756810f) (w 0x1f7a134c5490fa5 0x152443247138a9a 0x1f0e2ab87c28fa7 0xbf23efc1410531)) (q (w 0x154c23642fd87e2 0x1d76113875c88db 0x122eac5d50009 0x174c00245cd8b9a) (w 0x174e30281a6800b 0x69a302c607034d 0x18ac16441a78c16 0x182e31682c88c0f))) (q (q (w 0xb22315c6310591 0x18d4164462d8c66 0xd1e31d83468593 0x10ea318c6450875) (w 0x19542f5443b8c86 0x174e32a85d28bd7 0x17da303c6550c0d 0x195c2e645f78cae)) (q (w 0x181632b86048b9b 0x177a305c6570c15 0x194c2fc45df8ca6 0x180632986008bf3) (w 0x189230fc6530c3d 0x194400246258ca6 0x69e32881a6800b 0x179a315c6510c55)))) (q (q (q (w 0x190431345e78c82 0x18ce32086388c4f 0x175231ac6410c7d 0x190431645d58c82) (w 0xd1e32083468c5b 0x17f230cc61b0c31 0x186c2f945fd8c36 0x178630d85e08be7)) (q (w 0x93a2f4c61b0bd1 0xb3438d461b8f86 0x18ee291823e8c73 0x116231fc1550ff5) (w 0xedc2a0857d0942 0x19062a6836106ca 0x8ea321c155089d 0x1b22322c1550ed2))) (q (q (w 0x8a43cc4651891e 0x8f40a986538456 0x155c23c46558482 0x7242c146578306) (w 0x8f23b4c4c50e37 0x2a400547c3844e 0x123435547fb814e 0x123436448658d4e)) (q (w 0x1be4246870290d3 0x120c24686fc90d7 0x1da63b4857e90db 0x1c842b4835f05d6) (w 0x214a437c3dd0a96 0xa642d385a9037e 0x214e2a88413053a 0xa72438c1550475))))))) (q (q (q (q (q (q (w 0x21ce14c88550412 0x8f243ac2a106cd 0x7043b547778eee 0x1e623b5c5850b06) (w 0x169a43bc16b02e2 0x8240d748798ad2 0x2c42e7487b842a 0xc6c18f82c88163)) (q (w 0x21fe2b183a890fb 0x30a440c53f0b0d 0xa12441c0050bda 0xa3a442c6050c2a) (w 0x35c044488783f6 0x192425940d786a2 0x12c2eb48898c5a 0x223611782469117))) (q (q (w 0x21e2447c3e70845 0x224e2a888918826 0x131244ac55110f1 0x91a176c58105da) (w 0x16cc44948978a4a 0x223e1dd888e9127 0x91244cc08d0ba9 0x5b4124489b8a3e)) (q (w 0x227e2d98878913b 0x18a058c0b50161 0x43e0878111012a 0x15f2450c55d1049) (w 0x69c30b48a38796 0x22960458362834f 0x15ea453c4110705 0x15442d645618ac2)))) (q (q (q (w 0x13340b584649153 0x7440e98596899b 0x7440e9859a9157 0x22be3058636915b) (w 0x191c25848b1864e 0x22aa459c1b50c0e 0x226e0e881cf1136 0x1882258c1b50961)) (q (w 0x188600b82a50bae 0x169a44ac5af1129 0x36400548b58aa2 0x74412248b781c2) (w 0x22ee01a84669173 0x118a45ec4390895 0x22ea45fc2f905fe 0x173c30948bb8066))) (q (q (w 0x230616a82a48c27 0x145a461c4130e0d 0x16f4355451789b2 0x113a462c6ad0d3a) (w 0x173a227c2db05be 0x192a463c62f011a 0x12c625888c98c1e 0x9dc465c5650b31)) (q (w 0x16bc2d986bc919b 0x1b042de8704919f 0x16dc38348d1919e 0x234646887030d7e) (w 0x22ea469c4d90b51 0xd241b348d58872 0x236620986d091af 0x22462a885af1121))))) (q (q (q (q (w 0x15fa3f0c04f0fc1 0xbdc2ca48db8942 0xa2a46ec3ed084a 0x110c29348df84ee) (w 0x1f363e685788887 0x171a470c1b50af9 0x238e2d385ad09b2 0x1b32472c3e30705)) (q (w 0xad447248e78b7a 0x230c2d348e5815e 0x86428a48e98e0e 0x23b62b2859691d7) (w 0x1832475c4c711d5 0x11d2477c1e903e2 0x16b2478c4dd030a 0xd241c548f38a76))) (q (q (w 0x85c105884c91eb 0x50414d484d8b6e 0x15b42c048f7843e 0x23e61e584228b03) (w 0x23ee2d1853b08e5 0xf9e1f683e70c59 0x23f6205841105a1 0x109a47fc0df0e95)) (q (w 0x82c0d749018642 0xd440054903842e 0x12ec1f08720920b 0x241e03480768977) (w 0x24261098207035d 0x91245fc8bf0849 0x922485c27902e6 0x18242ea80b102ea)))) (q (q (q (w 0xbcc231490d8c1a 0x22fe45f890f85ee 0x11ac488c30f058d 0x244e1ea82d088d7) (w 0xdfc162491587b6 0x12ba1bfc045061a 0x17b405f49178c8e 0x6c03240bf800a)) (q (w 0xa2a00dc07700f2 0x2bc127406584f6 0x246e2a987da9233 0xd8248ec5bb0afd) (w 0x12d42bf491f87ba 0x2b400480609243 0x704111406181f2 0x248e42a82988447))) (q (q (w 0x1612492c0cd1092 0xa72111c29f0446 0xa7e14c826d1206 0x2132493c0d501e9) (w 0xb1a426c54f09b2 0xe141c383fd007a 0xe4406787529253 0x20e601d88388ea7)) (q (w 0x1a5a495c01f0e25 0x1f6a496c693091a 0x16f414f492f8b66 0x3543b88386853f) (w 0xe1418682c69263 0x32c07c4933870e 0xa9a02bc0570276 0x16b249ac5c90c3a)))))) (q (q (q (q (q (w 0x49421145ab8b56 0x210e2438842926f 0x1ca22d5c53f0b55 0x10f422949398796) (w 0x24f61a483869277 0x6142738857105d 0x24fe021818a90af 0xd624a0c1e709fd)) (q (w 0x133c2ca4943813e 0xbf617e8302928b 0xa52181c34906bd 0x48a4a3c14110f6) (w 0xf742c24123820a 0x5360a688729293 0xa3a439c0e11279 0x15742cb48e191c2))) (q (q (w 0xe7c1d283589297 0x253605c8378874b 0xd8a4a7c43d0a8d 0x39a012c35f004a) (w 0x254e0958951812e 0x108a1aec09906b9 0x78c09049558262 0x28c3b349578b52)) (q (w 0x153c26c85a292b3 0xd241c7872692b7 0x257618c842c8e4f 0x137c4afc4030b51) (w 0x258e11387e692c3 0x3d24b2c555070d 0xabc1b34967827a 0x25ae20385a892d3)))) (q (q (q (w 0x137c4b6c4150b51 0x25c6113838892df 0xe1a428c54b10a1 0x108a4b9c385061a) (w 0x17c0784975826e 0xba41b249778276 0x1844100497986c6 0x1c4615f87108c23)) (q (w 0xe124bdc3db06c1 0xe0a4bec381008a 0x22c32042c18582 0x25fe11d823d029e) (w 0x25f2490c5491241 0x10ba4c0c5330a7a 0xa2a4c1c5bf0296 0x13244a549858252))) (q (q (w 0x26262038430930f 0x3b24c5c21d0a31 0x4fc21a498d80a2 0x4b6096828e931f) (w 0xb022c0c4b50b01 0xfdc3b942c181a6 0x20d62a488348ee7 0x26461fc856f0769)) (q (w 0x264e18383090b51 0x15fa4cac97d0015 0xb9c1af89978a7a 0x1f0a4ccc54b05c6) (w 0x52c219499b8116 0x89c13d8246933b 0x26860fd8500933f 0x11524d1c3090a21))))) (q (q (q (q (w 0x138c28849a5829e 0x26a61638380934f 0xe124d5c34f0709 0x1d7a4d6c34f0816) (w 0x16bc2bf49af8b76 0x26c62a48569096a 0xd7a4d9c5530b59 0x1c824dac3dd0a96)) (q (w 0x9524dbc3dd0b62 0xf449849b98306 0x8f2498c5590076 0x15643f449bb844a) (w 0x131c3cd87748fd3 0x1e6e233846302ce 0x24124dec71f0491 0x15541c183850586))) (q (q (w 0x7760ee84ee920b 0x942101c2030eb5 0xcf41bc475b8aae 0x27062a78472937f) (w 0x270e16f839f0591 0x5da4e2c02702c9 0x271e231846703ae 0x214a4e4c43d0cad)) (q (w 0x1f42429c5b9028a 0x1f408d47d18786 0xf5c1a787728237 0x272e066824e8ee7) (w 0x194c11e49cd80e2 0x273e1ca80f48ca7 0x89c1158019017d 0x27461aa823d0482)))) (q (q (q (w 0x56a4e4c4951391 0x17542fc80bd113a 0x15f24e9c60d0c12 0xc5c27649d58372) (w 0x275411d41e383c6 0x92401b837893ab 0xbcc15e49d7817a 0x9ec1f5878293b3)) (q (w 0x277609888f893b7 0x39a4efc79f1181 0xf8c1bb49e18252 0x193a4f2c5ad13c7) (w 0x1d541bb464f8c4a 0x279e09e82988eab 0x27a626c854f0fb5 0x27ae0ff8139051d))) (q (q (w 0x16b44f6c53d0715 0x27c60a5829c93df 0xa524f9c3cb084d 0x49c07649f5827a) (w 0x34402c80f093ef 0x27ee118825093f3 0x200a3f9c08b0fe5 0xc1c21a4205840a)) (q (w 0x25d61f5897493fb 0x2374179851d0f45 0xdec413875491bb 0x93c12880af0a86) (w 0x27fe1f588278aae 0x212a500c137051d 0x9c158484b8906 0x280e04587508563)))))))) (q (q (q (q (q (q (q (w 0x20424f4c5af13d1 0x120c46a4a058906 0x2666172899891ab 0x21ca2c0c5490b01) (w 0xf6431c48738ab2 0x1206240877c8c73 0x21ba3bec4831179 0x155c42b486f8b62)) (q (w 0x5362df814c90af 0x11ea471c54f11c5 0x113223bc4770a6a 0x226223dc43902aa) (w 0x20cc3454899812a 0x20364068674940f 0x1e7223dc48308f5 0x56411f4a0982aa))) (q (q (w 0x28362d887949417 0x1922507c16f0491 0xba415846338c66 0xba61cb842e8563) (w 0x802324c55310f1 0x16400542018c26 0x284605c80e88c27 0x284e2b485530a8d)) (q (w 0x2a50ac0b306ed 0xadc3cb4a178192 0x182c31e83f49433 0x28761db84269437) (w 0x8be05d822f0491 0x287e1c9814b01f5 0x1b3a510c2030539 0x4bc2134a239272)))) (q (q (q (w 0x288e51186d0944b 0x1054513c40d05a1 0x28ae43486cc9453 0x16762cf859d0a8d) (w 0x20922cfc4e70b59 0xc8c36647a18f42 0x27f64fe842e945b 0x28be2a883ff0715)) (q (w 0x28c60e781d70a01 0x302519c51d1289 0x30612382450066 0x112c16e84a70ec1) (w 0xfbc2ca4a35889a 0x1c742cb45638ac6 0x28de31482bc8e3b 0x28e61f783f10ec1))) (q (q (w 0xb422c4c2290b11 0x1922198c3310656 0x130c2bf4a3b8b62 0xb5c2114a3d8ed2) (w 0x180c0bc4a3f884a 0x120c3544a418baa 0x180c0bb4a438d4e 0x7d43b04a458baa)) (q (w 0x125423a4a479162 0x176a524c43d0306 0x292e02a85db8b92 0x17ee0ad85d50bf5) (w 0x2936304860102ed 0x293e124852308c9 0x5ce0b982810f49 0xd442ac80d90709))))) (q (q (q (q (w 0x294e0aa823e94a3 0x67a3b2c765125d 0x1dea52ac1a1003e 0x354129477b8a7e) (w 0x1fa252bc5450a6e 0xb1c1c147e981aa 0x542fd4a59920a 0xa6a52dc23b047a)) (q (w 0x9c252ec1c90382 0x194a52fc1a9035a 0x90405b80110366 0x8ea530c0e701da) (w 0xf943174a6382ae 0x5f43d44a6587d2 0x1f223d4c24f0e96 0x26e2533c3d10146))) (q (q (w 0x2e412349b98aae 0x155c5244a69844e 0x29b601e82c494d7 0x11ca537c49308e9) (w 0xaf2538c475008e 0x952312c62f0c4a 0x5bc1224a7381aa 0xcf43d74a75844e)) (q (w 0x22be457832494ef 0x94a255c4ab0ec1 0x287a49fc251127e 0x153c2d24a1f8152) (w 0x47c041810494f3 0x4162eb8a368107 0x47e12c82b50fb1 0x1f6612485251299)))) (q (q (q (w 0x271622989c508a1 0xdda51bc3450a4d 0x153c4974a7b8176 0x29f60208122925f) (w 0x29fe06480a701ed 0xde2540c0d501f1 0xbd43cb4a83817e 0x2e444b894c950b)) (q (w 0x152c1a48024912f 0x1dc41c24a8787ba 0x2a265318a4c8ee3 0x66a545c53104a1) (w 0x2bc12c4a8d82a6 0x14e2ed8052951f 0x176e15c80bd1035 0x206e2af83bd0aed))) (q (q (w 0x2fa548c0cf0705 0x11c1634a938126 0x2a5e2ae8578952b 0x90254cc5d50c05) (w 0xacc1af4a9b829e 0x1dde04f8776953b 0x2a7e25384a50ec1 0x4fc067801d1209)) (q (w 0x2a8e19d83589543 0x1822020c041058d 0x8c0b24aa58162 0xfb42698594954f) (w 0x5c415c884a87db 0x212e13b88ec82e3 0x2aa61798a3306e9 0x173a555c1d50331)))))) (q (q (q (q (q (w 0xa220b6c60902da 0x2e43854aad83f6 0x1c2c0728722955f 0x2cc05b85d69563) (w 0x14040da84fc9567 0x2ade09b828a956b 0x177c55cc12700a9 0xbc3ec45df8c5e)) (q (w 0x109a3ecc0b90062 0x2af618f8abb8792 0x13f255fc0b912a1 0xb5e254857705ae) (w 0x15de2ac80df1061 0x20c613e82770c19 0x1952560c8d5137d 0xb22561c24102a2))) (q (q (w 0xccc28a4ac585f6 0x201428d8464958f 0x42c3e14ac98992 0x24061e389009597) (w 0x11920bac1750bb5 0x3da2edc1d503b2 0x63c11d4acd8152 0x2b3e11382890f4a)) (q (w 0x30606080050bd9 0x17b63f385250f61 0x2b4602580b701d1 0xaf401880370331) (w 0xbfc17a850095a7 0x2b5e2038a3a95ab 0x21e256cc0bd0bad 0xbec3a74adb8b62)))) (q (q (q (w 0x2b0615c8ac095bb 0xdd212ec25d0a4d 0xbe40824adf93b2 0x1a7456b86c095c3) (w 0x73c0bd4ae38d6e 0x65a572c1970336 0x1f642ef4ae7806e 0x28441d282db0546)) (q (w 0xbe41ac835b0e2e 0x2e4385833d129a 0x2ba605989348bbf 0x1b02575c2db016e) (w 0x24d2576c69d0c92 0x4c42f4aef8026 0x2bc61bc80e905f2 0xd6c16d870b074a))) (q (q (w 0x92a579c33d06b2 0x23bc147424b88c2 0x2bde0aa824095eb 0xd641ad870b15d6) (w 0x902575c099067a 0x2741ad8af98032 0x2bae19e8aeb013b 0xe945688ae915e1)) (q (w 0xcf41ac835b05b6 0x27404c8aeb15ee 0x55c120409d867a 0x166c1d18ac495d3) (w 0x2acc2ea88310b32 0xb6c04f82a315d2 0x1a2a1d1c0b70166 0xc455c409d813a))))) (q (q (q (q (w 0x2acc1bc80e901ce 0xb6c1f882c90bc2 0xd6c15183a506b2 0x2aca2f0c33d013e) (w 0x2b5c3384ab995f2 0x2bae2da82e8958b 0x2bc634f8ad70da1 0x1d8257dc3f905a1)) (q (w 0x2b2257ec2b702d6 0x62423c4aff9082 0x2c0e29982529603 0x2c1617982fb09f9) (w 0xcf41ba8035017d 0x27433a4b078e16 0x2c2e0a882409613 0x1f9a549c0a51525))) (q (q (w 0x24d2583cb070456 0xd405d875102aa 0xd6c16d870b06ea 0x2c1e583833d06b2) (w 0x28c58381530481 0xa7c37b4b07813a 0x2c3e268859a961b 0x554113815108b5)) (q (w 0x136421e89c088b7 0x2b5c37d4b118926 0x149a589c6a70dd6 0xef4317443b8876) (w 0x7c41474b15879a 0x2c5e03d80be83e3 0xd641ad82db1269 0x2940a987509633)))) (q (q (q (w 0x24d45778a8c9637 0x2a3658686b8926b 0x15a449086490d55 0x16c42d786ee961b) (w 0xf8c5898b0d163b 0x23ba58fc6cf076e 0x2c7c1ac4b218452 0x2c8411f4b1f867a)) (q (w 0xc0008153126a 0x1ec458f493590be 0x2a6c3e94b1f867a 0x2c8e25a85bb0fa7) (w 0x24d23e9c4b50fa5 0x2c8c37983e90c5a 0x2c7c38386fb0e0a 0xe941db82db0542))) (q (q (w 0x28c19e835906b6 0x19243524935960e 0x2b9e0188ae6963f 0xde4019802d032d) (w 0x28c57b4ae795ce 0xa2249ac9351647 0x18b441887e71642 0xd6c58582db1643)) (q (w 0xfbc19e80a306b2 0x24d649a8b0707e2 0x2a34375814b0d71 0x1b3c546c7d30cfa) (w 0x1c12592c2a111a2 0x2c3638186f7161a 0xedc58687b11649 0xf8c19e835906b6))))))) (q (q (q (q (q (q (w 0x1ada586c0a311a2 0x2a34592c5bb0b7a 0x4f42df8924951b 0x1a0437786bd0d56) (w 0x27340904a8d951a 0x3341998329139b 0x1bc439985c10862 0x1afc34186ad0e06)) (q (w 0xd6c1db82a1151a 0x2c341f580a306b2 0x24d459183e3067a 0xfd2199c09d160e) (w 0x140c31e841b1642 0x2c2c16d88890c16 0x2b541ac835b074a 0x2b1434243f583f6))) (q (q (w 0x24d658f86f28c7b 0x2c1c19e80a307e9 0x154c44f43f58666 0x8a443b8464951b) (w 0x54c0a885230456 0x131c120823d0d52 0x227c2d485530a9e 0xbc40a689cc90ef)) (q (w 0x1abc50d813d019a 0x2b8c49a88770d0a 0x14fc129487787c6 0x1bc42a980cd101e) (w 0x21dc38386830d5a 0x16fc379487785b6 0x2b1657185b3139b 0x1c1c35f85b90de1)))) (q (q (q (w 0xd6c1d28877158a 0x1ada43bc33d06b2 0x1b02562c5b30b62 0x21da4e6cac5139a) (w 0x192434e48778146 0xcf43d88876958b 0x21de1fa8b07013a 0xba2492c13d1249)) (q (w 0xd4c492867b028a 0x1a7c1f583e306d6 0x130c44049258d62 0x21542ab861b04a6) (w 0x48401f81df0316 0x4f42a480cd049e 0x16fc33d86a50dd6 0xd641db89250d62))) (q (q (w 0xfd41f1809d067a 0x28c43b8b0707d6 0x16c0fe81989103 0x8f404580f10092) (w 0x94c11282330016 0xfc0ef818b0aae 0x1ccc127812102ce 0x220434186ad019a)) (q (w 0x2741fa887707d6 0xccc2788b0707c6 0x270c11585d6807f 0xd6c31f823f0546) (w 0x2a0a0efc15506b2 0x77c151822b05f2 0x55419e835b047e 0xfc0aa8ae70146))))) (q (q (q (q (w 0xfe583809d067a 0xfa04ec4d914f1 0x1364537403f92c6 0x169a0efc54f087a) (w 0x201c01f41fd8aa6 0x5bc234403f867a 0x1bc44e689348547 0xcce1f183e907e2)) (q (w 0x10ea1fac1f90259 0x114221dc58d0992 0xf141ab458d8a76 0x2206249845090ef) (w 0x140a446c0bb1119 0x131c2d4492583f6 0x2202537c2a31387 0x63401f4881887a))) (q (q (w 0x2a0e13c860c807f 0x275a583c51f0af1 0x8744274b0d844e 0x3343d44b1f8b82) (w 0x21762a9885c9643 0x1d2c4bb85ab0241 0x16ae2a989f9019a 0xc0414c826d0405)) (q (w 0x2c8e2d989f9827a 0x288614c826d1441 0x1be065806f0241 0x56a065c8bb138d) (w 0x147c11d49c7888e 0x296c0d98288964f 0x117c0bc4b298476 0x2cb604f867a9657)))) (q (q (q (w 0x1152597cb270af5 0xb4222ac499096a 0x78c0904b318982 0x219c2a785a91667) (w 0x167e2a7859e966b 0x29da4abc9571669 0x2bc4df4b35878a 0x2cde0c181e2937f)) (q (w 0x2bca3abc0d10ead 0x29822efc5df0172 0x2c74094828f03de 0xf8c50d89350666) (w 0xd6c16d85df0de2 0xcf459a867b165a 0x1ff453b839f007e 0x13b416781228667))) (q (q (w 0x6ac0c1823303c6 0x93c3a585ad0352 0x24d40668b210b5e 0xf8c35285530ad2) (w 0x1bc401f86910666 0x6ae4b187fd166a 0x6e4199c5f502b5 0x642bc85c9088e)) (q (w 0x1ddc11e82410a3e 0xfc04f80b70166 0x17d631e86828bbf 0x1064399814515c5) (w 0x16a42a781e28c7b 0x1a742d88781113e 0x2cdc2d447778d5a 0x1afc2dc824f0f02)))))) (q (q (q (q (q (w 0x1e045468ae28f03 0x106431e8aeb0eee 0x7b60f6828e8c7b 0x4340db865300c6) (w 0x173c2f285f101fe 0x4a42c482410032 0x2bc05b80b30c7a 0xd6c50d82f906f2)) (q (w 0xcf41b583530bea 0x10641cf83b707c6 0xf440518b090356 0x26ea086ca77079e) (w 0x3342d5874b0116 0x43409f81aa836f 0x1a6456b8686879f 0x16ae57186be8b13))) (q (q (w 0x1a643438a8d0d11 0x17c601f85888bcb 0xf3c2f881b70d3d 0x29dc1f1810d07a2) (w 0x2cac293410d8356 0x1b444b1810c8357 0xd455880be821b 0xd5c1ba8423002e)) (q (w 0xcf4385872300f6 0x19d203dc10d078a 0x1ee086807b155e 0x22c2118125139d) (w 0x10641b583530e46 0x43403d870b015e 0xd4549407b878a 0x1ec36341b786ea)))) (q (q (q (w 0x15e42238b1880f7 0xd6c28f822b0032 0xf3e19e823d0482 0x18f22f8c0af0e95) (w 0x1ff4057836b080e 0xcf41a98359076e 0x2c24051810d0e16 0xf3a31ec96300f6)) (q (w 0xf3e01a85df1526 0xdd401a809f1525 0x434385833d0bbf 0xf3c2fa807a8e47) (w 0xcf4086870b06ea 0x18340f6805480f7 0x17342ea8ae90bba 0x904076801915de))) (q (q (w 0x2cc3f381290452 0xd641ad82db00f6 0xdd401a803f0e46 0x43431e870b067a) (w 0x8cc4dc407b92c6 0xd407189d083db 0xdd419e835b06b2 0x28c03d810d0e16)) (q (w 0xa3203dc6d1067a 0x195a086c27903de 0x112a146c9b90a86 0x204c03d43cf8942) (w 0x17d60a286a48897 0x514510463d8e2e 0xa040d546578b7e 0x6ae12382490b22))))) (q (q (q (q (w 0x279c1368203109d 0xa3a391c5bf0e2f 0x13442cb47778366 0x1ff63ab800a8f03) (w 0x155c4e488171491 0x213e09e829e9027 0x24d634186570ce5 0x273e2dd83290861)) (q (w 0x29262e085bb0d7d 0x217c2e78ac10d95 0x89411580191372 0x18bc1aa87e70482) (w 0x25641f880cd05b6 0xa2242fc07b07de 0x20c451c8a619156 0x217c53b4a3995d2))) (q (q (w 0x644e3485f8d3e 0x271e2bc82410372 0xa9a549c4d109fd 0x147c11480191472) (w 0x18b41aa87e70482 0xfc416d86070c3a 0x2bca153c07b07de 0xd5401f85e11572)) (q (w 0xfc41f782db0592 0x24d433d45e180f6 0x1ec1f582a70bc2 0x29dc225885f12b2) (w 0x211c2df89228bc3 0x1a1c066813f0d12 0x211c15387ae908f 0x2c24348844b0d32)))) (q (q (q (w 0xf8c1f589590bc2 0xa9e03d803f067a 0x24c05285cf1629 0x271a049c35b06ae) (w 0x15741aa8b150bf2 0xd43a782fb0126 0x1c2c394833d06ea 0x24e153807b007e)) (q (w 0xd6a052c4970519 0xa9c19e870b0bbe 0xd5e2df86b0851b 0x126425a85490b19) (w 0x2be458c444b9242 0xd5419e83a30166 0x1ec01a89d1006a 0xa9c385833d06ea))) (q (q (w 0x1ccc524877e8747 0x1ac432b84190e06 0x181430a82828b1b 0x22b40da85650bbf) (w 0x2c1428085950b36 0x2bfc31282f305f6 0xd41d183bf0b1a 0xcf438580af06ea)) (q (w 0xb6c04982a700f6 0x56c11f4093851a 0xcf43d886c6851b 0x1c2a049c69f0126) (w 0xd644a182a7036e 0x88a049c093067a 0x24c34541b790aa 0x117c15e4093807e))))))))) (q (q (q (q (q (q (q (q (w 0x180c2c886270a4e 0xdcc0d58249048e 0x643cb41ab87e2 0x28c1ad823f05b6) (w 0xfc40d583790176 0x2c34113803f07de 0x66049807b067a 0x2abc38589d112b1)) (q (w 0x24c19e8b0d0032 0x3d200cc33d0f5e 0x1ee066803f827e 0x2112049c81708e9) (w 0x29b40d040bb87c6 0x88e0af82688357 0x273a134c4dd08e9 0x138c28a42a7880a))) (q (q (w 0xe8e2dd892085b7 0x1da42bf82e7131d 0x12ae25484aa877f 0x1c5418789090355) (w 0x60c4dc80a50462 0x6ae13e8a60814b 0x16b2271c4c708ed 0x1d822c6c12103c6)) (q (w 0x12ba1dec3cd077a 0x27ec10145e19192 0x180e56f84208407 0x10d2099c1330f21) (w 0xae450c4699865e 0x138e15a84e28e17 0x2a0a399c5d51061 0xcbc168479184ea)))) (q (q (q (w 0x9023d7c3290f2f 0xae440047b18022 0x54c22d4801816e 0xddc0578afe88b7) (w 0x16941898878902f 0x4d43de45a58ad2 0x15b4176876a8f7b 0xa6c43d8209042a)) (q (w 0x4d609a898c842b 0xbb612885d1127d 0x1baa296c52d08e5 0x24b22e8c691091e) (w 0x2184345483d907a 0xa8454d8456908b 0x139c49748478ece 0x1234375485f90aa))) (q (q (w 0x139c23a48c98dde 0xfac49b82989247 0x4f40668848925b 0xedc29d85d8925f) (w 0x152425a875f106a 0x24e04984788bb3 0x2b0a49ac53f1605 0xca41684937816e)) (q (w 0x1bdc24386f49287 0x263e2d986d092b3 0x21524dcc1cd1585 0x240a26ec51109ba) (w 0x1f1449149c78b02 0x256a3e2c54f035e 0x83440149239452 0x121624288bc93a3))))) (q (q (q (q (w 0x6f64e281bd08a5 0x1f6a45ec4931275 0x33407c493b89da 0x28661f1864893f7) (w 0x271251cca290c91 0x8ea524c57f0a76 0x116c11d4a618eba 0x29de16c888894db)) (q (w 0x24ea541c2290ec1 0x169457d493b8b4a 0x2ac60c28258955f 0x26ca55cc1c308b1) (w 0x8ea560c0cd1666 0x155c5584ad782a2 0x1fa61c787e89563 0x203a543c38d150d))) (q (q (w 0xe3c53f480f8b72 0x23c62ab88f094ff 0x1dc2258c1b50961 0x16dc3bf47718ab2) (w 0x2a862008aa095bf 0x2aa2052c4970149 0xe445504aa985ea 0x2b8e18284729543)) (q (w 0xefe2b583d7077d 0x2bae299853f04b1 0x3ca26bc64f09ad 0x1944345464f80b6) (w 0x121c245869695df 0x2bbe577801895e7 0x6423f80a3108d 0xf5c1fd842e908f)))) (q (q (q (w 0xa8443b86c695f3 0x11fc19e843d08a2 0x2bbc25a85490032 0x94a43bc019140e) (w 0x2712581c5350a86 0x70e21e88bd0386 0x12d42a4847f140e 0x2bbc43b85bb0bb2)) (q (w 0x176600c847f067a 0x11e415a89bf0c35 0x6423f8557030a 0x17644224877887a) (w 0x120c38045d98032 0x111412049bf8df6 0x11e42a18258888b 0x1e8c1bb82b5015e))) (q (q (w 0x1d9a577c3eb0aae 0x1b240518019088a 0x1d9e24186ca888b 0xa3c0f387bb0a31) (w 0x9040a784548a33 0x176419e835b0542 0x19fa1adc4450146 0x1b22222c67d0906)) (q (w 0x21b44ac44558ece 0x150c11887c48ecf 0x623adc1830eb6 0x204a3ddc35b1456) (w 0x6423f88770eb6 0x6423f843d0446 0x17662ec87bb06b6 0x1eec2a4843d108d)))))) (q (q (q (q (q (w 0x1eee1ad86cc8eb7 0x1eec3e2c4870d95 0x1c222ecc0190bb2 0xd6c00c875b12c6) (w 0x1f14366435b8bb2 0x1d6e115823e8bb3 0x39a3ddc0b301cd 0x56432947c5816e)) (q (w 0xdd2409cae90482 0x189c31689d90742 0xe8405b83768c4f 0xe8618d862d0c4e) (w 0x15fa0bdc02f02f5 0xcac21646278ad6 0xf641f082d08657 0xf8c1f58aec908f))) (q (q (w 0x217e42f873a90db 0x1daa011c02306c1 0x1b7a104c29b0412 0x90243bc6db13d2) (w 0x3b40c9c28f0326 0x108c50c869a92b3 0x1c6c39049d992ea 0x15fa38dc54b0ad2)) (q (w 0xedc49a85830392 0x39c057861b13b2 0x256434686870a96 0x21b4211493586b6) (w 0xfac54686d090db 0x21b6436842307c6 0x25662a5885f0da1 0x200c42a487790ee)))) (q (q (q (w 0x152c10f81410412 0xc6436186cd0cc2 0x12443b83eb084a 0x200e1ad813501da) (w 0xd0c43bc5d710f9 0x109418d81050f46 0x256436149d987d6 0x39c02780b313b2)) (q (w 0xd6c4018ad101da 0x21b41db86b108ba 0x2152401c68b126a 0x19743ef886d9372) (w 0x1a74343813515a2 0x200e09589351006 0x94a49ac63f0ded 0x2bc2ab89599376))) (q (q (w 0x237421249b981ce 0x175c1f582c91377 0x2bb646883bb0792 0x1aba582c1930d0d) (w 0x1a7446285b313b2 0x39c02780b3160a 0x26e43438ad101da 0x200e401845d0aea)) (q (w 0x1084301834310f9 0x26e611282588c07 0x26e2401c12b1005 0x155c42a823d030a) (w 0x276657380be9373 0x1bca401c8030ce9 0x1ac2582c5bb0b5e 0x64e34580ed0326))))) (q (q (q (q (w 0x128431fc48f0c7d 0x2b960a98ae49613 0x64e0c981290d61 0x8ac38f8ae106f1) (w 0x1ac0904ae18a4a 0xd6c3614b0d880a 0x4841838078962b 0x614575407980d6)) (q (w 0x2c6614d85830ed6 0x2c6258ec8030d8d 0xf742a580af1372 0x2b8411e49b98b7e) (w 0x11744dc80e9009e 0x6cc28149b995a2 0x26e43454b198372 0x64c58a8b1d028a))) (q (q (w 0xa64092863c9373 0x1a9456885bf10da 0x200c0c989b90d0e 0x2a3c4f041938cea) (w 0x20c231ec23d044a 0x1c5408f480383ee 0x14742ca84c708ee 0x47e2ab83eb15de)) (q (w 0x18f223bc27d1025 0x26e62ab81930306 0x200e1458803051d 0x21fe1f7834310fd) (w 0x6724dcc9b90d61 0x3a402482031536 0x26e40c185571232 0xf8451441938326)))) (q (q (q (w 0x1abc2a7885f113e 0x64e0c9869e8407 0x19d2101c54b0405 0x8a411e41938326) (w 0x64e3e18192913f 0xdea3bbc7770481 0x246605e8249006e 0x200a4dcc2a905a1)) (q (w 0x60c08f43a18742 0x4dc51f83a0823f 0xfac4ba842507d6 0x25c0c943a1826e) (w 0xbec1a188b08327 0xdec3de83770eaa 0x5444e947bd87d6 0x26ca401c22702aa))) (q (q (w 0x64c33a4975898e 0x226c0c7817893a7 0x17342ff82890476 0x5e63d6827b044e) (w 0x1e8a44dc34514f5 0x1c342cd816709c6 0x138e13d83eb0f1e 0x1e3e14081690f49)) (q (w 0x10d425083191249 0x34441f49258afe 0x155c11e82250016 0x274c04580a70152) (w 0x7ec0ff865a907f 0x7b606381ec83ff 0x274a4f0c0910ba9 0xd6c3a1883f00f6))))))) (q (q (q (q (q (q (w 0x1aaa41fc6c713a6 0x4b432e4a7b8f86 0x1cd402c81ff0f86 0x2a453d800b00ae) (w 0xfc1c9808b014e 0xfe4e98393107e 0x1a7443685bf0531 0x1643e1812d8d0e)) (q (w 0x2c09f802b01f2 0x22c01f8393107e 0xfe4e980a9014e 0xfc09f839301e9) (w 0x2a4395403f93a6 0x8407d41ff814e 0xd3448f813f0016 0x274c1c981ff10a2))) (q (q (w 0x1cae18482d08d0f 0x4fc21642e385c6 0x11f4171837707c6 0xd2c34380450086) (w 0x247c29b833b0a82 0xe4c1ee81ff10a2 0xfe01f80af13a6 0x10ea021c0bd1139)) (q (w 0x23b4123859906de 0x116c2ea827f0aca 0x1d0a0ffc2270086 0xfc36342e386b6) (w 0x27f431c8796807f 0x16ec1c983dd086a 0x274c01f836f827e 0x5543fc88708877)))) (q (q (q (w 0x1506045887488fb 0x1a1e2a58af70c8a 0x902171c2e313a5 0x1fce0aa86450fe6) (w 0x1fe634886eb0ba2 0x161c120853d1149 0x124c45e81c3029e 0x70e2a587f9096a)) (q (w 0x5c57380bf15c1 0x191412085250456 0x1bac2e8815510e2 0x2b8c28940bf8d22) (w 0x10f425a8493037a 0xf8416884db017e 0x29417181c307b2 0x152c071845d06d6))) (q (q (w 0x274c06685570486 0x8ec00a8178817f 0x223405e82270f86 0x1a9422e827b133e) (w 0x12d445e4179817e 0x8ec438814f0dd6 0x2c9435b89f90d22 0x2fc352822702f2)) (q (w 0x10ec379854b13a6 0xacc4da403f807e 0x5e62a488bc817f 0x292201fc03f1629) (w 0x154c2d241bd84de 0xace0508a0a8387 0xb8e120822b0c41 0x2a3449d81170ed9))))) (q (q (q (q (w 0x24d208bc5531442 0xf8439084a10982 0x45c51c869715e6 0x25c37e8abf0d56) (w 0x174634086bd0256 0x1cea348c227141d 0x137c42a82d107b2 0x16a23fcc54b09c2)) (q (w 0x12ec3fc883f9452 0x160c08182708ff3 0x14dc1ec83b50e36 0x152c4b785a705a2) (w 0x21d62b484bb1452 0x105a44ec7f90d61 0xc5608e8119062a 0x94629b854504a1))) (q (q (w 0x2afc35787bf0ed9 0x105e42a80970256 0x27e410e8685052e 0x39c04b89368f7f) (w 0x23dc33748a5812e 0x1a42476c097026a 0x4ac45249358172 0x190a49bc855039a)) (q (w 0xec409045418a82 0x1e603480790232 0x14521d8c39906c5 0x199a321c4bd037e) (w 0x15ac4dc4a7b8646 0x2b0a225c9210896 0x2472547c09715a2 0x21c429e8523079e)))) (q (q (q (w 0x5541ee854b0d0e 0x21540e68a8e879f 0xf3e1e786c8951f 0x22c3e94a9b8ca2) (w 0x14523e9c54b06ce 0xc4e19489cf0626 0xca622c8aa706cd 0xa9a189c1450625)) (q (w 0xb6a148c3130522 0xb6e13688551206 0xa4619482911371 0x246a189c4bb1471) (w 0xfe44ad4aa789be 0x89c1c4867a9587 0xc4e1898ae18d4a 0x6ba571c8470895))) (q (q (w 0x15b41118909134e 0x88e24c84b50a76 0x8f4484c0970ce9 0x99c4c849a7844e) (w 0xb444c8c2710696 0x152c25d873f0e36 0x25843684aef87ba 0x152c01280be963b)) (q (w 0x12f413840bf87ba 0xed448e858304ce 0xf742a5856b0696 0x88e111844a923b) (w 0x260a592c4c712d9 0x13041ee839315f6 0x2b440964983936e 0x15d42c480970bea)))))) (q (q (q (q (q (w 0x2a3433a8971050e 0x26dc4c18b3107f2 0xf744c8873e825b 0x266416845898a96) (w 0xe4c0a58435077e 0x2bda1dfc3dd0a96 0x52c4fe45f5812e 0x13ac4af49838726)) (q (w 0x152c1ee873f10aa 0xe4c4c9842a9323 0x20c0904a8d8806 0x5d404886208107) (w 0x10e4224835b0f86 0xcec4f188788c43 0x1f0c04583670a6e 0x16a21b3c0b90a96))) (q (q (w 0xefa4f1ca5f09da 0x26d21dfc3dd1306 0x152c4dc8b31132e 0x297c49d499787ba) (w 0x24ee1ee854b0e7e 0xa5a4dac14b053d 0x2bee2a9821d0eca 0x21c2595c27f0c19)) (q (w 0x28243454b2d85c6 0xb745964b338d92 0x5540b8847b0efa 0x1a9a596c68b06b6) (w 0x12ec5998b2d1472 0x2cb643886949473 0x2cce25d85691246 0x89c59989230de9)))) (q (q (q (w 0xb42491c4bb0ad2 0x894509834b154e 0x152c21f8b2d0d52 0x2b9c2ea443f8976) (w 0x8a4115801711de 0x21c432282410a4a 0x10fa477c48f02aa 0x10fe51c892313d2)) (q (w 0x28e421f89e90de9 0x248e0a3829e887f 0x213c342893711d9 0x4d445848ed8d82) (w 0x25c4478425117e 0x1ac442786750256 0x10e427888ed07d6 0x5543be82dd0906))) (q (q (w 0x274a51cc68b08f6 0x28e436586b1109e 0x10fe364843f0d8e 0xa3a51cc5251511) (w 0x10fc345813111de 0x6a21fc6c90d8e 0x19fa106c1a9041a 0x18b457a4aa78256)) (q (w 0x2545594af5911e 0x109446e8af4965b 0x2bd64668131147e 0x1342eb4b3387d6) (w 0x1eec3e282c91162 0x28fc447809701da 0x4d23ddc3eb084a 0x63c50247c5965a))))) (q (q (q (q (w 0x135c15e418f890a 0x1e8c23081d705f6 0x1c342cd87d5048a 0xfac4ed827b017a) (w 0x12c411c877c848b 0x2b1211cc28f1026 0x227447642bd8ff2 0x226c13f8a6c890b)) (q (w 0x20a258c2270086 0xc2c1838425024a 0x26e435882db0632 0x15b429e84b50fa6) (w 0xfac490875f0ad6 0x232c22d4083890a 0x226c258823b0086 0xb6c16844b1844e))) (q (q (w 0x145216dc3e107b2 0x156c2ca84c7138e 0xfac25a82db106a 0x1dc0e3801a85b7) (w 0x9c41338118838f 0x1a7406681c70432 0x23ac2ca41198962 0x20d42c0855b035e)) (q (w 0x197c035820d0232 0xb44095812f0ce6 0xf641f584b505b6 0x108418c812507c2) (w 0xfac04183b70846 0x20e21f868b090a 0xa3c18c81e70a29 0x1cb40904119884a)))) (q (q (q (w 0xc2c183832d0cb2 0x8343218270841b 0x46409281370272 0x1b441f58595098e) (w 0xa1c3e982af1372 0x156c29e84b51362 0x1d7c490856b0ada 0x1a6c4b788468233)) (q (w 0x229409d8684841b 0x137c18b866f038e 0x7e418c851505a2 0xa3c21381e703d2) (w 0xf6425a820d0262 0x83608c83b707c2 0x152c10687590da1 0xfac4aa420d896a))) (q (q (w 0x20c08c83b7041a 0x1e7a041c6c7087e 0x108c21288c10776 0x11240ac85e507c6) (w 0x10e43be8621117e 0x1a2434d885f0d2a 0x152c1ad85750d26 0x131416984a1107a)) (q (w 0x11f436441198392 0x866250820d907a 0x21ec48341198232 0x9b442a812f0cb6) (w 0x864133c1250d12 0x131417782e70232 0x50403b41198392 0x215432d887b00d2)))))))) (q (q (q (q (q (q (q (w 0x1a5c34487b904da 0x5ec0ca407787d6 0x83403b417b8336 0x131417782e70942) (w 0x19f203bc1190392 0x1a9c5478855125e 0xfac23e84b10d72 0xbbc08c807704ce)) (q (w 0x12840e484c505ce 0x1a1c34d4077907a 0x61c16241198df6 0x1a5424f847508e6) (w 0x1a5c344880510aa 0x13d437b418786d6 0xfac212820d0d0e 0x131c0c3820d907a))) (q (q (w 0x156c08c83eb0b2a 0x15fc299853b0a7a 0x20f403b87210a96 0x1ae441588548433) (w 0x49425886870d4e 0x131c0c3821904cf 0x156c08c83eb0b2a 0x1dec299853b0a7a)) (q (w 0x152c03b87210afe 0x2544634077907a 0x210c264818e830f 0x1de0418076831f) (w 0x21ec03681470035 0x1ee4212865b0632 0x127c23942198596 0x21ec036801b060a)))) (q (q (q (w 0x864092812f0cb6 0x9bc42a869513a6 0xb2c34b8689100a 0x131c106821987d6) (w 0x14f408c83eb0b2a 0x14ec2ad856d0ad2 0x152c16587690a66 0x131c10c8267107a)) (q (w 0x20f408c83eb0b2a 0x14fc29e853b0a66 0x1da42b4856d0ab6 0x20c03b854b0596) (w 0x466275896c80ef 0x1b643d806d0035 0x49409783190cb6 0x4643f284230842))) (q (q (w 0x211c136826f10aa 0xf841db836b0d12 0x215427585a8841b 0x8a40e68a348433) (w 0x55443888550a46 0xb4410c86fb0e0a 0x21c41138ac484cf 0xf9413386b90d82)) (q (w 0x99e1f183eb07d2 0x276216dc4150431 0x89c115871f0142 0x55443882410a4a) (w 0xb6c37d893705cf 0x4ac17342ef85a2 0x5c4ec42e78d72 0x1494115871f01ca))))) (q (q (q (q (w 0x19140aa88710482 0x1b442a40178962 0x29ec036c26f04da 0xbbc16880170dee) (w 0x1084092831905ce 0x20fa133c2670846 0x99c10642e789d6 0x1dc1db83d907c2)) (q (w 0xa6a03bc083107a 0x51c1044267824a 0x152c2a08af685df 0x1bec250853d0617) (w 0x152c39d85850b06 0x10fe52e84c4865b 0x70414b44858eb2 0x19ba24fc759098a))) (q (q (w 0x127c38283230fbe 0x12160928484893f 0x121409782150cdd 0x152c24f8427024a) (w 0x1a2c19683e1076e 0x4ac33a4215907a 0x1d64250847c865b 0x152c10a86b90d82)) (q (w 0x274a10ac68b107a 0x1ee437a866705de 0x156c1f586f7100a 0x1614250830b0b06) (w 0x152c2c1883d0a7a 0xc2c09282988617 0x1a043dc86588617 0x4d405c865c890b)))) (q (q (q (w 0x4d61f5848501ce 0xec2104c1410411 0xc2c34543b18a96 0xc2e0418077042a) (w 0x2a9c264812b0d01 0xedc496448593a6 0x20c03b82150616 0x23bc37b40778d62)) (q (w 0x856147868b03f6 0xc2e14781fb0d99 0x4c4041821500ed 0x20c366407780ee) (w 0x10c05085d6842b 0x127e44d82270f86 0x131c48d887d0d3e 0x1c84250842509fe))) (q (q (w 0x135e24884230776 0xc0224fc49f10f9 0x96c3b044eb83ce 0x2294338427184e2) (w 0x70c2068b308a2b 0x9c4275851503fa 0x7cc390871b0ad2 0x28fc26b849f03d6)) (q (w 0x108c1dd84250636 0x135e0a081c684e3 0x13f2138c2710da1 0x145624884eb9386) (w 0x10c050809110ed 0x135a299c2270f86 0x16a40f184d790f6 0x1a74101865d04da)))))) (q (q (q (q (q (w 0x145418c83230a66 0xf8c2b481fd07ca 0x1b4439084a10982 0x1dc345821504e2) (w 0x14cc21341e38106 0xb42101c42307ca 0xf8c1018ac50432 0x1ac26b42038846)) (q (w 0x1b04168866f04da 0x109c18c83230406 0x78c1db83d907c2 0x71a0f1c68b042a) (w 0x1c842608119066a 0x196c43d8069041a 0x1a6c1368855025e 0x49403b80830d12))) (q (q (w 0x176c306411983c6 0x180c28d856714ea 0x108424f83430752 0x5443e181070216) (w 0x173431185d70baa 0x10c11d81531136 0x13aa083c491044e 0x124408383e3083a)) (q (w 0xdd2083c7210942 0x149438f8655006a 0x140c11e8b0b03a6 0x80e20f810b09fa) (w 0x1a7c0fe81c3144d 0x1c8426081070ad2 0x19bc43d829c820f 0x41c360826d025e)))) (q (q (q (w 0xb6c4234107824a 0x8660df8220841b 0x1ac10c8993038d 0x297c168812f0cbe) (w 0xf640928083041a 0xc1c06241c787c2 0x1a14337806900da 0x9b442a812b025e)) (q (w 0xf840e386c105a2 0x49403b810707b2 0x1b608c821503c6 0x50426389410535) (w 0xc8c1f1865b0b52 0x13fa062c4270846 0x31413381e7164a 0x16942a7869515e6))) (q (q (w 0x1cec25083b7108e 0x1a5c344869b0eb2 0x2bc52740c58a96 0x4f40908af302de) (w 0x1a0426383170dfa 0x169455f85a90a9e 0x41e35e82d10d56 0x131c27f81e7052d)) (q (w 0x108c1f181198b52 0x4ec00d41c78922 0xb9c03586730442 0xb4432f869d157e) (w 0x7f40838323038e 0x108c21383e30632 0x2bc50741078ad2 0x10544ab82270dfa))))) (q (q (q (q (w 0x70c2d286ab0a9e 0x4620e1c12505a2 0x1d6426084a11452 0x264c00d41198a96) (w 0xb9c32f822100d6 0x124408c82d1025e 0x31408381250386 0x130426184a10106)) (q (w 0xf641db80770eb2 0x1b42a585690b06 0x2294340401b8da2 0x1aac42a81cd125e) (w 0x1a7a035c3eb0962 0x984141406d925e 0x19fc03bc779100a 0xb2430c806d13a6))) (q (q (w 0x28fc258888f114a 0x7341f5842511ba 0xa72035c06b10aa 0x1ac34540c5828e) (w 0x41e0c289fe80d7 0x2154095892f0d01 0x147c4a241198d56 0xeec585823d1112)) (q (w 0xfac1e4810b0406 0x1b60368854830b 0x8ec0728153162d 0x147c28d88bb047a) (w 0x274c55385950eaa 0x12441f5806d090a 0x1b61f584b10232 0x1a2a08cc55b11b5)))) (q (q (q (w 0x20c00d806b00da 0x1b628e881680d7 0x1ac35841c3900a 0x71e516866a80d7) (w 0x19820f1c3eb0961 0x19a2101c54b05de 0x4d2104c54b0412 0xa5c43d876b105a)) (q (w 0x80c10483b10116 0x14fc2ad856d100a 0x1ee41db85830a7a 0xdac34582150846) (w 0x6c1f580830a96 0x5bc564401b80d6 0x1ac4f3832c8107 0x200a00dc6b10036))) (q (q (w 0x1a2a035c0910142 0x4c410a801b110e 0x764442401b8036 0x6e00d86c6826b) (w 0x46640281191085 0x210c250849d1491 0x236a101c54b08ba 0x152c343847d0a7a)) (q (w 0x205c1b887548413 0x2152106c4c90902 0x7dc3c84107820e 0x3b210ac28f0516) (w 0x43a006c095001a 0x284460409584be 0x1ac2087caf70c8a 0x106400d82198b7a))))))) (q (q (q (q (q (q (w 0x1ef43e288b08443 0x28fc21288dd0592 0x97e1f5812b111e 0x43e317861f021d) (w 0x15d437b88d111ba 0x43a133c3bb06b6 0xc6c364883d06b6 0x1a2c20c801b04ce)) (q (w 0x109421183bb147e 0x2342087c221107a 0x6c2ba86f7002e 0x88441e868b0832) (w 0x42c1204017821e 0x21c4171864484cf 0x66c017826d82aa 0x11f418f84fb0f4e))) (q (q (w 0xbe0aa82670842 0x41c1298231128d 0xbc00b42678aae 0x20f41ad868b021e) (w 0x99c37a42718442 0x33412781671592 0x1a9a14dc5b30df6 0x16cc37d829b03c6)) (q (w 0x5c13886b90cce 0x106400d810f025e 0x5e110883d0d16 0x1ac4087c3eb131d) (w 0x106400d801704e3 0x234412f8680802f 0xeec559887c84bf 0x109407380ed0026)))) (q (q (q (w 0x4ac04b847b0846 0x9b214dc6850e02 0xbc33f8a3f02e2 0x21f40278ab2805f) (w 0x109444780e701da 0xa6c017812b012e 0xd6c2ba89d304be 0x5c644d8ad8805f)) (q (w 0x175c0b8871f1231 0xf2421041719136 0x16cc017429b863e 0x12c463402f907a) (w 0x1f8455980e701d6 0xeec18d82db90fa 0x19cc0958423084a 0x15d412f829b005e))) (q (q (w 0x223c46e82da805f 0x16cc09586fb084a 0xa6c01786b90cfa 0x222a017c57504be) (w 0x2acc07380eb011a 0x2af416dc2c90fc2 0xb9e34282e38256 0xb9c2d982e30ce5)) (q (w 0xfa41f2857511a2 0xbe01782e387d6 0xb9e26582b70e71 0x1a2c1108017005d) (w 0x1b4200bc4190036 0x106400d802f8b5e 0x1a2c00b8af505df 0x5c09888870d9a))))) (q (q (q (q (w 0xfac17743078d16 0x5c098830b060e 0xfac36840178d16 0xc1e1f589ba85df) (w 0x2b243bc81d500ed 0x18ac30b808300ef 0x108c1dd84250636 0x21ec12d82828617)) (q (w 0x147438687f1052a 0xddc01a862484b7 0x41c12d428386ea 0x1b2c0a381e30d3e) (w 0xa0c21283230cc2 0x1b4431586170616 0x1b3418d86b10b66 0x9c421184250776))) (q (q (w 0xc6c16d8674820f 0x108c212825f0776 0x41c17181070aea 0x1a2c20c801b0442) (w 0xfac55e88d0820f 0x6c2ba8107147e 0x86442241078832 0x41e20c801b020e)) (q (w 0x106400d88e70d61 0x2014036869e8443 0x614210406d8106 0x1a7a12dcad309f2) (w 0xdec05781e304ce 0x1654305862304b6 0x15d428e83431466 0x1b2c09786610536)))) (q (q (q (w 0x15d40c2425b80da 0x21fc07e8314830b 0x108418d8283073a 0xddc057841906d6) (w 0x494036825b030a 0x11044c7829b0b66 0x6c00b868b0442 0x6c08781070832)) (q (w 0x211200bc6b10832 0x1b620c801b0b7a 0x1a2424882190d79 0x106400d801700da) (w 0xf941dd8422802f 0x1b34599802e80db 0x106400d868b110e 0x7a432a401b802e))) (q (q (w 0x2ada017c28f0eee 0x7bc0fb8761012a 0xa3c55e86070bc6 0xcec4b440958836) (w 0x5c098801a81fb 0x6e2de87f8802f 0x5c083c5bd13f1 0x6164fc8016821f)) (q (w 0x109421183bb10f9 0x8664c7818483d3 0x88637b82b315d9 0x7a40b880a10f85) (w 0xa1c211822104b7 0x88611389191136 0x180c12fc4c90ac5 0x99e210862910fa)))))) (q (q (q (q (q (w 0x99c0b882b30d91 0x1b3411389191596 0x86408785750442 0x215414a4171830a) (w 0x99e3dc86608443 0x165415284f50891 0x149428e85210566 0x223c303861d0506)) (q (w 0x1b241068a3f084a 0x8364dd86cd0d3e 0x86c02f80790441 0x4bc33580cd00f3) (w 0xa1c20c8575118a 0x1e43344271824a 0x93c0b381831592 0x10641b5812f019a))) (q (q (w 0x9c434f81250b16 0xd6c1b58185041a 0x43c10c858b002e 0x9d43cc407982e2) (w 0xa2c00a81d10366 0x89c3e1823b051e 0x226c11389190d62 0x4c4358417180f2)) (q (w 0x5c4106c079030b 0x1abc4f486a88433 0x11240ac89de84e3 0x10e445f88b30efa) (w 0x16bc38d415989e2 0xa6e35386fb1642 0x1c042d7871b0f51 0x9c44e580cd0306)))) (q (q (q (w 0x1b4147829b02b2 0x1ac400b835b0aea 0x28fc21280790432 0x1ac40988423076e) (w 0x744523415980f2 0x2334447828f0516 0x10944dd84f10d62 0x6140ac8079147e)) (q (w 0x18b410a415980f2 0x1b4366831b0433 0x25da138ca3f084a 0xa6e34f8661019a) (w 0x22c152ca830479 0xa2c0e881f70536 0x1b3418d8323051e 0x28fc0b886b100da))) (q (q (w 0x56403c8017084a 0x16f44c54079841a 0x6840bf885482b3 0x564358417193ea) (w 0x1b32106c499096a 0x109418c820d04b6 0x1b4212dc01700f2 0xb6e27889b1048a)) (q (w 0x108c1db825b04e2 0x814110425b80f2 0xc64330805f0436 0x4bc0c28acb0842) (w 0x61600b825b024a 0x81600b82db0419 0x2bc3c380fd06ed 0x29c3fe40f181e2))))) (q (q (q (q (w 0x51c07880fd8152 0x1ac4516866100be 0x3c618c854b041a 0x26c431688310da1) (w 0xa6c516831d03ea 0xeec07e828f0516 0x61434f80f1147e 0x1e42128423076e)) (q (w 0x29c0054079802e 0x1a7c07e829a81e3 0x5c0c28079025e 0x17c10d817080f3) (w 0x2274360405f892a 0x13c41f5857511a2 0x16bc1db851882e3 0xaf20c2c4b51362))) (q (q (w 0x1ac20fac3e30b5e 0x88600b820d9646 0x9e413a81b30c1d 0xf24145823b0592) (w 0xf941f48227051e 0x96e213822100f2 0x291c30283210c21 0xaf418f8760857b)) (q (w 0x8ec13c82750366 0x96c113828f0516 0xf941f48017031a 0x884098822100f2) (w 0x96e55e82188443 0x1e41f582210da1 0x3f44f5829a8443 0x1a7c32485af0d9a)))) (q (q (q (w 0x1e41f18221041a 0x22c4ac40fd802e 0xfac07e86d0841b 0x1fe443a407980f2) (w 0x162c2ba88d10ba2 0x23c2eb40fd93a6 0xeec46342218136 0x108c51f837b05e6)) (q (w 0xc8455d429b884a 0x177402a829b14ca 0x3c04685cf0b9a 0x63407380eb0fb2) (w 0x5c33a812b0172 0x1b412d400f80f2 0x23603c867480ab 0x1b0412dc8d10f7d))) (q (q (w 0x1f0a14dc0170aea 0xbec23081050136 0x96c3824037806e 0x15d401b87550d82) (w 0x2e41bd889b002e 0x41600d8116806f 0x45e290836d08c5 0x3ac1a2809b1495)) (q (w 0xdec15c837701ce 0x3b43d88a4a84b7 0x2dc15ec18d012e 0x3f4191825b0166) (w 0x23400b818d084a 0x26ec3dd42db80f2 0x39c1a1818685c7 0xa6a0c3ca3f06ee)))))))))) (q (q (q (q (w 0xbee04682db05c6 0xb6c17d82e30e09 0x158c30542fb811a 0xc2e03b84c90c2a) (w 0x86c0a084170529 0xc8c18586c10cde 0x109451f82fb0636 0xb6c046800f002e)) (q (w 0x5c2d981048437 0x41635d800f0d52 0x86c03c89d30d95 0x21e42d28a268437) (w 0xa562a985af0976 0xdec18e8031030d 0x3ae212825b01d6 0x3b4458804d0e15))) (q (q (w 0x2cc15b809700da 0x1343978374809b 0x2342128a3f01d6 0x5a026c017031a) (w 0x2cc05b89eb057a 0x2344f5825b011a 0x86c0268017031a 0x8f430c875c809b)) (q (w 0x7a427c81ef156e 0x1bf4212828f012e 0x1aa4046821b052a 0x1e44e9804d001e) (w 0xc1c1d087ba81d7 0x86c02680eb0e02 0x13603c89d3011a 0x3ae4678a190d55)))) (q (w 0x2acc008863b0195 0x25c07380ed06e6 0xfa453282c90c02 0x61e55e80cb87ca) (w 0x5c0c681f501d6 0x75c08d001e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(6,17593931079685),(7,9335011825198777950263),(11,1139527814988177495),(12,6980034645),(13,1148557009375371457),(14,972865490711134341),(17,8117540287062857785477),(18,9003002018649834406021),(23,292756517915099142),(27,345768925947470750309794414920270323441689),(31,1144053409075953751),(32,126457663250575),(33,391843407506776071),(38,76472416872028389438578720),(41,885524789128048197636),(42,34155733464319626735706144),(43,118757524643975),(47,76473081517817777995587729),(48,4381525411746205883860392260796548),(50,69823350890528),(53,26296276646654005882429461),(54,53332421566496),(55,999912927468396679),(56,113260906021007),(59,787368252549707210962902712374),(60,9335011852137282674775),(61,1013428675696337044),(65,38387564205356127059632169),(67,12215279771),(70,9335011825198777950232),(73,628947897750361596845895303334),(74,18777313069429302200684835445256953872),(78,1153061709118578919),(82,8892371092701952942230),(88,1787959290313760772),(93,1148555360442638431),(95,76472970819351584565772492),(96,212944427136656475319624056836),(98,1153027619291340945),(101,17282053273582165289458551210497015833),(107,968371786755506323),(109,12282306695),(117,42374274342667809928774266747244511264),(120,959350843269759108),(126,631425892452632149616644251712),(130,5172640916112147769772668699205696),(131,1139543209829277849),(134,508942495712141344),(135,76473450380641657074491479),(139,4058752127208572772435),(140,5192923329947298166853689141870640),(141,999887088206897294),(143,70126220757662195010773079),(145,8191336255710456594574),(150,42374274382318465250724420533541929047),(153,62126769250321),(154,4649079440771954163756),(166,139103321989265),(172,76473450484245892672528553),(182,143617668984422448746939432964),(184,626470505518211920368147030080),(185,69825901027375),(186,468430991934283783),(188,9335137998565105508516),(189,727940178934492593807220351012),(194,631425893486010170035998826528),(195,18777455066105684527677573489194434585),(199,4685981960860659916841),(201,1139537709519003673),(211,175375997321260),(213,69827176177711),(219,5192923328738372644510174840881296),(222,42540427918933106160482617330759082152),(225,55313042229327946379411543),(227,1080943082923106385),(238,1144046262788145329),(239,1148550411634647206),(241,572010484828921897),(244,1837530776884461600),(246,1040432130579177619),(248,35737148137504),(254,1153061709118423223),(255,2576145824338996111338504921956356),(256,2271751207637107473949635981131780),(257,2854839791048728841946308225541442830374592560),(258,5132046386041928870262184757354551),(260,77380587498746587204329513),(262,135252212367509),(266,1819516376227176480),(268,34155475169369098644021280),(272,224851805773830),(273,633901773933556344464890044585),(279,47832447107091),(283,79172421296209),(284,168798665274064742736101069711453045653510),(290,4685977451212644556855),(293,4095641094161963606038),(295,12282282134),(296,14161469606),(299,69827377741886),(302,549493036112404539),(303,572019281995980887),(307,648580475258650656),(308,74357830281905344559308966),(309,9076897086833086128283),(310,3837377677078540132358),(312,72539128268614248226545696),(313,16912982191),(321,30831076793430702073430092),(326,88255274405886844972728324),(328,12857055422163771532547361506444236895397884892821325757120680),(333,5152358509833042202373641038651456),(335,139104395731104),(337,4058752127206894788649),(338,3320765255823183413268),(339,9335137992517053178016),(344,121510263562405),(345,6778404869),(352,8191327264457945718919),(356,224306412503116),(363,4612235519711716900941),(369,38387527280337833976659993),(371,4169432591651232735311),(372,633893310382813301946463813784),(374,633899657538392572443447673000),(375,139644487065687),(382,38387453479846891496267846),(384,140750441808025),(385,9003002018649968648388),(387,572010484829118496),(393,633902378470253125325066272864),(404,40546241087151246336825333956732092584),(405,68010268698602297288294545),(408,123709689569425),(409,14315123785353289572356),(419,14942268070955837972498),(427,141304224555072),(429,16979255381),(430,53332018757657),(432,990910679573102740),(435,5192928284427538789862900993810457),(436,4161200150),(439,1139543211977121945),(447,14966907031),(449,999917878962077846),(452,409625),(465,9335178533710396661980),(466,52232909922324),(478,37782363340203724858834988),(479,633901773527669425848630911129),(487,76473450448213247697682473),(499,1824027674583752780),(502,572024229798355023),(506,4362412049),(541,9335092956520308801623),(543,77380107959970117470134432),(545,4501496501875354517541),(546,1035953268822188056),(549,633901773564567414846898421929),(551,468429892825489444),(554,15436906601),(557,38385534842797548581830662),(565,131407277514886),(566,77380661420841874503426226),(571,4685927894022946455558),(576,572019281996062790),(597,37783101318059662709833774),(607,633898146676441616215547707565),(614,4169432591651031081001),(622,5192923329041194570895914067009712),(625,574473998380409084107232305202),(647,9445818464106941382829),(651,77380661380308928101482672),(662,9076901597031260020934),(688,8389361723),(689,69826371084375),(699,1013431976379195575),(706,1153060608667254972),(708,77078356066364233898000556),(710,631424986976148929156377477270),(718,77682892848727232232439986),(719,1148555359436914863),(724,140754603065566),(725,7084117246033680400438),(740,213856219611140),(741,53332018872340),(742,216055242866692),(743,218254266122244),(745,213858904293420),(746,222652312633348),(747,224851335888900),(748,16108011625),(749,468430992672546863),(751,2361467000100808409132),(752,33853944789819433645621292),(755,3318029),(756,3350797),(757,3186967),(758,794709),(759,3350807),(760,140200014921751),(761,3350811),(762,6778331161),(763,3219749),(764,3252517),(765,30224768984008543076139012),(766,3350821),(768,3252519),(772,217707194990636),(773,216060075294796),(774,222105241501740),(775,224854020571180),(777,761192459464155268),(780,3350847),(781,127005875339414),(787,9445872510601273245915),(790,222657145061452),(791,217709342736460),(792,224307217989731),(793,2990417),(794,3318111),(796,9445872508950864920789),(798,9076622334260735582228),(799,59380406231060),(800,69218973125751846554730621),(804,1153061709319749815),(806,33854018585810625662386222),(807,65287897906426778783719557),(808,15301681193),(809,207189773457080324),(810,207189774866481158),(811,139103321989289),(840,56628540153878),(844,77380144799410672119685280),(900,1080990366620786742),(903,5704704025),(904,9408879927867479834831),(905,8560320698775009263749),(906,1071984270166614182),(907,9445872500153026683033),(908,572024230469492798),(909,9445881522747256512685),(910,572017629976780822),(911,51682885394454),(913,1139534413736255641),(914,9408852906269715611798),(915,140202162692249),(916,8523849820),(917,131406270963916),(918,10268893316),(920,119859049816219),(921,38385793133245025526792196),(922,1013428673683046536),(923,972883632652992648),(924,495453140528439366),(926,192970331111500),(927,9408979022453115945148),(928,1148541614803321025),(929,119307280056404),(930,123709622001750),(931,119307280056406),(932,7969682573058013659200),(933,140200014921878),(934,118209782366358),(935,69827377872990),(936,3691282452),(937,1108009217821393049),(939,100616656593031),(941,2416082963),(943,9445872508951536042172),(944,3320765255823988736044),(945,1148550412171165868),(946,9408979023553701093565),(947,131956832239721),(948,633901773896676373164203933900),(950,100617059377302),(951,1013428677844189334),(952,8191327264456335212694),(953,1139534415481462938),(954,1148518522240155798),(955,35737148063764),(956,572019281996005438),(958,59380540940324),(959,1153054008711389344),(960,572024230469156911),(961,572008835561537558),(962,968374537145335958),(963,100615582834820),(964,8389607521),(965,10805059632),(966,14832083066),(967,69822679736361),(968,1819489987813892140),(969,679956),(970,9445881522749001547998),(971,1085491219885859022),(972,2140029502323630850052),(973,5172623582532639537741821962371142),(974,450596),(976,4612194984565888819236),(978,4161200166),(981,69827377856604),(982,69823350890534),(983,132506252427473),(984,1342251013),(985,8855464076159572877366),(986,140204578291884),(987,68727664943149),(992,1107986125325435030),(993,450580),(995,46732935462937),(996,8389361684),(997,127004800630824),(998,563009334029361220),(999,8389361747),(1000,68725986992196),(1002,69825297104947),(1003,53332622876704),(1005,1153061709319946478),(1006,9002984002601855197205),(1008,22542136057861),(1009,8389361715),(1011,696370),(1012,999917329071923353),(1013,1148553160883421371),(1014,35736879628305),(1015,67626274054214),(1017,8117540287056683245609),(1018,9002984003701568995476),(1019,8389607509),(1021,117108257235078),(1023,9445818464106941358256),(1024,4058752127208035393543),(1025,215419098289389616188862119940),(1026,572024230469492830),(1027,8389304402),(1028,74357239914028594649227462),(1029,972895730301067411),(1030,83572547723273),(1031,1148555360443572417),(1032,495453140528439334),(1033,55528424374278),(1034,1107994922022486151),(1036,38387490413869084560539692),(1037,68726725238869),(1038,77380144799411771631329440),(1039,9445746394417134698656),(1040,77380144799408473029337248),(1041,74357424232830200861491353),(1042,68727664943205),(1043,8523220012053610348631),(1044,972894630654935133),(1047,140200014921894),(1048,1819524072808636460),(1049,15435898921),(1051,1035944471051608166),(1052,9076843046387410083975),(1053,572025879736934494),(1056,12282150951),(1057,572019282331623472),(1058,16107503721),(1059,139103053717710),(1060,9445602261084432236694),(1061,69826370871355),(1062,1148550411634352305),(1063,139104395731097),(1064,9335065929974743187604),(1065,140202833797313),(1066,139101174472878),(1067,1153061707843035311),(1068,9076870068535266418886),(1069,9113664467040757555333),(1070,9445881516150320717996),(1071,9408979022453518598337),(1072,16106987561),(1073,9445881516150925017260),(1074,1080989267109158966),(1075,9445881518899099713708),(1076,15301746793),(1077,1135039062794535017),(1078,9334921799931716075526),(1079,631425893449098665299034153170),(1080,6778404905),(1081,7969961830873688367239),(1086,1837530776884428881),(1088,9003096605238333579460),(1089,3173083187703512612868),(1091,62126769381408),(1092,37480722248671019093557292),(1094,47832917008403),(1095,69825498669088),(1096,140204713058519),(1097,140204712845505),(1098,1148557009375445207),(1099,391851654649405465),(1100,222652782518278),(1103,483348),(1104,69827377897573),(1105,8389492833),(1107,972895730905170070),(1108,1148555359906676951),(1109,69827176046639),(1110,69825296998447),(1111,3542180230654153293840),(1114,1153061709118423255),(1115,118209782145156),(1116,247725470584791078),(1118,9003096605238333579428),(1121,1135029716073300092),(1124,1080989269927731296),(1126,69825297129531),(1129,1153061708514517214),(1130,56631627014151),(1131,9003002018100078477460),(1132,14967038078),(1135,69823350923296),(1136,563000535318634528),(1137,77078319285472674971369664),(1138,972895723387936791),(1140,77380550740384577997488252),(1144,8892375605650314944687),(1145,1148553160883462366),(1146,9076798001594171441302),(1147,1153054008711544977),(1148,68725987065888),(1149,633902378211985201893505482950),(1150,14967038156),(1151,140202162446514),(1152,563003284902903825),(1153,132504104681649),(1154,8523395679932774531204),(1156,1245205),(1157,463906499438460975),(1158,2089231806845254059076751080964100),(1159,468430992672694351),(1160,131407076188294),(1161,1013431426489106636),(1162,123709890928846),(1163,14315177864286972772396),(1166,633901773564549401548303278272),(1167,9335065929974743072916),(1168,9445872513900143747292),(1169,1139543209829146769),(1170,2854839792710568085203025478043131206777184297),(1171,7969961814378463568020),(1172,609136020865042665328319053961),(1173,8560320698775009042565),(1175,1153027619761283225),(1176,7969961814377993674887),(1177,74357424381469331744276614),(1178,463918594066292761),(1180,8523849825),(1181,5192928284428498142170624789487808),(1182,9076770979996407218326),(1183,9076834012796655354024),(1185,1085491219885859020),(1188,9445872506202488479932),(1189,69827377872958),(1190,391858252256043033),(1191,75566940623003906559590578),(1192,2147688470),(1193,6509764630),(1197,9445881521099398504670),(1198,8302034753247350358097),(1199,1153061708313141455),(1200,1153061708514468047),(1201,696375),(1202,8523368657784919343254),(1203,972883632652992660),(1205,140754603065569),(1207,140754603090127),(1208,450585),(1209,9076770979996205965462),(1210,1148555358832615535),(1212,9002984002601856114836),(1213,8302007727800557535380),(1214,9076798002144061571207),(1215,8449581680389629386802),(1216,1130525566757953671),(1217,77379554481078466382405785),(1218,4362584089),(1219,572025879736934462),(1220,9445881507354093682848),(1222,184665178586120209),(1224,77380661434348274131263681),(1226,74357129233564152391417988),(1227,633901773121827541580049457358),(1228,9445872495206566863053),(1229,1220663),(1230,77379554490087314971697305),(1231,69823350890518),(1232,4169459613797343305769),(1233,77380144848956864620781744),(1234,1062977070777794597),(1235,1245239),(1236,609136020754362200886062203014),(1237,9076798003793396162710),(1238,1108005919353659542),(1239,9335137994716412084412),(1241,1148555359906676919),(1242,1139543211976958105),(1243,1148557009039925461),(1244,1031444175731146949),(1246,423386197419933718),(1247,1144040764491153513),(1248,9408911461862038323398),(1250,73753182904656193364787368),(1251,77380587593330981445533873),(1252,1040457421293019305),(1253,12282282137),(1254,1157564200911634496),(1255,76473450434700800018735264),(1256,8892267488468502978696),(1257,139103724306519),(1258,68725651161133),(1259,391858251249369095),(1262,68725987065921),(1264,222652513959940),(1265,633902377990588238712735793341),(1266,77078245480485820719317014),(1268,140204713058535),(1269,62128917061649),(1270,9261373532570748764310),(1271,77078097870495646521802902),(1272,1153045212618424473),(1273,68725986951200),(1275,13745237663752),(1277,972878135564640392),(1278,9445746396616225054880),(1280,53330676416537),(1281,9999671332),(1283,15436415081),(1284,6778445865),(1285,55528692809733),(1286,9408979023553500029150),(1288,391843405828882440),(1289,77078356151936474907336882),(1290,423386199231766547),(1291,968358042658717828),(1293,4649011904371877331020),(1294,121502545084448),(1295,8301994206003068993669),(1296,1153060605781156000),(1297,17047715937),(1298,53332488618001),(1301,16107995241),(1303,9408852905719624155286),(1304,508963937866604583),(1307,549493036447842323),(1308,250088975286469351306636353542),(1309,1148557008301703351),(1310,633901773896676373163666931885),(1311,53332622811168),(1312,30829305680793252013326340),(1313,1035953270835454006),(1314,16322195845417701916852228),(1318,17531416839961858464342022),(1320,999917878961954963),(1321,55528692981780),(1322,1044931881915957381),(1323,118211661455513),(1324,67103352950438941372235908),(1325,3689574018915219161094),(1327,12886450351),(1328,11732624678519560323108),(1329,6778404909),(1331,1024085),(1332,47832917008409),(1333,1071983720276615337),(1335,633902377325937933076073472041),(1336,9076870068535266394247),(1337,9076766458802244731033),(1338,56629010030633),(1339,37480722248671019294900268),(1340,1153061709118554343),(1342,67103426665346647056334983),(1343,968391028141875336),(1344,7969961814378463568008),(1346,28715308994614063085436932),(1347,1139534415213011077),(1348,250081419352504792886108545030),(1349,135256373387430),(1350,77380661308244735785820313),(1352,999917878962077849),(1353,4685981960860726591535),(1354,126457663250599),(1355,8523849836),(1356,162179173105668),(1357,9335137994166656213033),(1358,604183656060523895077528502404),(1359,34156176249234388490338350),(1360,127008694263961),(1361,116004651442196),(1362,17531453733450004876681220),(1364,572019280922157135),(1365,3837206520499544596488),(1366,62126769553449),(1367,77380661434359819808792780),(1368,1040432131183337622),(1370,508967238012370989),(1371,53330676531225),(1372,73753182891143743202107565),(1374,62128917159968),(1375,47832447057945),(1376,631424986754742959874925396121),(1377,77380661420846272550281435),(1379,77380144857966263972266129),(1380,4685981958661636603942),(1382,7969952790685863182469),(1383,35738289102889),(1384,391835709247488007),(1386,508963938873499696),(1387,3355811881),(1389,1148557009711014110),(1390,572025878461669447),(1391,1148550409084018848),(1392,123157517369440),(1393,77380587593330982787858601),(1394,727940178934492589956379230213),(1395,3837314625581896466439),(1396,6778363924),(1397,138000991568022),(1399,633902378470253125874822529216),(1400,139103321440310),(1403,6778331156),(1404,9445872500154771898528),(1405,77380661434357068881911977),(1406,2089311044680134223620899460161575),(1407,55313890842610679671480414),(1408,74357498236005667501957255),(1409,15235211414),(1410,1157564208629399648),(1411,8389492787),(1412,130298906222612),(1413,3020234772),(1414,1013423726350483601),(1415,572019281391763503),(1416,1148550411634647238),(1417,9335079391288017813558),(1418,16980279383),(1420,508963937866588197),(1421,46732935503877),(1422,1153054010859184254),(1423,132506252222633),(1425,1148557006153785497),(1427,1007652),(1428,30225543846345978981531654),(1429,14905541203348301398060),(1431,8389361700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505799,get4 s2505799 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505799 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c0fac29b0e09 0x3c00b818d01d6 0x3ae02683eb011a 0x5c0c683c90195) (w 0x32e046804d001e 0x2dc03a80110401 0x3b43bb81d10456 0x2adc120823d01ce)) (q (w 0x32c213828f012e 0x2340758017031a 0x3c046804d030e 0xa9203ac017031a) (w 0x25c55e81f703de 0x1bf44f580950a02 0x4142d685af098e 0x1c042a986490ad2))) (q (q (w 0xfa41f280750d52 0x274c02683e307d6 0x3e046800f00f2 0x3a026c2b508d1) (w 0x19d2007c08d0256 0x121c3664075821e 0x1d603a86b080f3 0x19fa046c00f00f2)) (q (w 0x2c8c00b409593a6 0x252065c08d012a 0x1b34075c017020e 0x17c1334105811a) (w 0x176400780171456 0x3ac04a800f020a 0x1ac406582ef011a 0x6c55f8708811b)))) (q (q (q (w 0x2340718193001e 0x3c24381f48037 0x121c01b89bc812b 0xb8a01bc0b9001e) (w 0x3c243809507d6 0x1aa200dc01b011a 0x38c0c9801b12e2 0x3f401b401b811a)) (q (w 0x1a7424386bd02e2 0x38c0c9801b0d76 0x115200dc00f011a 0x6c007847f030a) (w 0x1764007403793d2 0x1a7c138801a811b 0x32e515800e812b 0xfa436680550d3d))) (q (q (w 0xdc02ac01b012a 0x26fc1228a42806f 0x1a7a04ac48708ba 0x108c18c83b7040a) (w 0x6c04a82ef084a 0xdc0078079001e 0x89c27186d080f3 0x115434f800f08fe)) (q (w 0x25600d8037001e 0x3ae35482450e01 0x22f40a7879d0d3d 0x152c04a84b501d6) (w 0x13c403c80370036 0x1154007401b80aa 0x6c0958074806f 0x23402ac01b0262))))) (q (q (q (q (w 0x3c02a8a2a80eb 0x4bc02f866080ab 0x1d402a89d30d62 0x6c098801b002e) (w 0x112c1f083368037 0x56449185110612 0x1ac425a821d0b7a 0x11fc00b8419006e)) (q (w 0x26643954055801e 0x16f40ac85110c72 0xe6435884b5043a 0xdac02a803708fe) (w 0x15600780170832 0x2c52a821d0d61 0x60c23f80a501a2 0x3c1b589d303da))) (q (q (w 0x15600b801b00aa 0x61202fc0970c79 0x131c53040758262 0x20c430c85130366) (w 0x18b418c81e7115a 0x28fc147828b0592 0x4c40368307084a 0x11fc03a86d107d6)) (q (w 0xdc25a8055001e 0x11fc08f86d0806f 0x6c01b89e9001e 0x2dc2fd400f802e) (w 0x39c3bb82410456 0x3b201bc097047a 0x25c01b80558f62 0x1b6007808c806f)))) (q (q (q (w 0x274a007c00f0195 0x272418782c50eae 0x6c036800f14d6 0x1baa007c36b002e) (w 0xf3c34540179412 0x1b600786c68037 0x1a2a03ac26f0521 0x1d203cc06d1536)) (q (w 0x26bc25a85bb0a96 0xe8c2b5853d0a76 0x1b403c86b107ba 0x1b4503801a80eb) (w 0xa3c0fc86608037 0x26e415381250286 0x1e61ee83a30ad6 0x1a2c03c8ab90651))) (q (q (w 0x26bc1d1853b0a7a 0xf742a5801b096a 0x2bda00dc07500da 0x1ac436483bf1212) (w 0x1d6345806d0036 0x1e600789910259 0x13f416884a10c4d 0xe4c21a83191332)) (q (w 0x19d4264814b1306 0x21142a586d10d9a 0x69a046c07907ba 0x1dc0b5856503e6) (w 0x1de56488050232 0x13f425081bd1291 0x1dc1f184310632 0x1b342648935028a)))))) (q (q (q (q (q (w 0x152c03c808d0da2 0xb4203bc3dd108a 0x130403cca8d0b12 0x2361ee89b70e36) (w 0x1d436580770d61 0x1a2c036801b093a 0x1b2203ac06d06ae 0x211434583dd0412)) (q (w 0x249203bc06d0036 0x2560fd85690f16 0x158c1f881b114ed 0x29610188431342) (w 0x25436884c90232 0x1b3433a81fb0726 0x21142a585750d16 0x70a04ac44107ba))) (q (q (w 0x1a7c57884c9014a 0x1a2c36681fb126a 0x6c4228575012a 0x110403a806d07ba) (w 0x212c57e407780ee 0x129424084650ac6 0x10e4264818f094e 0x1a2c36686c90da2)) (q (w 0x16c403a801b108a 0x66a04ac06d00ee 0x6e4192828f00e6 0x2aa430588890c6e) (w 0x158c42189a105b2 0x1b3436884c903f6 0x16c404a84410d16 0x2114007857500ee)))) (q (q (q (w 0x1b2c03a806d0036 0x21bc29b893a8037 0x23433940738b62 0x1de32b806c80eb) (w 0x149c2ff822b0b99 0x2362ed859102ee 0x1de35880770035 0x1b4204ac3730e39)) (q (w 0x2543bc40a584f6 0x1b4436684c90902 0xa1c1b78073014a 0x256036839300ee) (w 0x29628d837308c5 0x9ec38e85970b36 0x1cc37b86fb0992 0xa1c1c9809506de))) (q (q (w 0x278a039c07700da 0x1cfc20387690596 0xf742a585690b62 0x1ce0398674812b) (w 0x184a065c5bb1239 0x1ec00e80f9014e 0x3d2075c13f019a 0x1a7a07ec01d01e2)) (q (w 0x4161c980eb81d6 0x293454f81f71085 0xb9c40885630572 0x9f413b84c90902) (w 0x1cc0828674820f 0x1112039c06d0036 0x1b4039876706de 0x2c1418986f280e7))))) (q (q (q (q (w 0x1c72082c00f01c6 0x2e413d88970496 0xae428f8a88821f 0x9dc40887390b2a) (w 0x235451c411984fa 0x47e230837b06ea 0x234526809b15d1 0x204439c81170572)) (q (w 0x9f413b84390b26 0xae404b8812811b 0x23408c811f08ce 0x10e40c6827704fa) (w 0x2cc3cc4117821e 0x1e0c26a8a6311aa 0x4b62cd88cd0faa 0x1f54096809b1415))) (q (q (w 0x41408b8984825b 0x1b42082c00f0dd6 0xa1c58e85bb15de 0x1dc00d81050b76) (w 0x298c399411780e6 0x5ae1bb871f068a 0x11343be82dd0471 0x20c4409815701ca)) (q (w 0x2cc1b885d50a4e 0x47c23382b902d6 0x10e408781190b1e 0x11da08cc27d04ee) (w 0x23408c80010136 0xb42046c4f1021e 0x273c218832f0196 0x4b41f1828b024a)))) (q (q (q (w 0x2342dd83dd050e 0x41408b818d0aea 0x1b2400d807300ee 0x22643c8408d88aa) (w 0x5d41138a63047a 0xd1405989e48197 0x1ce415c8a448167 0x98412e41059022)) (q (w 0x185c31782850686 0xdea002c0050b9e 0x1205bc0b70572 0x103405982d105a6) (w 0x1a942a985a1082a 0xd1450a40058de6 0x144ba81048167 0x1a9421c85db0de6))) (q (q (w 0x45e04d8812800b 0xb9c05b80b3000a 0x1606584390bb6 0x2ce115808f0479) (w 0xae405981170209 0x2ce21c85db0e72 0x1f6c2d683e30009 0x1a942a980b3098e)) (q (w 0x63437985690196 0x3c3778985001e 0x1dc1438094800b 0x1d9c00286d1011a) (w 0x1cc00d8077011a 0x16c41b38b12800b 0x3c37583dd0df6 0x1cfc0e484c505d6))))))) (q (q (q (q (q (q (w 0x1bac37d83dd136e 0x234007854b000a 0x41c366400580e6 0x2564c2810f031a) (w 0xde0c68129006d 0x1dc002801b012a 0x16039808d0ece 0x2c14379896f15c5)) (q (w 0xf7411183a280e7 0x1ce5828073011b 0x1a1203ac65700e9 0x1b403a86c10e2e) (w 0x247a03ac00f139a 0xe4c54685891372 0x26dc26183dd0b62 0x296c0fb84fe812b))) (q (q (w 0x101c2d48091098e 0x1f0c04580950d02 0x11044db85b10942 0x2560ba8227050e) (w 0x13041ee85b100f1 0x169a03cc9b70986 0x1e43388553155e 0x15a44db85b10982)) (q (w 0x1b43688287012a 0x14039818d00ea 0x1cc2ec800f0036 0x1ce002801b001e) (w 0x19d400d87230d61 0x16ec046407580da 0x1c64052877880f3 0x9ec4cf86cd0992)))) (q (q (q (w 0x1d4039839301d6 0x6c002806d00f2 0x1e436340738cea 0x1400780730bb2) (w 0x268c57140738036 0x14220803680eb 0x1b2c03980770036 0x14007843a800b)) (q (w 0xacc520400580da 0x1e944468247017a 0xc3c276400f844e 0x2bac1c581e108e2) (w 0x154c2d385a90a7a 0x11cc25f81ae8037 0x14ec2b7857111e2 0x16dc26c884d14f2))) (q (q (w 0x1b654a824e806f 0xe02039c3c30af5 0x48a03bc349071a 0x1fb203cc2cf0622) (w 0xd44494408d8272 0x29626d8858812b 0xd62059c2c70715 0x5a40b640b78f26)) (q (w 0xfec1ea842c817b 0x3ae202832a8197 0xdd2082c2e100c5 0x41e48782f50a42) (w 0xd6c087c0050d85 0x2a540f281ae822f 0xb3c4d583830aaa 0xce428585050d8a))))) (q (q (q (q (w 0xb3c0818113022a 0x10bc0a18117059a 0x15fc2c181c90856 0x1b1208ac56b07ae) (w 0x45608b81150ee6 0xed408983850d89 0x45c08a85290a5e 0x4561eb842f0ad6)) (q (w 0x45e35980050d69 0x1b1408a8005072d 0x47e5588a948233 0x45408c838d0d85) (w 0x46608a84190e86 0x4641ad87450229 0x4b601680ec8247 0x48c1a983970229))) (q (q (w 0x51421f41398232 0x1ac20abc4bd0d62 0x55e0ab858504de 0x17c57b87cb1529) (w 0x28c12186750d92 0xf5c16682cf02ae 0x15641a780df0716 0x28f20abc1230232)) (q (w 0x6bc0ab89210a92 0x40c1eb856b059a 0x962081c1390ee6 0x14a406f838b023e) (w 0xba208fc5310a5e 0xed408f82530226 0xb3c294852f0a62 0x4641a983d70ad6)))) (q (q (q (w 0xe5a089c1030246 0x212208fc35301be 0x47c2c18a5f028a 0x46409181030226) (w 0x40e2b583d7022a 0x44e330898d0d15 0x40e2df83f70205 0x7f208fc5291515)) (q (w 0x21b42c1412387f2 0x12c57b86e30a92 0x46209cc09701da 0x49c09c411987f6) (w 0x16fc2b583d70d1e 0x1d1c2df8af8824f 0x288420c81270cf2 0x40c0a686650b7e))) (q (q (w 0xd6c08c4103828a 0x94a081c5bf0206 0x466119855901b2 0x19e434785f50dc5) (w 0x4660878119024f 0x123c06f8841032d 0x1a3436b805102aa 0x43c36986770cc6)) (q (w 0x2ac4284139829a 0x49c1a4838d150e 0x2ae08781190272 0x265c1fe8a511329) (w 0x15641a4838d150e 0x1b0c2df81030d8a 0x2ae32b810f0156 0x1b1208cc76d10a9)))))) (q (q (q (q (q (w 0x2ae055812786b6 0x37c08e873104a5 0x15640818401028a 0x24bc0db40ab8156) (w 0x16fc4da8a21029a 0x1b4a081c0ab0296 0xf74093cb15024e 0x7403041398206)) (q (w 0x4e41c880d501ea 0x40c1ee8a21029a 0x1862df80ab0296 0x10cc548830505a1) (w 0xf7c1eb814b0b7e 0xff416840ab8722 0x2ae1eb83df0156 0x10ba081c2270491))) (q (q (w 0xe440a580ab0802 0xfdc08a40ab8b7e 0x139415f89c0822b 0x15441ff8ada8273) (w 0x2c4402381de829b 0x14c42a28978808f 0x5ae09788f882af 0x1a820b6c3b90591)) (q (w 0x1ad20b8c6a306b6 0x12ca08bc1170032 0x11b20bbc60f0c96 0x6fc0d787b504ca) (w 0x61642b829d0532 0x12aa0c3c2311205 0xf2c2b0857b0abe 0xd6c00286d4831f)))) (q (q (q (w 0x5e625a81788327 0x15f20d3c73d07e5 0xa842238361076e 0x6f60988064836f) (w 0x27ba0e1c2f90ec1 0x4842a88311062e 0x14f426f80b28393 0x2ce2a885a70b52)) (q (w 0x10ba0efc7cf06b1 0x2640ef41e185ca 0xf5421741df87a2 0x7b606f877483cb) (w 0x7be2dc81451311 0x7d61c880cf0edd 0xd7a041c4890105 0x22c41441f9871a))) (q (q (w 0x80e251863e8403 0xedc102c0970f91 0x101409f806e8413 0x2b54267874e80df) (w 0x88e3f188708437 0x8a052c2bf0149 0xc344dc4023804e 0xd2448283870756)) (q (w 0xafc40440278aaa 0xf6c34c42398aaa 0x6d60da828e848b 0x3d2123c0970481) (w 0x100452c424b8e5a 0x9762da851684b7 0x1d4a130c2a912f5 0xfdc3d742658a8a))))) (q (q (q (q (w 0x102133c42f086a 0x91448940418622 0x99e1c682671042 0x21ca137c5c1028a) (w 0x61c14b42718586 0x151c1d98572850b 0x21544e3426b84d6 0xebc2a3420b8416)) (q (w 0x1f603e8081070a 0xeb401380850a8d 0xd2403e836306ca 0x9e21e85550a9a) (w 0x220203ec5550149 0x2164dc8081896e 0xe2a003c007004d 0xb12013c0df0ab2))) (q (q (w 0x256a023cb11008e 0x16f410540a58b6e 0xa462d988b48417 0x9362a2824d0715) (w 0x1f2116c22d04c5 0xb0c4b2407d8926 0x8cc06c825484c7 0x170456340d98ab2)) (q (w 0xaa447e4255843e 0x40406b429586be 0x40608c829681af 0x8c41198079058d) (w 0x93c06d874d0306 0x36e2b785a680f3 0x26ca08cc5b711a5 0x33c39b42978ec6)))) (q (q (q (w 0x41e17981068537 0xa962ab82c31601 0x1b12153c0d90015 0x6243c242b98032) (w 0x14362418981c2 0x19dc1ad8678857b 0xae615c86c28587 0x1b0a166c9b908a1)) (q (w 0x153416642cf8fce 0xbfc1cf864c859b 0x16642cb81d309ee 0x15742bc82df0512) (w 0xb643b041d38e52 0xa3c145857d03a2 0x27da16dc8e10ac2 0xac40bc42dd812e))) (q (q (w 0x253a0bcc4b51102 0x7643a742b18a9a 0x16dc4b742e184ae 0x4160dd810485c7) (w 0x35a0ddc4010aed 0x50c58640d7846a 0x48e2b78122846b 0x2bea172c0df0e99)) (q (w 0x154c01b42e78b66 0x72620a81c8806f 0x2692174c08f0eb5 0xd542be8b2f0942) (w 0x14416e42a18542 0x16d42b78ac285d7 0xbee2508a9685df 0x14ec3da81db08e9)))))))) (q (q (q (q (q (q (q (w 0x201c36741db8a9e 0x1b3a182c35b067a 0x6e43ce430786b6 0xe7c2bd4309952e) (w 0xc1435a430b8abe 0x22e40ca43118d66 0xc4e069800a832b 0xc562a883ff12f9)) (q (w 0x78620081e1103d 0x7407c803d04b5 0x33c0fa8391027e 0xd6c00286d884b7) (w 0xc762ac86a8862f 0x1b9218fc3a5034d 0xbe456e4317862e 0xbdc17a874e8643))) (q (q (w 0x5642de807485ef 0x87422a847f096a 0x11a203ac5d9140e 0x7920acc1d503b2) (w 0x10342d341d587f6 0xd4439241e58ade 0x1402192c3910192 0x1eaa05dc4210176)) (q (w 0x12bc40d4329876e 0x48a195c64b0592 0x37c00d432d8b72 0xe2c23885ac8037) (w 0xcde2b485c6866b 0xb6e1e582db084d 0x174a19cc5530f35 0x9fc116433b84f2)))) (q (q (q (w 0xb8c023422d8aca 0xc6c1f4842085c7 0xb6e09882da867b 0x20720cac1690329) (w 0x61c41143438806 0xf544a14187853a 0xd3e00286ce868b 0x98a06dc54f01b5)) (q (w 0x53c501435581a6 0xd661db822286af 0x4c16a80b51509 0x109c0768341067e) (w 0x172c1ae87d701ce 0x4e09583c50132 0x2661c483cb0fc5 0x5542e482df122d))) (q (q (w 0x2b443e48b0b152e 0x28da05ac097048e 0xa1417642d58456 0xbb653386d2850b) (w 0xcfe37483050dbd 0x54c1c4822b0169 0xe412740b5848e 0x203416e40398076)) (q (w 0xbec12a403b8cc2 0x1b443a784c70076 0xe4c1f184070cea 0x51434582450862) (w 0x18436785c1163e 0xee36683db065e 0x1704091896105a1 0x2c7c05a868a8247))))) (q (q (q (q (w 0x1b3c33a81230da2 0x1b3401d86c500c2 0x216c4e28a9c816b 0x92123c5290a6a) (w 0x1f043c3837f0a5a 0x142c1a58247030e 0x10bc16885090a1a 0xd4c3a18983086a)) (q (w 0x18414c82730832 0x170414e82170efe 0x48c368855d0f1a 0x1b3401d8145016a) (w 0xee0dd80610d9e 0x1b0c0308a670d9d 0x24e4363403b8076 0x1b3c368803b016b))) (q (q (w 0x1b342db86cd053e 0xde0c280368247 0xf2c01b87290da1 0x1b3414f86cf0246) (w 0xde09e803b0d8e 0x24fa091c9390da1 0x24e413986d10aa6 0x1b3409e829f0d9e)) (q (w 0xde01b803b0d8e 0xdc14c85b70245 0x1b3409e829f0d9e 0x288a01bc03b0d8e) (w 0xec363813d053e 0x16dc14e41858d9a 0xdc1188903030a 0x48a01bc6cd027a)))) (q (q (q (w 0xdc14f86cf15be 0xec36386cd027a 0x1e606f8078806f 0x50447b89d110a9) (w 0x3b402480790226 0x16f41a48027012e 0x2a8c1c240798cea 0x1e4361839b013e)) (q (w 0xc64362855901be 0x108c21383e307d6 0x1e636386750256 0x27a43b282e70509) (w 0x16f403c86d10aa6 0x161458486c880f3 0x1a2c436868b0ebe 0x87408041138b7a))) (q (q (w 0x3b4057802d0226 0x25c09585bd01ce 0x1b1c33a8079076e 0x4062a688d680f3) (w 0x2a5c089c1b90481 0x1b3c04c86748247 0x1b1c366803700f2 0x18cc25740378076)) (q (w 0x1b8203cc2d9064e 0x30c07441418326 0x8f40478a5a830b 0x61e15682d0811f) (w 0x1fca0c9cb070479 0x128c3d041b986b2 0x1b3c4e986c4842f 0x73e0e7800e848f)))))) (q (q (q (q (q (w 0x241212ac4e512bd 0x32448242738626 0x33c453427384e6 0x1f340db8216850b) (w 0x9ec56741b78946 0x13942078794842f 0xa7626784aa8533 0x78214fc84710bd)) (q (w 0x42c11e41e1828a 0x19611380650e52 0x4ce35581330cb9 0xd7a156c2750675) (w 0x12b431742d99372 0x2844eb85cf14b6 0x15f428e855f0122 0x89c4ea857b0f86))) (q (q (w 0x15ec17987ee85bb 0x33c4b342e785ba 0xbee09d864e85e7 0x212189c3b90845) (w 0x22ac28040858a9a 0x2284047432789a2 0x23e2ae87b70452 0x8a609480970eed)) (q (w 0xa3c2bc81b3164d 0xbfc0d341b3836a 0x6d62ae859704ae 0x2a9217fc0b101d1) (w 0x9fc11382490f1e 0x9260a981510f4a 0x153c2d683370b51 0xb761e582dc865f)))) (q (q (q (w 0xb741f482e70841 0x154447a42dd8796 0x15bc20485a285cf 0x18434f43378aa2) (w 0x4be09789008677 0x1eb21a0c0cf0715 0x12c0cd416f82de 0xab615683328097)) (q (w 0xf0c3e482a10fa1 0x75c0ec87a48543 0x12440f5850103af 0xcce2ad878883b3) (w 0x58c22c81cb0051 0x58e1e587c88053 0xb420e5c3231449 0x14d4479434b8696))) (q (q (w 0x75e0eb859686b3 0x109c16d82f513b9 0x2c3a16dc57b0abe 0x104090427d84fa) (w 0x1e94019836885eb 0xd7628f89d48067 0x16fc1ee814513f9 0x5141c682bc828b)) (q (w 0x49e0558126828b 0x1b0a1b2c675028a 0x5161b281450e1e 0x19da0f0c5bf03c1) (w 0x49c3e180970146 0x265c0f080be8147 0x1b141a4838d022a 0x5142df80a3000a))))) (q (q (q (q (w 0x2fe14081d68147 0xbdc26983f105f9 0x49e3ee857a822b 0x2caa0a2c27b03a5) (w 0x1ba20e9c2810612 0x1a820ebc6df06b6 0xc1435141e194ce 0xd6c33242818d42)) (q (w 0x18435142f78cc6 0x68c34542fd8146 0x71e11b81c68347 0x6211bc3050d85) (w 0xcf40c743658922 0x1a2a0c7c3cb0afa 0x49c3e1405980b2 0x4e429d80a4824f))) (q (q (w 0x104c08c40a5881e 0x73e0e787a486cf 0xa2c11481d10ca5 0x3b4073828f005a) (w 0x140b8402d812e 0xc2c18940e78d46 0x5c629c824c81db 0xa62042c2cb0109)) (q (w 0x50c07542298a9e 0x50e2a4817881d7 0x13320bcc5690521 0x134414e424d8912) (w 0xa462a78334851f 0x4520d5c55d0355 0x54c4014115856e 0x83e107868a8533)))) (q (q (q (w 0x1a2a108c2110d15 0x57434542138426 0x87610e868a82bb 0x1a2a14ec4990d15) (w 0x125c34542b7892a 0x81e103868a8597 0x1a2a02ec05d0d15 0x5fc345417d82fa)) (q (w 0x60e0c1868a82ff 0x1a2a0afc15f0d15 0x604345416182c2 0x67e0cf868a8303) (w 0x1a2a0cec19d0d15 0x6340c541a18342 0x7140c681648317 0x6820b2c45708a2))) (q (q (w 0x60c23c418d843a 0xc4e1ab84568617 0x93a185c5570615 0x149457343358306) (w 0x177a136c23b04da 0x46405943578246 0x4661e582da8167 0x26c0748011047d)) (q (w 0xdbe00f82a686db 0x29ca153c05d054d 0x15401643718ab2 0x604005402d812e) (w 0x4a6094802c80ab 0x6ba197c4e7065d 0xd02103c213040e 0x1634090853d0082))))))) (q (q (q (q (q (q (w 0x60c41742138826 0x1b141a481f88683 0x7e61ed82a90a9a 0xc2c16280450c35) (w 0x19e033818a808b 0x2e44a6845f0205 0xf04255418b8a42 0xdd605380f4858b)) (q (w 0xdd21bdc05d143d 0xe40054375818e 0x60c413403993f6 0x27ec02c800a86ff) (w 0xe2e0b0819e870f 0x93a14dc0590535 0x1b2070c18101c2 0x15641a4893d12e6))) (q (q (w 0x94078836280db 0xc401a80e881e3 0xd624781b88063 0x3c2074c0af0205) (w 0xd243888355108e 0x35403643978a96 0xa8c26388a880db 0xe7602e8acc8733)) (q (w 0x6060688181049d 0xe863e1808b036d 0xc062db821d0601 0x10f40b0c1610e25) (w 0x23241d043a3856e 0x35435283a30dd6 0xe5c07b800b0de2 0xe5e37787fb14fe)))) (q (q (q (w 0x1d221d4c2af0fe9 0xbd41c143ab80b2 0x684118820685eb 0xc3454a41a186e2) (w 0xdc60c182a6861b 0x8c4127817d035d 0x299c36a43ad8e96 0xd341358088875f)) (q (w 0x242c0e78b288113 0x2b3c0198289111a 0x1d2a0e7c279044e 0xbe41bb426b8466) (w 0x31c135428986f2 0x1d3c2ed81c2818f 0x10e440c85970e72 0xd9c37641c38aba))) (q (q (w 0x9ae37786f30d6e 0xd3637888910281 0xb1c173839b0705 0x15c453e82e6858f) (w 0x23a446181e501ba 0x2ca004c5510012 0x1d7a059c0af1186 0x37625a84dd0286)) (q (w 0x2c405830d14a1 0x16402e80ef054e 0x59c074839c81df 0xe3c53f819d0016) (w 0x82c24980dc81d3 0xb2c0bf826881bb 0x152c114829e8287 0x676051833a82ff))))) (q (q (q (q (w 0x1acc05180610d41 0xffc18a89a883cb 0x143c0ed420b8aa2 0x82a0edc4d904ba) (w 0xe3403b85a9061e 0x203a114c3ff0692 0x9762a783410a7e 0x10ba134c3931339)) (q (w 0x52c1348245068a 0x1a4033429f8726 0xdd41bd838680cf 0xb42034c3930296) (w 0xa7c12281d5080a 0xa9e0a58393053f 0x1a82173c4131581 0x2c0a186c6a50bda))) (q (q (w 0x57c229433b81aa 0x8cc1a88a1282bf 0x16402e800a8683 0x7040e281a280b3) (w 0x171c2b482e68383 0x11ac0b841c5861a 0x93c47f89b301c2 0x3542e385690826)) (q (w 0x93c0ae805481c3 0x161c0e38a1c80ab 0x1540d181bf0422 0xeb40e085690682) (w 0x15429888fe80ab 0x1b1c06a85c70676 0x714077812501c2 0x8cc02c4055861a)))) (q (q (q (w 0x386066874b01f2 0xbdc2f689eb0db5 0xe5407380e10276 0x176402a8141022e) (w 0x104c2c640558b8e 0x205416340e18aa6 0x26cc1c18545061e 0x3be2a98413070a)) (q (w 0x171c06f839b0ad2 0xb20dfc0550d3e 0x50408b82c3026e 0x1542e385d9037e) (w 0x45e2ec82b880ab 0x6fe35080190d45 0x15400dc4130035 0x1b5202ac1170d3e))) (q (q (w 0x17b4361411792c6 0x33c09d858c8383 0x15a44f5866111b2 0x1b142a886cd0b16) (w 0xb6a0e2c5d90032 0x71436783c30262 0x71636386b10d86 0x714009c0130ce9)) (q (w 0xbe439c405580aa 0x2ad416f81770ec2 0x9e42d684c709fa 0x5de1cf83e304ea) (w 0xe0202ac0550d85 0x16a429e89811222 0x1b1a0e2c5510b4e 0xf0c16d405580aa)))))) (q (q (q (q (q (w 0x224436242118d9e 0x15410880190573 0xd6c15c42118262 0xae415086ce8573) (w 0x154108847f08aa 0x846098811880ab 0x1b1c35880550d85 0xa860a686ac80ab)) (q (w 0x28ba15cc1290d05 0x1634090853d0082 0x2a161c55107fe 0x33c12d801d0582) (w 0x10643a38325027e 0x1b3a12dc6c507fe 0x96c33a814d03be 0x1b0c02a83050d8a))) (q (q (w 0x4f4067821280ab 0x1a0a0efc0550aa2 0x14fc07742139126 0xe6c34f82e501be) (w 0x4c36340ef83be 0xc04009c1df01de 0x104c0e240ef80aa 0x4c2db80ef0736)) (q (w 0x214c02a401380aa 0x6a009c6c30026 0x8dc36240558b72 0x6a009c01301df) (w 0x17840c9401b8b8e 0x7dc03141df913e 0x2af4500800d0222 0x4c410a85e70262)))) (q (q (q (w 0x18e53386f0801b 0x2af20fbc3050d89 0x258c34f42158256 0xb062f686c684b7) (w 0x19d41c880d50ee1 0x7b2163c18307fe 0xb1c04f823d044a 0xb0412d80130306)) (q (w 0x7b2009c3050d8a 0x1e5a0f6c1830e2a 0x256c29d81db0272 0x4e617785b507fe) (w 0x16dc19b80a505a1 0x153c47d40a589b2 0x50c29d859e83b7 0x1ffc05241438a9e))) (q (q (w 0x8742db84d90596 0x4e00986c2814b 0x7b616584d903d9 0x218c0ed8207097d) (w 0x13642a784070fd6 0x76e2da82ef0596 0x2bc15a89ed0b4d 0x96e2a8869114de)) (q (w 0x484575806700e1 0x19e06f80e10392 0xe0c29e82b50731 0x19a038c551070a) (w 0x5341ff86ad027e 0x38653382c10026 0x16ac15c83ff1475 0xb0420c858b0542))))) (q (q (q (q (w 0xb044298a6701c2 0x1c421482c281c3 0x384348825b015e 0x4c24582c107fe) (w 0x221c092806680e3 0x4c16086fd07fe 0x15435d406780e2 0x15603882c100ce)) (q (w 0x1c402a89630d51 0x6443a8405583ee 0x93c2a2829080cf 0x104c06f88ff00e3) (w 0x17b435280550ad2 0x5344b185ed00c6 0x14fc03840558d9e 0x152031c8ff01be))) (q (q (w 0x4c1b286c514ce 0x33c17d40138d9a 0x4e00986c280ab 0x14a01cc01d0071) (w 0x14c0cc407182a6 0x3860fd8a0080a7 0x1fda090c03b0d61 0xffc2a885a70ab6)) (q (w 0x4c2da83050d8a 0xc14362814d0d9e 0x7261138ad682a7 0x299c00985ed0699) (w 0x7de17f86088027 0x4a090c1210d3d 0x9b2009c6c302a6 0x1c9c009415382aa)))) (q (q (q (w 0x10940bb842684b7 0x108c1d3800c82ef 0x5dc18d82190776 0x4dc2ba8551157a) (w 0x36366856913d6 0x1a7c3658675156e 0x1b1c2ec825b0b8e 0x3414541778d62)) (q (w 0x176434f81370d96 0x27cc076887c801b 0x169c2ad87b70c1e 0x162c46c855104ea) (w 0x2adc36686cf021a 0x1a7c33a8137001a 0x1ac4363825b02ee 0x3b64b886a4801b))) (q (q (w 0x43600987e90ce9 0x4320bbc38f00d9 0x17a10cc00d0826 0x9c4d9830f152a) (w 0x4c2b483490aa2 0x3400d8219001a 0x19d2006c6b10826 0x2254367401b84b6)) (q (w 0x4dc08c800d00bf 0x1ab208cc6c70036 0x824075421992e2 0x49a099c69d0266) (w 0x4cc454852b0ab6 0x1dc1878a0d0432 0xe341a4820b0aa2 0x6ec009801b001a))))))))) (q (q (q (q (q (q (q (q (w 0x1b3a006c00d0026 0x5e400d86c70132 0x16e40e24077801a 0x340098077071a) (w 0x1de4a98212801b 0x9cc38888470049 0x962a58349071e 0x4ac4b8802d0d39)) (q (w 0x3400980250cea 0x34012867501da 0x84433940258026 0x3b6341867b005b) (w 0x238c156855b1049 0x4dc04d81b30267 0x1ac43ce8ab70f86 0x3b434f86cd0d9e))) (q (q (w 0x4de012825b001a 0x39614580e506d1 0xcbc43381b10266 0x1bc43ce87c30136) (w 0x4dc37786b70d4a 0x342a8825b01da 0x5fa012c0250b8e 0x1ecc451409b8b66)) (q (w 0x36c16840ed8d5a 0xd8407482ab0526 0x3b421383b70046 0x1c441aa809b038e) (w 0x51c09283a30692 0x9cc054805d01f6 0xe5c009838f001a 0xe3c1aa827300ba)))) (q (q (q (w 0x9400680130692 0x26e418981008047 0x26c367405d856e 0x26400680130137) (w 0x2b8401180250cea 0xe3c13940238046 0xed404382b0804b 0xd242a8805d0ade)) (q (w 0x17621e80130a9a 0x245402e83a10cf9 0x8e40a686830d02 0x8c0068349071a) (w 0x25c412d869f0026 0x1c005405d8d3e 0x28ac0fc83a305a2 0xe3418a823900ba))) (q (q (w 0x341a4836b0046 0x18c00640238026 0x22c0c940238046 0x18e10886ce80bb) (w 0x1afa043c1190d6d 0x21c00d81190132 0x1da00dc023112a 0x4c2c580090166)) (q (w 0x169c2ad87890b6e 0x16dc00988950e4e 0x6c36380230aa2 0x1ab44b886828013) (w 0x6e0098727112a 0x29400d80990059 0x2401180130e4e 0x182405881028037))))) (q (q (q (q (w 0x67c13c827502ce 0x1f0c0a7801501ca 0x1a94135867b0f3a 0x81c0d781b10036) (w 0xb2c39381430fd6 0x162c004845d09b2 0x4c01184f10aa2 0xb610886b08037)) (q (w 0xd645758161116d 0x6b4270817d052e 0x10dc2314077853a 0x16b411884c70b3a) (w 0x217403b87b5035e 0x153401183490aa2 0xccc0fe40778026 0x57a043c6730b6e))) (q (q (w 0x153414e80770972 0xce421b84390df2 0xad401188950dfe 0x4c1a480df004e) (w 0x84404c8086804f 0x9c00987e90046 0x8c0f6801b0d8e 0xd6423a40278036)) (q (w 0x11fc00484d90306 0x6c0118551004e 0x8a416581388013 0x154401180090b6a) (w 0x15341d440098026 0x96c4d3869e8037 0x43407086b08047 0x26c01186cd0012)))) (q (q (q (w 0x363638013001a 0x8c00680990219 0x1b22006c05f0d8e 0x2c054801b006a) (w 0xe3c1c2897d0192 0x4c1a485510cea 0x3404c800d0012 0x6ec01140098d8e)) (q (w 0x2620980090026 0x3641980850ca1 0x1b7a011c5ed0dbd 0x36402c4027878a) (w 0x17e16581830342 0x1b4203bc227059d 0x4d455640858012 0x227c1ab40879342))) (q (q (w 0x2c0ee838a8137 0xa9406c8475057e 0x156421e81830616 0x32402c40a5856e) (w 0xb62058c0fb01ea 0xd244b989ad108e 0xe0c42382948167 0x3260678349050a)) (q (w 0xbcc053c0a700b1 0x6a06cc0cf0e6e 0x284060401b8152 0xbd2060c2270122) (w 0x13a402240db8802 0x60c04984750352 0x11621e82b70aae 0xfbc12b82e10bbd)))))) (q (q (q (q (q (w 0x60c15b84748127 0xb5448640e1887a 0x31610f80c481cb 0x27ea074c3ab01f9) (w 0xe4c09f807b014e 0x3b61a5836280f7 0x195207ec0cd0071 0x155c07041018356)) (q (w 0x43606f833481c3 0x5c2022c0a50089 0x93c1f18167009a 0x132417280df15fe) (w 0x7ac5558780809b 0x37e18b86fe814b 0x46644f82010ac1 0x1ad2099c5550639))) (q (q (w 0x2b540d3413585fa 0xa3c2ef874f1156 0x227c25483c1036a 0x157404b8a97040a) (w 0x4e644f81f6826f 0x1b9a0a1c1e50db9 0x1843574135826a 0x2b942e740a38146)) (q (w 0x5642ef41478c02 0x48e44f89870246 0x7ba0a6c5b912d5 0x49a0a7c32d0662) (w 0x1b92093c3490a9a 0x1bca0acc7010012 0x1aba0afc0130382 0x6220b0c6a30012)))) (q (q (q (w 0x67c1b782a50a86 0x60c165821d031a 0x5e61fb82d082e3 0x5f638380090dcd) (w 0x5fe36080090d69 0x62637080090de5 0x64a073c0e70d59 0x134c19541138226)) (q (w 0x426084822c831b 0x11e2da8255008d 0x8ac00080110309 0x25c120823d02b6) (w 0x4607086c88003 0x2902061c0c306d9 0x7a2070c7a50066 0x227c307860d07ce))) (q (q (w 0x61604b812b042a 0x4b604b812d12a1 0x1b820c9c4430475 0x28c3794135826a) (w 0x28e0be81350012 0x1b8a008c0110d3d 0x30a0cfc6fb0012 0x5c434f40038006)) (q (w 0xdc35140c38d62 0x1b344b880c30d6a 0x21436240c38d96 0x68609486b082e3) (w 0x37a0d4c6c7033a 0x43434f40df848e 0x43606f86cb12e2 0xc6c1158a531111))))) (q (q (q (q (w 0x134454985011106 0x4b444787e103d6 0x254c0958185157a 0x1b1c01b836b0922) (w 0x43404b869f00c2 0x18604281a112e2 0x5ec025804f1531 0x6940f984910336)) (q (w 0xdc0d0404b82a2 0x544174869f0096 0x1b3c0308971021a 0x19c508404b81be) (w 0xda030c0b90206 0x1b444b8869f009a 0x1ac40e0800900ea 0xde025845d0d8a))) (q (q (w 0x4a401b8307021d 0x1b1418386c2806f 0x1ac40ce86c68097 0xc140028142809b) (w 0x5fa033c141026a 0xdc0d440758146 0x28e08786c4806f 0x1b7a01bc0370d9d)) (q (w 0x26401b40df8026 0x4361e3816c8207 0x4da087c35d0af5 0x6ec36c412b92e2) (w 0x4434f86ed0dca 0x69c0e682f109de 0xf044a5874f0136 0x2a5c39484f30952)))) (q (q (q (w 0x299c45089710256 0x13c40b881130b16 0x2008c103006e 0x191c32585eb0bfa) (w 0x440614001895e 0xc0ad4011812e 0x18a411f85f70bde 0x176c15d85230c46)) (q (w 0x48c04d83210062 0x128c4c381130f86 0xe0b88487152e 0xf4c00084830385) (w 0x1f0c3948a970782 0x5c4001889f0226 0x601b8011012e 0x1a7c02288a10d91))) (q (q (w 0x1f0c2c584f10d96 0x1b4412e869e8007 0xc36386cb0d62 0x48436340038f86) (w 0x25c3e180030023 0x392001c103006e 0x5cc184827f06da 0x89c53480b90316)) (q (w 0xdb414640318aba 0x48c2ed83730a46 0x23c2fc82210c1e 0x2004251862f0592) (w 0x20ec3db8a9705ae 0x121c4c3825f0992 0x11601881150aba 0xc602280310021))))))) (q (q (q (q (q (q (w 0x17c41448a1b06ed 0x89429283c107a6 0x1b4434f8389040a 0x4001803112e2) (w 0x1b32000c103006e 0xe36586d103b6 0x1a7a000c1290001 0x1b1404b81bb0f86)) (q (w 0x12440fd821a8063 0x6ac0aa81df077a 0xf34089889f0482 0x922022c09f0f92) (w 0xfca047c1390322 0x252c31a83a5099e 0x2e62ef860d04ae 0x86c3a782d7063d))) (q (q (w 0x124405c81eb09a2 0x227c089855d0022 0x1e3c04787c68173 0x2e404f81131636) (w 0xc4361809f008a 0xc601b80010832 0xc4022c0990d8d 0x44c0ef4031806e)) (q (w 0x17540278146811f 0x18244c3863105aa 0x124404d860d0c1e 0x1edc5688101113e) (w 0xb5c457404f8aba 0x134419383f100a2 0x24c02782e1014a 0x1244568889f0202)))) (q (q (q (w 0x402027c55d0f6e 0x13a028cad10226 0x144090404f8406 0x4018809700c2) (w 0x1840274051806e 0xc402880970832 0xdc02280370002 0x2b5c28f87b68063)) (q (w 0x19841db814e809f 0xbac102869f0d62 0xdc04b87c30252 0x601886d10002) (w 0x554111844f02a5 0x40224031891e 0x6da000c675006e 0xa8a01bc4a300ba))) (q (q (w 0x116041869111ca 0xcd2028ca670db1 0x1704153405d819a 0x38c060823c80c3) (w 0x9ec01982270002 0x20e55080008067 0x24e35680ab0d39 0x94a04bc0830d89)) (q (w 0x42ac80d504ca 0x26401986a88133 0x99c41b409982b2 0x2ac0a585c10dfe) (w 0x56437e80990d76 0x26e3628001012e 0x17c35280330311 0x74a04fc0010dda))))) (q (q (q (q (w 0x64c07083c1068e 0xacc54b80910e52 0x2fc11387c314ce 0x17c35281890aba) (w 0x17e00086ef0dda 0x1adc02f884f0de1 0x26c37786eb013e 0x26202fc0010d8a)) (q (w 0x1ae204dc6c50106 0x228437f409f9142 0x1bd435d80010156 0x1b1402f809b012e) (w 0x2b202fc6c702e2 0x249c540801d012a 0x1aa409980d500d2 0x25600083910296))) (q (q (w 0x2544b181270db1 0x1aec05586ff0aba 0xe4402f80970132 0x56202fc0010d8a) (w 0x1b1c362805f0106 0x47c06880f080bf 0x40c1833504a2 0xe4c39483b70d3e)) (q (w 0x1ab2041c0010d8e 0x1b1c041809580f6 0x20e02f80050002 0xdac041805d0501) (w 0x3a041c05f0002 0x9ec0a286f9039e 0xa7a04bc05f000a 0xe4c358814b0b82)))) (q (q (q (w 0x1b1c04b80010133 0x1b3a04bc6cd0106 0x17c0a2809b807e 0x17044f840a58b16) (w 0x1b6c0528311043a 0xc141b58083012e 0x20e02f80010d8e 0x1b1c54b807b0f65)) (q (w 0x1404a84f10002 0x256000805f0d8e 0xc641f1813f0865 0x3c3d68a3104fa) (w 0x9ec0a2886b0df2 0x162c14385c3012a 0x1b1c1c9800509e2 0x3a2007c00100be))) (q (q (w 0x1afa04ac37b0e5a 0x1409f8095013e 0x402f86c70726 0x26a007c083001e) (w 0x1b5c02f858b1142 0x17c1828083001e 0xe3638003001f 0x39c3538865006d)) (q (w 0x37a01bc4f106d6 0x20e000830500f6 0x37c1c983a10d91 0x402f86c7060a) (w 0x20c01b88690d9e 0x37c00283930006 0x43638305001e 0x29c07c400380be)))))) (q (q (q (q (q (w 0x2007c00101ea 0x1cb40074037827e 0xe8c1c980370107 0x1b0c00180010d8e) (w 0xe365805f060a 0x3da01bc37b0105 0x3d202fc0d506e2 0x17c34f40838276)) (q (w 0xe3c1a483550ff6 0x39a02fc0010d8a 0xc02f836b0422 0x272c000405f88ba) (w 0xa02fc05f0306 0x117400286cf05ba 0x25e0b8805f012b 0x17c22e81bd0005))) (q (q (w 0x12341d0405f812e 0xb741a78170812f 0x26e22e800302e2 0x404d805d0d3d) (w 0x26e16e86ce80bb 0x1174001893900b9 0x27c1bf86ac813f 0xc00283eb012a)) (q (w 0x36202ec05d08ba 0x33c4b94095871e 0xd543fd8363108e 0x152c1c783490aaa) (w 0x435f86b5014b 0x17e04f805d00be 0x17c04a805d0d89 0x704001405d8002)))) (q (q (q (w 0x26a02ec05d08ba 0x24452d405f800a 0x16d436680971632 0x89c216842f0632) (w 0x409f87c30726 0x27843064097880e 0x25c1db810f0ac2 0x54113890b02ea)) (q (w 0x10ba00ac79d0f86 0x17642da8343122a 0x1b4409f8407002a 0xe4c001805d0d62) (w 0xe00286cf0002 0x754122834305a1 0x562da8393027e 0xe02f80030d8d))) (q (q (w 0x1b1c0a58393006d 0x4001805f006f 0x1ec34f400382e2 0xc01686c70002) (w 0x1ee03d86c680bf 0x17e002805f0d9d 0x1a7a04bc3010001 0x25c36840038006)) (q (w 0x334000409780be 0x126c15780288137 0x14c4107815d0346 0x26c3a583ad1606) (w 0x31c3fd80590016 0x1b44000805d0302 0x1b1402f8003012e 0x1a7c03286b08007))))) (q (q (q (q (w 0xa600286cf0006 0xa401b82dd0d3d 0xa600286cf0002 0x4014802d00f5) (w 0xdc03480b4806f 0x1b3c00080290006 0x8dc001c6c5000a 0xa400182ec8053)) (q (w 0xa4001804a8053 0x1ac2014c0850007 0xc1b580290066 0x2540e040298d3e) (w 0xde00080290006 0x1cd4020811b00b1 0x7d417980cf0802 0x4f4001805d0de2))) (q (q (w 0x1d1c143804d0002 0x106001836b0002 0xc3e1808b0161 0xeba025c001027a) (w 0x1040258391071e 0xa401b80030002 0xdec50b800e8083 0xe44014814b0536)) (q (w 0xc02080370d4a 0x1fdc350400f8002 0x1a94049855d001e 0xa1c02086af006e) (w 0xc00480010052 0x1740bb81c0801f 0xa60018001001e 0x3542ac820d01ed)))) (q (q (q (w 0xde0018001001e 0x24c402c83511265 0x3542ac805d006e 0x1d1c0018001001e) (w 0xc1b580010052 0x1a7c1b580328007 0x33c041400f8d62 0x1f0c046808b0cde)) (q (w 0x4007816102fe 0x3e001800906d6 0x1a940c480330d6d 0xe3c0e0402986d6) (w 0x4014800f0067 0xa60368000801f 0x4ec01bc9390cd9 0x12fc37b40418002))) (q (q (w 0x6640aa81e703f6 0x59c2378471032e 0xc06b81af04b2 0x406a8ab10ab2) (w 0x2c02a80368097 0x10407980490096 0x152c2a685c5011a 0x26b4168897902ae)) (q (w 0x2401482710ff6 0xd244b9893d0006 0x3c2ac800101aa 0xa636381c10d62) (w 0xde2a588f902f9 0x9e36f8027016d 0xf8c168803712f1 0xdac1a487e912e6)))))))) (q (q (q (q (q (q (w 0x8c00080d50ab2 0x26b400486f30262 0x354014836b02fe 0x3e00785590002) (w 0xc3fd802b005d 0x4c4013808b0002 0x5fc379800f0116 0x3e004836b0052)) (q (w 0x1d1c00780330001 0x3e1b58001001e 0x472011c3f50005 0x7401e800b00fe) (w 0x7d41c8873501ea 0x1004000813f019e 0x98c419400f801e 0x406980030692))) (q (q (w 0x5c40de869e803b 0x20ca013c36b0d8e 0x3c00080271542 0x61c04040278006) (w 0x10043a989050a5e 0xb4400681c10d8e 0x20cc328807d135a 0x1564001800f10c2)) (q (w 0x36000802701aa 0xe3c007c1c10e8d 0xdac000800d004f 0x114001400d8d62) (w 0x14437f40298992 0x152c4cd83628057 0x211c20882f4805f 0x33c1a486cf005e)))) (q (q (q (w 0xbe0068001027a 0x33c0e080db0de1 0xde0068001027a 0x405581c1022d) (w 0x9c006802f006e 0x1782013c36b0002 0x43416887ab05a6 0xbd430784110816)) (q (w 0x29d450483ed04fe 0x1574001878f0392 0x34000813d019e 0xd7c2f08328805f) (w 0x1bac4dc82d30a9a 0x1004208840b11fa 0x29d4504827f05ea 0x33c001878f0392))) (q (q (w 0xd240068001027a 0x9bc37640379272 0x13c40068939006e 0x1b54169818c807b) (w 0xf8c20088fd0e9e 0x282413f82f50c1e 0xc3c781c914ea 0x34000813d019e)) (q (w 0xf40e0802b0083 0x1d1a015c57509e2 0xdac000802b1272 0x26e44bf402b804e) (w 0x1004208840b02be 0x34000813d05ea 0xe441c7815e807b 0x2bc0cf803d807a))))) (q (q (q (q (w 0xac38086911412 0x241b58001004e 0xc0a013c2270006 0xb440e083e10552) (w 0x2ac208840b0dde 0x1bdc38182f50a92 0x33c0018a090052 0x1b2c0068001027a)) (q (w 0xdc0204027804e 0x9c3658029005e 0xe3c1b5800e804f 0x2ca007c0270002) (w 0xe3c06482f506fa 0x1d40be81c10a92 0x409e828706d6 0x2bc0cf803d001a))) (q (q (w 0x3c38086911412 0x241b58001044e 0x1aba007c69f0006 0x152c36740279272) (w 0x26b44b982d112f2 0xd543fd8555019e 0x41c7800f0692 0x24e4504819e8053)) (q (w 0x25cc16889790a9a 0xdac01480cf135a 0xd543fd85550006 0x41c7800f0692) (w 0x25e42a680168053 0x26b43a9897305a2 0xd543fd8029019e 0xc000838f0692)))) (q (q (q (w 0x70400bc00f0aaa 0xa1c02686ce8053 0x1b52015c029001a 0xac53380011542) (w 0x5e00780170052 0x1ab435280a50381 0x3414380010126 0x92014c017001e)) (q (w 0x1fec00d826102f2 0x6e41aa82390d4e 0xa400780030692 0x3e00b80010722) (w 0xa40048017004d 0x1a9400781e08013 0x2600b80290012 0xb9411980330071))) (q (q (w 0x3400080d5027a 0x295c3a986c70012 0x2600080090ab2 0x3741c786390599) (w 0x1f421e85bd096a 0x59400389b8801f 0x7400d854d0016 0x10f423f8001071e)) (q (w 0x20cc430865100fa 0x1dc003c0030012 0x5c0398010802f 0x1b3c2ae80070d86) (w 0x20cc3288171001e 0x2423f849110c2 0x41b5800d050e 0x78c00140078006)))))) (q (q (q (q (q (w 0x1c15e86ce8013 0x32007c939001b 0xabc1254011805a 0xd4371897f027e) (w 0xe4c00180071336 0x1e7200bc2270002 0x1f0c13c827500d6 0x1ae200dc003159e)) (q (w 0x6e400f80210c82 0x4fc07a80fb0e5a 0xc00b801b1336 0x443638393001a) (w 0x16c39640178002 0x15c3fd80f501f6 0x1a74011865d0292 0x443638393002e))) (q (q (w 0x1c36240118002 0x7440978052802f 0x2f432587a5095e 0x2842b082990bae) (w 0xf2c451879d0122 0x40718a090f86 0x89c00b80430392 0x8bc038401b8006)) (q (w 0x5a40ca81990646 0x407181eb03b2 0x63c00182270086 0x1b3200dc0170036) (w 0x6c363800100c2 0x24405081fe803b 0x6e400187c30f3a 0x436383930006)))) (q (q (q (w 0x7600b801b003a 0xf6c1ea872b04d1 0x1d04203814d0b72 0x1b1c00e83930da2) (w 0x3400080110036 0x3ac07640118d3e 0x46404583b70552 0x41c9889f0ac2)) (q (w 0x258c369401b8a9a 0x4400381bf000e 0x4c36781d70012 0x1c00886c7037e) (w 0x1c00882ed0013 0x6449c86de803b 0x4c3638009003a 0xfc00b40098022))) (q (q (w 0x1b3c033816f062e 0xcfc20c81bf0006 0x1c00880130012 0x1ca4084845a8013) (w 0x10c3e1879d0122 0xc0df8017044e 0x1c0048013067e 0x1403140098022)) (q (w 0x41c03c4005802e 0xf8c0b584210cd2 0x16dc06285a7013a 0x1b442ad86b10aa6) (w 0x24e43c48031021e 0x1b3400683cb1146 0xc00c80090002 0x442002c005002e))))) (q (q (q (q (w 0x17a420e80ff020a 0x154c05d82830be6 0x157c0f5824d0592 0x12a4368855b0a36) (w 0x72c3e780a10122 0x1e240c7833d0ac2 0xf2c0b188a31272 0xc0048005001a)) (q (w 0x1782002c0170d8e 0x23c08581f111be 0x2a5c39481ab07a6 0x5436840118006) (w 0x6e401d86b10022 0xc00680050726 0x4636680090002 0x6ac10d82770589))) (q (q (w 0x7ec5568a970e52 0x24544ae40138006 0x198400d8235010e 0x4c36884070d92) (w 0x8c4438125019a 0xe4c0dc80090486 0x440278001000a 0x3f2006c003001a)) (q (w 0x34358814b06ea 0x400283930012 0x2600380a2800b 0x5c00c80050d85) (w 0x261a98008800b 0x3c36882e30059 0x1b3c00388611066 0x194400180050012)))) (q (q (q (w 0x262006c0050006 0x20cc02386d1042e 0x1b1c001800510c2 0x19440008007001a) (w 0x222007c003000a 0x20e4495800b0466 0x1d0c004847f01e6 0x2184023854d06a6)) (q (w 0x3344198557087a 0x1409f800f0d3e 0x1c00686c70006 0x141c0ea40098002) (w 0x1bc53889b90196 0x2405487fb02ca 0x20cc21e8557027e 0x1b1c23f854d10c2))) (q (w 0x1a7c1a9800d0e86 0xc0028001001e 0x3bc00180050ca2 0xe) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  intro h14 h15 h26 h28 h30 h36 h44 h58 h59 h60 h64 h79 h92 h95 h100 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2505799 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1205,(R u79 Z2415 79),Z3501⟩,⟨(R u65 Z440 65),Z1571,Z2648,Z3936⟩,⟨(R u79 Z656 79),(R u37 Z1974 37),(R (R Z2884 u64 64) u184 184),Z4153⟩,⟨Z970,Z2217,Z3206,Z970⟩⟩,⟨⟨(R u65 Z65 65),Z1230,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u26 (R u14 Z476 14) 26),Z1712,Z2753,Z4054⟩,⟨(R (R u79 Z775 79) u95 95),Z2026,(R u57 Z2926 57),(R (R u79 Z775 79) u95 95)⟩,⟨(R Z1040 u92 92),(R u37 Z2281 37),Z3245,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2541,Z3756⟩,⟨(R Z534 u15 15),Z1809,Z2796,Z4078⟩,⟨(R u79 Z811 79),(R u57 Z2074 57),(R u121 Z2942 121),(R u79 Z811 79)⟩,⟨(R u85 Z1106 85),(R u14 Z2339 14),Z3310,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1462 21),Z2613,(R (R Z3906 u36 36) u100 100)⟩,⟨Z558,(R u37 Z1915 37),Z2841,Z4124⟩,⟨Z925,Z2165,(R u57 Z3112 57),Z925⟩,⟨(R u85 Z1168 85),Z2372,Z3359,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1216,Z2420,Z3521⟩,⟨Z455,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2654,Z4019⟩,⟨(R u14 Z678 14),(R u101 Z1987 101),Z2895,(R u14 Z678 14)⟩,⟨Z982,Z2221,Z3210,Z982⟩⟩,⟨⟨Z87,(R u57 (R u26 Z1242 26) 57),Z2480,Z3651⟩,⟨Z500,Z1755,Z2767,Z4058⟩,⟨(R u14 Z789 14),Z2045,(R u121 Z2930 121),(R u14 Z789 14)⟩,⟨(R u85 Z1060 85),(R Z2299 u173 173),(R Z3261 u95 95),(R u85 Z1060 85)⟩⟩,⟨⟨Z141,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2562 u58 58) u178 178),Z3816⟩,⟨Z542,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2811,(R (R Z4106 u36 36) u100 100)⟩,⟨Z821,(R u121 Z2093 121),(R u121 Z2977 121),Z821⟩,⟨(R u85 Z1111 85),(R u14 Z2344 14),Z3317,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1490 85),(R (R Z2619 u59 59) u179 179),Z3911⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1936 101),Z2851,Z4132⟩,⟨Z941,Z2169,(R u121 Z3132 121),Z941⟩,⟨Z1187,Z2387,Z3380,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1220,(R u79 Z2426 79),Z3546⟩,⟨(R u26 (R u14 Z465 14) 26),Z1646,(R u60 Z2665 60),Z4025⟩,⟨(R (R (R u14 Z695 14) u30 30) u142 142),(R u101 Z1997 101),Z2907,(R (R (R u14 Z695 14) u30 30) u142 142)⟩,⟨Z992,Z2256,Z3227,Z992⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),Z2485,Z3666⟩,⟨Z515,(R (R Z1760 u97 97) u100 100),(R Z2777 u53 53),(R (R Z4067 u36 36) u100 100)⟩,⟨(R u14 Z793 14),Z2052,(R u121 Z2934 121),(R u14 Z793 14)⟩,⟨Z1076,(R u101 Z2317 101),Z3293,Z1076⟩⟩,⟨⟨Z158,(R (R Z1389 u92 92) u95 95),Z2588,Z3823⟩,⟨Z546,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2815,(R (R Z4113 u36 36) u100 100)⟩,⟨(R u26 Z894 26),(R u121 Z2106 121),(R u121 Z3037 121),(R u26 Z894 26)⟩,⟨(R u21 Z1131 21),(R u14 Z2348 14),Z3322,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1547 u78 78) u90 90),Z2639,Z3924⟩,⟨(R Z612 u92 92),Z1958,Z2859,Z4139⟩,⟨Z946,Z2185,(R u121 Z3144 121),Z946⟩,⟨Z1193,Z2399,Z3445,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1224,Z2435,Z3612⟩,⟨(R u14 Z472 14),(R (R Z1655 u92 92) u95 95),Z2686,Z4032⟩,⟨(R (R u79 Z771 79) u95 95),Z2011,Z2911,(R (R u79 Z771 79) u95 95)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2274 u100 100) u124 124),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R u26 Z1296 26),(R u57 Z2490 57),Z3694⟩,⟨Z522,Z1785,Z2792,Z4071⟩,⟨Z797,(R Z2060 u100 100),(R u121 Z2938 121),Z797⟩,⟨(R u21 Z1083 21),Z2332,Z3300,(R u21 Z1083 21)⟩⟩,⟨⟨Z175,(R Z1393 u95 95),Z2592,Z3895⟩,⟨Z554,(R u37 Z1908 37),Z2837,Z4117⟩,⟨(R u26 Z903 26),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3041 121),(R u26 Z903 26)⟩,⟨(R u21 Z1144 21),Z2361,Z3328,(R u21 Z1144 21)⟩⟩,⟨⟨Z404,Z1558,Z2644,Z3930⟩,⟨(R Z616 u92 92),(R u37 Z1969 37),Z2869,Z4146⟩,⟨(R Z959 u17 17),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z959 u17 17)⟩,⟨Z1199,Z2411,Z3491,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1213,Z2416,Z3505⟩,⟨(R u65 Z443 65),(R Z1574 u15 15),(R u60 Z2649 60),Z3938⟩,⟨(R u79 Z660 79),(R Z1983 u167 167),(R (R Z2885 u64 64) u184 184),Z4163⟩,⟨Z971,Z2218,Z3207,Z971⟩⟩,⟨⟨(R u65 Z69 65),Z1231,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u26 (R u14 Z478 14) 26),Z1732,Z2764,Z4055⟩,⟨(R (R u79 Z776 79) u95 95),Z2031,(R u57 Z2927 57),(R (R u79 Z776 79) u95 95)⟩,⟨(R Z1041 u92 92),(R u37 Z2284 37),Z3258,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,Z2548,Z3773⟩,⟨(R Z538 u15 15),Z1811,Z2797,(R (R Z4103 u36 36) u100 100)⟩,⟨(R u79 Z812 79),(R u57 Z2076 57),(R u121 Z2943 121),(R u79 Z812 79)⟩,⟨(R u85 Z1107 85),Z2341,(R Z3312 u124 124),(R u85 Z1107 85)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1470 u30 30) u157 157),(R (R Z2615 u59 59) u179 179),Z3907⟩,⟨Z565,(R u101 Z1932 101),Z2842,Z4125⟩,⟨Z928,Z2166,(R u57 Z3117 57),Z928⟩,⟨(R u85 Z1171 85),Z2382,Z3372,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1217,(R u79 Z2421 79),Z3522⟩,⟨Z459,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2656 60),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u14 Z684 14),(R u101 Z1988 101),Z2901,(R u14 Z684 14)⟩,⟨(R Z985 u81 81),Z2222,Z3211,(R Z985 u81 81)⟩⟩,⟨⟨Z88,(R u57 (R u26 Z1245 26) 57),Z2482,Z3661⟩,⟨(R (R Z506 u78 78) u90 90),Z1756,Z2768,Z4061⟩,⟨(R u14 Z790 14),Z2046,(R u121 Z2931 121),(R u14 Z790 14)⟩,⟨(R u85 Z1062 85),(R u101 Z2304 101),(R Z3262 u95 95),(R u85 Z1062 85)⟩⟩,⟨⟨Z149,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2563 u58 58) u178 178),Z3817⟩,⟨(R u79 Z543 79),(R u101 Z1889 101),Z2812,(R (R Z4107 u36 36) u100 100)⟩,⟨Z822,(R u121 Z2096 121),(R u121 Z2978 121),Z822⟩,⟨(R u85 Z1112 85),(R u14 Z2345 14),Z3318,(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1493 85),Z2626,Z3914⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1937 101),Z2852,Z4133⟩,⟨Z943,Z2170,(R u121 Z3137 121),Z943⟩,⟨Z1189,Z2388,Z3422,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1221,(R u79 Z2427 79),Z3547⟩,⟨(R u26 Z469 26),Z1652,Z2674,Z4026⟩,⟨(R u79 Z751 79),(R u101 Z1998 101),Z2908,(R u79 Z751 79)⟩,⟨Z1001,Z2262,Z3231,Z1001⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),Z2486,Z3668⟩,⟨Z516,(R (R Z1761 u97 97) u100 100),(R Z2778 u53 53),Z4068⟩,⟨Z794,Z2057,(R u121 Z2935 121),Z794⟩,⟨(R u21 Z1077 21),(R u101 Z2322 101),Z3294,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z1390 u92 92) u95 95),Z2589,Z3854⟩,⟨Z547,Z1905,Z2823,Z4114⟩,⟨(R u26 Z897 26),Z2117,(R u121 Z3038 121),(R u26 Z897 26)⟩,⟨(R u21 Z1133 21),(R u14 Z2349 14),Z3323,(R u21 Z1133 21)⟩⟩,⟨⟨Z371,(R (R Z1551 u78 78) u90 90),Z2641,Z3925⟩,⟨Z613,(R u37 Z1959 37),Z2860,Z4140⟩,⟨Z954,Z2188,(R Z3155 u117 117),Z954⟩,⟨Z1195,(R Z2404 u15 15),Z3449,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1225,Z2437,Z3613⟩,⟨(R u26 Z473 26),(R Z1656 u95 95),(R (R Z2694 u100 100) u124 124),Z4033⟩,⟨(R u79 Z772 79),Z2019,(R u57 Z2923 57),(R u79 Z772 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2275 u100 100) u124 124),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3704⟩,⟨Z528,(R (R Z1787 u33 33) u36 36),Z2793,Z4072⟩,⟨(R u79 Z808 79),Z2064,(R u121 Z2939 121),(R u79 Z808 79)⟩,⟨(R u21 Z1086 21),(R u14 Z2333 14),Z3304,(R u21 Z1086 21)⟩⟩,⟨⟨Z178,Z1447,Z2593,Z3900⟩,⟨(R u79 Z555 79),(R u37 Z1910 37),Z2838,Z4120⟩,⟨(R Z906 u17 17),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105,(R Z906 u17 17)⟩,⟨(R u85 Z1156 85),Z2366,Z3351,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1560,Z2645,Z3931⟩,⟨(R Z617 u92 92),(R u37 Z1970 37),Z2875,Z4147⟩,⟨(R Z962 u17 17),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z962 u17 17)⟩,⟨Z1200,(R u79 Z2412 79),Z3495,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1214,(R u79 Z2417 79),Z3517⟩,⟨(R u65 Z446 65),(R Z1579 u15 15),Z2651,Z3939⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1985 101),Z2888,Z4164⟩,⟨Z980,Z2219,Z3208,Z980⟩⟩,⟨⟨(R u65 Z70 65),Z1235,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u26 Z479 26),(R (R Z1734 u33 33) u36 36),Z2765,Z4056⟩,⟨Z777,(R Z2033 u36 36),(R u57 Z2928 57),Z777⟩,⟨(R u21 Z1044 21),(R u37 Z2287 37),(R Z3259 u95 95),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2557,Z3774⟩,⟨(R u79 Z539 79),(R (R Z1813 u97 97) u100 100),(R Z2802 u117 117),(R (R Z4104 u36 36) u100 100)⟩,⟨(R u79 Z813 79),(R u57 Z2080 57),(R u121 Z2944 121),(R u79 Z813 79)⟩,⟨(R u85 Z1109 85),(R u14 Z2342 14),(R Z3313 u124 124),(R u85 Z1109 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1478 85),(R (R Z2616 u59 59) u179 179),Z3908⟩,⟨Z566,(R u101 Z1933 101),Z2849,Z4126⟩,⟨(R (R Z930 u81 81) u90 90),Z2167,(R u57 Z3118 57),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1180 u95 95),Z2383,Z3375,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1218,(R u79 Z2424 79),Z3524⟩,⟨(R u14 Z460 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2658 60),Z4023⟩,⟨(R (R (R u14 Z692 14) u30 30) u142 142),(R u101 Z1995 101),Z2904,(R (R (R u14 Z692 14) u30 30) u142 142)⟩,⟨Z989,Z2250,Z3225,Z989⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1248 57),Z2483,Z3663⟩,⟨(R (R Z510 u78 78) u90 90),Z1757,Z2770,Z4063⟩,⟨(R u14 Z791 14),Z2047,(R u121 Z2932 121),(R u14 Z791 14)⟩,⟨(R u85 Z1066 85),(R u101 Z2310 101),(R Z3263 u95 95),(R u85 Z1066 85)⟩⟩,⟨⟨Z152,Z1381,(R (R Z2565 u58 58) u178 178),Z3820⟩,⟨(R u79 Z544 79),(R u101 Z1891 101),Z2813,(R (R Z4110 u36 36) u100 100)⟩,⟨Z823,(R u121 Z2100 121),(R u121 Z2980 121),Z823⟩,⟨Z1129,Z2346,Z3319,Z1129⟩⟩,⟨⟨Z336,Z1530,Z2627,Z3916⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1939 101),(R Z2855 u117 117),Z4134⟩,⟨Z944,Z2181,(R u121 Z3138 121),Z944⟩,⟨Z1190,Z2390,Z3427,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1222,(R u79 Z2428 79),Z3608⟩,⟨(R u14 Z470 14),(R (R Z1653 u92 92) u95 95),Z2677,Z4027⟩,⟨(R u79 Z752 79),(R u101 Z1999 101),Z2909,(R u79 Z752 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2270 u100 100) u124 124),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1280 121),Z2487,Z3670⟩,⟨Z520,Z1765,Z2790,Z4069⟩,⟨Z795,(R Z2058 u100 100),(R u121 Z2936 121),Z795⟩,⟨(R u21 Z1080 21),Z2325,Z3298,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z164 u36 36),(R Z1391 u92 92),Z2590,Z3866⟩,⟨Z548,(R u37 Z1906 37),Z2824,Z4115⟩,⟨(R u26 Z898 26),Z2135,(R u121 Z3039 121),(R u26 Z898 26)⟩,⟨(R u21 Z1140 21),Z2356,Z3325,(R u21 Z1140 21)⟩⟩,⟨⟨Z372,Z1554,Z2642,(R (R Z3928 u36 36) u100 100)⟩,⟨(R Z614 u92 92),(R u37 Z1960 37),Z2862,Z4141⟩,⟨Z956,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158,Z956⟩,⟨Z1196,(R Z2406 u15 15),Z3488,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1226,Z2444,Z3632⟩,⟨Z474,(R (R Z1657 u92 92) u95 95),(R (R Z2698 u100 100) u124 124),Z4050⟩,⟨(R (R u79 Z773 79) u95 95),Z2020,(R u57 Z2924 57),(R (R u79 Z773 79) u95 95)⟩,⟨(R Z1036 u92 92),Z2276,Z3239,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u121 Z2516 121),Z3752⟩,⟨Z532,(R (R Z1788 u33 33) u36 36),Z2794,Z4075⟩,⟨(R u79 Z809 79),(R u57 Z2067 57),(R u121 Z2940 121),(R u79 Z809 79)⟩,⟨(R u85 Z1103 85),Z2335,Z3305,(R u85 Z1103 85)⟩⟩,⟨⟨Z181,(R u21 Z1458 21),Z2594,Z3902⟩,⟨(R u79 Z556 79),(R u37 Z1911 37),Z2839,Z4122⟩,⟨Z921,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3106 57),Z921⟩,⟨(R u85 Z1159 85),Z2367,Z3352,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1562,Z2646,Z3932⟩,⟨Z618,(R u37 Z1971 37),(R (R Z2880 u64 64) u184 184),Z4150⟩,⟨Z967,Z2213,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z967⟩,⟨Z1201,Z2413,Z3496,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1215,(R u79 Z2418 79),Z3519⟩,⟨(R u65 Z449 65),Z1606,(R u60 Z2652 60),Z4018⟩,⟨(R u14 Z672 14),(R u101 Z1986 101),Z2893,Z4167⟩,⟨Z981,Z2220,Z3209,Z981⟩⟩,⟨⟨(R u65 Z71 65),(R u57 (R u26 Z1239 26) 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3649⟩,⟨Z489,(R (R Z1735 u33 33) u36 36),Z2766,Z4057⟩,⟨(R u14 Z788 14),(R Z2034 u36 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u14 Z788 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2291 37),(R Z3260 u95 95),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2560,Z3810⟩,⟨Z541,(R (R Z1814 u97 97) u100 100),Z2806,(R (R Z4105 u36 36) u100 100)⟩,⟨Z820,(R Z2086 u33 33),(R u121 Z2945 121),Z820⟩,⟨(R u85 Z1110 85),Z2343,(R Z3316 u124 124),(R u85 Z1110 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1481 85),(R (R Z2618 u59 59) u179 179),Z3910⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1934 101),Z2850,Z4131⟩,⟨Z936,Z2168,(R u57 Z3124 57),Z936⟩,⟨Z1182,Z2385,Z3378,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1219,Z2425,Z3525⟩,⟨(R u26 Z462 26),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2662 60),Z4024⟩,⟨(R (R (R u14 Z694 14) u30 30) u142 142),(R u101 Z1996 101),Z2906,(R (R (R u14 Z694 14) u30 30) u142 142)⟩,⟨Z990,Z2253,Z3226,Z990⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1251 57),Z2484,Z3665⟩,⟨Z512,Z1758,(R Z2776 u53 53),Z4064⟩,⟨(R u14 Z792 14),Z2051,(R u121 Z2933 121),(R u14 Z792 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2316 101),Z3292,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z155,(R (R Z1388 u92 92) u95 95),(R (R Z2567 u58 58) u178 178),Z3821⟩,⟨(R u79 Z545 79),(R u101 Z1895 101),Z2814,(R (R Z4112 u36 36) u100 100)⟩,⟨Z883,(R u121 Z2102 121),(R u121 Z3036 121),Z883⟩,⟨(R u21 Z1130 21),(R u14 Z2347 14),Z3321,(R u21 Z1130 21)⟩⟩,⟨⟨(R u79 Z344 79),Z1541,Z2630,Z3917⟩,⟨Z609,(R u101 Z1941 101),(R Z2856 u117 117),Z4137⟩,⟨Z945,Z2183,(R u121 Z3143 121),Z945⟩,⟨Z1191,Z2394,Z3430,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1223,Z2429,Z3610⟩,⟨(R u26 (R u14 Z471 14) 26),(R (R Z1654 u92 92) u95 95),Z2680,Z4030⟩,⟨(R u79 Z757 79),(R u101 Z2000 101),Z2910,(R u79 Z757 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2273 u100 100) u124 124),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1282 u81 81) u90 90),Z2488,Z3690⟩,⟨Z521,Z1782,Z2791,Z4070⟩,⟨Z796,(R Z2059 u100 100),(R u121 Z2937 121),Z796⟩,⟨(R u21 Z1082 21),Z2329,Z3299,(R u21 Z1082 21)⟩⟩,⟨⟨Z172,(R (R Z1392 u92 92) u95 95),Z2591,Z3868⟩,⟨(R u79 Z551 79),(R u37 Z1907 37),(R Z2829 u53 53),Z4116⟩,⟨(R u26 Z901 26),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3040 121),(R u26 Z901 26)⟩,⟨(R u21 Z1142 21),Z2358,Z3327,(R u21 Z1142 21)⟩⟩,⟨⟨Z403,Z1557,Z2643,Z3929⟩,⟨(R Z615 u92 92),(R u37 Z1961 37),Z2863,Z4144⟩,⟨(R Z957 u17 17),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z957 u17 17)⟩,⟨Z1197,Z2409,Z3489,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1228,Z2450,Z3635⟩,⟨(R u26 Z475 26),(R Z1658 u92 92),(R (R Z2699 u100 100) u124 124),(R (R Z4053 u36 36) u100 100)⟩,⟨(R (R u79 Z774 79) u95 95),Z2025,(R u57 Z2925 57),(R (R u79 Z774 79) u95 95)⟩,⟨(R Z1037 u92 92),(R u37 Z2278 37),Z3242,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3755⟩,⟨(R Z533 u15 15),Z1808,Z2795,Z4077⟩,⟨(R u79 Z810 79),(R u57 Z2070 57),(R u121 Z2941 121),(R u79 Z810 79)⟩,⟨(R u85 Z1104 85),(R u14 Z2336 14),Z3306,(R u85 Z1104 85)⟩⟩,⟨⟨Z184,(R u21 Z1461 21),Z2610,Z3903⟩,⟨(R u79 Z557 79),(R u37 Z1913 37),Z2840,Z4123⟩,⟨Z922,Z2164,(R u57 Z3111 57),Z922⟩,⟨(R u85 Z1167 85),Z2369,Z3353,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1566,Z2647,Z3933⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1972 37),(R (R Z2881 u64 64) u184 184),Z4152⟩,⟨Z969,Z2214,Z3205,Z969⟩,⟨Z1202,Z2414,Z3500,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
