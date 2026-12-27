import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2573559 : Store4 := (node (node (node (node (node (lf 57349) (lf 139103322218715) (lf 57349) (lf 57349)) (node (lf 101166882275492) (lf 974931) (lf 101166882275492) (lf 101166882275492)) (node (lf 68723570860085) (lf 3227907) (lf 68723570860085) (lf 68723570860085)) (lf 14631420108)) (node (node (lf 4765048839) (lf 17114587355) (lf 4765048839) (lf 4765048839)) (node (lf 4228259887) (lf 7986667575) (lf 4228259887) (lf 4228259887)) (node (lf 139100905971885) (lf 3309867) (lf 139100905971885) (lf 139100905971885)) (lf 14966989007)) (node (node (lf 1237015) (lf 1933476) (lf 1237015) (lf 1237015)) (node (lf 12953460909) (lf 17114816731) (lf 12953460909) (lf 12953460909)) (node (lf 12819325111) (lf 3285391) (lf 12819325111) (lf 12819325111)) (lf 14698602707)) (node (node (lf 1351717) (lf 1957999) (lf 1351717) (lf 1351717)) (node (lf 29140413874196) (lf 9445881521099734106334) (lf 29140413874196) (lf 29140413874196)) (node (lf 1613893) (lf 138550545711156) (lf 1613893) (lf 1613893)) (lf 531476438915268630))) (node (node (node (lf 1106053) (lf 139103053717709) (lf 1106053) (lf 1106053)) (node (lf 12483674284) (lf 679987) (lf 12483674284) (lf 12483674284)) (node (lf 68723839311925) (lf 3350935) (lf 68723839311925) (lf 68723839311925)) (lf 14027432133)) (node (node (lf 11745239183) (lf 1843297) (lf 11745239183) (lf 11745239183)) (node (lf 7449600047) (lf 2023639) (lf 7449600047) (lf 7449600047)) (node (lf 69823350956087) (lf 3244363) (lf 69823350956087) (lf 69823350956087)) (lf 6510223439)) (node (node (lf 12282159251) (lf 16510730406) (lf 12282159251) (lf 12282159251)) (node (lf 1466419) (lf 68727664902204) (lf 1466419) (lf 1466419)) (node (lf 140200551833775) (lf 1179664) (lf 140200551833775) (lf 140200551833775)) (lf 50583239802900)) (node (node (lf 1351813) (lf 1958063) (lf 1351813) (lf 1351813)) (node (lf 531458844581576726) (lf 9445881518900173848766) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14295801989) (lf 138552693194836) (lf 14295801989) (lf 14295801989)) (lf 6376087635))) (node (node (node (lf 2483200005) (lf 69825364451415) (lf 2483200005) (lf 2483200005)) (node (lf 7315267629) (lf 2056403) (lf 7315267629) (lf 7315267629)) (node (lf 68723570810925) (lf 3227941) (lf 68723570810925) (lf 68723570810925)) (lf 15906480325)) (node (node (lf 5704425491) (lf 53332622835744) (lf 5704425491) (lf 5704425491)) (node (lf 8781505959783715618958) (lf 8523849851) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115691405495) (lf 3277139) (lf 106115691405495) (lf 106115691405495)) (lf 15101206733)) (node (node (lf 4093911061) (lf 200118431744044) (lf 4093911061) (lf 4093911061)) (node (lf 3691405331) (lf 1153060609606910140) (lf 3691405331) (lf 3691405331)) (node (lf 35738289143840) (lf 1736788) (lf 35738289143840) (lf 35738289143840)) (lf 990910679573217428)) (node (node (lf 161631296610310) (lf 17114718415) (lf 161631296610310) (lf 161631296610310)) (node (lf 9076653868811560468630) (lf 17249067201) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5839052807) (lf 53332555767885))) (node (node (node (lf 13221666949) (lf 140202833862871) (lf 13221666949) (lf 13221666949)) (node (lf 15906250925) (lf 974935) (lf 15906250925) (lf 15906250925)) (node (lf 139101174472891) (lf 3326247) (lf 139101174472891) (lf 139101174472891)) (lf 6375989319)) (node (node (lf 5704687637) (lf 9445746397716005126304) (lf 5704687637) (lf 5704687637)) (node (lf 12953460911) (lf 8523833403) (lf 12953460911) (lf 12953460911)) (node (lf 12953575607) (lf 3342691) (lf 12953575607) (lf 12953575607)) (lf 5704933395)) (node (node (lf 6509830161) (lf 16980484301) (lf 6509830161) (lf 6509830161)) (node (lf 12282388627) (lf 572024230805094462) (lf 12282388627) (lf 12282388627)) (node (lf 9445602264933595545760) (lf 2080894) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 531476438915366982)) (node (node (lf 12282355879) (lf 1153052362329948336) (lf 12282355879) (lf 12282355879)) (node (lf 12819341499) (lf 17248821441) (lf 12819341499) (lf 12819341499)) (lf 581701) (lf 8389402717)))) (node (node (node (node (lf 155653) (lf 139103053766869) (lf 155653) (lf 155653)) (node (lf 101166882275464) (lf 974899) (lf 101166882275464) (lf 101166882275464)) (node (lf 8389107771) (lf 3252619) (lf 8389107771) (lf 8389107771)) (lf 7315529805)) (node (node (lf 11208302727) (lf 140202699579599) (lf 11208302727) (lf 11208302727)) (node (lf 7449485359) (lf 2089207) (lf 7449485359) (lf 7449485359)) (node (lf 864795044787683500) (lf 3326251) (lf 864795044787683500) (lf 864795044787683500)) (lf 16040714439)) (node (node (lf 47832446984211) (lf 1605796) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686289) (lf 17114816699) (lf 11879686289) (lf 11879686289)) (node (lf 140200551866551) (lf 3342703) (lf 140200551866551) (lf 140200551866551)) (lf 14430134419)) (node (node (lf 160531650748420) (lf 201218077605934) (lf 160531650748420) (lf 160531650748420)) (node (lf 32988905898004) (lf 9445881521099734106302) (lf 32988905898004) (lf 32988905898004)) (node (lf 5704884293) (lf 139650057355316) (lf 5704884293) (lf 5704884293)) (lf 118211661586583))) (node (node (node (lf 9798992004) (lf 69825498701915) (lf 9798992004) (lf 9798992004)) (node (lf 1417261) (lf 549504032302579762) (lf 1417261) (lf 1417261)) (node (lf 68723839311917) (lf 3227927) (lf 68723839311917) (lf 68723839311917)) (lf 14832771277)) (node (node (lf 5570207763) (lf 53332690051153) (lf 5570207763) (lf 5570207763)) (node (lf 11879702695) (lf 2023607) (lf 11879702695) (lf 11879702695)) (node (lf 69823350956079) (lf 3293515) (lf 69823350956079) (lf 69823350956079)) (lf 6510223437)) (node (node (lf 118209782145171) (lf 15973531814) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 68727664771132) (lf 3691421747) (lf 3691421747)) (node (lf 17114325175) (lf 1474612) (lf 17114325175) (lf 17114325175)) (lf 46734747664404)) (node (node (lf 12148121765) (lf 17114718415) (lf 12148121765) (lf 12148121765)) (node (lf 531454995955236886) (lf 17249067261) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 116561924366468) (lf 139654889193596) (lf 116561924366468) (lf 116561924366468)) (lf 1810525))) (node (node (node (lf 4630683653) (lf 69825364418639) (lf 4630683653) (lf 4630683653)) (node (lf 4094009381) (lf 1728691) (lf 4094009381) (lf 4094009381)) (node (lf 8389107765) (lf 3309861) (lf 8389107765) (lf 8389107765)) (lf 15906611405)) (node (node (lf 46732801122323) (lf 53332488618016) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460911) (lf 8389615707) (lf 12953460911) (lf 12953460911)) (node (lf 12953575611) (lf 3318163) (lf 12953575611) (lf 12953575611)) (lf 14027432081)) (node (node (lf 6241394709) (lf 2072813) (lf 6241394709) (lf 6241394709)) (node (lf 12550840499) (lf 1153060609606779068) (lf 12550840499) (lf 12550840499)) (node (lf 35738289045536) (lf 1753174) (lf 35738289045536) (lf 35738289045536)) (lf 1761367)) (node (node (lf 1433767) (lf 17114718383) (lf 1433767) (lf 1433767)) (node (lf 12953526455) (lf 17249050849) (lf 12953526455) (lf 12953526455)) (lf 14430101703) (lf 68725987057749))) (node (node (node (lf 13221798021) (lf 15101321423) (lf 13221798021) (lf 13221798021)) (node (lf 15906349229) (lf 974903) (lf 15906349229) (lf 15906349229)) (node (lf 139100906021045) (lf 3195179) (lf 139100906021045) (lf 139100906021045)) (lf 7449731143)) (node (node (lf 46732801122309) (lf 9445746396616225063072) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460909) (lf 17114833147) (lf 12953460909) (lf 12953460909)) (node (lf 12953575599) (lf 3178861) (lf 12953575599) (lf 12953575599)) (lf 5839151123)) (node (node (lf 6510092321) (lf 16980484269) (lf 6510092321) (lf 6510092321)) (node (lf 1482805) (lf 572024230804963390) (lf 1482805) (lf 1482805)) (node (lf 9445602264933595480224) (lf 100067638165556) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 423386199232135190)) (node (node (lf 12282290311) (lf 140753461969072) (lf 12282290311) (lf 12282290311)) (node (lf 1548349) (lf 3162371) (lf 1548349) (lf 1548349)) (lf 43985163288584) (lf 68725718556749)))) (node (node (node (node (lf 155655) (lf 139103322218709) (lf 155655) (lf 155655)) (node (lf 101166882259080) (lf 1007699) (lf 101166882259080) (lf 101166882259080)) (node (lf 35738221977645) (lf 3260675) (lf 35738221977645) (lf 35738221977645)) (lf 7315497029)) (node (node (lf 13355786375) (lf 17114587351) (lf 13355786375) (lf 13355786375)) (node (lf 4228243495) (lf 17114783959) (lf 4228243495) (lf 4228243495)) (node (lf 1564735) (lf 3350935) (lf 1564735) (lf 1564735)) (lf 16040845519)) (node (node (lf 47832446984199) (lf 15839297700) (lf 47832446984199) (lf 47832446984199)) (node (lf 1581233) (lf 16846119099) (lf 1581233) (lf 1581233)) (node (lf 17114325179) (lf 3252619) (lf 17114325179) (lf 17114325179)) (lf 1744981)) (node (node (lf 1417381) (lf 2089199) (lf 1417381) (lf 1417381)) (node (lf 828761849185206420) (lf 9445881521099733975230) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5704818693) (lf 138550679928886) (lf 5704818693) (lf 5704818693)) (lf 123709622509781))) (node (node (node (lf 1409359877) (lf 69825498701911) (lf 1409359877) (lf 1409359877)) (node (lf 3288703013) (lf 2056439) (lf 3288703013) (lf 3288703013)) (node (lf 8389140541) (lf 3277079) (lf 8389140541) (lf 8389140541)) (lf 15906513101)) (node (node (lf 3422740499) (lf 53332622934096) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 16577650871) (lf 12819243183) (lf 12819243183)) (node (lf 69823216705591) (lf 3342667) (lf 69823216705591) (lf 69823216705591)) (lf 15101206735)) (node (node (lf 12282159239) (lf 16510402726) (lf 12282159239) (lf 12282159239)) (node (lf 3959857203) (lf 68726725247036) (lf 3959857203) (lf 3959857203)) (node (lf 1581121) (lf 1490998) (lf 1581121) (lf 1581121)) (lf 50583239688212)) (node (node (lf 12148056197) (lf 17114718383) (lf 12148056197) (lf 12148056197)) (node (lf 9076653869361651925158) (lf 141304359002305) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1630279) (lf 6510321755))) (node (node (node (lf 4630814725) (lf 140202833862875) (lf 4630814725) (lf 4630814725)) (node (lf 7315234853) (lf 137455463973042) (lf 7315234853) (lf 7315234853)) (node (lf 8389107757) (lf 3211559) (lf 8389107757) (lf 8389107757)) (lf 6376005711)) (node (node (lf 3556941829) (lf 123710025179345) (lf 3556941829) (lf 3556941829)) (node (lf 1450159) (lf 8389615675) (lf 1450159) (lf 1450159)) (node (lf 140200686117051) (lf 3228003) (lf 140200686117051) (lf 140200686117051)) (lf 5839167571)) (node (node (lf 6241624097) (lf 1941709) (lf 6241624097) (lf 6241624097)) (node (lf 12148170899) (lf 1153060608667254972) (lf 12148170899) (lf 12148170899)) (node (lf 35738154827808) (lf 1835104) (lf 35738154827808) (lf 35738154827808)) (lf 52232641470487)) (node (node (lf 1499303) (lf 140753462198480) (lf 1499303) (lf 1499303)) (node (lf 12953526453) (lf 17249050817) (lf 12953526453) (lf 12953526453)) (lf 14430036103) (lf 6510321749))) (node (node (node (lf 1105927) (lf 17114603743) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 8523800663) (lf 1433647) (lf 1433647)) (node (lf 106115557138605) (lf 3244331) (lf 106115557138605) (lf 106115557138605)) (lf 7449862223)) (node (node (lf 117110136283283) (lf 2900067) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450157) (lf 16980599003) (lf 1450157) (lf 1450157)) (node (lf 140200686117039) (lf 3342701) (lf 140200686117039) (lf 140200686117039)) (lf 12470404365078758055954)) (node (node (lf 12953329809) (lf 15906480301) (lf 12953329809) (lf 12953329809)) (node (lf 32988906012708) (lf 572024230268092478) (lf 32988906012708) (lf 32988906012708)) (node (lf 9445602264933327044768) (lf 105565196386356) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 531476438915366934)) (node (node (lf 12416589991) (lf 140753327751344) (lf 12416589991) (lf 12416589991)) (node (lf 68723839311931) (lf 3187075) (lf 68723839311931) (lf 68723839311931)) (lf 745551) (lf 8389369941)))) (node (node (node (node (lf 141838207991812) (lf 139103322218701) (lf 141838207991812) (lf 141838207991812)) (node (lf 163831125229612) (lf 1007667) (lf 163831125229612) (lf 163831125229612)) (node (lf 4362575925) (lf 3326211) (lf 4362575925) (lf 4362575925)) (lf 7315628109)) (node (node (lf 13356032135) (lf 17114587343) (lf 13356032135) (lf 13356032135)) (node (lf 7449468967) (lf 17114783927) (lf 7449468967) (lf 7449468967)) (node (lf 69823350956091) (lf 3195211) (lf 69823350956091) (lf 69823350956091)) (lf 1712209)) (node (node (lf 1252047976952643590) (lf 16510730438) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12953460881) (lf 68727664902236) (lf 12953460881) (lf 12953460881)) (node (lf 12819292335) (lf 3219847) (lf 12819292335) (lf 12819292335)) (lf 50583239802948)) (node (node (lf 1482917) (lf 1958095) (lf 1482917) (lf 1482917)) (node (lf 531458844581576742) (lf 9445881521099197104318) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14295867589) (lf 123158187999296) (lf 14295867589) (lf 14295867589)) (lf 6376104027))) (node (node (node (lf 2483101701) (lf 69825498701903) (lf 2483101701) (lf 2483101701)) (node (lf 4094042157) (lf 2023603) (lf 4094042157) (lf 4094042157)) (node (lf 4094074925) (lf 3195173) (lf 4094074925) (lf 4094074925)) (lf 14832738501)) (node (node (lf 1220629) (lf 53332622934048) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 2056315) (lf 16040583343) (lf 16040583343)) (node (lf 69823216672815) (lf 3227987) (lf 69823216672815) (lf 69823216672815)) (lf 14027448465)) (node (node (lf 14429905047) (lf 1941613) (lf 14429905047) (lf 14429905047)) (node (lf 3557187603) (lf 1153060609606910172) (lf 3557187603) (lf 3557187603)) (node (lf 35738289143856) (lf 1572928) (lf 35738289143856) (lf 35738289143856)) (lf 990910679573217476)) (node (node (lf 1368103) (lf 16040714415) (lf 1368103) (lf 1368103)) (node (lf 9076626847213796245654) (lf 17249067233) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 5839118407) (lf 68725718605909))) (node (node (node (lf 11074084997) (lf 15101321435) (lf 11074084997) (lf 11074084997)) (node (lf 7315365933) (lf 1040503) (lf 7315365933) (lf 7315365933)) (node (lf 106115557187765) (lf 3227943) (lf 106115557187765) (lf 106115557187765)) (lf 7449747535)) (node (node (lf 5704425477) (lf 9445746397716005191840) (lf 5704425477) (lf 5704425477)) (node (lf 106114751783057) (lf 8523833435) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115691372719) (lf 3309923) (lf 106115691372719) (lf 106115691372719)) (lf 6107603027)) (node (node (lf 1318945) (lf 1941677) (lf 1318945) (lf 1318945)) (node (lf 12550856883) (lf 572024230805094494) (lf 12550856883) (lf 12550856883)) (node (lf 106115691421881) (lf 2064508) (lf 106115691421881) (lf 106115691421881)) (lf 47834326425623)) (node (node (lf 1368199) (lf 140753462198448) (lf 1368199) (lf 1368199)) (node (lf 1531963) (lf 141304224555201) (lf 1531963) (lf 1531963)) (lf 117661570228358) (lf 6510321741))) (node (node (node (lf 2617434119) (lf 140202699612375) (lf 2617434119) (lf 2617434119)) (node (lf 3288719399) (lf 8523800631) (lf 3288719399) (lf 3288719399)) (node (lf 139101174472877) (lf 3260715) (lf 139101174472877) (lf 139101174472877)) (lf 14027448519)) (node (node (lf 117110136283269) (lf 1933508) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751766673) (lf 16980598971) (lf 106114751766673) (lf 106114751766673)) (node (lf 17114341567) (lf 3211631) (lf 17114341567) (lf 17114341567)) (lf 14430150867)) (node (node (lf 15101075617) (lf 16980484269) (lf 15101075617) (lf 15101075617)) (node (lf 32988906012692) (lf 572022031244836926) (lf 32988906012692) (lf 32988906012692)) (node (lf 9445602263833815416992) (lf 123157382692916) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 531472590289027094)) (node (node (lf 12416491657) (lf 1007735) (lf 12416491657) (lf 12416491657)) (node (lf 4094124085) (lf 3195139) (lf 4094124085) (lf 4094124085)) (lf 181425459019852) (lf 8389369933)))))
set_option maxRecDepth 65536 in
private def p2573559 : Prog := (q (q (q (q (q (q (q (q (w 0x71a1b6c2b105b5 0x2221b7c2c7050a 0xb6a09ac135027a 0x76a09ec281050a) (w 0x9220edc1e10502 0xa240ee41e1851e 0x32c074428f8506 0xdce15d82ce86e3)) (q (w 0xb2a1bac1b50391 0x4ec04443778562 0xbb416941338266 0xd1c193413b8576) (w 0xd34079834e864f 0xdee15882d686f3 0xb5a1bec0cb01c1 0x3d41a7437f850a))) (q (q (w 0xe0e15d82d08703 0x2221c2c29705b1 0x3140af40bb8176 0xe2614b82da870f) (w 0x5fc19083330655 0xc24191438b810e 0x6d40e54323810e 0xe3615f80888397)) (q (w 0x222185c3450615 0xc8404341438286 0xe3e062827a8643 0x37a162c2c50529) (w 0xc9c19f43918512 0xe4e131832782fe 0xc021cac2bb05c1 0x4840444397868a)))) (q (q (q (w 0xe5c194411b8236 0x372090c17f000e 0x8340ec43978196 0x32c0734399853a) (w 0xc1a1cec29f0737 0x35c14a43078612 0xc2615882c6852b 0x7221cec1290739)) (q (w 0x6021cfc1f50072 0x9ec13b819f04ba 0x9ec04c8274833f 0x9d6161808884bb) (w 0xc061818301000d 0x38607082890391 0xb1a0e0c1c10589 0x1cc0444185830a))) (q (q (w 0xb1e18e8086858b 0x222181c32902fd 0x97c1204117822e 0xca614382da863b) (w 0xbee17e82fb000d 0x76a17ec1f5045d 0xaec17143a18082 0x5a60b482428747)) (q (w 0xe9606f82870595 0xdd601c81f506e9 0x45a1d3c03901bd 0x63413b4117823a) (w 0x7f40e443a984f6 0x57c05f81328757 0xa405843ad82b2 0x4c409b80ba8053))))) (q (q (q (q (w 0xdb2058c15902be 0xc1c00340bb852e 0x45e05c81168263 0x5720a1c1490285) (w 0x7420a4c05f0266 0x4640444159840a 0xe41d541d1823e 0x474060815e860f)) (q (w 0xb9c14682e8823b 0xb9e02e83ac82bf 0x1a174c2ff000d 0xc6c0434007860a) (w 0x21e18f808685ff 0x5fa182c32b02fd 0xcbc0de417f865a 0x6f619881bc8637))) (q (q (w 0x8f218fc3350479 0xcdc11e432b8672 0xc3e1a3830e847b 0xbfa174c34705d1) (w 0xd1418842ff868e 0xc5e1a283168623 0xc7a18dc3450635 0xd04003431f868a)) (q (w 0x21e1a08086800f 0xc62182c3330609 0xaac1264319864a 0x48a196c075064b) (w 0xb3c13e82bf017a 0x37a091c25305aa 0x4dc0ae432f8196 0xb4c04c838c826f)))) (q (q (q (w 0xaec172409985aa 0x2fc05b80888663 0x2fe0fa8232816f 0x8ba199c0d101d1) (w 0xa9419843358416 0xcde1768225027e 0xb4a0f6c1ed0669 0xa1c07341938326)) (q (w 0xad615a82ca866b 0xce605080a305b1 0x27e050809f066a 0xb3219ac2eb0729) (w 0x3f415a408f811e 0xad6132827a81fb 0xd06156804f01e1 0x23a19ec3230679))) (q (q (w 0xae416c408f8122 0xd0e1a182628123 0x9a403cc0790491 0xb7c13f82dc868b) (w 0x31c02e815a84ff 0xb4615f82d0818f 0xc12117c1f9045d 0xc0a16ec20f0416)) (q (w 0x22216fc20f0416 0x2a060c0c10172 0x8241b9403d807a 0x424164430384b2) (w 0xcee19d8250868f 0xb3a1b6c2f3059d 0x30409b437384a6 0x2c6058811903a2)))))) (q (q (q (q (q (w 0x2c209bc2ed0745 0xae416d40b185ea 0x95c03582408573 0xf601f803c80d7) (w 0x55201fc20505a9 0xe12047c10b011e 0x32c145410b8562 0xe3601c81ca870b)) (q (w 0x32c1d5c10701bd 0xa8c13282e0875b 0xec602d8150875f 0x32c1d5c0390755) (w 0x9ac113815e8767 0x89e129824082bf 0x9e2168c25305a1 0x4a40a740ad815a))) (q (q (w 0x73c14882ce876b 0x9da0c6c189031a 0x9ac13d41cf84de 0x9ee06583a684df) (w 0x3b2147c28f01d5 0x6d40ef40ed8556 0xe9e15182468523 0xe2a14ac2ab0529)) (q (w 0x4c21dbc12d025e 0x2221dcc0330076 0xb4c167809b01f2 0xb1c18880628137) (w 0x3ac01081de81f3 0x16c11743bb808a 0xdfe1bf81dc845f 0xe8a1dec10d0591)))) (q (q (q (w 0x5aa1d1c2650546 0x68c0bb43bf8322 0x8ea1e0c32d0492 0xadc14541a18342) (w 0x1e615580788787 0x56200dc01b02d5 0xe8a0acc1bf03ca 0x62c0c641bf85d6)) (q (w 0x27e14f809e831b 0xeea0f2c2990521 0xa8414742918542 0xdfe14e837e851f) (w 0x30e12d80c304f9 0x3aa0c8c19105a9 0x71a1d1c04301a2 0x8da0c2c1fb030a))) (q (q (w 0x7a40de41a18342 0x39c00f8046837b 0x84416b41c781d2 0x84c1c541e9856e) (w 0xa0c19441fb8422 0xca603a82488507 0x7620c8c18f0321 0x5be14b821302de)) (q (w 0xe921ddc0a304c5 0x4821d2c1fd0072 0xaac194412182c6 0x9601281768653) (w 0xe821e2c113065d 0x7721d0c0f102da 0xa8c09b41dd8086 0xa0e14180e6826f))))) (q (q (q (q (w 0x38a1e3c2b10591 0x33406e43c980c2 0x7c60f8823281bb 0xc820fbc1f70465) (w 0x6121e5c12b024e 0x14c1974185836a 0xf36022830080a7 0x1e0e380070619)) (q (w 0x71e1d58289073d 0x53a144c03b0601 0xdea028c15300a2 0x54e10981d90336) (w 0x9320f4c29903d1 0x4b415c407b80f6 0xc0613283a68573 0x6b4186c1b10301))) (q (q (w 0xf3e182823c8757 0x372153c2a701e1 0xbd41b340dd8202 0x994124436785e6) (w 0x10c19943d18546 0x1140b881de8667 0x77e02f835482e3 0xa461dc80cb0521)) (q (w 0xa421e9c0390695 0x19c1214291836a 0x2d405e808887ab 0x51c0a08088816b) (w 0x99405e82768283 0x2960528070817b 0x9220a3c3a30666 0x5940904333858a)))) (q (q (q (w 0xe8e19583c28243 0xeee16c83bb029d 0xf0e17981ad0471 0x8fa19cc339029d) (w 0x4c41d143d784a6 0xc720b2c1650242 0x9a4124431d80ca 0x86e10d83c28747)) (q (w 0x9021e1c2f306e5 0x641df43d9877e 0xce200cc2430482 0x984125412b8256) (w 0x94619e82508673 0xce2012c1a30049 0x2cc04c41a382da 0x35c1d180888133))) (q (q (w 0x2ce155814101e2 0xf0c09182bd0755 0xb8c0d2833081af 0x6440b541418576) (w 0x5841e482428323 0x9cc09b41a58396 0xcc61398248826f 0x8fa19cc067044d)) (q (w 0x89c12980690322 0x9da19ec1c50323 0x3140e8826904a6 0xcf617a833d0757) (w 0x74408f8135026d 0x26604c815a826b 0x4de13b826903a1 0x48a13bc2d10181))))))) (q (q (q (q (q (q (w 0x1a40b58189031e 0x48e1298227047e 0xcc205ec25b0179 0x63e1518089058a) (w 0x48e19e81c50245 0x902162c25904f9 0xce409142d180ce 0xd9c1ba835c8247)) (q (w 0x48e19c833d0246 0xb5412dc25b0111 0xcc616982bf068a 0x22219ec06f0345) (w 0x1e21a2c2bf068a 0xa5c1bd407984e6 0x5c6150817084e7 0x51a141c29f0505))) (q (q (w 0x44c1d24005800a 0x1615080048227 0xb4c16a82bf04b5 0x64e0c98382828f) (w 0xe64141833d04fd 0x41c0d2425b841a 0x85c11b41a58072 0x4a412d42018402)) (q (w 0x6960d28122846f 0xbac0df80bd0285 0x2d40cf818e817b 0x5141d38221031f) (w 0xbac0df8265075e 0x5b40f241458576 0x1d4059832d0082 0xe640b6824c833f)))) (q (q (q (w 0x8dc1af42218556 0x6941b1819f06b6 0xc7409181b5028a 0x35c103816a828b) (w 0x8fc034814505e6 0x48c0a681c50482 0x602091c33904a6 0xd220a2c2030412)) (q (w 0x4d409d405980b2 0x3c606480f0826b 0x4ee03a82ab0781 0xe820b5c06902d1) (w 0x494130824b03c2 0x884142813d05ae 0x89a0cfc2ab041a 0xcc407d80e300c2))) (q (q (w 0x8141a682ab05e6 0x6961a5812306a2 0x37a103c075033d 0x2f41ac4221819a) (w 0xd5414c834d040e 0x81e14c8206817b 0xdfa05ec1a50179 0xeb41a741a5867a)) (q (w 0x4ca11bc34b017a 0x26616a809904be 0xd2c19781df01f6 0xd4411482f7040a) (w 0x93611b80bd0246 0xb5c130831d0665 0xb4c14682af057e 0x69c133838e84b7))))) (q (q (q (q (w 0x80c104822d0302 0x48c1a8825b03d6 0x8dc0d3c355041a 0xa84126832f01f6) (w 0x51205ec0bd0696 0x4d609f81350282 0xd4405e83590546 0x76a05ec2370246)) (q (w 0xa8402280eb0042 0x8dc17a80bc8043 0x8ec0c68180808b 0x8a40ef82010342) (w 0x59c0c040bd840a 0xd4410280d68283 0x35e0a682f30246 0xc54028809f00e1))) (q (q (w 0x1461ce812905d2 0x6c40c082bd0785 0x17c10d82f30472 0x9a413c4071840a) (w 0xfc15f81d10182 0x8d40c0825906da 0x2f410d8071042e 0x81406b834f00be)) (q (w 0xfe179812306a2 0x6ec0ee407186aa 0x8a41d581a6813f 0x1441a782f5053a) (w 0xa74010809f006a 0x81c1a680cb041a 0xd2c1ac804500e2 0xd4417681348043)))) (q (q (q (w 0xec201ac2a30246 0xd3c0df8107024a 0xd2c01f8355006a 0xc8c1a140218042) (w 0xfe1018180806b 0xdcc1eb82bd0281 0x14610a83ae808b 0x57a038c1d1028d)) (q (w 0x73c044409f827e 0x94c15f831d016a 0x6ac0fb4045808a 0xb5c0548262816b) (w 0x306142813d017b 0xf32029c05500a5 0xce401040438086 0x81402283c280ab))) (q (q (w 0x99c123404585e6 0x4d61c881c881af 0x4741c381170291 0x4760878062822f) (w 0x4f61388173074d 0x4fe1bd81a303b1 0x9e180802707a1 0x1a036c06d02d1)) (q (w 0x1e06580330076 0x242019c0330511 0x63c1d3403b825a 0xebc13282c10586) (w 0xc1c1b5409185de 0x35a096c123036a 0x6c11f40d782e6 0xbbc15a401b844e)))))) (q (q (q (q (q (w 0x51e12a827c828b 0x9da0a4c1b30589 0x35a05cc0b903a2 0x9c0bb40d78552) (w 0xbd405c40278602 0x88c15283348173 0x2f416d415f84d6 0x83c0d4822c817b)) (q (w 0x36402580ee82cf 0xbac181404b855a 0x26c057839481b3 0x26e17582bb05ca) (w 0x1ea057c2570481 0x8fa03dc2ab02ea 0x79c1c940ef8282 0xe2416c80a3033a))) (q (q (w 0xd1c0c38297029e 0x28e08483770562 0xb3405081830715 0x23c07e815502a2) (w 0xeec0c38326811f 0xac414b83770592 0x67415882cb03ce 0x3aa050c10b0176)) (q (w 0x282052c0e9014a 0xbc404f40a1821a 0x3ae14f82b8813f 0x1c201dc29f0075) (w 0xa341a2407185ea 0x45e17c811681fb 0x30200dc2530035 0xa740cf40c18502)))) (q (q (q (w 0x104078828a829f 0xac408581e5024a 0xf3a020c1b50532 0x7a41588041030a) (w 0x6d414c81d90426 0xbbc160805081e3 0x9d4055824880a3 0x87404840ab8546)) (q (w 0x5461e7828a8123 0x5561ea806707b1 0xaac0b682610081 0x72a020c32d0652) (w 0x8440bf81210772 0x6d409f818502a6 0xd5c14c80cf050e 0x33e03b801d0246))) (q (q (w 0x5b413080f106ad 0x48c19683290556 0x4fc108830481e3 0x614145823d02de) (w 0x33c07883650562 0x6d4091829906b2 0x5940e540cf80ee 0x32c18c8291000a)) (q (w 0x160da829902de 0xadc0bf81630719 0x5bc002832b070a 0x33c00e81b50532) (w 0x16048812d0122 0x4c409080370395 0x8f4020835b01a2 0x844182815102fe))))) (q (q (q (q (w 0xac40c2813f02de 0x554002836306c2 0x48c0e2829900ee 0x740048091036a) (w 0xbec04b833a800b 0xdc01883090596 0x482004c2b103fa 0x7bc0f28151005a)) (q (w 0xa640e581c902f2 0xd3200ec185036a 0x5c400281d30276 0xac400e4005836a) (w 0x7614c81b502a6 0x72016c09106b1 0x1415881850012 0x160918357005a))) (q (q (w 0x4441e38095072d 0x760d581f08013 0x8b405481970069 0x9ca018c0bb04e6) (w 0x9ca01ac1990336 0x48201bc197032a 0x7340e481b70372 0x1de0fa83688083)) (q (w 0xa5204bc1a90461 0x8ca05dc08904ea 0x23e0fc810d011e 0x9a067c24f0779) (w 0x16c0474027813e 0x27e0d88146811f 0x38a014c2690051 0x25608883c7012a)))) (q (q (q (w 0xddc08a81030061 0x5cc125403183f2 0x7c00340d184ce 0x1e06580e901ce) (w 0xd2a074c163076d 0x2b417140f18702 0x3541a540ad84da 0x396072834a81ab)) (q (w 0xd2a07ac0f50695 0x19c1a540d381a6 0x40e08d834a80cf 0xf4a01ec03d0695) (w 0x36c010411581b6 0x1b6036834a8043 0xd2a06dc1170695 0x1ac1a5411785a2))) (q (q (w 0x9f40c4824480d7 0x7fc1bb411b84aa 0xa3c0d281da8243 0xb0410f82e0825b) (w 0x48c1ab4131854a 0x27e062809e8247 0xa6c05380a90735 0x17e02f80da814f)) (q (w 0xc2054c2b1019d 0x29c16c4031841a 0x23c0ca822e814f 0x7e416582b30466) (w 0x2360468396811f 0x7e1cd801f06e1 0xec2019c0330081 0x27c00d40cf8796)))))))) (q (q (q (q (q (q (w 0xd4200dc04505ee 0xa7c0534045822a 0x2841a7409f825e 0xd62050c139024a) (w 0x28a050c0a10296 0x78c15340a78252 0x1de0fc807681b7 0x2de05b805d02b9)) (q (w 0x64a06ac0d501c9 0x7c02041158576 0xac40954007800e 0x1060338242803f) (w 0x2a094c0c50105 0x5e00b807f0096 0x18a025c0f30251 0x33406e80df0022))) (q (q (w 0x4618782ff0202 0xdf203fc0750105 0x882009c0150026 0x62c05640158202) (w 0x96408a82cf0206 0x4dc0c840838576 0xe8a056c0b904a6 0x97405540b980e6)) (q (w 0x2ba055c265028a 0xecc1a6406580ca 0x6040d6826e815f 0x33617780670236) (w 0xd5a06ec01b06ad 0x93c12041038226 0x46e0028352822b 0x4a61a781c706a9)))) (q (q (q (w 0x50c05d829301b5 0x1d41928079063a 0x2be057834e80f3 0x46c05780790205) (w 0x4f418640798252 0xbbc10c83af0156 0xcdc03c40ab80a2 0xd4a03cc11306ae)) (q (w 0x44c03c80af8246 0x4c409e818080f3 0xdba05dc26505e2 0x904121824f02c2) (w 0x4c40c040db80ce 0x20e0af82eb0106 0x6404480d301c9 0x6603580670172))) (q (q (w 0xa8c132808306ad 0x36e0f980da8107 0x2bc1aa80790106 0x20e1aa807901b6) (w 0xbc413283a90175 0x1f400c40af818a 0x14415183d1019a 0x661a8808300f2)) (q (w 0x26a028c0d30381 0xa9406c815f007e 0x16c086808e807f 0xd5c03ec34f00f3) (w 0xd5400c803f015e 0xd6401fc2250156 0x38408e81348107 0x8ac01980010072))))) (q (q (q (q (w 0xc1416f8313017e 0x20c105820f003a 0x60200ec35105fa 0x2c41a74033835e) (w 0x16c1bc834d0206 0x14c02bc01d00ae 0x43c074401d803a 0x9ec00381cd036e)) (q (w 0xa6c0b38039073e 0x15c0e98083003a 0x5ac005400786a2 0xe60fe8350803b) (w 0x14e0808111058d 0x2da02bc0750165 0xb9c08c811f0266 0x402380a48107))) (q (q (w 0xf1406e40038006 0x80c01980c2808f 0x17406380990266 0x1cc014403385ea) (w 0xcc04181d102ae 0xa606282f50292 0x12c040807b002d 0x5e03a80c501e6)) (q (w 0xc6c0de817d0181 0x12e01b80bc8067 0x7b416e80970609 0xa402c405d816a) (w 0xd5c1a7832100ba 0x1bc06881808053 0x1c407382090406 0xa202cc09d025e)))) (q (q (q (w 0x32c1ab805901fe 0xd6414b834d065e 0xf141a78017007e 0xd4c1a78017069a) (w 0xa402383548053 0xd4c1a78017069a 0xd5400d81028053 0xd3c0148351000e)) (q (w 0xc031400786a6 0x14c1858311062e 0xcbc1ab82b1013e 0xa5c1be8061044e) (w 0x32c1a9803f06b2 0x24c1be4003869a 0x89c1ab401b865e 0x6c003402980c2))) (q (q (w 0xd4c1a78017069a 0x6e02d805c800f 0x28406f80c90681 0x70c14a40478212) (w 0x1a407e80890016 0x11c1ab8227063a 0x2e4001807500f6 0xe1a982a9000e)) (q (w 0x41407180950051 0xfc1ac80070006 0x80c038400386a6 0x35c12980b901de) (w 0x1e17a80ad0552 0xc7c145802b0065 0x22407b82c7010e 0x11414b81c500ca)))))) (q (q (q (q (q (w 0xc04f8011067e 0x2e400b834d0196 0x1c1ab82b10552 0xd3c1a9803f06b2) (w 0x2400383568053 0x5c1a6803f06b2 0x1e1a9834f0052 0xd54083801b019d)) (q (w 0xd4c01f835902b2 0x1140038003005e 0x61c12840038006 0xd1c00f8377024e) (w 0xd5c15881090146 0xfc1ac82970006 0xed2001c00706a6 0x15a00bc105011a))) (q (q (w 0x22c00b834d009e 0xd4c01f83590006 0x940f04003800e 0x4e403f80ed065a) (w 0x3141a6837900ea 0x12c0bd4007869e 0xa2c05281d703aa 0xc7c0008013001e)) (q (w 0xdf400a82c701f2 0xc5419f80cb0532 0x6158809f0022 0xdc009800d02f5) (w 0x2f41638043006a 0x27c14c80eb025a 0x3ec090400d8562 0x49417c80c502b6)))) (q (q (q (w 0x77c01d810b03f6 0x84c106826306aa 0x4419f8001001a 0x841ab82b1013e) (w 0xc0e98007069e 0x74c013834e8003 0x24000400d8006 0x74c003800d06b2)) (q (w 0x6001802106ae 0x15c02680490039 0x141a882510116 0x61c03a814f06aa) (w 0xf1c00f834d024e 0x42405380a306ee 0xa64000802106ae 0x2441aa40058006))) (q (q (w 0x534010835700fa 0x141ac80030002 0x50404480510003 0x1ac06b80b90082) (w 0x2a001c0010552 0xc1a9400581aa 0x1e1ab80550007 0x1c03380a90481)) (q (w 0x17a004c34f0002 0x3d401883550002 0x400380030012 0x8c01e80048007) (w 0x3140368081010a 0x1a002c00100ce 0x12003c35500f2 0x4003834f01e2))))) (q (q (w 0xc22001c003005a 0x89c1ab8077022a 0x19c001801906b2 0x408b40058002) (w 0x1600283548003 0x1e1ab82530001 0xe4184824f0001 0xc003809106b2)) (w 0xa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2573559 : (runProg 5 (evenMask 217) (s2573559,get4 s2573559 0) p2573559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h52 h58 h60 h64 h76 h79 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u114 := (R (R (R Z3932 u12 12) u50 50) u76 76)
  have u115 := (R (R (R Z3933 u12 12) u51 51) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u120 := (R (R (R Z3936 u12 12) u56 56) u76 76)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u211 := (R u212 Z3335 212)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2573559 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2358,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1037 84) u116 116),(R u57 Z2921 57),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1507,Z3321,Z1507,Z1507⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨(R u1 Z104 1),(R u79 Z2424 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1131 21),(R u57 Z3015 57),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1544,Z3524,Z1544,Z1544⟩,(R u101 Z1986 101)⟩,⟨⟨Z512,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z512,Z512⟩,⟨(R u120 Z1223 120),(R u121 Z3143 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u79 Z1591 79),Z3823,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u121 Z2102 121)⟩,⟨⟨Z883,Z2806,Z883,Z883⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3258,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1712,Z4048,Z1712,Z1712⟩,(R (R Z2195 u44 44) u171 171)⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2928 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1513,Z3328,Z1513,Z1513⟩,(R u101 Z1932 101)⟩,⟨⟨(R u79 Z334 79),Z2435,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u21 Z1144 21),(R u121 (R u115 Z3039 115) 121),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1560,Z3665,Z1560,Z1560⟩,(R u36 Z2016 36)⟩,⟨⟨(R u79 Z550 79),(R (R u115 (R Z2642 u113 113) 115) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1235,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1235,Z1235⟩,⟨Z1597,(R (R Z3895 u12 12) u76 76),Z1597,Z1597⟩,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u114 (R u84 Z925 84) 114),(R u120 (R u115 Z2839 115) 120),(R u114 (R u84 Z925 84) 114),(R u114 (R u84 Z925 84) 114)⟩,⟨(R (R Z1364 u28 28) u155 155),Z3262,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u114 Z1758 114),Z4122,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u37 Z2287 37)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2394,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1080 21),(R u121 Z2940 121),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1518,Z3491,Z1518,Z1518⟩,(R u101 Z1937 101)⟩,⟨⟨(R u14 Z466 14),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1180,(R u57 Z3106 57),Z1180,Z1180⟩,⟨Z1580,Z3703,Z1580,Z1580⟩,(R u120 Z2051 120)⟩,⟨⟨(R u14 Z683 14),(R (R (R Z2776 u50 50) u53 53) u56 56),(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u57 Z1251 57),(R Z3206 u122 122),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z3929 u12 12) u76 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,(R Z2166 u122 122)⟩,⟨⟨(R (R (R Z959 u17 17) u20 20) u51 51),(R u115 Z2849 115),(R (R (R Z959 u17 17) u20 20) u51 51),(R (R (R Z959 u17 17) u20 20) u51 51)⟩,⟨Z1393,(R u120 Z3299 120),Z1393,Z1393⟩,(R u36 Z1774 36),Z2340⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2414,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1106 85),(R u60 (R u57 Z3002 57) 60),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1530,Z3506,Z1530,Z1530⟩,(R u37 Z1969 37)⟩,⟨⟨(R u14 Z478 14),Z2485,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u120 Z1217 120),(R u57 Z3118 57),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u79 Z1585 79),Z3774,(R u79 Z1585 79),(R u79 Z1585 79)⟩,(R u57 Z2074 57)⟩,⟨⟨(R u14 Z792 14),(R u120 Z2793 120),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u121 Z1277 121),(R (R Z3233 u64 64) u191 191),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1655,(R (R Z3939 u12 12) u76 76),Z1655,Z1655⟩,(R (R Z2191 u44 44) u171 171)⟩,⟨⟨(R u115 Z980 115),(R u120 Z2909 120),(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u85 Z1475 85),(R u120 Z3310 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u52 (R u36 Z1821 36) 52),(R u14 Z2345 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2361,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1040 84) u116 116),(R u57 Z2922 57),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u14 Z1510 14),Z3322,(R u14 Z1510 14),(R u14 Z1510 14)⟩,(R u37 Z1908 37)⟩,⟨⟨(R u65 Z117 65),Z2425,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1133 21),(R u121 (R u115 Z3036 115) 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R Z1547 u78 78),Z3525,(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u101 Z1996 101)⟩,⟨⟨Z528,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z528,Z528⟩,⟨(R u120 Z1224 120),(R u121 Z3144 121),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1592,Z3825,Z1592,Z1592⟩,(R u121 Z2106 121)⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u50 50),(R (R (R Z2829 u51 51) u53 53) u56 56),(R (R (R Z906 u17 17) u20 20) u50 50),(R (R (R Z906 u17 17) u20 20) u50 50)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3259,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u36 Z1723 36),Z4049,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2211⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2385,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1076,(R (R (R u57 Z2929 57) u58 58) u185 185),Z1076,Z1076⟩,⟨Z1515,Z3425,Z1515,Z1515⟩,(R u101 Z1933 101)⟩,⟨⟨(R u1 Z415 1),Z2437,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1156 85),(R u121 (R u115 Z3040 115) 121),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1562,Z3668,Z1562,Z1562⟩,(R u36 Z2022 36)⟩,⟨⟨Z554,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z554,Z554⟩,⟨(R u57 Z1239 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u79 Z1598 79),(R (R Z3923 u12 12) u76 76),(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u114 Z927 114),(R u120 Z2840 120),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R Z1365 u28 28) u155 155),(R u120 Z3292 120),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z1760 u97 97) u100 100),Z4167,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,Z2329⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1081 21),(R u121 Z2944 121),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u14 Z1519 14),Z3495,(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R u101 Z1939 101)⟩,⟨⟨Z469,(R (R (R Z2461 u44 44) u64 64) u176 176),Z469,Z469⟩,⟨(R u84 Z1213 84),(R u57 Z3111 57),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u79 Z1582 79),Z3756,(R u79 Z1582 79),(R u79 Z1582 79)⟩,(R u120 Z2053 120)⟩,⟨⟨(R u14 Z684 14),(R u120 (R u114 Z2790 114) 120),(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u121 Z1268 121),(R Z3207 u122 122),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z3930 u12 12) u76 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,Z2170⟩,⟨⟨(R u115 (R u84 Z969 84) 115),(R u115 Z2850 115),(R u115 (R u84 Z969 84) 115),(R u115 (R u84 Z969 84) 115)⟩,⟨(R u84 Z1425 84),(R u120 Z3304 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u115 Z1808 115),Z2341⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u79 Z2417 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1111 85),(R u60 (R u57 Z3003 57) 60),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1533,Z3519,Z1533,Z1533⟩,(R u37 Z1970 37)⟩,⟨⟨Z479,Z2487,Z479,Z479⟩,⟨(R u84 Z1219 84),(R u121 Z3132 121),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u79 Z1587 79),Z3810,(R u79 Z1587 79),(R u79 Z1587 79)⟩,(R u57 Z2080 57)⟩,⟨⟨(R u14 Z793 14),(R u120 Z2794 120),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1288,(R (R Z3234 u64 64) u191 191),Z1288,Z1288⟩,⟨Z1656,Z4034,Z1656,Z1656⟩,(R (R Z2192 u44 44) u171 171)⟩,⟨⟨(R u115 Z982 115),(R u120 (R Z2910 u116 116) 120),(R u115 Z982 115),(R u115 Z982 115)⟩,⟨Z1500,Z3317,Z1500,Z1500⟩,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2367,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u84 Z1041 84) u116 116),(R u57 Z2924 57),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1511,Z3323,Z1511,Z1511⟩,(R u37 Z1911 37)⟩,⟨⟨(R u65 Z118 65),(R u79 Z2427 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1140 21),(R u121 Z3037 121),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1553,Z3613,Z1553,Z1553⟩,(R u101 Z1998 101)⟩,⟨⟨Z532,(R (R (R u114 Z2593 114) u116 116) u122 122),Z532,Z532⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u121 Z3150 121),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u79 Z1595 79),Z3854,(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2117⟩,⟨⟨(R u114 (R u84 Z922 84) 114),(R u120 (R u115 Z2837 115) 120),(R u114 (R u84 Z922 84) 114),(R u114 (R u84 Z922 84) 114)⟩,⟨(R Z1338 u122 122),Z3260,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u36 Z1727 36),Z4063,(R u36 Z1727 36),(R u36 Z1727 36)⟩,Z2250⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2388,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1077 21),(R u121 Z2935 121),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u14 Z1516 14),Z3427,(R u14 Z1516 14),(R u14 Z1516 14)⟩,(R u101 Z1934 101)⟩,⟨⟨(R u1 Z420 1),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u85 Z1157 85),(R u121 Z3041 121),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1566,Z3670,Z1566,Z1566⟩,(R u120 Z2045 120)⟩,⟨⟨(R u79 Z555 79),(R (R u115 (R Z2644 u113 113) 115) u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u57 Z1242 57),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1606,(R (R Z3924 u12 12) u76 76),Z1606,Z1606⟩,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u114 Z929 114),(R u120 Z2841 120),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1389,Z3294,Z1389,Z1389⟩,Z1765,(R u14 Z2333 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2411,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1083 21),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u14 Z1520 14),Z3500,(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R u37 Z1960 37)⟩,⟨⟨(R u14 Z476 14),Z2466,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u57 Z3112 57),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1583,Z3769,Z1583,Z1583⟩,(R u57 Z2067 57)⟩,⟨⟨(R u14 Z687 14),(R u120 (R u114 Z2791 114) 120),(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u121 Z1271 121),(R Z3210 u122 122),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z3931 u12 12) u76 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,Z2183⟩,⟨⟨(R u115 (R u84 Z971 84) 115),(R u120 (R Z2906 u116 116) 120),(R u115 (R u84 Z971 84) 115),(R u115 (R u84 Z971 84) 115)⟩,⟨(R u84 Z1431 84),(R u120 Z3305 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u115 Z1811 115),(R u14 Z2342 14)⟩⟩,⟨⟨⟨Z88,(R u79 Z2418 79),Z88,Z88⟩,⟨Z1129,(R u57 Z3011 57),Z1129,Z1129⟩,⟨Z1537,Z3521,Z1537,Z1537⟩,(R u37 Z1972 37)⟩,⟨⟨Z495,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z495,Z495⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u121 Z3137 121),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1588,Z3817,Z1588,Z1588⟩,(R Z2086 u33 33)⟩,⟨⟨(R u79 Z811 79),(R u120 Z2795 120),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z3235 u64 64) u191 191),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1657,Z4035,Z1657,Z1657⟩,(R (R Z2193 u44 44) u171 171)⟩,⟨⟨(R u84 Z1020 84),(R u120 (R Z2911 u116 116) 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1504,Z3318,Z1504,Z1504⟩,(R u37 Z1879 37),(R u14 Z2348 14)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2369,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2925 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u14 Z1512 14),Z3327,(R u14 Z1512 14),(R u14 Z1512 14)⟩,(R u37 Z1913 37)⟩,⟨⟨(R u65 Z130 65),(R u79 Z2428 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1142 21),(R u121 Z3038 121),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1557,Z3663,Z1557,Z1557⟩,Z2011⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R u115 (R Z2641 u113 113) 115) u116 116),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u120 Z1228 120),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u79 Z1596 79),Z3868,(R u79 Z1596 79),(R u79 Z1596 79)⟩,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u114 (R u84 Z924 84) 114),(R u120 (R u115 Z2838 115) 120),(R u114 (R u84 Z924 84) 114),(R u114 (R u84 Z924 84) 114)⟩,⟨(R (R Z1363 u28 28) u155 155),Z3261,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u114 Z1755 114),Z4070,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u37 Z2278 37)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1078 21),(R u121 Z2938 121),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u14 Z1517 14),Z3489,(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u101 Z1936 101)⟩,⟨⟨Z459,(R (R (R Z2458 u44 44) u64 64) u176 176),Z459,Z459⟩,⟨(R u85 Z1170 85),Z3105,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1571,Z3701,Z1571,Z1571⟩,(R u120 Z2047 120)⟩,⟨⟨(R u79 Z557 79),Z2753,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u57 Z1245 57),(R Z3205 u122 122),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z3925 u12 12) u76 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,(R Z2164 u122 122)⟩,⟨⟨Z936,(R u120 Z2842 120),Z936,Z936⟩,⟨Z1391,(R u120 Z3298 120),Z1391,Z1391⟩,(R u36 Z1770 36),Z2335⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u79 Z2412 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1085 21),(R u60 (R u57 Z3000 57) 60),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1527,Z3501,Z1527,Z1527⟩,(R u37 Z1961 37)⟩,⟨⟨(R u14 Z477 14),Z2484,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1216,(R u57 Z3117 57),Z1216,Z1216⟩,⟨Z1584,Z3773,Z1584,Z1584⟩,(R u57 Z2070 57)⟩,⟨⟨Z777,(R u120 (R u114 Z2792 114) 120),Z777,Z777⟩,⟨(R u121 Z1274 121),(R (R Z3232 u64 64) u191 191),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1633,(R (R Z3938 u12 12) u76 76),Z1633,Z1633⟩,Z2185⟩,⟨⟨(R u115 (R u84 Z972 84) 115),(R u120 (R Z2907 u116 116) 120),(R u115 (R u84 Z972 84) 115),(R u115 (R u84 Z972 84) 115)⟩,⟨Z1447,Z3306,Z1447,Z1447⟩,(R (R Z1813 u97 97) u100 100),(R u14 Z2344 14)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2420,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1130 21),(R u57 Z3012 57),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1541,Z3522,Z1541,Z1541⟩,(R u101 Z1985 101)⟩,⟨⟨Z505,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z505,Z505⟩,⟨Z1222,(R u121 Z3138 121),Z1222,Z1222⟩,⟨(R u79 Z1589 79),Z3820,(R u79 Z1589 79),(R u79 Z1589 79)⟩,(R u121 Z2093 121)⟩,⟨⟨(R u79 Z813 79),(R u114 Z2797 114),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z3236 u64 64) u191 191),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1658,Z4041,Z1658,Z1658⟩,(R (R Z2194 u44 44) u171 171)⟩,⟨⟨(R u84 Z1029 84),(R u57 Z2919 57),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u14 Z1506 14),Z3319,(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u14 Z2349 14)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2573559 ok2573559)
