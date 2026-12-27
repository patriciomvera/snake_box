import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s2753783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159664394326) (lf 57349) (lf 57349)) (lf 15906250925) (lf 522468140014665748) (lf 2023603)) (node (lf 9731956871) (lf 16577257623) (lf 105181121531399715726983244) (lf 139104127525053)) (node (lf 2147663892) (lf 55531042086981) (lf 6913040483) (lf 3309875)) (node (lf 8412526040113757855906) (lf 6241787981) (lf 8389501029) (lf 14362001443))) (node (node (node (lf 1409359877) (lf 138553766936676) (lf 1409359877) (lf 1409359877)) (lf 11745419407) (lf 531476438915366982) (lf 7852564565)) (node (lf 1812127763) (lf 8254906427) (lf 69825498701915) (lf 1153061709118619886)) (node (lf 414364152811913228) (lf 56630687948871) (lf 9003074085041039229124) (lf 3162443)) (node (lf 15503515783) (lf 6376005711) (lf 7449927759) (lf 11274838056))) (node (node (lf 2617319431) (lf 11879653521) (lf 1794139) (lf 17114783975)) (node (lf 3556941843) (lf 12685058221) (lf 15101321423) (lf 3293443)) (node (lf 15100813457) (lf 14564335815) (lf 131407143297191) (lf 3178861)) (node (lf 128104984289447) (lf 8781650092566125265038) (lf 7449976937) (lf 125356405981236))) (node (node (lf 1140924421) (lf 522450545680990244) (lf 53332555817045) (lf 17114816699)) (node (lf 5838659603) (lf 103366442483872) (lf 436900847076114464) (lf 3326245)) (node (lf 55528894308389) (lf 745551) (lf 860201) (lf 123154966773776)) (node (lf 1925293) (lf 5839167571) (lf 974899) (lf 876611)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992653) (lf 121510330671253) (lf 1859795)) (node (lf 1187857) (lf 1107986675349635222) (lf 123709890928845) (lf 9445872513899808129212)) (node (lf 1269787) (lf 11953940561512599404548) (lf 1876069) (lf 3326271)) (node (lf 1368103) (lf 5167947789) (lf 8389500973) (lf 15301640227))) (node (node (node (lf 4630683653) (lf 138553901154406) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 531476438915268630) (lf 16980549845)) (node (lf 10403094675) (lf 1126003273486450842) (lf 69825364451415) (lf 1148555360443678942)) (node (lf 10403111055) (lf 14430101703) (lf 9003074083391570215076) (lf 3293515)) (node (lf 22542605918217) (lf 5302181903) (lf 7449731119) (lf 123156577386536))) (node (node (lf 4765048839) (lf 3557187603) (lf 8255168603) (lf 2023655)) (node (lf 696341) (lf 1135011022429913260) (lf 17114587355) (lf 3178761)) (node (lf 303139) (lf 15637995657) (lf 9076870068535266164902) (lf 3342703)) (node (lf 8560118005452542083208) (lf 6510223437) (lf 7315529777) (lf 138550545711156))) (node (node (lf 9731907719) (lf 103916265447589) (lf 6241869909) (lf 68727732019261)) (node (lf 14429642899) (lf 140749837828256) (lf 141302345490653) (lf 3309863)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 15638241449) (lf 15771762704)) (node (lf 1532067) (lf 5839151123) (lf 811091) (lf 16912449603)))) (node (node (node (node (lf 1597573) (lf 126458870415456) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 9003002018649834406036) (lf 2007157)) (node (lf 6493974569610265067656) (lf 12416622761) (lf 9298167940976811344076) (lf 69827243532351)) (node (lf 4093911067) (lf 15369674949) (lf 59930162274341) (lf 3227973)) (node (lf 10847144907794593103878) (lf 15906513101) (lf 110016824868412175078228012) (lf 1925155))) (node (node (node (lf 11074084997) (lf 17046683755) (lf 11074084997) (lf 11074084997)) (lf 3288702993) (lf 9076770979996205891734) (lf 16443416757)) (node (lf 12013723795) (lf 8389107771) (lf 12913288357382577635406) (lf 17249050849)) (node (lf 122056529363086) (lf 14430036103) (lf 61029808365639) (lf 3244369)) (node (lf 468400752277372964) (lf 14027448519) (lf 140203773452495) (lf 15771959336))) (node (node (lf 11208351879) (lf 12148170899) (lf 14832853203) (lf 8389615707)) (node (lf 3556941829) (lf 12685090993) (lf 17114587343) (lf 3277079)) (node (lf 1351843) (lf 1044953874766020804) (lf 7047274597) (lf 9663963152)) (node (lf 876589) (lf 12396644407632502292496) (lf 59380607877168) (lf 14362001475))) (node (node (lf 11342585993) (lf 9002857885867424759972) (lf 6510321749) (lf 563017031416119356)) (node (lf 1761431) (lf 581699) (lf 123709890961569) (lf 3244331)) (node (lf 125905692598437) (lf 1695939) (lf 909419) (lf 11275624488)) (node (lf 3288703013) (lf 14698602707) (lf 2023669) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 139653010145376) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 1761367) (lf 958517)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 1135028616763703500) (lf 572024230804963390)) (node (lf 6241624097) (lf 125907840311429) (lf 4280131071041755185188) (lf 3211591)) (node (lf 15503532199) (lf 15906480269) (lf 1067481769849749676) (lf 16912769148))) (node (node (lf 11074183301) (lf 97318524493969) (lf 14564384981) (lf 974935)) (node (lf 1220629) (lf 8389107757) (lf 123710025162959) (lf 3195139)) (node (lf 794657) (lf 127008023044231) (lf 4353900032388126785574) (lf 3318163)) (node (lf 97318121824421) (lf 16040714439) (lf 1144045712696983758) (lf 13087703092))) (node (node (lf 7305658333200028598407) (lf 1482805) (lf 14967070875) (lf 17114833147)) (node (lf 117110136283269) (lf 17248526497) (lf 53332690051105) (lf 3195173)) (node (lf 1351717) (lf 1044953874766020744) (lf 7047274537) (lf 9664225296)) (node (lf 10994736881380318609442) (lf 15101206733) (lf 958547) (lf 15301640259))) (node (node (lf 9887797121270329483268) (lf 9002857885867424645268) (lf 68725718556749) (lf 139105067180253)) (node (lf 2214780937) (lf 1630403) (lf 9445746397716005126304) (lf 3178801)) (node (lf 125906229502117) (lf 1925339) (lf 1958123) (lf 1335363)) (node (lf 7315234853) (lf 51132995510293) (lf 2007219) (lf 14227955796))))) (node (node (node (node (node (lf 155653) (lf 125358687682646) (lf 155653) (lf 155653)) (lf 12684992677) (lf 121510599237843) (lf 2056419)) (node (lf 11745239183) (lf 101167016493206) (lf 123709890978005) (lf 9445872513900345131228)) (node (lf 1476558856) (lf 46734412128261) (lf 106993846205060452603936802) (lf 3211583)) (node (lf 8412490009117514285188) (lf 7315529805) (lf 7315693645) (lf 14362632278))) (node (node (node (lf 2483101701) (lf 139653278580836) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 423386199232135190) (lf 7852564533)) (node (lf 3422740499) (lf 16845873339) (lf 53332690001999) (lf 1153061709118619870)) (node (lf 414364153214566412) (lf 56630687883271) (lf 9003074085041039229092) (lf 3195211)) (node (lf 8486285992611741450374) (lf 7449747535) (lf 7449927727) (lf 13087604776))) (node (node (lf 4764803079) (lf 797232803100295312) (lf 6376104027) (lf 17114783959)) (node (lf 46732801122323) (lf 16980091061) (lf 17114603743) (lf 3318163)) (node (lf 1843361) (lf 15638077639) (lf 9076870068535266394310) (lf 3309933)) (node (lf 6789194545579406164104) (lf 1712209) (lf 7449976913) (lf 126455917625396))) (node (node (lf 2751537157) (lf 522450545680990228) (lf 68725987057755) (lf 9372081034554964132026)) (node (lf 5838659591) (lf 140750106329264) (lf 53332622934048) (lf 3211559)) (node (lf 55528088969221) (lf 876623) (lf 15638257893) (lf 125353990062096)) (node (lf 1433763) (lf 6107603027) (lf 1007715) (lf 1925187)))) (node (node (node (node (lf 1106053) (lf 138552827412566) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 134704470204565) (lf 1859763)) (node (lf 26939175837705) (lf 135252279607446) (lf 139103322218709) (lf 9335178535360133824700)) (node (lf 12550627475) (lf 14295867589) (lf 59930162520133) (lf 3350935)) (node (lf 56628003282983) (lf 7315628109) (lf 7315497005) (lf 15302156388))) (node (node (node (lf 4630814725) (lf 139653412798566) (lf 4630814725) (lf 4630814725)) (lf 3288719401) (lf 9076798002144061571270) (lf 16980549813)) (node (lf 12013707411) (lf 1548349) (lf 69825364418639) (lf 141304359002337)) (node (lf 14966546575) (lf 15503843527) (lf 9003074085041038983332) (lf 3342667)) (node (lf 26940786663433) (lf 7449862223) (lf 69826438291535) (lf 125355600674856))) (node (node (lf 10134560903) (lf 11289668610479358230546) (lf 6376087579) (lf 2023639)) (node (lf 3556941829) (lf 174826577149998) (lf 140202699579599) (lf 3211529)) (node (lf 319523) (lf 15638143173) (lf 9076870067985174806694) (lf 3252619)) (node (lf 8560118009301034123400) (lf 53331750395921) (lf 60480388137040) (lf 139650057355316))) (node (node (lf 11342520455) (lf 101716973625493) (lf 8389369947) (lf 68727731888189)) (node (lf 14429642899) (lf 1153024871049330848) (lf 123710025212065) (lf 3326247)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 128108541542568) (lf 138548129792016)) (node (lf 1925307) (lf 14430150867) (lf 811059) (lf 16913031292)))) (node (node (node (node (lf 1204359) (lf 15033262176) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 9002984002601856041108) (lf 1024117)) (node (lf 7674566190327676371080) (lf 1515689) (lf 1008927827197329612) (lf 69826438225983)) (node (lf 4093861909) (lf 14295801989) (lf 4280131071041755430980) (lf 3293509)) (node (lf 11745435815) (lf 14832738501) (lf 139104127590605) (lf 1335403))) (node (node (node (lf 13221568645) (lf 17047576702) (lf 13221568645) (lf 13221568645)) (lf 3288670225) (lf 9076798002144061472918) (lf 2023543)) (node (lf 14161207443) (lf 4094074925) (lf 123710025195735) (lf 141304291885280)) (node (lf 122056529330318) (lf 15503777927) (lf 56631493189671) (lf 3342673)) (node (lf 468396903785332744) (lf 14966989007) (lf 140203773452463) (lf 138549740404776))) (node (node (lf 11208417415) (lf 1532083) (lf 16846135515) (lf 8389615675)) (node (lf 5704687637) (lf 12685090977) (lf 9371954918371161194702) (lf 3293463)) (node (lf 1368227) (lf 972891882010476680) (lf 57731273498665) (lf 10939924496)) (node (lf 483375) (lf 15101206735) (lf 974965) (lf 14362894422))) (node (node (lf 1155085) (lf 9002857885867424759956) (lf 68725987057741) (lf 563017031415988284)) (node (lf 14429642887) (lf 680003) (lf 9445746397716005191888) (lf 3260715)) (node (lf 99517145063557) (lf 1794255) (lf 876643) (lf 12080021539)) (node (lf 4094042157) (lf 14430134419) (lf 2056437) (lf 123159530176596)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 52232641470535) (lf 8389566565)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 1135030266232471756) (lf 572024230268092478)) (node (lf 6241624085) (lf 125908377182341) (lf 128108474425509) (lf 3227975)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 1135037413930401964) (lf 17046683683))) (node (node (lf 13221666949) (lf 11879702673) (lf 15101272279) (lf 8523800679)) (node (lf 172051) (lf 12685107381) (lf 140202833862871) (lf 3227907)) (node (lf 6509830161) (lf 14564253893) (lf 4353927054535982366758) (lf 3342687)) (node (lf 101716168335525) (lf 16040845519) (lf 1144045712696983726) (lf 116560312827956))) (node (node (lf 1122313) (lf 33538661834789) (lf 14698569883) (lf 16980599003)) (node (lf 98966046916740) (lf 12416589985) (lf 53332689952801) (lf 3227941)) (node (lf 29140078370853) (lf 1044953874766004360) (lf 860261) (lf 13087408144)) (node (lf 1433773) (lf 14027432081) (lf 958515) (lf 15302418532))) (node (node (lf 95117487743109) (lf 12416606359) (lf 6241820749) (lf 141304224653533)) (node (lf 2214764553) (lf 1728707) (lf 9445746397715736690848) (lf 3211569)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 1925347) (lf 1597603)) (node (lf 7315365933) (lf 522468140014780484) (lf 2056439) (lf 15772319828))))) (node (node (node (node (node (lf 548869) (lf 126458199326806) (lf 548869) (lf 548869)) (lf 11611185293) (lf 134705007239381) (lf 2056403)) (node (lf 13892722831) (lf 135252279705766) (lf 139103322218715) (lf 9445872513900345131196)) (node (lf 2147663880) (lf 55531042021381) (lf 15504023779) (lf 3277119)) (node (lf 8412526037914533249156) (lf 6241755205) (lf 7315693613) (lf 15033172003))) (node (node (node (lf 4630585349) (lf 15435915366) (lf 4630585349) (lf 4630585349)) (lf 16040452239) (lf 531476438915366934) (lf 7852433461)) (node (lf 5570224147) (lf 12550824091) (lf 69825498701911) (lf 1153061709118554334)) (node (lf 10805797015) (lf 12027664488512300269574) (lf 8707908163813707907236) (lf 3244363)) (node (lf 1384489) (lf 6375989319) (lf 8523735119) (lf 116559507521576))) (node (node (lf 2617434119) (lf 1466419) (lf 6241869907) (lf 2089207)) (node (lf 172037) (lf 16980091053) (lf 140202699612375) (lf 3326211)) (node (lf 15100813457) (lf 15638143175) (lf 9076870068535266394278) (lf 3342701)) (node (lf 8560118009301034123428) (lf 6510223439) (lf 7449976881) (lf 12080472116))) (node (node (lf 2751602697) (lf 522446697188851732) (lf 6510321755) (lf 2072701)) (node (lf 1252047976952643590) (lf 140750106329248) (lf 53332622835744) (lf 3227943)) (node (lf 55528894275589) (lf 876635) (lf 128108608659625) (lf 126453501706256)) (node (lf 1532079) (lf 5704933395) (lf 1007699) (lf 1597547)))) (node (node (node (node (lf 1204357) (lf 139652339056726) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 9003002018649834406084) (lf 1728691)) (node (lf 44531361882121) (lf 135251876954262) (lf 139103322218701) (lf 9445872510601273245884)) (node (lf 14698373275) (lf 15369609413) (lf 59930162520101) (lf 3178821)) (node (lf 56627600613383) (lf 14027432133) (lf 68726792429645) (lf 15435874339))) (node (node (node (lf 9463472261) (lf 16912449643) (lf 9463472261) (lf 9463472261)) (lf 3288719377) (lf 8191327264458147414166) (lf 16443547861)) (node (lf 14161191059) (lf 4094124085) (lf 12913153249393756520526) (lf 17249067261)) (node (lf 87971266216078) (lf 13893165191) (lf 1892455) (lf 3178833)) (node (lf 26940786647049) (lf 7449731087) (lf 69826438291503) (lf 126455112319016))) (node (node (lf 11208302727) (lf 1482931) (lf 4501428942933745877018) (lf 2056315)) (node (lf 5704425477) (lf 174830805049402) (lf 14967038159) (lf 3326217)) (node (lf 417827) (lf 15638143185) (lf 1908841) (lf 3187075)) (node (lf 8560118009301034107016) (lf 5436448785) (lf 60480388137008) (lf 14227767363))) (node (node (lf 9731907717) (lf 103915996881045) (lf 53332555767885) (lf 68726792364093)) (node (lf 1237127) (lf 1597507) (lf 123709890961617) (lf 3162411)) (node (lf 99517413531813) (lf 1794253) (lf 1925227) (lf 139647641436176)) (node (lf 1053944579064430754) (lf 14698586323) (lf 679987) (lf 17046683715)))) (node (node (node (node (lf 1335431) (lf 15772418144) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 9003002017000365523092) (lf 958565)) (node (lf 7674638247921714299016) (lf 12416622761) (lf 1135030266232520916) (lf 572024230805094494)) (node (lf 4093911061) (lf 15369543813) (lf 4280131071041755430948) (lf 3342661)) (node (lf 127005338443943) (lf 15906480325) (lf 139104127590573) (lf 1925283))) (node (node (node (lf 10000375941) (lf 139654889193596) (lf 10000375941) (lf 10000375941)) (lf 11215841098488869093392) (lf 9076798001593970114710) (lf 1040503)) (node (lf 14161240211) (lf 68723570810925) (lf 140202833862875) (lf 3162371)) (node (lf 1318945) (lf 127008023109831) (lf 4353927054535982596166) (lf 3342685)) (node (lf 468400752277372936) (lf 16040730831) (lf 131407143362735) (lf 139649252048936))) (node (node (lf 13355901063) (lf 1466515) (lf 14832853147) (lf 8523833435)) (node (lf 46732801122309) (lf 17248526521) (lf 1843297) (lf 3326231)) (node (lf 1466531) (lf 1044949476048404616) (lf 860263) (lf 92368640737296)) (node (lf 876591) (lf 14027448465) (lf 1007733) (lf 15033172035))) (node (node (lf 1140957189) (lf 9002839869819446395028) (lf 6510321741) (lf 563017030879117372)) (node (lf 2214780949) (lf 811075) (lf 8302034753247350751392) (lf 3309867)) (node (lf 125906229469349) (lf 1925327) (lf 1007723) (lf 12080930868)) (node (lf 7315267629) (lf 8043744303020015894674) (lf 2007267) (lf 125358553464916)))) (node (node (node (node (lf 873787397950718084) (lf 15301697636) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 47834326425623) (lf 8389566549)) (node (lf 1204243) (lf 8254890043) (lf 1826911) (lf 572022031244836926)) (node (lf 414348759649124364) (lf 8412670172895966150788) (lf 128108474179749) (lf 3293511)) (node (lf 11745419399) (lf 1695823) (lf 1957999) (lf 17046986878))) (node (node (lf 13221798021) (lf 11879686313) (lf 15101272277) (lf 8523800663)) (node (lf 3556941843) (lf 16980091067) (lf 15101321431) (lf 3252619)) (node (lf 6509830161) (lf 15637995717) (lf 4353927053985891008550) (lf 3309923)) (node (lf 92919941079177) (lf 14966972559) (lf 1076488969238724782) (lf 117659824472116))) (node (node (lf 1140924423) (lf 33538661720085) (lf 9224371956933029675162) (lf 16980598971)) (node (lf 116558232961156) (lf 17248493745) (lf 53332555735073) (lf 3260709)) (node (lf 55528357437477) (lf 647245) (lf 7047258153) (lf 116557896908816)) (node (lf 1417379) (lf 15101206673) (lf 1007735) (lf 15435874371))) (node (node (lf 94567664820356) (lf 12416508055) (lf 8389369941) (lf 141304224653501)) (node (lf 17593662603272) (lf 1859779) (lf 9445746396616225063072) (lf 3326257)) (node (lf 125906229436549) (lf 1679437) (lf 2056427) (lf 14227767331)) (node (lf 7315234829) (lf 522468140014780436) (lf 2023651) (lf 138552693194836))))) (node (node (node (node (node (lf 155655) (lf 14362173526) (lf 155655) (lf 155655)) (lf 15906218149) (lf 121510599237781) (lf 2056371)) (node (lf 113811198713999) (lf 135252279705750) (lf 139103053766869) (lf 9445872513900345000124)) (node (lf 2147647496) (lf 11953868503918561476612) (lf 8634112179769926238370) (lf 3309887)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 8389501005) (lf 15033720928))) (node (node (node (lf 2483200005) (lf 15772467302) (lf 2483200005) (lf 2483200005)) (lf 1071953480082833550) (lf 531472590289027094) (lf 16980549861)) (node (lf 10134659219) (lf 16845856923) (lf 69825498701903) (lf 1153061708850118878)) (node (lf 14966595735) (lf 12027736546106338197510) (lf 9003056068993060733092) (lf 3260747)) (node (lf 26940786663461) (lf 7449731143) (lf 8523735087) (lf 117659019165736))) (node (node (lf 4764917767) (lf 3959857203) (lf 6376087635) (lf 16577781975)) (node (lf 434197) (lf 139100905971885) (lf 14967070935) (lf 3350935)) (node (lf 1335331) (lf 14564253833) (lf 9076843046387410583718) (lf 3285391)) (node (lf 8560081976655523119240) (lf 5436465169) (lf 7449747505) (lf 15772057652))) (node (node (lf 9740061023700435124228) (lf 522450545680875540) (lf 68725718605909) (lf 68727732019293)) (node (lf 1237139) (lf 140750106263712) (lf 53332488618016) (lf 3260711)) (node (lf 88253503491431971867082756) (lf 12175328519692063703106) (lf 15638257833) (lf 9664552976)) (node (lf 1925295) (lf 6107619411) (lf 1007667) (lf 1925315)))) (node (node (node (node (lf 1335429) (lf 125359358771296) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 8117540287063797563540) (lf 9224480056518695862450)) (node (lf 44533509529617) (lf 1515701) (lf 139103053717709) (lf 2089087)) (node (lf 119859250946194) (lf 13758931077) (lf 55531981545509) (lf 3195205)) (node (lf 10846892702916925472774) (lf 14832771277) (lf 68726792429613) (lf 15436374118))) (node (node (node (lf 10000343173) (lf 16913358972) (lf 10000343173) (lf 10000343173)) (lf 3288703017) (lf 9076798002144061571222) (lf 16443547829)) (node (lf 10403111059) (lf 68723570860085) (lf 12913288357932669026382) (lf 17249067233)) (node (lf 122056529363094) (lf 15503909063) (lf 61029942616135) (lf 3211601)) (node (lf 57727112224777) (lf 4058707078566841466894) (lf 110621361574202983892762670) (lf 11275165736))) (node (node (lf 13355786375) (lf 12550840499) (lf 14967087323) (lf 8523849851)) (node (lf 5704687637) (lf 174830805049390) (lf 17114587351) (lf 3293453)) (node (lf 811043) (lf 15638143113) (lf 7047274597) (lf 3219847)) (node (lf 385069) (lf 6510223377) (lf 60480119504944) (lf 14228676692))) (node (node (lf 11342520453) (lf 6936804533563976614036) (lf 68725987057749) (lf 563017031416119388)) (node (lf 14429642887) (lf 565315) (lf 141302345474265) (lf 3195179)) (node (lf 95119098552453) (lf 1925325) (lf 893035) (lf 11274616867)) (node (lf 1417261) (lf 14295916691) (lf 4501537042519412064306) (lf 17047249022)))) (node (node (node (node (lf 1597575) (lf 138553498501216) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 9003002018649834291348) (lf 958549)) (node (lf 7674638256168252850316) (lf 1531963) (lf 1135030266232520908) (lf 572024230805094462)) (node (lf 6241394709) (lf 125908377247941) (lf 4280113054993776934948) (lf 3162439)) (node (lf 11342766215) (lf 15906611405) (lf 130307497500845) (lf 16912449571))) (node (node (lf 11074117765) (lf 11879702697) (lf 123709622509781) (lf 974951)) (node (lf 7748434236364146507923) (lf 8389107765) (lf 15101321435) (lf 3187075)) (node (lf 270353) (lf 118211393151111) (lf 4353927054535982596134) (lf 3211615)) (node (lf 468400752277356552) (lf 14966972615) (lf 140203773255855) (lf 12080144436))) (node (node (lf 13356032135) (lf 12550824083) (lf 16846151899) (lf 8523833403)) (node (lf 117110136283283) (lf 17248526513) (lf 53332690051153) (lf 3178789)) (node (lf 1859747) (lf 1044953874094915720) (lf 7047274537) (lf 98965710602256)) (node (lf 876603) (lf 123709085573265) (lf 958563) (lf 15033983072))) (node (node (lf 5167521805) (lf 9002857884217955877012) (lf 8389402717) (lf 563013732344234044)) (node (lf 1543675913) (lf 1614019) (lf 9445746397716005191840) (lf 3326251)) (node (lf 125905424130181) (lf 1794243) (lf 1941739) (lf 1597475)) (node (lf 4094009381) (lf 1744981) (lf 2007251) (lf 126458065109076)))) (node (node (node (node (lf 1089541) (lf 15772450916) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 52232641372183) (lf 8389566517)) (node (lf 1543675923) (lf 4228341811) (lf 53332690034775) (lf 9445881521099734106334)) (node (lf 414364153214615572) (lf 1630279) (lf 130307497435301) (lf 3342663)) (node (lf 15503581351) (lf 5436465223) (lf 8523735143) (lf 98967321215016))) (node (node (lf 1543577607) (lf 11879686289) (lf 123159866687700) (lf 7986798679)) (node (lf 5704425491) (lf 139100906021045) (lf 140202833862863) (lf 3260675)) (node (lf 1319057) (lf 13356277897) (lf 131407277777063) (lf 3342691)) (node (lf 128104447402149) (lf 16040714383) (lf 1144045712696787118) (lf 123157382692916))) (node (node (lf 2751537159) (lf 270245118056103956) (lf 1810525) (lf 17114816731)) (node (lf 1237015) (lf 17248493729) (lf 53332622934096) (lf 3309861)) (node (lf 29139809902597) (lf 745549) (lf 7047258153) (lf 117657408552976)) (node (lf 1532077) (lf 1728595) (lf 974931) (lf 15436636262))) (node (node (lf 112161729912964) (lf 16577405079) (lf 8389369933) (lf 141304224522429)) (node (lf 17593662603272) (lf 1613893) (lf 1859683) (lf 3277107)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 1941613) (lf 14228414548)) (node (lf 11879686309) (lf 522464291522641940) (lf 2023635) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20de19084a30841 0xa0e14186010515 0x9e2145c0cf0201 0xa1a137c26f0bf2) (w 0x193c34c4279849a 0x20ee1f084249073 0x20f633785e507f5 0x20fe2ef85e50d31)) (q (w 0x13f2420c56706a9 0x177c21148438d5e 0x17cc34444238852 0x33c13144298d1a) (w 0x190c265842a8d13 0x14942fa852a8d1b 0x180430585448a4b 0x21162cf86968a57))) (q (q (w 0x1a7e2ff86050d3d 0x211e26084b706f5 0x21262f085ed0849 0x103e20b85f7081d) (w 0x18a434186050821 0x18a432c8682882f 0x21361f083fc9097 0x19ca427c643085d)) (q (w 0x17fc21948518c9e 0x12e4194842d885a 0x17c413f82728867 0x364189841290a7) (w 0x215e063826290ab 0x205a373c7470dcd 0x140429a48598286 0x1964356868690b7)))) (q (q (q (w 0x217e1f0842090bb 0x1a1a430c74f0e45 0x18ac42e48638cb2 0x1abc27b48658586) (w 0x173a433c1430986 0x66414148698aaa 0x21b6322828690d7 0xcbc32381990a8d)) (q (w 0x21c6197854690df 0x1a52439c32f0861 0x12f421748758c9e 0x21e62f2869490ef) (w 0x185c200487b8842 0x103243ec4710803 0x193c34b487f8616 0x220e32c86849103))) (q (q (w 0x5b40ba881f03d9 0xcc4216488582a2 0x217e31c885e910f 0xaa2431c6ab10c5) (w 0x18d434b48898cba 0x223630082729117 0x103a447c23d03d9 0x15fc34548918616)) (q (w 0x176c12f489388be 0x1b0c369425f84ce 0x18ac31487ba84cf 0x1bd439c87288d87) (w 0x9ca369c1d906ce 0x21ea44ac0d704a2 0x1a1a1d4c3a9075a 0x21ee31583ad8586))))) (q (q (q (q (w 0x1bde0ec86c70ded 0xffa44bc1970505 0x17ac28b489987c2 0x227632e81ec9137) (w 0xe361ab838d06b1 0x10c236ac6c70da9 0x19242a4489f8662 0xa0a450c1990a93)) (q (w 0x183421848a38326 0x229e2808516914b 0x22a60a881530391 0x2262455c57f0851) (w 0x195434c48998c2e 0x22be32d845c915b 0x762458c5ed07fd 0x167c34e46f58dea))) (q (q (w 0x159c0cd81ca9167 0x113c1c9837a916b 0x22de27d84fd076e 0x14d245cc5f90d05) (w 0x22f628088bb8b3e 0x22fe0a184c30265 0x54c0aa864b0511 0x11dc15b86729183)) (q (w 0x23162c086769187 0x134a463c21d05c1 0xc4429344d388b2 0x187c15b82609193) (w 0x23362f682629197 0x1bc4467c74b0d75 0x81c2cd48d18012 0x7b2469c5210a4e)))) (q (q (q (w 0x1c9246ac2bf058e 0x233e1b38009119e 0x1aa246bc47309bd 0x1d2c39248d98c0e) (w 0x23762f1851491b7 0x237e31e84a50841 0x183a470c5930a41 0x1b12471c2570cba)) (q (w 0x94405b46c58d8e 0xfec2f485128d8f 0x239e129860e91cb 0x6c2474c2ff0a41) (w 0x23b62ae88eb82c2 0x1082477c25303d9 0x19ba478c3e10c7a 0x34c1fe48f38c9e))) (q (q (w 0x23de312847111eb 0x139247cc66103d9 0x1aec00448fb879e 0x187433946bb8d7a) (w 0x23f610e82e28d7b 0x23fe13285ed07f9 0x402480c0650209 0xe1c337490381be)) (q (w 0x67c4778286920b 0x934138490782a6 0x242e12687c69213 0x7620cac19503d9) (w 0x187413148d191a2 0x1bc637881d8921b 0x243e1fe85e50cdd 0xd9a488c5e30a25)))))) (q (q (q (q (q (w 0xaec0f647258e4a 0x24562f286729227 0xfcc471491787f6 0x2466458826491c7) (w 0x99248dc20304e5 0x148a48ec625019e 0x179c34c491f8b2a 0x248e23683fa9243)) (q (w 0x1ad635b86b50011 0xb8235bc47107f9 0x249e11489258556 0x138a494c47109c5) (w 0x1294478492b8272 0x24b606f842291e3 0xb8247cc57d11f1 0x2e4080492f827e))) (q (q (w 0x1964350493181be 0x24d62f386949267 0x149a49bc05b0209 0x160433749398636) (w 0x32c083493b8c36 0x24fe2f38672927b 0x12943da494184c6 0x95430749438f4e)) (q (w 0x11c4426494587de 0x25260698625128f 0x183a4a5c3eb085d 0x19c2152c2a7054a) (w 0x1cda153c589056a 0x12c4430c36710c2 0xb0616089128963 0x2312489c19f04e6)))) (q (q (q (w 0x169c34a48c58c36 0x253e0328760929b 0x148a4a8c4bd09e9 0x103a4a9c527072a) (w 0xc41ad495585fe 0x25661f5841292af 0x256e15b847d0d79 0x9944aec5eb0a29)) (q (w 0x34c23e884c92bf 0x17a429a49618c3e 0xb024b2c42712c7 0x259e17482e50476) (w 0x1a1430381ff04e1 0xe442949698402 0x214e2f8824d1212 0x1a524b5c0830131))) (q (q (w 0x11f41fe496d8b3e 0x256621b895892df 0x25c61f884b30855 0x3ac4b9c3f30861) (w 0x12ec35149758c96 0x20bc16049778c96 0x130c35149798586 0x25f6280853692f7)) (q (w 0x19ca387c74f0e1d 0x25fe30e864f08fa 0x77c127818304e1 0x260e0ac826e9303) (w 0x1b4a4c2c3b90b7d 0x15124c3c5ab0b5a 0x167c29b49898a0a 0x26362f185349317))))) (q (q (q (q (w 0x12344c7c3d909f9 0x1ee43e388469323 0x264e25e84fa908f 0x152a4cac5810ce1) (w 0xa124cbc59d063e 0x14624ccc6a10a7e 0x37c144499b8b02 0x89e0418226933b)) (q (w 0x259a4cfc0df050d 0x67c14249a1828a 0x214630988509347 0x1ac4343848b01b9) (w 0x20e24d2c00b0026 0x191414249a78c6a 0x252e21b894a9353 0xff24bbc6af12ed))) (q (q (w 0x11f44d5c3e10c26 0x184c30b87fc935b 0x26c62cf87f6935f 0x151a459c6351165) (w 0x185c4b7404f809e 0x26ce31c883a92df 0x25aa4dac59f10e9 0x182c13849b785ae)) (q (w 0x224dcc5230bea 0x17c435046c58d8a 0x8cc3b649bb8be6 0x18bc0be8274937b) (w 0x27061118284937f 0x270e32286590d42 0x268a4e2c5fb04f1 0x192413c49a38c92)))) (q (q (q (w 0x27261998358938f 0x213a48dc91b04e9 0x624141484f8976 0x27362cf85cc9397) (w 0x1aa24c1c2ab1305 0x88409949cf8b3a 0x140429c49d18506 0x2756326868a93a7)) (q (w 0x191413c49d78afe 0x276e04283c093b3 0x9d420983110305 0x277e119875c93bb) (w 0x10424f0c2330ec5 0xaf40f649e38916 0x87c49949e5858a 0x181c35049e793ca))) (q (q (w 0xd9c46d871093d3 0x14a24f5c30911b7 0x27be34189ed8c06 0xb924f8c8f90d45) (w 0x17ec35349f38586 0x8140c146a58d4a 0x198a353c151006e 0x15e42dc46638afa)) (q (w 0x16f62bc85bc8b73 0x141a2ddc5790b75 0xbec1fa450785fa 0xc7617b831c87eb) (w 0x68a219c43b0865 0x15e42df41a382a6 0x16662bb85988b7f 0x60a2cdc5770b35))))))) (q (q (q (q (q (q (w 0x5440bf418382a2 0x6160a8818482ff 0x6020c3c151030d 0xa3c4ec418182a2) (w 0x26162bc898493eb 0x63a2c8c56f0b21 0x52c0c8418f8296 0x92e0a6824a8323)) (q (w 0xc92184c2ef0611 0xbc4193432585e2 0x59e0a48166864f 0x16ba183c2ef060d) (w 0x15cc28145af8ae2 0x5a60a481688a07 0x225a0b5c14902d5 0x1ac45a489781da))) (q (q (w 0x232631688c8916b 0x214a48fc627123d 0x18b449c485384fe 0x27de31d88449273) (w 0x27ba41bc63f106d 0xb1c4b449ef8c4e 0x22de17b88b692d3 0x2602483c649120d)) (q (w 0x1abc4d041e983d2 0x268609f82e49303 0x14ea1d4c4ab0751 0xb5c4f349f98c7e) (w 0x2666322899893cf 0x224c3c571130d 0x1ae400446c18d82 0x2635f80088d73)))) (q (q (q (w 0x76235fc6ed03b1 0x1bcc0ec46ed8dde 0x1bbe37f824a83b3 0xd9a125c7010495) (w 0x1c8c1b346f38e42 0x1c0639383668dff 0xd9a390c72906cd 0x1cfc28143678e56)) (q (w 0x140e39e85028e47 0x1afa38bc74d0e2d 0x1d3437946bf8e9a 0x1b663a786d88de7) (w 0x1bb235cc74f0d71 0x1d3c37f46ed8e9e 0x1b6e3a586da8dff 0x1c42372c74b0dc9))) (q (q (w 0x1d2c38d47118e96 0x1b763a386dc8e37 0x762004c7470011 0x1d1c38041d98e8e) (w 0x1b3e39c86ce8e03 0x1c72389c7390e25 0x1ce4360471d8e72 0x1c8639c87208d83)) (q (w 0x1b82384c70b0e11 0x1c2c37546e18e16 0x1b3638586cc8dd7 0x7237ec70b0df9) (w 0xdc400e470b8fce 0xbee17d801c86e3 0x7217bc2f70039 0x1f9400e47278eee))))) (q (q (q (q (w 0xbb6176801c8e53 0x7217cc2f90039 0xdac00e42fd85fa 0xdde1bb801c86d7) (w 0x72395c7a30039 0x1f3c00e47398fb6 0x1cfe3f5801c8e7b 0x723a3c7ef0039)) (q (w 0x1f7c00e474b8fa6 0x1d3e3eb801c8e9b 0x723bbc7b90039 0x6c1bd401d8eb6) (w 0x1d6e3bd837a8037 0xdea008c01106f5 0x1e543ad4017802e 0x1c2e3ca870a86f7))) (q (q (w 0x1c9a283c1570a0d 0x1e4c3944727828e 0xbb63bc82ec8e53 0x225a17ec15705f9) (w 0x53c391475b8526 0x140e0a785028e47 0x1ce2395c7710e55 0x1dfc39e47398f16)) (q (w 0x1cfe3cc873e8e7b 0x1d2a3a3c79d0e8d 0x1e3c3a6474b8f06 0x1d3e3c3874e8e9b) (w 0x723bbc7750eed 0x18ac4b4401d8ea6 0x1dee48382828ea7 0x9921d4c63d0751)))) (q (q (q (w 0x5844af47958bd6 0x1ee62bf85288f47 0x58428c47cf8cee 0x58444d82608fa7) (w 0x92412388d08faf 0x1f6e12f826302be 0x26523ebc6230fad 0x186c4ca47df8c3e)) (q (w 0x1f9e32485468fcb 0x82c34347eb8332 0xe5430287ef8b32 0x105c3148411081e) (w 0x7fc0c344178916 0x66c2b388b50392 0x185c30a87f49137 0x241e2cf87c2916b))) (q (q (w 0x1f024afc17304e9 0x156c41149698ab6 0x27ee2ad8820932b 0x1a0a4fec55b0fe9) (w 0x185441047ef8fde 0x18643e049ff8c26 0x6642a24a018c2a 0x8cc03281b69407)) (q (w 0x5843118260940b 0x279e4f382e8940f 0xb944f2823b05d1 0x282e17f84149413) (w 0x281a4f3c9e705c9 0x9c23efc7df0bce 0x7a41278a0d8072 0x283e386830683d3)))))) (q (q (q (q (q (w 0x186c28a85e30cdd 0xf941f188ce9423 0x285606484009427 0x139a50bc0c9020d) (w 0x81c2cc4a198792 0x287602f8a129437 0x1a1c13883971435 0x286e2fd86010d0a)) (q (w 0x227250fc8b104c5 0x227621486870402 0x1af635e85e71219 0x23460c5818d11a1) (w 0x1d72486c6590d45 0x139c1e78a21827e 0x81c0c14a23826a 0x181c13882730072))) (q (q (w 0x117c512c4290d0e 0x69416189f31446 0x6240d84a238c56 0x24241428a2782b2) (w 0x7a41394a29849a 0x8ec0f641e9849e 0x16c04d4a2b847e 0x6940ac86a7036e)) (q (w 0x28b651582e08d4f 0x1dfc27383cf0eba 0x9341394a2f8ff6 0x94406e4a318172) (w 0x1a9c1378271006a 0xcbc21a46a78136 0x167c34587f70c0a 0x13942e7857f093a)))) (q (q (q (w 0x28ac35383c30ba2 0x16c03280df0eba 0x117c51881070202 0x7a43fd877f145e) (w 0x7a60d2862b0586 0x7a4353c22905c1 0x1ab43ff81390586 0x28820f4c9fd1446)) (q (w 0x5640db8a2180ca 0x41a511c0b904de 0x288609a8a231442 0x7a4510813f13bd) (w 0x7a632589fd0586 0x22b2510c32f0a95 0xf241b348ad8942 0x19542264a23878a))) (q (q (w 0x28c62c185ca945f 0x7a2519c0c5020d 0x1b4407241e9851e 0x224c2e846d18012) (w 0x7a43f8489389ce 0x15bc2b885cc83d3 0x52c0a481b0946b 0x28e607480b6946f)) (q (w 0xffa51dc0c907f9 0x28fe1778a3d8192 0x2872520c13f0ec5 0x32408383fd00c6) (w 0x28761e283c908e2 0x402521c47109cd 0xa3c5144a458192 0x1d0c2c84a298c96))))) (q (q (q (q (w 0x16941b34a478e42 0x292e07882869493 0x2936325824d051e 0x28a2527c50b0bdd) (w 0x4d44814a298c56 0x294e09a82e094a3 0x287414485fb1125 0x624529810101be)) (q (w 0x60c05c81b103fe 0x242413981590072 0x1f4445a824d051e 0x69451b8a351452) (w 0x138a0f4c1e90c56 0x28a62308a1d8942 0x24320f4c56103d1 0x74c1674a538c86))) (q (q (w 0xa3c48441d3859a 0x1a141cb8598859b 0x295626786a8859f 0x1a1a52bc46109c5) (w 0x21404b4a598cba 0x28662368a1894b7 0x294e35684cf14a5 0x1db250ec4651439)) (q (w 0x58c1834a5d827e 0x297e30a85130a2a 0xd6a530c0f1085d 0x15ac1e184070812) (w 0x17ec32488930d16 0x62402d80df0512 0x6c40db82070202 0x56401c81830172)))) (q (q (q (w 0x18ac0d2890904e6 0x15840f4824d0272 0x123c43f41e9851e 0x298e1e284e68813) (w 0x1a520f4c2c303d1 0x1d1a4ebc5cb13ae 0x29964198011002e 0xff2533c6ad1219)) (q (w 0x195c1654a6988be 0xb82536c70914d7 0xa3c1434a6f851e 0x29ce1148a6e94e3) (w 0x5240a785150f11 0x1d7c09f8a7294eb 0xb0c0f48233149a 0xfac21c842e83d3))) (q (q (w 0x29ca53bc0f114e7 0x29e632580f1099e 0x221a53dc0f30e8d 0x1604289488781de) (w 0xbd43ec87e914fb 0x11bc2734a7f85de 0x2a0e32787e49503 0x194414e86f71445)) (q (w 0xa7633b866f09ce 0x2a162c0846f1421 0x2a1e0a487890f2e 0x178c32888db14bd) (w 0x2a2623b866e94bf 0x17441e283c914be 0x15d43374a5f8b02 0x104214ec29d1517)))))))) (q (q (q (q (q (q (q (w 0x17242734a8d8872 0xa7609c8477053a 0x297a44fc0ef113d 0x194c3394a5f946a) (w 0x8bc14e4a8f8562 0x28ea14ec7810456 0x297c237866f0bca 0x200c4058581053a)) (q (w 0x15844ff8a7f149a 0x2e420941e983d2 0x21563188854853b 0x297e2d1818b0a6d) (w 0x2a4610982150d2d 0x2a4e17982ef07f5 0x2a5610982150d39 0x41a54bc6ad1105))) (q (q (w 0x19450b4a998172 0x2a7607884309537 0x10aa54fc6f30e59 0x1c52550c647065e) (w 0xbbc01483070d8a 0x93414782729547 0x2a9e2b98514954b 0x1cfa554c64b14ed)) (q (w 0x2a2a555c0f301d6 0x24443374a8b8ade 0x2abe2c6837f155b 0x25f2558c0470a71) (w 0x41a559c2150422 0x145255ac063019a 0x2ae630a8ab78a02 0xff420083011425)))) (q (q (q (w 0xeac29a4abb9526 0x2a9255fc3a5157b 0x2ac2560c62b0586 0xdfc1834ab1808a) (w 0x2b1609f82e69587 0x14042894ac78eda 0x18ac16189089593 0x27d441a4acb851e)) (q (w 0xe2c28c4acd9596 0x2ec35d4acf870a 0xb2c34b4ad18e4a 0x2b56078828c95a7) (w 0xfac5464ad78c96 0x15d42b88694951b 0x2b6e2f1869495b3 0x144a56ec3f91545))) (q (q (w 0x18c43fe4adf8716 0x2b8e197854295c3 0x2b9631b85011561 0x28ca4e9c63713a5) (w 0x15fc3414a3380c6 0x13941d1869495cf 0x15bc5534ae9894e 0x163c0f98670954f)) (q (w 0x143628685ee95d7 0x29c2488c9110ce1 0xf417b4a71849a 0x163c46e8aea95db) (w 0x6c00b87388b1f 0x18c0db4aeb8022 0x10e44394aef82c6 0x18dc4be4af187d6))))) (q (q (q (q (w 0x2b863158ae095e7 0x1cfa57ac64b14e1 0x1e644bc4af781b2 0x54457649798586) (w 0x37c24e842c95db 0xdfc1c188e495f3 0x15bc2b9851291cb 0x2bf632b869695f7)) (q (w 0xbe257fc2f70825 0xe0c41e4b018036 0x11bc2714b0386fe 0x4400b874a960b) (w 0xb8a583c8090036 0x246c4ee4b09851e 0x2154318825101ae 0x2c2e325889e93bb))) (q (q (w 0xfea586c1890365 0x177434d4b0f87c6 0xfac550469b8d3a 0x1c7c192469d8872) (w 0x2c4619783589543 0x138a589c65d0d09 0x12843904b1588ee 0x12843924b17894e)) (q (w 0x6c5324b19894e 0x133c3ff4a659066 0x2c76078886c9637 0x138a58fc1890511) (w 0x4fc4b34b2188be 0x2c961e584e69647 0x2c9e0aa815104e1 0x1a52594c31f0869)))) (q (q (q (w 0x2c8c3ae4b2b9632 0x2c02596c77f0ff6 0x2152580c3290662 0x1944337485587d6) (w 0x2cc6266842a965f 0xe361c6831d06ad 0xd42283c57b0a0d 0x104a019c3590066)) (q (w 0x28341394b3381ae 0xc3c1ed8352941b 0xfcc17d4b3580da 0x2ce63268672966f) (w 0x16fa59dc083012d 0x2a4c3e64b3d876a 0x2afe55f84e4967f 0x20f25a0c0490649))) (q (q (w 0x163630d858d0602 0x20f61d1839f0a69 0x9142f74abf957e 0x26401680969687) (w 0x2d1e0c98284968b 0x2d2618280cd0801 0x12525a5c0b307e9 0x60a24ac49b06da)) (q (w 0xb403f449b8622 0xa0a016c0970132 0x2d3e0c48b4d81be 0x13045a8c3d309f5) (w 0x26d631d89b496a7 0x20ea5aac6b113e5 0x122c2074b578c7a 0x279e32289e696b3)))))) (q (q (q (q (q (w 0x13a488c61b1221 0x15fc289404f809a 0x156c3d54b5b8a02 0x279e35689e696bb) (w 0x20ea5afc6ad1265 0x4d44944b6181be 0x2d961e785d096c7 0x60a5b3c3cf09cd)) (q (w 0x126a28ec03d0a3a 0x18e4212449b8626 0x2dae1e1835496d3 0x2db635a870d0611) (w 0x27325b7c13509c5 0x19145334b718aaa 0x2dd631e883896e7 0x2dde07380ed0e55))) (q (q (w 0x20ea5bcc3eb0861 0x126c2074b7b8c7e 0x36406b872a96fb 0x2e061dd85bc96ff) (w 0x2d7c48689c30a7e 0x26a25c1c9a90c8a 0x27a60cf85b313d2 0x24a25c2c0530345)) (q (w 0x8a42e64b878272 0x29c029872a9713 0x1a525c5c287050a 0x8041714b8d8b4a) (w 0xea61d483ae971f 0x29f21d7c63b12d9 0xfac206496d8c36 0x1a8c4e088f894fb)))) (q (q (q (w 0x4fc5164b918d4a 0x2e4e01b8090945b 0x2e5621e83110819 0x9d45bec43d16f9) (w 0x2e662458428972f 0x2de2504c1451411 0x153c28a4b9b81e6 0x193c4454b9d8a02)) (q (w 0x13cc16f84f49117 0xff25cfc4b907a6 0x29fa5d0c443088e 0xffa5d1c7d90ab6) (w 0xbbc1798617019e 0xbcc30b8a3c974b 0x193c2f74ba785de 0x103401d84109753))) (q (q (w 0x2eb609c81009757 0x4e42734baf8192 0x11bc30e8a929763 0x2ece06381009527) (w 0x32443e4bb58272 0x2ede46f87ec90fb 0x2ee617782f307fd 0x144a5ddc0d31131)) (q (w 0xbd417786150ab6 0x2efe1ee84f4977b 0x19042d8832b0a85 0x2f062af85168b63) (w 0x2f0e17982f111bd 0x109a5e2c64715c5 0x104a5e3c2f305e2 0x5845e04bc98622))))) (q (q (q (q (w 0x2f0630c82f505de 0x5fa5e4c62d1791 0x191c4394bcb840e 0x2f3626186a490e7) (w 0x98a268c4d10d49 0x14925e7c0c7056e 0x18a44f14bd18622 0x10bc1db843093c7)) (q (w 0x10441c9841297a7 0x1f6430d8a7e97ab 0x10ac02a842e94ff 0xcde19b842c97af) (w 0x13ca334c6690a25 0x14825ecc3c3093a 0x18a42044bdb8622 0x2f761f584390813))) (q (q (w 0x2dba5efc13d11f5 0x36c5e44b6f88be 0x2f8e266888697c3 0x2ee25f2c45f1255) (w 0x2e943e64bb98c2e 0x2fa61ec84f497cf 0x13e25f5c59f1115 0x1940834bed8986)) (q (w 0x2fc6188840e97df 0x13d25f9c5050a4d 0x1ac41d64bf58982 0xecc1da86a4875b) (w 0x2fe65eb82f897ef 0x6da5fdc6050d05 0x29fc3f44bfd82d6 0x215e30c885694ff)))) (q (q (q (w 0x10ba53ec31114f9 0x19644bb4bff87e2 0x149c5e585209803 0x7225e5c5f70c12) (w 0x18341464c038332 0x18e45e34c058c8a 0x12741e184f8978f 0xbd417888ba980f)) (q (w 0x3026325828c9177 0x274a605c6450d51 0xbcc1788427169e 0xa1a606c5510c72) (w 0x18a42064c0f8c1a 0x1aac4254c118916 0x6641444c138916 0x305e1228262982b))) (q (q (w 0x9d25c7cb8f1105 0x5fa60cc24d0c5e 0x62429e4205840a 0x182c354828d0b3a) (w 0x191417a82f10c06 0x3076322828c9837 0x9ca085c10b0551 0x5d460c4c1f8522)) (q (w 0x2edc3ea4c218522 0x101c21e87d110ca 0x2e45dc87cd0872 0x101e17982f11582) (w 0x237c24e8b730fd9 0x10f43e887d50842 0x1f3417982f10872 0x101e20387b7174a))))))) (q (q (q (q (q (q (w 0x954464817705d9 0x1fb4436875b0c16 0xbc421388df01be 0x2ede2b4829305e6) (w 0x1d645dcc13f0135 0xe440d88a050452 0x5fc46980370ac2 0x23242908159040e)) (q (w 0x1e84188862d0fc6 0x141460d87dc8eb3 0x10540c48c049837 0xe401883970eb2) (w 0x1484103817f11a6 0xc4431687e31192 0x236460e475993ea 0x14d40c4859d11b3))) (q (q (w 0x15342b187dd0a72 0x1fb43228c1b0eb2 0x108446f80df093a 0x1f443ea8bb7084e) (w 0xbcc1788439087a 0x1f323acc40705ea 0x1fa43098759147a 0x101e17782f3080e)) (q (w 0x185417a82ef0a2d 0x2e8c56581590ab6 0x21aa3acc7d90c2a 0x303421387dd01be) (w 0x1e8414984390fa2 0x1f343ac87b71782 0xbc420387d9174e 0x21943db440785e6)))) (q (q (q (w 0x2a4c5d2845f0fd2 0x10ec3e687d5167e 0x18e43e885d30872 0x101e20386350fda) (w 0x7223acc5670fd5 0xd4a51ec56700de 0x6c39e4a9380da 0x2cfe3fd80170022)) (q (w 0x10b42178339166d 0x87c2df4b378c8e 0x5d41278270974f 0x223e11b888e976f) (w 0x109a602c6490509 0x110c1b34c0d87c2 0x191c5784c1b8716 0x239e32488e695e3))) (q (q (w 0x63a611c03d02fd 0x309629a85390432 0x276a613c5050fd5 0xf6400b49db87aa) (w 0xbc0e14c2987a6 0x18b453e4c2b8072 0x230e32788c294fb 0x309a2cbc5970a51)) (q (w 0x122443f4c278aca 0x30b60fc867690ff 0x30be11283bf0b79 0x30b615a8c2d04c1) (w 0xa12618c39f064d 0xa3c12686311226 0x244e3248791028e 0x30ce13980a70e4d))))) (q (q (q (q (w 0x30d63c4858114e9 0x1e3261bc3df0bdd 0x52c2b18c399316 0x30ee31a854d029e) (w 0x30d6309854d186a 0x30f631880d912bd 0x93413a81bf0509 0xa2261fc2910c8a)) (q (w 0x1c9c0cb8c4181da 0x9341488c3f01ae 0x18c461a879b0c8a 0x31063228c409887) (w 0x934620805310d9 0x117c59c860e9883 0x14740c184150a36 0x9cc13a891b0556))) (q (q (w 0x310439380d707de 0x1e6c3228613049a 0xa3c6218631186a 0x10e442a451b8efa) (w 0x30fc489856a90ab 0x93431880d9137e 0x1df41478c350f36 0x10640f4451b8a36)) (q (w 0x2ce60cb87269227 0x64c0df82c104e1 0xa3c4d48791028e 0x30fe1268c350f36) (w 0x139c33b81351249 0x1d444c0878508de 0x14dc2e282330b8e 0x68c31b821d146e)))) (q (q (q (w 0x30fc3b785630f1a 0x1e440a3814b0c5e 0x146c309854d029e 0x93414789a900a6) (w 0x249661a879b13ea 0x24c2619ca0d1865 0x67c2b54931826a 0x26a43c881470582)) (q (w 0x30d43cd824d051e 0x26640d14c3f924a 0x1e124ccc9a911fa 0x2664620c6af150e) (w 0x153461f8c330be6 0x26a4029851b0cca 0x1e6c4fa824d051e 0xb8a4ccc925186a))) (q (q (w 0x64c0e082c11882 0xa3c4d489251332 0x199461a879b0a36 0x15341268791028e) (w 0x52c2b38c388a37 0x249631a854d029e 0x1e6a4ccc8db1585 0x2b2c0df89a9124a)) (q (w 0x934148851b0f2e 0x9343568b82924b 0x2e0e147851b0f2e 0x137c34a845f13a9) (w 0x15fc16185c90b8a 0x28dc30a8515094a 0x18d461d878903d2 0x24943b78b830f36)))))) (q (q (q (q (q (w 0x18ac2a6814f0292 0x6ca4eac51b0f2e 0x1d440a4814b00ca 0x1e440a386b11412) (w 0xa3c492876f1707 0x1e1428d87970a9a 0xa4413c451b93aa 0x5cc01781c8924b)) (q (w 0x72407687268393 0x27562c08a108393 0x11f431785550f12 0x2b2c1608797141a) (w 0x1e3461e81730efa 0x14c0c981990e4e 0x51c49280a7050a 0xa4412681490f22))) (q (q (w 0x29c14081c8986b 0x72661a82910a36 0xa060a7814b1315 0x5d44c5c7890aa2) (w 0x1e34322879b0c66 0xb0261ccc350c92 0x51c61c82711146 0x17c4148824d0f22)) (q (w 0x2ea20e4c1c9186a 0x18ac3be879707c2 0x30d60a7814d0c62 0x1e0261cc0c91359) (w 0x2bc59c4c3b81e2 0x7b41548279050a 0x17c42f9817302da 0x51c160827304de)))) (q (q (q (w 0x724148824d0f22 0x1e344c5879a9673 0xa1460289a90c66 0x7246108b390326) (w 0x10520e4c24d0522 0x1df4428845f0936 0x724560879712fe 0x17fc0ed86338556)) (q (w 0x9342f8827504e6 0x10924c5c6450f36 0x2ce631c86a9093a 0x30ee4c58c3b04f1) (w 0x1e5a4c4c19f1311 0x19da61fc6131582 0x26043c284770b8a 0x18ca620c791028e))) (q (q (w 0x31043cd864f186e 0x9d41558ac10f2e 0x9340ed814d04e6 0x6cc0328751146e) (w 0x30fc0a785370292 0x18e40a581c90ede 0xf8459c46339876 0x18c461a877d0f36)) (q (w 0x9344e086330be6 0x262c13c8c3f01be 0x89a319cc3b0c72 0x18cc3c642279382) (w 0x1943a88227033e 0x52c51b81b30452 0x7243b7824d0292 0x26243c442279316))))) (q (q (q (q (w 0x89c2ac855f0f1a 0x146c126898b1382 0x268a113c1c90ede 0x2443a84633849a) (w 0xbc08081371262 0x8740ce8727006a 0x29c06f80b90442 0x9341428279044e)) (q (w 0x156431b8280806b 0x1e3401a86450f36 0xa3c0e4876f0c66 0x89e0788434806b) (w 0xa060e485610edd 0x1df2319c6171099 0x1ab4318862f150e 0x14c17187851866))) (q (q (w 0x8a412689a91302 0x6cc0328751146e 0x1dbc14081490296 0x1e44160828f0392) (w 0x30ca393c147006a 0x184c61a893181da 0xb041478639049a 0x26060a380350f22)) (q (w 0x26043cb862b1261 0xa3c16087270f36 0xd41268791028e 0x21e643c84248e4f) (w 0xbfc18885170f11 0xf843be843d06b6 0x1df60a781490bb2 0x2e0c3cb86131751)))) (q (q (q (w 0x53c0a683dd0efa 0xebc3c6477d8c72 0x1e6c14782790c92 0x2c84345478d93ea) (w 0x30d4212879701f2 0x19342ea85e50c9e 0x1df43c284a50f1a 0xa3c16089f50f36)) (q (w 0x146c3c881470e4e 0x1943a8805b006a 0xa040a4814b0366 0x1e5e31c81c90ede) (w 0x3e428f8b6b09c9 0x237c21282cd063e 0x17542f28a75186a 0x1df43c284a50f1a))) (q (q (w 0xb0439389f50f36 0x146c3c88147051e 0x1943a8805b006a 0xa040a4814b0366) (w 0x15fc31c81c90ede 0x3cc619451f8f2e 0x18bc14782c114e2 0xd41268791028e)) (q (w 0x10ec1ad40358c96 0x145c3c282ff07ba 0xd43c481e90c2a 0x1943a8851f0f02) (w 0x5240a581b300b6 0x7243b7851b029e 0x166434240358502 0x10e45e44147891a))))))))) (q (q (q (q (q (q (q (q (w 0x1764212414b87d6 0x5d42b489b8829f 0xa062828ae28393 0xeba28dc2ff10f9) (w 0x129434a451f893a 0x11dc27347278c9e 0x1dbe237884c8ea3 0x1a8a3bec49d1629)) (q (w 0x10ec21747818c82 0x1e261f789dc8f0b 0xa5431782bb176d 0x1e4609b81068f1b) (w 0x1e5e31683110829 0xa123cdc3910a41 0xaac455484d84a6 0x5240a682649157))) (q (q (w 0x25520a4c0350ee6 0x8e44b5414d8172 0x24c61d984fc8473 0x1dcc30c80c70291) (w 0x179446f4035806a 0x26220a4cae9073e 0xf0c27247738c92 0x19145af4955893a)) (q (w 0x108c4cb887892d7 0xa0c14280df0c16 0x274a4c0c4a50c92 0x141443749898aa2) (w 0x140e17a850290df 0x29f2391c2f50e45 0x1544579498b8872 0x26e62a88ae4932f)))) (q (q (q (w 0x2e6a4e9c62d1729 0x18ac1d649dd8c96 0x22ee31d88ba875b 0x21ba51bc56f1835) (w 0x153c45e486f8aca 0x1f4e31187d28a9f 0x1e2245ec5511571 0x11e42c647898032)) (q (w 0x29d621d8b9e8b1b 0x230a0e4c62f0391 0x2c44d48c38c3e 0x287e3128a1e9137) (w 0x245a50dc5f11435 0x15bc52349178c3a 0x239631088e4948f 0x28922ecc5d91229))) (q (q (w 0x27fc5d14a258c56 0x27a632489e894fb 0x2592504c6b11411 0x156c4b649658c7e) (w 0x2a1e31c8c0c92db 0x229a3d1c6230f45 0x186c5574ab98aa6 0x2b8e30e8b02955f)) (q (w 0x2e422c7c1f10b1d 0x18f443c4ae58c8a 0x246e48d8b9690f3 0x153a4c0c6391301) (w 0x18f4393454f8c76 0x226e035889a8e4f 0x2aba472c38111c9 0x11e45714aaf8702))))) (q (q (q (q (w 0x163e30d858e95c7 0x25ca48dc6311235 0x5b45654973814e 0x1184236836695e7) (w 0x58431185169607 0x98a590c5510a02 0x5941324b838c32 0x63402f81b29723)) (q (w 0x2db601a8b6c972b 0x13f25cbc3950851 0x3842134b9b87ba 0x19144864b9f87d2) (w 0x1b042d386f49747 0x179c12482470d2a 0xd42c2851104ca 0x1a543628a489753))) (q (q (w 0xd42f283e707d2 0x200c252880e9493 0xa1450d864b0d62 0xebc0c4828f049a) (w 0x206c161859f0a6e 0x17542e98a710c92 0x2a5c41180ed0bae 0xb0c0d28183040e)) (q (w 0x2b2c01c87390c22 0x22d44ff8ac101ae 0x1e022e9c6151402 0x2baa3c0c6590d5a) (w 0x19143074aeb903e 0x3036020818e976f 0x41c082809f1545 0x384212409f806a)))) (q (q (q (w 0x30ce2af87b49837 0x10840708321119d 0x12ba467c03516f6 0x144a257c6ff0e6e) (w 0x119c1fd4b7b8b06 0xd43628b6d06ce 0x11e448283fa986b 0x30ee0f8816a986f)) (q (w 0x1f9261fc5811739 0x31062c088dd91ba 0x5c008801b0039 0x24c427b4c438ed2) (w 0x311614982829263 0x311e10882190b9d 0x2e362f285df1719 0x26a2624c4371821))) (q (q (w 0x1e8a625c2930332 0x7d45234c4d819e 0x307a627c5cb0b9e 0x16143694c1f849a) (w 0xd428b8515070e 0x191c197897098a3 0x2a4e1898a9292e3 0x314e32a84a90d29)) (q (w 0x13d262ac71f064d 0x1b4a62bc61714d2 0x316601a84a90956 0x2e8a344c2470d11) (w 0xe042714c5b8d56 0xd44c34c5d89ca 0x1f6e01a87da930f 0x1ad2468c03511a1)))))) (q (q (q (q (q (w 0xd400446b5806a 0x1ae601a86b88013 0x1b12509c0351425 0xd435d46c5806a) (w 0x1b0601a86c08d77 0x1bda37ac0350de9 0xd437846f7806a 0x1afe01a86be8de3)) (q (w 0x762376c0350dd9 0xd455d41d9806a 0x1b4601a86d09577 0x2b72369c0350da5) (w 0xd45684add806a 0xd601a8aa295a3 0xa022f0c5e11241 0x1b0437a42818ac6))) (q (q (w 0x6642b285449243 0x5843d34aa38a0a 0x64c0f64c5f9006 0x17ec303865d0512) (w 0x19c35a86c88513 0x5a436086de8d93 0x1bc4372818e98c3 0x4400b874e98c7)) (q (w 0x1762632c8150036 0x319e237840104ba 0xfcc32580eb085d 0xe4e1c98b9698d3) (w 0x7125cbc16104c9 0x22e2635c1cb0062 0x54c0ca48b98c0e 0x2d422d810e832b)))) (q (q (q (w 0x98c0138c60821f 0x8041734c6184c2 0xe842e54c6d8416 0x2422637c5a50d2a) (w 0xce42a34c718522 0x1c920cdc6470336 0x23ba639c4a3093e 0x23be141886d0326)) (q (w 0x250623e80d31281 0xd4a60ac6491829 0x31d6189840f005e 0x23fa61ec2911879) (w 0x189c3424c7782c2 0x2a8a63cc5770afa 0x11bc1fe4c7b8c92 0x11bc214882e98fb))) (q (q (w 0x2f6a63fc57708be 0x15ec2bb862d0ac6 0x32062528b7497b7 0x15dc2be86290d09) (w 0x32165ed881e9907 0xcec2924c878ab6 0x15e42a285430372 0x1522644c57b0aee)) (q (w 0x148c29081b90676 0x15dc2bc8c890be2 0x15843d84c898af6 0x15342ad881f1912) (w 0x584292881e9913 0x62419d81b102b2 0x15dc2bc85450a86 0x1afc3864c8b8af6))))) (q (q (q (q (w 0x941fc8ac30432 0x1e8c28c85d10b9a 0xabc50888ed036e 0x18642c087df056a) (w 0x5840db4c8d82c2 0x1c9438d8326991f 0x17c43008a0c9923 0x15f431586849927)) (q (w 0x5845754c958aee 0x9142fc82650a46 0x15dc1bc837506de 0x4f45b34c978af6) (w 0x117c63b8aea96cf 0xdd41b7842918f2 0x211263bc57706f2 0x18b429048458c9e))) (q (q (w 0x32662bd85770622 0x1a1264dc13b1485 0x186441787c70586 0x32762bb857d0c26) (w 0x40a64fc9750e15 0x6241424ca1819e 0x11bc63383fa9947 0xff412e867298cf)) (q (w 0x319c4f583e30ca2 0x127426f83c9078a 0x3194359846f0d52 0x1cbc5d086fe98cf) (w 0x17a461a83d10186 0x1a542c383a10086 0x193c2e7853b0a6e 0x1abc419859f139a)))) (q (q (q (w 0x15e42be8c6709aa 0x15b41bc837506de 0x57c31b882f0fc6 0x1f1c3fd81b1036a) (w 0x18bc31686271946 0x8a42f885f90c22 0x90c04487b10aae 0xb740f381e1103e)) (q (w 0x1b142d08aa098cf 0x17a41f285370a72 0x1f8c44c805f07fe 0x2a8631b85570c2e) (w 0x2e4069826f0f8d 0x1ec418887fb1542 0x564011852905fe 0x15ec2bb81b1036a))) (q (q (w 0x327a550c7b10aae 0x34c44c8b0701e6 0xcf41a583150ff6 0x147416687c70622) (w 0xde41ba836f03c2 0x22643fd451d85fe 0x328c32588091932 0x308c552824d0172)) (q (w 0x78417f851d0a46 0x624141857b0aee 0x29c076870a8a3b 0xa0c0f0817f154a) (w 0x2a7c1e84c9f8312 0x12942558383153f 0x273443c85cf18a6 0x18dc3f1856d0b3e))))))) (q (q (q (q (q (q (w 0x20bc12288ca994b 0x329441986ad1352 0x3c4404828301be 0x155c64f817d0f8e) (w 0x6243d882830112 0x15dc0d4851d0a52 0x1fea044c7b10af6 0xb343e383111942)) (q (w 0x2240db81590a52 0x2a840c4828301be 0x15ec2bb822918ce 0x155c0f381e10486) (w 0xb7416b87b1103e 0x214415589a08113 0x232e32286a08a3b 0x11bc28e89a19066))) (q (q (w 0x14763fd85790afa 0x20bc31384930d05 0xdbc2be84d50a3a 0x2f3228ec57706f2) (w 0x328c29b4aa18af2 0x192c13182450bd6 0x20cc2cf8633160e 0x1f1c22f80d31542)) (q (w 0x15f431382c30d06 0x15dc1bc837506de 0xaac30b86370aae 0xde41b7849898cf) (w 0x173c60386948933 0x2a84419859f0c9e 0xb94633882f0932 0x155c28e8815028a)))) (q (q (q (w 0x27aa28ec7fb0c6e 0x26ac62983fb0052 0x185c3f1856d07c2 0x2c1a4d5c59f0c6e) (w 0x13e422f89ab0876 0xf0c24e83a109f6 0x27342e786950b0e 0x2a84419859f0c9e)) (q (w 0x155c1bc837506de 0x26ae3fd87b10c6e 0x6d429d805f0649 0x2c64369871b0316) (w 0x162414c83c50942 0x1c9c2e786950b0e 0x193c42289cd10a2 0x155c3f1856d0b3e))) (q (q (w 0x31fc4d08c078c6e 0x31e441789ab18ca 0x1fec28e82db05a2 0xdbc2bc857d0452) (w 0x784121837906ea 0x2243d8881f03ce 0x1476188852885b7 0x2686316857b0aee)) (q (w 0x232e2bc857d1195 0x179c1e486bb1655 0x9842e7818d0182 0x7c63281b104be) (w 0xaac3e3817f0916 0x78463c82c30d06 0xde41ba836f0afa 0x155c3f185770ada))))) (q (q (q (q (w 0x18b464e86370f62 0x301a4d5c59f02b2 0x155c34a85cf09ae 0x2cae327859f0c6e) (w 0xf0c603c43d09f5 0x51434a85cf093a 0x3192633c82f0c9e 0x26ac4178c671656)) (q (w 0x268446588330b3e 0xdbc114863705b6 0x784121837906ea 0x1ec440f855703ce) (w 0x162436940898112 0x3b40d1828485b7 0x79c4fa824d1357 0x5843e386450a5a))) (q (q (w 0x20bc2c087b1173a 0xb7404486150d5a 0x2f401a4b2b9196 0x15ac1228c97123a) (w 0x6c41c3864b1946 0x2c840b08b950a2a 0x8a40f487c70302 0x1404284852d03c2)) (q (w 0xde458387b10aa6 0x22430a836f06ea 0xd6418f854e8303 0x1943b483dd0ad6) (w 0x14243d8852d00b6 0xd6659588330112 0x1f1c325824d1945 0x154c0db81b502c2)))) (q (q (q (w 0xd6621d835898cf 0x8a40c0881518ce 0xdd41bc8b070f62 0x31da0c0c08906de) (w 0x32543fd87c7019e 0x1f1a633c5771732 0x6dc0b08c77851e 0x1ec42a9822906b2)) (q (w 0xc7c5b543598112 0x15ac2cf854f10d2 0x2c8417f81b700b6 0x31940f487c702c2) (w 0x1424296822906b2 0x2cac41987b10aa6 0xdbc1ba8379160e 0xa1a0c0c1810112))) (q (q (w 0x6d21acc285170a 0x160445e4b6b80ca 0x10f440a4b858112 0x21444d684770ff6) (w 0x9c413a82ab0172 0x26ac5384c7982b2 0x2b2c41749ab849a 0x31e6126815918f2)) (q (w 0x25e45658c930305 0x17c463c8b85105e 0x14b40f381e11356 0x2cac41981810a12) (w 0x2eac3fd4c798112 0x25e4428845f08fa 0x17c40f38c930556 0xaac5414c7f8bfe)))))) (q (q (q (q (q (w 0x2b2c1388c97905e 0x26ac2f88c7f0306 0x79c0f08c79049a 0x20cc04485090a5a) (w 0x19465249ab9656 0x1ec404485530452 0x2cae0c08b2b1066 0x6dc0c4828301be)) (q (w 0x5842a982290362 0x26ac3e387b10112 0x117c07b86329357 0x320c2148b2b0ff6) (w 0x5840db8b85105e 0x1ec42a985770452 0x26ac16882dd0302 0x2264d58c770112))) (q (q (w 0xbfc3fd8bbb1011 0x26ae14980888303 0x2952595c5691931 0x2e43cb4b858c86) (w 0x139424e8c0a98ef 0x1abc63283cf027a 0xdd41208c431196 0x15e4044836f06f2)) (q (w 0x24d41314c798afa 0xaac4bc87c7018e 0x79c2be8c9d0d0a 0x1b4a49ac82f0aee) (w 0x85c2c18585078e 0x273443486570caa 0x2bac4be86950d36 0xde41ba836f0c4e)))) (q (q (q (w 0x167c31d87e30ada 0x319422f8b6698ff 0x24d416b86b10d16 0x15dc2be822918fe) (w 0xde41ba82411886 0x20bc2cf863b06de 0x31e441980890aaa 0x31941e78868926b)) (q (w 0x90462182290d62 0x167c1b7837906ea 0x31fe63c88330112 0x1aea308c6111939) (w 0x14dc29a87250092 0x1dc03a844b078e 0x47c43485eb0492 0x31c09b82630246))) (q (q (w 0xaac4bc845f0f8e 0x79c2be86850d06 0x20bc3f185770ada 0x328c4be40758c22) (w 0x17c42fc862715d6 0x8a449a8c7f00ea 0xde41ba82411886 0x167c31d89ab06de)) (q (w 0x20cc0448555105e 0x126427c407598f2 0x20542b48c990286 0x16041e183cf103e) (w 0xebc4e68869093a 0x155432786650b3e 0x9046218c791066 0x2241b7837906ea))))) (q (q (q (q (w 0x97a03bc0750452 0x226433689eb0056 0x1bfc39b84ad0c66 0x1fec3e380cf1742) (w 0x207c2b48c990392 0x21a42c08587078e 0x184c26a83af139a 0x15dc2b685550d66)) (q (w 0x193c332859f0fc6 0x1d403b82d71066 0x90462189ab18f2 0xdd41b782290112) (w 0x242c602407586f2 0x6d40db818902c2 0x226063825e80ef 0x20ba08fc6410d41))) (q (q (w 0x122c17f8aeb12da 0x16c3fd835b17b6 0x10840da85e907c2 0x51427e84fb093a) (w 0x1ec4121856107ba 0x150c0c48199063e 0x78411486490a8a 0x2f14404863903ce)) (q (w 0x1d441385790af6 0x7261b7837506f2 0x1f1c64388eb15d5 0x37c3fd8a7117b6) (w 0xc7c3d8842311e2 0x15142a181890332 0xdd41b782290c92 0x47c41984a506f2)))) (q (q (q (w 0x15ec5e288090afa 0x126603a88270af2 0xdd41bc81c918ca 0x37c53841c986de) (w 0x1fec6458a870f8e 0x20540cc843d0f62 0x202432484990a8a 0x15ec114831f178a)) (q (w 0x1d44138c890af2 0x126432485428933 0x1d4413857b0392 0x50c09941c98af2) (w 0x23c609b81048933 0x20ba485c6c518a9 0x24d622f848b11e6 0x15ec2bc86471441))) (q (q (w 0x24224d5c075104e 0x1f1c565828f192e 0x28860d888ed02b2 0x1a143e38c8d105d) (w 0x6244c082d1051e 0x15dc2b682291442 0x1d4413811f1066 0x24b24c0c57d0af2)) (q (w 0x152c496c28d063e 0x2d843fd4c438c92 0x23b43e3863114e2 0x26042fc8c430312) (w 0x159c2b187b115d6 0xde41ba836f0452 0x153431a86490af6 0x209c08f8833094a)))))))) (q (q (q (q (q (q (q (w 0x26062be857900ea 0x2bac0f488ed0f8d 0x6240e087b10ac6 0x8a44c08b071356) (w 0x209c1bc837506de 0x325c172498180ea 0x28843e3828f0c56 0x158c0a28aeb11da)) (q (w 0x1ec40da80650ed2 0xdbc11481890382 0x47c419837906ea 0x15f42bc8075104e) (w 0x26ae4c088150a9a 0x29243fd85831269 0x108c21080e307c2 0x13ec27e8aef093a))) (q (q (w 0xd141a1880915d6 0xdd41b7832f0ac6 0xc7c3f1856d06f2 0x90c0a2854d0c6a) (w 0x20540f381e10452 0x15ec4d5854b1302 0x47c41986110c92 0x15f42bc8075104e)) (q (w 0x7242b381c90f62 0x209a08fc075104e 0x9920e4c0750ace 0x2a1c0b087fb053a) (w 0xd1419e880915d6 0x7243d8832f0ac6 0x93406f87c70c32 0xc7c12285f90c1a)))) (q (q (q (w 0x15e42a58c050506 0xde408f82dd0af6 0x209c324836f06ea 0x11f455d41c980ea) (w 0x16042e885cd0746 0x18c441780b90ff6 0x1f1c484862b04de 0x158c57585d311da)) (q (w 0x6c402f802302b2 0x6240e087b1036a 0xb5c2b682290392 0x47c03a882705ba) (w 0xdbc1ba83790a9a 0x119c2378a9e8383 0x243c0e4c7e30ada 0x16342e885cd0746))) (q (q (w 0x18ac3fd882f0b02 0x19242a2429d8c62 0x209c2bc857b0382 0x1924413433d80ea) (w 0x564291434380ea 0x1f1c12285f9123a 0x2a1c06f8a71050e 0x20242bb8bdb0ff6)) (q (w 0x15e42a1831f178a 0x2e414e43458af6 0x5843e3890904de 0x1dc0d8806502b2) (w 0xd1457586150ab6 0x1ec419e81890686 0x47c16e82d70452 0xde403a88270382))))) (q (q (q (q (w 0x280a03bc36f06ea 0x192408fc5790af6 0x209c0e08077053b 0x25e464a407580ea) (w 0x148203bc82f03ce 0x17ba0e0c5231846 0x19045af42d787d2 0xd0e1fe87fa867b)) (q (w 0x129c26b8a1307f5 0xbe21a2c7e30ada 0x1a0a1b7c03b0152 0xdd62bb857d0c52) (w 0x79c40f88850a45 0xde62bd857703d6 0x2eaa2e9c3eb1891 0x2216245862907d6))) (q (q (w 0x15e42be84bb0d51 0x260630687849213 0xa124d5c4c30d51 0x18bc1bc4a03849a) (w 0x7ec28a4379903e 0xaac6384a2183ee 0x2a1e2fc82849493 0x2d86123824911a1)) (q (w 0x19ba621c0f10859 0x9c2624c65108ce 0x10aa62ac5f10c02 0x106c2f74c79897a) (w 0x320e0678a1e98ff 0x19c2643c5a30da5 0x1b043744c898c9e 0x322e0ac825e8dd3)))) (q (q (q (w 0x1b4a646c1a70a6d 0x160c3694c958532 0xaac42b4c978b0a 0x326609c875090af) (w 0x1c2a64ec03902fd 0xff264fc09d0102 0x91c1304ca19426 0x129c2d58694994b)) (q (w 0x1d461e18750994f 0x17c04c8c9f0d89 0x1d43f1805b00c6 0x584067825e993f) (w 0x38405f81029953 0x58c18285169957 0x6341918988995b 0x32be25583669313))) (q (q (w 0x1c9408080a30d75 0x2ad451480cf123a 0x2a32051c7e30ada 0x23942e84a8d8c52) (w 0x10ec4a848e58b06 0xe7c5c6842092a3 0x117c24583429963 0x58440f86270d06)) (q (w 0x215c2f680c704be 0x18443e38c670556 0x15f433286b100ee 0x4643f243438aee) (w 0x193c2c0866f18cf 0x20541a1882f0c26 0xa644454cb38f62 0xf8c51d4cb58da6)))))) (q (q (q (q (q (w 0x25fc14c866d0da6 0x16242c38bdb0ff6 0x184c3f1856d0ba2 0x1a542d285a7134e) (w 0x32de2b086350c9e 0x7dc0db80650391 0x1f8c2b684670da6 0x46433841c98702)) (q (w 0x32dc2e18cb98cde 0x20bc32786130d2a 0x1ec431a88150686 0x32de4138cb3103e) (w 0x56444c80fb036d 0x1484291880905fe 0x15dc2bc8563178a 0x32ee5ed87fb0af6))) (q (q (w 0x2e8436982af0d11 0x32ec31787c7019e 0x161c2d385a50ff6 0x17442e78bdb0b12) (w 0x184c2b087e30ada 0xd0c4bf882e997b 0x2ff2660c815197f 0x1b5c01480fb019e)) (q (w 0x1b4c35f8b0f1742 0x3282587c7e30ada 0x6d4031805f01f6 0x16243368b0f042e) (w 0x15b434982990b9a 0x2c3e30985610fc6 0x1cdc2f783e10959 0x1c8437f829b0a06)))) (q (q (q (w 0x170c33784430392 0x3304587888b0b4e 0x184c3f1856d15c6 0x209c65e83a10c9e) (w 0x20541a1882f103e 0x1fea14dc5610c6a 0x32dc14d873797b6 0x32cc40f87b1104e)) (q (w 0x20bc5878cc08537 0x2b8e1d088150686 0x26c3998037193d 0x16c032876907a2) (w 0x1fec4d08159036e 0x161c1e183a115c6 0x27341d78869108a 0x193c03a829b0b3e))) (q (q (w 0x18d440a8343105e 0x207c09a87b10ac2 0x11e464a429b9966 0x1714337867108ce) (w 0x15b44d386950b4a 0x193c30986350fc6 0x1b4c0648ba095c7 0x1f8c2b68299161f)) (q (w 0x171408c866e97fb 0x184c4bf8bfd1116 0x8ac1178ae30c9e 0x325640a8343105e) (w 0x202464fc6470501 0x19ba650c5790956 0x325465bc58708f2 0x193c3098ae31942))))) (q (q (q (q (w 0x207c40a8343105e 0x1cdc413822f0456 0x25fa39bc81f104e 0x20bc4bfc61317fa) (w 0x8bc11588150686 0x325652687c697fb 0x14ec2f581a7123a 0x12ac1d288090a6a)) (q (w 0xebc422859f17fa 0x20541a1882f0c9e 0x246a5fec5610c6a 0x29bc147824d04da) (w 0x45c3ed891b8f8e 0x1f8c2b6885108be 0x184c40a87b100ea 0xb2a661c7fb026a))) (q (q (w 0xa64662c6ed0e06 0x2e542b68cc3198f 0x1fec4d087b102b2 0x21142e5858717fa) (w 0xd0c41787370b3e 0x207c2b08635102a 0xa6c117822b1966 0x172465c47378f62)) (q (w 0x193c309829b0e6e 0x1ec440a8343105e 0x113408983fc8537 0x19b414c86d307c6) (w 0x1f8c2b68589197e 0x16942d389a70c26 0xd0c417864f0d2a 0xa640e441138c6a)))) (q (q (q (w 0x158433786710ba2 0x161c08941c98c26 0x1a542d385a50392 0xd0c417864f134e) (w 0x2a3c58741138c6a 0x16242d38cc10cda 0x1f8c2b685d10b9e 0x15841a1882f0c26)) (q (w 0xf420e4c8150226 0x15b4587444d80ca 0x2f41fe47378fc6 0x29bc5098c350f8e) (w 0x85c0da805f0286 0xaac33682990e6e 0x16242e1888b1982 0x1d43f1856d0b02))) (q (q (w 0x20541a1882f0c26 0x11f433747378ac2 0x184c0e48737108b 0x2ad41a1882f0c9e) (w 0x173a0e4c8150226 0x72239bc3a10b4a 0x184c0898737196e 0x20541a1882f0c9e)) (q (w 0x160464241138ac2 0x15b423586d28393 0x41a587c2b90fc6 0xe045874bfd8236) (w 0x19bc33885d10532 0x209c2d385a50392 0x184c4d383af0d2a 0x18d41a1882f0c9e))))))) (q (q (q (q (q (q (w 0x2c3e3fd87b10ac2 0x167c0e4c1c9104d 0x9c063816a990b 0x1cbc2268107036e) (w 0x110c51b86ff0dc2 0x3312659c7e30ada 0x5644d04cb78ada 0xa6465b82170362)) (q (w 0x222c2e78cb310a2 0x16242c3881f190a 0x1fec1a1882f0b02 0xa6c0898b0f0e6e) (w 0x32163d88561102a 0xe0415882b90da5 0x17342e884430b4e 0x1cdc642866f0ce2))) (q (q (w 0x1f8c2b68113161e 0xd0c417864f0c26 0xa6c3d88561102a 0xfec05f8b6c8227) (w 0x17a40c6845f18ae 0x14ec1ee89510876 0x328440488270a6a 0x222c4bf84ab074a)) (q (w 0x16042e28587103e 0x1da40a286130fc6 0x8ac571849d0466 0x18d41a1882f045e) (w 0x184c55a88450ac2 0x20541a1882f0c9e 0x564130891a8e6f 0x110c369829f1342)))) (q (q (q (w 0x1f8c2b6885108be 0x8bc115861300ea 0x1fec1198769028a 0x207c2c3829b0e6e) (w 0x171434a888b0b02 0xd0c417864f0226 0x331c3d88635102a 0x222c117822b0ada)) (q (w 0xd0c41781130b8a 0x2a6248dc7b1102a 0x10dc29d8bc90356 0x3284404882707d6) (w 0x1a5448d84ab074a 0x193c2c085c5103e 0x18d440a8343105e 0x44c39b87fb0ac2))) (q (q (w 0x19ba48dc7b10536 0x20bc327861308d6 0x1c824bfc7b10686 0xa6437a897f08fe) (w 0x8ac3f1856d134e 0x19c43378c6f045e 0xd0c417864f0c26 0x25fe3d885610c6a)) (q (w 0x25fc24e843d177d 0x1cdc3fd891b126a 0x44c1198769028a 0xd0c41786130536) (w 0x27aa089c8150f62 0x19541fd83fd019a 0xf142e186950bca 0x1f8c2b684df0792))))) (q (q (q (q (w 0x209a14dc6170c6a 0x1cde65d83438b3e 0x1f1a48dc2170369 0x24a425281e91952) (w 0x1040d849358a12 0x7e41a2897f836e 0x290c1e48a4713d6 0x2ad449a8929094e)) (q (w 0x1f8c2b681391452 0x28a1a2c6170ac2 0x33c0b0810700be 0x129c25281e90f8e) (w 0x14242c181391252 0x173c39b88928147 0x12842538a470792 0x189c345845f0536))) (q (q (w 0xaac0fd80a3103e 0x1f8c2bb857d068a 0x44a051c82f0ac2 0xa6434443458272) (w 0x1b4c0f48afd0f8e 0x15b425084a7094a 0x1cde30b86350fc6 0xd16089834509c9)) (q (w 0x1cde28485830e6d 0x2e40678ac10f8d 0x139a449c4d90802 0x313c1c388930716) (w 0xd1425084a70e6e 0x8ac11785c50b92 0x158408987e30146 0x1f1a051c82f0f62)))) (q (q (q (w 0x1a544bc85e710ae 0x139422f85c30d16 0x15dc0f3857d09c6 0x20bc09c86290c6a) (w 0x1a745908826868b 0x2c643e38711060e 0x1424577858303d2 0x1fec2b087e30ada)) (q (w 0x1cde2528809093a 0x224e273845f1315 0x7f40fd80b90245 0x135c52384391792) (w 0x1cdc40f88930792 0x129c25081390fc6 0xd14252880907d6 0xa7c42b41238ff6))) (q (q (w 0x1b4c4bc8afd0f8e 0x139c22f838b0d16 0x8ac11785c50b92 0xd1425084a70246) (w 0x28c3fd86290272 0x15dc2b681e70afa 0x1ec408986350fc6 0x31343e340a3905e)) (q (w 0xa0440f812383d2 0x2e1c25288090c8e 0x15842bc89cd104e 0x195432b86d283fb) (w 0xf241e285c70d2a 0xa0631a87e30ada 0x8ac140813909c9 0x48a140c1fd045e)))))) (q (q (q (q (q (w 0x327c41341238a12 0x15842bc85cb0b3e 0xa643448c94868b 0xf242e386d315fa) (w 0x2024091881f068a 0xa0425084a7094a 0x185c0fe822b045e 0x158431a87e30ada)) (q (w 0x25340ad86f68247 0x179c1238a2304be 0x1f1c42b8a1d018e 0x117c34582ab12f2) (w 0x79c2be84e309ca 0x18d43f185770ada 0x48c3fd81390c52 0x2aa440441e7905e))) (q (q (w 0x79c0fec49d094a 0x44c05181230ff6 0x32f41a140a38f62 0x48e2b085cf09ce) (w 0x48c1e78ac50ed1 0x1a3c33286b300ea 0x2144155881f09aa 0x48e2c0846f0536)) (q (w 0x48c11585c51969 0x214414d84a1094e 0x16043f1856d08de 0x722091c5870b12) (w 0x1fec0fe864f075e 0x184c3278a890246 0x28e3d881130146 0x19142bc857d1355)))) (q (q (q (w 0x190c48441139066 0x205405181128247 0x15e42be8c0a8393 0x1274051883303cf) (w 0x1944221866e83fb 0xa6e35688ca8503 0x3d431943439066 0x2e1440443459366)) (q (w 0x15f42378b05068a 0x4e40e4438b8af2 0x13942318a228e6f 0xa6c417476989c6) (w 0x1b12051c0a31066 0x2c523d8c0e101c6 0x28e0e480a30e6e 0x28a0e4c0630d75))) (q (q (w 0x12740f340a383fa 0x194c157867083cf 0x79e0f3883283fb 0x209a39bc5670539) (w 0xa762a68555053a 0xa1a1bac48b06e9 0x1a0c45c82930be2 0x20ec1fe80df08be)) (q (w 0xdd43fd83e1019e 0x1ac403b86110f8e 0x28c2bb857d0c72 0x28a308c82f102a) (w 0x267c080429d853a 0xba442b8135048a 0x1d4149864b05c6 0x1fec06788578146))))) (q (q (w 0x1ac403b83750f8e 0x20543088809105e 0x224e0f986d28c23 0x1cdc41389b50225) (w 0x44e30888150146 0x28c08fc567023d 0x15545e288268c23 0x22e62bd85790a9a)) (q (w 0x3112465c7370145 0x21e429b80df0312 0x209c1d7859f0bc6 0x18d414e80a31196) (w 0x1213 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(22,62871669684270893737582734),(25,1044953874766020741),(26,3099395315889445421062),(39,9076843046387410083975),(58,1925297),(59,140753260421244),(68,4026966052),(79,3099395315890183536646),(81,1925288),(133,1126003273486450835),(135,14161494171),(137,15771369566),(143,135255702692009),(145,140203504967895),(163,5192923331761572794916313897599148),(164,38387748641262869798314016),(165,125908511531156),(166,990910679572062229),(167,531489083768889366),(179,10773132750418941878276),(180,10773348923201055662084),(181,10773348927599370608644),(191,810742502202318980),(192,1058463574404931637),(193,1026915284316102788),(194,1026919682362613892),(195,1026919682631049348),(199,1324083581899038726),(200,1324114368627269638),(202,8634116660276118233255),(205,8560329705974398263431),(209,1035923583082487942),(224,604186074354943536044875022504),(228,14647012054641986838534),(233,21341651007),(236,1806001728584532012),(243,15771615327),(244,1026920227353051177),(254,563013732343963701),(258,810740302977540228),(275,1108007568553951430),(284,7674633757517434462344),(293,1819486138784964626),(303,32988905898004),(307,3318039),(311,846777897163456660),(316,135252279730326),(320,563013732344258651),(321,12349390998),(324,626473528607488220476518711446),(325,46732801212438),(333,17114833131),(334,1925225),(338,9076897086833086128283),(339,563017031415668781),(352,1053946228801650850),(358,134153036538020),(359,633901773896676366566664143020),(363,36876591452319023966339091),(365,2535571103424878000936832075251758),(374,80273342496835),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(387,1459212463857246212),(388,1459221259950268420),(398,1026937276964839556),(402,1468220762757849094),(403,1468229558850871302),(411,8191327264457945694343),(414,140204713033959),(417,16980467838),(418,423388948346871841),(428,9076834013346411167912),(435,15053020595190753755202),(437,923326993851793540),(439,7342691439533838475398),(440,932334193106534532),(442,1153060608600187093),(443,986377388634980484),(444,1058473467928977508),(445,119860593524899),(453,9408897892230290456661),(454,70126110225840184721735812),(457,1153060606586691772),(468,38387453479846891496267846),(470,1139548159779504309),(471,69827176489054),(506,981902380739747986),(512,50583239688212),(515,1777731),(516,1139529467276443853),(519,990910679573102740),(523,77380587534781988810170516),(529,51682885550102),(532,1153060608667254972),(534,999917878962077846),(537,123709488226454),(550,101553310987325458780332041),(586,138553499295956),(588,123709957521550),(589,959375034069352613),(599,311992929976338370547801489474),(600,311992929939422362203222278210),(616,140754603065551),(617,9371954918370892693659),(641,222108194734179),(643,15436906723),(646,302093037177446991626880040997),(653,13221240917),(654,9003074083391570354340),(655,122604070322279),(658,1062977070777794724),(661,1071984270166614182),(676,1071984270166769830),(679,69825901404230),(710,68726255427661),(711,563007134804353069),(712,13429788191944442740780),(715,73752924623204367514050724),(716,130307430383788),(717,138554371571884),(727,13503584176538181550126),(728,1148545463832297679),(732,139654017630414),(733,139654017630382),(734,131407076245678),(735,139654017433774),(745,1139534415213011140),(748,68725651431484),(752,69825297104947),(776,16510705895),(793,50583374045204),(817,1144052860663316666),(820,309522188570411273565680205885),(836,522464290046173237),(838,9408812373322977894598),(845,69826371108926),(846,127008492937429),(847,1153061708313116883),(850,140754603065566),(851,103366442352689),(858,1751936540138848260),(859,522470888793849876),(860,1769950938648330244),(861,1787965337157812228),(862,4612100396326377136148),(863,1751958533056086060),(864,1823994134176776196),(865,139104663273524),(866,1842008532686258180),(867,7748447747163028619411),(868,19948751844240868136501252),(870,3350793),(871,3318029),(872,3173137230899041058820),(873,262470492037476332793191841836),(874,3350807),(876,3219749),(877,3252517),(878,3285285),(880,3350821),(882,3252519),(883,3285287),(884,1328598175166021636),(885,3350823),(886,1769972931565568044),(887,1801471740275482642),(888,1783483730447679532),(889,14352044320389790793794),(890,1819512527466643500),(891,1842030525603495980),(894,3350833),(895,14499618272979467206722),(896,14794766178158820032578),(900,3350847),(901,129202415255684),(903,3219781),(904,3252549),(905,3318085),(907,3187015),(909,3252551),(910,3318087),(912,14942340130748496445506),(913,224307217989731),(914,14610298737421724516418),(915,572025879535558743),(916,80273342496875),(917,756685010740740136),(923,15772475561),(924,1026900988382969956),(926,954843394345042004),(927,1134987379439861884),(931,1143994578694602878),(933,963850593599782998),(934,1035908187637710950),(935,1008886589873487968),(936,114907354505248),(937,9445872477612233072813),(940,127008761233577),(941,1384583),(948,123315045764145496331927584),(951,4612208489316315996180),(953,1071984270167023791),(955,810728206269186100),(957,1053969318747144342),(958,122603935899680),(960,140204712976606),(962,9076811516241478566038),(964,7969952807730374049939),(966,125906632220841),(968,1342316552),(970,522471986157617172),(971,1031445275242807444),(973,73753035317191154398240964),(977,3984965149811403989012),(984,1842020080779714564),(988,9003042556542897651821),(999,4949474988140540958171541778694204),(1001,3984965149812410720297),(1003,3837377668281373466665),(1005,19275956037725488262696618095085256710),(1007,563005482785480745),(1010,68727664844860),(1011,1044962122311188646),(1013,1044962122311188649),(1015,77380587633871626778149068),(1051,463924093772251215),(1052,572025880072405054),(1053,531476438915391510),(1054,4353900032388126875727),(1055,69825297276990),(1056,8523332619641111781512),(1057,9408852908468805959840),(1058,563017031416119381),(1059,1013432525396541492),(1060,51682885394454),(1061,9445881522748330311893),(1062,135252481081510),(1063,9408852906269715611798),(1064,69827377725500),(1065,1112492474201464965),(1066,118211795656837),(1067,1153050711651950612),(1068,138549270642784),(1069,4353927054535982620742),(1070,1148557009576755388),(1071,51682885673030),(1072,12950091770787864870978),(1073,9408979022453115945148),(1074,140204712886453),(1075,140202833838296),(1076,60480052396080),(1077,127005942423702),(1078,140200082030742),(1079,127008962699433),(1080,9076843046387410722982),(1081,1040450275608510614),(1082,572025880072536158),(1083,9076811512942943682710),(1084,572017632124526614),(1085,1153060609606779061),(1086,6510256196),(1087,9003024536647971258573),(1088,572025880072536126),(1089,9445881522748867313852),(1090,9335065929974877429893),(1091,122060287959175),(1092,1139514072368562330),(1093,69827377872958),(1094,9113790554088039424148),(1095,1053944579265732770),(1096,990910679573176468),(1097,2150158270771006118243477641109550),(1098,9002970478057333629075),(1099,12349415559),(1100,47834460618772),(1101,8523422683936004055175),(1102,5192923329947815094563755007525026),(1103,1108004270019068039),(1104,1071984270166769833),(1105,101166815191190),(1106,9076770979995400429718),(1107,4280113056093489889316),(1108,1044936279962443912),(1109,1153060607592603709),(1110,572022030372397118),(1111,9335052421375286984858),(1112,522464290582978580),(1113,69825901346878),(1114,15302557813),(1115,633896030576569881606447734944),(1116,15772344425),(1117,69825968529475),(1118,59380540940324),(1119,140202833264782),(1120,118209849352342),(1121,69827377766453),(1122,68726255484988),(1123,846777896760828064),(1124,1044961022799683748),(1125,1925351),(1126,522463190534496276),(1127,1315888263552598458348155313837068493636288516),(1128,2150190453584585897409895756611588),(1129,623995532908949338447685451972),(1130,9335106447525834768546),(1131,563003286044147789),(1132,9408947493956987699350),(1133,11990861078954968186946),(1134,37783211994028203464687652),(1135,572010484829143110),(1136,76473561146694288360972484),(1137,76473634987712128721838227),(1138,468429892288618544),(1139,9224471042172615540923),(1140,9003074085041039228997),(1141,3837377660034230853670),(1142,454892702644117542),(1143,77077654905416006736560278),(1144,1476534280),(1145,572025879938302044),(1146,522468140014780469),(1147,53332018872373),(1148,1148555905367113890),(1149,53332622442513),(1150,1153024871049322663),(1151,4280059002999135305748),(1152,22542136033297),(1153,10133700628),(1154,4612235521359776161861),(1155,1035926878865449012),(1156,129201139859543),(1157,30830486412040401280090116),(1158,1153061709319946462),(1159,4612208495363965493268),(1160,4612172464368527114300),(1161,1026938924687958057),(1162,563013731270418492),(1163,563000536661000252),(1164,4280027468455894876180),(1165,3837206520499544596488),(1166,46732801359908),(1167,9335097462319832473764),(1168,262463237744553761983627837444),(1169,4280081520999218651204),(1170,135252078305430),(1171,101165807673393),(1172,53332622876704),(1173,6510329948),(1174,9076694398458621837399),(1175,103366442483857),(1176,9445746396616225054880),(1177,1153061709319946478),(1179,9194176534),(1180,8560320698775009263749),(1181,68727664844892),(1182,29139205685253),(1183,563013731270230067),(1184,563013730800468021),(1185,9371909852130196578344),(1186,9224480056518695886995),(1187,522470888928092180),(1188,53332153114677),(1189,9076811516241478590614),(1191,1008885487810977801),(1192,1013430876867526816),(1193,9003056068993060806820),(1194,122609573044256),(1195,8560262142083107954821),(1196,9003024536098215329940),(1197,68727664713781),(1198,4280131071041755045924),(1199,73751264213560905203613829),(1200,68725315903541),(1201,4353927054535982473286),(1202,4058752127208035762198),(1203,77379886360324611362783377),(1204,125356406022196),(1205,17114833134),(1206,68726255534148),(1207,68725181661204),(1208,1040455223679320279),(1209,9076770979995400183955),(1210,118761685827731),(1211,140204511600855),(1212,103915996954748),(1213,1153061709118619873),(1214,4353927054535982620710),(1215,468400752277356551),(1216,9076811516241478312086),(1217,828761847171096613),(1218,139654017376430),(1219,314470321470415540720478142508),(1220,463926292795170823),(1221,125908847091925),(1222,4538430527368699109446),(1223,9445746396616225038496),(1224,9445872500154570481824),(1225,9445746394417134698656),(1226,139653278580841),(1227,60480052568102),(1228,2150158272584579369157601102675972),(1229,4612208493165546078244),(1230,1107986675349635095),(1233,127005942497455),(1234,76473782561664166830186631),(1235,69827377741886),(1236,140200082030758),(1238,68725315903508),(1239,16913170549),(1240,1035944471051493460),(1241,51682885672982),(1242,69827377815646),(1243,77681158607051135227404424),(1244,56631627014151),(1245,140754603122926),(1246,1143993478645424169),(1247,8449437547608159715461),(1248,1108016912322150575),(1249,9445881522744840306863),(1250,138001058799766),(1251,127005942522006),(1252,8560329700476370092167),(1253,12349259815),(1255,1148555360443547759),(1256,999900284091367574),(1257,1031448024491663570),(1258,563007134804705316),(1259,42041784819391696973260029895880982608),(1260,140200082055318),(1261,1071978770998018193),(1262,972895731307823239),(1263,954842291477291049),(1264,1026899886588960809),(1265,9335065929974743187604),(1266,1139539361270186146),(1267,9408979016952805867680),(1268,1153061707843043503),(1269,262473514794756239832709087236),(1270,9261364533069014925476),(1271,77380587570812985120686244),(1272,77380661402821424854696098),(1273,1153060605177274528),(1274,17114243222),(1275,69827176489022),(1276,4058752127208035762214),(1277,138553766936681),(1278,125358553505876),(1279,16913301621),(1280,15302295669),(1281,135252279730342),(1282,57177356402705),(1283,454896551270432809),(1284,9335106467317245296785),(1285,9003002017000365129797),(1286,9002857885867424759941),(1287,1747442840008957956),(1288,4612172464368527310884),(1289,262468981064678267941168398340),(1290,6174711876),(1291,5704515592),(1292,53332018831392),(1293,77380587620352029118365877),(1294,69825498669088),(1295,382843355748802580),(1296,4280113054993776877613),(1297,15053020599039849799746),(1298,633901773084911518939671339176),(1299,752191854459879465),(1300,572010485097603104),(1301,1053944579265675409),(1302,8633923005492946550929),(1303,4685896383670841393178),(1304,495453140394049613),(1305,2751725573),(1306,7181500464),(1307,15053034108739421585474),(1308,7933045805483725848723),(1309,63777849122898),(1310,8523224517305122979973),(1311,63777379336259),(1312,125355130912784),(1314,5704515606),(1315,307042076661112988414421516332),(1316,1098977826223456317),(1317,135254360129714),(1318,1761461),(1319,302093037177446991626880196658),(1320,10805764116),(1321,17114833111),(1322,1148555360443678935),(1323,436900847009046560),(1324,9445872510600199241915),(1325,7674777876553801015436),(1326,139648782286864),(1327,4353900032388126597161),(1328,1108007568621101266),(1329,53332488609824),(1330,1144034165945630846),(1331,140204713099486),(1332,995359295028215828),(1333,1432214508747087918),(1334,1842042074837803054),(1335,103366241157280),(1336,16510263446),(1337,1108007568553975958),(1338,1013430876867518649),(1339,135254830145749),(1340,17114521813),(1341,9371914346387263750270),(1342,16913301571),(1343,138553766772803),(1344,563003285440167968),(1345,69827377799228),(1346,4612154448320481894436),(1347,135256373395622),(1348,563017031416119393),(1349,68727262240860),(1350,1139531666433941652),(1351,68727262117947),(1352,572024230804594735),(1353,7969952820925654245509),(1354,572022030170726447),(1355,1148557009576886460),(1357,46731995906065),(1358,1108004270019068102),(1359,262472305868950137102397882384),(1360,140754603040993),(1361,1108016365720871081),(1362,134153036538004),(1363,522476387627212836),(1365,1135025313731870844),(1366,37783211994028203464949828),(1367,563007134804615245),(1368,4353900032388126400519),(1369,4353900032388327940143),(1370,46731995906053),(1371,4280131071041889673252),(1372,4280108551392136077348),(1373,2353021987840693798823959604543492),(1374,35667149065323536305479750),(1375,35667149065323536439697440),(1376,16980025492),(1377,1459212464192790532),(1378,140750106263697),(1379,9445876983410547736592),(1380,4280131071041889673284),(1381,16980025508),(1382,815241702574899324),(1383,4280113054993441464356),(1384,262470492037476332790708486148),(1385,96114288681861774722940974),(1386,135254360080550),(1387,14429864102),(1388,69826908086366),(1389,572022031244877918),(1390,3431436709216217350150),(1391,35062686146509022329151556),(1392,134702322122836),(1394,77380661294714143345311906),(1395,9445872513900345000045),(1396,4686022498754461556768),(1397,1026940575633997924),(1398,108312969494662),(1399,468429889805295621),(1400,127008023158934),(1401,139100369035433),(1402,14429888662),(1403,76170185763930494244798588),(1404,972895730300346391),(1405,522476387627212868),(1406,572022031244574779),(1407,4949442797771027124376360593703044),(1408,70730204196258027511496836),(1409,123314344747336099095494722),(1410,563003286044188704),(1411,981902380337037398),(1412,140750106304688),(1413,118761685926023),(1414,752158315127275528),(1416,8560329700476840444040),(1417,9445872510601272983739),(1419,122408425186410819356295234),(1420,119688342092277903713206338),(1421,1004420928631717972),(1422,140202162454706),(1423,1107986675349504039),(1424,463926291520200745),(1425,9445786909219312910481),(1426,436899746557460497),(1427,1098981675520925859),(1428,9076798001593969721415),(1429,129207985938601),(1430,9445687830027510120464),(1431,563013732344234075),(1432,9076770979996205965510),(1433,73752444949314404689027219),(1434,972890232742617221),(1435,69823657410009289765077124),(1436,77078245480485820719317014),(1437,7674638264415596716172),(1438,139654017458350),(1439,981901280825409620),(1440,1468220762757849127),(1441,6604483882421530148946),(1442,7674638256168252850309),(1443,1107986675349708969),(1444,55531511914501),(1445,981902380739747991),(1446,12349390871),(1447,12348350487),(1448,9445746397715736682656),(1449,1153045214162182304),(1450,1139534413132374176),(1451,572008835561725974),(1452,9335065929974743072916),(1453,8744279165676620128324),(1454,125355600715816),(1455,140204713099502),(1456,2150190453584401461496005454520324),(1457,88517196365909),(1458,486445940870610961),(1459,6510313489),(1460,51682885648406),(1461,468400752277372945),(1462,30225949706249592599789572),(1463,121506840191070),(1464,69826236964912),(1465,17114833118),(1466,572025878461734974),(1467,92369111253032),(1468,9076770979996407218326),(1469,4280113054993777008708),(1470,68010194880076613185478804),(1471,7859128219301800099880),(1472,131407076384942),(1473,32988906012692),(1476,97314161918056),(1477,74355727109851922008408104),(1478,69825297277007),(1479,77380661434358717813817517),(1480,4280099517803394138117),(1481,53198824209243672341971077),(1482,468430988847120391),(1483,4280099517803394310164),(1484,9445872506202488479932),(1485,9445746396616224669841),(1486,522476937315917860),(1487,64877025083411),(1488,522469789684899860),(1489,140754603188446),(1490,5704802357),(1491,139654017433777),(1492,11601985148189886352950625780153135587994177159172),(1493,9003002018649834406021),(1494,6509740052),(1495,6510256150),(1496,6510313552),(1497,3557031958),(1498,6509994006),(1499,9408965511654300860594),(1500,936845489248239752),(1501,47834460618805),(1502,7248584771),(1503,8302034753247350358161),(1504,55529833930793),(1505,69825498636355),(1507,5839020054),(1509,70126147096801536703266948),(1510,140754603065569),(1511,68727261798450),(1512,1062977070777933988),(1513,9076770979996205965462),(1514,9002984002601856114836),(1515,9076798002144061571207),(1516,9445746396616224137297),(1517,129208120287445),(1518,139102651064525),(1519,6510329873),(1520,69218973125759544209850500),(1521,118761685901447),(1522,14831853662),(1523,14227628085),(1524,8302034753247350726816),(1525,69827377815614),(1526,9445881507354093682848),(1527,22542136016913),(1528,1031445275444158612),(1529,9003056070092773687460),(1530,8302025743848535875744),(1531,140754602827983),(1532,4990022473165680938140083596443780),(1533,9445872510601273245907),(1534,51131384594440),(1535,9076798003793396162710),(1536,140204712927447),(1537,8560329682881567031432),(1538,127005942497446),(1539,9445746397715535364256),(1540,118209446723734),(1541,140204511707358),(1542,1324083581899038729),(1543,135254091694230),(1544,9335065929974743187652),(1545,1148557009039925461),(1546,1040432680939102358),(1547,806208109000695828),(1548,1031425481885646996),(1549,531476438915366931),(1550,140199679279254),(1551,1098981675319500948),(1552,125906229469332),(1553,887308094182588581),(1554,727944410248868925175312482310),(1555,127008962560169),(1556,1053966022494265479),(1557,6789194545579406041221),(1558,4612208486565254938669),(1559,16040902799),(1560,1468229559052197894),(1561,1144006672785416293),(1562,1393954483540714657378122416727341194811588612),(1563,4612235521359306440781),(1564,8389320789),(1565,10773348927599706152964),(1566,959366238378991749),(1567,563013732008763428),(1568,4612208493165546012708),(1569,122060287959238),(1570,11342758038),(1571,57179973738535),(1572,563013732344225877),(1573,140203236147369),(1574,3984965149813551570985),(1575,2515291169097210980392989583048770),(1576,157908632631880289472034510006674132418596),(1577,572022031244812375),(1578,1112492474403037348),(1580,2576128491667288936085707345477676),(1581,140204712927454),(1582,53332622811168),(1583,8412679160296561352741),(1584,19275834343267866352692088810019897350),(1585,32038674249289998237229062),(1586,1008926177124515936),(1587,563017030409363489),(1588,122060287959187),(1589,8560118009301034123397),(1590,140753394573472),(1591,4686022498755199959119),(1592,1098981675319500964),(1593,119687567288493311217205314),(1594,8117540287063663362181),(1595,1031445275242807317),(1596,9076811512942943682758),(1597,130857387729065),(1598,4612208489316181753876),(1599,302093037177397448732779798578),(1600,572025878663061566),(1601,46733808074805),(1603,2251609940426824538008949281472556),(1604,572025879938302012),(1605,90713736257556),(1606,292187098568775839151062065189),(1607,3837377660034230853640),(1608,262474119257666047147430658054),(1609,1112492474403037317),(1611,269902968825080357342314709038),(1612,8389402704),(1613,53332018855953),(1614,810742502202318997),(1615,130857387729111),(1617,135252279705639),(1618,522450546083668004),(1619,4686022498754864357455),(1621,47834460217352),(1622,35062686146509021791985669),(1623,1010197459362780703868869771330),(1624,4686004471161141469263),(1634,477416199010238508),(1635,477416199211565100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753783,get4 s2753783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173c49ac1f50b95 0x318c0c786eb1446 0x14dc29a82170092 0x167c2f186550cae) (w 0x192c3088827075e 0x15b431a89091012 0x1bae05181a50fc6 0x2262484c113053a)) (q (w 0x25ac419494d85fe 0x242641785791212 0xd0a4cfc46d0da5 0x20bc46588271166) (w 0x1bac08943439212 0x2b0c46b83068dd7 0x14045ce896d0056 0x1c3c595881f0b02))) (q (q (w 0x1cdc41381d30e06 0xd0c08987fb0c26 0x1bac419838b0146 0x2c120e9c1130686) (w 0x44a1c5c46f068a 0x118c4cc46eb8272 0x138c2728c5d157e 0x2e744b6802b0dd6)) (q (w 0x2cac40f85810a02 0x232c413838b0ff6 0x1f8c2b688090c72 0xd0c08986130146) (w 0x269c419864514aa 0xd0c2bc857d03a6 0x74e23b892a8227 0xba2089c29d0225)))) (q (q (q (w 0x4d4358829d8526 0x1b121a1c0a300ea 0x41c07080e3004a 0x12a41b383430202) (w 0x44c3f1856d0956 0xd0e1c28815105e 0xd0c41986ab1541 0x18cc41788150192)) (q (w 0xdd21a1c0c91132 0x20bc1a187fb0d62 0x4dc0334343902a 0x1dc42b87c686eb) (w 0xd0c40480c90d62 0x1c2a03bc815105e 0x22143258c6917ae 0x1dc3fd843707d6))) (q (q (w 0x44c24e83431012 0x79a03bc815105e 0x2ca429d41e7894a 0x167c14381890c1a) (w 0x184441380f1188a 0x2024419864b0c6a 0x28c0f382930536 0x1dc4178113093a)) (q (w 0xa6e23a84e680ef 0x79c08943438792 0x1f1c45c818083cf 0xde43138bdb0a42) (w 0x15542ad8827103e 0x15dc41780770a9a 0x13e203bc0a30af6 0x30e403b418187ba))))) (q (q (q (q (w 0x564620456d9012 0x308413a82ab103e 0x28c148824d183e 0x1c2a308c0770c26) (w 0x184461e80d70eb6 0x1fec31880a3049a 0xb822b6c7c70ada 0xe042e542c98592)) (q (w 0x20ca1c0c5870cde 0x50c16446119816 0x1d40f581e10526 0x1dc40a86650146) (w 0x249203ac56d04b2 0x786051864b01e2 0x3c44a541eb80ea 0x7ac4ad87c68593))) (q (q (w 0xb220f5c0770c9e 0x44c24e82c98c96 0x1d40f587fb102a 0x7ac091883283d7) (w 0x202203ac81500ea 0x1d408984a503c2 0x7860f380748247 0x78440486430d51)) (q (w 0x15e42be81231066 0x1da091c113093a 0x15e42be86111186 0x1f1c03a8113093a) (w 0x17c447440758246 0x1fec067811f1132 0x1f1c45c8bdb1012 0x156c413881f06f2)))) (q (q (q (w 0x15dc03a854d0aaa 0x27da03ac0a30af6 0x30da03bc59f131a 0x192414640a387c2) (w 0x97c0ad87da8227 0xd2419f8524823f 0x7860c4853a8247 0x14da0f3c6191281)) (q (w 0x167c1d781eb8bc6 0xd262398b24867f 0xde610b821b0a6d 0x137a2b6c3c306a5) (w 0xe9c2e7457788e2 0x1c6461883270af3 0x108407080e30d72 0x40a2bdc3e11076))) (q (q (w 0x6d22bec05f01c6 0xc9c02186118092 0x1c6423486fe8d57 0x28d41f084210d56) (w 0x1bac1cf85788dd7 0x173a2bcc3e10842 0x1eca375c3ab0742 0x130c62d470b935a)) (q (w 0x1b1419184268e1f 0x2b7c1fd47378f62 0x1bbc2f747c78602 0x2af2377c57503ae) (w 0x21d23f1c8cf0642 0x1fee2558421074e 0x1aec37787e30e49 0x251a004c3e10012)))))) (q (q (q (q (q (w 0x15cc37747e38c2e 0x15ae2b583548ddf 0xf84404c46907f9 0x1f1c00480c90c2e) (w 0x18e430b8501195a 0x38c070825907c2 0x192453848159366 0xb0c42e882b103f)) (q (w 0x18e434a48278c56 0xb2c54a857a905f 0x20bc32b86390d36 0xff422f80df104e) (w 0x242c1d386b90e06 0x38c30b83ff060a 0x108440a89b301c2 0x20a22bdc3e10c72))) (q (q (w 0x20be4d6881f903e 0x20544d980df0af6 0x6dc10881908af7 0x3242bd48158366) (w 0x15ae1ee856a8af7 0x2b04565803901b9 0x205a42bc3f71067 0x215c4b7876b0ad6)) (q (w 0x16c032831f09b2 0x38465584270202 0x2e8417f8009013a 0x96431c83fd07fe) (w 0x2624296857b0a12 0xf8428087c7195a 0x2c0a2b5c0c90c2e 0x136425181010f62)))) (q (q (q (w 0x215e1f0861707fa 0x1ec4362805f0205 0x109c00383269173 0x1bfc3d888b90e32) (w 0x564565400786ce 0x37c41348c3954e 0x1c1d284ab084e 0x117c5d086391186)) (q (w 0xffc18283fd070a 0x20ba413c61707c2 0x18e41d2842701be 0x26b4416482f87c2) (w 0x230c41780069187 0x2e841c28305104e 0x18e430b83fd07fe 0x1240d9400787c2))) (q (q (w 0x15ac0648006904f 0xf8430b8a3f0af6 0x1ea41d687b2800f 0x2458184670ad7) (w 0xffc22f83050f62 0x1e8412c83e107fa 0x17ec07180e10f5e 0x29c432487ad0a02)) (q (w 0xc843e380c901be 0x29c432487ad0a02 0x185c4d9842101be 0x2600383e10c72) (w 0x15ee16186b11449 0xc1442b87a90e16 0x185c1fe83ff08be 0x1ebc3d0850907c2))))) (q (q (q (q (w 0x3240048007051e 0x2631c8c52800f 0x38c3e3c0e116d9 0xe14210882f85e2) (w 0x1a2c32686949187 0x235e32986709197 0x5ac0da81cf0321 0x29ba474c8151876)) (q (w 0xa3c14149098586 0xac0d981891283 0xffc4618947804a 0x26cc06f861707fa) (w 0x1c06483e10c72 0x256e1778b6c9297 0x37c4a3899981c2 0xffc1c2857d000e))) (q (q (w 0x251e1f0861707fa 0x1c4439883d10b95 0x27ac184856f0ae2 0xe94031806509b2) (w 0x251c21381030202 0xffc5d082ef070a 0xf8431c861707fa 0x1cc6064894b000e)) (q (w 0x27aa4a3c02516d9 0x109c08183a5004a 0x268601281069297 0xffc1fe885709b2) (w 0x252a42bc61707c2 0xffc1c2883b1742 0x15aa41dc3e107fa 0x9e4238896f0bf6)))) (q (q (q (w 0x117c41d80df051e 0xf8431c861707fa 0x1cc400387af0f42 0x21b43e540078192) (w 0x1efc38787ca84f3 0x46412f456b8f92 0x26ae00d87768e63 0x1a6c34a8a9514d5)) (q (w 0xd9c61883a70b9e 0x1f142b58469119e 0x1ae438187b10e3e 0xbc44d980e101c6) (w 0xff41c286390842 0x273630b83e107fe 0x11a411588cf0af1 0x15bc0fd82470dea))) (q (q (w 0x31340b0891d04be 0xbc407086c1139a 0x26cc07186390842 0x185c1fe83ff070a) (w 0x26cc31c88c307c2 0xf8430b83fd07fe 0x86c1654579935a 0x15e606485789187)) (q (w 0xef404084b71355 0x164c1ee802d09f2 0x5fc09b89ef0eae 0x1f2435882e7058a) (w 0x1d409a87bf0f82 0x8a422f8731077b 0xc1401581b7135a 0x2ad41fe83ff05fe))))))) (q (q (q (q (q (q (w 0x15e400f80cd00c6 0x15e600383e10c2e 0x15f43e289991295 0x15f43e3499985de) (w 0xff41ff838505de 0x9242f747c787c2 0x20ec4a385750ae6 0x15f44cc87c70206)) (q (w 0xffc1c282ef1742 0x15aa3e3c3e107fa 0x26663e287b1195e 0x19409a81810ead) (w 0x1ac44cc81030202 0x2e8424e87bf0f92 0xffc1c282ef08be 0x266630b83e107fa))) (q (q (w 0x1bd41b3822b0dd5 0x91c51088b90d82 0x142c48e825f0492 0x266462681610ade) (w 0xe141778ba10afa 0x1f1c1f083fd07fe 0x1c4d686170c72 0x1b04125450b8af2)) (q (w 0x142e064850a8497 0x2ad400f89ad0779 0xc141fe82ff08be 0xffc01581b70452) (w 0x1c30b83e1019a 0x20521dec50b00c6 0x1bb41d586e30a6a 0x6cc0db82110da6)))) (q (q (q (w 0x14d408988248f8f 0x91c0f987c70ae2 0x247412f82450bd6 0x6cc0db8189077a) (w 0xe1401580df083e 0xff41ff8ba10206 0x1400080cd00c6 0x18e430b85790a16)) (q (w 0x185c35b400587c2 0xd9c1cf84e48227 0x3343e280f50f62 0x18e421082f10fc6) (w 0x248a1dec9b307c2 0x185c52b83bd0602 0xf844d987e301ea 0x13841bf8b6c877b))) (q (q (w 0x23a41908b0307f6 0x1b0437186df077a 0x3d407b87b10d72 0x185c3e287e3019a) (w 0xbc44d980e301c2 0x23dc1f086390842 0x32442b40f787c2 0x1c07b87b70f8a)) (q (w 0xf8400288f7000a 0x3de1c2882e800b 0x143cf80cf1011 0xef630b800707c2) (w 0x30c41d38ba90b95 0x1ebc1de88cf06ce 0x18e421083fd070a 0xc143d8871f01c6))))) (q (q (q (q (w 0xf843cf80cf07fe 0x1e8400389b30c2e 0x1c3c38543bd800a 0x1e7c06783bd0f6a) (w 0xef600280070f52 0x41c07b802b0e61 0x38407183bd128e 0x1e8431c89b30842)) (q (w 0x33c1fe83ff070a 0x1c1f086170f3e 0x10c1ba40f7800a 0x1ec421381030202) (w 0x18e425583670d9a 0xc145d083fd070a 0x185c1f080cf07fe 0x1914533870a86eb))) (q (q (w 0x1ebc3d083750f6a 0x14003879f019e 0x24f21dec0f7093a 0x1ec4012802b0e62) (w 0x142e06787a109c3 0x180c1ec834d11a5 0x1a8c27b84f90be6 0x1ed435786450e1e)) (q (w 0x50c28583670956 0x2e841de883b0f56 0x18e43d480f7093a 0xbfc22f87af0f42) (w 0x33c1fe83ff070a 0xf8430b80050f3e 0x1e7c4a48075000e 0xb2a003c005000e)))) (q (q (q (w 0x3de10d83670e12 0xc221dec23307a1 0xbaa27cc6df0e26 0x1b4a175c2c30d62) (w 0x3242285c3210316 0x272c19f4579874e 0x1c2e0d085468dbf 0x9e0108027036d)) (q (w 0x1cc62ba85730bdd 0x1f1e1cf83a70b95 0x1a6202cc08100b1 0x208a3f1c6570532) (w 0x24ca404c80f0e1e 0x8ac378482f8c8a 0x119c39248b9845e 0xabc65248cf88f2))) (q (q (w 0xef61de85ca91d3 0xff41ff838516d9 0x1efc43288169247 0x179c33749999032) (w 0x20d456087ca9357 0x273632d8a64935b 0x6ca413c043104d 0x209c2138045007e)) (q (w 0x27de5d18818904f 0x14a4102c0370409 0x290e3588818947f 0x29560aa81530509) (w 0x97a521c6ad1485 0x1a8a52bc15b0566 0x2b2c3df4a678c8a 0x27da54cc81714d7)))))) (q (q (q (q (q (w 0x128c25588171486 0x2e8c3e549f7893a 0x2aa630185209543 0x2a863e586ad1541) (w 0x151a55ec59502fd 0x1d40f64adf8ac6 0x22de03a88b683db 0x234a3bdc0750ef5)) (q (w 0x1d416048d380ea 0x279603a89e48583 0x259a46ac07511a9 0x1d4008496780ea) (w 0x227603a889c8023 0x5a515c0751455 0x1d400d401780ea 0x2b8e03a8b228037))) (q (q (w 0x2c024f3c07513cd 0x1d45164b0180ea 0x282603a8a08945b 0x30a2447c075111d) (w 0x1d40ca4b0380ea 0x23be03a88ee832b 0x1f0a03ac0750511 0x20b2144c7cb0f02)) (q (w 0x7e40b547819516 0x16bc11585d082d7 0x11bc31945af8b96 0x2c560088776961f) (w 0x19da591c0ed0505 0x260e2c08a111306 0x19c2333c667149d 0x11f433b4a4f8bce)))) (q (q (q (w 0x2a843e44b258c2e 0x4400d873e9543 0x2ca61ec83d31606 0x4400d80170e99) (w 0x160d280049657 0x28ea5c2c56706a1 0x223a51dc61707c2 0x1abc17482e50576)) (q (w 0x185c47a87ca970f 0x6c00b8b149753 0x1f3e17f87ce962b 0x223a5e2c14305c9) (w 0x6c3954bc9857a 0x19740a34bd78022 0x1d4c447889d0f1a 0x18ac16182eb046e))) (q (q (w 0xaf444782e8828f 0x17c444642eb85ca 0x94c09282a8911b 0x30925edc8ef03da) (w 0x179c1304ab19562 0x30861488006983f 0x1f225f9c56517e5 0x33c3df4c2581a6)) (q (w 0x307e60f86729853 0x28ea61bc0cf0f81 0x1e645c34c3b88e2 0x27e44084b8790ca) (w 0xeac14281890332 0x1f5432284af074a 0x93451d844308f6 0x30ec00287a91842))))) (q (q (q (q (w 0x310606f886c93f3 0x2e1c12681350202 0x30e40038c210192 0x27e651d845f13f2) (w 0x15aa5c3c199185d 0x27e461d8c4d9872 0x1f544fb84ae93f3 0x30ec61483ff070a)) (q (w 0x28ec221861707c2 0x27de61c89f904b2 0x30ee3d9875b0e7d 0x311445f8b870d49) (w 0x109c06f88bf8d5e 0xf845d284af074a 0x1354221849d0c72 0x11ec4fc800713ee))) (q (q (w 0x1c3c3d949f79476 0x2e1e5b987b293f3 0x314e317817518e1 0xeb403a80a71065) (w 0x26b457984711032 0x1e7422f83f70f96 0xa724d6c293106a 0xa765e281431792)) (q (w 0x33c42b88191486 0x1ed451d8293135a 0x20d43ce87ed000a 0x138a42bc9f71872) (w 0xd1642b8471068a 0xb8c11b823d17b5 0x27de30b88f4935b 0x13942b6c05b0ad9)))) (q (q (q (w 0x37c4fa4bc9820e 0x26cc06f89d897b7 0x178c0514c5790ae 0xc844cb8537186a) (w 0x1ddc3e1859d003e 0x6240cb81990d52 0x181c12a84c30506 0x3842b582790842)) (q (w 0x19144d980df01c6 0xf8462b87b70f7e 0xd1442b86390c2e 0x308462640a3800e) (w 0x2162051c3450146 0x217417086bb119e 0x99419082ab0056 0x9142fc88111706))) (q (q (w 0x23bc4368199047a 0x1ea43ea8293188a 0x27dc22f8787000a 0x233e30b83e107fe) (w 0x203a477c02b1245 0x108261ac811184e 0x37c07180e1119e 0x18e41f08c291366)) (q (w 0xd14051825910ae 0x37c26188be8147 0x28c00388571366 0xd1600b8bd68147) (w 0x6f40ba81730719 0x311418f8acd037e 0x26cc06f84210716 0x1ed431c83e107ee)))))))) (q (q (q (q (q (q (q (w 0x11c45d441bd800a 0xfdc40c843f037a 0x28c42b83e10832 0x9c40dc8a6e837b) (w 0x24940c985f10582 0x26cc06f8c450286 0xa4c3ce87cb049a 0x6f44b080050f6a)) (q (w 0x2f120dfc0a310ae 0x6fc41a8a4313ca 0x26cc06f8c450326 0x215c14981bd09aa) (w 0x28c3ce80050f6a 0x6f61268c148147 0xd9a0dfc60b0fd5 0x28a462e87b1073e))) (q (q (w 0x129407a80cd09ca 0x237c25289b305e2 0xf8435b83e10146 0x1d643a6438b8c2e) (w 0x10fe0cc8c04871b 0x51a35bcac110b1 0x2b0440b41478d62 0xa1c0738c3a8eb3)) (q (w 0x22340b98b55049a 0x257c61d485784de 0x250414280e70be2 0xb0c4bc8193049a) (w 0x1435b875910ae 0xaa40c981ec8d6f 0x29c0548075188a 0xfdc1268af31066)))) (q (q (q (w 0x2164161862b164e 0x223c054888890af 0x242416181730e9e 0x205c54c875b049a) (w 0x324c65148898f0e 0x2742cf80dd132e 0x109c02e86c51922 0xd9c09b87b101fe)) (q (w 0x1dac1ff88e5060a 0x208453782290482 0xf841fb81470fd2 0x12ac25486390c2e) (w 0x276629824d0146 0x22360a88acb0f31 0x250461580a71875 0xaec4bc888f0326))) (q (q (w 0x22244468147013a 0x32435b8857000a 0x276003838b1872 0x1f2414ec6b10539) (w 0x2743ba87bf0577 0xa4c61c838b000e 0x14c4281409d800e 0x235c14f86670bde)) (q (w 0x140e32786950fc6 0x1a541d382ef01ed 0x140c1f086390842 0x1a5417783a70e42) (w 0x11e423383ff0842 0xf8432789a70c66 0x3de05186390c2e 0x207c6228189067d))))) (q (q (q (q (w 0x22340a389b301be 0x18e435b88571112 0x1c14a838b0146 0x51e04e80c901ee) (w 0xa4c06480f70575 0x2740a387750f7e 0x1d3a04ec0070716 0xe3207bc0e701da)) (q (w 0x169c34b414785fa 0x309c4c28aa28577 0x2eec04e438b8c92 0x140e0a98c44871b) (w 0x20ea298c5a70b99 0x18e430b837509c2 0xd9c1fc809d000a 0x28c25584a9070a))) (q (q (w 0xdd651d838d05de 0x33121fcc21714d9 0x1a6c54a81f50cae 0xe9c3e385cf0d2a) (w 0xa4c36f8c91073e 0x37c210804708d2 0x28c31c83e11366 0xe341c282ef06ea)) (q (w 0x31ac0c381c48147 0xdd60b48264830f 0x27da1c6c6e50e49 0x1c04e80a307c2) (w 0x39c0de8824800f 0x7c0c787290a6e 0x75c377824b0dce 0x1f842b9857103aa)))) (q (q (q (w 0x209204ec7c50f5e 0xc7c191881d184e 0x38c0b38427154e 0x1bbc04e86dd0002) (w 0x20b204ec7af03a2 0x2fc319847d053a 0x12944098897013a 0x185c1f085ef0d2a)) (q (w 0x15c42ba87930c72 0x308400287af0ae6 0x209204ec0070f8a 0x15c40c481990a6e) (w 0x18e414280a38ae6 0x20c432280050f5e 0x1f14610824d013a 0x6f6069809d800e))) (q (q (w 0x40c60680250dd1 0x37c29a85370646 0x7546028283104a 0x28c3f085730ae2) (w 0x6f41ff86390f5e 0x17bc12280050492 0x18e404e85730aea 0xa4c00383e10c2e)) (q (w 0x1600380050f5e 0x247a003c9850a89 0x167c4c6409d82e2 0x74635d8c72837b) (w 0x7b2270ca910a61 0x5b40f64633841e 0x93e139826f049e 0xb6a333c61d18f9)))))) (q (q (q (q (q (w 0xdac2cc42db8b0e 0x1b7622784928d6f 0x2c52377c17518a9 0x1aa23f0c485091a) (w 0x149240fc133185e 0x215e2b48177062a 0x149a444c02b143d 0xc5444bc5f10bfa)) (q (w 0x3b439f48bf82ee 0x159460148cf81ce 0x11e423386d291af 0x11e628783fe88cf) (w 0x2e02287c84d111d 0x26a453389bb0326 0x1a62472c5f90be6 0xac1ff491f8bc6))) (q (q (w 0x249631282651246 0x300a4afc08303d9 0x15a445f49618ace 0x18603087b0917f) (w 0x23be50f88ef04bd 0x164c1868aa90d05 0x1894477498d8c4e 0xbac32c89ac91df)) (q (w 0x180405b49a78526 0x38c1918964816f 0x109406f86de8c03 0xeec48646df8c7a) (w 0x28924d6c6590d42 0x13c616189f309e2 0x2272480c13d1201 0x8ec11f865d059e)))) (q (q (q (w 0xb9a167c2e71456 0x4f45f749f79456 0x6dc37288b89477 0xaf45154a6d902a) (w 0xba609f82e505d2 0x22ae12f88ab0f45 0x5fa54ac2230b79 0x2af42934aa38406)) (q (w 0x149a554c6270a42 0xb8a55ec31502fa 0x15845ae4acd846e 0xbfc645852696ab) (w 0x22a444781ca96bb 0x2e062b087ac9153 0x1ed25d4cc331045 0x15843b84bbb8ac2))) (q (q (w 0x4417b8aa8978b 0x26b422780170036 0x220c1cb8bc5121a 0x14145dd864110ba) (w 0x2f5e2a68b550c4e 0xcf64f285b30679 0x2f5e5eb8bbb178a 0x1e7a2d9c5b30a89)) (q (w 0x6540e24c038ac2 0x1e340ba809d111e 0x5dc5f9478d8a0a 0x15843d74c0d862a) (w 0x308610f85bc982b 0x151a615c21f0ee5 0x93421f4c33800e 0x1943c84c3b852a))))) (q (q (q (q (w 0xa76149829c989b 0x228a62ac5e3075d 0x1a5262bc2eb14a2 0x237c18184610af2) (w 0x249449183fd0bce 0x18e41f08ba51132 0xbc442f43038c2e 0x15e6071811e88c3)) (q (w 0x1242fcbd71701 0x7c5b649238ac2 0x2aa41c280e301c2 0x226417f83fd1366) (w 0x1eac5c080cf0a0a 0x185c1f087a10f3e 0xe2a5ebc0050a9a 0x1f0c1498acd959a))) (q (q (w 0x2db262dc0cf186e 0xff24d0c8991342 0x185c1f089a108f6 0x2d5c4d0c0e301c2) (w 0x118414982eb026a 0x15543478bd718b6 0x2e2a230c0050ab6 0xa3c560824d157a)) (q (w 0x1eac5c085050c92 0x206a5abc62b0a9a 0x11845ab8c531876 0x1186002855b0aaa) (w 0x1dc43c7838b0f15 0x15542ad846103c6 0x118649180050d1e 0x20ac62d8a5110d5)))) (q (q (q (w 0x217c4d3829305d6 0x217e002855b0aaa 0x15344ca878d1055 0x2d5c4d3878d852a) (w 0x142ad855510be 0x183c22883f490bf 0x196432086270d0e 0x55c3ce878f0f16)) (q (w 0x156c42f801902aa 0x10641fb84610aaa 0x2272228c923000a 0x50c1738c2b14d2) (w 0x1eac5c087a90c4e 0x402230c54d0c2e 0x4d444c82ef1342 0x324230829305d6))) (q (q (w 0x1144252892307c2 0x1186002855b0aaa 0x1e3c324829314a9 0x149a42fc0050aa2) (w 0x217c3c58627129a 0x544002854d0192 0x25363b8885f82ae 0x1ed2230c92308c2)) (q (w 0x12744918665170e 0x124d0c46108a2 0x2b344154b6d8ab6 0x15544d38293132a) (w 0x26864d08461000a 0x12744d08b730f39 0x1e32228c46108a2 0x14245aa44618aaa))))))) (q (q (q (q (q (q (w 0xa4c0c981868f1b 0x1534284878d111e 0x14145ae4187800a 0x189c2aa87ad1132) (w 0x142a6879f0f56 0x1e341498c568f1b 0xb1415589e5030e 0x253416180c9057a)) (q (w 0x26a20c3c4511246 0x12945eb44518526 0x2d543d485090aaa 0xa123c6c923000a) (w 0x66419982f904aa 0x1f0c6068c270c92 0x25362aa86270526 0x30d24d0c0cf186e))) (q (q (w 0x179c34a852f0606 0x38c070831f124a 0xf844d9842115b2 0xc0e31c8ba5000a) (w 0x155406f886b1021 0x12a4409894b0526 0xff41c28303094a 0x18e41f08ba51132)) (q (w 0x25a2181c617000a 0x144d08303129a 0x1e345b6885f0f1a 0x2d5a181c1870d62) (w 0x155440d452f8aaa 0x14bc6298c3b0f1b 0x14181892316da 0x21ac06f883a90bf)))) (q (q (q (w 0x20ac3e580cf0526 0x1fb42aa855b08c2 0x18e45dd879d1062 0x61c3568617000a) (w 0xc0c161885e830f 0x83c08f4187830e 0x7b40ca85b28607 0xc3447044618c82)) (q (w 0x180c04e80748b67 0x154e2a98ab680eb 0x7060e081ff0a45 0x13ca41dc5bd1265) (w 0x2e8a42fc3d30982 0xf145234899893a 0x24ce282881091c3 0x4124a5c383148d))) (q (q (w 0x2644423494d80be 0x15fc298484789ee 0x2d4c3f088469343 0x26ce3748190908f) (w 0x1dca55bc3910fdd 0x165453281ed0b6a 0x10a432d865d0b26 0x20ea2dac79d0d0e)) (q (w 0x2adc3414773935a 0x2ade10185289077 0x982566c5a1190d 0x116c1fa426182b6) (w 0x94c47382a9016a 0x116e21d8970816b 0x22124b8c24d1879 0xe1456e4885886e))))) (q (q (q (q (w 0x25ee357897a95bb 0x23ca5a9c63510e9 0x18bc55e48f38c26 0x284e1798a12957b) (w 0x1a225abc6231721 0xbc448546898c4a 0x251e17889469217 0xa9a5aec6211959)) (q (w 0x18ec65342a78c3e 0x266e30d899a9723 0x93a175c29305d5 0x187c616424f964e) (w 0x23fe31288fe97af 0x32424f5c2ef13d5 0xa4c4724c2b85e2 0x143e16e850e91cb))) (q (q (w 0x325a16dc56f05b5 0x18ec19f4c2d8ade 0x2b362b88acc867f 0x13c261ac6130ce5) (w 0x1ab44d344f18d62 0x18863108aba934f 0x142a39bc63f0e6d 0xe84658450b85e2)) (q (w 0x260e30a89829577 0x251a61bcaa718a1 0xadc0f349478086 0x2aee31e8aba83cf) (w 0x10024c1c55b1305 0x181c1464c3d8232 0x7ec2e64c518bf6 0xf641e9801098af)))) (q (q (q (w 0x41402d835498b7 0x1aec63984e298d7 0x31f62b087a898e3 0x32163da85591055) (w 0x321e24284b709ed 0x256a5fac3d317e9 0x182c1434c8b86fe 0x15444154c918bfa)) (q (w 0x182c1464c939046 0x109418f80df0a8e 0x3256252864911be 0x7b264bc0ed0e8d) (w 0x235631588d514b2 0x30123c6c55b0f19 0x118252cc291049a 0x664602860b04a6))) (q (q (w 0x32862ad878a88c3 0x664651c2450519 0x1f0a492c9250c92 0x2d1c46a4ca58aaa) (w 0x225c0ab867d0d02 0x5d431385270a4a 0x314c1638291049a 0x19f60b088aa858f)) (q (w 0x402340c24904c9 0x2436948ab81c2 0x30c4222842091ab 0x1dda222c71d0e42) (w 0x1040c8471d81ce 0x2aa401c8b588323 0x158c18888c9087a 0x123c1a24b598a0a)))))) (q (q (q (q (q (w 0x1a402c4c31890e 0x1274252828880b3 0x1d7452a8a088513 0xba43b04ca7826e) (w 0x250a174c787026e 0x2172654c49d16e6 0xe42074cab867a 0xb9c11d889c995b)) (q (w 0x31c2658c2ab195f 0xf245b988310fda 0x18c070849d094a 0x41c08084e309ce) (w 0x20c4f24cb38afa 0x6b451a8a22996b 0xbcc1f382650d8a 0xf1448584210bda))) (q (q (w 0x32d40994cb789ca 0x18a409f85630b6a 0x1ffc3b6879d1046 0x19f465b849d16e6) (w 0x18e429681870c32 0x32ac3e545b58ac2 0x61c2da87750d86 0x32d63628a228b6b)) (q (w 0x242c46f82f307ce 0x129456c84e5078a 0x3842da8cb98c72 0x41c080806301be) (w 0x117c2968a3b0afa 0x32c412f45b59966 0x32e43aa8023027e 0x117c65587b5079e)))) (q (q (q (w 0x40427184e5007e 0x18a465488ab020e 0x16d43b887a50f3e 0x16d629681870832) (w 0xc0e155830313c9 0x1974473840306a1 0x28ac28283110ac6 0x100e31482e7059e)) (q (w 0x100c16282d10059 0x100e247832b07aa 0x32d22dac1390b69 0x139c03180e1093e) (w 0x15f4083810109c6 0x1fb41e48c709963 0x138c27384a51062 0x1aec6398cb698e3))) (q (q (w 0x32e43e587ed0c32 0x20c423a86390ac2 0x18c0708c711972 0x14b42be81070202) (w 0x230c34a4c718d5a 0x9943f185e70bc2 0x1114011870704be 0x139401f83c51972)) (q (w 0x41c08084e318ba 0x32a43da86191156 0x31c43d087af0f3e 0x18e429684190d5a) (w 0x91c13244458b6a 0xccc02c45b594da 0xe9c48540598342 0x111609c84449187))))) (q (q (q (q (w 0x2794131819f1945 0x232a536c6490556 0x1e8a465c57f0b86 0x57c40a4c718abe) (w 0x2e6e21e8b9a902b 0x212421383a51215 0x4ca651c5ed0492 0x2cfa654c4c1010a)) (q (w 0x2632659c485091a 0x158433e87f50ac6 0x32cc0c084b7167e 0x37c3ae81451952) (w 0x1e94083810100ca 0x323a65ac6b1030e 0x164c11487f516aa 0x323e3d2842905ce))) (q (q (w 0x29b400c800f0e79 0x12dc59f8059191e 0x18646548cb30302 0x4dc3ae40598d62) (w 0x1eec06f80f900b2 0x22da02cc135030e 0x17342ce85430676 0x158c29185270afe)) (q (w 0x6b43fa86270a0a 0xf740ac8161035e 0x18c651875d04ca 0x4d402c810300ca) (w 0x18642be86b1196a 0x18e43dd87a50fe6 0x16632481870a5a 0x123c63280850805)))) (q (q (q (w 0x18a41728caf090e 0x42408e41af8f0e 0x214049812d00e6 0x121c2478c6507aa) (w 0xc1c28b407388be 0x1e8c13285830bd6 0x214008409382c2 0x1e5c16e83ed0122)) (q (w 0x165401c80370ef6 0x2aa429088c90b66 0x203c28283110ac6 0x6bc63e80730126) (w 0x18c3b087b10e2a 0x18a4083805b00ca 0x37c53687d50f52 0x1efc3c38619030e))) (q (q (w 0x14142b188c880e7 0x4cc1d980988123 0x2444074093810a 0x16d4084c15902c2) (w 0x204c3d4852d18fa 0x31420d7c7bf0c32 0xb9c343889d033e 0x1cc07c81ae8807)) (q (w 0x11143d4857d00b2 0x328c084826480e7 0x15f4296810300c6 0x4fc4a7810681f3) (w 0x186407c8073026a 0x16431c87a90f7e 0x54c6284073888a 0xa3207cc6870806))))))))) (q (q (q (q (q (q (q (q (w 0x3e4536815502a6 0x42606f80f98c92 0x1864358848b0c52 0x2e6c5ac8762835f) (w 0x18c651826502c2 0x18640d7810300ca 0x1ac424586390a5a 0x10f442341af8afa)) (q (w 0x2eaa0d7c1af0d62 0x18a43438605087a 0x242a201c6b10916 0x212421383a50086) (w 0xaac13185ed0492 0x3e45bb801f0806 0x122c35881090a5a 0x186408481030c52))) (q (q (w 0x18a431c81af0f3e 0x1cc0a186b10916 0x71a02cc44500b2 0x6646224073974e) (w 0x4262528be481f3 0x6be28281771271 0x16742a4852b1259 0x129464a85e50d2a)) (q (w 0xee403941c78c92 0x14ac13287eb02b2 0x1ce0cc82450c16 0x145c28a838718b1) (w 0x17ac12d85e10576 0x1bc17c44038bce 0x95403987eb009e 0x1ce32481550c16)))) (q (q (q (w 0x97c13282470805 0x12a41f38a2e8807 0x40406f80f8888b 0x40a07cc2eb026a) (w 0x72c02d8073133a 0x186407c86ad0a1e 0x1ce14981990c92 0xa4c52a833d134d)) (q (w 0x71c3e540f98c92 0x66431c80730f7e 0x29542b380f9053a 0x16602c86490526) (w 0x71a039c0250a2d 0x98a07cc1990ace 0x18e407c41c7848e 0x152c3058c0481f3))) (q (q (w 0x108c43c831f0b3a 0x4e43df450f8c92 0x103c1f780da8a57 0xc4421e848b13a6) (w 0x16d63118b968a93 0xbda3f5c43d17e1 0xc5c1bd80170036 0x31c02c43178636)) (q (w 0x10f45ac84168637 0x21e402f88c29093 0x253245bc1050846 0x1dd414e48c381c6) (w 0x24b407c87be925b 0x1eec358884881f3 0x38c65c4849830e 0x1efc1448139116e))))) (q (q (q (q (w 0x31407c879f1092 0x16405c852d0176 0x123c65540598636 0x2e8c4d684c9162a) (w 0x1eec3ba86c30c82 0xc6c02c87cb030e 0xc6c02c87cb0d5a 0x121c2478b14818b)) (q (w 0xa261f3842481f3 0xc6e0b0895d140d 0x1f5c424c0b91415 0x97a45bc6290cfa) (w 0x5360b087d7029a 0x2d5a496c6451359 0x121c3f7494d81a2 0x97c1248034929f))) (q (q (w 0x121c1f6840c92bb 0x49c451499d8c52 0xbac5b982930ee6 0x36c57f41278c8a) (w 0x183414249a785f6 0x2c7c4cb4a0b8bfe 0xa4c48188a2945f 0x1e744f280c70272)) (q (w 0x404063857894ab 0x4e42bcc619018e 0x1e7415589e5041e 0x1f4a536c7ed1062) (w 0x134c09948499092 0x24e0418093025a 0x4b614a816d04e1 0x2520b6c05b0129)))) (q (q (q (w 0x36c20a407f80fe 0x6c008801705f6 0x18a42c9831706f6 0x134e2be811e812b) (w 0xbfc3e94aff818e 0x27941078afe8fa7 0x1f643c5881d0556 0x2c7e302840c95ff)) (q (w 0x2d662948c9d0829 0x2b2c1478a0d0305 0x31925cbc2c3049a 0x217a5d1c487091e) (w 0x49a5f8c48b087a 0x2e42694c598f0e 0x186440987d50f2e 0x21744f2820f0556))) (q (q (w 0x31941f687870c52 0x2e8c4cc884b0b26 0x26663d488190cca 0x2662647c59d09a1) (w 0x31624ccc819125a 0x1e1c3148ba31956 0x1bba62cc9991032 0x2022377c2c3052a)) (q (w 0x31c12f89f902c2 0x218c155868f0cca 0x19942b5848b0c52 0x15ae24588650d1e) (w 0x304c04a83ed13a5 0x19f2404c48b10ca 0x27343f74863818e 0x31c30c84d2939b)))))) (q (q (q (q (q (w 0xaac4f287cb041e 0x122c3148687075a 0x134e3ce87ed1062 0x11424fcc715060d) (w 0xa74228c15502a6 0x5d430382709827 0x3256161829510f6 0x36a64ec3d309e5)) (q (w 0x16645cc4ca3814e 0x1fbc30382c3025a 0x15ea096c6290916 0x2fec6084cb5851e) (w 0x122c3148317012a 0xaac4ae8a0697f7 0x14541c3857f152e 0x14040b089891642))) (q (q (w 0x20444aec619030e 0x226644c84e29313 0x18542a981a7132d 0x52631c81488aa7) (w 0xb2608c31116b1 0x236a104c0970412 0x138c2728ac308ca 0x144c0b28b87093a)) (q (w 0x1eb428088bd157e 0x1ebc3da879f1956 0x19943d087ab0ee2 0x2d5431c8629030e) (w 0x16641be857f1402 0xc6c57f48db8416 0x32e65aa8cb78556 0x20bc3e54cbb8afe)))) (q (q (q (w 0x16742a985cc997b 0x1f2c65587c3197a 0x236c65d87c10eea 0x15fc5008b550c52) (w 0x2cee5158b3a91b7 0xaf44f2813b0eaa 0x1d5a65ec1350ee2 0xaf44f2813b1676)) (q (w 0x32f465d8b3b8eea 0xe4450088db026a 0x236e10585990732 0x28ac041813f012d) (w 0xaf44f28755012f 0x32ee252877111f6 0x6460db81910361 0xaf44f280970ead))) (q (q (w 0x32ec65c877511f6 0xe641c8857f1402 0x236c252820b0b32 0x32f465b8b3a812f) (w 0xe441cc8097026a 0x2d542bf820b0b32 0x22dc3e540979402 0x1eb21ccc8230f6a)) (q (w 0x241a46dc3af018a 0x22dc57f4b3b818a 0x1a5446d8b3b0556 0x18143268399094a) (w 0x280404b884b0d06 0x2d5415586390c52 0x2dc42cf8552812f 0x25e16180968733))))) (q (q (q (q (w 0xb2268c5b709a1 0x1d5445bca2b010e 0x137c09a813b0786 0x2794268894309c6) (w 0x1dc461882bd058a 0x1346247845f0832 0x29944ae833d1655 0x236e575837b162a)) (q (w 0x17ac123820f186d 0x1f2c0b08a0713ca 0x24b4411879d0fda 0x127c50082ab11b6) (w 0x1f2a46dc4a50946 0x22dc4f2495d94da 0x24aa45bc2c5057a 0x123c26882c311b6))) (q (q (w 0x18a404b845f090e 0x4d4173409796aa 0x1d5409f8a5a91b7 0x236c27383c3079e) (w 0x30c42cc8201041a 0x220c42e839708be 0xa3c512420d8c52 0xebc3d680c51403)) (q (w 0x1ed431486870c9a 0x2f9420c820d1286 0x83620c820d1286 0x212631488490cf9) (w 0x18144248a010f95 0x10a434388230afe 0x1b12512c62910ba 0x12745b94a5b8182)))) (q (q (q (w 0x1db409f82ce94db 0x2bfe536879d079e 0x1e7409d82cf0ed9 0x2bfc273813516e6) (w 0x117c314892b093a 0x4ee5aa820d144a 0x12941d780c51035 0x2cea167c6870c9a)) (q (w 0x10a42bf82cf1092 0x18e45aa86950c0a 0x18a4343864d094a 0x25c09d820d1402) (w 0xb3e6368598841b 0x25c09d81090419 0x144c0b18ac2812f 0x1aac46f85e90a2a))) (q (q (w 0x171c39287110e36 0x12942728c5d143a 0x97a084c6150732 0xfb40f884150172) (w 0x16dc2e68345046a 0xc4437e882f0b3a 0x139423283cf1446 0x1ebc3d0862909c6)) (q (w 0x212c2c9857f041e 0x4ec24e8b868277 0x1e7c3d6855509a2 0x1ed44f282c3067a) (w 0x4ee15586650ee2 0x299c49684c90129 0x108204ac84b0cb2 0x822106c2f105e6))))))) (q (q (q (q (q (q (w 0xb0c04a42f3827e 0x254161895c812b 0xbce51582f2812b 0x25604b80950275) (w 0x4ee15e808505e5 0x22643ce8a650eda 0x123c27383c3079e 0x4e404a845f090e)) (q (w 0x16745c482e6812b 0x12743aa86a5027e 0xbce27384e3079e 0x236c1148c8f0b99) (w 0x19043d6855505e6 0x15fc22f8c31135a 0x18a43da888310ba 0x117c09c889885e7))) (q (q (w 0x25431486590d0e 0x26f45b2876c8993 0x171e09f8cae8b6f 0x1e74214857f0b6e) (w 0x14e40c686ba8b6f 0x20ac00f85e907d2 0xcac19682f9084e 0x17342ce83c1063e)) (q (w 0x2bc32e86850afe 0x4c41148a2b01be 0x1fb43ce8ac70266 0x31cc3b68085027e) (w 0xf0c1e483cf093a 0x123c27384e314ca 0x18a42db845f090e 0x1fb44188bbb0c72)))) (q (q (q (w 0x254264813905e6 0x164c0bf89ee812b 0x20c09f8209168a 0x1d5418880af8476) (w 0x129427288fb0786 0x1344162877113ca 0xb2a179c1390586 0xcb645983af0542)) (q (w 0x18e45e18ad90af1 0xf06155820f094a 0x22cc19f83f9075d 0x24450e878f06ce) (w 0x15841e089e502a2 0x2b642728c5d0292 0xf0625286391786 0x117c1e180af0ead))) (q (q (w 0xc4427184e511f6 0x12941e0877513ca 0x2be16182c505e6 0x2ba179c64d15cd) (w 0x25e04b80950272 0x2be1d785e50dbd 0x18a43b2878f0b8d 0x2c9c4d1889c8783)) (q (w 0xf04062828f05c6 0x1a1c303864d075e 0x18a427188fb08be 0x25604b8095094a) (w 0x1a1a04bc1a11809 0x2521e0c629163e 0x2c9c3ba40958272 0x13260ec870487f3))))) (q (q (q (q (w 0xb0c19e89890f7d 0x18a440787a90f0e 0x20644cc809518fa 0x58404444d1812a) (w 0xebc1798b708af3 0x180c3028c1085e7 0x18a45b8857f0d06 0x98c0878c768b6f)) (q (w 0x14dc24e85eb0262 0x4fc04481a7067e 0x16dc11987610106 0xaf406288110b3e) (w 0x186431c8579101e 0x1e1c4f282c30f7e 0x31f415584d1058a 0x1b12044c0950f52))) (q (q (w 0x6c406080d1031a 0xd9c523815b14ae 0x2dc400485cf0706 0xf5410440c18b3e) (w 0x8cc3b08087027e 0x31440880c10452 0x2242478ba3073a 0xb0c4f287bf0af2)) (q (w 0x1e1c40987d50cca 0xaac04a8c7d0f52 0x314408408789a2 0x203c06387a28113) (w 0x31f43d489990afe 0x21c31488191106 0x81c53540d1812a 0x1a1c44183970b32)))) (q (q (q (w 0x25404386290cb2 0x25440c80d11332 0x212450087be81a3 0x10a4343857f0c0a) (w 0x203c04387a90c52 0x222087c09518fa 0x91c124802911a2 0x281c3eb825f0b0a)) (q (w 0x96440987d50636 0x4c60b0861511da 0x14040c58009186d 0x4c415680890b3e) (w 0xe7430a87d511da 0x2352044c16104b2 0x281c2c185c5048e 0x4c6117822b0636))) (q (q (w 0x1c0c06382cb0805 0x8bc09882ad0dda 0x1f540b080890456 0xe7431c86151026) (w 0xa3c3a98b088113 0x2e8c04487bf172e 0x1ea4314880f021e 0x254068808718fa)) (q (w 0x8cc56287608113 0x20442db810f8452 0x1ea42148595018a 0x4c60688087012a) (w 0x314408810f0181 0x9640988ba3073a 0x1ea440987d50cca 0x344043809518fa)))))) (q (q (q (q (q (w 0x2d3c08040d18a12 0x56405c82e90362 0x199454c8759051e 0x8a4584410f8f7e) (w 0x22406887bf021e 0x2540438c7d0f52 0x1b7c20e8878810f 0x2d5a044c59f0a9e)) (q (w 0xebc02086c90bce 0x41c455859f132e 0x4e406387ad11f6 0x9643cf87a100b2) (w 0x1ab44a187b50f56 0x16626a80870832 0x2565cb823f14dd 0x4e447d8755027e))) (q (q (w 0x18a402c879f0586 0x21c20c86ad1286 0x1b9c382405989aa 0xc8c10b832d031e) (w 0x167c2a789971166 0x46408b825e81a3 0x45e0ef8a2c821f 0x9423287b11445)) (q (w 0x138c2728101020e 0x20ac09c80c71642 0x5845538639041a 0x18c3d841318c2a) (w 0x4040838a23034f 0x4e406384e5143a 0x5840628aa70262 0x185431c820d04b2)))) (q (q (q (w 0x2e5c14781168263 0xb0c27283cf0eda 0x45e3ce87cb0272 0x195c115822f0da5) (w 0x232c08486950b9a 0x139450e845f0292 0x8340c38c5d09c6 0x252084c63915b2)) (q (w 0x11d426f40958586 0x2243e142e98792 0x42416a82c3018a 0x1ab409881170272) (w 0x17c568408996aa 0x4263d88101020a 0x42408bc0631279 0x1d8c52080950f82))) (q (q (w 0x287447d81491446 0x1ab409c882309ca 0x8341748089103a 0x17c36240898c72) (w 0x1ec408081050176 0xd0c04ac3671466 0x1ab43f688310272 0x1294251849f0213)) (q (w 0x216a044c0890263 0x1392174c5a10642 0x22402c41498292 0x16631484d5010e) (w 0xcb2044cad91061 0xc6e19f88b3042e 0xa3c126817d1715 0x31404886491582))))) (q (q (q (q (w 0x1c04382831b0f5a 0x1e8402c8149143a 0x1ab44a187b50f5e 0x52626a80870832) (w 0x15545c0852f0189 0x317402c85090292 0x21c20c86ad1286 0x1ab4418405989aa)) (q (w 0x138c23281088293 0x42456c80948213 0x138c2728465078a 0x242a04ac639041a) (w 0x41405d805f0e6e 0x28cc3d884270202 0x21c09880948213 0x1661a1805909aa))) (q (q (w 0x16204ac5630a41 0x107c63540598272 0x11945114131863e 0x22201c4e509c6) (w 0x15c42e544758b3e 0x8e44f244d18ade 0x14be0658a5a8473 0x108c1cf846515a1)) (q (w 0xe7e27284e318ba 0xe7c63983cb0535 0x1aec35c86cb00ce 0x3072010c0210176) (w 0xa6e0c485331686 0xe7e2b4831106a9 0xf2e2f4841b0a69 0x4141f480cb0d91)))) (q (q (q (w 0x18e41068b690202 0x14da299c4230646 0x91c159829b159a 0x99412f85e70bd6) (w 0x119408386c90046 0x37c0d2841d018e 0xe3214dc0e101c6 0xf9c29a8ab10ae2)) (q (w 0x14cc14d84210bd2 0x138c62e83c5079e 0x18e430c820d09ca 0x49a14dc059034a) (w 0xa6c3ba82b38d5a 0x1bfa14dc0c500b2 0xc6c2cf87030012 0x4fc52a82e0871b))) (q (q (w 0xe343b682930482 0x139462e83c5079e 0x16431c820d0112 0xa4c057441d8536) (w 0x16414d841d0f96 0x1e3c15980588537 0x4fc11c82e08567 0x23ec3b2824100e2)) (q (w 0x1e3c14984e50786 0x8e606280590536 0x40421180430041 0x1ca010c20d020a) (w 0x2ac214dc93d02ca 0x107c3d880230f2a 0x1b940638101020e 0x127c2518c7306ce)))))))) (q (q (q (q (q (q (w 0x20c41a186390c32 0x2a8453684a50fda 0x127402c81a50cca 0x273a20ec239094a) (w 0x1fb432285350cb2 0x20aa178c2f105ea 0x8e4252841d0566 0xa444ec4239818a)) (q (w 0x69431c802101be 0x280a010c0590472 0x8405186450522 0x8611c80590c72) (w 0x208c02180730d91 0xfa405780ff0846 0x53c1e78b690bd2 0x65c35b40738c72))) (q (q (w 0x37c4e282830d16 0x2e406b815900e6 0x2b045798acb18a6 0x840d286290586) (w 0x16411c89710522 0x2234271845f09ca 0x286a010c2390cca 0xb0c14a890d0dde)) (q (w 0x35c3a340738d5a 0x1cc4b88ac10eb6 0x15a44644073893a 0x53e0738c9681ff) (w 0x16401084a500e5 0x5d456540218472 0x2f0c24e82f080e7 0x8631c8021041a)))) (q (q (q (w 0x2b0406b875b0e99 0x16411c802112e2 0x4e411c80591876 0x83600882fa8043) (w 0x17f464881bb0519 0x37c5d941bb8c16 0xace06f8bb48473 0x3fc178c60b050e)) (q (w 0xb1c65288bf02ee 0xa4c2a6878d0622 0x1e5c05480da85eb 0xa1c154867b0bfe) (w 0x7b40dc825305c6 0xa0c03a80ff13ca 0x40406f8c911146 0xc441638139018e))) (q (q (w 0x329417a85950526 0x15343c68311058e 0xbc203ac0590042 0x329431485210bfa) (w 0x15343c68311058e 0x55c07f41b98526 0x1d40dc42a982a2 0x164010878d0552)) (q (w 0x66452c80c48043 0x312010c0590042 0x2d6202cc09102ea 0x24b44044075956e) (w 0x195c11784c88373 0xebc179831b0316 0xdc0bf42a9867e 0xbc60a184f6858f))))) (q (q (q (q (w 0x1eac3da80d1093a 0x1ea4358848b0ad6 0x217c5fd42f58042 0xc444ce83c10586) (w 0x10f424586b105ea 0x31fa17ac0210f52 0xe3432b8afd053e 0x242c285830a16)) (q (w 0x167c1cc854f12fa 0xba428086151486 0x204c3ea880f0c72 0x155417a8021010e) (w 0x1cbc22681b6871b 0x2aec52386ff03f2 0x245b885cf0706 0x3234132441d8b3e))) (q (q (w 0xb2c34b85e70bc6 0x47c15686ed0e06 0x1864232c0c70afa 0x8440987d50c72) (w 0x132448487be8993 0x8cc1158761027e 0x167c20e8229045e 0x204c3ea86651486)) (q (w 0x155404385090042 0x15aa043c2f5071a 0x50c423438d8042 0x14ce42f80168993) (w 0xb0c32d83c10726 0x10f4245874709a6 0xbcc5ec85ce8af3 0x107c15442f38b3e)))) (q (q (q (w 0xe640d5856f0206 0x167c2a7897d05e6 0x132406b80d90af2 0x18e4314867d071a) (w 0x2e42aa848b05ea 0x6ae043843d082e 0x10744f081431735 0x1f6440e856b1046)) (q (w 0xbd401086650356 0x1ac42aa80870916 0x4d45f741ab810e 0x127404482a885e7) (w 0x18e42e583c309e6 0x15fc0dc84d30b3e 0x10f42aa86290d06 0x1ac424589d30c0a))) (q (q (w 0x21e17a80870356 0xe4c32d85330e99 0xeb406c80d70782 0x2e433e87c30586) (w 0x122c3d686b1082e 0x20445c0881b087a 0x2caa0d5c021010e 0x1ac4341859310be)) (q (w 0x10f4188899d0c52 0x122c0d589d30c0a 0x21e01080871022 0x4b4161830b0781) (w 0x6e609a8bb28357 0xb0c1268a1b0509 0x107c0c481b90f7e 0x167c068854f12fa)))))) (q (q (q (q (q (w 0xa4c17581271032 0x203c3c38087034a 0x49e31c878d0042 0x17bc37182490d71) (w 0xaa61bc8691031e 0x1a2c63182291341 0x2e0c1558a2105c2 0x185440981a5018e)) (q (w 0x4dc3b042f58526 0x31c1208101071b 0x193417a867f05c2 0xaa457e86970bce) (w 0x7c4b887bf0372 0x6241498c4501ee 0x25f420f841b0646 0x290c2cf80d10a9e))) (q (q (w 0x203c30a8501024e 0x8431c86290faa 0x49e3c68087034a 0x24c424e80d11399) (w 0x6aa068c99109ee 0x6ae21e86b10916 0x694314814301a1 0x1ac421e8c130916)) (q (w 0x321c4c88aea81a3 0x10f4068814310be 0x21c093848b0d62 0x38c191842281a3) (w 0x6e61f48c1a824f 0x3fa154c6b11929 0x316217ac9d30c12 0x8440c8a43125a)))) (q (q (q (w 0x107c0f08c448647 0x3dc0dd43c181be 0x15a442b85210a4a 0x1c404787608377) (w 0x172c1e1839f0262 0xc7c0dd857f16e2 0xc442b483c112ca 0xa4c191859f015e)) (q (w 0x155401086390c52 0x15240bb82f4811f 0x23c24586290552 0xa72047c08701a2) (w 0x8440880870f1e 0x25c3a74087811e 0x1d64126828f0072 0x1d6406b82591532))) (q (q (w 0x840438665018a 0x23e120892e8043 0x32d204bc0c5010d 0x34601080970916) (w 0x34404b81ab0041 0x2c0c199835081a3 0x274c4ce80d705f6 0x84245843d16fa)) (q (w 0x1642ca809702fa 0xc442b181510a42 0x21c06885050122 0x1afc37c40218c52) (w 0x15041dc85bc80b3 0x181462884350446 0x21e32286a30d4a 0x25e25d843b0855))))) (q (q (w 0x30542ad886f1039 0x4c60df8c4a81a3 0x1f1421d81e91025 0x145417f816106a2) (w 0x15cc2b7850915f6 0x181404b41ab900e 0x1fe20ddc64b12ee 0x1e0422f846f1316)) (q (w 0x2dbc42e41bf905a 0xcf4313849d05ce 0x204c0df814916e6 0x1ebc0d5881d0376) (w 0x8a43c9832f0262 0x34426883c3146a 0x98c8071062 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6980034645),(3,628947897455209185316324098214),(4,69826371084375),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,16980287575),(19,468400752277233669),(22,62871669684270893737582734),(25,1044953874766020741),(26,3099395315889445421062),(39,9076843046387410083975),(44,1373656164356964396),(48,15089828501747421814793),(57,139103590326441),(58,332154806985943009991273135773550443397288),(59,4686004476659773259838),(63,515044718053547153251739172996),(67,1153061707239317654),(68,139645896450142),(71,103366442426513),(72,127008962683044),(73,5152286701149149529560269030826120),(74,9003074084491283415236),(75,9408947486809692717254),(78,9335097462319832473769),(79,3099395315890183536646),(81,761200154166255720),(87,6788973833459308675159),(90,619043772641100323060790558907),(91,9113637413006729183379),(96,1416266117775067924760185482181479417935953961),(98,139103724535895),(104,127008022290537),(123,123155436830816),(124,9335047913926496256052),(127,1031448573777354916),(132,1012670618657222503308426813472),(133,1126003273486450835),(135,51130847756321),(137,53332018872340),(139,29139809861637),(143,2353021977261412141442458062061574),(145,1062975419496824969),(147,56631157776391),(150,633901773084934050683045716137),(152,8560329650992172589142),(157,76472232868517244210266257),(163,7305671841799350550630),(164,141304223744107),(165,125908511531156),(166,544758907138607916221928480809),(167,139648111247486),(179,10773132750418941878276),(180,10773348923201055662084),(181,10773389486384832880644),(182,7674638247921714298889),(191,810742502202318980),(192,9445746397716004733073),(193,1026915284316102788),(194,1026919682362613892),(195,16979255381),(199,1324083581899038726),(200,88859885123836129285840932),(202,1040433780048076967),(205,8560329705974398263431),(209,1035923583082487942),(211,15089828501748629823497),(215,8560329707623531487365),(220,64877494984723),(221,140202833797318),(222,4686027002354558885958),(223,9298190455669567348833),(224,604186074354943536044875063464),(227,522450546083667988),(228,14647012054641986838534),(232,2150175607069896720337864199553028),(233,8389402718),(236,1806001728584532012),(240,6161744005855139651654),(243,8389304373),(244,1026920227353051177),(245,4538430527368699109414),(246,102266259734690),(254,563013732343963701),(258,98967322140813),(260,62871669742819887916654734),(262,65894242622850079749456006),(275,1108007568553951430),(284,10133872672),(293,19949416080169151068422148),(295,73751411801025943365296276),(303,32988905898004),(304,4279914870218672152617),(307,3318039),(311,846777897163456660),(316,6789212564924643917876),(320,563013732344258651),(321,12349390998),(324,531476439183843350),(325,46732801212438),(333,35062686146509019644428293),(334,139103321792674),(338,9076897086833086128283),(339,68727664451629),(345,10134233141),(349,572024230804701231),(352,103915996954786),(355,810742502202318989),(356,123709958054101),(358,134153036538020),(359,1153051812037230752),(363,36876591452319023966339091),(365,37782953658532082238308398),(372,4353900032388328251471),(373,1153060604170485920),(374,80273342496835),(376,1153045214564942040),(377,88513437663249),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(385,42040669143240690134532067966882840582),(387,1459212463857246212),(388,1459221259950268420),(395,1031444175731146949),(397,1432214507472347230),(398,1026937276964839556),(402,1468220762757849094),(403,1468229558850871302),(406,1432214507405164590),(411,8191327264457945694343),(414,1148557008704086178),(415,572014334193680422),(417,6510190624),(418,981897982156013608),(420,563003284902903825),(428,9076834013346411167912),(435,15053020595190753755202),(437,923326993851793540),(439,7342691439533838475398),(440,932334193106534532),(442,5922750836580503042458089861316612),(443,986377388634980484),(444,4353900032388126728239),(445,119860593524899),(448,4612235521360984342605),(453,1144041314314469545),(454,123154966773793),(457,1153060606586691772),(460,572016533216993321),(468,38387453479846891496267846),(470,1139548159779504309),(471,69827176489054),(478,6815162006280438530857523824959529),(485,35667370430758769226604627),(506,981902380739747986),(508,1098981675520778292),(512,50583239688212),(513,15053020599040118112288),(515,1777731),(516,1139529467276443853),(519,990910679573102740),(529,51682885550102),(532,1153060608667254972),(534,999917878962077846),(537,123709488226454),(543,127005942497449),(546,572007736318550042),(550,101553310987325458780332041),(552,17114144931),(557,127008694296791),(560,77077581330115491655917730),(562,95043462333972910132900079662040168571676593188339753),(563,2535563671855448907461402672087084),(570,69825901322327),(572,35062575457030233252995092),(586,138553499295956),(588,123709957521550),(589,959375034069352613),(599,311992929976338370547801489474),(600,311992929939422362203222278210),(616,7181500496),(624,4686022498755199959087),(632,76472970819352132375191720),(636,1319609671501783044),(641,11342733462),(643,15436906723),(645,17614360255194815450199064448174727207),(646,302093037177446991626880040997),(647,69822255232231323395088406),(653,13221240917),(654,9003074083391570354340),(655,122604070322279),(658,1062977070777794724),(661,123157382332449),(663,1842008535035191302),(664,572016533283668015),(679,69825901404230),(681,4058770141607484596265),(694,972886384317177865),(699,53332622876752),(701,76472970819353781642633384),(702,47831507435527),(710,68726255427661),(711,563007134804353069),(712,13429788191944442740780),(715,73752924623204367514050724),(717,138554371571884),(727,906210193905181372408134221865),(728,1148545463832297679),(729,9335151507164830122189),(730,454892702778335252),(732,139654017630414),(733,139654017630382),(734,131407076245678),(735,139654017433774),(739,77380587606836832189563025),(745,1139534415213011140),(748,68725651431484),(752,69825297104947),(768,495453140528324615),(776,3837242549296160636935),(784,262473817100029646078455365636),(793,102266125434927),(817,1144052860663316666),(819,563003285440184340),(820,309522188570411273565680205885),(830,633901772789241148365995319316),(832,522446696249196563),(836,46733271195701),(838,9408812373322977894598),(845,69826371108926),(846,127008492937429),(847,1153061708313116883),(850,140754603065566),(851,103366442352689),(858,1751936540138848260),(861,1787965337157812228),(862,4612100396326377136148),(863,1751958533056086060),(864,1823994134176776196),(865,139104663273524),(866,1842008532686258180),(867,7748447747163028619411),(868,19948751844240868136501252),(870,3350793),(871,3318029),(872,3173137230899041058820),(873,262470492037476332793191841836),(874,3350807),(876,3219749),(877,3252517),(878,1008928926910283980),(880,3350821),(882,3252519),(884,1328598175166021636),(885,57180980633648),(886,1769972931565568044),(888,1783483730447679532),(889,14352044320389790793794),(890,1819512527466643500),(891,1842030525603495980),(895,14499618272979467206722),(900,3350847),(901,9076843046387410583687),(903,17114833121),(904,3252549),(905,3318085),(907,3187015),(909,3252551),(910,810730955048255540),(912,14942340130748496445506),(913,224307217989731),(914,14610298737421724516418),(915,572025879535558743),(916,80273342496875),(917,756685010740740136),(920,531488534885449778),(923,123616465476733269268643844),(924,1026900988382969956),(926,954843394345042004),(927,1134987379439861884),(931,1143994578694602878),(933,963850593599782998),(934,1035908187637710950),(935,1008886589873487968),(936,114907354505248),(941,1384583),(948,123315045764145496331927584),(951,4612208489316315996180),(953,9445881522749001482414),(955,810728206269186100),(957,127005942448278),(958,122603935899680),(960,138546250604636),(962,9076811516241478566038),(964,7969952807730374049939),(966,15436906601),(968,1342316552),(971,1031445275242807444),(973,73753035317191154398240964),(977,3984965149811403989012),(984,1842020080779714564),(988,9003042556542897651821),(995,59380607868999),(999,4949474988139360190905489486815292),(1001,7268503610982702424105),(1005,19275956037725488262696618095085256710),(1007,563005482785480745),(1008,9335065932723052249140),(1009,572022030170824763),(1010,68727664844860),(1011,1044962122311188646),(1013,1031448024491663508),(1015,77380587633871626778149068),(1021,4686036009552672604239),(1034,727940178934488086356751859717),(1039,77078245480481431733141654),(1043,35667148993257142550298631),(1049,139102449475730),(1051,463924093772251215),(1052,572025880072405054),(1053,77380587633871626778149073),(1054,4353900032388126875727),(1055,69825297276990),(1056,8523332619641111781512),(1057,9408852908468805959840),(1058,563017031416119381),(1062,135252481081510),(1063,9408852906269715611798),(1064,69827377725500),(1065,1112492474201464965),(1066,118211795656837),(1068,138549270642784),(1069,4353927054535982620742),(1070,1148557009576755388),(1072,12950091770787864870978),(1073,77380587498686663618895913),(1074,140204712886453),(1075,140202833838296),(1076,60480052396080),(1077,127005942423702),(1078,140200082030742),(1079,127008962699433),(1080,9076843046387410722982),(1081,1040450275608510614),(1082,572025880072536158),(1083,9076811512942943682710),(1084,572017632124526614),(1085,1153060609606779061),(1086,6510256196),(1087,9003024536647971258573),(1088,572025880072536126),(1090,1139534415213011077),(1091,122060287959175),(1092,3136216737647807332357),(1093,69827377872958),(1094,12148039804),(1095,102266461036706),(1096,990910679573176468),(1097,2150158270771006118243477641109550),(1098,9002970478057333629075),(1099,1112516666678870180),(1101,8523422683936004055175),(1102,633901773675207329297907171490),(1103,1108004270019068039),(1104,1071984270166769833),(1105,101166815191190),(1106,9076770979995400429718),(1107,4280113056093489889316),(1108,8560127020898335375496),(1110,572022030372397118),(1111,9335052421375286984858),(1112,522464290582978580),(1113,69825901346878),(1114,15302557813),(1115,626460531658893264570501300369),(1116,1783483730447704105),(1117,69825968529475),(1118,59380540940324),(1120,118209849352342),(1121,47831507533831),(1122,68726255484988),(1123,846777896760828064),(1126,522463190534496276),(1127,138548599619708),(1129,76171329691790631067287748),(1131,8523427187534893187208),(1132,9408947493956987699350),(1134,37783211994028203464687652),(1136,2515288692008095909553917974298668),(1137,76473634987712128721838227),(1138,1153061708782944425),(1139,9224471042172615540923),(1140,563013729055580196),(1141,3837377660034230853670),(1142,454892702644117542),(1143,2028451434957260099604201764700166),(1144,1476534280),(1145,69827377856604),(1146,522468140014780469),(1147,53332018872373),(1148,1148555905367113890),(1150,1153024871049322663),(1151,414377898519330836),(1152,53329065590801),(1153,10133700628),(1154,4612235521359776161861),(1155,1035926878865449012),(1157,3763487110841554223108),(1159,4612208495363965493268),(1160,4612172464368527114300),(1161,1026938924687958057),(1162,563013731270418492),(1163,563000536661000252),(1164,4280027468455894876180),(1165,3837206520499544596488),(1166,46732801359908),(1167,572022030506639422),(1168,262463237744553761983627837444),(1169,5839167529),(1170,314448990018967150836280099943841903296518),(1171,101165807673393),(1172,53332622876704),(1173,6510329948),(1174,140754603188431),(1177,1031449124270817376),(1178,495453138984509485),(1179,9194176534),(1180,8560320698775009263749),(1181,68727664844892),(1183,563013731270230067),(1184,12148064406),(1185,9371909852130196578344),(1186,9224480056518695886995),(1187,3689691127350883926025),(1188,53332153114677),(1189,307042076661112990063823175724),(1190,55528894382085),(1191,633901773896676366566530130124),(1192,1013430876867526816),(1193,9003056068993060806820),(1194,122609573044256),(1195,8560262142083107954821),(1196,9003024536098215329940),(1197,3689691126247949647876),(1199,837764099563724943),(1200,1040432680335081608),(1201,4353927054535982473286),(1203,9445561727587401859217),(1204,125356406022196),(1205,17114833134),(1206,68726255534148),(1207,68725181661204),(1208,117110136447109),(1209,9076770979995400183955),(1210,118761685827731),(1211,140204511600855),(1212,103915996954748),(1213,140204511772897),(1214,4353927054535982620710),(1215,468400752277356551),(1216,9076811516241478312086),(1217,6789217052029918945372),(1218,139654017376430),(1219,314470321470415540720478142508),(1221,125908847091925),(1222,9445872504003733717197),(1223,9445746396616225038496),(1224,9445872500154570481824),(1225,9445746394417134698656),(1226,139653278580841),(1227,60480052568102),(1229,563007134804508708),(1230,1139531116745236676),(1231,17614238568165740802326436309092384812),(1233,127005942497455),(1234,76473782561664166830186631),(1235,604180029024648476529643274372),(1236,140200082030758),(1237,563013732344234035),(1238,1153061709319946447),(1239,16913170549),(1240,1035944471051493460),(1241,30830043577577798159613956),(1242,69827377815646),(1243,77681158607051135227404424),(1244,56631627014151),(1245,140754603122926),(1247,8449437547608159715461),(1248,1108016912322150575),(1249,9445881522744840306863),(1251,127005942522006),(1252,8560329700476370092167),(1253,12349259815),(1256,999900284091367574),(1257,1031448024491663570),(1258,563007134804705316),(1259,42041784819391696973260029895880982608),(1260,140200082055318),(1261,1071978770998018193),(1262,972895731307823239),(1263,954842291477291049),(1265,9335065929974743187604),(1266,139100905914530),(1267,1148557005549748384),(1268,1153061707843043503),(1269,32040223973969267557703684),(1270,9261364533069014925476),(1271,77380587570812985120686244),(1272,77380661402821424854696098),(1273,1153060605177274528),(1274,17114243222),(1275,9445579744734690410641),(1276,1837514832556367876),(1277,138553766936681),(1278,125358553505876),(1279,16913301621),(1282,57177356402705),(1283,454896551270432809),(1284,1139534413132218513),(1285,14161477798),(1286,9002857885867424759941),(1287,1747442840008957956),(1288,4612172464368527310884),(1289,32039670540121858879045636),(1290,6174711876),(1291,5704515592),(1292,53332018831392),(1294,69825498669088),(1295,382843355748802580),(1296,4280113054993776877613),(1297,15053020599039849799746),(1299,752191854459879465),(1300,572010485097603104),(1301,102266460979345),(1302,846778996876394641),(1303,74355727109842023786274917),(1304,495453140394049613),(1305,2751725573),(1306,7181500464),(1307,15053034108739421585474),(1308,7933045805483725848723),(1309,53329065574417),(1310,8523224517305122979973),(1311,604186074244249544311061151885),(1314,5704515606),(1315,307042076661112988414421516332),(1316,1098977826223456317),(1317,135254360129714),(1318,1761461),(1319,563013732343971891),(1320,10805764116),(1321,17114833111),(1323,29140078370836),(1326,139648782286864),(1327,4353900032388126597161),(1328,1108007568621101266),(1329,53332488609824),(1330,1144034165945630846),(1331,140754603163870),(1332,995359295028215828),(1335,103366241157280),(1336,16510263446),(1337,1108007568553975958),(1338,1013430876867518649),(1339,135254830145749),(1340,17114521813),(1341,9371914346387263750270),(1342,16913301571),(1343,138553766772803),(1344,563003285440167968),(1345,69827377799228),(1346,4612154448320481894436),(1347,135256373395622),(1348,563017031416119393),(1349,68727262240860),(1350,1139531666433941652),(1351,68727262117947),(1352,572024230804594735),(1353,7969952820925654245509),(1354,131407076245671),(1355,1148557009576886460),(1357,46731995906065),(1358,1108004270019068102),(1359,262472305868950137102397882384),(1361,851279296895164548),(1362,134153036538004),(1363,522476387627212836),(1364,626467786025566774630070681732),(1365,1135025313731870844),(1366,37783211994028203464949828),(1367,563007134804615245),(1369,4353900032388327940143),(1370,46731995906053),(1372,4280108551392136077348),(1373,69824827498575),(1374,1044961022799421573),(1375,35667149065323536439697440),(1376,16980025492),(1380,4280131071041889673284),(1381,16980025508),(1382,33551491928950896100589612),(1383,4280113054993441464356),(1385,96114288681861774722940974),(1386,135254360080550),(1387,14429864102),(1388,69826908086366),(1389,572022031244877918),(1390,418872699906048006),(1391,9076838541688271585446),(1392,134702322122836),(1393,1153022671824634001),(1394,77380661294714143345311906),(1396,4686022498754461556768),(1397,1026940575633997924),(1398,108312969494662),(1399,468429889805295621),(1400,127008023158934),(1402,14429888662),(1403,76170185763930494244798588),(1404,972895730300346391),(1406,572022031244574779),(1408,8043748802220791185540),(1409,123709689569415),(1410,563003286044188704),(1411,981902380337037398),(1413,118761685926023),(1414,752158315127275528),(1415,563003285574426644),(1416,8560329700476840444040),(1417,9445872510601272983739),(1418,981897982156111924),(1419,122408425186410819356295234),(1420,119688342092277903713206338),(1421,1004420928631717972),(1422,140202162454706),(1425,12349390983),(1426,68726725189692),(1428,1135030815786934396),(1430,9445687830027510120464),(1431,563013732344234075),(1432,9076770979996205965510),(1433,73752444949314404689027219),(1434,972890232742617221),(1435,69823657410009289765077124),(1436,77078245480485820719317014),(1438,139654017458350),(1439,981901280825409620),(1440,1468220762757849127),(1442,7674638256168252850309),(1443,1107986675349708969),(1444,55531511914501),(1445,981902380739747991),(1446,12349390871),(1448,9445746397715736682656),(1449,69827377872990),(1450,15302197353),(1451,454892702778163205),(1453,8744279165676620128324),(1454,3837377684775725506565),(1455,140204713099502),(1456,2150190453584401461496005454520324),(1457,88517196365909),(1459,6510313489),(1460,51682885648406),(1461,468400752277372945),(1462,6778708053),(1464,69826236964912),(1465,17114833118),(1466,572025878461734974),(1467,92369111253032),(1468,9076770979996407218326),(1469,4280113054993777008708),(1471,7859128219301800099880),(1472,126455112343654),(1473,32988906012692),(1474,8523368653935823323305),(1478,69825297277007),(1479,77380661434358717813817517),(1480,572024229798355023),(1481,53198824209243672341971077),(1482,468430988847120391),(1484,9445872506202488479932),(1486,522476937315917860),(1487,64877025083411),(1488,522469789684899860),(1490,5704802357),(1491,139654017433777),(1492,1144039660952993897),(1493,9003002018649834406021),(1494,6509740052),(1495,6510256150),(1496,6510313552),(1497,3557031958),(1498,6509994006),(1499,9408965511654300860594),(1500,936845489248239752),(1502,7248584771),(1503,8302034753247350358161),(1504,55529833930793),(1505,69825498636355),(1506,11275624553),(1507,5839020054),(1508,65289300052602024003633172),(1509,70126147096801536703266948),(1510,140754603065569),(1511,68727261798450),(1512,1062977070777933988),(1513,9076770979996205965462),(1514,9002984002601856114836),(1515,563000534513369133),(1517,17114243095),(1518,139102651064525),(1519,6510329873),(1520,69218973125759544209850500),(1521,118761685901447),(1522,14831853662),(1523,14227628085),(1524,8302034753247350726816),(1525,69827377815614),(1526,9445881507354093682848),(1528,1153060607929000143),(1529,9003051565391419875492),(1530,1013430876934627488),(1531,140754602827983),(1532,4990022473165680938140083596443780),(1533,5192923325414011220623765154676916),(1534,51131384594440),(1535,9076798003793396162710),(1536,140204712927447),(1537,98967321649204),(1538,127005942497446),(1539,9445746397715535364256),(1540,118209446723734),(1541,140204511707358),(1542,1099005318040723589),(1543,135254091694230),(1547,806208109000695828),(1548,1031425481885646996),(1550,140199679279254),(1551,4612208486565724725284),(1552,131407076245681),(1553,887308094182588581),(1554,1135006070466060309),(1555,127008962560169),(1556,1008905279020638229),(1557,32040297760945562395926534),(1558,32946955232168386186657838),(1559,16040902799),(1560,9335047913926496157736),(1561,76775866388575340004229286),(1562,68727664771132),(1564,8389320789),(1565,15503630505),(1566,382843355815747604),(1567,563013732008763428),(1568,140200082030615),(1569,122060287959238),(1570,11342758038),(1571,57179973738535),(1572,563013732344225877),(1574,2751627281),(1575,2515291169097210980392989583048770),(1576,16845684886),(1577,125906699329705),(1578,69825901387870),(1579,495453137709432877),(1581,123709689569413),(1582,53332622811168),(1583,8412679160296561352741),(1584,19275834343267866352692088810019897350),(1585,32038674249289998237229062),(1586,1008926177124515936),(1587,563017030409363489),(1588,122060287959187),(1591,4686022498755199959119),(1592,486444288650321940),(1593,119687567288493311217205314),(1594,8117540287063663362181),(1596,9076811512942943682758),(1597,130857387729065),(1600,572025878663061566),(1601,46733808074805),(1602,1144040760464621673),(1604,572025879938302012),(1605,3689713644246086500356),(1608,15235219606),(1609,1144040764491153513),(1612,8389402704),(1613,53332018855953),(1614,9445746397716005191887),(1615,130857387729111),(1616,15302156393),(1617,98966181159044),(1618,126455917649972),(1619,76473634902136037139185697),(1620,1013423726350483601),(1621,9408979022453518598306),(1622,8117540287062857785477),(1624,262472608174219032052875132948),(1625,9335065932723455115348),(1634,477416199010238508),(1635,477416199211565100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753783 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14540b081e90f89 0x158c40987af103a 0xcbc09881bb0ace 0x209406885730ade) (w 0x2a9a068c8071062 0x151a098c81d02c2 0x27d20d5c32f0ace 0x151c0d0872901d6)) (q (w 0x192c1978563157a 0x20c4412881d0a0a 0x186406842a9900e 0x342154c2a90f8a) (w 0x213a068c2a90c2a 0x183458e42a981e2 0x201a154c43b0552 0x3644df42f581e2))) (q (q (w 0x18644ec87c48647 0x2a5414141bf837e 0x20c40a48b5f125a 0x20c4296864b037e) (w 0x1ebc05182828293 0x18dc2b788bd02c2 0x93451740a38aa2 0x52440e80a30f8a)) (q (w 0x204c325857105ea 0x201c41880d10552 0x184c23b87808147 0x201c4188a53105a) (w 0x14d418f80968293 0x1ebc30286370ab2 0x15cc2b8829312ee 0x10aa0dfc8130c96)))) (q (q (q (w 0x6fa154c3eb086e 0x20c440380a30292 0x303c21740a381a2 0xb2c384873a81a3) (w 0x7540eb8363095a 0x1554412414986ca 0x1a5c0a48088837f 0x1a3c2b885750c6a)) (q (w 0x292a0a4c0a309aa 0x201c14781d58c96 0x1ec04d41d7849a 0x28ac0f683470682) (w 0x94c21a842f0e52 0x192c3c9860d04aa 0x68c2df8c9e80f7 0x204041807b051a))) (q (q (w 0x207409f8133010a 0x1ebc51d8c710ece 0x29cc3fc80cf0ade 0x224078849d0c96) (w 0x1ee3e286350d1e 0x52440981d70526 0x14f217ac8070146 0x66421a8825063e)) (q (w 0x754141860d0312 0x192c2b9807b05ea 0x224078849d0ae2 0x28c31a868f03ae) (w 0x1ee40381491026 0x13d2044c8cd07f9 0x2312051c4b70906 0x15742e641d788ee))))) (q (q (q (q (w 0x121417842f58b02 0xd062f8842e85e3 0xd1e178843d0fe1 0x4d409b81810eb9) (w 0xa7403287a486c7 0x41c3bf81810eba 0x1eec2428363018e 0xeb40a183470042)) (q (w 0xbc421d865b090a 0xd8e01f8106868f 0x1a1c2148627059d 0xdb43c1814313ca) (w 0xd1c0c384850cb6 0x1262167c2f10876 0x2eca1b2c28d0442 0x4940c0875f026e))) (q (q (w 0x10ec3de836501be 0x17dc2fc862b08ba 0xbc4242865b0be2 0x4961678347030e) (w 0x1742f6824911dd 0x1fbc284810304c6 0xaac30b81810ebe 0x61c06787d10d0e)) (q (w 0xeb40c387bd0286 0xeb21cfc0df01e2 0x1ef21d6c65b090a 0x914064843b1706) (w 0xaac0c383ad06ca 0xb3c092839f0d0e 0x196c24282f1068e 0x31343af412586da)))) (q (q (q (w 0x50c14e81810f4e 0x49432580c903c6 0xd1c0c38485059e 0xb3e0a08180824b) (w 0xd960aa81570c1d 0x49635884b30249 0xe7e3dd81870f79 0x10fa1d6c5f1150d)) (q (w 0x37c07e43b98bf2 0xfa625a8a668783 0x105e01081870e79 0x200c31383030d0d) (w 0x1e0c083805f0cfa 0x1ef430c80c70fa2 0x12dc0c0441b90f6 0x1ac420d81370ebe))) (q (q (w 0x106e32d84850ac2 0x106a1a3c4b7068d 0x1e0c17587a70292 0x106e0a181250d62) (w 0x1ac420d8187068d 0x2bbc5b088ea868f 0x1fdc15582e70452 0x31412f826514ae)) (q (w 0x1f3412c8161018e 0x843d2855f0ff2 0x107614789f28837 0x106a24cc0210f75) (w 0x8420dc7f50c46 0x1ac4175841d0932 0x30411584648993 0x18fc30c855914ae)))))) (q (q (q (q (q (w 0x1ffc4d880c1818e 0x32cc232c39d125a 0x1f3426485090cca 0x1ac417587a50ff2) (w 0x134e06287f70932 0x1a0c2c98465167d 0x31424c87f709a6 0x189c28483470cca)) (q (w 0x1e943fc87cd0992 0x107401086b105d6 0x12ac06044658d62 0x142433289b1075e) (w 0x1e943fb87f90f9a 0x1ffc20e849905d6 0x1ac420e80c50042 0x30623286590c9a))) (q (q (w 0x107424c82eb0835 0x30601086b10182 0xb8a20dc0210efd 0x50c0604465911e) (w 0x26943a540c18836 0xa0c2fd864b014e 0xb8c12188fd050a 0x93416186b102f2)) (q (w 0x28245608acb0072 0x106e332888d051e 0x13ac3f88c691065 0x10742bd84f10916) (w 0x1994570828f0836 0x218a20dc0c10d62 0xca4215441d8abe 0x221406d89e28933)))) (q (q (q (w 0x200a264c3eb086e 0x10763de87a7083a 0x643c184c90efd 0x2c044ba82f689a7) (w 0x174c4428bdd1616 0x10741a383eb086e 0x218a20ec6b10916 0x13ae3fa855f0d62)) (q (w 0x514278c43b09f5 0x584502875d07ae 0x3f2299c4b90abe 0x4d40a2875d00ca) (w 0xf4c21984fb01be 0x13ac2998cb281fb 0x1fc43d287f50f76 0x106c26986b1083a))) (q (q (w 0x12e407e441d8182 0x10ec3588cb3018e 0x164c169842881fb 0x3f453a8b3f1322) (w 0x3f621d83470d62 0x10a44f782c5058d 0xf6418685930736 0x12e464e42c78d62)) (q (w 0x1ac41638b3f05a7 0xf0421944eb8876 0x13ac65980c7194e 0x3f4504875d00ca) (w 0x1eec32587a5068e 0x30420d84d30fe2 0x31a45fc40fd883a 0x22145fd84b90552))))) (q (q (q (q (w 0xf0632583eb086e 0x1d2275c6b117e1 0x1a0c5cc86030c0a 0x13ac18b8b070b26) (w 0x189c07e848b0782 0x1ac420d84d3083a 0x228a03ac0c1068e 0x4d414989e50472)) (q (w 0x1cc3de86b105d6 0x1a1c32e846481fb 0x1cc26983c101fa 0xa4c06083470d62) (w 0x1ce314848b00ea 0x1d407ec7830539 0xe4c09642398182 0xa1a096c6b10586))) (q (q (w 0x132412a82eb81d6 0x8e432585d3025a 0x1ce03a829300e6 0x18142fb8b5b0d09) (w 0x27f44b0842b0fee 0x10ec0378329007a 0xe4c59f831d0972 0x192c1a386b105fe)) (q (w 0xdc2096c7f50526 0xca41a9888700de 0x8e625c8c6907a6 0x22741dc8b710fed) (w 0x15fc1718229046e 0x10ec11c8cb30852 0x1ffc3bf86b1025a 0xa4c3dd86191802)))) (q (q (q (w 0x32cc2c98428825b 0x31a439e431d967e 0x10ec11c8315110e 0xd1c096831d0972) (w 0xa12096c6b10efe 0xaac4f28193182e 0x1eec30c80c7025a 0x4b6149877f0c96)) (q (w 0x4b412682eb1065 0xa4c03987f10c96 0x2302039c0c100ea 0x1d6149829d01e2) (w 0x1d4039818701f9 0x33c56087bc80eb 0x1d7a060c1870172 0xa3c50489f305e6))) (q (q (w 0x1d43d387830d62 0x3f603981870182 0x4b61688b131455 0x1e0c096830305cd) (w 0x1e9c0a287bd0fa2 0x2c1a11cc6b10c4e 0xd1c11c85931952 0x37c3de86250292)) (q (w 0x28240a28101007e 0x41c032875f0f06 0x1d43d380c101fa 0x20320a4c073030e) (w 0x117c47f42398c6a 0x1d40a48c5f0182 0x1cc0c380fd0f7a 0x15840a488030cfa))))))) (q (q (q (q (q (q (w 0x30403a87a70d62 0x1cc0c380fd0f7a 0xa7608788fe8293 0xbfc2f68a6913dd) (w 0xb9c1558a1f1706 0x56462f8627025a 0x4d43128783053a 0x28240c381370ebe)) (q (w 0x1e0c35881370ebe 0x3f43de80c100ea 0x4b60a48073030e 0x183c5b885051009) (w 0x9ec01686790452 0x2141678b4b04fe 0x28241eb84c11952 0x4d41fb81370ebe))) (q (q (w 0x1e0c2ca86270292 0x164c583892d101a 0x1d43d38c711006 0x3042bf80fd0f7a) (w 0x61c3588347025a 0x10ec24c407380e6 0xcc17d40758972 0xca403a888718d2)) (q (w 0x12e4325843b07a6 0x3f60b088fe8183 0x2d42096c48d058d 0x31e20a4c43b0972) (w 0x6c0088b0105f6 0x26440a4837b002e 0x192c1a386b10286 0x1ce039827b8876)))) (q (q (q (w 0x25a13fc4b305e1 0x191c63c40978c86 0x18643dd429d8876 0x50c0a442c78c2e) (w 0xb462ed89aa859f 0xbae33a85d50ced 0xbc625385a50d35 0xbce18885690a49)) (q (w 0x25cc539844f1601 0x3cc07582f68607 0x41c01f8620863b 0x42a1a3cb490202) (w 0x1032085c65d057a 0x9821c9c3170912 0x945094261856a 0x41c20083fd007e))) (q (q (w 0x10c29c43b98202 0x1064dc81050082 0xf061f982551471 0x106e17c82fb0855) (w 0x107637b87450b21 0xb6a232c3c91461 0x11dc54786730ca2 0x61c01087f28933)) (q (w 0xa54160824e89a7 0x54c0ab8546849f 0x132c2628b1489d7 0x1ef4010839e898b) (w 0xfac3148364873f 0x14e643084ac8a67 0x1444207845f05d5 0x13341bd453d85fe))))) (q (q (q (q (w 0x15ae1f283fc8a93 0xdea2a4c4c70a91 0x13ec241848907a6 0x12244c7457389ee) (w 0x12fc25a837b0aeb 0xff225ac6af0ae6 0xe9456d45738bb2 0x5444a945798a6e)) (q (w 0x774291859b02ae 0x1f7a2bdc15702a2 0x16411a4599856e 0x1524325842a80b3) (w 0xfac21c8bdd0652 0x6400784170e96 0x192c2994549802a 0x2f742a4837b0cb6))) (q (q (w 0x6400784170e96 0xe841dc437b802a 0x11c41a1892909ce 0x185c3c981390192) (w 0x14dc5a085348773 0xdec1dc877e8a67 0xee623b82ea86f7 0x75e1bd81d70f31)) (q (w 0x140f482910ee1 0x9bc13b86310efe 0x5543ba81d70556 0x156c28480b902a2) (w 0xa466398b6883af 0x1c5438887830f62 0x17a420783070872 0x145422f847305fe)))) (q (q (q (w 0x1e4c3bc8a110a32 0x64007873d0c26 0x38c1484519802a 0x10e418387830e22) (w 0x14f42f2847315ba 0x97448887e505d6 0x32c05e873d0a32 0x156c2c081d7019e)) (q (w 0xdec3cc87930ef2 0x2e400a8019001e 0xa462318b2e83af 0xf7c41b873706ce) (w 0x166c1be83970f2e 0x1e0c3a685290afe 0x52c048862d0622 0x33c06580bd0e7a))) (q (q (w 0x54007801903ba 0x1e4c3bc815702a2 0x146605c87990c26 0xc44294857f0771) (w 0x9dc155879902ae 0x15260a881550c5e 0x1dfc23787cf122d 0x18bc13b82ab0a92)) (q (w 0x75c3c585190eea 0x55c0a881550172 0x75e1bd87990c26 0x179417f87b90cdd) (w 0x54423783fd0802 0x4243c1451982ae 0x19444c583c51446 0x19bc1cb84e70bca)))))) (q (q (q (q (q (w 0x15fc2cd84770272 0x146439e83110a52 0x15a43a6872b0c6e 0x774317857b0ac6) (w 0x1e4c3bc815702a2 0x3c1bd87990c26 0x4260eb80150032 0x307432280df1671)) (q (w 0x19bc3ce864d0bca 0x184c0a9815511e6 0x179c3358b828a33 0x262c3c185191512) (w 0x166c1b483970b7a 0x18b418885290afe 0x55c0a881dd0122 0xdec3cc861303c6))) (q (q (w 0x3c084877703ae 0x243a0eec0150032 0x22e437545198c26 0xf14388872b09be) (w 0x27ac184854d0ad2 0xf8c17f802b0a4a 0x54447f83fd0802 0x1af415786130f26)) (q (w 0x11bc28c85870afe 0x4243bb81dd0efe 0x6400781d70f16 0x4261bd8799002a) (w 0xa3c0eec9a90f39 0x54c0aa847711e6 0x16043958c710eea 0xdec3cc81d70212)))) (q (q (q (w 0x42600a8019001e 0x7412082930385 0x64007815302a2 0xdee02d8109002a) (w 0x402281c0df0a05 0x424281837b027a 0x75c281810303ae 0x50c4c941098212)) (q (w 0x424039878683af 0x184c064857286f7 0x1e643bf847d0556 0x15ec650450386f6) (w 0x262c3c545498a9a 0x15ce61a845f0fca 0x15ca2bdc48309ed 0x15ca2dbc7990c9a))) (q (q (w 0xaac321879d0c9e 0x15ce1bd85030f32 0xfac2b985b706c9 0xdec15585030c62) (w 0x1f9428e878a86cb 0x19c42bf815702a2 0x18c43cc86130556 0x193c0ee450386f6)) (q (w 0x54c0aa828f0a06 0x15220eec37b0f32 0xb32281cca10c5e 0x1439e863103ba) (w 0x3c1bd850302a2 0x3720eec0150032 0x641fc826f0c62 0xa3c12c8151001e))))) (q (q (q (q (w 0x3c0ee874b06ca 0xa720eec0150032 0x17644b7429d865e 0x3c460e436588fa) (w 0x17c400384ea86f7 0x15342aa85490f1e 0x1e0f1815702a6 0x1e2c2bf862d0a39)) (q (w 0x55c0a887e50ce2 0x193c0ee87770c32 0x1439e87990f3a 0x640078417000e) (w 0x7743bb82b7002a 0x6400784170f32 0x10f425a4007802a 0x1abc0a18bec82a3))) (q (q (w 0x1e1c0a1815082af 0x2f12084c0070212 0x4243bf800508a2 0x55456b4007800e) (w 0x3c003874b02a6 0x2542003c0150032 0xbe4113400f87ba 0x25541a9401585f6)) (q (w 0x10e421841098856 0x54600382fb05f2 0xfea0a9c45f1869 0x5561c385330bd2) (w 0x16fa0eec0c90e79 0x78e2a385430446 0x91c45c805f0391 0x16d447581b30492)))) (q (q (q (w 0x29343bb41c982c2 0xfe60788af0844f 0x89c0e480cf0e7a 0x1ce42a682ed0e52) (w 0x1a3c32581e30ac6 0xbf400382f906e2 0x7260cc872b0312 0x2a741a6834f00fd)) (q (w 0x1cac0b08a05003a 0x2e9c2a6836b05f6 0x152c2df822503b6 0x78c2b187390392) (w 0xbe41b8868f0c96 0x228a03fc2fd000e 0x16fc03f829301e2 0x192c17c81c90a96))) (q (q (w 0x1c1b8868f05fa 0x7a42b3872a80ff 0x158c03f87770832 0xbf417c868f03c6) (w 0x1fe00383710c96 0xbec03f829d18c9 0x1c1b5837706e2 0x10ac24e8b5280ff)) (q (w 0xbe4039843b0e7e 0x167c325800705f6 0x24ea0e4c07f0e9a 0x1c6c29941db8c9e) (w 0x192c00a42258e4a 0x8bc4344015800e 0x1c2439586ed1446 0x3c41968c450e06)))))))) (q (q (q (q (q (q (q (w 0x19542cf82ed0e52 0x62410b82a1075e 0x5424e833f075e 0xddc2aa81c918ca) (w 0x1d34003836b06e2 0x18c4206407f80fe 0x156c4698aea844f 0x18bc575429d8a9a)) (q (w 0x267a14ec55b053a 0x169c48e826303ee 0x1a6c2f0865707fa 0x5424e8699107e) (w 0x1ddc1768729019e 0x319445682f1149a 0xddc1b583710392 0x18d430b807f000e))) (q (q (w 0x5460788150802b 0x5632580150e7a 0x37c082805b0211 0x133c3a341098862) (w 0x190c0a841c9802a 0x4040ee80150e8e 0xbe40e4843501be 0x1d1c321800705f6)) (q (w 0x31920a8c139002a 0xdc41b58151012e 0x1c17d82f906ee 0x2f8200ac0150e8e) (w 0x1584002873d087a 0xdc400a8b0705f6 0x25e003837706d6 0x96404b85990e71)))) (q (q (q (w 0x5461ee801c812f 0x25c0e4c4170e7d 0xdac1b88015160e 0x103a04bc00706ee) (w 0x31c20eec49701b6 0x77439e42a18b02 0xbdc12c8417000a 0x25c00a8b070ac2)) (q (w 0x1c1bb836b06e2 0x1bc452f874c83bb 0x209c46986bb0ac6 0x179457580cb017a) (w 0x28445eb82650bc6 0x117c20282d10cde 0xbdc176872905fa 0x7f40ee80050e7a))) (q (q (w 0x105c39f85610c72 0xdac1b88015160e 0x77630c800706ee 0x2f42f488270069) (w 0xa845088515070a 0x7743cb87391336 0x1cf420b873f05f6 0x545838639000a)) (q (w 0xdc41bb86190ac2 0x1e5a0eec00706d6 0x584168caeb092e 0x1cf404b841705f6) (w 0xdc400a8b07000a 0x1584003837706d6 0x7742c082d0865b 0x1cfc04b82fb065a))))) (q (q (q (q (w 0x2c1c002873d082e 0xdc41bb8561002a 0x96406d800706d6 0x15a420b88d2812f) (w 0xb4617e862d03bb 0x40402080e10d91 0xcb62808639020e 0x8c4202c4a30da5)) (q (w 0x17442728463045a 0x4f41e78b670692 0x11cc231840488a3 0x174427384e5042a) (w 0x2f419644058b96 0x10414d809f0d92 0x21043a685011592 0xbe417b83c30792))) (q (q (w 0x7f4228801d00e2 0x1cfc2c086390c46 0x54583855b082e 0xdc41bb872905da) (w 0x25c395800706d6 0x17442c784048537 0x7f417687290536 0x105c39f85810ab6)) (q (w 0xdac1b88015160e 0x4e4311800706ee 0xdc41bb843d18ca 0xa6e1fb800706d6) (w 0x2392196c25901b5 0xcb420744058d5e 0xbdc16887390536 0xdc41bb8015160e)))) (q (q (q (w 0x25c395800706d6 0x117c15b82ea85a3 0x18a439c873f0b02 0x269a168c2d10c5a) (w 0x114600382d104b2 0x2baa25ac56911a5 0xb44228829b03ba 0x5458382f705fa)) (q (w 0x1c1b5837106ee 0x51a0eec0970e56 0x1cac17c80050aaa 0x774583873d012e) (w 0xdc41b58377002a 0x5645244097800e 0x51e2c08a1105d6 0x18c446981dd8e72))) (q (q (w 0x1cf421e8c6508ee 0x25c3bb829d000a 0x105c39f82fd05ee 0xdc41bb8015160e) (w 0x77214dc00706d6 0x319423b829b0ad2 0x1cf4318873f087a 0xbdc20b829d000a)) (q (w 0xdc400a8b0705fa 0x1ddc003837706d6 0x12d457541dd812e 0x774206845f028e) (w 0x1cfc002873d0c62 0xbdc17e8417053a 0xddc00a8b0705f6 0x1ddc003836b06e2)))))) (q (q (q (q (q (w 0x5441a94147812e 0x68a0a8c05b00ca 0x2b8c14184e913a2 0x4d409b801d051e) (w 0x544081810701be 0xddc20980b9092e 0xbec1b582f905ee 0x76002873d0e56)) (q (w 0xdac1bb843d092d 0x1ddc00e8665000e 0x1cf43328147012e 0xdc400a8b07000a) (w 0x76003837706d6 0x319405c81391961 0x1ca400e89d30f2e 0x51c39582fb05da))) (q (q (w 0x5458380050e7a 0x199417b88d30ac6 0xdac1b8837705fa 0x9345db401d800e) (w 0x24ec479864d0e8e 0xbf400e87390b02 0x25c3bb800705f6 0x11dc21e8c64803b)) (q (w 0x117c002873d081a 0x2c1c17d82f7003a 0xdac1b88377002a 0x5458381c9000e) (w 0x1c1b5837106ee 0x18c4002873c803b 0xdc400a8b07003a 0x1ddc003837706d6)))) (q (q (q (w 0x51c3958561012e 0x25e2f38c34803b 0x51e15b80c71706 0xac415c84e10da5) (w 0x5463f2847f08d6 0x7261f382810841 0x234a0eec3db06a9 0xd5214dc3510f36)) (q (w 0xe440bf80318062 0xa764698521040e 0xa3c4fa80531351 0x31bc0a84053849a) (w 0x5462c0864f11e6 0x139a158c93f140d 0xf465642d188e6 0xbee388830685db))) (q (q (w 0x7b217ec0e914f5 0x10ca1b5c28704a6 0x21fc2418a6505fa 0x4021bbc43907d6) (w 0xf9e09c8bc915f2 0xc0c24782b71069 0x192c5858747014e 0x10e41f5879d04be)) (q (w 0xcc41f343038172 0xc0c3e580d70e8e 0x18b40ac83771032 0x2e44c583110872) (w 0xc0e3ff814b0072 0x10c422783b7062d 0xdde32383eb166e 0xbb424484830021))))) (q (q (q (q (w 0x104c2f88074876f 0xbf401e8039076e 0x307a20bc3eb086e 0x2ed43e54433856e) (w 0x244c20b881901be 0x105e20b88190f6a 0x1ed420c81e90309 0x10cc41a44518606)) (q (w 0xbb4209845f0c52 0xe401e83eb02b2 0x12d609c81068867 0x244c3e584390865) (w 0x1ed4411861508a2 0xd02219c7ff0606 0xe41db84130972 0xcda1a0c43707d6))) (q (q (w 0x35c53287470972 0x89c20984890906 0xfac1a081850c62 0x2ae44154185886e) (w 0x56425e879d166e 0x10dc3da88230c2a 0x20640c2803d05fe 0x1ffc18184170866)) (q (w 0x89e2f88876830b 0x21cc4158c93114d 0x208c30a83eb02b2 0x10e401e82fd05fe) (w 0x2cca17ec7ff0606 0x275441a43378c62 0xd06209845f0c52 0xfac0ac803905da)))) (q (q (q (w 0x17d44b984128073 0xecc03581e30e8e 0x1a742b38b8506ae 0xbb61f58647065e) (w 0x20d21a0c341081d 0xf9a20bc615187e 0x267420488191602 0xd0405c84170ba6)) (q (w 0x1e7401c82ed1056 0x265441183eb02b2 0x1ffc181818505fa 0x61615b825e8073) (w 0xe63ff84390071 0xbb644a81970e8d 0x840ac84171055 0x208c01c880d0ffe))) (q (q (w 0x53c1608a0c85fb 0xa3c126879d1346 0xbf63ff863105fa 0x53e17e817d029d) (w 0x5640c2c0c70309 0x1f2c4068021106a 0xe43ff814f05fb 0x194049876c829f)) (q (w 0xb0424d8413087a 0x16c537820304da 0x6240d881b30452 0x29c41418c850bfe) (w 0x18c40ac879d138e 0x80e3da82fd051e 0x32145d481790ef5 0x19452e426d851e))))))) (q (q (q (q (q (q (w 0x9b414181890366 0xa3c0ac87b50406 0xb04176420385fa 0x80c0b988a30506) (w 0x53c17e8631051e 0xe601c87ff0f3a 0xcda0a7c3870069 0x1624175420387de)) (q (w 0x12cc5ff426d8572 0xbb62f186688573 0xbf60f981f104bd 0x12d2181c49d1609) (w 0x4219bc05b0172 0x6521a0cb010652 0x2740d5877711c6 0x1414606819b0c8e))) (q (q (w 0x25a46018ca50c4e 0xe3c58a409d8a9a 0x1f020cac44f0766 0x19541d7419b85e6) (w 0x1c6438d86ff1632 0xc7c452828c8357 0xbce29b85350312 0x89650c8abf0449)) (q (w 0x29cc26383410861 0xf9e07883eb17ba 0x2cdc07780e90835 0x105e00580da8813) (w 0x3cc219c0eb0eed 0x2fe05f86d088a3 0xe6225ac0330eed 0xc4414d43998b02)))) (q (q (q (w 0x14ec29b831f09fe 0xf0c2e78a91031e 0x241c327863b09ea 0x1f243e189b5093a) (w 0x1f0422f843d0c5a 0x143dd87e510a2 0x26d425587250dca 0xe043db80090f8a)) (q (w 0x184c65289070f86 0x10641cf87c90c9e 0x18b427f8520831f 0xb6c3e083790622) (w 0x8a42e6857f0b02 0x63c155829905c2 0x26d425581430c02 0x69414980090d2e))) (q (q (w 0x193c3e1863b0f6e 0x241c20c839f0f92 0x63e65280050f76 0x14dc2f7829f0a15) (w 0x162429084ff0a6a 0xef45b8429b8afe 0x193c31d83110536 0xe643e0862d0c26)) (q (w 0x12ac1e586ff0e5e 0x222c1c08009136a 0x143dd818f0f3e 0x193c3098907194a) (w 0x1edc20c839f0f92 0x13543e1863b0f8a 0xa6e1698b14831f 0x4d40a28a9b0ead))))) (q (q (q (q (w 0x2dc40f88b9c853f 0x1f0a0f8c6150b0a 0xef618f832f0a9e 0xf2e3508c2105c5) (w 0x342270c23316d5 0x13a624e80d181e2 0x1d5a281c1ab0a65 0x167443a450b827a)) (q (w 0x18b41c98b148a3b 0x10bc22b860e8727 0x183a055c0a70156 0x104c22983770162) (w 0x18b41f580ab0822 0xd42058c5050c8e 0xdde34e832f032a 0x3292229c13d020d))) (q (q (w 0x1534188898b06ee 0x2c21bbc43912d2 0xce44ee400d801a 0x2eac227869c8163) (w 0x1dd400680b10eee 0x252006c62d07d6 0x2c5418b840d072e 0x141431683eb001a)) (q (w 0x3419a8b30801b 0x3621c864707d6 0x256078864b0869 0x2c63de80050f75) (w 0x2ec207fc17701fd 0x4020bbc45f0786 0x3243ab80df026e 0x122c1eb842d0f76)))) (q (q (q (w 0x6540bb87bf09da 0x1efa0cac39f0762 0x6560ca87e102ee 0x30e43de4335892a) (w 0xf5e3dd81950f92 0x12561e9845b1629 0xe3c19a8ca507ae 0x18b428288d287af)) (q (w 0xe3c2a689690622 0xf5e65283d7032a 0xe3c58a83d3092d 0x2ec43df4497832a) (w 0x117c1e184970906 0x1ef424a8334892f 0xf5c24b87bb000a 0x251c0834335871e))) (q (q (w 0x24ec2c38acd0a6a 0x17942f483e50cde 0x9b409b83fd0802 0x120c3dd80c9151e) (w 0xf7458a87570882 0x1edc0bb87bf07a6 0x1f24309838f08be 0x1f0c31b83d7032a)) (q (w 0x1a7c3464177866a 0x66a0cac3b50762 0x1f2a0cdc57f0b02 0x240a19ac49d136a) (w 0x2c521ebc0c90272 0xe7a24bc4c7099a 0xa44f5409d813a 0x152e2388bb08a93)))))) (q (q (q (q (q (w 0x196c34186b10f7e 0x1efa2a7c1770786 0xf4c2b9c7571936 0x1eec1e18b1507aa) (w 0x16161cf81771316 0x16141ec83db0ae5 0x1eec1e186270a9e 0x153e1cf81771316)) (q (w 0x15ce2ce8c9f120d 0x18dc3e58cab0f85 0x1eea2c7c7750c6a 0x152e1cf898b0a96) (w 0x16142a581250f7d 0xf0c0bb854f0722 0x263414d4125873e 0xe7c21d86b104fe))) (q (q (w 0x152e32189ac8537 0x1dd409d87750b8d 0x28a41188a468277 0x4f42e785cb1432) (w 0x4ec3ab8231879e 0x1edc2a587cb0ae6 0xa6c3df81250a12 0xe7c4c5809d0f76)) (q (w 0x153e1ce86270cca 0x142404e87b70461 0x8c6332839f0ae6 0x148c07480ef15d9) (w 0x180c30284350a42 0x16de313868b0bf6 0x4cc04c80df126d 0x16dc2bf85cd0452)))) (q (q (q (w 0x125c09f8085116e 0x1d5c2b9839f0eea 0x153c35687cb0462 0xa6c3df809d073a) (w 0x4941cf898b0f76 0x3a4077807e8b8f 0x8a4099869b168a 0x15fc2e585cd09b6)) (q (w 0x22dc24b80850b6e 0x8c43ab85c7026a 0x153c35687cb0ae6 0x1dd458a8341073a) (w 0x1eec14d87bf024a 0x1fe1cf898b013a 0x1f40c480711151 0xb5415e859f0a6e))) (q (q (w 0x1f0c55181710f96 0x149435680370d16 0xe6c30184ff0a0a 0x164c2d9830d131a) (w 0xde313858f013a 0x8ec09f80830411 0x257a03ec77513ca 0x4fc457802d021a)) (q (w 0x15cc2e68229092e 0x1a2c3e5857f0b2a 0x2743ba807d10ba 0x196c1cf83f10c4e) (w 0x1d5c1e78c9a805b 0x1efc01b807f005a 0xe7c4c587bb0536 0x117c5d8402d824a))))) (q (q (q (q (w 0x15241fd4037805a 0x14140f1407d8226 0x14cc3e18647065e 0x106452984b10ae6) (w 0x1c641b9809d073e 0x1edc3e284410dfe 0x1ab432186a280ff 0x17a403f8928821b)) (q (w 0xf241e2807d0272 0x4343e58635006e 0x121c22787bb058e 0xe7c3e284410cb6) (w 0xde016845f0a12 0x13fc28285030f85 0x1edc1fb84930b66 0x189c04e84190f8a))) (q (q (w 0xe7c2b9863509aa 0xd4203ec3c50792 0x10e45ee83110682 0x117c03e8bb080ff) (w 0x1dd41cf807f0f76 0xfec2a483fc80fb 0x43652987ca80ff 0x4941cf803700fa)) (q (w 0x1ac40eb402d805a 0x49401687bf0876 0xb3c58a402d873e 0x10ec358812d04fe) (w 0xde0168569073e 0xdcc1b483f70925 0xc4419b835280fb 0x1f4092c7bb0296)))) (q (q (q (w 0x161419480370f7e 0x1f61cf836906e6 0x1eec118813b0ead 0x152c3e5807d1316) (w 0xe7401b87bf0c4e 0xda41b98585073e 0x28a42f18224825b 0x1eec32584e90d2a)) (q (w 0x1f2c2b9807d1316 0x4d409686ad05be 0x27420c87c50f6e 0xb42b187c30c6e) (w 0x1f61cf80370f7e 0x275c2f183c90a05 0x1274621412d8d2a 0x137c1bf81aa8277))) (q (q (w 0x179422f853307f6 0x4ec34a812d0bc6 0x185c1188757116e 0x10643ba87c50f6e) (w 0x1f0c31b8627013a 0xdc3df802d0ac6 0xdcc2c28329073a 0xe7c2b9807d06d2)) (q (w 0xca401b87bf024a 0xda41b98585073e 0x1f2c356854a80fb 0xe7a03ec39f00fa) (w 0x3c4179412594a6 0xe7c1d785e30c96 0x262a096c637013a 0x1fa104c39f01f2))))))))) (q (q (q (q (q (q (q (q (w 0x89462785e909ae 0xe1c50a407f9432 0x136c26c85cb189e 0x4b425084a700fe) (w 0x1f410487bb058e 0x27420c87c50f6e 0x158c3e186370a12 0x15cc01b87bf005a)) (q (w 0x19941cf81250f96 0x4b63058ad680fb 0x20410281a30a52 0x4fc04c809b0106) (w 0x8a4119857f0eae 0x26e3cf85cf0b96 0x1a5425084db00fd 0xf140d585330bc6))) (q (q (w 0x1eec163809b0792 0x10e41a6834b069e 0x4943e5857300fa 0x1f0c31b80370f7e) (w 0x1edc01685630ad2 0x19941cf84190f8a 0xb63138509013a 0xf7c01bc0c90225)) (q (w 0x10ac18f853480fb 0x151a03fc3df0bd2 0xcbc28285630446 0x26e2dc85bf0c8e) (w 0xb43e083bd073d 0x8260bb883a824b 0xe7c1f5807d0f75 0x1ac410481d680fb)))) (q (q (q (w 0x17dc03e87bf0876 0x1f6016839f0c0a 0x1eea0ebca290449 0x117c63a82099252) (w 0x10ac00e83b309c6 0x192c58589750276 0x1dd41a080730f7e 0x4ee03e839f162a)) (q (w 0x4ec111c0730a55 0x1eec361894e8277 0x131435142258cb6 0x8c61de87cb0c86) (w 0xe7c24b83d70859 0x4ec11280730f7e 0x4ec32d8231005a 0x4ee01687c1073e))) (q (q (w 0xb43e083bd0219 0x129c2bb4225873e 0x1f2c4838503078a 0x1edc3e1850114a6) (w 0x2741be84190f8a 0x2f743dd802d0f82 0x1cc3df839f0276 0x2cd428581088463)) (q (w 0x3a400e8109861e 0x1efc09d8225113e 0x8c4439864700e6 0x43209dc39f00fa) (w 0x4361cf813b0c6a 0x43435681250f95 0xebc2f28036824b 0x10b4439849d0f86))))) (q (q (q (q (w 0x1efc092807d073e 0x43435687cb00e6 0x140409c81d6806f 0x1f143db87c3120e) (w 0x27403987bf0832 0x1f2c31a802d0f82 0x4ee1cf810d0d5a 0x191c2158109092d)) (q (w 0x3bc074801d0276 0x49403e839f006e 0x2eaa01bc0730f7e 0x140c00e839d01f2) (w 0x241c074850108ca 0x1a7421688870f86 0x1eec3618bdd092e 0x1f2c31a8125006e))) (q (q (w 0x1f143db810d0d5a 0x1f0404e839f0832 0x1cc3df807d005a 0x1bb4381831a806f) (w 0x129c5c88c470cae 0x14dc2328503078a 0x294c3e5890703e2 0xe7c20c87c50f6e)) (q (w 0x1efc3e186370a02 0xb43e0809d00e6 0x127421c8208805b 0xe7c03987bf006e) (w 0x27603987bf0272 0x10d406f82231489 0x10e43dd807d013a 0xe7c0168647006e)))) (q (q (q (w 0xb61cf802d065e 0xde21688870865 0x1f627d817709ed 0x2f5204cc7510131) (w 0x10b42f8849701b6 0xcc400580130862 0x27607783eb0872 0x36e25d86af00f9)) (q (w 0x2f92077c02d0f91 0x122458a40f9893a 0x3e43df84b90213 0x224424b40f9889e) (w 0x115405b40f981f2 0xdc2288341085e 0x1dd404e83130eee 0x114201bc0f907d6))) (q (q (w 0x10442f8842f0626 0xde07c83eb006e 0x104c04ec5f114c1 0xde07c83eb006e) (w 0x3e401b809d17a9 0x192c217403787d6 0x86c3f182ca813b 0x1c1c327869910ea)) (q (w 0x12740e940b78e42 0x1efc1f5864b085e 0x89c43f40f981de 0x54207cc3eb01f2) (w 0x1f041bb87c50f6e 0xda41c984c90f92 0x29c31a836d07d6 0x1efa086c03701f2)))))) (q (q (q (q (q (w 0x3e406f810d175a 0x105a07cc0370172 0xfac04e40138026 0xdc05c810101be) (w 0xdbc22e40378272 0x125c01b409d881a 0x12e458a403781f2 0x1efc07c82c90966)) (q (w 0xcfa01bc439006e 0x184c64440f99396 0x49623b80ee821b 0xf6458a865f0d45) (w 0x1abc15484f30762 0x1f2c32184370976 0x4943df413b806e 0x422092c45f0276))) (q (q (w 0xc7457841098906 0x104490413b8626 0x10631b85011566 0x5de5b889270219) (w 0x29c017804b0e79 0x82651f839a83e3 0xa42111c6390471 0x78456a42258c36)) (q (w 0x10bc216860d063e 0x9418341e181e2 0xff41c2895a844f 0x843e6423187fe) (w 0xccc38542338fd2 0x9f436342398c92 0xa32139c24d04e6 0x166a13ec649033e)))) (q (q (q (w 0xa462938523072a 0x2d44e382bf04d2 0x18140ef862f0a0a 0x2ce05983f307de) (w 0x2cc30788f91865 0x18bc3248505049a 0x2d60ef81e50032 0x29c4e3826b0521)) (q (w 0x197415180b504e6 0x77c059860f054a 0x18bc12685050c92 0x148c10582cc8167) (w 0x14140cf81ed02f2 0x2d605980190c5e 0x2d412680a70519 0x82c13b40a78c92))) (q (q (w 0x2d631781790a46 0x2d40f680e704f9 0x141400c80b3014e 0x141411c4019849a) (w 0x1cf40c3874a814f 0x141455e8019014e 0x77e55e82f88167 0x234c291823915d9)) (q (w 0x183c1fa836d0b36 0x934282864911f2 0x2ce05980190c5e 0x149c01d823905ed) (w 0x9342828179016a 0x78a05ac0190c5e 0x192405382f906e2 0x2d405980190a0a))))) (q (q (q (q (w 0x77a053c505157a 0x67c13e87e700aa 0x641268505014e 0x24e417b40a7800e) (w 0x5f400e40b38a4e 0xa32059c62f0166 0x2cc0d087e700aa 0x1c00c824d0a0a)) (q (w 0x1c2a053c649014e 0x166a059c6490672 0xc6413b8523057e 0x141417b803b15da) (w 0x5f400a403b8c5e 0x2d40f6803b0a4e 0x19242a384eb033e 0x2cc00c862f049a))) (q (q (w 0x29c1978505014e 0x6642287b2802b 0x1e9a00ac5630029 0x2b7a01dc7a5030e) (w 0x740d085050c92 0x26140f28662814f 0x120c2448344816b 0x1f044b687c88343)) (q (w 0x796063879083bf 0x82e51988c30d75 0x21d2134c293168d 0x2e02135cb750436) (w 0x1ab449642738aaa 0x6be2b281ae84ef 0xb2213ec6311129 0x504654428d897a)))) (q (q (q (w 0xa6e21e887e8523 0xb4a151c65f07d1 0x187c0fe42a58876 0x3e0a0800e83fb) (w 0x31220a0c4cb0329 0x18fc17441958c3a 0xaf62b7841c8553 0xbb2130c61f04c1)) (q (w 0x191c20442bf8baa 0xb4e1ec84948593 0x1a0203bc63b00ed 0x186c15842d5817a) (w 0x1fe2ef807e8563 0x2da0a8c55b02a1 0x154402040b795b2 0xb7e2b087b28083))) (q (q (w 0xb7a174c5551051 0xbb600281871872 0x61c4fd801505d1 0x38449242f3800a) (w 0xc7c21380df01c6 0xbcc3e48c25184e 0x1fa44fd82e90a12 0x18e40c383e1000a)) (q (w 0x792176c2ed1872 0x2a2c2a442f380ca 0xd9a187c3fb07fa 0x3843d8824b0e62) (w 0x4400e424b81c6 0xc6614782848023 0x149a18dc61f179d 0x21c2199c563062a))))))) (q (q (q (q (q (q (w 0xcde32385050ac6 0xce60c380210fed 0x20121a6cba10a71 0xe9c5a943398672) (w 0xe845a9434f874a 0x843d2436d8746 0x86c29d436f8f66 0x12dc2bd4371842e)) (q (w 0xfb424189d286ef 0x53e0a788a686fb 0x7721c9c8cf0505 0x57c36241dd861a) (w 0xfc42638094872b 0x244188829c8737 0xb3214ec62d0a0a 0x31cc20143a792f2))) (q (q (w 0xece35d86c50763 0x2b221dec4710ff9 0x2e3a1f0c6150aa2 0x69c08342c5858a) (w 0x288c16841a78202 0x1da4251849f06ce 0x138c088885085a3 0x4462528463088a)) (q (w 0x29da1f4c4a504d5 0x133c01b87cb0c86 0x2d9a1f8c0370f96 0x10263ab83f588ee) (w 0x70220bc39f0f92 0x15fc2b185050c5a 0x8a417a85cd0f82 0x289c2a241c18f3e)))) (q (q (q (w 0x10762b185050122 0x288c36281391185 0x16041128aef0ba2 0x1f02215c7b70f8a) (w 0x12740dc842b083a 0x18e433086410d52 0x1ef4058839f0f92 0x69c01386c4883b)) (q (w 0x174426e8a231186 0x129416d892b0372 0x1f2c2d385a50222 0x2c40e0859d083a) (w 0x105c120879f1806 0x18e43db87c5052e 0x8a41cf87c90f7a 0x38401383b28223))) (q (q (w 0x28ec09e834901c6 0x1e7c60187571202 0x1dd4088888f1456 0x1f243de87b70f8a) (w 0x283a013c229073e 0x194415f81118de6 0x284449d82eb02c6 0x5420e0c5810aba)) (q (w 0x18f43fd42978c6a 0x11f406485188693 0x105e07783b38b02 0x1afc45c85a905e9) (w 0xafc183870d0e22 0xbac0ae81630ca6 0x16042ae8a111276 0x6b437542bf86ba))))) (q (q (q (q (w 0x77c28a8421013e 0x199428485e30bca 0x16043e3835d0c36 0x3bc2ae88c30c72) (w 0x10760d68bfc83bf 0x27c0d38715044d 0x108201ac8c3006a 0x266c2f4841d0dd6)) (q (w 0x77c3f280350a26 0x4943de8639173e 0x1f141ae87c7057e 0x1eec2c0861b0f6e) (w 0x2a0a04fc0ef0aba 0x17442d788f3083a 0x1b143a48367155e 0x1edc3e28b9f0392))) (q (q (w 0x230c0b185810c36 0x1742092c0ef0aba 0xa040d686ff155e 0x1c6407081b9020a) (w 0x230c09283271216 0x160430d87b70f8a 0x105c04f80ef0aba 0xa04615410582c6)) (q (w 0x2b3c01a8b9f0372 0x230c0828a111336 0x15743db87c5013e 0x18e407785810c36) (w 0x105c3dd83f10f7a 0x109204fc139006b 0x179432886530496 0x2abc1d181c118ce)))) (q (q (q (w 0x1f1457782f50ba2 0x160430d855d0f6e 0xfc43de863901de 0x41620b87bb006a) (w 0xaac3f2864d12f5 0x49632086af05ce 0x8a409281510f95 0x1f0c3db87c5020a)) (q (w 0x4d41f887bd0c72 0x3bc20b87bb006a 0x542082c09f0f7e 0x3bc31c87b70f8a) (w 0x6b409287ca835b 0xfc43de87c30452 0x105c3dd8035026a 0x49604f87bf01de))) (q (q (w 0x1bcc396813707a1 0x4942e886eb155e 0xd404f81050502 0x186c2ae87b70f8a) (w 0xbd201ac0ef0b02 0x2c5204fc5810aa6 0x12ec25f80b10536 0x26ec35086a50c0a)) (q (w 0x41632286af0546 0x4961bf84731761 0x444329846f1275 0x6b62c082250da6) (w 0x4963db87c5024a 0x168409281050f7d 0x27c0ae81630b3a 0xe643e58b9d14be)))))) (q (q (q (q (q (w 0x186c2ae863707c2 0x3bc01a85010b02 0xda41b98490813f 0x5760b78a3c824b) (w 0x1c9c05b85c30219 0x11cc23184a50c6a 0x18d43db84e515d2 0x3143e484a50c9e)) (q (w 0x1f2c09c84a51256 0x7060a887c082c7 0xda414d83b71795 0x244188856311a6) (w 0xd43e0862d0a0a 0xd621e852d0f3e 0x8e405a89450eed 0x31ec0d78c2706fa))) (q (q (w 0x159c324862d0a0a 0xbb43dd80350382 0x3143e481630f7e 0x1f2c31a87b70f8a) (w 0x2d4c2378538816b 0xe0463781db032a 0x25a4327859d0b02 0x159c3e488a10f82)) (q (w 0x1f14016832f10de 0xb1c3dd86350f6e 0x1f2c05a87bd006e 0x7fc0b6875682c7) (w 0x8146118a050366 0x119a0b6c79f02b2 0x17340f782990456 0x15fc2cd810d0cde)))) (q (q (q (w 0x193c332839d06d2 0x234c0b68522835f 0x17dc04a416d9806 0x199444581af02da) (w 0x300c3cf87b70f8a 0xda401b87bb058e 0x2cf41df83bb01de 0x67c2a0853f0b7e)) (q (w 0x58c2ce85050312 0xcdc3e580b50f7a 0x327c3e080b50f7a 0x25605a87bd0f82) (w 0x10ec16989750969 0x1e7c04f8094816b 0x804091409582c6 0x11840b881c511ae))) (q (q (w 0x3be0cc8c270aca 0x226c230815d0e39 0x1dd443580ef0ace 0x3be1498199012a) (w 0x1e7a091c4cf11b1 0x2ee20aec0ef013e 0x9c0bf875700da 0x1efc1038391140a)) (q (w 0x14844698159040a 0x1e7c1888091006a 0x2c43168505073e 0xd635782a2804f) (w 0x3bc0ae80270f81 0xc5c2cb8b14804f 0x158c01341638c5a 0x3bc601815d0f82))))) (q (q (q (q (w 0x7b447c88e6804f 0x23e40bd816282bb 0x1f020b1c7750cbe 0x363cf800d013e) (w 0x1b40ee839b1629 0x14142d88b670eae 0x158c05a87bf012a 0x3bc3cf809f0f82)) (q (w 0x1efc237832f0016 0x27c3e08563016a 0x1e7c016832f0f92 0x2e3dd800b01de) (w 0x2a05ac0f1010d 0x2e0778027001a 0xcbc21a83f3014d 0x192404f87c1099e))) (q (q (w 0x1144077879f012a 0x1eea005c0270016 0x241c393400d87e2 0x137c1c1866e804f) (w 0xfd43e4409588e6 0x29e09f8757005a 0x181c0d1829303a9 0x3be325881f0246)) (q (w 0x167c18785e903ad 0x3bc3e584a103b6 0xe843ab80810106 0x11bc5408a1916ce) (w 0x1f143de83f10f76 0x184c05386370f6e 0x1f0c2aa802d0f92 0x4a4095800b185e)))) (q (q (q (w 0x88414981a28103 0x181c628827900a2 0x2c3e58645103e 0x26d2077c1290256) (w 0x1f0c07780270102 0xb43e480a70016 0x1eec181812e8103 0x1f2405383f101e2)) (q (w 0x2140b140ef805a 0x27c48087c10eae 0x2e72042c6030f3e 0x5bc0b387c10336) (w 0x7bc04281a501fe 0x1f24309877511f2 0x7e00f8603005a 0x9a43ab89010f3d))) (q (q (w 0x181c3bb801f0106 0x302c06f80e701da 0x2c61787c3025e 0x1f2c370877d0c8a) (w 0x1ef4058802705a2 0x1edc3e2808101de 0x155401687c9014e 0x1f2200fc00b0f86)) (q (w 0xd62040c02d0efa 0x9044f8825305ba 0x26411f823b1456 0x3b43bb877500da) (w 0x9c3e5864501ce 0x20409980f10f7a 0x2c01687c9014e 0xb43e4801f0812)))))))) (q (q (q (q (q (w 0x10ec06d401f8272 0x1efc1fb829f0162 0x1e7c0058ca5003e 0xf6442140278526) (w 0x1f425f8b150212 0x50c016c43d0d5e 0x1abc15180270f76 0x2fa2013c01f0f7e)) (q (w 0x1f621e8b150212 0x85c2e7844d0369 0x2a3c33782db1522 0x1cbc03e8bf508be) (w 0x50c00484ab0dfe 0x10f41be80370f7a 0x27c3e087b70f8a 0xe045f582930f3e))) (q (q (w 0x26d424e89070c9e 0x329431b80270f96 0x1f2400587c30c26 0xde00f87bf00e6) (w 0x2c4325843b03c1 0x241c4da849d006e 0x1f0c31b80270f96 0x7c3df80730f92)) (q (w 0x782013c00b194a 0x32943e18637120e 0x1efc21d864b0016 0x294201bc49d003e) (w 0x1f606d80870192 0x127401b87cb0d5e 0x32941fb80b10876 0xde00f87bf0016)))) (q (q (q (w 0x1f2c35784bb00f9 0x1f243e18037136a 0xfdc058843b00e6 0x7c3df800b194a) (w 0x442006c00d006f 0x193c48380090702 0xaa4202802b0f96 0x25b417f840d173a)) (q (w 0x329430987b70f8a 0x140400687bd087a 0x1f242c0800b0f86 0x1f0404f879f00e6) (w 0x1efc01b87bb13a6 0x15a40e0407d803e 0x414040c7cb031e 0x1edc3e282690b7a))) (q (q (w 0x1cc3e487c30c6e 0x343de800b194a 0x1efc084807d0c1a 0x20e01b87bb003e) (w 0x50c01681770f95 0x27c3e082090afe 0x1cc3e487c30f3e 0x18242fb80270016)) (q (w 0xfb458a830b07b2 0x7c3df810900fa 0x20a013c0370f76 0x42403e80270bfe) (w 0xdc3dd801f0f7e 0xb419a84f4804f 0x1cc3e4800b0f86 0xdcc01b87bb087a))))) (q (q (q (q (w 0x7c3df802707a6 0x7c0a187be80fb 0x20c01680808107 0x1f0c31b87b70f8a) (w 0x7c3df80730f92 0x1ef401b87bb0016 0x2060138373001a 0x6d40d8802302d5)) (q (w 0x1b4c36b8a91042e 0xe042c48a8f0de6 0x241c0048beb11e6 0x1f43e5845f0c9e) (w 0x1e7c04f8143005a 0x9c1b9839d0102 0xdc3dd800d0f7a 0x1cc3e48613194a))) (q (q (w 0x1edc3e2801f0f7e 0x2e00587c30c6e 0xc22006c1150801 0x158c14e401f8052) (w 0x361c3800c804f 0xa61e284a309bd 0x162016c65f12ed 0xde2e585cf03ea)) (q (w 0x2a02cc9b70581 0xb0c005407d8582 0x20e1c289048103 0xb04127827d15ed) (w 0x21614a87990c62 0x8414a89710725 0x64c0cb8084810f 0xd4a042c021010e)))) (q (q (w 0x21e21e837d1652 0x18c04cc7b10805 0x27e09c8101020e 0x126c0438817094a) (w 0x1ecc3f4882d02f2 0x20d455280b9074e 0x1cfc026805700a6 0x9f41268631141a)) (w 0x21e14787990582 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,6980034645),(3,163),(4,69826371084375),(5,1474612),(6,4021804585968812400673),(7,123709823836305),(8,981897982155833478),(9,12080816263),(10,15504023733),(11,119860593524871),(12,76168525291233337877897256),(13,119860593524883),(14,9798992004),(15,1459221259950268437),(16,16980287575),(19,76170850062925117764567208),(20,53332488675407),(22,140202833830103),(24,8560226107788530851973),(25,1044953874766020741),(26,17114603739),(27,272378849014286535341637959696),(28,139649050722388),(29,1139528367697362984),(32,17614360282423148789742580150055354372),(39,9076843046387410083975),(41,17114243207),(44,636364051308989922481179598984),(48,15089828501747421814793),(57,2072801),(58,1108009217821393103),(59,572014334193483838),(61,876630),(62,103915527094324),(63,609133602681357481412095959123),(64,16980090932),(65,563017031415865413),(66,959366237774643287),(67,5111734261040192050553002881155159),(68,4280059002999605207060),(71,103366442426513),(72,127008962683044),(73,5152286701149149529560269030826120),(74,4612235521360111845453),(75,68725651243059),(76,262472608248006008347109285892),(77,1144045712361316558),(78,2787925302296982284059550938786404027631575174),(79,32040113311524170940882964),(81,8302021240249244057760),(85,4990076945549871644891738849583251),(87,6788973833459308675159),(89,1044962122311327879),(90,140754602934487),(91,2576175540340363560794296261558333),(95,25995041365457279079464964),(96,1044958823038181538),(98,139103724535895),(104,1108007568621101240),(123,123155436830816),(124,6789077428895189098590),(126,3726656680787848798228),(133,139100771729555),(134,69827377856572),(135,51130847756321),(136,262470492258846274375257702404),(137,53332018872340),(139,29139809861637),(143,2353021977261412141442458062061574),(146,1135030266232471759),(147,56631157776391),(150,15235473574),(152,8412237773999182356521),(157,1040449725718372514),(160,9445881502405955821775),(163,8389361717),(164,1153045214095073440),(165,125908511531156),(166,544758907138607916221928480809),(167,19276016979050739927016211555368976390),(168,4686036009553947828290),(169,121504424476732),(170,3635182099913715528865123068074765212919119949),(171,140202833838288),(174,631423173033954123608208277666),(180,10773348923201055662084),(191,810742502202318980),(192,9445746397716004733073),(193,1026915284316102788),(194,8389042212),(195,16979255381),(200,88859885123836129285840932),(202,68726725238869),(208,8302030245798761267240),(209,1035923583082487942),(211,15089828501748629897236),(213,809651172998585131979917328450),(214,170158797780176935780301054120569648545796),(220,64877494984723),(221,140202833797318),(222,4686027002354558885958),(223,15435915369),(227,522450546083667988),(232,2150175607069896720337864199553028),(233,8389402718),(234,14429913266),(236,1806001728584532012),(240,609133602681357485810545131623),(241,76775866388575340004491462),(242,3556909064),(243,8389304373),(244,1026920227353051177),(245,4538430527368699109414),(246,102266259734690),(248,954846144130785364),(254,68726724976693),(257,972894630655205523),(261,14647106643979600658450),(262,65894242622850079749456006),(273,17047404663),(274,563009333828001883),(280,287232315396014388202356916228),(281,68175560081475),(284,127558852821127),(303,32988905898004),(304,562979093835259945),(307,3318039),(309,4686036009553142407215),(310,8389361709),(311,846777897163456660),(313,15436415081),(315,17114833103),(317,16980386007),(318,959370087072440467),(319,9445872500154771898583),(320,563013732344258651),(321,12349390998),(324,531476439183843350),(325,46732801212438),(326,15101255893),(328,123708950888593),(331,572025879267156034),(336,563005482315620372),(338,1153045214430683343),(339,68727664451629),(344,4612140932571314167849),(345,10134233141),(348,9076811514592278274198),(349,572024230804701231),(350,37480722248663321169739820),(352,103915996954786),(354,9445881522748866887853),(356,8523395679932774629508),(358,134153036538020),(359,140752589611215),(360,123315045764145495862165536),(362,63775231475731),(363,36876591452319023966339091),(365,37782953658532082238308398),(367,138549740404841),(372,138553901154409),(373,68726725247036),(374,712789),(376,69825498570814),(377,3557105681),(378,563010433339228201),(379,887298196832829572),(380,896305396087570564),(381,1787975236655292420),(382,29140346839060),(387,1459212463857246212),(388,1459221259950268420),(391,2535588432772113107863176143814732),(396,135252078379174),(397,8389042226),(398,968382232652865668),(401,8449568153646822473861),(402,1468220762757849094),(406,81923415244853),(409,9003051565393433100421),(412,139103657705574),(414,1148557008704086178),(415,572014334193680422),(416,981902929958592674),(417,6510190624),(418,981897982156013608),(419,32040260876468462656159764),(420,572025877991931983),(422,19275956112012469938401830538656104468),(423,69827377619015),(433,17593729712135),(434,68725181480980),(435,15053020595190753755202),(437,9076626842265591234710),(438,69827377635407),(439,756672912958324776),(440,4353900032386247680047),(442,5922750836580503042458089861316612),(443,9445746396066469290144),(444,4353900032388126728239),(445,140202162405542),(446,125909182669013),(448,4612235521360984342605),(453,1144041314314469545),(454,123154966773793),(458,123615100264526885496700934),(467,1098977826559000700),(468,38387453479846891496267846),(470,16443179174),(471,69827176489054),(472,1010278759624158793230117781536),(473,8389435477),(475,8302007727800624390277),(476,68726725287996),(478,1135023662652203101),(480,118207835963539),(485,633902378359595182179011231928),(491,10134233173),(499,9335160505567052210338),(500,4686036009553343733807),(508,15503909077),(512,50583239688212),(513,15053020599040118112288),(515,1777731),(519,990910679573102740),(525,609133602681357510002217107588),(529,51682885550102),(532,1153060608667254972),(534,999917878962077846),(543,127005942497449),(553,53327656263688),(557,127008694296791),(562,495453140394188877),(570,69825901322327),(572,35062575457030233252995092),(588,309520072691940993088767885358),(599,311992929976338370547801489474),(616,7181500496),(617,139103254085719),(624,57177356419089),(632,9445746397715669581984),(636,1319609671501783044),(641,1416257951662916387425514779833073013145305154),(643,15436906723),(646,302093037177446991626880040997),(647,69822255232231323395088406),(652,563009333223923732),(653,13221240917),(654,1076430138319487070),(655,122604070322279),(658,1062977070777794724),(663,1842008535035191302),(664,572016533283668015),(665,807172572984498698003656917070),(668,262472306053458114634320543810),(670,534854477731978009061391564837),(693,522468140014272531),(694,972886384317177865),(698,9445746394417000456352),(700,314472437348917348592530284582),(702,47831507435527),(710,68726255427661),(712,13429788191944442740780),(716,68726255165481),(730,454892702778335252),(733,139654017630382),(734,131407076245678),(735,139654017433774),(752,69825297104947),(768,495453140528324615),(776,3837242549296160636935),(793,102266125434927),(819,563003285440184340),(836,46733271195701),(845,69826371108926),(846,127008492937429),(850,140754603065566),(851,103366442352689),(858,1751936540138848260),(861,1787965337157812228),(864,1823994134176776196),(866,1842008532686258180),(870,3350793),(871,3318029),(872,3173137230899041058820),(873,262470492037476332793191841836),(874,3350807),(876,3219749),(877,3252517),(878,1008928926910283980),(882,3252519),(884,1328598175166021636),(885,57180980633648),(886,1769972931565568044),(888,1783483730447679532),(890,1819512527466643500),(891,1842030525603495980),(895,14499618272979467206722),(903,17114833121),(904,3252549),(905,3318085),(907,3187015),(913,224307217989731),(914,14610298737421724516418),(915,572025879535558743),(917,756685010740740136),(927,1134987379439861884),(933,963850593599782998),(935,1008886589873487968),(941,1384583),(951,4612208489316315996180),(953,9445881522749001482414),(960,138546250604636),(962,9076811516241478566038),(964,7969952807730374049939),(966,15436906601),(977,3984965149811403989012),(984,1842020080779714564),(995,59380607868999),(1001,7268503610982702424105),(1005,19275956037725488262696618095085256710),(1007,563005482785480745),(1013,1031448024491663508),(1034,727940178934488086356751859717),(1052,572025880072405054),(1054,4353900032388126875727),(1062,135252481081510),(1064,69827377725500),(1065,1112492474201464965),(1066,118211795656837),(1068,138549270642784),(1069,4353927054535982620742),(1070,1148557009576755388),(1074,140204712886453),(1075,140202833838296),(1076,60480052396080),(1077,127005942423702),(1078,140200082030742),(1082,572025880072536158),(1084,572017632124526614),(1086,6510256196),(1088,572025880072536126),(1091,122060287959175),(1092,3136216737647807332357),(1093,69827377872958),(1097,2150158270771006118243477641109550),(1099,1112516666678870180),(1110,572022030372397118),(1112,522464290582978580),(1113,69825901346878),(1114,15302557813),(1117,69825968529475),(1118,59380540940324),(1121,47831507533831),(1122,68726255484988),(1123,846777896760828064),(1127,138548599619708),(1134,37783211994028203464687652),(1136,2515288692008095909553917974298668),(1140,563013729055580196),(1141,3837377660034230853670),(1142,454892702644117542),(1144,1476534280),(1145,69827377856604),(1146,522468140014780469),(1147,53332018872373),(1148,1148555905367113890),(1151,414377898519330836),(1152,53329065590801),(1160,4612172464368527114300),(1162,563013731270418492),(1164,4280027468455894876180),(1165,3837206520499544596488),(1166,46732801359908),(1167,572022030506639422),(1169,5839167529),(1177,1031449124270817376),(1178,495453138984509485),(1181,68727664844892),(1184,12148064406),(1185,9371909852130196578344),(1188,53332153114677),(1189,307042076661112990063823175724),(1190,55528894382085),(1192,1013430876867526816),(1195,8560262142083107954821),(1196,9003024536098215329940),(1201,4353927054535982473286),(1203,9445561727587401859217),(1205,17114833134),(1206,68726255534148),(1210,118761685827731),(1211,140204511600855),(1213,140204511772897),(1214,4353927054535982620710),(1215,468400752277356551),(1216,9076811516241478312086),(1217,6789217052029918945372),(1219,314470321470415540720478142508),(1221,125908847091925),(1227,60480052568102),(1229,563007134804508708),(1230,1139531116745236676),(1233,127005942497455),(1236,140200082030758),(1239,16913170549),(1241,30830043577577798159613956),(1242,69827377815646),(1247,8449437547608159715461),(1248,1108016912322150575),(1249,9445881522744840306863),(1251,127005942522006),(1252,8560329700476370092167),(1256,999900284091367574),(1257,1031448024491663570),(1261,1071978770998018193),(1263,954842291477291049),(1266,139100905914530),(1267,1148557005549748384),(1268,1153061707843043503),(1269,32040223973969267557703684),(1270,9261364533069014925476),(1274,17114243222),(1275,9445579744734690410641),(1276,1837514832556367876),(1277,138553766936681),(1279,16913301621),(1282,57177356402705),(1285,14161477798),(1286,9002857885867424759941),(1288,4612172464368527310884),(1291,5704515592),(1292,53332018831392),(1294,69825498669088),(1296,4280113054993776877613),(1297,15053020599039849799746),(1299,752191854459879465),(1302,846778996876394641),(1305,2751725573),(1306,7181500464),(1307,15053034108739421585474),(1309,53329065574417),(1315,307042076661112988414421516332),(1318,1761461),(1319,563013732343971891),(1321,17114833111),(1323,29140078370836),(1327,4353900032388126597161),(1329,53332488609824),(1331,140754603163870),(1335,103366241157280),(1336,16510263446),(1337,1108007568553975958),(1340,17114521813),(1342,16913301571),(1343,138553766772803),(1345,69827377799228),(1346,4612154448320481894436),(1349,68727262240860),(1350,1139531666433941652),(1351,68727262117947),(1352,572024230804594735),(1353,7969952820925654245509),(1355,1148557009576886460),(1359,262472305868950137102397882384),(1362,134153036538004),(1363,522476387627212836),(1364,626467786025566774630070681732),(1365,1135025313731870844),(1366,37783211994028203464949828),(1370,46731995906053),(1373,69824827498575),(1376,16980025492),(1381,16980025508),(1382,33551491928950896100589612),(1385,96114288681861774722940974),(1388,69826908086366),(1393,1153022671824634001),(1394,77380661294714143345311906),(1400,127008023158934),(1402,14429888662),(1403,76170185763930494244798588),(1406,572022031244574779),(1409,123709689569415),(1413,118761685926023),(1414,752158315127275528),(1415,563003285574426644),(1416,8560329700476840444040),(1419,122408425186410819356295234),(1420,119688342092277903713206338),(1421,1004420928631717972),(1425,12349390983),(1426,68726725189692),(1430,9445687830027510120464),(1440,1468220762757849127),(1444,55531511914501),(1446,12349390871),(1449,69827377872990),(1450,15302197353),(1451,454892702778163205),(1454,3837377684775725506565),(1456,2150190453584401461496005454520324),(1457,88517196365909),(1459,6510313489),(1462,6778708053),(1464,69826236964912),(1465,17114833118),(1466,572025878461734974),(1467,92369111253032),(1468,9076770979996407218326),(1469,4280113054993777008708),(1471,7859128219301800099880),(1473,32988906012692),(1478,69825297277007),(1480,572024229798355023),(1481,53198824209243672341971077),(1482,468430988847120391),(1486,522476937315917860),(1488,522469789684899860),(1490,5704802357),(1493,9003002018649834406021),(1495,6510256150),(1497,3557031958),(1498,6509994006),(1502,7248584771),(1503,8302034753247350358161),(1504,55529833930793),(1505,69825498636355),(1507,5839020054),(1510,140754603065569),(1512,1062977070777933988),(1513,9076770979996205965462),(1517,17114243095),(1518,139102651064525),(1519,6510329873),(1521,118761685901447),(1523,14227628085),(1525,69827377815614),(1529,9003051565391419875492),(1531,140754602827983),(1538,127005942497446),(1539,9445746397715535364256),(1540,118209446723734),(1547,806208109000695828),(1548,1031425481885646996),(1554,1135006070466060309),(1556,1008905279020638229),(1558,32946955232168386186657838),(1560,9335047913926496157736),(1561,76775866388575340004229286),(1562,68727664771132),(1564,8389320789),(1565,15503630505),(1566,382843355815747604),(1568,140200082030615),(1570,11342758038),(1571,57179973738535),(1577,125906699329705),(1578,69825901387870),(1579,495453137709432877),(1581,123709689569413),(1582,53332622811168),(1583,8412679160296561352741),(1584,19275834343267866352692088810019897350),(1585,32038674249289998237229062),(1586,1008926177124515936),(1591,4686022498755199959119),(1592,486444288650321940),(1600,572025878663061566),(1601,46733808074805),(1605,3689713644246086500356),(1608,15235219606),(1612,8389402704),(1615,130857387729111),(1617,98966181159044),(1634,477416199010238508),(1635,477416199211565100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753783 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc42c8a3b0ed5 0x21c0c181ff14de 0x2a9405c83a70f66 0xb041268631141a) (w 0x2502043c28f0f32 0x283404380a7919e 0xa3c3cc86310582 0x13bc5714087849a)) (q (w 0x104c20a88170ed6 0x40401e8139026e 0x18c405380d904ea 0x2c6126828f0f32) (w 0x27fc45e8b95029d 0xc8c05340db9042 0x2ec13a815901b6 0x17fc06f80b10172))) (q (q (w 0x18c41fb83190506 0x2e4a053c24d051e 0x36e46780b1827e 0x1e2409f843d0125) (w 0x233c3d980650ed6 0x24e02d828f0e7e 0x19404980b10ed5 0x1ecc0ac8b0d00b6)) (q (w 0x874110819d05be 0x2c606b8af68127 0x88404980db13e9 0x1943b5805b043a) (w 0x2c413a8159161a 0xb7c318824d033a 0x20a405387b3051e 0x1ecc16f80871346)))) (q (q (q (w 0x21e20c824d051e 0x7a401e8959102d 0x2aac058832304ea 0x202c126863101e6) (w 0xa3c043880b15ea 0x1b420d403d8f66 0x10ec4ba8353110e 0x21e323832f07ba)) (q (w 0xeba049c13b06ad 0xbb43fe40a7837a 0x33c3b740b19016 0x117c15840db8c4a) (w 0x19b43e9840e81df 0x2ec0e840ff88be 0x41c2b684e6820b 0x298c1a341098662))) (q (q (w 0xadc23b8096822b 0x30ec3c640978636 0x9cc002412396aa 0x4ae25281d28253) (w 0x2a097c43907cd 0x92416b414f851e 0x15c026835282c7 0x12c02a835280af)) (q (w 0x7202ac0570506 0x432079c0f301d6 0x18dc4024167856e 0x79c3f8416b8c72) (w 0x5de06788fe82db 0x5e640682ed0ffd 0x12e026804b0505 0x3ac4ba82b90681))))) (q (q (q (q (w 0x5e2026c64b0876 0x2934005417b821a 0x66e0fc825e831f 0xf20cfc2b5021a) (w 0x21640580b1010a 0x20020d7c3410869 0x39408141b389a6 0x4be325812e837b)) (q (w 0x318208ac4710229 0x200205ec263017a 0x2e407f41c1830e 0x3fe0b08a110f46) (w 0xb42077c0ef0299 0x7a4005414d834e 0x160430d88dc838b 0x74624f82888393))) (q (q (w 0x75e2c0861b1559 0x1fca0edc13f0265 0x14f40e441c18382 0x27220eec5811222) (w 0x316c019404f809e 0xf4c581820c83bf 0x5c00841e987b2 0x169416d40118036)) (q (w 0x6e2278010802f 0x4208ac1390229 0xbda0f7c487091e 0x10345d5845d0152) (w 0x8161ec80108153 0xd6c104c3ef03d1 0x836188837d13a6 0x13dc1ec84b30689)))) (q (q (q (w 0x5260a4843b09fa 0x121c314809d0821 0x23143d5409d8cb6 0x1e9c010803a843b) (w 0x11dc3d9422194a6 0xaac10e42278442 0xa3c3188a0d0646 0x3ac029872b049a)) (q (w 0x87604b800b15ea 0x37c10e8baf0f49 0x1ecc04b800b15ea 0x2a10ec2270442) (w 0x260c3d5423b941a 0x27d45bf8b77137e 0x2c1478053049a 0x1ecc61c80970f4a))) (q (q (w 0x8743d382270442 0x12ec278421d8f6a 0x1ed410e87a90d5e 0x1ea426187b48443) (w 0x1ed43578c07043a 0x8843d382ed0f4a 0xd12110c21d0f52 0x13b41c78141005a)) (q (w 0xbb43d382210d5e 0x5243da821d0f52 0x1ea435782ed0f4e 0x1ea2016c7b5043a) (w 0xb43d2821d087a 0x2fdc0d088668283 0x88410e87a90d5e 0x1ed401687a50282)))))) (q (q (q (q (q (w 0xb610e87a90286 0x1caa0a0c2ed0f49 0x2a20a4c42d01d2 0xd1432d84c7110e) (w 0xfac21c8bdd151a 0xdbc61886290f4e 0x2a63d287710f66 0xebc2cf849d03c1)) (q (w 0x192c1fc87ad04e6 0x74a10ec02d0c6a 0x1a3c10e82219286 0x88210ec02d0c9e) (w 0xb4347821d0872 0x56404887aa843b 0x29c4005818502a2 0x18d43d787a116ee))) (q (q (w 0xeda110c649005a 0x5404880270656 0x1ebc3d081510f56 0x10f4332802d0c6a) (w 0xc6a013c21d0f52 0x9c1104227848a 0x274c10484f4804f 0x90a104c37d087a)) (q (w 0x16ec18f81ff13b6 0x83c1b88a6f059a 0xa6415b82cb0016 0x117c0d08c350556) (w 0xa5c3d5862d0412 0x12a41c086ff0e06 0x2fac2cf849d0956 0x9c3d68273075e)))) (q (q (q (w 0x1dc43d787a10286 0x193c30986350d1e 0x9e10e87a9005a 0x6844c581510f55) (w 0x1e9c1f5864b00ea 0x18d43d787a1004e 0x9e10e87a9005a 0x1ac4152827f0689)) (q (w 0x1e9c5ee84390916 0x9c3d983f706de 0xfdc01380a880eb 0x1e9c21c8be28153) (w 0x6861fb802706de 0xca40d089750e55 0x1ecc3148bab0152 0xdbc3d3843907d6))) (q (q (w 0x522054c3f7004e 0x1d542718a93093a 0x4e427383c3079e 0x117c03a87a90872) (w 0xdbc3d38c310652 0x9c3d980a907ee 0x1ecc0548c310342 0xfcc3954027804e)) (q (w 0x1d63b880f3035e 0x1b43aa80cf08a5 0xc543d4835500b6 0x5400580750182) (w 0xed41b483730166 0x327c282809b0776 0x2d54139832f0c8e 0xb434787710a9a))))) (q (q (q (q (w 0x285a054c0270f4a 0x16c0368755027a 0xd520a4c0270f4a 0x1d43d481490a36) (w 0xdcc06083bb076a 0x78c2a180b306d2 0x9c3d2868f0ee2 0x1d6197864b005a)) (q (w 0x45401380c90f49 0x9c3d287af0167 0x116c0ef40c18f56 0xcbc06087a90876) (w 0x1ea2060c0750a0a 0x3cc218843b0166 0x1e9432587af0182 0x182428287ab004e))) (q (q (w 0x247203ac32f00ea 0x33c2f585e908f2 0x11bc1c0830e8167 0x3ce128800a8183) (w 0x173a0a4c5f313d9 0x2f20d0c5a71522 0x186415782471506 0x1fe205ec64f054e)) (q (w 0x2ba0d7c82d0042 0x7e45b841e38aaa 0x876138800a83f3 0x2a110c2750015) (w 0x35c005423f84de 0x36606c800a81af 0x2a121c62b0015 0x18bc005424b8c62)))) (q (q (q (w 0x94614a800a849f 0x2a0b9c1730015 0x5d4005424d849a 0x5f60be800a82eb) (w 0x2a0bfc25902fd 0x27d4005426990a6 0x9c64df800a84df 0x2a13acaf50015)) (q (w 0x2b2c00542799582 0xa26166800a84ff 0x2a147ca6f0015 0x2cb4005429590ca) (w 0xa76571800a8537 0x2a14fc8550015 0x260c00542a39832 0xaa612c8c28854b))) (q (q (w 0x2a158c9c70015 0x314c00542b997b6 0xb0612c8aa8857f 0x328a062c2590189) (w 0x80c00542c384b2 0x9f613e800a8407 0x3092029c0530015 0x96400942c784b2)) (q (w 0x966191800a8027 0x2a00ac0150015 0x21400542cb8632 0x48e091800a810b) (w 0x2a02cc0590015 0x259c005403d807a 0xc144588b568017 0x940118918859b))))))) (q (q (q (q (q (q (w 0xb5e282833285a7 0x2fcc28285630582 0x20e41d585388583 0x2c216ec64f0d2e) (w 0x2e41b2416d82da 0x354444825e85ef 0x5b6039816c8607 0x3b607680e70e95)) (q (w 0x8743d38229144d 0xafc170828304e6 0x53c1268015049e 0x127440189d100fa) (w 0x15542cf89b512fa 0xa0c1588189100a 0x1e0c137822302f2 0x53c0a180730162))) (q (q (w 0xaac59242b182da 0x169429c80b6860b 0x25ec2e6822302f2 0x9a414785f30452) (w 0x9343e888070476 0xac426a8143029e 0x156c18281950b1a 0x1cc058816d0b02)) (q (w 0x1abc0bd41798fe2 0xc1407682e502f2 0x1cc05887f10b02 0x50c0b682b1029e) (w 0x9c415582f682f3 0x200c076824f0476 0x9340a782b102f2 0x1cc05887f102da)))) (q (q (q (w 0xa64548889282db 0x43463785cd0502 0x18d41c088751116 0x30ca0bcc64f0c26) (w 0x8120bdc5670332 0xaac0e4419587a6 0x8164e085bc8393 0x7aa111c43b1621)) (q (w 0x129419f41eb8bba 0x4c01782f884d3 0x1fac1f781e906a2 0xdf44e98311041a) (w 0xbe23f88f28027 0x3d435d8c5d0e49 0x1cc26941e98196 0x205c146880a841b))) (q (q (w 0x4bc3f942718ffa 0x9c403987871002 0x173c55d894a84e3 0xf447580090b9a) (w 0x8343fe823306de 0x182c0bd403d84e2 0x265c4148649087e 0x173c55d8383148e)) (q (w 0xf414980090b9a 0x9c410682330d1e 0xba41c589fa8013 0x9c4106800905be) (w 0x21ac17440098d1e 0x75201ec2df0526 0x3c432582931302 0x12f43c2417b897a))))) (q (q (q (q (w 0xbfc043420d8162 0x68c032876b07fe 0x30241638051036a 0x1ecc106860d07be) (w 0x12f4099803d02f6 0x216432580f104ea 0xfdc05888170f32 0xf9435a403d8c2e)) (q (w 0xc24154805f07fe 0x16443a087430e26 0x17342e7815f0706 0x158447581b50362) (w 0x20043d480f104ea 0xbb430b80730faa 0x15a44be880e810f 0x79402d8555039a))) (q (q (w 0x8f4408874f02de 0xdac3b0819904aa 0xa4c0478c4503aa 0x192c07882750eb6) (w 0x1cc3c3880113ca 0xf41768635010e 0x84c10b821b0012 0x327a004c20f039e)) (q (w 0x18d415d403d8136 0x23e0d681d6810f 0x2220afc6ad0589 0x5b440040898c4a) (w 0x2da0b7c3f708de 0x184c3374095812a 0x5ee0a78282816f 0x52c14f80d70039)))) (q (q (q (w 0x82c05d81a68347 0x69c461852e8177 0xc844b18420834f 0x21e20d6c4a30b42) (w 0x9920dac4a50b3e 0xc920eac1a916c2 0x172c3e383c90356 0x2020d5c5550b3e)) (q (w 0x6ac2bf868b11ee 0x179402480730f52 0xcfc1d780a70c9a 0x1e943d087af0aaa) (w 0x318a0d5c63b004e 0x189c0d540498092 0x1e944da82ed0f66 0xea0d5c02d004e))) (q (q (w 0xee013856300ea 0xb431a851d193d 0x1e9a01dc03b0f66 0x1e9401d81d785da) (w 0x6ac3d6803b804e 0x1cac186804c8357 0x6540ef804f06a2 0x14143b8845b0876)) (q (w 0x13619786470ac6 0x246203ac56300e9 0x148429182ff02b2 0x311c0f5420b819e) (w 0x8362cf863b0342 0x86e013847d0f49 0xde42f488f5031d 0x8ce31d80270f4a)))))) (q (q (q (q (q (w 0x10ec24e864b03c1 0x8cc37a8b170f52 0x167c1c08beb0532 0x19cc0fd87a10f5e) (w 0x1e9430b88f30c9e 0x6ac10d863b004e 0x7aa0f0c0750f5a 0x1a5c03b87191682)) (q (w 0x1de31d8afd0dda 0x8440f5421b998e 0x86c119c63b1522 0x2dc42e581f30742) (w 0x86e2cf84190f5e 0x291c50c846d0019 0x1ac43d484a1094e 0x86c2bf81fb0852))) (q (q (w 0x6ac28487a10556 0x1d43d680270f4a 0x552006c1e10f66 0x1bdc15e8719146e) (w 0x63a0aac6170dda 0x7ee01387a50d12 0x1ea410dc14312a1 0x8d41e183cf04e3)) (q (w 0x55437d8b710b96 0x167c3d081fb0dda 0x106431d80270f4a 0x7ec15e41558f5e) (w 0x5541ae83a10b96 0x24d437541558b3e 0x7c1fe41fb8742 0x140c38885e907f6)))) (q (q (q (w 0x185c31d84d71632 0xf0c138801f8b3e 0x1ebc2c581f510d2 0x167c0fd84190f42) (w 0x7a0fac0270f4a 0xf0c10d87a90792 0x1ebc0fd81f50b96 0x9c3d284190f42)) (q (w 0x2434b41f58b3e 0xe0c523801f0892 0x83411983a116e2 0x1ebc2cf81f502aa) (w 0x9c3d284190f42 0x6ac284800d0c76 0x9cc0f080750f5a 0x1e940eb802d00ea))) (q (q (w 0x9c0a0400d804e 0xfcc0758434803f 0x1c5c29940758c96 0x1eb436b859f1722) (w 0x17a417f82c102d2 0x5640fb802b0bca 0x5dc1fe84010112 0x117c284818f019e)) (q (w 0x185c0168635001a 0x1e9c05480270f4a 0x147c03f40898c4e 0x30203fc59f0bca) (w 0x2e4428184a10bd2 0x327c3d6859f136a 0x193c479809b0b0e 0x2a404487b3024a))))) (q (q (q (q (w 0x14243d087af0f4e 0x1a3c26a800d08be 0x1e9430b802d0c6a 0xec0944089804e) (w 0x1e940168089094a 0x1ac4167403b804e 0x12141a2801f0f4e 0x3401d87a9091a)) (q (w 0x1ecc2c380188113 0x14d41d280890a72 0xb4054859f075e 0x17a42f287a10f5e) (w 0x18dc30b83fd07c6 0x7c3d3804d0f5a 0x3422f803b0f52 0x1e9406480270f4a))) (q (q (w 0x354166400d804e 0x45413d87a88033 0x18d40a887b30192 0x1eac00f87a7005a) (w 0x1e8401387a5001a 0x843ff400d8f5e 0x7e13d880d030e 0x942c186c513f1)) (q (w 0xea2012c5170a2a 0x9e1b685ab0956 0xef2016c2bf0019 0x61c406403b88ee) (w 0x25c3fe404d8ffe 0x39400180668113 0x14dc2ce896a8153 0x98c08f85eb031a)))) (q (q (q (w 0x83c15587d1100e 0xcf40b5833913ca 0x31c30c85610f06 0x217413b81ee8183) (w 0x2dca06ac0c10c52 0x2a5c42e83970dba 0x11c447f8c5f0c4e 0x1fc40608801034a)) (q (w 0x1fc4069807301aa 0x73400640c181aa 0xa541cb8a9681a7 0x3206ac2430102) (w 0xec15240eb82ea 0x126201dc7f30fea 0xa623b82eb0052 0x12092c5590009))) (q (q (w 0xadc1dc41298aaa 0x5462f38ad28283 0x55626684c718c9 0xfac5ee809d0681) (w 0x2415d409d8662 0x5d617681ae82d7 0x3b2085c2570215 0x12f40aa40ed81e2)) (q (w 0x63630f88e882ab 0x9aa0d5c43d0ae9 0x93416541af8c7a 0x75e31e83e8839b) (w 0x8220f0c55714bd 0x2b405541f5800e 0x2b617781108157 0x2ca00cc6250031)))))))) (q (q (q (q (q (q (q (w 0x18fc0d640b38bae 0x6b610a82328223 0x16200bc5a7002d 0x18ec053405985b2) (w 0x9e1908026814f 0x4a066c0cd05a5 0x3fc0774013887a 0x3fe11e800c81df)) (q (w 0x320fdc2370019 0x159400642098482 0x86e2b4800c842b 0x32119c5670019) (w 0x94400642378526 0x1c6038800c847b 0x32035c06b0019 0x64c006417382e6))) (q (q (w 0x6660cc800c8327 0x320b8c1710019 0x65c006406f80de 0x70e0e1800c832f) (w 0x60a006c1cb0019 0x6940bf4183834a 0x456064811482ff 0x149c290820702fd)) (q (w 0x19240cc854682ff 0x66411b8282834b 0x90631685288397 0x15aa128c19f1989) (w 0x8c13242578c2e 0x3012135c0cb0206 0x44c3fe4271846e 0x18c3688a73014a)))) (q (q (q (w 0x4e40838101007e 0x44e20c87e9018e 0x9ce21a833b085d 0x129c26b81a10da5) (w 0x26a213ac64f08e6 0xa1213dc199046e 0x31419c4281846e 0x2d3428742938832)) (q (w 0x160407742998332 0x13c019801c81df 0x158c282809b076a 0xce1978647193e) (w 0x1e1c077812f102d 0x17140a8404f8abe 0x764360870512fe 0x91c510816b0dea))) (q (q (w 0xa8412f85e70492 0x2474059801918e2 0x58440987d5019e 0x26e2af86350c2a) (w 0x26c3f98439009d 0x6cc2cc8816809f 0x11c081404f809e 0x80c3a740438086)) (q (w 0x102c1e04047853e 0xd0422b84590c1e 0x1d3c5bc850704aa 0xc2c18e813b04e6) (w 0x2c2c32587870626 0x5640e4409b87d6 0x8cc19780928167 0x11e04d80468127))))) (q (q (q (q (w 0x7ec0f6825304e1 0x8cc0cc800d01fe 0x2c2c0d18046801b 0x134c40b404787d6) (w 0xa0c0c981ec8137 0xa8a0a8c86d04a6 0x86447541c981d6 0x71a0ecc22b05ea)) (q (w 0xe9421241c7855e 0xe541b341ed884e 0x63616d8587031a 0x49a10cc6451099) (w 0x294c0d94253894a 0x1f40c981cc84e3 0x2e0a2800a839b 0x190413d860712f5))) (q (q (w 0x12e02581c284e7 0xa7e1bb84c10021 0x13ec27b84830329 0xac626182a9887a) (w 0x1a9419786070409 0x12ec0dd823712ee 0x81c06942058c86 0x133c05a40d38402)) (q (w 0x8061388816816b 0x23da05ac6af0169 0x33401f86d107ca 0x2542103c28b020e) (w 0x79c0584271832a 0xafe4e187728517 0x199a160c30116f5 0xce2162c46f122a)))) (q (q (q (w 0x36c40242c78aaa 0x36e2aa82c705d2 0xb1e40881291001 0x1240b882190c65) (w 0x14dc29a85250312 0x20c05b8acd0afe 0xbfc2f285e907c6 0x100433382af056a)) (q (w 0x185c31b846f058a 0x34c2fc820a8107 0x16c0a882871922 0x1914080810701be) (w 0x205a02dc1390c2e 0x324529805b03ce 0x16e10d8237000e 0xf2c4e182ab182d))) (q (q (w 0x1ab432c82770ee6 0x45441040b78c8a 0x32430b80b703ce 0x34e0f382008193) (w 0x1ec11b805b0192 0xca4102405b8832 0x16e02d86af0376 0x33c04180b70161)) (q (w 0x2e9411b80070436 0x144028807058e 0x2d8a041c05b0c2e 0x8dc5b989e7093a) (w 0x179412e83fc8193 0x24ec2c08a8505d6 0x546002861702de 0x200c0a880c90161)))))) (q (q (q (q (q (w 0xb1c00380050106 0x16c16380db00b6 0x326176816c8107 0x63c02dc05b0106) (w 0x19140e6802c8107 0x54602d800701b7 0x2d2404781f705d5 0x2140b78581150a)) (q (w 0x16742d185a112d6 0x9341428189132e 0x200c28082c10c8a 0x143e88807100a) (w 0x32416381510f1a 0x185c02d823d0106 0x404030810680b7 0x25c05b87fc80c3))) (q (q (w 0x16c3f98237018e 0x117c0ab40838c32 0x1ff401a8195028e 0xd602d808300e6) (w 0x2b4041c1390685 0x25b45ce82250056 0x16844b587fd0b02 0x22d43fc89970b3a)) (q (w 0x140412689a90312 0x12fc1e5408f8fea 0xb8c07f88f915ca 0x64c04787f30d5e) (w 0x9340e680db1352 0x1fdc01a823d0c8a 0xdea01ac00700b6 0x8cc0cc81a50c16)))) (q (q (q (w 0x57202dc035065e 0xeb4505860b02be 0x8dc0cc827b13d2 0xd400380b10d5a) (w 0x72047c1e700b6 0x3012035c06b00de 0xd4126823d0332 0xd2047c08f00df)) (q (w 0x23c02d87f1018a 0x8dc11389a880b7 0xd40cc805b0ffa 0x30201ac06f011e) (w 0x16e01a818714a6 0x79c07886430225 0xa2c02d84cf006a 0x30c12b405b80b6))) (q (q (w 0x16e02d80d280df 0x1c3c145408f816a 0x63c02dc08f00b6 0x20041eb826e811f) (w 0xd4047805b1246 0x2dca02dc08f0192 0x22402d868f1636 0x2d40c7805b0fe6)) (q (w 0xb9c155811e811f 0x87c3ae813f018e 0x16f45ef8127041e 0x25ac13b86ad093a) (w 0x1fe4062829316e6 0x1fc43f986190f9a 0x2b602d8035011e 0x22205ac1a705a1))))) (q (q (q (q (w 0x22602d87f3015a 0x9dc06a801b0529 0x16c3fe808916e6 0x231c15580288037) (w 0x532014c7cd041e 0xea056c0b90272 0xee0a786650546 0x4fc014807d05c1)) (q (w 0xec0ac81b10452 0x624480875d015a 0x9bc0a7828501be 0x15840038645049a) (w 0x1fcc044801b0c26 0x1fe43e6808f0fe2 0x1c3c00dc05b006a 0x54a014c05b0ffa))) (q (q (w 0xa453381810c9a 0x27da01dc01b0d5e 0x299c01d86610556 0xee00d86af000e) (w 0x13ec0a4834b0a45 0x1fd41e1857f02b2 0xbd42e785cd140a 0x180c01d859d0eba)) (q (w 0x25ec0a18bcd0be6 0x158432286af0986 0xd402d801b0052 0x514261803a8053) (w 0x6c01a802913be 0x2ed440b401b80b6 0xd653c801a8053 0x173a01dc91f0a25)))) (q (q (q (w 0x94202dc6930d4e 0x2aa044c619038e 0x2f744c580110a0e 0xfac161832d17a6) (w 0x2ae10a8522811f 0x23a056c22d0b9d 0x2a342068bab0276 0x192c31483eb0872)) (q (w 0xad4378408f800e 0x12f406840c3855e 0x1c03e40d18c96 0x34e0038a2c80fb) (w 0x4ba06ac0070591 0x1c02c40db800e 0x3fe003829c80b3 0x272009c0070025))) (q (q (w 0x1c049409d800e 0x36003800c8127 0x732005c0070015 0x107c0814007800e) (w 0x2dd40d78cc48227 0x1ac006411f8952 0x9ec12a8237001b 0x141431680aa824f)) (q (w 0x66410a85448157 0x1abc158412f8a0a 0x1ec435d83b08277 0x3861a180e301c2) (w 0x2c8a071c3d50021 0x252440c4145832e 0x97417541498ffe 0x1cc0e041519422))))))) (q (q (q (q (q (q (w 0x55e0f98c5682a7 0x320a097c649025d 0xaea0aec0c7187a 0x20a20afc22b1236) (w 0x8406041718672 0xe941a64181806a 0x2a443758538830f 0xb7400b8cc516a6)) (q (w 0x51c0e3858708d6 0x18d430c80c702ce 0x7e412f41678c9e 0x1cc3fe41a785fa) (w 0x14d402485368377 0x736039880a8383 0x55e2cf8157034d 0x69e37288150d75))) (q (q (w 0x2fac0cf83711989 0x98a0cfc619038e 0x7020f9c619149e 0x18dc2f385eb02d6) (w 0xd440241c18b3e 0xd440541f99056 0x18640984201906a 0x15c439388128263)) (q (w 0x82e5e187d4840b 0x85640080351031 0x66c0f94219812e 0x327c3b1419b856a) (w 0x2b4a10fc75f0eca 0x8d41e386d30caa 0x18d415e85cb0b9a 0x89e37687030df6)))) (q (q (q (w 0x97c12480230da1 0x8b601f861904c6 0x98a072c0e504d5 0x91e30c8247055a) (w 0x1bdc37a8b170805 0x31c09c8083048e 0x17ac01281bc84a3 0x45ab81650032)) (q (w 0x1aea000c6190006 0x1745d9811d0142 0x174411a81e5026e 0x31c1c2838906fe) (w 0x1b4c61684ad0076 0x1bdc39d86350c32 0x91c37886ed0df6 0xd8c5d94019818e))) (q (q (w 0x14341324025818e 0x96c28b403b8c32 0x1744090803b0bd6 0x18641e8823500f2) (w 0x92401d85d080f3 0x47435d808b011a 0x1e40f2813700ba 0x111c221844b060e)) (q (w 0xd7c32a86991742 0x18d430c80010032 0x1bdc39987150de2 0x1bec37a82670d9e) (w 0x331406382470dda 0x402000c0c7048e 0x734400401986c6 0x1204050811c8077))))) (q (q (q (q (w 0x22c5d983ff0d76 0x79409b851100ba 0x253413282350b96 0x179c2f286eb0742) (w 0x18d430c86970d36 0x1bec662836106ba 0x1bdc37686f10e6a 0x1fca000c001048e)) (q (w 0xf3c056405d8376 0x1b345ab806680f3 0xbc404383670bce 0x1b3436a80a880cf) (w 0x19c10985cf1446 0x2ed450e8107004a 0x169c23280790272 0xd400f881880cf))) (q (q (w 0x88a00fc2010076 0x203c119845b032a 0x87a03cc12f1006 0x200a038c07900e2) (w 0x39203cc823006a 0xa343fb40038006 0x1bc0158c8a810f 0x21f401288ff09ce)) (q (w 0x33c09c811508e2 0x1a745ee81548117 0x22e04587fe811b 0x2e9403580930f99) (w 0x101c3e8832f12ea 0x4e410340938fba 0x13e2050c619018e 0x1bc0b483ff08f6)))) (q (q (q (w 0x33436882d5014a 0x18640808107007e 0x2843fb403f819e 0x2a6039881101b6) (w 0x2b620c88290126 0xcbc0cc812d0349 0x32056c0ad0466 0x66411b828104aa)) (q (w 0x3605681710c92 0x23657882b30119 0x2a63ee84190151 0xf1412485b5148d) (w 0x169c29885cf0da2 0x9450e81170456 0x2ed409c82510686 0x31c012c56100f6))) (q (q (w 0x38a056cbe70832 0x133409940e387b6 0x39664f803d077e 0x7418a803105ad) (w 0x8e41da83bb00ea 0x189c64f8563007a 0x1cc027880f0a0a 0x234056832f006a)) (q (w 0x1e2018c00d0152 0x3c409f80e5022a 0x1ffc0678a3b0eda 0xd403d801f011a) (w 0x3401881f90832 0x18c37440318832 0x15840db819112fe 0x2f9c0ad81cf045e)))))) (q (q (q (q (q (w 0x56c30c82d5011a 0xc6018800d0152 0xb54031805f1365 0x8bc2b081b70362) (w 0xf60ad81cf0c32 0x2bc414680df0051 0x1ff43f480a08053 0x1daa027c4190052)) (q (w 0x281422f800f801e 0xcc410816101fa 0x205c21d89750ac2 0x33c1978035009e) (w 0x3441480290ffa 0x1f4401240298062 0x1f4401e803b018e 0x340148171018a))) (q (q (w 0x314060880c8063 0xa40b8800d0062 0x4e451980988063 0x20b43f48033976a) (w 0x3440584a51016 0x4a027c0310052 0x5ac66240138ac6 0x20842da85e70bc2)) (q (w 0x20b427a849d0026 0x4e42c8247087a 0xcac1488a93119d 0x28c00984890022) (w 0x2164179876b07ba 0xf4058843d0c72 0x13c3f4880b0136 0x3401481710062)))) (q (q (q (w 0x45c0704011818e 0x34009cbb50272 0xc4405882d0fd2 0x2164158400d8052) (w 0x3404d803d8d5e 0x20d4014880b0162 0x14c2006c0310022 0x8340d6806711c2)) (q (w 0xd0c50e815704a2 0x462aa80c70272 0x2f4c0f7402980f6 0xfac5da808f01be) (w 0xa2018c64b0872 0x22c018800d17ce 0xa601a803100f6 0x3440387d10021))) (q (q (w 0x31c05b404f8052 0x186411b804f101a 0xa6014800d0a5a 0x134252823703c5) (w 0xa420c80210036 0x295c0124029801a 0x1f444068025818e 0xa401081810062)) (q (w 0x13e5f380248063 0x17e01480310832 0x13e5f38013009d 0x22a033c17500f5) (w 0xc4033801b00be 0x17c027804c80bf 0xa4018801b00ce 0x38c1c68bb28053))))) (q (q (q (q (w 0x741898353133a 0x10b406f80e900d6 0x10e40aa809d110e 0x1a6a018c28d17ba) (w 0x216c6318009030e 0x7dc4c3803f12fa 0x1bc131846908f6 0x91c368824905aa)) (q (w 0x33400c86371766 0x2630c80cf020e 0xc0c015811902ed 0x89c1bf80368057) (w 0xde067859f02ae 0x195441e837f148d 0x5ac10685310bc6 0x55c31b8037035a))) (q (q (w 0x8442984037819e 0xdc4be80010a22 0x167c0ab81c1123a 0x18dc004815d026e) (w 0x17406782470832 0x106403d85550062 0xbb401081ba8003 0x172004c1b30076)) (q (w 0x240188001174a 0x27ac2bc853a8003 0xffc234847b130e 0x18dc30c80a500de) (w 0x1bd42d685368063 0xc411886c10bd2 0x41c00c811703aa 0x33c1238a571766)))) (q (q (q (w 0x6631b86190ab2 0x1c4c03b835d0611 0x5aa018c6f5198a 0xc401bc18b03d6) (w 0x640ae802b0b3e 0x91c52b80670832 0x2406d805d019e 0x6631b80010ab2)) (q (w 0x43c5b0804111d9 0x2d7407e85b505aa 0x91c00c81610a02 0x19c067861914ae) (w 0x156400480db00ba 0x16b401b40198002 0x62015c5590c6e 0x7c00085591176))) (q (q (w 0x3401480090832 0x1f4414687cc8003 0x206414687fe8033 0x1fa40084029806a) (w 0x40068419105a 0x10643f480248023 0x122008c0010022 0x7a432b837902ae)) (q (w 0xebc45980a718aa 0x9a40da811108ea 0x20b43f4852d05d2 0x18dc25281b904a6) (w 0x3400080111016 0x942528032804b 0x20b43f480111016 0x1841b340118002))))))))) (q (q (q (q (q (q (q (w 0x21a43b583cd026e 0xaac17082290412 0x55c25581c11706 0x8dc2cf847503c6) (w 0x31c123882d0fd2 0x205c146880b10b2 0xa7a012c52d05d2 0xc621e82a90356)) (q (w 0x99429a81a90225 0x1a6c2f385e303d6 0x295c1238cc50d2e 0x167c31b8619018e) (w 0x14b4174802b105a 0x205c146880b004a 0x4008800d0ffa 0x10ec11b80d0804b))) (q (q (w 0xae40b83f70162 0xfdc05882f3001d 0x186403f83fd08be 0x192c2ac843b019e) (w 0x9401583f70162 0x40068011102e 0x99401180e0801b 0x191411b8287048a)) (q (w 0x2ed409c80df020e 0x20b43f48619018e 0x40068201106a 0x205c01e801a801f) (w 0x3441a800f0023 0x1fa4009400f8002 0x34100800f105a 0x3441a80110002)))) (q (q (q (w 0x9d447940018002 0x220441c88ad002e 0x6c3ff400d8c6a 0x4604b8000801f) (w 0x8b2009c21b17a1 0x41c0808093056e 0x50c01840178002 0x3c400880d0d5e)) (q (w 0x77c06a40258052 0x116c21d832f097a 0xfdc00d8819101a 0xae0fc8233004a) (w 0x1c440880871009 0x14e4107839d0b7e 0x11ac4458b530112 0x43442885c10b0e))) (q (q (w 0xadc14b8167026e 0x66c347809303ce 0x5c00880010056 0xc0b44017818e) (w 0x1c7c13286d90daa 0xde419285eb0e32 0x67c044834f0086 0x5e42c08beb0336)) (q (w 0x18dc30c88bb0b3e 0x79c01240038aaa 0x5c0638003004b 0x206a001c0110002) (w 0x1fda00bc0130396 0x40c06f80170396 0x1c9436d81690046 0x29f200bc57f02b2))))) (q (q (q (q (w 0x5c3ee8be70156 0x56423f857f0692 0x21440868a830bda 0x199415b831b030a) (w 0x66c30c81c7023e 0x49c40c401785da 0x9cc41140239022 0x15fc2c080131036)) (q (w 0xadc0c281f302b2 0x5c01182ed001e 0xc0088001018e 0x17ac1358374802f) (w 0x1bdc0cf8379083e 0xd9c05e86db0a5e 0xe0430085810e4a 0x26d415388bb02f2))) (q (q (w 0x15545f584750b3e 0x18e4013864f0c32 0x7b425784248047 0x17b4235847f1882) (w 0x18e418d8147048a 0x4c53e8823046e 0x7cc0ac857f0b02 0x3c33282b7030a)) (q (w 0x5c06380230252 0xe00880010006 0xf0c22d81bf09a1 0x146422f895104e2) (w 0x201c14687f9019e 0x1342009c1430ade 0x7d41e1881d0ab6 0x2b6422f849d09ea)))) (q (q (q (w 0x10f409d88311516 0x4c31c82ed0ff2 0x186400188130286 0x59a001c0110002) (w 0x31c008c5610336 0x201c1fb801909aa 0x4e14680010006 0x135400c87f90021)) (q (w 0xc00981e7018e 0x1f540b340118002 0x66c2b0809700f6 0x36662800c8027) (w 0x400180c70025 0x18c0d340118022 0x2fac39181630d82 0x22437a86f70de2))) (q (q (w 0x18640e385610c6a 0x4e32782a70afa 0x12ac0328381153d 0x6bc0af85a70342) (w 0x18640e3811f0026 0x193c15385610c6a 0x158407780c70027 0x5fa00bc43d09aa)) (q (w 0x244282856312ae 0x6542b088bb0fba 0x1f64188837d0c5a 0x5e00b843d1782) (w 0x12740fa85610261 0x2a2c56c814308be 0x5e31a8619002e 0xd22009c2a10025)))))) (q (q (q (q (q (w 0x4a00cc4ab171a 0x2f9c26a8013818e 0x4400b82ed0ff2 0x4a00bc0010006) (w 0x1842009c20b040a 0x744211818d0b8a 0x6e407a80fb03fa 0x12946408089001a)) (q (w 0x4c05a81d70e4e 0xa9c2b082050c6a 0x5c10580190c9e 0x3600180010022) (w 0x135400680250001 0x32c1c282fa8023 0xa844cd80c302a2 0x1f7c0b081d90b02))) (q (q (w 0x179c15340138ac2 0x4410c401784c2 0x219a008c00d0002 0x10f4411814708be) (w 0x274c30482408047 0x7cc0ac845f0afe 0xc440638185028e 0x158421e80ef0046)) (q (w 0x415b82ed001e 0x8e00680110006 0x7cc0ac857f0481 0x504409402584be) (w 0x6c0a440278ade 0x17ac0f089328057 0xc6c2be87db004a 0x186431c8017018e)))) (q (q (q (w 0x203c15b83110faa 0xfdc00980970056 0x3400880230056 0x401380010006) (w 0x10e458540018046 0x440583eb0346 0xc20c80848007 0x225c14240038002)) (q (w 0x93407583110436 0x9fa006c001047a 0x46000800301d6 0x68c21c8be303dd) (w 0x4e00080031316 0x3e4028849d03b5 0x1d7c08080df02f6 0x35c502801d0272))) (q (q (w 0x53c0ac817d0172 0x540b8827f04f2 0x8400980110ac2 0xafa008c0010006) (w 0x934322814f0d5a 0x84008880d002a 0xec00080130006 0xe00180210026)) (q (w 0x407980d70441 0x2e422f81088023 0x52c4c581a30872 0x418883f70052) (w 0x5e2c3802e8027 0x2e00086af0015 0x532006c1970019 0x20c51988c3020a))))) (q (q (q (q (w 0x72011c13903a6 0x9641278011001a 0x4075824d047a 0x7402b817a801b) (w 0x964101819501da 0x9340a7831106fa 0x56414440258002 0x222c66282170362)) (q (w 0x23cc15585c30b92 0x2a3c03d824f10a2 0xc23b826d0c26 0x3b443640278002) (w 0x4c0a7880d04b2 0x4e4006824d004e 0x4e00080031932 0x421c828d008d))) (q (q (w 0x200421e8024804f 0x1fb2009c013004e 0x12940118bc70572 0x199423b81d30f02) (w 0x40018613001a 0x1d840c484e0804b 0x96407b80ff02f6 0x93433286b3029e)) (q (w 0x4c0128003001a 0x72001c0010d1e 0x9340a7825900aa 0x65400083110406) (w 0xc013c43d06fa 0x9bc12c80f68007 0x41268819029e 0x4c0128003004e)))) (q (q (q (w 0x2fa001c00d0ac2 0x28ec4808ab5008a 0x72006c13d09c2 0x872009c06900da) (w 0x411040258002 0xae000814e804f 0x35a017c001047d 0x406c40318002)) (q (w 0xd600082428067 0x93201bc0010495 0x40be403b8002 0xfe0008080807b) (w 0x9e2020c00100f9 0x413f40438002 0x11e0008288808b 0x712024c001051d))) (q (q (w 0x414d404d8002 0x146000823a809f 0x9f202ac0010549 0x402940578002) (w 0x56000801480a7 0x48a02fc0010109 0x402c40618002 0x18e000818e80b3)) (q (w 0x5ea033c00101fd 0x407540698002 0x1b6000817280d7 0x722016c0010059) (w 0x4003406f8002 0x1e00d880c8003 0x1c6016864b0001 0x1a2039c06b0089))))))) (q (q (q (q (q (q (w 0x7ec0c981c303e2 0xb403580030082 0x2142034c23700de 0x2042035c80d02de) (w 0x1ae0358129161e 0x1aa03ac0030035 0x2e401682ab002a 0x1cc058823700de)) (q (w 0x1d4034800300e2 0x1a403880030192 0x54092882a805b 0x1a6001800f005a) (w 0x1ae00180630fe1 0xf4069810b01b9 0x1acc022803f0086 0x2004006875f00ce))) (q (q (w 0x1f44402816d0ab2 0x54001802b00c6 0xc00d806b005a 0x4c07389d0801b) (w 0xf7402d80590082 0x4dc3ae804f07a2 0xd9c37f872f0176 0x193c5f583810e4a)) (q (w 0x54c02e8143135e 0x127425284ab0fe6 0x15642cf80af08ea 0x543fc87cd0fee) (w 0x1a4016802b0832 0x248c00680030036 0x72001c00d005a 0x3601b805700a2)))) (q (q (q (w 0x4e01880330039 0xdc019806d004d 0xcc036802e802b 0xa5a016c057003a) (w 0xbe40388030fa2 0x51401640318006 0x8dc018880b007e 0x2c2019c003009a)) (q (w 0x18c40080330062 0x2d9c069875e8063 0x14406e84710216 0xc401a803f0086) (w 0x8dc01d80330fe2 0xc0318801009a 0xce0ff81828063 0xd611b81930505))) (q (q (w 0x5c201ec2370289 0x4ac018404f8532 0x86010805e80af 0x8dc20c81e3009d) (w 0x2a0c1128094809f 0x18f453e855b18de 0x186c3278665094a 0x8202cc0030b02)) (q (w 0x8602b80310832 0x10c05c809f009d 0x1fe420c80b1094a 0x8401882ed0f9a) (w 0x1fd403080048087 0x8402180590006 0x26c01840218062 0x1f5414b40318042))))) (q (q (q (q (w 0x8440780311026 0x2402f40218006 0xc620c800989aa 0x10e01080630399) (w 0xc0218063005d 0xbc0188020805f 0x8dc0a186a68063 0xaac14b8021146a)) (q (w 0x39c01a4043821a 0xf4016801d0082 0xbc17687f5002a 0xd600182370076) (w 0x16042ad8bbd0085 0x12201ac031006a 0xec02880250066 0x1d8a012c0030056))) (q (q (w 0x127409b843d177e 0x1c941b383af0176 0x268c22f846b1036 0x94155804110a2) (w 0xdc00c80170286 0xbb440e87f50056 0x29fc01d864f0042 0x15840188665005e)) (q (w 0xa5a00bc003006a 0x5c2b0866514fe 0x660018031006a 0x1fe40ac8037008d) (w 0x2a0c1558019154e 0xbb401a8561002e 0x5e0188613005e 0x12a000c0010059)))) (q (q (q (w 0x74020819703f6 0xdc00a80470022 0xec11b800f0072 0x18c0034011802e) (w 0x441fb882316da 0x772003c003002e 0x40405c80550236 0x156c09d843d026a)) (q (w 0x191402980008023 0x5c003800f046e 0x41fb801a8003 0x6745914001800e) (w 0x11c01380410026 0x562b08000800f 0x4001804d0429 0x14c0064019802e))) (q (q (w 0x17c022803f0072 0xec00c84190056 0x23c200ec017001e 0x9a010c00100ca) (w 0x36009800d0166 0x29f423b87810045 0xc000866513fe 0x14c015800c8027)) (q (w 0x540098819101e 0xec00e800f006e 0x3600b80030032 0x2c62080210ec5) (w 0xc015803b1046 0xe4003400b802e 0x3c015803b006e 0x31040084007802e)))))) (q (w 0x24015800b000e 0x3426a800f0052 0xfdc003c0170076 0x2400d88228013) (w 0x7a004c0170006 0x54002804d0766 0x5c00380010012 0x6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h14 h15 h28 h44 h56 h60 h64 h76 h79 h91 h96 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R (R Z2143 u44 44) u170 170),(R u121 Z2938 121)⟩,⟨(R u79 Z331 79),(R u91 Z1387 91),Z2350,Z3204⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1729,(R u57 Z2490 57),Z3560⟩,⟨Z931,(R u37 Z1907 37),(R u56 Z2764 56),Z3997⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4146,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1167 85),(R (R Z2191 u44 44) u171 171),(R u57 Z2954 57)⟩,⟨(R u1 Z417 1),(R u21 Z1462 21),Z2385,(R Z3259 u95 95)⟩,⟨(R (R u14 Z696 14) u142 142),Z1782,Z2588,Z3661⟩,⟨(R u91 Z982 91),(R u37 Z1960 37),(R u56 Z2812 56),Z4020⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1225 96),Z2276,(R u121 Z3036 121)⟩,⟨(R u14 Z465 14),(R u96 Z1537 96),(R u79 Z2417 79),Z3325⟩,⟨(R u79 Z812 79),(R u100 Z1849 100),Z2639,Z3810⟩,⟨Z1022,Z2009,(R u56 Z2860 56),Z4042⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1310 u28 28) u154 154),Z2330,(R u121 Z3144 121)⟩,⟨(R u12 Z516 12),(R u96 (R Z1653 u95 95) 96),(R (R Z2457 u44 44) u176 176),Z3496⟩,⟨Z898,(R u37 Z1879 37),(R u60 (R u56 Z2665 56) 60),Z3909⟩,⟨(R u85 Z1064 85),(R u57 Z2067 57),(R u57 Z2922 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1110 85),Z2161,(R u121 Z2942 121)⟩,⟨Z353,(R u91 Z1391 91),Z2366,Z3208⟩,⟨Z618,(R Z1735 u36 36),Z2541,Z3612⟩,⟨Z936,(R u37 Z1912 37),(R u56 Z2768 56),Z4001⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,(R (R Z2195 u44 44) u171 171),(R u121 Z2978 121)⟩,⟨(R u65 Z437 65),(R Z1496 u95 95),Z2394,(R Z3263 u95 95)⟩,⟨(R u79 Z761 79),(R u100 Z1796 100),Z2592,Z3668⟩,⟨Z992,(R u37 Z1971 37),(R u56 Z2816 56),Z4025⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R u37 Z2290 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u14 (R u12 Z472 12) 14),(R Z1551 u78 78),(R u79 Z2424 79),Z3351⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1854 100),Z2645,Z3825⟩,⟨Z1039,(R u56 Z2025 56),(R u56 Z2875 56),Z4048⟩⟩,⟨⟨(R u100 Z174 100),Z1325,(R u14 Z2336 14),Z3167⟩,⟨(R u79 Z551 79),(R u96 (R Z1657 u95 95) 96),Z2464,Z3505⟩,⟨Z906,(R u101 Z1889 101),(R u100 Z2689 100),Z3913⟩,⟨(R u85 Z1069 85),(R u57 Z2080 57),(R u57 Z2926 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),Z2166,Z2946⟩,⟨Z400,(R u91 Z1422 91),Z2376,Z3227⟩,⟨(R u14 Z674 14),(R u100 Z1752 100),Z2560,Z3635⟩,⟨(R Z962 u27 27),(R u101 Z1934 101),Z2778,Z4006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4160,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u56 Z1198 56),Z2220,(R u121 Z2982 121)⟩,⟨(R u65 Z446 65),(R u14 Z1510 14),(R Z2408 u15 15),(R u96 Z3306 96)⟩,⟨(R (R u79 Z774 79) u95 95),(R u100 Z1800 100),Z2606,Z3691⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1985 101),Z2849,Z4029⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1271 121),(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨(R u14 Z476 14),(R u96 Z1643 96),(R u79 Z2428 79),Z3427⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1865 100),(R u60 Z2649 60),Z3898⟩,⟨(R u21 Z1048 21),(R Z2033 u36 36),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4083⟩⟩,⟨⟨(R u100 Z186 100),Z1336,(R u14 Z2342 14),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u37 (R u1 Z1672 1) 37),Z2474,Z3521⟩,⟨Z922,(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37),Z3982⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),(R u121 Z2930 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),Z2170,(R u60 (R u57 Z2950 57) 60)⟩,⟨Z404,(R u21 Z1449 21),(R Z2380 u78 78),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u14 Z687 14),Z1757,(R Z2567 u178 178),Z3644⟩,⟨(R u91 Z971 91),(R u101 Z1941 101),(R Z2802 u120 120),Z4014⟩⟩,⟨⟨(R u65 Z69 65),Z1214,(R u100 Z2251 100),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z459,(R u14 Z1520 14),Z2413,Z3319⟩,⟨(R u14 (R u12 Z790 12) 14),Z1811,(R Z2618 u179 179),Z3756⟩,⟨Z1016,(R u101 Z1996 101),(R Z2853 u120 120),Z4037⟩⟩,⟨⟨Z139,Z1288,(R u101 Z2317 101),(R u121 Z3132 121)⟩,⟨Z505,(R u96 Z1648 96),Z2439,Z3489⟩,⟨Z883,(R u100 Z1869 100),(R u60 Z2656 60),Z3904⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2048 100),(R u57 Z2917 57),Z4087⟩⟩,⟨⟨(R Z270 u5 5),Z1340,Z2346,Z3192⟩,⟨(R u12 Z570 12),(R u101 (R u65 Z1698 65) 101),Z2485,Z3545⟩,⟨Z927,(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101),Z3991⟩,⟨(R u21 Z1083 21),Z2135,(R u121 Z2934 121),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4125,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1107 85),Z2144,(R u121 Z2939 121)⟩,⟨(R u79 Z334 79),(R (R u91 Z1388 91) u95 95),Z2356,Z3205⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1730,Z2511,Z3608⟩,⟨Z932,(R u37 Z1908 37),(R u56 Z2765 56),Z3998⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4147,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1168 85),(R (R Z2192 u44 44) u171 171),(R u57 Z2955 57)⟩,⟨(R u1 Z420 1),(R u85 Z1482 85),Z2387,(R Z3260 u95 95)⟩,⟨(R (R u14 Z697 14) u142 142),Z1785,Z2589,Z3663⟩,⟨Z985,(R u37 Z1961 37),(R u56 Z2813 56),Z4021⟩⟩,⟨⟨(R u1 Z92 1),(R Z1231 u120 120),(R u37 Z2278 37),(R u121 Z3037 121)⟩,⟨Z469,(R u96 Z1539 96),(R u79 Z2418 79),Z3326⟩,⟨(R u96 (R u79 Z813 79) 96),(R u100 Z1850 100),Z2641,Z3816⟩,⟨Z1036,Z2011,(R u56 Z2862 56),Z4043⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1311 u28 28) u154 154),Z2332,Z3155⟩,⟨(R u12 Z521 12),(R u96 (R Z1654 u95 95) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩,⟨Z899,(R u37 Z1880 37),(R u100 Z2676 100),Z3910⟩,⟨(R u85 Z1065 85),(R u57 Z2070 57),(R u57 Z2923 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4131,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1111 85),Z2163,(R u121 Z2943 121)⟩,⟨Z365,(R (R u91 Z1392 91) u95 95),Z2367,Z3209⟩,⟨(R u79 Z656 79),(R u100 Z1749 100),Z2547,Z3613⟩,⟨Z943,(R u37 Z1913 37),(R u56 Z2769 56),Z4002⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4153,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 Z1189 56),Z2217,(R u121 Z2979 121)⟩,⟨(R u65 Z440 65),Z1500,Z2399,Z3293⟩,⟨(R u79 Z765 79),(R u100 Z1797 100),Z2593,Z3670⟩,⟨Z995,(R u37 Z1972 37),Z2823,Z4026⟩⟩,⟨⟨(R u65 Z116 65),(R Z1256 u27 27),(R u37 Z2291 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u12 Z473 12),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2425,Z3352⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1858 100),Z2646,Z3854⟩,⟨Z1040,Z2026,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4049⟩⟩,⟨⟨(R u100 Z177 100),Z1328,(R u14 Z2339 14),Z3168⟩,⟨(R u91 Z554 91),(R u96 Z1658 96),Z2465,Z3506⟩,⟨Z908,(R u101 Z1890 101),(R (R Z2695 u120 120) u124 124),Z3916⟩,⟨(R u85 Z1073 85),(R u121 Z2093 121),(R u57 Z2927 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),Z2167,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z401,(R u96 (R u91 Z1425 91) 96),(R Z2377 u78 78),Z3231⟩,⟨(R u14 Z677 14),(R u100 Z1753 100),(R Z2562 u178 178),Z3639⟩,⟨(R u91 Z967 91),(R u101 Z1936 101),Z2796,Z4007⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4161,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u56 Z1201 56),Z2221,Z2999⟩,⟨(R u65 Z447 65),(R u14 Z1517 14),Z2409,(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R u79 Z775 79) u95 95),(R u100 Z1801 100),Z2610,Z3696⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1986 101),Z2850,Z4032⟩⟩,⟨⟨(R u65 Z128 65),(R u121 (R u91 Z1274 91) 121),(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨(R u14 Z478 14),(R u96 Z1644 96),Z2429,Z3428⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1866 100),Z2651,Z3899⟩,⟨(R u21 Z1050 21),(R u100 Z2042 100),(R u57 Z2914 57),Z4084⟩⟩,⟨⟨Z247,Z1337,Z2343,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u91 Z558 91),(R u37 (R u1 Z1677 1) 37),Z2482,Z3522⟩,⟨Z923,(R u101 Z1895 101),(R u37 (R u21 Z2719 21) 37),Z3983⟩,⟨(R u21 Z1078 21),(R u121 Z2106 121),(R u121 Z2931 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),Z2181,(R u57 Z2951 57)⟩,⟨Z405,(R u21 Z1452 21),(R Z2381 u78 78),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u14 Z690 14),Z1758,Z2571,Z3645⟩,⟨Z972,Z1957,(R Z2803 u120 120),Z4015⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1216 96),(R u100 Z2254 100),(R u57 Z3010 57)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u96 Z1527 96),Z2414,Z3321⟩,⟨(R u14 Z792 14),(R u100 Z1846 100),(R Z2619 u179 179),Z3757⟩,⟨Z1017,(R u101 Z1998 101),(R Z2854 u120 120),Z4039⟩⟩,⟨⟨Z141,Z1293,(R u101 Z2320 101),(R u121 Z3137 121)⟩,⟨(R (R Z506 u76 76) u78 78),(R u96 Z1649 96),Z2444,Z3491⟩,⟨Z894,(R u100 Z1870 100),(R u60 (R u56 Z2658 56) 60),Z3905⟩,⟨(R u85 Z1060 85),(R u100 Z2050 100),(R u57 Z2918 57),Z4088⟩⟩,⟨⟨Z285,(R u91 Z1370 91),(R u14 Z2347 14),Z3198⟩,⟨(R u12 Z576 12),(R u101 (R u65 Z1703 65) 101),Z2486,Z3546⟩,⟨Z928,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101),Z3992⟩,⟨(R u21 Z1085 21),(R (R Z2138 u44 44) u170 170),(R u121 Z2935 121),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4126,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1108 85),Z2155,(R u121 Z2940 121)⟩,⟨(R u79 Z335 79),(R (R u91 Z1389 91) u95 95),Z2358,Z3206⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1732,(R u121 Z2516 121),Z3610⟩,⟨Z933,(R u37 Z1910 37),(R u56 Z2766 56),Z3999⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u171 171),(R u57 Z2956 57)⟩,⟨(R u1 Z421 1),(R u85 Z1490 85),Z2388,(R Z3261 u95 95)⟩,⟨(R u79 Z751 79),(R Z1787 u36 36),Z2590,Z3665⟩,⟨Z989,(R u37 Z1969 37),(R u56 Z2814 56),Z4023⟩⟩,⟨⟨(R u1 Z102 1),Z1235,(R u37 Z2281 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u96 Z1541 96),Z2420,Z3327⟩,⟨(R u96 Z823 96),(R u100 Z1852 100),Z2642,Z3817⟩,⟨Z1037,(R u56 Z2019 56),(R u56 Z2863 56),Z4044⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1312 u28 28) u154 154),(R u14 Z2333 14),Z3158⟩,⟨(R (R Z538 u15 15) u27 27),(R u96 (R Z1655 u95 95) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3501⟩,⟨Z903,(R u37 Z1885 37),Z2677,Z3911⟩,⟨(R u85 Z1066 85),(R u57 Z2074 57),(R u57 Z2924 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1112 85),Z2164,(R u121 Z2944 121)⟩,⟨Z366,(R (R u91 Z1393 91) u95 95),Z2369,Z3210⟩,⟨(R u79 Z660 79),(R u100 Z1750 100),Z2548,Z3632⟩,⟨Z946,(R u101 Z1932 101),Z2770,Z4003⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4158,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u56 Z1192 56),Z2218,(R u121 Z2980 121)⟩,⟨(R u65 Z441 65),(R u14 Z1506 14),(R Z2404 u15 15),(R u96 Z3294 96)⟩,⟨(R (R u79 Z771 79) u95 95),(R u100 Z1798 100),Z2594,Z3689⟩,⟨Z1001,(R u37 Z1974 37),Z2824,Z4027⟩⟩,⟨⟨(R u65 Z117 65),(R u121 (R u91 Z1265 91) 121),(R Z2299 u173 173),Z3105⟩,⟨(R u12 Z474 12),(R (R (R Z1576 u15 15) u27 27) u32 32),(R u79 Z2426 79),Z3359⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1861 100),Z2647,Z3866⟩,⟨Z1041,(R u56 Z2027 56),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4081⟩⟩,⟨⟨(R u100 Z180 100),Z1331,Z2340,Z3178⟩,⟨(R u91 (R u79 Z555 79) 91),Z1659,Z2472,Z3517⟩,⟨Z920,(R u101 Z1891 101),Z2700,Z3917⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),(R u57 Z2928 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),Z2168,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z402,(R u96 Z1431 96),(R Z2378 u78 78),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u14 Z683 14),(R u100 Z1754 100),(R Z2563 u178 178),Z3641⟩,⟨Z969,(R u101 Z1937 101),Z2797,Z4008⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4167,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1203 u32 32),Z2222,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u65 Z450 65),Z1518,Z2411,Z3317⟩,⟨Z777,Z1808,(R Z2615 u179 179),Z3749⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1987 101),Z2851,Z4033⟩⟩,⟨⟨(R u65 Z129 65),(R u121 (R u91 Z1277 91) 121),(R u101 Z2311 101),(R u57 Z3117 57)⟩,⟨Z479,(R u96 Z1645 96),Z2435,Z3430⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1867 100),(R u60 (R u56 Z2652 56) 60),Z3900⟩,⟨(R u21 Z1052 21),(R u100 Z2044 100),(R u57 Z2915 57),Z4085⟩⟩,⟨⟨(R u14 Z258 14),Z1338,(R u14 Z2344 14),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u12 Z566 12),(R u37 (R u1 Z1678 1) 37),Z2483,Z3524⟩,⟨Z924,(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37),Z3984⟩,⟨(R u21 Z1080 21),Z2112,(R u121 Z2932 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4142,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),Z2185,(R u57 Z2952 57)⟩,⟨Z406,(R u21 Z1456 21),Z2382,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R u14 Z693 14) u142 142),Z1763,Z2583,Z3649⟩,⟨(R u91 Z979 91),Z1958,Z2806,Z4016⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1219 96),(R u100 Z2260 100),(R u57 Z3011 57)⟩,⟨(R u12 Z462 12),(R u96 Z1530 96),(R u79 Z2415 79),Z3322⟩,⟨(R u12 Z795 12),(R u100 Z1847 100),(R Z2620 u179 179),Z3773⟩,⟨Z1018,(R u101 Z1999 101),(R Z2855 u120 120),Z4040⟩⟩,⟨⟨(R u12 Z146 12),Z1305,Z2325,(R u121 Z3138 121)⟩,⟨(R (R Z507 u76 76) u78 78),(R u96 Z1650 96),Z2450,Z3493⟩,⟨Z896,(R u37 Z1873 37),(R u56 Z2660 56),Z3907⟩,⟨(R u85 Z1061 85),(R u100 Z2055 100),(R u57 Z2919 57),Z4089⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u91 Z1375 91),(R u14 Z2348 14),Z3199⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u101 (R u65 Z1704 65) 101),Z2487,Z3551⟩,⟨Z929,Z1905,(R u101 (R u85 Z2746 85) 101),Z3995⟩,⟨(R u21 Z1086 21),(R (R Z2140 u44 44) u170 170),(R u121 Z2936 121),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4127,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),Z2156,(R u121 Z2941 121)⟩,⟨Z336,(R (R u91 Z1390 91) u95 95),Z2361,Z3207⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1734 u36 36),Z2537,Z3611⟩,⟨Z934,(R u37 Z1911 37),(R u56 Z2767 56),Z4000⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4149,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1180 u95 95),(R (R Z2194 u44 44) u171 171),(R u121 Z2977 121)⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),Z2390,(R Z3262 u95 95)⟩,⟨(R u79 Z757 79),(R Z1788 u36 36),Z2591,Z3666⟩,⟨Z990,(R u37 Z1970 37),(R u56 Z2815 56),Z4024⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R u37 Z2287 37),(R u121 Z3039 121)⟩,⟨(R u14 (R u12 Z471 12) 14),Z1544,(R u79 Z2421 79),Z3328⟩,⟨Z830,(R u100 Z1853 100),Z2644,Z3823⟩,⟨Z1038,(R u56 Z2021 56),(R u56 Z2869 56),Z4045⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1314 u28 28) u154 154),Z2335,Z3166⟩,⟨(R u91 (R u79 Z550 79) 91),(R u96 (R Z1656 u95 95) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3503⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),(R u100 Z2683 100),Z3912⟩,⟨(R u85 Z1068 85),(R u57 Z2076 57),(R u57 Z2925 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4133,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,Z2165,(R u121 Z2945 121)⟩,⟨Z373,(R u96 (R u91 Z1421 91) 96),Z2372,Z3211⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1751 100),Z2551,Z3633⟩,⟨(R Z957 u27 27),(R u101 Z1933 101),Z2771,Z4004⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4159,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u56 Z1195 56),Z2219,(R u121 Z2981 121)⟩,⟨(R u65 Z443 65),Z1507,(R Z2406 u15 15),(R u96 Z3300 96)⟩,⟨(R (R u79 Z773 79) u95 95),(R u100 Z1799 100),Z2600,Z3690⟩,⟨Z1005,(R Z1983 u167 167),Z2832,Z4028⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1268 121),(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨(R u12 Z475 12),(R (R (R Z1578 u15 15) u27 27) u32 32),(R u79 Z2427 79),Z3378⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1864 100),(R u56 Z2648 56),Z3868⟩,⟨(R u21 Z1044 21),(R u56 Z2031 56),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4082⟩⟩,⟨⟨(R u100 Z183 100),Z1335,Z2341,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1666 1) 37),Z2473,Z3519⟩,⟨Z921,(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37),Z3981⟩,⟨Z1076,(R u121 Z2100 121),(R (R u57 Z2929 57) u185 185),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4139,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),Z2169,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z403,Z1447,(R Z2379 u78 78),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u14 Z684 14),Z1755,(R Z2565 u178 178),Z3642⟩,⟨(R u91 Z970 91),(R u101 Z1939 101),Z2798,Z4013⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1213 96),Z2250,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z455,(R u14 Z1519 14),(R u79 Z2412 79),Z3318⟩,⟨(R u14 (R u12 Z788 12) 14),Z1809,(R Z2616 u179 179),Z3752⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1995 101),Z2852,Z4036⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1280 121),(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨Z495,(R u96 Z1647 96),Z2437,Z3488⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1868 100),(R u56 Z2654 56),Z3901⟩,⟨(R u21 Z1057 21),Z2046,(R u57 Z2916 57),Z4086⟩⟩,⟨⟨(R u14 Z262 14),Z1339,(R u14 Z2345 14),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u12 Z567 12),(R u101 (R u65 Z1692 65) 101),Z2484,Z3525⟩,⟨Z925,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3990⟩,⟨(R u21 Z1081 21),Z2117,(R u121 Z2933 121),Z4117⟩⟩⟩,⟨⟨⟨⟨Z35,Z4143,Z35,Z35⟩,(R u85 Z1159 85),Z2188,(R u57 Z2953 57)⟩,⟨(R u1 Z408 1),(R u21 Z1458 21),Z2383,Z3258⟩,⟨(R (R u14 Z694 14) u142 142),Z1765,Z2586,Z3651⟩,⟨(R u91 Z980 91),(R u37 Z1959 37),(R u56 Z2811 56),Z4017⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1222 96),(R (R Z2272 u76 76) u124 124),(R u57 Z3013 57)⟩,⟨(R u12 Z463 12),Z1533,Z2416,Z3323⟩,⟨(R u96 (R u79 Z811 79) 96),(R u100 Z1848 100),Z2627,Z3774⟩,⟨Z1019,(R u101 Z2000 101),(R Z2856 u120 120),Z4041⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1309 u28 28) u154 154),Z2329,(R u121 Z3143 121)⟩,⟨Z512,(R u96 Z1651 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3495⟩,⟨Z897,(R u37 Z1875 37),(R u60 Z2662 60),Z3908⟩,⟨(R u85 Z1062 85),Z2064,(R u57 Z2921 57),Z4090⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u91 Z1377 91),(R u14 Z2349 14),Z3200⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1712,Z2488,Z3559⟩,⟨Z930,(R u37 Z1906 37),Z2753,Z3996⟩,⟨(R u85 Z1103 85),(R (R Z2141 u44 44) u170 170),(R u121 Z2937 121),Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
