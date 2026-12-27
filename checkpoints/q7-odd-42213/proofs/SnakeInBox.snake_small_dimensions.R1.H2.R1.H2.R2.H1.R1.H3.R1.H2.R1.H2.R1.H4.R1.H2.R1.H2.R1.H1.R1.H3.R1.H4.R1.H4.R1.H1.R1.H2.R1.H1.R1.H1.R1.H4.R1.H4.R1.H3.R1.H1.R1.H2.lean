import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597475) (lf 57349) (lf 57349)) (lf 468400752277372936) (lf 15503777927) (lf 15638257893)) (node (node (lf 11342585993) (lf 139650862661696) (lf 11342585993) (lf 11342585993)) (lf 8781505959783715618958) (lf 14966989007) (lf 679987)) (node (lf 1761431) (lf 105015642742935) (lf 1108003719927611542) (lf 9445881521099733975230)) (node (lf 1351843) (lf 12819325111) (lf 9371954918371161194702) (lf 3162439))) (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 483373) (lf 127557309087880) (lf 1958123)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 1712333) (lf 1728691)) (node (lf 10738647188) (lf 16845873339) (lf 53332555817045) (lf 3326211)) (node (lf 95119098552453) (lf 35738289045536) (lf 1153045214430625952) (lf 3293523))) (node (node (node (lf 7231862348606289805445) (lf 100067638165556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 1925327) (lf 13503516619794991923246)) (node (node (lf 14161191059) (lf 15033262176) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 14295916691) (lf 17114783975)) (node (lf 4093812749) (lf 532541) (lf 123709890928845) (lf 3195173)) (node (lf 56628003282983) (lf 581699) (lf 130307766132933) (lf 3162479))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 14832738501) (lf 15638077617)) (node (lf 117110136283283) (lf 846776247694688404) (lf 1098999269653364884) (lf 7315628093)) (node (lf 6510092321) (lf 69823216672815) (lf 123710025195735) (lf 3211569)) (node (lf 127005875298439) (lf 14295801989) (lf 4353927054535982366758) (lf 116557896908816)))) (node (node (node (node (lf 155655) (lf 14228414548) (lf 155655) (lf 155655)) (lf 97318121824393) (lf 8486466157489704943750) (lf 15638257833)) (node (node (lf 3020038157) (lf 14362894422) (lf 3020038157) (lf 3020038157)) (lf 35737416622097) (lf 16040845519) (lf 2007267)) (node (lf 12282159251) (lf 1107986125593821334) (lf 6241869907) (lf 17249067233)) (node (lf 1351717) (lf 140200551833775) (lf 53332689952801) (lf 3293511))) (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 745549) (lf 7315693645)) (node (node (lf 2951695242168969052172) (lf 126458065109076) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12953460909) (lf 15101206673) (lf 16443416757)) (node (lf 1269787) (lf 1548349) (lf 6241869909) (lf 3178765)) (node (lf 125905424130181) (lf 141300197744817) (lf 15504023779) (lf 3318163))) (node (node (node (lf 4764803079) (lf 116560312827956) (lf 4764803079) (lf 4764803079)) (lf 3984766962290204639244) (lf 1679437) (lf 16040911023)) (node (node (lf 7748434236364146507923) (lf 15301697636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 1744981) (lf 16577781943)) (node (lf 12819112079) (lf 499757) (lf 123160135106764) (lf 3326245)) (node (lf 56628540203047) (lf 1630403) (lf 8707908163813707907236) (lf 3342703))) (node (node (node (lf 22541129293829) (lf 12214689846) (lf 22541129293829) (lf 22541129293829)) (lf 4228243471) (lf 1695823) (lf 1071986469257216176)) (node (lf 117110136283269) (lf 9002857884217955877012) (lf 1761367) (lf 67077457805372)) (node (lf 1843361) (lf 11732696719620923932718) (lf 140202833862871) (lf 3162431)) (node (lf 8486322021408760414342) (lf 125908377182341) (lf 9076870068535266394310) (lf 126453501706256)))) (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (lf 128104447385737) (lf 15638077639) (lf 15638241449)) (node (node (lf 112161729937549) (lf 15302418532) (lf 112161729937549) (lf 112161729937549)) (lf 35737416572945) (lf 53331750395921) (lf 2023651)) (node (lf 14429642887) (lf 4094124083) (lf 14832853203) (lf 141304291655872)) (node (lf 29139809902597) (lf 1581121) (lf 53332622835744) (lf 3244363))) (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 876635) (lf 15906676941)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 5839167571) (lf 974935)) (node (lf 14698373275) (lf 4094124085) (lf 6510321749) (lf 3293461)) (node (lf 125906229436549) (lf 869299194305052832) (lf 55531981545509) (lf 3228003))) (node (node (node (lf 9597689991) (lf 126455917625396) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 6241755205) (lf 140203773452463)) (node (node (lf 46732801122323) (lf 15772467302) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 50583239802900) (lf 1007707)) (node (lf 855771900466610318) (lf 103916332548268) (lf 53332690001999) (lf 3326247)) (node (lf 100617059377319) (lf 55531042086981) (lf 1892455) (lf 9663963152))) (node (node (node (lf 11342520455) (lf 13087801408) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 6375989319) (lf 1007735)) (node (lf 47832446984199) (lf 34638307680279) (lf 531476438915366982) (lf 69826438225983)) (node (lf 12953329809) (lf 12953575611) (lf 17114603743) (lf 3309887)) (node (lf 22542605918217) (lf 56630151012359) (lf 9076870068535266164902) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 127557309087940) (lf 909419)) (node (node (lf 113809185431687) (lf 1925187) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 14027448465) (lf 2056403)) (node (lf 10134659209) (lf 4501284810151336230938) (lf 14698569883) (lf 3227907)) (node (lf 55528894275589) (lf 35738221944865) (lf 1013431976714698912) (lf 3178833))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 1794253) (lf 1957999)) (node (node (lf 5570207763) (lf 15772336214) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 5839151123) (lf 8523800631)) (node (lf 6241345557) (lf 4362575925) (lf 6241820749) (lf 3326231)) (node (lf 8412526040113556504708) (lf 1153027620231053472) (lf 486445941139456036) (lf 3178861))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 7315496973) (lf 17248936113)) (node (lf 46732801122309) (lf 29140413874196) (lf 117112149942421) (lf 17114816731)) (node (lf 999903581216882830) (lf 35738356211759) (lf 69825364418639) (lf 3260715)) (node (lf 127005875314855) (lf 14295867589) (lf 61029808136231) (lf 100065222246416))) (node (node (node (lf 9731907717) (lf 125357211287616) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 6375989263) (lf 1007699)) (node (lf 12282159251) (lf 531458844581576726) (lf 531476438915268630) (lf 572024230268092478)) (node (lf 303139) (lf 140200686117047) (lf 140202699579599) (lf 3195205)) (node (lf 57727112224777) (lf 14430101703) (lf 57731273498665) (lf 12215148598))))) (node (node (node (node (node (lf 155653) (lf 1335363) (lf 155653) (lf 155653)) (lf 468400752277356552) (lf 127008023109831) (lf 15638257893)) (node (node (lf 1187977) (lf 14227767363) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 16040730831) (lf 549504032302579762)) (node (lf 12282159239) (lf 855784546461073558) (lf 1108007568553853078) (lf 9445881521099197104318)) (node (lf 1368227) (lf 140200551866551) (lf 1843297) (lf 3211591))) (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 385059) (lf 127557309071496) (lf 1925347)) (node (node (lf 44533509398541) (lf 117661971955796) (lf 44533509398541) (lf 44533509398541)) (lf 97318390276241) (lf 15101206733) (lf 9224480056518695862450)) (node (lf 10067542152) (lf 12819325083) (lf 6510321755) (lf 3350935)) (node (lf 125905692598437) (lf 35738154827808) (lf 1859683) (lf 3211615))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 1794243) (lf 13503584176538449985582)) (node (node (lf 10403111059) (lf 15772418144) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 14698602707) (lf 17114783959)) (node (lf 414364153214615564) (lf 4094074925) (lf 123160135155924) (lf 3227941)) (node (lf 30239321546759) (lf 680003) (lf 128108474179749) (lf 3211631))) (node (node (node (lf 7305658333200028598407) (lf 123157516910646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 15906480325) (lf 17248690353)) (node (lf 12147925125) (lf 1098981675319574692) (lf 1098995421161226388) (lf 8188166236)) (node (lf 53330676293649) (lf 11732417495893935570990) (lf 140202833862875) (lf 3277107)) (node (lf 6715398561535624495238) (lf 15369543813) (lf 4353927053985891008550) (lf 117657408552976)))) (node (node (node (node (lf 286727) (lf 14362001443) (lf 286727) (lf 286727)) (lf 128104984289447) (lf 14027382981) (lf 15638257833)) (node (node (lf 9887797121270329483268) (lf 15033172035) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605737) (lf 8781650092566125265038) (lf 2007251)) (node (lf 14429642899) (lf 1107989974220062870) (lf 8255168603) (lf 17249067201)) (node (lf 29140078370853) (lf 17114325175) (lf 53332622934096) (lf 3342663))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 647235) (lf 7315693613)) (node (node (lf 6493974569610265067656) (lf 14227955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460905) (lf 1712273) (lf 2023543)) (node (lf 1270064576834265106) (lf 35738222026805) (lf 761947) (lf 3326221)) (node (lf 99517413499013) (lf 106115557105825) (lf 1876069) (lf 3342687))) (node (node (node (lf 2617434119) (lf 117659824472116) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 5436448837) (lf 17114718415)) (node (node (lf 1220629) (lf 15772450916) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 51132995624981) (lf 16577650871)) (node (lf 14966841505) (lf 106115557187765) (lf 1826911) (lf 3211559)) (node (lf 56628540137479) (lf 1728707) (lf 9003056068993060733092) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 15772074038) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449600047) (lf 5436465223) (lf 1153052362329948336)) (node (lf 954862087049461892) (lf 1098981675319459988) (lf 52232641470535) (lf 7248511036)) (node (lf 12953329809) (lf 11732696719620923899950) (lf 15101321431) (lf 3211583)) (node (lf 8486322024707295297670) (lf 8412670172895966150788) (lf 9076870068535266394278) (lf 15771762704)))) (node (node (node (node (lf 1204357) (lf 15301640227) (lf 1204357) (lf 1204357)) (lf 792726454291169416) (lf 14027382921) (lf 1908905)) (node (node (lf 112161729912964) (lf 15435874371) (lf 112161729912964) (lf 112161729912964)) (lf 11215841098488869093392) (lf 1513254010252525584) (lf 2023635)) (node (lf 14429905047) (lf 4228341811) (lf 16846135515) (lf 3162371)) (node (lf 55528894308389) (lf 35738356260913) (lf 53332488618016) (lf 3260747))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 12175328519692063703106) (lf 15906676909)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 6107603027) (lf 974903)) (node (lf 119859250946194) (lf 4094124085) (lf 6510321741) (lf 3211543)) (node (lf 6641602578041397330052) (lf 1153027620231151792) (lf 59930430971973) (lf 3309923))) (node (node (node (lf 10134560903) (lf 12080472116) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 7315497029) (lf 140203773255855)) (node (node (lf 3556941829) (lf 139653412798566) (lf 3556941829) (lf 3556941829)) (lf 33538661720085) (lf 46734747664404) (lf 1007675)) (node (lf 999887088542466190) (lf 1564735) (lf 69825498701911) (lf 3162411)) (node (lf 96218610196615) (lf 55531042021381) (lf 61029942616135) (lf 10939924496))) (node (node (node (lf 1122439) (lf 116561118134336) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 7449731143) (lf 974931)) (node (lf 1252030384766599174) (lf 34638307581975) (lf 423386199232135190) (lf 572024230805094494)) (node (lf 15100813457) (lf 140200686117051) (lf 140202699612375) (lf 3326271)) (node (lf 57727112241189) (lf 56630687883271) (lf 9076870067985174806694) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 876579) (lf 1335431) (lf 1335431)) (lf 1044931881915957384) (lf 114362498449544) (lf 876643)) (node (node (lf 11745239183) (lf 1597547) (lf 11745239183) (lf 11745239183)) (lf 11879702697) (lf 15101206735) (lf 2056371)) (node (lf 10805764233) (lf 12819341499) (lf 16846119067) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 35738289143856) (lf 1153045214564941984) (lf 3211601))) (node (node (node (lf 11074183301) (lf 11275165736) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 1925325) (lf 69826438291535)) (node (node (lf 3422740499) (lf 139652339056726) (lf 3422740499) (lf 3422740499)) (lf 3959873587) (lf 102157552558725185994768402) (lf 7986798679)) (node (lf 4093911061) (lf 4362575925) (lf 761941) (lf 3277083)) (node (lf 1368103) (lf 1153027620096835744) (lf 468429893160960036) (lf 3244397))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 14027432133) (lf 17248919761)) (node (lf 10182981059645083369476) (lf 270245118056103956) (lf 121510330671253) (lf 17114816699)) (node (lf 1318945) (lf 69823350956087) (lf 12913153249393756520526) (lf 3309867)) (node (lf 127004935774343) (lf 15369609413) (lf 4353927054535982596166) (lf 105562780467216))) (node (node (node (lf 11342520453) (lf 126456722931776) (lf 11342520453) (lf 11342520453)) (lf 12819226767) (lf 7449731087) (lf 1007667)) (node (lf 14429642899) (lf 531454995955236886) (lf 1108007568553951430) (lf 572022031244836926)) (node (lf 319523) (lf 12953575599) (lf 14967038159) (lf 3227973)) (node (lf 216195324652584968) (lf 15503843527) (lf 7047274537) (lf 12885426211))))) (node (node (node (node (node (lf 286725) (lf 1597603) (lf 286725) (lf 286725)) (lf 97318121824421) (lf 118211393151111) (lf 128108608659625)) (node (node (lf 1384585) (lf 14228676692) (lf 1384585) (lf 1384585)) (lf 35737416622121) (lf 14966972615) (lf 2023669)) (node (lf 14429642887) (lf 1107989974220161190) (lf 9076798001593970114710) (lf 9445881518900173848766)) (node (lf 1466531) (lf 17114325179) (lf 53332690051153) (lf 3227975))) (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 483375) (lf 647245) (lf 2056427)) (node (node (lf 26940249612297) (lf 123159530176596) (lf 26940249612297) (lf 26940249612297)) (lf 11879686313) (lf 123709085556881) (lf 16443547861)) (node (lf 10738647176) (lf 16845889723) (lf 6510321755) (lf 3178761)) (node (lf 99517145063557) (lf 106115691421873) (lf 6913040483) (lf 3277151))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 1925339) (lf 17114718439)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 14430134419) (lf 17114783927)) (node (lf 12819112091) (lf 4094074925) (lf 123160135155916) (lf 3260709)) (node (lf 56628540153895) (lf 811075) (lf 9003074085041039229124) (lf 3244399))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 15906611405) (lf 1153052362330144976)) (node (lf 14295408773) (lf 1098981675319574676) (lf 9003002017000365523092) (lf 8188166204)) (node (lf 1319057) (lf 96114251527134608856891438) (lf 15101321435) (lf 3309875)) (node (lf 8486322024707362447522) (lf 125908377247941) (lf 131407277777063) (lf 123154966773776)))) (node (node (node (node (lf 286739) (lf 14362632278) (lf 286739) (lf 286739)) (lf 97318121808009) (lf 15637995717) (lf 1908965)) (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 26941055115281) (lf 1712209) (lf 2007219)) (node (lf 118209782145171) (lf 9076653868811560468630) (lf 4501428942933745877018) (lf 141304358772929)) (node (lf 24741763391493) (lf 17114325167) (lf 436900847076114464) (lf 3162443))) (node (node (node (lf 2483200005) (lf 11274838056) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 745551) (lf 7315497005)) (node (node (lf 7674566190327676371080) (lf 15772319828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879653521) (lf 15101206673) (lf 1040503)) (node (lf 12550627475) (lf 4362575931) (lf 53332555767885) (lf 3178773)) (node (lf 125906229502117) (lf 141300197728433) (lf 59930162520133) (lf 3162467))) (node (node (node (lf 4764917767) (lf 123157382692916) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 6241787981) (lf 17114718383)) (node (node (lf 3556941843) (lf 139653278580836) (lf 3556941843) (lf 3556941843)) (lf 6863008549520194945170) (lf 51132995510293) (lf 2056315)) (node (lf 12819030159) (lf 106115557138605) (lf 53332690034775) (lf 3227943)) (node (lf 88858040197222780681601030) (lf 1859779) (lf 9003074083391570215076) (lf 3187075))) (node (node (node (lf 9731907719) (lf 139650191573046) (lf 9731907719) (lf 9731907719)) (lf 4058562945784431820814) (lf 6376005711) (lf 1153052362061512880)) (node (lf 1237015) (lf 1499191) (lf 52232641470487) (lf 2089087)) (node (lf 15100813457) (lf 11732696719070832541742) (lf 140202833862863) (lf 3244351)) (node (lf 1384489) (lf 1630279) (lf 8781695141208057757862) (lf 139647641436176)))) (node (node (node (node (lf 1335429) (lf 15302156388) (lf 1335429) (lf 1335429)) (lf 1044931881915957412) (lf 15637995657) (lf 1925227)) (node (node (lf 1171471) (lf 15436636262) (lf 1171471) (lf 1171471)) (lf 11215908654132681342992) (lf 15101206735) (lf 2023603)) (node (lf 118209782145159) (lf 4228341787) (lf 14832853147) (lf 3187075)) (node (lf 55528088969221) (lf 35738356260897) (lf 141302345474257) (lf 3293515))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 1532067) (lf 1695949) (lf 15906480301)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 5704933395) (lf 8523800679)) (node (lf 4093911067) (lf 499771) (lf 794717) (lf 3227927)) (node (lf 8412490009117514285188) (lf 1153027620231151776) (lf 59930162274341) (lf 3342691))) (node (node (node (lf 11208302727) (lf 15772057652) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 5167947789) (lf 9372022478413690945710)) (node (node (lf 5704425477) (lf 17046683755) (lf 5704425477) (lf 5704425477)) (lf 32988906012708) (lf 414377900465750036) (lf 8523833435)) (node (lf 999903581619568790) (lf 35738356244535) (lf 69825498701903) (lf 3195179)) (node (lf 127005338443943) (lf 11953868503918561476612) (lf 61029942616103) (lf 92368640737296))) (node (node (node (lf 11342520455) (lf 117660629778496) (lf 11342520455) (lf 11342520455)) (lf 12819226791) (lf 5302181903) (lf 974899)) (node (lf 1252047976952643590) (lf 279253416822489110) (lf 531476438915366934) (lf 572024230805094462)) (node (lf 15101075617) (lf 106115691372719) (lf 14967070935) (lf 3350935)) (node (lf 57727649128487) (lf 12027664488512300269574) (lf 1908841) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 1044931881915941000) (lf 1044949476048404616) (lf 1007723)) (node (node (lf 13892722831) (lf 1925315) (lf 13892722831) (lf 13892722831)) (lf 106114751783057) (lf 123709085573265) (lf 1859795)) (node (lf 87970997764232) (lf 12685107379) (lf 9224371956933029675162) (lf 3260675)) (node (lf 88255274414894044026257412) (lf 35738289143840) (lf 9445746397716005126304) (lf 3293521))) (node (node (node (lf 13221666949) (lf 15771959336) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 1695939) (lf 69826438291503)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 14430150867) (lf 7986798647)) (node (lf 6241394709) (lf 4362575917) (lf 761933) (lf 3326235)) (node (lf 30239724216359) (lf 1597507) (lf 486445941139210276) (lf 3309933))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 14832771277) (lf 17248919729)) (node (lf 12147925139) (lf 32988905898004) (lf 1098999269653364932) (lf 16846119099)) (node (lf 4362346513) (lf 69823350956079) (lf 12913288357932669026382) (lf 3326251)) (node (lf 100617059360903) (lf 13758931077) (lf 4353927054535982596134) (lf 9664225296))) (node (node (node (lf 1122437) (lf 12885778496) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 4058707078566841466894) (lf 811091)) (node (lf 1237127) (lf 531458844581478422) (lf 999917328870719638) (lf 9445881521099734106334)) (node (lf 417827) (lf 140200686117039) (lf 17114587351) (lf 3293509)) (node (lf 468400752277372964) (lf 15503909063) (lf 7047258153) (lf 12886237248))))) (node (node (node (node (node (lf 548869) (lf 14227767331) (lf 548869) (lf 548869)) (lf 92919941079177) (lf 127008023044231) (lf 1908967)) (node (node (lf 1140957189) (lf 14362001475) (lf 1140957189) (lf 1140957189)) (lf 26941189333009) (lf 13893165199) (lf 2056437)) (node (lf 14429905047) (lf 1107989974220161174) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 1859747) (lf 12819292335) (lf 53332690051105) (lf 3260743))) (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 876603) (lf 630851) (lf 1941613)) (node (node (lf 1771031555610981269512) (lf 125358553464916) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 106114751766673) (lf 1843409) (lf 16443547829)) (node (lf 10738630792) (lf 9224227824150620029082) (lf 6241869909) (lf 3326217)) (node (lf 125906229469349) (lf 106115691323553) (lf 106993846205060452603936802) (lf 3293535))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 1053962173398220994) (lf 16040911055)) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 14698569875) (lf 16577781975)) (node (lf 14966595735) (lf 499765) (lf 121510666338508) (lf 3309861)) (node (lf 56627600613383) (lf 1614019) (lf 9003074085041039229092) (lf 3285391))) (node (node (node (lf 22541129293831) (lf 126456051843126) (lf 22541129293831) (lf 22541129293831)) (lf 7449468967) (lf 8707854109071898083468) (lf 1153052362330144944)) (node (lf 14295670933) (lf 1098977826827436180) (lf 1098999269653250196) (lf 8188035132)) (node (lf 1581217) (lf 11732696719620923932726) (lf 123710025162959) (lf 3326259)) (node (lf 8486285992611741450374) (lf 125907840311429) (lf 131407143297191) (lf 125353990062096)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033172003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289445) (lf 13356277897) (lf 15638241449)) (node (node (lf 112709673787525) (lf 15301640259) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605713) (lf 53331750412305) (lf 2056439)) (node (lf 12282159239) (lf 4228358203) (lf 14967087323) (lf 17248821441)) (node (lf 55528357437477) (lf 9371810785588751548590) (lf 53332622934048) (lf 3195211))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 876623) (lf 13429720636300764741676)) (node (node (lf 7674638256168252850312) (lf 139652204838996) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460881) (lf 1728595) (lf 974951)) (node (lf 14698111123) (lf 4362575931) (lf 6510321749) (lf 3277077)) (node (lf 125905692565637) (lf 141300197728417) (lf 59930162520101) (lf 3195235))) (node (node (node (lf 4765048839) (lf 125356405981236) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 7315529805) (lf 140203773452495)) (node (node (lf 5704425491) (lf 15435915366) (lf 5704425491) (lf 5704425491)) (lf 1482805) (lf 50583239802948) (lf 1040507)) (node (lf 14966513807) (lf 105565801365676) (lf 69825498701915) (lf 3309863)) (node (lf 88859811084653856798556166) (lf 1613893) (lf 9003074085041038983332) (lf 3219847))) (node (node (node (lf 9731907719) (lf 12885450816) (lf 9731907719) (lf 9731907719)) (lf 11879702695) (lf 7449747535) (lf 1153051262549885104)) (node (lf 47832446984211) (lf 34638307680295) (lf 52232641372183) (lf 69827243663423)) (node (lf 15101075617) (lf 106115691405495) (lf 15101321423) (lf 3277119)) (node (lf 26940786663461) (lf 56630687948871) (lf 9076843046387410583718) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 15435874339) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 14027366537) (lf 893035)) (node (node (lf 9731956871) (lf 876611) (lf 9731956871) (lf 9731956871)) (lf 106114751783081) (lf 1712335) (lf 2056419)) (node (lf 10805764245) (lf 8254906427) (lf 14967070875) (lf 3195139)) (node (lf 55528894341157) (lf 35738356162593) (lf 1153045214564942032) (lf 3342667))) (node (node (node (lf 13221568645) (lf 125355600674856) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 1679555) (lf 1067481769849749676)) (node (node (lf 3422724115) (lf 14362173526) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 6107619411) (lf 8523800663)) (node (lf 4093861909) (lf 35738221977645) (lf 6241820749) (lf 3277079)) (node (lf 8412526037914533249156) (lf 9445602264933595480224) (lf 486445941139456068) (lf 3342697))) (node (node (node (lf 13355786375) (lf 139650057355316) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 7315628109) (lf 16040960209)) (node (node (lf 5704687637) (lf 17047576702) (lf 5704687637) (lf 5704687637)) (lf 32988906012692) (lf 50583239688212) (lf 8523833403)) (node (lf 999903581619536014) (lf 69823350956091) (lf 69825364451415) (lf 3244331)) (node (lf 100616656707719) (lf 11953940561512599404548) (lf 61029808365639) (lf 98965710602256))) (node (node (node (lf 9731907717) (lf 123158187999296) (lf 9731907717) (lf 9731907717)) (lf 11745419407) (lf 7449862223) (lf 1007715)) (node (lf 1237139) (lf 531458844581576742) (lf 531472590289027094) (lf 572024230804963390)) (node (lf 1335331) (lf 12953575607) (lf 17114587355) (lf 3178821)) (node (lf 57727649128485) (lf 12027736546106338197510) (lf 7047274597) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 385069) (lf 127556637982856) (lf 1941739)) (node (node (lf 927837190414786694) (lf 17046683715) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460911) (lf 15101206733) (lf 1859763)) (node (lf 87970997764232) (lf 12685107355) (lf 1810525) (lf 3293443)) (node (lf 99517413531813) (lf 292768064666468384) (lf 1153045214564843680) (lf 3277139))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 1794255) (lf 13503584176538450182222)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 14698586323) (lf 7986667575)) (node (lf 6241624097) (lf 4362575917) (lf 123709890978005) (lf 3178789)) (node (lf 25841275035655) (lf 565315) (lf 125909316706469) (lf 3342701))) (node (node (node (lf 13355901063) (lf 116560447045686) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 15906513101) (lf 17248886961)) (node (lf 14295408787) (lf 103915996881045) (lf 990909030104334484) (lf 8255283293)) (node (lf 6509830161) (lf 69823216705591) (lf 12913288357382577635406) (lf 3178801)) (node (lf 127005875364007) (lf 15369674949) (lf 4353900032388126785574) (lf 13087408144))) (node (node (node (lf 11342520453) (lf 15772155968) (lf 11342520453) (lf 11342520453)) (lf 16040452239) (lf 14027448519) (lf 811059)) (node (lf 1499287) (lf 105015642841239) (lf 1108007568553951382) (lf 9445881521099734106302)) (node (lf 811043) (lf 17114341567) (lf 17114587343) (lf 3342661)) (node (lf 468396903785332744) (lf 14430036103) (lf 1621353597059760168) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23661f7855109e1 0xc0e18186950615 0xb86170868d05d5 0x1bda175c2c1060d) (w 0x12c427a430b8d9e 0x1b8c33c84ce91b7 0xdcc1be823891bb 0x19cc33c86f686e7)) (q (w 0x13e433984f291bf 0x1b0c2bc84fa89e7 0x177c33f82fa89f3 0x172434485ce91c3) (w 0xd840de82f68b93 0x1cfc3ab819b0452 0x1c4c38c87150e36 0x17aa2e7c6b9001e))) (q (q (w 0x1bf2471c6950d3e 0xbe2472c6930d32 0x159422348e78cf6 0x1a0427a48e98ade) (w 0x1a2c26f48eb8cea 0xad417c44df89ce 0x23b625884d089cf 0x404477c6c309fd)) (q (w 0x23ce36786e691e3 0x23d607b80fd0045 0x13f627e86930a05 0x138a281c56707f2) (w 0x23e607488f787c2 0x4ca47dc6990d0e 0x49247ec2c9058e 0xdec11c48ff82d2)))) (q (q (q (w 0x59c092437186e2 0x240e2d285da9203 0x1382482c9011085 0x1f3c3c7490781ce) (w 0x242e386859a9213 0x47a486c16f0ae2 0xe3411c490f82d2 0x5a448088769223)) (q (w 0xdfc3804913824a 0x245e1c58302922b 0xc1a48cc38b02a1 0x171248dc6c50716) (w 0xff4280491d8c22 0x248636786f2923f 0x13fa491c2b505b1 0x19e437949258ad6))) (q (q (w 0x135a494c4f1124f 0xf6426e492b8a62 0x24be36786f4925b 0x8e2483c6a9120d) (w 0x6040cf81a71196 0x24ce1ff84fc9263 0x22f249ac35b0ded 0x1ab437a49378bee)) (q (w 0x24ee39980f29273 0x3d249ec69505c9 0xa8411c47338e66 0x25061ec84de927f) (w 0xe824a1c4a70b41 0x39c457494586a6 0x1ab437b494790ae 0x1d6c3d487949293))))) (q (q (q (q (w 0x8e24a5c2290866 0x24a24a6c6210c9a 0xeca23ac47508f6 0xffc011447b8556) (w 0x253e1a983069253 0x25460b3837f0771 0x1d7611487230eb9 0xc1a4a9c4bd09c1)) (q (w 0x237c27849558d8a 0x25660eb830292af 0x12c4269495b86ee 0x257e164830692bb) (w 0x23c24b0c67f0b75 0x1f2c39a48f18afa 0x107c22d84208e6b 0x1ce6391873892c7))) (q (q (w 0x8a4b2c24b0471 0x74418149678592 0x25ae1c1823892d3 0x210a4b6c377060d) (w 0x24a24b7c84d02ea 0x5d443949298792 0x5d443a4971914a 0xaac10e49739162)) (q (w 0x25de2d285ba92eb 0x25e60c081830431 0x55a4bdc5611265 0x15ac27e497d8ae2) (w 0x260636a86f692ff 0x260e34986a10611 0x5424c2c5f712ed 0x59c08e4987817e)))) (q (q (q (w 0x262e30989789313 0x134a4c6c6c50611 0x1d6c114498f8d02 0x5a42b8859e8eb7) (w 0x182c0ed821a9323 0x265623186649327 0x1b2420089670611 0x1184223496783b2)) (q (w 0x167c2d084850a1e 0xa840cf821c932f 0x266e15583b89333 0x23d24cec8df09e9) (w 0x23d6080880d1112 0x1fe44cfc6cb0611 0x86a4d0c183030a 0x1b9a4d1c6130556))) (q (q (w 0x1a8a4d2c535068e 0x20c08f49a78a26 0x26ae0ad83a29353 0x138a4d6c0830249) (w 0xd6c17b49af87d2 0x145c2c049b18d72 0x26d63e687529367 0x1ca24dbc3df0b95)) (q (w 0x1ca60458229136a 0xb524dac6dd0d45 0x24243e149b9868e 0x26f632089bb8866) (w 0x1c624dfc18903f9 0x3c3ab89c18f96 0x3c4e087909387 0x1a6c38349c18866)))))) (q (q (q (q (q (w 0x271e1a086e6938b 0x1e424e4c2b505a9 0xca437249cb8f96 0x1adc2a984f0939b) (w 0x274619482e4939f 0x1ae44e9c2b505ed 0x54c191838e93ab 0x1c8c39049d782ae)) (q (w 0x1c8e16280c88e43 0x2766267867d0b6d 0xb941c082530471 0x276e16082eb05ce) (w 0x108a4eec2c70d45 0x64c0fe49df80f2 0x278e163823893c3 0x279625886b709e1))) (q (q (w 0x27524f3c6cf0dc5 0x35c26849d586b6 0xb624f5c53113d3 0x1afc27849ed8312) (w 0x18d422349ef8962 0xf24336866708fe 0x19b4128866493e3 0x27d6332863713e7)) (q (w 0xe8a4fbc6db0471 0x189c37149f98676 0x1c6c38c800e93f7 0x9d413783b28e33) (w 0xb6434084d08e37 0x19b422f863693fb 0xca437349ff8cce 0x280e26189b49403)))) (q (q (q (w 0x1f22502c33b0dcd 0x114c3714a078eba 0x77c4f183069413 0x32c26b4a0b8306) (w 0x283e16082e2941b 0x8e2508c2c110a9 0xd4c37a4a1383aa 0x270e4e18228942b)) (q (w 0x281419d867b05ad 0x1d5e3ab8228940b 0x1b8a50bc67f05ed 0x16da50cc4d10cf2) (w 0x1e442194a1b8cee 0x28761a582388f23 0x133c50fc6790dcd 0x263e4c782d89443))) (q (q (w 0x1bda511c25305c9 0x1c4c0074a258cf6 0x14c426847138e2a 0x289e298858e8e2b) (w 0x13ca4f2c55313c9 0x18944fb4a2981da 0x1b642bb870693ef 0x28b62a5858e9457)) (q (w 0xbd617e867505e9 0xbea17ec2b505f5 0x172a517c4f70d02 0xe2c3834a3187d2) (w 0x28d633d86e69467 0x154c41f4a3785ae 0xe143834a399066 0x21640ec882a9477))))) (q (q (q (q (w 0x28fe29888ec947b 0x1ae449a4a4181ae 0x290e04080ae926b 0xb5a522c6bf09ed) (w 0x29261a38a4781ae 0x13fa525c0cb09a1 0x24243d14a4d897a 0x293e2af89098866)) (q (w 0x27a51dc6db1475 0x2140934a5184ee 0x295607684f694a7 0x13c252bc2910745) (w 0x271448d4a598cf2 0x28724e2c0ff0716 0xab45214a1d869a 0x296e0af858e9487))) (q (q (w 0x297628f815b0b39 0x137a52fc56b0b31 0x11fc2cc4a61879e 0x299629d88ec94c7) (w 0x117c3334a6781ae 0x19f42ed4a698cda 0xa7450e4a6b89ee 0x2ba536c3b9076a)) (q (w 0x14ec2684a6f8136 0x29ce253841a94e3 0x13ea53ac6510471 0x158427d4a778ace) (w 0x13142804a798986 0xb8253dc6cb021a 0x19ba53ec3bb0496 0x1c0253fc66b0bca)))) (q (q (q (w 0x2a0636583790ad2 0x1772541c5710e01 0x1f3c3bc4a858b4a 0x2a1e29d86e68ef3) (w 0x6d41714a898d9e 0xc22545c22f0586 0x252a546c05f00c2 0x177a547c63b0c7a)) (q (w 0x16a42f54a918cfa 0x2a5613a81e69527 0x2a5e3508983060e 0x2a5254cc0550249) (w 0x14041848307151a 0xd41734a95820e 0xee254dc0e3024e 0x127c2d04a9d853e))) (q (q (w 0x211c42a88e8953f 0xeec154837091d3 0x126c2cf4aa1876a 0x2a962b5859e9547) (w 0x2a544d0c1071341 0x126c2b3859e952b 0x9bc08181e6954f 0x2aa618283070306)) (q (w 0x18e4555c3ed0be5 0x1bfc2f28304955b 0xcc09045e586f2 0x9bc1dc4aaf824a) (w 0xd3450e83711563 0xeec15383709567 0x26c1404ab5876a 0x28745598371053a))))))) (q (q (q (q (q (q (w 0xc1a04dcab5069a 0xaa411c428181da 0xed41dd836f06ea 0x2ade0ef83049567) (w 0x13da55cc6390bb5 0x147c4794a919522 0x2af61e7841a9577 0xc1255fc6ad0615)) (q (w 0x16ea560c6c506f2 0xd41704ac3879e 0x18e42f44ac58066 0x2a063868a80958f) (w 0x9d4180805d03c5 0x2b2654488a88603 0x17ba4b2c27112c9 0x1ac446d4acb80ae))) (q (q (w 0x2b3607384e291b7 0x29ba567c54b157d 0x1a7c1734a6f875a 0x1b1c2f94ad18d12) (w 0x1aa425e8acc95a7 0x1c86390800e95ab 0x13f256bc6c10bd5 0x15a427e4ad98ac2)) (q (w 0x2b7636385ee95b7 0x287256fc5a90c02 0x7841844ae1853e 0xee41ba8a1c95c7) (w 0x25c0574ae58776 0x25ae1c4896a95cf 0x2ba635381b105cd 0xc12575c6390dfd)))) (q (q (q (w 0x9d41844aed84f2 0x2ada577c2c105d6 0x1b241754af18d92 0x2bd61948a8895e7) (w 0xb9a57bc4010841 0x15a44774a239446 0x2bee1a088f295f3 0xbaa57ec26f0605)) (q (w 0x16942ef4aff92d6 0x276e57789da9603 0x2aca57fc6c515fd 0x1b141754b038e1e) (w 0x27dc37f4b0586f2 0x129c3038420960f 0x5bc1b883b89613 0x268617689a09617))) (q (q (w 0x29c2563c3ed158d 0x1a6c37f4b0d81ae 0x2c462d485e8961f 0x2bf61ba8afd0771) (w 0xc0a589c03709c5 0x10045844b1586ee 0x2c661a08a56962f 0x1c14380864d13ed)) (q (w 0x2c761a987009637 0x2c7e33d86cd05f2 0xf5c21989cb0ef5 0xb0407f891a8ef7) (w 0x28ec4888b1a9397 0x2aca488c6c10c8a 0xeea570cae515c2 0x1c12572c34d0552))))) (q (q (q (q (w 0x6d2381c7030d1e 0x2942382c03904aa 0x60c1804a5180b2 0x1c160c087048603) (w 0x7920f4c18303d1 0x61416641e58306 0x19563108654859b 0xfaa204c3c90811)) (q (w 0x60c0f143eb878e 0x7ae0c181ea83c7 0x18da0f3c18303cd 0x6040da46378c3e) (w 0x6ce0c081b2836b 0x6e20dbc181036d 0x6044b241b98302 0x18be30b862e92cb))) (q (q (w 0x73a0e6c17b0399 0x5f415f41cf82f6 0x12ee1e184ba857f 0xfd21ebc3bf07ad) (w 0xf041fb43f58782 0x190e30c864287ef 0x18fa1eac3bf07a9 0x1864320463f8c32)) (q (w 0x169e30d85a68c83 0x6720cdc1790335 0x43c4ad419d82f2 0x264e03a899292b7) (w 0x28c24dbc6a5136d 0x1aa45664a318d4a 0x236635d88d8959b 0x282a4cbc3c7132d)))) (q (q (q (w 0x8c44f84a0b8d92 0x2a2e11a8a8a93e3 0x2a5a55ac16b1569 0xf244b34a978d26) (w 0x11d62ac847492cf 0x2a3a2f2c6c50bc9 0x5ac04d4a8f8c32 0x2c7e3388b1e8137)) (q (w 0x173a54ac2ed1529 0x1c7c00745cf82f2 0x1c5e38b800e8e3f 0x8a2007c71d001d) (w 0x1d54114471d8ea6 0x8a63ac82288ea7 0xafa3aac763057d 0x1d9c15f47598eca))) (q (q (w 0x1d8e3c68432857f 0x10ca3b2c78f0865 0x1e5421947678f26 0x10ce3cb84328f1b) (w 0x12ea3c7c7a10975 0x1ec42d344bb8f3e 0x1e563da85a68f27 0x169a3cbc7af0b4d)) (q (w 0x1eb42d3479f8f66 0x1da63e687688b4f 0x1f023c0c7cd0f01 0x1f3438e47a18f9a) (w 0x1d8e3e687628e3b 0x1d022d3c7cd0b4d 0x1f3c38b47418f9e 0x1d4e3e787528e2f)))))) (q (q (q (q (q (w 0x1e5a3b2c7cf0ec9 0x1f2c3a147978f9e 0x1d363e5874c8e87 0x1e4a3c2c7cb0f09) (w 0x1f1c3a247938f96 0x1e1e3e387868e8b 0x8a2007c7c7001d 0x1f1c3b342298f8e)) (q (w 0x1cc63d487308ecf 0x1e223bec7a90ef9 0x1ea43ce47898f52 0x1e9e3d487a68f3b) (w 0x1e3238fc7a90e3d 0x1ea43c7478d8f52 0x1dce3ba87728f1f 0x1cf23a4c7750e91))) (q (q (w 0x1dd43a8473d8eea 0x1c9e3ba87268ea3 0xafa395c7750e55 0x227401142bf8eea) (w 0x10f621e80228eeb 0x8a1e5c3cb0045 0x200401143c7878e 0x1eb644d80228f53)) (q (w 0x8a1dec3bd0045 0xf3401143c98792 0x10de21b8022879b 0x8a221c4430045) (w 0x224401147af905e 0x1ece44280228f63 0x8a3dac8710045 0x222401147c19142)))) (q (q (q (w 0x1f2e42e80228f8f 0x8a3e6c8950045 0x211c01147cf911a 0x8e3ef80229003) (w 0x111a010c021088d 0x5c22347df900a 0x7600e8446802f 0x1dd2223c8210fbd)) (q (w 0x5dc3d447759042 0x1eb640f87ac8f53 0xf321dec8030779 0x5fc3ca43cd830e) (w 0x1e7e0bf879e8f2b 0x1e5a2d3c17f0b4d 0x5fc3c9479782fe 0x1ebe3f887ae8f27))) (q (q (w 0x1eca3d8c8150f61 0x1ff43da47b39012 0x1f0641287c08f6b 0x1f2a3e3c80d0f8d) (w 0x20643e647cb8ff2 0x1f3e40887ce8f9b 0x8a3efc7f51001 0x282c18140238fa6)) (q (w 0x11d635b84748fa7 0x1732400c6cb1529 0x1a74402c6eb0c4e 0x1a9426f84e30a3e) (w 0x64c4b082d4905f 0x21760398b16908f 0x21c615c82b71385 0x221616e82d70322))))) (q (q (q (q (w 0x222630683df0845 0xd40da488d894e 0x108a448c2e71446 0x225630684a707c6) (w 0x226e08180f9078d 0x22760ec86c90bdd 0x228631884a30cc9 0x25862b1856d0039)) (q (w 0x264c10c824b0371 0xb5a505c1db0c16 0x25ac4aa4a95856a 0x37c07287ae9643) (w 0x129c30984209647 0x904229894a964b 0x2c9e2dc85bb0c2e 0x40c44d83c9083d))) (q (q (w 0x6941734b2981f2 0x260c0eb83ca9657 0x15b424d8596965b 0xc141c18964965f) (w 0x1824471821b0432 0xe0e0ec86c50c8a 0x2cc608180f90f5d 0x40c599c0f90fbd)) (q (w 0x2cde0ec85ea966b 0xb8a59cc19305a9 0x2a2c1618b3b8076 0x12d425989c09517) (w 0xb840c485ba9383 0x135c26780cb0cfa 0x7040e389c2967b 0xb0c54582e4967f)))) (q (q (q (w 0xa9c14e82389517 0xa9e1a983b0853b 0x17ca5a0c1c50bb9 0x153c4c04b4387fa) (w 0x2d1636a850c9303 0x7f25a3c1c51509 0x164a5a4c17b02f2 0x114c26b4b4b8a62)) (q (w 0x2d3e15e82f8969b 0x1b2c160811312d9 0x2d462d6868292db 0x133a5a9c0cb09a5) (w 0x153c2c74b558a42 0xdaa5acc52116af 0x21b21b3c367044a 0x1c1a1b5c37706fe))) (q (q (w 0x14945ab4b5b8afa 0x2d5e12581b48a4b 0x177a5aec33d0745 0x2d862d28b5f838a) (w 0x5c00e80210f69 0x2d9633d82f696c7 0x1f025b3c1c305f5 0x2da646b8017003a)) (q (w 0x1342573c06f15cd 0xdfc1db4b6b8a3e 0x5fc2dc881296db 0x4444994b6f82f2) (w 0x185c30e86e496e3 0xda4114876e96e7 0x32c2704b75861e 0x2de630e86e296ef)))))))) (q (q (q (q (q (q (q (w 0x13f25bdc2bb0d05 0x1b4c3734b7d8af6 0x1c1a5c0c33516ff 0x1aa447c4b838d86) (w 0x98413186f491f3 0xf0c1df84ce970b 0x97c5b28b84970f 0x1c2c5b64b6584c2)) (q (w 0xa5438e875e96db 0x124c3b18798852b 0x1b1c1fe84fa8ebf 0xf54390877e8ec7) (w 0xb923ccc3bf005e 0x186c2dc4b898582 0xecc1a68b1a9717 0x177a5c6c70b06f2))) (q (q (w 0x97c17a4b8f8cfe 0x98417b4b9184c2 0x2de630b8b789727 0x2e560bd817903fd) (w 0x27625cbc23f0dd5 0x124a5ccc62907a2 0xcbc5bf4b9b8f3a 0x2e7e3038668973b)) (q (w 0x177a5d0c57d1101 0x97c5424ba3809a 0x16942dc4ba584c6 0x11c423b85da974f) (w 0x2e8e0258ba29753 0x16ea5d5c57d0e01 0xd4c17b4bad805e 0x181c1fe8adc975f)))) (q (q (q (w 0x2ec618b836895bb 0x124a5d9c6450cd9 0x16f2216c42d0852 0xc322dec45108ae) (w 0x1bca5dac6cb0226 0x25225dbc61d0c32 0x1c0a5dcc3570dae 0x12ac3344bbb8c8a)) (q (w 0xff42f44bbd8c0e 0x2f063228607177f 0x1abc5e1c5a51745 0x2f1e255841c978b) (w 0x1bca580c6af1601 0x2f262aa859108de 0xe725c5c6171715 0x16bc3414bcb86ae))) (q (q (w 0x1b925e6c6df0b5f 0x15f44364a1b9436 0x2f4601f83c6979f 0x7fa5e9c4cb0d05) (w 0x743d84bd5805a 0x10ca5ebc0170042 0x9045cb4bd988a6 0x2f6e3228706972f)) (q (w 0x2a125eec4bd123d 0x1b2c1754bdf8d5e 0x1b0c32285f097c3 0x2f460c08bd097c7) (w 0xe8a5b1c87f16c5 0x7145804be58682 0x112c22789d897cf 0x2fa615787ec93b3))))) (q (q (q (q (w 0x15125f5c6d70de9 0xc325f6c4e308c2 0x841e44bef8376 0x112c22788dc97e3) (w 0x1e343de862e97e7 0x19025fbc24717eb 0xcfc4e14bf98f92 0x2ff636886e697f7)) (q (w 0x2ffe30386450bd5 0x1d6a5e5c32f1795 0x17aa600c2850516 0x2d1a601c64903be) (w 0xaa458d4c058d66 0x1c2c3628379171a 0x5c00e87c6980f 0x1902604c8b90042))) (q (q (w 0x302e37b86f90d6a 0x17a21b6c76f06d9 0xff432285050d3a 0x1a5c3834c0d8c0e) (w 0x30342f48301181f 0xff4363864517c6 0xffc08a85009823 0x1b5c6054c138d96)) (q (w 0x1d944a587c306ae 0x4de09b850c9817 0x1be260ac4b3099d 0x2c6a37cc6fb0ce2) (w 0x2c1a37dc70b06e6 0x1c2c154829f06e6 0x30463038c10960f 0x177a60bc8e509f5)))) (q (q (q (w 0x16942fc8b4708e6 0x29a25a3c1c50d7a 0x2c1c60cc6070c8a 0x1d8a60dc70b0c8a) (w 0xff42104763897a 0x10fc2a24c1d8c0e 0x133c2d986e2983f 0x308e29a858e9843)) (q (w 0x309637e86970bd1 0x1e32613c535138d 0x2d52614c5550a9e 0x845b44b558966) (w 0x1ae437a4b6991ae 0x30b62be88ae9857 0x2d7a617c57d113d 0x9f450e4b5f8d7a))) (q (q (w 0x5ac55a809b14da 0x29b624885928137 0x2ad6154829f0471 0x30c60c2818105c5) (w 0x30ce07683ed0a09 0x2fc61fc83ff17e1 0x23e261ac0e10791 0xf742114c37897a)) (q (w 0x30ee36886e29873 0x107a61ec3fd09f9 0x108261fc96307d6 0x78a620c4ab00f2) (w 0x310e2f785e904f2 0x1bc622c4ab0841 0x108401b8418988f 0x312e1f584189893)))))) (q (q (q (q (q (w 0xb92626c0e109c5 0x7140fe4b3b9676 0x103462683c8989f 0x314661b84bd07fe) (w 0xbd2629c0530835 0x13f262ac4fd01da 0xf2a62bc3ff022a 0xfac20d4c59898a)) (q (w 0x2ae12580aa98b7 0x1bfa62ec64b13e9 0xe1c55b4c5f8c9a 0x31862368a4e956f) (w 0x318e0bd817d05f5 0x31960e48a070c85 0x8e2633cb871105 0x19a451d82a50536))) (q (q (w 0x2ea65d4859098d3 0xfd2634c64518d1 0x1df43de4c6b809e 0xbc636c62f07ae) (w 0x2372637c4d1048e 0xbda638c62907a2 0x1af41ac8c738392 0x31de0e582fa98eb)) (q (w 0x31e6237846b0bb5 0x18246344ba99752 0xfc40e585de98d3 0xff40ec8be298f7) (w 0x15cc27d4be38c26 0x191430385e898fb 0x2f063618bc098ff 0x177263dc6bd18f5)))) (q (q (q (w 0x1b3433b87070c72 0x1b92640c6af0dce 0x10e42a14c838676 0xf7c0da44398a92) (w 0x15260b08a268a87 0x2a8a642c35b0739 0x9ec04f4c878ade 0x1594644c15502a6)) (q (w 0x12142044c8b887e 0x323e03987ae991b 0x1f4648c0e3024d 0xdcc1a68a7c9927) (w 0x3f43d74a7d8e1a 0x152c2784c9581ee 0x2b8e3648ae2992f 0x32663608645160d))) (q (q (w 0x172264dc1011249 0x1545654c9d8c4e 0x327e318866e9597 0x13fa650c0550245) (w 0x179c0f34ca3820e 0x49a2f3c06104f2 0x1cc1e54ca580ee 0x59407e8124994f)) (q (w 0x3dc3d74ca980da 0x2b941b983b49957 0x28b60ad8a2c995b 0x32be0908053024d) (w 0x150a658c8f3107d 0x1b3c610454387c2 0x32ce56885ca9843 0x107265ac0ed11b5))))) (q (q (q (q (w 0x1ddc1eb4cb7891a 0x288c0da4cb98e26 0x9dc36481e69977 0x32fe0ad858e997b) (w 0xb92660c6d70ded 0xca44794cc38d52 0x18cc0d685c6998b 0x332629788f2998f)) (q (w 0x171a665c5351989 0x1adc1854ccd8b52 0x2bb613e8aec999f 0x1eba668c4bd0a01) (w 0x2b02669c0e901c2 0x77c3288b0f961e 0x11d623a847c99ab 0xec223ec4bd09b9))) (q (q (w 0x5620b5c16b053a 0xf7c26e429d8266 0x336613781e699af 0xe8a66dc4a70cdd) (w 0x24e266ec33f172e 0x129c2cf49398d9e 0x5ec0be82f699bf 0x338e29d84ce99c3)) (q (w 0x227a672c3bf0786 0x166c3868ce78d9e 0xad435982f899d3 0x33b6367868299d7) (w 0x33be26e803d09c1 0x2f42678c52f170d 0x33ce17082e5058a 0x1a0a67ac0bf0779)))) (q (q (q (w 0xf141e18cf7856a 0x33ee2a9854899f3 0x55a67ec64d0e05 0x33d213fc70304fe) (w 0x33fe2708cf581ca 0xf0c2694d019106 0x339a681c0d7077e 0xf141e186830e16)) (q (w 0x220a673c6b3056a 0x341e3548d0599e2 0x176a673cce7108a 0x18e432288930bee) (w 0x1a0c367889f0dfa 0x223c1e283c30782 0x33c444186a51a13 0x339c6838845056a))) (q (q (w 0x3402673c6b30d0a 0x145c28a8ce719e2 0x1a0a673c51b0a32 0xad41e283c319d2) (w 0x339c44581750d66 0x339e42d85170a2a 0x241c672cce51105 0x145428c8ce7108a)) (q (w 0x33a6253859699cf 0x319a680c3471529 0xf7c4474d078a62 0x343619c82d69a17) (w 0x34464228d0f856a 0x33fa254c4a90b31 0x220a67fc5150a32 0x146c68486a51492))))))) (q (q (q (q (q (q (w 0x1acc15a86850a2e 0x1b3c44f870910b6 0xf141e182b50d06 0x339228dc85b0d66) (w 0x146e28d88450d52 0x146e28d8cff19c9 0xd64394c0a30e51 0x2e7466e839d0746)) (q (w 0x14d41a085930286 0x21bc28d888b02c2 0x1c44b87ff19ce 0x146e094885b084e) (w 0x50c66e87290745 0x14d40b083410b26 0x109c00388970ffe 0x109e3608bda800f))) (q (q (w 0xf0432185e31126 0x1ca644f83c50856 0xd541ac8129000d 0xf0c1e08a5499cf) (w 0xa3c503872899ff 0x17a2394c8970ffe 0x1b043278a0787f6 0x34562fe85ba9a27)) (q (w 0x1bf268bc1a705c1 0xe7268cc6c10c8a 0x347619d8d1b82c2 0x58468fc3410739) (w 0x21bc42d8ce71a43 0x348e25e88f099cf 0x222a692ccf11106 0x159c5314ce799ce)))) (q (q (q (w 0x166424f801694c7 0x349e080856b0a06 0x34a62b384950b31 0x349e44c8d270779) (w 0x297a695c6c7177d 0x34a46938021093e 0x13da693c1691132 0x220a694c3c30782)) (q (w 0x47c06580e512ba 0x34a407683bf00fa 0x339c693888702d2 0x34b628d885b0d66) (w 0x34b41de80bf0241 0x221c3598d2901da 0x146c67381691a4e 0x1b046344d2790b6))) (q (q (w 0x34b610285ea98d3 0x192c697c56d0e05 0x8400b83bc9a63 0x117469ac49b1a67) (w 0x1c244c84d379132 0x34ee28f8afa9a73 0x349c69b8d39113e 0x146e437851b19ce)) (q (w 0xad4673c0d71a19 0x220c28f8b869a4f 0x34f61ef84e29a6f 0x30c69fc1670241) (w 0x216c3598cfe9a83 0x34dc67a81670242 0x4045574d438a36 0xef40b38d43110e))))) (q (q (q (q (w 0x146c69b8cf51a82 0x350e36385009a6f 0xf141df81931a29 0x34f63528d3c9a2b) (w 0x20ba6a2c2570365 0xaac4a84d4787be 0x49a6a5c70b1a93 0x2140914d4d82ce)) (q (w 0xf846a083bc9a9f 0x49a67accf509be 0x35061de816700fa 0x220c0ba8d071115) (w 0x4840618d409a0f 0x40427b88869a83 0x35461e183c101da 0x350248fc6c7123d))) (q (q (w 0x146c69b8cf51a0e 0xf0c67a888316a6 0x146e69b851b077e 0x224a5a9c4a31a69) (w 0x15c43814cf59602 0x34d626988829a0f 0x34de325857f0e05 0xbe2625cc491895)) (q (w 0x1b343414d4186a6 0x35561a382d69aa7 0x249617c80ed1249 0x355e27f84850a01) (w 0x29161e183c11489 0x4726acc1651351 0x138a6adc1650102 0x13826aec4e108c2)))) (q (q (q (w 0xab40584bed97da 0x35863b082929abf 0x2d4a6b1c2910741 0x1b3c49a4b539132) (w 0x15c46b3c89f1acb 0x150426f4d698a96 0x13ec02f84fe9ad7 0x101620284fc9adb)) (q (w 0x35be2a58d65185d 0x1402088c1110a09 0xf7c2e24d7180ba 0x35d6156866c9ae7) (w 0x20ba6bbc5531ac9 0xb5416b81890196 0x29140768900905f 0x1a6bcc86f00e6))) (q (q (w 0x2f9414485351702 0x47c6ac815b0fba 0x3442003ca4501da 0x1c0658d1181ce) (w 0x146c6bc81291a0a 0x1e28d807310b6 0x1c42094c6b311cd 0x33e2473c5830722)) (q (w 0x39c69f4cf98d66 0x35ee1b883b09af3 0x33e44228d791a09 0x414473886f0d9e) (w 0x13f2473c89f110e 0x1bb408283ff185e 0x146c003888711ce 0xffc4b1400790b6)))))) (q (q (q (q (q (w 0x21143678cf891cf 0x349444f81051af2 0x1b0c6b34c2f9a0a 0xffc27e85010a96) (w 0x30bc43784bd020a 0x30be42d851b1a0a 0x32c0738d011089 0x2112692c0fd023e)) (q (w 0x85c1ce81a70672 0x17dc0dd82f3111e 0x224c2ed85e30bea 0xa0c148882d0c8a) (w 0x1c0c3ee863917ca 0x59c0a2816510de 0x220c1e28d2502b6 0x273c44f8073148a))) (q (q (w 0xf0435984f10a96 0x14542704d258786 0x147c65f45158a32 0x221c6788d248a33) (w 0x1c42d851b185e 0x30be3678c26800f 0x343a65fc15d0741 0x15ac4994d258196)) (q (w 0x5741ce4d79820a 0x35fe0658d3c9afb 0x4141ff8d6909f9 0x257468888829ad3) (w 0x35a444383bf0196 0x344407e811e9a23 0x1c445816900e6 0x221a688c85b0a36)))) (q (q (q (w 0x4940768105148a 0x106a6b4c17500e6 0x21ba6c0c49f07b6 0x1c4458d111ad2) (w 0x1672003c85b0a36 0x359c437451b8ae2 0x16842a5870f0e12 0x745a94d118b32)) (q (w 0x34462538d1096a7 0x39c6b3c3df09bd 0x216c0b48d109ad3 0xb1426280c89a23) (w 0x726c1c0fb01ba 0x108a4bdc50312f6 0x746994d85810a 0x361e0ae83a29a67))) (q (q (w 0x2d4e24d889916a5 0x362628f853f18cd 0x227a5a9c45d16a5 0x362e28f870915f6) (w 0xf042788d6f110d 0x167c2a586b30786 0x35be6c48b531b16 0x13c44438aa71a65)) (q (w 0x15045a9859f0a96 0x21bc3878c670a7e 0x22641e081691ade 0x147c42d86b30786) (w 0x22646994b539a22 0x1016082840498cf 0x25ea688c07d1129 0x1cc08283ff1b02))))) (q (q (q (q (w 0x34ce2608d3c92f7 0x319a6b7c56f0b31 0xe6a6c0c5610ace 0x340c4414d8986b6) (w 0x120424187029b17 0xf141e18cec9b1b 0x363e0658d0099db 0x364636383fd0be1)) (q (w 0xbe26c9c1750b3d 0xef26cac2b506b6 0xcec16a4d9781be 0x366e1a981549b33) (w 0x365a6cec4c5123d 0x2144484d9f81ca 0x368624b866c9123 0x125c30683df0831))) (q (q (w 0x6242e44da387f2 0xdfc68d886e9b4b 0x1cc6cb4da786a6 0x36a6039843c9b2f) (w 0x36ae08280fb0779 0x140406483ff0779 0x31926d6c0071b56 0x1b4c58085db032e)) (q (w 0x17dc67686830b76 0x1ffc1e1842b0782 0x1acc1e283bf112e 0x21ba215c85b056a) (w 0x1c2c1a988979a3a 0x222c2a58d090e0e 0x16ac36682b516a6 0x10ac44986450d82)))) (q (q (q (w 0x33e4367889f0d66 0x348c4434c6590b6 0xf046328d0989e2 0x1b3c44f86b30786) (w 0x34226d7c85b19f2 0x216c35983c30782 0x36ac07289ae9a13 0x1a9425e86c309fe)) (q (w 0xd4c1bf8896935f 0x178a44bcb531116 0x21bc4498d1d05e6 0x1c1c38586390c8a) (w 0x222c1e283c10e02 0x152c42d86b316a6 0x1a4c6bf82d69a3b 0x291444b8d1d068e))) (q (q (w 0x34242a589af110e 0x1b3c44f86cd056a 0x36bc447885b19f2 0x26be0738d3c912f) (w 0xef267cc101023d 0x2b5467c803700e6 0x163c443815b1b06 0x1c1e183c109e2)) (q (w 0x216c3598b531116 0x1cc08f4cf981ce 0x36ac49983bc9a13 0x1c25e8d8311f2) (w 0x1ca2499ccf90a96 0xe8c366835905e6 0xd043738da7073a 0x59c3ee886f1702))))))))) (q (q (q (q (q (q (q (q (w 0x227c522815b02ca 0xf045a9888b139e 0x1ca642d86b30786 0x1f41de84c10e45) (w 0x1ca40a9811f00a2 0x24cc4438a4501da 0x33e42a580e7000e 0x225c422800790b6)) (q (w 0x1ec1de47298a3e 0x133c441489780e2 0xefc1e1851f0e52 0x24ce29784ce8e53) (w 0x29165a98cf11115 0x14d452280071105 0x36b2003cb531116 0x137c27083e10d1a))) (q (q (w 0x2112522c4bd0e52 0x33e642d80071b1e 0x29144438c6509e1 0x223c21588930d82) (w 0x227c1e183c107be 0x1ca426f82b519da 0x2114678888319f2 0x222c42d86b3000e)) (q (w 0xad4523400796a6 0x1ca607389528857 0x107a23ec3df08f9 0x2fc46338a7b1b52) (w 0x216e00388991006 0x32c06f892b1105 0xef444582c90192 0x13fc60985171b02)))) (q (q (q (w 0x1b2c1df885b0986 0xc3228bc007020e 0x1284211485b86a6 0x200228bc5171257) (w 0xef416484c5123e 0x41c28b808500e6 0x130c27f4517800e 0x130c2ba84fe92a7)) (q (w 0x291e00386cb148b 0x11fc52384a118cd 0x41c03e8423083e 0x34d228bc517000e) (w 0xd41de4a4781ce 0x1a7c16480550b96 0x1c18383030d1a 0x3196164830896a7))) (q (q (w 0x1a742e58d450b89 0x129c2cc4c678d16 0x33e6253842299db 0x6242e486270dd1) (w 0x147c16b82dd0cf6 0xce43754d1d8672 0x172c06589ec9a6b 0xacc346869f0246)) (q (w 0x1b141c5891b16a6 0x13dc4e780ed113e 0x1ac400383c30782 0x227a4f6c517110e) (w 0x13c400385531396 0xf0c1e089ed108a 0x222c28b88870d62 0x2d4e3588cfe93db))))) (q (q (q (q (w 0x27b428b888711fe 0x319c68e84dc8a2f 0x220c35280df112e 0x48455780cb09a6) (w 0x27b41df82cf02d2 0x291a44bc5170786 0x291e1df83c30196 0xe8c41682910fb9)) (q (w 0xca40d3815b02e6 0x291c17282e70242 0x225c42282c10d4e 0x220a44bc9ed000e) (w 0x2abc06584d31b2e 0x225c43781750242 0x145c4f683bf0786 0x3e403e83bc912f))) (q (q (w 0x1c28b889700a6 0x225e0ec82188a2f 0x4924f6c0df1a65 0x34760818cff80e6) (w 0x145a699c3390735 0x1ac427b45178c1a 0xf040768107110e 0xd4c1cd4d458786)) (q (w 0x34a63588d289aff 0x28ca6c0c6cb0619 0x6ec2ef4d838d8a 0x6ec0ec8cf49b2f) (w 0x227c32289c499eb 0x1c364854b0aa6 0xf0c1e0889309e2 0x6ec48b49c58d62)))) (q (q (q (w 0x13dc580889f01da 0x1c1e183c1139e 0x27164e285f70d62 0x20b26d3c517111e) (w 0x56c6114da99a2a 0x12f427f854b0242 0x221c00386cb020e 0x146426e4dab9b4e)) (q (w 0x2a3402b868d024a 0x14042a58dab1b3e 0x41c36584bd09fe 0x14666d38887000e) (w 0x36a26d3c3790605 0x7644164da9810a 0x1c2fb85fd1126 0x146628c8d049b57))) (q (q (w 0x17f441684a71b09 0x14644458517111e 0x145c6d4888e9b5b 0x36be35083069b53) (w 0x36b26d8c4bd1b15 0x36c464d4dad8bea 0x1c36585191116 0x222c6d488fe9b63)) (q (w 0x36c44438b530a32 0x2d4e0ec83088a33 0x36a607386a905cd 0xefc2dd818919ca) (w 0xb0428b888f078a 0x36b40038519108a 0x146655d89068a2f 0x2bfc44f89db0d26)))))) (q (q (q (q (q (w 0xb9401f83291136 0x39c3548da91446 0xb0428b88991006 0xa444fc488f800e) (w 0x1c1e08cf49137 0x33d6141839a99cb 0xc0c10a8dad86a6 0xefc2dd818919ca)) (q (w 0xc22672c007078a 0x259c364889d0d3e 0x36ac2fb889307c2 0x3454416861319ca) (w 0x339628b80071006 0x21bc672888f1089 0x1c4ad8d9e911f 0x1b2c526495b9a9e))) (q (q (w 0x163c443854b19cb 0x14d40ad8007138a 0x223e44781751116 0x48409280731b3d) (w 0x103c091488f911e 0x39c68a88449b3f 0x145c4ad882d1b3e 0x12f400386cb0a02)) (q (w 0x200c0ba8b0292b7 0x221a581c0071132 0x2c0c44589c512b6 0x223c194834110de) (w 0x1c6a285171a16 0x223e35382e68a2f 0x145c682495b8582 0x69c06e82e6938b)))) (q (q (q (w 0x2140924b038d4e 0x341456d888a9a17 0x227c449810707fa 0x1ac435686af110e) (w 0x224e6a88517000e 0x21ba448c8910245 0x5d441687dd1632 0x484042808302b6)) (q (w 0x27144458a470246 0x145c6c547dd9126 0x1bf228bc7dd108a 0x9540d947dd8ad2) (w 0x224e0dd85e284ab 0x8624e2c1a712b5 0xe7203fc60b00fe 0x1e420d4a478676))) (q (q (w 0x312423183ea9633 0x126c62e44638832 0xbea62ec709086a 0x843d94d0591d6) (w 0x3456456801d002e 0x351606e80e30f65 0x13f427f840718b1 0x2d44e14c598d8e)) (q (w 0xbdc63a82fb06aa 0x69c16182e29aa3 0xa5e14b893e9b17 0x13da49fc6c90609) (w 0x136c1f54d9f8962 0x1b042f443eb807a 0x115c28384329b57 0x2f763638bdc9b63))))) (q (q (q (q (w 0x17c24eec6c913b9 0x252a6d9c6450d82 0x6ca6dac35f06c2 0x16a444e4db7807e) (w 0x36ee0b78b6c9b73 0x36f606880d90e41 0x1c8a6dfc52f1441 0x4ca391c4c101c2)) (q (w 0x127c00e4dc18646 0xc6c11c4dc3892a 0xb43908db09b8b 0xb5437382d70dca) (w 0x371e07f83029b63 0x21c416b4dc994a2 0x11f6352847c90e3 0x31f636184c318f9))) (q (q (w 0x1b9a6e5c6cf1349 0x38c5114dcd868a 0x374608384fc9b9f 0x24b26dcc6051b71) (w 0x2d9c0cd4dd38a82 0x1d5c38f874301e2 0x9143754dd58eb6 0x13da6ebc34505aa)) (q (w 0x376607882fb009e 0x26726edc46b07ed 0x1ea24cec35b0aa6 0x2ba26eec2e5017a) (w 0x41c2804ddf81c6 0x2004258880a9bc3 0x2b343098607100e 0x183440985bb079e)))) (q (q (q (w 0x1a0c25782c102f2 0x1ab40bf86cf0bea 0x3a45954de382fa 0x1e843214de58d52) (w 0x2f7c1ea83ef0eee 0x205c2dd86291602 0x1834303881316de 0x5fc0bc800502f6)) (q (w 0x29ea6f3c5f50446 0x1ea2628c6a918a2 0x202c25e8c511826 0x201c6f181771bce) (w 0x379e6f18de698a3 0x202a6f4c70b0dfd 0x31444038c371bce 0x379e0b08c2298a3))) (q (q (w 0x1ac32187a10e49 0x17742ef829108e6 0x205c3578b4903fe 0x2c002817b0c0e) (w 0x17d4111817f02f2 0x15a46e847a19bc6 0x1e8430987ee9bd7 0x377659d8ddc8f43)) (q (w 0x56c0ba858f101d 0x2e343858ae10a96 0x5dc50e826f0a76 0x2b0462886c5103a) (w 0x208c3d087fb0582 0x17940f34b8d9bc6 0x1a1c3858ac10e36 0x2b0402e8b8d1bba))))))) (q (q (q (q (q (q (w 0x1e843fd8b050582 0xeca38dcde31046 0x7441058a1d0e16 0x1fec1bc8ac10e36) (w 0x5dc6f188230f42 0xc2238dc2c1103a 0x1b2455b47a18226 0x40c07c87a8956f)) (q (w 0x8641c08964971b 0x75c03883030436 0x207406e80e30f52 0xb044484c518e36) (w 0x314662889c50d0a 0x31445c680e31655 0x3712595c2c10d0a 0x1ec170821d049a))) (q (q (w 0x314640e8177034a 0x9346e2c0850439 0xb8450e831b069e 0x2bbc38d881d02ee) (w 0x377659580ff05d6 0xc8c4ed868b0191 0x1ea46ee819f0472 0x1c6c40e817718a2)) (q (w 0xc240eb82eb15de 0xc8e59582c101fe 0x314606e80e30f51 0x3fc18481d70646) (w 0x1fea191c2c11656 0xe1c1814b2b86ee 0x150c2724ddd83a2 0x2a2440388f30a3e)))) (q (q (q (w 0x208c17386930646 0x1a1417283290d8a 0x2bba2a1c22b0582 0x19a22a1c54301fe) (w 0x77c5494de3894e 0x2ade1608ab69527 0x177c03283ed00c5 0x1ea4181827b03fe)) (q (w 0x5ec06e80e3171a 0x1abc2a1817f02f2 0x1fbc55b88170bf6 0x774628427b8646) (w 0x2b7a0eec54304f6 0x1e143e2427b87fa 0x208c5e0880a8a87 0x141255bc6ad0d62))) (q (q (w 0x1bcc257854b0226 0x208c31c86cf0d06 0x5f41fe8bc10bd2 0x16a455b86c902fe) (w 0x17ec40b85fd1026 0x171428f89fa95bf 0x12c440383df19ae 0x208c3678683095e)) (q (w 0x16a40bf817d0c8a 0x8e436e802093f7 0x6c40d686310f52 0x201c1ef89b70b8a) (w 0x5f436686830962 0x7740bf881d02ee 0x17ac0f08ab70d4e 0x204c2d485e907f6))))) (q (q (q (q (w 0x205c364871b0bfa 0x2e3619187ef0bf6 0x1b3c2a58a331045 0x1a8c257868309e2) (w 0x27ec2f483ed171a 0x2adc364817f02fa 0x202c2fd88170b52 0x17f440986a715be)) (q (w 0xb0438d83230fde 0x12b40b980ae93f7 0x12cc225875e956f 0x58426884d70b26) (w 0x1f4455b880f0a62 0x11cc1bb87fb0522 0x205c35785df0bba 0x39c0f08059100e))) (q (q (w 0x1ffc0bf80cb18a2 0x1945a482831036 0x27ec0bc817b03fe 0xb0418483230fde) (w 0x347c3fd4adf85d6 0x2caa5c6c15b02e2 0x4745c687d10522 0x2d24175835315be)) (q (w 0x5e40bd81ff00ca 0x2b7e19187ef13f6 0x32c0738a65100d 0x5dc50e8b891657) (w 0x202c34281dd103a 0x1f420eecadf0d96 0x7743fd8291188a 0x1b2440b85df07da)))) (q (q (q (w 0x1c6c0bf8adf0d56 0x5ec0ff80651692 0xc8c3f789fb02f2 0x249c27a41dd81fe) (w 0x1c6e2d48bc08647 0x1f460be817b1361 0x23fa493c6a105cd 0x314409049fb81da)) (q (w 0x3b44fd807102d2 0x7401087a893f7 0x59c1da4adf802e 0x311625e8d3c971b) (w 0xa443e4872700d5 0xfbc0ff8b490c86 0x5ec2fd85dd0bbe 0x5fc0bc800b000a))) (q (q (w 0x16a45df40058446 0x2efe0cf82149693 0x1c1c6f6c6990a09 0x15d42bd8ade9bdf) (w 0x5d41dc4adf903a 0x5f425886829be3 0x154c3794df382fe 0x28fc4034df58d9e)) (q (w 0x1c1a6fbc0cb01ce 0x5f42a584ed1aa6 0x7743fb86b302fe 0x19142f1881689db) (w 0x308c27784ed0c72 0x5f40bd82fb02fe 0x33841a987d11046 0x5840ee87f70d66)))))) (q (q (q (q (q (w 0x1b04002881689db 0x1acc3e8882309da 0x22422f1c1dd0fee 0xbec07682e7034e) (w 0x1a54342817b02fa 0x1acc2f187ef09da 0x13b66fb81dd0fee 0x5f40bd89fb05f5)) (q (w 0x203c0ee87f70d66 0x2eec40b45e389da 0xd4c00285710e12 0x1fbc3e88ce11046) (w 0x7743fb86b30bc6 0x1772002c4ed101e 0x1b0c60644ed8bf6 0x15a46b288228bc7))) (q (q (w 0x202c0ee87f70a96 0x258c56f49fb800a 0x7ac08283ff09fa 0x21410c821d0536) (w 0x17dc3f78813034e 0x202c0ee85f50bf6 0x37ba56fc817000a 0x18e41f686c30afa)) (q (w 0x177c41180ed06a6 0x1f4417d8ce10bba 0x5f40bd881715be 0x7743fb86b302fe) (w 0x157a56fc0051016 0xe542c7859308da 0x1b3434186e70966 0x201c3d5852f17b6)))) (q (q (q (w 0x3d4691857d0e72 0xbec670882306a6 0x5f40bd880f0fa2 0x1acc0bf800d0016) (w 0x2b7c36381dd0fee 0x3162006c0051016 0x5dc0b48101155e 0x27ec002880b15be)) (q (w 0x289c4074005801a 0x324c403815b02ea 0x3ec2a587a9186e 0xff448f84fb020a) (w 0x3600287fb0d8e 0x13f44b184890039 0xb94628810500e6 0x17a42f78279143a))) (q (q (w 0x1fec363881d02ee 0x1a74350868b000a 0x181c1fe800d0986 0x5d40738a52801b) (w 0x59c59581208913 0x5f40bd82fb01da 0x1fec0ee87f70d66 0x36006880b000a)) (q (w 0x1ea6385864513fd 0x362a3e8c1671af5 0x3712411c6a70696 0x208c14b81a70c22) (w 0x20740bb80050ff6 0x1fec595898882ef 0x48a002c0ed000a 0x205c2fd8b9500ca))))) (q (q (q (q (w 0x28b440747fb801a 0x14ec4bd812509fa 0x1fec0738c51100e 0x1941f680051016) (w 0x318c0768b950bbe 0x1acc0bf881d02f6 0x1fbc2fd81dd0fee 0x16006881702ee)) (q (w 0x2b9450e83731539 0x12cc3414177995a 0xfd43c187650da2 0x5f42748ad5100e) (w 0x18a440d87ff0016 0x5e42dd83cf16de 0x5fc2ef85dd08e6 0x17dc0ee87f70d66))) (q (q (w 0x3440b80051026 0x26ec321400b82f6 0x1ffc11186cf0da2 0x11cc5b786291036) (w 0x1acc0bf85df0bba 0x204c2fb81dd0fee 0x5ec0068817000a 0x12bc566880682f7)) (q (w 0x202c0bd86831be6 0x17dc2dd83cf0016 0x3440b80051026 0x5f40ee87f70d66) (w 0x1fca002c17f02f2 0x5f416a8005068e 0x1600287f302f2 0x3682005c3791335)))) (q (q (q (w 0x21408e400d8c96 0x5ee0658a6082f3 0x2a4a0bec5530b1d 0x1ec093417f8d92) (w 0x88e2fb8b0083bb 0xbea3f7c0fb1b39 0x1acc4e947f38d66 0x5cc256859e8fef)) (q (w 0x1ffe09d858e8ff7 0x1e4a3cfc3c50f3d 0xf143ca4793878a 0x169e1e285a68f2b) (w 0xfaa1e2c3c50f2d 0x39c6a243eb88c2 0x1ca6354872888c3 0x2f7a3cbc709165d))) (q (q (w 0x17dc5e248078bee 0x203e3528cd69017 0x3172409c53718e1 0x4450548178882) (w 0x20763608c1a9037 0x5da4fdc6b916c9 0x1b2466a41778e16 0x282e35d8a6a93ff)) (q (w 0x3762530c6b11b3d 0x10d460f4a6b8d7e 0x2b7e35f8d049527 0x2672191c6b70645) (w 0x1a442f8499d8d72 0xb1458145ed8bda 0x2c062fc8c048be3 0x206a581c6b71be9)))))))) (q (q (q (q (q (q (q (w 0x10ec40e407580ea 0x207629b8b989037 0x27fa4ecc44d13b1 0x14dc5f943898712) (w 0x107c01e8c3e93ff 0x17ec2fe88c69657 0x2d960c98922965f 0x2dbe290852d0865)) (q (w 0x17dc2d281930b75 0x2d45d189c2972b 0xb6416a8261061e 0xad44e982fb03fa) (w 0x270e00281c50d7a 0x270c0fe823f05a9 0xb624e1c1c5056a 0x1c15a89c3004e))) (q (q (w 0x7142fc81ff05da 0x18644e1c1930b4a 0x66416c4b999602 0x2f6e0028cb8978b) (w 0x1ef25efc1c505f5 0xc4417b47bd8f3a 0x285c2ee4bf3861e 0x30161318261142f)) (q (w 0x8625ebc8cb17ad 0x1f02606c07103ae 0x20fa60dc10501f6 0x440754c1f8bfa) (w 0x1e8c2ae4c378032 0x3a461a4c518eca 0x149c2674c3589c2 0x143908bdb0866)))) (q (q (q (w 0x3bc15e82fa98bb 0x14dc50484ce98c7 0x1b9c0178bfa98e3 0x2fee00284d1099e) (w 0x672656c23d0339 0x38c6524cb98e7e 0x3ec06e8120994b 0x1aa465d8da899ab)) (q (w 0x49a670c0e71977 0x57c2c94d0582ea 0x379435088f89a8b 0xf1c2a284e49aa7) (w 0x21b26bdc4370886 0x26226c5c6ad0d66 0x1acc4304d9d81ce 0x74c1094d9f8d62))) (q (q (w 0x368607c87ce83a7 0x371607e80f70f9d 0x37661d5820d024d 0x39c6ec80850435) (w 0xa5c0e982389bb3 0x2fb46bd844500e2 0xd2c0c286a1058a 0x1aa417082e7069a)) (q (w 0x35320e9cd5301ce 0x35ee0e980e7040e 0xf1c6f2c167195d 0xb9435082c509c6) (w 0x6046a980e70d52 0x8446a64d5383a6 0x74c6bd8d531bb2 0x188453a41d381ce))))) (q (q (q (q (w 0x29d636085f30423 0x7400b80210045 0x15a42824d4d8fd6 0xdfc5414d538d86) (w 0x376619f86e69af7 0xbe417b804b01e9 0x14c02b84fc9be7 0x15ac0858c589beb)) (q (w 0x29e26fbc01f0026 0x2c626fcc6c707fa 0x1bc62d4b1987c2 0x155c3794c5b8022) (w 0x4a437a46d58daa 0x37f63c583f69bf7 0x252a5b5cb6b0b31 0x37fe00285570ab2))) (q (q (w 0x3806252849d002d 0x380e344869d09c9 0x11362c8844d0b1d 0x2212547c005151d) (w 0x1459f4885800a 0x2c9e0028b26967f 0x3a389c0050e25 0x1438b400f800a)) (q (w 0x270600289c08e2f 0x1c62390c0050e41 0x1438f4719800a 0x1d6e002875a8e3f) (w 0x1d5a3aec0050eb9 0x1438e4757800a 0x1d4e00287528e3b 0x302a114c0050451)))) (q (q (q (w 0x144a54c0b800a 0x30060028c009297 0x1e6214ac0050529 0x145ba4799800a) (w 0x35460028d5096eb 0x21c26dac0051b69 0x146d84871800a 0x36f60028dbc9b63)) (q (w 0x2892002c0051ba9 0x1d3c0e746758cea 0x17dc4334a258e3e 0x180c5a44dd590ca) (w 0x381638f875a9693 0x19043e2c7190f89 0x1d7c147894a9c0f 0x382e2c8844d1c13))) (q (q (w 0x383612b824b0cd1 0x1d1a392c7130e49 0x1f3a707c19b0e3e 0x230c0108017003a) (w 0x384e39084329c23 0xe741d183551801 0xbec33f85dc9c2b 0x1b2c08684fe9c2f)) (q (w 0x64c16c4e19898a 0x1b44314894a9c37 0x387637386eb0da6 0x387e10d80350429) (w 0x388635686af11a5 0xc1a509c1831425 0x388e3508693020e 0x383a672c10719c9)))))) (q (q (q (q (q (w 0x383e16a82d7005a 0x19ec36782d710ad 0x1c5c49d4e258dce 0xdb6114836c9277) (w 0x1e42713c19705a9 0x1902714c5510a9a 0x7444f14e2b84c6 0x28da4f1c3031642)) (q (w 0x38be29d8e2d81ae 0x137a5a9c6c916a5 0x106a718c3e101ca 0x38ce1f084df0066) (w 0x22e271ac1d90be5 0x182c71bcd2b11da 0x27f271cc6230c42 0x38e671c883d0326))) (q (q (w 0x17f471dc2ab1079 0x38fe1bf88d69c7b 0x147c2cd854b157e 0x35c1d483531c72) (w 0x129c3324e41874e 0x180c721c61f0c42 0x390672088cb0752 0x38da722c37911ad)) (q (w 0x14bc71c88cb0c06 0x18847208e1101ae 0x188c22284410876 0x1a943018d729c6f) (w 0x333a6b9c6230c3e 0xd4c1bf88d70aa6 0xbe40768bdc9c73 0xddc43582b50d66)))) (q (q (q (w 0x22b41a98e391812 0x10ec2208e111c6e 0x1acc4924e39888a 0x1a141a9886b056a) (w 0x17ca492c3770d16 0x3b447f85eb082a 0xad44e982f90376 0x22e4358837710d6)) (q (w 0x188c3108685124a 0x363c090492586a6 0x390615a82f901da 0xd4c358837710d6) (w 0x8dc6fb82cc9c8f 0x235c56784fe859b 0x1a8c166837905fe 0x391c60486c7097a))) (q (q (w 0x110421d8625124a 0xb3c1a98623088a 0x38dc45683a71c72 0xbfe6b988ca859b) (w 0xddc43549259c7a 0x2cde3648b36959f 0x171a6fbc6010bd5 0x1a845664e378c0a)) (q (w 0x32bc1728cf31c73 0x34b2679c6a901ce 0x34b63118621041e 0x391e2f580610bd1) (w 0x33ca724c6230c42 0xb3442a83a5074e 0x15c02f81249c97 0x15418081249c9b))))) (q (q (q (q (w 0x188472685f30416 0x492726ce490c46 0xff445c8a6101da 0x78a727c3ed082a) (w 0x188472785f30416 0x393e17686230466 0x22e4728c0cb14c9 0x81469582e11ca7)) (q (w 0x188472785eb03c6 0xe941d386230466 0xb3442a8e4b115a 0x2b3c1d38e4d05da) (w 0x393e0658a709c9b 0x39563c8878507ed 0x1a143638e5305c9 0xb3442a83a51c9a))) (q (q (w 0x6d2726ce4b115a 0xb82696c2311a5a 0x1e4c2d58d2d1ca2 0x155c3418c710f22) (w 0x174444c86150962 0x1acc37a84770022 0x442696cabf0d9e 0x152c6968c09080e)) (q (w 0x1114220843b157e 0x22b471f886b06a6 0xb0435082b31c96 0x1a541d282cd10aa) (w 0x2b1464841119c9a 0xb1408887751923 0xe9c16688551c9a 0x1a5459d4111874a)))) (q (q (q (w 0x394445642cd8d0a 0x71417b4d2d81ce 0x49c10681b49c7f 0x32441188d2d05c2) (w 0x1dd2725c3a7074a 0x32bc09082e5018a 0x324472586a71a5a 0x802062c3a7074a)) (q (w 0x41467f4e4b838a 0x302466a87751c9b 0x110421d8c91018a 0x3161d283a7088a) (w 0x1abc1d2c2b51c7d 0x2b3e1a98acf1923 0x3b408184e710d5 0x2b3c41e8071024a))) (q (q (w 0x234435783a706a6 0x2b3e06288550222 0x39026aac0cb1aa9 0x342a71fc8d10d5e) (w 0xd4c71f886b01f2 0x31442a8111074e 0x49a567cacf0eea 0x21aa71fc125017a)) (q (w 0x2b3c41e8377074a 0x44446883530d5e 0x1dd2567c0c510aa 0x3502720c0f90206) (w 0x2b3c1d38aaf01da 0x1af40628855056a 0x444468837710d6 0x4462fd8e3a818b))))))) (q (q (q (q (q (q (w 0x187c1ef86a50b89 0x57c5a54acf8c46 0x10ec2208e111697 0x390c56788ad088a) (w 0x187c3108665091a 0x111422082af1a9a 0x21aa6a0c60d0876 0x32c5c48d4d989e)) (q (w 0xf7c456852f09ae 0x171c1e781891b6e 0x197c1d68e110b8a 0x8c41418d410e1e) (w 0x110441e86230c3e 0x3506088843b088a 0x13fa71dc60d0b89 0x152c2a98c090202))) (q (q (w 0x1234708852f0b16 0x188430686651c86 0x187c22284410876 0x394e182886a9c87) (w 0x235a72bc1bb038a 0x188431286ff1c86 0x17241e784d69c87 0x395c0fe818905a6)) (q (w 0x384446b852f11e6 0x390c387870b0cbe 0x1a9c3528855115a 0x3504342868b0d1a) (w 0x110421d82830222 0x20f4062861f088a 0x49408287748223 0x4444654d419c7e)))) (q (q (q (w 0x390e3108d068223 0x64c42a8d2d05cd 0x395e14181fd0312 0x1dd272cc3ed0445) (w 0x71472b4e5b81be 0x1b0c36288b910d6 0x17e437f86850d2a 0x189431080c5107a)) (q (w 0x79c1824e5d8222 0x1c2c72e4e5f821e 0x32de1f68cb69cbb 0x397e1608e5f05d5) (w 0x38fc64980fd0ee9 0x392c0328167024a 0x21ac08882830bf2 0x23e46704e3f907a))) (q (q (w 0x14ec67788ac9cc3 0xb3419488f30a3e 0x230a166c6930d0a 0x23cc28f85351286) (w 0xb8c19483ad0756 0x397c34282cd036a 0x8cc1188e3f0582 0x4442d585d1018a)) (q (w 0x371a166ce5d11ae 0x31414181fd0376 0x20f408881930bf2 0x341271fc2cd10aa) (w 0x38fc6a64e5d81ca 0xa0c16688550326 0xaac41e81110bf2 0xb363618b5a8223))))) (q (q (q (q (w 0x74a47ec8fd060d 0x1b0437f44898912 0x38fe04980ac9a9b 0x2d0a6fec7211bf9) (w 0xfb45144b438d8e 0x1a142e34a29861a 0x6240c985eb1196 0x188410082030376)) (q (w 0x171272fc6230c3e 0x187c11885c71b6e 0x32c0934db78c46 0xaac41e81f11246) (w 0x36dc5eb8e5700ca 0x1a14364886b02ce 0x22e416785eb11c6 0x11143118e5f1a56))) (q (q (w 0x20f4310843b0882 0xa0c08888d10556 0x78c07c830683e3 0x1a341f18e490eea) (w 0x232c2e385c90d0a 0x6ec0fe81890326 0x187c119828303e2 0x2344155883d018a)) (q (w 0x29820f8c6230222 0x39241f681e30502 0x1a1434685eb0bd2 0x249446588ad1b6e) (w 0x34ac45c81f11c7a 0xb3c06282330556 0x1884311811111a2 0xa0606888ac83e3)))) (q (q (q (w 0x7c4088860711a1 0x24960658a9483e3 0x257e3ba8e4112bd 0xbaa5ebc0ef09e9) (w 0x234406286c901fe 0x36de0f888550222 0x38f606e80e30ee9 0x6402f805b0539)) (q (w 0x397e07b81209caf 0x208464983c901ba 0x4ca732c1671cc7 0x7c442a4e6781ba) (w 0x152c72b4e659cca 0x8dc6db886b13de 0x22e41f680c5088a 0x4444688e65080e))) (q (q (w 0x7c46ce8854818b 0x22b4732805f00ae 0x1740f140c5818a 0x78c02e8ca09b3b) (w 0x18842f985e90416 0x44446886230466 0x21540738db7018a 0xca428c4ca183e2)) (q (w 0x1a5436082e511ae 0x1aa40738ca10d26 0x44446881f110aa 0x2bd472882e48a33) (w 0x1b0436388d71172 0x247a650c6850d2a 0x34b453888b9095e 0x36dc11981e300ba)))))) (q (q (q (q (q (w 0x32842f985e90416 0x4444688519115a 0x32c06286230c42 0xb82732c1f110aa) (w 0x624732811d0756 0x1542fa883d03fa 0x6ec10581e300ba 0x215465085f30bd2)) (q (w 0x8cc31081f11b6e 0x44446882830c46 0x31628c88ad018a 0x48a088c05d1531) (w 0x2dda0f8c0fb01be 0xc1c16b88ad0d1a 0x3b434084af0962 0x16642a584f309e2))) (q (q (w 0xe6c37383530a3e 0x5b473188550676 0x39240f183fd1172 0x1b3c14186230bd6) (w 0x1c2446b86ad10fe 0x188430f84ad0cca 0x8cc11880c50562 0xd041cd451987da)) (q (w 0x1b24435835b1533 0x235c43f82830a32 0x187c25686650e12 0x8c406282b10c42) (w 0x56c4eb45198466 0x17402c83a10a96 0x21ac0f1835b1aca 0x188c2f485ed0d92)))) (q (q (q (w 0x1c2446b887f0506 0x188430f84ad0cca 0x8cc11880c50562 0x17c02d89d696ef) (w 0x146628c8b769943 0x1884312854b1465 0x2dde0b08be49467 0x21fc14185191186)) (q (w 0xb046704519818a 0x1466303851899c3 0x14a629485390f21 0x14e6062816110fd) (w 0x8cc46589310b8d 0x24c6311861f046e 0x2cde3118621166d 0xbda6dbc1610741))) (q (q (w 0xd4c6db4e638cea 0x21fc1418d329ccb 0x1b043834d33818a 0x18941a9835b11ae) (w 0xa0c54c4e698c42 0x31443f8e691cd7 0x39be19c88549cdb 0x2cda738c98309fd)) (q (w 0x1464736886b0c0e 0x235c1ad89569cdb 0x182428c49578d82 0x235c1ad8e629ce7) (w 0x18843648e349ceb 0x39cc2f64e358c46 0x1aac73a4e738c42 0x6ec10585e91b56))))) (q (q (q (q (w 0x188471a886b1ce6 0x1464062887f0c46 0x396a355ce6d0a96 0x22b40918e3581ca) (w 0x152c56f89ef01da 0x6ec10488b907da 0x21ac73683fd0802 0x14643558607166e)) (q (w 0x396c4ab85ea9cb7 0x2cdc45c886b0d7e 0x1aac1f6860707fa 0x188428c8e6d0a96) (w 0x1466062887f0c46 0x214355c0ff11fd 0x389e19b8e2692af 0xe84156815d0fd5))) (q (q (w 0x31443f828306b6 0x39b615687ea9cb7 0x31443f8283197d 0xd4c6e34e6d9cda) (w 0x396c4358e6d1ce7 0x3141a0887e9cdb 0xf3c331841c9ceb 0x1c0c10c81890b76)) (q (w 0x13d41f6854b010a 0x17dc357862109ee 0x39de28c88d10b4a 0x39c0c48ac309c9) (w 0x287c456851f1b52 0x16943498e770962 0x17dc1a986951cea 0x235c36188b91262)))) (q (q (q (w 0x146446886851cda 0x39de0768d0a9587 0x39d41d1815b1586 0x2a64062887f0506) (w 0x2b0e062887f0506 0x142c2ae85871c39 0x13dc27a868307de 0xbec0e587190972)) (q (w 0x1d5c2d286af1132 0x39e630a87530f46 0x39e407882f31aa1 0xb5c1aa81970332) (w 0x18541cd83a305aa 0x31d435782831132 0x21fc28c88d1056a 0x21fc19c8e79818a))) (q (q (w 0x6246cc4e7b818a 0xad473d88cb0b8e 0x22e44358ac310aa 0x39b446b86c30d8a) (w 0x21fc311861f0d0a 0xad47294ac3818a 0x394e0c482d50566 0x1a94736ce2f1159)) (q (w 0xe6c1a98e530b8e 0xa0c311861f0672 0x394e062887f1586 0x39f6062833910fd) (w 0x39fe1ad8b5b11ad 0x18843128dc710d6 0xa0c73e839b06a6 0x3a06062887f1586)))))))))) (q (q (q (q (q (w 0xd6c741cdc710d5 0x3a161a980c510fe 0x3a0a743c5710e0d 0xd4c7428e7d1cf2) (w 0x232c74088b91a66 0x6943ba4d339ca6 0x5841d14e5381ee 0x31443f82831cf3)) (q (w 0x189438385711186 0xa0c6bf8ac30c42 0x21fa6bfc0c510fe 0xc126d6c0c51b5a) (w 0x36244358e818582 0xa0c6bf88d71b5a 0x215456180c510fe 0x1a9c4984ac39a66))) (q (q (w 0x13bc17a49319196 0x2b0e73a8ac29a67 0x188431283531cfd 0x90c12385b89aff) (w 0xd6c36188d68487 0x2b3c4654d7f9afe 0x1b0c3ee4dad8bee 0xc0a3eec6210c4a)) (q (w 0x1a341824e758226 0x3a0e04184209cff 0x1ad40e28b8f1361 0x12f43658c9a971f) (w 0xfd4390878a9d0b 0xaf427784731d13 0xbd437a80450052 0x392c4d88b8f03fa)))) (q (q (q (w 0x1b3c0e2835b1aca 0xf1a745c6b50bf6 0x10646208a7b188e 0x311e2b58e189883) (w 0xac401e81131ab1 0x3a2c43582330462 0x21fc28c88d1107a 0x1dd444c8283018a)) (q (w 0x311c3ba89df07fe 0x21ac4108c4107fe 0x8c415884ad1d16 0x2b0c41e88c30466) (w 0x31443f851911a2 0x10824efc8990506 0x110400880790812 0x20c20e40798a32))) (q (q (w 0x11042048e829883 0x25c71f4c478a32 0x5b403c8c4700de 0x10ec46184ad13be) (w 0x2b0c11982310562 0x12e459f4079818a 0x226430a89cf0446 0x43c4ce886a82db)) (q (w 0x1bc04b806301da 0x2a1431e875680df 0x1dd40598b3f0e32 0x5b41f6806f07e6) (w 0x16942dd818f032a 0x185456783e11196 0x8cc11882b11132 0x17ec2a98bb90d6a))))) (w 0x2b0c28c88d1107a 0xf3c062887f00f2 0xdf 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10779756650938334606390874889960962898313741484036),(3,1491011),(5,9445881489759424290976),(6,1153061707910340784),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(55,581901944020866659539502489687),(58,1040456870329131143),(60,8671014647074959384672),(63,1040424433796546693),(77,9445786914167115235473),(85,52292129844532700460974216),(98,15772164273),(136,11208491143),(148,67624126308374),(155,36875705900513246224818197),(181,70729281746455554384216209),(187,9408893426019696132256),(188,92919471194260),(189,120960573808661),(190,572010485164728352),(191,8781695141208258961583),(205,10773348923201055662084),(206,10773348927599370608644),(217,810742502202318980),(218,1026915284316102788),(219,1026919682362613892),(220,1026919682631049348),(230,10846928735012546469894),(231,10847144907794660253702),(233,1008923427472842921),(238,92919471177861),(241,819750800968704134),(242,1035927981531660455),(243,1035923583082487942),(244,1035927981128999046),(245,1035927981531652230),(248,118211795378312),(264,9408915964908889538722),(273,56631627399206),(276,1806001728584532012),(289,468429893160902701),(298,810740302977540228),(317,127008962699430),(319,77380661294717441678770326),(320,1058462464221552659),(330,32038895664264827462058000),(331,8633945523490613698722),(334,67103426624814250410000526),(339,869298093987987519),(351,15089697890763104739346),(358,1148555359906619582),(368,103366241058964),(373,1107989974220185750),(378,34088551759894),(382,531454996156563478),(383,129208120156260),(384,105014636109975),(385,104465886920854),(389,69826907979838),(401,572017632124526614),(435,1432213955031851062),(437,106115690905654),(438,38085074311363111413989420),(440,1053948428495978658),(441,9408893426020367302818),(449,9408893446910551335048),(452,9445881510650816422063),(466,4353895506245625225257),(478,80273342496835),(482,216060880781411),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(490,1459212463857246212),(491,1459221259950268420),(501,125359158239381),(506,1468220762757849094),(507,1468229558850871302),(514,122060220784775),(516,1035945575865442438),(531,1148555359436914878),(533,46733271162933),(534,184724061036560),(537,15053020595190753755202),(539,923326993851793540),(540,15034196180),(542,932334193106534532),(545,986377388634980484),(547,119860593524899),(550,53332622811168),(560,99515802632276),(561,8744801651410431770822),(570,38387453479846891496267846),(573,1153027620231151785),(574,125908847091925),(580,117110941851817),(596,1013431976714305681),(605,14757800630218742456338),(623,120960574849172),(627,531458844581601302),(630,4353927053985890770982),(633,51682885550102),(636,1148536116574019782),(638,122060220711062),(641,123709488226454),(650,1098998719897100436),(651,67),(652,15772475569),(653,9445881507354093682848),(658,69825498669088),(660,14610298739071461736514),(668,129204495327265),(673,3006791),(676,53332622876737),(723,213861857525859),(727,36876591420795475506642981),(734,468429892825489444),(740,1062977070777794724),(743,1416241616446957777358985134688689933623803908),(753,1148544913472413846),(754,633902378359536635932738773170),(755,131404995559591),(758,1071984270166769830),(760,125906229469331),(791,1639370194458083372),(795,130307430383788),(799,1648386740300070990),(800,1648378493358686254),(801,1648386740299874350),(810,1144045712428351662),(826,69825297104947),(853,15100993672),(874,572022031244812375),(892,69826371108926),(893,77078097852481246535712930),(897,1153061708313116862),(898,125355601207437),(905,1751936540138848260),(906,53332018872340),(907,1769950938648330244),(908,1787965337157812228),(909,140203236565207),(910,1751958533056086060),(911,1823994134176776196),(912,1842008532686258180),(913,959366236768223379),(914,1193490186344906756),(915,3350793),(916,120960709206197),(917,3350797),(920,3318037),(921,1765458334472880134),(922,3252503),(924,3350807),(926,3350811),(928,3219749),(929,3252517),(930,3285285),(932,3350821),(934,3252519),(936,3350823),(937,1769972931565568044),(938,14757656497436332810258),(939,1783483730447679532),(940,14905230450026009223186),(941,1819512527466643500),(942,1842030525603495980),(943,32039854998555396720312336),(945,127008492937429),(946,14499618272979467206722),(947,14794766178158820032578),(948,3187007),(953,3350847),(954,129202415255684),(956,3219781),(957,262473514794756239832709087236),(958,3318085),(960,3187015),(962,3252551),(963,3285319),(964,3318087),(966,14942340130748496445506),(967,14942268070955837972498),(968,14610298737421724516418),(969,218259904036963),(970,224307217989731),(971,140202833838287),(972,3099395315889445421062),(974,3318097),(975,222108194734179),(976,1108003718115508390),(979,3318111),(980,631420150756321103077707219116),(982,80273342496875),(983,756685010740740136),(984,1026900988382969956),(985,954843394345042004),(986,864771401797632064),(990,2990417),(992,1143994578694602878),(994,1652857348336697348),(995,963850593599782998),(997,819735405523927094),(998,1035908187637710950),(999,1008886589873487968),(1000,8633945524590058242210),(1001,8634116662475879710870),(1006,1153061708111814871),(1007,810728206269186100),(1015,15503909011),(1017,30239925518358),(1019,34088551882790),(1021,140752589668497),(1023,436900847075958805),(1024,8486470663287281696936),(1026,73752924623199417563578428),(1027,60480052568102),(1029,56631627014151),(1031,125908847075538),(1033,6778691661),(1035,1148545463630962895),(1037,1148544912331382946),(1038,57181383336013),(1041,1031430430090764457),(1047,8449568160235771043890),(1059,3837377668281373466665),(1069,9076622340864584368191),(1070,15503990919),(1080,2150098844208105591415719610859524),(1090,2150098844208105591415721020260358),(1092,125908377272456),(1094,125909182619784),(1095,1031423832416878740),(1096,9003038028203050582164),(1097,6161744005855072501830),(1098,125909181988997),(1099,8560329682331811217544),(1101,292763115588943889),(1102,8560329705973257527465),(1104,9445804950009323200717),(1132,463924093772251215),(1133,51682885672982),(1134,59379802611780),(1135,69825297276990),(1136,35667149065308140458000406),(1137,1071984270166614182),(1138,1153061708313116883),(1139,1044953324808372359),(1140,1013432525396541492),(1141,51682885394454),(1142,50583374045204),(1143,1148539965200285846),(1144,17114521810),(1145,8523579452),(1146,10134519894),(1147,1098995421160833157),(1148,117112082702469),(1149,138003004956805),(1150,9076779973449752993942),(1151,15100723336),(1152,12953239688),(1153,4353927054535982620742),(1154,810730405426102324),(1155,120960574963893),(1156,12950091770787864870978),(1157,9408852909568585900192),(1158,140202833838273),(1159,123705125666952),(1160,77380661348783180349800610),(1161,82472499675200),(1162,9445881521099733975233),(1163,140200014823574),(1164,9408663724294946341006),(1165,140200014921878),(1166,9003074083391570215081),(1167,127008023134358),(1168,69826908110942),(1169,30240126828564),(1170,81917643251765),(1171,1098994319703179412),(1172,968383332164452484),(1173,127557107744904),(1174,1098999269653364941),(1175,69826908110910),(1176,1058473467928977508),(1177,53332018872388),(1178,572024229194113079),(1179,1026943867390058592),(1180,8523726910),(1181,2435213424755130548228),(1182,1112523260997050516),(1183,1040435979809603750),(1184,120960574922900),(1185,140752589652128),(1186,105007722922016),(1187,1143996227424780340),(1188,69827176415294),(1189,262470492037476332793191841836),(1190,1148549309102653602),(1191,1107986125593690175),(1192,140754602696880),(1193,1108007568822427798),(1194,1148522370866495638),(1195,15100993705),(1196,855784545856962695),(1197,1031424932129833108),(1198,47834460618772),(1199,9076856534643418120324),(1200,9408893443614701092999),(1201,127557107761288),(1202,1053947328648847525),(1203,69822808711137822655037572),(1204,855784546259771542),(1205,9408893424920318804130),(1206,118210453495989),(1207,810736450055700532),(1208,954851638131720256),(1209,963858837386477632),(1210,1044941227764777096),(1211,468430992873914404),(1212,127554691555464),(1213,1053968221987332231),(1214,9408852891972372971662),(1215,123709488152726),(1216,572022030372397118),(1217,116010759012502),(1218,56631627382820),(1219,7010483406423381401742),(1220,106112939622536),(1221,11342733448),(1222,1148518522240155798),(1223,382843355278901268),(1224,140754602959056),(1225,127005405552775),(1226,9445804950007913750725),(1227,77379886544987041975279776),(1228,8560158544446727987336),(1229,1153027620230996128),(1231,968374537145335958),(1232,14429905059),(1233,106114214838408),(1234,8188076085),(1235,74357940935342691024781490),(1236,87970997764241),(1237,88515048603696),(1238,10738647185),(1239,125908377288885),(1240,571992890495352870),(1241,9371954918370892693659),(1242,74357940935341590908985522),(1243,1044961022799683748),(1244,3557179428),(1245,13540387581146570522690),(1246,274854729019115366590001463342),(1247,743151116342337574),(1248,262468981064678267941168398340),(1249,3911173669917072728105),(1250,1031424932129874068),(1251,8188035137),(1252,32989040255012),(1253,17114259637),(1254,12684574828),(1255,572010484829143110),(1256,1098977826827305021),(1257,531458844581601318),(1258,571992890495377446),(1259,628940642424331266672850813070),(1260,468429892288651341),(1261,609140252437304072374580330644),(1262,75566866777478066511241399),(1264,3837377660034230853670),(1265,631420149206578397316054794390),(1266,572010484829167686),(1267,8523710556),(1268,50583239802933),(1269,53332018872373),(1270,15369674899),(1271,423386199433461815),(1272,77380034150470326601253037),(1273,1153052362061512877),(1274,77380034159485224383807692),(1275,1148555905367113890),(1276,35737685065760),(1277,69822679752751),(1278,414377898519330836),(1279,5704917069),(1280,12684574812),(1281,74357940935341591244529842),(1282,50581897388052),(1283,9076870068535266394319),(1284,67076383940677),(1285,4058752127208035762198),(1286,81919790981188),(1287,1098981675453816996),(1288,129204898652212),(1289,8634116660276118233255),(1290,860257356004376686),(1291,35667370430758767011749926),(1292,59379802611732),(1293,486445941139210300),(1294,8633945525140149616802),(1295,6174695484),(1296,50583239688252),(1297,1098977826827509908),(1298,252559716987521837668862312452),(1299,53332622876704),(1300,609126650398519927660924878935),(1301,1148553160883396798),(1302,122606351818844),(1303,4353823453049633685526),(1304,8560320698775009263749),(1305,1148553160681775199),(1306,6174507059),(1307,50581561843732),(1308,9371909852130196578344),(1309,1148553160883421371),(1310,8523260544995784310824),(1311,53332153114644),(1312,53332153114677),(1313,936841641964216462),(1314,135254628819094),(1315,35738289086496),(1316,5704687666),(1317,81919790981202),(1318,1108007568553975958),(1319,311992929939422362203222278210),(1320,113260906021007),(1321,11342708884),(1322,680108420758126662),(1323,292766963879641105),(1324,554007631661555782),(1325,53332622934033),(1326,9445746397715198877729),(1327,1013430876867526816),(1328,47834460635158),(1329,8302025743298712887456),(1330,5839167508),(1331,5839167541),(1332,1153052362061488304),(1333,391858251249369095),(1334,436899746557460497),(1335,636364051456599911014700556424),(1336,5704925204),(1337,123708347285640),(1338,631419243840446821342454792354),(1339,9076811512392852299974),(1340,1108009218089869510),(1341,118210789040275),(1342,5172593872878760172897590335242388),(1343,9445795942258902958247),(1344,9408965501208202059959),(1345,9445881521099733999806),(1346,4353927054535982620710),(1347,8187977788),(1348,8523522108),(1349,9003038032051945513128),(1350,1107994922022486151),(1351,314470321470415540720478142508),(1352,35667149065317487313469462),(1353,15034196175),(1354,32989040254996),(1355,69521019978091384634785926),(1356,4362584112),(1357,1098977826827403397),(1358,1153027620231045280),(1359,1153045214430601376),(1360,9445786914167584997536),(1361,1153045214564835488),(1362,1153045214095081632),(1363,1153045214095073440),(1364,74357424264358147099336872),(1365,9076870067985174544455),(1366,9076838540034976899143),(1367,10738647173),(1368,9445602264932722991264),(1369,77379886400860857709117600),(1370,1053948428160475298),(1371,1013406682913554568),(1372,8818075149170713051206),(1373,14832099388),(1374,114362497957957),(1375,8523595838),(1376,1148524020133937318),(1377,1058473467660542118),(1378,103366240837765),(1379,9076843046387409870919),(1380,1035944471051419708),(1381,9076843046387410083975),(1382,117112082825397),(1384,124806717800596),(1385,8781690634858913120422),(1386,118211795779765),(1387,9408911461862038323366),(1388,1013430327111630998),(1389,1148541614467629206),(1390,127008761372838),(1391,423386197419933718),(1392,77379886400858108795830432),(1393,1040432131183132807),(1394,1153027619627049120),(1395,936845490254913671),(1396,1031423832416747653),(1397,9445881521099733713007),(1398,1108016912255041711),(1399,1107986125795221654),(1400,1040435979809603759),(1401,1040435979809628310),(1402,12684615765),(1403,1044962121102721159),(1404,1148541614467727510),(1405,8523579457),(1406,9445602261084432236694),(1407,77077654900917355112841366),(1408,495452590638030889),(1409,69826371133527),(1410,1148524020133961878),(1411,77078097870502242115002530),(1412,127008694124680),(1413,77379886544978794094362786),(1414,5704925237),(1415,633902378211985180450276958374),(1416,9076870068535266418886),(1417,9002970490149545255045),(1418,106115154362518),(1419,127008693616775),(1420,959381083127947397),(1421,77380661402821425928437922),(1422,9445881521099733975103),(1423,77380661402821421431185430),(1424,77077654900915705845399702),(1425,959359089606967336),(1426,123708347064456),(1427,17282012711237326575327518455906025508),(1428,8560113498003617153156),(1429,8560316187477793742984),(1430,63777589254200074196631684),(1431,126459138875433),(1432,824251100920053800),(1433,6752319061932744146996),(1434,824257697989820468),(1435,1058473471284535465),(1436,454896551270432809),(1437,1098981675319574661),(1438,56826191711672146827321412),(1439,2150190453584585897409895756611588),(1440,35667370430758769427669033),(1441,1071983720075550886),(1442,4685896383670841393178),(1443,463926292258414633),(1444,1108016365720871127),(1445,53332018855953),(1446,490942942623146004),(1447,531458844581347347),(1448,36876591420795475506798642),(1449,1040432131183288470),(1450,53332421550148),(1451,1026918033095172228),(1452,572010485097603104),(1453,9408965512754617835710),(1454,35737349496864),(1455,3837386691973973729321),(1456,35667149065325183895003177),(1457,981897982156210240),(1458,454893802491289620),(1459,4353679326865501896711),(1460,1144034165945630846),(1461,68010268644528307246350356),(1462,1148524020469465248),(1463,123314344747336099095494722),(1464,14899929223),(1465,876604),(1466,38085074315869460290191404),(1467,6510092336),(1468,876636),(1469,4501537032622733484087),(1470,118211393142934),(1471,6174507067),(1472,753723),(1473,9408965508355497582782),(1474,572024230804594735),(1475,6174711875),(1476,1098981675453816980),(1477,58830852235300),(1478,140750441922748),(1479,38387232159441056772317225),(1480,30239858483222),(1481,4353679326866038972454),(1482,463926291520200745),(1483,6174416941),(1484,463926290647785513),(1485,1824002384541089808),(1486,6174548027),(1487,1071986469190107312),(1488,1004420927289540672),(1489,4353900032388126400519),(1490,4353900032388327940143),(1491,486445941273698340),(1492,35667149065323536439697440),(1493,9445881521099733917886),(1494,3837377684772437008389),(1495,860252403705200678),(1496,11732696752056584101934),(1497,9445881511203122577584),(1498,968378385771675814),(1499,69826908086366),(1500,69825297129531),(1501,1153061707843354814),(1502,1071986469189845137),(1503,8560104498502420471974),(1504,140203236540631),(1505,4353900032388327727111),(1506,454892702778163205),(1507,1044943978355630216),(1508,4686022498754461556768),(1509,69823350923296),(1510,35667333523754324494532645),(1511,1004420926618452022),(1512,108312969494662),(1513,36876591371251481760382997),(1514,3837107435808439205893),(1515,4353854987594686193683),(1516,123314455468331288261861442),(1517,30225949706249592599789572),(1518,127008023158934),(1519,4353895502396998885398),(1520,968378385771700374),(1521,1148544913002389673),(1522,4362469408),(1523,3837386693623241170985),(1524,1144020420103487504),(1525,572022031244574779),(1526,9003020034147855515796),(1527,9076653868811560337447),(1528,70730204196258027511496836),(1529,531458295094239270),(1530,269902968788186869195566759980),(1531,269902968788186869195566759997),(1532,1837529677708247086),(1533,166075409194554278433489542603624016920582),(1534,6174761020),(1535,1148553160413692070),(1536,14905446628855839596585),(1537,9076843046387410460847),(1538,35667149065299893718212646),(1539,9408839382824302059682),(1540,981902380337037398),(1541,21103644601263457654040081686669410348),(1542,1044935730206638215),(1543,9408947493957323702462),(1544,1148544913472413864),(1545,118211594346631),(1546,50583642480708),(1547,77380661402830224169296070),(1548,1153061707843215536),(1549,1144032512986611838),(1550,127008023117960),(1551,1144006672785416293),(1552,4685945928214611927122),(1553,6510329888),(1554,633902378211985201893505482950),(1555,8188076097),(1556,122408425186410819356295234),(1557,572024230267830327),(1558,1004420928631717972),(1559,8523620417),(1560,134153036538019),(1561,9076798001593969074199),(1562,604181237950603219490953248902),(1563,116560313360519),(1564,1044949476517675141),(1565,7248511067),(1566,127008492937366),(1567,8560316187477793636484),(1568,1044949476048404625),(1569,609136625549358428175966994566),(1570,125908511531156),(1572,127557309087877),(1573,8560316187478465282246),(1574,9002970490152766840979),(1575,3837386668332997222436),(1576,311992929976338370547801489474),(1577,936857587298787463),(1578,8191322751502737924134),(1579,122060220588167),(1580,8523395679379461947524),(1581,68916594074382001775976583),(1582,17614299395585093018868970260237697028),(1583,9445881521099733713071),(1584,311992929939422362203423604802),(1585,531472588476825619),(1586,1107986124788383891),(1587,70126147096801536703266948),(1588,631420755293017883389604470946),(1589,1468220762757849127),(1590,4021840609817492029444),(1591,269901155104287026273338302525),(1592,67075914219597),(1593,4353895506245625200687),(1594,463906499438460975),(1595,4353895502396998729735),(1596,4353900032388126875727),(1597,3837386691974577709063),(1598,140202431144134),(1599,1148553160413692102),(1600,5172623582532897584992720542728230),(1601,67077457584181),(1602,571992890830938144),(1603,140752589545632),(1604,67102983767830900373586054),(1605,68010157747887788702957702),(1606,1035950524204638342),(1607,756685010942066728),(1608,463904850171043881),(1609,12148015237),(1610,92369111253032),(1611,1004367593928802374),(1612,9408893446911222489250),(1613,135255031472338),(1614,1044961020786016365),(1615,9445777926760882086064),(1616,628940642682630724100044357767),(1617,1108007568553951415),(1618,99516540919941),(1619,950348591616041092),(1620,1187975),(1621,756687759519809576),(1622,10773348927599706152964),(1623,10738630791),(1624,1144006670503346216),(1625,73753035317174659844440212),(1626,83019436843093),(1627,1044942874816946247),(1628,14315123789751604518916),(1629,68916630846258663591673988),(1630,9113515823514512384134),(1631,35738289045521),(1632,572022030170832955),(1633,959370086871089300),(1634,12684615772),(1635,9003056068993060610221),(1636,69825498619964),(1637,12684615777),(1638,9003074085041173471396),(1639,69825297309758),(1640,1108003720128938134),(1641,7859128219301800099880),(1642,118209648001171),(1643,1099004217925476562),(1644,1035925232349929606),(1645,1153051262550024368),(1646,50581897322528),(1647,140752589668512),(1648,8412674664949647474820),(1649,5704925252),(1650,122060220833975),(1651,46733606690866),(1652,140752589668572),(1653,34088551882774),(1654,123709958095008),(1655,1098999269653364869),(1656,6510256195),(1657,117110606307488),(1658,97311141642300),(1659,4501537032622733451317),(1660,127558449922184),(1661,572010484829167681),(1662,1153061707239112879),(1663,10738647175),(1664,3691421716),(1665,5704802357),(1666,123708011348104),(1667,1153061708313141438),(1668,87970997764231),(1669,11342708886),(1670,35737685082132),(1671,35737819324436),(1672,15369773189),(1673,1148545463832297679),(1674,981901280825409620),(1675,1031427680908943508),(1676,1153061709118496990),(1677,53330676531260),(1678,12282232967),(1679,4362584096),(1680,6510092350),(1681,17114521813),(1682,81917978796085),(1683,46733606707253),(1684,5839020054),(1685,1071984270166999255),(1686,129204764188759),(1687,9445881514501254799550),(1688,1153061707440578750),(1689,3505273226209220026406),(1690,59379802447925),(1691,140754602811582),(1692,17114603728),(1693,14832099393),(1694,125908377288852),(1695,12953239700),(1696,1058464120670584964),(1697,1040449725517054102),(1698,53332488618001),(1699,1031441423663267900),(1700,140754602696873),(1701,17114341545),(1702,9445881521099197178046),(1703,11342626964),(1704,1315888263552030488972578404796024352996900868),(1705,9408852905719624155286),(1706,9999654962),(1707,1108003719927685270),(1708,10067542161),(1709,92918800089233),(1710,1098995421161300116),(1711,7674606730970861240456),(1712,14462468055461750177808),(1713,292768063391268881),(1714,69825297129527),(1715,125908847075476),(1716,125908847075509),(1717,1013427027905642644),(1718,1108007568553951367),(1719,1013430876397756576),(1720,9076766473646993891463),(1721,129208120287445),(1722,9445804950007913455761),(1723,572010484829003831),(1724,15101255815),(1725,9445881521099733999809),(1726,35738289143825),(1727,1058464114294644791),(1728,7932955736241568268438),(1729,1148555359906676919),(1730,127557309071529),(1731,35738154827793),(1732,571992890830938160),(1733,17047142519),(1734,1153061706366836926),(1735,9999671349),(1736,1071984270166909094),(1737,1153045214564843713),(1738,4686004455216075153430),(1739,6161744002556537618502),(1740,35737685082148),(1741,999887088542466111),(1742,819750800968704151),(1743,14362787959),(1744,8264965586775809491040),(1745,125908511531215),(1746,1062977070777794597),(1747,1148524020133838998),(1748,117110136520868),(1749,9408911461862038323398),(1750,1058473470075936871),(1751,1108001519562055830),(1752,20272877106370138091793196425368715270),(1753,1148545463832068262),(1754,2576128490155799620174094440783916),(1755,53330676531248),(1756,1040457421293019305),(1757,1148541612991152304),(1758,15089819494550180372486),(1759,53332018757692),(1760,119859586490514),(1761,1053966022494265479),(1762,123155436830816),(1763,12752183462),(1764,927845989125062799),(1765,8523620405),(1766,67076383744045),(1767,1098977826827509893),(1768,122060220711095),(1769,1099002018432434381),(1770,1035953270835454006),(1771,50581092057133),(1772,67076383842349),(1773,1468229559052197894),(1774,100617059377302),(1775,125906229543045),(1776,1108003719927611575),(1777,1071986469257355440),(1778,12953223303),(1779,6510329921),(1780,9408965512754617655486),(1781,1148541614467629239),(1782,9261373532570748764310),(1783,631423777755100336306609701014),(1784,1153045212618539184),(1785,84024698282161779601981458),(1786,122060220211335),(1787,9076870067985376362662),(1788,127008694296791),(1789,4686004479955556556822),(1790,30830486412040401280090116),(1791,2576128491667288936085707345477676),(1792,8634089656273022886021),(1793,1022438075987951764),(1794,262463237744553761983627837444),(1795,274853519207743932435632537604),(1796,17614096561584327188230061121174118446),(1797,144295842370696156140246925981062556663840),(1798,1071984268623061157),(1799,2028404386586195586886435954900998),(1800,1008926177124515936),(1801,262470492037476332790507159556),(1802,122105418783588137889505312),(1803,35667370430758766541848598),(1804,122060220588179),(1805,454892702778335252),(1806,262473817099998114286678687788),(1807,1044931881915957381),(1808,17047535735),(1809,118211661512887),(1810,1144013267573112852),(1811,454899300049502253),(1812,119687567288493311217205314),(1813,1648378493358686257),(1814,50583239622709),(1815,5704745013),(1816,14765695109),(1817,990909029970133125),(1818,129206911672454),(1819,73753182900152593737392292),(1820,117111143178419),(1821,1099008066820260036),(1822,129204764188806),(1824,129204898422916),(1825,1153061708111814846),(1826,1058452028123439230),(1827,9076870068535266394247),(1828,1108014716520554631),(1829,3837386668332997222408),(1830,14429716615),(1831,9999917138),(1832,9999933525),(1833,8670784959095850066054),(1834,262474119257666047147430658054),(1835,8191336262859966857351),(1836,109408320004134),(1837,1058443230553563191),(1838,1013427027099844741),(1839,10738630803),(1840,8412674679793054531752),(1841,4686004471159463534630),(1842,105009870544944),(1843,981886985496125589),(1844,8671010168207565119543),(1845,11878801470),(1846,129206843834421),(1847,129204696391741),(1848,9076798001592157913238),(1849,12282282047),(1850,118210252169382),(1851,11342708759),(1852,53330676514864),(1853,71030922617270641420066869),(1854,129204495032373),(1855,1108020211259728038),(1856,1107989974220185766),(1857,127557309087889),(1858,123709488275639),(1859,9408965512754617917630),(1860,25994783133581884581265412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e40378cfb1159 0x3102037c0c510fe 0x8cc11882b10956 0x22e403780c51586) (w 0x237c1a9829c80df 0x17c4e78019012e 0x154c03783ed0812 0x110411b88b90b02)) (q (w 0x8cc11882b1088a 0x31428c8ac30dda 0x360202fc0790b06 0xe841a989f91422) (w 0x31443f828302c2 0x17ec5c7886b0226 0x21fc28c88d1107a 0x17c0628ac300f2))) (q (q (w 0x17c1f68e8280bf 0x8cc11882b10956 0x39ba02fc0c51586 0x1be062887f0582) (w 0xc3203cc7170e65 0x19920b6c35301da 0x1884256829d8e12 0x35fc6db47338c3e)) (q (w 0x2676062887f0506 0x2a42392c72500d5 0x1c944efc3f301e2 0x22644ce88b918c6) (w 0x146446886af0142 0x152c6f340a18052 0x1b141c58707133b 0x7f410080a110d6)))) (q (q (q (w 0x17ec31082830c4a 0x230c28c88d1107a 0xac402f88d70e66 0x21fc11982311586) (w 0xe2c6e34733818a 0x1ccc0e2886b1423 0x235c41e851911a2 0x7f202fcac300be)) (q (w 0x21ac0e28e4b0142 0xac414186c50143 0x146446882330462 0x282399c0c503da) (w 0xac439986ff0716 0x1884312823103da 0x234406282830466 0x28602f85f50a32))) (q (q (w 0x31443f82831cc9 0x2a461948e788e67 0x21ac73d885505c6 0x1a5436186c51172) (w 0x232c39986ff0d0a 0xa0c31086250c22 0x28441e820f0dda 0x197c062887f00be)) (q (w 0x149c37140a180be 0x3a1a399c6d1041f 0x197c02f4ac386a6 0x1b141c58a82959f) (w 0x18841a98d069507 0x17c33089909883 0x28605088c3159e 0xd4c1ad8e7510d5))))) (q (q (q (q (w 0x264608084fc8cc3 0x2b3e0508e5b11ad 0x17c2fa83ed171d 0x28446b851911a2) (w 0x311e062883d10fe 0x3606342869505c5 0x1414159868b05c5 0xca442a81891b02)) (q (w 0x36244d883a503fa 0x17c2fa8283188e 0x28446b835b0d6a 0x20f40e280c510fe) (w 0x311e28c88d1159e 0x714623854b1cc5 0x234435a8acf107a 0x28446b835b0a32))) (q (q (w 0x2b3e08080c510fe 0x19841cd806f0f41 0x235c062887f0506 0x2b3c43586cb0142) (w 0x314735887e80df 0x198607f830306a6 0x17a567c0d11275 0x34cc7314c478c26)) (q (w 0x7141ad86b5171e 0x360630688ca9a67 0x21ac6238d331079 0x234402f85f50cc2) (w 0x235c062887f0a32 0x17e03788b90142 0x1be16a81931b01 0x28602a820903cd)))) (q (q (q (w 0x171a104c0611ae1 0x188c30f820b040a 0x311e352866180be 0x232c5ca8ce110a9) (w 0x28420d83cf07be 0x8c415884ab03ca 0x8cc0f380610022 0x234441e80c500be)) (q (w 0xfb459241e58a32 0x8cc05081bb0446 0x232c28c88d100be 0x1f226b8c1e5188e) (w 0x38fe3218d818eba 0xe84187824304d6 0x18543f581630746 0x2a1423985a50506))) (q (q (w 0x35c446182230d5e 0x82c6d680c510fe 0x23440f28c471196 0xab402f81bb0a32) (w 0xcbc1cf4d7183ca 0x141c22b86f1151e 0x16dc2c98591048a 0x10841e7848d0b76)) (q (w 0xa0c44c8163083e 0xfb42d282330142 0x2a1415687eb0446 0x36b435780c510fe) (w 0x232c02f81bb0416 0x14644688d71188e 0x2c9446145b783ca 0x232c11183ed0b6e)))))) (q (q (q (q (q (w 0x2840dd81e5188e 0x1464468823300be 0xac462d81e683cb 0x16ac11183ed164a) (w 0x2344062843b0462 0x146402f80a10376 0xac625381e50466 0x24c426980d710a9)) (q (w 0x1842ef81e70cfa 0x33e421083cf07da 0x129c15888cb0c1a 0x8cc02f80a10376) (w 0x22b428c88d10d5e 0x8142e442b183ca 0x253c1cd443b8416 0x10243ba833b021a))) (q (q (w 0x1a14346806103d6 0x198442a8b25112a 0x17dc41e88cb1262 0x110415885f50bf6) (w 0x8cc02f80a10506 0x31443f851911a2 0xac607f8306821b 0x1dea086c10d1185)) (q (w 0x1b445ed85df07e2 0xbc06884530cee 0x28dc6df86e70dd6 0x6ec44c86150676) (w 0x146446886af00be 0x14bc062887f0b56 0xfc608681e5115a 0x1a9c41e89bf0b8d)))) (q (q (q (w 0xa0c311861f1262 0x16de2d5805f0376 0x18342db83f110a9 0xf3c19d8dbe87e3) (w 0x20f4498843b10aa 0x16ac30683f10bf6 0x1464468805f0c3e 0x21fc08681e5115a)) (q (w 0x39f473c43f1818a 0x31443f810d0506 0x8cc0508b2a8877 0x232c11183ed03ca) (w 0x6ec28c88d107e2 0x10ec42a82e10416 0xa0c548805f040a 0x816062887f021a))) (q (q (w 0x2dbc32186f10b1d 0x9ac187875d0f92 0x63c29c83a30742 0x1854102883d03fa) (w 0x79445682831132 0x88c3578a8508e6 0x31443f810d0bee 0x146446883f11196)) (q (w 0x1b9202fc05f0376 0x1b46a040c58d9e 0x5c466a8ca50eea 0x7962a9858a821b) (w 0x22e2102c1890b99 0x2a3c379420b92da 0xfc636785850a46 0xbda21dc2b705a9))))) (q (q (q (q (w 0x18ec37945198576 0x1c743dc45398aaa 0x63c14582028b0b 0x6541e985ba8b6f) (w 0x71c1f982228cc3 0x253e253866a9263 0x2d223b0c7170ec1 0x70c38c49bf8d8e)) (q (w 0xdfc7214a918eae 0x7144684b498e1a 0x1b4428386e2988f 0x350669588d098b7) (w 0x28ca166c2cd11ad 0x28ce2a988d70d8a 0x35c644c861518a1 0x234423884771415))) (q (q (w 0x282e2a58e691ae2 0x1d6a1a8c3510761 0x4826b8c35d06ae 0x3fc0b48d1d1c7a) (w 0x396e6be87ea9c87 0x80407880290e31 0x99c17a8c6303fa 0x1d943e186411c56)) (q (w 0x399644c86150f22 0x27a735c4b118e1 0x39c08f80510106 0x8cc4eb84410466) (w 0x94703405182d2 0x1dd415e81bd0386 0x3dc07e82f905ea 0x39ac456805101da)))) (q (q (q (w 0x1bb444c8d331cca 0x1b3c37a84770a96 0xd6c3568d650aae 0x14643f8e4310d6) (w 0x356c08e8071013d 0x55473384410466 0x8dc1c7844513ae 0x6941094e078466)) (q (w 0xbd43ba81bb00f6 0x381c07680f701fa 0x17c0b48051107a 0x35942a5835b0dda) (w 0x14643f8e4310d6 0x234408f807718b1 0x32845c78e3d013e 0x381c27e883d07da))) (q (q (w 0x2084080816913ae 0x152c37684410466 0x21fc721886b1aca 0x253a028c0511172) (w 0x17c30f86210e1e 0x62c59f405180a2 0x185410182010322 0x37c73644419132)) (q (w 0x275e364830c929f 0x80422081bb11a2 0x11061cd835306ae 0x11041488d590fd5) (w 0xb244a7811f00ca 0x3fc19d87750166 0x20f4028885502d2 0xb740c588848883))))))) (q (q (q (q (q (q (w 0x4f4442c8990c2a 0x10c1d1839b06ba 0x381e01b84de9943 0x10c6508b851109) (w 0x2abc09084410196 0x5a447986cf107a 0x2154356833b01fe 0x1106461887f00a2)) (q (w 0x1c4442c94f0ee9 0x11040928aaf0242 0x21fc19d80ff02d2 0x1106461805110aa) (w 0xd6c54a813d0739 0xcec479844110d6 0x230c028885510fe 0x48408888848883))) (q (q (w 0xca407f8303155e 0x5d402f83770762 0xe92442c05110aa 0x1c7c2e7879f06be) (w 0x12c4068868314d6 0xad435688990c2a 0x22b24a7c193005a 0x64c465894f1ace)) (q (w 0x253e065851f0d9e 0x49c07b807b0ee9 0x253c41e8d3f195e 0x1b9416a80cb048a) (w 0x1b3c0ba86e7152a 0x21ac0288855056a 0x14442a8347110a 0x1664209811e929f)))) (q (q (q (w 0x1b9c54a851f0196 0x1722209c4fd02ea 0x104a650c415081e 0x22e42b58101068e) (w 0x1b3c442886b129e 0x230c02888550882 0x1c242568a7e80a3 0x8040f382910fd6)) (q (w 0x187c119806500aa 0x104e41e81bb00be 0x234453a84150bd5 0x20c3f582911c96) (w 0x8dc41086210462 0x234220ac0650c46 0x1fac36082911c96 0x1942098083082a))) (q (q (w 0x243c41e886b10fe 0x311a209c9cb1a5a 0xd4c18082f50be6 0x188c31086250e0e) (w 0x282a180c0ed107a 0x19ec5fd8e6b0a4e 0xbd417d835506b2 0x23440e283f318c6)) (q (w 0x152c1f683010d82 0x185425888db14c2 0x1ac402888d71132 0x1baa180c0ed107a) (w 0x181c2f544158682 0x221631186210883 0x23440e28ac305e9 0x3b43108625110a))))) (q (q (q (q (w 0xbec1a08a34910b 0x1384468851f038a 0x367444286930d82 0x3b418088ad0d52) (w 0x34b4119883d0826 0x272c43586b110fe 0x294c461805111ae 0xc064618d2d02d2)) (q (w 0x2542094c1290dcd 0x230c02f83010e1a 0x38ba180c05111ae 0x310472d44138676) (w 0xcec384866b095a 0x17c30f862110fe 0x215402888d71186 0x235c4618b490602))) (q (q (w 0x1c243ee430180a2 0x14446b83011172 0x18846f140519186 0x17d4461805f0c3e) (w 0x58c3f5405180a2 0x14424684ab0b22 0x1442c187108603 0x5842c847dd8722)) (q (w 0x1f743358885891a 0x154c02f861f0c42 0xa9a3eec05111ae 0x14402f8abf1996) (w 0x154c3ee887f02ce 0x19a23eec05111ae 0x58402848c38602 0x282e33b85dc929f)))) (q (q (q (w 0x187c31086131185 0x1b2447e48c380be 0x554181805903ce 0x8cc1bb80ff02ae) (w 0xa0247ec167088a 0x62c46580051ae6 0x2a5416a802d0326 0xad435888990c2a)) (q (w 0x140e28c628503 0x64c0c58a7591a2 0x2a5416a8281005a 0xad435888990c2a) (w 0x29fe09e8a948503 0xae4475802f1275 0x64c5ca82d505ba 0x183446888cb1262))) (q (q (w 0x188418086690c0e 0xbb402f88990c3e 0x20f419d80511466 0x21fc3ee89cb10aa) (w 0x144519887f1186 0x272c0b383509587 0x8dc1188ac306f2 0x164a118c7dd00be)) (q (w 0xc045cf435182c2 0x2b0e02f861f0c42 0x38125a4cde700a1 0x7f43758029048a) (w 0x18541cb85871c96 0xd641aa80511132 0x152c73488d1038a 0x164c22786ea973f)))))) (q (q (q (q (q (w 0x2e7c70a878d0a66 0x23440e289df18c6 0x152c2a8854d1cd2 0x1ac444c86151692) (w 0x2d26028823110d6 0x2d245cfcd1b00a1 0x18845de4b49907a 0x2d225dec05f0c3e)) (q (w 0x18240f54b498682 0x6945fdc21d0426 0x356c07b80fd0eea 0x310602f82330102) (w 0x252a536c53314d9 0xe74130828f06aa 0x21ac44c86150746 0xd641d04c478462))) (q (q (w 0xcbc19f875d0512 0x15345368433188e 0x31043f588c30aa2 0x21fc5a48d2d129e) (w 0x21ac02888990c2a 0x25425a4c8550462 0x2d24620c05f0e16 0xd641404b498fba)) (q (w 0x8c4435839b06aa 0x3c438c42819692 0x2b7e6318adf188f 0x2b7c4e983550ead) (w 0x6440c5828503de 0x226430a82d50502 0x8c443582b50d62 0x20f443f83391692)))) (q (q (q (w 0xca403742819692 0x59c3858b6d0cce 0xad402f861f0c42 0x8c44358b49107a) (w 0x39a453a406f8fba 0x226430a835506b2 0x7bc4e94a758d62 0x64c0c58a750736)) (q (w 0xad435882d50322 0x21fc140854b0676 0x8c4435883d00de 0xa06461806f9692) (w 0x1f741408c4110fd 0x230e0e589de8503 0x14cc3a18e1d0335 0x226430a894b0eae))) (q (q (w 0x161c1d14a7580a2 0xd6453a823d1bae 0x29d602882b506aa 0x3c407787610525) (w 0xbe412f823d02c6 0x29d41cd839d13a6 0x226416b82d5005a 0x8c443582b50d62)) (q (w 0x154403781ed1692 0x14443f82810a9a 0x1be5a4887f0672 0x8c6132826b0bb9) (w 0x1bc1bf870b0e05 0x18843ee82810a96 0xbac1a98b9e80df 0x1bc45c86cb020e))))) (q (q (q (q (w 0xa4e1598bee8503 0x48a3b0c2d503fa 0x1dd406587dd80f6 0xacc16481d705ae) (w 0x48a53ac3070606 0x1c443334adf81ca 0x160c02f861f0c42 0x64c465860d00a2)) (q (w 0x21fc41e828110aa 0x16442268b9a9693 0xe5c1488c011792 0x2d2416a87610cf6) (w 0x185446b86ad1772 0x1bc45c86cb020e 0xa0442a805106a6 0x18945ad883d10fe))) (q (q (w 0x1bc45c86cb0c42 0x1b2c0838a7506a6 0xa0442a806f1172 0x21fc5cf887f06a6) (w 0x22e46bf8b9e8503 0x21fc140886b00de 0x274c0f782d48503 0x1cda0f7c2b50736)) (q (w 0xb41cbcdf3001e 0x274c16a804b016a 0x185615a8a9519d6 0x17342e3840d0a01) (w 0xb540c481931196 0x1bc45c86230c3e 0xc1c42a82b30d1a 0x41c3658e2317c2)))) (q (q (q (w 0x1cde41e806f1172 0x22b23b0c15f00a1 0x163c28f87290a5e 0x1d8602887610e53) (w 0x5c41d88ccb0599 0x188431287610fd6 0x1bc45c805100be 0x26a40af87ea859b)) (q (w 0x2d26065815b00a2 0x1c2c46b835f07e1 0x19a4300866b11a2 0x17c44c861f0c42) (w 0x113424686b300a2 0x1445a4858f0b22 0xb540c9818b1196 0x215415a8a950202))) (q (q (w 0xd4c39b886b059a 0x20f403788b90502 0x1d8408687ea859b 0xfc6140806f1172) (w 0xd4c08386cb14e9 0x2154166806f1172 0x32c6a7444d87e2 0x6ec03d82128b23)) (q (w 0x41407d82fb0eea 0x1644359805f01da 0xad454a82d50312 0x1bc45c844d10d6) (w 0xb361f88855059a 0x18442808e591195 0x1d860af8a26889b 0x1fac69f80e7115a)))))))) (q (q (q (q (q (q (q (w 0x1bc45c8051021a 0x29d65a188d0821b 0x1acc4e983a50376 0x1bc45c86230c42) (w 0xde455f88d6874b 0xa041d2886b0e6e 0xfc442a883d059a 0x19d47228306874b)) (q (w 0x113410e47378566 0x7644af88d100f6 0xc0c71181bb03ae 0x6241bb86cb00be) (w 0x1b2c39b859105b6 0x21ac3598614889b 0x1bc45c8899089a 0xe941f88855059a))) (q (q (w 0x33ac43542818502 0x22e414080ed020e 0xfc442a82cd00de 0x22b44a78a268503) (w 0x29d2166c05101ce 0x188c31081bb038a 0x58c4d487ea874b 0x144394805102b6)) (q (w 0x1bc45c8855059a 0xb3603788b90202 0x21fc16683390501 0x1bc45c8101021a) (w 0x4341a38854821b 0x214480410d8502 0x315c54b84fe8503 0x4342a58821177a)))) (q (q (q (w 0x1fac03788b90d96 0xd4c4a783a10522 0x1bc45c86cb05d6 0x177c46842cd907a) (w 0xbdc1f683fd0cfe 0x1bc45c83a509fa 0xe96359810d0a96 0x21ac6bf8d2100a1)) (q (w 0x1bc45c8855059a 0x58c6b142cd90fe 0x339c34089ea87e3 0x14443f82cd089b) (w 0x82e037820a859b 0x22e431086251705 0x1646086854b00de 0x235c57a81670761))) (q (q (w 0xe922c8c05f0b22 0x82c435859106a6 0x23f2105c2cd107a 0xad452443a58a96) (w 0x21541d2886b0b23 0x82e08682cd0416 0x33944358b8f10fd 0xfb403788b90a96)) (q (w 0xb3608688d711a2 0x1a14271840f023d 0x13fc36382cd02ce 0x12f4477883d09fa) (w 0x22e42a5820b115a 0x54a1d2c10d00de 0x37c71a813300b6 0x1b1c1668167074a))))) (q (q (q (q (w 0x12f427e84ff11de 0x8dc41e820b115a 0x152c03788b9088a 0xffc20d420b821a) (w 0x38f426b8071079e 0x353c03788b90196 0x5841058593091a 0xb36028853110fe)) (q (w 0x21fc166844d10a9 0x342c10542cd80a2 0x353a166c2cd02ce 0x24041c743a59c6a) (w 0x23bc1d280711cae 0x22b425e8ce509fa 0x8dc119820b059a 0x152c03788b9088a))) (q (q (w 0x1bc45c8101021a 0x28cc734886a80df 0xa441d083010a96 0x34ac3f588b902c6) (w 0x17ec4688669177a 0x188c30f8621107a 0x14403785f500be 0x17d43608e48821b)) (q (w 0x1234334420b80de 0x18840b085310b26 0x1bc2fa805f0c3e 0x36438c423780a2) (w 0x235c29781e4859b 0x19a4333848d0e16 0x17d402f861f0c42 0x22e4180c05100de)))) (q (q (q (w 0x35021c7c23710fe 0x17d431186210bf6 0xa0441e43a580de 0x8dc43f838f074a) (w 0x434180887e846f 0x87402e8e52821b 0x1bc2fa805f0436 0x232a140c10d046e)) (q (w 0x390446881a90bee 0xc0603785f5166e 0x215418082fd10d5 0x86c10e81bb0502) (w 0x3b403785f500be 0x21408686b1046e 0x34ac0f5410d821a 0x3ec41e87751c3e))) (q (q (w 0x22e41d28107020a 0x8cc3108237021a 0x1bc2fa805f0c46 0x23442fe82fe821b) (w 0x17d408688ad1b5a 0x38d426f423380de 0x36ac105851f0816 0x154c0b188d70b26)) (q (w 0x2ef4561848d0fd6 0x188c30f86210cd2 0x22b46d688d100be 0x14403785f5021a) (w 0x59c52940519172 0x17c4c98e350417 0x1bc2fa8dad11a2 0x8cc41e805110fe)))))) (q (q (q (q (q (w 0x2344695810d115a 0x17d408688ad1b5a 0x146310862300de 0xfdc024804f0401) (w 0x1be018820280bf 0x4361d0813b0735 0x3052119c47109ed 0x1dfc21983d70a0e)) (q (w 0x13c42398920846f 0x376c27842818ab2 0x15647158bea85ff 0xc063ab86b11ae2) (w 0x164a1c7c52717f9 0x18ac37243a593b2 0x318c30c8e128817 0x7fa222c1c51602))) (q (q (w 0x1ac436a4615809e 0x188636986e48c3f 0x164a311c3bf17b5 0x70c6fe46258896) (w 0x34a41ad8d3305ea 0x12c435884f708e2 0x392c65681fe8dab 0x1c7c6fe8747038a)) (q (w 0x7fc65682008e53 0x1dd60158bda8e6f 0x234a3bfc91b10ad 0x1fae18486c90d8a) (w 0x20860c9833905b9 0x10ca41ec71f0eb1 0x155c2ac86cf1cd6 0xcdc0cb82dc90ab)))) (q (q (q (w 0x10cc3b98362832f 0xcfc205486b84d6 0x21fe0c781fc8817 0x181c44cc4a70831) (w 0x22e63038418915b 0x218a465c2bb0eb5 0x1e243cf48d19396 0x23be0ce81fc91af)) (q (w 0xf5a47ec32f0c41 0x1d5a4a7c7470efa 0xc079487f90fe 0x145c5b7877b0e72) (w 0x1ba001c52108a2 0xde4183406f8056 0x264e0f085ee92bf 0xdbc1ba81830471))) (q (q (w 0x276602883070612 0x24ea519c02717a9 0x29d605a851701aa 0x12c454bc4f1009a) (w 0x2b0e3588a6511b6 0x236c25886b1152d 0x9c0168202952f 0x2d0e160898c966f)) (q (w 0x2d2630e861b0d05 0x1d5a5adc6071b65 0x2afc5c0834904d6 0x1d5a5cdca891242) (w 0x185c4f34b9f850e 0xbc02687191736 0x236c05a84cf09e2 0x299428b84b10d62))))) (q (q (q (q (w 0xcdc16e4b9b8a76 0x3645674bbd8316 0x145c49d4acf8a2e 0x129c30684189277) (w 0x2a605487249793 0x173a5eac35f1981 0x173e0c982b50316 0x1bda5f5c0cb0241)) (q (w 0x36aa5f7c6d7061e 0x2ff630086450b52 0x1e7a4afc6c512bd 0xcec5b94c418f1a) (w 0x1b141864cc190fa 0xde43fe896a9a43 0xa345cf47fd80a2 0x97c39281fe973f))) (q (q (w 0x145c38c8757173e 0x10ee199843a9a53 0x1ba255bcab70fad 0x21ea696c6d3066a) (w 0x8026a0c877115a 0xa2c5ae40a98152 0x24ee05a893a96bb 0x2a26b9c4f1009a)) (q (w 0x6f43ab40a98a2e 0x11445ed4d7f83fa 0x248a6cec4d109a6 0x36726d6c0d90322) (w 0x36766d684b116ca 0x317426784530dd5 0x3672294c7190a52 0x3c4077851701ae)))) (q (q (q (w 0x37f43218b009b3b 0x1a0a6d9c7210f92 0x1ba218bc2f7062e 0x7f436885b5026e) (w 0x13c46fe81c5088a 0x34b43ab41378d62 0x8040c785b5037a 0x1944c444458406)) (q (w 0x10bc1f78d41088a 0x13c41f680ed026e 0x3bc38c80cb0d62 0x207428b88db01e2) (w 0x12c429d84cf079e 0x37f45d28db2826f 0xbdc18a8142885f 0x2945cf82bb17e6))) (q (q (w 0x37f439481c50e4a 0x13345ed842508aa 0x23ba052c5170e32 0x17c29481c50692) (w 0x2de45ed80a5084a 0x3674532853b099e 0x1e2c25886b109e2 0x3bc38f87470e42)) (q (w 0x2b0c46d80f10a2e 0xd641aa887e814b 0x1c6409b810d05e6 0x145c078853b16f2) (w 0x1b8a09bc8db01de 0x111617b83158cf6 0x34a40de82610b6a 0x2e5c5cf8c01052a))))))) (q (q (q (q (q (q (w 0x133c5bc8b81026e 0x1c6438f80a50a76 0x299407880ef0a2e 0x2b0c46d84b10d62) (w 0x2904052ca6501aa 0x115629880a4826f 0x14a6026802f1275 0x1ca42c6815f0e49)) (q (w 0x145c5ed84250896 0x13c4017804d0a52 0x1ac446d80b5099e 0x4dc53280a50962) (w 0x376c2c5413788aa 0x1c942178e4a8a53 0x162c0af846b1bb6 0x1c843c58a970b1e))) (q (q (w 0x145c22a84cf07a6 0x2d409b80a51736 0x1ac4278804d14ca 0x79a052c8db0962) (w 0x19343228d2100b2 0x1b1438087030d36 0x4de07f838b02ae 0x7fa217c0490c29)) (q (w 0x10bc27b804b008a 0x11560ba8cde885f 0xc1212ac03904a9 0x8022c6c1850306) (w 0x19146a6461580ca 0x16a43228df68c9b 0xde438047298d82 0x1e4c3dd487f8d8a)))) (q (q (q (w 0x17823c9c6830c5e 0x253c39b47bb838a 0x11c427b80450096 0x43bd88ef8002) (w 0x262602c8cbc8003 0xbc54bc5170ef5 0x256c0c4842e9587 0x2d2446480b7107a)) (q (w 0x89e0658517044e 0x3fc5cdc1690241 0x32f64e58880973f 0x2d3a690c6010b89) (w 0xac0ff4b4f81de 0x350663187210062 0x213c42b872910a1 0x235439488ce9b3b))) (q (q (w 0x29f41da4db39192 0x1cda53ec05102ea 0x378e0e18ddb8092 0x3c40e18ddb09ed) (w 0xfda6edc7410e2e 0x378c6a08781038a 0x8dc1eb87490eee 0x1b5211bc4290862)) (q (w 0x1b56358835b169e 0x38ac180861d0de9 0x1c7c08682850516 0x1f0c36a80f10e32) (w 0x145c258802f1bb6 0x1ac41ad8b4f0ab2 0x8dc2ae43019a66 0x1e062d48d208dab))))) (q (q (q (q (w 0x8e21b9c05106e5 0x1444cb423980a2 0xdc60288370932f 0x276a3e9c0510fa5) (w 0x14450e49db80a2 0x27d602889f4943b 0x2442550c0511541 0x144570491180a2)) (q (w 0x2596028896495c3 0x2aca4b5c05112d5 0x1445854ab380a2 0x2bfe0288afe9617) (w 0xe0a590c0511641 0x14400b438380a2 0x76028801c802f 0x2582010c0510041))) (q (q (w 0x144583496180a2 0x1bee02886fa960f 0x26a634c05118d1 0x14455a409b80a2) (w 0x5de0288176956b 0x2fc264cc0511931 0x1444bd4bf180a2 0x5ae028816a92f7)) (q (w 0x370a14bc051052d 0x1447004d2180a2 0x1f4602887d09b87 0x284a3d4c0510f51) (w 0x1444f14a1380a2 0x278e3c483f680a3 0x1a0a18bc2bb062d 0x9ac17b4bb19762)))) (q (q (q (w 0x1eec2ef86430cfe 0x18942194de3838a 0xbc28b872102c2 0x2dc5d88b4e8c4b) (w 0xbc6a08721037a 0x4ec2c947738ee6 0x2b0c22584530dd6 0x2942a6855116f2)) (q (w 0x9140ce4bb1899a 0x12c45d889329a83 0x1a0c18887549763 0x350439f87450b4e) (w 0x2b0c2858c5b071e 0x2401784cd16f2 0x29453388ef085e 0x1a0a004c6b10962))) (q (q (w 0xf5c05b87770b4e 0x12c4561850b18ba 0xbc28b80a50d62 0x89c43443118012) (w 0x24ec119422790a6 0x89c05280090622 0x12c43588a67005e 0x8ce02287368013)) (q (w 0x32b402f84f70096 0xfdc27b4311885e 0x1d043c383111276 0x279c2ae87a30f4a) (w 0x24212842908a6 0x299c05286b10962 0x2062004c02f099a 0x60c40a88250e52)))))) (q (q (q (q (q (w 0x338c5d880088b4f 0x8dc27b40098962 0x1ac425880f10002 0x2f6c28b8a67014a) (w 0x23bc5ed42378a2e 0x1ac425880cf046e 0x24052851714ce 0x8de2668b79005e)) (q (w 0xf143c383110ee5 0x1e8c3d287ab0e82 0x114c4f3802f0aba 0x12c411b84250852) (w 0x145c53380a50d62 0x2626680091762 0x29f41dc82731439 0x274211bc70d02ea))) (q (q (w 0x232437482b30d4e 0x185c30e88531692 0x12c40048ce28623 0xf163698b7a8013) (w 0x1cde0c4828303f9 0x21623a2c2e10762 0xca41c74755997a 0x1d160b3836b0e8a)) (q (w 0x31443a281c717b5 0x33c0658517014a 0x12c429d84cf01aa 0x71c11984f68e8b) (w 0x8ce3a0871707e6 0x2942ae84290e89 0x33c06a82330f46 0x12c43588a670a2e)))) (q (q (q (w 0x23bc49d84f68467 0x1d523a0c42508e2 0x1d045d880090466 0x299c06a853b099e) (w 0x8ce25886b1014a 0x25bc42b870d026d 0x8cc42688411086 0x7b4052854b14ce)) (q (w 0x39ac56142339762 0x8cc2ab85590d9e 0x294258853b099e 0x1d063878ae08467) (w 0x1d163dd84771bc5 0x2ec43a284710da9 0x21546ed87c30f46 0x14ec26780a50e42))) (q (q (w 0x277c53385171466 0x8cc00481c518c6 0xc42004c4b10d62 0x1ac425880090a76) (w 0x2653280cb14ce 0x8ce42688d11189 0x55a188c0170fbd 0xddc18183071312)) (q (w 0x2f6a36ac2c101fe 0xe3c37584530002 0x14ec1a08227099e 0x1ac425880cf01aa) (w 0x2428b8a67014a 0x43417981fc8003 0x13dc39f8c011a82 0x29ac23887130e3e))))) (q (q (q (q (w 0x1bac3d1867b0aba 0xd046ed838f0dce 0x33c06a853b1702 0x299c05286b10962) (w 0x45d880090a2e 0xbce29d8b78844f 0xc046714227844e 0x29425882270002)) (q (w 0x1d6a000c00914ce 0x4532400986b2 0x89e143875e8003 0x17c100804509ed) (w 0x6fc09d8593044e 0x63c2da894b0dd6 0x1e1438c8931085e 0x145c2a8854d1c52))) (q (q (w 0x1a0a02fc6b11702 0x16d42d6842f107a 0x4820dfc50b18b6 0x1bac19482e112de) (w 0x24ec21781890b6a 0x314423884f701da 0x145c533805f037e 0x35406780cb014a)) (q (w 0x12c42678001103a 0x2d4202fc6b11702 0x1b3c42a89e7057e 0x12c42678b8100be) (w 0x145c53380a50d62 0x1a0a02fc0cf0002 0x17c47641bf816e 0x89e36f8b5080bf)))) (q (q (q (w 0x17e179853b00bd 0x4340fe82650ead 0x18ac2178d290e32 0x1bac06780d50b6a) (w 0xd045c08a65099e 0x145c35884b10a76 0x17e179805f0002 0x35fa15fc67b0dc9)) (q (w 0x18ac1e283019a52 0x157628b87190b5a 0xc0628b87190601 0xc0433b83490dd1) (w 0x10bc2ae8d2d0b72 0x316c3c843018d62 0x1c64052881d0b6a 0x33c06a83010a2e))) (q (q (w 0x12c429d84cf14e2 0x1baa2aec05f0002 0x98422246e98a76 0x1ba409d81410152) (w 0x6f42ae846d08f2 0x29428b87190eae 0x1ac42d883c5031e 0x33c06a83010b6a)) (q (w 0x14ec25884cf14e2 0x29aa052c00100be 0xc042da80a5062a 0x29c426780cf01aa) (w 0x402f84b10a76 0x3743da400185e6 0x5c01087ca80bf 0x2a604188fe814b))))))))) (q (q (q (q (q (q (q (q (w 0x5c010801d0f99 0x11e650e83b48603 0x35406783f30e31 0x2074268879109ee) (w 0x5da2aec6b10962 0x43f885b182ce 0x209a3b9cd4b0e8b 0x1e96000878581ae)) (q (w 0x1e923d5c2b514d5 0x1dce47687731a96 0x1c641f680f109ed 0x164c24680cf083a) (w 0x21428b84b102b6 0x1e9635880011056 0x96425084ab0121 0x694020841d05c2))) (q (q (w 0x3f427b87b507da 0x1e940bc80ed01ee 0x21406584b10eaa 0x441586130d62) (w 0x20f606b88428f4b 0xf4c1e88e290f4a 0x12c44998a3f079e 0x294c41547a58a2e)) (q (w 0x21dc06581690002 0x1dce3b987a511da 0x294a3d2c7ab1b79 0x23b4000883f0196) (w 0x1dce3b9888102ce 0x2156042861319f1 0x2c9409183ed14a9 0x1a9c65948d1810a)))) (q (q (q (w 0x2872477c1a70c1e 0x74188498983a2 0x18cc2e349d18042 0x295630781a313bf) (w 0x20fc26887450f09 0x20523a2c0010962 0x1e160c28181111e 0x215a447cd4b0e89)) (q (w 0xca44024b5181ae 0x69c3538d1715a2 0x133c1e78b51100b 0x12c4065888f119a) (w 0x1d1647687450ee6 0x1c02028c38b00a1 0x3fc1c5891b0d36 0x201441e488f8d8a))) (q (q (w 0x1ff458d483d879e 0x20f426747fd8d8a 0x20ac43c80cb0962 0x23b43b987450002) (w 0x5c01087ae8e8b 0x20f614b83b88ee7 0x24f25a8c38d0471 0x2534383493d8d0a)) (q (w 0x1e924a6c69b0586 0x3c45c847a58962 0xd645a783a10e32 0x33743ad4b7b8d62) (w 0x2dee5bd8bb1973a 0x189c6344c5b9052 0x202c1a088670dd6 0x10741f684f71276))))) (q (q (q (q (w 0x219404286131316 0xbc1e786b10962 0x2d407886249277 0x184c20e83ed09ee) (w 0x316c477893b010a 0xf3c06586b10962 0x38a43c689cb005e 0x4246844b0b12)) (q (w 0x23b42a685510a96 0xd4425884cf170e 0x16d40cd48ef8e8a 0x38a416a8dd70e86) (w 0x1bac37384530cf6 0xe723a1c8270676 0x24ee5d883a304c2 0x2dec420898b8676))) (q (q (w 0x12c4267802f170e 0x32044284bb191da 0x245c1a081bb03b2 0x245e36280ff0716) (w 0x38a43c68bb1089a 0x15442a5844b0b12 0x23b401787430a9a 0x425884cf170e)) (q (w 0xd463a288ef06a2 0xb522c4c16116f5 0x1e342c448ef8cf6 0xbc2a685511c52) (w 0xf4440288cc8b13 0xf3c5c380cb0b12 0x162641f84b1099e 0x215c3d28bd91a69)))) (q (q (q (w 0x41a8886d0b12 0x2e1c25884cf11da 0x16263a285510a9a 0x33c2ae880b0c49) (w 0x3fc4668b5311a6 0xb041a8883f138a 0x133c47680cb0002 0x15442a68b870962)) (q (w 0x1fb2312c5890e8a 0x3fc4c58d5b02c6 0x1624065835110ae 0x23b401786250e86) (w 0x1d1425884cf170e 0x114c69a45898002 0xd442c488570f1a 0x15342678b870c4a))) (q (q (w 0xd463a284b10aa2 0x218a2c4c64513e9 0x32c000882911a2 0x189625886b111da) (w 0x1d0e0008b9b1069 0x1d0c402c15b02f1 0x3c41a0871f1276 0x11c427b80ed016a)) (q (w 0x1ac4267802f0196 0x1e523a1c8ed0962 0xd041c7480b8eba 0x1d14312874318a2) (w 0x294a312c00706a2 0x114c20a474382d2 0x1d1431284b1099e 0x383c11e839a882b)))))) (q (q (q (q (q (w 0x272c41f462585aa 0x22fa49dc4150002 0x2e1c04283830aba 0x12c435888d08707) (w 0xd4423884ef0706 0x105447680cb1276 0x88c46888be8707 0x3b45a9898d0376)) (q (w 0xb041a8838309ee 0x32c20a84b11276 0x23121c1c6b111da 0xd44258838311a2) (w 0x24ec35888ed0196 0xe0c4e588cc8707 0x23b4065893b138a 0x142c4e34383882a))) (q (q (w 0x1b9a1c1c7450706 0x15762da850b91de 0x209c477cd350676 0x12c4468884c9277) (w 0x234649d88ef0d62 0x176c2e486031071 0xb5423884770312 0xe3c33d867718a2)) (q (w 0xcec31384530dce 0x2e1c41388371a6a 0x133c1c188d1079e 0x23b406586b10962) (w 0x23be000874506a2 0xe0c2a5891710ad 0x105620a88ef0e8a 0x375c16a894f0335)))) (q (q (q (w 0xcec22986e70cf6 0xe0c46884151a6a 0x23b406584cf005e 0xd443a280010962) (w 0xe0e0428b2486a3 0x231420ac08511fd 0x6140c082e68e8b 0x5cc2568d5e91a3)) (q (w 0x9fe1c6827e91df 0x336a1c6c6390e05 0x27a442b49178c26 0xd4629d83509277) (w 0x252a4a7c10312b1 0x1cfc0cd4959974a 0x1a9c0d38a0e8337 0xe1c1c082389317))) (q (q (w 0x32c402858e8703 0x57c3ea438791da 0x20ac2c781671352 0x14c425884d10196) (w 0xd4400088db01da 0x236c0768386900b 0x271631c8902870f 0x15fe2bb857f16c5)) (q (w 0x14c44028351070d 0x58c25587d6900b 0x13456749c7883a 0xd442a4880493d3) (w 0xdfc13f8478900b 0x5d438680ed0ae2 0x20d4415882711b6 0x5e213fc0010fe2))))) (q (q (q (q (w 0x11e60b388ed0196 0x3b423c841510ed 0x201413f853b11b6 0x1b44286427f86a2) (w 0x12c453a84d088f3 0x43412f82f68a1b 0x18ac3ab850d06b2 0x1b9c229867b17b6)) (q (w 0x3541a087190dd6 0x13442678b9d016a 0x1ac4278804d0a2e 0x2512086c8db0962) (w 0x14ec086450d8506 0x129c309866c821b 0xd44086827e900b 0xb245a9410d94ce))) (q (q (w 0x251673b88da84ff 0x2923b9c01d0ee5 0xdbc11c40a5803a 0xe1e297838694eb) (w 0x441f8351118a 0x5d44a24acf821a 0x441f8351159e 0x1d12567c10d1102)) (q (w 0x3b4000883f0a92 0x4341a88acf11b6 0x2d4c34f889c821b 0x1d843ea43518c16) (w 0x236c07681671352 0x1d1606580010aa6 0x4846498caf1955 0x1d1441a81750ec3)))) (q (q (q (w 0x299400088270196 0x2b3e13281ce8e8b 0x43400087451055 0x1a0c2eb879e8e8b) (w 0x2fbc3108313044e 0x3952113c6cf0de6 0x21aa189c6830bae 0x13c43798473077e)) (q (w 0xc4a310c4b10d62 0x1e34113862105e2 0x1bcc1df804d08e6 0x14dc29384d309e2) (w 0x1b3c55f88ed11b6 0x89e08686b10962 0x82e53280cb0415 0x208c30882970439))) (q (q (w 0x82c3a24313834e 0x154c3a188768417 0x3f468543bf821a 0xefc06e80e30f6a) (w 0x1d14105887702d2 0x1d12105c10d0aa6 0x4342a9896f14a6 0xa841b8420b8416)) (q (w 0x82a1dfcb8d0776 0xdd453a420b9ca2 0xb8410683b08c43 0xd4c076811d15ea) (w 0x59c0868abf11b6 0x89a106c7450416 0x82c10682278196 0x5a41c38876841b))))))) (q (q (q (q (q (q (w 0x2514106820b0e8a 0x25ba106c20b0e8a 0x32d40bc4387870e 0x8343a2820b070e) (w 0x1d82105c20b044e 0x154c41a820d82d2 0x3472113c001021a 0x3f467f438782d2)) (q (w 0x37407187af0e87 0x154c41a8169044e 0x1d3a113c001021a 0x13c3a2c1cf13c6) (w 0x37ec17a85d904ce 0xd6c2ac84b109ee 0x13e3588001021a 0x1d3e0868cfb0415))) (q (q (w 0x11cc2ec82670e89 0x41ad86f91cc6 0x1ac425884f1009a 0x1eba2ecc10d11b6) (w 0x83406e80e3070e 0x1d3c41a85d91052 0x8361058001044e 0x16b434180b70eb1)) (q (w 0x13343bd8b9d13ce 0x12c43c686cf005e 0x338c3678e6b0d62 0x145c2ac85570962) (w 0x2de532810d0416 0x89e0ed86050431 0x353a1c3c4150f9d 0x353c106441581da)))) (q (q (q (w 0x2dc105804f01da 0x22fc2d18d968e8b 0x184411385cb0432 0x23fc45e86a7034e) (w 0xf4c1e7838700e2 0x134c22884330e42 0x32c06e80e311da 0x3b427780f10e8a)) (q (w 0x2dc1ad804f169e 0x154c2ab85590a2e 0x1ac4086820b0962 0x90c1cf4227841a) (w 0x1be431e8a8f1c16 0x73454243878b4a 0x1a0c1c3835d0dde 0x3cc00180bb0b4a))) (q (q (w 0x236a001c52108a2 0x39441068227082a 0x7364ab882681e7 0x3b40008d4f104d) (w 0x236c269820d8196 0x89e07980b70962 0xa106c20d11b5 0x1345dc8613138e)) (q (w 0x2dbc39c8751010a 0xfbc1e78383109a 0x3b41f6835110a2 0x834476884511b6) (w 0x210435884b109e2 0x2dc1138001104e 0xe086820b01e6 0x5e406584a716d5))))) (q (q (q (q (w 0x13c42680ed02d2 0xc2ec854b0aa6 0x12c410580f3104e 0xe6a000c10d0002) (w 0xe6a001c6f51c56 0x299c000404f970a 0x2de4b383508003 0x106a000c2f30001)) (q (w 0x17aa079c49f07ba 0x4bc645410d8c92 0x8362bb87028417 0x1f02113c0f70f95) (w 0x5743f242f380e2 0xe1e07b87de86a3 0x5bc58582530775 0x134e3158dfe873f))) (q (q (w 0x148631883db0b91 0x1022027c35d009d 0x176620f842308fe 0x172a324c6390bd9) (w 0x89a377c6850d22 0x3dc3e0422781fa 0x14a44f7474581fa 0x2a341e445299c52)) (q (w 0x1d4613781ea8e9f 0x225a3acc1bb05f5 0x149c4a547618c0a 0xca4153477b8a6e) (w 0x1e7e1328b74854f 0x162a2c2c5850c5d 0x128433742ff85fe 0x6040c1821490d7)))) (q (q (q (w 0xfcc1f78e12912f 0x72e0e58e0491db 0x238a324c3ed0c91 0x84649f82c70422) (w 0x8e24a2c09d015d 0x2214cc2a30532 0xdc441e400986aa 0x3dc07e87b48547)) (q (w 0x173e0c885ce907b 0x494090807300bd 0x17b202fcc93107a 0x2144cc49678c8e) (w 0xf8c0d885ca938f 0x27be02e85ee93c7 0x29d641a85fd1179 0x25e2546cc1f1199))) (q (q (w 0x19442f54979810a 0x213c2fe8826964b 0x2dbe298817c96d7 0x2dee31080f90fa5) (w 0x2bf252dca5b0fad 0x1fc257ec16701fe 0xfec4b34b8592f2 0x8e45098b2492cf)) (q (w 0x9438b4a138d82 0x19143238b68964b 0x2e6e2b28016970f 0x2e9a503c647140d) (w 0x58c0354ba58bf2 0x19260dd864880d7 0x33321c2c38516a1 0xe043e94b518c02)))))) (q (q (q (q (q (w 0x2ec607f8124974f 0x5fa5dcc78d1ae1 0x62c16a46518ca2 0x47c01d85ca97b3) (w 0x163a5edc07d07c6 0x9bc0504395872a 0x307e1608dde8143 0x1482113c0ff044d)) (q (w 0x181c4b345218c1a 0x31463868d7a92cf 0x248262dc6bf18c5 0x1afc5a74c5d8d5a) (w 0x318e0b984a8969f 0x3652477c08111dd 0x1a9c4f14c698d72 0x300e3648c0293c7))) (q (q (w 0x2702503c607140d 0x17ec72549c18786 0x32ae3658e709917 0x1dd2392c5170e49) (w 0x1af43dd47758782 0x14e635a85388f77 0x82a005c70b0015 0x6041cf420b8032)) (q (w 0x2dee00f8b7a873f 0x30d2468c8d113b5 0x17f40fe4c358d52 0x32ce35c8e62995b) (w 0x3952461c6bf1185 0x1c3453e4cb58782 0x253634a894c94fb 0x23b21dfc167077d)))) (q (q (q (w 0x72460243c18782 0x23b635e8d508393 0x1dd2002c6bf0009 0xd1c71747758092) (w 0x25360c2894c980b 0x72236ac1670da9 0x5a464341c98d7a 0x150e2a18640997b)) (q (w 0x333624f8495002d 0xfae09383eb0835 0x158c4b080210621 0x17dc41c43118ada) (w 0x22fa67dcb2f106e 0x234a67fc8350bf6 0x1be268bc83f0bf6 0x154c4e78cb30c92))) (q (q (w 0x34a624a8d6e8c93 0x34b6348869f060d 0x234a6a0c1310a39 0x21426a8c8cd0bee) (w 0x22fa6afc84f0bee 0xd4c37c4937926e 0x17b434f8639061a 0x13d41f680ed0bde)) (q (w 0x273e2a986c9139e 0x20622e9c5d309e1 0x2b5a6b7c8150bee 0x60c0c388250c8a) (w 0x8400b83cc95af 0xb1c5094d71803a 0x7644b5893f0d3e 0xe1e07e83869427))))) (q (q (q (q (w 0x65c16e819910e1 0x21c601d84de832f 0x35ee0c281830611 0x26da6bfc6c9174e) (w 0x8e26cac5a90c06 0x16a471b427184e2 0x17b44718a289b2f 0x237c37983530c72)) (q (w 0x1b242a989cf0cf2 0xf341e4889c91c7 0xcb419e875a913b 0x155c25b8b44939f) (w 0xcc41a1875a9453 0x376e15b82d6968b 0xd4c2f9869f127d 0xc8c46f83ed0c72))) (q (q (w 0xc8e36484f509e6 0x17ce2a988df0c91 0x111c00e8021078d 0x17ca324c3e907ca) (w 0x62c00245f386b6 0xbb400382b50326 0x12de25b84f4800b 0x274a5ebc4b917ad)) (q (w 0x13c26efc361037a 0x3e413f4aad955a 0x237c55686f884ff 0x37c07287ce8df3) (w 0x116c241801c955b 0x2d9e0788b669bc7 0x64c423817b05b9 0x2fe63ae8bf882f7)))) (q (q (q (w 0x2d1406680d30e3d 0x37ee15a8b389bef 0x3982044c0890491 0x2f12124c6930d2a) (w 0xae43cc4dfd81a6 0xad45ef479985ba 0x38163038ad69c03 0xc124d1c0851345)) (q (w 0x138c182c6930d42 0x5444d981569c17 0x111c25f86a282a3 0x21624d9c185030e) (w 0x158c68c4e138672 0x22614680889c3b 0x34da146c0e705c9 0xdf46974d3786fe))) (q (q (w 0xa0c30a46538ca6 0x34be22383ca8c2b 0x1d6a70fc9f312d5 0x10bc38f4e3586be) (w 0x38564e78e149c6f 0x38541ac82850741 0x47c2608ca69c2b 0xf1a71ece3109c2)) (q (w 0x38f426f80fd01ee 0x63c0444e3d9c62 0x39067188ce08113 0xfda106c6390419) (w 0x20c20d45438a86 0x391604184229c87 0x2c52724c1710771 0x38e41464b1581fe)))))))) (q (q (q (q (q (q (q (w 0x24fe0f0893e851b 0x12618cc310fe9 0x1dba71cc0cd01a6 0x3fc4ed4e4b8452) (w 0x4f416e49db81ce 0x1e644234e51827e 0x5aa3ccc1931672 0x2edc46a416b845e)) (q (w 0x38c463384dc9ca7 0x1bcc135864098cf 0x13d40268cb48c83 0x5ac3e94cb589e2) (w 0x784031416b86ee 0x1f4e0c189a280c7 0x1f7a09fc13f14fd 0xf7c6c24a7f81ca))) (q (q (w 0x3bc6234d858c1e 0x1d4c2488d60988f 0x12644a24d619c12 0x19f427585da8933) (w 0x25161f685e089d7 0x1712704c611136d 0x21e222dc45f08b6 0xf2a72ac87b0bee)) (q (w 0x103c2714e57802e 0xd7431e86f49cb3 0x39860b7882a9cb7 0x31da731c16f1285) (w 0x243ab871f188e 0x37c1794e6586aa 0x125c250801685e7 0x7643648e809ccf)))) (q (q (q (w 0x386c6fb8b389cd3 0x20fc1ad88289cdb 0x1d4c19582d49cdf 0x73c512874b0332) (w 0x2d3c17c80f11c4e 0x22da0e7c2b513a6 0x21a446a88cf17c6 0x41c48f474b9076)) (q (w 0x39c62b484fa97c7 0x300c2f489f10471 0x353434b86d90db6 0xde438586451932) (w 0x21f41a08b729ceb 0x39e646a8b051cef 0x2e2e46481931715 0x207c73b8e750c02))) (q (q (w 0x22dc46a88cf0d96 0x182c2f74e7790d2 0x1c6c4644e7b87fa 0x39f645b88d5119e) (w 0x1b2c40f86091ce9 0x233c43488b711aa 0x3a04641887c9d03 0x187430b8e771076)) (q (w 0x39f42fe874a9cef 0x214c0898e788e97 0x22dc434874b1cee 0x2b7e03e8ade8e97) (w 0x2ba273bc5fb0bb5 0x14bc3734ae981d2 0x32ac1f688929cf3 0x41c30d861909fa))))) (q (q (q (q (w 0x23543a5857d0d5e 0x13fa3a5c8b710d2 0x152c27f48939b5e 0x41c36583070d42) (w 0x1ab43768e531957 0x1ab430c861d142a 0x36be0b18a56942b 0x13b2434ca1510d1)) (q (w 0x2c42276c61b0c32 0x1a2c27d461b8c8e 0x22dc434874a942b 0x21a662483c68e97) (w 0x12fc2e286310a89 0xf7c69e84df0d3a 0x128432a8e0c9623 0x2a42706c22b086a))) (q (q (w 0x14fc2cc4a91837a 0x11640454e7d8aca 0x1166229862e8117 0x31e4236867d09e1) (w 0x17a403081e298f3 0xd2c55a4e818bd6 0x2b965728aa11616 0x3142558c2751561)) (q (w 0x57444d4b0b8d86 0x39fe3428e7e98a3 0x13ea743c56310fd 0x1ab445d4e8b87f2) (w 0x3a2e2b38e8a9d1b 0xc041e38bf11159 0xc0600e8021002e 0x22ca747c9a11019)))) (q (q (q (w 0x3782748c8330bfa 0x1a7427d4de18d96 0x3a5635e8bde9d27 0xad43f94e97856a) (w 0x28563428a148fe7 0x337a738c6c31ce1 0x172274cc1750ad6 0x36aa74dc3df0c22)) (q (w 0x1512327c64f0806 0x1aa426f84e30a22 0x36ae04187d68a23 0x3a765fe80610e51) (w 0x186e36383fb0c35 0x3a7e324854109b9 0x35725ecc34517b1 0x308a750c68d0d42))) (q (q (w 0x2b445184ea382be 0x189c3754ea58362 0x1c8c096834e9d4f 0x295c011412d81ee) (w 0x3aa600088748e47 0x8e44fb831d0bc9 0xe241dc83b5049a 0xb1c55a431d86f2)) (q (w 0x303403d889c8713 0x9fe13f81d90432 0x32c34e820505b9 0x147c3138d6719ae) (w 0xf7c35286e70dca 0x60c0c385ee840b 0x203436383fd0bcb 0x15e42b989d0913b)))))) (q (q (q (q (q (w 0x21a266bcc11181b 0x1b1c3f784190412 0xaac44b420987fa 0x1e0c18b875290d3) (w 0x83a18bc3f51382 0x7fc33d8db50b6a 0x2e8c02482fb05ea 0xf4440f8803062e)) (q (w 0x88c5a3800107a6 0x1abc0e285dd0c7a 0x9040fe420f8b4a 0x83c0c7c18f174a) (w 0xaec3a9420f838a 0x190c5d187c305f6 0xc5e00086b3062e 0xbdc02480bb1d11))) (q (q (w 0x7241188c8b05ea 0x2ee18b81c50d66 0x1694000881f1006 0x2c040e28223168e) (w 0x83e1e983d1041e 0x225e0c3818315a5 0x275a4e0cd3b0b31 0xd4c1ad87cb044e)) (q (w 0x2b4e69187c093af 0x134a484c9090ab5 0xd5c1ae86e508ae 0x24e436788f318ba) (w 0xd046ca87b115ae 0x181c44e80010f66 0x60400d8015003e 0x2e121abc81f1006)))) (q (q (q (w 0x275a269c5f50bfa 0x6c00a8185003e 0x24e42d349d78306 0x134e40c835709a6) (w 0x17d426989d715ad 0x5400f87b506ae 0x22721abc8190036 0x18e41ab489d8c0e)) (q (w 0x225e1fe889686af 0x1b9471586291375 0x155c6ca87b10736 0x2afc3d983410ab2) (w 0x207c40181810002 0x1b3c40c89d709a6 0x134e00a801f0036 0x204407680cb121d))) (q (q (w 0x103c4f28a6112ba 0x36543778809079e 0x25e43d785fd102a 0x60430385eb09a6) (w 0x225c40681870306 0x206400a801f0036 0x17d4269490f87da 0x134c48785ec89a7)) (q (w 0x206444b880d0306 0x137c28f86ea89a7 0x1f043608440912f 0x60c40c835709a6) (w 0x5400f87b5030e 0x184c3f843578036 0x8143d8819309a7 0x1f7c16b82dd0cf6))))) (q (q (q (q (w 0x5400f80cb01ce 0x148c40842058036 0x177c62d87970782 0x1a4c34c81c51366) (w 0x1aa467089070f96 0x1ebc0ca81930fea 0xf642d285bb0c26 0x359c26f87b1079e)) (q (w 0x1b9437384570a3e 0x207c00d8015003e 0xd3c17447978bea 0x6040c2822d0d52) (w 0x2ce4269490f846a 0x243c3ef8d470f62 0xd0410287970cf6 0x6042fa80010f66))) (q (q (w 0x7c3da83570d5e 0x1f7a269c01b002a 0x1b9c33d890f1672 0x137c042851f0f5e) (w 0x1ec41a084e90bb2 0x17440c38181136e 0x7c00d83570f6a 0x64c5c24797802a)) (q (w 0x243c6d487f4921f 0x16943cb83cf0b76 0x6144db87b11ade 0xd5c2e881870302) (w 0x134c00d8015003e 0x26ce2fd8b848f2f 0x2e1640489d78002 0x1e5e26983570f2e)))) (q (q (q (w 0x1f7c3d8890f05b9 0x1ecc1a08461136e 0x134c3cb80cb13ae 0x1ed41ab81870302) (w 0x134e00d8015003e 0x1f2c3cbcce10fe9 0x184c3d78d33172a 0x351c26f87b1079e)) (q (w 0xd0447982050a3e 0x6042fa80010f66 0x81600a801f0036 0x24c43e587990f2d) (w 0x115c3d887af1a66 0x17446b786e511e6 0x6c26483410d9e 0x26dc4bc8015003e))) (q (q (w 0x2e1410281870302 0x1ed42698825040a 0x5400f801b06ae 0x6040c28da8840b) (w 0xf3c2da889689a7 0x3c63d87668f2f 0x2f3428480b90976 0x2e62d2881f1006)) (q (w 0x18a405c88f315a5 0x27240cc87971436 0x17dc1a087b3056a 0x7c00a87c70d5e) (w 0x26843e540b98036 0x543e380b90977 0x12ea05cc01b003e 0x6c00a801f152a))))))) (w 0x977 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,7423676388583081251012150938812476),(2,17614035657403322253988199937570127876),(3,1491011),(4,14905446628856175190060),(5,1148524020133863584),(6,1153061707910340784),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(39,4686022498752313917487),(40,9408663730893022838934),(47,105565264281664),(49,69822771817639228533178503),(53,79792683055667943508590596),(55,468412297619251205),(58,1040456870329131143),(60,3173137230899041058820),(63,1040424433796546693),(68,3984951616471996637201),(69,9887945740058032709636),(77,1153027619626958993),(80,126455716831369),(82,981897982156128310),(84,15100723345),(85,52292129844532700460974216),(91,8523220013705227059332),(92,3306399226780417236400114483240981),(93,51838968271814954476230931197766385580777204178755061191918534660),(98,8523710524),(121,1013422629388877957),(134,9076843046387410395302),(136,11208491143),(148,414365254605529110),(150,7859177770444721062035),(155,9445881505702342885536),(159,51130982113313),(168,628941247699005908417808351374),(181,69822587372734632858665105),(182,9076622340864583655447),(187,1148524019999588512),(188,92919471194260),(189,66498778860209895488528425),(190,572010485164728352),(191,8781695141208258961583),(199,3837386693621563334694),(203,2150185501824687082370019671310342),(205,14315123785353289572356),(206,10773348927599370608644),(217,810742502202318980),(218,1026915284316102788),(219,1026919682362613892),(220,1026919682631049348),(223,4501537032622733172755),(228,468430989786751023),(229,17614360195764928077432756408097587204),(230,1013410533552324648),(231,1315888263386586928308278557191955302624641064),(233,1008923427472842921),(238,92919471177861),(241,819750800968704134),(242,572010485164728400),(243,1035923583082487942),(244,1035927981128999046),(245,1035927981531652230),(247,35665710034617308832768041),(248,118211795378312),(258,12886237271),(260,70126220901799928511389858),(261,8302021209458690121872),(262,1153061707037786223),(263,3306290288056960118424076724568105),(264,631419546256333135290557579426),(273,56631627399206),(275,10134519862),(276,1806001728584532012),(280,4353900032388126728239),(281,1008875592206434356),(283,631421661655170046654875451540),(284,102266259734690),(289,468429893160902701),(292,1112514466581749928),(298,98967322140813),(312,860289795288826018),(317,127008962699430),(319,8560329682331811217570),(320,572022029701234767),(326,1098995420221636789),(329,9076653868809680478247),(330,32038895664264827462058000),(331,869296994543542434),(332,837766848812695697),(334,9408911464061128679632),(337,77378373736312819101745312),(339,869291495843684413),(344,135252682399922),(351,7248248883),(358,119989023840511190087385094),(368,103366241058964),(373,1107989974220185750),(377,76774648619694612699709566),(378,34088551759894),(382,531454996156563478),(383,6612357715470903399863972067426310),(384,68010121102126211715580006),(385,104465886920854),(386,116011228913830),(389,69826907979838),(392,9408852910117267865652),(393,8449478080004202184840),(394,7248511027),(395,772460822341068900767429617575910729520143640027543683076),(398,633902377732338309335967088800),(401,571983612630984110789880373270),(424,1008885487811174433),(427,12886237286),(435,1432213955031851062),(437,106115690905654),(438,38085074311363111413989420),(440,106115691282594),(441,1148524020670759074),(448,105015642783906),(449,15101116585),(450,140200551743650),(451,98966181019700),(452,869295345410384034),(454,1153061707239112815),(455,6107603004),(458,3579091739246523310141),(459,2393537278867217863065048172249092),(463,1153045212618424485),(466,31435797989182994966487072),(478,80273342496835),(479,1153027620096778402),(480,262474421489161483201370275844),(482,531478637602889783),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(490,1459212463857246212),(491,1459221259950268420),(501,8412710707491702571144),(504,436884902143926289),(506,1468220762757849094),(507,1468229558850871302),(514,122060220784775),(516,1035945575865442438),(517,67076987822125),(521,5704785973),(522,11342610455),(531,1148555359436914878),(533,46733271162933),(534,184724061036560),(535,35667148993257142550298631),(537,15053020595190753755202),(539,923326993851793540),(540,15034196180),(541,3959857188),(542,932334193106534532),(544,1108016365720846502),(545,986377388634980484),(546,4353918040736906272806),(547,119860593524899),(550,53332018733109),(554,140752589668545),(556,1639370194458026028),(557,9003056068993060839629),(560,99515802632276),(561,8744801651410431770822),(570,38387453479846891496267846),(572,423388948615282714),(573,1153027620231151785),(574,125908847091925),(580,117110941851817),(588,932341890627543176),(596,1013431976714305681),(603,531476439183843350),(605,968363534109286420),(617,14295670947),(623,120960574849172),(627,531458844581601302),(629,35667370430758769226604627),(630,531483586814353446),(633,51682885550102),(636,1148536116574019782),(638,122060220711062),(641,123709488226454),(645,50581561843748),(646,105015239254048),(648,8265100723905849893012),(650,1098998719897100436),(651,67),(652,531458844850053158),(653,9445881507354093682848),(656,15369609380),(658,69825498669088),(660,4415991295129868275898312370162379153385906182),(668,572024229798355023),(673,4095636594411230838790),(676,53332622876737),(686,4021845122213212553269),(703,1148540514217754688),(706,32947139744644019507281964),(708,77380661339775981498007756),(710,135252682399907),(712,5704704053),(723,89618654216292),(727,36876591420795475506642981),(728,140200686035106),(731,3837377666631099293704),(734,468429892825489444),(740,1062977070777794724),(743,21103644531929143198848045331077283846),(745,35667407328750516205969490),(748,8560325195776425787526),(753,1148544913472413846),(754,1108013067185733795),(755,131404995559591),(758,1071984270166769830),(760,125906229469331),(761,70126220505421030774808631),(778,797212457570738214),(781,1044962122512654543),(783,69826371084375),(784,869299743725289634),(785,3689691126247949647876),(786,16616688747296235092697038377055305734),(791,1639370194458083372),(795,130307430383788),(799,1648386740300070990),(800,906210496653208160525018054719),(801,1648386740299874350),(804,1031444175731146949),(806,1153061709118496958),(807,9408884439714182652111),(808,9408884439714383716527),(809,9445881507353221144751),(810,1144045712428351662),(816,3837377684775725506565),(826,69825297104947),(853,15100993672),(874,999905232430735528),(884,7248453692),(887,1112516666678870180),(892,4990044759106894469259077324824638),(893,9408947485158948569250),(897,1153061708313116862),(898,125355601207437),(905,1751936540138848260),(906,53332018872340),(907,1769950938648330244),(908,1787965337157812228),(909,140203236565207),(910,1751958533056086060),(911,1823994134176776196),(912,1842008532686258180),(913,361522017745159089563961204768),(914,81073589989720068),(915,3350793),(916,140203236565158),(917,3350797),(920,3318037),(921,7248502869),(922,3252503),(923,797227850733527078),(924,3350807),(926,3350811),(928,8301904128514842706080),(929,1310855),(930,139648111247486),(932,3350821),(933,7181353014),(934,3252519),(935,74356280534697629862477956),(936,1035927981732978822),(937,1769972931565568044),(938,864790642713690166),(939,1783483730447679532),(940,752166012648308758),(941,1819512527466643500),(942,1842030525603495980),(943,32039854998555396720312336),(944,8523427186985137373320),(945,127008492937429),(946,14499618272979467206722),(947,14794766178158820032578),(948,3187007),(953,981897982156013608),(954,3689691127350883926025),(956,3219781),(957,262471398990104467996261335084),(958,3318085),(959,6752319076777224814644),(960,1099008066954502340),(962,99516742271076),(963,3285319),(964,3318087),(966,14942340130748496445506),(967,14942268070955837972498),(968,14610298737421724516418),(969,2474746158441767312161170423955500),(970,224307217989731),(972,257522056647699677509469937670),(974,3318097),(975,38085074315869460290175015),(976,1108003718115508390),(978,123615875171906914477318165),(979,3318111),(980,77077581330139682321072300),(981,391858251249393671),(982,80273342496875),(983,756685010740740136),(984,1026900988382969956),(985,954843394345042004),(986,864771401797632064),(989,4058752127206894788649),(990,2990417),(992,1143994578694602878),(994,1652857348336697348),(995,963850593599782998),(997,819735405523927094),(998,1035908187637710950),(999,1008886589873487968),(1000,869298093988085922),(1001,12953395363),(1006,92918800089221),(1007,810728206269186100),(1013,6752310062980900307046),(1015,15503909011),(1017,30240126844950),(1019,34088551882790),(1021,140752589668497),(1022,77380661294713593186762816),(1023,436900847075958805),(1024,8486470663287281696936),(1026,1153052361591488681),(1027,60480052568102),(1029,32040297805993102333558828),(1031,125908847075538),(1033,6778691661),(1035,1148545463630962895),(1037,1148544912331382946),(1038,57181383336013),(1040,454899300049428500),(1041,1031430430090764457),(1047,8449568160235771043890),(1054,105563250786368),(1059,3837377668281373466665),(1066,15101100201),(1069,9076622340864584368191),(1070,15503990919),(1076,127556302217379),(1077,1153051262549860528),(1080,990909029164556421),(1087,9445881521098123124919),(1090,114905475432513),(1092,125908377272456),(1094,125909182619784),(1095,140754602934455),(1096,9003038028203050582164),(1097,9076798001592627814550),(1098,125909181988997),(1100,127558449938628),(1101,292763115588943889),(1102,15503482966),(1104,9445804950009323200717),(1110,127008694124740),(1116,127007553274052),(1121,468430991934283783),(1125,14905446623357811671084),(1128,9076897063191639670932),(1131,179776997064803),(1132,463924093772251215),(1133,51682885672982),(1134,59379802611780),(1135,69825297276990),(1136,35667149065308140458000406),(1137,574474000446755190730780319831),(1138,1153061708313116883),(1139,1044953324808372359),(1140,1013432525396541492),(1141,51682885394454),(1142,144296838723723621971026709771024144056324),(1143,123706400710796),(1144,17114521810),(1145,8523579452),(1146,10134519894),(1147,1098995421160833157),(1148,117112082702469),(1149,138003004956805),(1150,7248289851),(1151,15100723336),(1152,12953239688),(1153,4353927054535982620742),(1154,810730405426102324),(1155,120960574963893),(1156,262472306053458114634320543810),(1157,9408852909568585900192),(1158,140202833838273),(1160,9445881510652762488994),(1161,82472499675200),(1162,9445881521099733975233),(1163,1153051262079860905),(1164,9408663724294946341006),(1165,140200014921878),(1166,9003074083391570215081),(1167,127008023134358),(1168,69826908110942),(1169,30240126828564),(1170,81917643251765),(1171,1098994319703179412),(1172,968383332164452484),(1173,127557107744904),(1174,1098999269653364941),(1175,69826908110910),(1176,463926292795170823),(1177,53332018872388),(1178,572024229194113079),(1179,1035953273654026336),(1180,8523726910),(1181,9371756706652786171986),(1182,135802303979668),(1183,1040435979809603719),(1184,120960574922900),(1185,140752589652128),(1186,7342335626572550955046),(1187,1143996227424780340),(1188,69827176415294),(1189,262470492037476332793191841836),(1190,9408839381174900383916),(1191,104465886945415),(1192,140754602696880),(1193,1108007568822427798),(1194,1148522370866495638),(1195,15100993705),(1196,1315888263718934526743289963345492793302065196),(1197,1031424932129833108),(1198,47834460618772),(1199,1148524020133937302),(1200,1148541615004549255),(1201,127557107761288),(1202,105015844151461),(1203,15503843494),(1204,855784546259771542),(1205,1148522920622260386),(1206,118210453495989),(1207,810736450055700532),(1208,954851638131720256),(1209,963858837386477632),(1210,1044941227764777096),(1211,468430992873914404),(1212,15570641059),(1213,125909182636167),(1214,9408852891972372971662),(1215,123709488152726),(1216,572022030372397118),(1217,116010759012502),(1218,56631627382820),(1219,7010483406423381401742),(1220,58337644489923968843964578),(1221,1031427681043259561),(1222,1148518522240155798),(1223,382843355278901268),(1224,14899929286),(1225,74357498236005667501957255),(1226,9445804950007913750725),(1227,9445746390018014355616),(1228,8560158544446727987336),(1229,1153027620230996128),(1230,14966071361),(1231,968374537145335958),(1232,14429905059),(1233,12953395366),(1234,8188076085),(1235,74357940935342691024781490),(1236,87970997764241),(1237,88515048603696),(1238,10738647185),(1239,125908377288885),(1240,571992890495352870),(1241,127554288427111),(1242,74357940935341590908985522),(1243,1044961022799683748),(1244,3557179428),(1245,13540387581146570522690),(1246,274854729019115366590001463342),(1247,130857387729111),(1248,8302034746646522224705),(1249,3911173669917072728105),(1250,8818075149170713075782),(1251,1044941228570157225),(1252,32989040255012),(1253,17114259637),(1254,12684574828),(1255,1819512527936528430),(1256,981897982156111924),(1257,531458844581601318),(1258,571992890495377446),(1260,9076667379610442629270),(1261,9076897079684448559266),(1262,75566866777478066511241399),(1263,9003056068993060544676),(1264,3837377660034230853670),(1265,1044961022799421573),(1266,572010484829167686),(1267,8523710556),(1268,3136266277794537988117),(1269,53332018872373),(1270,15369674899),(1271,74357498236005667501695111),(1272,77380034150470326601253037),(1273,1153052362061512877),(1274,9445804950009255952588),(1275,1148555905367113890),(1276,35737685065760),(1277,69822679752751),(1278,414377898519330836),(1279,5704917069),(1280,12684574812),(1281,74357940935341591244529842),(1282,50581897388052),(1283,135255434215631),(1284,67076383940677),(1285,4538430527368699109414),(1286,81919790981188),(1287,1098981675453816996),(1288,17114259622),(1289,77077581330114941900103842),(1290,134705074331846),(1291,35667370430758767011749926),(1292,59379802611732),(1294,869298644079460514),(1295,6174695484),(1296,50583239688252),(1297,1098977826827509908),(1298,252559716987521837668862312452),(1299,53332622876704),(1300,572007736318550042),(1301,1148553160883396798),(1302,122606351818844),(1303,4353823453049633685526),(1304,8560320698775009263749),(1305,468396903785209861),(1306,6174507059),(1307,50581561843732),(1308,9371909852130196578344),(1309,1148553160883421371),(1310,8523260544995784310824),(1311,53332153114644),(1312,53332153114677),(1313,936841641964216462),(1314,135254628819094),(1315,35738289086496),(1316,5704687666),(1317,81919790981202),(1318,1108007568553975958),(1319,311992929939422362203222278210),(1320,113260906021007),(1321,11342708884),(1322,1099004218327802025),(1323,292766963879641105),(1324,554007631661555782),(1325,6641476438214402867252),(1326,9445746397715198877729),(1327,1013430876867526816),(1328,47834460635158),(1329,8302025743298712887456),(1330,5839167508),(1331,5839167541),(1332,1153052362061488304),(1333,391858251249369095),(1334,53331481591825),(1335,636364051456599911014700556424),(1336,5704925204),(1337,123708347285640),(1338,1026943871617933408),(1339,9076811512392852299974),(1340,1108009218089869510),(1341,118210789040275),(1342,77077322904563873509294228),(1343,7859123705256610938932),(1344,9408965501208202059959),(1345,1153061709118447799),(1346,4353927054535982620710),(1347,8187977788),(1348,8523522108),(1349,9003038032051945513128),(1350,1144039660952993897),(1351,314470321470415540720478142508),(1352,2150098843603716459575852614696964),(1353,15034196175),(1354,32989040254996),(1355,32040223973969267557703684),(1356,4362584112),(1357,1098977826827403397),(1358,1153027620231045280),(1359,1153045214430601376),(1360,1153027620096721056),(1361,1153045214564835488),(1362,1153045214095081632),(1363,1153045214095073440),(1364,74357424264358147099336872),(1365,9076870067985174544455),(1366,1008923424519667808),(1367,10738647173),(1368,1153027619224346784),(1369,9445602263833748193440),(1370,106115355779234),(1371,68008718973901035385815056),(1372,8818075149170713051206),(1373,14832099388),(1374,114362497957957),(1375,8523595838),(1376,1148524020133937318),(1377,32040223973969267557703701),(1378,103366240837765),(1379,9076843046387409870919),(1380,1035944471051419708),(1381,9076843046387410083975),(1382,117112082825397),(1383,10847144917140509089798),(1384,124806717800596),(1386,118211795779765),(1387,127558852305022),(1388,1013430327111630998),(1389,1148541614467629206),(1390,127008761372838),(1391,14295416965),(1392,9445602261084834906272),(1393,1040432131183132807),(1394,9445746381770468901024),(1395,936845490254913671),(1396,1031441424804364421),(1397,9445881521099733713007),(1398,1108016912255041711),(1399,1107986125795221654),(1400,1040435979809603759),(1401,1040435979809628310),(1402,12684615765),(1403,1044962121102721159),(1404,1148541614467727510),(1405,8523579457),(1406,140750441865391),(1407,9408663735841026490518),(1408,495452590638030889),(1409,69826371133527),(1410,1148524020133961878),(1411,9408947493955041632418),(1412,127008694124680),(1413,1148555359034204353),(1414,5704925237),(1415,633902378211985180450276958374),(1416,9003056068992926654612),(1417,9002970490149545255045),(1418,12953510054),(1419,127008693616775),(1420,959381083127947397),(1421,77380661402821425928437922),(1422,9445881521099733975103),(1423,77380661402821421431185430),(1424,9408663734191759048854),(1425,959359089606967336),(1426,1769987775509184518),(1427,17282012711237326575327518455906025508),(1428,8560113498003617153156),(1429,8560316187477793742984),(1430,63777589254200074196631684),(1431,126459138875433),(1432,824251100920053800),(1433,6752319061932744146996),(1434,824257697989820468),(1435,468400752277233669),(1436,454896551270432809),(1437,1098981675319574661),(1438,56826191711672146827321412),(1439,2150190453584585897409895756611588),(1440,35667370430758769427669033),(1441,1148518522441482390),(1442,1819512527668027438),(1443,463926292258414633),(1444,64878367359026),(1445,53332018855953),(1446,490942942623146004),(1447,47832917008403),(1448,1099008066954502308),(1449,1040432131183288470),(1450,53332421550148),(1451,1026918033095172228),(1452,572010485097603104),(1453,140203236311206),(1454,35737148137504),(1455,3837386691973973729321),(1456,35667149065325183895003177),(1457,981897982156210240),(1458,454893802491289620),(1459,4353823444802960957447),(1460,1144034165945630846),(1461,1026919682362122292),(1462,1148524020469465248),(1463,572010484829167648),(1464,14899929223),(1465,876604),(1466,38085074315869460290191404),(1467,6510092336),(1468,876636),(1469,1040437629076996243),(1470,118211393142934),(1471,6174507067),(1472,753723),(1473,9408965508355497582782),(1475,1076487319165960318),(1476,1098981675453816980),(1477,1026879545892315177),(1478,140750441922748),(1479,38387232159441056772317225),(1480,30239858483222),(1481,4353679326866038972454),(1482,463926291520200745),(1483,6174416941),(1484,463926290647785513),(1485,1013432525530955909),(1486,6174548027),(1487,15100993684),(1488,1004420927289540672),(1489,4353900032388126400519),(1491,1040432130780577942),(1492,35667149065323536439697440),(1493,9445881521099733917886),(1494,3837377684772437008389),(1495,860252403705200678),(1496,12282232968),(1497,9445881511203122577584),(1498,968378385771675814),(1499,69826908086366),(1500,2576128490155799620174094575067180),(1501,1153061707843354814),(1502,292763115857453076),(1503,8560104498502420471974),(1504,140203236540631),(1505,4353900032388327727111),(1506,454892702778163205),(1507,1044943978355630216),(1508,125909182496964),(1509,69823350923296),(1511,1004420926618452022),(1512,108312969494662),(1513,36876591371251481760382997),(1514,572022030170808375),(1515,531476438915145747),(1516,29140413947945),(1517,73753035317191151109456005),(1518,127008023158934),(1519,4353895502396998885398),(1520,968378385771700374),(1521,127008023134391),(1522,4362469408),(1523,3837386693623241170985),(1524,1144020420103487504),(1525,10738647061),(1526,9003020034147855515796),(1527,572022030170824763),(1528,8043748802220791185540),(1529,531458295094239270),(1530,269902968788186869195566759980),(1531,269902968788186869195566759997),(1532,33551602663459632861003820),(1533,55012618830098828113281158),(1534,140203236565190),(1535,1148553160413692070),(1536,14905446628855839596585),(1537,1044962122311065775),(1538,696373),(1539,9408839382824302059682),(1540,981902380337037398),(1541,21103644601263457654040081686669410348),(1542,9408843898519966613556),(1543,9408947493957323702462),(1544,1148544913472413864),(1545,118211594346631),(1546,50583642480708),(1547,77380661402830224169296070),(1548,1153061707843215536),(1549,1144032512986611838),(1550,127008023117960),(1551,125906363785349),(1552,4685945928214611927122),(1553,6510329888),(1554,633902378211985201893505482950),(1555,8188076097),(1556,122408425186410819356295234),(1557,572024230267830327),(1558,1004420928631717972),(1559,8523620417),(1560,134153036390452),(1561,9076798001593969074199),(1562,66498779337645340180627590),(1563,116560313360519),(1564,1044949476517675141),(1565,7248511067),(1566,127008492937366),(1567,8560316187477793636484),(1568,262474119626695511910847709250),(1569,609136625549358428175966994566),(1570,125908511531156),(1571,14647106643980540108804),(1572,127557309087877),(1573,8560316187478465282246),(1574,9002970490152766840979),(1575,3837386668332997222436),(1576,35737685008401),(1577,936857587298787463),(1578,8191322751502737924134),(1579,122060220588167),(1580,8523395679379461947524),(1581,47832447107091),(1582,8523726942),(1583,9445881521099733713071),(1584,311992929939422362203423604802),(1585,123709958094993),(1586,1107986124788383891),(1587,604184865318402917431044898984),(1588,571992890495377430),(1589,1468220762757849127),(1590,4021840609817492029444),(1591,269901155104287026273338302525),(1592,67075914219597),(1593,4353895506245625200687),(1594,463906499438460975),(1595,4353895502396998729735),(1596,35667149065317488052002886),(1598,140202431144134),(1599,1148553160413692102),(1600,5172623582532897584992720542728230),(1601,67077457584181),(1602,571992890830938144),(1603,140752589545632),(1604,67102983767830900373586054),(1605,463901001410486280),(1606,1035950524204638342),(1607,756685010942066728),(1608,463904850171043881),(1609,12148015237),(1610,92369111253032),(1611,1004367593928802374),(1612,1148544911525945506),(1613,135255031472338),(1614,1044961020786016365),(1615,9445777926760882086064),(1616,1062975419496824969),(1617,1108007568553951415),(1618,99516540919941),(1619,950348591616041092),(1620,1187975),(1621,118210252169311),(1622,454889953395261476),(1623,10738630791),(1624,1144006670503346216),(1625,572008833883758630),(1626,2393586807350302404074756339515468),(1627,1044942874816946247),(1628,14315123789751604518916),(1629,68916630846258663591673988),(1630,17181712591),(1631,35738289045521),(1632,12885778485),(1633,959370086871089300),(1634,12684615772),(1635,9003056068993060610221),(1636,69825498619964),(1637,12684615777),(1638,123709689569413),(1639,69825297309758),(1640,1108003720128938134),(1641,7859128219301800099880),(1642,118209648001171),(1643,77077544364580745852026932),(1644,1035925232349929606),(1645,1153051262550024368),(1646,50581897322528),(1647,140752589668512),(1649,5704925252),(1650,122060220833975),(1651,46733606690866),(1652,140752589668572),(1653,34088551882774),(1654,123709958095008),(1655,1098999269653364869),(1656,6510256195),(1657,117110606307488),(1658,97311141642300),(1659,4501537032622733451317),(1660,127558449922184),(1661,126459139391593),(1662,1153061707239112879),(1663,1035951070872674400),(1664,3691421716),(1665,5704802357),(1666,123708011348104),(1667,1153061708313141438),(1668,87970997764231),(1669,11342708886),(1670,35737685082132),(1671,35737819324436),(1672,15369773189),(1673,1148545463832297679),(1674,981901280825409620),(1675,1144040760464621673),(1676,1153061709118496990),(1677,53330676531260),(1678,12282232967),(1679,4362584096),(1680,123709689569415),(1681,17114521813),(1682,81917978796085),(1683,46733606707253),(1684,123709823770784),(1685,1071984270166999255),(1686,124807321936022),(1687,65894242622850078675615876),(1688,1153061707440578750),(1689,38387232159450402621153321),(1690,59379802447925),(1691,140754602811585),(1692,17114603728),(1693,14832099393),(1694,125908377288852),(1695,12953239700),(1696,9224371956933029675195),(1697,1040449725517054102),(1698,53332488618001),(1699,1031441423663267900),(1700,140754602696873),(1701,17114341545),(1702,9445881521099197178046),(1703,11342626964),(1704,1144040764491153513),(1705,9408852905719624155286),(1706,9999654962),(1707,1108003719927685270),(1708,10067542161),(1709,92918800089233),(1710,1098995421161300116),(1711,1035953270701236276),(1712,1182071540035946371522012016151145408788529192),(1713,292768063391268881),(1714,69825297129527),(1716,125908847075509),(1717,1013427027905642644),(1718,1108007568553951367),(1720,124809201172684),(1721,292182262238213482345062899716),(1722,9445804950007913455761),(1723,572010484829003831),(1724,15101255815),(1725,135252212474006),(1726,35738289143825),(1727,127005875339414),(1728,1652879341253935148),(1729,1148555359906676919),(1730,125908377272489),(1731,35738154827793),(1732,571992890830938160),(1733,17047142519),(1734,1153061706366836926),(1735,9999671349),(1736,1071984270166909094),(1737,1153045214564843713),(1738,127008962683044),(1739,9003074084491282948260),(1740,35737685082148),(1741,999887088542466111),(1742,6641575533349660557364),(1743,14362787959),(1744,8264965586775809491040),(1745,125908511531215),(1746,1062977070777794597),(1747,1148524020133838998),(1748,117110136520868),(1749,98965240840208),(1750,382836208453361669),(1751,436884902009708561),(1752,20272877106370138091793196425368715270),(1753,747666814557536356),(1754,2576128490155799620174094440783916),(1755,53330676531248),(1756,1040457421293019305),(1757,1148541612991152304),(1758,15089819494550180372486),(1759,53332018757692),(1760,119859586490514),(1761,1013429776952729733),(1762,123155436830816),(1763,12752183462),(1764,927845989125062799),(1765,8523620405),(1766,67076383744045),(1767,1098977826827509893),(1768,122060220711095),(1769,1099002018432434381),(1770,1035953270835454006),(1771,50581092057133),(1772,67076383842349),(1773,32989308690452),(1774,100617059377302),(1775,4686004449718382747689),(1776,118211594469559),(1777,1076480171736342663),(1778,12953223303),(1779,6510329921),(1780,9408965512754617655486),(1781,1148541614467629239),(1782,9261373532570748764310),(1783,631423777755100336306609701014),(1784,1153045212618539184),(1785,84024698282161779601981458),(1786,122060220211335),(1787,32038969464754120205443078),(1788,127008694296791),(1789,454896551404675113),(1790,55528894382085),(1791,2576128491667288936085707345477676),(1792,4353895502397200211990),(1793,1022438075987951764),(1794,15503483006),(1795,990909025943101573),(1796,1031448573777354916),(1797,73752334192277772777603220),(1798,9371990951015598104741),(1799,2028404386586195586886435954900998),(1800,1008926177124515936),(1801,864791188107345973),(1802,14905446628855638204448),(1803,35667370430758766541848598),(1804,122060220588179),(1805,454892702778335252),(1806,9445881521098727366875),(1807,633902377916810261919564226722),(1808,17047535735),(1809,118211661512887),(1810,1144013267573112852),(1811,454899300049502253),(1812,119687567288493311217205314),(1814,50583239622709),(1815,5704745013),(1816,14765695109),(1817,990909029970133125),(1818,122106193731488467680346156),(1819,67294560868462422296364261772089245700),(1820,2150150837085366486082543937691669),(1821,1099008066820260036),(1822,9003002016997144002708),(1823,38085258972469627871150124),(1824,8412706206639847809192),(1825,114362498449553),(1826,127557309071505),(1827,9076870068535266394247),(1828,1153027620231053457),(1829,1436706559140151340),(1830,14429716615),(1831,9999917138),(1832,51130847756321),(1833,139645896450142),(1834,1035953271506542656),(1835,65894242622850079749456006),(1836,9002970490152967897225),(1837,4686022498754864095279),(1838,1013427027099844741),(1839,10738630803),(1840,1013402285940146216),(1841,140752589652161),(1842,10779756655021723009459470030107578196837483560964),(1843,14631444613),(1844,1040435979809628329),(1845,67076048461901),(1846,262473816140654823666065154054),(1847,9371765736939972976680),(1848,1148541614467727558),(1849,12282282047),(1850,77078097843478995083387042),(1851,4353927053985891008553),(1852,67076719550524),(1853,9076838540038265708710),(1854,1013430326977495200),(1855,134702926586022),(1856,609138438975003871658447847592),(1857,127557309087889),(1858,123709488275639),(1859,77380661420837475651690679),(1861,1108009217821393103),(1862,139652338999382),(1863,12282257494),(1864,1026938374059794518),(1865,1108010317802823878),(1866,463901001544704022),(1867,463901001746030614),(1868,140752589611201),(1869,1062975420436390052),(1870,140203236565127),(1871,604183958476455246671172452557),(1872,117111747141780),(1873,6510329873),(1874,8560320691626036068485),(1875,15905554492),(1876,963875880353570880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0425d80cb0171 0x6c00f80150f8e 0x7c00a87b506ae 0x58464240b98036) (w 0x12ee30689b686af 0x61c0c080b9102a 0x6c00a801f0f66 0x134e26987f48173)) (q (w 0x5400f87b30172 0x17ec5c740b98036 0x8d4116834e8a13 0x17d44d942359862) (w 0x23cc47887c08f2f 0x8d4345853b0682 0x5405c87b50f8e 0x8d6102801f0036))) (q (q (w 0x2422401c33b1991 0xce43da48158c76 0x10ac00f801b002a 0x5474787cb0172) (w 0x81411a801f0036 0x81606882cc8173 0x11e211ac4b509a1 0x121c0a942cd8966)) (q (w 0x12ea215c4fd1912 0x34fa0c3c1870302 0x12ee15a80b91aaa 0x35540e28a530fe1) (w 0x3b415a86bd05f6 0x12ee05c81670976 0x1fc240fc7970001 0x150454f48978fa6)))) (q (q (q (w 0xddc1138302921f 0x5400f84bb0f96 0x89e05c81830036 0x36a4404881f11e9) (w 0x12ee00a81850302 0x2bd4141870f0775 0x342c03287af1916 0x26843e58175024a)) (q (w 0x36a4404881f0f8e 0x540c281810172 0x1ec21ddc01b003e 0x1a9c12384d7041e) (w 0x30c44f380cb0f5e 0x59c19481211a16 0xeec408852f11e6 0x1f1c4d087cb0976))) (q (q (w 0x6046d48809103e 0x6c00a80b9030a 0x83e3fa8797003e 0x30c42688329143d) (w 0x6040c282e70196 0x1a2c47843bb8fea 0x83c3e0852f0776 0x36a4404881f0f8e)) (q (w 0x6140c082270fea 0xeee00d801f002a 0x1c3425dc56919bd 0xeec408879782ea) (w 0x207c3e3820f0f82 0x1fd405c8da91012 0x540c28181044e 0x279a0c2c01b003e))))) (q (q (q (q (w 0x31ac2ed420f8a6a 0x14c44fe42278bba 0x176e29a86ea8777 0x286240fc5231875) (w 0x5bc55249b38a5e 0x275e22e859a936f 0x279a50dc53f0b35 0x287c5384a9f8c4e)) (q (w 0x111a57ac53b15a7 0x146a5c2c5410a7e 0x25fa28dc70d02de 0x2e961e4897f8202) (w 0x1b9a5e6c57d0a09 0x152c62e4c318a3e 0x31ae35484dc9877 0x35b263dc5671ad9))) (q (q (w 0x5d44854c898ac2 0x8ac1be834e9217 0x241d0434f8636 0x338607284e29993) (w 0xb04582805d1581 0x37407187c69aab 0x3e408187c69acf 0x330e0738cc29adf)) (q (w 0x38ae038807b0f8d 0x2ce216dca3505b5 0x12945b44a35946a 0x154421944a5893a) (w 0xa243ae858f14da 0xe8c36886d3051e 0x59444087ed0dce 0x227c46a815b02ce)))) (q (q (q (w 0x2202744c3470a6a 0x22c05183a31a7e 0x4ac436814301fe 0x1c6439e872b0f56) (w 0x164c2278e290866 0x19e45c0889f11aa 0x142c12286e70da2 0x389406680d30dd6)) (q (w 0x154429a82cf068e 0x9b42e8863e8117 0x356c0dd809503ce 0xdac07f830302ae) (w 0x10c3d5886d06ce 0x1dac3e1825d0e32 0x23543b2894b1c52 0x22042a8854b113e))) (q (q (w 0x8041f98724812b 0x20fc68b8b3f0bbe 0x234c358889f11aa 0x9b6307821c8147) (w 0x1a945a880a30102 0x25431488cd17d2 0x19e433b8b811d12 0x9140c486e70da2)) (q (w 0x34c37586270a16 0xb3c1a38e25019a 0x22040af87ed0a6a 0x2562045c08b02c2) (w 0x3a6c4668d510c52 0x227c46a88d311b2 0x30144578b810d62 0x62437386d10cf2)))))) (q (q (q (q (q (w 0x1bac313850b048a 0x233204ac535068e 0x62441f81931a8e 0xf0404584f08147) (w 0x3a6c04a88cd0c52 0x19e435888d511a6 0x189c0c486e70da2 0x34c06680a30dd6)) (q (w 0x142c1678e250196 0x14d41a38c05115e 0x38a43c182fe8117 0x21b453587190e2e) (w 0x2094314860904fe 0x17440c4889f11aa 0x23343528d96812b 0x334051808b012a))) (q (q (w 0x62431380cb01a6 0x1bac712867b0cf2 0xd1c37388af0a16 0x1ac41678535180a) (w 0x2560b78c868117 0x482051c03f10e1 0xbce3a2812505e6 0x39417fc035024d)) (q (w 0x3662179c16905e6 0xb1c11c4367856a 0x147c28543f393b2 0x21b231fc1890146) (w 0x27b449187c11826 0x32c25e8189128e 0x1cae4578c450076 0x310a2afc55f0b15)))) (q (q (q (w 0x100c53b473d93de 0xd1c28548718d8e 0x28c0c488570a3e 0x306c4acc03f15aa) (w 0x247c4bb88d293b3 0x6240db8ad5079e 0x276454688cd097a 0x22bc4ac88af0e56)) (q (w 0x234c6a8897692b3 0x233425e8189123e 0x1cac01f8c1b079e 0x2f470149d9915e) (w 0x2da43e08e7b0a1e 0x128401a8053040e 0x1d8c20c841f092e 0x35443638bdd07fa))) (q (q (w 0x1aa462642078bea 0x6e4125821a93df 0x29de0dd87c113de 0x147c3be8b450a15) (w 0x69405183d510ae 0x114c1338a77004a 0x16ec2dc85df1206 0xffc4698e210b4a)) (q (w 0x21420f83ed07fa 0x12f40c488d50c26 0x25644ec8207119a 0x38fa103c8af0e56) (w 0x16942ef890304ce 0x91c12083a287ab 0x1df61a984e68e57 0x2a424acc4c113dd))))) (q (q (q (q (w 0x1f1432149d98666 0x163c23684928f8b 0x4b43e049ef8b26 0x251c0cf81a51712) (w 0x1b92096c8af10ae 0xadc33d836d0e56 0x62446a812d1b32 0x253c1d182610722)) (q (w 0xd041ce835310da 0x6943a28d4e825b 0x6241b38857128e 0x1a1434682b0856f) (w 0xd4c15b886d025a 0x251a096c341073a 0xac60c480cb05ba 0x344444680730f81))) (q (q (w 0x20c05842b793da 0xa0c14887ed02e6 0x129c15b87050746 0x113c3af42b7907e) (w 0x1bac6f385930aa2 0xe8c37382910da2 0x235415b88c50a6a 0x4b41a0883f113e)) (q (w 0x4b645782071176 0x2b412580390125 0x2da4252809d015e 0x2aa01cc5410a7e) (w 0x1f0412a81b3012e 0x1d1408f80df01ce 0x231404180390146 0x22bc0ae81610fda)))) (q (q (q (w 0x231201cc12d02b6 0x4b401c816105e6 0xec0ee4039915e 0x2ae17988ae8147) (w 0x23140e9808b10ad 0x22bc10388bb0156 0x251a055c0391102 0x22e10388bb0116)) (q (w 0x22c09082ff0e89 0xe44408167118a 0x1f044f681b48117 0x34146578253006a) (w 0x2ac42b894719e6 0x22040458175115e 0x1d1409040ab8072 0xd1c31f412d82ea))) (q (q (w 0xd1c158412d825a 0x220404580ab025a 0x361a01cc8af0072 0x2ae148808b8682) (w 0x22b2096c56112a5 0xf8467041b587fa 0x130407084e083bb 0xd0464240e18d52)) (q (w 0xac63848bb2840f 0xade29789ff0b25 0x1402179c63510d5 0xfe400b42ff81f6) (w 0x11744e844a597e2 0x6e231fc50f0902 0xf946b541b98456 0x1c1629f89d087cb))))))) (q (q (q (q (q (q (w 0x1f7a395c6a11935 0x27423afc10501f6 0x1584435c49b0946 0x27d253bc59b0b42) (w 0x337a56ac639094e 0x243c56a8c5d0a96 0x209c2fd80011092 0x152c2cf4ad590a2)) (q (w 0x2d16332863918ba 0x279c28f88e90b39 0x129c5a286270c62 0xeda56ac16f15aa) (w 0x1b3c49c8353139a 0x19bc33686270c72 0x5bc2538ad50556 0xa7c32a43b78e1e))) (q (q (w 0x189c2538cdb0cca 0x29dc553851f0dc6 0x1bb41c886cf12de 0xedc425870f0b06) (w 0x29de15d8a90939b 0x224a56ac3ed0f75 0x224e2a583770226 0x1ac462e8ac709e1)) (q (w 0x21344b78cde958f 0x30c25a2c54b0aa6 0x5d455989430652 0xabc1bb8e489567) (w 0x14bc0be815f0fae 0x215c3678ab3109a 0x17d43fa86c91cea 0x2ace00085fb10a2)))) (q (q (q (w 0x3c423983610a85 0x236c2788c5d199e 0x12c43588391168a 0xdf436c86fe8a87) (w 0x306432281e313a2 0x1b0464c8e9d1a26 0x21042a188571b3a 0x17ec42885a91566)) (q (w 0x42fa85fd16d6 0x335a2a1c1ed0fea 0x2ace3fa8c991832 0x213c1f685a51ced) (w 0x19bc31c863108c6 0x210435984c914d2 0x150c4258ab310a2 0x2ea5a2c4a103da))) (q (q (w 0x198458085df168e 0x183442785a5031e 0x214c4228449168a 0x17ec42081c50d66) (w 0x212c42b8ab310a2 0x305a224c1ed0a86 0x2c04111863907da 0x31f25a2c1c50d86)) (q (w 0x199c4e8863915aa 0x213c3068633001a 0x21442fd8841168a 0x303437d81ed1566) (w 0x1fd42a1884b0d86 0x2b5415486fa95ab 0x212c36187f5181a 0x14844274ad58a86))))) (q (q (q (q (w 0x7f431c8189100e 0x2b542248283160e 0x2acc42881c50bf6 0x215c36181ed0fea) (w 0x112642085431096 0x41c183869b1755 0x215c361844906f2 0x327a224c5431096)) (q (w 0x123c2c545438942 0x37e41ec89d0891f 0x2ace25e8871036a 0x11f46d18dd30e09) (w 0x12f45598d5f0d4a 0x1a9474f89d08e0b 0x2b5631887809567 0x1d8c1fe863f0831))) (q (q (w 0x12ac6a287d68c7f 0x2d4628f8b45891a 0x17ec4138d8508fa 0xf7c23e863f10a2) (w 0x21460e447d8bea 0x2eae718875e8c7f 0x12045f4c57513a1 0x2dac3b1863f0942)) (q (w 0x213223ec47d1abe 0x139223ec47d0e0a 0x279c0d9851f0076 0x1e042e586270c66) (w 0xee30085a90d4a 0x139608986cb0a09 0x18fe42580011091 0x210a20bc41709bd)))) (q (q (q (w 0x2d44426470582c2 0x2fc63658ca296a3 0x2742606c4a70871 0x303422e853f092a) (w 0x305e22e8544981b 0xbea5a8cc0d16a1 0x303634084b51522 0x13e260cc70b1a31)) (q (w 0x120e241847f11ca 0x1e0227cc35b1855 0x152c4c84c1b8c66 0x13741ec8be8983b) (w 0x13f428084810d0a 0x120625e8b511756 0x27425d1cba318ed 0xe825d5c5750af6))) (q (q (w 0x2eac4c84be982c6 0x133c56184d09863 0x31de0808d58989b 0xc6264fc07d194d) (w 0x40448f43198576 0x329e06f87de9947 0x335e25586131ae9 0x1bda30dc6010c35)) (q (w 0xe1c09246418c82 0x166a66dc0710022 0x336a670c59f16a2 0x1b0c37d4cdb82ce) (w 0x350e2038d429a8b 0x3136258854d1899 0x13f420d83d91755 0xffc03981050902)))))) (q (q (q (q (q (w 0x2c4e0728b128903 0x35726a3c0e51c0d 0xfb417f8c310d0a 0x71442785a50bbe) (w 0x1f7c42889ed01be 0x21403e891f104e 0x11f408084bd0902 0x2002618c8410d66)) (q (w 0x247c3ef8c310592 0x12f4240808500fa 0xabc0584c318202 0x120453f4d4f82e2) (w 0x210c0b3811f01be 0x404618854b1aca 0x29fe69188571082 0xe6c0ae8283156d))) (q (q (w 0x309c1a0884d073a 0x5a42a2405b80b6 0x47c6ae84e10a2a 0x1a5434280df0192) (w 0x1f7c69d8cee8a8b 0x1a14367805b0a8a 0x2104618890506b6 0x13fc27e8d2310ae)) (q (w 0x16e08084bd14fe 0x48c07284810791 0x140461887f503e2 0x16c25e81010d96) (w 0x12062a089d080b7 0x2fbc4a5833f06c5 0x1b3c37b892104d6 0x243a1b1c78d0ee2)))) (q (q (q (w 0x34b42e245458e1e 0x29fe3858bba920b 0xfc2240c53f0901 0x100403143f186b6) (w 0x59c0bc406380e6 0x2eee0808900956f 0x1eca618c46b18f1 0x9c263cc10301f2)) (q (w 0x2ffa126c31b049a 0x3a32138c6890d0a 0x9ac6c04bff8d62 0x187c667864117de) (w 0x187e35b86cf0aae 0x356e36484011325 0x331a4d3c4c7134d 0x331e30186a70b52))) (q (q (w 0xc32263c4c71369 0x1b240ef817f04fa 0xb0418d82e482ff 0x9f40638af284fb) (w 0x2bca060c6a70182 0xc841928b89017a 0x16a436480c10d46 0x21ca060c6a70582)) (q (w 0x331c11c40c78682 0x9f6060801f03be 0x9f416080bd0611 0x96c174427d8d92) (w 0xc6e35381ad0b8e 0xc6c11c810902fd 0x16a400f80c104fa 0x27943e740c18582))))) (q (q (q (q (w 0x5fe3d987c70f82 0x2b8a13ec0150036 0x1d3c0bf85ef00ba 0xb042d486c913c6) (w 0x356a0bfc0c104fa 0x2c0c3e7427d8b52 0x17bc0f087c70f82 0x16a436489e30e9e)) (q (w 0x1792190c0c10582 0x1b240bf832107da 0x7844f183c882ff 0x1b242f585e90306) (w 0x1914190c0c10b52 0xf46ad83c6864b 0x16a40d6831b0b96 0xc6e06086a70582))) (q (q (w 0xf241e38bc902fd 0xc8431c80c104fa 0x5fe2d489e3064a 0xfb449c816d14c1) (w 0x169c40688090bca 0xc8431c817f0306 0xb0436485d10b56 0x172c51883c682db)) (q (w 0x17a40f083c90362 0x30435385a90bd6 0x5fe364816d030e 0xf242e286570831) (w 0x5fc6ad89e307be 0x1a9c2d4816d030e 0x101c4c9416d8182 0x191c00b417f8d92)))) (q (q (q (w 0x1f3a13ec3c707ce 0x10f45c38301041e 0x17140d88627086e 0x8e4501827d0b96) (w 0x17a42f281df0636 0xb0436485d10bde 0x5b40bf80c10d4e 0x180c0b683fd0b52)) (q (w 0x28740d68a0e8183 0x17120b6c6a70c42 0x2924425417f8c92 0x1a940bf420f9146) (w 0x95612a846682ff 0x9f6259852708f1 0xf7c352860f1209 0x11dc28389bc8637))) (q (q (w 0xe6c4a486f504c6 0x320c22b8b730d5a 0xc8619d88f30d9e 0x130406f812f0191) (w 0xf841ec83c70ee6 0x37c072843c825f 0x14fc2a08772864b 0x1b9c369836c880f)) (q (w 0xa3c203883502fa 0x574045839d0512 0x137c6ac851f0faa 0x119e1a0883b05da) (w 0xf841e382c9025d 0x20fa097cb2308ce 0x21745ad883511c6 0x20cc35884010c0e)))))))) (q (q (q (q (q (q (q (w 0x20cc4b3812f17ba 0xe4405c883117ba 0x11e6163896488cf 0x2145a983030436) (w 0x276a13fc60b04fe 0x52418145e58d52 0x18e0f080631a3a 0x22b40a989190b01)) (q (w 0x110c1e3809f0266 0x37c19280830792 0x2f740908125155e 0x2e9c117822b00c6) (w 0x3240a283068267 0x51626080df0592 0x56c0b2833b0e45 0x10dc2f2813313a2))) (q (q (w 0x2b7c364843d0886 0x37c0a281208293 0x5140318148828b 0xf7c60d40638d92) (w 0x5a473e41458d4a 0xf1c303841e8293 0xf6449541538792 0x2e407f8062845f)) (q (w 0x225458840638722 0x95c0d980e500fa 0x180c6ca83df0b8a 0x9fa2c0c6a50b52) (w 0x147c658427f83b2 0x27d42708bed0e12 0x125c30386890d3a 0x10d421f8a070c8e)))) (q (q (q (w 0x78419d812f1646 0x119c2c088271066 0x2f742f2806304fe 0x2e407f84c90d92) (w 0x113c4a540638722 0xe74375812f84c2 0x119e66e8b9d0746 0x1afc0248047145d)) (q (w 0x160633d89b0808f 0x1b9400184571375 0x141c36786ad11e6 0x2afc23b86cf0dce) (w 0x2b3c17d40039272 0x4b46e146a385f2 0xe6c12086e48e47 0x9ac4904895867e))) (q (q (w 0x9dc0f148e3999e 0x17b424586c900b2 0x1c2c69b42778bd2 0x194e38686528917) (w 0x25a2482c1071add 0x1afc5eb491986ea 0x259e0748ea492cb 0x2f524b4c6d91d0d)) (q (w 0x130c64449938d72 0x150e3068542936b 0x120a17fc4c505fd 0xdd40b644838af2) (w 0x26ee0b38bb082db 0x39024edc6bf16cd 0x1aa414649e39ad2 0x13ae33984ea851b))))) (q (q (q (q (w 0x2fe2501c6c51ce9 0x3fc0b54a2f8c32 0x28c62fd87ba82d7 0x2b92276c6af09d9) (w 0x111c1804a498e1e 0x8260c182088603 0x30c20c7c5f9031d 0x1af470b45f98d76)) (q (w 0x2b8e3528c66959f 0xc8a572c6bd1745 0x1afc0e743238d6e 0xf0e1e18c0c839f) (w 0x39921b1cbb706c5 0x2de423346bb8d76 0x21846c4887488cf 0xa5c5df4af39176))) (q (q (w 0x764734836f0c42 0x5b46a8436f90d2 0x17d4434836f06f2 0x2d4e25382b09623) (w 0x36925b3c3cf19c5 0x133469a850b0c4e 0x10525b9c33b079e 0xf3c4ae8a610196)) (q (w 0x10561c1885507da 0x95631882550a41 0x2b0a22ac70f08a9 0x257626784d116f2) (w 0x189c3c04a618a76 0x2e1e1488cbe9587 0x191c2b783fb04ed 0xf6c56a4277894e)))) (q (q (q (w 0x2b567298cb48c8f 0xa043678e6b14c1 0x187a530c6b10962 0x10c41c78733048e) (w 0x12c4358828114c2 0x3052218c5d10b56 0x149c1c7873318de 0x2ff21c7c4b10852)) (q (w 0x8400e80170792 0x17d413b861f96d2 0x381420a85a90002 0x9bc74042778862) (w 0x215a530c6690bd6 0x1a9c5308645161a 0x9dc31886470d0a 0x129c00085f50962))) (q (q (w 0x9de21884150b52 0x147c49d86450539 0x187c1ed863104aa 0x9dc06086c9140e) (w 0x129c00085f50962 0x10c470284150b52 0x1c2436c8e1c84ab 0x1154287894284ef)) (q (w 0x3564105429d82ea 0x215c06e874502d2 0x1c3c14e420b961a 0x217410587c08c3f) (w 0x95413b84b11a22 0x2d9c42a420b8862 0x10c62e9892084ab 0x174e362896b1635)))))) (q (q (q (q (q (w 0x24ee1bf80b912d5 0x31c43678d391a2d 0x1cc204846912ba 0xf3c42a8bc919f2) (w 0x13a41c7853b099e 0x16ac25385f50962 0x2572105c0010416 0x16cc60a4b0d9cd6)) (q (w 0x42938733071e 0x412a8cfa871f 0x257212ac20b0962 0x166428f85279842) (w 0x39ac56a854b02d2 0x41c786cf0502 0x9542e884a70962 0x165a56ac6ed0d62))) (q (q (w 0x118c23283ed192e 0x191438489f50cca 0x1ac420a8ad5151a 0x42fa84b10992) (w 0x82e12a820b094e 0xac212ac99513e9 0x9bc2f544159932 0x9be360869713ee)) (q (w 0x1a0a231c5710ba5 0x3122cbcb491882 0x6340fe8241047e 0x31412289c8831b) (w 0xf6c180423f868a 0x17440da861b1bf2 0xf2c6f087ca8483 0x2e5445f45d38792)))) (q (q (q (w 0x141c373461b917a 0x82c43a49958da2 0x2e4c0fe4ad590e6 0x9ac2378a2e9693) (w 0x2afc62e858b151e 0x180c1f185ca96cf 0x3ec08287ce9713 0x2e5607182e09727)) (q (w 0x19ec17788951521 0x1e02177c2bd0576 0x275c55243e787ce 0x1b2c43349d78ad6) (w 0x11c42398c5c954b 0xbe417782f49747 0xbbe176800706b6 0x2e9e237846d18b9))) (q (q (w 0x1a7c1638a550471 0x99413585e094ab 0x360c2f3898c976f 0x2fc434c86a109fa) (w 0x286a2f3c57d01fe 0x265c67c498d8aca 0x17ec0e288e0932f 0xa5c10a48e18d5e)) (q (w 0x30f214bc1a71046 0x2a5a411c57d0202 0x31d435d4a1b8896 0x1b642bb87008d77) (w 0x10263038408952f 0x2c4e58986a11535 0x248a023c045008d 0x2eca5dfc9c91bee))))) (q (q (q (q (w 0x139439e4bb38e16 0x130c36385750a0a 0x2f561fe8e828e7b 0x10661ed84a10831) (w 0x241a39ec5a90e79 0x18da5ebc4bf0a7e 0x1706335866d0b82 0x19b65c783ed18a9)) (q (w 0xb0407180dd0e9d 0x249e34589268e9f 0x2be24cfc2c1133d 0x1c025c7c0fb098a) (w 0x18341f54bf9875e 0x25cc47a812487d7 0x37407187c700e6 0x36d439c8df2981b))) (q (q (w 0x1a0425984b50866 0x305606088b48e73 0x163c2a882b71899 0x2124429863f0bfa) (w 0x11b40974c1b9096 0x26541ce8cdd0b26 0x5846f383a30dd6 0x21144298b9d0682)) (q (w 0x2844a8412f8a6a 0x59c4808da70266 0x34e2099c0ff0e16 0x4bc4214c31894e) (w 0x21243fa88410266 0x2132099cc31109a 0x106a097cc31025e 0x38c45a884230812)))) (q (q (q (w 0x3f41c383e100fa 0x88c4274c4180b6 0x108c20d860d07da 0x741068b0098ab) (w 0x31541ef83d9109e 0x32645d9420d838a 0x1fd410688510c0e 0x2d141bf848b0e16)) (q (w 0x14d407280df0fbe 0x35244138167023e 0x3104618884d0e16 0x105a106c8490916) (w 0x39645ad441796a2 0x80442881bb04e2 0x1f125a2c0651916 0x24c45808b47032a))) (q (q (w 0x2eca620c1c503fe 0x210c62088510c0e 0x21141418291050e 0x2d14376805b1096) (w 0x213c5b584170266 0x2cc26080df13da 0x1cc6d588270fbe 0x2124032808500fa)) (q (w 0x105e3878e988167 0x5bc670854511d1 0x17d438784170c7e 0x163c09a88f2968b) (w 0x148e2a985231452 0x29fa471c55311c5 0xc446704a2986fe 0x209a188c709121e))))))) (q (q (q (q (q (q (w 0x2cc4464a5794ae 0x1c246744c419092 0x5c60b889ac98cf 0x30e24d6c6b70501) (w 0xffc25287df0942 0x13f44a984c5193e 0x1fa61cc7f509fe 0x1c3c731407f8342)) (q (w 0x29563468a5498df 0x100e20185671ba1 0x2fc462c868b07cd 0x1fd42b58631020e) (w 0x41c096840313a2 0x12a21f3c84d0d92 0x2ac47987d70a3e 0x100e42b81690682))) (q (q (w 0x37c350893f0fbd 0xf94559835301ca 0x23a42b78565157e 0x212442b84030a96) (w 0x7843ef44038416 0x2e7c557830301be 0x25bc254c0ff06ee 0x82c42484031086)) (q (w 0xf9e42683e71096 0x137a201c0ab0fad 0x18c421493f9a76 0x12a642681690952) (w 0x18fc083856b1879 0x21341f38b6b0952 0xd0473c43e783da 0xf9c42b88490d9e)))) (q (q (q (w 0x5c44498a5a8953 0x2dac31f81070a5e 0x21241f381ed0d92 0x2eaa449c4a91086) (w 0x41c1fe8c390832 0x106636488930c06 0x3fc0b3837702a1 0x27e4218583013e)) (q (w 0x3fc6bf825902d5 0x27c25580831a9e 0x1fd45038c030832 0x12a442183e70d92) (w 0x224c30185a91ab6 0x78456f87de813f 0xd4c18383030592 0x212c2a986c9157e))) (q (q (w 0x215c04f805b07ce 0x379c421409f81fe 0x5ae3fa827e82a3 0x27e07f809f104e) (w 0x8543b082511941 0x36e43028a130346 0x1fc599425983b2 0x96430580751426)) (q (w 0x76404f87f502d6 0x17f4031863e80eb 0x1c1a03ac075104e 0x1fe34c84af192e) (w 0x1d442186071405 0x274203ac09f0fea 0x191413b87091142 0x8e44fb89dc82d7))))) (q (q (q (q (w 0x16a4352814504b3 0x39aa0a2c6030ca2 0x15443838c4d0d9a 0x12c429784f10a96) (w 0x213403f81451092 0x19145fe816b07da 0x214c3fa86031a26 0x212c358809f0d92)) (q (w 0x1d603a884f0b52 0x1fe5e0869d17c5 0x112203ac075013e 0x1d20a2c6ed0e16) (w 0x6ca03ac09f0716 0xf6c6888e0d10aa 0x95204fc60d0a42 0x2fc20b5c3ed138a))) (q (q (w 0x184c61c42558a96 0x215c2be85e704ff 0x2cfa1f3c6cb01fe 0x2e7426885a5037e) (w 0x213c4138c551bb2 0x1034367852f004a 0x1f7c208860d0c26 0x1fd462b8c39193e)) (q (w 0x2144357884510a6 0x13f41f386cb00ea 0x2fc42578e1901fe 0x6fe42684c90c7e) (w 0x4b40b4886b1381 0xf9c36580ff037e 0x21320dfc4c90c7e 0x6fc2a5856b0a92)))) (q (q (q (w 0x342a0dfc4c90c7e 0x52c61c43e782ca 0x212c3658d0b060e 0x58c52a877f16de) (w 0x377442683e70fae 0x17ec6af882712ae 0x1fd407f81bf0bea 0x2a7a0a5c07510a2)) (q (w 0x209c407831b0a3e 0x1d442885fb1abe 0x2a141498682837f 0x34ec40742938b4a) (w 0x6fc2758293109e 0x1bd41a989211096 0x1b3c03a88510d5e 0x6fe0a5884900b6))) (q (q (w 0x333c2a581691381 0x213a149c05b1096 0x14f44078c0b0816 0xd04479851f0a56) (w 0x1bc4367884510a6 0x18f431d84a70526 0x52c4248851037e 0x154c6f341bf80ea)) (q (w 0x52c424805b1096 0x6fc342892c8637 0x21341a088f30a3e 0x6fe0a588490636) (w 0x5a40df88e919d9 0x21341a088f30a3e 0x4ca0dfc0ff0636 0x6fc42b814b05da)))))) (q (q (q (q (q (w 0xd042338592837f 0x98c2f0431b8a6a 0x2edc1d083e784be 0x184c52b440d8d5e) (w 0x1f5c2408341102e 0x1fec6208c6702b6 0x104642487090622 0x209c59680e50fb9)) (q (w 0x21240df84c10fea 0x2d4420d44198296 0x100a224ce3107c2 0x1f7c26c8d0902e6) (w 0x209c224841b166a 0x1fd41f68383193e 0x6fc25f886b0982 0x215a1c1c14b1092))) (q (q (w 0x5cc1a983110526 0x2ac0dd87d7061a 0x327c446884f0446 0x130435086930fea) (w 0x10641c184bf10d6 0x21240df807510a2 0x24fc42b430d8296 0x39408d80370622)) (q (w 0x23cc2088856806f 0x112428f8341191a 0x2cd408180371c62 0x6fc25e8075061a) (w 0x213201bc14b1092 0x215a186c0371bce 0xc342a9812f825e 0x21240df84bd1096)))) (q (q (q (w 0xde01b884d0296 0x14cc2c5844f0dc5 0xde47118bf08297 0xdc0b38842837f) (w 0xabc2558ae6861b 0x1b345008b6c8707 0x1c2c37d887f0552 0x152c2a988570d8a)) (q (w 0xc3401b88430fea 0x2c09b44038a6a 0x4de01b88430e16 0x52c373852306c5) (w 0xbb44228ba70d9e 0x162c03a88510d5e 0x209c0a281328823 0x100c20888570016))) (q (q (w 0xdc42182ed0a6a 0x15f409b400b861a 0xd8c09a82cc8267 0x215c5d386cf0dce) (w 0x163c2c589ff0266 0x214435782ed108a 0x2124297830d00ea 0x32ac005884b00b6)) (q (w 0x210c1bb800b1096 0x27dc6c1400b806e 0x21442fd81cc8267 0x284181413780ea) (w 0xddc07f88ff0772 0x122c240859c8143 0x13a431f870f0ae2 0x210c09b816f094e))))) (q (q (q (q (w 0x4de005884d006e 0x4dc42b8b45076d 0x213401b884300ea 0x1d44e641378016) (w 0xdc421800b109a 0x213401b8843168a 0x2d1433740758016 0x1c0c32589d10c6a)) (q (w 0x2ad42b487fd06f2 0x4dc4258a810db6 0x215c4b4886b0fea 0xdc421870f00ea) (w 0x31c2005c00b109a 0x17ec54785df0cfa 0xfb41fe8851038a 0x260449c86f7183a))) (q (q (w 0x2c42086b3108a 0x28c442840378d9e 0x307437883ed07fa 0x124a03ac00b1082) (w 0x289c2c5815f174e 0x1d4c3cd80750296 0x214c5c0803706c2 0x1b3c37386e3048e)) (q (w 0x2c42088490a5e 0x1d609d84d6806f 0x21340a2803710ad 0x32d201bc8271092) (w 0x1b3c1408c71071e 0x18fc25885530bf6 0x51442b80371096 0x213442086b310a6)))) (q (q (q (w 0xde424800b104e 0x212429781611835 0x1c6c4284137904e 0x51641385fb16d6) (w 0x1c720e6c15b0241 0xf5c0268777081a 0x73415b8cdd0c46 0x2e7442980ed016a)) (q (w 0x32c42188490a5e 0x31c46ec8316839b 0xd6423985d70cf6 0x2b3c17a88e105f6) (w 0x13442678a33039a 0x14bc359884310a6 0x2c42081c51092 0xbec61985de839b))) (q (q (w 0xb3634084af0cfa 0x88c2d2818f0175 0x28cc1e88b01168e 0xb3426884cf039a) (w 0x214c6088851038a 0x1b0c29784e9108a 0x209c42086b30afa 0x215c0a288490016)) (q (w 0x1c7205dc843026e 0x2bec05d413786b2 0xdc42188490a5e 0xd7c18c4037909a) (w 0x2cc10640bb8dae 0x215c264800b1082 0x4bc42140b3806e 0x7140c740b38166))))))))) (q (q (q (q (q (q (q (q (w 0x792097cdb5137a 0x214c097846f0a6a 0x2c0c35988e3108a 0x212c2a9814b199e) (w 0x1b3c005884100b6 0x12bc01d8850825f 0x210435982810a72 0x16c42586cf0016)) (q (w 0x230c0c68720828b 0x36d44de8433038a 0x1acc4718845028a 0x52c66789651606) (w 0x213c1ef86cf0aa6 0x16c4258523025e 0x209c429800b1082 0x4be01b884d0166))) (q (q (w 0x154c34984af158d 0x16a442580b30076 0x2dac23e885107be 0xdc09785f50bf6) (w 0xe1a01bc84d104e 0x59c480821d0146 0x17cc4218037010a 0x16c425800b1082)) (q (w 0x17cc42182ab109a 0x16c425800b1082 0xee01b8613109a 0x7ac1f083df0371) (w 0x336c4d1821d0bb2 0x214309800b0556 0x35dc42180370076 0x2104426805b1096)))) (q (q (q (w 0x308446b403b8016 0x3c417883f70d06 0x10c427a8281199e 0x4258855313ca) (w 0x1b3c00588410d66 0x213401d88490a5e 0x252c09a827c8147 0xc2c2c5846f06c2)) (q (w 0x163c0a5899318ba 0x279c123884510a6 0x1acc3678e790a5e 0x1d2059c00b1082) (w 0x214c6da82b708a6 0x14bc4f38247108a 0x2c42086cf1cf2 0x1d605985550a9e))) (q (q (w 0x164c0ad81011a15 0x210c1558669091a 0x1f5a059c037109a 0x199c66b828317d2) (w 0x184c05983910e22 0x24e431c89e70c4e 0x14bc051884b00ea 0x1bb401b803b1092)) (q (w 0x1c2c4cd403b909a 0xec6a5885680eb 0x15440a880a3806e 0x153418d40b3909a) (w 0x213442281611bce 0x2ce05188430166 0x5e2097c1610635 0x23c408084af1496))))) (q (q (q (q (w 0x215c01b858f02b6 0x2124426852f0076 0x4d6059884b00b6 0x26542c9846d0635) (w 0x21140a8c341028b 0x16c4248531026a 0x16e42680b31096 0x212c361827f006d)) (q (w 0x152c01d88570166 0x6845fd4179826a 0x8ac0bc875f00f6 0x210c66d82ab1a8a) (w 0xdc00587f500b6 0x2cc425803b10ae 0x1c1201bc1350a96 0xde42680370146))) (q (q (w 0x15a4670403b8622 0xec424820b1096 0xdc0b480370e12 0x16e0b480368077) (w 0x215c0058c851081 0x47a051c3410076 0x27440a7808f194e 0xdc2408e7d0b32)) (q (w 0x2122047c09d012e 0x204521808f1512 0x5743eb84ad11de 0x215c01b83410146) (w 0x16e421805b0076 0x3b43af802505dd 0x2c42086b310a6 0xff42848850811f)))) (q (q (q (w 0x15ac04784fd07da 0x212c01b800b1082 0x215c01b88490416 0xa4a047c8270076) (w 0x21041ad8037094e 0x215c02d808f0016 0x19b2005c8430076 0xee1ad81c50bf6)) (q (w 0x2c2a02dce931a55 0x31bc01b408f8db2 0x254240409d8016 0x2c387820b1092) (w 0x212a04ac09d006e 0x2c3878095136e 0x2e04e8b51006e 0x2344d480dd0f8d))) (q (q (w 0x2bc058814d012e 0x203404d83a906e2 0xd0c2378db4806f 0x112c54a88df0de6) (w 0x27ac26b86790966 0x14c42c586ad01ae 0x2565378a1c811b 0x20c04a82af0761)) (q (w 0xdc406809b091a 0x57c24687e30106 0x163c2c5887502b6 0x27645885310a92) (w 0x12ac01b80950761 0x20c406809b055e 0xe44606403782ce 0x20341df40958b06)))))) (q (q (q (q (q (w 0x59c55889a28137 0x26e406809b143a 0x184c4cc8cc50fa1 0x22ec155880d010a) (w 0x74c451852f0e16 0x26e04d870f1162 0x28e60f890505d5 0x2c66cf86af1829)) (q (w 0x2a8a059c1bd1691 0x5dc00541358ada 0x148439b8542829b 0x16a43008e80829f) (w 0x2aa20bcc6c10c8a 0x242a0c6c3b90712 0x2a0dcc53f0ac6 0x181c20a41cd943a))) (q (q (w 0x90c04441e5894e 0x114450440898c56 0x7142c08c2a83d7 0x15ac526420d86b6) (w 0x28740d682e08457 0x72121c37b06e2 0x2b3a13ec9b518f6 0xff402d427f838a)) (q (w 0x1a4c468405b8d8e 0x46c58942938d16 0xaf453b411b8d52 0x154c1408cb485df) (w 0xbc622c84d68503 0x28d2186c33316fd 0x14d451a43118a3e 0xdee2298c6c8633)))) (q (q (q (w 0x142c37583878b6a 0x19e406c84cf1bae 0xad42978e79146e 0xc42da8c6c8713) (w 0xea64918a1909ae 0x139c17d82650395 0x254a0e5c2b50d66 0x25021dbc6c30ae6)) (q (w 0x100e07383bf8a82 0x27ba085c10b0a05 0x27dc193440d856e 0xc4a193c23906fe) (w 0x262414b4313810a 0x10462328636852f 0x105630383fd1891 0x31220cc70f136d))) (q (q (w 0x1abc45a4449868e 0xaa4179444b8d62 0x114660288a285e7 0x1f467c840901e5) (w 0x105c1ee84350022 0xf762a08c6e81e7 0x5bc2cf8c871735 0x22ba232c4a70e1e)) (q (w 0x1192233c8bb0416 0x82c40640f381e6 0x151c4a144659012 0xa76387816f053a) (w 0x11be604820b1a29 0x22b438781750141 0x7401083c70792 0x2b8400540a1888e))))) (q (q (q (q (w 0x11f63878c86888f 0xc0a240c2c11975 0x11f202ac05500a6 0x31ba050c0a102de) (w 0x3cc14e80a10a7e 0x22d410588a88143 0x11f6603800a853b 0x11940878109086d)) (q (w 0x14432a410987ba 0x2dc48c880505e6 0x10d438782ab0c26 0xaa45bd81e680a3) (w 0x2bf41dc8303086e 0xddc028870f1a3a 0xf74084846502de 0x14607980a1082e))) (q (q (w 0x3fc6bf82a90761 0x179400540a186ee 0x3ce18e8a02816f 0x262a084c24505b9) (w 0x1ef4317410f852e 0x2d9a14bc44f0926 0xd2419a85230296 0xbce29a86cf11e6)) (q (w 0x2e5218ec7ef03cd 0xa9c47941ab8356 0x57c14b43b1957e 0x162c2d58247174e) (w 0xaac55a8a8b13ce 0x1a1447983b10652 0xddc181818305d6 0x14d40b3858f0016)))) (q (q (q (w 0x154c04d86d48763 0x2c4b683b10a96 0x8740d28b288763 0xaac30987d3010a) (w 0x113e733866a87bb 0x12021d8c0ff0761 0x445280e715be 0x26bc452448194ea)) (q (w 0x33fc17580010d26 0x204424080c102da 0x229449b80008903 0x184c244836f0626) (w 0x271a189c8110902 0xc742e9436f8c26 0xc4c4b688b0863b 0x1044576844e8627))) (q (q (w 0xebc1d58a1d097e 0x92447c8c931b9e 0x22943548cc313c6 0x1f3c60f8a750002) (w 0x40c07c83dd1162 0x20441608313020e 0x92600580510762 0xecc23d8c9919b1)) (q (w 0x301c0a38b048627 0x2044462814782ee 0x51e0c1814682ef 0x1f0c3b2862d0ea5) (w 0x17742ef84730c86 0x1b9c5c086770da2 0x234c71085350dd6 0x51c46a889f1a2e))))))) (q (q (q (q (q (q (w 0x188412e8af103a2 0xb040dd8183143a 0x51e1a6832902ee 0x2b0441286211b8d) (w 0x51e160834d028e 0x20940b68b111519 0xe43548a0e82ef 0x43c68b43ab915e)) (q (w 0x43e2fa88251aa2 0x43c73480c11519 0x25b445d410f82ee 0x51c1d5810f0002) (w 0x1634189410f80a2 0x1c2c6aa81779582 0x51c08786c506f2 0x2c16080510492))) (q (q (w 0xce019843c821f 0x82052cd290149 0x19ec6414147898e 0x10e02181968493) (w 0x16620cbc24905ad 0xc4e2b581130e46 0x265a0bdc31102f5 0x265418d4311894e)) (q (w 0xeae2a684b68637 0x107c2f68de30841 0x73e12f81ce8763 0x1c17c82ef05e9) (w 0x1ae40f743dd85da 0x276c73644118676 0xad417680070166 0xd144ec444f8326)))) (q (q (q (w 0xb5423dc2ed000e 0x12260808b7c8903 0x11ea249c6bf089d 0x104223dc0d101b2) (w 0x2b2c57b441186b6 0x2cf41948dbe8953 0x333462444ad8a5e 0x12546908e568967)) (q (w 0x2b2c20f44b7893e 0x5c69744c78802 0x14c02e83b089b3 0xec61a0882a80a7) (w 0x24a275c34110e9 0x24e05780ad049e 0x51a056c01d09b1 0x2fc1e341478596))) (q (q (w 0x93e26e8cef0a3a 0xb2e15a848105f5 0xb5a1e1c6730785 0xad410388f3027a) (w 0xd6c52342078682 0x10c635a84308903 0x4da26cc4b11265 0xf842ec413786aa)) (q (w 0x127c2b087728a13 0x148e55385a10b36 0x14ce26185751a81 0x1dca2a3c335151d) (w 0x39844c68545190e 0x192426e45638722 0x1636679800a8b03 0x2a2cec57d107d))))) (q (q (q (q (w 0x1a1c35487010efa 0xd4c09445a18d66 0x2fb427085130e02 0x35b42c183471646) (w 0x12f427f80ed0b42 0x2452094c5350d86 0x334c5f684e10a26 0x160c2d081290016)) (q (w 0x1b0c27f80ed1ada 0x20fc2ce870b097a 0x383c31487908253 0x3340698a6b0e32) (w 0x2a5437586790da2 0xad41a38dd70dce 0x1b9c33c88d88a27 0x167629a83470a26))) (q (q (w 0x6b441b8cfb12ed 0x287417483270312 0x14541e7859d0016 0x1a4c34a8bed09c6) (w 0x346467e87011072 0x1fc441d882d0e16 0x2fb2193c0cb0b06 0xc9c2cec6990db2)) (q (w 0xc9e1bf85830196 0x34042d0c5b10015 0x1c02193c7f1064e 0x1a1434385b18e16) (w 0x2962193c37f064e 0xd1c28986e708d6 0x56c0a6846b8d66 0xc9c2a5858f0b16)))) (q (q (q (w 0x20b429a81291066 0x4a641f87f11076 0x34fa193cc050b41 0x1fc419345d78202) (w 0x4a641f81291062 0x39ac37185b312b9 0x15f40df43278962 0x16c22ecc829037f)) (q (w 0x2a2d8c3790d8a 0x2cc419483471676 0x1a6c366895f0dce 0x13d22d8c5b10d0e) (w 0xb5c33c80d31ae6 0x257c1a382b30dce 0x152c4e580ff0016 0x1ac429a88290b62))) (q (q (w 0x20fc09485d91066 0x20d42b8883e8253 0x20fc386859f0252 0x1dca2d8c129106a) (w 0x1c3422e8483011e 0x20d410588330b62 0x20cc291883f0252 0x4a441a870d0416)) (q (w 0x101c486408f907e 0x20d4386837f1b1a 0x23c41885b10252 0x20d41c88e61107e) (w 0x82c418408f8252 0x82c2b188308253 0x120e20b870f1066 0x1b3c735838f0a4d)))))) (q (q (q (q (q (w 0xfe424445238a5e 0x149e3038d908913 0x324c3a18cd50f5d 0x135a2b1c00b02ce) (w 0x372c2b145b18b6a 0x158e2418835011e 0x27942588ba30a45 0x20d42b188330002)) (q (w 0x252a291c08f0906 0x28e4471814b17de 0x1bb441d882d1066 0x1b8c35686e7048e) (w 0xd8a2b1c08f0d9e 0x89a1b1c30b1b6a 0x20e467d85a50a8e 0x1e0c1b1854b0ec6))) (q (q (w 0x20b45fa87650b56 0x91c04786ad1076 0x89e291883109d2 0x20dc5b88b231889) (w 0x89c0a586290a96 0x1b9c29188310ac6 0x1b3c24188350dc6 0x57c2164227811e)) (q (w 0x2fbc13587530f36 0x2604490858f0b16 0x1b9c123883b0a9e 0x120c41a86e30d5a) (w 0x162a1b1c08f0d9e 0xd8c1138ba70aaa 0x14d40478483106a 0x273a113c483106a)))) (q (q (q (w 0x1bc468d83a107ce 0x5a42038cec86c7 0x10c41b43e7906a 0x2c04f80cb1646) (w 0x100c1df80630762 0x15144158e6f06ba 0x159441f8773157e 0x20b41f3854b0ae2)) (q (w 0x10e41a81691076 0x2d4a04fc3df15c5 0xec4544435d8c0e 0x101e105883287cf) (w 0x23aa162c2c50015 0xd045b1442d81da 0x15160828bdc8907 0x2a0cfc19f0015))) (q (q (w 0xb9c00542e385c6 0xbae175800a85cf 0x2a172c2e50015 0xd34005434b8696) (w 0x39e073800a869b 0x2a174c2e90015 0xb3c07542e185c2 0x37606e800a81d7)) (q (w 0x2a071c0e30015 0x1aa400540e981d2 0x158e353800a8a8f 0x2a0d2c1a50015) (w 0xb0c00542c18582 0x69e0d3800a8587 0x2a0d6c1ad0015 0x23ec00541b18362))))) (q (q (q (q (w 0x6ce16781b28bb3 0x2a0dbc2cf036d 0x283c00542df85be 0x1796468800a8bc3) (w 0x2a2f3cb050015 0x272c00545f3958a 0x182e566800a8c0b 0x2a310ca230015)) (q (w 0x2a6c005462d95fe 0x1946568800a8c7f 0x2a335cbe10015 0x35a4005466d9926) (w 0x1a4e483800a8cdf 0x2a230c4610015 0x224400546a79b52 0x1b5647c800a8d53))) (q (q (w 0x2a36bc95b0015 0x30d400545f18be2 0x74e0e9800a8db7 0x2a378ccd50015) (w 0xb3c61b46f7994a 0x1c16577800a8df7 0x2a391cc1f0015 0x2d0c005473794fa)) (q (w 0x1d563aa800a8ebf 0x2a11bc2370015 0x262c0054761929a 0x1d063a0800a8ec7) (w 0x2a3b2c93d0015 0x17c00547738f0a 0x1df6661800a80bf 0x2a146c28d0015)))) (q (q (q (w 0x2924005477f92ce 0x1446288800a8f07 0x2a070c0e10015 0x2564005478598d6) (w 0x1e6e6aa800a8f23 0x83a0b6c16d0015 0x2ba4005420f859e 0x306060800a8f7b)) (q (w 0x2a3e9cbd70015 0x249c00547d7933e 0x1f7e5ca800a8fbb 0x2a3a7c74f0015) (w 0x25400540a38146 0x27604e800a812b 0x2a058c0b10015 0x26c00547f59ace))) (q (q (w 0xde01b800a8137 0x2a149c2930015 0x6ac00542438486 0x46e08d800a8357) (w 0x2a1b7c36f0015 0x331c00544038806 0x2e256800a8ff7 0x26e204fc2cf013d)) (q (w 0x17242b182cf8312 0xfac21044ad8b8a 0x5d4253870f1286 0x5e60bc88b487d7) (w 0x294a3fec5a91711 0x83a04ac16f012a 0x2564308095056a 0x1bd418584771211)))))))) (q (q (q (q (q (q (q (w 0x14ec451420f8d9e 0x5bc4068aa08617 0x1c3c18586e70652 0x11ec0ff48058d9e) (w 0x20340f248259246 0x71445a880508ce 0x79604a883310c2 0x1a0426880cb0e6d)) (q (w 0x20340f289d305ee 0x119c4518d9f10c2 0x228c29d8329100a 0x1cdc0658af483cb) (w 0x201423388a3101a 0x9cc6a688b48e6f 0x1b3417b83b9038a 0xdf429d86e70cf6))) (q (q (w 0x5bc4068737039a 0x20cc4518d9f10c2 0x2014233870d012a 0x132c373427383ca) (w 0x2a443ca86d3078a 0x2f646fd81c30e42 0x324454a80d901a2 0x79413982b513a6)) (q (w 0x367c4308887116e 0x79604a88331146 0x32c45a82371a99 0x19e417d84d1038a) (w 0xc2c373867b0d9a 0x228c6cf8861101a 0x119c38680951066 0x8de0f28353100a)))) (q (q (q (w 0x36f4373879517a5 0x2a440e181c50da6 0x3445ec8dfb05f6 0x8dc15a8a9501b2) (w 0x367c4308887116e 0x25604a88331146 0x5bc04a83290769 0xd4c40284670e1a)) (q (w 0x5bc1da409583ca 0xd4c40284670e1a 0x2fac53841e583ca 0xca429d86e70cf2) (w 0x3b4451816f03ca 0x185408e4095812a 0x30143a041e58772 0x2034451816f012a))) (q (q (w 0x8de47988ba812b 0x144a139c0511161 0x11ac2c5430b8a6a 0x1b9c30e830b0aa2) (w 0xd1c17680070a6a 0x12f435285808617 0x132e3388a0a88d7 0x319a289c57d1321)) (q (w 0x2e42e945818ad2 0x56c240887a8c2b 0x33a42cc88d30e1e 0x219c2b084a70b02) (w 0x29e436d8e851bf2 0x37e440c84bd04fa 0x13846bc824e8903 0x206424086850d1e))))) (q (q (q (q (w 0x93e25e8df90ac2 0x2f4240cd790f99 0xfe4719868509c2 0x140c24a88711d16) (w 0x5bc52f40bd897a 0x8aa30ecc6910f6 0x3a14433861d01da 0x1a141ec8785093e)) (q (w 0x234a115c4bd1ba6 0xc02115c22b0b02 0x8ac05ec0bd049e 0x2f605e83d9036a) (w 0x8ae1ff8c5319a1 0x38c406f81850791 0x37c0c28436849f 0x374c342822b1c62))) (q (q (w 0xefc24f83d9097a 0x2b6400e422b817a 0x29ca180c3ff0a06 0x93c1e38cd10232) (w 0x38c411584bd04fa 0x46605e818501be 0x13741e381050601 0x37c0c281190d0a)) (q (w 0x8ac05e84bd1c62 0x2f40c283c68233 0x1a1413e84df07c2 0x8ac25e811909c2) (w 0x254c061851c817b 0x3a2c05e80210ac2 0x46427086850d0e 0x28da05ec4bd0456)))) (q (q (q (w 0xaac48b40c3868e 0x42c01041198e1e 0x42e05e85410a7e 0x136c20d8df50065) (w 0x138c1f084808067 0x42c05e88190066 0x159c50a8871094e 0x10f2115c4bd07f2)) (q (w 0x285425e803311ee 0x8ac202818507f2 0x129c08580bd0ace 0x1b9c20c84828067) (w 0xf247388b690d9e 0xcc00e8b85002e 0x14fc2a0810b094e 0xce25e80bd0a3e))) (q (q (w 0x24e455f852b1029 0x14f447940bd91e6 0x2d7a05ec341017a 0x2392085c2f70cfe) (w 0x2b6c57c83ed1572 0x13fa115c7090ad2 0x1bf2127c6c311ca 0x9f636186d90ae6)) (q (w 0xc0642f803310c1 0xa4e5f881070525 0xb9a1ffc1730ded 0xea2202c6850d2a) (w 0x1b3c29784d703d6 0x28645a683a88833 0x12060af8a6c8753 0x12d417d8ae500f1)))))) (q (q (q (q (q (w 0xb0440044838d02 0x71435e810a893f 0xd4c1c687ba8217 0x18c471d438d8216) (w 0x7144ea44b587b6 0x14bc04a88b089b7 0x24142f344dd8992 0x74c7158d0489bf)) (q (w 0x3022281c0e70be2 0x39c3e983e50ca6 0x10142878bf887cb 0xf1c2e184e1195e) (w 0x302428884bf07d2 0xf94352859d069e 0xd3e073880d039a 0x35743de8de50795))) (q (q (w 0x2034352834f1d42 0x170c3ee434f81ce 0x10d421f851117da 0xf9407386a5069e) (w 0x2f7a1a7c80d039a 0x1b9c45a80ed0cf6 0x269c28a86c10192 0x1a9c32488610b7e)) (q (w 0x1e4426084df1526 0x39c00980e1058a 0x14d419485031066 0x20340e683e51162) (w 0x1f1a009c6a50162 0x4c1a7877f1bca 0xa7c1d9401381ce 0xb0c1b982390e16)))) (q (q (q (w 0x4c17082e5035a 0x4e07386a5101a 0x1a9417286a11a79 0x147c34940c981ce) (w 0x3861948013046e 0x8dc29a8973195d 0x1a8426087bd0f8e 0xca400980e701c2)) (q (w 0x482009c8750192 0x4dc0cd40e191ea 0x8de39189048337 0x281419d8b731b7d) (w 0x3a54430434f8a5e 0xf9641982b30582 0x3a42202c67d0905 0x5e641985fb02f2))) (q (q (w 0x274a21fc5f50439 0x99e359826704d6 0x120e45d837f00e9 0x8a6114876f06d1) (w 0x32c17e80ed03c9 0x5e445a8a95038a 0xed414f8c990652 0xbb4406870b0772)) (q (w 0x5e6419837f0d66 0x20340a684831176 0x36bc3f141e59176 0x4840b481651162) (w 0x324194801301ce 0x34f2009c1b111ea 0x4e07380130fba 0x20cc0d386511c11))))) (q (q (q (q (w 0x13aa009c0e70026 0x6c447a40c98722 0x9b6141826c853f 0x253c04b897d15e5) (w 0x5841a987e31162 0xe8c1cd815b02ba 0x1fd447a826d0722 0x38ac0d380c901c6)) (q (w 0x38ac13642fd8be2 0x84a136c1a70be2 0x1f8a14cc2990eb2 0x203407682991b0e) (w 0x17c471580c90162 0xb0c15986d710c2 0x69c2b182fd05ce 0x26ac08e40b184da))) (q (q (w 0x32417e826d0162 0x23d2058c5f11c56 0x1ff445a426d8022 0xb9c07687c707ca) (w 0x158c058826d0fea 0x9b43fa82e7058a 0x1fd2136c29f0ac6 0x20c057811d012e)) (q (w 0xa443f181650956 0x20cc06483a30506 0x26a204bc26d0162 0x1fd2057c26d02b6) (w 0x2be04b80af1952 0x25c057815d0fc5 0x25c01b8874812f 0x279c5fb86e6815f)))) (q (q (q (w 0x153c2c984910d9e 0x274298815f0aaa 0x2764588887116e 0x4c04a88a30b56) (w 0x21d40f280af0fc6 0x27445d40b1812e 0xb040b6823712aa 0x25445185ab101a)) (q (w 0x1f8c009809710ea 0x59c0584013815e 0x25c43a801310c2 0x13415e80f48027) (w 0x17ec08589b105ea 0x1d5c5178735038a 0x1d40bc404d86b6 0x20340b3814d06fe))) (q (q (w 0x1b14079818c812f 0xdfc03a809710c2 0x21d4385880d02ce 0x25e0b7878280eb) (w 0xec42c785510635 0x222204ec833106a 0x2be4f68187193e 0x61c05784b7182d)) (q (w 0x27a058c9ed097e 0x2b204fc0b10c1a 0x247420f845f08fe 0x1a741ef86a50c22) (w 0x27b40c38c9f097e 0x2b204fc09f015e 0x27c337845d092e 0x27e4f684bf015e))))))) (w 0x147c69e80cb0185 0xf7c04f860b101e 0x13f 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,38387305941911552959955004),(2,17614035657403322253988199937570127876),(3,1491011),(4,14905446628856175190060),(5,3837377684225969913908),(6,1153061707910340784),(7,1805979735667294212),(9,125908443381812),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(25,15101255893),(27,963876432860856372),(28,139649050722388),(29,67103315660577396190797865),(33,959379981602652200),(35,47832446869511),(38,172881887584426622397416811697860119986217),(39,4686022498752313917487),(40,15101075639),(41,8560329701575210754183),(42,104465886683271),(45,1071984270166966487),(47,105563854209076),(49,127007888695361),(53,79792683055667943508590596),(55,468412297619251205),(58,140202094542912),(60,3173137230899041058820),(63,140203236450487),(68,3837377684773041152017),(69,4362469393),(70,314468810091798112895806922805),(71,106114147401768),(73,62871669612198455084646532),(74,1013427578131193942),(75,123708011462708),(77,963876434471469108),(78,4543789647589426179600261872680992),(79,1876181),(80,1040437629412630688),(81,9076829513045653504052),(82,68010194902612204447858742),(84,15100723345),(85,4362412049),(89,35667148849124362691092516),(91,1108002618603749428),(92,1573027),(93,571990141984759834),(94,314468810313168049529332179006),(96,127008962437172),(98,8523710524),(99,116561118134333),(110,10000425012),(112,87970863415382),(113,10000310324),(115,14295408692),(116,117107988668468),(117,954845044417790005),(132,490925348289355796),(133,3837386676580274069545),(134,9076843046387410395302),(135,12953509940),(136,11208491143),(140,129757473153193),(141,959349742952816692),(148,1013426475665907752),(150,1108009218089869462),(151,436898647113220161),(153,77077802650511429902631074),(154,1153061707440578720),(155,14352044306644888641580),(159,51130982113313),(162,29319956421396216265801760),(163,74357940935334443680751763),(164,123709756711120),(165,67076719624269),(166,1148524018724503604),(167,9445764402760879775782),(168,3579096242846217805856),(169,8523125425466923597956),(181,42540001948708884519904963103514484837),(184,12953239697),(187,5192928282310922377770136589713542),(189,7858781405290879688745),(190,572010485164728352),(191,71335183677961896652873934),(194,1335399),(195,15369674915),(199,463926289976598566),(203,486424497910882324),(205,2150183025642303247206571399487492),(206,10773348927599370608644),(207,95119098552372),(210,92919806599220),(211,125905424130100),(213,103365703934004),(214,125905692565556),(216,125905155432500),(217,774711505958502453),(218,127008694264004),(219,1026913085091250229),(220,1148541614736187585),(223,140202162528439),(228,468430989786751023),(229,17614360195764928077464281604348329988),(230,869298643609600052),(231,1182078347511094949242299233910569138758418471),(233,1008923427472744500),(238,134154714497157),(241,819750800968704134),(243,1035923583082487942),(244,1035927981128999046),(245,8187912261),(247,35665710034617308832768041),(248,118211795378312),(258,14647097636781151133702),(259,69823350890549),(260,8560329699926749085863),(261,15100207189),(262,4685968447310448222249),(263,2576158205553109893607253034418238),(264,631419546256333135290557579426),(273,56631627399206),(275,12953387048),(276,38085074315869460088864812),(277,631417430045672819607009550434),(279,127557644689544),(280,4353900032388126728239),(281,1008875592206434356),(282,50583239294995),(284,102266259734690),(287,69822679785517),(288,127008962781399),(289,8449478085501290446900),(292,59377990410291),(294,105016045478050),(295,9445881514501053538454),(298,118211594346591),(300,5172618633494152180603390147264674),(307,61026586763311),(311,631425288912419899384035377314),(312,140204176105638),(313,963876435411075158),(315,140203236532443),(317,127008962699430),(318,1153061708313092311),(319,4058752127205888040982),(320,2576158205553331286063534702215244),(326,117111143235636),(329,999917327058370612),(330,32038895664264827462058000),(331,4021840612566875078672),(334,1035951623716372582),(337,77378373736312819101745312),(339,869291495843684413),(344,9408884439714115485872),(347,53332018831392),(351,7248248883),(352,12282388532),(353,12550823988),(354,12013690932),(357,2393586793143911169884396038799364),(358,4990022472859870337451784288002086),(359,11073396786),(365,414364154623983636),(367,103914923008052),(368,103365100077108),(369,1098981675118133300),(370,1098981675118002228),(371,1098976176620339252),(372,9002857882567748780084),(373,1107989974219931700),(375,262463237633895815541051154436),(376,110016271425549869557055508),(377,572010485298946114),(378,34088551759894),(383,135254360244371),(384,1013409977488539702),(385,104465886920854),(386,116011228913830),(389,436896996302168104),(390,6174498869),(392,9445777924561254482056),(393,609134509523296185109586256005),(394,7248511027),(395,772460822341068900767429617575910729520143640027543683076),(396,454916892705333289),(398,532366811364724953549338869814),(400,4685932398172464201781),(401,69822218338743175975985174),(402,959380530956247174),(403,302089107283003952454703890501),(421,106115557187636),(422,106115557072948),(423,8560320627847918526517),(424,1008885487811174433),(427,572010483352567863),(430,140203236532400),(433,4504923413153946259097893146400535863167033376),(435,35737819324452),(437,106115690905654),(438,38085074311363111413989420),(439,106114483298356),(440,106115691282594),(441,1148524020670759074),(445,490947339595644932),(448,105015642783906),(449,106113610686599),(450,140200551743650),(451,490930295487635460),(452,436895897126101045),(454,633902377325937933076073472041),(455,6107619413),(458,3579091739246523310141),(459,2393537278867217863065048172249092),(463,1153045212618424485),(466,31435797989182994966487072),(468,3394583745771010883604),(469,531478088451285014),(472,105564391055400),(475,140202431144086),(477,436895896656183316),(478,80273342496835),(479,123709353992340),(480,262474421489161483201370275844),(481,2150145892881106406623418683408388),(482,531478637602889783),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(490,20937734520420380095639771244407504940),(491,1459221259950268420),(494,292185888093213519860820262916),(499,864783495955390504),(501,123708347261064),(504,4685909879623900274705),(505,74356059173766546995822742),(506,1468220762757849094),(507,1468229558850871302),(511,123704789999668),(513,123709353992244),(514,19608222563467932033285623397015142404),(515,1013427575177519144),(516,1049456374747553926),(517,67076987822125),(518,12396648917279913017360),(520,571992890495377449),(521,5704785973),(522,127008023117957),(523,15101255873),(524,38386973823950984403320852),(531,1148555359436914878),(533,67103315809224227145515142),(534,83019436843059),(535,35667148993257142550298631),(536,4685945929314257789010),(537,15053020595190753755202),(539,923326993851793540),(540,15034196180),(541,3959857188),(542,932334193106534532),(543,792726454156722281),(544,1108016365720846502),(545,986377388634980484),(546,4353918040736906272806),(547,9445602261083559821364),(548,8523710517),(549,15436791927),(550,53332018733109),(551,292185889642947211275721416745),(552,117661971955765),(554,15101313217),(556,1639370194458026028),(557,9003056068993060839629),(560,81922609545268),(561,9445881507351610359970),(562,123709421158563),(563,1144038014773264510),(565,8449599697538193727694),(567,8302016735550037934284),(570,38387453479846891496267846),(572,860288146155643045),(573,262468980252917933260457435157),(574,9408839382824301903924),(576,6510190609),(580,1761487),(581,17114456257),(583,436900847076106257),(585,32040371597466399528099881),(588,932341890627543176),(591,8486470663287281614900),(594,981902929958592674),(596,9076843046387410665607),(598,8707908163813707907122),(601,1044958823239434373),(602,134155788370125),(603,8302016733900568805522),(605,1153061707440644256),(611,9076843046387410567303),(613,554003234286264358),(617,14295523380),(620,53332153114692),(621,4685936901221664596009),(622,963876429371195477),(626,999917328870719671),(627,531458844581601302),(629,117660629778493),(630,58830784634918),(633,51682885550102),(636,572024230267854903),(638,122060220711062),(644,70126184003809825900249221),(645,50581561843748),(646,105015239254048),(649,17114521798),(651,67),(652,531458844850053158),(653,1148541614803255489),(656,15369609380),(657,106114147065896),(658,69825498669088),(659,130857387614374),(660,4415991295129868275898312370162379153385906182),(665,1126020867820282043),(668,572024229798355023),(673,140752857964720),(674,127008023158919),(675,16443416628),(676,53332622876737),(686,4021845122213212553269),(687,866596112242166784197556568142),(689,16443547700),(703,1148540514217754688),(704,140202833838295),(706,32947139744644019507281964),(708,77380661339775981498007756),(710,117110606135348),(712,5704704053),(715,20273120512623192439384296576933969970),(720,140200685879348),(723,89618654216292),(727,36876591420795475506642981),(728,4021845122214286106644),(731,3837377666631099293704),(734,468429892825489444),(736,77380034042376238828748972),(740,1062977070777794724),(743,21103644531929143198848045331077283846),(745,7932829615108083712054),(747,14429986964),(748,138003004563508),(749,7248551996),(752,1098981675453677620),(753,1148544913472413846),(754,9076897063189559279668),(758,1071984270166769830),(761,103363288014900),(764,468430991934496847),(770,17114259508),(773,117112082825268),(778,7932964723096904826934),(781,69521647351997886754103337),(783,15101288641),(784,1098976177224319028),(785,3689691126247949647876),(786,16616688747296235092697038377055305734),(790,9408663730892552978484),(791,1639370194458083372),(795,130307430383788),(799,1098976176351780916),(800,110621398517237324282839118),(801,1648386740299874350),(803,134155922612429),(804,1031444175731146949),(806,1153061709118496958),(807,9408884439714182652111),(810,1144045712428351662),(816,3837377684775725506565),(821,968378385771446324),(822,10738507828),(826,69825297104947),(849,727944410174865749708068012038),(852,9003038026551904075828),(853,15100993672),(861,144296839149656702550584573363150118862852),(874,117112082309172),(875,1031424930988851252),(884,7248453692),(887,1112516666678870180),(888,118208238608436),(892,4990044759106894469259077324824638),(893,116558232870965),(897,1153061708313116862),(898,1107986125392363572),(905,1751936540138848260),(906,53332018872340),(907,1769950938648330244),(908,1787965337157812228),(909,140203236565207),(910,1751958533056086060),(911,1823994134176776196),(912,1842008532686258180),(913,125906363392052),(914,81073589989720068),(915,3350793),(916,140203236565158),(917,135255031472307),(920,3318037),(921,7248502869),(924,172883050658922936315089959724831226650668),(926,70126220964855271566917800),(929,1310855),(930,139648111247486),(932,3350821),(933,7181353014),(934,3252519),(935,9076694401207132921908),(936,1035927981732978822),(937,1769972931565568044),(938,864760401983094836),(939,1783483730447679532),(941,1819512527466643500),(942,1842030525603495980),(943,1148518521434718260),(944,9408839381174766108724),(945,1031427681043161140),(946,135802303709236),(947,14794766178158820032578),(948,3187007),(953,89620130594868),(954,3689691127350883926025),(956,3219781),(957,262471398990104467996261335084),(958,117110606282804),(960,1099008066954502340),(963,3285319),(964,3318087),(966,14942340130748496445506),(967,14942268070955837972498),(969,2474746158441767312161170423955500),(971,140202833797313),(972,257522056647699677509469937670),(973,1148524020133584948),(974,3318097),(975,38085074315869460290175015),(976,1108003718115508390),(978,123615875171906914477318165),(979,3318111),(980,77077581330139682321072300),(981,391858251249393671),(982,80273342496875),(983,756685010740740136),(984,1026900988382969956),(985,954843394345042004),(986,864771401797632064),(989,4058752127206894788649),(992,1143994578694602878),(994,311994440469399473598249353220),(995,963850593599782998),(997,819735405523927094),(998,1035908187637710950),(999,1008886589873487968),(1000,869298093988085922),(1001,123709756710964),(1003,968374536339898420),(1006,116009483796532),(1007,103365099954228),(1013,6752310062980900307046),(1015,15503909011),(1017,30240126844950),(1018,963852242866847796),(1019,34088551882790),(1021,127008962355252),(1022,1099005318040682629),(1023,436900847075958805),(1025,572010484694786101),(1026,8301998720050741108822),(1027,60480052568102),(1029,32040297805993102333558828),(1033,6778691661),(1035,1148545463630962895),(1037,1148544912331382946),(1038,57181383336013),(1039,7248552027),(1040,454899300049428500),(1041,17114652887),(1042,2150192935207172841350569497231368),(1047,8449568160235771043890),(1054,105563250786368),(1059,3837377668281373466665),(1069,9076622340864584368191),(1070,15503990919),(1076,127556302217379),(1087,9445881521098123124919),(1090,114905475432513),(1095,140754602934455),(1098,67074571878445),(1099,12953346088),(1100,127558449938628),(1101,292763115588943889),(1102,15503482966),(1104,9445804950009323200717),(1116,127007553274052),(1121,468430991934283783),(1125,14905446623357811671084),(1133,51682885672982),(1134,59379802611780),(1136,463909248217456662),(1137,572022030372364335),(1138,1153061708313116883),(1139,1044953324808372359),(1142,144296838723723621971026709771024144056324),(1144,17114521810),(1145,8523579452),(1146,10134519894),(1150,7248289851),(1151,15100723336),(1153,4353927054535982620742),(1154,100615448461398),(1159,1153045213960839328),(1160,9445881510652762488994),(1161,82472499675200),(1165,140200014921878),(1167,127008023134358),(1169,30240126828564),(1170,81917643251765),(1172,968383332164452484),(1173,127557107744904),(1175,69826908110910),(1176,463926292795170823),(1178,572024229194113079),(1179,1035953273654026336),(1180,8523726910),(1181,140200551833772),(1186,7342335626572550955046),(1187,1143996227424780340),(1188,69827176415294),(1189,262470492037476332793191841836),(1192,140754602696880),(1199,1148524020133937302),(1200,1148541615004549255),(1201,127557107761288),(1202,51682885427219),(1205,1148522920622260386),(1208,954851638131720256),(1209,963858837386477632),(1210,1044941227764777096),(1212,15570641059),(1213,125909182636167),(1215,15101255878),(1217,116010759012502),(1218,56631627382820),(1219,7010483406423381401742),(1222,1153045214363558048),(1223,382843355278901268),(1225,69825297080375),(1230,14966071361),(1232,14429905059),(1234,8188076085),(1235,74357940935342691024519315),(1236,87970997764241),(1238,69824827506767),(1240,571992890495352870),(1241,59380138156052),(1245,12953510024),(1246,274854729019115366590001463342),(1247,130857387729111),(1249,3911173669917072728105),(1252,32989040255012),(1257,531458844581601318),(1258,571992890495377446),(1259,1153045214095057056),(1261,391843407506776071),(1263,9003056068993060544676),(1264,3837377660034230853670),(1266,572010484829167686),(1267,8523710556),(1268,3136266277794537988117),(1269,53332018872373),(1271,12396648917279309037584),(1272,77380034150470326601253037),(1273,1153052362061512877),(1274,9445804950009255952588),(1276,35737685065760),(1277,69822679752751),(1278,414377898519330836),(1279,5704917069),(1281,9408884439711967797410),(1282,50581897388052),(1283,135255434215631),(1286,81919790981188),(1288,17114259622),(1291,35667370430758767011749926),(1293,32040223973970916959363076),(1295,6174695484),(1296,50583239688252),(1298,252559716987521837668862312452),(1299,53332622876704),(1300,140203236507841),(1301,1148553160883396798),(1302,122606351818844),(1303,4095636594410358423596),(1305,468396903785209861),(1306,454914143926263849),(1307,50581561843732),(1309,1148553160883421371),(1310,8523260544995784310824),(1311,53332153114644),(1312,53332153114677),(1314,135254628819094),(1315,35738289086496),(1319,311992929939422362203222278210),(1320,113260906021007),(1326,9445746397715198877729),(1328,4990062093292194452270971035762856),(1329,8302025743298712887456),(1330,5839167508),(1331,5839167541),(1332,1153052362061488304),(1336,5704925204),(1341,118210789040275),(1343,1148544913472233662),(1345,1153061709118447799),(1347,8187977788),(1348,8523522108),(1350,1144039660952993897),(1352,2150098843603716459575852614696964),(1353,15034196175),(1354,32989040254996),(1355,1153061708849963198),(1356,4362584112),(1358,1153027620231045280),(1362,1112515566226948150),(1363,1153045214095073440),(1365,9076870067985174544455),(1366,1008923424519667808),(1367,10738647173),(1370,106115355779234),(1371,106114214707348),(1373,14832099388),(1374,114362497957957),(1375,8523595838),(1376,1148524020133937318),(1377,1099005318040944749),(1380,1035944471051419708),(1385,50583239622676),(1386,1013427578131185728),(1387,127558852305022),(1389,1148541614467629206),(1390,127008761372838),(1391,14295416965),(1394,3837386691972967055367),(1397,9445881521099733713007),(1402,5704744980),(1408,495452590638030889),(1411,9408947493955041632418),(1412,127008694124680),(1414,302087596125729434168235540558),(1415,633902378211985180450276958374),(1418,12953510054),(1419,127008693616775),(1420,959381083127947397),(1421,77380661402821425928437922),(1422,9445881521099733975103),(1423,77380661402821421431185430),(1424,9408663734191759048854),(1426,1769987775509184518),(1427,17282012711237326575327518455906025508),(1428,8560113498003617153156),(1429,8560316187477793742984),(1431,126459138875433),(1435,468400752277233669),(1436,454896551270432809),(1439,2150190453584585897409895756611588),(1440,35667370430758769427669033),(1443,463926292258414633),(1445,53332018855953),(1447,47832917008403),(1450,53332421550148),(1451,1026918033095172228),(1452,572010485097603104),(1453,140203236311206),(1454,35737148137504),(1455,3837386691973973729321),(1456,35667149065325183895003177),(1458,454893802491289620),(1463,572010484829167648),(1464,14899929223),(1465,70126146529278156947759125),(1466,38085074315869460290191404),(1467,6510092336),(1468,876636),(1472,753723),(1473,9408965508355497582782),(1474,1013431426489106595),(1475,35738288988177),(1477,1026879545892315177),(1478,140750441922748),(1479,140202833797267),(1480,30239858483222),(1481,1008924524165496928),(1483,6174416941),(1484,463926290647785513),(1486,6174548027),(1487,15100993684),(1488,1004420927289540672),(1489,8523472967),(1490,8302003196159423725700),(1491,8523489359),(1492,35667149065323536439697440),(1494,3837377684772437008389),(1495,860252403705200678),(1496,12282232968),(1497,9408884439712974512304),(1498,968378385771675814),(1500,2576128490155799620174094575067180),(1501,14429986952),(1502,292763115857453076),(1503,32038969437732522441342982),(1504,140203236540631),(1505,4353900032388327727111),(1506,454892702778163205),(1507,1044943978355630216),(1508,125909182496964),(1509,69823350923296),(1510,9408947481311798935702),(1511,1004420926618452022),(1512,108312969494662),(1514,1044962121573073041),(1516,29140413947945),(1517,73753035317191151109456005),(1518,127008023158934),(1521,127008023134391),(1522,4362469408),(1523,3837386693623241170985),(1525,10738647061),(1526,9003020034147855515796),(1528,122060220809399),(1529,531458295094239270),(1530,269902968788186869195566759980),(1534,140203236565190),(1535,17047404663),(1536,14905446628855839596585),(1538,696373),(1543,9408947493957323702462),(1544,1148544913472413864),(1545,118211594346631),(1548,1148555359436914881),(1553,6510329888),(1554,633902378211985201893505482950),(1555,8188076097),(1556,122408425186410819356295234),(1558,1004420928631717972),(1559,8523620417),(1560,2089185),(1565,14966317166),(1566,127008492937366),(1567,8560316187477793636484),(1569,609136625549358428175966994566),(1571,14647106643980540108804),(1572,127557309087877),(1573,8560316187478465282246),(1575,3837386668332997222436),(1576,35737685008401),(1579,122060220588167),(1581,47832447107091),(1582,8523726942),(1583,9445881521099733713071),(1584,311992929939422362203423604802),(1585,123709958094993),(1586,1107986124788383891),(1587,140202833854684),(1592,67075914219597),(1593,4353895506245625200687),(1594,463906499438460975),(1595,14429618321),(1596,954863736451006548),(1598,140202431144134),(1599,1148553160413692102),(1600,5172623582532897584992720542728230),(1603,140752589545632),(1605,463901001410486280),(1606,1035950524204638342),(1607,756685010942066728),(1608,463904850171043881),(1610,92369111253032),(1612,1148544911525945506),(1613,135255031472338),(1614,1044961020786016365),(1615,116009349562505),(1617,15503909074),(1620,1187975),(1622,454889953395261476),(1623,10738630791),(1625,572008833883758630),(1627,1044942874816946247),(1628,14315123789751604518916),(1630,17181712591),(1632,12885778485),(1636,122105418783585388640698400),(1637,12684615777),(1640,1108003720128938134),(1646,50581897322528),(1647,140752589668512),(1650,122060220833975),(1651,46733606690866),(1652,140752589668572),(1653,34088551882774),(1656,6510256195),(1658,97311141642300),(1659,4501537032622733451317),(1660,127558449922184),(1661,126459139391593),(1662,1153061707239112879),(1664,3691421716),(1665,5704802357),(1667,1153061708313141438),(1670,35737685082132),(1671,35737819324436),(1672,15369773189),(1673,1148545463832297679),(1675,1144040760464621673),(1677,53330676531260),(1678,12282232967),(1679,4362584096),(1681,17114521813),(1682,81917978796085),(1683,46733606707253),(1684,123709823770784),(1686,124807321936022),(1688,1153061707440578750),(1689,38387232159450402621153321),(1690,59379802447925),(1697,1040449725516660871),(1699,120960574365829),(1702,9445881521099197178046),(1704,1144040764491153513),(1705,9408852905719624155286),(1707,1108003719927685270),(1708,10067542161),(1710,1098995421161300116),(1712,1182071540035946371522012016151145408788529192),(1713,292768063391268881),(1714,69825297129527),(1720,124809201172684),(1725,135252212474006),(1726,35738289143825),(1727,127005875339414),(1732,571992890830938160),(1733,17047142519),(1734,1153061706366836926),(1735,9999671349),(1737,1153045214564843713),(1740,35737685082148),(1741,999887088542466111),(1743,14362787959),(1744,8264965586775809491040),(1747,1148524020133838998),(1750,382836208453361669),(1751,436884902009708561),(1752,20272877106370138091793196425368715270),(1753,747666814557536356),(1755,53330676531248),(1757,1148541612991152304),(1759,53332018757692),(1760,119859586490514),(1762,123155436830816),(1763,12752183462),(1764,927845989125062799),(1765,8523620405),(1766,67076383744045),(1770,1035953270835454006),(1771,50581092057133),(1773,32989308690452),(1775,4686004449718382747689),(1777,1076480171736342663),(1779,6510329921),(1780,9408965512754617655486),(1781,1148541614467629239),(1782,9261373532570748764310),(1783,631423777755100336306609701014),(1784,1153045212618539184),(1787,32038969464754120205443078),(1788,127008694296791),(1789,454896551404675113),(1790,55528894382085),(1791,2576128491667288936085707345477676),(1792,4353895502397200211990),(1794,15503483006),(1797,73752334192277772777603220),(1798,9371990951015598104741),(1800,1008926177124515936),(1801,864791188107345973),(1802,14905446628855638204448),(1804,122060220588179),(1805,454892702778335252),(1807,633902377916810261919564226722),(1808,17047535735),(1811,454899300049502253),(1812,119687567288493311217205314),(1814,50583239622709),(1815,5704745013),(1816,14765695109),(1818,122106193731488467680346156),(1819,67294560868462422296364261772089245700),(1820,2150150837085366486082543937691669),(1822,9003002016997144002708),(1825,114362498449553),(1826,127557309071505),(1827,9076870068535266394247),(1828,1153027620231053457),(1829,1436706559140151340),(1830,14429716615),(1831,9999917138),(1832,51130847756321),(1833,139645896450142),(1834,1035953271506542656),(1837,4686022498754864095279),(1838,1013427027099844741),(1839,10738630803),(1843,14631444613),(1845,67076048461901),(1847,9371765736939972976680),(1848,1148541614467727558),(1849,12282282047),(1852,67076719550524),(1855,134702926586022),(1858,123709488275639),(1864,1026938374059794518),(1867,463901001746030614),(1870,140203236565127),(1873,6510329873),(1875,15905554492),(1876,963875880353570880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1722056c691181d 0x1c2c62f40af9d4e 0x30e1b986fe8163 0x20ac0b0882d0139) (w 0x160c29a809d906a 0x3ce2a982f28193 0x39403680990125 0x10d43f8832502e6)) (q (w 0x5cc093806d893a 0x1dc64a81208127 0x1b60b9806d0126 0x2ee2049c7091a61) (w 0x20fc479853d0a56 0xe7414783530126 0x20ac1d8815d0116 0x89c234882d1076))) (q (q (w 0x10a036c06d0faa 0x322021c06d0b06 0x89c415406d8722 0x20d4274806d0133) (w 0x348c419406d8086 0x1bd2064c83f00da 0x372c06440f584ce 0x20fa064c043106a)) (q (w 0x14d41d888f31a46 0x1b44198043106a 0x1b441980e70bae 0x11b46f340438192) (w 0x1b9c3688593025e 0x166470c84b680db 0x4b40b4856b1936 0x2afc73786cb020e)))) (q (q (q (w 0x20c43f8820b1066 0x2522064c6ed0086 0x20d473c852f072a 0x10c41886cf0192) (w 0x10c2a488308193 0x5b6291882a825f 0x32602188310192 0x324047812f1055)) (q (w 0x3242c0883e825f 0x20d4203812f106a 0x3260218831025e 0x310a097c23d1391) (w 0x66363801914f6 0x12a20b7ce671891 0x5bc3d784c71bc6 0x1b1c30185a90032))) (q (q (w 0x1cf200cc3fd137e 0x6600c83fd0c06 0x5be021853b1061 0x58c0658c770fa9) (w 0x1e8c2ad82b709ae 0x1d4c212842908a6 0x2e74274883b0b0a 0x10c41882271056)) (q (w 0x91c113882b1cb6 0x1b3c0b786e713ce 0x20e435a80c90b56 0xf9c41840198032) (w 0x12920b1c2270086 0xd420f842308b6 0x130c34e868b0b96 0x5be3f8860d07c6))))) (q (q (q (q (w 0x13140b78b710795 0x23c4064854b0fe2 0x27200cc019107e 0x20d42a9852f011e) (w 0x6441980c90416 0x4a200cc0431062 0x12c273408f8086 0x19ec6eb404b93a6)) (q (w 0xcb44fd8d608193 0x39bc1ab83a1067a 0x1bb4416883b1052 0x20c451385550a4a) (w 0x10e2094c1610086 0x5be2c180190086 0x2c320bcca0d05d1 0x23c41a418d8962))) (q (q (w 0x2aec00c408f82de 0x64384883e8033 0x7960b788350762 0x6441f81690975) (w 0x23c419816f106a 0x20c429181e50762 0x128410440198086 0x2f042bc869d1ae2)) (q (w 0xff46088c7d16b6 0x323c61f408f8c0e 0x5be00c804305fe 0xcec69a855d1b7d) (w 0x82c04e41e58a5e 0x20c429d84e90722 0x10c418816d0086 0x13543408ce6813b)))) (q (q (q (w 0xff420a816e846f 0x642fa8cfb0d8e 0x20a20b7c09d1066 0xec43738107163e) (w 0x3b404e88330d86 0x147c2d286af0456 0x3044674883919f6 0x89c0b1883f0ad2)) (q (w 0x2744198019106e 0x164c24f8128844f 0x23c4080883f123e 0x27441984cf095e) (w 0x58402188310a62 0x20fc61483628253 0x1abc4818639049e 0x13f41f683fd1072))) (q (q (w 0x152c246816f0202 0x20b441d85490b26 0x2744198019106e 0x58402188310a62) (w 0x4a41e88227106a 0x10c4188019106e 0x20d42268227106a 0x5b40218831044e)) (q (w 0x20fa0b6c0431062 0x20c438483411512 0x5b604c816d0086 0x15242c986d118c1) (w 0xf440b183410dce 0x14c40b0844d0252 0x20ec04c816d106a 0x20c400c8837105a)))))) (q (q (q (q (q (w 0x25fa00cc09d0086 0x32c686404387fa 0x39c16086a88133 0xd8435c80f4813b) (w 0x18ec2ac847481eb 0x181c02d4129974e 0x58e3b1801880b7 0xc820b6c2b5059d)) (q (w 0x8fc71a416f86b6 0x82c430422786c2 0x39c2115c86310be 0x35c11b424f87fa) (w 0x99e03a88ba846f 0x484093811b11e9 0x26c748411b81ce 0x1554247426d8026))) (q (q (w 0x14944fd8b26851f 0x1a0c177815f195a 0x641478739078a 0xdc04d88610fc6) (w 0x43c12385ad0b6a 0x145c36788f313ce 0xf4c40e84dd116e 0x4c459826d0016)) (q (w 0x23cc194858c806f 0x99c35680371146 0xde29a81670722 0x22c44b9811b1009) (w 0xde1c88267006e 0x6204dc0e30bad 0x23cc462411b843a 0x26e04d8036843b)))) (q (q (q (w 0x1f3a136cab50771 0xdc04d84170de2 0x1a7c172409b82ce 0x69c00c42998d12) (w 0x26c0b38e4c834f 0x61440c409b806e 0x59c0a6808f053f 0x12041478738811f)) (q (w 0x1eb40118b970e2a 0x14d406584610f82 0x23c0b385d70de2 0x145c03e80730106) (w 0x23e04d86b3006e 0x1bc41e68add0f99 0x1f4039809b82ce 0x23c1008c8b0376))) (q (q (w 0x23e00c8065006e 0x1fbc1fe83cd1885 0xb14173428f8d8e 0x1f342b182cf81ba) (w 0x1f4039828f19f6 0xbbe00c85fb0bea 0x1cc14781e90135 0xd400c85fb0bea)) (q (w 0xdc176808f05de 0x175c06e85d2806b 0x23e039807d0ff2 0x1f5c33583750639) (w 0x1cc04789a1020e 0xd601b803500fa 0x54a047c34d0355 0x2eec01b409b913a))))) (q (q (q (q (w 0x6c43ef4035806a 0xd40428bba82a7 0x41c3824035806e 0x38c03e8122806f) (w 0x6c601681fa8357 0x1ec43d985fd0001 0x1634147ccaf03d3 0x6b40478035058a)) (q (w 0x1f440cf801902ce 0xa3c3be82e10302 0xd40b3801916ae 0xaac3e8428f85c2) (w 0xbbe1708181033e 0xed432f865d0b89 0x6b412183c70fa2 0x59c1478caf0ac6))) (q (q (w 0xb840c082ef0532 0x22ba121c1671cbe 0x4452828f81e6 0x196432e8a6119f6) (w 0xd428b86630cbe 0x3fc1468167076a 0xfc1b887d1023a 0x90c04781530be6)) (q (w 0xbbc14c876502ce 0x168201fc2e10302 0x25c01f82e10302 0x119201fc2e10302) (w 0xd4274809709a6 0x54e702829e811f 0x9b2121c4d31011 0x42fe877306e2)))) (q (q (q (w 0x6443482a284db 0xd4000826d0bea 0x59c01f834b069a 0x7341b88a9c84db) (w 0xd340b3826d0486 0x27c45241cd807e 0xa36665803e84db 0x403d81a5087d)) (q (w 0x2adc38588af0e8a 0xeb4047803503a6 0x12b20e9c03f039a 0x16a433d83cf1d4e) (w 0x2a3468b8e79099e 0x17d401a84b10652 0x74c01f81cd0e16 0x14d401a8001051a))) (q (q (w 0x74c38588ae83a7 0x7320e9c28d039a 0x1b543a242998e16 0xfc0e683af0242) (w 0xa3426480390fba 0x38f20e9c29903a6 0x231436786e70a3e 0x7341d783290e16)) (q (w 0x74c2a3803f1022 0x1c2c10e428d811e 0x74c14688a50a76 0xfc194808f039a) (w 0x23e04f88bc807f 0x1d0a04bc185012d 0x17ec00041cd82ce 0x87600c803503a7))))))) (q (q (q (q (q (q (w 0x22940b3814d051d 0x39c01a8517043a 0x25e04b8185007e 0x184c4ba82df0fa1) (w 0x21401f836f0556 0xfa04bc185012e 0x87601a84b11c9e 0x5f2038c0710031)) (q (w 0x5343f088af02be 0x229429a81670706 0x118412188a910ba 0xfc0738035043a) (w 0x27c4324035812e 0x25e1a385da807f 0x5363e589a10ba5 0x26a0bec2190031))) (q (q (w 0x2efa04dc4e90fde 0x1a5c60c42198166 0x28a210ec5790c9e 0x363470842438afa) (w 0x204464c8a691766 0x1b041bf86ff0db2 0xa36303870b0c8a 0x274a147c0ad1781)) (q (w 0x143453441cf839e 0x41c31642998dfe 0x15ec2ba8e108547 0xb8623b8a2e85bf) (w 0x1f82177c1610f9d 0x3472179c7e30416 0x82c3fa42fd82b6 0x38c06e84610c2a)))) (q (q (q (w 0xe4417e8b9f05da 0x1dc0b0835085fb 0xbf40ad80e3023a 0x26a43f242ff81fe) (w 0xbf40ad80ff02ba 0x37465482ee8637 0xbf40ae87e50636 0x390a177c16105fe)) (q (w 0x227414f42fd8956 0xc6e27482ff878e 0x192c2cf83a70b81 0x146c5c2856d0126) (w 0x1c3c1ec83c7045a 0x61c1e3431d894e 0x1f2c2278034864b 0x46400c85fd00a2))) (q (q (w 0x1adc19287b10c6e 0x8b43d6831d0f82 0xf6418d87c7078e 0x1eca08cc3c70172) (w 0xc6c3e381190416 0x1f3c1e784d88233 0x46617f87b30232 0x8b614f860912f1)) (q (w 0x642fe8347108d 0x134c1e787b1045a 0x216a116c3c70232 0x61c08c42ff8d96) (w 0x6208cc3c7045a 0x4045e641878c26 0x1b74299422d8d86 0xb7e2b582de8637))))) (q (q (q (q (w 0x377a18ec0d70069 0xdf405843258d72 0xcb635b88e28163 0xfca050c1670141) (w 0x1acc025434b9af6 0xd3630b85848097 0x26f202fc03500bd 0x185c5fa43618c32)) (q (w 0x65e19d819686c7 0xc4a027c6cf009d 0xfbc09443138d96 0x160c880048253) (w 0xb3203cc51700f1 0xa8400c42cd8ce6 0xa9615280188543 0x620d0c1a10031))) (q (q (w 0xaac00c419f833e 0xdbe30780188557 0x621b8c6090031 0xa6c00c42ad855a) (w 0x20604080188537 0x62042c0850031 0x69400c407b80f6 0x7460e88018834b)) (q (w 0x620eac1d50031 0x76400c41db83b6 0x68e0d1801883b3 0x620d4c1a90031) (w 0x85400c41d783ae 0x84e1098018842b 0x6210dc21b0031 0x7b40f14019842e)))) (q (q (q (w 0x79e0f681e683c7 0x6da0d9c1ed0365 0x1adc14041b783da 0x13615d804c83db) (w 0x139210bc9e70f81 0x18e413c81e31876 0x1b1c2f785e90f82 0xf241e6827997fa)) (q (w 0x1402140c60d0796 0xf2c1e486cb120a 0x91c1a6437389d2 0x39e413583758dc6) (w 0x2afc0a589930a5e 0x1b3c2a582df18ba 0x39e40a5837485bf 0x9ac20b8e110a5e))) (q (q (w 0x317455f89930f6a 0x10f422184371aca 0x1a1416643758d9e 0x189c1b185c518e2) (w 0x14e42a786e3048e 0x1b3c2d5852f1cf2 0x1f2c0e282df06ea 0x16ac1e683bd06e6)) (q (w 0x226470882810f9a 0x110c08c83c90c1a 0x27c3d98437087a 0xd8e313831485bf) (w 0x7142b182fb0b8a 0x139407687cb1d2e 0x1f04361857d0a0a 0x2264708852f05be)))))) (q (q (q (q (q (w 0x1f34357809f0f66 0xf2408c83cd0502 0x10f422184370796 0x69c2e542818c1a) (w 0xdce60282df8ac6 0xb7a1bac3cd0232 0x5fc3138119012e 0x10f41e683750f66)) (q (w 0x1f3a0bfc60d0886 0xf24140817f12fe 0x464306837282ff 0x27c3d94281879a) (w 0x9e43e642818502 0xf340bf82810bf6 0x5fe30683cb0792 0x172c2e282570365))) (q (q (w 0xa061a787b484f3 0x2f1a1b9c085083d 0xdca1bac1870102 0xf2408c837d830e) (w 0x21e404f88728707 0x21640eb87b4872b 0xa7c1b88214874f 0x8a1d6c1810306)) (q (w 0xdd424687cf1696 0x1ec4042841d1792 0xf2408c85f50bee 0x36621bac7b3075a) (w 0x1b0463f42498492 0x182c0db837c875b 0x6dc1c143af813e 0x1ed41558374836f)))) (q (q (q (w 0x1f1c00085fb069e 0x1ecc0db817f0c1a 0x4641e583c9075e 0x69c0e987c6836f) (w 0x8b43e3437582fe 0x1ec42fb822d8002 0xebc3d981b706ea 0xeb43e683cb0232)) (q (w 0x8b20dbc3cd0792 0x1ec2116c3c90796 0x17d42fb85fb05be 0xeb43e68119045a) (w 0x30a116c3cd0792 0x1a1c319865b0cae 0x1724377841d0f6a 0x1ec4042834f0b96))) (q (q (w 0x4642fa85f70bf6 0xf341e483ad0f9a 0x174a061c22d036e 0x5fc1c187b11386) (w 0x8b406180010f8e 0xf241d687cd0f5a 0x1c2c5c640c3879a 0xcec3e587b506f2)) (q (w 0x17dc0bd8b990652 0x27c3d8860b06fa 0xeb43e680c30f66 0xf241e583cd0232) (w 0x6de1bc8b8c8187 0x1b143858379161d 0xb7e44b80b8845b 0x46416f83c906f9))))) (q (q (q (q (w 0x17f404f87b085bf 0xdf613a81e286eb 0xdd41d7c34702f5 0xdd616f809f0f62) (w 0x138a1d8c2c10ef9 0xd407380b90796 0xdd608c83750a8e 0xe0e01a80b90705)) (q (w 0x1f1c01a80b91749 0xe0c1ba85ab03d2 0xbf41f88022876b 0x1f3c06187c10c2a) (w 0x16ac0f487c7076a 0x2e41e483750232 0x8e01a87b50706 0x1f343138bfd042d))) (q (q (w 0x14bc2fa85fb0b8a 0x11bc3e387cf0002 0x8c3d8856302fe 0x10dc221843d0706) (w 0x46401a80b90792 0x8e1ba87b3079a 0x8c1ba82810f65 0x1f042d380c28173)) (q (w 0x1d5c62387c68187 0x364068817f0596 0x10640c08189064a 0x189c05085c90f96) (w 0x279c19483450666 0x2e406186ad11e6 0xef42fa85fb0f9a 0x1ec401181190f5a)))) (q (q (q (w 0x2861ba87b30a5e 0x169c3008c9d13cd 0x5fc0c08185053e 0x14bc05080010f8e) (w 0x1ec41ba87b30232 0x60c13d829e8143 0x1f3c10587c702fe 0xdd43d987b10142)) (q (w 0x4640da829e8143 0x2842d581e90f8e 0x7a43e38ba506ea 0x2e61ba80a10b56) (w 0xb2c022c04500f1 0x142c0a686b3104a 0x14bc4fe80d901a2 0x7a43e380b90f9e))) (q (q (w 0x2842d585fd0326 0x8c1ba87b30f5a 0xf242f4402385be 0x1f041e6864515ae) (w 0x19fc37085b880f3 0x1e2050c2d905ba 0x147c51b407986e2 0x30e35285cc8173)) (q (w 0xb543cc8681085d 0x1e636080788233 0x293a0a6c1510b1d 0x1f020a8c81f13ce) (w 0x2140be407980f2 0x60636587a082ff 0x8e20c1c1d70045 0x34d20c2c2a50536)))))))) (q (q (q (q (q (q (q (w 0x4428441b58a5e 0x2140c384208023 0x85e0ec8ac083d3 0x8a140c07b1cb9) (w 0x1be214fcbb100aa 0xc0c18483530d3e 0x1b240ec832301da 0x2ec403880228597)) (q (w 0x6860d0821285bf 0x8a17ec0810249 0x5ea07bc0fd01ee 0x79a191c5fd0676) (w 0x2bac403437598ae 0x369c4af81bb0d36 0x2fb21c1c3790d8a 0x1a6c36c895f022e))) (q (q (w 0x8ca1dac6870d32 0x2ebc5c143bd8dda 0x1eec5af86390cfe 0x17b21e2c1c50d7a) (w 0x86a1e3c40103b6 0xe8c556828303ae 0x20440088b290246 0x75c6d343c9810a)) (q (w 0xaac4a843cd8206 0x21448943d38e16 0x6ce70681b287b3 0x2ca40eb8aad0245) (w 0x2f8c0ec898287bf 0xb1c0c243e5820e 0x24aa0c0c1810436 0x32ca1edc3db0c1a)))) (q (q (q (w 0xee0e2803b0a96 0x35f21f3c4c51251 0x1c455643ef8672 0x5f21f8c121024a) (w 0x86a1f9c11b0ea2 0x1006181830908f2 0xb1c18181d10471 0x46a203cb2112d6)) (q (w 0x151c04e4415854a 0x3fc04f88bd0646 0x44528d3310c6 0x56c1a083c8813b) (w 0x3fc452818707e2 0x13a42e88001013a 0x12ac1a88d1e8793 0x2140c3822f13ea))) (q (q (w 0xd6c27c863904da 0x1c4404e83c910c6 0x229436786ed0722 0x2ab4093409d8002) (w 0x44528085039a 0xd4604e887702ce 0xf2610d801107bd 0x22f21efc0851375)) (q (w 0x4452809f075e 0x27443b803506a2 0x218c5cc808e813b 0x4a429d818c86a3) (w 0x22942fb86cf071e 0x174404e8937013e 0x4a60d386d6813b 0x7644458e730641))))) (q (q (q (q (w 0x3fc184418d917e 0x22fc0ec86c90582 0x76458a43af813a 0x63443b88bf07e3) (w 0x31920c6c09d075e 0x1c403d802301f2 0xc841bb8876875f 0xc241a982c10833)) (q (w 0x22fc364888b0606 0x405b88a4883b 0x204406088bd0bfa 0x27445f818d0d92) (w 0x107e05587e4816f 0x4740b3816510ee 0x7840ff8aad00ca 0x22fc07f841d0376))) (q (q (w 0x229405b8193013a 0x6360c685fd0002 0xb243e781af0ff9 0x35fc0c688bd0d1a) (w 0x22fc07f841d03c2 0xd4c20c418d813a 0x222c07f818d060e 0x2dc04e88bf0d92)) (q (w 0xccc5a78db0816f 0xad4367899306be 0x1d741a0804e831b 0x155c2cb84330576) (w 0x21dc1ad8935112a 0x16ac460888b006a 0x26b43678e6b013a 0x2dc431826d0962)))) (q (q (q (w 0x63440541af8d62 0x8fc07a87ab19ee 0x9b425889ad035e 0x1b3c460888b0b56) (w 0x1ac405b8863013a 0x1a8c07683d8831b 0x37fc32041af8bfa 0x1d743e486cf0c52)) (q (w 0x63445e88c10892 0x1ac436780f5047e 0x2dc431809d1116 0x2f140cc8bac83c3) (w 0x13cc0788c47035e 0x26b42ac8ba30cfa 0x23043ab874d03c2 0xad411f818d117a))) (q (q (w 0x1ac40b786cf01ea 0x27405b88631116 0x2d3c0258db08333 0x264c1af83330ab2) (w 0x230444582b50332 0x66605b88630d9e 0x89447e862906c1 0x28ba0d7c6cf09f2)) (q (w 0x1b3c44a84f9009e 0x15640d7834106b6 0xd443b89350aae 0x218c0c688bd0332) (w 0x222c367809d016e 0x764138409d8d62 0x445e89370bfa 0xec417288a50ac6)))))) (q (q (q (q (q (w 0x2de04e88c50582 0x1f9407680810239 0x56c0ae8b91050a 0xd040aec39d0736) (w 0x2de05b886306b2 0x32c0738a651149 0x2741768232831b 0x218c1ac815c8333)) (q (w 0x63405b83290332 0x31d40e78624816f 0x7bc025839b169e 0x5763588359056a) (w 0x6660ec83710435 0x6a40eb8da1080d 0xdbc08d821b0346 0x66445f8807117a))) (q (q (w 0x97c14487e50102 0x206408828304c6 0x264011807b0239 0x246c0eb82b30592) (w 0x56c1a980ff0606 0xcec04089f90736 0x344c5158e108103 0x22fc2d486450a42)) (q (w 0x413640998bf6 0x2744628099035f 0x624728850a8133 0xd4c4fc88bd0132) (w 0x26643b833b0736 0x6ba0e7c5fd13c1 0x73c45e80990bea 0x204142839b04ca)))) (q (q (q (w 0xcec0ae88630d8a 0x23044458877016e 0x2312040c09d118a 0x20404cc09d051a) (w 0x2294403808e816f 0x2dc45f815d8002 0x78613582650bea 0x27c45f88071179)) (q (w 0x97e29d82da844b 0x46c18e83290312 0x1c2c15580850766 0x89445280010bf6) (w 0xd404e88c5117e 0x9ac13283530102 0x35c12f41e183c2 0x782112c189068e))) (q (q (w 0x20404e88c5051a 0x1a6c081895e83c3 0x1c2c11686ff03ce 0x1b141bc815d0c72) (w 0x7042fd87f710c6 0x27446280b7117e 0x784040803504ba 0x1bfc1da83b8816f)) (q (w 0x18e438582ab03cf 0x774011422d8d8a 0x369c1828e7f01f2 0x2294116815d0376) (w 0x27446283cd0002 0xd2a116c0b70102 0x46c0d181a91b42 0x17d449b80850556))))) (q (q (q (q (w 0x231436283cd045a 0x20405b825d013a 0xad463941a9917e 0x6a2116c8bf006a) (w 0x1ac4116886306f2 0x784040809d118a 0x61c0088b288353 0x2ab440880850246)) (q (w 0x1ec0d0422d879a 0xb2412c80230542 0x764346869f0d42 0x4720d0c217079a) (w 0x59c07680851b1e 0x6a40d0886319d6 0x20401a81e1016e 0x274462881104ba))) (q (q (w 0xc401789228103 0x4761998dda816f 0x68627b847109e9 0x6ec0ae86391bd1) (w 0xde44af8da70d36 0x17ec04e88c50d8a 0xd440d4c099117e 0x17ec00088a501da)) (q (w 0x78604c88bf006a 0x18e43858b0703cd 0x4452881102ba 0x23141bc86c50bf6) (w 0x7847008863013a 0x1ac401a8099117e 0xc1473f81dc82bb 0x3e43e7815d0376)))) (q (q (q (w 0x218c1bc81a90206 0x445281e11c02 0x27446286b10bf6 0x57604c88bf006a) (w 0xaac45282250235 0xd42fa8937013e 0x6a60ae80850132 0x61c431816d0235)) (q (w 0x4452822d0556 0x231427480850352 0x57404c8035013a 0x61c0cc83c88133) (w 0x204400088a5010a 0x3fc203415d89d2 0x24dc042811b0346 0x5b62fa881103b2))) (q (q (w 0x17d40b683af0435 0x27446286c502ba 0x6946e2812282bb 0x46c0c48367031a) (w 0x61c042809910ee 0x21da0aec15d10c6 0xa0c3f280990116 0x21da045c15d055a)) (q (w 0x23c45280990646 0x1e4a0aec8a50116 0x4ca0b6c18b05a2 0x218c1a681df0476) (w 0x1b7c0b683670876 0xe6a099c8bf1022 0x62c0fb800506da 0x152c099824911fa))))))) (q (q (q (q (q (q (w 0x28841f6853709e2 0x2dcc322872917fa 0x17f42fd88bd117e 0x425880d10bea) (w 0x2314460833b02ba 0x1ac40458081013a 0x28aa099c09910ee 0x78c5038e1104ea)) (q (w 0x3042d48e9d096a 0x158c36086450e52 0x17f42fd88bd117e 0x576045809d118a) (w 0x3e06d800f0e5d 0x5b6099815d035d 0x1f120ccc09d0465 0x2c045a38c5b1466))) (q (q (w 0x222c4988199038a 0x5740458081013a 0x6a60b688bd0266 0x11c17a85b70011) (w 0x1cb4398871301e2 0x2aaa023cc5b01b6 0x152c27b8353015a 0x259425c80ef169e)) (q (w 0x11c0dd81c3001e 0x168c220400f8d82 0x28cc01781bb0b76 0x3c1194047832a) (w 0x22fc3608645008e 0x40b688bd0352 0x2304445813302ba 0x1ac4045809d118a)))) (q (q (q (w 0x182a007c09910ee 0x2a440ca85bb079e 0xbec17c840b06aa 0x19e4257867d0972) (w 0x1ac4460888b0d02 0x4452809910ee 0x231434b83ac808f 0x6ec5ad40db813a)) (q (w 0x36c213835305ea 0x13dc27a83ed0a96 0x22c04e88c5008e 0x11e0cc815d0d62) (w 0x146206dcd59083d 0x261458c010012 0x22fc02380ed01b5 0x26443b818d0116))) (q (q (w 0x371459287c2808f 0x2d1c62d80db0c86 0x11c49881c51602 0x22c040809d1116) (w 0x66404c8877031a 0x57400088a5011e 0x23e22b834c808f 0x65c51b811d0326)) (q (w 0x11c19d82dd177a 0x21dc040808b001e 0x10040be400f8132 0x21dc12188be808f) (w 0x6ec3fb4081918a 0x7fc03382948117 0x2efc0668a9113c2 0x386c05983430662))))) (q (q (q (q (w 0xad46fe8dfb0326 0x6ec15582128133 0x2e4c17d8e0100f6 0x27601a82b501da) (w 0x1a9445e8dfb07a5 0xedc6ab8e111aba 0xd419486c3097a 0x36c06b88a481b7)) (q (w 0xb540658189013a 0x22fc35782b5152a 0x27601a8329051a 0x22f445286490185) (w 0xd416b8383063a 0x257c15983791a5a 0x15cc2bc825304b6 0xb1c058887f0472))) (q (q (w 0x218c083895f0d36 0xa3445f8811013a 0x229204ec3290d86 0x30e01a85911a46) (w 0xde4160879b02ed 0x30c0db886281b7 0x35c1dd409d813a 0x19141e340c38326)) (q (w 0x10b459c40f1830e 0x2145dd41338706 0xdc40ea810c82bb 0x5b60e28a16821b) (w 0x5c00e80210045 0x761488c8a802f 0x8a010c74f0525 0xe9a0bbcd1112f6)))) (q (q (q (w 0x27cc137418d8592 0x6a632282b10333 0x5a045c3530115 0x23946a941af8db2) (w 0xbd41f6863901da 0x15a40e2838d02da 0x243c0dc801683bb 0x6c01141b982ea)) (q (w 0x5a00ac01f002a 0x243c2cd849b0a7e 0x5a00dc1751b26 0x7e4eb898d154e) (w 0x243c4c6856f002d 0x8a00dc01b03bf 0x46a0f0c07100f6 0x7820f3c25104ae))) (q (q (w 0x3742f241f78592 0x18fc16f421381f2 0x38c0c142178582 0x1b1410985e50ebe) (w 0x75c08a87d68307 0x8967548872822b 0x2182116c00f1161 0x532119c85f0002)) (q (w 0x45c10b414d82c2 0x158c09481830426 0x31c03641838d8a 0x1b60b088830a6a) (w 0x5a109ce4b06c9 0x1c240498217952e 0x9261948dba8487 0x2192128c6391705)))))) (q (q (q (q (q (w 0x952129c1e5069e 0x9564f58a27095e 0x95e15a8dd70751 0x122408083b7002d) (w 0x97e07681ca84b3 0x47608e834d032d 0x2294036c06d10e5 0x98e6188c05032f)) (q (w 0xf9a0cfc19f0829 0x40428988f10356 0x54e13186ed02a6 0x33741e78cb707a9) (w 0x14bc0058b9d0b26 0x22cc2d281611752 0x98c37680850026 0x89445888b7116a))) (q (q (w 0x40a981870896 0x1b0c0108dea8017 0x5e2010c0150ad2 0x17242e383cf0d3e) (w 0x1ba20bcc6270ac6 0x5ac21041ab89d6 0x61c253870919f2 0x404280131166)) (q (w 0x2c0a9844b116a 0x1522005c2630002 0x1c520a2c341028a 0x32c0b5c52f143e) (w 0x9ae0b181290652 0x2be51083cf015d 0x61416182e30652 0x214116811b0a6a)))) (q (q (q (w 0x17d42b181a7002a 0x53629a814c84db 0x9b6003826d126e 0x24dc29a8cf10289) (w 0x98c13682ef0306 0xb8a0a2c1530016 0x6140ac8761063e 0x46c02e838500b2)) (q (w 0xfcc2bf819f02fa 0x14841358015010a 0x21dc72a81a70ac6 0x2c2fa8263028a) (w 0x17629d80ae80b3 0x17dc45981a709d6 0x54c02c820b053a 0x2e131800b0bea))) (q (q (w 0x1841f94059832e 0x2614453406182fa 0xf3c0308189034e 0x1642538cf903d2) (w 0x2140c3800b1152 0x2e131860504c6 0x219a02cc20b0129 0x5e2030c6af0d66)) (q (w 0xf4c00540958652 0x5d418883ea8017 0x26a057c187010a 0xdc4042837307c6) (w 0x51613d81db07fa 0x86c125893b0421 0x7641b8808502fe 0x131402983ca82a7))))) (q (q (q (q (w 0xff41278adb0966 0x31f473340539bf2 0xdc404282090136 0xff4322852701e2) (w 0x5660058bc10d3a 0xe241b8815304a5 0x2c00a833b045a 0x54c42c417982b2)) (q (w 0x5fe0058179002a 0x1edc2ff83d10a51 0x95c3d282050f16 0x14bc0bf87ab099e) (w 0x21dc11288750962 0x5640bc886f10fa 0x5a0bcc00b0ba2 0xe1437f417f8946))) (q (q (w 0x1b0425381a913e6 0xdc40bc87090c8a 0x5a0bcc0150016 0x1914385827d043a) (w 0x1b342a58c188307 0x189c29786e30b16 0xa345d98667091a 0xaac385864506e2)) (q (w 0x14a0edc1790016 0x76c02c801506e2 0x30920bcc00b02f2 0x75410d41db8d82) (w 0x1e20eac3710536 0x4346898239028e 0x69c2b186470ffa 0x1b0437685a90ff6)))) (q (q (q (w 0x28ea03cc0f106e2 0x67c0ea8239133a 0xdc432286c1010a 0x3c60bc800b002a) (w 0x1baa086c54b1475 0x136451f85b30ffe 0x191408688790a5e 0x67c0ea82390d82)) (q (w 0x89403c8371010a 0x2c00a80f110ea 0x564116815902f2 0x60a078c179006a) (w 0x1c2c322837114d2 0x5403c410d8556 0x189c10581aa80f3 0x5c38484a30cca))) (q (q (w 0x9dc0298079102e 0x2c00a864506e2 0x16203cc0f102f2 0x1e607880790f2e) (w 0x3c6005810d032e 0x2c086c01502a5 0x228c18588a4828f 0x1e40a3885f01e2)) (q (w 0x76c0c289f081e3 0x1b042b88a3b1222 0x1c2413b83710c8a 0x5400580f1028f) (w 0x54e01a887281e3 0x566452839100d9 0x54005814700f2 0x1e603c80f102a6))))))))) (q (q (q (q (q (q (q (q (w 0x3b41f68ded0e01 0x3244700838d06a6 0xfb41e240f18d86 0x1b0c27f84fd0d32) (w 0x346068823482a7 0xccc0bcc6d31cf1 0x1c6418687568307 0x9420cbcd0301a2)) (q (w 0x71417a827f06a6 0xfb434c8e7083ab 0x3b42b488e103aa 0x54e2fd856902a6) (w 0x75635982b50431 0x19e425c814b0781 0xeac27a84f3004a 0x9645580ed18f2))) (q (q (w 0x8020a5caaf053d 0xaec11441db8e4a 0x3922104c2f505f6 0x1bc4c7421186f2) (w 0x22f20c8c19101b2 0x17ec2fe88bf0e36 0x87638d88648433 0x8d66eb837b0369)) (q (w 0x2cba10ec21d10cd 0x1b0c274807f0146 0x1a7425a407f80f2 0x93e2b1825911e2) (w 0xdb419f862b0dd5 0x93c43285a50462 0x13a43a5886700c2 0x2e7408085e30dda)))) (q (q (q (w 0x1863768bcf0a5e 0x2d543998029070d 0x99452781fd0402 0xadc2c7836d08da) (w 0x184177859319ba 0x1e43768cf1173a 0x3014274874b0a5e 0x17f403f821c80c3)) (q (w 0x1e41a980610bf6 0x12d400b4061980a 0x158c51583fb00ff 0x1b043228bfd0b52) (w 0x17ec2fe886710ca 0x1814127c0790466 0x186602806106a6 0x18443182ef17c9))) (q (q (w 0x1c6c43c4061980a 0xd442c42519406 0x96601a887884a7 0x28b422340a38146) (w 0x98e00a870b08fa 0x1d52135c10705d5 0x1bb4129826d84c6 0x9be2978061180a)) (q (w 0x17ec000809d1161 0x21dc146870b117e 0x18603c806104de 0x36fc5ec84530699) (w 0xcec15a81e5036a 0x4de09b8cb8836b 0x14bc6df84590dd5 0x63c330831684df))))) (q (q (q (q (w 0x2c045a385a50446 0x36b40224271838a 0xb4c12b427581a2 0x1fcc13a81fb0712) (w 0x60c0688bd91522 0xbb40038dad056a 0xdea12bc52f16f2 0x2b4c6df86eb166e)) (q (w 0xbc44d942758a5e 0x19c4f7427d8a5e 0x33c09d8713056e 0x1d243ce87bf04fa) (w 0x8040ce873f0e8e 0xbb4003879f03fa 0x19e13a852f16f2 0x1be0378b3709ad))) (q (q (w 0x1b4c2da80b30451 0x1b9c6df86eb0cf6 0x2ce359852f16f2 0x9d629785b11365) (w 0x2d615e80b505f5 0x54452785b516a9 0x4ec513859308da 0x2cc3cf81fd04ea)) (q (w 0xbb40038067103a 0x14bc037825716f2 0x1dac067871680cf 0x9140fe81c306d2) (w 0xbb40038ad30dd6 0x87c110852f00de 0x10944ff855e8167 0xd24059415187ae)))) (q (q (q (w 0xbc1bd406780ce 0x14bc0b58dbf0dd6 0x4ec053840c8167 0x1e743df827d0282) (w 0x7e40ce87470e92 0x135a053c5fd0a5e 0x50629789b306f6 0xbec267837b0629)) (q (w 0x50405a80450786 0x8a413480a703f6 0x95c2978b790f3e 0x19c2fe80b3061e) (w 0x35413e40458d66 0x7ea053c71d0f72 0x6c2015c0310056 0x6f401584d7004e))) (q (q (w 0x2cc1878045014e 0x19c2fe852f16f2 0x1ddc3b48368804f 0x36fc375845307ae) (w 0x1e42fe852f0dda 0x1de43d381508057 0x23741b4876b0ee2 0x1bb401582470e66)) (q (w 0x1e42fe84e90a5e 0x36fa015c21f0442 0x2372018c16b005e 0xc412389b3005e) (w 0x13a403380270056 0x2ddc03080790dda 0x4ec15b40278a5e 0x316c18a89db0c46)))))) (q (q (q (q (q (w 0x1bb4059879f06f6 0x42fe852f16f2 0x1e451f84d9005e 0xfdc33d89da8057) (w 0xf5c0d084f71cd6 0x1db43bc8787188e 0x87c1b4876b0ede 0x17f4017802b0442)) (q (w 0x12c451f84d90bf6 0x2ddc01380750002 0x1e417680070dda 0x22fa013c0610d66) (w 0x1c1c21386391682 0xd32018c6cd0cee 0x11637386e50a6e 0x1b0c2be8031150d))) (q (q (w 0x1acc03c8353004e 0x9c458834100c2 0x9c03c88b10432 0x8b2030c027001e) (w 0x22fc033c8bd0e36 0x29e03c85fb0bfa 0x21da05ac70b0139 0x445880b500c2)) (q (w 0x1b9a013c027014e 0xd04030c3a314ba 0x1b3436c80170946 0x1c2436185690e02) (w 0xd4c01380d58126 0x1b3427580608277 0x15c41218a830946 0x9c384820b06a6)))) (q (q (q (w 0x4ec43086c50722 0x662030c0270416 0x1914326835d0c0e 0x219209dc4a70e12) (w 0x50634b8687096a 0x50402884b510f1 0x1b6400b86970d0e 0x1b0c2b480930e02)) (q (w 0x82c03a83530e12 0x21ea0a0c02700c2 0x73c403886701b6 0xca4187821304ca) (w 0x1bb40a0853b0dce 0x1b3431c874b00f2 0x15a438186450e02 0x1d41a987090d86))) (q (q (w 0x18601380610416 0xa44768d0f026d 0x2c040fe80490cfe 0x322c0e2838d0bba) (w 0x341c31c8645053a 0xd4c06a88b70ae2 0x1acc17680070e12 0x12d446340d580f2)) (q (w 0x1a5c343807902a6 0x1b6400b87030c8a 0x15a436180930e02 0x36e384820b00ea) (w 0x21ec37382a90491 0x2c6c03c8b010a76 0x191431c86cd002a 0x15a436187010e06))))) (q (q (q (q (w 0x36c384820b00ea 0x82c03080d501b7 0x1fa030c353004e 0x2cbc34386970db2) (w 0x1b0c2b480530e02 0x24c3848079002a 0x4ec14e407f8bea 0x1e400a85fb00fe)) (q (w 0x1b0c2b48b1a80ff 0x1c2423140938e12 0x9c03f80610476 0x6aa06ac01506a6) (w 0xa740e281fd048a 0x35411585711222 0x18411d809300b2 0x160c105870900fe))) (q (q (w 0x1e400a8353004e 0x177a02cca99004f 0x19e433e81eb0eea 0x320416984d109ae) (w 0x2cfc0e781fd0402 0x14bc06881910306 0x1e437687550d5e 0x21bc000874b0d86)) (q (w 0x21ec322828e80c3 0x18602c887700c2 0x14bc602826304a5 0x164030870b013a) (w 0x3b46f740618afa 0x42c17a863907da 0x24e36181c502da 0x1fdc0c180d11521)))) (q (q (q (w 0x14bc5bc82ed000e 0x34601a887a813b 0xf74076809d0bc6 0x2042978b7900de) (w 0x1acc03c86ed0126 0x186013806100b2 0x182049c0b510ed 0xe2c42c40618afa)) (q (w 0x2a6437680d586d6 0xdf209bc061004e 0x1dd209dc7291d3a 0xc5463884cf0b6a) (w 0xb3453880cf0cf6 0x71408582f703fa 0x33e29786b31916 0x178c0a0c37f10f5))) (q (q (w 0x1e401386c3019e 0xdfc5d040cf81da 0x2de403783dd019e 0x18401386ed0a5e) (w 0x16409b86b300f2 0x22c2030c0590126 0x9c03080751b6e 0xcf41cd40618002)) (q (w 0x142a037c061004e 0x1e40c5852f068a 0x40498074819f 0x541518252826f) (w 0x403a8137019e 0x33e030823b00de 0x1b8a09bc2b517b1 0x3420a8c6e7048e))))))) (q (q (q (q (q (q (w 0xe1403a857d084e 0x19ec36682f7038a 0x54297813702a2 0x1bc030823b004e) (w 0x33c35980790002 0x403780750126 0xe840ad84ba80c3 0x1be03080270e12)) (q (w 0xe4400084eb0735 0x94a037c02700de 0x1bc03a8c050042 0x16a010c0610002) (w 0x77406d81410c8a 0x9c01080790d66 0x403780750ad2 0x93a010c0610e12))) (q (q (w 0x43a02dc8650276 0x944030c87b180a 0x17ec2fa8015043a 0x219a037c0790bfa) (w 0x18603c85fb00c2 0x2ff43268485035d 0x21943858a7f1036 0x1b3419340cf90b2)) (q (w 0x13c42a58551084e 0x14bc26c8bfd07da 0x33c501887710f2 0x2192067c4b10bea) (w 0x33c1c580db8276 0x1e42fe8015071e 0x18403780750d62 0x43e0108059019f)))) (q (q (q (w 0x54618a8c710699 0x54e4e4847b1245 0x233c35989d303e6 0x21ec01a816b8bf6) (w 0x1e401085fb004e 0x54a0c5c059021e 0x274c0dd81f31b66 0x17f42fd80270dda)) (q (w 0x43c35980790042 0x17f438d825882a7 0xd8c17b419180f2 0x1ca42b181bb0f02) (w 0xdfc24582168333 0x21e440d870b033b 0x136429783cf0332 0x1b040a9819100ea))) (q (q (w 0x1acc05380590316 0x17f40138015021e 0x219a02cc0790042 0x1fc03c85fb0716) (w 0x387a087c0590042 0x43c32280db094e 0x1e42fe85f5002a 0x164010807f0e12)) (q (w 0x43e5c7817681b7 0x12ec0ad83a10281 0x1c242fd8027053a 0x164010807f00f2) (w 0x14c09d88b2804f 0x1fc06d82ed004e 0x17d42fe80590416 0x8603c80150042))))) (q (q (q (q (w 0x1ee413783990819 0x2e743ad871d0f3a 0xd4c68f40278a5e 0x301401383bc80a7) (w 0x1e414882850516 0x16ac000874b0042 0x4051825280b3 0x1642d58c050d86)) (q (w 0x16602c86ed01aa 0x30043ce816113dd 0x1fe0138b9d1026 0xa44000874b0a5e) (w 0xb72051c28b050a 0x186c0c98a35099a 0x9aa06ac8bd0676 0x218c06a838b0d86))) (q (q (w 0x16401080790146 0x14bc376826c80b3 0x1640498c0504a6 0x9c0f2860480b3) (w 0x22c414882850516 0x1d2c02c80750466 0x16601080790002 0xa44142828b004d)) (q (w 0x18445f88cf004f 0x1e402c85fb0bfa 0x6d411440598042 0x36b40c1809d04c2) (w 0x1862978b9716f2 0x2de4148828500fd 0x8403fc52f172e 0xaec0a8409380f2)))) (q (q (q (w 0x5e204ec67b0d02 0x27417b822916ea 0x2e5c5bc81c50392 0x9c2051c6b30a5e) (w 0x72405180d59026 0x2de4030809301a2 0x1e401086ed0a5e 0x1142be803080c3)) (q (w 0x1b0c1a983550726 0x272018c8770516 0xbdc23982bb0ef6 0x1c018816d0216) (w 0x7240e288c105da 0x72406a88770516 0x230445f88b1016a 0x84376800100c2))) (q (q (w 0xc603c80590d66 0x3442b98b1d02d5 0x150c00b86d90d86 0x9c43d870b001a) (w 0x17ec2fe88cf165e 0x1e42fa80210506 0xbc1bd8444801b 0x1d451f84d90056)) (q (w 0x2e5c013800d0057 0x7d405388cf0a5e 0x1acc01885fb0bfa 0x36010807900b2) (w 0x1e403f882300e9 0xc6000800d0042 0x11630384ab17a9 0x22c404082910fca)))))) (q (q (q (q (q (w 0x1e437680010062 0xc600685d10042 0x13a4037874b004d 0x1e401080310bfa) (w 0xd3c060805a80b3 0xc42fe85f5001a 0x9a02cc05900f2 0xc42fe80591192)) (q (w 0xc406780790042 0x274c1308b7480b3 0x644015405b8d66 0x2e5c01380b300b6) (w 0x14bc02c86b316f2 0x7d42fe800d0dda 0x19c03c80210062 0x1e400680310bfa))) (q (q (w 0x860ac800d9862 0x462004c0091991 0x30c401040278326 0xae19d81ee8043) (w 0x3401081bf10e5 0x96c30685c68063 0xb5405882390312 0xacc34d868d058e)) (q (w 0x4cc4af8d2d114e 0x1e4357870b004a 0x21cc194803506f2 0x3436280150042) (w 0x942a5888e804b 0x84439870b036e 0xc445188a9114a 0x30b40784025801a)))) (q (q (q (w 0x17ec357870b006a 0x8443980790dda 0x277c11c4031801a 0x1a440ea81310312) (w 0x2a5c67e81550d0a 0x122c0b380170aee 0x229c076814f0c1a 0x32444e18e0106a6)) (q (w 0x220c4558015006a 0x3401088730e16 0x1e40e285fb0d5e 0xc445188c300b3) (w 0x22a42fd802510be 0x5a012c00d00f2 0x1b6400a848b1036 0x21cc385837f1a9a))) (q (q (w 0x3401286450042 0x228c4ed8058804b 0x21cc01a8031056a 0x217c006802100f2) (w 0x21cc028800d1152 0xc60068021004a 0x1914385837f1a0d 0x8443980250062)) (q (w 0x86691800d801a 0x2b7c28081f11251 0x9625e8107010a 0x3572018c0e50045) (w 0x1662a384bd01ce 0x8ba02dc17b10f1 0x22e2030c187010a 0x14c4457406787fa))))) (q (q (q (q (w 0x1d60d1811a80df 0x19d203cc167054d 0xc1a03fc2b305fe 0x541c08239058e) (w 0x24e0b982fc8103 0x21cc04ec52f10ed 0x15842b3846a8147 0x2c65228016814f)) (q (w 0x206a059c5950845 0x543e840b5802a 0x34600a8384819f 0x93206ac015193d) (w 0x5449440db802a 0x3b600a818081cb 0x6a2078c0150309 0x54203410b802a))) (q (q (w 0x4c600a81468233 0x78200ac0150049 0xdbc03a402581be 0x334069839680eb) (w 0xa943344133856a 0x74404086550c6a 0x4040c3808501da 0x6ca076c6cb0912)) (q (w 0x18341ed852100fa 0x125c1fc81e88277 0x51e2a080168283 0x29e6728567014e) (w 0x22f20a7c33906ad 0x104443341519d0a 0x6e387801a82a7 0x19143d481e70ccd)))) (q (q (q (w 0x8420aac70b0556 0x7dc0234159855e 0x1b241b881d90612 0xc606f803082d7) (w 0x37e4a586d3184d 0x8d20b6c031024d 0x36419d8a2103ca 0x391206cc52f140a)) (q (w 0xf8458c8a930812 0x8da0bcc4ab1c62 0x945d841818a76 0x7820c1c169173e) (w 0x1c3c057418581f2 0x37244c3814a815f 0x52e07f83770242 0x62e16a8df705b1))) (q (q (w 0x2a920c8c09f118d 0xafc16b41998d8e 0x5c18d80f08343 0x234c01088b48347) (w 0x2184010886c8353 0xd1431580c48357 0x22040108874835f 0x22c401088c48363)) (q (w 0x6d660288728367 0x6de45b802111a9 0x4261a281090341 0x4be19b812f1b11) (w 0x228205dc1390175 0x12c51241398c72 0x16bc16a41a18fee 0x108426281e0837f)))))))) (q (q (q (q (q (q (w 0x1b1c253856b09f6 0x22ca0e7c3fd06e2 0x22ba0e8c8cd0042 0x77601088c50066) (w 0x18f40e084cb0de5 0x77e0ef8cde8383 0x37320f2c00d115d 0x14fc0a340c98192)) (q (w 0x61c04f8c67102e 0x426084811c828f 0x1ac451a85bd004d 0x8a013c5fd0326) (w 0x78467c8b1707c2 0x59c00d411d830e 0x79e25884308037 0x5ba0c0c3cf0301))) (q (q (w 0x125421041e98a2e 0x21435541eb87f6 0x9dc030801683e3 0x21840b788bb001a) (w 0x2bc0f5887503e2 0x22d41b88517010a 0x7ce07f816a83d7 0x34320f5c1eb0459)) (q (w 0x12c15a85170266 0x73c0f5404b86b6 0xd4c39583068267 0x1fa41f786cb020e) (w 0x219a049c1070126 0x38840d480930096 0xd1c56440938042 0x21ec0ba870f003e)))) (q (q (q (w 0x7ac09981a90126 0x14ac3c78226803f 0x33447981bf0342 0xd1c6028dfd0892) (w 0xad446085171a02 0x6cc35686cf01ea 0x22f445f83e510c6 0x22ba049c1eb003e)) (q (w 0x7646e340f59a4e 0x5bc190886106a6 0x22fa099c8b50a2e 0x24c00f822d028a) (w 0xfec0a48016803f 0x2142538b0900c2 0x8aa049c01f001e 0x7c274809303e6))) (q (q (w 0x6fe1a38aba8343 0x4760b48e5f0239 0xe7c6f8808b0429 0x7a456a82ab0e1e) (w 0x13a40d0809306e2 0x382a045c01f001e 0x7840be41a19cfe 0x4340b5803901f2)) (q (w 0xa62086c37103b2 0x128c487810b02b6 0x1b043228817002e 0x43443682770e12) (w 0x472085c1e506e2 0x7940858d0f0196 0x7c007820b0116 0x38c41f080b28217))))) (q (q (q (q (w 0x4c400d88808167 0x22c085820b03ca 0x492045c01f001e 0x3dc012c121004a) (w 0x5ac6888c788217 0x2fac687410d8456 0x340f488ae823b 0x82c0458093021a)) (q (w 0x22e00f84e9001e 0x24c04580af15a9 0x22e00f800f09d2 0x22c00781830539) (w 0x472049c01f09d2 0x44433816901ee 0x13a4045829d030e 0x24c042801f001e))) (q (q (w 0x5d4140810a8127 0x22c14e809310f6 0x7e00f84e9001e 0x1b240ec80ff008d) (w 0xdcc1f0809a8117 0xdc404283fd0a8a 0x26e28b814c8127 0x7a085c5d1003e)) (q (w 0x24c133410d8616 0xe408d40938216 0x24a01cc2ab02aa 0x682049c5d1021a) (w 0x40c08b893b17a2 0x2ec4023824b01f2 0x2164360821b02fa 0xdc40428881147a)))) (q (q (q (w 0x27c04283710072 0xe608580930992 0x214023c1cd02d9 0x372c01c409382ce) (w 0x11a01cc5d1003e 0xfc4430404782ce 0x40e099887481f3 0x3445780d91101)) (q (w 0x39ac0f640d9856a 0x21cc43a84b1071e 0x145c06c86cf02de 0xe42e8801f1982) (w 0x399c2618ca28217 0x21461f89631896 0x42c1b883fd028a 0x299c45d410b8072))) (q (q (w 0x45e01c800d115e 0x6ec4e4807913a5 0xaac08d821b0312 0x42c04283710d66) (w 0x2164401885e80f3 0x345ff80790596 0x174400f85530072 0x34045886c8217)) (q (w 0xdc4042803900f2 0x1744081810b0117 0x27a446d408b8116 0x40e4f28553147e) (w 0x174400f83f110be 0x45c04580790072 0x7e03c808b01f2 0xe608084890161)))))) (q (q (q (q (w 0xdc4045c3fd12c6 0x1e400f8199010a 0x30c4440401f8ba2 0x3245ce825e80f3) (w 0x145c0ad813f0242 0x2c619d8a95019a 0xe8c523823d0d75 0x330401680cd0162)) (q (w 0x145c6928a951392 0x43403c833b056a 0x214023830b045a 0xe8c0ad80e080f3) (w 0x440dd80190506 0x624016818711da 0x363c19d8d0f1392 0x2b9445b80850a2e))) (q (q (w 0xad443a8e270b4a 0x6a404f81d10bee 0x214023801f00f2 0x2ec40c280248033) (w 0x243c09a801680f3 0x2c63848169131a 0x63207cc1830459 0x3fc508891b15be)) (q (w 0x42e00c888110b2 0x129c4b08c8d0841 0x18404d822d028e 0x6400f886d030e) (w 0x3e200cc10b010a 0x24c00c810b0136 0x26c0c188b08033 0x372c00c409390c2)))) (q (q (q (w 0x3dc0c380b28217 0x5a46c7812103be 0x646e5822d010a 0x5a40a480a48167) (w 0x23cc03084a70a3e 0x8b405988590676 0x21402380191b96 0x56c2a98c22808f)) (q (w 0x11c00c80f900f2 0x1e66e5822c808f 0x115c2838587041d 0xe7406288f3157e) (w 0xd6c19d88b70a2e 0x7c22580190126 0x23d40124019808e 0x42c45889730502))) (w 0x66023801910ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,38387305941911552959955004),(2,2150150837085366486082543937691666),(3,1491011),(4,8194385665763478745258992597254176),(5,140203169316904),(6,2089172),(7,15033172055),(8,8560325195777566638213),(9,125908443381812),(10,1108003720128815144),(11,14631420108),(12,117662038794280),(13,15101239489),(14,3800322043399268081672),(15,15502581800),(16,2089175),(17,9798992004),(19,3726634162240425992233),(21,4353724369459785146409),(24,14295408774),(25,15101255893),(26,1581108),(27,1108003718115483700),(28,16510542028),(29,64984448741187540274831401),(31,117110202990646),(33,15503990999),(34,15503909009),(37,4686004466761618350133),(38,172881887584426622397416798184862214619177),(39,572022028224659503),(40,15101075639),(41,12818325536),(42,104465886683271),(44,118211795853364),(45,564565040298046018211667157033),(46,1044961018637885500),(47,10737942580),(48,14295867432),(49,127007888695361),(51,127008023118020),(53,79792683055667943508590596),(54,116561118240852),(55,1144030862041161821),(56,9195020328),(58,1031421083302035496),(60,123159664648245),(61,9195003944),(63,64986515060297305875529779),(64,1107986125325435030),(66,1122344),(68,3837377684773041152017),(69,1108013067185873032),(70,314468810091798112895806922805),(71,4021840619162602684460),(74,574473395282612384192801513524),(75,7248551989),(76,2393586807955023460200065607835689),(77,794689),(78,1008911875889078336),(79,1876181),(80,3837377682024798912532),(81,1008922877649199168),(83,8449622215536330580151),(84,15100723345),(85,4362412049),(86,1148548762098712766),(87,15101075496),(88,17114603733),(90,140203236368577),(91,37936842579973),(92,121500061835284),(93,4685891862476880273429),(94,314468810313168049529332179006),(96,127008962437172),(97,454916894383054889),(98,8523710524),(99,116561118134333),(100,6174449709),(103,106115489988780),(104,17114325164),(106,14161166473),(108,7822284247657047580725),(109,12819341489),(110,10000425012),(111,2150175605558407404426254113685548),(112,87970863415382),(113,10000310324),(114,118210855846020),(115,14295408692),(116,117107988668468),(117,954845044417790005),(118,76775276016191141840347176),(120,12483698728),(121,69825498636354),(122,9371900821839049842741),(123,1237124),(129,4685909891720541552693),(132,3689691124051275530260),(135,140203102314711),(136,11208491143),(138,968374534258720808),(140,1148518521837371432),(141,1044931881580167208),(148,1031424929914322984),(150,1108009218089869462),(151,571992890495377453),(154,1153061707440578720),(155,30240126902313),(156,9445777926762022936687),(157,9371981943266586566697),(160,14430101544),(165,927847638392635536),(166,6510100545),(167,572010483352526901),(168,8412683688641710293088),(169,69519949814697239953973289),(172,1153061705292898449),(174,14429986856),(177,1031427681042202664),(183,4685932398172464144437),(184,12953239697),(187,125909182636178),(188,8265105232449856651397),(189,7858781405290879688745),(190,1044926384022028328),(191,123709689569486),(192,108307600121909),(195,1908776),(197,32038969428723673919160326),(199,463926289976598566),(200,126458132217956),(203,262471096758536963352227266564),(205,2150183025642303247206571399487492),(206,1153061708849840321),(207,1044930230432989224),(209,8117535779615476686888),(210,90718635196456),(211,125905154768936),(212,126452293746774),(213,100064014549046),(214,125905692565556),(215,69825766793261),(216,105561572687936),(217,123153758814294),(218,116561117970485),(219,8456593494),(220,9445881507353623904449),(223,14832099381),(224,38387748672796864155082793),(228,468430989786751023),(229,17614360195764928077464281604348329988),(232,125352782102614),(233,56630687997993),(234,262474722835028543486132781062),(235,100616522227752),(236,127005875298344),(237,257506036793998633455816065028),(238,118205956489300),(241,819750800901324841),(242,14228111444),(243,4685945929314257789013),(247,35665710034617308832768041),(248,15100993576),(258,14647097636781151133702),(259,69823350890549),(260,2555875795948277473914609033592854),(261,15100207189),(262,4685968447310448222249),(266,1044931881714614312),(273,56631627399206),(274,963886881375584320),(277,963886880704430134),(278,15034138720),(280,4353900032388126728239),(281,963886880704495670),(287,69822679785517),(288,127008962781399),(297,100059853537332),(298,7932924163758934630432),(307,117656200593472),(309,1108003718585311284),(313,963876435411075158),(316,604184865318429929678664278057),(317,127008962699430),(330,32038895664264827462058000),(331,4021840612566875078672),(334,1035951623716372582),(341,12953460776),(352,12282388532),(353,12550823988),(354,12013690932),(359,134151425646644),(365,414364154623983636),(368,4095636603756207259692),(369,1098981675118133300),(371,1098976176620339252),(372,9002857882567748780084),(375,100609676443681),(377,1013427578130792464),(378,34088551759894),(384,1013409977488539702),(390,6174498869),(393,68010194889089859217137797),(396,454916892705333289),(401,959322250329628713),(402,571987392802971689),(406,69825498636335),(422,4021840609816753848364),(423,8560320627847918526517),(439,15638241320),(442,69521425950584441463431209),(452,436895897126101045),(458,105559827841088),(466,31435797989182994966487072),(479,123709353992340),(493,15369609352),(495,12953509928),(505,70126183859667699789512744),(506,1468220762757849094),(511,123704789999668),(513,123709353992244),(514,19608222563467932033285623397015142404),(520,571992890495377449),(521,5704785973),(523,15101255873),(531,1148555359436914878),(533,67103315809224227145515142),(537,15053020595190753755202),(540,15034196180),(541,3959857188),(548,8523710517),(550,53332018733109),(552,117661971955765),(554,15101313217),(560,81922609545268),(563,1144038014773264510),(567,8302016735550037934284),(576,6510190609),(580,1761487),(585,32040371597466399528099881),(588,932341890627543176),(596,9076843046387410665607),(602,134155788370125),(621,4685936901221664596009),(629,117660629778493),(630,58830784634918),(638,122060220711062),(651,67),(656,15369609380),(675,16443416628),(676,53332622876737),(689,16443547700),(708,77380661339775981498007756),(712,5704704053),(743,21103644531929143198848045331077283846),(748,138003004563508),(752,1098981675453677620),(754,9076897063189559279668),(764,468430991934496847),(770,17114259508),(783,15101288641),(784,1098976177224319028),(791,1639370194458083372),(806,1153061709118496958),(822,10738507828),(852,9003038026551904075828),(888,118208238608436),(893,116558232870965),(898,1107986125392363572),(906,53332018872340),(911,1823994134176776196),(912,1842008532686258180),(913,125906363392052),(915,3350793),(929,1310855),(930,139648111247486),(933,7181353014),(939,1783483730447679532),(941,1819512527466643500),(942,1842030525603495980),(947,14794766178158820032578),(964,3318087),(966,14942340130748496445506),(974,3318097),(981,391858251249393671),(1001,123709756710964),(1003,968374536339898420),(1013,6752310062980900307046),(1015,15503909011),(1019,34088551882790),(1040,454899300049428500),(1047,8449568160235771043890),(1054,105563250786368),(1059,3837377668281373466665),(1070,15503990919),(1090,114905475432513),(1098,67074571878445),(1101,292763115588943889),(1125,14905446623357811671084),(1139,1044953324808372359),(1145,8523579452),(1151,15100723336),(1154,100615448461398),(1167,127008023134358),(1170,81917643251765),(1175,69826908110910),(1180,8523726910),(1186,7342335626572550955046),(1187,1143996227424780340),(1201,127557107761288),(1208,954851638131720256),(1215,15101255878),(1234,8188076085),(1235,74357940935342691024519315),(1236,87970997764241),(1240,571992890495352870),(1252,32989040255012),(1258,571992890495377446),(1261,391843407506776071),(1267,8523710556),(1269,53332018872373),(1271,12396648917279309037584),(1283,135255434215631),(1293,32040223973970916959363076),(1299,53332622876704),(1312,53332153114677),(1320,113260906021007),(1329,8302025743298712887456),(1348,8523522108),(1352,2150098843603716459575852614696964),(1354,32989040254996),(1367,10738647173),(1373,14832099388),(1374,114362497957957),(1375,8523595838),(1377,1099005318040944749),(1386,1013427578131185728),(1402,5704744980),(1429,8560316187477793742984),(1431,126459138875433),(1436,454896551270432809),(1443,463926292258414633),(1450,53332421550148),(1452,572010485097603104),(1454,35737148137504),(1456,35667149065325183895003177),(1458,454893802491289620),(1463,572010484829167648),(1472,753723),(1475,35738288988177),(1477,1026879545892315177),(1484,463926290647785513),(1498,968378385771675814),(1501,14429986952),(1505,4353900032388327727111),(1509,69823350923296),(1517,73753035317191151109456005),(1518,127008023158934),(1521,127008023134391),(1523,3837386693623241170985),(1526,9003020034147855515796),(1528,122060220809399),(1529,531458295094239270),(1538,696373),(1545,118211594346631),(1553,6510329888),(1559,8523620417),(1560,2089185),(1566,127008492937366),(1571,14647106643980540108804),(1575,3837386668332997222436),(1576,35737685008401),(1582,8523726942),(1585,123709958094993),(1594,463906499438460975),(1595,14429618321),(1596,954863736451006548),(1603,140752589545632),(1605,463901001410486280),(1608,463904850171043881),(1620,1187975),(1630,17181712591),(1632,12885778485),(1640,1108003720128938134),(1650,122060220833975),(1658,97311141642300),(1660,127558449922184),(1664,3691421716),(1671,35737819324436),(1672,15369773189),(1677,53330676531260),(1683,46733606707253),(1684,123709823770784),(1689,38387232159450402621153321),(1697,1040449725516660871),(1699,120960574365829),(1704,1144040764491153513),(1708,10067542161),(1713,292768063391268881),(1733,17047142519),(1735,9999671349),(1741,999887088542466111),(1743,14362787959),(1750,382836208453361669),(1751,436884902009708561),(1760,119859586490514),(1765,8523620405),(1770,1035953270835454006),(1801,864791188107345973),(1802,14905446628855638204448),(1804,122060220588179),(1808,17047535735),(1812,119687567288493311217205314),(1814,50583239622709),(1815,5704745013),(1819,67294560868462422296364261772089245700),(1820,2150150837085366486082543937691669),(1827,9076870068535266394247),(1833,139645896450142),(1852,67076719550524),(1858,123709488275639),(1873,6510329873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xaac1948075019d 0x8b46a880d90712 0x22bc233886d0002 0x21400f80190016) (w 0x219c0b7887a804b 0x372c01240478a2e 0x8ac1038ad480eb 0x9400c8075045a)) (q (w 0x1d4057822c804b 0xd1c16d4025804a 0xaac08d818901ae 0x3544037834f1102) (w 0x411680850bea 0x6400588af08ce 0x40c454400b803e 0x21cc0f3822480eb))) (q (q (w 0x39e403640938aa6 0x7c03a80930676 0x1b3c01282ed0032 0x7c4116400b8016) (w 0x92005c0250016 0x1142005c00b07be 0x1c7a005c00b0032 0x1d6c0e5819b1786)) (q (w 0x3341d18355047a 0x235428b81611a36 0xb446982b518ea 0x6c419c89c9152a) (w 0x6ac00f80211c42 0x13240ee800b09d2 0x966e580198016 0x218a016c03310ed)))) (q (q (q (w 0x3884025406d8602 0x2c274801f0042 0x13a4012802d00da 0x6600c84c90016) (w 0x22bc0d58d270361 0xb6209885e804b 0x9400c81b5040e 0x2c01084e90032)) (q (w 0xd6c2ea892e8033 0x8471089d5008e 0x9600c801f0016 0xd3c431818119f1) (w 0x3754042809f10be 0x642fa801f004a 0x17dc2c88394804b 0x7c012887b10b2))) (q (q (w 0x27c07a40258032 0x940d581b11aa2 0x84274801f0032 0x57400540198016) (w 0x128407640198032 0x7c01086cb0072 0xe52005c00b0032 0x145c19c8e130132)) (q (w 0x64c01f40198016 0x2e2c00c8a9505ba 0x32c00584c9013e 0x217c0a788728033) (w 0x216405b8a1a803f 0x164c26b855510fa 0x14c4513844d16b2 0x362c00c801f0186))))) (q (q (q (q (w 0x32c092815b0042 0x6c200cc00b0246 0x13a400c81ab1a1e 0x6608081230196) (w 0x6ac0d8801d0fd9 0x8c3f78dcb11a6 0x194041807d00e6 0x2c01084e90032)) (q (w 0x1d5c1028b648033 0x2f7419588bd114a 0x70c45f81ef04f6 0x136c1ad81010376) (w 0x230409789d5064a 0x6443181b310ee 0x846c584e90a2e 0xc8c3f340198016))) (q (q (w 0xc463b83391b5e 0x12f4005809f1826 0x1fc0c5401d8032 0x88c0e081bb038e) (w 0x2f741ca887b0326 0x13a4176874b0a2e 0x152c264800b0d5a 0x1b2c66883ed19ca)) (q (w 0x7600e8019020e 0x1134005889b0fc1 0x7e0838d5902c2 0x2c410813b114d) (w 0x7c0658021089a 0x7400c86cb0072 0xf4442841a804b 0x3542a5801f01d6)))) (q (q (q (w 0x1fbc1fe8be3187a 0x7400c8107004a 0x1f6c0af8254803f 0x4ea012c1071ab2) (w 0x30c2578879123e 0xe401280cb0e2a 0x1b2c010801f10e6 0x740058019020e)) (q (w 0x27c1918150803b 0x3014452401f8016 0x7443b8019003e 0x22bc0378e2c803b) (w 0x33942a58c22803f 0x23140b08339003e 0x7427481b10042 0x5fc2cc40198032))) (q (q (w 0x762b5897f14c6 0xb200fcc510015 0x48402b804b0062 0x4044bf84e911fe) (w 0x96356801902d2 0x1b2c0968abb0039 0x5a40808339004a 0x35408f401d8032)) (q (w 0x2fc40808e1902d2 0x121c52840258ad6 0x10ac6e08157176a 0x2494090402d9c32) (w 0x2e4189403d8356 0x32c37d80eb005a 0x2fc4012812d0d42 0xf43658e851c32)))))) (q (q (q (q (q (w 0x5a42b5801d0672 0x64274897f0202 0x21cc053805a803b 0x740058347180a) (w 0x6408386cb025a 0x324405f8d9a804b 0x2abc43d80570046 0x216402188ff0242)) (q (w 0x4044bf800b003a 0x9400c856b02d2 0x12f46a181908033 0x41400585fb0bfa) (w 0x41403981230df6 0x17ec0a988d2803b 0x53c43340258016 0xb601088bf11a6))) (q (q (w 0xf603e87ef0045 0x17d401686c70115 0xb2023c00b0bf6 0x2c2fd8047007a) (w 0x10c012401d803a 0x7600c8021003a 0x962fa807311cd 0xb6005813b165d)) (q (w 0xb401e83fd12c5 0x17d40108039004a 0x7600e80190d96 0xe448f868b0969) (w 0x962d486c70202 0x17ec00e887910f6 0x6600580190bfa 0x13f413c840f1775)))) (q (q (q (w 0x1a14348857517b6 0x4ec3068039002e 0x59c08080210016 0x22f200ec4890032) (w 0x372c43188bf1732 0x1342016c00b003a 0x145c06b806f080a 0x22bc6d681c509d2)) (q (w 0x74404f800b0042 0x231446981ab1732 0x362c00584e9005a 0x234453402d8042) (w 0x145c5b288bd03a2 0x394c5ee84e90016 0x32c0108c3d0a96 0x180c00c8167023e))) (q (q (w 0x40448f80d512c6 0x1b1c01c83fd0fde 0x218c4f5885e807b 0x247c5ee84af007a) (w 0x846c58101005a 0x2cba016c019082e 0x258a00ec00b003a 0xff448f803901aa)) (q (w 0x17d400e86c70fde 0x5c40a5401d8202 0x59c244801d005a 0x21d200cc0190202) (w 0x7600c8517029a 0x7404d84930729 0x760058cc10992 0x145c00e814d10b1))))) (q (q (q (q (w 0x5a41f480e0803b 0xcec19188b3105e 0x2c00c88751b1e 0x38e44e4402d856a) (w 0xcec687835906aa 0x351a015c00b0056 0x484093883d037e 0x2c4440403d82d2)) (q (w 0xb40158d8f007a 0x741168d9f1982 0x1dc07b402b8032 0x32a40188121024e) (w 0x216400f87d902e6 0x6400e822d0056 0x7e6e58266803b 0x76a015c3910032))) (q (q (w 0x1fdc31782610902 0x143908a910f7e 0x75406680d3061a 0x124c6808535012e) (w 0xac4ed81370a2e 0x2e2a002c00b056a 0x160058005013e 0x16002801b0459)) (q (w 0x72015c1350371 0x2332002c019000a 0x6403c402d813e 0xfa01ec01d0036) (w 0xd1c18c4047800a 0x64005822d008e 0x11c0ba802a808f 0x7401e886d0e16)))) (q (q (q (w 0x642288005800a 0xae6e588ae803b 0x34116801d0002 0x317201ec019000a) (w 0x18342a5846f0272 0x119c30f8455190e 0x11e3878019001a 0x33447980bb0b9d)) (q (w 0x145c680834703aa 0x445582b513b6 0x119c0058233003a 0x1400c803d001a) (w 0x27c19188b2800b 0x9ca00ec0190016 0x640028875003e 0x38bc451401d803a))) (q (q (w 0x7600c8347003a 0x162c3f485f9052d 0x1c04326854b1d46 0x1b14385837902b2) (w 0x32401686cd072a 0x25c6e589a5004e 0x400283470a6a 0x8b404d801d0016)) (q (w 0x2f2c1a6401f8032 0x14f4084813d16ba 0x1ac422488f3009e 0x9e1a3800b003a) (w 0xe5401380b10059 0x7c0bd800100a2 0x14005801d068e 0x22bc2d58026803f))))))) (q (q (q (q (q (q (w 0x74000801f001a 0x1a0415c8e36804f 0x28421d875b005e 0x64c0d788471672) (w 0x1b9c02788ab0a2e 0x3445786cf0676 0x743588001003e 0x9c453402f8016)) (q (w 0x74000801f005e 0x4006802a804f 0x52a015c01f003a 0x147c07f8d290152) (w 0x1411283470dce 0x8b400688af0d9e 0x7c01589710032 0x1600e8001004e))) (q (q (w 0xe5438580b50339 0xb436084c90136 0x27c59785fd1b96 0x162200ec0050016) (w 0x6c1ca401f8e12 0xefc00f802d0822 0x2cbc42e84a70062 0x17f426485f5013e)) (q (w 0x74116800b000a 0x18c597401b8032 0xfc0288395013e 0x132400e822d0036) (w 0x2c00285fd0032 0x7600c84510037 0x746e58a41115d 0x11a00fc01b001a)))) (q (q (q (w 0x119c2088ad502ea 0x6400f822d0456 0x9e00d800d0016 0x8b4196852f032d) (w 0x82c6d6823f0f56 0x22cc46688650962 0x17f401388a71192 0x6c006800b000a)) (q (w 0x2ac17940278032 0x2c013805115aa 0x6400f822d0036 0x159405c8c628057) (w 0x35641ed80cb002e 0x281c63c802b0106 0xcec00e820b1a22 0x14456a85a90d92))) (q (q (w 0x17ec00f822d053a 0x6400d800b000a 0x40c116401d804e 0x229c45988cd0416) (w 0x3401382ed003a 0x6400285fd0036 0xd6c01d40058016 0x4a00cc8bf0017)) (q (w 0x1c0a64013800a 0xbe40de88ca8037 0x31200ec23b05ea 0xa145e588f3011e) (w 0x36c02a401f8516 0x9e0eb821502fa 0x46a015c09513cd 0x50404285210346))))) (q (q (q (q (w 0xb6002836f034e 0xbe011807b07e5 0x160c04f84390059 0x17ec627402d8026) (w 0x28c0158e788077 0x1b3c2c1809f10e6 0xd40d8402b800a 0x12041a6403d800a)) (q (w 0x7f45f981c9052a 0x279c01582470312 0x28c73c85fb038a 0x94439887d10f6) (w 0x18342c185ab006a 0xf400286cf013e 0xb404f800d1b16 0x21d2016c00504a6))) (q (q (w 0x6c0168005006a 0x17d40d3802a805b 0x3444084e9044a 0xae002809f006a) (w 0x279c43d83cf1585 0x158c01585fb099e 0x12c40068881044a 0xd42c18873013a)) (q (w 0xb4002809f09d2 0x33d408d402b8036 0xb3c0178071018e 0x17442b181a706de) (w 0xd443981e506b6 0x2f2016c005013e 0xb42fd835b1a66 0xac455800703ca)))) (q (q (q (w 0x1404f803510e6 0xd6c0638002805b 0xd443981e5005a 0x14003809f1156) (w 0xf600282e2805b 0xba201fc00505cd 0x1406e4047800a 0x13e00280e28097)) (q (w 0xb12028c00501d1 0x142a34055800a 0x16e002856280af 0xb0a031c0050581) (w 0x140d6406d800a 0x1ce00285d880df 0x179203ac0050bc1 0x143024077800a))) (q (q (w 0x1f6002862080f3 0x1aa203fc0050cd9 0x14378408b800a 0x23e0028704811b) (w 0x17a049c0050e45 0x144a3405f800a 0x25e00280c0812b 0x100a04cc0050fad)) (q (w 0x143e9409b800a 0x2860028460813b 0xffa051c00501cd 0x140d340a5800a) (w 0xd60028034814f 0xbba054c0050349 0x1401b40af800a 0x2c600282ce806f)))))) (q (q (q (q (q (w 0x4a2059c00502c5 0x140cf40b5800a 0x2e60028114816f 0x16205dc00504a5) (w 0x141354059800a 0xca4053805c800b 0x46c078806d007a 0x16c058802f00e2)) (q (w 0xb41b780a70ba2 0x21dc00581b2805f 0xac116800f006a 0x5a44d4403d805e) (w 0x12c00580ab0fda 0x18e44a2400b81f6 0xa0c03286690842 0x11c0c4803b03fe))) (q (q (w 0x279c37386270652 0x2c0d886cf0a76 0xd40e286bd0bf6 0x12c02a84a709d2) (w 0x16c087860d02ee 0x26c444a804c8017 0xd6c106863d0c76 0x82c2338ad50d9e)) (q (w 0xd40e2800d09da 0xbc01e800b013e 0x12c090400b805a 0x1d0c03f80f70046) (w 0x22fc012822c805f 0x5da012c00b0056 0xf602d80a70162 0x24e4197833f05c1)))) (q (q (q (w 0xa023c003157e 0xe1ad88cf0682 0x391c023825d03c5 0x24e431c86190bd6) (w 0x16a430086c7000e 0xf4003835b0006 0x6a2001c00b004a 0x82c00580030482)) (q (w 0x21ea001c025005a 0xd400580030482 0x13ac5444003804a 0x27c01a800d08ce) (w 0x94016820b0006 0x217c1a08a888007 0x2162005c003013e 0xac431800b082e))) (q (q (w 0xc04f822b0006 0x34436400b8056 0xe04f80030016 0x2e2d580350729) (w 0x6ca012c00d1175 0x5a4017402b801e 0x2841b78026805b 0xc05a80b3014e)) (q (w 0x24c0588022807b 0x11e00180a700b6 0x11a026c0030172 0x29c00085f5004e) (w 0x13400980030166 0x14c0024027807a 0xc01ec6cb015e 0x25c0e988d2808f))))) (q (q (q (q (w 0x27c0f280270006 0x11c009404d801a 0xd0400f83a280a7 0x9c04f85ab03ca) (w 0x8b200fc003015e 0x11c0578b6f0416 0x27c00f804d0006 0x2e005801f80a6)) (q (w 0xd443d85fb0449 0xc04b809f09d2 0x2bd200fc01f004e 0x1bc06580750652) (w 0x44c047808100ee 0x2c00f80130d96 0x22a001c00300b6 0x16408080390d2a))) (q (q (w 0x2e00180570146 0x356421183e101ed 0x28c04186070956 0x2a41f080408027) (w 0x2dc0b280f70122 0x61c030802f0246 0x21d200fc0a3010a 0x9e61788730016)) (q (w 0x9c452800b1161 0x144054803e8017 0x1b2c00a402780ae 0x13c0728b2a802b) (w 0x61c04281230096 0x11400c402f8006 0x404264802e8033 0x645c387e4805f)))) (q (q (q (w 0x6c431802f06b6 0x14b41d240198016 0xe60ad805e805f 0x13f4025804f01c9) (w 0x289c2a581010246 0xe643b80850072 0x13c26b80e51579 0x31dc04180cb0096)) (q (w 0x162c0af848d0fb6 0x21ea01fc5310b1e 0x13f461e83ed17ce 0x40443c803f0a96) (w 0x21e401c85fd0006 0x2c00c887710b2 0x13c01140198006 0x41c04281230096))) (q (q (w 0xdd404c40398172 0x152c3658037187a 0x1060898549006f 0xfa01ec03d0031) (w 0x21dc0838039006e 0x2e00c800b007a 0x21d445888870299 0x1d72005c0350016)) (q (w 0x3ca00cc349066a 0x2c007800b0a2e 0x49c03d80f68017 0x444011400f8242) (w 0x2e016800a806f 0x3e0b480a3001d 0x22f201ec03510f9 0x1c001802d029a)))))))) (q (q (q (q (q (w 0x6c01681b2807f 0x1544d3401b8016 0xc401184e117da 0x3c015402380ae) (w 0x40f28007029a 0x2c01f85f70036 0x22ec4828118801f 0x54051802700fa)) (q (w 0x56005806300ae 0x2c00a80390049 0x346a88000802b 0x174400a801f03ca) (w 0x3e0058003001e 0x2c016814d0055 0x7c0064007800e 0x6e00588d3002b))) (q (q (w 0x6c0ec80ff0fd5 0x1c007800b00c6 0x1c01a8880800f 0x2202003c0150016) (w 0x145c4628035029a 0x2c0f2400f8016 0x145c0a68878802b 0x8c4104401b8006)) (q (w 0x1c00581c505ea 0x37c5a381a8803f 0x1f8c31486d10026 0xd6414886eb0dce) (w 0x14d41ce83a316ba 0x840db84eb02c2 0x6c28b800b000e 0x6c400780150056)))) (q (q (q (w 0x3f40bc40218016 0x224277801e804f 0x1c35f85a516c2 0x50c1438018803f) (w 0x65403480870406 0x1c0778c470256 0xd4c00e80d08033 0x12a4011401d800e)) (q (w 0x109c056869900e6 0x19143038019003a 0x1cec00f887b0d82 0x12343b384330f1a) (w 0x38a42a5854d0aa2 0x57c240858f0b26 0x14d45c085fd0d7e 0x9c41e4019800e))) (q (q (w 0xf400c87db1ab2 0x28c2748517029a 0x3c00a802b0036 0x6601a800b0042) (w 0xac00c814d0175 0x3a00cc00b0a2e 0x42007c01900f2 0x4c3a284990cbe)) (q (w 0x1fb46ac8cbd0106 0x220400b80ab02d2 0xd404d809d0066 0x1c005800f012a) (w 0x44618800e8023 0x1ac004400f802a 0xfd43c587890e4e 0x2d845a380290092))))) (q (q (q (w 0x71401d818f1916 0x2c00381d1036e 0x132400740098006 0xf3c03381a88023) (w 0x1e341488b550012 0x1e74246846d13de 0x58470a8593005e 0x17f400085310a92)) (q (w 0x2354003800f0016 0x17f400081ab113e 0x1c0058d8b119a 0x3c0208003001e) (w 0x6cc0058881000e 0x23342fe8001004a 0x1c0058011001e 0x2d8446940098006))) (q (q (w 0x23344bf804307da 0x94001800b000e 0x17f46c580010356 0xc003800b119a) (w 0xda009c011001e 0x1fb40b980a5011a 0x1404c83531ac6 0x4c05786cb020e)) (q (w 0x17f400080251102 0x1c0058009119a 0x34001800f0022 0x350022) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h60 h62 h64 h76 h79 h92 h100 h108 h120 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1801 100),(R u120 Z2674 120)⟩,⟨⟨(R u76 Z184 76),Z4078,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1180,(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1384,(R Z2220 u108 108),Z3260⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1591 79),Z2429,Z3642⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1046 21),(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,Z1219,(R u120 (R u100 Z2049 100) 120),(R u121 Z2944 121)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u85 Z1482 85),Z2330,Z3327⟩,⟨Z921,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2487 u108 108),Z3704⟩⟩,⟨⟨⟨Z87,Z4034,Z87,Z87⟩,(R u21 Z1080 21),(R u101 Z1896 101),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z441 65),Z4135,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R u121 Z3036 121)⟩,⟨(R u14 Z688 14),(R u62 (R u14 Z1516 14) 62),Z2366,Z3489⟩,⟨Z943,(R u37 (R u1 Z1672 1) 37),Z2579,Z3818⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u120 Z2904 120)⟩,⟨Z495,(R Z1335 u92 92),(R Z2166 u108 108),(R u62 Z3178 62)⟩,⟨(R u14 Z793 14),Z1571,Z2409,Z3546⟩,⟨Z982,(R u100 Z1753 100),(R Z2619 u179 179),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3996,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,Z1817,(R u120 Z2680 120)⟩,⟨⟨(R u14 Z261 14),Z4084,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1190,(R u101 Z1998 101),(R u121 Z2932 121)⟩,⟨(R u79 Z550 79),(R Z1391 u92 92),(R u37 Z2281 37),(R u120 Z3298 120)⟩,⟨Z883,Z1597,Z2444,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u62 Z2770 62)⟩,⟨⟨(R Z377 u136 136),Z4117,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1223 120),(R u100 Z2055 100),(R u121 Z2982 121)⟩,⟨Z618,Z1500,(R u14 Z2336 14),Z3372⟩,⟨Z925,Z1641,(R u121 Z2516 121),Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4039,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1102 u150 150),Z1905,(R u120 Z2839 120)⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,(R u121 Z1277 121),Z2117,(R u121 Z3040 121)⟩,⟨(R u79 Z758 79),(R u62 (R u14 Z1520 14) 62),(R (R Z2381 u78 78) u126 126),Z3496⟩,⟨Z954,(R u101 (R u65 Z1698 65) 101),Z2590,Z3825⟩⟩,⟨⟨⟨Z153,Z4059,Z153,Z153⟩,(R u21 Z1143 21),Z1958,(R u120 Z2908 120)⟩,⟨Z505,Z1339,Z2170,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1577 u15 15),Z2414,Z3606⟩,⟨Z986,Z1758,Z2641,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1031,(R u100 Z1850 100),(R u100 Z2689 100)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4088,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1199,Z2026,(R u121 Z2936 121)⟩,⟨(R u79 Z556 79),(R u21 Z1452 21),(R u101 Z2307 101),(R (R Z3313 u124 124) u126 126)⟩,⟨Z897,Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4023,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u37 Z1885 37),(R u120 Z2791 120)⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,Z1229,(R u57 Z2067 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u79 Z660 79),(R u14 Z1506 14),(R u14 Z2342 14),Z3418⟩,⟨Z929,(R Z1653 u92 92),Z2551,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R u37 Z1910 37),Z2850⟩,⟨⟨Z469,Z4149,Z469,Z469⟩,Z1296,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u79 Z771 79),(R (R Z1551 u78 78) u126 126),Z2387,Z3506⟩,⟨Z967,Z1729,Z2594,Z3898⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4066,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R u57 Z2919 57)⟩,⟨Z532,Z1353,(R (R Z2191 u44 44) u171 171),Z3231⟩,⟨(R u76 Z820 76),(R u79 Z1582 79),(R u79 Z2418 79),Z3611⟩,⟨Z992,Z1784,Z2645,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u92 92),(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z333,Z4092,Z333,Z333⟩,Z1214,(R u100 Z2044 100),(R u121 Z2940 121)⟩,⟨(R u76 Z593 76),(R Z1470 u157 157),(R u101 Z2320 101),Z3321⟩,⟨Z903,Z1620,(R Z2483 u108 108),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4027,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),Z2806⟩,⟨⟨(R u1 Z415 1),Z4128,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u57 Z3012 57)⟩,⟨(R u14 Z678 14),(R u14 Z1512 14),(R u14 Z2347 14),Z3430⟩,⟨Z934,(R Z1657 u92 92),(R (R Z2563 u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R u37 Z1915 37),(R u120 Z2894 120)⟩,⟨Z479,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2152,(R u121 Z3143 121)⟩,⟨(R u79 Z776 79),Z1558,Z2399,Z3522⟩,⟨Z971,(R u100 Z1749 100),Z2613,Z3902⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4071,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1168 85),(R u37 Z1973 37),(R u57 Z2924 57)⟩,⟨(R u76 Z541 76),(R (R Z1364 u28 28) u155 155),(R (R Z2195 u44 44) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1586,Z2425,Z3633⟩,⟨Z1005,(R u100 Z1796 100),Z2651,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1015 u28 28) u148 148),Z1808,(R u100 Z2676 100)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4081,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1182,(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u76 Z546 76),(R Z1388 u92 92),(R Z2221 u108 108),Z3261⟩,⟨(R u85 (R u65 Z868 65) 85),Z1592,Z2435,Z3644⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1049 21),(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z369,Z4114,Z369,Z369⟩,Z1220,(R u120 Z2051 120),(R u121 Z2945 121)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u85 Z1487 85),(R u62 Z2332 62),Z3328⟩,⟨Z922,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2488,Z3752⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,(R u21 Z1081 21),(R u101 Z1898 101),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨(R (R u14 Z695 14) u142 142),(R u14 Z1517 14),(R (R Z2378 u78 78) u126 126),Z3491⟩,⟨Z944,(R u37 (R u1 Z1677 1) 37),Z2583,Z3820⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R u120 Z2905 120)⟩,⟨(R u76 Z499 76),(R Z1336 u92 92),(R Z2167 u108 108),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z797,(R Z1574 u15 15),Z2411,Z3559⟩,⟨Z983,(R u100 Z1754 100),(R Z2620 u179 179),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3997,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1022,(R u100 Z1845 100),(R u100 Z2683 100)⟩,⟨⟨(R Z270 u5 5),Z4085,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1193,Z2009,(R u121 Z2933 121)⟩,⟨(R u79 Z551 79),(R Z1392 u92 92),(R u37 Z2290 37),(R u120 Z3299 120)⟩,⟨Z894,(R u79 Z1598 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4019,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u37 Z1878 37),(R u62 Z2771 62)⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,(R u120 Z1226 120),(R u120 (R u100 Z2056 100) 120),Z2999⟩,⟨(R (R Z644 u5 5) u15 15),Z1501,(R u62 (R u14 Z2339 14) 62),Z3380⟩,⟨Z926,Z1646,Z2541,Z3757⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R u120 Z2840 120)⟩,⟨⟨Z459,Z4143,Z459,Z459⟩,(R u121 Z1280 121),Z2124,(R u121 Z3041 121)⟩,⟨(R u79 Z760 79),Z1527,Z2382,Z3500⟩,⟨Z956,(R u101 (R u65 Z1703 65) 101),Z2591,Z3854⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4060,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1144 21),(R u37 Z1959 37),(R u120 Z2909 120)⟩,⟨(R Z510 u78 78),(R Z1340 u92 92),Z2181,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z811 79),(R Z1578 u15 15),(R u79 Z2415 79),Z3608⟩,⟨Z988,Z1763,Z2642,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4001,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1036 u92 92),(R u100 Z1851 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4089,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1205 u56 56),(R (R Z2034 u36 36) u56 56),(R u121 Z2937 121)⟩,⟨(R u79 Z557 79),(R u21 Z1458 21),(R u101 Z2310 101),Z3317⟩,⟨Z898,Z1608,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4024,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2792 120)⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,Z1235,(R u57 Z2070 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z669 u69 69) u78 78),(R u62 Z1507 62),(R u62 Z2343 62),Z3424⟩,⟨Z930,(R Z1654 u92 92),Z2553,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2852⟩,⟨⟨(R u14 Z476 14),Z4153,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u79 Z772 79),Z1553,Z2388,Z3517⟩,⟨Z968,Z1732,Z2600,Z3899⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4068,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1159 85),(R u37 Z1970 37),(R u57 Z2921 57)⟩,⟨(R (R Z533 u12 12) u15 15),Z1358,(R (R Z2192 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u76 Z821 76),Z1583,Z2420,Z3612⟩,⟨Z993,Z1785,Z2646,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1040 u92 92),(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z334 79),Z4093,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1215 120),(R u120 Z2045 120),(R u121 Z2941 121)⟩,⟨(R u76 Z596 76),(R u85 Z1475 85),(R u101 Z2322 101),Z3322⟩,⟨Z906,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2484 u108 108),Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u101 Z1892 101),Z2823⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1248 57),Z2086,(R u57 Z3013 57)⟩,⟨(R u14 Z683 14),(R u62 Z1513 62),(R u62 (R u14 Z2348 14) 62),Z3446⟩,⟨Z936,(R Z1658 u92 92),(R (R Z2565 u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4051,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u120 Z2899 120)⟩,⟨(R Z483 u12 12),(R (R Z1313 u58 58) u154 154),Z2161,(R u121 Z3144 121)⟩,⟨Z777,Z1560,(R Z2404 u15 15),Z3524⟩,⟨Z972,(R u100 Z1750 100),(R Z2615 u179 179),Z3903⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4072,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1169 85),(R u37 Z1974 37),(R u57 Z2925 57)⟩,⟨(R u76 Z542 76),(R (R Z1365 u28 28) u155 155),(R Z2217 u108 108),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1587 79),(R u79 Z2426 79),Z3635⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1797 100),(R u60 Z2656 60),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3992,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1016,Z1809,Z2677⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4082,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1187,(R u101 Z1995 101),(R u121 Z2930 121)⟩,⟨(R u76 Z547 76),(R Z1389 u92 92),Z2222,Z3262⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1595 79),Z2437,Z3645⟩⟩,⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u21 Z1050 21),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z370,Z4115,Z370,Z370⟩,(R u120 Z1221 120),Z2052,(R u121 Z2980 121)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u85 Z1488 85),(R u14 Z2333 14),Z3351⟩,⟨Z923,Z1634,(R u57 Z2490 57),Z3754⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4036,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u101 Z1901 101),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨(R u79 Z753 79),(R u62 Z1518 62),(R (R Z2379 u78 78) u126 126),Z3493⟩,⟨Z945,(R u37 (R u1 Z1678 1) 37),Z2588,Z3821⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u120 Z2906 120)⟩,⟨(R u76 Z500 76),(R Z1337 u92 92),Z2168,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 (R u76 Z808 76) 79),Z1575,(R u79 Z2412 79),Z3560⟩,⟨Z984,Z1755,Z2627,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1027,(R u100 Z1847 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z285,Z4086,Z285,Z285⟩,Z1194,Z2011,(R u121 Z2934 121)⟩,⟨Z554,Z1393,(R Z2299 u173 173),Z3300⟩,⟨Z895,(R u79 Z1599 79),(R (R Z2457 u44 44) u176 176),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4020,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),(R u37 Z1879 37),(R u62 Z2773 62)⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,(R u120 Z1227 120),(R u120 Z2057 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u79 Z656 79),(R u14 Z1503 14),Z2340,Z3412⟩,⟨Z927,Z1647,Z2547,Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4041,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R u120 Z2841 120)⟩,⟨⟨(R u14 Z465 14),Z4147,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1282,Z2135,Z3105⟩,⟨(R u79 Z767 79),Z1537,Z2383,Z3501⟩,⟨Z957,(R u101 (R u65 Z1704 65) 101),Z2592,Z3866⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4064,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1154 u151 151),(R u37 Z1960 37),(R u120 Z2910 120)⟩,⟨Z512,Z1341,Z2183,Z3211⟩,⟨(R u79 Z812 79),(R Z1579 u15 15),Z2416,Z3609⟩,⟨Z989,Z1765,Z2643,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1037 u92 92),(R u100 Z1854 100),Z2700⟩,⟨⟨Z300,Z4090,Z300,Z300⟩,(R Z1206 u56 56),(R u100 Z2042 100),(R u121 Z2938 121)⟩,⟨Z558,(R u21 Z1461 21),(R u101 Z2311 101),Z3318⟩,⟨Z899,Z1609,Z2475,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1069 85),(R u101 Z1889 101),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u57 Z3010 57)⟩,⟨(R u14 Z674 14),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z2345 14) 62),Z3425⟩,⟨Z932,(R Z1655 u92 92),Z2560,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u37 Z1912 37),Z2858⟩,⟨⟨(R u14 Z477 14),Z4160,(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2142 u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u79 Z773 79),Z1554,Z2390,Z3519⟩,⟨Z969,(R Z1734 u36 36),Z2601,Z3900⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4069,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1166 85),(R u37 Z1971 37),(R u57 Z2922 57)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1362 u28 28) u155 155),(R (R Z2193 u44 44) u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u76 Z822 76),Z1584,(R u79 Z2421 79),Z3613⟩,⟨Z996,(R Z1787 u36 36),Z2647,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1041 u92 92),(R u100 Z1867 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z335 79),Z4094,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1216,Z2046,(R u121 Z2942 121)⟩,⟨(R (R u76 Z612 76) u92 92),(R u85 Z1478 85),Z2325,Z3323⟩,⟨Z908,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2485,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4029,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u101 Z1894 101),Z2824⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R u57 Z3014 57)⟩,⟨(R u14 Z684 14),(R u14 Z1514 14),(R u62 (R u14 Z2349 14) 62),Z3449⟩,⟨Z941,Z1659,(R (R Z2567 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4052,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u101 Z1933 101),(R u120 Z2900 120)⟩,⟨(R u76 Z488 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2164 u108 108),(R u121 Z3150 121)⟩,⟨(R u14 Z791 14),Z1562,(R Z2406 u15 15),Z3525⟩,⟨Z979,(R u100 Z1751 100),(R Z2616 u179 179),Z3904⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4073,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1170 85),(R Z1983 u167 167),(R u57 Z2926 57)⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R Z1366 u28 28) u155 155),(R Z2218 u108 108),Z3258⟩,⟨(R u21 (R u1 Z847 1) 21),Z1588,(R u79 Z2427 79),Z3639⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1799 100),(R u60 Z2662 60),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3995,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1018,Z1811,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u14 Z258 14),Z4083,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1188,(R u101 Z1997 101),(R u121 Z2931 121)⟩,⟨(R u76 Z548 76),(R Z1390 u92 92),(R u37 Z2278 37),Z3263⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1596 79),Z2439,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1057 21),(R u37 Z1874 37),Z2753⟩,⟨⟨(R Z374 u136 136),Z4116,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1222,(R u120 (R u100 Z2054 100) 120),(R u121 Z2981 121)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1496,(R u62 Z2335 62),Z3359⟩,⟨Z924,Z1640,Z2511,Z3755⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z447 65),Z4141,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨(R u79 Z757 79),(R u62 (R u14 Z1519 14) 62),(R (R Z2380 u78 78) u126 126),Z3495⟩,⟨Z946,(R u101 (R u65 Z1692 65) 101),Z2589,Z3823⟩⟩,⟨⟨⟨Z147,Z4058,Z147,Z147⟩,(R u21 Z1142 21),Z1957,(R u120 Z2907 120)⟩,⟨(R u76 Z501 76),(R Z1338 u92 92),(R Z2169 u108 108),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 (R u76 Z809 76) 79),(R Z1576 u15 15),Z2413,Z3561⟩,⟨Z985,Z1757,Z2639,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,(R u100 Z1848 100),(R u120 Z2686 120)⟩,⟨⟨Z286,Z4087,Z286,Z286⟩,Z1196,Z2020,(R u121 Z2935 121)⟩,⟨(R u79 Z555 79),(R u21 Z1449 21),(R u101 Z2304 101),(R u120 Z3310 120)⟩,⟨Z896,Z1601,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4021,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R u37 Z1880 37),(R Z2776 u56 56)⟩,⟨⟨Z404,Z4123,Z404,Z404⟩,(R u120 Z1228 120),Z2064,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u79 Z657 79),(R u62 Z1504 62),(R u62 Z2341 62),Z3417⟩,⟨Z928,Z1648,Z2548,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),(R u37 Z1908 37),Z2849⟩,⟨⟨(R u14 Z466 14),Z4148,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1288,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u79 Z768 79),(R (R Z1550 u78 78) u126 126),Z2385,Z3505⟩,⟨Z959,Z1712,Z2593,Z3868⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4065,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u120 Z2911 120)⟩,⟨Z528,Z1352,Z2188,Z3226⟩,⟨(R u79 Z813 79),Z1580,(R u79 Z2417 79),Z3610⟩,⟨Z990,Z1782,Z2644,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u100 Z1857 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z331 79),Z4091,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1213,(R u120 (R u100 Z2043 100) 120),(R u121 Z2939 121)⟩,⟨(R u76 Z592 76),(R u21 Z1462 21),(R u101 Z2317 101),Z3319⟩,⟨Z901,Z1614,(R Z2482 u108 108),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),(R u101 Z1890 101),(R Z2804 u126 126)⟩,⟨⟨(R u1 Z414 1),Z4127,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u57 Z3011 57)⟩,⟨(R u14 Z677 14),Z1511,(R u62 Z2346 62),Z3427⟩,⟨Z933,Z1656,(R (R Z2562 u58 58) u178 178),Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u120 Z2888 120)⟩,⟨⟨(R u14 Z478 14),Z4161,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R u79 Z775 79),Z1557,Z2394,Z3521⟩,⟨Z970,(R Z1735 u36 36),Z2606,Z3901⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4070,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1363 u28 28) u155 155),(R (R Z2194 u44 44) u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨Z830,(R u79 Z1585 79),(R u79 Z2424 79),Z3632⟩,⟨Z1002,(R Z1788 u36 36),(R u60 Z2649 60),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4101,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1217 120),(R u100 Z2048 100),(R u121 Z2943 121)⟩,⟨(R (R u76 Z613 76) u108 108),(R u85 Z1481 85),Z2329,Z3325⟩,⟨Z920,(R (R Z1630 u64 64) u160 160),(R Z2486 u108 108),Z3703⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4033,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u101 Z1895 101),(R Z2827 u56 56)⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,(R u121 Z2096 121),(R u57 Z3015 57)⟩,⟨(R u14 Z687 14),(R u62 Z1515 62),Z2356,Z3488⟩,⟨Z942,(R u37 (R u1 Z1666 1) 37),Z2577,Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4054,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R u120 Z2903 120)⟩,⟨(R u76 Z489 76),Z1331,(R Z2165 u108 108),(R u62 Z3166 62)⟩,⟨(R u14 Z792 14),Z1566,(R Z2408 u15 15),Z3545⟩,⟨Z980,(R u100 Z1752 100),(R Z2618 u179 179),Z3905⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4074,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1379,(R Z2219 u108 108),Z3259⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1589 79),(R u79 Z2428 79),Z3641⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1800 100),(R (R Z2670 u36 36) u56 56),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
