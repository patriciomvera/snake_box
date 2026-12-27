import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s2755209 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138553498501216) (lf 155653) (lf 155653)) (lf 15906349229) (lf 123709085573265) (lf 16712114393)) (node (lf 918828891648401540) (lf 12819161239) (lf 6241869853) (lf 3309861)) (node (lf 102814874558611) (lf 8523341871) (lf 486445941139456036) (lf 3219847)) (node (lf 55528894275589) (lf 15637995657) (lf 139104127590573) (lf 11274838056))) (node (node (node (lf 2483101701) (lf 16913358972) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 6107619411) (lf 2072701)) (node (lf 1204243) (lf 12819341499) (lf 6510338135) (lf 3195187)) (node (lf 6375858209) (lf 35738289143840) (lf 131407277777063) (lf 15771762704)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 125356405981236))) (node (node (lf 1543577607) (lf 97318390276241) (lf 51682885648406) (lf 69827176415294)) (node (lf 237589) (lf 35738221912093) (lf 140202699612375) (lf 3342663)) (node (lf 2214830097) (lf 1630403) (lf 128108608659625) (lf 15771861020)) (node (lf 468400752277356552) (lf 7315497029) (lf 2007267) (lf 138551351017536))) (node (node (lf 1140924421) (lf 12550824083) (lf 16711950553) (lf 3326211)) (node (lf 712727) (lf 106115557073053) (lf 123709958062240) (lf 3318163)) (node (lf 1335331) (lf 12027736546106338197510) (lf 1941739) (lf 15033720928)) (node (lf 1532079) (lf 7449862223) (lf 16712114357) (lf 16913031292)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772450916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 14027432081) (lf 8389615707)) (node (lf 113809185431687) (lf 2039989) (lf 68725987057741) (lf 3227943)) (node (lf 119859250946194) (lf 17114341567) (lf 9003074085041039229092) (lf 9663963152)) (node (lf 95119098552453) (lf 1044953874766020804) (lf 69826438291503) (lf 125355600674856))) (node (node (node (lf 4630814725) (lf 139654620758136) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 14698569875) (lf 68727664771132)) (node (lf 5570224147) (lf 16845856923) (lf 69825364451415) (lf 3178813)) (node (lf 423372451980984334) (lf 12953575601) (lf 9076870068535266394310) (lf 10469269532)) (node (lf 15503515783) (lf 1925325) (lf 130857723101360) (lf 136351522422836))) (node (node (lf 4764917767) (lf 12953460905) (lf 122609976631495) (lf 1148555360443678910)) (node (lf 1946329093) (lf 68723570810925) (lf 1144036915530088654) (lf 3260747)) (node (lf 53328528777233) (lf 6778626117) (lf 16712016103) (lf 11274616867)) (node (lf 483373) (lf 15906513101) (lf 2023651) (lf 15033172035))) (node (node (lf 11342520455) (lf 32988906012708) (lf 6241869907) (lf 3326217)) (node (lf 14429642887) (lf 139100905971885) (lf 1859683) (lf 3195245)) (node (lf 811043) (lf 15503909063) (lf 1941613) (lf 15436374118)) (node (lf 3288703013) (lf 16040730831) (lf 1135043461982748852) (lf 125358687682646)))) (node (node (node (node (lf 1597573) (lf 15435915366) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 1843409) (lf 114248139091603012690067514)) (node (lf 1187857) (lf 12953493673) (lf 8389369885) (lf 3195179)) (node (lf 51129237020685) (lf 1144019871287689390) (lf 9003074085041038983332) (lf 105562780467216)) (node (lf 125906229436549) (lf 1044953874766020744) (lf 17114718439) (lf 136350717116456))) (node (node (lf 13221568645) (lf 26941055115281) (lf 6241689621) (lf 1139548161054703804)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 6376054863) (lf 3350935)) (node (lf 4362346525) (lf 12953460897) (lf 1908841) (lf 105563585773596)) (node (lf 22542605918217) (lf 1794243) (lf 1007699) (lf 13087801408))) (node (node (lf 13355786375) (lf 1466419) (lf 8191327264458147414166) (lf 9408965512754617893054)) (node (lf 99516339626117) (lf 95509714830349899919622172) (lf 53332622934096) (lf 3211601)) (node (lf 6510092321) (lf 13758931077) (lf 15638241449) (lf 12885426211)) (node (lf 483363) (lf 1062963875027648652) (lf 2056403) (lf 15435874371))) (node (node (lf 756683911430455428) (lf 12685058213) (lf 4501428942933745877018) (lf 3244303)) (node (lf 2214764553) (lf 9298010295745849426076) (lf 8634112179769926238370) (lf 3162479)) (node (lf 1859747) (lf 127008023044231) (lf 13429788191944845393964) (lf 16643981347)) (node (lf 7315234853) (lf 16040714383) (lf 2040055) (lf 136353804124246)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 1728595) (lf 17114816731)) (node (lf 97317584773257) (lf 4094124083) (lf 69825498701915) (lf 3326251)) (node (lf 846764701413179532) (lf 35738356162593) (lf 495453140528414790) (lf 123154966773776)) (node (lf 56628003282983) (lf 745549) (lf 17114718383) (lf 12080144436))) (node (node (lf 13221798021) (lf 11215908654132681342992) (lf 6174572564) (lf 139104597409980)) (node (lf 172051) (lf 68723570860061) (lf 140202833862875) (lf 3342661)) (node (lf 794657) (lf 581699) (lf 66527500738601) (lf 123155772080156)) (node (lf 57727649128457) (lf 5436448837) (lf 679987) (lf 126456722931776))) (node (node (lf 13356032135) (lf 1482931) (lf 9076798001593970114710) (lf 3227907)) (node (lf 1237015) (lf 103916399665309) (lf 53332488618016) (lf 3244381)) (node (lf 123708011454621) (lf 1630279) (lf 893035) (lf 1597603)) (node (lf 1417379) (lf 7449747535) (lf 1728691) (lf 1597547))) (node (node (lf 112709673787525) (lf 9002857884217955877012) (lf 1126021967331868826) (lf 3326235)) (node (lf 2147663880) (lf 4362592303) (lf 59930430971973) (lf 3309935)) (node (lf 29139809902597) (lf 13356277897) (lf 16980484301) (lf 17046683683)) (node (lf 15906250925) (lf 1513254010252525584) (lf 16577781975) (lf 126458870415456))))) (node (node (node (node (node (lf 155655) (lf 139653010145376) (lf 155655) (lf 155655)) (lf 15906218125) (lf 14027448465) (lf 1121531563521933528)) (node (lf 1171471) (lf 1107989973884518550) (lf 6510321741) (lf 3326245)) (node (lf 120407060603027) (lf 12953575611) (lf 468429893160960036) (lf 3309947)) (node (lf 88253503491431971867082756) (lf 14564335813) (lf 9298226494919463764140) (lf 13087604776))) (node (node (node (lf 4630585349) (lf 17046683755) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 5839151123) (lf 68726792364093)) (node (lf 1543675923) (lf 12685107355) (lf 69825498701903) (lf 3227955)) (node (lf 6375858199) (lf 292768064666468384) (lf 128108608413863) (lf 136349106503696)) (node (lf 15503532199) (lf 1695949) (lf 130857723298000) (lf 126455917625396))) (node (node (lf 2617319431) (lf 11879686313) (lf 47834259308566) (lf 69826371108926)) (node (lf 3556941829) (lf 68723839311917) (lf 140202699579599) (lf 3162443)) (node (lf 4362346525) (lf 1728707) (lf 16712016103) (lf 136349911810076)) (node (lf 11879653541) (lf 5167947789) (lf 2007251) (lf 139650862661696))) (node (node (lf 2751537157) (lf 1482805) (lf 136354476007638) (lf 3350935)) (node (lf 5838659591) (lf 139101174472877) (lf 123709957996704) (lf 3228003)) (node (lf 303139) (lf 14430101703) (lf 1958123) (lf 15301640227)) (node (lf 1532067) (lf 6375989263) (lf 16980549861) (lf 17046683715)))) (node (node (node (node (lf 1106053) (lf 136354743648356) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 15101206733) (lf 8389615675)) (node (lf 113811198713999) (lf 1581225) (lf 68725987057693) (lf 3309863)) (node (lf 1286173) (lf 140200686117039) (lf 8707908163813707907236) (lf 10939924496)) (node (lf 125905692598437) (lf 972891882010476680) (lf 69826438094895) (lf 126455112319016))) (node (node (node (lf 2508919334607006007301) (lf 139654889193596) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 35737416622121) (lf 981902380672499858) (lf 563017030879117372)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 6376087639) (lf 3195197)) (node (lf 423372451980951566) (lf 12953575585) (lf 9076870068535266394278) (lf 10940022812)) (node (lf 8486285992611741450374) (lf 1695939) (lf 130857454665904) (lf 138550545711156))) (node (node (lf 4765048839) (lf 11879653521) (lf 122609976631447) (lf 1148555360443547838)) (node (lf 3557007381) (lf 68723570810909) (lf 1843297) (lf 3293515)) (node (lf 53330676293661) (lf 6778560517) (lf 15638257833) (lf 11275624488)) (node (lf 876589) (lf 15906480325) (lf 2023635) (lf 15033983072))) (node (node (lf 9731907717) (lf 32988906012692) (lf 8255152219) (lf 3195149)) (node (lf 117657878806662) (lf 139100905971869) (lf 6913040483) (lf 3244397)) (node (lf 1351843) (lf 14430036103) (lf 68726792429645) (lf 1925155)) (node (lf 4094042157) (lf 14966972615) (lf 17114800375) (lf 126458199326806)))) (node (node (node (node (lf 1335431) (lf 15772467302) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 15101206673) (lf 17114833147)) (node (lf 26939175854089) (lf 136352328220840) (lf 105181121531399715726917660) (lf 3244331)) (node (lf 3394471143134332092428) (lf 1581121) (lf 1892455) (lf 9664225296)) (node (lf 6641602578041397330052) (lf 1044953874766004360) (lf 16040911055) (lf 138549740404776))) (node (node (lf 11074117765) (lf 35737416605713) (lf 6174687300) (lf 139105000128700)) (node (lf 1220629) (lf 68723839311931) (lf 8523604055) (lf 3178821)) (node (lf 6509830173) (lf 869299194305052832) (lf 66527500755045) (lf 10469531676)) (node (lf 26940786663433) (lf 1925339) (lf 1007667) (lf 117660629778496))) (node (node (lf 10134610055) (lf 3959857203) (lf 9076798002144061571222) (lf 3162371)) (node (lf 98966516703378) (lf 95509714816837451367415836) (lf 436900847076114464) (lf 3244369)) (node (lf 53330676293649) (lf 15369543813) (lf 16712016101) (lf 12886237248)) (node (lf 876603) (lf 1695823) (lf 2056371) (lf 15436636262))) (node (node (lf 9887797121270329483268) (lf 12685058197) (lf 14967070931) (lf 3244315)) (node (lf 17593662603272) (lf 1564735) (lf 1876069) (lf 3211631)) (node (lf 1351717) (lf 8486466157489704943750) (lf 16980484325) (lf 16644333688)) (node (lf 7315365933) (lf 1712209) (lf 17114783975) (lf 138552827412566)))) (node (node (node (node (lf 873787397950718084) (lf 16643981419) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 712787) (lf 17114816699)) (node (lf 7674638247921714299016) (lf 4094124059) (lf 6510338139) (lf 3178801)) (node (lf 4228128795) (lf 35738221944865) (lf 495453140528414758) (lf 125353990062096)) (node (lf 56627600613383) (lf 876621) (lf 16040714415) (lf 13087703092))) (node (node (lf 7231862348606289805445) (lf 11879702697) (lf 1761367) (lf 2089087)) (node (lf 3556941843) (lf 35738221977645) (lf 123710025162959) (lf 3211591)) (node (lf 4362346513) (lf 680003) (lf 15638257893) (lf 125354795368476)) (node (lf 468400752277372964) (lf 6241787981) (lf 67076786634802) (lf 12885778496))) (node (node (lf 1122313) (lf 12148170899) (lf 15101272279) (lf 3252619)) (node (lf 188435) (lf 139100906021045) (lf 123710025179297) (lf 3277149)) (node (lf 123708011454609) (lf 56630687948871) (lf 909419) (lf 14362001443)) (node (lf 1532077) (lf 5436465167) (lf 9224480056518695862450) (lf 16643981379))) (node (node (lf 95118293082253) (lf 1564839) (lf 6510321755) (lf 3178789)) (node (lf 2147647496) (lf 69823350956079) (lf 57731139018789) (lf 3342703)) (node (lf 55528894308389) (lf 14564335815) (lf 16980484269) (lf 17046986878)) (node (lf 12684992677) (lf 15101206735) (lf 2023655) (lf 15033262176))))) (node (node (node (node (node (lf 286727) (lf 126459138850916) (lf 286727) (lf 286727)) (lf 8707709976289488437388) (lf 15101206733) (lf 2056315)) (node (lf 1140973575) (lf 1581237) (lf 8389402717) (lf 3162407)) (node (lf 120409073885339) (lf 140200686117051) (lf 486445941139210276) (lf 3342715)) (node (lf 88255274378863047984037892) (lf 14027366537) (lf 1957999) (lf 117659019165736))) (node (node (node (lf 1409392645) (lf 17047576702) (lf 1409392645) (lf 1409392645)) (lf 16040452239) (lf 14698602707) (lf 68727664902236)) (node (lf 3422724115) (lf 12819325083) (lf 6510338127) (lf 3277107)) (node (lf 279240770828025870) (lf 35738289045536) (lf 127008828350631) (lf 138548129792016)) (node (lf 11745419399) (lf 1679555) (lf 130857723297968) (lf 12080472116))) (node (node (lf 4764803079) (lf 12953460909) (lf 51682885550102) (lf 140203773386943)) (node (lf 172037) (lf 68723839311901) (lf 1008928926708973774) (lf 3195211)) (node (lf 6509830173) (lf 1859779) (lf 1908967) (lf 138548935098396)) (node (lf 8560081976655523119240) (lf 7315628109) (lf 2007219) (lf 14362001475))) (node (node (lf 2751602697) (lf 33538661834789) (lf 1794139) (lf 3178761)) (node (lf 5838659591) (lf 139101174472861) (lf 1013431976446263456) (lf 3309923)) (node (lf 319523) (lf 15503843527) (lf 1925347) (lf 15302156388)) (node (lf 1053944579064430754) (lf 14027448519) (lf 16980549813) (lf 17047249022)))) (node (node (node (node (lf 1204357) (lf 138553766936676) (lf 1204357) (lf 1204357)) (lf 3288719375) (lf 123709085556881) (lf 8523833435)) (node (lf 113259362508934) (lf 2040001) (lf 8389369933) (lf 3326247)) (node (lf 51129505521685) (lf 17114325179) (lf 9003056068993060733092) (lf 92368640737296)) (node (lf 125906229469349) (lf 1044949476048404616) (lf 13503516619794991923246) (lf 11275165736))) (node (node (lf 9463472261) (lf 35737416622097) (lf 6241804357) (lf 68726725247036)) (node (lf 10403111059) (lf 1548349) (lf 8523604059) (lf 3277117)) (node (lf 1318945) (lf 12953559217) (lf 9076843046387410583718) (lf 92369446043676)) (node (lf 1384489) (lf 1794255) (lf 129757943038128) (lf 139650057355316))) (node (node (lf 10134560903) (lf 12953460881) (lf 122609976533143) (lf 1148555359906676926)) (node (lf 3556941829) (lf 68723570745373) (lf 53332690051153) (lf 3342667)) (node (lf 4362346513) (lf 11953940561512599404548) (lf 16712016101) (lf 12080021539)) (node (lf 385059) (lf 13758931085) (lf 2023603) (lf 15301640259))) (node (node (lf 11342520453) (lf 29140413874196) (lf 6376087635) (lf 3326221)) (node (lf 2214780949) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 1368227) (lf 15503777927) (lf 68726792429613) (lf 1335403)) (node (lf 7315267629) (lf 16040714439) (lf 16712130791) (lf 14362173526)))) (node (node (node (node (lf 1597575) (lf 136354877866086) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 1712273) (lf 16980599003)) (node (lf 44533509398541) (lf 1531963) (lf 1826911) (lf 3260715)) (node (lf 720662262378037388) (lf 35738356260913) (lf 61029942616135) (lf 13087408144)) (node (lf 8412490009117514285188) (lf 647245) (lf 16040911023) (lf 139649252048936))) (node (node (lf 13221601413) (lf 35737416572945) (lf 6174687252) (lf 139105000063164)) (node (lf 1946329107) (lf 33539064504349) (lf 8523604047) (lf 3227973)) (node (lf 270353) (lf 1597507) (lf 57731273498665) (lf 13087506460)) (node (lf 26940786647049) (lf 1053962173398220994) (lf 811091) (lf 123158187999296))) (node (node (lf 11208351879) (lf 3557187603) (lf 9076770979996205891734) (lf 3187075)) (node (lf 98966046916740) (lf 106115557187741) (lf 53332622934048) (lf 3293521)) (node (lf 106113677893777) (lf 125907840311429) (lf 2040041) (lf 548899)) (node (lf 10994736881380318609442) (lf 5436465223) (lf 1859795) (lf 876611))) (node (node (lf 9887797121271134789636) (lf 12148056213) (lf 14967070875) (lf 3277083)) (node (lf 2147663892) (lf 4362592315) (lf 59930162520133) (lf 3244399)) (node (lf 29140078370853) (lf 14027382981) (lf 15906676941) (lf 16912449571)) (node (lf 11879686309) (lf 53331750412305) (lf 17114783959) (lf 139652339056726)))) (node (node (node (node (lf 1089541) (lf 16644923512) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 745555) (lf 16846119099)) (node (lf 7674638256168252850312) (lf 8254890043) (lf 53332690001999) (lf 3211569)) (node (lf 4228128791) (lf 292768064666468384) (lf 468430992672604198) (lf 126453501706256)) (node (lf 10846892702916925472774) (lf 745551) (lf 140203773452495) (lf 117659824472116))) (node (node (lf 1105927) (lf 12953460911) (lf 52232641372183) (lf 69827176546398)) (node (lf 1946329093) (lf 35738221977629) (lf 140202833862871) (lf 3227975)) (node (lf 6509830161) (lf 811075) (lf 136904835916005) (lf 126454307012636)) (node (lf 468396903785332744) (lf 7315529805) (lf 2023669) (lf 15772155968))) (node (node (lf 1140924423) (lf 1532083) (lf 136904298930391) (lf 3260675)) (node (lf 5838659603) (lf 139100906021021) (lf 123709958062288) (lf 3293533)) (node (lf 105563922071696) (lf 56630687883271) (lf 876643) (lf 14362632278)) (node (lf 1925293) (lf 6375989319) (lf 16980582645) (lf 16644595832))) (node (node (lf 112710479126669) (lf 1564823) (lf 68725987057755) (lf 3227941)) (node (lf 1269787) (lf 8523358271) (lf 59930162274341) (lf 3252619)) (node (lf 55528088969221) (lf 15638077639) (lf 15906480301) (lf 98967321215016)) (node (lf 11611185293) (lf 1712335) (lf 2023639) (lf 15772418144))))) (node (node (node (node (node (lf 548883) (lf 15301697636) (lf 548883) (lf 548883)) (lf 1433647) (lf 1712333) (lf 8523849851)) (node (lf 9961593105863934074886) (lf 1482921) (lf 6510321693) (lf 3211559)) (node (lf 119859250954395) (lf 12953575599) (lf 9003074085041039229124) (lf 85771570872336)) (node (lf 88255274414894044026257412) (lf 15638143185) (lf 69826438291535) (lf 123156577386536))) (node (node (node (lf 4630683653) (lf 138555109113976) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715618958) (lf 14430134419) (lf 68727664902204)) (node (lf 3422740499) (lf 12550824091) (lf 8523620447) (lf 3309875)) (node (lf 423355958903881742) (lf 35738154827808) (lf 131407143297191) (lf 139647641436176)) (node (lf 15503581351) (lf 1794253) (lf 1071986469257216176) (lf 15772057652))) (node (node (lf 2617434119) (lf 11879686289) (lf 122610110881991) (lf 1148555360443678942)) (node (lf 434197) (lf 33538661785629) (lf 1144037465621479630) (lf 3244363)) (node (lf 35736342732817) (lf 1613893) (lf 15638257833) (lf 139648446742556)) (node (lf 385069) (lf 14027432133) (lf 2056439) (lf 14362894422))) (node (node (lf 9740061023700435124228) (lf 33538661720085) (lf 6376104027) (lf 3227913)) (node (lf 14429642899) (lf 103915996946589) (lf 123709555343520) (lf 3178861)) (node (lf 417827) (lf 13893165191) (lf 2056427) (lf 15435874339)) (node (lf 1417261) (lf 14966989007) (lf 16443547829) (lf 123159664394326)))) (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 14027432081) (lf 8523833403)) (node (lf 113261375774854) (lf 2039977) (lf 6241755165) (lf 3162411)) (node (lf 51131384602653) (lf 17114325167) (lf 9003074083391570215076) (lf 98965710602256)) (node (lf 125906229502117) (lf 1044953874094915720) (lf 13503584176538449985582) (lf 15771959336))) (node (node (lf 11074084997) (lf 35737416605737) (lf 6241804309) (lf 139105000128748)) (node (lf 14161240211) (lf 35738222026805) (lf 69825364418639) (lf 3326269)) (node (lf 270365) (lf 106115557105825) (lf 9076870068535266164902) (lf 98966515908636)) (node (lf 26940786663461) (lf 1925327) (lf 1007715) (lf 12885450816))) (node (node (lf 11208302727) (lf 7084346957107568115856) (lf 9076798002144061571270) (lf 1148553160883421374)) (node (lf 99516339626131) (lf 95507501207548606221221916) (lf 53332690051105) (lf 3178833)) (node (lf 6509830161) (lf 15369609413) (lf 1908965) (lf 12080930868)) (node (lf 876591) (lf 15906480269) (lf 2056419) (lf 15302418532))) (node (node (lf 11342585993) (lf 32988905898004) (lf 8255168603) (lf 3211535)) (node (lf 1543675913) (lf 7084401006900703232156) (lf 15504023779) (lf 3342701)) (node (lf 1466531) (lf 127008023109831) (lf 13429720636300764741676) (lf 1925283)) (node (lf 4094009381) (lf 16040845519) (lf 16712130775) (lf 15772336214)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 15101206673) (lf 16980598971)) (node (lf 2951623176328392572936) (lf 4228358203) (lf 53332690034775) (lf 3309867)) (node (lf 846763051944411276) (lf 35738356260897) (lf 56631493189671) (lf 117657408552976)) (node (lf 1368103) (lf 630851) (lf 17114718415) (lf 105565196386356))) (node (node (lf 13221666949) (lf 11215841098488869093392) (lf 5503483924) (lf 1139548161054703804)) (node (lf 3556941843) (lf 68723570860085) (lf 123710025195735) (lf 3293509)) (node (lf 532513) (lf 565315) (lf 66527500754985) (lf 117658213859356)) (node (lf 57727649128485) (lf 1679437) (lf 811059) (lf 125357211287616))) (node (node (lf 13355901063) (lf 11289668610479358230546) (lf 9076798002144061472918) (lf 3195139)) (node (lf 98966516703364) (lf 139101174472891) (lf 53332622835744) (lf 3178845)) (node (lf 123705863938193) (lf 1026932878448541828) (lf 1908905) (lf 1335363)) (node (lf 1433773) (lf 6376005711) (lf 1859763) (lf 1925187))) (node (node (lf 86321394720901) (lf 16443154597) (lf 14698569883) (lf 3293467)) (node (lf 1476558856) (lf 69823350956091) (lf 55531981545509) (lf 3285391)) (node (lf 55528357437477) (lf 15637995717) (lf 15906676909) (lf 16912769148)) (node (lf 12685025453) (lf 53331750395921) (lf 2089207) (lf 125359358771296)))) (node (node (node (node (lf 1409359877) (lf 16912449643) (lf 1409359877) (lf 1409359877)) (lf 11745419407) (lf 679955) (lf 9372081034554964132026)) (node (lf 7674638256168252833928) (lf 4228341811) (lf 69825498701911) (lf 3162419)) (node (lf 6375612439) (lf 35738289143856) (lf 495453140528185382) (lf 9664552976)) (node (lf 10847144907794593103878) (lf 876623) (lf 140203773452463) (lf 123157382692916))) (node (node (lf 1006706695) (lf 11879702673) (lf 51682885648454) (lf 69827176546366)) (node (lf 3557007381) (lf 68723839311925) (lf 140202833862863) (lf 3293511)) (node (lf 6510092321) (lf 1614019) (lf 15638257893) (lf 10469859356)) (node (lf 468400752277372936) (lf 6241755205) (lf 2056437) (lf 136352327729216))) (node (node (lf 2751537159) (lf 1466515) (lf 16711885015) (lf 3293443)) (node (lf 188423) (lf 139101174472885) (lf 1013431976446263456) (lf 3342685)) (node (lf 123158188531856) (lf 12027664488512300269574) (lf 1007723) (lf 15033172003)) (node (lf 1433763) (lf 7449731143) (lf 16712114405) (lf 16912449603))) (node (node (lf 112711552835717) (lf 1368215) (lf 8389369947) (lf 3260709)) (node (lf 10404369013426366930962) (lf 8523341883) (lf 486445941139456068) (lf 3187075)) (node (lf 55528894341157) (lf 15638143175) (lf 139104127590605) (lf 105564391079976)) (node (lf 15906218149) (lf 15101206735) (lf 2039929) (lf 136354475212896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fa308c55f0c21 0x1312416c35b093a 0x176423982830896 0x11ce06380f48897) (w 0x1102417c6070c81 0x16c421948318836 0xc2c0f248338c4a 0x16c43204305860a)) (q (w 0x20de1e68080906b 0x18d631c85bf0c69 0x9aa31cc4a10889 0x8841414839818e) (w 0x79418786491077 0x20f631a82dd05da 0x142e28585c10a21 0x14462e685d70a55))) (q (q (w 0x17362e585d10c8d 0x45408c82a30211 0x2106309862e907f 0x114a421c41b0869) (w 0x181c31448458bea 0x11442e58456908f 0x115e25d836308a3 0x18e2424c0bf04d5)) (q (w 0x1774420463981c2 0x1eac2b987a09083 0x17842f288269097 0x213e2e3862e909b) (w 0x18ca428c4eb0a31 0x106c21f48538c26 0x215e38086c490ab 0xb7c42cc5e510a5)))) (q (q (q (w 0x21762b9850690b7 0x18f242fc36908a9 0x184c31848618b62 0x12f41b5845090c7) (w 0x17842ee87aa90cb 0x21a62b9863490cf 0xe8434b86e10d95 0x17743d4486b83aa)) (q (w 0xdac00d486d8bca 0x21c62cc85a490df 0x21ce2f282df0c65 0x1a660ea86630d31) (w 0x140a43ac5c308a9 0x179431948778b6e 0x79243dc2eb10f3 0x21f6186830f0af6))) (q (q (w 0x1f763b987dd0035 0x21ea43fc5790c69 0x11d426348818c26 0x22162fd852e9107) (w 0xc340f248878346 0x21be1a0886e9113 0x10da445c5690c69 0x1834320488d8836)) (q (w 0x22462b985a2911f 0x1692449c61508f1 0x16e421b48958ae6 0x1a5e34b81d4912f) (w 0x168a44cc3ed0b41 0x1714317489b8796 0x40c23c483d907a 0x90c2d641038852))))) (q (q (q (q (w 0x20d4220489d8af6 0x22860bd826e913f 0xe4a451c61d0bb5 0x16cc31448a5880e) (w 0x22a62dc826a914f 0x10fa455c49f087d 0x4fc26a48ad8942 0x22c615f8628915f)) (q (w 0x215e1d088570de5 0xbf419248b38b1a 0x8a445bc13f116b 0x22ee30986469173) (w 0x1a4c45ec6fd0cb1 0xba40f248bf8012 0xbf441748c185b6 0x2445e86c69187))) (q (q (w 0x15a431348bd8742 0x231e37e86c6918b 0x141a464c41b1155 0xbb40f248cb8afe) (w 0x5ec28148cd85ba 0x234625384d6919f 0x2c2330c6630cc1 0x16d427f425b84b6)) (q (w 0x9742ed46638866 0x23560bd81ba91a7 0x10d246bc6150bb5 0x22c246cc4870196) (w 0x9ec32448db8c0e 0x15f41da48dd8c26 0xd042d585a507ca 0xdec2be85a287cb)))) (q (q (q (w 0x186c1da860303ca 0xfac2b385bf0c32 0xd0413d864f0c92 0x7e42d148df82da) (w 0x69c46f41f98b56 0x237e29385230bda 0x23862d181f90b05 0x3e2471c61b03c9)) (q (w 0x30439748e581b2 0x14242b4862491cf 0x23ae2d8843491d3 0x196632d86590011) (w 0x5ec40785df11d1 0x9ac13785b302e6 0x141a32dc485057e 0xa343e148e98bbe))) (q (q (w 0x149429187950cb6 0x196e06388df0346 0xda4476c28d0f65 0x181c31482bf1086) (w 0x196e063865b090a 0x23be13685b90869 0x23c610e82170665 0x1e72479c4a709a9)) (q (w 0xa241ac83690c72 0x19407c465b8cb6 0x228e21288a291eb 0x3d247bc6990df5) (w 0xf0431248f981b2 0x23f6059843891f7 0x75247fc1a103c9 0x16cc13548bf917e)))))) (q (q (q (q (q (w 0x22c645882bf018e 0x1892349c69303a9 0xe82480c4350b62 0xb640f246c78d8e) (w 0x16c431442d985ce 0x234a482c4331207 0x7e410b81e50c2e 0x1422483c16d0b56)) (q (w 0x225c13649098ae6 0x2436063826c9217 0x1422473c0c711cd 0xd1c21b490f8b02) (w 0x5440a287309223 0x24562d986409227 0x194e32a86530011 0x203232ac0c701f5))) (q (q (w 0x219e2ef886702f6 0x20aa48bc4870869 0x10fc45584950c9e 0x246629385ed06b2) (w 0x246248dc0e101e9 0xda43f9841b04f6 0x247624384d49233 0x246a48fc14509a9)) (q (w 0xc2432449218272 0x238e2b388e29247 0x24960b181671219 0xaaa32dc65b1231) (w 0x184c324491984ba 0x24a61568326924f 0x158448385d10c66 0x149c2d585a30452)))) (q (q (q (w 0x1774301837b0a4a 0x54429185ed0cb6 0xa3446e87c286f7 0x149446488ec8a4b) (w 0xdec1ac85ed0a4e 0x23da1bdc3690cb6 0x190410a858d05ee 0x30c07d45258c7a)) (q (w 0x196e15f88c48a4f 0x9aa46ec8a704d5 0x228439d48f784a2 0x24ae11485a6920f) (w 0x176a496c1a30efd 0x22ba153c2a9054e 0x8d419342a98942 0x24c61658730925f))) (q (q (w 0x9ba499c12d09c5 0x24de0bd8935818e 0x20ac4078939857e 0x9ba49dc5dd0bbe) (w 0x1184301493d82e6 0xa343e1893b127f 0x68c3ca82890f5a 0x148c2f688df1006)) (q (w 0x50c193452386f6 0xbf432048df858a 0x14024a0c4b31277 0x210a4a1c26d0b6e) (w 0xf242d249458922 0x87c04749478b56 0x252e06089449293 0xe2a4a6c4910869))))) (q (q (q (q (w 0x45a4a7c45b0822 0x76c03f810905c2 0x109425b844e92a3 0x39c213845492a7) (w 0x39c3ee49558bfa 0x16a429085ac92af 0xc2425e864a8a43 0x136c22a49598bfa)) (q (w 0xb840f244db88b2 0x162443542d585aa 0x10441c9495b8b0e 0x257e277852a92bb) (w 0x139a4b0c1970a35 0x12ec2724963880a 0x12dc270496587fe 0x1fcc259882a92cf))) (q (q (w 0x25ae1ac851c92d3 0x18c24b6c5850a51 0x12cc418496f8ae6 0x25ce2c8864692e3) (w 0x25d62a784110b55 0x14aa330c6610011 0x12f422849778be6 0x14ec2fc852c92f3)) (q (w 0xc3c444497b89de 0x25f6275851a9113 0x143a4bfc4bd1089 0x105c04f49818ae6) (w 0x2616275851c9307 0x19224a0c6071281 0xd3c283498791c6 0xb5c0f249898aea)))) (q (q (q (w 0xd644b6498b85c6 0x75c0f082f092db 0x2636277852885e3 0x238a4c7c6070c7d) (w 0x2646327864b0b32 0xd341d088c70d69 0x18bc2e7850e918f 0x19342e3864e9327)) (q (w 0xcc0fe81948c9b 0x20de01a88368c9f 0x193a02ac0551291 0x159c30f464f82d6) (w 0x16862b185a08c3f 0x13c21b9c34106e5 0xd0c21544f1868a 0xd5e19f83568857))) (q (q (w 0x6aa22bc45b08ad 0x15842c141ab82da 0x6560b581948b07 0x22620c9c16b0325) (w 0x177443348998ac6 0x15c62ac857090cf 0x6722b7c5590add 0x5940cf419d82ca)) (q (w 0x95e0b38256833f 0xd7a1a6c3370699 0xce41b0435f8672 0x60e0b1818286c3) (w 0x16322c7c55b0b1d 0x1574276458d8ab6 0x6160b1818489db 0x21920c3c163030d))))))) (q (q (q (q (q (q (w 0x178c487486588b6 0x25262f18992921f 0xf92225c5cb0895 0x122c48f43e583ba) (w 0x25461d38950923f 0x20f24adc55b12b5 0x197c004483d8c26 0x195e32b80088cbf)) (q (w 0x752004c65d0011 0x1a440ea465d8d1e 0x75634a81d48d1f 0x95a348c6a304ad) (w 0x1a8412b46958d4a 0x1a8e35382568d43 0xe8212bc69f04ad 0x1b141d0469f8d86))) (q (q (w 0x1a9e36483a08d4b 0xe82361c6cb0741 0x1b8c27643a18d9a 0x13b637284ec8d8b) (w 0x1842364c7050c21 0x1bfc34246118e06 0x1b2e37f86f08d0b 0x95a32ec6ff0cb9)) (q (w 0x1bfc34f42578dfe 0x19ae380866a8d3f 0x1ba2355c7010d55 0x1c0432b46cd8e02) (w 0x1a3e380868e8caf 0x1a92350c7010d41 0x1bf433346a58e02 0x19f637e867c8ccf)))) (q (q (q (w 0x1ad2344c6fd0d11 0x1bf435e46b58dfa 0x1a4637e86908d7b 0x19fa362c6fd0d89) (w 0x1bdc004467f8dee 0x75637b81d48013 0x19da353c6f70d4d 0x1b8435b46778dc2)) (q (w 0x1afe37086be8d6f 0x1b7236ac6e10da9 0x1b8432f46dd8dc2 0x1b0e37086c28cbf) (w 0x19e2341c6b10d05 0x1ac434646798d62 0x19a635886688d1b 0x19b2357c6b10d5d))) (q (q (w 0xeac00d466d8d62 0xd0e1a1801a8757 0x6a19fc33f0035 0xcd400d46b18fb2) (w 0xd061a0801a866b 0x6a1a2c3450035 0xec400d43a5874a 0x1b863c1801a8763)) (q (w 0x6a371c7cf0035 0x1f8400d46e58f62 0x1bc63f2801a8dd3 0x6a37bc7c70035) (w 0x1f2c00d46fd8fa6 0x1c063cd801a8dff 0x6a381c7150035 0x641da401b8e6a))))) (q (q (q (q (w 0x1c163ac83b48033 0xed2008c0110769 0x1dbc3824015802a 0x13c60b884f0876b) (w 0xcd2358c76d0d61 0x5c41a243358eae 0x13b60b484ec868b 0x1b82362c1690d89)) (q (w 0x1d9437146e18e96 0x1b963a986e48dc7 0x1bc2374c7770dd1 0x1d7437b46f18ef6) (w 0x1bf63b486fc8def 0x1c0237fc7610dfd 0x1c2c38147018e9e 0x6e395801a8e07))) (q (q (w 0x2542382c13f11a1 0x17dc41e470b801a 0x1cd60bd89428e2b 0x1d6631685690a1d) (w 0x1dbe0bd887704d1 0x1e0e12a8253117d 0x1e6e137826b02f2 0x4400a80190fb9)) (q (w 0xd4c1c947b1903a 0x14b23e3c54f0822 0x1f3e0d187cb8bf6 0x16b430b824305dd) (w 0x178c2b986350c5e 0x102c2d147d38aa2 0xbf419047d98aea 0x7b41e0886a8fc3)))) (q (q (q (w 0x1f9628085030ab2 0x20f615f82c50e5d 0x14aa43bc3ff09b9 0x22f24a1c5910346) (w 0x17c4a8c41f083a 0x265644b826a9327 0x22fe0cc819b117d 0x223a4cbc6130c95)) (q (w 0x174422a488f8932 0x266e05e80fa9333 0x6ea4cec49b09a9 0x264a4cfc16502c6) (w 0x30407d843500c6 0x4b447c4993890e 0x268e23d84329343 0x269623d849909a9))) (q (q (w 0x218a4d3c5f5132d 0x1f343f184ff0ad2 0x26724d4c337067a 0x36c07a49ab88f6) (w 0x1ec24d7c0b9135b 0x5cc13c49b18982 0x9644dac0b31367 0x1f3421b8503136f)) (q (w 0x26e619d8337067a 0x1ab24ddc6170c65 0x190a4dec2d303aa 0x2d432f49bf894e) (w 0x5400c86e4816b 0x5437849c18022 0x27a4e1c8250022 0x19024e2c07700d6)))))) (q (q (q (q (q (w 0xd2c01549c785fe 0xae0be8063018a 0x272602f80df01f1 0x1d8a4e5c42d0b75) (w 0x27360b181690a02 0x1bc24e7c3690e79 0x121426c49d181d2 0x275635482ce93a7)) (q (w 0x18a24ebc55f0c49 0xae615c89d98c16 0x18fa4abc0e912ad 0x10ca4edc20b041e) (w 0x190a4eec33b066e 0x194a4efc20b041e 0x3e40de8165008e 0x19406280b909fa))) (q (q (w 0x10741fc84350866 0x1b9c376869f0daa 0x13541de83d70ae2 0x4e42ac89dd09b2) (w 0x37c45e49e183da 0x269a4f2c9ab13c7 0x279e431857b060a 0x9e44f4c0b301f5)) (q (w 0x1f9412c8173036a 0x1a940e981cf0aba 0x9644d949eb8da2 0x198402381bd1367) (w 0x1eec05980b90742 0x19411a80fb01f2 0x9e24f6c9eb07f2 0x11c0de49ef84b2)))) (q (q (q (w 0x27b24f8c05f01f2 0x277417582851356 0x198c1a58349139a 0x13541eb85e513c2) (w 0x27aa4f9c13909b2 0x27ae16f85e51356 0x1d0425389e70e8d 0x19407d80c10e56)) (q (w 0x179416f89eb07f2 0x44a4f5c3d7092a 0x72c39f80730182 0xfe4368866b0d4a) (w 0x3ec060873080e7 0x1ca335c065046a 0x19ac4ee89ed055a 0xf5c4f989eb1356))) (q (q (w 0x179409c84d909aa 0xd2c1a489cd13ba 0x1a92039c9e10cc6 0x1cfe1fc86d11356) (w 0xf5c14287c1046a 0x207c09c84d909aa 0x2784331834900e6 0x1b3434e407393ba)) (q (w 0xef44f0c2390ae2 0x1b9c2b849eb83da 0x18c0de49ed8d3e 0x27b62ac89ec93e7) (w 0x163431e49f583da 0x1f944fbc5af09d6 0x1bcc11c81c903d2 0x1a6a4fcc6a50d3a))))) (q (q (q (q (w 0x14124fdc2390cba 0x1a7c36749fd804e 0x7b42b846cf87f2 0x280601380fa93ff) (w 0xa7c501c6910d25 0x158c11088c0940b 0x163431f4a0782da 0x3a407386e89413)) (q (w 0x275e2ac89d69417 0x28360b281630379 0x198a507c1eb0c59 0x1cfa508c56b0692) (w 0x277426c83d713ae 0xacc4ec4a139422 0xac05c89e4942b 0x25407d80f9141a))) (q (q (w 0x27745088a1300ca 0xae26c83d713ae 0x1352039c0730272 0x1ce03980958272) (w 0x25f24f2c0490a39 0x3ea509c20f0412 0x140250bc063018a 0xd244a84a1989d6)) (q (w 0x286e4ee84350872 0x1d442f282df13cd 0x5843b587750ef2 0x28761f0851893cf) (w 0x18c5004a1f87ba 0x3e405186609403 0x28860da817d01f6 0x27324f2c04713c9)))) (q (q (q (w 0x16aa511c1cd13d6 0x13ac27f4a258b22 0x27f60be89fc944f 0x1bbc3298a2113e5) (w 0x230413c49f38dce 0x1f043a987bd0bca 0x195a510c259050a 0x28ae07c8a2981b6)) (q (w 0x1ebc2f282df1351 0x272451549a98fbe 0x28b614287ba9457 0xfe2517c3db010d) (w 0x249a518c39d0732 0x1f043e18599061e 0x218a510ca21050a 0x1f043de87c310fa))) (q (q (w 0xa0c142827104ee 0x27b213bc16b04b2 0x1f9428081c9078a 0xefc1e285048393) (w 0x1b1c05c86588fcb 0x27860f689e09467 0xf642dd84eb0b19 0x10bc320863d140a)) (q (w 0x1a6c30780a30d96 0x8e44fd80f901f6 0x98c0f481b5145a 0x11ec4fc423993be) (w 0x16bc2ae863d07b2 0x27ac51182390a02 0x8e626b83bb13be 0x17944f782eb0cd5)))))))) (q (q (q (q (q (q (q (w 0x3ec05982850f82 0x16bc0e4442f80ca 0xa0c179888f0c82 0x10bc0b981bd032e) (w 0xfd407c8a0d01b2 0x4e426b823900ca 0x17f412c84a713be 0x44403a423980e6)) (q (w 0x44621884fe80eb 0x10be13c85d30c65 0x1ebc27f82df1115 0x8e419b833d0fbe) (w 0x19ae1e289f48473 0x1a9417b86f31411 0x28642d7855d10d6 0x1bba34dc7e50a02))) (q (q (w 0x1b2e2ac89ff0d32 0x27ae2af855b0c79 0x4444fcc5af0c79 0x1b2c23d886b07b2) (w 0x27bc156832105ee 0x58c0da80fb0166 0xeec117822b02e6 0x27ee4f5815109ae)) (q (w 0x1b2c33582f7111d 0x28642d785249413 0x14964f58a090a02 0xbdc2d786cb0a01) (w 0x14941ec86430c7a 0xb4c3f045258776 0x27fc37786af090e 0x27ec29281d1139a)))) (q (q (q (w 0x179425384d70776 0x8ac0a8807304c6 0x4420e8c239045e 0x183c31f858d09d6) (w 0x1a9443586f305ee 0x6d407d84831413 0x119c251866b0d36 0x207c117822b02a2)) (q (w 0x183c3204a0d8eea 0xf644fc4a2385ee 0x288c365886b09fe 0x6d407d89a50862) (w 0x283426b83bb0a4a 0x1cc0e8881f0eea 0x8e4117822b02a2 0x1b2c2538a2283a3))) (q (q (w 0xcdc19e839709fe 0x8ac11781d10eaa 0x1d404b41d18472 0x278437783e30cda) (w 0x119c1e289ff13ea 0x1eec42d882280eb 0x12944f14239903e 0x3e407d80a30906)) (q (w 0x133c11c81b502fa 0x27f44f1439788ce 0x19b605184670cd6 0x1d44f08025012d) (w 0xf8c218850503da 0x1f9407c80fb0cda 0x28cc4d68660804b 0x25e23380758742))))) (q (q (q (q (w 0x941f1c063094a 0x133c4f884cd0472 0x6f2012c3970fca 0x1f94012820907c6) (w 0x133c11c839713e2 0x9624a89e71352 0x179430982730c65 0x288414287c10f86)) (q (w 0x83409543978bfa 0xf1427f412b8416 0xf8e2f2842e841b 0xe5a217c5910c99) (w 0x120c51949a982e6 0x3d4031805f08f6 0x278428249ad81f2 0x1941ca84310256))) (q (q (w 0x8e407c80f5135a 0x11ec24183a08257 0x6f40318661135b 0x8e64e480db0472) (w 0xa1438884150135 0x1540de805b00ca 0x65c114823907a6 0x3642fe839704ee)) (q (w 0x6b409583970c9e 0x74409c80251352 0x216c3a8402580e6 0x1f8a02ac7750ef2) (w 0x943ef87af10b6 0x442012c1d100aa 0x19b433580558aba 0x44623380f901f6)))) (q (q (q (w 0x1514095c3690a51 0x13ac4f242398b22 0x1cc252811084ef 0x4460128151036a) (w 0x11ec4ff80550d49 0x8d41fc86d10d9a 0x1560a881b501f6 0xbd4190829b0251)) (q (w 0xe5e4e486590d26 0x135c02a839f07b6 0x8bc11580730222 0x3e407d80a302fa) (w 0x120c0128151036a 0x15740e4405580e6 0x25e3f28467012e 0x14144ff80b913e5))) (q (q (w 0x3e407a81b30862 0x1a92088c7e513e2 0x27fc280855d08f6 0x1f941fc86d10d9a) (w 0xe3204bc09709ae 0x36c1cb41c9882a 0xe7c25284d707b6 0x4444f8822f012e)) (q (w 0x25e0a882350456 0x13ac3738685033d 0x6f4282850313fe 0x1f9404b80631402) (w 0x544039805513e2 0x18ba012c0250456 0x1562f286130ad2 0x25e3ba8779139a)))))) (q (q (q (q (q (w 0x1f7c3f1805509fd 0x25c0128337067a 0xf6431e402583a2 0xc8202ac4a309ae) (w 0xf6c26b409785ee 0xe8425283970223 0xcfa0e8c1510cc2 0x36c0e843db8072)) (q (w 0xacc17a832083a3 0x1cc24280248cd7 0x1ce14287b6804b 0x17c4f889b501f5) (w 0x1d8c40381d08cdb 0xe5a0e8ca170f9a 0x193c04d8083094a 0x28cc05c8279082a))) (q (q (w 0x3e407a805b0166 0x1c6c50b866d03a2 0x6b411a822b045e 0x1f343b188070452) (w 0xbac23d84830bca 0x96440684870e76 0x94242813900e6 0x2e405484348107)) (q (w 0x19f40c389f083a3 0xe5e34b86930cbe 0xab44d3887d0c61 0x48c40783210c26) (w 0x12544048765094e 0xe5c50a880d0bca 0x1d8c403826303a2 0x1a160a88a170f9a)))) (q (q (q (w 0xda41c6803906ad 0x16d428e88050a8a 0x1794175843304f2 0xd7c40683b70772) (w 0x1b4c3608a1507f2 0x196433083970e76 0x6cc05980b90182 0x3e407a805b00be)) (q (w 0x201c13182590d0a 0x8ac11a87cd0ec6 0x285c1eb83f3045e 0x54426a84d902a2) (w 0x1b360f68a0e8d0b 0x94041868500e5 0x5f403181c0804b 0x20e17c832480e7))) (q (q (w 0x27c40cf8a290d0d 0x141450c843101ea 0x26f40bb81f30376 0x12140398297133e) (w 0x29c2dd4505890e 0x10b4336865301ea 0x179412c86a90862 0x157440f82d309fe)) (q (w 0x14142ac855f0396 0xa5c156899f04c6 0x1ce243848500e6 0x29e3ef85e51371) (w 0xab405382f900e5 0x942428327064a 0x17d42c8852e814f 0x1f0444087c2885b))))) (q (q (q (q (w 0x1464180819e8a0b 0xf641ea85af0c86 0x195c363868700aa 0x234426689af0cb2) (w 0x120c4f781730376 0x1eec3a887af08f6 0x121c39882eb0bca 0x17c03184850f82)) (q (w 0x1ee40d482828cdb 0x16bc321851905e6 0x135c02a83d907aa 0x36c32c84a70d8e) (w 0x33c07a86e501b2 0x17c33680b301a2 0x1ebc23d848300c6 0x9642fe87bb0ea2))) (q (q (w 0x121424387310a0a 0x3ec4db81c0819f 0x179417580cf0a0b 0x121401287c10e62) (w 0x29e0538285090e 0x65408b800d0211 0x4e405340cf8c9e 0x4260b583da814f)) (q (w 0x2702091c12301e9 0x196436943db8f7a 0x19450d83f90172 0x278a336c9dd00be) (w 0xab405186290c12 0x19b428280fb01f2 0x277450b8a1113ae 0xef4331468587ae)))) (q (q (q (w 0x1aac16946638772 0x72c3dd86d1064e 0x19433683f903a6 0x1cc417587c08d57) (w 0x1aac28282ad064e 0xfe2282ca1704c6 0x17c03286590da6 0x30421a80fb083e)) (q (w 0xf5c34286630a0a 0x285c4ee84d909aa 0x13f43124505933e 0x2544363843308de) (w 0x6fc0e880470cb2 0x275c33680f90382 0x11e1eb89dd142e 0xa5c10881771379))) (q (q (w 0xc9c19281c1037e 0x207c3e0866d1326 0x135433183d7008e 0x267c50b89dd09b2) (w 0x19b6344819e808f 0x22ea342c60f0c7d 0x179402346ab8b2e 0x218a023c2630a0a)) (q (w 0x14162f282e90af6 0xa140538025008d 0xbe41cb40a78272 0x98c1618a17135e) (w 0xa5c3e68763100e 0x20340a88327064a 0x54419382ad10b2 0x1f9600c8340872f))))))) (q (q (q (q (q (q (w 0x29c3db8025072d 0xe5c17e880e872f 0x943db8151064a 0xef44194025814e) (w 0x272403a40a78772 0x163203aca171356 0x15ec10243978df6 0x1af4363485b80f6)) (q (w 0x96142802490fb 0x264e328828108b1 0x16b24d4c2291449 0x181c24286250ad2) (w 0x135c3378a2e936b 0xbf44e48a2b0252 0x193c08b80fd094e 0x20342f282eb13de))) (q (q (w 0x2cc060873b136a 0x26a44078a1701f6 0x8d4115871b082a 0x1d8c0d682290372) (w 0x14dc40287b70f9a 0x13520dcc5390a62 0x874460466f890a 0x19bc4068859124e)) (q (w 0x173c2ea8993092a 0x1d9421685910a52 0x203a10ec5f91012 0x14c40dc821d116a) (w 0x1edc29b880506d2 0x4e414280250a72 0x6e63048628804b 0x8762a285910a55)))) (q (q (q (w 0x22ec4c9c5991181 0xacc04b485990b2 0x8ac1178696812f 0xb0c17d886a9353) (w 0x25c4d48327064a 0x122423e80550d86 0x27ec29249b58c0e 0x8bc115853909ae)) (q (w 0x6d450480fa8a4b 0x8ac29c89f50d36 0x149423384a3045e 0x69c2954525936a) (w 0x220439b469b8b2a 0x220624284870fe6 0x125401588590fe5 0x17dc440804709aa))) (q (q (w 0x1fa429c875d0fde 0xbec039402b804a 0x17942928327064a 0x1d6c24284830fe6) (w 0x1ce29c87ed0f8a 0x198c11a83d70d9d 0x1cc02384d509b2 0x1f1401587f5134a)) (q (w 0x1fa429c87b30fda 0x5437b4025804a 0xae3f780190022 0x92023c5f70c91) (w 0x14a2012c139050a 0xda42c884590baa 0x1dc403a40738a8a 0x13641eb87db1036))))) (q (q (q (q (w 0x1354012880b1422 0x173c3284075890a 0x10b403985290502 0x1ce1b485f90b22) (w 0x125403984a71051 0x14d440a853109aa 0x1fc403a880b090a 0x3a422a4075804a)) (q (w 0x214a140c5fd06d6 0x141444489271326 0x2134413881d0ee6 0x288c43545258bfa) (w 0x220620e8432903b 0xf644c9c2fd0c85 0x8bc40e49b589ae 0x11ec24188b50456))) (q (q (w 0x13543ed881b0ee2 0x149441484a7136a 0x943df87f100ea 0x1d61828990804b) (w 0x261a012c2850049 0x1496122823d060a 0x251a039c54500e5 0x149440ec5450b22)) (q (w 0x161431e49878b22 0x14a411081e4936b 0x15ec2e786170a5a 0xe424dbc6350c66) (w 0x27062a289b986d2 0x27861fe84070f61 0x18c2012c1390049 0xf5c26a49e38c2e)))) (q (q (q (w 0x96144802493cf 0x14ba4f8c4a71055 0x285c32c49f38b2a 0x4224e4c9c9135e) (w 0xd9429749f5802a 0x10744d149fb8b26 0x209400c89c29347 0x27f60d785029387)) (q (w 0x7921fbc3f709b1 0x2092500c245047a 0x28262b185670c8e 0x283622c85d50a59) (w 0x1f92507c24d0e41 0x13c23f2c36306d6 0xc41c444f18aca 0xd5c1c44a218722))) (q (q (w 0xd44204838a9453 0x3a42284a2b80d6 0x181c31e4a2d86d6 0x28d62cb88e0945f) (w 0x180a51bc5990c91 0xa1c3c44a398bd6 0x20e11680829477 0x253251ec2c3064d)) (q (w 0x13e42194a3f8182 0x290e50983249483 0xd7a50fca1f09ad 0x1adc3764a458096) (w 0x9c523c56f069a 0x20ca524c43503e6 0x1362419c56b0692 0xf5428c49e793ce)))))) (q (q (q (q (q (w 0x287e50f8a4b87b2 0x155c1b481a30859 0x8e62fa8238885b 0x10e24a1c5471285) (w 0x14aa526c34b018a 0x17ac31d85290a46 0x293e15f86268a47 0xdca528c14b1239)) (q (w 0x17dc4934a5387d6 0x295e24a864094ab 0x178c52cc5730c5d 0x149252ec61514b7) (w 0x16b252fc5f30b22 0x443704a618aea 0x15ec31a4a638032 0x194c359834c94cb))) (q (q (w 0x299e25084d08d67 0x29a62bb818f0a11 0x29ae294837b0a55 0x29b609f84a109ad) (w 0x23a2537c4ef0a11 0x10d2538c53d09de 0x7c44f64a73818e 0x85c0d54a758a06)) (q (w 0x29e620885ac94ef 0x29ee23e849709a9 0x29f616186cd064d 0x139243bc4bb10ed) (w 0x10d253fc45b0822 0x110a236c46708da 0xcec19c888d01de 0x31c21b4a81866e)))) (q (q (q (w 0x1e62541c3370676 0x2772542ca83050a 0x2fc07a4a87890a 0x30424384389513) (w 0x2a362cc864c9517 0x1044547c45b09b9 0x2a4e20b84e29523 0x25ca54ac3650a51)) (q (w 0x17e409549738be6 0xcec19c8442952f 0x165c25f864c9533 0x2a762f1896e9537) (w 0x18d254fc6070b75 0x17e442f4aa185ca 0x2a8e172863290bf 0x2a961b484111441))) (q (q (w 0x15e4514ca211451 0x2a9e53c841108b6 0x178c30982e30c61 0x15e43174aa98b02) (w 0x2ab620084e49557 0x180a557c5551471 0x165c3264ab18bda 0x2ad611a83249567)) (q (w 0x180a55bc5850a31 0x2ac255cc5ed0a86 0x5642714ab18a7a 0x2af609b80f89577) (w 0x114a55fc54d0c05 0xc92560c44f00ae 0x17bc3014ac3827e 0x11743014ac58bba))))) (q (q (q (q (w 0x220c22c4ac78bde 0x148e2c885229107 0x18ba564c2710a11 0x2a0c3cc4acb8796) (w 0x50c1904acd8bca 0x2b4609b8320959f 0x1372569c2490b59 0x15cc4f14ad5897a)) (q (w 0x2b6610c85a895af 0x193256dc4ef0a19 0x2a7a1f3c3e707d2 0x14ba1f4c33d0676) (w 0x27a56ec5f906d2 0x21a2207c40f00fa 0xbac54e4adf85d6 0x5144794ae18c26))) (q (q (w 0x2b961fe85aa95c7 0x1352573c1730a15 0x14cc27f4ae98942 0xc82575c33d066e) (w 0xbcc1414aed827e 0x2bc6212845295df 0x2bce19d83391159 0xa0a57ac5770a15)) (q (w 0x184c52c4af78bfa 0x8d418e4a598bc6 0x2bee25e864695f3 0x64a355c4bf0d55) (w 0x15dc2844afd83fa 0xc8414c8a0295ff 0x1c3ea8755140a 0x280e07084428eab)))) (q (q (q (w 0x281619d83390f8a 0x8fc0e080650e25 0xe0c3aa85a7045e 0x185c28385bb03ca) (w 0x15cc31b85cf0c0a 0xcf43eb87570a9e 0x9e40c7817302a2 0x1f2454387df05d6)) (q (w 0x2814143878108b6 0x10dc05980c10e66 0x179c12c833b066e 0x6642c28a830f32) (w 0x1e0429b851d0a32 0x1e6419e8339050e 0xbac13c47559506 0x2b3612c8acd1603))) (q (q (w 0x1f7c543845b0f91 0x2c0e2818173159a 0xcf43aa87cd0a66 0x2cc5418799140a) (w 0xcdc21b80c10e66 0xcf458147558676 0x2cc5418799140a 0xcdc21b80c10e66)) (q (w 0xa1c3c04b038676 0x2a0c3cc8b030a72 0x185c08082aa9607 0x63c0c881e5066a) (w 0x1f7c16c8acd04f6 0x14b454381a70352 0x116c29f83690f92 0x1f4458187cd09de))))))))) (q (q (q (q (q (q (q (q (w 0x2cc06087330eaa 0x2a0c3cc8259086e 0x1f5c3ab8a050bfa 0x1eba3aac3370676) (w 0xc823aac755150a 0xf2c1ab47d7857e 0x28d2502c3891442 0x45251ac3a307fe)) (q (w 0x8ec2d2411580fa 0x2a1631a88cd0b2a 0xdca566c41b0885 0xe241c983ed00a2) (w 0x2c162f985289607 0x2c1e1e284670741 0x14ba469c5fb11a5 0x64a297c5910be6))) (q (q (w 0x23a40fd80398072 0x21a431785cf0a12 0xbac3984b098ae6 0x1474109819c9617) (w 0x13bc3e74b0d8a32 0x2ec0668660961f 0x241624289049623 0x2c4e1fd84050029)) (q (w 0x79252ac88914a9 0x18cc31782010542 0x2c5e0978a88962b 0x11023c1c78304d5) (w 0x2c6e20d8b1981c2 0xd82587c541161d 0xbf444f4b1d87aa 0xa1c3a4489f8966)))) (q (q (q (w 0x16142d44b1f8a6e 0x27343b385690a36 0x1c242a78545082a 0x1d444cf8229046a) (w 0x59414382850e92 0x227a590c53102d2 0x69c4af489f81c2 0x2c8e09b87e092bf)) (q (w 0x1d8c592c5690a01 0x165420a895f0b4e 0x267c11482350e12 0x2c9e2fd816902c6) (w 0x14e43b1859512bd 0x2c9e3b385fb164e 0x1d8c4bdc36912f5 0x1af437a4b298a72))) (q (q (w 0x146c1ef858f06be 0x140b2863b0a3a 0x1dc429b81cd02d2 0x1d9c14387490512) (w 0x1c2420a85aa800b 0x146c11482350b0a 0x7360b48165133e 0xa1c3a48b21163e)) (q (w 0xa243b882850ea2 0x1dc41428751164e 0xa1c3a48b210512 0x109c46b8018963f) (w 0x14242838109069e 0x129c3af4b278ae6 0x106424a844f08b6 0x1dd430385bb0c7a))))) (q (q (q (q (w 0x1de42c28593164e 0xda411c81a90a52 0x5a43b581671652 0x14e43b184ef0bf6) (w 0x16ea593c5370ece 0x1de43038b298836 0x2cae0b481670b22 0x5a40b386051651)) (q (w 0x12542e687789653 0x10642dd843f0c0e 0x14a41ac8b290bb6 0x17ec0b481671656) (w 0x1d6c29b876709de 0x14e43b185e7164e 0x1dc459082870e92 0x7920b3c2590512))) (q (q (w 0x15cc284818f13c6 0x5840b387751182 0x2c842f38b1f0ed6 0x1d9c29c876309de) (w 0x1dc414387490a6e 0x218422041678512 0x164444f877882d3 0x7343b384150b4e)) (q (w 0x8a459082850ea2 0x6f40328709133e 0x1d240b3816302ca 0x15cc3ba4763850e) (w 0x1dc62b48607139a 0x15cc3ba8b2b0b55 0x7343b38415139a 0x1d8c2b482850ea2)))) (q (q (q (w 0x1c244cf82291642 0x58c0b281bd00ca 0x736143874902ce 0x143b1c4ef0471) (w 0x7343ad87710ef2 0x160b38569139a 0xe4426f84b70fc9 0x1d7c22d81570f8e)) (q (w 0x189c1628729090a 0x15cc2ba87750c4a 0xa143a88415139a 0x1dac0b08569000a) (w 0x194384805b1642 0x59c0b18165037a 0x7343ad82870e92 0x8a420a85ac800b))) (q (q (w 0x19438480051642 0x58c0b2899f037a 0x160b382870e92 0x6f20b0c06501f5) (w 0x63c487416380ca 0x16442f9892682cb 0x4ae277812a82cf 0x736303849f0c79)) (q (w 0x27ca384c4851085 0x50407d41a18342 0x1d2609c8ae88e53 0xcca3a8c59715c9) (w 0x24943a6415582aa 0xab44454005800a 0x1d6e2cc898a8e9b 0x257a3afc13909ad)))))) (q (q (q (q (q (w 0x150c29147678bf6 0x1dae13e864a8a47 0x16b23b8c48511b9 0x21fa3bac5790816) (w 0x1664493477985ca 0x55c20989c4921f 0x13b619e84ec924b 0x2612362c33d0d89)) (q (w 0x14cc4be495f8a66 0x9de2998276933f 0x250a4e2c5ed14d5 0x178c56b49438be6) (w 0x4560ab8114939b 0x6824f1c559160d 0x14cc50c41a18a8e 0x20ce246883293e7))) (q (q (w 0x21da041c13b0105 0xebc51a4a6b88b6 0x21662fb8858946b 0x2c224c3c5f3130d) (w 0x53455a4ad78bbe 0x2a162a38a84956b 0x34e069800d01ad 0x284206bc3a9130d)) (q (w 0xeec3314987891a 0x28462a68ad68cc7 0x2012053c48d014d 0x1c7256bc5370a72) (w 0x233a572c71b0a66 0x2f405a48cf89d6 0x644fa40b5800a 0x27d629988ce817b)))) (q (q (q (w 0x6f2574c18104d9 0x1aca583c19b00be 0x91c2d646b3800a 0x185443d4b098af6) (w 0x2c861e58634963f 0x138a593c41309cd 0x17dc2ed4b298822 0xba431a4b2b8c26)) (q (w 0x10c0ce4b2d8af6 0x2cc606e8440965f 0x1e52599c15909cd 0xd6c45e4b358a72) (w 0x14418843f01ba 0x17d42128458917b 0x123447d8432966f 0x2cee0f481869673))) (q (q (w 0x2cf625384a10fe9 0x1c1e099813d0e0d 0x140c27f81f10ae1 0x643814b3f8b6a) (w 0x2d0639080150022 0x138a5a1c40b09c5 0x1cd25a2c3fb097e 0xda44a94b47818e)) (q (w 0x12a431e4b498bf2 0x12cc0b44b4b8c1a 0x12ac220416981c2 0x1b041b04b4d81c2) (w 0x2d461298838969f 0x13525a9c0e11579 0x256a1ddc4d70776 0x143cd495b800a))))) (q (q (q (q (w 0x22fe00288be8f37 0x22329c0050ca5 0x1432b4009800a 0x254600289508caf) (w 0x1962330c0050cc1 0x1432f4659800a 0x1a5e00286968cbf 0x1a4a34cc0050d31)) (q (w 0x1432e4693800a 0x1a3e002868e8cbb 0x286a0eac00503a9 0x144354a1b800a) (w 0x26a600289a890d7 0x27224dec0051379 0x1451949c9800a 0x1b2e00286ca9467))) (q (q (w 0x2c423c1c0050f05 0x14fc0954005800a 0x2c4617e8aec8257 0x21aa5aac65f0d2d) (w 0x1102119c6cf0466 0x5ec3c240e581ca 0x7d42d34b578fd2 0x194c3324b5983fe)) (q (w 0x1a240ce4b5b80ce 0x11ec26a4b5d8d26 0x5437f4b5f892e 0x2d863fe80190022) (w 0x2d8e2bc84070b45 0x114a5b2c6610741 0x2d9e21385fd01ce 0x9b25b4c5730b59)))) (q (q (q (w 0x1d6c4934b6b82f6 0x23fe0b688fe8eb7 0xbba5b6c1371235 0x1962177c1d703c2) (w 0x125c3634b6f81be 0x83c2c64b71893a 0x124406588dc96e7 0x1946444865096eb)) (q (w 0x22ba5bbc2bd1091 0x5ec4774b79890a 0x158c20885a296f7 0x178c3184b7d8ac2) (w 0x2e0629d852a96ff 0x2e0e36386bd06c1 0x256a507c065141d 0x2e1631f882f095a))) (q (q (w 0x1d040a4848709b1 0xecc1d483af16c2 0x1d0609a80f88293 0xfcc5be81190291) (w 0x14242d1803904ea 0x15942b0856303ba 0x2d040ee88370a9e 0x5261d483b3075e)) (q (w 0x5240eec54f0a0d 0xcc419685650ac2 0x31c07b4149849a 0x2e1e25384d0906f) (w 0x2df41f98b61090a 0xea42b1854f0b46 0x20942b083b3075e 0x20842b185670c92))))))) (q (q (q (q (q (q (w 0xca40a485bd0bc6 0x159c02341499012 0xa143d340478ac6 0x5ec50781c08f4f) (w 0x5243c785350452 0x139a0a4c2490f4e 0x17cc32447a782b6 0x14a41ac88c89013)) (q (w 0xca440488250bf6 0x159454b87ef0ace 0x2d840a488130ac6 0xea41d783b316fa) (w 0xea63308b4e8653 0xe5a1d7c6070c49 0x151440943978d32 0x141a0a4c3290292))) (q (q (w 0x2b0a01cc5090072 0x4dc45a432985e6 0x159606c8aee8767 0x1402409c1370649) (w 0x20fa464c1ef03e6 0x2bea01ac035006e 0x20fe2b185670bea 0x283e15782bb0d31)) (q (w 0x2a5e1298255117d 0x9ba57dc4851161 0x19843604b4f857e 0x1ef4114832896fb) (w 0x7bc19343298292 0x2e2e0a884d69713 0x1892023c329008d 0x2c6a194c60908fe)))) (q (q (q (w 0x17dc3238b8d892a 0x20fc3f785630ace 0x204a023c0470ffa 0xbf40a487bd0452) (w 0x11c41281490f7a 0x52631189bc808f 0xc9a41fc151064d 0x181c3134b8f84ce)) (q (w 0x2e4e15f8b109723 0x26525cac41b0865 0x5ec1344b97818e 0x159c2fb89229733) (w 0x11443f749238ac6 0x135c06c8495093e 0x1c84032814f01f2 0xdf41c384150f1e))) (q (q (w 0x16a41f985a50aae 0xe1e02385610ac6 0x1ef449188250ffa 0x15842b185a90822) (w 0x161c31e478f808e 0xafc59147bd8946 0x60e34081828fdf 0x1b9a412c47f1101)) (q (w 0x8bc0e049238cba 0x5444e94b9b82ee 0x37405c80f6973b 0x5f41a58502973f) (w 0x66c1ae895e82fb 0x1ff420b87209743 0x1ff2390c151029a 0x16a41f98411173a))))) (q (q (q (q (w 0x1e3c02385610ac6 0x2e961568b229747 0x15842b184110b51 0xe1c5044ba7808e) (w 0x135c24a862f0b7a 0xfcc3908ba70ffa 0x15842b185670b52 0x2e8c410878f008e)) (q (w 0xe1e17b8684808f 0x19822b0c41309bd 0x18d22b1c0dd01c6 0xd1c4464567855a) (w 0x1e3e20d8b388e43 0x146a3fec4170b51 0xf6443548218b5e 0xfde24483f69413))) (q (q (w 0x2e8e10882150a35 0x23625d3c1331239 0x14225d4cb770b72 0x38c07b4bab8bc6) (w 0x12c0df4bad80be 0x2ec61b08baf808a 0x1a5a5becb7d1639 0x197c108829703de)) (q (w 0xc9419381bf0382 0x2ece07680ef01c6 0x6ec0788b89030d 0xd7422140f1837e) (w 0x2b325c4c5630cc2 0x66c1ae81bf0082 0xa7c14c831e976b 0x278c27f4bb78d46)))) (q (q (q (w 0x11bc36383490866 0x2ecc418844307ba 0x157c05c80c50836 0x197c32c8bb70b76) (w 0x2e4062841b1712 0x5224f1c4eb176a 0x6641928327052e 0x2bac4af80ed1736)) (q (w 0x1f544ee8a991502 0x52606089e30672 0x8361a4820d0865 0x157c0e986950b75) (w 0x257c1ef858e83a7 0x27fc4f981af12fa 0x1a5650986ef0df6 0x1f7c2b482eb0c69))) (q (q (w 0x288a4f1caeb0e66 0x161c34b83a10952 0x27cc0d7897d0ab6 0x197c377869513fe) (w 0x2e84115822f1712 0x31406089e30d2b 0x106c275820d0172 0x6bc1f0897c93c7)) (q (w 0x11fc28186c7117a 0x106c34b8a150862 0x197c275822b045e 0x74c05c80c50cb2) (w 0x2e4062841b0012 0x27f44af49ff89d6 0x278c4ff8339066e 0x106c2758ba1041a)))))) (q (q (q (q (q (w 0x11ac2dd49e384c6 0x22f41ad8a1c88d7 0x27f61ef8a2e917b 0x1b1a50ec4af087e) (w 0x2432c81d3117a 0x1b6c24948bd8836 0x1b7c24946db8d4e 0x110c21f856308da)) (q (w 0x10d421b83bf066e 0x104423146df8836 0x124a540c38f071a 0x2c7421f439d873a) (w 0x98c0a48b6c963b 0x110a4f1cb6d13c6 0x2e6e2b18661175e 0x2ebe22183dd06c1))) (q (q (w 0x20c422183dd1761 0x73c5d94bb58836 0x6fc32b8687033e 0x1b045da80ef01c6) (w 0x2e4062841b1736 0x2ed63aa84de9767 0x2ee65d980e11531 0x2eba0e9c55d03a5)) (q (w 0x19843608b1b01c2 0x2ebe05c80c50836 0x2ebc5ddc05f16a5 0x6e623f81b8975f) (w 0x10440ab84951769 0x1f243998713087e 0x2ee411a8baf0672 0x26ca389c0c10836)))) (q (q (q (w 0x1c4a4d9c5e505d6 0x1a52389cb6d13c6 0x2e840a4820d13fe 0x31420d8af309d6) (w 0x11ec36341498172 0x10fc1dd84d507aa 0x136234ac41b09ae 0x2dc44f1c9ad0cc6)) (q (w 0x240e98695093a 0x106c07185630cb2 0x17c1d4469582a2 0x20c422180f9093a) (w 0x1a560a8841b0d2a 0x1ccc28189b30fbd 0x1a5419b833d150e 0x2cc13187130292))) (q (q (w 0x2db405c80c50182 0xd6c5a683a08293 0x2e2410680e10886 0x1e343c0841b09d6) (w 0x214c44f87948d2b 0x1cce2b686268e27 0xea44d9c04516a5 0x384418844307ba)) (q (w 0x2e4062841b0d2a 0x5260a48b6d0f02 0x2e406283dd0751 0x27fe16f8b0a8d2b) (w 0x6f40e08209033d 0x1c4454987b4833f 0x1942678285025a 0x22f406e8b9f01ea))))) (q (q (q (q (w 0x524131843508da 0x5f45d08b1b092a 0x2bce20d84eb041a 0x2bcc05c8b4d1179) (w 0x13ac5d0817d041a 0x1a7a579c2630836 0x124c36f86d707ba 0x10d421b83bf08da)) (q (w 0x158c4d644938836 0x10d4267849d01ea 0x17c07b46d78836 0xd8236fc5630cc2) (w 0x1b7c35d84430006 0x12c41d086a50ac6 0x10dc1df846d0f76 0xd2c142841b086a))) (q (q (w 0x6f2585c41b086e 0x38c02f84430096 0x1a1c077819e973f 0x2e7c34a86570886) (w 0x3be05c80c50836 0x67e2f289ff13dd 0x16ec14c825713a9 0x10cc27e84f70c56)) (q (w 0x1c4212bc46708de 0x3e409681351526 0xe842b18b9b036a 0x261c3dd80c5092a) (w 0x2e4077817704ae 0x106c1318b0b0182 0x1f0425084b10f6a 0x5cc06080b3033e)))) (q (q (q (w 0x2bcc0a48b0b01de 0x1eba077c2851636 0x3be0a480ef050a 0x3bc0a482850efd) (w 0x5260ac8b2881df 0x18f20cfc4a10f0d 0x1aca12bc6370c0a 0x2bce06e846f866e)) (q (w 0x2c2e209854f0719 0x231c40387fb0e3e 0x16c0318065099e 0x3dc07a835907ba) (w 0xcdc1df80e10886 0x10d421b846d068e 0x1c7e58d80ef0836 0x10cc5d0c3b909b1))) (q (q (w 0x2cec5cf4baf935a 0x1a0e3418b9b0cc2 0x19fc0048187173d 0x16ea004c1cb03a6) (w 0x2b843e141d38532 0x2b863db87310f82 0xbd4190829b0249 0x21e11589a9010e)) (q (w 0xa5c28b86110b75 0xc9c19280f1176e 0x197c1d48681010e 0x272402f80650ce2) (w 0x1234570813716a6 0x110c06080090742 0x31405c8a990d06 0x119c259841b04c6)))))))) (q (q (q (q (q (q (q (w 0x38458d844307ba 0x2620d80ef0e3e 0xb3c0f781eb0381 0xb3e59c862d0c16) (w 0xd745cf8b3b1761 0x1aa435686530cfe 0xb3a305c6830d82 0xb3e20d84330782)) (q (w 0x16c0328b0b0e21 0xe843058ae1059e 0xd643db87bb0f6a 0x98c54c86830886) (w 0x106c5a68433068e 0x182e2a78a80859f 0x22fc2dd8a7d0d91 0x3c45db82970a2e))) (q (q (w 0x2d340438327064a 0x4dc4e4867100ca 0x1ae4219834d0736 0xea432f86810d06) (w 0x31420d844300be 0x2d4c1318a990172 0x2425084b3059e 0x2e406280c101de)) (q (w 0x38422183dd0e3e 0x6fa004cb1b0836 0x22167c1bd1676 0x8c3594009850a) (w 0xf7401188c68a2f 0x3ea308c44301ee 0x1b5c267867f8046 0x133e20d8437086a)))) (q (q (q (w 0xefc418846d0c21 0x1b2620d8435086e 0x1e343c086d781c2 0x182a38fc00901de) (w 0x17fc1a38b5300b6 0xd6407787890876 0x1dfc20d80e10886 0x26cc330460b8012)) (q (w 0xf743c687810742 0x26ce233877f0886 0x12343c982eb0e25 0x179c30584331366) (w 0x2e406280ef0f12 0x20c438f80c10e5a 0x243bf841b01c2 0x3be5d783a08013))) (q (q (w 0x9ba004c2850011 0x2d1c0bd860b8c46 0x157c52787ba8e27 0xaf4137471f8ab2) (w 0x1ab2540c17b1367 0x246a0eac2d103aa 0x9bc2ac8493021e 0x10dc19b8b4702f6)) (q (w 0x1e5a356c41b086a 0x1ab63568ae196da 0x2eb43d28af30c21 0x3743594611866e) (w 0x10dc1df8337175a 0x16ea579c41b086a 0x145c2af855d04aa 0x184457980f70d92))))) (q (q (q (q (w 0x11b45d686ad0a2f 0x10d421b83bf066e 0x1c4c57046118836 0x2c6c308841b086a) (w 0x2eb428b46118012 0x10dc1df833708da 0x1c3a28bc41b086a 0x2b8609686ad9526)) (q (w 0x38407b80f500ca 0x15c2579c4950f3e 0x95446486df0dde 0x5ec27a890d04de) (w 0xefc19b8af3168e 0x145c20d8435086e 0x3dc03286ac89eb 0x1cbc3cf815901c2))) (q (q (w 0x184427a89450e26 0x2420d84350a2e 0x198227acb1b092a 0x1e943cc83a11776) (w 0x2b8407c4517969a 0x1a545d9805f046a 0xf7428b820d09d6 0x125420d80e10886)) (q (w 0x31c3cf87990172 0x145c0a487968a2f 0x31c3cf88e7092a 0x184c425862e8293) (w 0x1eac2f184b30f5a 0x145e06381490f42 0x12bc303878f0741 0x22fc07846118952)))) (q (q (q (w 0xd840438a7d0d02 0x19424686710cbe 0x110c1d089c900be 0x2d3409b8b530cd6) (w 0x1a0c36080e10962 0x145c20d80b9018e 0x2c6c0a487a50f2e 0x13d400480c70f32)) (q (w 0x104c0088080810f 0x80c2bf861507f6 0x178c31984e30232 0x11c0ac8aa105ca) (w 0xccc0fa81928103 0x165c156850d0022 0xd1c1e0862b0a9e 0xe841db848d0866))) (q (q (w 0x181430c84b1169a 0x192c32685bf0b9e 0x1eb40ac83090bee 0x1e8404087ab0c22) (w 0x1a0c24a80b311ce 0x1e9420d80b90292 0x1e7c0438b1b0f32 0x11c00484f5018e)) (q (w 0x285c08f80f68103 0x2c6c04080c500c6 0x21e2508b1a8103 0x5fc13740818102) (w 0x2db43bf40f18576 0x24040877d018e 0x13ac54f84928293 0x19841b0814104aa)))))) (q (q (q (q (q (w 0x3dc07a804500ce 0x19a42b186bd0886 0xefc25783a10d8e 0x10dc1a5846d086a) (w 0x298a0a0c41b018e 0x2d1427184051626 0x1e4c4a2872d02b2 0xc2432589970c32)) (q (w 0x1e040a087950bee 0x243be80c70f1a 0x2c6c24a80810f0e 0x1e0436b80470292) (w 0x2043be80c70f1a 0x133c58d41418012 0x1e043c680c70282 0x2600480810efa))) (q (q (w 0xe22040c2c30e65 0x5262a281418822 0xd862b9854f0b59 0x26b2236c66d0d25) (w 0x6a429644cf8cc2 0x145e2a2852e89eb 0x18460ba82bb04dd 0x1902315c60f138d)) (q (w 0x2c12334c60f052e 0x19b629d859109de 0x13b2338c5e31301 0x17dc14144ed8d86) (w 0x295418487528d07 0x1a5602385f7124e 0x11c18487531111 0x123423f86c68d5b)))) (q (q (q (w 0x1b7e35686828daf 0x1c4e17a82f90d25 0xc9a1cac3950739 0x1aca1cec22f0582) (w 0x1cce21a8437077e 0x212e3e08a590f6d 0x1eb43d08a590f55 0xab449e8948928b)) (q (w 0x1baa49ec57310d2 0xcc57e46eb8cb2 0x17dc18489969303 0x9ba531c7b7138f) (w 0x202254fc175058e 0xf042b74ae18b22 0x2e0257ec62d15e7 0x2c2e2f984ef0b22))) (q (q (w 0x2c4e2fb83090c95 0x1a0259cc8591045 0x1db459c4b3b8d6e 0x271c3cb4b39808e) (w 0x173c2834b458f5a 0x2e0629d8506969b 0x2e025cdc5810325 0x11c1824b8189de)) (q (w 0x79602381e4860b 0x233238ac0470e29 0x11c16c48cd808e 0xb5602382d485b3) (w 0x2222470c04711c1 0x11c4c54889808e 0x230602388c09317 0x52008c0470021))))) (q (q (q (q (w 0x11c00c4015808e 0x216602388588033 0x14924dbc047136d 0x11c03a4525808e) (w 0x28060238a0080eb 0x1f9252fc04714bd 0x11c58a47e5808e 0x29560238a54962b)) (q (w 0x2f2542c0471509 0x11c32840bd808e 0x23fe02388fe8ca3 0x207a023c0470eb5) (w 0x6b4004475b93ae 0x1dec5858768973f 0x1c025d6c16d0eca 0x19744ea4baf8022))) (q (q (w 0x2ec62d9862693ab 0x1ba25a2cb450f55 0x5437e4bb38032 0x225dac0110032) (w 0x29cc3cb4bb9850e 0x2ef653987ac9777 0x245dc828b1775 0x545d74bbb8836)) (q (w 0x62c57f4baf8032 0x62c57a4bbf8aa2 0xab43ac418b8aa2 0x17dc35689908eb3) (w 0x4400c86e08d5b 0x2f064f28b0c95eb 0x18b201dc0770075 0x1142214077857e)))) (q (q (q (w 0x16cc1344bc38cc2 0x3845e18b52978b 0x2b6a5e1c41b0172 0x545d945418a82) (w 0xaec34b4adb8022 0x2f0c1d04bb3855e 0x1cb25e3c4b11787 0x31c3cf4bc9858a)) (q (w 0x27741a48bc69797 0x2eec4218433004e 0x38c3594bc78836 0x2e45e183dd0886) (w 0x106c219802713ba 0x2f0e5e38bbb1086 0x1a4c332808300cd 0xd7432c865316a6))) (q (q (w 0x2e41ac8b0f0f46 0x18b43d082c31406 0x2f1c5e183c100ee 0x9c50a89dd173e) (w 0x2eec421841b0866 0x2625580091772 0x13f4255cbc50c51 0x2414387928ccb)) (q (w 0x29cc3d54843973e 0x2620d80091086 0x210e2a885730a15 0x1e82501c4eb0a05) (w 0x233431a4b53818e 0x15ec07a88e71787 0x1d3c44480e1026e 0x265c5398bc5861e))))))) (q (q (q (q (q (q (w 0x29e2539c5f70836 0x23345324bc78aae 0xc3c3b087391112 0x245dc8a72979b) (w 0x2ee45de84951776 0x4bc07a40098836 0x2eee1a5843694e7 0x3e25dec2b30641)) (q (w 0x2e43308bcf80ba 0x3845b683a1018a 0x56438787970962 0x2ca43cc812d02ae) (w 0x12843cf8467092a 0x24248872f091a 0x2f143254b299772 0x1eac5a285f70c26))) (q (q (w 0x2ca624a8bb91652 0x4d41a5804500cd 0x3d4364844301ee 0x10dc36b866701c2) (w 0x2f2c25880678836 0x2e7c3e48b2904c6 0x792333c009090a 0x7145e2c23b0486)) (q (w 0x29643fb4bd18aae 0x10dc40084930696 0x2c5a5e9c7c90836 0x2f2c5e98bd581c2) (w 0x199c59482630942 0x19c5dd84928ccf 0x31c0708a990d92 0x2ca40048b9f0836)))) (q (q (q (w 0x2625886670996 0x22033c0e114e5 0x1dfa004cb2917aa 0x1f0a249c793138e) (w 0x2e7c3ca84b18516 0x31c5b646678012 0x2ee454cc7ad0d93 0x1e5a004c0090cce)) (q (w 0xfb432346678516 0x1c521f5c37307d6 0x16642d447158af6 0x2eee50983229653) (w 0x16aa238c60908e1 0x1cca5e9c4110aae 0x2458d4bd78052 0x164412185a48013))) (q (q (w 0x5457a4bd98a8e 0x2f6e18181e495eb 0xe82004c4b30011 0x26941dd856307aa) (w 0x127c07680c509ae 0x5cc5924bdd8672 0x260048b1a964b 0x1f825edc30717b5)) (q (w 0x3143304bdf825a 0x8542c64be18172 0xc8e464832297c7 0xc7a106c4eb0419) (w 0x138a5b9c63f16e6 0x178c5a64be587fe 0x2f9e52d85510ae6 0x2fa613581ef0309))))) (q (q (q (q (w 0x18f25f5ca010665 0x2ee43d24bed8966 0x1b243dd4bb98012 0x2e7c004878d0516) (w 0x3043a140099772 0x2ee61878b14973f 0x10fa5f7c0c10e8d 0x2f7620d883117ba)) (q (w 0x2fc620283510715 0x8545f9c1f313a9 0x1b6e1df86da97eb 0x14225fbc5950a55) (w 0x7925fcc5730aa2 0x161429545818b02 0xb943cb4bfb8c7e 0x55c5494bfd8e5e))) (q (q (w 0xd6c257843e9527 0x15d41a7850a97ff 0x12e425f87b09803 0x1cbc47389169807) (w 0x30161ac843e922f 0x10143d84c07871e 0x302e01489949813 0x30362de85c90a19)) (q (w 0x303e246847f10d5 0x15ba27bc4f7086d 0x196438949239246 0x2c7658e84d09823) (w 0x29e2609c4070b59 0x15dc2d64c15940a 0xd741ad8b64982f 0xd762e0852286b7)))) (q (q (q (w 0x9b43998029086d 0x9b415d818496cb 0x1b6c21a4c1984d6 0x15ec0f24c1b886e) (w 0x2fe260fc635183b 0x30862f18a5b0b9e 0x2f25fbcbf703c9 0x2f9c30a83ff0816)) (q (w 0x1f4e52d8c210fa6 0x2f5e4ca8bd704dd 0x752610c02104dd 0x309614b8c2383de) (w 0x2fe25dccbb9132d 0x2aa41824bf982d6 0x19241f789969553 0xa243cb4c278c26))) (q (q (w 0x23d60a788f49853 0x582615c0c71241 0x152449f4c2d829e 0x30be156826e8a93) (w 0x19a4b8c0e112e1 0x2a7c3cd40678182 0x2a8e2ee8aa28f37 0x1d36137874d0e69)) (q (w 0x2ee22a9c553127d 0x1d4c2ee8831092a 0xa344b887c30c26 0x221249fc5f101c2) (w 0x15ec1824bb98b26 0xf6c30a8632860b 0x59c2bd88889863 0x30d62c985aa9867)))))) (q (q (q (q (q (w 0x143261bc2171109 0x2e6e2f185071736 0x16440b383050b49 0x644286430594be) (w 0x143604c3986a6 0x2c7620d8435163a 0xd3c05e83fd0b59 0x142428386151402)) (q (w 0x1cec2ca88949877 0x1cb439585391316 0x1fda44ac2e50a62 0x15cc61ec7870a72) (w 0x14c42d585a50822 0x24262f18908987f 0x5c43a585390eca 0x30ea620c53102d6))) (q (q (w 0x178c54e89cd0b9e 0x23643fc4c3b8ae6 0xb94500873d14f2 0x2b5c2b98c3b05ae) (w 0x23663b485310f16 0xc1459acb35101d 0x14c46208c439876 0x16942b9880e988b)) (q (w 0x262c3ca85950a72 0x14c46208a01060a 0x14aa622cc4505ae 0x2804438459f8b3e) (w 0x15cc54e82d71316 0x184c3b4853115ae 0x1e8429c877c90e3 0x310e2988c42988f)))) (q (q (q (w 0x21c640c88710f15 0x28c064804916f9 0x10d4455883109a2 0x28e243849f0836) (w 0x1cd2064c0b31221 0x2e344e349119116 0x2df649f89711052 0xe2a61dc54f1875)) (q (w 0x10441b04c4980b6 0x2a0c12a87329897 0x313619c88548e67 0x21c2627c1ad1881) (w 0x14dc0d689711886 0x2252621c009189e 0xb9416b873d1402 0x28042ca8c3e912b))) (q (q (w 0x236620d88d9187f 0x31340518c4f035a 0x1e8a628c0090a6e 0x28c6288c3f987e) (w 0x246278537035a 0x31144384c4d989a 0x262c16b88d890e3 0x313424f8c3f0012)) (q (w 0xb7c4c5889510e2 0x14dc6278c4305ae 0x1df216bc009035a 0x19fc35948718516) (w 0x123c21a467f911a 0x38c06e841b0cfe 0x19fe446833701ea 0xb5c31084930f29))))) (q (q (q (q (w 0x2df44b88b1b092a 0xd1c5f342d78516 0x81c3cd4493911a 0x22564e68a008d67) (w 0x169430a859307b5 0x7ec0fa8b21153a 0x13bc28480390a0e 0x1edc3dc85e30ae6)) (q (w 0x14c40d685390a6e 0x9442b2891491b3 0x223427d890d1062 0x2c6e0638009093e) (w 0x21fc4db83651861 0x1efc00485310ea6 0x26de16b85fb127e 0x1704296835910a9))) (q (q (w 0x1ee42fd8531136e 0xb5c3df80090a66 0xd945dc4855927e 0x24b4259885486cb) (w 0x2446c85330f72 0x215616b893f0f7e 0x1dfc42a84930f6d 0x24fc3df800911b2)) (q (w 0x215616b8797018e 0xa8c2bc847907b5 0x17042ea81e50c5e 0x12543e781a10b9e) (w 0x384221883106b2 0x2c6c3da8411113a 0x1ee449685fb06ca 0x14c43a9841b0a66)))) (q (q (q (w 0x2446c877f0f2e 0xb5c42a893f0f7e 0x1edc06384928547 0x23643bf87970546) (w 0xb5c49f87bf0012 0x124e2bd8bd88547 0x14cc3dc85910d2a 0xa8c3e188d90efe)) (q (w 0xb5c49f87bf0012 0xa8c3e186211096 0x23fc2cf42a385ae 0x232a2cfc5f303ca) (w 0xff461a484b869e 0x101c2bc85ac90ab 0x185c5e2885507b6 0x1ee443c87530c2a))) (q (q (w 0x14c429c877f0a66 0x24fc3df80090546 0x28c3da487985ae 0x27fc2ca823b17a6) (w 0x1d4c3d788791182 0x1ee429c877f0546 0x24fc3df80090a66 0x164434a40a385ae)) (w 0x1ee405187c30a0a 0xb5c3df80090a66 0x51c2a3127e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008535035191302),(4,8121024599),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,1026920227353051177),(21,981902380337037398),(26,8043667713235424002181),(28,604186074354943536044875022504),(29,59243416400319521383055493),(35,77078356160925530878091426),(42,572024229395554336),(51,712733),(57,140203236507863),(58,9408947485158948569250),(59,563009333223759925),(64,563017030409134125),(65,4362461201),(67,794711),(74,6510329948),(75,572025876515348512),(81,139094999621696),(83,8389271629),(90,1823994134915096582),(94,981897982156251301),(100,13221666898),(103,4624929188316085767854326434472084),(105,12080873621),(107,1148544912331382946),(114,51682885648391),(119,1010191112170163811342143209504),(120,454899300049461268),(129,1126021967331434643),(132,108312969494662),(136,436900846203305999),(138,8301958157414907936913),(145,52231030439956),(149,1108016365720871127),(160,1044958823105216708),(164,1040455223477846212),(170,7121298999746992775313),(176,22542136016913),(177,468396903785332753),(178,9335097462319832539309),(179,140204712976574),(180,8523726935),(190,468429893160738821),(193,14905203422929881440260),(194,10773348923201055662084),(195,10773348927599370608644),(197,125907236135081),(201,810742502202318980),(202,1026915284316102788),(206,1324083581899038726),(207,1008898681883779112),(208,1108012515215138985),(213,1035923583082487942),(220,8389353532),(228,1044943978355630216),(230,572025879535558743),(232,6174203923),(233,549493036112388155),(234,307041168638452088749129302044),(238,1099008066820260036),(242,102266259734690),(252,130857454665901),(262,468430992874029133),(270,1148553160413692070),(281,17614096561584327188230061121174118446),(284,140203236540631),(299,76473561164686140237529182),(301,7748447747163028619411),(315,544992186538844167),(320,118761685926023),(337,139100301221952),(339,9076897086833086128283),(340,53332488675393),(348,68725651234845),(359,722988418703555085364703068164),(362,869298643609600157),(363,139101173637184),(364,851279847053607069),(375,864795044384989340),(376,1135011022027219100),(386,9408979015856448610466),(401,257522057164158973076612423712),(404,8389492827),(410,80273342496835),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(422,1459221259950268420),(427,125358017388676),(429,2150190460839210870385628521054212),(430,140204444655847),(431,1468220762757849094),(432,139103590547632),(434,127558852665510),(441,1035945575865442438),(445,1121523314164293729),(451,69826370871355),(458,12839492374438441771036),(459,33551602663459632861003820),(462,292758717542432797),(464,15053020595190753755202),(466,923326993851793540),(468,30830486412040401280090116),(469,932334193106534532),(471,69827377856604),(472,986377388634980484),(473,8523358256),(474,119860593524899),(477,53332622811168),(493,981897982156210240),(497,1139514071965794452),(498,8781695134059420057773),(499,140201759989950),(500,69827377520690),(501,77078245480481431196590214),(507,563003284902903825),(519,7563957791726800871560),(533,119861130453138),(534,140203236450473),(535,140203236507838),(549,8265145763751085457574),(552,999917878962077846),(555,123709488226454),(565,441403896880578610),(566,32040297616812779986280454),(567,3689691126247949647876),(568,4612109407376003186714),(569,3557031958),(585,1148557008703955113),(597,563000534983155748),(600,139649319157824),(615,262472608211071987802104184836),(621,74357239909522245437104278),(630,262474119626695511910847709250),(632,15436906723),(634,9076843046387410583687),(635,454917993693224980),(642,140204712566957),(645,1062977070777794724),(648,1071984270166614182),(651,140203236311206),(656,1062976519612530855),(657,140204444541154),(658,9408947493955041632418),(659,29139205685253),(663,1148545463832068262),(672,9003051565391419875492),(676,1121531563521925345),(681,1121531563521908961),(688,1013431976445870225),(689,1842020080779714564),(690,1107983376008601623),(691,16980475965),(695,1639370194458083372),(696,1639378441399271468),(704,9335119980315284979874),(705,1135037413527748780),(710,1648378493358686254),(711,1648386740299874350),(719,631419546256495266526410383522),(720,1144045712428351662),(742,140203706269907),(773,4612176961917619044372),(776,292763115857453076),(783,1144052860663316666),(789,8523595835),(794,16980476092),(796,6510272582),(806,140203706269886),(807,125355601207437),(808,77078245480485829779751074),(809,1751936540138848260),(810,3557031944),(811,1769950938648330244),(812,1787965337157812228),(813,1067421839351357493),(814,1751958533056086060),(815,1823994134176776196),(816,1842008532686258180),(817,57181383303245),(818,37782953708079374922121269),(819,98967388422196),(820,69825297096763),(821,68723839295520),(822,140203236565190),(823,68725987065888),(824,1139536614974324900),(827,3318043),(828,3350811),(830,3252517),(831,450407793640579092),(833,1148522370530853014),(834,69826370846779),(836,3252519),(838,3350823),(839,1769972931565568044),(840,1787960941393371154),(841,1783483730447679532),(842,1148557009173708864),(843,1819512527466643500),(844,1842030525603495980),(845,1108013067185963183),(847,14352044320389790793794),(848,1769946542883889170),(849,1819486138784964626),(850,14499618272979467206722),(851,14794766178158820032578),(853,1148557009711014095),(854,1148539962314211392),(855,3350845),(856,80273342496875),(857,3549684143876860696452596303560710),(858,3252549),(859,3318085),(862,3252551),(863,3318087),(865,14942340130748496445506),(866,218259904036963),(867,14610298737421724516418),(868,5839003701),(869,37480722140567033904218156),(870,68725651152941),(871,32039854998555396720312336),(874,3318097),(875,14610384314611744227394),(877,2515281263158786803703399991230492),(878,3318109),(879,9408641212894684561472),(880,756685010740740136),(881,1026900988382969956),(882,864771401797632064),(884,1134987379439861884),(885,1643850149081956356),(888,1143994578694602878),(891,963850593599782998),(894,1035908187637710950),(895,1008886589873487968),(896,810728206269186100),(897,657604719426961424),(898,69825498579009),(899,85771571437601),(900,68725987008532),(901,7564034360067291775109),(905,1783483730917580844),(906,9408978983416224784534),(911,105561505751093),(912,13221158932),(916,15944260919304),(921,30226170995112636873490436),(922,3984965149811403989012),(927,262472607768350135533854523408),(928,1476534280),(932,6510313559),(934,76468395468285329061216276),(936,140203303493808),(938,14563614787),(940,604183958513249642429562200156),(941,16912310364),(943,6510329936),(945,140203236565207),(947,1071984270167023791),(949,1148555360443547799),(951,3837377668281373466665),(952,563003283762225172),(954,1139538264174731440),(956,139101979811997),(961,2150098844208105591415719610859524),(967,68727664730189),(973,2150098844208105591414070947512326),(979,1013428677374386321),(984,1117012568181407864),(990,572024229798355023),(995,1031448024222597253),(997,1044962122311188646),(999,1044962122311188649),(1001,76473007712826535630413980),(1003,562985691710398496),(1004,1071984270032773325),(1006,1116972980930379896),(1008,69823350931488),(1010,8043748802220791185540),(1015,69827377504309),(1022,1071986468787191953),(1028,1148555359906750654),(1033,4362584112),(1038,140203236368560),(1040,554003234286264358),(1042,8389353540),(1046,463924093772251215),(1047,69827377741886),(1048,6308945942),(1049,8389435469),(1050,69825297276990),(1051,3556950024),(1052,4026966066),(1053,9076874549041592393878),(1054,810733703222796349),(1055,53330676514864),(1056,140204713124076),(1057,1139536612960837796),(1058,9408839395470833500310),(1059,69827377725500),(1060,32988906012701),(1061,9335151507164830122189),(1062,134702322122872),(1063,139104798802156),(1064,495453140528439366),(1065,140204713083068),(1066,127558852665520),(1067,13540387581146570522690),(1068,1148557008100040866),(1069,76471494859125663271723153),(1070,9335151507164830122180),(1071,1040450275608510614),(1072,69826371108947),(1073,1148557009576886460),(1074,1148541614467235975),(1075,1121531005711491109),(1076,16980418748),(1077,262470492037476332793191841836),(1078,139104663568436),(1079,968383332164452484),(1080,106114952101928),(1081,139104999710901),(1082,9076901584935490994326),(1083,123709555400911),(1085,139104999612573),(1086,12064648055249806393410),(1087,16980222140),(1088,6174761028),(1089,5152341173534631639017965820797078),(1090,1071984270166769830),(1091,1071984270166769833),(1092,140200551743650),(1093,16980082797),(1094,5839028244),(1095,69825498669118),(1096,1139541563179573456),(1097,1139532766213980314),(1098,9335083931727190958242),(1099,4563820564),(1100,1144045712428294318),(1101,1071984268623323333),(1102,1139538263033618601),(1103,8523538497),(1104,454896551270359060),(1105,74357940935341591244529842),(1106,1044953874564677768),(1107,68725651243059),(1108,45633759518740),(1109,572010484829143110),(1110,53332153090118),(1111,53332622934081),(1112,68725651284021),(1113,274854729019115366590001463342),(1114,69823350833184),(1115,69825498456112),(1116,97315302678593),(1117,1148557009711120606),(1118,141574580437455128254503322187381472280580),(1119,2150190453584585897409895756611588),(1120,1139514621721690274),(1121,69827377741889),(1122,130300517498940),(1123,262473514794756239832709087236),(1124,468429893160902701),(1126,1139514621251829917),(1127,3837386693623106936873),(1128,69825498578976),(1129,9224471042172615540923),(1130,3837377660034230853670),(1131,76473634987712128990462130),(1133,572025878327337013),(1134,563000534983155732),(1135,68723839205405),(1136,9298230997419579539660),(1137,1148555905367113890),(1138,10133700616),(1139,12080873493),(1140,9187541525778134745284),(1141,8255143956),(1142,136903559659584),(1143,50581091942420),(1144,869298093920936096),(1145,69825498677280),(1146,53329065590801),(1147,98410317651988),(1148,10133700628),(1149,563017029805252677),(1150,9999974468),(1152,68726725246996),(1153,68725651431484),(1154,68725986852924),(1155,68914527372429977790414868),(1156,1139538264443338916),(1157,37386952409108),(1158,3557179428),(1159,1148557009710727343),(1160,76471494534826900232413204),(1161,105563586043937),(1162,69825297104947),(1163,810733701343887412),(1164,1126004373065261210),(1165,5838733332),(1166,53332622442525),(1167,68725987065885),(1168,6510272532),(1169,32947139744644019507281964),(1170,1013406683718885509),(1171,1148557009711120574),(1172,103908211294240),(1173,1071986469257216049),(1174,1040437078246555688),(1175,292766963879641105),(1176,7084252354570109820981),(1177,123709957996577),(1178,4026966052),(1179,55529364168745),(1180,563005483121025065),(1181,69827176415297),(1182,1139536612959887380),(1183,139104931733568),(1184,69827377684545),(1185,140203236540585),(1186,810717210481557556),(1187,130857454641328),(1188,1139540463466348708),(1189,8389320733),(1190,68724979900436),(1191,1013428126947508360),(1192,32039596730626465721270276),(1193,9076811514592278274246),(1194,118761685827731),(1195,1117010915222388856),(1196,1148555359034204353),(1197,314470321470415540720478142508),(1198,1044958823105200264),(1199,544992186539229222),(1200,752161617890566242),(1201,123709555318944),(1202,1013428677844263072),(1203,1013430327178879136),(1204,1144052858179518559),(1205,896273507364388902),(1206,9076843046387409870919),(1207,1139548161054646460),(1208,1040471),(1209,140204511650014),(1210,130857253478576),(1211,9408911461862038323366),(1212,9408852906269715513494),(1213,127008962699430),(1214,495453140528439334),(1215,9408852906269715611798),(1216,98967322140813),(1217,8301827554674377588872),(1218,468430992873930790),(1219,68726456885325),(1220,1099005867797004493),(1221,1139516821281816738),(1222,9076870068535266418886),(1223,69827377872958),(1224,9408947485158747242658),(1225,69826371108929),(1226,37387422310420),(1227,1148557009710989502),(1228,9261373529272213880982),(1229,17594132267013),(1230,53332488708128),(1231,544996034964398118),(1232,10805764116),(1233,6510305348),(1234,69825498669088),(1235,1148557008100319422),(1236,14905446628855839596585),(1237,6510305312),(1238,15053020599040051101762),(1239,262163),(1240,77078171589914098054824056),(1241,292763115253374996),(1242,131400163344478),(1244,8560329700476840444040),(1245,139104597016763),(1246,307041168527758110209454997532),(1247,69826371133502),(1248,1040450275608494216),(1249,1144034165945630846),(1250,9187550532977523703905),(1251,140204712902849),(1252,218257487634464),(1253,549493036850651186),(1254,139103590383803),(1255,968383331761438748),(1256,9371914346387263750270),(1257,68725986951200),(1258,262462633392378466706752110620),(1259,8389484636),(1260,68725651243067),(1261,69827176046639),(1262,753731),(1263,69825296998447),(1264,136354073288824),(1265,8275485593014008022764054987161632),(1266,468430992672219143),(1267,53332488609824),(1268,9999482888),(1269,8523702366),(1270,37480722203628425615786028),(1271,1098981675319459988),(1272,1144052852139499615),(1273,544994935452770340),(1274,4464575992129231691817),(1275,110621398422651286210592814),(1276,69826371149918),(1277,1108013067185807526),(1278,572025878461669447),(1279,1139514621720789020),(1280,106115355779234),(1281,468430992873914404),(1282,8744801651410700206278),(1283,1139542110049312935),(1284,2251609936497483573855380341899308),(1285,1135025313731870844),(1286,609136625549340423124380074134),(1287,15089914069593136472110),(1288,1139547610291798184),(1289,468430992873758767),(1290,68725651284027),(1291,2751725573),(1292,486445941273698340),(1293,32040260876464610472935428),(1294,572025877991931983),(1295,3837386691975785865248),(1296,1044953874766020741),(1297,69825297129531),(1298,1148545463832150192),(1299,486445941273698372),(1300,8560316189677488537798),(1301,972890232742617221),(1302,122060287959175),(1303,69827377872990),(1304,184724061036560),(1305,262470492037476332790708486148),(1306,9408974512256620175567),(1307,1148555360443285679),(1308,1148554810553598168),(1309,125356473090088),(1310,562985690770808864),(1311,8389279773),(1312,490950090522591314),(1313,31435871794158843363450912),(1314,1468220762757849127),(1315,4021840609817492029444),(1316,32946918347689637716729917),(1317,468430992672694351),(1318,6778748933),(1319,563017030878896181),(1320,53332622712861),(1321,1035950524204638342),(1322,1148557009173708962),(1323,122604070322238),(1324,17114833125),(1325,16980590821),(1326,16980418779),(1327,1148544911525945506),(1328,1044961021591658672),(1329,9408979013656820613184),(1330,16980082861),(1331,53332488675408),(1332,9003056068993060610221),(1333,15101255887),(1334,53332153073729),(1335,9003074085041173471396),(1336,1121526065091354820),(1337,1946337300),(1338,20605244974835051226356791550004461634),(1339,1035925232349929606),(1340,129757943177392),(1341,563003285842878496),(1342,563000535318634528),(1343,123709958054048),(1344,3726535066004918345748),(1345,548917),(1346,9335115477814028288157),(1347,8389402691),(1348,29139205857302),(1349,6510116893),(1350,140202632265903),(1351,123709958054096),(1352,15101313239),(1353,123709957578897),(1354,9076870068535266394319),(1355,2150190453584401461496005454520324),(1356,1144013269855035457),(1357,140202833731774),(1358,139105000005820),(1359,238715522013962260),(1360,139104060186781),(1361,1139548161389895837),(1362,8560329705424709935237),(1363,76473118406819921060741296),(1364,9408979014204631015586),(1365,139105000128717),(1366,8302034751047723122833),(1367,140204444647640),(1368,1121530463137865944),(1369,140202632405182),(1370,35738288988177),(1371,1076417492459208774),(1372,136905574113496),(1373,1013431975909269661),(1374,4362256392),(1375,1121531563521908952),(1376,9076798002144061571207),(1377,53330676531248),(1378,1139547610493419735),(1379,1121530463204942039),(1380,73753182904656193364926645),(1381,1139548161054449861),(1382,5839044630),(1383,35738289143837),(1384,4362584124),(1385,1062977069368484009),(1386,1148541614534877392),(1387,1035953266741813289),(1388,1071986467646464175),(1389,1135026966690889852),(1390,1071984270166909094),(1391,139103590326429),(1392,140204511649982),(1393,69825498677277),(1394,8486529173794392449040),(1395,1062977070777794597),(1396,454892702778163205),(1397,544994935452770371),(1398,53330676531260),(1399,1107983376009314367),(1400,9076798003793396162710),(1401,1639370194458026028),(1402,981897982156013608),(1403,968378385436033174),(1404,2398355985747239239697),(1405,68725986828341),(1406,110016861721360227189096492),(1407,9003056068993060544676),(1408,76473560916982665657426068),(1409,72241878047170970334658756),(1410,9408911461862038323398),(1411,468430988847120391),(1412,1139538263033618577),(1413,140203236565158),(1414,88859885128367218314510342),(1415,127008962560169),(1416,69825498456124),(1417,140204511576257),(1418,9335178535357113548962),(1419,3557007382),(1420,6308946002),(1422,252569087933745495693207183366),(1423,139102919237789),(1425,8523358268),(1426,1067443828376248418),(1427,123709554950289),(1428,1148547661311639727),(1429,9408979022453182972082),(1430,16980025517),(1431,1324083581899038729),(1432,51682885648403),(1433,1013428677374386333),(1434,9371972902526926135401),(1435,9408839397120100843670),(1436,1139532763663155307),(1437,2662693),(1438,139652338819167),(1439,110016824845891427021455428),(1440,981897982155816976),(1441,123709957972128),(1442,8191165085937522180148),(1443,486445941139087401),(1444,1040455223679320279),(1445,69826371084375),(1446,9261364533069216522436),(1447,562985691106279444),(1448,4027015221),(1449,125356405981205),(1450,262463237744553761983627837444),(1451,8412679160296561352741),(1452,1071984268623061157),(1453,19948751844240868136501252),(1454,32038674249289998237229062),(1455,53332421566496),(1456,1008926177124515936),(1457,139104194724045),(1458,247612793271587090876950790150),(1459,122060287959187),(1460,1139538264443191472),(1461,454892702778335252),(1462,5839003668),(1463,1787965337493454852),(1464,119687567288493311217205314),(1465,906210496653136089734894305340),(1466,68723503702045),(1467,35737685082141),(1468,68725987065921),(1469,454914143456403476),(1471,1139548160517775548),(1472,1099008066954502340),(1473,262474119257666047147430658054),(1474,2576175541549621358745259415650348),(1475,69825498677328),(1476,123616465476733269268643844),(1477,53332622835777),(1478,1826903),(1479,2398315446753254703125),(1480,69827377856572),(1481,572025878662881333),(1482,6174728260),(1483,4563894325),(1484,454896551270432809),(1485,626467786025566774630070681732),(1486,68725986951233),(1487,136349911810069),(1488,436899746557763616),(1489,468430992672546863),(1490,12684615745),(1491,6510329885),(1492,53330676457501),(1493,9335115478367811158180),(1494,89618654216292),(1495,981897982156111924),(1496,68726724984883),(1497,14905446628856040955950),(1498,1035947774888738918),(1499,14905261974123822055442),(1501,257522661737749244834262409248),(1502,562985691710447648),(1503,1099004218327802025),(1504,88859885128367218314510359),(1505,1139540459775082653),(1506,102266461036706),(1507,129757473013929),(1508,6198808639032118452264),(1509,123157382692885),(1510,9408979011455716950044),(1511,17593662578695),(1512,6862949995027451101320),(1513,130856984641705),(1514,5838905373),(1515,247612793271618617723609825286),(1517,106115691282594),(1518,4685950429615350276117),(1519,88519209394236),(1520,224854557237254),(1521,1648378493358686271),(1522,123709957988512),(1524,722987208043732520057752944644),(1525,7121298999747663904928),(1526,69827176546391),(1527,139648446742549),(1528,8302007723402040770693),(1529,269902967459890680502558244892),(1530,2251617368972795316747496375877660),(1531,609136625549358421578226122914),(1532,9335151505515360886947),(1533,609136625549358410580089585726),(1534,9334903780586948034588),(1535,572013783364026447),(1536,127558718431396),(1537,9408956494009484279928),(1538,109407715909714),(1539,70125667413868634723508306),(1540,9150598490336890830968),(1541,270245117183557637),(1542,1112516666678870180),(1543,309517049787010571166598676524),(1544,262463238002884740209226858500),(1545,129757943013552),(1546,70126110266374781062922416),(1547,1044961021591421101),(1548,722987208486467894123423760388),(1549,2515281263158676087210160513318932),(1550,1139541010336301218),(1551,1139514072301420706),(1552,270245116042616837),(1553,307041168638452088749129244700),(1554,307041168638461097597651427356),(1555,1148557009710866622),(1556,136902083084340),(1557,6510272565),(1558,53329065574417),(1559,103907405889556),(1561,1148557009107083426),(1563,8781695141206178537647),(1564,9003056068993060610181),(1565,1139536612759666850),(1566,8412724196295184293984),(1568,1139503075641204841),(1571,8412526037911579992116),(1572,972891882010476553),(1573,139103590686896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755209,get4 s2755209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6c2ca83fd0b45 0x2a744e6861503ca 0x30da43cc5730ea6 0x16542d185a506ea) (w 0x141c1a788791182 0x14dc3dc84ef02ca 0x15cc2f285310ea6 0x281c1c28bd086eb)) (q (w 0xb6c11d85a50b5a 0x14242e78a9d1182 0xdd43bf818d1086 0x1d4c05187b70ae6) (w 0xb5c3df80090a62 0x28e15185e5127e 0x16542c983b503c9 0x173c30a8617138a))) (q (q (w 0x18d431985790af6 0xa8c5e58b6c8547 0xa8e05185ed0a92 0x28c15186c90f51) (w 0x16442c989c28547 0x1eb42c88a5485af 0x151415143758e9e 0xdd649b83748547)) (q (w 0xb5c1c2c6150c5d 0x7dc2d685a5080e 0xdd615683750af6 0x2f7243ccb6d0145) (w 0x24dc3d28879093e 0x2f2c43c48cb855a 0x17b42a483751196 0x24dc3d443758a8a)))) (q (q (q (w 0x2db21bac2ad06ea 0xa8c1ba88cb96a6 0x41423c42a38146 0x2a521bac5c30b7e) (w 0x1b2405144798b26 0x24da436c86d11b3 0x21b415148ff855a 0x21b629a89108547)) (q (w 0x214c4078819018e 0x1eb2488c2a30bba 0x24462ee891110a6 0x1fe249fc5351431) (w 0x118406387f710da 0x17c42ee86031856 0x2db2436c2a30aaa 0x11843cf849f17ba))) (q (q (w 0x177405185f10c06 0x244443685550f4a 0x24462cc8a5490db 0x232e05188ff1195) (w 0x23fe46682ed1221 0x245a465c8cb10d9 0x24463a7841b11fe 0x374241817d1179)) (q (w 0x3d45af84d501c6 0x127c5ee84eb0a6a 0x1e7c0a889110f5a 0x28c2f8860308c2) (w 0x15543cc87a50bba 0x21b446587a10f46 0x32c45042a38546 0x22f646c87a890db))))) (q (q (q (q (w 0x95413642a38546 0x236623d89ec9197 0x14241c181f50b59 0xe0e2a688e90072) (w 0x1422151ca110545 0xa4a488c03903ea 0xa8c05189178626 0x26de30a86368547)) (q (w 0x180a4e6cc2b0ef9 0x15542ee84610be2 0x28644e687869433 0x792151c2a30f22) (w 0x27362e786170d36 0x24f621b83471279 0x2f5a50cc53b14dd 0x17b42a44a6f81ba))) (q (q (w 0x1940a680fa8a93 0x160630b8580952b 0x21aa58dc05f01f1 0x160431a4b2184a6) (w 0xf422c0c8cd0c66 0x15fc1a7840900fa 0x2bc23b842a8813 0x2be12e88d30556)) (q (w 0x2cda215c45b1691 0x17e409544778982 0x234e2a78c008257 0x2ac21b2c54506c9) (w 0x14d44674ab18bbe 0x154e2ef8552919f 0x30e259bc17117f1 0x17ec34d4b498bce)))) (q (q (q (w 0x11e62a284788d37 0x1b2a19dc33b12a1 0x17dc32846cb83da 0x25462fc8a0c8ca3) (w 0x16021d4c3390751 0xcdc46345818bc6 0x283619c8b82918f 0x1b6a38ac1d90e29)) (q (w 0xce41ad46db866e 0x2a9e6258aa686b7 0xe0a5afc53511a9 0x178c59b43838bbe) (w 0x2dd61658b74966f 0x15225bec2890545 0xa3c5be4b838bba 0x18d430b8c1c9773))) (q (q (w 0x2f664668bd78c66 0x2f9e1fe859b0b55 0x174e2e385d30505 0x18da5fcc5cf0c6d) (w 0x21725a6c347169a 0x50c07a485d8a9e 0x30c60bc826c9803 0xe3261ac96d0c85)) (q (w 0x30e607c8c3780b6 0x33a395c0c10e55 0x18d41f1861703fe 0x440ca40cf963e) (w 0xf8e060872c832b 0x2cc17580cf10f5 0x21e45cf82a310f2 0x2b7c3d440cf96fa)))))) (q (q (q (q (q (w 0x2df443c8b9f018e 0x177451c40cf819e 0x21e65dc88bc8547 0x33e43c8287019d) (w 0x212c13889b70179 0x13bc50c850708f2 0x206440785fb0ae6 0x14c43ca85370a72)) (q (w 0xc4c14985e50012 0x21e606785ff0146 0x1e2a43dc89f0145 0x22f656b87890a66) (w 0x242988b4d1119 0x27ac5ee4a19819e 0x296445e4adf893e 0x3104282888902ce))) (q (q (w 0x2d3443d8878969b 0x28c18982930012 0x206243cc0cf0bfe 0x283243dc7950a6e) (w 0x12458e848308f6 0x2c1258ec41b0882 0x11ba5a6c495180a 0x2c743d14b7d8772)) (q (w 0xce400483df0a2a 0x12cc61a843e9773 0xf5458e4bdd85fa 0x1eb459e8a6d087e) (w 0x106c21d88230fc6 0x59c2498888963b 0x2c7658e88028927 0x184c2c88b4d12e5)))) (q (q (q (w 0x14c4051841b163a 0x2d3606785130012 0x10fc1ac81a11629 0x2c740b38973092a) (w 0x17242e785c102e2 0x21e4051841b169a 0x2a6405145c98a26 0xd640d1852e9533)) (q (w 0x184c4b98495087e 0x24298841b1532 0x250a297c879019e 0x2062249c49302e2) (w 0x1e8a4a1c80f0a66 0x283254cc7a10a66 0x10fc07283bb07aa 0x128409f8a6d1356))) (q (q (w 0x106c29988110ff2 0x128458c40e58012 0x14bc20d80e50fee 0x2c62072c0cf0146) (w 0x22744448991092a 0x14cc3b4889d8822 0x33c00485310836 0x2272536c5f710f2)) (q (w 0x106c2fb8a6d0eca 0x244a188790a62 0x227c072852f019e 0x17ec5ee40e58146) (w 0x172400485310836 0x33c07284ef0146 0x2cdc2b98a848a5f 0x28c189852f0fa6))))) (q (q (q (q (w 0x29ba297c0e510f2 0x3ec07a82ad0082 0x106c06381511432 0x28c54185e309e6) (w 0x200a2e4c0e50ae6 0x172607285c914b2 0x19fe39788e70cfd 0x13cc31085c91289)) (q (w 0x2ee432145c981ca 0x127c45589eb05fa 0x1f4e06780a30836 0xd1c13781731085) (w 0x106c50c8437055a 0x210e2b985e310f2 0x190c28ac515087d 0x1f4c3fc82fd0966))) (q (q (w 0x33c05180090836 0x210a297c5c90a5e 0x19fa2e4c0e5018e 0x1c3c2c0872f028e) (w 0x1724625824b0476 0x3942798b370a5e 0x21e2051c8790146 0x792051c0a3050e)) (q (w 0x3962f288c11376 0x51e3b285330ed1 0x5c43bd859112ed 0x441a2452f82da) (w 0x18ca2e4c0150032 0x1f4e2e7867f8b82 0x210e2eb825d0b3d 0x1d3244ec2ad17bd)))) (q (q (q (w 0x6043c1474d82f6 0xe0a455c0f104de 0xe0e2778ab90ae6 0x1ed24a1c309184d) (w 0x1acc4c54945851a 0x25de15789a88d67 0x1cd24ddc2510505 0x54448d4a198a72)) (q (w 0x86610c81e494db 0x50c60085650641 0x29be36585008acb 0x159615e88f70ac9) (w 0x23de15882c10d2d 0x2a16137817f0f05 0xa0a58cc0230a05 0x94c1354b1d84ba))) (q (q (w 0x9bc0f48326969b 0x18145fd4bb98576 0x1ed25efc5c70b9e 0x69c5ec4bfb913e) (w 0x1141d44c0582da 0x2c6e0718b1a984f 0x26a25c7cb8f0381 0xbde193832105ee)) (q (w 0x309a61ac8ff10fd 0x110e2208443093a 0x1402613c28f0f29 0x17dc4a14c3f82f6) (w 0x310e18480469287 0x2cde6208b37028d 0x27ca622c533100d 0x15142974c4d82f6))))))) (q (q (q (q (q (q (w 0x31462cd89c2989f 0x314e2bd81f70b51 0x1fdc626cc4d0ff1 0xfbc2d44c558f0e) (w 0x25ca62bc3ff17ca 0x262c5eb4c598972 0x316e1fe839097af 0x2b2262ec40b09b9)) (q (w 0x296c4348a110b9e 0x16a2508c54d0ae6 0x2cb40724ac98b42 0x2cb60fc888881cb) (w 0x215262fc22b0649 0xbec62f48558a8a 0xb8c16f803885f7 0x15cc52d88690b9e))) (q (q (w 0xb7e11f81e48073 0x9ba4ffc9ff17f9 0x266a086c10f021a 0x18c293410f80c6) (w 0x27ae4f588229337 0x28325f1cbe30c79 0x110621f84410092 0x10f61ac843d1871)) (q (w 0x2042506c3010c85 0x2c625fec82302ce 0x141a0c0c5270302 0x1eda1e3c3c9078e) (w 0x2d2a1e4c7b90a66 0x1592210c4210a2a 0x308407d4565817e 0x308605f879a9633)))) (q (q (q (w 0x23da019c0330325 0x1441c440b5816a 0x108c59840518726 0x15860ab85608847) (w 0x26f247bc3031231 0x4b426f49199192 0x78c0f080e49663 0x317e17e88289873)) (q (w 0x208c408842d0fd9 0x116c227442d8f1a 0xf940f24c61897a 0x186430d869b0a52) (w 0x164452f88090b9e 0x12143ad43e58612 0x20265fe875b903e 0x2042585c27b1615))) (q (q (w 0x2ff641184bd00e6 0x1fec4048b0b0049 0x2044143878d17fa 0x201a631c7ed1046) (w 0x1fec4048b0b187e 0x20442ae855917fa 0x207a404c7ed1046 0x191444244938926)) (q (w 0x12f43b5464592a2 0x150c51c476b8bfa 0x208c22f835d86ba 0x2c2e22e8a3892a3) (w 0x201a4a8c9510fd9 0x1fb441188110ec6 0x1db42a383e497fb 0x20443f688230bfa))))) (q (q (q (q (w 0x1eec527849298cb 0x1564404878d18ca 0x124e40888230abe 0x254440d85390859) (w 0x1e92216cbfd1022 0x10b6216849318c6 0xa8e22f85550545 0x1e943dd8afb103e)) (q (w 0x30b2249c289051a 0xa4a3eac7d517c2 0x135c24a89c71672 0x6740d687d507f2) (w 0x1b0435e868d0da6 0x146428d804b06be 0x156c1cd81cf073e 0x208c249875b0aba))) (q (q (w 0x201a1cdc42d0fda 0x1d6c1cd853314b2 0x1fb441184931036 0x31821cdc139085a) (w 0x174429b851906b2 0xa2c4ac881b0f1a 0x17f42ae855b051a 0x25fc2e18b14873f)) (q (w 0x12f44d386130eda 0x1af622d87fa8927 0x12f44d3830f0925 0x124e29b8518861f) (w 0xa24143881b0f1a 0x1e92369c55d0ab6 0x207c369c6d3149e 0x1af44bc8359061e)))) (q (q (q (w 0xe7c3dd855f0ab2 0xd64369430f8ff6 0xe7c3dd855f0ab2 0x113c2e8864a873f) (w 0x17f425e839f04fa 0x269c40f439f88b6 0x12f4187827d073e 0x208c3f6839b0ff6)) (q (w 0x54c497427d885a 0x1eec17e863e861f 0xe7e2c9898c8737 0xe6a091c1210245) (w 0xe6e2ad855f050a 0x31c31f812313d5 0x156c2af839b0f4a 0x1f5a13ec27d0c76))) (q (q (w 0x22a421a439b85fa 0x1fd22afc2ad085b 0x104426e46bd8fc2 0x36c06f86608da7) (w 0x1fa2293c5270742 0x36407b475b94b6 0x5bc0b885da8fab 0x20261718a648faf)) (q (w 0x1e72454c4b71521 0x33c3f8492f8146 0x254625c8b12819f 0x1aca4c6c0a30eb9) (w 0x1fa42f18633055a 0x1d7407d805f0e9a 0x21cc3ce80bf0f8a 0x1d6e29c875a8d67)))))) (q (q (q (q (q (w 0x1fc43ad812f0d65 0x1e1430a827d051a 0x22a439b88a90516 0x28643c246b38146) (w 0x28c3f4828b018e 0x33c439892f0ad2 0xb9431985e31546 0x22a43598aa10c2a)) (q (w 0x1d6e14687728d67 0x2f92439c363089d 0xb8c0194aa38976 0x15fc1e886351292) (w 0x3ea019c405069e 0x208431f42e3825a 0x31c142879c8aff 0x9345b449498146))) (q (q (w 0x2ce629885390fd2 0x1c5c209824d06c1 0x1e144a480fb00ca 0x1fa21b0c0a30516) (w 0x104c59c83610e9a 0x1fc407d80650e2e 0x25241458785051a 0xd8605182850f3a)) (q (w 0x28c550812f0e6d 0x15cc3f4436186c2 0x1e7414587851432 0xd844a48569050a) (w 0xa343f843618146 0xd8605183610827 0x21ce25d845b10e5 0x202c13582ad10d1)))) (q (q (q (w 0x24f24a4c0c70e9a 0x202c4a4893d8b72 0xa143d480c70e9a 0xa341458791051a) (w 0xcbe19786349293 0x116c2738a05154e 0x14d440a89e106d2 0xe24f0c5311016)) (q (w 0x1e444f080398bc6 0x28841a149e18a62 0xd8c4398a2d16ce 0x12ec2fe845b07f6) (w 0x1acc4f089489673 0x25261b0828d0516 0x29ac57a81611681 0xa14473803313c3))) (q (q (w 0x4b41b0828b0d66 0x239a019c15902b6 0x1d343874b41850a 0x2f025f2c1610e36) (w 0xd641b4878b09d6 0x17442e18aca97fb 0x1a2c5fe84db0716 0x18406c80db0cbe)) (q (w 0x3ec07a805b00ba 0x2f943c087890e1a 0x2d044f08405050a 0x4b40ad81590066) (w 0x116c2fe828b0d66 0x1943a0403386c2 0x136c593870289b7 0x1f941a1845501b2))))) (q (q (q (q (w 0xed400a80190022 0xcc4b18aa315ea 0x116c2fe828b0d66 0x1f940a4403386c2) (w 0x640088bb5067e 0x1dd2386c45b002a 0xcbe4b18579065e 0x14c422d85370e1a)) (q (w 0x1d041978af48e83 0x1acc2988c411672 0xd8422d89490516 0x14e43f440338066) (w 0xaa197c7850fe2 0x17d445d43618146 0x1d0625d8aac8d67 0x1b4a427c5bd109d))) (q (q (w 0x17d46304949896e 0x26662e3899893c3 0x266442788750c5d 0x2a8c4d08456909f) (w 0x16741b78b0490eb 0x3a4073833e9333 0x3e400f80f49343 0x28f61178a3c803f)) (q (w 0x265e2fa84bd132d 0x3d407d80411435 0x56c04e4aad949a 0x104011833a9597) (w 0x3d407d8439086a 0x10c022851c960b 0x1b3a5a0c27701f2 0x39c0584be5845a)))) (q (q (q (w 0x1eca5fec42704be 0x14f42864c618012 0x16cc32d850a98c7 0xafc137826b02e6) (w 0x5b40b8852c8cb7 0x1d742fc836918cb 0x130c2608bae98cf 0x31ae2ef8a3898d3)) (q (w 0x2a5a636c54518cd 0x184c54e4c6f804e 0x5c40b58670953b 0x5ac46981468ce3) (w 0xf744354c718a26 0x31d620f843498e7 0x240c21a4c778176 0x146c1ee89f89207))) (q (q (w 0x1cac580874e93f3 0x5ac0b780b3018e 0x146c52285189603 0x2c042f2874e948b) (w 0xbcc3414b01818e 0x4dc07a832101b2 0x2b461798ad098f3 0x31e60b6816f18f1)) (q (w 0x2caa63dc04301ed 0x197a595c2590bca 0x11ca63ec0b9018a 0x12dc5604c7f8272) (w 0x320e20b87a69903 0x2eee2758ba31775 0x290e2758ba31485 0x287a48dc0c71235)))))))) (q (q (q (q (q (q (q (w 0xe7a642c4eb0a6a 0x39c4e8436f86de 0x27460a28a88873f 0x9ba643c4ef0f95) (w 0x136a644c0bf0596 0xa1c3d64c8b81c2 0x38c5e78236991b 0x1a5c347865f0d3a)) (q (w 0x2f3e19383210416 0xfe2647c137064d 0xfe626c84d507ae 0x203a648c4b715e1) (w 0xd1c137865b09f6 0x20a4004888d0a62 0x318a27dc2bf018e 0x522631c5df09de))) (q (q (w 0xf0c237414986d2 0x44c21c81d100be 0x30407a810f01f6 0x117c2aa8ac48227) (w 0x7ac0f4826e83a3 0x170c3b5897e83d3 0x15541e1cb0b0b7e 0x1c4c192476b88ba)) (q (w 0x121405384d8958b 0x324e2be8c129617 0x1f963f283630021 0x10062068401175d) (w 0x792047c225011d 0x74449742258446 0x258c5d74c958f56 0x139a4b2c94912ca)))) (q (q (q (w 0x12dc2004c9782ae 0x10060ab84e109ce 0x1c02270c15912c9 0xd644284c999442) (w 0x327629b80089937 0xa343d487a30efa 0x16ac1008224993f 0x28ba112c2a10b5a)) (q (w 0x12cc1248bd30b0a 0x10ec49787ab193e 0x19745d1898e993f 0x2bcc1e086e712b6) (w 0xae416685b5083a 0x240c4a686250872 0x1e6439788e70922 0x20ba579c6070f4a))) (q (q (w 0x116c270411f823e 0x1df429b879d15e6 0x168c11e85a089c3 0x327c27984e095e7) (w 0x138614687a90f46 0x138627080390f55 0x81c1ee82ff181d 0x16844c78a2f10a2)) (q (w 0x16b42d283ff0b0a 0x18a431385690ada 0x18ec3d28799055a 0x32863d187ab0c0e) (w 0x56438788e702c1 0x29fa651c12d02b6 0xccc179882f092a 0x1eac3d08ca11946))))) (q (q (q (q (w 0x138464f879d0066 0x1ea43d1877d0a6e 0x31f43ea4ca1851a 0x66c0bb82830d2e) (w 0x6fc0e081970332 0x17f45ed825d00ca 0x14dc3d287990e9e 0x1c3c14a87a30efa)) (q (w 0x8a412682451402 0x327c3ce874f1942 0xa343d484e10f42 0x1f5616a833289c3) (w 0x16b264fc28d0f51 0x1d243ce4af395e6 0x10fa650c45f090a 0x25b62598a2f12da))) (q (q (w 0x1d3c2fd83e50f5a 0x28c3d585310836 0x311c29b87a309de 0x329664f81ad0012) (w 0x21fa653c35908ed 0x4e433787ab008e 0x125425e8c690f3e 0x32943ce85f50e9e)) (q (w 0x1b1a023c7ad0612 0xf5c24d8ca99392 0xccc096866f13a6 0x1e642428629055a) (w 0x328c53f4cab8f4a 0x2ebc1db8cab0f3e 0x193430286190b2e 0xc240238b13168a)))) (q (q (q (w 0x1eb4652879d0626 0x9140238074968b 0x1eb42fa874f168a 0x2982023cca50f3a) (w 0xc0c58e4a61880e 0x262c44a4b1d8bfa 0x17e41b74895847a 0x2d162ba8b8086df)) (q (w 0x2e0615687e10f2d 0x2eba047c3f1011d 0x25ca1fdc3fb0856 0x262c61d4ca598d2) (w 0x24742518aac9957 0x8a4553879f090e 0x1e8429887a5064e 0x1cbc0a188e7055a))) (q (q (w 0x311c2fc81a1119a 0x1ea44978a9906d2 0x6863a78621192a 0x184c2c88b631949) (w 0x1eb2652c92f0a62 0x1ea454c8ca50342 0x23ca0d0c621192a 0x1f4c3e74ca582a2)) (q (w 0x6841b48c470a62 0x32543d48a99125e 0x1ea462386670c42 0x2eba0d0c621192a) (w 0x29845f387cf94ba 0x14c43a788951956 0xff43e74a5d8342 0x15cc2988a610b5a)))))) (q (q (q (q (q (w 0x129c4c947cf8342 0x14dc27787a29327 0x2446298877d1222 0x311e49788a90f3d) (w 0x2592656ca590f59 0x1e7c22d858102ba 0x244411d824b14ba 0x1d3c0d085e30ae6)) (q (w 0x188464a87a9125e 0x22d465645818f9e 0x1f9462d8bae995b 0x54c6564c5b8e9e) (w 0x2444125870f0b02 0x29743cb87cf0452 0x1ea40d085e30ae6 0xa4a0a9c621192a))) (q (q (w 0x188464a874f112a 0x178c49486368343 0x1c3c30b814d0ae6 0x1e5c0d0824b178a) (w 0x6863a78229112a 0x684625813f0f3d 0x1f3e1ec89928b03 0xeec26b89df0466)) (q (w 0x32b43d287991446 0x160452c87ad134a 0x16060d08c4b0f3e 0x160244ac027118d) (w 0x1e7c52c87ad094e 0x2eba2c0c1a11896 0x32ac5308be7070a 0x153c0d085810f2e)))) (q (q (q (w 0x6862f1874f0ae6 0x14621c2c4a70ebd 0x27243be458186b2 0x1e7a488c1390f32) (w 0x1cba494c92f1522 0x3fc0934a5d923a 0x2f040018085810a 0x1e5a001c51d033a)) (q (w 0x14042b48aa1064e 0x42c00181770462 0x232433a868914ba 0x16244ad86a70d8e) (w 0x214450f862b0776 0x132c09e84c708ca 0xd640a987a50f32 0xda43d184eb06c6))) (q (q (w 0x125438781a10f42 0x18d2001c63b125e 0x15e401981279702 0x139c3f28231825a) (w 0xc3cf8c470822 0xe49784470e9e 0x4f448e8c350e5d 0x1eb425e8c690f3e)) (q (w 0x24bc3a784950006 0x8cc19140038e1e 0xeec26b888f12b6 0x1eb425382fd0c56) (w 0x14742c282130d66 0x1e943cc8851143e 0x1e8c275835902a6 0x4f40d087a106d2))))) (q (q (q (q (w 0x1c3c49780031252 0x65c5ed82268647 0x794428851d0b0a 0x18d4082857b1402) (w 0x1de43f284251126 0x54c3a7810b13fe 0xda43d184eb06b2 0xdac04681a10f42)) (q (w 0x1e5c49783630006 0x129c48e410b8646 0x21442c286b30f5a 0xd640d087a102a6) (w 0x24a409e83690f46 0x1cbc387892f0006 0x155c56940038216 0x2444363410b8efa))) (q (q (w 0x1f942328349027b 0x15a42bc8557144e 0x1e6412685a90b56 0xc20a874f0f4a) (w 0x161435987ad0b0e 0x6843d0892910a2 0xda43d1815306b2 0x6bc45b4323925e)) (q (w 0x13ac28e85690a02 0x21442c286b30f5a 0xd640d087a11252 0x24bc1b487a302a6) (w 0x131e19187970efa 0x4fc1d981b301f1 0x24bc2fe8af101b2 0x1f9403c83d08ceb)))) (q (q (q (w 0xddc5b387010cea 0x22e426385a706fe 0x10541b5874f0efa 0x1eb4275851d0006) (w 0x24a442885850d66 0x54c1ac81a10f42 0x1e5c49783690f46 0x2c940e243238646)) (q (w 0x155c125806f0b4e 0x14742c281970646 0x13ac1ac815310a2 0x1e8449783690f46) (w 0xc8e00184150342 0x155c0e281730a05 0x26121bfc06f0496 0xd1c275837f032e))) (q (q (w 0x54c2ab806f0726 0x1e8c1ac81a10f42 0x111c001841506d2 0x1eb21bfc92f0646) (w 0x124c2c288b914aa 0x1d3c12682470f2e 0xda43d184eb06b2 0x188464a87a9125e)) (q (w 0x1df400181a10f42 0x18ac4ad44c786fe 0x1f941a4817708ca 0x15a42bc8a270a02) (w 0x1e6442885850b52 0x13ac1ac81530e9e 0x1e8449783690f46 0x125400184150342))))))) (q (q (q (q (q (q (w 0x131c1bf877d0646 0x16a42c284928ceb 0x19d43d68c690af2 0x1e8c2758359098e) (w 0x10540d087a106d2 0x1ea449783230006 0xdfc3be8621192a 0x1eb42bc812686ff)) (q (w 0x25fc3f28c83025a 0xdfc3cf8c4709ce 0xc8c224844d088e 0x24bc3a78003082a) (w 0x116c11889648007 0x2eba093c92f0f3e 0x116c623812710ee 0x24a2093c92f0f3e))) (q (q (w 0x1e7c09387ad097a 0x239c07a4127925e 0x170c22c823181b2 0x1d3c3978133162a) (w 0x88c2fa81270006 0x184c49786b3134e 0xdd460e43238f5a 0x21fc5d78bd90c6a)) (q (w 0xc8c1bfc74f119a 0x24bc4d386b30446 0x11c08543238f5a 0x24745e1872e8217) (w 0x1d3c2d68b630436 0x111e0938579080e 0x135c3678567061d 0x1df43d18c851356)))) (q (q (q (w 0x4fc22385570a8a 0x101c2bc810b0f2e 0xc8c24a8c69076e 0x24bc3d287990f5a) (w 0x42e09381a10f42 0x2942187c4a7024d 0x10da191c127094e 0x2f841c68347167e)) (q (w 0x2322223c03d00d2 0xb4e16981c713ee 0xb4c193822d0465 0x1a9436786a90de6) (w 0x1f3c26b8a230d3e 0x5444d284d7045b 0xc3c1db87a50f32 0x6843d081530646))) (q (q (w 0xb4e08581270c42 0x1e842418663170d 0xc8e0d08153024e 0x23441878a510459) (w 0x1e843d2879902a2 0x6840a9812708ca 0xb4c5d783230c42 0x4e4093422d8216)) (q (w 0x556126815485a7 0x244436383f50e1e 0x2a842bd828b17b6 0x24744d2872f13fe) (w 0x1e6416984d70776 0x8b43cb874f0f4a 0x42c253810b024e 0x165c359410b824e))))) (q (q (q (q (w 0x8b418787ac845b 0x2f82169c92f0216 0x2cfc21b80b9010a 0x155c036838d068e) (w 0x1b1c33c86e71222 0x26944d686cf0d3e 0x135426b83bb123a 0x3a409c87010c56)) (q (w 0x17f422c80d901ce 0x1e6411687ad05a6 0x1e840a9892f0f4a 0x49c00186210342) (w 0x21608583fd07a6 0xe320afc28b02bd 0xd6380806d006a 0x2ff40808bc50b55))) (q (q (w 0xd5c1c6805b13d2 0x111c0af8035001a 0x24437389110aae 0x1cbc367869f0d8e) (w 0x1e6448e89a5135a 0xc3d0874f0f4a 0xf4c1d683a30996 0xeec26b83ef07fa)) (q (w 0x4e40d0815309aa 0x42c49784c30f5a 0xd60938621092a 0x29d45134085810a) (w 0x1c04036838d068e 0x1a7c1d086e7088e 0x24627587a50f32 0x29435086d11461)))) (q (q (q (w 0x134421a814f053e 0x126444789a50b76 0x2442080c60d08f6 0x83408086c70122) (w 0x1e6401a822d0f5a 0xf4c00181530f4a 0x24bc213841907fa 0x1e8c2758621024e)) (q (w 0x172c08585d508f2 0xe0d087a1010a 0xf4c3d287990279 0x155c3d08419041a) (w 0x68409381530006 0x42c2ea84790f46 0x1aca001c0850b96 0xa01ac5970986))) (q (q (w 0x1e8427584190202 0x11e43d180350f5a 0x6842e5810b0baa 0xe093892f010a) (w 0x1902042c53b06dd 0x2fd4517409197c6 0x20bc42382970c4a 0x17d403a41018c0e)) (q (w 0x42e242874880eb 0x402093c24d0ff9 0x129c04a4101828a 0x54e19885a8827b) (w 0x4020afc83d0fc1 0x1f82080c4d502a2 0xc3d541a1858a 0x12dc25d8bae845b)))))) (q (q (q (q (q (w 0xb4e0f58324853f 0x137a187c4bd0da5 0x2d045aa432382ae 0x2f121b7c4eb1426) (w 0xeb62d586470c36 0x7de15081f70431 0x87210cc38108a9 0x1cda10ec5c10b7a)) (q (w 0xe063ce82a1817e 0xfbe06d80df1821 0x11ba223c0db16dd 0x124e21b8435077e) (w 0x12662fd836d09e9 0xa0a12dc27f04b5 0x17ec0d387670446 0xfb44c48018898f))) (q (q (w 0x179c27787cb07db 0x11e400c44df8852 0x159e28685090796 0x13bc2fd80af04e2) (w 0x10a421385d10bce 0x9ec26f852a815f 0x2be27785fb015e 0x18743e583ed0a55)) (q (w 0x13bc12c80af0bb6 0x159a138c5e70bf6 0x1874138825b04ea 0x17ec05785db054e) (w 0x2be2f3825909de 0x13bc0d38a6903c9 0x96e05780170bce 0x131c0f2827515fd)))) (q (q (q (w 0x5c2f382590156 0x9e2138c4ef015e 0x179c0c785090402 0x96c1388bf70403) (w 0x13bc2fd8017015e 0x13bc24c40af84b2 0x96c43c86f684b7 0x13bc5a48287015e)) (q (w 0x9d644f87c084e3 0x5b40d48b490681 0x13bc2fd852b0a52 0xa9e2c8827b815e) (w 0x143401b8499067d 0x964277818f0402 0x2fb201bc0af0bce 0x1bdc37886e90c0e))) (q (q (w 0x9ec2c280af04b6 0x13bc5a482a704e2 0x17ec1b884f48403 0xd542c9801084b7) (w 0x12141d74271867e 0x15cc374870d0dfe 0x15a41d283ab05ae 0x9c428685070322)) (q (w 0x69c01b81e51146 0x144c296852918ca 0x2bc2f382590bf6 0xda4277820104b6) (w 0x109446b40378402 0xde29d8036815f 0x179c0c782e904f1 0x9c605187848403))))) (q (q (q (q (w 0x1e7213dc13b0e31 0xf42153c7a90012 0x11fc23842d79302 0xef44354355883a) (w 0xc9c190862d0416 0x2fca1b8ca7d142a 0x56c3a043ed852e 0x11c605f87288853)) (q (w 0x189c5b983c510ad 0x18a42338607108e 0x263c41783e10c0e 0x173c30d859e878b) (w 0x104425e8a8e898f 0x9e4064850c89bf 0x106c29881470bce 0x5c40b5816f0012))) (q (q (w 0x1d940a3836e8193 0x2e406282790bce 0x2c2c1eb8b050166 0x544242866f13a6) (w 0x1bdc26f87611586 0xafc161874f0192 0x5bc00b82ad0566 0x1d5c0b58013001e)) (q (w 0x18ec62787690eda 0x3263a982f315a2 0x5ac2b9854f1755 0x2aac1da44f582e2) (w 0x1bdc0b8816f015e 0x5c00780130146 0x6044d7836e8acf 0x137c3b08ac302a2)))) (q (q (q (w 0x1d3c0788c79055e 0x1d9427585670bca 0x17d401a8b3709ea 0x28c3098b010dee) (w 0x313c3b480c90eee 0x3c00b82f30c76 0x1d4c3b687570026 0x179c3ac82788193)) (q (w 0x2cc06384310e9e 0xd1c0b8816b02de 0x159e55e879682e3 0xb0c18f81ed0c4d) (w 0x167e2f1884a863f 0x32022dec61912a1 0x153c53045cb884a 0x52622d81488c37))) (q (q (w 0xf92316c5df1421 0x7dc11243e58bee 0xfee20283fa844b 0xe5a1f6c55907d9) (w 0x171c4e643978ab6 0xe0e2ee8382880b 0x232a2e3c3b50e19 0x73c5f24675816e)) (q (w 0x14cc5a041cf8466 0xdc64eb83708467 0x20321b7c53306dd 0x289233cc8170a66) (w 0x31c3d546a18822 0x31c390865a8d4f 0x2b9a32dc0090a62 0x10c403b84ab0ad2))))))))) (q (q (q (q (q (q (q (q (w 0x2b32255c2bf068e 0x1aa6587835901c2 0xbcc06c89bb0b75 0x106c303898f159a) (w 0x157419e84ec8d67 0x2d2c30386b30f1e 0x25a420d843f095e 0x106c051843b087e)) (q (w 0xd6431d851309e6 0x13bc2958585190e 0x12be2fd80090a62 0xb5e2ba82d711a5) (w 0x20da276c245182d 0x28c392806501c2 0x1eac2088521049a 0x2f743e045218146))) (q (q (w 0x24298841b0a42 0x1e4c25784ef0bf6 0x148605180370d52 0x23da2aec0a304e9) (w 0x187630e82d5020a 0x157430e80670e89 0x11e4051857515b6 0x14842bb81e50bf6)) (q (w 0x2429884ef0d36 0x2252257c4af02da 0x1486219843513ae 0x106c2fd896d095d) (w 0x12be27780090a62 0x22322aec34f1689 0x29600080a5118e 0x12cc220c9eb0881)))) (q (q (q (w 0xca452488808d67 0x106c1cc847f0372 0x441a0866c8373 0xe664e18019002a) (w 0x11e41cc834f05ad 0x13bc20880370bf6 0xb5e2578c4f0d52 0x305a1ccc61918b1)) (q (w 0x1f0c30e81e51402 0x313c20885ff09f6 0x13bc34d80a31056 0xe643d680090a62) (w 0x187601b84af05ae 0x1eb430e8b750e8d 0xb5c1cc882b006e 0xc9216bc0a3095e))) (q (q (w 0x14dc3bf44af9266 0x8a412184af0f72 0x12be444857714f2 0x181c3c78a1d0d65) (w 0xb5c20d88190c3b 0x15a45c8446588ca 0x145628a8a2e8d53 0x119420d80090966)) (q (w 0x13ee27d8c8c88cb 0x20c424a8abb0f86 0x17fc4a5874701c2 0xb5c004887b0822) (w 0xa2c3e0446588ca 0x8c23746d18146 0x3ec06e80e3077e 0x50c6008435086e))))) (q (q (q (q (w 0x1b42237c41b0182 0x205c29b8793113e 0x2405184651056 0x324257446585ae) (w 0x186425c864b05e6 0x14c423285f70b7a 0x119616b84110012 0x62c257c8891321)) (q (w 0xeb42cb8adb069e 0x186a0c5c5f70eee 0x12fc56d88d30386 0x10820c5c4110316) (w 0xa1c35341c38952 0xeb45ff8c1a875b 0x20ac368846f0386 0x14c420d84cb0316))) (q (q (w 0x1f7c40f846509e6 0xb5c40b85370f26 0x1ee20c5c0a30012 0x70e3b486ad09da) (w 0x2ed21d6c5f7095d 0x7e40c7859711a6 0x70c32d87a3075a 0x14c43b48819171a)) (q (w 0x119416b84110012 0x234c57a41c38316 0x29e42cb824303ea 0x7d6208857703f2) (w 0xa2c1da80c91565 0x7d41d6874b18e2 0x13ea0fac5370a62 0x62c25882d78bfe)))) (q (q (q (w 0x240e185370f2a 0xc2406488888843 0x10845c681f48193 0x70e00481c308ca) (w 0x287425985150881 0x18ec30381b90f1e 0x13cc20d80090386 0xa2c45e418b8316)) (q (w 0x30da0e1c18b0012 0x223407b81f5868e 0x2b341ac80090a62 0x5340378ae48843) (w 0x22f4298843d071a 0x31141d0414d86b2 0x3e40228be10752 0x10cc23f848d026e))) (q (q (w 0x31405c814d068e 0x20c419c83dd0842 0xf24208841b159a 0x28c0c586790386) (w 0x13e4440414d8012 0x2423f83290372 0x536070814c8373 0x70e2908a41075d)) (q (w 0x1e4a194c1b90c39 0x238219cc80d0a72 0x16140b444219136 0xce20b4c24917a6) (w 0x28c00481690652 0x534289818b0836 0xacc35141698c76 0xca63038b91149e)))))) (q (q (q (q (q (w 0x7b40f88935176d 0x29419486230ade 0x1b0c36286e70b76 0x1edc40386d70d3e) (w 0x2874303878f0386 0x296004841b0372 0x6e450e88330d65 0x18ec0a685130836)) (q (w 0x70e0b480a304ea 0x70c40687cd0149 0x144c0c580a302d2 0x85c29540a5829a) (w 0x5a62f985cf11c6 0x28940b48b8d12e5 0x104400485310b22 0x70e0a680a5189e))) (q (q (w 0x1f0c05182d71055 0x62c0048b350516 0x70e05281c30317 0x7e2052c0a50315) (w 0x5340e180a50b22 0x29600485310822 0x214215834f0b8d 0x1fe2042c5130292)) (q (w 0x18a20a6c7f7119e 0x1fa20c5c60908ce 0x2943d941c38146 0xb2c42441ed8f7e) (w 0x14fc1a9850c842f 0xb5e2a68ac684eb 0x2062194c157164d 0x21fc25e82ad1646)))) (q (q (q (w 0xce605187eb1526 0xce619c87790f71 0xce45da84bb1525 0x2a4a19cc0a30fd6) (w 0x28c3f58339096e 0x10ae09d87e08673 0x1ee221ec0a30fd5 0x21fc15682e50856)) (q (w 0xce438e84bd1032 0x2ed219ccc5d087a 0x10f44a4833910ee 0xce422d843c8673) (w 0x10ae1ee89fc8673 0x11061ec83d7145d 0xf0a232c555158d 0xa3c3c943c388ba))) (q (q (w 0x11be1448c9488cf 0x1d12254c461164d 0xa2435387ab1502 0x119c2f88553101a) (w 0x12a2257c28d0f82 0x702254c4af02ae 0x12be1b488170a6a 0x12bc4aa8a210dd1)) (q (w 0x154c40684110502 0x17c430188670b86 0x12a4392823500ca 0x118414687c108ce) (w 0x2db43f944678aaa 0xa243e086a708ce 0x2944134467851a 0x2dc460344a988ce))))) (q (q (q (q (w 0x16c01184830cb2 0x3ec21a80dd01c6 0x207c446834701ea 0x118c298841b0fbe) (w 0x200441380090876 0x11ec51940dd8952 0x20c426a804907aa 0x207c21f83bb09ae)) (q (w 0x12a4400841b0fbe 0x110c07c40e3818a 0x3bc20d85631712 0x2e4071849d092e) (w 0x1f7c40f80dd018a 0x4e425488010836 0x22b206ec4a91002 0x372071c66d06b2))) (q (q (w 0x372077c7c1051a 0x1a9c53640dd88de 0x37413184a91002 0x129436140dd81de) (w 0x10fe25286c681df 0x2b0a221c533144d 0x31f434b89a905f2 0x1e643d28a7d1636)) (q (w 0x285420d843502a2 0x118e3ce892f01ba 0x11be64f8a150f2d 0x80e10183cf0b05) (w 0x1df422d8ca312c9 0x14c42ff82a70aae 0x23245c842a7993e 0xc2421743cf8ada)))) (q (q (q (w 0x118e2428462885f 0x1c4a24bc9c91589 0x118c3cf44a99392 0x327c3cb845f08c2) (w 0x91c16f44af8bfe 0x137424a8830848f 0x3254257841101c2 0xb5a16fc28f0efa)) (q (w 0x100441e42d78bbe 0x325455a83210e1e 0x4dc16f879d08ba 0xbf42ff8c9f0f2e) (w 0x1eb42ff8c9f0f2e 0x1e74147877d0ed6 0x129443542df85be 0x1e7c2428c948803))) (q (q (w 0x32943d644af85be 0x13b64e486928963 0x22bc3cf44f985f6 0x1e5c257849505be) (w 0x1e8227dc5ff193e 0x31405c88bf130a 0x28f43cc87a501ea 0x325464f879702a2)) (q (w 0xb7c3cf87a10a6a 0x316c57880d90bfe 0x2d9c380835306a2 0x12bc2f78c9508de) (w 0x17fc14784fb0efa 0x1e8c1bc836b06b2 0xd4462d40b986d2 0x114421289a10062))))))) (q (q (q (q (q (q (w 0x17bc3a780b9089e 0xfcc5ce403189f6 0x1e5c64a80310726 0xb7c3cf85ff193e) (w 0x1e5c0a880f88063 0x17fc16f879f193e 0x170c55784b08173 0x16c05c80d908a6)) (q (w 0x13ec25785ef0062 0x327c3cb82df0f3e 0x1df2018c5550bfe 0x327c3cb828f08c6) (w 0x1e7c64a80310bfe 0x153451c403185be 0x12145ca40b98bbe 0x1e7c650803086d7))) (q (q (w 0x242018cc9505be 0x1b0c37c849f0c0e 0x144c3cc87a500aa 0x1eac244847d0c0e) (w 0x24624f84d50146 0x181c1d783ed0c51 0x1eb409c809085bf 0xde628882828123)) (q (w 0x1e5c397883d159d 0x1ea4052879e87db 0x4f2048c0910062 0x28b464c4453890a) (w 0x1e7c22d83fb12aa 0x255464c445388a6 0x4021fdc45b07f6 0x6a41fd879f090a)))) (q (q (q (w 0x12545178585110a 0xda43d2854508a6 0x1eb4048822d0f3a 0x45c41e8bce8123) (w 0x1e940e281fd03f6 0x79c2a581ad0f32 0x7c335856700b6 0x1e5c09b80030f56)) (q (w 0x17432c41018f3a 0x904192870f0e26 0x159c00f81010452 0x39c05580ad026e) (w 0x68c3cc87a501b2 0x2840f3828b0f2e 0x24c01f8b5a8203 0x2cc08b80fd024a))) (q (q (w 0x7c07a81fd03f6 0x16c11481c507da 0x1e7407080f9064a 0x1eac2a581ad0f32) (w 0x1e5c09b82f30006 0xfc1b48644807f 0x28412f81010d06 0x152c14581a30122)) (q (w 0x2441b68516807f 0x1b45e840938346 0xfc04987010312 0xfe0d1874f03b6) (w 0x11341ac84450f39 0x131c3288887092a 0x152c421868301b2 0x1d3c01f88890346))))) (q (q (q (q (w 0xfe04885910122 0xfe01f8031122d 0x1e5c049c54507c9 0xfe048874f007e) (w 0x19ac585840116f1 0x2b3a048c13f1356 0xbcc31a872f055a 0xd44cb857b06fe)) (q (w 0x2d72050c1d70f56 0x2a64275897d0466 0x16fc2e78bbf0f42 0x1934325877d0b0a) (w 0x1e9417984a905f2 0x1d3c1d681e70f32 0x1ea401f87a3026e 0x188c22140fd8062))) (q (q (w 0x4061b78a4d0696 0x1a4a08bc577178d 0x6a64e481258456 0x4043d081170efa) (w 0x3f419283210452 0x1e9409b866b135e 0x1ea401f87a30f32 0x1d3c1d681e70062)) (q (w 0x17f43a783ad0142 0x154420885a68143 0x27241d7877d0ad2 0x4043498c0f0f42) (w 0x19ac4ed85850b0e 0xc3d58607131e 0x8a459189af03d6 0x1eb417e8137116a)))) (q (q (q (w 0x1e8c3cc87a50142 0x28601887a9007e 0x190c0f5860d12b5 0x22d459186410c56) (w 0xedc17e8799026e 0x125425e829f0f5a 0x28601f87a30142 0x2e7425280830d9d)) (q (w 0x2c2c4d58b790122 0xc3d5848514fa 0x1e7c09f87990f4a 0x208431240038142) (w 0xc942b78209041e 0x29f443582f91486 0x24636186ed0cd6 0x29406e810b0f3d))) (q (q (w 0x1ea4001879d125e 0xdc426c40038062 0x28624582c50063 0x189207ec01f06b5) (w 0x40624484d1077a 0x18e4070842301f9 0x199a07ec4a10272 0x2c2c36341178006)) (q (w 0x1e643d289110272 0x45e252849b022e 0x8b408b84850129 0xfc14584e0812b) (w 0xc3cb80950f3e 0x1e7c0018797054e 0x11c438403f812a 0xe01f80030f2e)))))) (q (q (q (q (q (w 0x12b409084b51951 0x8c01481c0807f 0x135c0f58a08808f 0x277c447862b0776) (w 0x4fc19287e11326 0x59c3f5409585fa 0x4861df88fa822f 0x76e25c84bf0055)) (q (w 0x26c20fdc7550fb5 0x3743f941fd8986 0x9061448002845b 0x286a14fc5df157d) (w 0x1dc2153c485149a 0x5ec644435b818e 0xdc615b89d886db 0xe221bfc3c1148d))) (q (q (w 0xf5c26c436786ce 0xfb64f38aac877b 0x79418488e30555 0xb2c24588a68557) (w 0x3f41d443fb842e 0x135c1dd83d5008a 0x3e42508a7b0c72 0x2c1200fc139003e)) (q (w 0x12143378b0b094a 0x2d9207ec139018e 0x1542d985b116d6 0xeec4d789c90d8e) (w 0x3d406f89ab094e 0xa1400140558272 0x164027838a8753 0xf5625e83ac80b3)))) (q (q (q (w 0x10062a283691441 0x139a222ca6b0b41 0xcae208845b0656 0x3e2229c2cb1721) (w 0x3642268bf100b6 0x442be81e5163a 0x29ac27384b7025a 0x2c0d5800f1522)) (q (w 0x104422d84010516 0x118c22285a888c7 0x1116208845b0802 0x114c39687350e75) (w 0x206464d880e88c7 0x16140168a2f129e 0x2a4424a85a907a2 0x100430d88bd06a2))) (q (q (w 0x1cd2016c41108b6 0x1d1c3ca880f017e 0x1cec13389f286a3 0x114c5c884630e7a) (w 0x22f4016856906a2 0x104422d84010c36 0x1c940328470805b 0x4401687930e8a)) (q (w 0xc1458a91096e 0x2ccc178833302b6 0xcc222841108b6 0x139a016c32b050a) (w 0x116c535802d0662 0x8c44bf402d8822 0x256453f85d1025a 0xa14599802d097a))))) (q (q (q (q (w 0x324a016c41108b6 0x2dd439b4231848a 0x1cd43f44267814a 0xbc605280c70f0a) (w 0x1cdc38b80c102c1 0x5640ad80a50f0a 0x31c477432b825a 0x49c4ba82028663)) (q (w 0x1ac04f809d011e 0x2c208815b049a 0x27605287f4811f 0xa1403286550005) (w 0x1c5c04fc1350f0a 0xa2c019808f014a 0xd1c573402d805a 0x2943ae408f8ad2))) (q (q (w 0x111605287368407 0x11141428b750005 0x11be019822d08c7 0x160a238c54f14f1) (w 0xccc093897505c2 0x190451782f30b0a 0x1c5c12684e3092a 0x2743038411013e)) (q (w 0x5641458033045a 0xaa04ec0a508de 0xc242de8a9b014a 0xd041c4409d813a) (w 0x27e07480e71342 0x5400c833f0711 0x2ce404f8c910fca 0x1c2093c5fd08b6)))) (q (q (q (w 0x254c1c883b50852 0x3d2170c01308b6 0x2aec09680d90e56 0xed425b84e71922) (w 0xa2c09382e106c6 0xb862fe845b0822 0x364214cc910769 0x1c0c4a784db06c6)) (q (w 0x4c3a587a700e2 0xd5c22d85fd002e 0x253c641807088df 0x1f92245c45b0682) (w 0x116c07389551922 0x115c00a44af8bfa 0x17f422d80e90b96 0xcfc2ab848a8963))) (q (q (w 0x12c42088127095e 0x153c2ab846e8917 0x104404e848b05c2 0x584381409d805a) (w 0x4b40ac815b0e56 0x116c2738013002e 0x586145874b0822 0x16841e5815309cd)) (q (w 0x104457b81a500b2 0x176407488650746 0x2b2202cc45b0502 0x2f6c1838a010afa) (w 0x219402c81538606 0x1661d1841101d2 0x176a0a9c3a302a5 0x186c30f84f10bd2)))))))) (q (q (q (q (q (q (w 0xcc0d58a7703c2 0x54c1428af7074e 0x1044213845b12fe 0x1641d2825f01ce) (w 0xa2c2fe81610a26 0x2b2c0b1871c834b 0x65c0d58a77043e 0x25fc10c815315ee)) (q (w 0x5ec1d2825f084e 0x151440280590f16 0x116c20885310a9e 0xa2c14280030bfa) (w 0x5644e7415382c2 0x15a44aa845309ce 0x205c40c8af3074a 0xe8c208803300b2))) (q (q (w 0x8c41ea800308b6 0x1660b0828502a6 0x176419f804f15ed 0x217c0a489c112aa) (w 0x8c45ed805906d2 0x58422d841102a6 0x3a407383a4809f 0x13e0b081a5009e)) (q (w 0x2d0a02cc0a50fd5 0x136c38b40e78656 0x2b2a074c0a50f0a 0xa2c0744153849a) (w 0x1044029804d02a6 0x454231404d81b2 0xa2c019822d01d2 0x1341d280ad0156)))) (q (q (q (w 0xbc2026c20301b2 0xb542cc85a90ad2 0xc13381590666 0x8b42088309050a) (w 0x2ae30d82030066 0xe9c1d184c901cd 0x186c45e80aa815b 0x1fa40cb8b5e8157)) (q (w 0x38446986830f0a 0x2804074819304ba 0x2ac114824d048a 0xa14001830900b2) (w 0x134101828b015a 0x80c14580ad01ae 0xa34016809d009e 0x1361488002805b))) (q (q (w 0x2e44027c1f104dd 0x2b7c384409d8592 0x2b65328bda8157 0xeec6428a3316d5) (w 0x2c1c0c0888f122a 0x31b437e84eb0272 0x28c620817b094e 0xa2c3a587650ef6)) (q (w 0x1d5c3b684f50ec2 0xbcc00b800f0026 0x39c4c580ac81cf 0x2b61d4802d060e) (w 0x5fc1df895b137d 0x223c57589f30886 0x1e245a9805481cf 0x98c07380558f9a))))) (q (q (q (q (w 0x31fa073c6350ad2 0x5fc0148693088e 0x13ac4f984431746 0xa54073805515d6) (w 0x18d42b4857b03ca 0xea402ac13d04c6 0x9f461d828b117a 0x2f2c3a640e78876)) (q (w 0x3a613187870fee 0x1e2c40280c70e99 0x30ec45e80e901ce 0x39e01683a90516) (w 0x20640bd888b13e5 0xea40738795101e 0x1fd2073cc3b0516 0x27ac02a40e98146))) (q (q (w 0x10f445e80e9167a 0x45605187e680ab 0xea401680e700aa 0x30b202acc3b0516) (w 0x1e1438b80e7818e 0x58608a80a302a7 0x31c616874d0e35 0xcbc5a387e882c7)) (q (w 0x9fc44141a58f0a 0x11e40d283690a5a 0x18d43e985c30ad2 0x151461d828b17ae) (w 0x10d20d2c0a30bf6 0x69447b420390c2 0x16fc5eb41a5983e 0xb41468055034a)))) (q (q (q (w 0x105404640558752 0x89c2d5828300a6 0x16540d388550bae 0x14e2a285fb0d36) (w 0x1e143f483811431 0x13ac61f408d84c6 0x4f43c387f70ff2 0x15a401688bd06a2)) (q (w 0x8f461d80530c6a 0xea4056828b00aa 0x866243872c834b 0x1d344f980bf0e79) (w 0x121c39d421f82f6 0xea40d28219043e 0x15411e8053117a 0x15a461d80ad0516))) (q (q (w 0xa2c0168c550c6a 0x15411e80530752 0x18d42b48c3b015a 0x18ac34c89ac834b) (w 0x1e5409e84a7143e 0x2bac4f9817b02fe 0x86645e827d09d6 0x22f410c81630f15)) (q (w 0x31343c342198876 0x58c3c442198432 0x5540b082190fee 0x22f431a8569034a) (w 0x8f45f5812d00a6 0x30ec02a81e1040e 0x2b41d4802d0516 0x3ec020879a80a7)))))) (q (q (q (q (q (w 0x1cec0a280bf1512 0x1f3440387f70f12 0x8cc0c08a8480ab 0x1cb42758145017e) (w 0x24dc3c687810f16 0x58449b878682c3 0xb9415688bd00aa 0x23202ac98b040e)) (q (w 0x1694442856906d2 0x15142ca81a70146 0x262c11e82e500aa 0x14e1d48053005a) (w 0xa2c029854f0071 0x4f421880f48073 0x1da406c8139119e 0x28c3ae8c6d15ee))) (q (q (w 0xa2c3a587650ef6 0x5bc0b684f50ec2 0xea401680ad0072 0x14e1578b508073) (w 0xbda02ac1510ca9 0x197c046c2fb1766 0x58622f822c815b 0x181c52741639562)) (q (w 0x69657d80028303 0xe0a0b1c163006e 0x58e01b8163051e 0x11520d3c1cd0f65) (w 0xda421281cd84fe 0x69c2f6845f12f6 0xe0c2ae87c107b6 0xa342c987c3051e)))) (q (q (q (w 0x161401b85df0a46 0x58c29e84ef138a 0x69e15f893482c7 0x293a0f0c45d1291) (w 0x119c40042198b66 0x89e01b8382843f 0xc3da81811005 0xafc10c82688303)) (q (w 0x25c43d942318006 0x60422e82310f86 0x29c4631856902e6 0x13bc291828d006e) (w 0x1cc20c0c227043e 0x2652033c7b300ce 0x11843da82bf1796 0xdc0018181068e))) (q (q (w 0x2ae4113821f051a 0x58e14781630bbe 0x1a620c0c40d09cd 0x86413542278586) (w 0x8c605187368433 0xa133c5d50931 0x2d3c10f4269804a 0x1fdc0bd80c703a2)) (q (w 0x69c06e428182c6 0xa043f381a78146 0x25140b187f702f6 0xa0414787868503) (w 0x100407542818482 0x2c006841108c2 0x17042918c268017 0xa345a787c2801b))))) (q (q (q (q (w 0x119c407817b018e 0x17042ee800d0a46 0x1524144800302c6 0x55c0af806681d7) (w 0xd5c096839300e2 0x1b4c26483a709ce 0xa34144863b0822 0x164c1b48057051e)) (q (w 0x18043e5852b08ce 0x17b40b185c10bba 0x9fc2a180eb0016 0xa005c2810a92) (w 0x25045ab4057818e 0xc15f805704de 0x139c096891a80af 0x1044001805711da))) (q (q (w 0x11845c1846702c6 0x203c49c87c280af 0x119c1ae8057001a 0x58c5c184610a92) (w 0xa3414082890006 0x170c42f400d851e 0x2c0068ac708ba 0x1eca005c5430502)) (q (w 0x3657d80c70e12 0xa24001822d051a 0x73202bc00b0bba 0x19e00585ed06f6) (w 0x180403383690a59 0x150c2e085c30bda 0x16541bc405780ae 0x8c44668225180a)))) (q (w 0x3641f684870c66 0x1054584840508e6 0x54402a80650e2e 0x9f43f488ed018e) (w 0x8b405182710eba 0x2c0b185ed08be 0xa3c2a182890006 0x2ac0571572)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1474612),(2,1842008535035191302),(4,8121024599),(5,16711999584),(6,963875881762955317),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,4612163453320041775122),(18,1026920227353051177),(21,981902380337037398),(22,15101075577),(24,2535541388632694783153534759567392),(25,16980385985),(26,140204712845519),(27,15504023733),(28,139654956851321),(29,59243416400319521383055493),(31,38387305910391853193617449),(35,468412297619251205),(38,12953395252),(39,490925348289355796),(40,1044953874766004359),(41,4362559541),(42,16711999612),(43,16712114407),(44,1035951623715627110),(57,140203236507863),(58,9408839394919600980130),(59,563009333223759925),(64,563017030409134125),(65,4362461201),(66,127008962781399),(67,794711),(70,122106193731489567057715232),(71,1044961014946766885),(72,170158797841039024103484407978871717634080),(73,140203236270242),(74,4685950429615350104129),(75,572025876515348512),(78,572025875709927444),(79,70125667499476614626074756),(80,309514329593235973809167925277),(81,2072663),(82,15100485719),(83,8389271629),(85,69827377766487),(86,21103644531931258745191346492688875524),(87,76473634987712128990503090),(90,262463238002875734110222065670),(92,140204444524760),(94,981897982156251301),(100,140200551743609),(103,139104865665144),(105,12080873621),(107,1148544912331382946),(110,16912449623),(113,9408879935006385561682),(114,139100369043618),(115,53329871052817),(116,139654957023358),(119,122407650382626227061620802),(120,454899300049461268),(126,68726591070261),(128,563017030140936269),(129,1126021967331434643),(132,108312969494662),(133,8389402711),(134,418863904819781661),(135,22542136090629),(136,436900846203305999),(137,3689763178895728967709),(138,139103255052384),(139,9408979005958091751510),(143,572025876313808919),(144,68727664648261),(145,6375858196),(146,119687567144357779625836585),(147,70125999540869944216666244),(149,130857387729111),(158,8523620444),(160,1044958823105216708),(163,1035953269560516713),(164,127008694264004),(166,69521647351997886754103337),(169,7895963147456433799221),(170,869299194304897169),(176,138555176984700),(178,9335097462319832539309),(179,140204712976574),(180,631425288912419899384035377314),(184,1031413933254680597),(190,468429893160738821),(192,1013428677172789393),(193,14905203422929881440260),(194,10773348923201055662084),(195,10773348927599370608644),(197,68725852823612),(201,810742502202318980),(202,68916815426303685291212965),(206,1324083581899038726),(207,1008898681883779112),(208,572025876515127325),(210,98964435902529),(211,47833118318628),(212,262463238002862224961614192672),(213,1035923583082487942),(220,68727597654103),(225,139103523487844),(228,1044943978355630216),(231,2150158271677774314969489882955825),(232,16980582615),(233,549493036112388155),(234,307041168638452088749129302044),(237,9408852910117939150934),(238,1099008066820260036),(240,136904298946775),(242,102266259734690),(244,29140346839060),(246,1117016417008877632),(250,1044949476047364105),(251,105016045478050),(252,130857454665901),(253,16644776003),(254,9408956492909435781240),(256,9335083925129450070164),(257,572017632124567572),(262,468430992874029133),(267,68723033915421),(268,4612172442925298786324),(270,140204176105638),(271,138555176222816),(275,123617277219031559224901678),(278,16913186940),(280,139102583488540),(281,4464575992131244785671),(284,140203236540631),(288,2039860),(291,102266460979345),(299,76473561164686140237529182),(301,1044962122311327879),(307,127558852698247),(308,1026874047126208553),(312,139102583586856),(314,9003051565393433100421),(315,544992186538844167),(317,1008885487811174433),(318,876630),(335,136905708314840),(336,963856087936049173),(337,140204713124055),(339,37782843027617682047533062),(340,53332488675393),(341,631407757643117854173751951514),(348,68725651234845),(359,722988418703555085364703068164),(361,292768064733552672),(362,869298643609600157),(363,136904567431383),(364,851279847053607069),(367,314474552304838721562902642716),(369,10804690952),(375,864795044384989340),(381,571992889958408224),(386,9408979015856448610466),(391,140202833805527),(399,563017027993190445),(401,8302034751047790207121),(404,123709554925713),(408,6174449700),(410,80273342496835),(412,1139537164662710374),(413,3911083585281550499844),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(422,1459221259950268420),(426,68725785714714),(427,125358017388676),(429,68725986787381),(431,1468220762757849094),(432,1139530566855147724),(434,15503843494),(435,8560262142083846406279),(437,68725987008580),(438,563005482315620381),(439,164714279950016639465063052577125869699076),(440,68725651234869),(441,1035945575865442438),(442,1103503969194827933),(447,490947339595644932),(450,8523620432),(451,69826370871355),(458,12839492374438441771036),(459,4095636594410358423596),(460,140203236532443),(461,572025876515299360),(462,292758717542432797),(463,1144032512986611838),(464,15053020595190753755202),(466,923326993851793540),(468,1581108),(469,932334193106534532),(470,140202632118434),(471,69827377856604),(472,986377388634980484),(473,8523358256),(474,119860593524899),(477,53332622811168),(478,436901396831920160),(481,1148554809748234455),(482,314474552821518694062750154812),(483,9003056068993060839629),(484,8486529200182671515712),(487,4686036001857030864941),(490,1148541614467416226),(493,981897982156210240),(497,92369446043669),(498,1148545463832027298),(499,140201759989950),(500,69827377520690),(501,77078245480481431196590214),(502,3911164660521277587476),(503,32038969482774016138862596),(507,563003284902903825),(508,12396648917279309037584),(509,68725986730013),(512,1040450275608494213),(516,1139536613564719249),(519,7563957791726800871560),(521,117660697165910),(528,9298230997419579539653),(529,6308945939),(532,609134509375722245167246499990),(533,69827377619015),(534,50581561843732),(535,140203236507841),(542,139103657705574),(543,119687567288493311418531906),(544,69827377635407),(545,544994935452770372),(546,1013427574372507676),(547,218257487486980),(549,8265145763751085457574),(552,999917878962077846),(555,123709488226454),(562,136905574064343),(563,138555177050236),(565,441403896880578610),(566,32040297616812779986280454),(568,129757741850800),(569,3557031958),(571,1148538315932745878),(585,3689718120907678990340),(587,32038969482765769801801760),(596,32038969482774016139010080),(597,70126146709422142042578965),(615,262472608211071987802104184836),(621,2751643665),(623,17114603735),(630,32038969451239472898580512),(632,15436906723),(634,16980418723),(635,454917993693224980),(636,314468808947969361091737493536),(642,140204712566957),(645,1062977070777794724),(658,9408947493955041632418),(659,2150158270771006118239077849554952),(663,127558852305022),(672,9003051565391419875492),(681,136905708314849),(687,103910023274516),(688,1013431976445845649),(690,1107976772160757789),(696,1639378441399271468),(703,4685968447862754230310),(704,896276805966422114),(705,1135037413527748780),(710,1648378493358686254),(711,1648386740299874350),(719,1139538264443338957),(720,1144045712428351662),(734,140202833830081),(739,8302016736099391078502),(740,124809201172684),(742,140203706269907),(745,138001461330070),(773,4612176961917619044372),(776,292763115857453076),(781,15369609392),(789,8523595835),(790,139104932896936),(794,16980476092),(806,140203706269886),(807,125355601207437),(809,1751936540138848260),(811,1769950938648330244),(812,1787965337157812228),(814,1751958533056086060),(815,1823994134176776196),(816,1842008532686258180),(817,57181383303245),(818,37782953708079374922121269),(820,69825297096763),(821,68723839295520),(822,140203236565190),(823,68725987065888),(824,139103590449315),(826,3557064723),(827,3318043),(830,3252517),(831,139104999989436),(834,69826370846779),(836,3252519),(838,3350823),(839,1769972931565568044),(840,1787960941393371154),(841,1783483730447679532),(842,1148557009173708864),(843,1819512527466643500),(844,1842030525603495980),(848,1148545463832289456),(850,14499618272979467206722),(851,138550545711125),(852,130300651741244),(853,1148557009711014095),(855,3350845),(856,80273342496875),(858,3252549),(859,3318085),(862,9371909807048072069152),(863,3318087),(865,14942340130748496445506),(867,14610298737421724516418),(868,5839003701),(869,4575283464424686755886),(870,68725651152941),(871,32039854998555396720312336),(874,3318097),(875,14610384314611744227394),(877,307041169819187842248950194204),(878,3318109),(879,9408641212894684561472),(880,756685010740740136),(881,1026900988382969956),(882,864771401797632064),(884,1134987379439861884),(885,1643850149081956356),(888,1143994578694602878),(891,963850593599782998),(894,1035908187637710950),(895,1008886589873487968),(897,657604719426961424),(898,69825498579009),(899,85771571437601),(901,7564034360067291775109),(905,1783483730917580844),(906,1148557004811509910),(911,105561505751093),(916,15944260919304),(921,30226170995112636873490436),(922,3984965149811403989012),(927,262472607768350135533854523408),(934,9334520931187173957652),(936,140203303493808),(941,12953346168),(943,6510329936),(945,140203236565207),(949,140204444491991),(951,3837377668281373466665),(954,1139538264174731440),(961,2150098844208105591415719610859524),(984,1117012568181407864),(990,572024229798355023),(995,1031448024222597253),(1001,16980402364),(1002,58337681351883070110957725),(1003,1126035163149123747),(1004,1071984270032773325),(1006,1116972980930379896),(1008,69823350931488),(1010,981902929958592674),(1015,69827377504309),(1028,16980123821),(1033,4362584112),(1038,140203236368560),(1040,554003234286264358),(1042,8389353540),(1046,463924093772251215),(1047,69827377741886),(1048,6308945942),(1049,8389435469),(1050,69825297276990),(1051,3556950024),(1052,4026966066),(1053,9076874549041592393878),(1055,53330676514864),(1056,140204713124076),(1058,9408839395470833500310),(1059,69827377725500),(1062,134702322122872),(1063,9335115469570778382486),(1064,495453140528439366),(1065,140204713083068),(1066,15503843504),(1068,1148557008100040866),(1069,76471494859125663271723153),(1070,1139544861513105604),(1071,1040450275608510614),(1073,1148557009576886460),(1076,16980418748),(1077,262470492037476332793191841836),(1078,454896551270359069),(1079,968383332164452484),(1081,1108009217821393103),(1082,123709488226324),(1083,123709555400911),(1085,9371981909726180876393),(1086,12064648055249806393410),(1087,16980222140),(1090,1071984270166769830),(1092,140200551743650),(1096,1139541563179573456),(1097,1139532766213980314),(1098,32040223973969267557703701),(1099,4563820564),(1100,1144045712428294318),(1102,103914654392385),(1103,8523538497),(1104,454896551270359060),(1106,1044953874564677768),(1108,15101288663),(1109,2150185501824687082370019671310342),(1112,68725651284021),(1113,274854729019115366590001463342),(1114,69823350833184),(1115,69825498456112),(1117,1148557009711120606),(1118,1035953269896061033),(1120,1139514621721690274),(1121,69827377741889),(1122,130300517498940),(1123,32040223973969267557703684),(1124,468429893160902701),(1126,1139514621251829917),(1127,463926291520200745),(1129,15369609380),(1130,3837377660034230853670),(1132,307042076550446034771046318124),(1133,572025878327337013),(1134,563000534983155732),(1135,68723839205405),(1136,9298230997419579539660),(1138,10133700616),(1139,12080873493),(1140,9187541525778134745284),(1141,8255143956),(1142,136903559659584),(1143,50581091942420),(1144,869298093920936096),(1145,69825498677280),(1146,53329065590801),(1148,10133700628),(1150,9999974468),(1151,1148557005885292701),(1152,68726725246996),(1153,68725651243028),(1154,68725986852924),(1155,68914527372429977790414868),(1156,1139538264443338916),(1157,37386952409108),(1158,3557179428),(1159,1148557009710727343),(1161,105563586043937),(1162,69825297104947),(1164,20605184127606240271214904322329788444),(1165,5838905376),(1166,53332622442525),(1167,68725987065885),(1168,6510272532),(1169,32947139744644019507281964),(1170,1013406683718885509),(1171,1148557009711120574),(1173,1071986469257216049),(1174,1040437078246555688),(1176,7084252354570109820981),(1177,123709957996577),(1181,69827176415297),(1182,1139536603363303444),(1183,486445391383175204),(1184,69827377684545),(1185,140204712779969),(1187,130857454641328),(1188,123709756735703),(1190,68724979900436),(1194,118761685827731),(1195,1117010915222388856),(1197,314470321470415540720478142508),(1198,1044958823105200264),(1199,544992186539229222),(1200,752161617890566242),(1201,123709555318944),(1203,1013430327178879136),(1205,896273507364388902),(1207,1139548161054646460),(1208,1040471),(1209,140204511650014),(1211,122105418783588687511167017),(1212,9408852906269715513494),(1214,495453140528439334),(1215,9408852906269715611798),(1217,8301827554674377588872),(1219,68726456885325),(1221,1139516821281816738),(1222,16980295843),(1223,69827377872958),(1224,9408947485158747242658),(1225,69826371133505),(1226,37387422310420),(1227,1148557008301646014),(1228,9408884439714182652111),(1229,29139809861637),(1230,53332488708128),(1231,544996034964398118),(1233,6510305348),(1234,69825498669088),(1235,1148557008100319422),(1236,14905446628855839596585),(1237,6510305312),(1238,15053020599040051101762),(1239,262163),(1241,292763115253374996),(1242,131400163344478),(1243,1139544861982810300),(1244,8560329700476840444040),(1245,1107989973079081011),(1246,307041168527758110209454997532),(1248,1040450275608494216),(1249,1144034165945630846),(1251,140204712902849),(1252,218257487634464),(1253,549493036850651186),(1256,53329870954518),(1258,262462633392378466706752110620),(1261,69827176046639),(1262,753731),(1263,69825296998447),(1264,1148541614467727558),(1265,8275485593014008022764054987161632),(1266,468430992672219143),(1268,9999482888),(1270,37480722203628425615786028),(1271,1098981675319459988),(1272,1144052852139499615),(1273,544994935452770340),(1274,4464575992129231691817),(1276,38387453524891683795820582),(1277,1108013067185807526),(1279,1139514613868953628),(1280,106115355779234),(1281,468430992873914404),(1282,8744801651410700206278),(1283,1139542110049312935),(1285,1135025313731870844),(1286,69826371108911),(1287,15089914069593136472110),(1290,68725651284027),(1291,2751725573),(1292,4464598510126361813012),(1293,32040260876464610472935428),(1295,3837386691975785865248),(1297,69825297129531),(1298,1148545463832150192),(1299,486445941273698372),(1300,8560316189677488537798),(1301,972890232742617221),(1302,122060287959175),(1303,69827377872990),(1306,9408974512256620175567),(1307,1148555360443285679),(1309,125356473090088),(1310,562985690569449504),(1311,8389279773),(1313,3837386693622905561120),(1314,98531513050719486512644174),(1317,468430992672694351),(1320,53332622712861),(1321,1035950524204638342),(1323,122604070322238),(1324,17114833125),(1325,16980590821),(1327,1148544911525945506),(1329,9408979013656820613184),(1330,16980082861),(1331,53332488675408),(1333,15101255887),(1335,2515276312909971341079932716826660),(1337,1946337300),(1340,129757943177392),(1344,3726535066004918345748),(1345,548917),(1346,2150185501824502583400235148558340),(1347,8389402691),(1348,29139205857302),(1349,6510116893),(1350,140202632265903),(1352,15101313239),(1353,123709957578897),(1354,35736879530001),(1355,2150190453584401461496005454520324),(1357,140202833731774),(1358,140204712960188),(1359,238715522013962260),(1361,123709488226464),(1362,8560329705424709935237),(1363,9335097460120071225520),(1364,9408979014204631015586),(1365,139105000128717),(1366,3911164657771558993940),(1367,140204444647640),(1370,35738288988177),(1371,1076417492459208774),(1372,136905574113496),(1376,9076798002144061571207),(1377,53330676531248),(1386,1148541614534877392),(1387,1035953266741813289),(1388,1071986467646464175),(1389,1135026966690889852),(1390,1071984270166909094),(1392,140204511649982),(1393,69825498677277),(1396,454892702778163205),(1398,53330676531260),(1399,1107983376009314367),(1401,76775497453693314849685697),(1402,981897982156013608),(1403,968378385436033174),(1404,2398355985747239239697),(1405,68725986828341),(1406,110016861721360227189096492),(1408,16979877909),(1409,72241878047170970334658756),(1410,3911124117678197047316),(1411,468430988847120391),(1413,68725986926624),(1414,88859885128367218314510342),(1416,69825498456124),(1417,140204511576257),(1419,3557007382),(1420,270245116848013317),(1423,139102919237789),(1424,2150158270771006118239079124811820),(1425,8523358268),(1428,1148547661311639727),(1429,1148557008368713909),(1430,9408911461860494532770),(1431,1324083581899038729),(1432,1013431976446263329),(1434,9371972902526926135401),(1436,1044958823038181538),(1437,2662693),(1439,110016824845891427021455428),(1446,32989308690452),(1448,4027015221),(1451,8412679160296561352741),(1452,1071984268623061157),(1453,19948751844240868136501252),(1454,32038674249289998237229062),(1455,3800484171886811750438),(1456,1008926177124515936),(1457,139104194724045),(1459,122060287959187),(1460,1139538264443191472),(1461,454892702778335252),(1462,5839003668),(1466,8389042205),(1467,35737685082141),(1468,68725987065921),(1469,454914143456403476),(1470,3689713644246086500356),(1471,1139548160517775548),(1474,2576175541549621358745259415650348),(1477,53332622835777),(1479,257511175171498902040569094152),(1480,69827377856572),(1481,572025878662881333),(1483,4563894325),(1484,454896551270432809),(1485,626467786025566774630070681732),(1486,68725986951233),(1487,136349911810069),(1488,436899746557763616),(1489,468430992672546863),(1490,12684615745),(1491,6510329885),(1492,53330676457501),(1494,89618654216292),(1496,68726724984883),(1497,14905446628856040955950),(1500,292763115857379348),(1501,31435871794158843229233184),(1502,562985691710447648),(1507,129757473013929),(1508,6198808639032118452264),(1509,123157382692885),(1510,9408979011455716950044),(1514,5838905373),(1516,1139544857821593757),(1517,106115691282594),(1519,9261310487120478986302),(1520,224854557237254),(1523,127557241798831),(1524,722987208043732520057752944644),(1527,139648446742549),(1532,1139544861982875836),(1533,1008911878170869847),(1536,35736074240020),(1537,9408956494009484279928),(1540,9150598490336890830968),(1541,270245117183557637),(1542,1112516666678870180),(1543,309517049787010571166598676524),(1545,129757943013552),(1546,70126110266374781062922416),(1548,722987208486467894123423760388),(1549,2515281263158676087210160513318932),(1552,262463237818372264576912957446),(1553,307041168638452088749129244700),(1554,307041168638461097597651427356),(1556,136902083084340),(1557,6510272565),(1558,53329065574417),(1559,103907405889556),(1560,238718270792957957),(1561,1148557009107083426),(1562,1148557006959034525),(1564,16980074677),(1565,1139536612759666850),(1566,8412724196295184293984),(1569,9408979023550479835298),(1572,972891882010476553),(1573,139103590686896),(1576,9372022469615852839038),(1577,1139541561568633005),(1579,1062973221010538656),(1582,123709958062285),(1583,1144050652847546431),(1584,963875881494577216),(1587,127558852304982),(1589,1148554809748267224),(1590,15503482966),(1591,17614360203194986091019809019274780693),(1593,2150170653798176453410861072367660),(1594,6174179347),(1595,6174449683),(1597,21441953300487),(1598,222655533981702),(1602,3800484196078147936288),(1604,68723033800733),(1605,5838807057),(1607,4362567728),(1608,9076811514592278274198),(1611,1013428677374091409),(1614,66527366406185),(1619,1148538315932352583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1540058afb11d9 0x2ae422f82890006 0x10ec006405780ae 0x3ae14481a480cf) (w 0xa3402a806700ad 0x2e00582890006 0x217a02acafb04d1 0x62c0504057813e)) (q (w 0x1dfc5e4879280cf 0x1fdc01287888143 0x57e0ab8180804b 0x1eca0b1c40d0645) (w 0x130c45d41818146 0x121c1f641a58b3a 0x162c32141cd828a 0x75c2c18a78844b))) (q (q (w 0x28a447088990436 0x9944e5427f8822 0xa0609b877e84cb 0x2e9a144c4c115e9) (w 0xa241384291892a 0x1d2c62186350af2 0xa262fb8943138e 0x7e21180e1003d)) (q (w 0x128414487930f1a 0xa1407e800285c3 0x21fc57a42858f1a 0x250c4e382e50982) (w 0xea2142c2850f26 0x1cb4144879307f6 0xb843c24285850a 0x1e1a142c795050a)))) (q (q (q (w 0xa343c88285005a 0xa340168790850b 0xb8601c87928513 0x2a2c2438ba11609) (w 0xbc63c6872d07c6 0x46c220835510d5 0x134408081f30602 0xebc417862909aa)) (q (w 0x129c31584850c0e 0xbde2a28adc8237 0x1e343c0811b05c1 0x1e4414487870c76) (w 0x2432144c285051a 0x31c2db85b509ee 0x256253809485c3 0x2e7200fc4a1003d))) (q (q (w 0x1e343c08b0b039e 0x4dc33584a50936 0x118405287908607 0xc8e2a286a0860f) (w 0x31c1e18b6d0f09 0x2abc2aa85e10006 0x2bd2195c28d0efe 0x252425e803518ba)) (q (w 0x166456c8648865f 0xa3457d877e86a3 0x1dfa1aac7930482 0xafc46e435d8552) (w 0x2ee4590826a86f3 0xdee19083270416 0xe060a180bf1771 0xa173c2e70005))))) (q (q (q (q (w 0x98c06a427984f2 0x346068800281ab 0xa139c2730005 0x179c00143838bca) (w 0xa1e14380028787 0xa12cc2590005 0x63400142db85b6 0x63e0c78002831b)) (q (w 0xa4a0c8c1910005 0x98c0c9429384c6 0xbae17580028327 0xa174c2e90005) (w 0xb640014405909a 0x1036460800285b3 0xa211c8590005 0x27bc00144318a0a))) (q (q (w 0x1156503800288a7 0xa231ca3b0005 0x98c069446f963e 0xbbe13182ee81a7) (w 0x239a23cc2631795 0x98c5cd448b84c6 0x5960b280028933 0xa257cc390005)) (q (w 0x2cac00140e581ca 0xde01b80028963 0xa131c2630d4d 0x9400142018402) (w 0xd2c44b8ae88007 0x8c010890a804b 0x126427782748043 0x8e2a084ef0a7e)))) (q (q (q (w 0x9d60668c0b04dd 0x126603e834f07a1 0x240a25fc0c114e5 0xcb459444c78922) (w 0x30c618432d85aa 0x14ac4a385c889c3 0x13ee22d89b889ef 0x139a282c1590e85)) (q (w 0x2a8c22d89671812 0x89e15982268a23 0x2e1228acb231051 0x324400845178c0e) (w 0xd4c01788d3181a 0x1732290c45b0f8e 0x25e44bf8359156e 0x191a291c45b097a))) (q (q (w 0x14f62fa86190982 0x3b432c83bb0d8d 0x28c06e40c38186 0x3b604287b681bb) (w 0x255402b82670dc9 0xda42a2845b0802 0x12dc1ed840b0ea6 0x11143a142678976)) (q (w 0xd3c2ba81dc8803 0xafc04987b283bb 0x84431f87f50ae2 0x1fac23686ef0426) (w 0x11c0218a970cc2 0x1d743f681c111aa 0x94c12a85b30f8a 0x140c1e0826f1192)))))) (q (q (q (q (q (w 0x14e40bd8b6b0b6e 0x1bba049c7851432 0x8462b882d10d5e 0x1fca109c05f0381) (w 0xb4615682bf0c6a 0x7de49381f70b49 0xde415f84ab1209 0x2a743f44379890a)) (q (w 0x4ee09d8716888b 0x11b624a83f30ebd 0x12ae3f983fb0e6d 0x12aa29fca9d02aa) (w 0x12ae3ae898b05aa 0x12ac073853f0e2d 0x3ec0d9809281cf 0x25f40a981550542))) (q (q (w 0xccc09680e70fd2 0x1fac1d485370956 0x1e1418485850b22 0x19429388f48127) (w 0x135438b83f508fa 0x4b40aa810109ae 0x12ac1fd83330e6e 0xc243e287ed0752)) (q (w 0x12543f986050f0a 0x24c32689270c92 0x1312049c5f70612 0x165c25582ab08ea) (w 0x149412e83a9075a 0x1d740498a01048a 0x19ba049c7e70bee 0xcb2073c717029e)))) (q (q (q (w 0x55423682ad118a 0x247c39b83090eba 0x12543f380e7092a 0x16643248605151a) (w 0x17dc184802d0126 0x75c2cc86950fe6 0xa2c3d9802d0126 0x24e3d984130f66)) (q (w 0x1cb426a849d00cd 0x19e3c287870142 0x39e27280990b55 0x54e00a83fd06cd) (w 0x54e0a9840700a1 0x7a0ebcc2d0e45 0x222432442a18f76 0xcb62c2892a8557))) (q (q (w 0x8621b3c59b0b4d 0x2a5c1364219857e 0x19c3c943fb8362 0x1dfc396814b0f02) (w 0xa243bf40678f0e 0x104e0c7827887fb 0x2d72236c4a70c55 0xabc5a6404b8096)) (q (w 0x12762f8855288eb 0xbaa255c8c30f25 0x95c2d982ad1072 0x2e9443442578c7a) (w 0x1e4a255c3fd0956 0x1dfc3ca8a5916f2 0x131a262c4ab050a 0x1e4c39680a107c6))))) (q (q (q (q (w 0x12ac26f87948143 0x154a26bc4c50f0e 0x2943c884e58bd6 0x13143c384d70f0a) (w 0xda255c4ab0f2a 0x182c19844c586f2 0x5cc48544d7818e 0x31c2838509068e)) (q (w 0xb4e16983208a4b 0x149e065893d16ed 0x14fe25684b50741 0x8264ed82091041) (w 0x12542538a910f0d 0xcb431f45418956 0xf1c3f2432d864a 0x1434017838f0726))) (q (q (w 0xd4c21285d50b86 0xdf41e887e4805f 0x1d2c2a7802e86fb 0xbc5168342805f) (w 0x12ac24a874b084e 0x137c1818786805f 0xab417583270f26 0x31c1e1819108a6)) (q (w 0x12fc07a872d0166 0x1dfc3ca84ab0502 0x1b8406c8541050a 0xbc560884516ce) (w 0x1e542fa84ab092a 0x121c1de402f8a82 0x1e4a140c72d05e2 0xc0e5ce82f194b2)))) (q (q (q (w 0x1504142877f0f2a 0xe3e017845b0f0e 0x1b3a178c0a705e1 0x2f8422380f900ba) (w 0xe843638b05018a 0x126c1c784cd05e2 0x1e5425587810f1a 0x1dfc22d878702a2)) (q (w 0xbc60178541050a 0x1dfc3ca83d70605 0x116c3c38541050a 0xbe17884ab005e) (w 0x67a048c13f0121 0xbc3c284ab014a 0xd542728786833f 0xbc138819f0f22))) (q (q (w 0x67c2598794833f 0xbe255802f0f0a 0x9e20cfc2bd0859 0x129404842858322) (w 0xee444a40918936 0xd52178c433086a 0x23f413c430383a2 0x1dc332890486ab)) (q (w 0x23321c7c485057e 0x101c2bc887f06a2 0x163c522435195ea 0xef635d86f30773) (w 0x13643318a4b0e7d 0x13ac3c0878d117a 0xf1e01787890f16 0x1d2c01a861306a1))))))) (q (q (q (q (q (q (w 0xfdc04843518bea 0x1cc3c583c7117a 0xbc242866f092a 0x1e4404a879502a2) (w 0x1e04144877f0606 0x36438a40738f1a 0x31c2cc81e501ea 0x11bc29e8893020a)) (q (w 0x1e4c1a884250982 0x54404a879500e6 0x1dfc3c0874b0f1a 0x2e9443f40738512) (w 0x12ec3ca810595ea 0x1dfc54884b7097a 0xc0e03987870512 0xc8432082270a7d))) (q (q (w 0x22d44c7820f1066 0x89e17e81370c0e 0xbc3c487810f1a 0xc0c3c982890efe) (w 0x116c2088ad50f2a 0x9e2039c0730f0e 0x33401243038166 0x31463e8182804b)) (q (w 0xd4617586348307 0x9fa1e3c6230871 0x2bd40058555146a 0x9fc25c84dc87a3) (w 0xf421d3c411074e 0xcac26443d1805e 0xe9c1e883a309ba 0xbc18384110aaa)))) (q (q (q (w 0x2943c8800b04e2 0xd72017c0730f0a 0xbc3c384850512 0xbe039878501ba) (w 0xbc39680cb0481 0x19c0528791086a 0x106c051843b0626 0xbc39680dd0922)) (q (w 0x2524082406787fa 0x3d406c84570142 0xbc39683e30286 0x1dfc033878508b6) (w 0xbc05040738512 0x116c0398795065e 0x19e03387850512 0x1cb40a5828114a1))) (q (q (w 0xff40338787005e 0x2a8c4b189c2805f 0x1ec2033c45b1292 0xb43f84073896e) (w 0x2b64cd80ac8143 0xba082c45b0ac1 0x10545ac414b850e 0x121448042718a8a)) (q (w 0x121424387448503 0x8fc5f3802a8513 0x1d743198bd90c2a 0x31c54a871710fe) (w 0xaf439b85dd0aaa 0x2b2183c26f055a 0x31c183432b960e 0xc1c3168b56860f))))) (q (q (q (q (w 0xba183c241035a 0x23b4183832f851e 0x296c302893a860f 0xcc3d98a590fea) (w 0x1f843d9435d892a 0xab452c87f50066 0x102c1ae84e2874f 0x315c123813a86bb)) (q (w 0x185430b835d0056 0xcc3d9875d14b6 0x1ecc44e83a70ae6 0x4ee52c87f50066) (w 0xd762d485850c7d 0xeca09dc13b10d1 0xcc3d983a78452 0x16ac2c9843c87a3))) (q (q (w 0x21521f1c5310a66 0xa740e943f787a2 0xecc119836f0676 0x1fb409b89af1646) (w 0xbc0bb84eb0f8a 0x110c1a583490aae 0xf8c1e985690a02 0xcc3d983ff07a2)) (q (w 0x1fc41fb843d09d6 0x5de09d87e9060e 0xbc35f89a90765 0x16143078bc7148a) (w 0x1fb40bb85a906ba 0xf441f182fd07a6 0x13ac01987b307fe 0xc1c3f883f7087a)))) (q (q (q (w 0x21f20bbc13b0fd2 0x110c3068a450692 0x16b42c285690c7e 0x10f427581770b56) (w 0xbf41e883e307ee 0xcc3d987c50fda 0x4ec3f483070fe2 0xba0bbc3ff07a6)) (q (w 0x63401741d38492 0x9261b580dc831b 0xa7637185390011 0x130c4cc85cf12e5) (w 0xdae261842e8697 0x14f41b580d716c1 0x2d8206bc7610b22 0x297c4a38a2507ce))) (q (q (w 0xc2432486190ec2 0xdae2a285910be6 0x232214bc2970d09 0x308c0ea826d0b6e) (w 0xf8e2ca82f687a3 0xe5a1f3c57916c1 0x8ec2d0439787c2 0x1e0a1fbc5a30b5a)) (q (w 0x10419083810416 0xaf407d80f5064e 0x304263420b817e 0x9ee09f827a87fb) (w 0x109638b80a50e45 0x4862b581210885 0x288c32085af1231 0x10ce44f80e8885f)))))) (q (q (q (q (q (w 0x214a221c38310a6 0x5dc015446f8706 0x9a408a86330c2a 0xbc1c185790ae6) (w 0x110c23786350fea 0x17dc064890e8057 0x10cc09b86bc82ef 0xab4174840d02ee)) (q (w 0x1602015c98d0056 0x15e42d4884f0b0a 0x115c40c89c309d6 0x25240ae82471382) (w 0x200c208845b00ce 0xbac21d8269101e 0x312c401406785b6 0x1c9c0898247090e))) (q (q (w 0x364033806509e6 0x30407d80f500b6 0x4dc18987e10e8e 0xab4143802b005e) (w 0x19e0ef82db05d6 0x44e59a803710f5 0x1f843bd42db9646 0x4dc16d8067081a)) (q (w 0x1f5a033c2ad050e 0x265c22a840d0896 0x3244d3892702ee 0xba403380350c26) (w 0xa1c01585fd0706 0x130413483e680cf 0x269c54e8863132e 0xe0c21880350192)))) (q (q (q (w 0x27a413c41778876 0x7920dac173036a 0x26f40d58271052a 0x2d404483f10116) (w 0x6f402d805f0136 0x5cc201802f032e 0x27b4256842e8113 0x280c58383c1016a)) (q (w 0x2241b287f9127e 0x2cc22981730c9e 0x8a417e87c90ec2 0x8d438c822b045e) (w 0xf4c0178c3d0766 0xd7c4af858c8113 0x1bd434986c1070e 0x6cc06d84470cc2))) (q (q (w 0x3ec07a805f00c6 0x2241d9822b045e 0x1f2413e813707a6 0x10ec01782690006) (w 0x12d425686c68113 0xedc4e486931446 0x8bc115808916c2 0x200c3e487e10766)) (q (w 0x9f41c1813704d2 0xbc01581770876 0x1a4c307832c8113 0x8ac38c89c9082a) (w 0x153c1d9822f046a 0x4dc40182fd0f92 0x22e21d827d005e 0x10240f28c510b4d))))) (q (q (q (q (w 0x26a43938295082a 0x6f40dd80650452 0xe7c63e8af7032e 0x114c0b98191160e) (w 0x9640598bef0402 0x10ec13e802f0706 0x1f8c2a784f50ae6 0x147204dc0371032)) (q (w 0x16d40cb8a1f06be 0x19842498af70d82 0x3ec07a805f01b2 0x206450b89af0136) (w 0x13cc12c87e30226 0x10ec0178177006e 0xd9a04dc1370056 0x1c140f280bd07e6))) (q (q (w 0x167c28481650a0e 0x8a431b85cf0c2e 0x153c04d82fd064a 0x2242b9808b09ea) (w 0xac0bb8383026e 0x25bc1344089805e 0xbc015843b0706 0x15cc045409b8c2a)) (q (w 0x22e017802b02ee 0x26dc2b481b50a01 0x22c0018c3d0766 0x2bc274809b1006) (w 0xe0c09b82590112 0x19c0bb843b0bfa 0xe143802f0056 0x652044c7d3015d)))) (q (q (q (w 0x18d42bd85790ae6 0xe0c01585fd0112 0x29ac015408b84b2 0x116c624409b850e) (w 0x3ec1ab83410822 0x5400c8011076a 0x2cc43486350af2 0x4dc04d808b04f2)) (q (w 0xac2fe80670112 0xae12c8383050e 0x2172044c0d10509 0xb8c4b1408b8bc6) (w 0xed204dc3a51602 0x1bc205ac4b70976 0x137c1d0895f0856 0x3d407c8be10362))) (q (q (w 0x14dc4c383350d62 0x31b437e84eb0466 0x148c18840bd8876 0x4dc05e80d915ee) (w 0x5b40b784eb1406 0x209429b81e303be 0x31b43a986fd005e 0x2f61a3833f0876)) (q (w 0x44e22d84570851 0x136c00d81050e05 0x2d408980d9097e 0x17f405e86e3069e) (w 0x1baa05ec33f005e 0x107c59f817d00be 0x10dc27583b70136 0x13d458086e306ae)))))))) (q (q (q (q (q (q (q (w 0xbc29b80bd0eee 0x1bf422d8347066a 0x2f619f843b18da 0xe8c26e84bd07ed) (w 0x12f411386f08227 0x44a0b2c3350d62 0xf2c208845b0aae 0xcfc21d8c6d06ae)) (q (w 0x2f44fa83a88227 0x1bf41a38113005e 0x1b8c19f843b18da 0x137425e85a0817b) (w 0x1dcc0e885550842 0x77c1ab83a3017a 0x116c19f843b18da 0x2d426e40bd8822))) (q (q (w 0x116c20880bd069e 0x12743b940bd867e 0xcfc05e86f7014a 0x93c04c83908227) (w 0xa3c2d6837309ce 0x15541d183cb051a 0x44c1ab841108c2 0x1bdc05287730016)) (q (w 0xcfc0ef81d9017a 0x210407586e88133 0x1bfc0ef85a30b42 0x1d4c00585550132) (w 0xe8c203833f051a 0x9a205ec3570796 0x60c15340eb919e 0x54450f823313da)))) (q (q (q (w 0x7c4275804d0ea6 0x287c4f6404d805e 0x10e408c8485025a 0x2e5c06a80c7055a) (w 0x6c0f880eb009a 0x2a2c4d18a03144e 0x31b437e814709d6 0xcfc1a383350d62)) (q (w 0xd5c1e683b70dc6 0x26437f80bd0fba 0x1bfc1a38248809b 0x51a026c04d0132) (w 0xba05ec53118ce 0x31c1e140d58516 0xab418141138872 0x51e24289050872))) (q (q (w 0x12140a380c70871 0x13d43bb414782de 0x51a0c1c33f009a 0xd1c0c184850226) (w 0x13404c86ff0212 0xc240aa404d867e 0x4262fe8aee8133 0x6c43f8a8100cd)) (q (w 0x21d464b8949076a 0x13433886e308b6 0x1c0c20a81d10fba 0x2362033c753152a) (w 0x321450c8bb90782 0x54413480eb07da 0x1bf43ee80670dfe 0x2c0437b8c6d03a2))))) (q (q (q (q (w 0xcd4358802f01ba 0x1ba402686710dc6 0x42456140678ea6 0x36402d81c50452) (w 0x3ae0a880f501f6 0x16c1b1809b0769 0x10444ae89490712 0x2c0407586ff08b6)) (q (w 0x5b40b5816f0aae 0x1ba43a98067009a 0xe2033c6e9131a 0x1ba4033875b0c76) (w 0x76447c86de8137 0x2c04189816d02de 0x1dec01986ff0272 0x19e37480670136))) (q (q (w 0x1b8c358813907d9 0x31c1a2804d0116 0x1b9204dc6ff0dd2 0x1ac431d8039012a) (w 0xd840e887dd066a 0xeac1d286e90762 0x155c01740eb80ce 0x14cc093874d0227)) (q (w 0x3ac37f85c70822 0xd14026808b0dc6 0xd840e887dd018e 0x1b0c5d9837a81d7) (w 0xe941d880ea82df 0x3ae37480670756 0xd041a189e10135 0xec41b080eb0de2)))) (q (q (q (w 0x1ba403383ab074a 0x287c521816e8137 0xbc14586e502a2 0x26c241847b0e9a) (w 0x1bf437f84eb0a66 0x3ac378823913c2 0x74437187dd018e 0xcd41a286b10116)) (q (w 0xd841a18341009a 0xeac1d286e90762 0x26e120808b80ce 0xcc372808b0055) (w 0x5c033402b8dd2 0x3ae25e81da80cf 0x6920b7c4f51875 0xc2c51b41838be6))) (q (q (w 0x69633780dc832b 0xaaa0d8c2ed10b5 0x156449141b58bee 0x8e2f18022837b) (w 0x22ca0dcc1b901b9 0x83c10441c58ab6 0x76e2a7852083b3 0x39a100c1f30421)) (q (w 0xddc1be40e7882e 0x2ae05580dc8413 0x8ca010c0c50041 0x90c01740c589d6) (w 0x6260c4802e841f 0xba108c551005d 0x92c01742278a8e 0x8ee11d802e8467)))))) (q (q (q (q (q (w 0xba037c06f005d 0x68c017406980d2 0xbe036802e8347 0x64a036c1ad0355) (w 0x6b41274193835a 0x1c60d680708357 0x7320d6c1ad0525 0xac37f41cd8182)) (q (w 0x1bc419a86b1012a 0x19c1a183450962 0x22c04d87dd0dd2 0xac1d486e48057) (w 0x11f44ce402b8116 0x26e22d81408117 0x5061e1818d0a19 0x6362f7845f053d))) (q (q (w 0x23a428681ff0325 0x68c29641938bbe 0x14dc04886e483ff 0x5041d48b0b0cde) (w 0x1bc433686fd01fa 0x2d8408d84850272 0xd1419a86b10136 0xe941a0802b009a)) (q (w 0x2462a783ab0762 0x246048818d0fb9 0xd041a188e508b1 0x16c33784950bfa) (w 0xac26c83f3071a 0xeac1d8809b16c2 0x1341a08113074a 0x44c03781c8831b)))) (q (q (q (w 0x53c242818c8393 0x26c5b081c90e06 0xd04015804d0226 0x53e1d583b1074a) (w 0x1bc20a0c2110281 0x7fa0c6c66d075e 0x135c4f941c98bf6 0xafc372828d0fba)) (q (w 0x31c015817b04de 0x3f401686fe83ff 0x90e372802b0d62 0x6b20c9c54d0325) (w 0x1f74121824b8626 0x1340ff86e30326 0x1aa42854193868a 0x24429d816b175a))) (q (q (w 0x1bf4026802b09e6 0x14e426b873483ff 0x31c015824f82f6 0x64c37e800b0fba) (w 0x7fc15f824284f3 0x2c3ee82790dc6 0x64e01581930dfa 0x121437f80b51521)) (q (w 0xac06385691202 0x2440b5850b0aea 0x2d60c98211009a 0x2f621d80bd029d) (w 0x164429783410a51 0x2e5a0a7c6f1068a 0x31c26b84fd078e 0xebc1328b9083ff))))) (q (q (q (q (w 0x1bfc26f86f10c0e 0x7fc28084ff0502 0x31c01580bd05c2 0x2d605a86e30326) (w 0x2d43ee8193065d 0x17cc113814e816b 0x29461586fe817b 0x39a0a7c0b50dee)) (q (w 0xe4c581838914a6 0x1bfc381841108c2 0x15543728afb152a 0x1f74005832f051a) (w 0xac05a80c7029e 0x9043ee40b5809a 0x4dc37240e7816a 0x137c1888af6829f))) (q (q (w 0xd040b681df03c6 0x39c01680b504b2 0x153c0b286e282db 0x3640b6809b08a2) (w 0x116c01686e501f2 0x26e01580e7009a 0x59446f85610035 0x14740d9802d0dca)) (q (w 0x194371870309d6 0xd6429881130a9e 0x116c1c586fd0726 0x39c02681490822) (w 0x6e04d805b0056 0x6c0a780b50751 0xf5c0c580308037 0x5c4140403189b2)))) (q (q (q (w 0x5ac0a3850f0ad2 0x52c13483c30122 0x10ec05a8345009a 0x6e00d86ff0056) (w 0x15a437e83410319 0x1434283853702d6 0xd1402683c30282 0x12140048531016a)) (q (w 0x1bdc07380a50dfe 0x1bc2015c02b0036 0x14cc37e80ab017a 0x1bfc01586e3053a) (w 0x1bdc0738009014a 0x55c4c1402b8036 0x24633a832a809b 0xd3204dc5b90e65))) (q (q (w 0x39e21b80bd877e 0x20020a0c41109f5 0x3543e08141012a 0x1644415881f0fbe) (w 0x3ea0a3c22d05ee 0x116c3e0826304f6 0x6c4aa80d50296 0x51c02d802f00de)) (q (w 0x20da00dc22d06d2 0x306a021c2770086 0x16c43068643096a 0x51e060872880df) (w 0x2fc15e8b190415 0x31d432f41438286 0x7443d9414998fa 0x21420a7c28d0f82))))))) (q (q (q (q (q (q (w 0x8ec0f241658b0e 0x121403b416b841e 0x1ce25d807280ef 0x3da0b6c45d10ed) (w 0x1fda022c0450092 0x153c45240498172 0x14e446a40b9869e 0x62e15b8b4c82e3)) (q (w 0x14dc3fb80370ff1 0x2e8c639418d8a72 0x256c31f8851145e 0x1fe20c9c60709d6) (w 0x35e40187b501ae 0x6ce2bc81f70c69 0x25cc2c884c116c2 0x60c30985f30ec2))) (q (q (w 0x77e06c89ba8307 0x310a0a3c065028d 0xf7c60741e38bea 0x5d428e851b040e) (w 0x1ce406a819705aa 0x9442db84910506 0x2d44135842d04de 0x1d843fd87c9018e)) (q (w 0xdac3fc8309055a 0x103c38c420b8bea 0x20dc096813500b6 0x130c5b080c701ea) (w 0x8f40ca8a8d0c32 0x36458b873905aa 0xc242fa87610416 0x1c62105c8010752)))) (q (q (q (w 0x2a2426d873902aa 0x19423c80fa8477 0x90e0aa8719047b 0x90c39c82cb1841) (w 0x23c4096823b01be 0x1fec3e4806d040e 0x77c10b406d86d6 0x1c2c5b041df9512)) (q (w 0x79426084c30056 0x654589825f04ba 0xc242fa85d30506 0x36426d41958ec2) (w 0x19407d80b3032a 0x77c39c81550e32 0x17d41d480d500da 0x4d438c406d8612))) (q (q (w 0x6560968333049a 0xea406a8309047a 0x32240bd809a83bf 0x81e4cd80bf042e) (w 0x1ce40aa81df0e31 0x654036803d040e 0x82c18483a901aa 0x13041d6403d9002)) (q (w 0x10c4064800280db 0x184c55540039002 0xc3da40c98706 0x267c6378a808007) (w 0x1f243fb814d1732 0x296415e87f90ff6 0x16141d68bcd03ce 0x130429e89a712e6))))) (q (q (q (q (w 0x53630981150ec2 0x26cc0bd85270fed 0x30d439c41df8196 0xc0a68b6103be) (w 0x45401a87b50ec2 0x89c0c140039002 0x13045e689a6829b 0xd43b08c3516c2)) (q (w 0x200408a81838e72 0x9ec5dd804a83bf 0x1614119899f10a2 0x15e42038b630b5a) (w 0xdbc18e42078226 0x13044d3813105e6 0x94c078820716c2 0x945bb80cb04aa))) (q (q (w 0x1f243fb81df057a 0x5343fc80350ff6 0x1ed440081150006 0x1ce42cc88cc8263) (w 0x2a74293821103ee 0x1ed43b081310ae6 0x200408a80030bea 0xf6c2cc853c8263)) (q (w 0x78c01a80c9081a 0x3c0098066829b 0x23e42c0847680cf 0xa0a0efc9130182) (w 0x23e405882a512c2 0x1614130870701a6 0x16b42d1816b0466 0x13ac29984270bea)))) (q (q (q (w 0x34e39880cb0f6e 0x89c29e81b307b5 0x6ce01a85f50b22 0x233420380d30055) (w 0x15e43dc81f70b32 0x18d408985f50192 0x1cc2069c1b30af2 0x14f4081858503be)) (q (w 0x13ac06983db0982 0x184c0d987b90a66 0x29643db802b006a 0x121c47740d380ce) (w 0x1cc40d9c17b0196 0x14f42cc810301ca 0x29643db86130982 0x6cc61a87308207))) (q (q (w 0x34c08183db0192 0x19c52c80350f6e 0x329c42840d38056 0x4e406380f501b2) (w 0x298c2c287b90792 0x184c260853d1626 0x83c2af82048207 0x15e41d6807f0312)) (q (w 0x1cc40d984870196 0xfd4269407f986a 0x37c06d8a1b16b6 0x1fc24a89d101f6) (w 0x32c24381b30266 0x743d787b70e62 0xd40818011186a 0x5ac27b401d80ce)))))) (q (q (q (q (q (w 0x1cc40d98227125a 0x59c2c8830d186a 0x14f401a87b70192 0x10b203fc5f50b22) (w 0x23fc398848b090e 0x32e0338635055a 0x15ec2bc806d0029 0x1b601a80670196)) (q (w 0x31c61680990e49 0x6cc13440cb81aa 0x1d2081c0dd101a 0x16b456d85770982) (w 0x93420a861b0ea2 0x19c2a78c2d0e4a 0x1d1461780ca80cf 0x19c406810302f6))) (q (q (w 0x19e11683a9018e 0x16a2065c1131825 0x40e2d08c530356 0x5a2099ca650759) (w 0x1644512816983f2 0x6ce0ac87d48313 0x6400a80110055 0x28944a383ff0023)) (q (w 0x16441cc822703a6 0x102c2be85a8802b 0x3c00980b48033 0x116c27340b5802e) (w 0x78e064801083bf 0x10e20fcc46908d5 0x31c1988281011e 0x15e4008408f890a)))) (q (q (q (w 0x82e0108446840f 0x111c5ad80830d25 0x20e01089af01be 0x14c23980fb1772) (w 0x2a0c21d827d018e 0x740694211826e 0x763e08a5900da 0x240404781ff0f6d)) (q (w 0x844063801d090a 0x1b6089843b04fa 0x9bc0ff81f106fd 0xafc10c8275172e) (w 0x1b43da84790262 0x44260813280db 0x34e01a8c3511fe 0x2ee40298a830105))) (q (q (w 0x31c07d80f5018e 0x10ec13e81510107 0x23c52c87c08267 0x23e29881330792) (w 0x1ed4099c1370105 0x10ec13e806d011e 0xd3459d818480db 0x265424681f109fa)) (q (w 0x22c410c827504de 0x1b2047c0c7057e 0x6f410c406d89be 0x1bec1dc41f18316) (w 0x287c5d98a0f0d7e 0x22aa0ffc4eb1486 0x29643f481ff1486 0x11cc07d822d0082))))) (q (q (q (q (w 0x1fb40a880c715f6 0x18ec00487e70fd6 0x23fc54e42119506 0x1fa439b8379045a) (w 0x121401840b5816a 0x2a0c05a80dd034a 0x8b2018c13f1752 0xab415f80dd088a)) (q (w 0x2d40898030816b 0x45404788008063 0xc62998030811f 0x205c1c783791009) (w 0x8440478031087a 0x4ca018c06d0226 0x1b401880a50fda 0x231c0538a668063))) (q (q (w 0x924490882d004e 0x121420d87bb0372 0x1ecc3da8533045a 0x1ee40f68c610302) (w 0x9e03685ff0062 0x2c32018c3530075 0xee27580c506be 0x52a036c2c507f9)) (q (w 0x175c1aa4027804e 0xf0c2858509068e 0x3c009802a814f 0x1304008400f802e) (w 0x5e06a80268027 0x17cc61981f710c5 0x14f41ed40278b22 0x16443e0803500fe)))) (q (q (q (w 0x16440d182f680ff 0x87401340b5802e 0x3c11682270346 0x2bec0474133802e) (w 0x1eca047c0b50266 0x2d404787b51856 0x26642058010811f 0x12f44b985cf0312)) (q (w 0x83c00c40b58732 0x173c32381b501d6 0x16442f981a30a56 0x5c04780a5044e) (w 0xd2c008408f801e 0x25ca099c5910a7a 0x18942688605092a 0x15a4099822d090a))) (q (q (w 0x16944a3830507e6 0x1644113836b144a 0x23c00b800f03a6 0x5600b808f002a) (w 0xd4064853d0021 0x5600a814a802f 0xc82047c6ab03c5 0x125a099c32512ee)) (q (w 0x11345154181826e 0x19641b886928313 0x4ca0daca8318ee 0x196432f8bb90e26) (w 0x3ec06d80df00c6 0x104a06dc13901ea 0xc2099c3c305ce 0x1962018c19100d6))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c05b8b8f00be 0x5444cd8ac301b6 0xd32035c83f0576 0x95421b8b6b0906) (w 0x405d841f18ee 0x334023890a8003 0x59c3fc404782f2 0xd3421b40bb9002)) (q (w 0x36e08b822c819b 0x14e456b81671019 0x2a0c0354117802a 0x1ae00a83130262) (w 0x34c4d382910e79 0x2ec06d8763102e 0x3c0358537022e 0x1ae00a80dd04fa))) (q (q (w 0x26f43e4848713b9 0x2ee09b83270302 0x96414180891415 0x2a7411687450bea) (w 0x5dc40040898786 0x65c04482690fce 0x2ec1ce81ef0376 0x37413e8327055a)) (q (w 0x1ae0358137002a 0x2ee52c8763102d 0x1ac29b811701b6 0xbcc00a82f505f2) (w 0x9f400e406b81ba 0x45a0dcc0dd0126 0x2ee00a85370176 0x1d3408bc0d30e75)))) (q (q (q (w 0x78e00a800f14b2 0x78c033c0670f81 0x31c06e8093174e 0xfec46a41e3802a) (w 0x11c07d8a9f0fee 0x310c0c18195153a 0x78c09880d71002 0x3c06381231506)) (q (w 0x17d431d827d002a 0x1ac06e80930176 0x2964033404785e6 0x48e00a80dd04d2) (w 0x48c400814d02ed 0x3740498015001e 0x11e03580470247 0x3ba035c7630fed))) (q (q (w 0x2a1c5858b790116 0x4fc19382c30d2e 0xbd417c82a904fa 0x77400840ef890a) (w 0x3be07780468263 0x53619382c30301 0x3bc09b87fb0f92 0x1eda077c047002a)) (q (w 0x10fa0bbc3e50ec6 0x27243378b0b0116 0x9f400a8a870272 0x11c0cac43b0307) (w 0x20c408e81a483bb 0x3bc0ee80930942 0x2401e87e683bb 0x1ed41b587f90a6e))))) (q (q (q (q (w 0x11c31080ef03ba 0x3240094047802a 0x6f2009c9a7006a 0x2bf448240c98782) (w 0x12340de40ef890a 0x27220dec6290c4e 0xc9a0eec4dd03f6 0x17fc0ee41e39266)) (q (w 0xc5c052827d0e26 0x1864008840b03c6 0x542fa84bd0c96 0x77617980471536) (w 0x1c4c64783171391 0x5402380a50f8a 0x11c052827d03ba 0xc8c2a2816883bb))) (q (q (w 0x5a6208859115c2 0x24a0f1c02d0f81 0x7ee05281f789be 0x4c20eec04703ba) (w 0x2b5c2df85cf0c32 0x17d425e80b50c96 0x14c454d8015001e 0x2d40b48058816b)) (q (w 0x2d600a800f0a6e 0x4c62fa84bd1321 0x30d43f4848b01e1 0x17dc049813b011e) (w 0x79c1d680eb0972 0x8b41618c8e811f 0x79c0988093011e 0xbcc02380a503ba)))) (q (q (q (w 0x23e4098047801e 0x19e00a80671001 0x18d200ec01d0f69 0x442bc801d1886) (w 0x59c4d380350982 0x17d4007812300ce 0x1ed200ec00904fa 0x19e047801d032a)) (q (w 0x188403381950079 0x1ed2033c08f003a 0xc243e0403d807a 0x3c03f81b881d7) (w 0x3ac52c83090246 0x1fc184800280ff 0x19c00a808f0247 0x4c6004818280cf))) (q (q (w 0x18844098169807a 0x1f9a033c04700ce 0x11c03380931586 0x240fb40478012) (w 0x9a023c047011e 0x1d8c40682390b82 0x5429c8531001e 0xea407e80ba80cf)) (q (w 0x9f40bb87b90612 0x3c31d843b01ae 0x5429c85370a62 0x1ee461583a88177) (w 0x24c00a85370ff2 0x38c3db41778176 0x14c400783e50f6a 0x24c20d80150a72)))))) (q (q (q (q (q (w 0x23c05dc1770176 0x137c02c408f808e 0x23c02380150a6e 0x16442088b2c80b3) (w 0x2d4298800f00b2 0x12a2023c08f008e 0x2a0c117827d0632 0xc8415784ec80b3)) (q (w 0x9f40018059027e 0x8bc54183130012 0x16600a80470456 0x1dc4828a150191) (w 0x7c203bc2bf090a 0x1dc23c88b1091a 0x164117822b09e6 0x12a202cc015008e))) (q (q (w 0x4a203bc7df045e 0xbc2047c4a50222 0x120c28d84d90b6a 0x65c04786c70b1e) (w 0x1a4c158829b0112 0x18ec4d589c90dea 0x1dc57682ad09e6 0x4c40b87df026e)) (q (w 0x8bc115800904fa 0xc4c0018059008e 0xa240534013802a 0x1c94102854f00f6) (w 0x15dc218818f055a 0xbcc09b88890642 0x8a400780030026 0x5402382350626)))) (q (q (q (w 0x2c2c1fc401380b2 0x1b5437380ef0636 0x121450a86970cba 0x1de33584ec80b3) (w 0x8bc02c807b8f92 0x5411a84f30456 0x9f40098137008e 0x2aa400140138012)) (q (w 0x3c00e80eb00fe 0x4c0ca807f802a 0x4c03f8621007a 0xf608b880c8027) (w 0x16dc129834914dd 0x1fe0bd8b990ede 0x3fc04789e30d85 0x600086771356))) (q (q (w 0xc545418ba9027e 0x283c35c8bb3055e 0x11c00a822b00fe 0x2ea401e800904fa) (w 0x540018269001e 0xf618980130012 0x1da044c00900a9 0x543e4822f0456)) (q (w 0xf40448137008e 0x4c004827d002a 0x54091801c8027 0x743108168803b) (w 0x125421140138026 0xf60078ba914a2 0x8ac03f831b03fd 0x23fc54e81c308de))))) (q (q (q (q (w 0x18ec116803d0e6e 0x240498047001e 0x13cc02a4089802a 0x8ac117808900b2) (w 0x24c3f587e7046a 0x54004827d0026 0x16440b4013808e 0x8bc38e841516d2)) (q (w 0x1fe440882350456 0x14dc29c8ad702ee 0x8a400a80130a62 0x16642064013808e) (w 0x16200bca9d002e 0x121436682350456 0x2263b1801280b3 0x8b4013c5e3004d))) (q (q (w 0x4c007853b0112 0x14f440e80108113 0x16440238229006a 0xc545418000806b) (w 0x1adc50782af0636 0xd4406807f1766 0x9f404480131752 0x11c00a822b0012)) (q (w 0x224004801504d2 0x8c413881b08003 0x8b438b8889007a 0x3c11a800101b6) (w 0x144c0238229002a 0x600480130b22 0x76004801d0125 0x7418980010005)))) (q (q (q (w 0xe0988001802a 0x8bc11587fb00f5 0x540008047026e 0x4c289863b01ae) (w 0x600480030fce 0x19c11680270fd1 0x5429c8531001e 0xe000801301ba)) (q (w 0x429884c50025 0x201c02c401d8006 0x11c0008539003a 0x405d8003002a) (w 0x1f9c0d3818c8007 0xc1b5806b0f6a 0x4c0008539036e 0x137c000c047002a))) (q (q (w 0x14c156846e8007 0x272425486930642 0xc3e2822d026e 0x54023822b045e) (w 0x4e00080a504fa 0x4e00981fb0001 0x1da00ec57708e1 0x8bc1158013026e)) (q (w 0x2943e287ed008e 0x7dc00a80010006 0x30a000c001014a 0x3ec07c80b701be) (w 0xafc49840038272 0x5617281548027 0x752013c66916a1 0x42448a4035852e))))))) (q (q (q (q (q (q (w 0x2834435403d84a2 0x3094136404792b6 0xa4463405984d6 0x1ae251822480cf) (w 0x265413780f100cd 0xcbc0698c5e80cf 0x283c0334077801e 0x120c23d89ad10d6)) (q (w 0x8dc45b406788ea 0x1a3c34e8b8b07ea 0x19c25183210576 0x34c41487db1036) (w 0x4fc063807708ea 0x22da033c00f065e 0x11ec2538b8b039e 0x20a43ed881b0906))) (q (q (w 0x3c063847501a6 0x20a403b806700d6 0x19e007832f01a6 0xcbc03384870e85) (w 0x1ae242882680cf 0x1492033c32f00ce 0x1de277853b0ae6 0x3ea03dc00f01a5)) (q (w 0x54441a843703ea 0x1c8c20a82fd018e 0x15141b482fd156a 0x129c40a807b1052) (w 0x121c3a1807b1052 0x1fe0338485104e 0xaec157895b1325 0x1f6c03d88291622)))) (q (q (q (w 0x120c23d8485104e 0x1fe03f84870e86 0x2c24281d1102d 0xfec5af408980fe) (w 0x1cd2049ca1701f6 0xabc049822b0d96 0x5ec0a8826f0576 0x58430140938a6a)) (q (w 0x74440685df0a9a 0x225c5b540a78bde 0x207c1318092816b 0x120c05381d10fbe) (w 0x19c242807f0112 0x1fe19c87f880cf 0x87a024c0491005 0x228402440898fde))) (q (q (w 0x11e410f82bf0112 0x19c0e8832f08be 0x1c9c0638a948093 0x2b54273812d0736) (w 0x22a4008840b02be 0x74410f845d02da 0x126197804900ce 0x1ce424881d1043d)) (q (w 0x168412380188113 0xbbc081861703ca 0x15e4205887f0c5e 0x1774005816d0022) (w 0x87c00781e10546 0x241a00cc0890626 0x6424882bf05ae 0x19c19780890916))))) (q (q (q (q (w 0x1fbc41340198092 0xab457c87228093 0x1ec417e887f02be 0x116c4a48877026e) (w 0xb740b580ca8113 0x21dc3d8887f0af2 0x24e22d800f1292 0x6403387ff0112)) (q (w 0x20a2024c0190092 0x19c3ff804909be 0x12f428a40498032 0x1ffa044c743057a) (w 0x29e00c806708b6 0x31744a488770021 0x12404480a7016f 0x6600c80670ffe))) (q (q (w 0xa343da84850f81 0x1efa024c01903a2 0x540eb406781aa 0x31c40480d517b6) (w 0x1efc3ff84870e86 0x1ac00780190092 0x141200ac0490ffe 0x116c20884e70922)) (q (w 0x202a024c033104e 0x1243df406b86da 0x1cc2024c0150032 0xa3402440898922) (w 0x251c11481c0814f 0x113450240bb82f6 0x86c14180c394f2 0x2ec2d082210446)))) (q (q (q (w 0x1942aa84650b8a 0x57c388832f0a6a 0x1edc0e884670112 0x102c26e80a70f72) (w 0xb5c0b688a90022 0x2c2f7845d0ed6 0x5600c80150092 0x542164019827a)) (q (w 0x12605f87bf057a 0x209c03d88f31051 0x54400a807b95f6 0x1ffc02487430f7e) (w 0x2dec405404981aa 0x17d46218a9d0113 0x543df8ae31052 0x1ffc5ba8827018e))) (q (q (w 0x540cf800f0092 0x13841bf40a7818e 0x10d421c86250b72 0x5bc04440c9818e) (w 0x226063801505ca 0x32606388eb0191 0x31c61680990e45 0xd6c156813d1052)) (q (w 0x543df8089104e 0x29c3a187ff0092 0x1240a8807a8093 0x1ffc00a80a70e86) (w 0x7f42bb80748093 0x3c2a7861b0b5a 0x115c648801080eb 0x3c0f2407b88b6)))))) (q (q (q (q (q (w 0x26600788cc8113 0x2222053c00f05b1 0x3c3f240cb801e 0x35e00780e481a7) (w 0xeb206dc00f1671 0x3c04f40df801e 0x15e0078056813f 0xf52071c00f024d)) (q (w 0x3c10440e5801e 0x3be007886e81d7 0x5aa081c00f0365 0x3c00b4109801e) (w 0x19405f80f2801f 0x56c03d872301b2 0x18ec57981df0aea 0x36c2fe812f0822))) (q (q (w 0x1243df8067010a 0x91403a40178a9e 0x104400b882901ca 0x1d0c03587bf0092) (w 0x1efc0338033104e 0x56428840178092 0x1243df801700d7 0x1dd40698aa6802f)) (q (w 0x57203ac45b1292 0x44c27380750466 0x116c00b83130822 0xaf442340d38092) (w 0x5c3a180d3104e 0xc3c41440d3802a 0x34e024845b01a6 0x24e06980930091)))) (q (q (q (w 0x20a404988db104d 0x12400b801509be 0x86c06d85a08093 0x312c2a780851122) (w 0x6b402440938822 0x6fa00bc0170626 0x5a024c19903b2 0x643e140d3851a)) (q (w 0x4c436401981a6 0x30c57b40138e62 0x168411082230436 0x1c4454880650176) (w 0xcbc29a801302be 0x17143db827f10e6 0x104423282d70b86 0x53c3dc80190f6a))) (q (q (w 0x7442f7800b0876 0x5c146845f0aaa 0x5444f884d48027 0x87a00cc1d115f6) (w 0x5400980191162 0xcba009c01703a2 0x543db80c716f6 0x155422f8c6b051a)) (q (w 0x203200cc0170026 0xcbc02a826316f6 0x74400a843b0032 0x4c22f855518d6) (w 0x22c43da4019802e 0x74400a8019043e 0x5c009876b051a 0x186c5f387b08027))))) (q (q (q (q (w 0xab4450880b0a9e 0x1fc200ac3330206 0x1fc200bc0131856 0x246a00cc01317aa) (w 0x541268723026a 0x25c441483090b7a 0x643a18159018e 0x1ffc00987f100ce)) (q (w 0x1fc45b687bf002e 0x15d424c40158026 0x560638014802f 0x6609f84a10349) (w 0xaa02ac3070fe5 0x1f9a017c02f00d2 0x4c476406795f6 0xcbc00a40bb802a))) (q (q (w 0x154c45087e88187 0x2ec15f80670be2 0x4c02a80c70186 0x3406e4067802a) (w 0x5414680670026 0x2ee4b88066801b 0xd1c1c4805107d5 0x2abc3db85bf016a)) (q (w 0x1ed423084110aa6 0xa343e18555001a 0x30c0058013018e 0x2e05d80150be2) (w 0x2e00586c900cd 0x1eca006c43d102d 0x12c28d40138066 0x4c3f940158a32)))) (q (q (q (w 0x12e5d8826a8027 0x3ec07b811d023d 0x19e037863e80a3 0x1da037c0011031) (w 0x441540778bc6 0x110410a81c4816b 0x404517882f08fa 0x181c253813d070a)) (q (w 0x3545c987ae8177 0x43e140bb8176 0x200a069c0d50187 0x3543da40e58002) (w 0x1624180898e81e7 0x40615d8b2281ef 0x1f8a081c0011045 0x13c02541118002))) (q (q (w 0x7a40ea404b8592 0xae12d802a809f 0x45e3fb80331019 0x1fe40b807f0e79) (w 0x9aa08ec4a71419 0x3ea08fc253056a 0x2fc54481238082 0x48e09180f4817f)) (q (w 0x200a009c0130fcd 0x49e05a80010066 0x113c1c88427005d 0x17e422d841104ce) (w 0x1ee2017c369044e 0x1eca094c8170072 0xa45be412d8072 0x2fc47784d918ee)))))))) (q (q (q (q (q (q (w 0x5140e684871516 0x82c3494029818e 0x4e423680f501f6 0x8426740bf818e) (w 0x47407d81230b16 0x2fc09c813d135e 0x74c60a40bf818e 0x116c208802f010a)) (q (w 0x216113836901e6 0x18ec05f80130252 0x2fe00580d30016 0x68c0e48bdf0cfd) (w 0x89c59182fd055a 0x1a400d413186d2 0x4c440081410346 0x165404c401b844e))) (q (q (w 0xdd2034c87f16c6 0x16540448643092a 0x16ac319857b0b0a 0xbf411482ad05a2) (w 0x4430a83b31646 0x17ec20889fb00d2 0x1fcc39b87e70346 0x25403f82270036)) (q (w 0x18ca034c0bf0286 0x173c2e087470132 0x68c0e4856507c6 0x89c00085f906d2) (w 0x1fd204cc00b00de 0x2c04c81318002 0x2c05f8069016a 0x4094406984fa)))) (q (q (q (w 0x25403f40998016 0x2fe54180990286 0xe2094c4870279 0x1a209fc00b0002) (w 0x1fa034c0dd1506 0x26415d8381107e 0x1eda03fc0c703d2 0x26541a38023022e)) (q (w 0x9bc0b9817f0252 0x1643214023858e 0x68c442803d0b0a 0x4e425380f501b2) (w 0x8c11381cb038e 0x1fc042807f06d2 0x8e0348101018e 0x30c09b80c71771))) (q (q (w 0x1a4005802301aa 0x1f044c9801a8047 0x68c442858501aa 0x8c05a822706d2) (w 0x6e034800b00fe 0x18ec080812d0015 0x32c0b340238146 0x79c05180230fea)) (q (w 0x8b400d800d00d2 0x9f405f400d8036 0x48c056401b8876 0x31c011c137135e) (w 0xf6408e8692807b 0x26ac4e483bb0d9e 0x4e42368385094e 0x10ec13e80c7185a))))) (q (q (q (q (w 0x317451440599506 0x116c03b85450822 0x16409f87b504ce 0x116c194405986d2) (w 0x1fe09b84f880d3 0x2a0c21d827d08ea 0x3400d8059018e 0x21601c87c280b3)) (q (w 0x164125800b0002 0x166005800d0bfe 0x286404cc0390f6d 0x31c03b826f03e6) (w 0x1de0ba800b0002 0x1dc056c0c70c21 0x6e02c800d0036 0x6c01c80ad0185))) (q (q (w 0x3402c800b0002 0x3fc180808e8037 0xeec33986930d8e 0x26bc4e4846d1356) (w 0x409489f10272 0x2c05a881f0fbe 0x1de016880080b3 0x1f04006800b00b2)) (q (w 0x27c431e40598036 0x2864406812b0b0a 0xb42d981f31002 0x1640ba826d04de) (w 0x31c05a80010f82 0x6c00688170016 0x207c05a80c70046 0x34005801b0fbe)))) (q (q (q (w 0x28c31d812c8037 0x3401e800b0036 0x6c05187ed0f8a 0x2c0518130801b) (w 0x6c116801b001a 0x6e01c87ae801b 0x31c13582ad0c6d 0xf62f185250b9e)) (q (w 0x231c31b82ad04e9 0x10dc21a83bf08f6 0xf42d985b90f7a 0x178c2b985250b9e) (w 0x166063800b0132 0x1a9434686bb0075 0x287c5568483135a 0x23e275827d134a))) (q (q (w 0x31c13e800b00b2 0x14941568bf88147 0x26c2f1857304d6 0x10405185330792) (w 0x4e423980fb0042 0x144c08980c7027e 0x2c0068a830002 0x3740058001010a)) (q (w 0x1642a780988147 0x94c10040598016 0x2dac39a826f0692 0xa402c817b119e) (w 0x14dc21d827d018e 0x34051800b0002 0x16606e827c8053 0x2c00080290109)))))) (q (q (q (q (w 0xa401c8c608053 0x2c05185370002 0x1640414029801a 0x1fb201cc02902a2) (w 0x14dc048408381ba 0x6b401c40858016 0x2c2ff80290626 0x26c5f4890c8053)) (q (w 0xc040ce4039818e 0x161c25a897d0c86 0x1a2c35d80390076 0x26bc32f86570d02) (w 0x31c07d81230042 0x24621d812f0016 0x15cc29285cf14b5 0x14cc04c80a38bc6))) (q (q (w 0x39a056c00b0a62 0x194c35b81490152 0x31c01c867b0d02 0xf745068c228073) (w 0x1b6c307895b02ca 0x8342dd817f03f2 0x19d463b826b086e 0x13ac06382550152)) (q (w 0xe5425a8202817f 0x1b6435d803b0b0e 0x197c32c86570d16 0x48c0108039017e) (w 0x2c06380f501f6 0x26408980a28077 0x257a051c63b0016 0x2c06380450086)))) (q (q (q (w 0x16ac20a87188087 0x161414a810900ea 0x2a14464803507a2 0x19a01ac4eb0226) (w 0x10c01a85890602 0xec09a80a3004a 0x10ec31d80ad0122 0xd621d827d018e)) (q (w 0x4e08a80a50025 0x2c0098a830069 0x231c4fc851e8027 0x10dc240848f12b6) (w 0x146a01ac0a918ee 0x197c2da86970b12 0x266c1fd80350926 0x2a7c54480fb0246))) (q (q (w 0x2c29b80c7023e 0xd60098059025e 0x43454b836f02e1 0x5f45bd8b6b0cea) (w 0x47c01a817b09d6 0x14dc02c80c7153e 0x13a01ac00b0026 0x9d402481c104a6)) (w 0x14dc031817909c2 0x1dc00b018e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089081),(1,262472608248019525745343111176),(2,1842008535035191302),(4,8121024599),(5,983093),(6,8322334773),(7,1148557008570081332),(8,14631420108),(9,626436047848431637397695275048),(10,2231327531125884027896671372673064),(11,1031438677635735697),(12,6510272577),(13,1144053401693741120),(14,125909182316717),(15,68726591070295),(16,3556843525),(17,38387305779781415813324820),(18,6778429445),(19,69825297080373),(20,139096543207477),(21,8560329705974398075012),(22,15101075577),(23,8523409190180356620328),(24,8449315932274064138292),(25,16980385985),(26,5131764103974351973563019943125021),(27,15504023604),(28,30225580699296231055212548),(29,2576173060833839455475849155018757),(30,9335115478367809740850),(31,38387305910391853193617449),(33,56631627259911),(34,4764893191),(35,21103644623547587729727411729937678380),(37,68723033874452),(38,8301827553025110147208),(40,69827377135624),(41,4362559541),(42,136903559970902),(43,70126220906306277052383364),(44,1015915),(52,123709487816849),(53,9150598488686549246072),(54,8389140509),(55,126452293902438),(56,648593671881523241),(57,9150598493086072537208),(58,1139538264174813360),(59,1135013217291935840),(61,1108009217821343894),(63,38387305779781416148893737),(64,563017030409134125),(65,14362312811),(66,2576128494084365762517126026133536),(67,794711),(68,12483674284),(69,68725987041312),(70,122106193731489567057715232),(71,172883549078898631248794484049809181507604),(73,1144053408942792919),(74,572015433302425665),(75,572025876515348512),(76,9372085525502623514688),(77,3689587533561049694212),(78,572025875709927444),(79,8560262145932203843716),(80,1117016417008885846),(82,15100485719),(83,103915527053364),(85,8523620439),(87,76473634987712128990503090),(90,138546921832569),(91,123709958062295),(92,125908578574472),(93,4686036000757250433064),(94,1459221261091119108),(97,105561572974656),(98,544992186538917895),(100,4612136428971216961577),(102,11953940564811603673092),(103,139104865665144),(104,86321663090740),(105,69277353246760),(106,1581096),(107,16979968052),(109,127558450077903),(110,1015895),(111,17114579116),(113,8560302678328850612356),(114,123153759019104),(116,139654957023358),(117,8707912661365283152012),(118,8523409190180356915264),(119,118210855846020),(120,454899300049461268),(121,123151745286184),(123,69827377815599),(126,68726591070261),(129,8456708203),(130,1013431976378736785),(133,8389402711),(135,22542136090629),(136,8456708163),(137,1908776),(138,139103255052384),(139,1026926826234871904),(141,572025879267123266),(144,4612235524109293625421),(145,2147647495),(146,119687567144357779625836585),(147,869264005637546080),(148,8523620381),(149,130857387729111),(152,117656200880214),(153,8449410521610939695156),(157,1139536614907363414),(158,8523620444),(161,477417848747499549),(163,2751701009),(164,1824008431049162756),(165,426024),(166,37782842869974100890427424),(169,1044954974814503047),(177,8302034751047588880529),(190,468429893160738821),(192,3911007016939180884009),(194,10773348923201055662084),(195,10773348927599370608644),(196,67405584405342048977297541),(197,68723436593172),(198,8264686338307594289193),(199,125905692565556),(200,125905155432500),(201,172884213733463819398723349341585698930732),(208,572025876515127325),(212,262463238002862224961614192672),(213,7084346957107567919145),(214,136352327180329),(218,309517049750004482032439181316),(222,37783433318904098818736172),(225,139103523487844),(234,307041168638452088749129302044),(236,572014334193311791),(237,8449622213886458642565),(241,1135030809477980224),(244,29140346839060),(246,1117016417008877632),(259,139104127500494),(265,468400752277356551),(271,138555176222816),(278,16913186940),(288,2039860),(295,4612231009511194042388),(299,76473561164669097807298654),(300,1466420),(308,1026874047126208553),(313,12684795956),(314,4026966021),(318,876630),(336,864759854442143808),(348,68725651234845),(359,722988418703555085364703068164),(361,35738289020960),(367,314474552304838721562902642716),(373,139100905775156),(381,571992889958408224),(387,139104932773974),(399,563017027993190445),(413,3911083585281550499844),(424,139104059891764),(430,8707800048278948495422),(431,1468220762757849094),(447,490947339595644932),(449,16980549684),(450,8523620432),(451,69826370871355),(458,12839492374438441771036),(459,4095636603756207259692),(463,1144032512986611838),(464,15053020595190753755202),(467,11879309377),(468,1581108),(473,8523358256),(477,53332622811168),(478,970583075800442688314964295726),(481,16443547700),(482,314474552821518694062750154812),(487,4686036001857030864941),(488,168797668373350310025923029484727397744660),(500,69827377520690),(503,32038969482774016138862596),(509,17614360195763416514307347751828004868),(510,8389099549),(512,1117016417008582684),(514,134698496884788),(530,1117016417008484368),(533,69827377619015),(534,50581561843732),(544,69827377635407),(561,125351036878888),(562,136905574064343),(566,8523620411),(569,3557031958),(570,35738087759892),(596,32038969482774016139010080),(599,16980074548),(621,2751643665),(623,17114603735),(632,15436906723),(651,314474552710721136029979852844),(703,4685968447862754230310),(710,1648378493358686254),(711,1648386740299874350),(781,15369609392),(789,8523595835),(811,1769950938648330244),(814,1751958533056086060),(815,1823994134176776196),(816,1842008532686258180),(821,68723839295520),(823,68725987065888),(830,3252517),(834,69826370846779),(836,3252519),(839,1769972931565568044),(840,1787960941393371154),(841,1783483730447679532),(843,1819512527466643500),(844,1842030525603495980),(858,3252549),(859,3318085),(863,3318087),(867,14610298737421724516418),(871,32039854998555396720312336),(875,14610384314611744227394),(878,3318109),(905,1783483730917580844),(911,105561505751093),(990,572024229798355023),(1004,1071984270032773325),(1008,69823350931488),(1015,69827377504309),(1040,554003234286264358),(1047,69827377741886),(1053,9076874549041592393878),(1059,69827377725500),(1063,9335115469570778382486),(1077,262470492037476332793191841836),(1082,123709488226324),(1087,16980222140),(1103,8523538497),(1114,69823350833184),(1115,69825498456112),(1152,68726725246996),(1156,1139538264443338916),(1157,37386952409108),(1158,3557179428),(1166,53332622442525),(1170,1013406683718885509),(1184,69827377684545),(1188,123709756735703),(1190,68724979900436),(1194,118761685827731),(1195,1117010915222388856),(1197,314470321470415540720478142508),(1198,1044958823105200264),(1199,544992186539229222),(1205,896273507364388902),(1208,1040471),(1219,68726456885325),(1223,69827377872958),(1234,69825498669088),(1236,14905446628855839596585),(1239,262163),(1242,131400163344478),(1243,1139544861982810300),(1246,307041168527758110209454997532),(1248,1040450275608494216),(1252,218257487634464),(1258,262462633392378466706752110620),(1261,69827176046639),(1263,69825296998447),(1266,468430992672219143),(1272,1144052852139499615),(1279,1139514613868953628),(1290,68725651284027),(1291,2751725573),(1297,69825297129531),(1303,69827377872990),(1310,562985690569449504),(1311,8389279773),(1313,3837386693622905561120),(1320,53332622712861),(1323,122604070322238),(1333,15101255887),(1345,548917),(1346,2150185501824502583400235148558340),(1352,15101313239),(1353,123709957578897),(1354,35736879530001),(1362,8560329705424709935237),(1370,35738288988177),(1377,53330676531248),(1398,53330676531260),(1403,968378385436033174),(1405,68725986828341),(1411,468430988847120391),(1414,88859885128367218314510342),(1425,8523358268),(1431,1324083581899038729),(1432,1013431976446263329),(1456,1008926177124515936),(1461,454892702778335252),(1462,5839003668),(1471,1139548160517775548),(1483,4563894325),(1487,136349911810069),(1500,292763115857379348),(1502,562985691710447648),(1527,139648446742549),(1533,1008911878170869847),(1536,35736074240020),(1537,9408956494009484279928),(1543,309517049787010571166598676524),(1548,722987208486467894123423760388),(1556,136902083084340),(1582,123709958062285),(1597,21441953300487),(1598,222655533981702),(1605,5838807057),(1608,9076811514592278274198),(1614,66527366406185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x10b45cb86b70179 0x12606381d50d2e 0x14dc583809b1219 0x15fa027c00b018e) (w 0x14dc2c481990602 0x153c2b9803c80cf 0x5d402482530132 0xec033863b009e)) (q (w 0x4c0058059006a 0x9bc12983d0807b 0xd401e817b16d6 0x14dc03380c700b2) (w 0x18ec00d800b0026 0x49c06140138016 0xeca009c00b0026 0x6e07d8061046e))) (q (q (w 0x54586858706bd 0x1a7409b801a806b 0x6e13e84750d1e 0x1144f28c7b0a39) (w 0x30642db82550cbe 0x1a5c32e867b0036 0xeca00dc47504fa 0xd200dc01b03d2)) (q (w 0x1a3c34386970d7e 0xf60ec83b2806b 0x13ac02180f10069 0xf406380530036) (w 0x4c21d827d0037 0x6a01ac00d0052 0xd40418115014a 0x3401480130016)))) (q (q (q (w 0x840208038806b 0xe606380f501f6 0xa4009803d826e 0x3400580350a66) (w 0x4c18985ff035a 0x2c00680291506 0x1bec1ca858e806b 0x1a6400a81490dba)) (q (w 0x940218a430d2e 0xe45dc853309d6 0x40c5418143026e 0x4c063800b08ea) (w 0x200c0348726802b 0x40748747152a 0x31c0818143002a 0xa40098a83006a))) (q (q (w 0x252009c00b001a 0x14cc04740158fbe 0x2ac06381390072 0x4c3ef800b001a) (w 0x664410863c804b 0x5d402440298b12 0xf445424035809e 0x9c01480350086)) (q (w 0x4a431d803b13e2 0x31c3ef881f0a6e 0x2a406640278016 0x52432f817b0906) (w 0x23404281230d6e 0x9c0a88473142e 0x1f7c00680c7004a 0x2a012c013103e))))) (q (q (q (q (w 0xf2013c7c100ee 0x1f7c013801b0a66 0x6e00580dd103e 0x6c01181e30015) (w 0x340128801018e 0x2d4009881f0fbe 0x2ec006c00b0026 0x6e00087468027)) (q (w 0x2bec005801301a5 0x35438f4013801a 0x174002401f803e 0xc1d086cf013a) (w 0x11b40458489008e 0x4e409e84a7070a 0x9f430387bd1506 0x2c069800d0026))) (q (q (w 0x3400f800d15f6 0x1f9c05087b2800b 0x1ee401787b28027 0x2c079801f805a) (w 0x257c0c24023800a 0xe441a383591216 0x16c0108b2f12ba 0x2c06384110226)) (q (w 0x1a4c33e868900a2 0x4c07b845b0316 0x8c07980c70096 0x14006800b0bfe) (w 0x30c01680e48043 0x9f4002800b0042 0x2c05280f28043 0x32002c0050042)))) (q (q (q (w 0xc82010c0050fde 0x3d4025827507de 0x40c0888137057e 0x1406380210047) (w 0x1eca002c00d0016 0x3b43dc4021805a 0x147a012c5370a72 0x6d4607842b0b0e)) (q (w 0x27043dc80f707f6 0x14402d806300be 0x12c541845b004a 0x104400580c70316) (w 0x8413e800b005a 0x3400580050fde 0x1b3c0328002804b 0x31c127800a8007))) (q (q (w 0x256c09587f8804f 0xfc51740298b0a 0x11fc2468029131e 0x12c0c587f70192) (w 0x2a0c3f380c7004e 0x1104001402784fa 0x129c1c2848908fa 0x2a0c13e8027027a)) (q (w 0x25c40068025000a 0x16011800a8007 0x2c002802d0185 0x16001800d018e) (w 0x394005810301f9 0xc006800b000a 0xea2002c14b0007 0xc120400b8006)))))) (q (q (q (q (q (w 0x2dfc1568aec801b 0x8e2b989090b9e 0x152012c0030061 0xc139402781ba) (w 0xbe00183828053 0x962018c0030785 0xc0c340358006 0xee001818e8073)) (q (w 0xbaa01ec0030321 0xc202403f8006 0x10e00180a68083 0x26f2022c0030d21) (w 0xc13440478006 0x12e00184628093 0xb3a027c0031851 0xc4ff40518006))) (q (q (w 0x15600189d480a7 0x35a02ec003095d 0xc01b40618006 0x18e00182de806f) (w 0xd42033c00301a1 0xc00740698006 0x1de001818c801f 0xe5a001c0030265)) (q (w 0x20bc4c782b30586 0x19ac03f4083878a 0x181c17e8137063e 0x22e10f8826810b) (w 0x9e1168027019d 0x1fc2046c0e50ffd 0x30c3df408f8262 0x10045cf894c8123)))) (q (q (q (w 0x2663f8841b004e 0x200204dc10b0ffd 0x29440234015802a 0x169a023c4a708da) (w 0xedc5b084030a9e 0x1fe42c386c6813b 0x161425689b7013a 0x1fc2b983871446)) (q (w 0x11c3e487191392 0xab4114822f002a 0xbf43f083b3156a 0xbec21d827d0062) (w 0x560028137006e 0x197c241841f0199 0x27635b8c7d0292 0x27433e805f00a1))) (q (q (w 0x13cc11789a90d26 0x14621d827d000a 0x26a4028819b0139 0x10ec13e800509e6) (w 0xe7c111883a80a3 0xec01e85a70112 0x1c9c14a8023082a 0x8bc11a80510e26)) (q (w 0x1401a82290456 0x15cc21d827d0bfa 0x19c01240238a9e 0x65c3938af7073e) (w 0x6c0e081bb00ca 0x60417982c103de 0x27240118ac3064e 0x14dc088827d006a))))) (q (q (q (q (w 0xdc50b843b00de 0x2d409b80050002 0x20a2011c015011a 0x8c007c827001e) (w 0x24940714015802a 0xac424a874502c6 0x8a403f87251446 0x22d43f082d3156a)) (q (w 0x10ec13e813705fa 0x153c22d80050fbe 0x18141ae40238822 0x8c31d80928077) (w 0x24c05a4023802a 0x3c01180150002 0x1234066400f8046 0x31f432f8149083e))) (q (q (w 0xc54041401589e6 0x1a5c00a8b070426 0x1a4c33e80390d6a 0x6f450b843b04fa) (w 0x25c51e860709e6 0x56002813705f6 0x1e003804507d1 0x28f417d8693002a)) (q (w 0x9f40028137012e 0x1f444e440158876 0xbec34980150a6e 0x4dc04b8037147a) (w 0x5621d827d000a 0x272433581250649 0x444011ca3d0952 0x1409b843b04fa)))) (q (q (q (w 0x145a00ac00f002a 0x20543ed8137177a 0x141178015006e 0x1201cc00f091a) (w 0x211c15986931392 0x4dc115822f0072 0x3c3ed843b04fa 0x1b5a01cc015000a)) (q (w 0xe4192403d9392 0x6a201cc2fd026e 0x4dc2428a15045e 0x1ffc3ed843b04fa) (w 0x53400a8005001e 0x10ec13e8137000a 0x3e00a87db001e 0xd40598003173d))) (q (q (w 0x20a426f800e8007 0x3e00680150072 0xdc40c8c9d1051 0x2543f34015800a) (w 0x16444f87c50276 0x21201cc00f045a 0x3c3e2800504fa 0x37a01cc0391282)) (q (w 0x400e861b1806 0x5c2cc81aa803b 0x1406f8c030fb2 0x74000854f0822) (w 0x740018b6c803b 0x404387ff0132 0xc4c01c808f002a 0x95a001c00d001e))))))) (q (q (q (q (q (q (w 0x272439886c70b0e 0x26942b9891d0776 0x1ed43e084a70272 0x1400180310f5e) (w 0x2c00180370f72 0x46c3da400f84fa 0xc007800b0f5e 0x2c3df400f84fa)) (q (w 0x5c0a98070802b 0x1ec648834f0172 0x142a7845b0822 0x153c06d81db0bfa) (w 0x19c0128710802f 0x5c06c809f09b6 0x116c2a780050006 0xb341bf40178822))) (q (q (w 0x43c24889010872 0x1cc406083fd025e 0x2c04987c1002e 0x1431d800309e6) (w 0x7617f8684802f 0x5400180170041 0x1ee2007c003001e 0xdc00485370016)) (q (w 0x9a00bc003000a 0x3c21d80170136 0x5c00581ec802f 0x3e001800f0876) (w 0x3c001800b0121 0x1240024003801a 0x11a00bc7b5001f 0x22dc59189df03d6)))) (q (q (q (w 0x9f425381370cde 0xbf4169807e8043 0x1f24013ca23004b 0xd7c4af4031826e) (w 0x140c33081af0d82 0x16341a484eb018a 0x12b437a86c7003a 0x26bc4e48025096a)) (q (w 0x9617d8a170766 0x1f243fb827d0062 0x8409b800500ee 0x5e00180170006) (w 0xc00b800f0ffd 0x374007c00d0016 0xbf424f882e802f 0x5c00782a1001e))) (q (q (w 0x70c40640178016 0x5c5fd40218006 0x1d2007c00b001e 0x1fa40078113074e) (w 0x125401340178006 0x1f3422d8017016e 0xc3f4800f100e 0xc6001804a802f)) (q (w 0x45c3db8137002d 0xc406800f0996 0x5c21d8020802f 0x860428030802f) (w 0x82018c00b0f6d 0xc00b88070f9a 0x18c200bc0030062 0x21aa010c02f0076))))) (q (q (q (q (w 0xf8425680830242 0x22d44c7882f13b6 0x181c040809705fa 0x15a40104031802e) (w 0x4dc01280268043 0x1f7c01084fe804b 0xab40128337067a 0xbf41d98b230452)) (q (w 0x9f40078411000a 0x14e40024021802e 0x1a4a010c0170042 0x19ac01889db000e) (w 0x181c04081370766 0x17540154007802e 0x2a941b4805712aa 0x96208845b0a8a))) (q (q (w 0x9e010827d000d 0x14c43f8a6b0021 0x26d2015c45b1292 0x18bc2d48605092a) (w 0x2a440308579047e 0x51c43a87110022 0x10444a4802b0182 0x1f04017800f08b6)) (q (w 0xb40074011800a 0x9c00580108057 0x1254598803c8023 0x64c00e862b0b0e) (w 0xf3c4c3800f08fe 0x66c4b5401d89d6 0x125420c833b089e 0x263c41785bb0b0e)))) (q (q (q (w 0x18a403180550532 0x261c30380f7003a 0x9f4275817d079e 0x3c22d85fd0f5e) (w 0xae420e8192803b 0xf3c00e8491147e 0x104401287b909d6 0x1ebc4c3827d001e)) (q (w 0x5c0088027000a 0x14e400f40118056 0x3c01380110a66 0x1fb40034011802e) (w 0x1e00887b30042 0x4400383130025 0x1e2ff800f0996 0xfc43f80731521))) (q (q (w 0x4e02787be8023 0x2c4075807901dd 0x41c224802900ea 0x18402e884f047e) (w 0x1ec43f8c5d0af2 0x17f401a845b1292 0x2a440c48072802f 0x440ae801712ae)) (q (w 0x119422d841109ce 0xc4c265808b0082 0xcc0094011801e 0x132c003808b0022) (w 0xc1c3f84011801e 0x3c265808b0022 0x2ad43914011800e 0x295c17e800f020a)))))) (q (q (q (q (w 0x1efa009c60705fa 0x14007801300d6 0x52009c0070022 0x4c3a1812f0342) (w 0x460068011000e 0x44003800d0fe1 0x1c052800e800f 0x2c44f87be801f)) (q (w 0x1e0068007001e 0x124046400f877a 0x460028003000e 0x20a440785390012) (w 0x4e0018005000e 0xbc03480af040d 0x54011882a802b 0x26bc32b800f07a6))) (q (q (w 0x17f401a87e31046 0x31427584f1142e 0x9409b88191486 0x1440785390012) (w 0x2d2007c003000e 0x1b406c8727002e 0x2fbc00d8c01152a 0x4c0028007001e)) (q (w 0x20a429c8009011e 0x1c002880f0f86 0x643df40038006 0xc00087ff0022) (w 0x2426f80028013 0x166458004801f 0x13408c823f0085 0x3d403e805b0166)))) (q (w 0x55c5498c0301f2 0x38409b8005084a 0x2640038001011e 0x43df8009001e) (w 0x5800d0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h42 h44 h58 h59 h64 h91 h92 h100 h110 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755209 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4139,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),Z2046,(R u92 Z3094 92)⟩,⟨(R Z296 u69 69),(R u91 Z1384 91),(R u42 Z2336 42),Z3495⟩,⟨Z650,(R u15 Z1573 15),(R (R Z2563 u58 58) u178 178),Z3868⟩,⟨Z903,(R u100 Z1854 100),Z2797,Z4020⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4159,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1168 85),(R u57 Z2076 57),Z3158⟩,⟨Z406,(R u85 Z1475 85),(R u15 Z2389 15),Z3555⟩,⟨(R u15 Z734 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2627,Z3913⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),Z2858,Z4042⟩⟩,⟨⟨(R u1 Z90 1),Z1220,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u42 (R u12 Z472 12) 42),Z1514,Z2420,Z3651⟩,⟨(R u12 Z788 12),(R u101 (R u65 Z1698 65) 101),Z2677,Z3956⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1911 37),(R u121 Z2932 121),Z4077⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1280 121),(R u100 Z2266 100),Z3327⟩,⟨(R u15 (R u12 Z519 12) 15),Z1540,(R (R Z2484 u110 110) u128 128),Z3756⟩,⟨Z830,(R Z1788 u36 36),(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),(R u121 Z2976 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4143,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1130 21),(R u100 Z2050 100),(R u57 Z3111 57)⟩,⟨Z333,(R u92 (R u91 Z1424 91) 92),Z2343,Z3501⟩,⟨(R (R Z670 u69 69) u79 79),(R u91 Z1586 91),Z2589,Z3898⟩,⟨Z921,(R u100 Z1865 100),Z2824,Z4026⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4166,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z421 1),(R u85 Z1493 85),Z2394,Z3598⟩,⟨(R (R u15 Z748 15) u143 143),(R u92 Z1637 92),Z2641,Z3941⟩,⟨(R u91 Z982 91),(R u101 Z1892 101),(R (R u120 Z2909 120) u128 128),Z4047⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1226 120),Z2207,(R Z3259 u128 128)⟩,⟨(R u42 Z477 42),Z1518,(R Z2434 u79 79),Z3666⟩,⟨Z792,(R u42 Z1729 42),(R u100 Z2681 100),Z3981⟩,⟨(R u21 Z1046 21),(R u101 Z1934 101),(R u121 Z2936 121),Z4085⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3359⟩,⟨(R u91 Z558 91),Z1544,Z2488,Z3811⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1799 100),Z2753,Z4004⟩,⟨(R u21 Z1077 21),(R u101 Z1987 101),(R Z2998 u106 106),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),(R u120 (R u100 Z2054 100) 120),Z3129⟩,⟨Z353,(R u92 Z1431 92),(R u42 Z2348 42),Z3519⟩,⟨Z689,(R Z1603 u79 79),Z2593,Z3903⟩,⟨Z929,(R u100 Z1869 100),(R u120 Z2837 120),Z4031⟩⟩,⟨⟨(R u65 Z65 65),Z1194,(R u42 Z2135 42),(R Z3206 u128 128)⟩,⟨Z455,Z1503,(R u15 Z2400 15),Z3613⟩,⟨(R u15 Z780 15),(R u92 Z1649 92),Z2647,Z3946⟩,⟨Z992,(R u101 Z1898 101),(R u57 Z2924 57),Z4066⟩⟩,⟨⟨(R u65 Z118 65),Z1235,Z2218,Z3263⟩,⟨Z502,Z1524,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u12 Z796 12),(R u100 Z1751 100),(R u120 Z2686 120),Z3987⟩,⟨(R u21 Z1053 21),(R Z1957 u110 110),(R u121 Z2940 121),Z4089⟩⟩,⟨⟨(R Z188 u76 76),(R u92 Z1325 92),(R Z2299 u173 173),Z3385⟩,⟨(R u12 Z576 12),Z1551,Z2537,Z3818⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,(R Z2777 u56 56),Z4011⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),(R u121 (R u91 Z3029 91) 121),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),Z2064,(R u121 Z3143 121)⟩,⟨Z396,(R u21 Z1452 21),Z2385,Z3525⟩,⟨(R Z723 u110 110),Z1614,(R (R Z2615 u59 59) u179 179),Z3909⟩,⟨Z943,(R u37 Z1875 37),(R u120 Z2841 120),Z4036⟩⟩,⟨⟨(R u65 Z71 65),(R Z1206 u56 56),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R Z3210 u110 110) u128 128)⟩,⟨(R u42 (R u12 Z463 12) 42),Z1510,Z2411,Z3641⟩,⟨(R u15 (R u12 Z784 12) 15),(R u37 (R u1 Z1672 1) 37),Z2662,Z3952⟩,⟨Z1008,(R u37 Z1906 37),(R u57 Z2928 57),Z4072⟩⟩,⟨⟨(R u65 Z130 65),(R u121 (R u91 Z1265 91) 121),Z2222,Z3321⟩,⟨Z512,Z1532,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3745⟩,⟨Z819,Z1765,(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨(R u85 Z1061 85),(R u37 Z1961 37),(R u121 Z2944 121),Z4093⟩⟩,⟨⟨Z286,Z1339,(R Z2325 u110 110),Z3449⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u15 Z1561 15),Z2553,Z3824⟩,⟨Z897,(R u100 Z1848 100),(R u120 Z2793 120),Z4015⟩,⟨(R u85 Z1106 85),(R (R Z2034 u36 36) u56 56),(R u121 Z3039 121),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4140,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),(R u120 Z2047 120),(R Z3099 u128 128)⟩,⟨Z300,(R u91 Z1393 91),(R u42 Z2340 42),Z3496⟩,⟨Z651,(R u91 Z1580 91),(R (R Z2565 u58 58) u178 178),Z3871⟩,⟨Z904,(R u100 Z1855 100),Z2804,Z4021⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),(R u57 Z2080 57),Z3178⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),Z2390,Z3557⟩,⟨(R u15 Z743 15),(R (R Z1630 u64 64) u160 160),Z2630,Z3915⟩,⟨(R u91 Z971 91),(R u101 Z1889 101),(R (R u120 Z2906 120) u128 128),Z4043⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1221 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z473 12),Z1515,Z2425,Z3661⟩,⟨(R u12 Z789 12),(R u101 (R u65 Z1703 65) 101),(R u120 Z2678 120),Z3958⟩,⟨(R u92 Z1026 92),(R u37 Z1912 37),(R u121 Z2933 121),Z4078⟩⟩,⟨⟨(R u12 Z155 12),Z1288,(R (R Z2272 u76 76) u106 106),Z3328⟩,⟨(R u12 Z521 12),Z1541,(R (R Z2485 u110 110) u128 128),Z3769⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1796 100),(R u101 (R u85 Z2742 85) 101),Z4001⟩,⟨(R u85 Z1069 85),(R u37 Z1973 37),(R u121 Z2977 121),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4145,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),(R u120 Z2051 120),(R u57 Z3112 57)⟩,⟨Z336,(R u92 (R u91 Z1425 91) 92),Z2345,Z3505⟩,⟨Z671,Z1588,Z2590,Z3899⟩,⟨Z922,(R u100 Z1866 100),Z2826,Z4027⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4167,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1187,(R Z2112 u106 106),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u65 Z434 65),Z1496,(R u15 Z2395 15),Z3599⟩,⟨(R (R u15 Z749 15) u143 143),(R u92 Z1638 92),Z2642,Z3942⟩,⟨Z985,(R u101 Z1894 101),(R (R u120 Z2910 120) u128 128),Z4048⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1227 120),Z2209,(R Z3260 u128 128)⟩,⟨(R u42 Z478 42),Z1519,Z2435,Z3668⟩,⟨Z793,(R u42 Z1732 42),(R u100 Z2683 100),Z3982⟩,⟨(R u21 Z1048 21),(R u101 Z1937 101),(R u121 Z2937 121),Z4086⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3373⟩,⟨(R (R Z560 u76 76) u79 79),Z1545,(R u57 Z2490 57),Z3813⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1800 100),Z2770,Z4006⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),(R u121 Z3026 121),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),(R u100 Z2055 100),(R u121 Z3132 121)⟩,⟨Z359,(R u92 (R Z1446 u76 76) 92),Z2353,Z3521⟩,⟨(R Z697 u142 142),Z1606,Z2594,Z3904⟩,⟨Z930,(R u100 Z1870 100),(R u120 Z2838 120),Z4032⟩⟩,⟨⟨(R u65 Z67 65),Z1196,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R Z3207 u110 110) u128 128)⟩,⟨Z459,Z1504,(R u15 Z2401 15),Z3632⟩,⟨(R u15 Z781 15),(R Z1656 u128 128),Z2649,Z3947⟩,⟨Z995,(R u101 Z1901 101),(R u57 Z2925 57),Z4069⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1242 57),Z2219,Z3317⟩,⟨(R (R Z508 u76 76) u106 106),Z1525,(R (R Z2457 u44 44) u176 176),Z3691⟩,⟨Z797,(R u100 Z1754 100),(R u100 Z2687 100),Z3988⟩,⟨(R u21 Z1057 21),Z1958,(R u121 Z2941 121),Z4090⟩⟩,⟨⟨(R Z270 u5 5),(R u92 Z1326 92),(R u101 Z2313 101),Z3445⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1553,Z2541,Z3820⟩,⟨Z883,Z1817,(R u120 Z2790 120),Z4012⟩,⟨(R u21 Z1085 21),Z2011,(R u121 Z3036 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4156,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),(R u57 (R u42 Z2067 42) 57),(R u121 Z3144 121)⟩,⟨Z402,(R u21 Z1455 21),(R u15 Z2386 15),Z3545⟩,⟨(R u15 Z727 15),Z1620,(R (R Z2616 u59 59) u179 179),Z3910⟩,⟨Z946,(R u37 Z1876 37),(R u120 Z2842 120),Z4037⟩⟩,⟨⟨Z87,(R u120 Z1215 120),Z2170,Z3211⟩,⟨(R u42 Z469 42),Z1511,Z2413,Z3644⟩,⟨(R u15 Z785 15),(R u37 (R u1 Z1677 1) 37),(R u120 Z2674 120),Z3953⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1907 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4073⟩⟩,⟨⟨Z141,(R u121 Z1271 121),(R u100 Z2254 100),Z3322⟩,⟨(R u15 (R u12 Z513 12) 15),Z1533,Z2468,Z3746⟩,⟨Z823,Z1782,(R u37 (R u21 Z2716 21) 37),Z3997⟩,⟨(R u85 Z1062 85),(R u37 Z1962 37),(R u121 Z2945 121),Z4097⟩⟩,⟨⟨Z287,(R u92 (R u91 Z1372 91) 92),(R u42 Z2330 42),Z3488⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1562,Z2557,Z3825⟩,⟨Z898,(R u100 Z1849 100),(R u120 Z2794 120),Z4016⟩,⟨(R u85 Z1107 85),(R u100 Z2042 100),(R u121 (R u91 Z3040 91) 121),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4141,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1128,(R u100 Z2048 100),Z3105⟩,⟨(R u15 Z305 15),(R u92 (R u91 Z1421 91) 92),(R u42 Z2341 42),Z3498⟩,⟨Z654,Z1583,(R (R Z2567 u58 58) u178 178),Z3872⟩,⟨Z906,(R u100 Z1857 100),Z2806,Z4024⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4161,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),(R u85 Z1487 85),(R u15 Z2391 15),Z3559⟩,⟨(R (R u15 Z745 15) u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2636,Z3916⟩,⟨(R u91 Z979 91),(R u101 Z1890 101),(R (R u120 Z2907 120) u128 128),Z4044⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1223 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3257⟩,⟨(R u42 (R u12 Z474 12) 42),Z1516,(R Z2430 u79 79),Z3663⟩,⟨(R u12 Z790 12),(R u101 (R u65 Z1704 65) 101),(R u120 (R u100 Z2679 100) 120),Z3959⟩,⟨Z1038,(R u37 Z1913 37),(R u121 Z2934 121),Z4083⟩⟩,⟨⟨(R u12 Z158 12),Z1293,Z2276,Z3351⟩,⟨(R u15 Z530 15),Z1542,(R Z2486 u128 128),Z3773⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1797 100),(R u101 (R u85 Z2745 85) 101),Z4002⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u121 Z2979 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1132 21),Z2052,(R u57 Z3117 57)⟩,⟨(R (R Z348 u69 69) u79 79),(R u92 (R u91 Z1427 91) 92),(R u42 Z2346 42),Z3506⟩,⟨Z684,(R u91 Z1592 91),Z2591,Z3900⟩,⟨Z924,(R u100 Z1867 100),(R Z2829 u56 56),Z4028⟩⟩,⟨⟨(R u65 Z62 65),Z1190,(R u42 Z2122 42),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1500,(R u15 Z2398 15),Z3602⟩,⟨Z777,(R u92 Z1643 92),Z2644,Z3943⟩,⟨Z989,(R u101 Z1895 101),(R (R u120 Z2911 120) u128 128),Z4049⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1228 120),Z2214,(R Z3261 u128 128)⟩,⟨(R u42 Z479 42),Z1520,Z2437,Z3670⟩,⟨(R u12 Z794 12),(R Z1735 u36 36),(R u120 Z2684 120),Z3983⟩,⟨(R u21 Z1049 21),(R u101 Z1938 101),(R u121 Z2938 121),Z4087⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3380⟩,⟨(R u12 Z566 12),Z1546,Z2511,Z3816⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1801 100),Z2771,Z4007⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),(R u121 Z3027 121),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4151,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1144 21),(R u120 (R u100 Z2056 100) 120),(R u121 Z3137 121)⟩,⟨Z369,Z1447,Z2382,Z3522⟩,⟨(R Z719 u110 110),Z1608,Z2600,Z3905⟩,⟨Z932,(R u37 Z1873 37),(R u120 Z2839 120),Z4033⟩⟩,⟨⟨(R u65 Z68 65),Z1199,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R Z3208 u110 110) u128 128)⟩,⟨(R u12 Z460 12),Z1506,(R u15 Z2402 15),Z3635⟩,⟨(R u15 (R u12 Z782 12) 15),Z1659,Z2651,Z3948⟩,⟨Z1001,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z4070⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),Z2220,Z3318⟩,⟨(R (R Z509 u76 76) u106 106),Z1529,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694⟩,⟨Z817,Z1757,(R u120 (R u100 Z2690 100) 120),Z3989⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R u121 Z2942 121),Z4091⟩⟩,⟨⟨(R Z272 u5 5),(R u92 Z1328 92),(R u101 Z2317 101),Z3446⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u15 Z1556 15),Z2547,Z3821⟩,⟨Z894,(R u100 Z1845 100),(R u120 Z2791 120),Z4013⟩,⟨(R u85 Z1103 85),Z2020,(R u121 Z3037 121),Z4132⟩⟩⟩,⟨⟨⟨⟨Z35,Z4157,Z35,Z35⟩,(R u85 Z1166 85),(R u57 (R u42 Z2070 42) 57),(R u121 Z3150 121)⟩,⟨Z404,(R u21 Z1456 21),Z2387,Z3546⟩,⟨(R u15 Z730 15),(R (R Z1627 u28 28) u160 160),(R (R Z2618 u59 59) u179 179),Z3911⟩,⟨(R Z957 u27 27),(R u37 Z1879 37),Z2849,Z4040⟩⟩,⟨⟨Z88,(R u120 Z1217 120),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z470 12),Z1512,Z2414,Z3645⟩,⟨(R u15 Z786 15),(R u37 (R u1 Z1678 1) 37),Z2675,Z3954⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1908 37),(R u121 Z2930 121),Z4074⟩⟩,⟨⟨(R u12 Z146 12),(R u121 (R u91 Z1274 91) 121),Z2255,Z3323⟩,⟨(R u12 Z516 12),Z1536,(R (R Z2482 u110 110) u128 128),Z3747⟩,⟨(R (R Z824 u76 76) u79 79),Z1785,(R u37 (R u21 Z2719 21) 37),Z3998⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),(R u121 Z2973 121),Z4098⟩⟩,⟨⟨Z288,(R u92 (R u91 Z1373 91) 92),Z2332,Z3491⟩,⟨Z618,(R u15 Z1563 15),Z2560,Z3854⟩,⟨Z899,(R u100 Z1850 100),(R u120 Z2795 120),Z4017⟩,⟨(R u85 Z1108 85),(R u120 (R u100 Z2043 100) 120),(R u121 (R u91 Z3041 91) 121),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4142,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1129,(R u120 (R u100 Z2049 100) 120),(R u57 Z3106 57)⟩,⟨(R Z323 u5 5),(R u92 (R u91 Z1422 91) 92),(R u42 Z2342 42),Z3500⟩,⟨(R (R Z668 u69 69) u79 79),(R u91 Z1584 91),Z2588,Z3896⟩,⟨Z908,(R u100 Z1861 100),Z2823,Z4025⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4165,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1180,(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R u85 Z1490 85),(R u15 Z2392 15),Z3560⟩,⟨(R (R u15 Z746 15) u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2639,Z3917⟩,⟨(R u91 Z980 91),(R u101 Z1891 101),(R u120 Z2908 120),Z4045⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1224 120),Z2201,(R Z3258 u128 128)⟩,⟨(R u42 (R u12 Z475 12) 42),Z1517,(R Z2432 u79 79),Z3665⟩,⟨Z791,Z1712,(R u120 Z2680 120),Z3960⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),(R u121 Z2935 121),Z4084⟩⟩,⟨⟨(R Z164 u36 36),Z1305,(R u37 Z2278 37),Z3353⟩,⟨(R u91 Z554 91),Z1543,(R (R Z2487 u110 110) u128 128),Z3810⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1798 100),(R u101 (R u85 Z2746 85) 101),Z4003⟩,⟨Z1076,(R u101 Z1986 101),(R u121 Z2981 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R u120 Z2053 120),(R u57 Z3118 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R u92 (R u91 Z1429 91) 92),(R u42 Z2347 42),Z3517⟩,⟨Z687,(R u91 Z1597 91),Z2592,Z3901⟩,⟨Z927,(R u100 Z1868 100),(R Z2830 u56 56),Z4029⟩⟩,⟨⟨(R u65 Z64 65),Z1193,(R u42 Z2124 42),(R (R Z3205 u110 110) u128 128)⟩,⟨(R u65 Z450 65),Z1501,Z2399,Z3604⟩,⟨(R u15 (R u12 Z778 12) 15),Z1646,Z2645,Z3944⟩,⟨Z990,(R u101 Z1896 101),(R u57 Z2923 57),Z4065⟩⟩,⟨⟨(R u65 Z117 65),Z1229,Z2217,(R Z3262 u128 128)⟩,⟨Z491,Z1521,Z2439,Z3689⟩,⟨(R u12 Z795 12),(R u100 Z1750 100),(R u120 (R u100 Z2685 100) 120),Z3984⟩,⟨(R u21 Z1052 21),(R u101 Z1941 101),(R u121 Z2939 121),Z4088⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3384⟩,⟨(R u12 Z567 12),Z1547,(R u121 Z2516 121),Z3817⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R Z2776 u56 56),Z4008⟩,⟨(R u21 Z1081 21),(R u101 Z1998 101),(R u121 Z3028 121),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),(R u120 Z2057 120),(R u121 Z3138 121)⟩,⟨(R Z375 u136 136),(R u21 Z1449 21),Z2383,Z3524⟩,⟨(R Z722 u110 110),Z1609,Z2610,Z3908⟩,⟨Z936,(R u37 Z1874 37),(R u120 Z2840 120),Z4035⟩⟩,⟨⟨(R u65 Z70 65),(R Z1205 u56 56),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R Z3209 u110 110)⟩,⟨(R u12 Z462 12),Z1507,Z2409,Z3639⟩,⟨(R u15 (R u12 Z783 12) 15),(R u37 (R u1 Z1666 1) 37),Z2656,Z3951⟩,⟨Z1002,Z1905,(R u57 Z2927 57),Z4071⟩⟩,⟨⟨(R u65 Z129 65),(R Z1256 u27 27),Z2221,Z3319⟩,⟨(R (R Z511 u76 76) u106 106),Z1530,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨Z818,(R Z1763 u106 106),(R u120 (R u100 Z2692 100) 120),Z3991⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),(R u121 Z2943 121),Z4092⟩⟩,⟨⟨Z284,(R u92 Z1329 92),(R u101 Z2320 101),Z3447⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1557,Z2551,Z3823⟩,⟨Z896,(R u100 Z1847 100),(R u120 Z2792 120),Z4014⟩,⟨(R u85 Z1104 85),Z2026,(R u121 (R u91 Z3038 91) 121),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4158,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1167 85),(R u57 (R u42 Z2074 42) 57),Z3155⟩,⟨Z405,(R u21 Z1458 21),Z2388,Z3553⟩,⟨(R u15 Z731 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3912⟩,⟨(R Z962 u27 27),(R u37 Z1880 37),Z2850,Z4041⟩⟩,⟨⟨(R u1 Z89 1),(R u120 Z1218 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z471 12),Z1513,Z2416,Z3649⟩,⟨(R u15 Z787 15),(R u101 (R u65 Z1692 65) 101),(R u100 Z2676 100),Z3955⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1910 37),(R u121 Z2931 121),Z4076⟩⟩,⟨⟨(R u12 Z149 12),(R u121 (R u91 Z1277 91) 121),(R u100 Z2257 100),Z3325⟩,⟨(R u15 (R u12 Z517 12) 15),Z1539,(R Z2483 u110 110),Z3749⟩,⟨(R (R Z828 u76 76) u79 79),(R Z1787 u36 36),(R u37 (R u21 Z2720 21) 37),Z3999⟩,⟨(R u85 Z1065 85),(R u37 Z1970 37),(R u121 Z2974 121),Z4099⟩⟩,⟨⟨Z292,(R u92 (R u91 Z1375 91) 92),(R u42 Z2335 42),Z3493⟩,⟨(R Z643 u5 5),(R u15 Z1569 15),(R (R Z2562 u58 58) u178 178),Z3866⟩,⟨Z901,(R u100 Z1852 100),Z2796,Z4019⟩,⟨(R u85 Z1109 85),(R u120 Z2045 120),Z3052,Z4138⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
