import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2696165 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094042157) (lf 1531274456545771540) (lf 3342663)) (node (lf 112161729912964) (lf 1499191) (lf 53332555735073) (lf 3539313)) (node (lf 87421443301511) (lf 35738356260897) (lf 7449976881) (lf 126454441230366)) (node (lf 123705863954585) (lf 647245) (lf 3383707) (lf 123705863954585))) (node (node (lf 10000375941) (lf 91277957943850287122137102) (lf 122609976631495) (lf 3391829)) (node (lf 1812111379) (lf 12685107355) (lf 1876069) (lf 3383707)) (node (lf 7896026205551422750854) (lf 55530505183301) (lf 1859795) (lf 109963377180726)) (node (lf 10773348923201055662084) (lf 8707854109071898083468) (lf 3359007) (lf 10773348923201055662084))) (node (node (lf 11208302727) (lf 4362477609) (lf 14698569883) (lf 3318163)) (node (lf 10182836929063844724740) (lf 106115557138605) (lf 1892581) (lf 1245208)) (node (lf 84122707067016) (lf 47834058006599) (lf 1711436586065559612) (lf 125357748158536)) (node (lf 56628540203047) (lf 1712209) (lf 3195179) (lf 56628540203047))) (node (node (lf 40133852274697) (lf 12550840499) (lf 139103322218709) (lf 3539301)) (node (lf 17044108140551) (lf 4228341815) (lf 138554371768492) (lf 1572928)) (node (lf 1318945) (lf 127008023044231) (lf 1843393) (lf 138553901154406)) (node (lf 10920688686960707141640) (lf 1008921229322190992) (lf 3522871) (lf 10920688686960707141640)))) (node (node (node (lf 1204359) (lf 11879686309) (lf 121510330785989) (lf 3457353)) (node (lf 113810124972175) (lf 1396149973036711958) (lf 1585320401323032608) (lf 3252619)) (node (lf 118207768879239) (lf 1441187619047702560) (lf 202317522370608) (lf 105564391079976)) (node (lf 123705863905425) (lf 1794253) (lf 3227925) (lf 123705863905425))) (node (node (lf 13221666949) (lf 11745419407) (lf 122060220809414) (lf 3539285)) (node (lf 14161191059) (lf 35738222026805) (lf 1603336999258325028) (lf 3506559)) (node (lf 18143619768329) (lf 55531042086981) (lf 2056315) (lf 126456051843126)) (node (lf 125906229469349) (lf 7449731143) (lf 3227941) (lf 125906229469349))) (node (node (lf 13355835527) (lf 106114751783057) (lf 68725987057755) (lf 3473761)) (node (lf 117108257235091) (lf 1135012671898730668) (lf 1876137) (lf 105563317338136)) (node (lf 1270064576834265106) (lf 56629748359175) (lf 16980599021) (lf 123159530176596)) (node (lf 10847144912193109417990) (lf 53331750395977) (lf 3457327) (lf 10847144912193109417990))) (node (node (lf 84122371432583) (lf 1482805) (lf 1135030266232520916) (lf 3457383)) (node (lf 47832447000599) (lf 4228243487) (lf 909415) (lf 1835104)) (node (lf 35736342749201) (lf 1646665) (lf 3195139) (lf 35736342749201)) (node (lf 1333091880732491784) (lf 5704933395) (lf 3375425) (lf 1333091880732491784)))) (node (node (node (lf 4630585349) (lf 11611185293) (lf 120960574963860) (lf 3195211)) (node (lf 97316511015049) (lf 104465887019174) (lf 15101321377) (lf 3375485)) (node (lf 118209782145171) (lf 12953575585) (lf 1007699) (lf 123156577386536)) (node (lf 29140078370853) (lf 6241787981) (lf 3375385) (lf 29140078370853))) (node (node (lf 2617319431) (lf 35737416622121) (lf 999917328870719638) (lf 3473751)) (node (lf 1220629) (lf 68723839311925) (lf 1892455) (lf 86871082516496)) (node (lf 1261025489527685140) (lf 117111747322053) (lf 1007707) (lf 117660629778496)) (node (lf 1026915284316102788) (lf 14027448519) (lf 3309863) (lf 1026915284316102788))) (node (node (lf 1122313) (lf 797232803100295312) (lf 68725987057741) (lf 3228003)) (node (lf 117110136316053) (lf 4362592315) (lf 8389501029) (lf 123155503644696)) (node (lf 119859250946194) (lf 12027736546106405347334) (lf 1139548160517701820) (lf 123159664394326)) (node (lf 100616656707719) (lf 53331750363153) (lf 3473717) (lf 100616656707719))) (node (node (lf 84122371432581) (lf 1387141674136125460) (lf 123710025162959) (lf 3309933)) (node (lf 47832447049751) (lf 106115691372703) (lf 909359) (lf 92369580261406)) (node (lf 53328528744465) (lf 1477220814650114056) (lf 3293443) (lf 53328528744465)) (node (lf 385069) (lf 14295916691) (lf 3506497) (lf 385069)))) (node (node (node (lf 9463472261) (lf 7449485359) (lf 188022327492678) (lf 3342667)) (node (lf 7674638256168252850316) (lf 855784546461073558) (lf 1859683) (lf 3473789)) (node (lf 118209782145159) (lf 12953460897) (lf 679987) (lf 109963242962996)) (node (lf 55528088969221) (lf 14832771277) (lf 3490073) (lf 55528088969221))) (node (node (lf 4764917767) (lf 3288703017) (lf 14832853147) (lf 3440987)) (node (lf 29138736029701) (lf 11658900736126696767532) (lf 1612345298024710182) (lf 123154966773776)) (node (lf 88520954929301) (lf 125908377182341) (lf 2072701) (lf 138551351017536)) (node (lf 30239321546759) (lf 16040845519) (lf 3457321) (lf 30239321546759))) (node (node (lf 22541666164741) (lf 3557187603) (lf 12839492372788973043788) (lf 3391845)) (node (lf 1237015) (lf 35738356146207) (lf 8389500973) (lf 1294366)) (node (lf 122608365609119) (lf 118210990497927) (lf 25636487230) (lf 126458870415456)) (node (lf 1035923583082487942) (lf 123709085573321) (lf 3408183) (lf 1035923583082487942))) (node (node (lf 110511187435657) (lf 103366241173668) (lf 1008928926708973726) (lf 3441009)) (node (lf 84023517546408279781031942) (lf 864796144299327662) (lf 131407143362735) (lf 116558836432926)) (node (lf 10625756950164884619280) (lf 14027399367) (lf 3449251) (lf 10625756950164884619280)) (node (lf 1532079) (lf 981902380739747986) (lf 3342661) (lf 1532079))))) (node (node (node (node (lf 141838207991812) (lf 7315267629) (lf 1531270608053633044) (lf 3375433)) (node (lf 9961593097067841052678) (lf 34638307680279) (lf 193520556802128) (lf 3359091)) (node (lf 100615985504407) (lf 35738356162593) (lf 7449747505) (lf 138549069316126)) (node (lf 106113677910161) (lf 745551) (lf 3178761) (lf 106113677910161))) (node (node (lf 11074117765) (lf 11879702695) (lf 122609976631447) (lf 3424597)) (node (lf 5570224147) (lf 12819325083) (lf 59930162274341) (lf 3408255)) (node (lf 1253401) (lf 55531042054213) (lf 1859763) (lf 116560447045686)) (node (lf 10773348927599370608644) (lf 1695823) (lf 3211553) (lf 10773348927599370608644))) (node (node (lf 13355786375) (lf 3288670225) (lf 9224371956933029675162) (lf 3375457)) (node (lf 10182981044251920580612) (lf 139101174472885) (lf 1892553) (lf 86871619387416)) (node (lf 87971199107208) (lf 56630151028807) (lf 14020088513050138345532) (lf 126457259802696)) (node (lf 56628540137479) (lf 53331750412361) (lf 3244331) (lf 56628540137479))) (node (node (lf 40134926016521) (lf 12148170899) (lf 139103053717709) (lf 3359079)) (node (lf 30238650343447) (lf 34638307647519) (lf 130307430383788) (lf 1638472)) (node (lf 18144022437905) (lf 963883583378350214) (lf 16913268928) (lf 18144022437905)) (node (lf 1333091880732508196) (lf 1728595) (lf 3178813) (lf 1333091880732508196)))) (node (node (node (lf 9798992004) (lf 12685025453) (lf 121510330785941) (lf 3490121)) (node (lf 113811198713999) (lf 1396146124410372118) (lf 193520556703776) (lf 3449251)) (node (lf 118209782161559) (lf 1441187619047604256) (lf 202317522141232) (lf 109962437656616)) (node (lf 123708011454617) (lf 1794255) (lf 3277077) (lf 123708011454617))) (node (node (lf 13221798021) (lf 16040583343) (lf 122060220809366) (lf 3359063)) (node (lf 12013723795) (lf 68723839311931) (lf 1603340847750348836) (lf 3539327)) (node (lf 18143619751945) (lf 55531042021381) (lf 1024123) (lf 138550679928886)) (node (lf 99517413499013) (lf 5302181903) (lf 3309861) (lf 99517413499013))) (node (node (lf 11208417415) (lf 106114751766697) (lf 68725718605909) (lf 3490145)) (node (lf 117110136283283) (lf 1564735) (lf 1646761) (lf 109961363914776)) (node (lf 102815008776339) (lf 56630687948871) (lf 16980599005) (lf 125358553464916)) (node (lf 100617059377319) (lf 5436448841) (lf 3375413) (lf 100617059377319))) (node (node (lf 110510650499207) (lf 33538661834773) (lf 1135030266232520908) (lf 3506535)) (node (lf 47830836371475) (lf 106115691405495) (lf 7449927759) (lf 1867876)) (node (lf 53328528793617) (lf 44535120453701) (lf 3227907) (lf 53328528793617)) (node (lf 11342766217) (lf 6107619411) (lf 3408193) (lf 11342766217)))) (node (node (node (lf 2483200005) (lf 8707709976289488437388) (lf 117112082825364) (lf 3244363)) (node (lf 6493974569610265067656) (lf 104465887019158) (lf 15101305041) (lf 3391869)) (node (lf 100615985488007) (lf 106115557105825) (lf 1007667) (lf 125355600674856)) (node (lf 55528357437477) (lf 7315497029) (lf 3408153) (lf 55528357437477))) (node (node (lf 4764803079) (lf 3288719401) (lf 12765696388745191374874) (lf 3490135)) (node (lf 29138736029715) (lf 68723839311917) (lf 61029808136231) (lf 92368640737296)) (node (lf 1261021641035644936) (lf 125908377215173) (lf 1007675) (lf 123158187999296)) (node (lf 1368103) (lf 14966989007) (lf 3375401) (lf 1368103))) (node (node (lf 22541666164743) (lf 1466419) (lf 68725718556749) (lf 3309923)) (node (lf 117110136283269) (lf 35738356211759) (lf 7315693645) (lf 125354526933016)) (node (lf 1302559) (lf 12027736550504854511622) (lf 25636585582) (lf 125358687682646)) (node (lf 127005875364007) (lf 5436416017) (lf 3506485) (lf 127005875364007))) (node (node (lf 110510650499205) (lf 1387137825643986964) (lf 123710025162911) (lf 3285391)) (node (lf 47832446984199) (lf 106115691307167) (lf 7449927759) (lf 100066161770526)) (node (lf 53330676293657) (lf 1477224663142154248) (lf 3326211) (lf 53330676293657)) (node (lf 163831125229612) (lf 14698602707) (lf 3522881) (lf 163831125229612)))) (node (node (node (lf 10000343173) (lf 4228243495) (lf 188022327492630) (lf 3359055)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 6913040483) (lf 3506557)) (node (lf 6715326495144419672198) (lf 869299194305052832) (lf 1666398938913718322) (lf 123157382692916)) (node (lf 55528894341157) (lf 14832738501) (lf 3522841) (lf 55528894341157))) (node (node (lf 4765048839) (lf 4362477613) (lf 14967070931) (lf 3178845)) (node (lf 46730922074117) (lf 11658900734477227950124) (lf 1612349146650951718) (lf 125353990062096)) (node (lf 720660063086346376) (lf 1026932878649892996) (lf 68726792364093) (lf 116561655005256)) (node (lf 56628540153895) (lf 14966972559) (lf 3506473) (lf 56628540153895))) (node (node (lf 40133852209157) (lf 3959873587) (lf 123709890978005) (lf 3424613)) (node (lf 17044108140563) (lf 4362592303) (lf 68726792429645) (lf 1376296)) (node (lf 7010483411371519295630) (lf 127008023109831) (lf 210014909087806) (lf 138553498501216)) (node (lf 1384489) (lf 123709085573265) (lf 3424567) (lf 1384489))) (node (node (lf 110512261243017) (lf 103366241173652) (lf 1008928926708908190) (lf 3457393)) (node (lf 87421443301523) (lf 864796144299262110) (lf 16040902862) (lf 117658348077086)) (node (lf 10625756967207516225552) (lf 13490512009) (lf 3482023) (lf 10625756967207516225552)) (node (lf 12483674284) (lf 1744981) (lf 3211591) (lf 12483674284))))) (node (node (node (node (lf 1106053) (lf 4094009381) (lf 12544200348022960848916) (lf 3408201)) (node (lf 87420906365063) (lf 34638307581975) (lf 1585320401323032608) (lf 3391859)) (node (lf 118208171548823) (lf 11806208975238779502624) (lf 7315529777) (lf 98967321215016)) (node (lf 123705863954577) (lf 181425459019852) (lf 3244303) (lf 123705863954577))) (node (node (lf 13221601413) (lf 16040468655) (lf 118211661586583) (lf 3473749)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 1603340847750594628) (lf 3441023)) (node (lf 18143619768341) (lf 46734143692805) (lf 1728691) (lf 123157516910646)) (node (lf 99517413531813) (lf 5436465223) (lf 3293473) (lf 99517413531813))) (node (node (lf 10134610055) (lf 4362477585) (lf 1810525) (lf 3408225)) (node (lf 10182981059645083369476) (lf 139100905971885) (lf 1892521) (lf 92369177608216)) (node (lf 87971199090824) (lf 56630687899719) (lf 14020088513050138345532) (lf 138551887888456)) (node (lf 10846928735012546469894) (lf 5436465225) (lf 3309867) (lf 10846928735012546469894))) (node (node (lf 40134926082057) (lf 12550856883) (lf 9298167940976811344076) (lf 3408231)) (node (lf 30238247673863) (lf 4228309039) (lf 138554371571884) (lf 1736788)) (node (lf 35736342749209) (lf 1035941177416278150) (lf 3162371) (lf 35736342749209)) (node (lf 1333088032240467976) (lf 5839167571) (lf 3244349) (lf 1333088032240467976)))) (node (node (node (lf 1089541) (lf 11879686285) (lf 121510330671253) (lf 3539273)) (node (lf 113810124955783) (lf 1396149973036613654) (lf 1585320401323032608) (lf 3187075)) (node (lf 100615985488019) (lf 1441187618913386528) (lf 202317387923504) (lf 116559507521576)) (node (lf 1008911880453079192) (lf 14631420108) (lf 3211543) (lf 1008911880453079192))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 118211594469526) (lf 3408215)) (node (lf 14161240211) (lf 68723570860085) (lf 15369543845) (lf 83572547584016)) (node (lf 10330320810210796666888) (lf 11953868503918762827780) (lf 8389615707) (lf 109964048269376)) (node (lf 125906229502117) (lf 7449731087) (lf 3211559) (lf 125906229502117))) (node (node (lf 13355901063) (lf 106114751766673) (lf 53332555767885) (lf 3514795)) (node (lf 99516071190661) (lf 35738356244535) (lf 126459139653800) (lf 116558433779736)) (node (lf 102265185853586) (lf 56630687883271) (lf 16980598973) (lf 126458065109076)) (node (lf 96218610196615) (lf 6510223437) (lf 3391797) (lf 96218610196615))) (node (node (lf 92919001325703) (lf 33538661720085) (lf 1135030266232471756) (lf 3539303)) (node (lf 47832446984211) (lf 106115691405471) (lf 7449927727) (lf 1884262)) (node (lf 53330676293663) (lf 44535120437257) (lf 3252619) (lf 53330676293663)) (node (lf 11342749833) (lf 5839151123) (lf 3440961) (lf 11342749833)))) (node (node (node (lf 4630683653) (lf 3288719399) (lf 120960574849172) (lf 3260747)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 15101304993) (lf 3416479)) (node (lf 118208171532423) (lf 12953559217) (lf 811091) (lf 126455112319016)) (node (lf 29139809902597) (lf 7315628109) (lf 3424537) (lf 29139809902597))) (node (node (lf 1543626759) (lf 4362477615) (lf 14967087323) (lf 3539287)) (node (lf 46730922074131) (lf 68723570810925) (lf 1612349146651181126) (lf 105562780467216)) (node (lf 1261025489527685128) (lf 117111478853765) (lf 16980599003) (lf 125357211287616)) (node (lf 30239724216359) (lf 14966972615) (lf 3408169) (lf 30239724216359))) (node (node (lf 40133852209159) (lf 3691421747) (lf 12839366271999406669900) (lf 3342691)) (node (lf 810731505810817156) (lf 35738356211743) (lf 7315693613) (lf 126454038577176)) (node (lf 10551816850933027127318) (lf 118211393167559) (lf 210014909087806) (lf 126458199326806)) (node (lf 127005875298439) (lf 6510223377) (lf 3522869) (lf 127005875298439))) (node (node (lf 92919001325701) (lf 1387141674136010772) (lf 122610245099679) (lf 3375473)) (node (lf 84022336846697872777953286) (lf 105015911309471) (lf 7449927727) (lf 105563719991326)) (node (lf 53330676293649) (lf 1477224663142137864) (lf 3350935) (lf 53330676293649)) (node (lf 1433773) (lf 14430134419) (lf 3547567) (lf 1433773)))) (node (node (node (lf 11074084997) (lf 7449468967) (lf 1540278906820018198) (lf 3211601)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 194620404039779) (lf 3539325)) (node (lf 7895918115861830975622) (lf 1613893) (lf 2056403) (lf 125356405981236)) (node (lf 55528894275589) (lf 13758931085) (lf 3293467) (lf 55528894275589))) (node (node (lf 9597689991) (lf 3288702993) (lf 16846151899) (lf 3244381)) (node (lf 46732801155093) (lf 106115557187765) (lf 15503777959) (lf 126453501706256)) (node (lf 720660063086346376) (lf 1026937276964839556) (lf 1711436586065690716) (lf 117661166649416)) (node (lf 56627600613383) (lf 16040714383) (lf 3522857) (lf 56627600613383))) (node (node (lf 40134925950981) (lf 3691405331) (lf 139103053766869) (lf 3457381)) (node (lf 30238247673875) (lf 4362592287) (lf 68726792429613) (lf 1474612)) (node (lf 8191075032088930599054) (lf 118211393151111) (lf 2072801) (lf 126459138850916)) (node (lf 26940786663461) (lf 123709085556937) (lf 3473719) (lf 26940786663461))) (node (node (lf 7379454313395251101828) (lf 99517749035156) (lf 1008928926440472734) (lf 3482023)) (node (lf 100615582834835) (lf 1581121) (lf 16040706222) (lf 123155906297886)) (node (lf 88521357598865) (lf 13490495625) (lf 3514795) (lf 88521357598865)) (node (lf 1417261) (lf 51132995510293) (lf 3227975) (lf 1417261))))) (node (node (node (node (lf 1204357) (lf 7315365933) (lf 1531274456545656852) (lf 3424585)) (node (lf 113809185431687) (lf 1396149973036711974) (lf 193520556802080) (lf 3506547)) (node (lf 100615582834823) (lf 1441187619047702576) (lf 202317522370640) (lf 100066832859176)) (node (lf 106113677861009) (lf 1695949) (lf 3178773) (lf 106113677861009))) (node (node (lf 11074183301) (lf 12819226791) (lf 122609976533143) (lf 3490133)) (node (lf 12013707411) (lf 1548349) (lf 1603340847750594596) (lf 3473791)) (node (lf 13745439023113) (lf 55530236715013) (lf 137454121795762) (lf 125356540198966)) (node (lf 99517145063557) (lf 7449747535) (lf 3178789) (lf 99517145063557))) (node (node (lf 11208351879) (lf 106114751783081) (lf 53332555817045) (lf 3440993)) (node (lf 99516071190675) (lf 864795044787683500) (lf 1876169) (lf 100065759117336)) (node (lf 1270046982769172498) (lf 47833655336967) (lf 1711436585126035516) (lf 117661971955796)) (node (lf 10847144907794660253702) (lf 6510223439) (lf 3326251) (lf 10847144907794660253702))) (node (node (lf 79791760533807327459983364) (lf 12282388627) (lf 1008927827197329612) (lf 3424615)) (node (lf 47830433718279) (lf 4228309023) (lf 1957999) (lf 1753174)) (node (lf 53328528793625) (lf 1035945575865442438) (lf 3187075) (lf 53328528793625)) (node (lf 1333091880732508168) (lf 6107603027) (lf 3350935) (lf 1333091880732508168)))) (node (node (node (lf 1409359877) (lf 12684992677) (lf 120960574963908) (lf 3162443)) (node (lf 18143082831881) (lf 11437260579116744491030) (lf 15101321437) (lf 3219847)) (node (lf 118208171532435) (lf 12953575613) (lf 1007715) (lf 117659019165736)) (node (lf 1351717) (lf 5436448837) (lf 3277079) (lf 1351717))) (node (node (lf 1543577607) (lf 1450033) (lf 122060220711062) (lf 3424599)) (node (lf 7748434236364146507923) (lf 35738221977645) (lf 1062975421309026468) (lf 1179664)) (node (lf 10330320810210796666888) (lf 11953940561512800755716) (lf 8389615675) (lf 116561118134336)) (node (lf 125906229436549) (lf 12322920481182758518798) (lf 3227943) (lf 125906229436549))) (node (node (lf 13356032135) (lf 864788446912544936) (lf 68725987057749) (lf 3539297)) (node (lf 117108257235077) (lf 35738356244511) (lf 1941613) (lf 117657945423896)) (node (lf 119859250970779) (lf 12027664488512367419398) (lf 16980353213) (lf 138552693194836)) (node (lf 127005338443943) (lf 6510223433) (lf 3424565) (lf 127005338443943))) (node (node (lf 110511187370119) (lf 1387141674136125476) (lf 123710025195735) (lf 3244397)) (node (lf 47830836371463) (lf 106115691372719) (lf 909391) (lf 2064508)) (node (lf 35736342700049) (lf 1477224663142154308) (lf 3260675) (lf 35736342700049)) (node (lf 792726454291169416) (lf 14430150867) (lf 3473729) (lf 792726454291169416)))) (node (node (node (lf 4630814725) (lf 4228259887) (lf 1761367) (lf 3293515)) (node (lf 7674638247921714299016) (lf 104465886920854) (lf 1013431976714698912) (lf 3441021)) (node (lf 118209782210711) (lf 12953559201) (lf 811059) (lf 138549740404776)) (node (lf 55528894308389) (lf 14027432133) (lf 3473689) (lf 55528894308389))) (node (node (lf 2617434119) (lf 35737416605737) (lf 16846135515) (lf 3391835)) (node (lf 46732801122323) (lf 11658630518499585720364) (lf 1612349146651181094) (lf 109960827043856)) (node (lf 1261025489527668744) (lf 125908377247941) (lf 138555311210682) (lf 126456722931776)) (node (lf 56628003282983) (lf 13893165199) (lf 3424553) (lf 56628003282983))) (node (node (lf 40134925950983) (lf 3959857203) (lf 12839492374438441861196) (lf 3375461)) (node (lf 954846693886673028) (lf 4362592311) (lf 8389501005) (lf 138548666662936)) (node (lf 10551816850933027127310) (lf 127008023060679) (lf 25636585534) (lf 125359358771296)) (node (lf 819750800968704134) (lf 101553310987325458780586000) (lf 3359031) (lf 819750800968704134))) (node (node (lf 110511187370117) (lf 103915996995749) (lf 122609976598687) (lf 3408241)) (node (lf 84023517438318590189256710) (lf 105015642808479) (lf 7449731119) (lf 109961766567966)) (node (lf 10625612834976808763408) (lf 13490512069) (lf 3416479) (lf 10625612834976808763408)) (node (lf 1532077) (lf 14698569875) (lf 3178821) (lf 1532077)))) (node (node (node (lf 13221568645) (lf 7449600047) (lf 188022327394326) (lf 3375445)) (node (lf 1543675923) (lf 12819341499) (lf 15436906723) (lf 3359103)) (node (lf 7896026202252887867526) (lf 46734412161093) (lf 2056371) (lf 105565330604086)) (node (lf 10773132750418941878276) (lf 14832738445) (lf 3326235) (lf 10773132750418941878276))) (node (node (lf 10134560903) (lf 35737416572945) (lf 14967070875) (lf 3277149)) (node (lf 46732801122309) (lf 139100906021045) (lf 1071983720075411622) (lf 138548129792016)) (node (lf 87971199107220) (lf 1630279) (lf 1711436586065690684) (lf 123158724870216)) (node (lf 30239724199943) (lf 8781650092566125265038) (lf 3162411) (lf 30239724199943))) (node (node (lf 22541666230281) (lf 12282405043) (lf 123709890928845) (lf 3506533)) (node (lf 47830433718291) (lf 34638576148511) (lf 13429788191944442740780) (lf 1490998)) (node (lf 8191210140627843072142) (lf 127007486173319) (lf 2072769) (lf 138553766936676)) (node (lf 26940786663433) (lf 1008921229322191048) (lf 3506487) (lf 26940786663433))) (node (node (lf 112159850864772) (lf 103366241058964) (lf 1843297) (lf 3506545)) (node (lf 118207768879251) (lf 35738356260913) (lf 7449976913) (lf 125354929586206)) (node (lf 106113677910169) (lf 936859236700815496) (lf 3547567) (lf 106113677910169)) (node (lf 3288703013) (lf 1531274456545771588) (lf 3293511) (lf 3288703013))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x191a3b1c3450831 0x1d9e2ca87658d16 0x155a3b4c25f0525 0x1db6173876b8a56) (w 0xffa3b7c3e50835 0x18943b8c53d0a22 0x19742bc857b0d2e 0x134419184ab0cb6)) (q (w 0x1dce28885568af7 0x19dc3bac6950cb1 0x1de605e82708eef 0x1a84315477b84aa) (w 0x175a3bfc6030efb 0x1e0e2c887818d42 0x1e1612a81310512 0x1a543494787817a))) (q (q (w 0x14f43c5c6450f13 0xa1a3c7c4870f1b 0x6840f982e5036a 0x159c2b685a70b86) (w 0x1e4600185650ad6 0x15523c9c0e90261 0x1df42c8479589d2 0x4d43ccc41b0f2f)) (q (w 0x144c144479b80c2 0x177c3cfc5570f3b 0x18cc2bc857d0d4a 0x146420d47a18c5e) (w 0x1e9612a82888f47 0x33400547a781e2 0x1a8434f47a9818e 0x2a3d6c6910f57)))) (q (q (q (w 0x106a3d7c0fb0202 0x1ec61f280f10f42 0x1ece06983350825 0x14f43dac7890ced) (w 0x1a7c2ac47b78a0e 0x157439947b98b02 0x158439c47bb8abe 0x7ea3ddc7bb0eb6)) (q (w 0x50a176c2ed05e6 0x126c25a42f382fe 0x1efe06884108f7b 0xc1618287b90bd1) (w 0x1bf23e0c6950bd5 0x190a3e1c18b02fe 0x1f1e34f87c58d42 0x1a0c28d47c98916))) (q (q (w 0x1a2c2e746838b02 0x1f3634785c08f97 0x1f3e2bb86450911 0x1f46334867d0c61) (w 0x154a3e9c5150951 0x18823eac5810d3e 0x1f6632287d78d2a 0x1f1620c87c50c55)) (q (w 0x12143dcc7b90c85 0x192e326864a890b 0x17323edc48b0be2 0x192c24447dd8f82) (w 0x15dc2e682728fbf 0x1f8e1ab842c8fc3 0x154a3e7c7cf0c41 0x3c13947e58a56))))) (q (q (q (q (w 0x1fa634586228fcf 0x189c2be85d304e5 0x1fb628885528fd7 0x1f242ab47ef8832) (w 0x1fce198840e8fe3 0xc323fac52b0aa9 0x1f6c18647f78bd6 0x1fee16b85568ff3)) (q (w 0x1a842f447fd8a56 0x20062f4830a8fff 0x1a42401c69f0b02 0x1e042f448058d42) (w 0x1b7406886e4900f 0x92e12581fa9013 0xa1a405c2d70615 0x954139480d8bae))) (q (q (w 0x2046165830a901f 0x19d2409c5130aa5 0x190430b48158d42 0x205e0f983850b8a) (w 0x2066065826304f5 0x1fba40dc0cb0015 0x2a1d5c3ab075a 0x15d42e343ad86b2)) (q (w 0xfbc20845c783e6 0x20763b984188fdf 0xc2a40fc5170951 0x13a42ac48218fb6) (w 0x209612f827a9047 0x174a413c6950b99 0x100a414c6270c9a 0x19f4312482b8fd6)))) (q (q (q (w 0x12a4201882d8cba 0x20c61ac842c905f 0xa5a419c2670015 0x1ffc34f48358396) (w 0x20de40185588fff 0x101a41cc7dd0619 0x193431347cf8f9e 0x20f6292842c9077)) (q (w 0x195c41fc6a10cc5 0x210e29885569083 0x155a422c5250529 0x146420148478a26) (w 0x17162e281f29093 0x142c40ac8150d3d 0x13a4426c5591097 0x214640a8554909f))) (q (q (w 0x9ca429c39b0719 0x1a7c2e685570a26 0x17ac42ac5810aee 0x200c3ca48578bd2) (w 0x216e3b9841a90b3 0x217608480ff0015 0x217642e87af0df5 0x41c42fc0fd0015)) (q (w 0x1f2e3e5869690c3 0x1502431c68b0d2d 0x219e13a88658f96 0x9d240dc0d31035) (w 0x20e60cb82411072 0x149a434c2d70611 0x3240054437886e 0x4f2436c0cf10d7)))))) (q (q (q (q (q (w 0x14ac2a0413d80f2 0x7e421e853690df 0x21ce16b828690e3 0x1a4a43ac5810bae) (w 0x1a542da47c18f82 0x9bc0f188778b9a 0x17b243cc1970482 0x17a243dc5b70d16)) (q (w 0x106243ac80b10ea 0x9c243ec5810c56 0x294005487f8a32 0x1a94319881c9103) (w 0x176c2ef85790afa 0x18ba40ec2d7050e 0x220e352862f8d16 0x14643fd88858832))) (q (q (w 0xc2a40ec81d0a26 0x181a443c16d05ba 0x222e32388898d16 0x176a446c48b06e6) (w 0x223e35285db8d16 0x1ab2448c557050e 0x1a242b546ad80c6 0x225616281fa9127)) (q (w 0x19e444bc68b0b6d 0xafe15f88949133 0x224c309489584f6 0x120a449c3850006) (w 0x1e2c2a0478d8f1a 0x226e349853e8f17 0x181244ec25f04f9 0x203244fc6210d2a)))) (q (q (q (w 0xa9c13d480d8b02 0x228e12a82869143 0x1fc2452c1970951 0xa8c17c47f185ba) (w 0x180a17cc15f02ba 0x15d42b948a78f02 0x2c40b087ce8ae7 0x22a628a84a48aeb)) (q (w 0x15dc310865907fe 0xbd410781fa8c43 0x97c3b4827d04f6 0x22ae32584828cb3) (w 0x191424348ad8d52 0x18ce3268632915f 0x65c0f148b18bbe 0x22d613281fa9167))) (q (q (w 0x228a45bc52b0a79 0xb9c44848b985ae 0x65c25548bb8a56 0x22fe3e28486917b) (w 0x230639a83230e59 0x1062461c4d10e4d 0x1f7418448c587ca 0xf3c24648c784e2)) (q (w 0x232e3c584869193 0x14fa466c2410615 0x22c414548cf8f82 0x234626c853e9163) (w 0x182a44dc5771135 0x16ee2dd88d38c9a 0x4dc2cdc57f0b35 0x235e032837291ab))))) (q (q (q (q (w 0x122a46cc0d90269 0xc8c1ff48db87aa 0x1fa63f4869691bb 0x189c2a085110801) (w 0x174c2bc857d0d2e 0x170c0f9457d8b9e 0xc2b5856d0b87 0x15b42b580028b9f)) (q (w 0x15e431184008ad7 0x150413886970a32 0x1464200456d8afa 0x188e03286e28af3) (w 0x2332313c4d10e81 0x1cb4390817305ae 0x1941b848cd8e16 0x2f4158856c91bf))) (q (q (w 0x1c9c191872091c3 0x160434f87fa91c7 0x228605888a091cb 0xa4a473c6230db5) (w 0x101a474c1d3116a 0x97c13c48eb8162 0x16de3b285b691db 0x17822dec57f0b79)) (q (w 0x23be14387658afe 0x194478c3cf06e5 0x203e05e880e91e7 0x1d0247ac57f0ba9) (w 0x23b247bc32b064a 0x222c24648f9835a 0x144c2be827091f7 0x238415880bd0afb)))) (q (q (q (w 0x23f61e7836e91c3 0x23fe29e87e90801 0xe12480c50f0949 0xaf40fd46138c26) (w 0x19ee33e867a9207 0x123428689058c92 0x173434a8592920f 0x242e3ba86049213)) (q (w 0x9ca486c2411165 0x15fc340490f9092 0x9ea2bfc5f30a1a 0x83c13d4911804e) (w 0x245605e82729227 0x245e13c854d0a4d 0x182248cc1730dc1 0x246e2cb86098cfa))) (q (q (w 0x227c201491d826e 0x248628987fa923f 0x248e1e783d50d6d 0x18603280610d65) (w 0x23c6032891d11e1 0x247609b87670919 0x164a492c0e30519 0x159400149278fae)) (q (w 0xb9c49245658ace 0x16e633e85b88acf 0x22c420e49258b2e 0x24ae47a89149253) (w 0x24b620089270261 0x17ac2bb869310dd 0x39409a486990d2 0x24c62af86e0925f))))))) (q (q (q (q (q (q (w 0x17b42cac68b0b29 0xc2c49ac1311267 0x24e616a828c926f 0xa2a49dc90904e5) (w 0x1114208493d84aa 0x11741c6493f8162 0x140c245494188c6 0x75c12f88949287)) (q (w 0x2516015800a912b 0x4d2499c9330269 0x2e409b494780ca 0x252e0cb81e49293) (w 0x16062c085d70515 0x1a4c13885130a81 0x4d22bbc5770b9a 0x19437845cd9236))) (q (q (w 0x235432746938dee 0x150a46ac4870162 0x144c13845438a56 0x253635085b29237) (w 0xb9c3d845d78bae 0x1e40be81428f63 0x22ee12a88ba929f 0x170634785c103e5)) (q (w 0x14f24a8c44f0dc9 0xfbc215495389a2 0x136415a853e92ab 0x256634d895292af) (w 0xb22481c2c11205 0x7e4164420f841e 0x2054284495b83ea 0x257627882330aa6)))) (q (q (q (w 0x201e18588070519 0x79a4afc3b1092d 0x24d418648999132 0x25861f78412926b) (w 0x155a4b1c6a10cad 0x40c149496585ba 0x25a628b84a692cf 0x175432d896b84e6)) (q (w 0x1a7434b85f50d16 0x79c49281368bab 0x1940f3496d80ca 0x2146428850892df) (w 0x1a7a4b8c4e90aa5 0x212c2a9469f92c6 0x258e34586a49097 0x1f360f987cd0b59))) (q (q (w 0x7dc17d49738392 0x227c1ba497583ea 0x218e431865a92ef 0xb224bcc4ab0a7e) (w 0x9c47682c9853e 0x25f6238842892f7 0x244612f891111d9 0x25fe1f9846f0851)) (q (w 0x4444c0c3f50859 0xc8c3e984029307 0x261e088800a930b 0x18aa4c4c50f0a79) (w 0x17c35b462b929a 0x1934335498b80ca 0x20164028662931b 0x126c26884b70a7e))))) (q (q (q (q (w 0x12ec3e8841c931f 0x182e4c6860a9323 0x7dc13081b104f1 0x1340278294931b) (w 0x13cc27a88169327 0x265e3458678932b 0x7624ccc6670a12 0x1a942a9499b844e)) (q (w 0x6ec25d86670d16 0x142a4cec4e90a56 0x266425b499f8cea 0x1040a1499989a2) (w 0xa4c4c9899a9343 0x266e085842d052a 0x263e29584e9131d 0x266624d84e91331))) (q (q (w 0x3340a2801d04f9 0x156c289828e9347 0x1a2c33e86a50bba 0x14222adc6670cd2) (w 0x13a425a49a58eee 0x26a62748508934f 0xa3a4d5c50f0969 0x12dc2fa85170bc2)) (q (w 0x3c43b6855b0d56 0x1fa42a2428f85ce 0x1a2c32d4405880a 0x156e41684a48a8b) (w 0x212a2f0c9630ccd 0x19f4334465b8a56 0x198e4a686628cd3 0xa4c111810703b1)))) (q (q (q (w 0x134429f42238522 0xc8c2688978905b 0x25361b684aa9097 0x258e21684bd0529) (w 0x4fa32ec67d0cb9 0x83a4bcc1430036 0x83e13e827b053e 0x1434303c9970c0d)) (q (w 0x265e03183d306ea 0x1dba4d6c1d30521 0x7413f48839106 0x13a43a649af8036) (w 0x3c4441876c9363 0x26ce06884129107 0x26d629e87b50a19 0x26ca4dbc52304f1))) (q (q (w 0x15cc00149b987de 0x26d629589b48ae7 0xa3a4ddc1d50529 0xa7c17d428f89d2) (w 0x26fe0d7827c937b 0x97c3b482270529 0xc1627483049383 0x26f24e1c49b096d)) (q (w 0x9f24e2c7691382 0x1409049139226 0x9041824121800e 0x6cc1658296860b) (w 0x272624a8144938f 0x14322f9c5f50be5 0x82412745f587a6 0x270432c89c49397)))))) (q (q (q (q (q (w 0x6c24e6c25f04f6 0x273e13e84130666 0x35a35bc2430d6d 0xa424e8c009000a) (w 0x17842ac49d38096 0x199e345866693ab 0x104a345c4610821 0xf4c32d49d7803e)) (q (w 0x90c35a49d98486 0x212e295884a93b7 0xdfa4b2c52b12c9 0xb7440149dd867e) (w 0x8440d8480392ca 0x90c4cb40238046 0x19664e086588423 0xa2b8c5710005))) (q (q (w 0x15bc00145698ad2 0x7ce2df81f28007 0xe12110c5c90441 0x18441c2456f8c1e) (w 0x172630a83848b7f 0xe12307c6170709 0x186c1d743858c32 0x184631b8432875f)) (q (w 0x1272219c6390865 0x195424e46158ca2 0x1276329849c8c2f 0x146a30cc6850a35) (w 0x1a842d0451b8d0e 0xebe35083ae8b43 0x1862308c6950c21 0x19f411046198d2a)))) (q (q (q (w 0x166632685988443 0x15ba0f9c68d03e5 0x1a3c2b4456f8d1a 0x16fe34785be8ad3) (w 0x16a22c4c6890b11 0x1a242d745a98d12 0x17f634485fc8b5f 0xa30ac6890c29)) (q (w 0x19cc2e440038ce6 0x1676320859c8b93 0x17fa2d2c6410b49 0x19042b845ff8c82) (w 0x183e320860e8ae3 0xa5a2cfc5e70b3d 0x5b43f845e791d2 0x18de0cb896a8c37))) (q (q (w 0x18e60cb881f04dd 0x173a320c2b10ddd 0x654326c25904ae 0x6c2328c27504e2) (w 0x194e13e8913003a 0x18e641387750c71 0x23d42a2896904dd 0x134429f869d0d2e)) (q (w 0x3c41444655832e 0x1d94144467385aa 0x33c005467d8d56 0x91426885f48d0b) (w 0x1a1e1a3856a8beb 0x1a2620d841f07da 0x9f2346c1070015 0x1a5612f868f834e))))) (q (q (q (q (w 0x129a350c7a10edd 0x207e2e887f18cba 0x65c32a826f0a1e 0x195632a851309a2) (w 0x2322474c2530511 0x9c13c496982e6 0x26364c6826112d7 0x15bc0cc85f70659)) (q (w 0xf3c1e384a7094a 0x143c296844f08a2 0x19ec41685470a1a 0x17ac2f787750f12) (w 0x17de12084d1061a 0x1dd43c48989094d 0xfa41f388929313 0x277e1e78374932f))) (q (q (w 0x1b9437188e70646 0x23ee47d837491cf 0x241e26983cd120d 0x209c3eb884904e1) (w 0x15b62be856c9093 0x15f60db81bd0b9d 0x9ea4f0c1b303c5 0x7ea4f1c261131a)) (q (w 0x15aa124c24d0492 0x6ec25b424d81ba 0x17124f2c49b09d2 0xf341c249e78326) (w 0x14c42a949e9878e 0x27b6269850693d7 0xa3228ec51d0859 0x27a20efc13303be)))) (q (q (q (w 0x171a4f7c50313d6 0x140c4f485550a66 0x6ec4e145039086 0x4d414281e693e3) (w 0x27d612d85ce93e7 0xaee0f985e30575 0xe124fbc2410619 0x166c4f949f9888e)) (q (w 0x193c24549f38b7a 0x3e4001858e93f7 0x79c05d80b5006e 0x16f42cd8137026a) (w 0x183c33884de93fb 0x27fe4cb83fe8ce3 0x2ec05a80e50ae5 0x4c2500c137026a))) (q (q (w 0x15ca501c0dd016a 0x2804502c05900a6 0x27a42454a039406 0x121a504ca03140f) (w 0x282e22388430f8e 0x142c26984ef0709 0x27a4324867b0a1a 0xa22506ca031412)) (q (w 0x171c2b9825b01ba 0x6640c981b9036a 0xa22507c1e903ce 0x284e06e8a1184ba) (w 0x16e45098a05141d 0x16543c08647140e 0x282c50685910b2e 0x283e1788292940b)))))))) (q (q (q (q (q (q (q (w 0x285e12f8a15822e 0x4c250cc447090d 0x283250dc0b501b6 0x283650585ed0b2a) (w 0x57a503ca19140d 0x11344834085810a 0x2876124831a920f 0x162a50fc10f0015)) (q (w 0xb5c370458b8006 0x288e015833a9443 0x1562512c0d30015 0x3643cf4a2785ce) (w 0x118c3f94a29885a 0x28b606984109457 0x1bb24d3c49b134d 0xc8c1ba4a2f86ae))) (q (q (w 0x6e41454a3180ca 0x2ec0dc89f49467 0x284c0ef828d0512 0x21608a808483bf) (w 0x1b6448c8a170dbd 0xbc418d4a3582ce 0x28e61e6848c946f 0x28ee02980e10269)) (q (w 0x93251ec59b1411 0x28fe145824d81ca 0x1b8a520c1170de9 0xb842e34a2f945e) (w 0x289a281c9ef0a06 0x38c14449ef9286 0x38c17381de9487 0x29163d5859083bf)))) (q (q (q (w 0x190c3b287ab0f3d 0x1344252479f8c9e 0x2926295882c948f 0x292e0f985e3056d) (w 0x20c2503ca03140d 0x11dc2174831822a 0x293e2978540949b 0x11aa45bc4d1116d)) (q (w 0x4644c34a51886a 0x294e0928406930f 0xe3252ac0150955 0x15cc2fc4a5786aa) (w 0x312196c015065a 0xe425c40c58b16 0x86410a89c28b17 0x16405d813694b3))) (q (q (w 0x297616186ee94b7 0x162a52fc2c31049 0x126c252458b806e 0x29560cc8a5494c3) (w 0x1162531c2c311d9 0x17242b5863f016a 0x14cc2ab4a658c26 0xe561ca84a494cf)) (q (w 0x14fa534c2a70611 0x27c0624a6b9202 0x29be032813694db 0x29c615582cf0611) (w 0x792497c053125d 0x1642b84a738026 0x2d4051840094eb 0x66402c81e88147))))) (q (q (q (q (w 0x29e61f787e294ef 0x7a253dc5990261 0x29fe09b8a7d924a 0xa62540c2cb0aad) (w 0x14cc2aa4a83822e 0x104c1cd846a950b 0x28ec50d8892950f 0x171251dca5b1432)) (q (w 0xdd252dc231046e 0x2a2e2458a899116 0x21ee185887b03cd 0x98c0658913139d) (w 0x46421649cf8f66 0x17cc1844a8d86b2 0x2a461f383fe951f 0x27c217ac2f503f5))) (q (q (w 0x24841444a9393aa 0x17a4490c7810f56 0x18241ba4a958616 0x6ec0f24a978b2e) (w 0x2a6e43184a49533 0xe3e26d838f0a7a 0x126c4f883a90971 0xb942e244db8376)) (q (w 0x12e4300834e953b 0x166c41f8a0309b6 0x6ec24d864f0c86 0x36419f842e89b7) (w 0x136c2cd892e953f 0x223c3b644db8c9e 0xcea2b3c5671543 0x2a8e20884130736)))) (q (q (q (w 0x11aa552c0070196 0x1e0c5094aa78716 0x184c1c2856b1406 0x24442f68a689407) (w 0x44409a800b0b2a 0xbea534c0d90232 0x27044e689c5131a 0x24440d8498d8ed2)) (q (w 0x13408d49c591da 0x232a08dc42b0852 0x214c2094aa98a56 0x1d9433648538822) (w 0x233e46783089557 0x1552406c80d0b65 0xea43dc4aad8f56 0x280c1e1888d0916))) (q (q (w 0x1ee650588f7063e 0x103c209844511a9 0x222447348d587de 0x1da4165830b0bda) (w 0x280e12081db022e 0x17c42ca864b1475 0x20dc18584ef0bda 0x280c34982dd155f)) (q (w 0x4d2349c73b120e 0x280e0f38925924a 0xa443b481b301b2 0x6cc14a4ab184be) (w 0x2ac41658a6910f6 0x29a6391824104be 0x6cc2ca88d90529 0x2366185887b0bda)))))) (q (q (q (q (q (w 0x90412f8ab10596 0x27f44fd4ab18e42 0x20824fec241079e 0x27f416e8241079e) (w 0x22744a284129043 0x258c08c800b01a6 0x97c1f78aa5099a 0x1cb439082410d26)) (q (w 0x1a4e0ed80650e82 0x2a2a4fecab10e59 0x23561e788d5063a 0x23543974a6994d2) (w 0x29a634989fd14d2 0x208446083cf1515 0x1a4e34989fd14d2 0x76c16b8a0d1199))) (q (q (w 0x208639682410502 0x4dc4108a7714d9 0x6e42ca8897026a 0xb5c466887b0bda) (w 0x9a43a0872d0482 0x2086311828103b6 0x193c2f989f30615 0x2a2a44bc2410916)) (q (w 0x235439788cd8646 0x20841e788970e6a 0xf7a349c6930c46 0x35c13e43df8762) (w 0x225e488800a9043 0x14ac313844f0f1d 0x122a4f9c73b0e8a 0x1e324fec1370ece)))) (q (q (q (w 0x134422783cf0a56 0x1f563ea8642941b 0x2352534c52504f5 0x2ac637188d580ca) (w 0x4dc04f80390189 0xc9c327859b026a 0x2a2c245888d0646 0x1ee2062c269079e)) (q (w 0x179439382b705c2 0xe4058856b104a 0x166c09a8137013e 0x23dc32784d9054e) (w 0x122c446878f1196 0xf3c295844f1516 0x194062874b0ebe 0x9a42af8ab113e6))) (q (q (w 0x120a062c69305fa 0x134431042b79512 0x2743574621889e 0xf7c18a8025003e) (w 0x25141cd827f0676 0xd8451284130fde 0x1b6218ac3ef154a 0x29421efca25022a)) (q (w 0xf7c20987ef0736 0x133418a8429085a 0xc562af83ef154a 0x239c19186210c09) (w 0x1b8c37286eb0dde 0x11fc48c855f062a 0x5c40b3816103b6 0x28bc51440c5818a))))) (q (q (q (q (w 0x17a427487810f56 0xb54120830b106e 0xda41f786e10dbe 0x9044838aae862b) (w 0x1c7c391872705ba 0x38c1208a948d27 0x291450447b985ce 0x239e1738a0b13de)) (q (w 0x193c3b2859b03bd 0x77e119823911ce 0x1cbc0ef8a050e69 0x77e34982e70f72) (w 0x1a4e2f487810511 0x14f23dcc3ef0f65 0x1f0418648e78a5a 0xd5e1ab842e920f))) (q (q (w 0x27be1aa84770851 0x10b421f833114ad 0x43c057841312aa 0x27ce1f782630196) (w 0x1ee44f988310015 0x2482504c3ef13e7 0x904502492185ae 0x1f642034a0585ae)) (q (w 0xc5618a86d8944b 0x21ea514c2d71529 0x2a522c2d70376 0x1ee41f78a8d139e) (w 0x294616e8836939f 0x1bcc544c24109d2 0x76c4e7871f0e52 0x31450480c50986)))) (q (q (q (w 0x2a560dd8806939f 0xc52557c0cb0825 0x3144e782811412 0x149c2a68896862b) (w 0x1bb416e8304912f 0x2c48882a70db2 0x121c3ec8400939f 0x260c4e786e09563)) (q (w 0x76c4c681190986 0x4442128896939f 0x76c4c68119139e 0x158c12f84c3093e) (w 0x35c44e442588fe 0x6c406b8912912f 0x7640048005112e 0x109408b89c1052a))) (q (q (w 0x130c0ed812304be 0x9ea212c315018a 0x281437c489792d6 0x77c37a86ff0de6) (w 0xa9c129889683bf 0x17cc3b2830910e6 0xe8452b496b85ae 0x8c1bb83a186f2)) (q (w 0x10b42a585350a92 0x98c0878527122e 0x9ea29ac8310016 0x6c4410454981ae) (w 0x14941fa8549058a 0x158c0ed85348a93 0x76c091854908fe 0x14d623f8563093e))))))) (q (q (q (q (q (q (w 0x6ec4f2896b0cd9 0x1b7c29a8a050e9a 0xc5421281df0986 0x144c55641df818a) (w 0x6ec18588750bd2 0x1c9c3ae82d709d2 0x314261824103be 0x286451e41df884a)) (q (w 0x1cdc4f284db0cda 0x77c39a871f0e5e 0xda42618315084a 0x2abc00541df818a) (w 0x1ee41f7835906ee 0xdde1f78429062b 0x1d343a781bb1331 0x136e2958858884b))) (q (q (w 0x14ac4f288050a79 0xa3229ac4d1089e 0x260c00545499556 0x1ee41f78a8d062a) (w 0x270c0ee8508862b 0x199c2a5c67b094e 0x1a8c35286a70eea 0x13a424d852b0aa6)) (q (w 0x1cac402c4d10f73 0xc5618a87270e52 0x20861ac8119085d 0x20c63a688050e9d) (w 0x21663b0844f1195 0x6cc42c898f14b9 0x2444153830f0522 0x10ac29481110016)))) (q (q (q (w 0x97c261855f0a4e 0x14ac42c48759042 0x263c37748598ec2 0xc3c14881b310b2) (w 0xfd40058911054e 0x130c2af883110ea 0x121a418c82104be 0x14ac27487d58faa)) (q (w 0x1d7c3ae844f10b3 0x278c29b48758e96 0x14de438843d1206 0x104438c33d06fd) (w 0xecc48189110016 0x11ec4e08295070e 0xfd41f984230842 0x21d441885370a4e))) (q (q (w 0x76c23f825f142e 0x1086261849f0abe 0x230c227852b0f1d 0xc54210872b0e46) (w 0x3140ef84c30abe 0x149c3b288e8862b 0x1db417385370d56 0x127c380876101c6)) (q (w 0x1a9c3f287028843 0x2794549866905ce 0x159c3af442389d2 0x10840dd84230dfe) (w 0x27cc1f781db06ee 0xdde261855f07de 0x113c29584d10f1d 0x141a210c7610e9a))))) (q (q (q (q (w 0x134411982390a06 0x1a9c503874f084a 0x19a42cd864b0cea 0x2794336866b107e) (w 0xddc43a842109d2 0x77c2af84c3062a 0x14d437741df818a 0x1bac51a86e50dda)) (q (w 0x157c26186d91412 0x3140ef81671232 0x199c2f640c58dce 0xc56227857a83bf) (w 0xa221bbc60106a5 0xd3a210c0e305aa 0xe9425a44238076 0x140e2458425874e))) (q (q (w 0x6604d80190131 0x14fa04cc0e31271 0x116c1c645358562 0x109c1b1453788be) (w 0x11a21b1c04d076a 0x3d2234c46d0712 0x1eda07ac0030b1e 0x202236c4e90a56)) (q (w 0x26c1068021073e 0x14ac4284021812a 0x1bc005408189a2 0x26e09f8143018e) (w 0x83603b80cd0289 0x10121cfc67b0a15 0xd92202c50f0a2a 0x1df420d457b8086)))) (q (q (q (w 0x5023dbc6430f1f 0x122a418c2950082 0x2a6c2a348518f6e 0x121a2a3c2b109a2) (w 0x133c25247b78f6e 0x23a6038814490eb 0x10b248bc07110c1 0xd9249cc10b108a)) (q (w 0x260e215896b876a 0x50a4c6c3f5085a 0x273e034817d0202 0x278e27583430969) (w 0x1eac4f9c2dd1045 0x3ec0054a058c86 0x2826063800a940f 0x285e28589050919))) (q (q (w 0x123251ac3230f9d 0x4240a14a05940a 0x6c252ec069147b 0x51254dc02b095a) (w 0x9fa555c13f007e 0x7c0158145062e 0x2abe48981b0955b 0x14cc40b4ab384fa)) (q (w 0x15642ab83a909e2 0x2ad63be87ab0832 0x259a55bc16d0915 0x44c0054ab985ee) (w 0xfbc2164abb821a 0x97c4e98768957b 0x190c288878e93a7 0x76255fc48b0c36)))))) (q (q (q (q (q (w 0x13bc2a94ac18096 0x37c07385729587 0x2b1630983850d12 0x13bc1a083ab075d) (w 0x12d21d5c7ab0efa 0x2b1e20f83af8fa2 0x12e2523c49b148d 0x205428347d18fa2)) (q (w 0x2b2618e840e902b 0x2872565c3ef081d 0x180c1b941838306 0x2b3608c8abc943b) (w 0x129a567c323080d 0x3a420e4ad18936 0x2b5612a827095a7 0x174a56bc2d70511))) (q (q (w 0xac432a4a7b94f6 0x103c014841095b3 0x177433484b895b7 0x9ec131894495bb) (w 0xb54185494584fe 0x2b8616b87a095bf 0x9fa414c82904e1 0x11c44af41a98352)) (q (w 0xa86150815092bf 0x4fa43ec87d0c05 0xccc2094ae382fe 0x2b9e47a866095cb) (w 0xed621583b50859 0xb54071879f090d 0x5f409e4ae982e6 0x1a0c2e58270827b)))) (q (q (q (w 0x2bb623187ee95d7 0x104a521c2551485 0x10421cdc4110736 0x1a4c1844a87950e) (w 0x2bbe2f084b48d27 0x10aa521c2e71485 0x10ba026c429009a 0x1321aec11506ba)) (q (w 0x12c2164af187de 0x12943bb850695e7 0xdc43bf8ad28eef 0x21ca57ac0650eff) (w 0x207257bc66d0eca 0xfbc515481d8376 0x2bee176831a95f3 0xb5457ec1650611))) (q (q (w 0x98c1fa80ae95ff 0x100a057c0ff018e 0xacc46848299052 0x2b5e12a8ad691a3) (w 0xf4e12283d30a15 0x1f8a580c2410a15 0x1f242ac47e387ea 0x1bc1d9837e9607)) (q (w 0x10a2582c109085e 0xe2c21a8b0786ca 0x1fba584c39b08d6 0xccc5654b0b81a2) (w 0x2c361f9842a8667 0x20c2587c06f0285 0x204414c4831820e 0x2c4621a847a9023))))) (q (q (q (q (w 0x502589c0d104f9 0x24e258ac01f0052 0x11ea58bc0410086 0x1ec0a143898712) (w 0x2c6e0b081429633 0xdfa58ec5af0391 0x1e8c145407380e6 0x89611284fc963f)) (q (w 0x92a462c34b1189 0xb9440b4247848e 0x14ac3ea424b85c2 0x5b43584b21889e) (w 0x2fc2b94b2382ea 0xa8c0a84b25816e 0xf641ee838c964f 0xf76326827087b3))) (q (q (w 0x15020aecb2702b9 0x42c217464d856a 0x177c319876e964f 0x2cae26884a69653) (w 0x12a2347c0d30d1d 0x1fb420d4b2d8646 0x2cbe02f81368fdb 0x9f258bcb170285)) (q (w 0x22c420d4b318a4a 0x2b961f78ae49163 0x15524eac9d5096d 0x14ac4b84b33911e) (w 0x2bee0bf8afa966b 0x19b251cc44d1471 0xe4422c4b3791ea 0x2ce6227856c88b3)))) (q (q (q (w 0x1f8a59dc0750289 0xfbc34547e381fe 0x2cfe2f08970967b 0x2d060a18311052d) (w 0xf7a4c6c0091319 0xe441c743df814a 0x2d0e0b68a50871f 0x2a9a014c0291559)) (q (w 0xe2c23e4aa7870e 0xfc4552447988f2 0xeae1e283aa88fb 0x35a4c0c0a51301) (w 0x27e41ff4aa58012 0xf0c02b8997164a 0x2fc1b783710792 0x111c226838493f3))) (q (q (w 0x229624d88a4955b 0x1ab64c586ad0d95 0x173a520ca410e3d 0x85c14d809f0b16) (w 0xa2c0f1827304de 0x1d942de88f51146 0x9ba2e7c1bb04aa 0x23d42e781e30402)) (q (w 0x173e0dd82550b7a 0x296410f880d03c5 0x15c2406c9f10376 0xa2c00a858b013e) (w 0x1dd43c082730952 0x9542da85b3104e 0x29660dd81970936 0x95447a87e70b9d))))))))) (q (q (q (q (q (q (q (q (w 0x198428084a68b9f 0x7940f185cf8b9e 0x126c0dd85c514b2 0x27c40cb8255101a) (w 0x78c2e789f08fcf 0x173e24d81bb03ca 0xa6c2e189950c29 0x1dac2a98207043e)) (q (w 0x186430886a90a7a 0x1dbc31686330f12 0xf9412e80ed0142 0x87c14d85c28143) (w 0x14f43b58553040e 0x18b431987890d52 0x15941a380f3083a 0x2a722c4c5870b12))) (q (q (w 0x14f43b582070536 0x18b431987890d52 0x14f410385c28c23 0xa6c17286830d22) (w 0x9ac06046158506 0x18542ab86a30c32 0x184420c83450c2e 0x3a42b585710ae6)) (q (w 0x10ca135c58901e6 0xa6c277860f028e 0x1aa42ce876b0aa6 0x1dbc319862f0c22) (w 0x220c1f280a104d6 0x28618f83250646 0xa0c2b986170d05 0x1dac1a3834501da)))) (q (q (q (w 0x1df43d584190836 0x15040508400828f 0xc940a386910c3e 0x185a050c3e50646) (w 0x81c28d85c709a2 0xd14141829b05ca 0x106c3b5853d0a82 0x1df43d5869b0832)) (q (w 0x2841ff861f1076 0x67413940a187ca 0x9ae4bb83fe828f 0xa0e0de805303c9) (w 0x10ce1398ae70951 0x146e09887970edd 0x12b601584ad0675 0x12d22c4c06d0015))) (q (q (w 0x3a4099459d868a 0x185601881c48c23 0x12923cbc34b1125 0x203628a832109a6) (w 0x976076825d0515 0x3062b285870181 0x4fa441c0cd11d1 0x2c4a474c0ff018e)) (q (w 0x2c2252cc0d1155e 0x4840f78903039e 0x2b6c0a0817f0626 0x97c03a8005028a) (w 0x3440d3827f0586 0x48634785250f66 0xcea0e6c1cd03dd 0x14941cd84130996))))) (q (q (q (q (w 0x6a606881a904f6 0x3440f683170289 0x7ea0e7c1210352 0x2c0368247039a) (w 0xaf40e7827d04c6 0x48406881a90582 0x6a617384848243 0x5ae36c816b0d5d)) (q (w 0x3a407680f30181 0x85410e850a839b 0x7be2888ac2839f 0x19c2123c7750c6d) (w 0x80e283850b0406 0x10ba189c7c912e1 0x205a242c04b009e 0x12a4253839309aa))) (q (q (w 0x1ce19a80728727 0x1ae002806b10e1 0xd462b9860106a1 0x1a3e34e85f3060d) (w 0x4d23bcc2570ef1 0xe4424347b382ca 0xb7457e43918916 0x211c0b688c68f93)) (q (w 0x16c40e3487185ba 0xd40ab45b18ae2 0x2dc592814902aa 0x15bc2cf863b08b2) (w 0x122c1c883a7070a 0x192c2f485a1090e 0x15640b683090be2 0x155c29988430ed6)))) (q (q (q (w 0x12e201ac87105ba 0x2a3c35541498692 0x5b416e803502ab 0x126c27489d4806b) (w 0xe9e2b2858282af 0x6860d085710b55 0x7162e185af0389 0x142a22cc3cf1099)) (q (w 0xb3452d456f879e 0xdba2c1c309061a 0x12da2cfc3c30682 0x168641f828b0a2e) (w 0x13d41728b331145 0x44421544f58382 0x65c139463b87ea 0x2a3e05e86e490e3))) (q (q (w 0x2b6056844102a1 0x546292810b0525 0x682220c10b12a9 0x68613782710026) (w 0xd141a38b250c2d 0x7d40fc82c6953b 0x2abe04f80c083eb 0xa5c14981cb1169)) (q (w 0x2b0e06689be916b 0x105257ec31f1125 0xc52584c335019e 0x75c25f4315832e) (w 0x251429289b29667 0x2d160688aab04f6 0x512050c52b0141 0x228a5a3c143014a)))))) (q (q (q (q (q (w 0x13a42b74b498376 0x2d3629587949697 0x13a40404b4f8f56 0x2d4e05e813296a3) (w 0x2c1e57883ef160d 0x1f9a455c8ab0cfd 0x2d2413782e1040e 0x20fc3c0882704aa)) (q (w 0x16d43ba84a70b66 0xa4a5aac49b032e 0x1422560c2911582 0x12c4d04b5789a2) (w 0x268608581428097 0x28a60b980e91451 0x2b6a5acc25f14b1 0xc2a5adc46107de))) (q (q (w 0x10aa5aec2dd02ca 0x40c14b4b5f908a 0x81410384a696c3 0xaa415785c696c7) (w 0x1f763ee830696cb 0x2d9e12b82590af9 0xc2a033c3a700cd 0x112c29e43a782e6)) (q (w 0xf3c427452d8a5a 0x2da603281e8909f 0xd92579c04f15e5 0x9b4186404f809e) (w 0x22cc33189c296d7 0x2b4442087e696db 0x195415a82ad032e 0x19f42ac47e789a2)))) (q (q (q (w 0x3a416b8ae10f46 0xa2404f81a09083 0x70c12a8b4904e2 0xac445c88d1105a) (w 0x1aac47a87650a56 0xb5c5a686a30f12 0x20fc2a2854a8343 0x126c34886970d32)) (q (w 0x2dbe1a289a68a97 0x2b445b8cb4f0cad 0x2dd61e7848296e7 0x20b428482ff0f29) (w 0x19a43c486750d4e 0x13a42688665107e 0x242c1b742ff8a56 0x11ac207490b894a))) (q (q (w 0x2d861658b6096ef 0x2de626a84d3102d 0x1e8433ec7a30cf9 0xb5c07487fd0f47) (w 0x2df62a5853c96f7 0x1fa629e87e911b9 0x269a5bfc88512e1 0xf2c2864b8185fe)) (q (w 0x2e1615383069707 0x1a9428a86670b39 0xd14274897116fe 0x2e1e03481428b3b) (w 0x20b25c4c19704dd 0x1ffc1834b8b8d1e 0x1241b24b8d969a 0x126c0cb8b2a971f))))) (q (q (q (q (w 0x2e4619184029657 0x4c25c9c24d0b85 0x95c1374b9581ba 0x2e662798552972f) (w 0x2122536c01514d9 0x2a425cdc0bd0646 0x7a2548c3230896 0x12a25cec193046e)) (q (w 0x2a125cfc1990656 0x6cc1484ba185a2 0x2e9603283749747 0x2e9e2e181b90ad5) (w 0x27a25d4c241060d 0x121e243848b0892 0x2eae29782ad0a7d 0x8ec1834bad902e))) (q (q (w 0x18fc22b4baf8566 0x113424644578b92 0x18fe3e681c68b93 0x1f3616d82d10b89) (w 0x5125c2c2411709 0x6cc25d4bb1803e 0x2ed628784b69767 0xae25dbc4e912e2)) (q (w 0x12da0f9c1f30bc6 0x50210fc21b043e 0x77413745e3819e 0x1d9447a83071146) (w 0xc8c3e94bb98be6 0x2eee05f856a8fa7 0xffa4f3c60f13cd 0x14fa1cac329072a)))) (q (q (q (w 0x14c434144dd89ba 0x7a410a81c8977b 0x17c0f44bbf83ca 0x2f0601d81e480bf) (w 0x80a5e1c52f0a7d 0xb5c2aa420389d2 0x2f1e2be890c978b 0x2f26157819b04e9)) (q (w 0x13725e5c301108d 0xaac5e144dd8566 0xc941a08892979b 0x2edc4e388229127) (w 0x14a45408292938f 0xbac17781fa9503 0x29ca5e7c29305d7 0x4c0f44a73801e))) (q (q (w 0xea42834013801e 0xabc13a43a9874a 0xbdc17a4bd18322 0x2ef217bc5e705eb) (w 0xc8c18f8893153a 0x299a2f3c0b707ca 0x6443c84a6785c2 0x155a3c8c19704aa)) (q (w 0x170a54ec5330536 0x184a5dec2390466 0x2e5a5e9c4530896 0xb642e14b97855a) (w 0xa1418342cf859e 0xc7c1a3889297ab 0x2f5e0c086d89127 0x7925e0c0331781))))))) (q (q (q (q (q (q (w 0x2f0420e8037005e 0xd1c02b8370883b 0x28460768a1086e3 0x3d25e0c25b0d05) (w 0x281c09f40f5813e 0x2f062978bc097b3 0xa5a5edc18b0dd1 0x9042864bdd8226)) (q (w 0x2f8616985c497bf 0x1b1a5f1c17f0db1 0x144c1374be5817a 0xaa415785c497cf) (w 0x2fae086800a97d3 0x2fb636880bd0e35 0x1c745f7c0bd0da5 0x2f5e5eb86e88e3b))) (q (q (w 0x1b645f8c17d0d5d 0x12ae26884aa97e7 0x9ba07ac0bf01e9 0x1aba5fac2af0336) (w 0x13b42854bf78312 0x71e10d81c697f3 0x2fee03681010275 0x15ca57ec32515f9)) (q (w 0xe525fec0b50176 0xe563ba87d70936 0x4fa5ffc4f10a11 0x1962600c1030302) (w 0x24142854c038206 0x244c5e789cc980b 0x263c3754bcf84be 0x1408380d6931f)))) (q (q (q (w 0x1aa45db4c07814a 0x302631886330cd2 0x20b2442c88512c9 0x1f4456947b58f6a) (w 0x2b4e570876e8fa3 0x28761d583411439 0x254a4d5c4e91355 0x1eb43fe49019202)) (q (w 0x28622780a09817 0x1baa606cb4f0d21 0x19a44d34c0f8992 0x1bb41a287630c62) (w 0x304626286e307ca 0x1baa609c5f30d01 0x1f645ba4c119822 0x2dd260bc8dd182b))) (q (q (w 0x132460847c58f8a 0x19a44d386ec9823 0x30661f284190c62 0xe12608c4cb1821) (w 0x17641444c1b97fa 0x7fe0ff8508983b 0x307e27681c1096d 0x25622adc55b07fd)) (q (w 0xffc2ad883b0a1e 0x304c185455b89a2 0xeac301859e92b3 0x308610e85548b3f) (w 0x170a54bca970269 0x8d45ff4c23846a 0x309602a813297ff 0x22d2280c5010a69))))) (q (q (q (q (w 0xc8c2ad48b585ea 0x309e22783e50ab7 0x1ff2614c18f15a1 0x264c0054c2b8d46) (w 0x30be2b086e0985b 0x205a618c4ef102d 0xd42619c4530896 0x132c3714c3589de)) (q (w 0x1f9427f88fe986f 0x120c22783e50a56 0x187c3eb87ab0c8a 0x30e622783e50802) (w 0xd143b1850f075d 0x12321d7c4e90b3a 0x120a3b1c17107aa 0x1a323ecc4010fb2))) (q (q (w 0x1e5a346c143168e 0x17844114797869a 0x247e48f89de8bc3 0x19ca61dc3d50a15) (w 0x91418546739652 0x3c43394b2982ea 0x15fe2bf83068ce7 0xf540ba87db1651)) (q (w 0x2f861668be0987b 0xa6c0f9c20503e5 0x31062ae86e8987f 0x914602817511b5) (w 0x19d428348db87aa 0x15743ac4c438756 0x311e1e58456988b 0xc9419185730c2d)))) (q (q (q (w 0x122a30bc82915d6 0x173a482c507120a 0x6543c84aeb907e 0x65c191882a8f23) (w 0x1df444984189893 0x20a430b85cb0a62 0x100230bc3e504e2 0x20a60cb87eb8fd6)) (q (w 0x1b8c449c4c30dd9 0x16de2db81e89897 0x13e41dc83bd05f1 0x1864298879689f3) (w 0x1dbc563862d072a 0x271a30cc49b07ca 0x20fc3d5841b01b2 0x1e5c5bf4ac78efa))) (q (q (w 0x2dd2626c51304b2 0x30542004c4f8c8a 0x131c3934c1587ca 0x16f45754c518e42) (w 0x65c25386610cae 0x27ac3cb4aeb8936 0xb0c36e47978832 0x27ae1f28c168587)) (q (w 0xf943cb80ed0edd 0x19ec2b7479789d2 0x1a9c5cf8796982f 0x19a43ba83950c66) (w 0xf944f286650cd6 0x1ebc04d43958936 0x5c4597409b841a 0x18ce28b882e82e3)))))) (q (q (q (q (q (w 0x16bc5de47979892 0x1e5a3d7cbbf03d2 0x4ca3cbc1970646 0x297c36e4a7d94fa) (w 0x23d432e863694bf 0x299231bc6290c4a 0x28e450c8053078e 0xf9409a87b70916)) (q (w 0x190c31a859b0176 0x4ca3dbc76f0efa 0x6e44584a659212 0x1bc09d48b181e6) (w 0x2cbe3558bb680df 0x2e7e41f87ab176d 0x20723ffc7ff108d 0x18244fc481d868a))) (q (q (w 0x106431686310fae 0x2c941fe8aad0682 0x2b4c076881d0c2e 0x185e1f282551162) (w 0x187c3d58bcb1561 0x19a423c3e50802 0x16f448681e90062 0x106445f863502ea)) (q (w 0x106a20cc241032e 0xec01c88b30c56 0xd46120841906a2 0x23d413a88470fd5) (w 0x18ae1f284010c52 0x142a3f5c1030279 0xd441e384ef1156 0x269456843518482)))) (q (q (q (w 0xabc55a85e8908f 0x22ce01a888705ba 0x197446282d10725 0x172c2e8877d156a) (w 0x6dc26a8c4d04e6 0x20bc5b688470656 0x9041f2849b09d2 0x65c3158447089a)) (q (w 0x18ae08181428727 0x1b8c37583931125 0xe4e2ae86e91262 0x6d448685d71145) (w 0x2f543b7489385a6 0x172c413877d0bd6 0x15c45f4826f10f2 0x65c12083e51162))) (q (q (w 0x18c243cc89304aa 0x27a420d84ef073e 0xf9459280f5155a 0x10721cfc447017a) (w 0x1072316c5b50c5a 0x1aac35285bd0c5e 0x18c62788c30883b 0xaa4287841d0aa6)) (q (w 0x1dd431c84a9055e 0x111c459839f0c5a 0x9041f283fd089a 0x2fc05b819710f2) (w 0x186412b85c4873f 0x15c407a81b709aa 0xd345a18b6d108e 0xe7c1a8841909d2))))) (q (q (q (q (w 0x2dc05f83e510f2 0x1ba41208197017a 0x1aea1a8c55d1262 0x2d0c46d86ff0fd6) (w 0x904261875d09d2 0x36409e86ba873f 0xb5c56986ff187a 0xe7c39382550ce6)) (q (w 0xd443a087570e3a 0x157449883930162 0x130436a43518db6 0x19ec5ef439389d2) (w 0x106626386e2873f 0x208a20ec2dd0de5 0xc2a30ccb49111e 0x17a40f08083011e))) (q (q (w 0x17743c085b90442 0x161427881b51172 0x9042b8856b17d2 0x10641a8408385ae) (w 0x7860298134811f 0x27f2047c08f0db9 0x23c2110c17300ca 0xa7c163435182e6)) (q (w 0x16161e78220858f 0x23d41d58bd1102d 0xf941d786ec8c5b 0x179c12a80f48ce7) (w 0x1df444383ff0ede 0x190c1a385f30fae 0x2dd43e2864f0c8a 0xdc207ac0bd07ca)))) (q (q (q (w 0xe14592834710fa 0xff422684470b3e 0x24c412083e501ea 0xb4416d862c81eb) (w 0x15bc42686810cea 0x904369839306e3 0xdc21c9c3cf0442 0x15fa1b8c3cf0482)) (q (w 0x7f42bfc6710f9a 0x185c393810305ee 0x13c4277860f17d2 0x14e445986ff06e2) (w 0x111c1c983cf0482 0xf943cb8c15089a 0x15fa17bc4c11262 0x16e44f0457f8c1e))) (q (q (w 0x2f4417a85d1052e 0x40c2bf81fd0322 0x185c17b87010e52 0x13bc459860f17d2) (w 0x111c1c9837109e2 0xf3c1d78c15089a 0x1e5c49882410a72 0x7f62ae86e907ca)) (q (w 0xf141d584ef133d 0x7f407a86e885ef 0x8d45f440f58aba 0x3d607a86da83fb) (w 0x4c1b8c5bb13bd 0x3d436e4393801e 0x2abc2de801281eb 0x4e19183750c1a)))))))) (q (q (q (q (q (q (q (w 0xb3a07ac0f5011d 0xb3e16a82d9163a 0x231a16cc19104dd 0x1f74138457f8ffe) (w 0x2b0a2cfc25505ae 0x5b455f45bb84be 0x185e28f8a808bcf 0x173a316c3c51439)) (q (w 0x19430845cf832e 0x19c62588c4a8c23 0x27341fd81231549 0x764002893105fa) (w 0x3644e0825f052a 0x146e49881730a36 0xc741e089dd1831 0x1abc2018b0100f2))) (q (q (w 0x2b1c46d861f0cea 0x1b8c37583e509d2 0x10644988c4b0d82 0x3d43388c410a36) (w 0x1bb41ca86ea8a37 0x1e5e0dd81568edf 0x2754355851711dd 0x13a43f5c8230f8b)) (q (w 0x3644a786bc8fff 0x1b543808ad3187a 0x1dba426c2d70eb2 0x146c36f84c3098e) (w 0x2e4228dc6db0dc6 0x1614374476f8fae 0x154243cc55d1262 0x2ae42678617057e)))) (q (q (q (w 0x1b642228bdf01b2 0x27ac44383cf0836 0x24c4120825f07ca 0x1df43d5867b0dd2) (w 0x18a430f86250be6 0x21e436083e51722 0x1b7c33984c10dd6 0x1742b946178aba)) (q (w 0xc8c4f5891f155a 0x3cc07686eb07ca 0x1ba412082f715a6 0x19ce26089310c2e) (w 0x24c443cc81d0dd9 0x157430b867310fb 0x304407a851b0db6 0x1e9c44789f28a37))) (q (q (w 0x81c284461785ae 0x19ce0d98810840f 0x9ca2c0c5810b21 0x21542d947a7832a) (w 0xc22408c1970b6a 0x14c440b457f8afe 0x14e43db86da90ab 0x5cc36047b78d82)) (q (w 0x36437487b71163 0x146c3dbc0b1179e 0x22ce1b4808f1262 0x2ec36f81cd15a5) (w 0x1b040e6c2691262 0x1f4428b8928917f 0x22cc45f47d181d2 0x23e1b4851b011e))))) (q (q (q (q (w 0x15260dd854913c9 0x3023dbc7b71261 0x1304369801300ba 0x27c07983cf0482) (w 0x1b1c40e8ad30daa 0x24c40e686cb0d8a 0x3d437487b704d2 0x2142047c51b011e)) (q (w 0xdfc1e086e907ca 0x5841fc838b06ce 0x2a6c2a681450a4e 0x194c41880d901fa) (w 0x22744e6891304f6 0xfec20b80f504be 0x127c2af851b0162 0x30604784c70986))) (q (q (w 0x1440b082411489 0x3644268141027e 0x7360918ad30f62 0x1bc4359817d027d) (w 0x2b4c3d88c3d01b2 0x2c436f82d7039a 0x29120e6c9310986 0x50409f805102c2)) (q (w 0x1524263875686cf 0xb5c120836701b2 0x73438887250eb2 0x146c05889310986) (w 0x1b8a060c0c1011e 0x190c36c8ab7079e 0x3641f2841b0efa 0x24c417e89cd0206)))) (q (q (q (w 0x146c07a86e90162 0x1b8a0e6c08f0182 0x174557436790f2 0x1bac12083cf0026) (w 0x1a8407982690246 0x312a009c93105ae 0x1b7c0098741072a 0x6ec3ff40138db6)) (q (w 0xb5c2608743072b 0xfe4260887c87f3 0x1c521fcc9310dbe 0xfe438583af0982) (w 0x73437483e50026 0x146c04780c101ea 0x23e1b881e88027 0x1862009c55d0025))) (q (q (w 0x13c441b40c185ae 0x7365da879481eb 0x171a009cc110025 0x246a1b8c23b046a) (w 0x36456b43f98602 0x152600986e48a37 0xe9a2a6c7990261 0x29ec13946a190ae)) (q (w 0x1a8238ac25901be 0xaa41578a5b0f9a 0x14c53a46a1832e 0x90441c8a7f0d42) (w 0x1a860b981970e2a 0x3d63e680f50b89 0x37e1f680df0a99 0x3d615482af01e9)))))) (q (q (q (q (q (w 0x2f2413a819d07b9 0x3d60fe80f487db 0x1d020fec827048d 0xc22123c6a10b0a) (w 0x15c42a6c0f50f9a 0x4dc5e480e700b6 0x17cc2cd88f50262 0x5cc06f848b0c9e)) (q (w 0x2f2c13a46a1879e 0x16cc41387ab04e6 0x91a3ccc1e90b6a 0x1a8438542478986) (w 0x91e12387130986 0x1c1426185850e31 0x188c53f4247848e 0x1e622c2c1970482))) (q (q (w 0x65c120873f00ca 0x130c37585850aba 0x1c6a2c2c6db048e 0x91e12385850aba) (w 0x17042d680310391 0xc615482af0436 0x72626082470d81 0x122a123c4630719)) (q (w 0xf3c4fe4585980a 0x157c396862380ca 0x1c162af89188d43 0x31040e484c30d42) (w 0x1c663b381308d43 0x157c384471b8916 0x72636081c90d42 0x722350c0270829)))) (q (q (q (w 0x8ec3e641c9898a 0x184a3ccc309061a 0x106c34483eb101a 0xeae3be83ab0f63) (w 0x2fa21cbc3970675 0x15c42a6879903e2 0x153612b827083e3 0xb2c25f85230521)) (q (w 0x1fb43b9833f09ce 0x1df43d5841b083e 0xcde19b838c8f33 0x2e4095805303e1) (w 0x4940f8412b8166 0x7c605980b901ce 0x1fb403280531869 0x7823dbc135083e))) (q (q (w 0x2dac0f441e181ce 0x16642dc85f10fff 0x4ac12081350b2e 0x5cc3db85990be2) (w 0x1df43d580b30172 0x1ede25886e10db6 0x4940f883cf0fb5 0x130c3db86e10dc6)) (q (w 0x130c095870a8f6f 0x5cc09a848b079e 0x1b8432185910bd2 0x7c4396412b8f6e) (w 0x49424584c3079e 0x1edc2f486430256 0x157c62084c50392 0x2b84447885a8257))))) (q (q (q (q (w 0x1baa0e4c2d715ae 0xb4452d41f18982 0x1b723dbc30d0612 0x16f43ff412b8256) (w 0x5cc12089fb0be6 0x2523ffc065079e 0xcec426c025003e 0x215e09586c090a3)) (q (w 0x30e2b285870185 0x30a1c9c0150725 0x7241c980f3013e 0x6d445143938482) (w 0x9043fc458785ca 0x91435947f9879e 0x15c2b848798482 0x22ce0798a3290fb))) (q (q (w 0x22fe0f4887704e9 0x2b523eec7dd1711 0xa42462c1311212 0x17341b948ef8a4a) (w 0xa2c28a8adc8b9b 0x1f463e885191252 0x9d245ec31d1179 0xc9c25448f195ce)) (q (w 0x3a43e844a98332 0x3523e8c1bb068a 0x24ec308491b814a 0x24a6118830a923f) (w 0x3c43d0867d10b5 0x5b436c40f185ce 0x1e8616d89288cfb 0x2b1a105c20b049d)))) (q (q (q (w 0xeba127c9710a22 0x2e7a1d7c59d0a22 0x344601459d8376 0xc2411d8be090b7) (w 0x9940c14929861a 0x17419389de8307 0x253e02c89489277 0x1ec2174c2e90ab1)) (q (w 0x1eac12747b18682 0x267e435813e849f 0x2696073834d083d 0x107a02fc24300bd) (w 0xebc396441f8f62 0x20a4eac7370f63 0x1bb202ec1e900ba 0x27763718083875e))) (q (q (w 0x16de03185b70915 0x1dd443884a90185 0x3ac289850f11ea 0x186c327864501de) (w 0x16da061cab70bce 0x3ae0ba823f07a2 0x277c5ef84a303d1 0x18242dc83cf0482)) (q (w 0x5d435740ef8cf6 0x3cc076805c82eb 0x9541c987dd1022 0xbdc16b81c901e2) (w 0x65c12086e30dbe 0x90451486de80bb 0x3ce36d80ed8d82 0x14944d9839b1445))))))) (q (q (q (q (q (q (w 0x8fe068827f04f6 0x10542928a9b1625 0x8fc162854f0f7e 0x206c44a423f81a2) (w 0x97c4e9829103a6 0xb5c38342f790ae 0x277416582f701da 0x19412088d881db)) (q (w 0x1b8c36d88b10d82 0x215c07680f304be 0x18e43fb40ed93ba 0x40c038899e81e7) (w 0x2fcc36c89cf0c56 0x3ac357805d0186 0x1bac1e78123032e 0x8fc36d80130dba))) (q (q (w 0x24c437186e901da 0x19cc4b7405d8aba 0x165c2cc85b90be2 0xc8c31040c38482) (w 0x3b615888ce81d7 0xc8c2198519105d 0x13c14b423f832e 0x1de03b85e285ef)) (q (w 0x3b21c9c0d3137d 0x1002076c16505ba 0x2f409843d190fe 0x12a65888ada8947) (w 0x2e9a2dbc9e90911 0x14042aa45e3836a 0x172c47a87ab0d3a 0x14ac12a82710b3e)))) (q (q (q (w 0x10b423b83648a03 0x178c51f459f8856 0x186e12a80b30172 0x1812310c0130dcd) (w 0x594358463983fa 0x58c35a467382de 0x10a20b1c6730dea 0x1dd4530467386aa)) (q (w 0x1efe1918a608e0f 0x19ca3fbc81f10e1 0x148425f467388e2 0x10b421d847a9023) (w 0x13bc2ac443b885e 0x4dc0088406903f 0x1f5c327859b0176 0x3c098482f8c8a))) (q (q (w 0x284c2b98857826a 0x17a42f687810b2a 0x7dc0fc825090ff 0x7e615a82d883ef) (w 0x10040178011132d 0x460988137080e 0x10a2128c0330971 0x14ac5c542d98a4a)) (q (w 0xf344f644b985ae 0xd61588034912b 0x2e3246cc2b1060d 0x29408e499f8482) (w 0x2786062870e93bf 0x27ae11f85151721 0x10b24f6c2410971 0xfbc085844112d6))))) (q (q (q (q (w 0x27e61cd833a92d7 0x10024fdc0b71775 0x25642b74a1d87d2 0x25665a785e88adf) (w 0x27aa511ca250905 0x135c3b849eb817a 0x13a45a14771863e 0x12d2519c241144b)) (q (w 0x239a211c4b70846 0x143c3f848e78892 0x5cc1208a7e8fe3 0x18661738618947f) (w 0x13a429587b50a11 0xacc5f047b589a2 0x29d61b584a494c3 0x284c144805513e9))) (q (q (w 0x16542ed813510ae 0x1dc622987708bb7 0x15c242bc9e3102d 0x108a4fac0b50176) (w 0x29ee30985fd8bfa 0x17743b28669165d 0x2a960328b529503 0x100447f87f10c49)) (q (w 0xad40cd8be68fe3 0x249c5c848ff92ae 0x132493c3e50c22 0x11bc0264aaf88e2) (w 0x2ad60b28802809b 0x29b609a8a6d026d 0x9ea1f5c3eb1781 0x2cc2b44ab781a2)))) (q (q (q (w 0x77e0ef89f6957f 0x104a561c7c113ed 0x9fc256c39b095a 0x2cc0cb8714958f) (w 0x1dd43e983fe8e2b 0x27e44d947d38fae 0x2b4e49281e893f3 0x247a49ec1bb1279)) (q (w 0xac350491f84aa 0x2b7623a8b0c8d43 0x1a82570c2410add 0x2b9e067801d1392) (w 0x20b246cc24111b1 0x1a641378b118a26 0x2b44330865d11ea 0x9c209426f89a2))) (q (q (w 0x2a62013c3ef0056 0xdc09a402b80ca 0x24944a54a9980aa 0xd6c4be492580ca) (w 0x2b4629b86a092fb 0x178a58ec49b0865 0x65c58e4b2f855a 0x2d0e1e28c46963b)) (q (w 0xcda5a7c46f1619 0x32c2084b5388ea 0x12545d84b6b87e2 0x2c4a5c4cadb0826) (w 0x2c1be80ab095a 0x125409f8aab028a 0x1052055c4111366 0x2c4c5558a9b092a)))))) (q (q (q (q (q (w 0x14941f8800b1226 0x2cc45c440ab8156 0x10b2055c0ab15ce 0xecc1f0437d81fe) (w 0x251e3b3894687c3 0x1aac3fe49b38916 0x1db43d689529537 0x14543f44ae78a56)) (q (w 0x254c34b8545094a 0x30ca5c4c52b0fd3 0x12e427782ab0566 0x12e616b82410102) (w 0xa625c5c4ef1865 0x12d40d9833f107a 0x140c53d44b5896e 0x17f42e145039472))) (q (q (w 0x9040b28a508bfb 0x30245408b1e907b 0xb5c1ca4a7b8376 0x2c7e00280d4872b) (w 0x6660cc80bb14fd 0x136a53fc60717bd 0x45c4aa4ba785ba 0x151453a87bc9763)) (q (w 0x126c3488697107e 0x2ede02d837494eb 0x2eee479860b0975 0x2efe22783e51561) (w 0x1e2e227878b0905 0x1602343c68717a5 0x146449780e50372 0xb841728a4a8b03)))) (q (q (q (w 0x1f163e28554925f 0x1daa525c31d12c1 0x8e428647a38f46 0x149e21e85269783) (w 0x29e05280a70856 0x10c238cc7190919 0x1542b54431822e 0xd0c57e4bc980b6)) (q (w 0xb5c4974bcb8692 0x2c360828b0c925f 0x2e92214c3ef0851 0x29b603281e114da) (w 0xe2c1d8842908c9 0x41409e43b18732 0x11960b3848a827b 0x140a3cec79d1789))) (q (q (w 0xe1c1c445039432 0x2f4e1e184828713 0x27fa5eac2e71605 0xd8421649ff8176) (w 0x99c088829497c3 0x275e06789d697cf 0x300e216833f1119 0x291a383c7070ced)) (q (w 0x22044aa4c058eea 0xe2419d488195e2 0x304622f838c9813 0x1fba58fc009163d) (w 0x30561f78adb1102 0x30663ba878914d5 0x1422115c22b09f9 0x29e227ec4e90e0e))))) (q (q (q (q (w 0x2e42383c335130e 0x1f5c19184d11152 0xf1440b48a98eea 0x25bc5d28509043a) (w 0x2e455f4c318482 0xbce08282f2957f 0xed4216837b0af5 0xcfc5d98a8286f7)) (q (w 0x45c215842f0a4a 0x36c070856a8af7 0x38628a843281b7 0x27da1fbc3f7086d) (w 0x30c09b44379266 0xbac48188f88187 0x24ce0b286d891f3 0x2c541c1071375))) (q (q (w 0x30e03280c29767 0x1c3a61ac6210dc9 0x276a387c70d0026 0x1ab40f389db8482) (w 0x2241ed809683cf 0x1ae40b486fc8113 0xa240e3828a87b7 0x27d41f48b90838f)) (q (w 0x16c2d385ab0aca 0x27fc203456580aa 0x16ae0c0862a8b4f 0x2c324ffc4731761) (w 0xbbc41a447588ea 0x2c360bf8bfa906b 0xdf2026c3f30099 0xbbc47c437d87ea)))) (q (q (q (w 0x2c5e0838b1691f3 0x27e21d8c3b30761 0xc8c3e949f981a2 0x66602c81988fa7) (w 0x1a94092862f0835 0x106e27489710faa 0x2e521e4c3c90b91 0x16c02a857317fa)) (q (w 0xbac14845c99402 0x2cee0668b3a9403 0xa6e14e829b0511 0x1e3a14ec0cd04fd) (w 0x2984185478f81d2 0x1e4c4fa8a5b0b06 0x7862cd85f303c2 0x25a22c1c4b9116d))) (q (q (w 0x2e423c9c173128e 0x1a9c3ce494787ca 0xb5c33686690eca 0x296e53f8a308f3b) (w 0x64c2da87751659 0x145c12d85e3173a 0x2a530c289051a 0x2e742f14a7f92f2)) (q (w 0x3052596c24114ee 0x1f125cac491092a 0xa325d8c1bb09d2 0x173a146c96f0bae) (w 0x2d5414585dd0cd2 0x18a428b892a8b9f 0x2f40cb89eb047e 0x1f5c3ba89849257)))))))))) (q (q (q (q (q (q (w 0x18ce319882a930b 0x2fa24f5c1bb16d9 0x90c03348939126 0x29ea033c1e503c6) (w 0xbc44b34a7b81d2 0x27e42928a5897f7 0x2cc24fcc4c30982 0x275e06889d7003a)) (q (w 0x97c06680c71859 0xf9c1f48afc94b3 0x2c3a623c4070802 0x97c14a4b0f8212) (w 0x7600e800a9893 0x312e3718a790dc9 0x20ec2df869b0a59 0x265c1a98b910bf6))) (q (q (w 0xf2c1e280370966 0x14240998a7711be 0x181433b850d12de 0x134412085930b6a) (w 0xde03283231152 0x13443b88bc31861 0x1dd433b88d30646 0x20ec548865d0d32)) (q (w 0x2ff41bb43538cbe 0xcbe4a9832e86ef 0xaac168868f1785 0xaac61983fe8d1f) (w 0x129432f83531076 0x87425f89970932 0x6cc19f803b09ce 0x25bc5ce88df16ae)))) (q (q (q (w 0x16d4302867714ee 0xd4e032824109a2 0x126627681b7096d 0x96e155825b0d25) (w 0x6fc325887f090d 0x8d41d388070be2 0x17120dfc17301d2 0x220455143a793ea)) (q (w 0x222453644ed87de 0x8dc48384dc900f 0xf941ff44dd8566 0x17241c243ff889e) (w 0x1434102894c8b93 0x21fe11d84d5061a 0x67a454c0e51849 0xedc5c7419f8aca))) (q (q (w 0x98c063827a8acb 0x254e48186dc920f 0x312536c4e90b09 0x2abc1c64a77882e) (w 0x59c4d94a91809a 0xeae3ba83aa955f 0x2e3e2e587ab0ed5 0x1dce3b981ef0495)) (q (w 0x25c25cecbe10015 0x4245f049ab9356 0x2c4e12f8b129787 0x1bac4e384c10dd9) (w 0x190c075883f0f56 0x113c1e7848d0c8a 0x3ae373810b02c2 0xc5c13d81390ed1))))) (q (q (q (q (w 0x2aca618c25f0622 0x2f459c4a099412 0x188631086ee9673 0x14f22e7c1bb0b9d) (w 0x1f2c32645d58baa 0x1464496464d83f2 0x173e12a85ce989b 0x7ca521caa11485)) (q (w 0xa2c144829b0436 0x179453382b88537 0x100c00b829b049a 0x816102826d04aa) (w 0x111429d88bd0829 0x23a4587800a8537 0x25144b048bd841a 0x266c54688329543))) (q (q (w 0x42c1f78a7900ee 0x1f8c1fa899a80ef 0x2c644bc800b04ce 0xa5a3f1c10b161e) (w 0x2a419c041007e 0x2f3a4cdcb6b0d42 0xa7253cc3f1023a 0xf943a941ab8356)) (q (w 0x113c1e78a0d0fb2 0x1940b2887a8fb3 0x227e44f840690f7 0x1ede3d08be90f6d) (w 0x2c6617e847f0ac5 0x19dc47a87d7121d 0xac4370490f8d02 0x3b629580ec97d3)))) (q (q (q (w 0x119e27184670aa1 0x2f7c2cb88070cf1 0x3140b983cf01de 0x201e134806509a2) (w 0x26240fe80b10535 0x23ca0fec1970eea 0x18144a587af0076 0xa6e0cb80650b6a)) (q (w 0x1344227852b0ba9 0xfbc4358aa28f5f 0x2c5406789609313 0x130c2608be11312) (w 0xf3c3c640cf87de 0x2f824c4c52b09a2 0x1df45624b15822a 0x223424583410c86))) (q (q (w 0x1f92446c065079e 0x1e2447347e5902a 0xc9c1908645111a 0x2aa190ca8b0916) (w 0x131436080ab81a2 0x4fc48b8144911b 0x21b401683ec91cf 0x1acc0c488e70162)) (q (w 0x23d433d85f517fe 0x1c2c524869d0d32 0x2b6415886c50986 0x1b7c44686dd185e) (w 0x29aa0c4c4d1098a 0x189441d865d0d36 0x1b1626286da8d67 0x212c371488d95b2)))))) (q (q (q (q (w 0x227413d818f054e 0x212e36e825f0dca 0x97c06680c71765 0x130c42586c111cf) (w 0x1b7c0c4888d0dba 0x130437585610dc2 0xc8c3598b908313 0x16f40f346b389a2)) (q (w 0x272c04481b30d3a 0x2b44477811d1492 0xa9c4ad8005004e 0x194c5e7820f0046) (w 0x227413d8ab3095a 0x158423e825f0a72 0x25d416489c4823b 0x97c4e989bb0226))) (q (q (w 0x1ab40b784368593 0x36408e80890d76 0x8c0138ad114f2 0x12b43298bcf1396) (w 0x34c153895b113a 0x11f4164800b1222 0x130c12f81230a72 0xc8c255408985fa)) (q (w 0x1dd437586e30dca 0xa440d981e30b6a 0x14e444e820f031e 0x47612082fd04be) (w 0x1b8c37283e50d65 0x31220b7c6eb0dce 0x11cc08b842f097a 0x83e16e887a83c7)))) (q (q (q (w 0x1b8a164c73b0df2 0x83c37f4437806e 0x90416484370e82 0xa444ba897a841f) (w 0x105c0f1820f0366 0xbf412f853902de 0x30bc044811d0162 0x130426281890986)) (q (w 0x5be36f8911054e 0x1bac3728947006d 0x6cc4b785b50fae 0x5bc06b80a5052a) (w 0x22408e80b10dc6 0x13142608c2f0482 0x130c12f81890246 0xde26286db0dbe))) (q (w 0x15843758ad90dc1 0x1b7426284c10db6 0x15743774037806e 0x1cb201bc0370113) (w 0x29639a872f1256 0x2e7206bc2ef1359 0x42c067411d930e 0xcf8dbe))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(8,6896712539471997906047565113270292),(9,16979255381),(12,7674638256168252850309),(14,90719508308102),(16,66800826099900788803485832),(17,125355601207437),(19,118211795525765),(20,887315241612025989),(21,89464311009554755215458329),(24,252559415383350816358554460169),(26,563003284097769503),(27,15503990838),(37,91819959591047),(38,123709756727431),(39,1035941177416278183),(46,9335079439123485098071),(47,1333088032106160145),(48,756683907134595081),(51,6003771518439443305990304754089988),(53,564564738657337360201624461447),(55,7416311777694326096007),(57,7859249834636969386117),(59,7933059328928938000537),(64,563010433339342896),(65,15435751497),(66,67103315944335515105501319),(68,1843324),(71,29319144656560684773179400),(76,11437274089914821238809),(77,905323041642504345),(80,4612122915425703501879),(81,12544200348019135275027),(82,564564738362135336500465049625),(83,8338914727846705537171),(85,1013427026294800537),(86,14161494171),(87,968373436022988947),(96,463906499438485545),(97,3712121709459653035900084634722324),(98,8412530502476195242009),(103,1040449725718011958),(107,1040437629077045423),(109,1787946096174227460),(111,391830761445163027),(112,30528439411059537521967124),(117,453134719287955359277991501897),(118,4612172442924828844057),(119,128452095013246539533721608),(120,5838921759),(121,250084442072927238925756735520),(122,1819489987679658016),(141,67103316034419602213765266),(142,8523364151434700537988),(144,8265100717857529208985),(149,9335092931777203462169),(158,7933005262641651941521),(163,11363649242107861958661),(164,13208332681418627137543),(168,968389931113570457),(170,1724914395572043808),(171,56631627333670),(174,549711270947254738863902572686),(177,864777999537676313),(181,86871083065377),(184,10330613552982870097937),(186,79171347292193),(193,58337681405931214582571153),(204,30528513107957241534947333),(207,462800802240108666146871676859985887830020),(208,563006582632669237),(212,33249039122127751831879711),(213,846776247359053957),(223,309514329482496960372060577817),(226,17531416839961858464342022),(227,767611684168060962188527058950),(228,391848905400557590),(230,14094924821460748320806),(231,202315508604967),(239,1616828004380778528),(240,71947000788486286987382497846445211673),(243,89467890213886743751761958),(247,25636266063),(248,1892452),(249,4575080794195117850661),(250,105565801316527),(251,102816216842384),(252,11363757328498919055401),(254,1032506372676074090985997901865),(255,1657385143259996197),(257,911161349414927624460468600908),(258,4259905168448461562274567280971775180584296473),(259,1657385140105904173),(261,864795044183654568),(262,905323041642455173),(264,486428896494166033),(271,1612345298024652847),(272,29319402933505060692500500),(273,69520245214845787398537369),(274,16040706225),(277,16040706239),(287,30528992889953937791459348),(291,1139532216391082190),(292,106115355779217),(293,3320765255824324354092),(294,1787959290313760772),(295,227061432901719),(296,13208332681416278089735),(301,37781330218942360132517910),(302,1396163716931960851),(309,27808430166968156451012616),(311,4612149944718371233828),(321,10920936384940078211079),(326,180757986115227590320183255062),(327,4612149937021454172191),(333,69121924836688404941639553271671889945),(334,846776246755074181),(336,119859452272786),(347,3579082725450735714312),(349,4575067281746565644332),(351,139100905971886),(353,139101174472756),(355,864796144500637868),(359,30830006760653594594369542),(364,122060220711091),(372,210014103265311),(373,106115691372716),(374,106115691282591),(377,968380033428299912),(378,105015642783903),(379,69520835587228885514117270),(380,549703412597448901392638066830),(383,1616860992615784513),(386,3800322047248834043936),(393,549495785898246176),(394,37782658542155949037494313),(400,170159130087175884729499966158493712588808),(406,25390246441303524251942918),(407,7708117872316524970402188953690116),(409,1031445275377049801),(411,1031444175731146949),(424,29319144665577229876666388),(425,4638869442972640728562332427913961502497120281),(427,1040453574143320214),(430,999917328669073543),(433,122608969900183),(435,8486403041664986177577),(440,224854490431537),(443,252565763055637102942576877574),(445,1035946125889290377),(446,118210788794515),(450,224306412503116),(452,123160269267102),(455,4612235513113841639501),(456,193520556679200),(457,1031441424804364421),(458,56629211357225),(459,1026935627428962436),(461,117112082899092),(463,1914089220629602345),(464,584374197506527094928519495820),(467,25691813696313194063241222),(468,202317387915335),(469,126045754160341371572109316),(470,968384434159108228),(471,6912925769),(472,9298167940976609992911),(474,118211594543254),(484,12986944723789791436832),(488,102770058275970783923052564),(489,1657385140911349777),(492,123709689569481),(493,8264852992934283845665),(494,762589200042650530362150666244),(495,7933059317931674083358),(496,1008928926104912016),(501,124826203002631686776643639),(502,762601591975086493424551100422),(507,1017935026518900883),(508,93091826302137192954470420),(511,12544348973408069525572),(514,309517654471344368206515503124),(524,1876040),(525,302088503004570593076265033749),(526,819741997962616886),(527,107607015973559809901510660),(528,11437274089915626545177),(529,886463599641378489965073776712),(530,1612345298024800335),(532,122060220833990),(536,8191322758108935544991),(537,30528992813381748808515604),(541,8265109732204750291094),(544,999917329071923353),(555,4575224926977527496780),(556,495449290224156720),(562,1585320400517324825),(563,5132068668660552148676269665910956),(564,138553499295956),(566,563009333962178640),(570,120410952949913),(572,123160269340830),(574,1026937826452086931),(578,122060220457095),(579,1837662170403053600),(588,1612345298024521769),(590,222108194734179),(593,10330559516384881221654),(596,67708074105658291420119173),(597,1603350193599184932),(598,959382182773956756),(602,886430054901723552358106718306),(604,309515538629767577527564746793),(621,4612149924927296110624),(622,37783433323410446352719904),(630,8412715214940627599492),(634,549495783079452719),(636,591805161882311353947127013526),(638,486445391383396400),(640,37781330218942909888503828),(641,59490092491933412799072067454686003232),(653,1396198901975277621),(654,138003139313814),(659,1017936126030790834),(662,1711436585126027349),(666,14020088513050138124341),(667,123709890928846),(673,1711436585126035516),(674,3449189),(675,37782658546663396620116021),(676,16980279383),(677,14056914439506230026281),(678,1387141674538803220),(685,4612140932572992127049),(690,126457260597391),(691,562980192541466649),(692,216055242866692),(693,218254266122244),(694,4612100396326377136148),(695,33249039036551113044525088),(696,222652312633348),(697,224851335888900),(698,48664761806122536823029828),(699,15385147558008749203476),(700,1531274456545517588),(701,886432171444276624987261878375),(702,31131979875570177766735876),(703,2398355985748044546068),(704,3062407236757427003399),(705,940872212515377110680519163945),(706,495449290693804064),(707,1396146124611772457),(708,761192459464155268),(709,1612345298024325127),(714,3449113),(716,3514649),(717,3547417),(718,227056063799337),(719,69521167673658756234920070),(720,124833028351988749761298454),(722,3318049),(723,841827035144207538489986850822),(724,3252517),(725,1013410532143865992),(727,3252519),(728,30829305680793252013326340),(731,15054128484548317233184),(732,3481897),(733,1031424932129742981),(734,3547433),(735,216060075294796),(736,216057927548972),(737,217707194990636),(738,222105241501740),(739,224854020571180),(740,5679297543922090788354788400824345),(742,24181209932196912868540424),(743,3800484172986658922518),(746,309521886043794948979329105940),(747,2548009),(749,8539075201123468467066562584715286),(752,24092926014),(753,17531453724441157293981700),(755,3579060207452061687830),(761,3547457),(762,13577366643733887983633),(763,37782658542144953048703008),(766,59485184131476656944752196224475840556),(767,3318087),(771,3023177),(772,3481929),(773,2941257),(775,222657145061452),(776,84628017435285879810891796),(777,217709342736460),(778,10846928735012546469897),(779,3800421128089568190495),(780,463901001746030623),(781,8052884153005523859052699559600149),(784,14362312789),(785,3578997135614587117588),(787,1026930674592751688),(789,824246703410585736),(790,47834058006536),(791,3449175),(792,499949041762123820),(793,30528513261094473681895444),(795,12581165902558564524052),(796,12138444044789535285268),(797,122060220588179),(799,30829748429675369062522886),(800,138542827675701),(805,3514721),(806,37783433282871452972195881),(808,762589200042650530363560067078),(809,8412530547011919970441),(810,563005482785480745),(812,824258248282652820),(813,68726859366448),(814,3481957),(817,2941225),(819,3449191),(820,3481959),(824,1892424),(825,1013428127752904905),(829,3481969),(830,86867928686625),(833,1860053722890649650),(834,959350843269857414),(835,2535531483601038758156160695681028),(836,14648255073431599628292),(837,1139534415078768788),(838,824246703007793284),(839,563009331411771440),(841,19647332235249081641074710),(842,824258248953725061),(847,3137893),(848,120960574595205),(859,900799095143538729),(866,1892392),(898,139094730743833),(899,8523364153085176357047),(903,1139528367697362984),(906,30528586917451534510006291),(908,29319845686869884097708052),(909,3579028655863706599444),(910,8412526029114077519893),(945,1585320401322582033),(946,3547447),(947,2892057),(948,104465887043734),(949,25636610110),(950,210015109963807),(951,15385039467770878173204),(952,14021056788617746817097),(953,14093717841915394056236),(954,3416421),(955,4058770140507771895876),(956,11363577188362718978073),(957,11363577188362450542617),(958,3383639),(959,215426352508498191853126098952),(960,3383607),(961,2547993),(962,18740379584583234373206036),(963,25691961310803128658108438),(964,3416445),(965,4612235510913945960508),(966,4612235516962065317968),(967,1860034480363200537),(968,767540355810700743991263117318),(969,29319845655362829721739286),(970,210014909030462),(971,463926291117563945),(972,15238051037014466945046),(973,26297162171426639578316817),(974,1616852743728062486),(975,194067963502614),(976,1441187618040913952),(977,562997786338320406),(978,1396149973036736534),(979,11363433067675876753413),(980,99516071190662),(981,3383679),(982,3137917),(983,37782658542155947695177748),(984,900825485503291456),(985,10330469432297236119560),(986,563006585048629296),(987,14906410399175761272864),(988,563009333962252329),(989,8322285632),(990,1612349146651205702),(991,13134568225872584286281),(992,3121473),(993,869283249036984350),(994,4501501006573151379494),(995,3137889),(996,1441187618913247257),(997,3121461),(998,222105711403052),(999,29319845709414273399390228),(1000,3800421132487614603289),(1001,15385039471619370197028),(1002,549499634189041696),(1003,3416405),(1004,68916667487500696086454292),(1005,176478126473248),(1006,250083535267882063511752671273),(1007,1932097572630560800),(1008,1878030185027371028),(1009,968384433085481113),(1010,68726859595856),(1011,4612149944718035689513),(1012,309521886043794948981476892740),(1013,495452588020785190),(1014,1720563081526566934),(1015,120960709206164),(1016,309517654545131344502293037076),(1017,990909030104408265),(1018,210015110414398),(1019,267425577478387965482737369108),(1020,3578997148810605830176),(1021,210014908719159),(1022,210015110045751),(1023,29319144643052634670047253),(1024,1855518784765689888),(1025,562985690770702367),(1026,68726389776425),(1027,37886669305523902107442266586803937305),(1028,84122639433780),(1029,1441187618577842208),(1030,1603336998251765833),(1031,11363577185613537116185),(1032,1071983719068778662),(1033,25636487219),(1034,210563859578960),(1035,3320765255823988736044),(1036,117110606307475),(1037,117110136283270),(1038,3800421132488285806633),(1039,25636233278),(1040,999917328266616967),(1041,25636429886),(1042,103366375415956),(1043,3416373),(1044,250091696365813768841123405844),(1045,25692699239112873404039188),(1046,1711436586065633340),(1047,13023815693936053395461),(1048,824256598612541575),(1049,104465886683271),(1050,869295345141883030),(1051,495431697299800096),(1052,30527775292244086355132436),(1053,3514709),(1054,495431695890374681),(1055,3383655),(1056,495443792129089561),(1057,25636331582),(1058,116010759012502),(1059,4058770141607484588068),(1060,15384967400829514850324),(1062,7674732831760427630725),(1063,463924092832563248),(1064,564563529583925776382690467982),(1065,981901830849675412),(1066,4538250364688819142700),(1067,7261357683377394136915135426838572),(1068,563006584780455968),(1069,959367338091864217),(1070,689133764974657566),(1071,824242854582861956),(1072,100615582834820),(1073,3121509),(1074,1391681012522254396),(1075,37783433282875301464145940),(1076,4612100385331260874784),(1077,959350843269759108),(1078,117108257235078),(1079,208915598639164),(1080,11363649242107862130708),(1081,1396151622304153638),(1082,1603411766250586180),(1083,2531625),(1084,92368640942129),(1086,14942191485018731257860),(1087,7464808244169578047040049901731849),(1088,999917329071644804),(1089,815239503753126021),(1090,4612077876679644028959),(1091,1441205211434975263),(1092,3449161),(1093,2892105),(1095,3137847),(1096,549473243091058726),(1097,122105234316147950549901353),(1098,1657385142790660173),(1099,103366241173637),(1100,1661854653530554376),(1101,1878069772278399036),(1102,100617461989524),(1103,1481734860644581396),(1104,99517748191253),(1105,1396149973036736550),(1106,13134545706772720951337),(1107,2695479),(1108,10330505474288394600455),(1109,202866405638224),(1110,210562987032656),(1111,228704928890912),(1112,83569393803297),(1113,11437373169107428777991),(1114,824253301151490198),(1115,208915598712924),(1116,1396151622304178214),(1117,562980193548156959),(1118,968384432951263385),(1119,18135842865286575351300104),(1120,8412616123095850721344),(1121,1026920778988101686),(1122,18135916674775919785852948),(1123,19647332235247982129446932),(1124,1585320401322975264),(1125,4612235510914415558688),(1126,30528955996469640005156872),(1127,37783433354935644885319712),(1128,1711436586065338413),(1129,3514697),(1130,64987621554151017190522905),(1131,12101424440460527869977),(1132,11806479192865823432745),(1133,60479649619985),(1134,12544240884268099321929),(1135,12101392913613734617113),(1136,4612100396326712680473),(1137,8412616117598292582454),(1138,227057338949687),(1139,1040432131384483989),(1140,968373436425642131),(1141,1531305793096949828),(1142,103366375415972),(1144,1607818055877165076),(1145,12101501001654193168409),(1146,3547445),(1147,1026930671908069381),(1148,1031430430359216309),(1149,29319845686892426971840520),(1150,1477234008990990404),(1151,14020912673430744506413),(1152,114861087508179586625798212),(1153,106115557138606),(1154,495455339148869664),(1155,103366240968851),(1156,2531609),(1157,32644723813294625893433412),(1158,10920927390936103985190),(1159,13614079969752927993876),(1160,103366375415941),(1161,99517749108884),(1162,11363577184513824161817),(1164,105559626096665),(1165,810731505945059460),(1166,29319845686869884097691656),(1167,215423631761244696245591810068),(1168,227053513662486),(1169,109960827248721),(1170,250085952787394322802864758806),(1171,250090185208498719256916205588),(1172,14906410399176231149600),(1173,3726625148993387438105),(1174,27808430166941764950343700),(1175,283760315320401964),(1176,2072640),(1177,86865780940825),(1178,19647258394216945212899348),(1179,19647332181193240051105812),(1180,968382783818088601),(1181,12101519029247043510277),(1182,11437445226701668032534),(1183,117112081981461),(1184,139103053717710),(1185,1585328098239717408),(1186,887312492832915590),(1188,10330415389651463372805),(1189,10920927384338228887560),(1190,107598382897330015296585737),(1191,10330415394599735599109),(1192,116556621946973),(1193,106115557081140),(1194,122060220833942),(1195,1711436586065240109),(1196,176480005709886),(1197,138551351550127),(1198,67077457436713),(1199,8302025743298712887456),(1200,118211795779732),(1201,8523364151434700800150),(1202,210015110045727),(1203,855784546461016217),(1204,12986944727637813633049),(1205,69521167687169556727668870),(1206,22064667280066536146149396),(1207,10920801280799883444249),(1208,25636585575),(1209,30829748465705265861550086),(1210,105565935476894),(1211,1535771458297954312),(1212,87971199107205),(1214,1040455223410835663),(1215,123709756727494),(1216,118210788761747),(1217,69521167673658758919274630),(1218,15385039467770273890324),(1219,118209782145156),(1220,563005485268828233),(1221,900799093062967305),(1222,1035946125218201747),(1223,1026889441429913638),(1224,33249260460539738727956502),(1225,109413689344135),(1226,4095641104608263618604),(1227,3136320334185749331972),(1228,563006585048530982),(1229,990909028157923462),(1230,563006582968213545),(1231,4612149924927296208937),(1232,968374535937269896),(1233,815249399827603589),(1234,1540287703248216071),(1235,196819494412358),(1236,202317388111920),(1237,210030746722374),(1239,103366240837765),(1240,126458065182804),(1241,29319402933491865948987414),(1242,563009333223882800),(1243,124807187701924),(1244,968391031027835033),(1245,1040432131183132807),(1246,864796144500588702),(1247,1031423832416747653),(1248,100617462079638),(1249,1612349146651205670),(1250,8412562074958963245224),(1251,1720571882519052391),(1252,1013431422462099592),(1254,864791745917010068),(1255,87421443252359),(1256,116558434312327),(1257,104465887043719),(1258,1035937878343606336),(1259,959366236701008005),(1260,563010431460122641),(1261,105562780344361),(1262,15436677207),(1263,7895918115861831000198),(1264,68916667739741308687400985),(1265,1612345298024783945),(1266,1612345298225913897),(1267,250091091644622525645348741157),(1268,224306882363473),(1269,33249260523575288963399721),(1270,4612140917727907209257),(1271,968389382498754719),(1272,13208364209366676987945),(1273,210013633650719),(1274,1824004580007124998),(1275,1441187618913329184),(1276,8523355128291520618628),(1277,1787975784867209222),(1278,3579028655863706583048),(1279,1013428127954034847),(1280,869295345343234214),(1281,14508622639543973983731720),(1282,31133418937802151447232543),(1283,716156463525970052),(1284,68915450241121648733372548),(1285,436899197338763296),(1286,563005485268770889),(1287,869295345343127702),(1288,1396163717401862163),(1289,1396149973036507155),(1290,968380035039117471),(1291,4058720595962860273696),(1292,1585320401255964704),(1293,10330559504839942021139),(1294,1531274456545263635),(1295,968361341193601156),(1296,12885418039),(1297,3579082728199984545812),(1298,463924092295577631),(1299,210014103330847),(1300,3579060199205053530137),(1301,1139527817807634633),(1302,990909030104211589),(1303,118210855485512),(1304,99135643833552435346219033),(1305,463924092295520287),(1306,250093207781356229803358027796),(1307,7121289989798958989471),(1308,1585320400853245984),(1309,58491711129411381048551171695594168345),(1310,968361891083649159),(1311,29318849387051717337710600),(1312,7932964725840985636894),(1313,562980193548099609),(1314,31132238179530654026563592),(1315,1603350193733673028),(1316,208915598712892),(1317,118211795386437),(1318,968387732626989206),(1319,1711436584052031547),(1320,495431696360144927),(1321,102762089250996396344156183),(1322,13134568224769045602309),(1323,981902929958609095),(1324,896316943308628117),(1325,267425576998894229402222403609),(1326,968361891083722887),(1327,1139516820878950452),(1328,3456752993973010878144018743775766910309826564),(1329,1139516820879220900),(1330,1391626030229389320),(1331,25636069431),(1332,116011094679700),(1334,463924093302210592),(1335,10330505466592283009044),(1336,11806479192865621934111),(1337,1333088032240345093),(1338,115154243088435036375621705),(1339,8412683671043752402969),(1341,463918594066292761),(1342,14508622630532926236950536),(1343,720660063086329990),(1344,20871700518),(1345,1040432131183157383),(1346,210014103388219),(1347,9298167939327208341652),(1348,463906498498789407),(1350,968389382095954055),(1351,116551789518869),(1352,1013428127752880263),(1353,4058747622507218919465),(1354,255035295425001063863829135382),(1355,24181209923189713613799432),(1356,10330505465492771381255),(1357,237502900740151),(1358,25636085819),(1359,122060219670551),(1360,7933059321781978038406),(1361,8412674679794329354372),(1362,84627943648308485461057558),(1363,138553499295951),(1364,563003285909766176),(1365,87971199090823),(1366,1837521980522930254),(1367,29319402933491865881878550),(1368,3579082728200118468628),(1369,8412530547011919970436),(1370,562985690770694169),(1371,959370086871089305),(1372,824256600089026713),(1373,100615985488004),(1374,118211795796118),(1375,1769943792292634630),(1376,8486358058452854882472),(1377,1715907196182929440),(1379,7859258841285797519508),(1380,120960574963781),(1381,120960709206212),(1382,968391031162069127),(1383,12544240884268099248148),(1385,14508622630536774728990728),(1386,1387141674270367764),(1387,1396151622304178198),(1388,563005483121025065),(1389,120960574963845),(1390,120410952949910),(1391,11806208971389683367967),(1392,33249039036551113044467744),(1393,869282149525799060),(1394,1031442526463664276),(1395,563005484932980767),(1396,3579082717203190243353),(1397,3984960646211910934569),(1398,1139528917520588948),(1399,1724939137335443526),(1400,122060220833927),(1401,118211594215559),(1402,215426352508498191853126230041),(1403,1616828004045307942),(1404,1139528917520589001),(1405,7121289985950399848601),(1406,27203967239142594794635270),(1407,11806208974138932191257),(1408,1657385141381111849),(1409,495449290693918752),(1410,64987400661665223802036359),(1411,8486502191235465855176),(1412,990909029500002437),(1413,990910129817165977),(1414,7121204408210355814535),(1415,968384431541919879),(1416,1711436584656011315),(1417,959367338091905177),(1418,1040449725516734599),(1419,968374535937269895),(1420,16912228417),(1421,84122706968609),(1422,31133566403653505653219348),(1423,98966248267911),(1424,563010433071095840),(1425,711647912471830561),(1426,1842018980395655174),(1427,999917328065290393),(1428,1441205211435089937),(1429,13134644787066249322537),(1430,49183484528361592676964044897599504392),(1431,2535452245765937192140834678652932),(1432,116010624778388),(1433,589329282504743889796995547270),(1434,25636610151),(1435,2941237),(1436,4612122914324513988633),(1437,815244452025278597),(1438,1139534415213011092),(1439,24093081703),(1440,7121267462453429715080),(1441,4575224926977527521353),(1442,959370086870941849),(1443,87971199082632),(1444,11437445230550093045801),(1445,1657381294231330864),(1446,210015110357054),(1447,123709756727446),(1448,563006585048645680),(1449,69219231389185426411004063),(1450,10957829906074121445417),(1451,1657393389731881008),(1452,68916630855267512113897604),(1453,1139534415213011077),(1454,1441187618107940889),(1455,999917327058518166),(1456,824250001945468991),(1457,1603336999258267693),(1458,1842007985816510510),(1459,31131795439656287464644612),(1460,10920801280799883427865),(1461,120960574726291),(1462,33249260523574189116170278),(1463,1612345298226176073),(1464,196271215009854),(1465,4612172463818771251236),(1466,193520556802121),(1467,76170591758968490735272132),(1468,4021845121114304888878),(1469,562997786539647001),(1470,309521886117613456522094542889),(1471,549495785227173958),(1472,563006585048711233),(1473,1657384041668223024),(1474,1441255788969967657),(1475,720660063086321799),(1476,37782916814591228576866372),(1477,37783027459023023712354348),(1478,4612149924927296208944),(1479,20737663038),(1480,12544240880419607224340),(1481,17531453733450004876681220),(1482,123709488275617),(1483,1387177408666705956),(1484,210014909030479),(1485,126034243319974085320417305),(1487,27716804646),(1488,210014103412795),(1489,104465887019047),(1490,12101424440460393652249),(1491,4612149924926356455455),(1492,1441187619047702569),(1493,1711436585125765173),(1494,7707625167041774001019491640000556),(1495,1441220604597878829),(1496,549495783549231145),(1498,1612356293946564646),(1499,12101424440460393521157),(1500,1072075721353374567144484126761),(1501,272377942061635888737165819929),(1502,217707195015209),(1503,4612122915425703165972),(1504,1657384041869320233),(1505,1040449725516685447),(1506,1720442135247331383),(1507,49183525182314598539771108573533323268),(1508,1787969185918369801),(1509,31133160651856074234175506),(1510,1711436585125814331),(1511,100617461874836),(1512,11363487112520941248532),(1513,1585320401323024457),(1514,4058720589364112654367),(1515,88520954478622),(1516,5903674260050381160580),(1517,106113677860960),(1518,855784545655709831),(1520,1040449725516660871),(1521,106113677860894),(1522,6715299436706505596949),(1523,118209782268051),(1524,105561505374261),(1525,824246153117745284),(1526,8264952076524132671509),(1527,8412399899736201928725),(1528,88521357598736),(1529,88520953937936),(1530,11363649248705133297709),(1531,123705863905296),(1532,1657381293090275375),(1533,869295345343127705),(1534,1842018978516606982),(1536,1013410532143866004),(1537,532377691032703401500380233736),(1538,1878069771003273284),(1539,954863736451145863),(1540,68917036863791566125514884),(1541,209465354231863),(1542,209465354543166),(1543,1384548),(1544,1013431426824708302),(1545,3023169),(1546,122060556394709),(1547,1914090321282146352),(1548,15385147566807593812028),(1549,27203967239144241109311494),(1550,1873531533537984534),(1551,1612345298024587311),(1552,1720442132025958439),(1553,1783461190459334700),(1554,10330505457795518857223),(1555,4612140935321905438793),(1556,1603372184301789285),(1557,228706807717943),(1558,896316943107244164),(1559,1843264),(1560,869295345544470681),(1561,37782363340203724858834988),(1562,16980295892),(1563,1384520),(1564,563003285574426644),(1565,1657385142521823249),(1566,53330676531217),(1567,4575080795294830805029),(1568,2072672),(1569,4058770132809982533705),(1570,139103656788064),(1571,102762089251001896586608646),(1572,100617462005910),(1573,1040449721489588296),(1574,27808430027330176501858324),(1575,228704928890953),(1576,100062269603894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261c08e826712c5 0x62616e8b0282df 0xc2c486803103d1 0x65c2f585b513ee) (w 0x15c407a40318482 0x1cec0cc8a3f00a6 0x5cc41c81970482 0x1b8c49586ea80a7)) (q (w 0x300c06c89b28333 0x2f43d741e380ca 0x1cd43978739032e 0xb261e781e2841f) (w 0xa5c29284bd0859 0x10de085896705df 0xdf61be84bd17cd 0x47400581d51089))) (q (q (w 0xe2414f8466823b 0xc4417d89750ac6 0x10bc29283f30526 0x74c25e842d0a3a) (w 0x74e1be811d12f2 0x10d427181f50aa1 0x158c1c4847b12ea 0x9941ad831105f6)) (q (w 0x24e414b8b5f0a3e 0x25e40e98c49052a 0x1b7c067837d023a 0x74e2608153006e) (w 0x7d60b687db110d 0x1b5c2af86c90482 0x9961e786d3141a 0x25541da84a902dd)))) (q (q (q (w 0x994372429f87de 0x13040e986cb053e 0x54c36280370dbe 0x42c36041d38986) (w 0x2f3a0e9c6df03a6 0x996360810b11ce 0x5fc37b80eb0e05 0x18c5f940eb8abe)) (q (w 0x65c191808f00c7 0xbee37a86ff0482 0x42c5af84bd085d 0x119c0ac843688cf) (w 0x10dc17d86f6886f 0x1b9408e897901d6 0x42c067837d0986 0x99436e86c5082e))) (q (q (w 0x33e26086df03a6 0xfbc56d83b5048d 0x33e06786c081d7 0x45c50a82f105dd) (w 0x4741fa816e83a7 0xf3c03288cc823b 0x1c0a0b7c1670dc6 0x1bac0b786f7141a)) (q (w 0x5be2af81d30986 0x134429589510f19 0x1cec3a78247879e 0x157c14f816f0e96) (w 0x33c01b86df03a6 0x5be36284c10986 0x74e0a9829f0dc9 0x4da132c29f0df1))))) (q (q (q (q (w 0x3bc36e85970ffe 0x19439780c502e6 0xfbc48c8c02853f 0x105c1e78065053e) (w 0xa7c075873a853f 0x1b72075c4c3023a 0x3ac2b1411d818a 0x3ae0e9826515ba)) (q (w 0x1d2c3a0817311a9 0x3ae26180eb0e6a 0x1c740f185250185 0x1d040628173079e) (w 0x30e09184170e6a 0x258c05883e31721 0x181412f89cd0fae 0xf3c4958a310dba))) (q (q (w 0x245412c805283a7 0x65c05e8031104e 0x1cb406281730dba 0xfec06181d30063) (w 0xdc36f84b101d6 0x130426180cf082e 0x2b4a029c16f0d8a 0x30e03281730482)) (q (w 0x59c075c3ef03c5 0x65c0618a410e5e 0x3aa0b7c3cf01b2 0x5bc39a874b02e6) (w 0x29dc36e86e3079e 0x13042618053019e 0xec167416f8d8a 0xd4449b8a030322)))) (q (q (q (w 0x1bfc0b982410186 0x2f4032892b0e6a 0xfec01887408187 0xc4061811c8063) (w 0x33c20b84b102de 0x1b7c029811701b2 0xc636284c10986 0x97c48880d71205)) (q (w 0x1bfc1e78aae8187 0x3ac3a7416f8e82 0x1c0c1e7892b02ce 0x25ca075c75f0e8a) (w 0x249456982150076 0x65c1e780650b9a 0xad406c84b10dc6 0x157c0758655055a))) (q (q (w 0x1b1406781170986 0xc406186dd0982 0x74e36f8053130e 0x24ac14d81fd0df1) (w 0xab40e981670dee 0x3ac25884d10caa 0xc406186dd0abe 0x14c08b84c3130e)) (q (w 0x130436280cf0dbe 0x36408b84c302de 0x130436280cf00a6 0xb443ee40318dbe) (w 0x1b9a029c2570552 0xc5431040cf80ba 0x8fc28a863281d7 0x183c2778c4282df)))))) (q (q (q (q (q (w 0x1e342e284510892 0x74e1e7852b12ba 0x134432a82b5055a 0x1b9c02e86ef0dce) (w 0x3ae37180eb0dca 0x3aa0fec2f117b9 0x1bac26084c50062 0x131436d84c30982)) (q (w 0x1b8c49d841e81d7 0x180c32b862f0dd6 0x3643b587990d4a 0x7544e989bb0596) (w 0x1bbc55980cb0016 0x130c02e825f0186 0x1942688320847f 0x1cb439a8739079e))) (q (q (w 0x88445087f884cb 0x8fc13286e3079e 0x886261805d04be 0x8fc324839f0d91) (w 0x1bbc1e784d10916 0x17411086cb0da6 0x30c2b142218986 0x8fe12f8a831412)) (q (w 0x11451b809302d5 0x8c10489bb007e 0x32c4e288ed0016 0x30c06b8ab31206) (w 0x1b22104c16104be 0x88410489191162 0x130c36d805d047e 0x1b3c42d86fa8443)))) (q (q (q (w 0x82439880c502da 0x158c2a7899a8413 0x1b3c5418b13156e 0x119211fc25f018a) (w 0x36437d812f0ece 0x2c0ea89bb03fa 0x1b3c05880cb00ca 0x8fc0618b591566)) (q (w 0x88439e83cf0412 0x4be36d825f0986 0x4bc37385490ac5 0x4c3ec86ee83ab) (w 0x189c3f841fd8dca 0xf9400986ef089e 0x7f426187410e76 0x240c05888ed031e))) (q (q (w 0x75406180d71566 0x1b7412f812f0dce 0x4be40386e28187 0x75637586e10d82) (w 0x130401880eb0185 0xc601b86df098a 0xc601880370dd1 0xde03c817d0c55)) (q (w 0x1b22061c1990d81 0x65c0b740a5814a 0xd1c60d40eb8646 0x19452d877f078a) (w 0x156c225845309a2 0x5be00986ef07ca 0x66622d897d10a5 0x13443ba87891201))))) (q (q (q (q (w 0x82601486dc83fb 0x88633b83ab0ce9 0x121c2e382d3037d 0xb3412d41bf82e6) (w 0x96e4ab8bac847f 0x2b5a132c2af0c61 0x10b406c8559111e 0x1584374429b85ae)) (q (w 0xb3643188b6853f 0xb5c04084f10b05 0x134410842cf8482 0x288401842118d6a) (w 0xc8c60c42d3853e 0x9545dc42ef89a2 0x2de45c142fb9536 0x13c42778b63102e))) (q (q (w 0x155c2ac850f0a62 0x2974005431594ce 0x1bac60582ce8643 0xc405586db0dca) (w 0x1304262855d0dde 0x4fa055c6c10dd2 0x1a740b087650a36 0x14ac268882d119e)) (q (w 0xd1e15885010162 0xac41a382fb0e25 0xc426080ab0dba 0xb4c374855d0dde) (w 0x178a055c4c50d82 0x2ac370409f813e 0x13443f440ab853e 0x2a169c52b0646)))) (q (q (q (w 0x1fbc56d80c91786 0x2a8436e42fb87de 0xdf615a8b2e868f 0xa84005803d02b5) (w 0x4144bc82f311d2 0x1a7452442a182fe 0x1b7412a827111ea 0x4fc15380b10542)) (q (w 0x5fc23a81050636 0x1b6a18dc0310db2 0x1aac47a825510e2 0x104408439f8ed6) (w 0x2c1b08b15083f 0x2c41cf86dd11d2 0x4141798979027e 0x295404f439f82fe))) (q (q (w 0x21c41438289055a 0x19543b288f50a8a 0x1a7434b823904aa 0x2d1445b89b50dba) (w 0x1be417d830f088a 0x13441e78be3141a 0x8ac1cf86f10dee 0xc426284c30596)) (q (w 0x111417d409f8156 0x28341e789b50df2 0x96a115c6f709a2 0x13bc22484510f12) (w 0x196c4da88090cee 0xa1e268852b0a1a 0x248c39d89cf10d5 0x56a143c287079e))))))) (q (q (q (q (q (q (w 0x924048800b0296 0x113c4da8923139e 0x25e411784d1050e 0xe7c172817f027e) (w 0x894115810505e6 0x130c04f831b045e 0x2460558031098a 0x214204fc1051499)) (q (w 0x2ddc21483b10776 0x1be435882fb07de 0x8ac506824317c6 0xd6c04f86f10dee) (w 0x11fc04883870716 0x1314261855f0156 0xbec37240918982 0x2b9c0558445089e))) (q (q (w 0x130437580910062 0xd8420f8be08123 0x217447481430016 0x4144bc414b882e) (w 0x8ae2af86ee844b 0x2462af80910ddd 0x74a124c22b0dc1 0x28343a941d389a2)) (q (w 0x24405580310142 0x2aa050c6710982 0x91e1248671048e 0x122c125823d02ed) (w 0x19ec325876b0a1a 0x1a4434c869b0f56 0x13c4295825b01e2 0x1f9427785bf0b46)))) (q (q (q (w 0x27e40148414847b 0x91c11e86dd1012 0x1e34222844908a2 0x14ac05084c50062) (w 0x19c426880ab079e 0x24437386e10492 0x1b0426086eb0dc2 0x65c26885d48053)) (q (w 0x2ac58c80288123 0x8f613d86dc8143 0x5f44e7888317b1 0x2fc43e8892848f) (w 0x3ac3ee808f016e 0x3ae16b8255032e 0x1c32031c0630289 0x18a125c70b0646))) (q (q (w 0x2e1413f405180a2 0x23c077818f0bde 0xf3c19181f500a2 0x1b7437282d70482) (w 0xa40f880ab0062 0x1b9419180ea80a3 0x2ac018824100a2 0x131436d81f10052)) (q (w 0x221c36c40518dc6 0x8bc04b887880c7 0xeec49085e900c6 0xed421480d90766) (w 0xe3400f835b013e 0x2bb4551802508ba 0x1441f7896105f6 0xc426280290156))))) (q (q (q (q (w 0x14605081f10942 0x18e1f78bc310d9 0x143425383cd13cd 0x1fec5338b790a1e) (w 0x1eac3ba867b1086 0x17ac2f784f109de 0x90418588370bd2 0x220c0a5409785ae)) (q (w 0xc8c27380eb0dba 0x5d437186e508b2 0x2ac04b816102da 0xc416b824103e2) (w 0x18c26286db0052 0x1284067402980a2 0x7c42628029186a 0xa626186c10142))) (q (q (w 0x6fa028c79f1285 0x90c5ab40638c9e 0x2f1438487350d6a 0x16442cb87ab0cf6) (w 0x22dc37540a18a56 0x14ac5e286a30f12 0x1bd457387348157 0x111424a84f90156)) (q (w 0x1d42067c4e70502 0x3ae388873f15ea 0x28b406986a11661 0x6fe5b5800b0297) (w 0x7d638481d50e71 0x1b6c0eac12303a9 0xf3c0328a96845f 0x194077427b8e8a)))) (q (q (q (w 0x4c43af87450b2e 0x246406280e9045e 0xc740ea827a845f 0x8bc07480b1082a) (w 0x48c0fa86db018a 0x27820eac91907f6 0x2b2a0eac1d500ba 0xfbc2148b151812)) (q (w 0xc9c11041f5800a 0x8e40c98bc1011e 0xf3c37584d103a6 0x1b8c3d182e100ca) (w 0x2784047c0e90db6 0xc40ea855f0dde 0x64e26084c50052 0x74e55185251565))) (q (q (w 0x7d40c9c1930dd1 0x64a0eac4c1037e 0x64e0df81d506c2 0x2dec396879b0d69) (w 0x256c0eb41bf81d2 0x27b43a941d5897e 0x2dec37041d78e62 0x8861f781f58dce)) (q (w 0x1eac490876d0de9 0x262c0b1812d0b22 0x36401f8045012a 0x7d458a8be1172a) (w 0x15840e980b10442 0xa4262855d0dde 0xcec1ce83970062 0x2c110840f0db6)))))) (q (q (q (q (q (w 0x157437785610296 0xc45b581930982 0x130c36e84c50052 0x10242068ac6808b) (w 0x34c44081f4812b 0x64e37780290062 0x2540c98a690825 0x2561538461091e)) (q (w 0x104c0c9c525112d 0x74e23e800b128a 0x2aca0ccc3ef0331 0x7d600285250816) (w 0x1cb401080a10c21 0xef406780ab007e 0x1254249844509ce 0x2c422d845f071a))) (q (q (w 0x58c43486e08143 0x2841df8087011a 0xd7c0eb81f51546 0x1114002838d15e2) (w 0x123c249845f08b6 0x131423086ef0db6 0x21e04a80310052 0x2dec39a82110e59)) (q (w 0x22c1058ac6811b 0x23404e884d098a 0x104c18e801f004a 0x2c06980290062) (w 0x256c105402588fa 0x34c262801903a6 0x2cca00cc47d0016 0xa0400c83b70116)))) (q (q (q (w 0x661c684c50062 0xc414081d50325 0x58c0df408b8a42 0xedc0e9895b05f2) (w 0xf8c29080190116 0x75c08f80cf004a 0x2c069838d0332 0x11f436d8095010e)) (q (w 0xa409180310502 0x124c22f845b098a 0x1184377848f092a 0x1d4200cc5610982) (w 0x23c014402593c2 0x1bbc37480878062 0x22e260855f098a 0x1b6a046c0190dd1))) (q (q (w 0x22c046808f818a 0x6426280290982 0x1c2402f86b48117 0x16442cb89210b72) (w 0x58c030818f025a 0x63425f8021136e 0xee423b8af3007e 0x36400583b30776)) (q (w 0xed405880d31102 0x941c68ac706b6 0x17422e84630a9e 0x22c00c81230ac6) (w 0x11f401884c50052 0xfbc01240218982 0xa42b1802100ba 0x1140458019098a))))) (q (q (q (q (w 0x8636e84c10986 0x314097805d0e89 0x1cfc39687410e16 0x131401484c10042) (w 0x114045801907f6 0x1bba00cc6dd0986 0x1d2439f87570ab6 0x1c4c50687168043)) (q (w 0x105c062870b0e1a 0x16d45968872807f 0x7f428c83e90bb2 0x19419180310042) (w 0x134434780290e7e 0x1bbc3a484c10eae 0x13c425c40218482 0x90416b80810042))) (q (q (w 0x1c443ab87330dde 0x1314014803f0e92 0x2cb2010c0310982 0x2ea4509896f153a) (w 0x17ac2ec85b50d46 0x11616b824100ca 0x19fc02ec3151751 0x180c46985f30f56)) (q (w 0x17e16b82410c1a 0x14c40dc85171121 0x13fc5a18377094a 0xc8c02f8a3111be) (w 0x13bc022877505ae 0xf9c406845680c3 0xc8c27780610806 0x18602287750fae)))) (q (q (q (w 0x2d4092876514c1 0x2e4441b86ab0176 0x19429883e70aaa 0x2d0c518408b85ae) (w 0x22c022877500be 0x90402287d700c2 0x1c4439f87570e66 0xa4258808f0e92)) (q (w 0xc420b84c1098a 0x67a010c0210a72 0x1dd43e9867b10fe 0x20bc47d85f30fae) (w 0xf3c32786450c92 0x1c34125817312d2 0x11638887090e16 0x1f5c1448a531015))) (q (q (w 0x181428c85f30eca 0xc8c518826b0c1a 0xa3202fc2d700ca 0x101c2d381250372) (w 0x197433d805c80c3 0x187c31285f30f56 0x17616b82410c52 0x23742d380610b01)) (q (w 0x17c1e583c500ba 0x1ccc191824105ae 0x11406287490e7e 0x1c4a022c4170dba) (w 0x11202ec757018a 0x17400c84c30042 0x131401884c1082e 0x1bba010c0290dba)))))))) (q (q (q (q (q (q (q (w 0x1c34389870f184e 0x1cd2022c7110e16 0x1bbc2278c270f26 0x165a02ec0e90026) (w 0x1d2c0b9813501de 0x3a4032805d0e5e 0xacc0f0806280bb 0x4c37785f7047e)) (q (w 0x1cb43a0873b02e6 0x5ba02ec0e900ba 0x1d5c39989270646 0x11402e87490e7e) (w 0xa40188021004a 0x6426186dd098a 0x1e241a940218982 0x296c27783cb059e))) (q (q (w 0xc8c16b84d10102 0xa401880890482 0x130437286e30dd6 0x17e2688b8880bb) (w 0x64261805d0dc1 0xea41b740218042 0x17633b8605078a 0x8626280210db5)) (q (w 0x18630984ef1605 0x1314014803f0dd1 0xfe2b084c10abe 0x2d4075868700bd) (w 0xc8c1f2862d0176 0x1d5c3a48065124e 0x9402280870e7e 0x13042b0803f0dde)))) (q (q (q (w 0xa401880210abe 0x6426186dd098a 0x8607187b28033 0x9656787d7115d) (w 0xfe10a821d0add 0x22e42ef864b0915 0x18fa022c173079e 0x2fd454c83090552)) (q (w 0x1e0441385990bd2 0x51a02fc5d90bbe 0x2f24031c9491212 0x18406e80e50ad6) (w 0x11341e782550f0e 0x20605e8025088e 0x141a02dc05b00c5 0x13bc26a819b121e))) (q (q (w 0x71a031c6130b86 0x2a5c2cc80550bbe 0x18c2d7824d0946 0x20417082e500b6) (w 0x954012844d088e 0x1762012c3cf017a 0x15ac0e383e90ede 0x20aa031c5af049a)) (q (w 0x164c612408181c2 0x170c5cd824d00c6 0x95417082e503e6 0xdd2031c19b017a) (w 0x39402a87a5114e 0x207c4068996810f 0x1f5c3ba86ab1722 0x73a045c5d90eca))))) (q (q (q (q (w 0x4a42d883750c0e 0x22c50982891146 0x941e78063010e 0x67412a80bd0102) (w 0x1cd446080258102 0x18e05e836904aa 0x170c1e184f71605 0x2f244fe40818c26)) (q (w 0x37416b81730102 0xc7c3e74081879e 0xabc1e78081089a 0x231c3c38a0b0552) (w 0x2f412a817305ae 0x20405280628103 0x92031c3690246 0x2f412a87130496))) (q (q (w 0x961b4806305fa 0x161c1398a6703e5 0x1d9447a88490f56 0x2e9430686050c06) (w 0x2061e780bd04aa 0x2b5c50980e50b61 0x16e05c805a810f 0xfe01f805f010d)) (q (w 0x1e0443881250515 0x252c2da85b3104e 0x21c202fc06504aa 0xaa4463408794ca) (w 0x23638280288117 0x16c02281e3007d 0x19c416b8255079e 0x1b9c1f7808d0962)))) (q (q (q (w 0x6409182690256 0x157c37080310052 0xfe0f88c410dca 0x9342b989e900c1) (w 0x37450588f70652 0x1444472404581ca 0x6740a3882b0b96 0x11343e7408d84aa)) (q (w 0x9342b989e900c2 0x2f43a08045011a 0x1e1c07280dd1416 0x18c261817305ae) (w 0x6401884b105fa 0xa401f83fb0a72 0x1e0c55240458982 0x170c2f1824d0516))) (q (q (w 0x21dc407406184aa 0x18e11c819116d2 0x934421881f0c25 0x16640f28aa5050a) (w 0x17442e987ab0b72 0x236032880f0b96 0x1eac2c38a6700c1 0x1432047c5cb0f02)) (q (w 0x1a9c448867b03ba 0x137c533853305c2 0x9342f2866f0572 0x24ac1e78255154a) (w 0xc9418f808d00c6 0xf9c3b940958102 0x1f5c3c087ab040a 0x18c04a85930b22)))))) (q (q (q (q (q (w 0x204192831f011a 0x166406e8aa4811b 0x2343bd85d3011e 0x94040832500c6) (w 0x6425886e3098a 0xfc1fd85390062 0x130c02284c10052 0x1bbc012c55d0dd2)) (q (w 0x2e402c8086807f 0x25f429b8c14808b 0x194043406387de 0x1bc40b3871a8103) (w 0x1bfc37b83cf0102 0x260406c800b162a 0x21e05883ef157a 0x1b6c47984d10c71))) (q (q (w 0xcfc1b18c4b0dd6 0x21a046c0b107f6 0x13b4551808d1486 0xa4018801904aa) (w 0x130426283ef0986 0x26243754087807e 0x21c56d84450dc6 0xfc26183ef0982)) (q (w 0x21e15a85c2807f 0x23637280c30db5 0x23e0b887670ec5 0x6409184c50119) (w 0x130401484c3007e 0x11cc52186d8807f 0x64014803100c6 0x1b945cd8c2a80c7)))) (q (q (q (w 0x1b8437582b100c6 0x130c01480310dc6 0xa7c01286ef0032 0x2e3c3bd40638dd2) (w 0x18a046c2d70562 0xfe373803f0982 0x18e29f87cb15a9 0x141c28682190b89)) (q (w 0x1e2433d88ff1756 0x13442ec85dd104e 0x249438a837c812b 0x95402d80e90caa) (w 0x2541b68c18813b 0x15c42d681c70bb2 0x4d40988055157e 0x28612a805b09a2))) (q (q (w 0x1e2441685110f1d 0x282052c5930b22 0x3a405281310166 0x86c31f40a1813a) (w 0x4c42c887810516 0x95400080b30f0a 0x164c1d585908003 0x29612a805b01d2)) (q (w 0x176404a87751299 0x2afc2b885ad038e 0x4d4098805504da 0xad41568001014a) (w 0x12c402d809d0142 0xa401f80e904aa 0x19c426880190062 0x131426087128003))))) (q (q (q (q (w 0x65434440558002 0x1df42e1861b123e 0x3a43c0828b036a 0xfac22a405b84aa) (w 0x15cc31e849d090e 0x135c059856b0ae2 0x2eac46281950a82 0xab45cb852f0ef2)) (q (w 0x193c0fc88b300b6 0x166c41387890f02 0x19409a85930b22 0x12c4000867100aa) (w 0xa401f80e904aa 0x2da2000c0190062 0x8e40c881f910ee 0xab405985e280ab))) (q (q (w 0x17c02a80450102 0x9540f886c50caa 0xc4014803f01d2 0x1bbc33880010032) (w 0x1eb45244001804a 0x150a012cb350033 0x1e2460c827107fa 0xea43de4029904e)) (q (w 0x14b42298c33132a 0xc62688543179a 0x1bb201fc2d70839 0x2c4401440458002) (w 0x1f22014c4d10f12 0x10aa02ac2dd12b2 0x30e202dc3f5021e 0x14ac22783e50836)))) (q (q (q (w 0x13540cd884680bf 0xcdc20740818476 0x2761f78672812b 0x9e2050c8ad1669) (w 0x22da052c1ad0582 0x10ca055cb350f5a 0x2f5205ac32b033a 0x14443ea40bb89d2)) (q (w 0x3160828ae28187 0xe9a067c8970db9 0x27a070c1c10386 0xd54582409f86aa) (w 0x13540ff84a681cb 0x3be3b486dc81d7 0x21a2087c2630db9 0x244436e411f8562))) (q (q (w 0x4be0d286dc8257 0x1b7209ac2790db9 0xaf436e414784fa 0x5be16086dc82c7) (w 0x1b72068c0d10db9 0x9a406a417184fe 0x31e06386dc81ab 0x1b72065c0cb0db9)) (q (w 0x34c36e40cd819a 0x6360d386dc81a7 0x1b720c9c25f0db9 0x98436e419984ee) (w 0x67e0d686dc833b 0x1b720d2c1af0db9 0x23b436e41a7858a 0x6be32c86dc835b))))))) (q (q (q (q (q (q (w 0x1b720dac89d0db9 0x26e436e41b9935e 0x71e48986dc837f 0x1b720e7c2bf0db9) (w 0x270436e41d3939a 0x75e4d186dc83ab 0x1b720eec9bf0db9 0x298c36e41e18ca6)) (q (w 0x7ce41286dc83e3 0x1b720fac47d0db9 0x274c36e41f99036 0x7fe10686dc83fb) (w 0x1b72102c3df0db9 0x2bc36e420b928a 0x8363d486dc815f 0x1b72108cb0b0db9))) (q (q (w 0x23a436e41218242 0x86644186dc842b 0x1b7210dc5bb0db9 0x9a45f6421d979e) (w 0x26e04d86dc8443 0xb1a117cab70db9 0x9a448d424b84d2 0x98656386dc84bf)) (q (w 0x1b72131c8190db9 0x9a458f426b91f2 0x9b61c986dc84d3 0x1b7213bcb3b0db9) (w 0x2cc436e42799892 0x9f614e86dc84f7 0x1b7213fc6950db9 0x275c36e428194b2)))) (q (q (q (w 0xa1e58986dc850b 0x1b72144c8bd0db9 0x6ac36e428d9862 0xa7648386dc8357) (w 0x1b72150c2a10db9 0x52c36e4247848e 0x29605286dc8297 0x108a15cc0010e99)) (q (w 0x171215ec49b09d2 0x163c07b82df05c6 0x2e4a001c0030ae2 0x3de12a828b0b0e) (w 0xa2e2008515096d 0x1e9a15fc2e10f21 0xb8407b42c18172 0x3de0ca81911146))) (q (q (w 0x17443c085b90056 0x5cc58142c58b96 0xb1e1e782d709d2 0xa5402581eb03b1) (w 0x1f2c01841eb8286 0x9bc0cd851304e2 0xac401486770cca 0x4b430a82508063)) (q (w 0xfb42e1858b0b5e 0x14d434e88f50ef2 0xc3411a803100c6 0x66c24d80bd09a2) (w 0x19942c985eb04de 0x53a014c2b10052 0xfbc04a40318872 0x4b62ce864280c7))))) (q (q (q (q (w 0x2741c6846f1829 0x291a0a7c3ef0fe6 0x2a44005419b96e2 0x116c04e838c84a3) (w 0x26a04ec14f08be 0x4c377414f82fe 0x9be16c81468027 0xf42167c2e702ad)) (q (w 0x1e5a16fc8270fae 0x9045a542e385ae 0x1e54542885485f3 0x8ec1e283cb0f56) (w 0x13f43bb8657046a 0x13a424d83230f7e 0xb2c606853485f7 0x6cc14a82970326))) (q (q (w 0x13a429582ff1386 0x645a6429789a2 0x144c57b8bb48033 0x2ed2187c2d70f8a) (w 0xc562ee87c50cd2 0xc6e16b88b909d2 0xc9e0dd82d70f89 0xca65a386850289)) (q (w 0x2812101c9e30405 0x113c055416d82da 0x120c3e38a26866f 0x6ec18a8b4886a7) (w 0xd561cc846a862b 0x65428b849907b9 0xd6e13a82710322 0x1ba21afc23317f1)))) (q (q (q (w 0x2aec4ef4361813a 0xdb64c380ee86c7 0x1df43d584e90fd9 0x15ca098c1310b22) (w 0xb740aa40338066 0xec0e2415592ca 0x7160cf81ac8077 0x1364bf804d06c9)) (q (w 0x170428785fb0845 0x1321c9ca850aaa 0x215a026c0010716 0x14444b8421f843e) (w 0x20fc32585028717 0x143c43a8550872f 0xe8c1c643998a52 0xe7e54f84ba873b))) (q (q (w 0x10021d1c0f7101d 0x2cfc4d343a78716 0x1eac61088a28753 0x1eda1d5c2e50f02) (w 0x7321d8c94f0ae2 0x736274883f0f56 0x55a00dc01b12c1 0x24fc2a043b78366)) (q (w 0xd6c2be81488773 0x145c12b8259032a 0xca0a4c27104ea 0x3e1ba836f001e) (w 0x1be2019c9510ddd 0x9d63a787230eda 0x166c2de82830761 0x9042c2435b8be6)))))) (q (q (q (q (q (w 0x30e0618ab086eb 0x165a1ddc34f0751 0x25b409b84b3182e 0x5cc120806506a2) (w 0xef640a855486a3 0xd8e0fe836301dd 0x2c0b18031015d 0x3140df82110416)) (q (w 0x10c55e403181a2 0x58e06881090282 0x1b435c89d90db5 0x2c3c0a1873f00d2) (w 0x9ac1b640698212 0x39619e80e48417 0x51a19ec5250479 0x6aa1dfc0c7021e))) (q (q (w 0x69413e41ab82de 0xf7613580ee87a3 0x41efc0ab0e85 0x11b43a643eb8e82) (w 0xfb61e784d1141a 0x1d721fac9790b11 0x11fc09083ed0142 0x132c1f58001079e)) (q (w 0xfae11584c9053e 0xfac1f6c55f0065 0x48614f847f0242 0xc21f5c10b07b9) (w 0x42c0ea403182c6 0x85410c832082c7 0x2ac413a4321830e 0x5ac24486430f56)))) (q (q (q (w 0x2b213ac9230066 0xa840ad8afb03ee 0xfcc052827505da 0xf41bd852507c6) (w 0x42455581430162 0x854266800b07d6 0xa9201ec0310512 0x67c10940a5833a)) (q (w 0x8b403f80a503f6 0x13ec1c4843f087a 0x10ac267804908f6 0x14f4579842d076a) (w 0xdea024c51107c6 0x411e81410a4a 0x19143c4804880ff 0xcc23f848904ea))) (q (q (w 0x1bbc00084c71246 0x58401883210abe 0xc4418c828d02fe 0x2c084807f0162) (w 0x392024c317053a 0xeb4217843b0712 0x2c0848049099a 0xf40bf8317053a)) (q (w 0x42af847f0062 0xf841bf40318642 0xe8201ec4270712 0x53401e82d90886) (w 0x67426684e10046 0x6e403f851f0a4a 0x406783d104fa 0x3140d580070642))))) (q (q (q (q (w 0x8240df8469019a 0xd9416c40078abe 0x12bc27283870712 0x75c26685230332) (w 0x31400383170512 0x1406681ab0412 0x484000855f0062 0x1614f847f0dce)) (q (w 0x2e1a003c83f13c5 0xcf42164031830e 0x10e08481410086 0x226a024c1cd0ce9) (w 0xc2434985eb0a26 0x1be080806e80ff 0x296117852504c1 0x4394876d0e01))) (q (q (w 0x2dd40528950815b 0xebc05686a90c96 0xa3a052c00506d2 0x201462886ff0376) (w 0x1b8c26586db098e 0x2960528005008a 0x1ba2056c4c90db5 0x15840f9822b014a)) (q (w 0x1bc0ff800a814b 0x2aac00e814480df 0x5fc11e810f003b 0x1ba2052c171014a) (w 0x3c436c40c582d6 0x1f2072c0050dbe 0x91c5558145050a 0x3940528317029e)))) (q (q (q (w 0x248c3c586e480fb 0x91c09f80fb00de 0x1bbc2958317054e 0x294072807d0586) (w 0x2b8c13b8a0680df 0x39458680a5062e 0x1be2b086e900de 0xa3404980c51551)) (q (w 0x280411180230452 0xa9c5fd81b503c2 0x35c0b782eb12a2 0x1bbc037819312a6) (w 0x8e37480a50586 0x86c07781fd10bd 0x2940b782eb0046 0x9fc430402380de))) (q (q (w 0x2944a98023106a 0x3f400e402380de 0xbac14380ef062e 0x1bc052816f0046) (w 0x8e404801d8ac2 0x4c037cc390dd1 0x8c2b0801d0162 0x1b436d4005800a)) (q (w 0x8e1d78728803b 0xffa036c00113b9 0x1f5c3c485f9065e 0xd3435183cd164a) (w 0xebc5bf89710142 0x2fc295844f07ca 0x437680051872 0x1f9c375407d853e))))))))) (q (q (q (q (q (q (q (q (w 0x1adc32d40938dda 0x25e400580311246 0x1bdc0bf8105131a 0x1d0c27481bb1176) (w 0x1b6c00080050e7e 0xc426380928063 0x40028c370db6 0xc62b0807d0dce)) (q (w 0x1584052c3370e49 0x131c3f187290e4e 0x1f437380310002 0x2c5c4c68a7e818b) (w 0x31439080d78216 0xc403e86e70002 0x1bb41d486ea818b 0xc440a8842d067e))) (q (q (w 0x1b8c26380010a56 0x1f4373810b018a 0x1ca4052872681cb 0x62c37184c701ca) (w 0xc60008031018a 0x1332052c00101ad 0x35e00080c583b6 0x396250803106d2)) (q (w 0xfd207dca0d0061 0x5fc08282f3131a 0x3fc4c641018002 0x158437e40ff8002) (w 0x15840cd8758821f 0x407d810f05ce 0x39436d81010646 0x1f4373803106d2)))) (q (q (q (w 0x1c945ed80a481cb 0x1f43738a0d0ac2 0x396072803106d2 0x113c1e780a10dd9) (w 0x1d6207dc0310002 0x1c92080c0010ac2 0x303c36d410f8ac2 0x2d3435587651692)) (q (w 0x14052810f05ce 0x3ec080803106d2 0x2f6c03e86e701ca 0x89400540a581f6) (w 0x1f0c2b080690dfa 0x3ec08084e9014a 0x1b9c018836901fe 0xbca018c22b00fa))) (q (q (w 0x1a6000810506f6 0x42c4b58af31681 0xc4372407d87de 0x19c53982728063) (w 0x172c1a6825d057e 0x2e7c4ce8a810b66 0x14ac3e28255075e 0x19e36d84e90376)) (q (w 0x29611584d1181d 0x1b8c28383cf053d 0x1eac59a40e58cea 0x132c05280e501f7) (w 0x1f2052c4e90456 0x1de085807706f6 0x2b5203ec3451339 0x39641387890772))))) (q (q (q (q (w 0x19c37380690db1 0x1b6c0dd88bb0246 0x1a6002822b014a 0x1a41f780670dcd) (w 0x29411580310246 0x403b4067800a 0x29436f803107de 0x131c375403180ce)) (q (w 0x2014034c6e300cf 0x1b6c01886e7075e 0xc6022822b014a 0x1de61b86550db5) (w 0xa9c158812f0359 0xb4411b85c6814b 0x1e845b28309061a 0x255c10f8b4c8203))) (q (q (w 0x1e2441f87ab1756 0x114422486770cea 0x134424d846d0a0e 0x43e27483cf0a56) (w 0x64c067895b1581 0x53649986c08243 0x1aba0a7c8b10dd1 0x1b640b4800b00e2)) (q (w 0x4fc555814501fa 0x12c14a413f82c2 0x4fc068820d180e 0xa52025c1610326) (w 0x12c08181930082 0x300209fc04b0b56 0x12e025813f041a 0x2c10c8b2307b5)))) (q (q (q (w 0x584081810701fa 0x5d437440fd8096 0x584066813b00e2 0x1ba2038c0fd0096) (w 0x273c005404b8096 0x1c4063867d02ea 0x12e07e804b043a 0x267c37582a70389)) (q (w 0x1b6c37786ed052e 0xbd414a81d10aba 0x64c4dd814f0596 0x3bc025814d0226) (w 0x1c6025814d0226 0x48415382cb133d 0x1bb417e8193019e 0x7540ec40cf8db6))) (q (q (w 0x1bba07ec193052a 0x3f45f58001019e 0x2e0460740cf8002 0x1bbc0678c37068a) (w 0x437686e70aba 0x6cc052898e819f 0x3f445a86ef0992 0x33c08b855d04f2)) (q (w 0x53c03880010dda 0xd3a025c04b029a 0x11dc1ae4071878e 0x33e0008b06814b) (w 0x4a07ec0011889 0x59456f4107977e 0x29e05480a68243 0x20f2054c0bf0169)))))) (q (q (q (q (q (w 0x4bc36d40b589d2 0x4ee26586da825f 0x1b6a03dc07b0db5 0x63436d407580ea) (w 0x5360e586da827f 0x1b6a0a8c1ed0db5 0x76c0ec415b83a2 0x5ae0ed81b082d3)) (q (w 0x8ba01ec03d08f1 0x28742b8416f8326 0x14543fb417f93ea 0x65c31b84010a32) (w 0x1b540188736830f 0x19ac4d5418b8002 0xf1c244418d8d52 0x1a34419800a8333))) (q (q (w 0x67600e800a8337 0xfbc55e83b505ed 0x2cc12c8272833f 0x99c2938a568357) (w 0x10ac0058abd093e 0xcd419889870e0e 0x5a20d8c3ef151a 0x42c0cf41b99042)) (q (w 0xfc4418800a833f 0x4fc14341bf8a4a 0x72e4c18abc838b 0x2672014cad90051) (w 0xfbc08a842d067e 0x75e19c896083a3 0x7663d5838b0d05 0x76e41f87ab138d)))) (q (q (q (w 0x786217856502bd 0x5c20f6c7ab1045 0x12b20f9c0cd027e 0x6fe0688287037e) (w 0x7de6168acd0015 0x9e06980270369 0x2af419f85e1134d 0x76c165880083ff)) (q (w 0x826025811701de 0x269a106c2411529 0x4ec19f8871166e 0x7b42f4421386fe) (w 0x72e1f781ca8433 0x5a200dc01f0035 0x4445f38293044e 0x86c0df401f84ce))) (q (q (w 0x87e156854c8223 0x1d40a883bf0015 0x65445f4151803a 0x2e842be422380b2) (w 0xc1c2f487ab039a 0x73627482410f9a 0x17ac0f481290761 0x174c41385b90b32)) (q (w 0x7340c88bd10ba2 0x4a612082230ae2 0x7600e80750015 0x9e203ac12f0359) (w 0x1d208cc15b0232 0xdc41c24075834e 0x5cc02586c6834f 0x7a62ae86d6839b))))) (q (q (q (q (w 0x30ea111c3c70915 0x59c36b4225848a 0x8a40b442278e06 0x25bc06e837c8453) (w 0x9345de422d954a 0x28ea116caa5045a 0x66a111ca390446 0x11c114419b92f2)) (q (w 0x1c7c00286c6808f 0x8be08580ee8453 0xe01781270005 0x293a017c05715f9) (w 0x10c1a34057855a 0x10e10880d10a9e 0x49e1f780d10735 0x1b0a11bc67d0dc1))) (q (q (w 0xfe42ac424d822e 0xbc1b942598aa6 0xba440b402f86de 0x30fc139425d932a) (w 0x95c045427184e2 0x936085824c8117 0xd0c245864b0319 0x13a42c283cf034e)) (q (w 0x89212bc2d1079e 0x69a13acb291826 0x9945818837078e 0x50a045c08b0afe) (w 0x111c0454265820a 0x2c0a045c0bd089a 0x154213bc3c309e6 0x62436c427d8a3e)))) (q (q (q (w 0x50a0c4c2fd046e 0x236c0c4810517e2 0x1b8c07f83cf003a 0x4376813b09d2) (w 0x1b8c12b808a8313 0x6240a786c10276 0x11fc223844d0dda 0x1b7a045c6e50002)) (q (w 0x7fc16582d7033e 0x1bac09d800b0212 0x437680ad0192 0xe3424f80a68313) (w 0xed457c8333014f 0x97c13480d50396 0x2b6c0c4825787de 0x404583ef0fde))) (q (q (w 0x2292045cb19088a 0x12d20c4c19711e2 0x2d4a13fc6a50cce 0xa1e36c828588ee) (w 0x1bb40c486eb006a 0x2b2c3f7831d0162 0x1b9400082b1182a 0xd60458445089e)) (q (w 0x62612083cf14d9 0xabc15485bd178d 0x90445280f30cc2 0x2042be8b6c81e7) (w 0xa36274824100a6 0x904512828701ad 0x2af41ac8acb182a 0x1fbc064800b0212))))))) (q (q (q (q (q (q (w 0x95c22283ef15b6 0x41f787ef15b6 0x22c37786e5088a 0x142a01ac045006a) (w 0x27ec240861309d6 0x19dc48681bd01e6 0x229433087750b7a 0x2fc05b844d088e)) (q (w 0x2ab205fc24107fa 0x22244d5800f0686 0x19d433c883f0f56 0xff405b83cf05f2) (w 0x3e05f86eb0832 0x23d43d5881310e1 0x27a458086810cea 0x2045b681b70b8e))) (q (q (w 0x2de12084e900a6 0xdd447a87ab04b1 0xf3c17c86810cea 0x2dc03440bf89d2) (w 0xd4223800f017e 0x18ca007c0450116 0xd60cb8b1d0a32 0x271a034c2d703d9)) (q (w 0x7a045c6650d46 0x2d7a004c0010012 0x10bc1ec895f009e 0x125c0008117169e) (w 0xc0c014401f88e6 0x15437f80190f6a 0xb7400c40298562 0x2b401486c30da6)))) (q (q (q (w 0xcc405340298562 0x3540e583b50666 0x1fbc56d826904be 0x13e00083ef1596) (w 0x22437440a78dca 0x15ec0b081de817f 0x1b64165801f08e6 0x1b7c02a899f09d2)) (q (w 0x1bb41588445011a 0x1ba405f86c10002 0x2b414b86ea803f 0xa40d086df022e) (w 0x29c00f80bf0dda 0x7e000800f088a 0x28f2014c0c10dbd 0x3244368491003a))) (q (q (w 0x66a046cc150fde 0xb2c16e800917ae 0x1904014899f0216 0x1bb4374855d0dde) (w 0x9437540298002 0x157437786410dda 0x7c3748029015a 0x92a007c00f0002)) (q (w 0x1114027401f92ea 0xa601986e8804b 0x23ca053c1bb0589 0x188a064c18d11a6) (w 0x13a41de40d582ce 0x426007893081e7 0x283c04582530fc1 0x192c111408b822e))))) (q (q (q (q (w 0x66e35586a90b36 0x9cc2e583970ba5 0x89c0cd89710a26 0x126c0cb808b0e06) (w 0x13a43a7875f017a 0xec0c6408b882e 0x94014419b973e 0x85c0cd40258212)) (q (w 0x190c325853309aa 0xc4c48285851606 0x18a014c4e90916 0x2eda031c46f08e2) (w 0x13c45c54109864a 0x96c3e5821e8337 0x8cc11c8505102e 0x158401241cb8a56))) (q (q (w 0xa2012c00f0dc2 0x3c37040bb8176 0x1b82007c0250062 0x307c2fe40258062) (w 0xfa41f38bca83bf 0x88e4328ad4842f 0x21c2043c2ad010d 0x89e41387d70af2)) (q (w 0x426192889f0211 0x1714203832502fd 0x172c2e983ab1076 0xfa4030417f817a) (w 0x1f5c1d582c10802 0x2f42c98591104e 0x175c116406184aa 0x5fc40782c10f22)))) (q (q (q (w 0x18455288a901ba 0x15b415a82ad04aa 0xa62030c52b017a 0x15942188525008e) (w 0x2b744a08094808f 0x120a04ac3ef076a 0x11c0af40dd825a 0x4b659b8870808f)) (q (w 0x8920afc1db0ce9 0x5fe27481db0cea 0x57e274815f0a15 0x2d3c0c0815d008d) (w 0x2c9c2b2863b0216 0x2e643e38bd2808f 0x90c1ea865a82bb 0x1dc440b422589d2))) (q (q (w 0x15e3eb878900ae 0xb7443787c111b1 0xf3c05d422d8562 0x1cec3a586f902ce) (w 0x30a125c6cd0e9a 0x1d7437f816709d2 0x30a129cbef0da6 0x7bc008425782ce)) (q (w 0x80c36a40118802 0x100428a83e70022 0x1f5c41f87ab0cf6 0x191432186490b36) (w 0x1f3c246831f0c9e 0x2f40b98a35079e 0x2262008c8e1079e 0x7be1af8233036e)))))) (q (q (q (q (q (w 0x95405382710629 0xbc40c18a14814f 0x1ca4101c2a70307 0x1c0435e80610ada) (w 0x2f400087370ec2 0xb7c101872a80c3 0x1c0c35f8c4f014e 0x1840f784e90e72)) (q (w 0xf3c05e80d5011e 0x5cc06140a780ca 0x25dc20340d5817a 0x100410b88d68407) (w 0x164c2cb87d70c12 0xba10bc0650406 0xf9c1a4858b0c16 0x10040518c470a2a))) (q (q (w 0x1d940dd83a2805f 0x198c4b740a391ea 0x311c1b581bd0976 0x196a119c3c5080e) (w 0x36c2d2817b0486 0x21c2e28aa5026e 0x19408481ef042e 0x1cfc470875909d2)) (q (w 0x2f42b682b5055a 0x8cc1f381ca810f 0xf2c27480bd0802 0x36455240db878a) (w 0x2b408786ea82f7 0x23f2087c0450456 0xed419f89411592 0x191c06c8889157a)))) (q (q (q (w 0xfbc1e788c90e32 0xb1c36f41cb9232 0x3640ed42438dc2 0xb1c32187190e46) (w 0x72c397896902e6 0x1b620e5c3cf001e 0xed40b68259822e 0xfbc3f789410dc2)) (q (w 0x45c0ed864284b7 0x96c397824b12d2 0x72c0588243015a 0x3c02283cf0002) (w 0x230451141cb821e 0x2b405e83cf0022 0x3c08780010396 0x1b04087847f0ac6))) (q (q (w 0x269c5d0803a8023 0x20fc3d580691386 0x123450b8643046a 0x120a01dc4e90102) (w 0x43e1e7859b0c9e 0x25419f80c90e01 0x2a064c001157a 0x2504142805b014a)) (q (w 0x75c20987ef0db2 0x32406c81330162 0x1940f18167021e 0x572064c3ef079e) (w 0x4cc200802f0a22 0x1cdc62782170fae 0x24740b9855f0e5e 0x2f41e780650002))))) (q (q (q (q (w 0x406280c90dca 0x23cc4458482805f 0x3261e78abd067e 0x2c4209831d056d) (w 0x43c06480d90266 0x26541a18bba8193 0xf9c10f80570afa 0x1464139819107d2)) (q (w 0x2f441387d70802 0x5cc03081ef014e 0x23c48e831f02ce 0x313c05e81090406) (w 0xf3c01780650dca 0xbc1f780c8805f 0x443608065079e 0x21ba008c6e3001e))) (q (q (w 0xbe0b982b11586 0xcfc06c879d134d 0xfbc16b829b03fe 0x44620405789d2) (w 0x3940928c1c80c3 0x14ac08f82d70446 0x1b84053c2b104aa 0x29d423640c987de)) (q (w 0x13a4072c4d1116e 0x43e3ac87570213 0x47e39a81090e6d 0x40878561014e) (w 0x158408740a787de 0x3b4380410f8002 0x1d7439484d113fe 0x3ec34840ed8eb2)))) (q (q (q (w 0x47c15880ed10de 0x405680a7021e 0xb745a640a78dde 0x1a444ff87ab0d86) (w 0xac40d0886f0d8e 0x1b5436885610d92 0x3c3778001014e 0x1d32053c0610022)) (q (w 0x1baa076c75d05a6 0x39607684e901ca 0x1d3207dc001015a 0x1bba087c73711c2) (w 0x29c030800f01f6 0x18c44040618dc6 0x1a2c053cb5b08c2 0x18a07dc3ef0dd2))) (q (q (w 0x322031c4711822 0x1c02064c00f0ac2 0x522092c737045a 0x199434e819111ea) (w 0x14ac2bb854110ce 0x2c45f481250267 0x15844ff898703ae 0x18c4aa80c90dbe)) (q (w 0x3ec37786e9009a 0x1840008011001e 0x1b040008061018a 0x18a4336828a809b) (w 0x1942031c0a30376 0x2f4416d8301037a 0x23d40f6813712de 0x18a430f859b0b7a)))))))) (q (q (q (q (q (q (w 0x19d2051c24100ca 0x144428a8b0103b2 0x28c20082330a32 0x76a051c4e90482) (w 0x18a430f859b02f6 0x157c377808701b6 0x18c39280a30e66 0x1d643a484e90442)) (q (w 0x1342ae80878002 0x28e007801100c2 0x4ca064c0bd00c5 0x43c39782b1151e) (w 0x36c47086e081b7 0x28c37785610002 0x184008800f010e 0x4637186c1009a))) (q (q (w 0xcfc0b087df0319 0x6a2026cabd0286 0x13408286f5046e 0x18627480310e3e) (w 0x5b437980570dd5 0x134082810b00c2 0x7c271827c809b 0x264c4a089750712)) (q (w 0x268455e83b502b2 0x42c0cf896b0882 0xf3c026401f87de 0x74056800f008a) (w 0x502026c01101fe 0x1bd408281430aea 0x1cbc38f88c106a6 0x50c08286d880c3)))) (q (q (q (w 0x13a416b827517e6 0xec0828b1a810f 0x5b404387270de6 0xc402284e900c2) (w 0xf3c07f801d015a 0x1eac1d3875c8077 0x191432183230fae 0x584058848d0f9e)) (q (w 0x42c37289a10282 0x7405680010076 0x4400783cf01fe 0x15c392403b809a) (w 0x1d6407f801d003e 0x1ccc05687570002 0xd0c1d4401f8062 0x134c46e89970a22))) (q (q (w 0x2a417d861f0386 0x95416b80690636 0x187c475404d8936 0x1c9408581db0282) (w 0x7c3a48323009a 0x1ccc3ab81090eb6 0x4007803b0eb2 0x3fc00e80ad0062)) (q (w 0x2bc4194401f8022 0x74046848f092a 0x2fdc0a2403b81fe 0x19dc20285f50162) (w 0xc8c17784d10a8e 0x136158874d0eba 0x1c9c348810b03b5 0x13408481a110de))))) (q (q (q (q (w 0xc4000811f0562 0x1bbc07f801d015a 0x3c00f803b0aba 0x37200ec6e30022) (w 0x120a00fc737079e 0x1c7c08581db0c86 0xc40008737003e 0x304022401f879e)) (q (w 0xf3c45582f88077 0x7e374801f008a 0x414239818103c1 0xb2c17386f5009b) (w 0x150202bc737062a 0x1bbc348852b17d2 0x1c7c085855d03b6 0x439b84e900ae))) (q (q (w 0x7401d80578062 0x11a01dc00f0022 0x1bbc092804788e6 0xc400080fd0e52) (w 0x864185406188fe 0x5e42d287cc80d3 0x27dc4d483d309b2 0x1a7434c85f30cf6)) (q (w 0x8b41588b8d10de 0x48c274855d0dde 0x11a043c24108fe 0x21c03040478002) (w 0x7400f80570076 0x29fa00fc00f0022 0x248c37b817d139e 0x8b437b403b944a)))) (q (q (q (w 0x1cfc2ae80470e8a 0x1c84085815f0076 0x43a180ff0182 0x7c018872d0482) (w 0x460078011003a 0x1b4a00ec0ab0e95 0x2ac393401f8156 0x27bc4a0804e8077)) (q (w 0x4ec008404787de 0x18609689f080af 0x11c37686190db1 0x18c3a540878002) (w 0x11412a84e900c2 0x6ec00181e480c7 0x2d5454985cf09aa 0x1d344d8819715d6))) (q (q (w 0x2cc05e80b90e96 0x105c263808700c6 0x95403040038002 0xe00186ee80c3) (w 0xc364855f0dad 0xe02b8011001e 0x172c1398a8101ed 0x1bb40dd82550b3a)) (q (w 0x2b9404940638002 0x18c0588a8f0002 0x18e00180570022 0x24f4244803900e1) (w 0x16744ce8a810c86 0x16942ff822502ee 0x193427a82e10b8a 0x1864274852b062a)))))) (q (q (q (q (q (w 0x105c03186d50376 0x441b48001001e 0xe6001805704aa 0x1d64031c5610e6d) (w 0x158439740718002 0x13a406440878e92 0x1c61b08071010e 0x1b543f384c70da5)) (q (w 0x3c001803900e2 0xe00880570002 0x2f42558a4b0e99 0x1a5c2ea85450162) (w 0x1d740cb88b709a2 0x157c3b084c70a56 0xe6000818b0e6e 0x1c63af855f0e69))) (q (q (w 0xf2043c55f0e3d 0xecc00d833500e6 0x295c1da8429130e 0x21c027845d1282) (w 0xfbc23f8a2b008e 0xde421a8428807b 0xcfc1d4404f86aa 0x13c109837f0a26)) (q (w 0x2c56d801b066a 0xf43958a8d0012 0x131c03883ef08fe 0xaf421a839c8037) (w 0x2afc19f85fb0852 0x16f441f8283134e 0xc7445286610cae 0x2c44b087ef0736)))) (q (q (q (w 0x131c03881970036 0x6e1b4841707de 0x270c1c58b671051 0x199435184d50656) (w 0x1c8c1138187006a 0x207c1c9403589d2 0x290424c84b50596 0x95c33286a309aa)) (q (w 0x105c3978227030e 0x22a01ec49b09d2 0xda401a803d0abe 0x1cba01ec0710072) (w 0xf405e874f0abe 0x6e01c801b098e 0x14ac01ec0910dd5 0x99c1fb8a56809f))) (q (q (w 0xcd44c3800b157a 0x2c44b087ef0736 0x127c01d8a8d009e 0xfbc01c8001098e) (w 0xa9c0c186ba80e3 0x2ce4048808f04a6 0xec107801d017a 0xe4000852b098e)) (q (w 0x6e00d80710a72 0x157c36b84c7003d 0x6e01c801b0d92 0x2f4048401d8f76) (w 0x274263874d0eba 0x1c9a00fc0010eb2 0xe626388c316fa 0x10b419f8aef1669))))) (w 0x7189d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,968357487063785525),(2,12953264180),(3,1860043277530161225),(4,118209782112297),(7,14429167669),(8,14430044213),(9,8322211925),(12,563006585048645692),(13,4361215762623662092091730480767017),(14,4361215762624658216271710796554281),(15,35727079460571833892456530239220424729),(16,10330469445491778330632),(17,1035927975692410934),(18,1253440),(19,968391030155026484),(20,31133566534272738522365984),(21,89464311009554755215458329),(23,37782510945674364765675545),(24,1581209),(25,138552692973661),(26,4300321477282020520037327221104660),(27,905324141086974097),(28,4077214978291718997597197663911977),(29,8412535021470126669878),(30,68913383953542025977339924),(31,100066161860671),(33,1139528917520162868),(34,102),(35,76472491149954222627422261),(36,202866808045606),(37,100609676443681),(38,69521536631058230643253401),(39,8412278298146068832276),(40,33551270441909676006440982),(41,3726535069304258691113),(42,4612149924927161753625),(43,14428839976),(45,122060220391571),(46,1873556823916224580),(47,4612149942521160179737),(48,33249260523575288963342356),(49,126458937524288),(51,1646692),(52,463906499908206624),(53,564564738657337360201624461447),(54,1638487),(55,1008875041846894612),(56,7933045790088616534114),(58,1139511322648936488),(59,563005483590844469),(61,110511187370024),(62,4612149937022662271017),(63,309517653216830649460676886550),(64,4058747622507420229677),(65,15435751497),(66,67103315944335515105501319),(68,1843324),(74,9335083943823496437910),(75,3726679187791003590688),(76,11437274089914821238809),(77,905311496703254580),(78,123709488275657),(79,968387732828315801),(80,563006584780456016),(82,118211392823431),(83,9335083949321189236885),(85,68726389776476),(86,1876008),(87,968358592548855860),(90,463906498498781209),(91,255046177048807316019682287636),(93,31133566534272737582776351),(95,1015904),(96,463906499438485545),(97,4058720595963195686932),(98,126459139653673),(99,84122639949876),(101,117107988783156),(102,84122639835188),(103,999917329072111816),(104,117108257234996),(105,117107988668468),(106,33249039122130501282209817),(107,15302459433),(111,391830761445163027),(112,255041339906525182220868722709),(114,8486529211178056122441),(117,13578406980197492211757),(118,69521647297970636426281033),(119,104465886789684),(120,5838921759),(121,549498535079968830),(122,1819489987679658016),(127,118210923012243),(128,15090877839912856789024),(131,436896998315261972),(132,563006585048891465),(136,8449568162443049508916),(140,968374534258720808),(141,67103316034419602213765266),(142,8412152194057900466201),(144,11806208971389683359769),(147,968391031631585332),(148,17115128950923853716315215977496330246),(149,103366375022644),(151,95118829191208),(152,3800421109945612812308),(154,103366039732276),(157,1646632),(158,7933005262641651941521),(159,90718635196456),(163,97867541938228),(165,120960574332980),(166,100617059360808),(167,123155503390753),(168,84121833865256),(170,562985691576008735),(171,56631627333670),(173,100616522227752),(175,824241202093752368),(177,968374536943902772),(180,1035923583015108649),(181,1026915284114505769),(182,3800466178930926690335),(183,959370087005102132),(184,103365100077108),(186,79171347292193),(191,6752183927553160388625),(196,3800466168484559396896),(197,6845628440),(198,28723437638),(201,12282388532),(204,1585320401323024416),(205,4612185969119021449260),(206,689131016531509288),(210,125905155432500),(211,3320765255824458596401),(213,1387137824704372755),(214,103366375276596),(215,824246153050751028),(216,8412683688642919047351),(218,100616321007668),(220,569519521387268814209994252329),(223,7859213795941325766708),(226,7859137218253643218984),(227,97868145918004),(228,391848905400557590),(230,5608247083309310836769),(231,139100905914420),(232,532378598059280667325898350633),(233,864791743836618804),(234,100617059221556),(235,1031442526463230085),(237,227061433286759),(238,1031422181135917108),(239,59485184131476656944752196224475914284),(243,89467890213886743751761958),(244,123705259687960),(245,69519986937908557163733142),(248,1139516820879081524),(249,846760851511083048),(250,1026937826451808308),(251,7933059319032997625988),(252,117107988676660),(254,104465886666804),(255,7933059300886022234174),(258,7933059301438864654366),(259,1657385140105904173),(260,64986515028746265799589936),(261,8449577165794013380660),(262,31132238211059699708854294),(264,990910129816936500),(266,968361891083739188),(269,1031424930250530868),(270,100615381483572),(275,126034243351505879311917076),(276,819690320177823768),(277,1581180),(279,968378385771470900),(283,105563720261665),(286,103366039601204),(287,4611978784842451255318),(291,716156463324733492),(292,1015872),(294,968374535332282392),(295,227061432901719),(296,8302003222551595204740),(300,118209782145054),(302,945817323174650862548168310815),(304,7859258841285797249076),(305,117110606028852),(306,968361891486441608),(309,1031430430359216180),(310,1031441424602669108),(311,8191322751509583790132),(315,3800466171783631323168),(316,100616455241780),(317,116009483796532),(318,1139540462862303411),(319,948327056865992566103062929506),(320,896316941429547060),(324,968384431541919796),(326,31133566390142706166939652),(348,14227914836),(349,4575067281746565644332),(350,108210888596571662492221512),(353,139101174472756),(356,64987510873686574933213209),(358,196271214993500),(359,463926290647662623),(369,463926291318890537),(378,105015642783903),(380,13577267562343062577193),(381,32644797613784468392779838),(383,1616860992615784513),(386,3800322047248834043936),(391,495452588222111782),(393,549495785898246176),(394,4058747601066272399401),(403,4501501006573352706089),(406,25390246441303524251942918),(424,31133418852225510579314708),(427,1040453574143320214),(429,8782538393676266190182704407060498),(433,64684541936372975169208372),(435,8486403041664986177577),(438,968378385771298868),(443,252565763055637102942576877574),(450,224306412503116),(452,123160269267102),(455,4612235513113841639501),(456,193520556679200),(458,56629211357225),(460,107603732989098573951705156),(463,108207052178212438113828887),(468,67077122334790),(471,6912925769),(474,118211594543254),(475,91816133959742),(477,807173781652050375454824660998),(484,12986944723789791436832),(494,1031430429822074932),(495,8486403062558123327560),(502,116561185349725),(524,1876040),(528,11437274089915626545177),(530,1612345298024800335),(570,120410952949913),(578,122060220457095),(602,886430054901723552358106718306),(621,4612149924927296110624),(622,37783433323410446352719904),(638,486445391383396400),(677,14056914439506230026281),(691,562980192541466649),(692,216055242866692),(696,222652312633348),(714,3449113),(716,3514649),(719,69521167673658756234920070),(720,124833028351988749761298454),(724,3252517),(731,15054128484548317233184),(736,216057927548972),(737,217707194990636),(739,224854020571180),(740,5679297543922090788354788400824345),(749,8539075201123468467066562584715286),(755,3579060207452061687830),(761,3547457),(775,222657145061452),(779,3800421128089568190495),(784,14362312789),(805,3514721),(820,3481959),(829,3481969),(830,86867928686625),(839,563009331411771440),(847,3137893),(946,3547447),(954,3416421),(955,4058770140507771895876),(960,3383607),(964,3416445),(981,3383679),(984,900825485503291456),(988,563009333962252329),(994,4501501006573151379494),(995,3137889),(1000,3800421132487614603289),(1002,549499634189041696),(1003,3416405),(1009,968384433085481113),(1013,495452588020785190),(1015,120960709206164),(1018,210015110414398),(1022,210015110045751),(1025,562985690770702367),(1026,68726389776425),(1038,3800421132488285806633),(1043,3416373),(1051,495431697299800096),(1053,3514709),(1055,3383655),(1056,495443792129089561),(1063,463924092832563248),(1068,563006584780455968),(1072,100615582834820),(1090,4612077876679644028959),(1098,1657385142790660173),(1106,13134545706772720951337),(1112,83569393803297),(1115,208915598712924),(1125,4612235510914415558688),(1127,37783433354935644885319712),(1128,1711436586065338413),(1133,60479649619985),(1137,8412616117598292582454),(1154,495455339148869664),(1157,32644723813294625893433412),(1164,105559626096665),(1172,14906410399176231149600),(1174,27808430166941764950343700),(1175,283760315320401964),(1178,19647258394216945212899348),(1184,139103053717710),(1200,118211795779732),(1202,210015110045727),(1206,22064667280066536146149396),(1207,10920801280799883444249),(1210,105565935476894),(1212,87971199107205),(1218,15385039467770273890324),(1219,118209782145156),(1224,33249260460539738727956502),(1228,563006585048530982),(1234,1540287703248216071),(1235,196819494412358),(1240,126458065182804),(1246,864796144500588702),(1249,1612349146651205670),(1252,1013431422462099592),(1256,116558434312327),(1258,1035937878343606336),(1261,105562780344361),(1262,15436677207),(1265,1612345298024783945),(1266,1612345298225913897),(1269,33249260523575288963399721),(1273,210013633650719),(1275,1441187618913329184),(1277,1787975784867209222),(1285,436899197338763296),(1288,1396163717401862163),(1290,968380035039117471),(1292,1585320401255964704),(1293,10330559504839942021139),(1295,968361341193601156),(1298,463924092295577631),(1300,3579060199205053530137),(1303,118210855485512),(1305,463924092295520287),(1311,29318849387051717337710600),(1314,31132238179530654026563592),(1315,1603350193733673028),(1316,208915598712892),(1320,495431696360144927),(1327,1139516820878950452),(1331,25636069431),(1335,10330505466592283009044),(1336,11806479192865621934111),(1341,463918594066292761),(1342,14508622630532926236950536),(1347,9298167939327208341652),(1348,463906498498789407),(1351,116551789518869),(1363,138553499295951),(1364,563003285909766176),(1370,562985690770694169),(1372,824256600089026713),(1373,100615985488004),(1374,118211795796118),(1381,120960709206212),(1388,563005483121025065),(1389,120960574963845),(1392,33249039036551113044467744),(1396,3579082717203190243353),(1404,1139528917520589001),(1407,11806208974138932191257),(1408,1657385141381111849),(1409,495449290693918752),(1412,990909029500002437),(1424,563010433071095840),(1427,999917328065290393),(1429,13134644787066249322537),(1438,1139534415213011092),(1446,210015110357054),(1448,563006585048645680),(1451,1657393389731881008),(1454,1441187618107940889),(1456,824250001945468991),(1462,33249260523574189116170278),(1463,1612345298226176073),(1465,4612172463818771251236),(1466,193520556802121),(1468,4021845121114304888878),(1472,563006585048711233),(1480,12544240880419607224340),(1489,104465887019047),(1491,4612149924926356455455),(1495,1441220604597878829),(1496,549495783549231145),(1502,217707195015209),(1506,1720442135247331383),(1508,1787969185918369801),(1510,1711436585125814331),(1522,6715299436706505596949),(1528,88521357598736),(1529,88520953937936),(1534,1842018978516606982),(1538,1878069771003273284),(1546,122060556394709),(1551,1612345298024587311),(1553,1783461190459334700),(1556,1603372184301789285),(1558,896316943107244164),(1559,1843264),(1561,37782363340203724858834988),(1565,1657385142521823249),(1566,53330676531217),(1568,2072672),(1571,102762089251001896586608646),(1574,27808430027330176501858324),(1576,100062269603894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x13c0d880b112c1 0x14ac547803c809f 0x13a401c84c7009e 0x6c00e852b003e) (w 0x1b4c1668b2a803b 0x1b5436884c703d2 0x3c001801b003a 0xe02b80110002)) (q (w 0x1b543ae8173012d 0x2b64377401b8182 0x1d643ae801d8aba 0x131c00d80010182) (w 0x2f9401a401b8002 0x1c9c37980470e46 0x904263872b144a 0x43638729005e))) (q (q (w 0x192c08085b6803f 0x12d4336866b0be6 0xe627480d4806b 0x13a428785310069) (w 0xd612080690596 0x1d2c37f80470ebd 0x1bbc02386d8807b 0xb2c13f8552809f)) (q (w 0x1be408b8837006a 0xe401e849b009e 0x2894274802f02e6 0x14c41dd402f8482) (w 0xd64fd80b70706 0x17042e186cd0bf6 0x1b5c0db81bd008e 0x2b64029808116da)))) (q (q (q (w 0x289401786d30d86 0x904263804509d2 0x6c00f841706d2 0xc0088057001e) (w 0xaf42128b00803f 0x126c27486650cee 0x16407c8a7c805f 0x229414680b5002a)) (q (w 0xbc41387750356 0x6f42e0858d0bf6 0x14c0408b6d036e 0x1bb427486eb032e) (w 0x105c00d83690002 0x15c00184c70482 0x89c01740158022 0x17042e185fb13f6))) (q (q (w 0x2045b681b7037a 0x1b3426386d300a6 0x1b5436884e9013a 0x40078241002a) (w 0x4402b800306d2 0x1bd2001c01f082e 0x276c17380b1027a 0x13a44f5831500c2)) (q (w 0x1ad44ed8c3a802b 0x14cc353825c8037 0x269c1d486690a62 0x12241e0837f067e) (w 0x1e401b86f50332 0x3ac44a831d0036 0x190c32b8675114a 0x13a42ae873303b6))))) (q (q (q (q (w 0x1f8c0b0810b0936 0x131c39a80150e3e 0xc409d81230316 0x540558738802b) (w 0x48c0c584c70e6a 0x131c00840158062 0x1b943008034803f 0x6f457c85c70b86)) (q (w 0x14c5b6872b036e 0x1c9c274803b0102 0x30420b824106d2 0xc340ed85e8805f) (w 0x5fc5f840358482 0xe3401787e3020a 0x4ec022809f08ea 0x2894379402f802a))) (q (q (w 0x28940bf8bf28073 0xbc01c87e30216 0x4ec02280c10482 0x74392402f802a) (w 0x5402280c10e4e 0xc00f802f0276 0x2fa00ec00f0022 0x1f8c0b080350562)) (q (w 0x4ec017801d0216 0xc00f8045002a 0xea2001c00f0022 0x2292007c52b0696) (w 0x19844d28391065a 0x65c1ad86350c9e 0x460b980b3017a 0x400189dd0dcd)))) (q (q (q (w 0x765f98142802b 0x7e36980310e69 0xbe36680310e5d 0x1bb426388050dd5) (w 0xd609d822b0002 0x65451f40398dc2 0x4a407a857100b2 0xee09880df01ce)) (q (w 0xda401d801100cd 0x4376813b0072 0x236c06c801c8023 0x1ec30b84e90392) (w 0xc37380310dc2 0x30400086ed0d82 0xc437080010dda 0x6cc5b0401d8d82))) (q (q (w 0x29445b688370db2 0x1bb409d824109d2 0x1bac01886e10002 0x14e42b14039898e) (w 0x7401c86de8077 0x1b9c00a80110d82 0x7436f40118006 0x8dc3608175006e)) (q (w 0x4401a89190dc2 0x224008c6e9002a 0x7609d86e2802b 0x1baa01ac0010105) (w 0xd437184c700ee 0x5415880030dce 0xe00885610dc2 0x24d2008c0350831)))))) (q (q (q (q (q (w 0x1cb200ac2a70162 0x18a01ac6cb0062 0xc436140378002 0xb400540398dea) (w 0xf609d86ca805b 0x6040818ab903d5 0x80410340478002 0x14e19f8abc809f)) (q (w 0x69a02bc55d0e9d 0x1662838509078a 0x18639e80130e75 0xbe416b81bb0091) (w 0x12637186df0dda 0x1bbc021c0030085 0x1a61ca874280cf 0x1c0461e82470d79))) (q (q (w 0xb5c034881d01e2 0x131c08840698006 0x8c62840738006 0x1284000806900e6) (w 0xc05684c701a2 0x19c3708c410dce 0x1600180050dde 0x9c011c00903ed)) (q (w 0x34c0eb40678326 0xb5c2748ae080d3 0x1b0c10486c680e7 0x1b544588a2500e6) (w 0x1ce00182410002 0x1b4403bc0a71679 0x1b2426386cb00e6 0x1ce05686ef000a)))) (q (q (q (w 0x1c8406c82d70419 0x289437b8209012a 0x439687430482 0x24641648003098e) (w 0x19c392407987de 0x1d640328241148a 0x1dc39f8733029e 0x1cc00084c700f2)) (q (w 0xc05686ef000a 0x7c40d2820a800b 0x157c00240658006 0x4ec4ee40058dde) (w 0x1400886e680cf 0x9ac0958362800b 0x4600182c314be 0x1a2039c4e9064d))) (q (q (w 0x1cc37640698006 0x1f4437640778a56 0x74450f859e80f3 0x1f14173803900f7) (w 0xfbc000852b09d2 0x14114818b0376 0xc05684c700d2 0x1b1c03986d48103)) (q (w 0x49c128856280e7 0x14e4295807301fe 0xfbc0348001000a 0x20417e80ad098e) (w 0x1b62039c6e70006 0x41f7856700f6 0x6ec00284c700d2 0x2b403980010dda))))) (q (q (q (q (w 0xd9a002c6e70dbe 0x131c05680050002 0x1ce3c085a080d3 0xd2034c0690dbd) (w 0x140c583af098e 0x1b4002403580d2 0x29ec01a40698276 0x1b7c0228069000a)) (q (w 0x1b9c01180ac800b 0x14001819304da 0x1b94002c4c700da 0x31c0168c468047) (w 0xb600180b1019a 0x192c1e48a190b91 0x5cc2f685f10b2a 0x131c02480ac806b))) (q (q (w 0x13642ed40498002 0xb5457f807f0bda 0xf3c050406981c6 0x141f682490dc6) (w 0x437684c70dc2 0xc09a40498092 0x1ee001814680db 0x5c203fc0030479)) (q (w 0xc06340818006 0x21e00180ca8107 0x34a045c0030199 0xc0c9408d8006) (w 0x24600181a2811f 0x3ba049c0030359 0xc0d740958006 0x27e00181b4813b)))) (q (q (q (w 0x71a050c0030255 0xc0e740a38006 0x2a600181d4814f 0x7d2055c00303b9) (w 0xc15d40b38006 0x2de001811c816b 0x81205cc00303f9 0xc05740bd8006)) (q (w 0x2fe0018210815f 0x86a060c0030429 0xc10e40c78006 0x26e001809a8193) (w 0x982065c003125d 0xc13140cd8006 0x356001826a81a7 0x7e206dc00303a5))) (q (q (w 0xc13c40dd8006 0x39e001827a81bf 0xa22075c0030501 0xc06840ef8006) (w 0x3c6001814a81a3 0xdb207ac00304dd 0xc1ee40f78006 0x3ee001836281f3)) (q (w 0x12a07ec003027d 0xc097404b8006 0x40600181be81ff 0x542081c00302c5) (w 0xc105410f8006 0x476001816e8223 0x1d208fc00303e5 0xc10440758006))))))) (q (q (q (q (q (q (w 0x4660018118824b 0x712013c003004d 0xc0e641278006 0xe001822e8253) (w 0x24b2024c0490dd1 0x4ae0e080e11866 0x1dc096c0890091 0x1ca03bc001015a)) (q (w 0x242039c83f073e 0x2142d4800b001a 0x79c11c8bbd030a 0x1cc2d9802b12de) (w 0x11cc02d804d0d92 0xb8417385610dea 0x6ec2748bb10596 0x14ac02484a100c6))) (q (q (w 0x10641b48077025a 0x15a006c001015a 0x12400686e70026 0x1f40c5402b800a) (w 0x106405686e700ee 0x1b9c03c802b001a 0x106400680ad0002 0x19e429d8058801b)) (q (w 0x31341c0838309d6 0xacc070812b0bb6 0x10840e0851900d2 0x38c11f82d50132) (w 0x2f24611402b82ca 0x286c0108baf0242 0x177c3c085990bd2 0x59416a823f0056)))) (q (q (q (w 0x3436f402181c6 0xae1208b5c801b 0x36a024c2cb0129 0x3404780ab130e) (w 0x31c6168b26809b 0x274202bc00d011e 0x27440b44059800a 0x27406f805b8152)) (q (w 0x2b42608005022e 0x12440f54063801a 0x31c430810300ae 0x15e00684c1011e) (w 0x130437181890dd9 0x34263804b015a 0x1a4544875880d3 0x2b4006804b0982))) (q (q (w 0x1c0442786f680d3 0x50c24281590dfa 0xb2c0b480590082 0x93404a80df0152) (w 0x2b417e804d0482 0x1a400684c70982 0x1c041a886f68083 0x10409180630dfa)) (q (w 0x131c05684c100d2 0x10617e804d0162 0x1d0a02ccba70da9 0x17b426d859514de) (w 0x2c42638b5d05ba 0x15c02c82fd009a 0x1042ae86ef0012 0x130402580ad0482))))) (q (q (q (q (w 0x2e8c4b64059801a 0x1c0437b84db0596 0x15c03180590d86 0x2c4020855d0dde) (w 0x131c0048241009a 0xbf405684c1011e 0xb2020c00d0096 0x1f5c03f86d51866)) (q (w 0xaac11883450682 0x221435182a70566 0x23c4b281551006 0xf94056804b0982) (w 0x1b9c26386e30026 0x3400286e50082 0x144f9874c805b 0x2d742f487ab0982))) (q (q (w 0x136056802d0482 0x9040268ab50c41 0xb6056802d0082 0x13605882a700fd) (w 0x272020c0410dcd 0x23c002829500b6 0x15e00680ad0982 0x41c227804d1195)) (q (w 0x4c295800d011e 0x2ae40c081ea809b 0x2aa02cc0c710c2 0x36455d80a1002a) (w 0x12426d401580ae 0x1b0c38080c710c2 0x4c120802d0982 0x3402580410046)))) (q (q (q (w 0x23c02c4049815a 0x264202cc00d0982 0xd1406c82cb1746 0x1b5402b84e909b6) (w 0x131c371804900b2 0x904260808f0dd2 0x4c02683e5015a 0x3402580410046)) (q (w 0x5401686d88027 0x12c04780130246 0x4e00680ad0482 0x1b8200ac6c1004a) (w 0xcc55440258026 0xcc42c874e805b 0x1be43a4806502ce 0x143a68747005e))) (q (q (w 0x3401280130982 0x1b9c03286ee8083 0xb2024c00d004a 0xa9c374853902ce) (w 0x9400281110142 0x59c590402d801a 0xb43aa875109d2 0x12402080150982)) (q (w 0xb601285610db2 0x940168a150dcd 0x1f52016c00d011e 0x26c43a481670066) (w 0x4c260802f0df2 0x1400886ef0a56 0x3401684170062 0x17c3764005804a)))))) (q (q (q (q (q (w 0x130400280150dd2 0x105c01880110dde 0x1584012800d005a 0x1bc0114005804a) (w 0x105c01880110dde 0x2c05580b1005a 0x2e407c8005021a 0x34047802501aa)) (q (w 0x1ea002c0250ac2 0x36a006c08d01fa 0x344c3800b010e 0x1baa006c08f0232) (w 0x1f1c5334011800a 0x3fc0fd40138916 0x20c05780810546 0x37a00ac11f0016))) (q (q (w 0x8e08183570372 0x9606d80eb085d 0x2c04680fd0101 0xddc5c8400b81a6) (w 0x242c41d805d09d2 0x133c32f87750eee 0x143c29485510732 0x252016c3230a22)) (q (w 0xf3c014402f85ea 0xcec08a83888083 0x2b6c5658c1501ba 0x12600283ef0fde) (w 0x5b400580a50d85 0x124222854f1282 0x436a81ff079e 0x7fa024c13b0086)))) (q (q (q (w 0x37419d8389022a 0x1fbc56d8acb182a 0x1416b813b07de 0x33405e83b4809b) (w 0x11142a7894115d2 0x1bb202bc13b07de 0xb5c0248057009a 0x10439440498002)) (q (w 0x4458801d0092 0x2de2020c6e70086 0x14c432182e5000e 0x122c58189050026) (w 0x246427483cf0626 0x1b24396871f0936 0x4ec00880410e6e 0x1b9c000800d0086))) (q (q (w 0x261435140078ac6 0x9f42aa806d031e 0x2ff40618445005a 0xf3c13b8a0b070a) (w 0x13a4581401389d2 0x99433e402d879e 0xb5c016404182c2 0xf3c08780410052)) (q (w 0x1b9c008801d0d82 0xba014c0010dda 0x4a016c075022e 0x183c0e18929054e) (w 0x9dc50587eb006a 0x134c267817305ae 0x13a41e783230eee 0xb436f40138936))))) (q (q (q (q (w 0x2ec37286d90026 0x440b9801d079e 0x401486ed0dce 0x1ba43708563000e) (w 0x305455380ce800f 0x45403886ee8027 0x2b2c06e833b0712 0x126c1f787ef15b6)) (q (w 0xa600280130022 0x192c08a80530319 0x2dd423d8a8701ba 0xa42228aa7086a) (w 0x1b8c376801307de 0x1d12009c13b0002 0xa6002874107be 0xcc01480e50ddd))) (q (q (w 0x1409d80010026 0x1b9c003855f0dd2 0x23c01381f6800f 0x9e4ba816a8027) (w 0xa604581590126 0x322016c10b0191 0xbe12680df00b6 0x1b2436982e30da9)) (q (w 0x6ec1874033800a 0x19d40be801a806b 0x2794167883f0dea 0x13a40dd80350e6a) (w 0x25c3ae401b800a 0x3bc0b0801b0316 0x140008033018a 0xf041c4806a806b)))) (q (q (q (w 0x5a407581590d76 0x8c06f817f02be 0x42c0018103005a 0x3bc39a87270482) (w 0x1c01a8001018a 0x8e00285630086 0xc06f82cb076d 0xd401186df0216)) (q (w 0x28cc0174023800e 0x1b2436380090026 0x1c01a80010046 0x29c01481ea8047) (w 0x40c0168563004a 0x1ca4047810b0006 0x401a80230daa 0x1c05b8005000e))) (q (q (w 0x20143774023800a 0x2dc00f818b0abe 0x1c011800505fa 0x8e2228c14803f) (w 0x12c54481250df9 0x1c12082e30e4a 0x400f87590eae 0x8e40654025800a)) (q (w 0x14ac0dd8bb11332 0x13a4268854b1492 0x63c1658b728053 0x1c94050809301ee) (w 0x152c52482a70052 0x1ccc2af86ef09a2 0x1d5c3ac84e9004a 0x140038001003e)))))))) (q (q (q (q (q (q (w 0x29c00540078dce 0x5aa005c14d02b6 0x104429280e70146 0x7e2a780051612) (w 0x1fc0b5854f01e1 0x14047809f0146 0x28a40288840804b 0xb5c003817301d2)) (q (w 0x1d041ca813a8053 0x1400087350eba 0xd617186ec805f 0x6c167809b0071) (w 0xd439b89d50376 0x1d741d7802e8037 0x72017c0050002 0x1bb4003801d875e))) (q (q (w 0x6c01740358002 0xd400080070066 0xa453d87368037 0x400380350036) (w 0xa61d787408037 0x1c84017c1270201 0x1ca201ac03d0276 0xda41d786d5005e)) (q (w 0x7a017c001006a 0x1b4c06b811d01a2 0x1b7a00fc0050e4e 0x9a01ac0d1004a) (w 0xa9c14a80930226 0xb2c0ab83050366 0x9404680dd01f6 0x1b1c36a8129011e)))) (q (q (q (w 0x420b80350d92 0x1bbc002802f003e 0x1c09d89d4803f 0x179c36c40278002) (w 0xa541e782f501b2 0x2c03a87430522 0x4394813b011e 0x6c3778027003a)) (q (w 0x2e406e400b800e 0x20dc16586df004a 0x246427486e10482 0x2c00f80010dda) (w 0xec003801b0dde 0xebc09d80608017 0x1c20b86210572 0x13c05a401b8016))) (q (q (w 0x19d416d82d113ee 0x12c12788370bd2 0x6c1ca82410e46 0x188439782b91362) (w 0x2c0008007082e 0x4033400b8076 0x2e115800a8037 0x6c00888050dd9)) (q (w 0x1ba4003800b0002 0x50c4bc819c800f 0x2e0c081050182 0x6e07a8139085d) (w 0x141f780b30235 0x40c4de8014803b 0x5601881190006 0x7e06889c9017d))))) (q (q (q (q (w 0x9636f83950dd9 0x1bb2013c0010276 0xbe26886e505f6 0x43c00f8011007e) (w 0x9c37180c50016 0x1b9c000855d0dde 0x3012005c005000e 0x2d3407986a306d6)) (q (w 0x1bbc29584d11702 0xcc09d855d0d96 0x1b4c36386d505ae 0x1c00082fd0016) (w 0x5ac00d400b800a 0x3ac00a89750922 0xb402381eb0116 0x408580030206))) (q (q (w 0x1b040028007011e 0xe17e86e70016 0x1fd4005c5db0d49 0x29c45ae819b046a) (w 0xb5c5d7816501c6 0x22dc5e6819a802b 0x1eac3c487f511a2 0x134429585e90bd6)) (q (w 0x7e04480068037 0x1bb43fe869f148d 0x2b2c18e80110dbe 0x48c003801d091e) (w 0xacc005401d82a6 0xbfc02a8b4d183e 0x1d2c39d80e30936 0xb740b287230572)))) (q (q (q (w 0x843ae400b800a 0x8600287270e82 0xbec07983a503bd 0x13a424d8b8105fe) (w 0x3b2013c4d10a56 0x6c0138743002a 0xacc155813b0002 0xb7429584d1119e)) (q (w 0x14001801f02ca 0x1ca417d8720802b 0x2c01084d1002a 0x7c00082dd003a) (w 0x8a005c13b0006 0x1b64376810908e6 0x4400380010dc6 0x2e005813b003e))) (q (q (w 0x7c000802f0e75 0x9a00ac2d70276 0x1bb416b80190556 0xb5c00a801b175e) (w 0x30ca00ac01f0002 0x278c16d82d10476 0xbfc17d810909fa 0x1c8c39088e30936)) (q (w 0x4426880150e52 0x7c000813b0016 0x2e0008025000a 0x1b9437682fb0dc5) (w 0x96404a401589a2 0x4400a82cb05ba 0x417e800d0276 0x49437f400d803e)))))) (q (q (q (q (w 0x12c000875d1512 0x14005800d0482 0x22dc0cd8b56802b 0x17bc3a687890cf6) (w 0xb740158b510bd6 0x6e12084d10d1e 0x2c00688050029 0x28bc217401d803e)) (q (w 0x743808473022e 0xda400a84dd0036 0x3400480c50026 0x7c295800b0096) (w 0x1400180070002 0xe0038c2f0dce 0x15a2004c55d000d 0x291c253861d002e))) (q (q (w 0x1d943ba83d71422 0x1aac3518245071e 0xb5c5e28b5101e6 0x1344295800708fe) (w 0x2dbc24d84e9001e 0xc5c0834d05fe 0x2437780110dbe 0x1c2b086e1008a)) (q (w 0xc014875c8013 0x1b8a005c0050002 0x7c0018b81068a 0x409d800b0dda) (w 0x1dd461480928017 0x2d3400c86a3054e 0x270c0d982910596 0x2404784e905fe)))) (q (q (w 0x1ec2004c01f09a2 0x1c2b080370276 0x1baa001c00b0006 0x1a004c0050012) (w 0x2437640078ac2 0x1ee400140098002 0x24003873509a2 0x1c39b8005003e)) (w 0x10012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h14 h28 h44 h47 h52 h56 h58 h59 h63 h64 h78 h92 h108 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have u128 := (R u124 (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) 124)
  have u116 := (R u124 (R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123) 124)
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1078 21),(R (R Z2140 u44 44) u58 58),Z3651⟩,⟨(R (R Z298 u69 69) u78 78),Z1341,Z2450,Z3832⟩,⟨Z543,Z1609,(R u56 Z2863 56),Z3974⟩,⟨Z810,(R u37 Z1873 37),Z3341,Z810⟩⟩,⟨⟨(R u65 Z66 65),Z1154,Z2207,Z3708⟩,⟨(R u1 Z411 1),(R u85 Z1481 85),Z2541,Z3881⟩,⟨Z564,Z1724,(R u121 Z2942 121),Z4053⟩,⟨(R Z906 u17 17),Z1957,Z3460,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1200 56),(R u101 Z2320 101),Z3756⟩,⟨(R Z480 u14 14),Z1537,(R u124 (R u116 Z2675 116) 124),(R (R Z3918 u14 14) u78 78)⟩,⟨(R (R Z615 u92 92) u108 108),Z1770,(R (R Z3181 u58 58) u64 64),Z4106⟩,⟨Z954,Z2011,Z3519,Z954⟩⟩,⟨⟨Z159,(R u121 Z1268 121),Z2367,Z3783⟩,⟨Z517,(R u63 Z1566 63),(R (R Z2801 u117 117) u120 120),(R (R Z3946 u14 14) u78 78)⟩,⟨Z777,Z1811,(R u128 (R u124 Z3309 124) 128),Z4152⟩,⟨(R Z1010 u28 28),(R Z2061 u120 120),Z3579,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1103 85),Z2148,Z3656⟩,⟨Z335,(R (R Z1364 u28 28) u59 59),(R (R Z2459 u47 47) u64 64),Z3854⟩,⟨Z547,(R (R Z1629 u28 28) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4019⟩,⟨Z821,(R u101 Z1891 101),Z3415,Z821⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1167 85),(R (R Z2217 u108 108) u123 123),Z3715⟩,⟨(R u65 Z441 65),Z1501,(R (R Z2565 u52 52) u58 58),Z3885⟩,⟨Z570,Z1729,Z3105,Z4058⟩,⟨Z924,(R u37 Z1970 37),Z3491,Z924⟩⟩,⟨⟨(R u65 Z127 65),Z1216,Z2332,Z3761⟩,⟨Z489,(R Z1550 u78 78),(R u124 (R u116 Z2688 116) 124),Z3925⟩,⟨(R (R Z643 u5 5) u14 14),Z1775,(R u128 Z3186 128),Z4115⟩,⟨(R Z962 u17 17),Z2022,Z3540,(R Z962 u17 17)⟩⟩,⟨⟨Z172,Z1288,(R Z2378 u78 78),Z3789⟩,⟨Z522,(R u63 Z1573 63),(R u63 (R u56 Z2811 56) 63),(R (R Z3952 u14 14) u78 78)⟩,⟨Z785,Z1818,Z3319,Z785⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2074 57),Z3614,(R (R Z1015 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1108 85),(R (R Z2166 u108 108) u122 122),Z3663⟩,⟨Z385,(R (R Z1389 u92 92) u123 123),(R u128 Z2471 128),Z3873⟩,⟨Z554,(R u128 Z1642 128),(R u57 Z2924 57),Z4025⟩,⟨Z894,(R u37 Z1907 37),Z3432,Z894⟩⟩,⟨⟨(R u1 Z91 1),Z1187,(R Z2222 u123 123),Z3721⟩,⟨Z459,Z1513,Z2594,Z3897⟩,⟨(R (R Z588 u28 28) u44 44),Z1749,(R u63 (R u57 Z3117 57) 63),Z4069⟩,⟨(R Z932 u81 81),(R u101 Z1985 101),Z3505,(R Z932 u81 81)⟩⟩,⟨⟨Z141,(R Z1231 u120 120),Z2343,Z3769⟩,⟨Z501,(R u63 Z1557 63),(R u56 Z2764 56),Z3931⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1788 u33 33),(R Z3209 u122 122),Z4124⟩,⟨Z970,Z2029,Z3568,Z970⟩⟩,⟨⟨Z178,(R (R Z1311 u28 28) u58 58),Z2413,Z3816⟩,⟨Z531,Z1585,(R u63 (R u56 Z2815 56) 63),Z3963⟩,⟨Z795,(R (R Z1842 u44 44) u52 52),Z3325,Z795⟩,⟨(R u21 Z1044 21),(R u121 Z2100 121),Z3618,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1133 21),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3670⟩,⟨Z403,(R Z1393 u123 123),Z2488,Z3877⟩,⟨Z558,(R u128 Z1652 128),(R u57 Z2928 57),Z4038⟩,⟨Z899,(R u101 Z1933 101),Z3437,Z899⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1195 56),(R u101 Z2311 101),Z3737⟩,⟨Z473,(R Z1524 u14 14),(R (R Z2618 u52 52) u59 59),Z3909⟩,⟨Z592,Z1758,Z3158,Z4077⟩,⟨Z944,(R u101 Z1998 101),Z3512,Z944⟩⟩,⟨⟨Z155,(R u57 Z1245 57),(R Z2354 u14 14),Z3776⟩,⟨Z512,Z1561,(R u56 Z2768 56),(R (R Z3940 u14 14) u78 78)⟩,⟨Z760,Z1800,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z4134⟩,⟨(R Z985 u81 81),Z2042,Z3574,(R Z985 u81 81)⟩⟩,⟨⟨Z185,(R (R Z1336 u92 92) u122 122),(R Z2431 u127 127),Z3828⟩,⟨Z538,(R Z1601 u127 127),Z2851,Z3970⟩,⟨(R Z799 u14 14),(R u116 Z1850 116),Z3333,(R Z799 u14 14)⟩,⟨(R u85 Z1066 85),(R Z2112 u97 97),Z3641,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1080 21),(R (R Z2141 u44 44) u58 58),Z3652⟩,⟨(R Z322 u5 5),Z1353,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3833⟩,⟨Z544,Z1614,(R u56 Z2869 56),Z3979⟩,⟨Z811,(R u37 Z1879 37),Z3351,Z811⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1156 85),Z2209,Z3710⟩,⟨(R u1 Z421 1),(R u85 Z1487 85),Z2560,Z3882⟩,⟨Z565,Z1726,(R u121 Z2943 121),Z4054⟩,⟨(R Z908 u17 17),Z1958,Z3470,(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1201 56),Z2325,Z3758⟩,⟨(R Z481 u14 14),Z1539,(R u124 (R u116 Z2681 116) 124),Z3919⟩,⟨(R (R Z616 u92 92) u108 108),Z1771,(R Z3182 u64 64),Z4107⟩,⟨Z956,Z2016,Z3521,Z956⟩⟩,⟨⟨Z160,(R u121 Z1271 121),Z2372,Z3784⟩,⟨Z518,Z1570,(R (R Z2802 u117 117) u120 120),(R (R Z3949 u14 14) u78 78)⟩,⟨Z782,(R Z1813 u97 97),(R u128 (R (R Z3314 u120 120) u127 127) 128),Z782⟩,⟨(R (R Z1011 u28 28) u52 52),Z2064,Z3598,(R (R Z1011 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1104 85),Z2150,Z3658⟩,⟨Z336,(R (R Z1365 u28 28) u59 59),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3861⟩,⟨Z548,(R (R Z1631 u28 28) u64 64),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4022⟩,⟨Z822,(R u101 Z1895 101),Z3417,Z822⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),(R (R Z2219 u108 108) u123 123),Z3716⟩,⟨(R u65 Z446 65),Z1504,(R (R Z2567 u52 52) u58 58),Z3886⟩,⟨Z576,Z1732,(R u63 (R u57 Z3106 57) 63),Z4063⟩,⟨Z926,(R u37 Z1971 37),Z3495,Z926⟩⟩,⟨⟨(R u65 Z128 65),Z1219,Z2335,Z3762⟩,⟨Z495,Z1553,(R u124 (R u116 Z2693 116) 124),Z3928⟩,⟨Z656,Z1782,(R u128 Z3187 128),Z4116⟩,⟨Z967,(R u56 Z2023 56),Z3563,Z967⟩⟩,⟨⟨Z174,Z1294,(R Z2379 u78 78),Z3791⟩,⟨Z525,Z1580,(R u56 Z2812 56),(R (R Z3953 u14 14) u78 78)⟩,⟨Z786,Z1819,Z3321,Z786⟩,⟨(R u116 Z1025 116),(R u57 Z2076 57),Z3615,(R u116 Z1025 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1128,(R (R Z2167 u108 108) u122 122),Z3665⟩,⟨Z400,(R (R Z1390 u92 92) u123 123),(R u128 Z2475 128),Z3874⟩,⟨Z555,Z1646,(R u57 Z2925 57),Z4026⟩,⟨Z896,(R u37 Z1911 37),Z3433,Z896⟩⟩,⟨⟨(R u1 Z92 1),(R u56 Z1189 56),(R Z2299 u47 47),Z3722⟩,⟨Z462,Z1515,Z2613,Z3900⟩,⟨(R (R Z589 u28 28) u44 44),Z1752,(R u63 (R u57 Z3118 57) 63),Z4070⟩,⟨Z936,(R u101 Z1986 101),Z3508,Z936⟩⟩,⟨⟨Z149,Z1235,Z2346,Z3773⟩,⟨Z505,Z1558,(R u56 Z2765 56),Z3932⟩,⟨Z724,(R Z1791 u33 33),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z4125⟩,⟨Z980,(R u56 Z2030 56),Z3569,Z980⟩⟩,⟨⟨Z180,(R (R Z1312 u28 28) u58 58),Z2415,Z3823⟩,⟨Z532,Z1587,(R u63 Z2823 63),Z3965⟩,⟨Z796,(R (R Z1843 u44 44) u52 52),Z3327,Z796⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2102 121),Z3619,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1140 21),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3680⟩,⟨Z404,(R u21 Z1449 21),(R u57 Z2490 57),Z3878⟩,⟨Z559,(R Z1653 u92 92),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4041⟩,⟨Z901,(R u101 Z1936 101),Z3439,Z901⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1197 56),(R u101 Z2313 101),Z3742⟩,⟨Z474,(R Z1525 u14 14),(R (R Z2619 u52 52) u59 59),Z3910⟩,⟨(R Z612 u92 92),(R Z1761 u97 97),Z3178,Z4103⟩,⟨Z945,(R u101 Z1999 101),Z3514,Z945⟩⟩,⟨⟨Z156,(R u57 Z1248 57),Z2356,Z3778⟩,⟨Z513,(R u63 Z1562 63),Z2770,(R (R Z3943 u14 14) u78 78)⟩,⟨Z771,Z1808,(R u63 (R (R Z3237 u47 47) u59 59) 63),Z4139⟩,⟨Z989,Z2046,Z3575,Z989⟩⟩,⟨⟨Z187,(R (R Z1337 u92 92) u122 122),(R Z2432 u127 127),Z3829⟩,⟨Z539,(R Z1603 u127 127),(R (R (R Z2853 u117 117) u120 120) u127 127),Z3971⟩,⟨(R Z801 u14 14),(R u116 Z1854 116),Z3335,(R Z801 u14 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2117,Z3644,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1081 21),(R Z2142 u58 58),Z3653⟩,⟨Z331,Z1358,(R (R Z2457 u44 44) u47 47),Z3835⟩,⟨Z545,(R Z1627 u28 28),(R u56 Z2875 56),Z4017⟩,⟨Z812,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3385,Z812⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1159 85),Z2211,Z3712⟩,⟨(R u65 Z434 65),Z1496,(R (R Z2562 u52 52) u58 58),Z3883⟩,⟨Z566,Z1727,(R u121 Z2944 121),Z4056⟩,⟨Z920,(R u37 Z1959 37),Z3473,Z920⟩⟩,⟨⟨(R u65 Z125 65),(R u56 Z1202 56),Z2329,Z3759⟩,⟨(R Z484 u14 14),Z1544,(R u124 (R u116 Z2682 116) 124),Z3922⟩,⟨(R (R Z617 u92 92) u108 108),Z1773,(R Z3183 u58 58),Z4112⟩,⟨(R Z957 u17 17),(R u56 Z2017 56),Z3524,(R Z957 u17 17)⟩⟩,⟨⟨Z161,(R u121 Z1274 121),Z2376,Z3786⟩,⟨Z520,(R u63 Z1571 63),(R (R Z2803 u117 117) u120 120),(R (R Z3950 u14 14) u78 78)⟩,⟨Z783,(R Z1814 u97 97),Z3317,Z783⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2067 57),Z3601,(R (R Z1013 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1105 85),Z2161,Z3660⟩,⟨Z344,(R (R Z1366 u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3866⟩,⟨Z550,(R (R Z1632 u28 28) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4023⟩,⟨(R Z826 u78 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3424,(R Z826 u78 78)⟩⟩,⟨⟨Z88,Z1180,(R (R Z2220 u108 108) u123 123),Z3718⟩,⟨(R u65 Z450 65),Z1507,(R u116 Z2583 116),Z3895⟩,⟨(R Z586 u28 28),(R Z1734 u33 33),(R u57 Z3111 57),Z4067⟩,⟨Z927,(R u37 Z1974 37),Z3500,Z927⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2340,Z3763⟩,⟨Z499,Z1554,(R (R u116 Z2696 116) u120 120),Z3929⟩,⟨(R (R Z665 u69 69) u78 78),Z1785,(R u128 Z3188 128),Z4117⟩,⟨Z968,(R u56 Z2025 56),Z3564,Z968⟩⟩,⟨⟨Z175,Z1305,(R Z2381 u78 78),Z3792⟩,⟨Z528,Z1582,(R u56 Z2813 56),(R (R Z3954 u14 14) u78 78)⟩,⟨Z787,Z1831,Z3322,Z787⟩,⟨(R u116 Z1031 116),(R u57 Z2080 57),Z3616,(R u116 Z1031 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1130 21),(R (R Z2169 u108 108) u122 122),Z3666⟩,⟨Z401,(R (R Z1391 u92 92) u123 123),(R u128 Z2477 128),Z3875⟩,⟨Z556,(R u128 Z1647 128),(R u57 Z2926 57),Z4027⟩,⟨Z897,(R u37 Z1913 37),Z3434,Z897⟩⟩,⟨⟨(R u1 Z99 1),(R u56 Z1191 56),(R u101 Z2304 101),Z3724⟩,⟨Z463,Z1518,(R (R Z2615 u52 52) u59 59),Z3903⟩,⟨(R (R Z590 u28 28) u44 44),Z1753,(R u121 Z3137 121),Z4071⟩,⟨Z941,(R u101 Z1995 101),Z3509,Z941⟩⟩,⟨⟨Z150,(R u57 Z1239 57),(R Z2351 u14 14),Z3774⟩,⟨(R Z506 u78 78),Z1559,(R u56 Z2766 56),Z3933⟩,⟨(R Z747 u47 47),Z1796,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4126⟩,⟨Z982,(R u56 Z2031 56),Z3570,Z982⟩⟩,⟨⟨Z181,(R (R Z1314 u28 28) u58 58),Z2421,Z3826⟩,⟨Z533,Z1591,(R u63 Z2824 63),Z3966⟩,⟨Z797,(R (R Z1844 u44 44) u52 52),Z3328,Z797⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),Z3620,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3690⟩,⟨Z405,(R u21 Z1452 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3879⟩,⟨Z560,Z1712,(R u121 Z2940 121),Z4042⟩,⟨Z903,(R u101 Z1938 101),Z3447,Z903⟩⟩,⟨⟨(R u65 Z115 65),(R u56 Z1198 56),(R u101 Z2316 101),Z3745⟩,⟨Z475,Z1527,(R u116 Z2630 116),Z3911⟩,⟨(R Z613 u108 108),(R Z1763 u97 97),(R (R Z3179 u58 58) u64 64),Z4104⟩,⟨Z946,(R u101 Z2000 101),Z3515,Z946⟩⟩,⟨⟨Z157,(R u57 Z1251 57),Z2361,Z3780⟩,⟨Z515,(R u63 Z1563 63),Z2771,(R (R Z3944 u14 14) u78 78)⟩,⟨Z772,Z1809,(R u128 (R u124 Z3302 124) 128),Z4141⟩,⟨Z990,Z2048,Z3577,Z990⟩⟩,⟨⟨Z190,(R (R Z1338 u92 92) u122 122),(R Z2433 u127 127),Z3830⟩,⟨Z541,Z1606,(R (R (R Z2856 u117 117) u120 120) u127 127),Z3972⟩,⟨Z808,(R u116 Z1860 116),Z3337,Z808⟩,⟨Z1076,Z2135,Z3645,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1085 21),(R (R Z2143 u44 44) u58 58),Z3654⟩,⟨Z333,(R (R Z1363 u28 28) u59 59),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3840⟩,⟨Z546,(R (R Z1628 u28 28) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4018⟩,⟨Z820,(R u101 Z1889 101),Z3412,Z820⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1166 85),Z2214,Z3713⟩,⟨(R u65 Z440 65),Z1500,(R (R Z2563 u52 52) u58 58),Z3884⟩,⟨Z567,Z1728,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4057⟩,⟨Z923,(R u37 Z1961 37),Z3488,Z923⟩⟩,⟨⟨(R u65 Z126 65),Z1213,Z2330,Z3760⟩,⟨Z488,(R Z1547 u78 78),(R u124 (R u116 Z2687 116) 124),Z3924⟩,⟨(R (R Z639 u5 5) u14 14),Z1774,(R (R Z3184 u58 58) u64 64),Z4114⟩,⟨(R Z959 u17 17),(R u56 Z2019 56),Z3525,(R Z959 u17 17)⟩⟩,⟨⟨Z163,(R u121 Z1277 121),(R Z2377 u78 78),Z3787⟩,⟨Z521,(R u63 Z1572 63),Z2806,(R (R Z3951 u14 14) u78 78)⟩,⟨Z784,(R Z1817 u97 97),Z3318,Z784⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2070 57),Z3613,(R (R Z1014 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1107 85),(R (R Z2164 u108 108) u122 122),Z3661⟩,⟨Z358,(R Z1367 u59 59),(R u128 Z2464 128),Z3868⟩,⟨Z551,(R u128 Z1636 128),(R u57 Z2923 57),Z4024⟩,⟨Z883,(R u37 Z1906 37),Z3427,Z883⟩⟩,⟨⟨(R u1 Z90 1),Z1182,(R (R Z2221 u108 108) u123 123),Z3719⟩,⟨Z455,Z1511,(R Z2592 u122 122),(R (R Z3896 u14 14) u78 78)⟩,⟨(R Z587 u44 44),(R Z1735 u33 33),(R u57 Z3112 57),Z4068⟩,⟨Z929,(R Z1983 u47 47),Z3501,Z929⟩⟩,⟨⟨(R u65 Z130 65),(R Z1230 u120 120),Z2341,Z3764⟩,⟨Z500,Z1556,Z2753,Z3930⟩,⟨(R (R Z668 u69 69) u78 78),(R Z1787 u33 33),(R u128 Z3200 128),Z4122⟩,⟨Z969,(R u56 Z2028 56),Z3566,Z969⟩⟩,⟨⟨Z176,(R (R Z1310 u28 28) u58 58),Z2409,Z3813⟩,⟨Z530,Z1584,(R u63 (R u56 Z2814 56) 63),(R (R Z3959 u14 14) u78 78)⟩,⟨Z794,(R (R Z1839 u44 44) u52 52),Z3323,Z794⟩,⟨(R Z1036 u92 92),(R u121 Z2093 121),Z3617,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1131 21),Z2170,Z3668⟩,⟨Z402,(R (R Z1392 u92 92) u123 123),(R Z2483 u108 108),Z3876⟩,⟨Z557,(R u128 Z1648 128),(R u57 Z2927 57),Z4032⟩,⟨Z898,(R u101 Z1932 101),Z3436,Z898⟩⟩,⟨⟨(R u1 Z102 1),Z1193,(R u101 Z2310 101),Z3735⟩,⟨Z469,(R Z1521 u14 14),(R (R Z2616 u52 52) u59 59),Z3906⟩,⟨(R (R Z591 u28 28) u44 44),Z1755,(R (R Z3155 u117 117) u127 127),Z4072⟩,⟨Z943,(R u101 Z1997 101),Z3510,Z943⟩⟩,⟨⟨Z151,(R u57 Z1242 57),(R Z2353 u14 14),Z3775⟩,⟨(R Z507 u78 78),(R u63 Z1560 63),(R u56 Z2767 56),Z3938⟩,⟨(R Z748 u47 47),Z1799,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z4133⟩,⟨(R Z983 u81 81),Z2033,Z3572,(R Z983 u81 81)⟩⟩,⟨⟨Z182,Z1319,Z2426,Z3827⟩,⟨Z534,Z1596,(R u63 Z2826 63),Z3969⟩,⟨(R Z798 u14 14),(R u116 Z1847 116),Z3331,(R Z798 u14 14)⟩,⟨(R u85 Z1062 85),(R u121 Z2109 121),Z3632,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1144 21),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3707⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3880⟩,⟨Z562,Z1723,(R u121 Z2941 121),Z4050⟩,⟨(R Z904 u17 17),(R u101 Z1940 101),Z3449,(R Z904 u17 17)⟩⟩,⟨⟨(R u65 Z116 65),Z1199,(R u101 Z2317 101),Z3746⟩,⟨Z479,Z1533,(R Z2646 u123 123),Z3916⟩,⟨(R (R Z614 u92 92) u108 108),Z1765,(R (R Z3180 u58 58) u64 64),Z4105⟩,⟨Z953,Z2009,Z3517,Z953⟩⟩,⟨⟨Z158,(R u121 Z1265 121),Z2366,Z3782⟩,⟨Z516,Z1565,(R Z2778 u53 53),(R (R Z3945 u14 14) u78 78)⟩,⟨Z775,Z1810,(R u128 (R u124 Z3303 124) 128),Z4146⟩,⟨Z995,(R Z2058 u120 120),Z3578,Z995⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z1340 u92 92) u122 122),Z2435,Z3831⟩,⟨Z542,Z1608,(R u56 Z2862 56),Z3973⟩,⟨Z809,(R Z1866 u108 108),Z3339,Z809⟩,⟨(R u21 Z1077 21),(R (R Z2138 u44 44) u58 58),Z3649,(R u21 Z1077 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
