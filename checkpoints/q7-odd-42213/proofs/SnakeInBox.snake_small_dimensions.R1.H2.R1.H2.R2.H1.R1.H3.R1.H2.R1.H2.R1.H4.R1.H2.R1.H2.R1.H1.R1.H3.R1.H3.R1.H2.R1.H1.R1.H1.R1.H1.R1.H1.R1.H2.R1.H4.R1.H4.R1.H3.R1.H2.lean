import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226767) (lf 8117540287063797563540) (lf 3195139)) (node (lf 13758472325) (lf 16711622837) (lf 17114587351) (lf 3342661)) (node (lf 101165338624136) (lf 1564859) (lf 1957999) (lf 136349643374616)) (node (lf 15503515783) (lf 630851) (lf 1153058410315284696) (lf 117661971955796))) (node (node (lf 4630618117) (lf 11879686313) (lf 1108007568553951430) (lf 3277077)) (node (lf 79724123619464) (lf 4501284810151336230938) (lf 17181671640) (lf 3277149)) (node (lf 12684796045) (lf 106115557171377) (lf 140753462198448) (lf 105564391079976)) (node (lf 792726454291169416) (lf 1679437) (lf 16846119099) (lf 139653412798566))) (node (node (lf 4765048839) (lf 33538661834789) (lf 6376087635) (lf 3211559)) (node (lf 46732801122323) (lf 11658900736126696767532) (lf 495453140528414790) (lf 3195245)) (node (lf 158333969637400) (lf 11953868503918561476612) (lf 2007219) (lf 126455917625396)) (node (lf 128655344124076) (lf 7449862223) (lf 69827243663423) (lf 128655344124076))) (node (node (lf 10268778631) (lf 9002857884217955877012) (lf 1810645) (lf 3326259)) (node (lf 117110136316053) (lf 16980091053) (lf 1007723) (lf 116557896908816)) (node (lf 99517413499013) (lf 15503843527) (lf 2072821) (lf 14227767363)) (node (lf 12684992653) (lf 5839151123) (lf 141304359002305) (lf 12684992653)))) (node (node (node (lf 286727) (lf 26941189333009) (lf 9003002018649834291348) (lf 3260675)) (node (lf 9731956871) (lf 12416524441) (lf 2089183) (lf 3293511)) (node (lf 118759605084296) (lf 17114325167) (lf 13503584176538449985582) (lf 12080021539)) (node (lf 468400752277372964) (lf 745551) (lf 2056315) (lf 136353669906516))) (node (node (lf 10000343173) (lf 11879653521) (lf 16711885015) (lf 3277079)) (node (lf 1204243) (lf 16845889723) (lf 134156258132164) (lf 3244383)) (node (lf 120958896734348) (lf 1153027620231119024) (lf 17181802672) (lf 117659019165736)) (node (lf 385069) (lf 5167947789) (lf 68727664902204) (lf 16913358972))) (node (node (lf 13356032135) (lf 32988906012708) (lf 1810525) (lf 3326247)) (node (lf 46732801122309) (lf 12685107381) (lf 495452590436827174) (lf 3211631)) (node (lf 417827) (lf 13758931077) (lf 2023603) (lf 138550545711156)) (node (lf 7315267629) (lf 16040714439) (lf 69827176546366) (lf 7315267629))) (node (node (lf 92919001325701) (lf 12819308711) (lf 14832804045) (lf 3309885)) (node (lf 47830433718291) (lf 69823350956079) (lf 2056427) (lf 139647641436176)) (node (lf 810742502202318980) (lf 15503777927) (lf 2007221) (lf 15435874371)) (node (lf 4228259887) (lf 14698602707) (lf 17249067201) (lf 4228259887)))) (node (node (node (lf 1106053) (lf 35737416572945) (lf 51682885648406) (lf 3350935)) (node (lf 11745222791) (lf 106115288703129) (lf 17114587351) (lf 3244363)) (node (lf 1532059) (lf 35738356260897) (lf 17114718415) (lf 14227767331)) (node (lf 97318121824421) (lf 12175328519692063703106) (lf 8523833435) (lf 14362173526))) (node (node (lf 13221601413) (lf 3959857203) (lf 16711885013) (lf 3326241)) (node (lf 3422740499) (lf 1548349) (lf 1099008066618687652) (lf 3342687)) (node (lf 12751945870) (lf 581699) (lf 811091) (lf 136350717116456)) (node (lf 483375) (lf 13758931085) (lf 9445872513900345131228) (lf 139654620758136))) (node (node (lf 22541666164743) (lf 103916265447589) (lf 1567320846287716428) (lf 3260715)) (node (lf 12147925139) (lf 12953559221) (lf 1108012517094375590) (lf 3187075)) (node (lf 29139809902597) (lf 13758931077) (lf 1859795) (lf 116561118134336)) (node (lf 3984766962290204639244) (lf 16040714383) (lf 9445881521099734106334) (lf 3984766962290204639244))) (node (node (lf 10268844169) (lf 1107989974287270054) (lf 69825364451415) (lf 3277119)) (node (lf 18143619768341) (lf 12953575611) (lf 2072813) (lf 105563317338136)) (node (lf 10846892702916925472774) (lf 14564237449) (lf 2040055) (lf 1597547)) (node (lf 4228243471) (lf 1744981) (lf 2105597) (lf 4228243471)))) (node (node (node (lf 106662426886276) (lf 12953460911) (lf 999917878962176198) (lf 3326221)) (node (lf 2951623176328392572936) (lf 1531963) (lf 14899970264) (lf 3244369)) (node (lf 12550627475) (lf 35738289143856) (lf 9372022478413690945710) (lf 16643981347)) (node (lf 101716705222821) (lf 1794255) (lf 16980599003) (lf 139652339056726))) (node (node (lf 1543577607) (lf 12148170899) (lf 16711884953) (lf 3260709)) (node (lf 945853788618653843) (lf 35738221977645) (lf 61029808365639) (lf 3309923)) (node (lf 14899724430) (lf 1630403) (lf 2023669) (lf 12080144436)) (node (lf 1433773) (lf 7449747535) (lf 9335178535360133824700) (lf 1433773))) (node (node (lf 9739988966106397196292) (lf 6936804533563976614036) (lf 14832853205) (lf 3195187)) (node (lf 12147957909) (lf 16980123837) (lf 1925227) (lf 98965710602256)) (node (lf 11611218085) (lf 56630687883271) (lf 16980582645) (lf 15772155968)) (node (lf 15906250925) (lf 5839167571) (lf 9445881518900173848766) (lf 15906250925))) (node (node (lf 9731940485) (lf 135252682358950) (lf 14967070935) (lf 3195205)) (node (lf 13745371906056) (lf 17114341567) (lf 16980484269) (lf 117657945423896)) (node (lf 15503532199) (lf 118760544960648) (lf 16577781975) (lf 16912449603)) (node (lf 16040468655) (lf 46734747664404) (lf 17249018049) (lf 16040468655))))) (node (node (node (node (lf 155653) (lf 16040452239) (lf 9003002018649834406036) (lf 3219847)) (node (lf 13758734477) (lf 12953526441) (lf 1827031) (lf 3162439)) (node (lf 118757524668552) (lf 17114325179) (lf 69826438291535) (lf 138548666662936)) (node (lf 1035923583082487942) (lf 745549) (lf 1153058410315284664) (lf 126458065109076))) (node (node (lf 2483200005) (lf 12953460909) (lf 14564384981) (lf 3162391)) (node (lf 96766755192972) (lf 12819341499) (lf 1859683) (lf 3293533)) (node (lf 120956615032972) (lf 869299194305118384) (lf 15973843120) (lf 11274838056)) (node (lf 828755251310133384) (lf 5436448837) (lf 2072701) (lf 16643981419))) (node (node (lf 11208302727) (lf 33538661834773) (lf 8255168603) (lf 3227943)) (node (lf 29138736029701) (lf 106115557187765) (lf 495453140528414758) (lf 3244397)) (node (lf 158333969637392) (lf 1459208065340948484) (lf 2056439) (lf 12080472116)) (node (lf 1417261) (lf 7449731087) (lf 69827243532351) (lf 1417261))) (node (node (lf 11342520455) (lf 9002857885867424645268) (lf 16980353229) (lf 3178813)) (node (lf 12147925125) (lf 9298023808194401697964) (lf 1941739) (lf 117657408552976)) (node (lf 12148121765) (lf 13893165191) (lf 16980549845) (lf 14228676692)) (node (lf 15906349229) (lf 14430150867) (lf 17249067257) (lf 15906349229)))) (node (node (node (lf 548871) (lf 35737416605737) (lf 1761367) (lf 3293443)) (node (lf 96216999387271) (lf 16711622825) (lf 14967070935) (lf 3342663)) (node (lf 972878684850651272) (lf 2089151) (lf 17114718439) (lf 12885426211)) (node (lf 468396903785332744) (lf 876623) (lf 8523849851) (lf 138552693194836))) (node (node (lf 11074084997) (lf 12953460881) (lf 14564384921) (lf 3293463)) (node (lf 1543675923) (lf 12550824091) (lf 134156258132132) (lf 3277151)) (node (lf 12819062927) (lf 1153027620096901296) (lf 1007715) (lf 126455112319016)) (node (lf 483373) (lf 7315628109) (lf 68727664771132) (lf 17046683755))) (node (node (lf 891803995215036551) (lf 32988906012692) (lf 68725718605909) (lf 3162411)) (node (lf 10182836929063844724740) (lf 139100906021045) (lf 131407143297191) (lf 3244399)) (node (lf 811043) (lf 1745093) (lf 2056419) (lf 139650057355316)) (node (lf 4094009381) (lf 13893165199) (lf 69827176415294) (lf 4094009381))) (node (node (lf 10268778629) (lf 16577454265) (lf 16980353237) (lf 3162431)) (node (lf 47830433718279) (lf 1432179870104240174) (lf 1941613) (lf 10200834072)) (node (lf 1368103) (lf 127008023044231) (lf 16443416757) (lf 15436636262)) (node (lf 7449485359) (lf 14430134419) (lf 17249067201) (lf 7449485359)))) (node (node (node (lf 1597573) (lf 106114751783081) (lf 47834259308566) (lf 3178761)) (node (lf 13892968591) (lf 101716973658265) (lf 17248805081) (lf 3260747)) (node (lf 1794203) (lf 35738356162593) (lf 17114718383) (lf 14362001443)) (node (lf 101716705222823) (lf 1695949) (lf 8523833403) (lf 15772336214))) (node (node (lf 11074183301) (lf 3557187603) (lf 14564368537) (lf 3178789)) (node (lf 10403094675) (lf 35738222026805) (lf 134156257886372) (lf 3162467)) (node (lf 14899429518) (lf 680003) (lf 811059) (lf 138549740404776)) (node (lf 876591) (lf 1062970472097415308) (lf 9445872513900345131196) (lf 139654889193596))) (node (node (lf 13745036271621) (lf 103916265447573) (lf 14832853205) (lf 3309867)) (node (lf 14295408787) (lf 139101174472885) (lf 1108016365720617126) (lf 3219847)) (node (lf 10773096719422698307588) (lf 14295801989) (lf 1859763) (lf 117660629778496)) (node (lf 11879686309) (lf 1071978770998018190) (lf 9445881521099734106302) (lf 11879686309))) (node (node (lf 11342585993) (lf 135252682408114) (lf 69825364418639) (lf 3326271)) (node (lf 13745439023113) (lf 140200686117051) (lf 1941709) (lf 10201096216)) (node (lf 10847144907794593103878) (lf 14497136836) (lf 17114783975) (lf 1925315)) (node (lf 7449600047) (lf 51132995510293) (lf 17249050817) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 11879702673) (lf 1108007568621101266) (lf 3162383)) (node (lf 2951695242168969052172) (lf 4228358203) (lf 140752388325592) (lf 3178845)) (node (lf 14698373275) (lf 35738289143840) (lf 17248936173) (lf 16912449571)) (node (lf 97318121808009) (lf 1925327) (lf 16980598971) (lf 15435915366))) (node (node (lf 4764803079) (lf 1532083) (lf 1794139) (lf 3309861)) (node (lf 1220629) (lf 68723839311925) (lf 61029808365607) (lf 3178857)) (node (lf 122058542629006) (lf 1728707) (lf 2056437) (lf 13087703092)) (node (lf 1925293) (lf 6375989319) (lf 9445872510601273245884) (lf 1925293))) (node (node (lf 9740061023700435124228) (lf 9002857885867424759972) (lf 16980353243) (lf 3227955)) (node (lf 14295441557) (lf 12685058221) (lf 893035) (lf 105562780467216)) (node (lf 99517145063557) (lf 12027664488512300269574) (lf 2040053) (lf 136352327729216)) (node (lf 12684992677) (lf 6107603027) (lf 9408965512754617893054) (lf 12684992677))) (node (node (lf 11611021453) (lf 12953526453) (lf 17114587355) (lf 3227973)) (node (lf 17593863946248) (lf 12953575599) (lf 15906480301) (lf 126454038577176)) (node (lf 127004935774343) (lf 14497136776) (lf 2023655) (lf 16913031292)) (node (lf 12819226791) (lf 50583239688212) (lf 2105537) (lf 12819226791))))) (node (node (node (node (lf 548869) (lf 1450033) (lf 9002984002601856041108) (lf 3227907)) (node (lf 918828891648401540) (lf 12953526425) (lf 17114587343) (lf 3227975)) (node (lf 118759605084308) (lf 17114325179) (lf 69826438291503) (lf 139648178307096)) (node (lf 1384489) (lf 876621) (lf 9445854497302812229816) (lf 14227955796))) (node (node (lf 4630683653) (lf 11879686289) (lf 136903762043093) (lf 3211543)) (node (lf 96766755192968) (lf 12685107355) (lf 13060772241828601151522) (lf 3342685)) (node (lf 120958896783508) (lf 1153027620231151800) (lf 140753462198448) (lf 13087604776)) (node (lf 828759099802173576) (lf 6241755205) (lf 68727731888189) (lf 16644923512))) (node (node (lf 13355786375) (lf 29140480991253) (lf 14698569883) (lf 3260711)) (node (lf 46730922074117) (lf 12953559227) (lf 468430992672604198) (lf 3309933)) (node (lf 303139) (lf 14295867589) (lf 2023651) (lf 15772057652)) (node (lf 3288703013) (lf 4058707078566841466894) (lf 69826438225983) (lf 3288703013))) (node (node (lf 84122371432581) (lf 12819308723) (lf 1810637) (lf 3244349)) (node (lf 14295408773) (lf 1564735) (lf 1958123) (lf 15771762704)) (node (lf 11611185285) (lf 15503909063) (lf 16980549813) (lf 14362001475)) (node (lf 15906218125) (lf 14698586323) (lf 141304358969537) (lf 15906218125)))) (node (node (node (lf 548883) (lf 26941055115281) (lf 52232641372183) (lf 3318163)) (node (lf 11745239183) (lf 16711622809) (lf 17114587355) (lf 3162443)) (node (lf 155037179535378) (lf 1581121) (lf 16040911055) (lf 548899)) (node (lf 468400752277372936) (lf 745539) (lf 8389615707) (lf 139652204838996))) (node (node (lf 13221568645) (lf 7084346957107568115856) (lf 14564384921) (lf 3162395)) (node (lf 3422724115) (lf 16845856923) (lf 129757540286628) (lf 3293535)) (node (lf 14966546575) (lf 1597507) (lf 1007699) (lf 11275165736)) (node (lf 876589) (lf 14832738501) (lf 563017030879117372) (lf 17047576702))) (node (node (lf 1122313) (lf 29140413874196) (lf 68725718556749) (lf 3195179)) (node (lf 10268876947) (lf 16980091067) (lf 1108016365720846534) (lf 3285391)) (node (lf 1351717) (lf 14295801989) (lf 2056403) (lf 12885450816)) (node (lf 7315234853) (lf 16040845519) (lf 69826371108926) (lf 7315234853))) (node (node (lf 11342520453) (lf 16577454247) (lf 16980353229) (lf 3211583)) (node (lf 1252013892092182534) (lf 1432213954964701230) (lf 1639378441399517260) (lf 92369177608216)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 17114800375) (lf 876611)) (node (lf 4228243495) (lf 14698569875) (lf 17249050873) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 97318524493969) (lf 51682885550102) (lf 3326217)) (node (lf 927837190414786694) (lf 106115288604825) (lf 17248788697) (lf 3293515)) (node (lf 14698111123) (lf 35738221944865) (lf 16040714415) (lf 15435874339)) (node (lf 97318121824393) (lf 1679555) (lf 114248139091603012690067514) (lf 136353804124246))) (node (node (lf 13221798021) (lf 11289668610479358230546) (lf 2040025) (lf 3195173)) (node (lf 14161191059) (lf 68723839311931) (lf 1892455) (lf 3195235)) (node (lf 14899724442) (lf 811075) (lf 679987) (lf 139649252048936)) (node (lf 876603) (lf 1695823) (lf 9445872513900345000124) (lf 876603))) (node (node (lf 22541666164741) (lf 101716973625493) (lf 16980353243) (lf 3326251)) (node (lf 117110136283283) (lf 12953559213) (lf 66527500754985) (lf 3342715)) (node (lf 10773132750418740527108) (lf 1630279) (lf 1728691) (lf 126456722931776)) (node (lf 12685025453) (lf 184723389923404) (lf 9445881521099733975230) (lf 12685025453))) (node (node (lf 11342651529) (lf 135252279705766) (lf 1576312102422495310) (lf 3350935)) (node (lf 18143619751945) (lf 12953575599) (lf 1941677) (lf 13087473688)) (node (lf 11745435815) (lf 118760544960648) (lf 17114783959) (lf 16643981379)) (node (lf 11879702695) (lf 50583239802948) (lf 17249050817) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 106114751766697) (lf 1108004270019068102) (lf 3211535)) (node (lf 97316511015053) (lf 4094124083) (lf 17181688028) (lf 3195229)) (node (lf 10403094669) (lf 35738289045536) (lf 16040960177) (lf 17046683683)) (node (lf 6789194545579406164104) (lf 1794243) (lf 17114816731) (lf 15772467302))) (node (node (lf 2617434119) (lf 1466515) (lf 6376104027) (lf 3326245)) (node (lf 29138736029715) (lf 68723839311917) (lf 56631493189671) (lf 3211625)) (node (lf 35736342700049) (lf 1613893) (lf 2007267) (lf 116560312827956)) (node (lf 1925295) (lf 7449731143) (lf 2089087) (lf 1925295))) (node (node (lf 9731907719) (lf 9002857885867424759956) (lf 14832804045) (lf 3277107)) (node (lf 99516071190661) (lf 139100905971885) (lf 909419) (lf 9664225296)) (node (lf 12148088997) (lf 12027736546106338197510) (lf 16712114389) (lf 138551351017536)) (node (lf 11611185293) (lf 5704933395) (lf 17249067261) (lf 11611185293))) (node (node (lf 13758505101) (lf 12416622761) (lf 1827035) (lf 3260741)) (node (lf 17593863929864) (lf 140200686117039) (lf 16980484301) (lf 10201423896)) (node (lf 11745419399) (lf 14497120392) (lf 2023639) (lf 17046683715)) (node (lf 11745419407) (lf 117112149942421) (lf 3162371) (lf 11745419407))))) (node (node (node (node (lf 155655) (lf 35737416622121) (lf 9003002017000365523092) (lf 3252619)) (node (lf 1216014783430647814) (lf 16711688377) (lf 1827023) (lf 3260743)) (node (lf 972878684850651272) (lf 1564847) (lf 13503516619794991923246) (lf 11274616867)) (node (lf 216195324652584968) (lf 647235) (lf 1121531563521802424) (lf 15772319828))) (node (node (lf 4630814725) (lf 12953460905) (lf 1777879) (lf 3227927)) (node (lf 96766755176584) (lf 12819325083) (lf 1892579) (lf 3211615)) (node (lf 120958896783500) (lf 1153027620231151792) (lf 17181819056) (lf 116559507521576)) (node (lf 828759099802157192) (lf 7315497029) (lf 68727664902236) (lf 16912449643))) (node (node (lf 11208351879) (lf 33538661720085) (lf 9224371956933029675162) (lf 3309863)) (node (lf 46732801155093) (lf 139101174472891) (lf 495453140528185382) (lf 3342701)) (node (lf 319523) (lf 1679557) (lf 2023635) (lf 136351522422836)) (node (lf 4094042157) (lf 14966972615) (lf 69827176546398) (lf 4094042157))) (node (node (lf 9731907717) (lf 12416606375) (lf 2072797) (lf 3277117)) (node (lf 14295670933) (lf 69823350956091) (lf 1925347) (lf 136349106503696)) (node (lf 12148056197) (lf 14430036103) (lf 2007253) (lf 14362894422)) (node (lf 3288719399) (lf 14295916691) (lf 2105599) (lf 3288719399)))) (node (node (node (lf 9518817198302440767492) (lf 35737416605713) (lf 51682885648454) (lf 3326211)) (node (lf 13892722831) (lf 106115288703145) (lf 14967038159) (lf 3195211)) (node (lf 1269907) (lf 35738356260913) (lf 16040911023) (lf 1597475)) (node (lf 468400752277356552) (lf 876635) (lf 8389615675) (lf 126458199326806))) (node (node (lf 11074117765) (lf 1466419) (lf 1777877) (lf 3293473)) (node (lf 1812127763) (lf 9224227824150620029082) (lf 134155586797732) (lf 3318163)) (node (lf 14966841487) (lf 565315) (lf 1007667) (lf 15771959336)) (node (lf 385059) (lf 15906480325) (lf 68726725247036) (lf 138555109113976))) (node (node (lf 22541129293831) (lf 32988905898004) (lf 1567303803656110156) (lf 3244331)) (node (lf 99516071190675) (lf 106115557138605) (lf 1108016365720846502) (lf 3252619)) (node (lf 29140078370853) (lf 1613957) (lf 2056371) (lf 13087801408)) (node (lf 7315365933) (lf 14966972559) (lf 140203773386943) (lf 7315365933))) (node (node (lf 92919001391241) (lf 104465954128038) (lf 1826911) (lf 3244351)) (node (lf 1253401) (lf 12953575611) (lf 1639370194860736556) (lf 98966247473176)) (node (lf 56627600613383) (lf 13356277897) (lf 16712130775) (lf 1925187)) (node (lf 7449468967) (lf 8043744303020015894674) (lf 141304224751809) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 11879702697) (lf 9076798002144061571270) (lf 3178765)) (node (lf 1771031555610981269512) (lf 9150449853405299277976) (lf 140752388325592) (lf 3342667)) (node (lf 14698373275) (lf 292768064666468384) (lf 140203773452495) (lf 1925155)) (node (lf 101716168335497) (lf 1695939) (lf 17114833147) (lf 138552827412566))) (node (node (lf 1105927) (lf 1482931) (lf 1777817) (lf 3227941)) (node (lf 14161240211) (lf 68723570860085) (lf 61029942616135) (lf 3228003)) (node (lf 122058542629006) (lf 1614019) (lf 67076786634802) (lf 105565196386356)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 9445872513899808129212) (lf 10994736881380318609442))) (node (node (lf 22541666230281) (lf 103915996881045) (lf 1810651) (lf 3162419)) (node (lf 10268876933) (lf 139101174472877) (lf 197919140266024) (lf 92368640737296)) (node (lf 99517413531813) (lf 56630687948871) (lf 9224480056518695862450) (lf 12885778496)) (node (lf 11879686285) (lf 1728595) (lf 9445881521099197104318) (lf 11879686285))) (node (node (lf 1207006484530044932) (lf 135252682408102) (lf 1576329145188302926) (lf 3178821)) (node (lf 17593863946260) (lf 1581247) (lf 16980484301) (lf 116558433779736)) (node (lf 11342766215) (lf 13289160840) (lf 2089207) (lf 16644595832)) (node (lf 12819243183) (lf 50583239802900) (lf 2105593) (lf 12819243183)))) (node (node (node (lf 4630585349) (lf 97318390276241) (lf 1108007568621101254) (lf 3178773)) (node (lf 97316511015049) (lf 4228341811) (lf 17181688024) (lf 3244381)) (node (lf 12684845197) (lf 35738154827808) (lf 17181819116) (lf 98967321215016)) (node (lf 828759099802173604) (lf 1053962173398220994) (lf 17114816699) (lf 138553901154406))) (node (node (lf 4764917767) (lf 1482805) (lf 8255152219) (lf 3162407)) (node (lf 46730922074131) (lf 68723570810925) (lf 61029808136231) (lf 3178861)) (node (lf 158331889188880) (lf 46734412128261) (lf 2007251) (lf 117659824472116)) (node (lf 1925307) (lf 5302181903) (lf 69827243663455) (lf 1925307))) (node (node (lf 92919001325703) (lf 9002839869819446395028) (lf 16980353237) (lf 3309875)) (node (lf 117108257235077) (lf 16980091061) (lf 876643) (lf 13087408144)) (node (lf 11342749829) (lf 14430101703) (lf 16712114357) (lf 139650862661696)) (node (lf 15906218149) (lf 6107619411) (lf 17249067261) (lf 15906218149))) (node (node (lf 11610988677) (lf 12416622745) (lf 14967038159) (lf 3293509)) (node (lf 101715094446217) (lf 17114341567) (lf 16980484269) (lf 15771828248)) (node (lf 15503581351) (lf 647245) (lf 2039929) (lf 17047249022)) (node (lf 16040452263) (lf 9003002018649834406084) (lf 3187075) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e22cac4e10b29 0x152413b47b588d6 0x1504131426f84de 0x58416d825984b2) (w 0x8dc139426381c6 0x38c0ad825884ef 0x1ee62c585ca8f6f 0x7023ddc3d90821)) (q (w 0x212179c2f305fa 0x14ec2db42fd8762 0x31c12545b78b76 0x12b429e84b28b77) (w 0x65c0ca8322895b 0x80e10180948967 0x14f6243847d073d 0x1006204853f0801))) (q (q (w 0x106a204c3d907ed 0x151c20f47bd8aea 0x11fc1af84198832 0x19163668644883f) (w 0x1c823dfc4f10e91 0x7023e0c2930522 0x1c02178c2f105f6 0x16d217dc437086a)) (q (w 0x1a3a3e1c5970bc2 0x15642c047c58da6 0x1f26185826e8f8f 0x1f2e2bb830b04e5) (w 0x1f3614282890e41 0x1f3437682830de1 0x1f463e5875e8f9f 0x106a3e9c3650839)))) (q (q (q (w 0x14b42e347d58906 0x8dc3e547d7881e 0x1f6e1b384188fb3 0x9723eec62501d9) (w 0x8740e047df8a92 0x1f8e1a284008fc3 0x18aa3f2c4f10b6d 0x77c0e0460d8c1a)) (q (w 0x1cdc14a871e8c57 0x1abc34a47c18f82 0x1f9e0db83910ca6 0x9723f4c17704e9) (w 0xf0c3eb47eb8472 0xb9413943bf877e 0x1f5e17f83288787 0x19560db86110ca9))) (q (q (w 0x9ba3f6c57704e5 0x15942da47ef82ee 0x166c0e047f185be 0x1ef624887bc8fe7) (w 0x1cf23fac6cf0c4d 0x1c7a3fbc0d901b6 0x1aa23fcc27f0512 0x62313c6270d9e)) (q (w 0xa2439646a98eee 0x11b427b85b68eef 0x1ff61ec83f88ff7 0x972269c57b09a5) (w 0x5d413747ff85be 0xc0e18181c09003 0x200e2a3855504e9 0xfe2402c57704e9))))) (q (q (q (q (w 0x194c0db48078a6a 0x2026244849e8ca7 0x1462405c4670fe1 0x15042d8480d8792) (w 0xfb408a8446901f 0x13e411085289023 0x205618581389027 0x1ffe11b85650ffd)) (q (w 0x10123f1c4690fc5 0x1c408148178696 0x206e2c585aa9033 0x12ba40ec0d70215) (w 0x16842ab481f8696 0xe443e286c89043 0x165c2e848238a0e 0x209e3678604904b))) (q (q (w 0x12a2414c00f0c9e 0xb740e0482b867a 0x209c34842cb8596 0x1f72413c391001e) (w 0x180e00786010c06 0x111a416c2b10b51 0x13f4254482f8226 0x20ce03e80a09063)) (q (w 0xb3616682e10381 0x183a41ac15d0955 0x8e405c460f8c22 0xc040ed81c08c23) (w 0x8dc13b825f04ba 0x20e611d8556906f 0xdf2415c82b07e9 0x19dc1a1483b80ce)))) (q (q (q (w 0xe44346883d8bfe 0x1fae06887ea907f 0x169a420c23b0381 0x16642ab48438b16) (w 0x211e1778324908b 0x147a424c55b0b01 0x160a425c52703b2 0x167c0e0484d8ab6)) (q (w 0xca416a82f0909f 0x13ac2d348518656 0x181c302800e90a7 0x181e2ad84a88c0b) (w 0x2156126853507ed 0x215e0fd81f5064d 0x208242cc1110269 0xaec2d5482187d2))) (q (q (w 0x21761d385a690b7 0x9ca42fc1910959 0x96a420c17f1082 0xb942e44861846e) (w 0x20a641481b690c7 0x92a432c16310c1 0xaec06388678a5e 0x193c0db486990b6)) (q (w 0x1a4634883908c9f 0x702161c2c30381 0x1d64164c2db0592 0xfd429685aa90d7) (w 0x21be0ed825c90db 0x16e2438c0c70499 0xa0413b487389fe 0x21de27f84aa90eb)))))) (q (q (q (q (q (w 0x3a43cc52f0b95 0x17f22ffc5ff0bfa 0xfd22fec00f107a 0x13a4427483d867a) (w 0x5140a48870909f 0x21f633682ea90f7 0x21fe1c8868f0da6 0xaba440c113073d)) (q (w 0xf6420948838476 0x221e1438752910b 0x972444c2870b05 0x176a445c0bb05a2) (w 0x14bc2d5488d8616 0x1b44316488f8496 0x22460c884aa8c5b 0x1002449c2250145))) (q (q (w 0xd2c1be435386a6 0x225e1a583fe912b 0x34c44cc10f0171 0x176a44dc3e7047a) (w 0x10e42c34305860a 0xab41558556913b 0xe443e286a68557 0xc162cf8304855b)) (q (w 0x42a04ac1fd0129 0xa342c347c580ea 0xb3c161489f8ab6 0xb3e0b3825e8587) (w 0x160a424c4351091 0x1602450c55f0502 0xf2c44048a3886a 0xce429e8139026a)))) (q (q (q (w 0x220624184988797 0x46618081190275 0x156c2b884350b0d 0x161e04680a48277) (w 0x22961f48479082d 0x229e2be83eb0839 0x15f417c84810ba9 0xb4c3d482c29153)) (q (w 0xb1416a81c09157 0x22b624485d4858b 0x9d233cc6d30cf1 0x14143f348af8092) (w 0x129c26748b18a06 0x9cc0fd81829167 0x211a45ac5551006 0x88c10c81c1058a))) (q (q (w 0x118c250484790a2 0x22de2c585c690a3 0x14f639d87450a79 0xc94195822305e1) (w 0x22ee23f849e9173 0x207245ec4650941 0x7d4194481d80d6 0x23060bf8270917f)) (q (w 0xaba461c4670b69 0x140426648c58222 0x22a62f588a8918f 0x174a464c04509a1) (w 0x232e179832903f2 0x1062307c60f001d 0x15e426848cd8902 0x86416148cf894e))))) (q (q (q (q (w 0xbd445f827091a3 0xca417a82c2917f 0x15a416748d38656 0x23560468138859f) (w 0xc0a46bc0890149 0x7ec13a43038612 0x7040fdc23704ee 0x9da46cc5430b36)) (q (w 0x21bc12f48db8af6 0x2376172826e90df 0x7f409c48df82d6 0x238e183826f11c3) (w 0x9da472c1f504dd 0x7ec41b48e78606 0x239e2bb88e6906f 0xca2474c84f0ba5))) (q (q (w 0x117c20148eb85e2 0x13cc1a384a891db 0xb5c16381c091df 0x231e1aa88c685af) (w 0xca2478c4a70999 0x9ba472c2f511ca 0x162c2e448f385ee 0x23de1b4837a91eb)) (q (w 0x17642ea8513109d 0x234c46888b8909f 0x23462a584b09173 0x150c2ec48d38b62) (w 0xf4410145d78bae 0xc601882fc8407 0x146204ac0470129 0xce41b642fd89ca)))) (q (q (q (w 0xfbe19d83ee86db 0x203220fc427083d 0x15c443a451989ca 0x20362b888a08bb3) (w 0x13b23ecc27f0fb1 0x136c27744ed89b6 0x5c60a3817089df 0x8d20b9c14702e5)) (q (w 0xcbc1a142358292 0xd6e198835a8687 0x14221aec33106b9 0xcbc1a0450989ba) (w 0x141e26e85068683 0x54a252c4df0949 0x5140aa4153828a 0x207e2b3881e82ab))) (q (q (w 0x234a43ac56110ed 0x15ec42048778ac2 0x22862a388b49083 0x22c21dfc473077d) (w 0x182c00748b189ba 0x1806300800e8c17 0x6da007c609001d 0x19340db46098c96)) (q (w 0x6de32881b68c97 0x8d2326c65b0469 0x196411a46518cba 0x196e32f82348cb3) (w 0x8d232bc6570469 0x1a341c842358cc2 0x197e34783908cbb 0xe42330c6930721))))))) (q (q (q (q (q (q (w 0x1a5c1c8468d8d2a 0x1a3e35b84a48723 0x1292349c6b50949 0x1acc25246958d72) (w 0x165636a8594894b 0x186a335c6d10cd5 0x1b44311461b8da2 0x18fe368863e8c47)) (q (w 0x1822341c6d10d05 0x1b4432b46098da2 0x1976368865c8caf 0x18d2252c6d10949) (w 0x1b4c34e46358da6 0x1a7636986c08d2f 0x192a300c6d30c01 0x1b4c32c464b8da6))) (q (q (w 0x197e369865e8cb3 0x18da349c6d30d25 0x1b3c32146378d9e 0x19ee367867a8c87) (w 0x1932342c6cf0d09 0x1b3c347464d8d9e 0x18e636686388d1f 0x1a1a33ec6cd0cf9)) (q (w 0x1b3400746878d9a 0x6de36681b6801f 0x18ba330c6cd0cc1 0x1abc33f462f8d5e) (w 0x1a2635786888cff 0x1ab2351c6af0d45 0x1abc30546ad8d5e 0x1a36357868c8c17)))) (q (q (q (w 0x18f2339c6750ce5 0x19d4324463d8cea 0x185633a86148c93 0x18c230cc6750c31) (w 0x19d411a46318cea 0x19d63b98018846b 0x621cbc3970031 0xcdc00c433b8676)) (q (w 0x1abe3878018866f 0x62359c7710031 0xce400c432d865a 0xe561ca80188673) (w 0x621cec39d0031 0x1d8c00c46b58e4a 0x1ae63a780188d6f 0x62360c77b0031))) (q (q (w 0x1d9c00c46cd8efe 0x1b463b580188d9f 0x62369c6f50031 0x1b7c00c46d58e76) (w 0x5e00b839e8033 0xe7a009c013073d 0x52c34a4015802a 0x12960a584a4873f)) (q (w 0x1a3a349c14b0d25 0x2104137468f8296 0x1b7e03088f68d2b 0x54411982311051) (w 0x1aa237ac24f0496 0x1e940098015002e 0x1c961a7837c8e1f 0x5e439dc57b09a1))))) (q (q (q (q (w 0x1d8e279851e8e9f 0x14823b3c3030fd9 0x56c12f476b8a16 0x125a3b8c565046e) (w 0x5e42674773890a 0x15dc253850b0ef7 0xbd617a83288eff 0x92a019c03304b5)) (q (w 0x7643f94807900e 0x20a20ecc5b70b6a 0x17523f9c16d02de 0xb9419148418b2e) (w 0x234e06886b6916b 0x622057c0af0219 0x2e2086c147028a 0x344087823907d6))) (q (q (w 0x23ee05d83f891f3 0x218247ec5751081 0x166c2da48ff84f6 0x5400b86b89203) (w 0x5436649038026 0x29a482c7ad0026 0x2102483c07900ce 0x17446b45e18bc2)) (q (w 0x242622483f691af 0xc8a485c2ff064d 0x1e9a486c2f704f6 0x243e26d84e10b52) (w 0x169a488c0bb0805 0x163c2d5491389c2 0x241c46b86a8922b 0x7a40f585c891af)))) (q (q (q (w 0xccc19783f483d3 0x246611b8260922f 0x972485c5e91215 0x209248dc23704f6) (w 0xc2c42048258bba 0x2476326864e9083 0x136c489491f853e 0x51c0a2818a9227)) (q (w 0x245615a89149243 0x3f2491c03f0989 0x248a492c055018a 0x142c2934923807a) (w 0x138426e85c6924f 0xb9c2c985ca9253 0x17742f9875e9257 0x24be1b284cc925b))) (q (q (w 0xb9c18d49318a16 0x24d601a83369267 0x172a49bc5e9064d 0x1d64481493985ca) (w 0x24ee2c485da9207 0x28a49ec5930b91 0x5c19c493f811e 0x213c11183269283)) (q (w 0x20a24a1c5e905fe 0xbcc2e94829857a 0x251628584ce8ba7 0x194a499c2b51265) (w 0x24624a3c2070416 0xba418e494985be 0x143c0bf84ce9297 0x4c00a86ce929b)))))) (q (q (q (q (q (w 0x106a4a7c793002e 0x5ac0c549518afa 0xf6e1ed83f492a7 0x88c10c82f311d1) (w 0x8ac19342f38bd2 0x25561b2837a91d3 0x16ca4abc0790145 0x5c48249598b36)) (q (w 0x8640e049058f5a 0xd9c4a0495b8446 0x86c051494186be 0x257e1a4837c92bb) (w 0x105a4b0c2bd063d 0xdea4b1c35f091e 0x1741bd496580ce 0xdec016837292cf))) (q (q (w 0x35606a8404805b 0x9724b4c2b10b5d 0x23405140338066 0xc1c460496b8436) (w 0x39c164825c9183 0xd0c33f86c492db 0xfdc0e7802509de 0x22403c86b892df)) (q (w 0x14da4b8c0a5014e 0x83c18f4973845e 0x25d60ba8270841f 0x16a2498c5751261) (w 0x1afc27749778576 0x16e24bdc60912f3 0x36412e497d89e2 0x2606243849e92ff)))) (q (q (q (w 0x1ad21e3c3c706d9 0x41408480cf00c2 0x26161b288a69307 0x261e03580dd0215) (w 0xbca4c4c5f10b61 0x12b2179c5730a16 0x10c464498b89d6 0x263627985289193)) (q (w 0x9ba4c7c0130d69 0x132c0c1417d82fa 0x4a24c8c04903fe 0x265603f899381ae) (w 0xb124cbc8030839 0xcea465c2d51196 0x544c7499980c2 0x80c2ed498f802e))) (q (q (w 0x14e42a284ae9337 0x17862bb85e0933b 0x12aa4cdc54f1335 0x12aa4cfc4f502c6) (w 0x34435a49a1894e 0x26961a584009347 0xfda4d3c16b04dd 0xefc1e249a9818e)) (q (w 0xf161f183fe877f 0x225a167c0e3059d 0x10bc4d24897885e 0x219616d8864934b) (w 0x127a4d1c0e31345 0xcfc1fd49ab884e 0xcfe32f8601089a 0x110621e844107ed))))) (q (q (q (q (w 0xcbc19980c707f1 0x17ec24189aa935b 0x26c62c58536935f 0xd4a24bc427092d) (w 0x17c424e435381ca 0x26d60b382609367 0x145c4dbc3610999 0x24c09c45178ae6)) (q (w 0x26ee0ae82589373 0x142c2e849bd8526 0x10cc08149bf8ae6 0x19403c80a69383) (w 0x19610282110dba 0x270e19983310825 0x271627885610b61 0x12142eb49c78b2e))) (q (q (w 0x4c19649c98a22 0x179c40449cb802e 0x273622489169013 0x27364e684610ec1) (w 0xf8c40bc567102d 0x27460ef8168939f 0x16da4e9c4c10ed1 0x15e43e949d585b2)) (q (w 0x57414782588fa7 0x275e24389b8851f 0x1ed24ecc5690065 0x18dc0a947b58ac6) (w 0x202e2cb880a93b7 0xc724eec06f0201 0x120c3b249df8422 0x10a42fb858093c3)))) (q (q (q (w 0xd2c25449e38ade 0x279e114852693cb 0x40a4f4c0bb0495 0x27ae197833311f6) (w 0x205a4f6c0610205 0x109c3ed49ef8176 0x36c3b049f18906 0x27d623089a493e7)) (q (w 0x27ce05d83f913e5 0xa3e05d82d1051d 0x12824fbc1f90a3d 0xf9c20149f98be2) (w 0x272e00a89ca93f7 0x272a4acc4f112b1 0x1ac39249cb8ede 0x27fe23e844693fb))) (q (q (w 0x230a500c4870931 0x103c4f048c38ac2 0x2786199833108de 0x280e19a83331361) (w 0x111a502c4650931 0xaec1244a0788ae 0x282e03e80a69413 0x12a2506c2df0fc9)) (q (w 0x21cc0e04a0f894e 0xd2c1e248738596 0xfa4245841a878b 0x284e1f4841a9423) (w 0x10162b380db0809 0x154425789d10951 0x8f444c89d18a7e 0x3fc0358061065a)))))))) (q (q (q (q (q (q (q (w 0x1d8207fc27f0512 0x101607f89eb080a 0x10144e880df0205 0xa2407f89eb0ec2) (w 0x27cc08240df84fe 0x37e06f8333065e 0x9e207fc0610211 0x189c07644058616)) (q (w 0x34005838708ee 0xe1e209840f071a 0x1f9206fc43701bd 0x15f413c46278be2) (w 0x14dc3b2822f13e7 0xb942e285c1081e 0x170619a83330662 0x165c27885dd0b61))) (q (q (w 0x15dc4464a158ac2 0x28660bc8274942f 0x15f40218045132d 0x286e1a580de808b) (w 0x227e21c8571113d 0x97a50ec4490b71 0x40250fc2370ad2 0x2ec06f810506e2)) (q (w 0x1d84197833307f2 0x3b44e14a219436 0x2c4fc842b0eca 0xfd422480ef001a) (w 0x286c3b08333065e 0x1de4228869b0c46 0xcbc1fa838d0702 0xe3650d87610666)))) (q (q (q (w 0x188e21584810931 0x1df431183870ec9 0xfd422480ef0662 0x286c3b08333065e) (w 0x188e3218172870f 0x9e42e0857b13a5 0x280c11783350662 0xcb24e9c2e5071a)) (q (w 0x5ac023818900ca 0x4d409c810f13a6 0xa143a682e513c2 0x280c12282890e46) (w 0x1ce419783f9071a 0x286c3b08a2104fe 0x82c4bd40658666 0x16a40328319040e))) (q (q (w 0x1c34501858b0462 0xa2439183810eda 0x9fc39c838d0576 0xe1c51082850e9a) (w 0xe060ee816880cb 0x4561f681150171 0xdbc266850d1396 0x60419680cd0206)) (q (w 0x129c2bd834704ce 0x1941a784d50ed2 0xa343ba82890e46 0x27aa1c3c0df1442) (w 0x286c3b084d106de 0x13543b484a70af6 0x1dd4144872300ca 0xe1c06f8a21051a))))) (q (q (q (q (w 0x10bc3b04065886e 0x19437989ad01bf 0x16fc50b877c870f 0xe36280846f0b12) (w 0x247c18d829d1239 0x16fe006876d0e1a 0x82c18e85c105d9 0x1964322866d02e2)) (q (w 0x2c2df81ab0ca2 0x2e0f7816b001a 0x3c4006c3f901bd 0x13141c685370016) (w 0xcbc19983310982 0x2e03286f3066a 0x57450f80bb0019 0x2c26a872304fa))) (q (q (w 0xccc1988413081e 0xe1c39c8765065e 0x362bb84048017 0x844094807b0db9) (w 0x3c418e89cd05b6 0x10bc3b087fd0176 0xc1c18087230382 0x9d413c827d05ca)) (q (w 0x194379832f0ede 0xe1c39c82370eca 0x37e00587690af6 0x444196807f0381) (w 0xb240928129021e 0x1d843fe80bb139a 0x10bc3b2832f0ede 0x1ce406f817f0302)))) (q (q (q (w 0x104c0058769070e 0x2e3b283330662 0x37e13e815d143d 0xfe2005c4270015) (w 0x1782196c32f0666 0x8dc445433385ee 0x1ce42b4832d04f6 0x1bcc2178761135a)) (q (w 0x2e005874d00ca 0x1ada196c4a71261 0x1e1c00a8013002e 0x33406b86b6870f) (w 0x101610987e0871b 0x20e22dfc5730999 0xd40b445c18af6 0x12ac30381db006b))) (q (q (w 0x13c43f285b10a96 0x7bc0b845e18bda 0x1d3a0f7c4c1098a 0x3243074607894e) (w 0x5c36946598182 0x1b7637f8013002a 0x1c36183830110e5 0x78c3a6c2a30381)) (q (w 0xf122d8c5b50b62 0xafc2d543c58ace 0x1d4219810a8fc3 0x8cc01386029073) (w 0x180e1f9824b049e 0x25ea439c42b0831 0x16ac2d483ab039a 0x9240e685ae9117)))))) (q (q (q (q (q (w 0x153c45f491d857e 0x17ac19282c51196 0x22fe2bb828505f2 0x232e0a281491411) (w 0x14da4bdc28d0209 0x2ec4bd49cb87b2 0x232c384497b8872 0x135406f87069197)) (q (w 0xc0443281c0939b 0x157c38b85d903f6 0x12b22afc2810ae2 0x1c5c16449d3867a) (w 0x239e43788e693c3 0x27624f5c53f0171 0x69c18081c103aa 0x344357815b0052))) (q (q (w 0x9d40fd827702ee 0x69e13e82370e2e 0x69c29c89e104b5 0x67a0d3c27d046e) (w 0x69c0ba826f03ee 0x69e06f815d04fa 0x23020fdc17f1165 0xc1c13748b38af6)) (q (w 0xcf41aa83769183 0x62c1fc84c5009a 0x1354073871107b2 0x1c1c0a58145028e) (w 0x157c38c80bb034e 0x15ec28781fa93b3 0x27644f0c71503f7 0x233e1b288ce93b3)))) (q (q (q (w 0x14241ad86850d95 0x16f426284c3077a 0x6bc0a58009028e 0x1c1c2af871909aa) (w 0x109c1bd4009834e 0x131402681af86aa 0x52c0a281470316 0x1c1c2af871909aa)) (q (w 0x7ec38a8713034e 0x1c521adc9d903f7 0x273c38840098012 0x14dc2c5871c8a13) (w 0x1c6c38883d90bce 0x148c1bb84f10696 0x1341aa85010a4e 0x62c26284c3040a))) (q (q (w 0x5140a48147021a 0x1c1c4e689cf8296 0x1c640fd835b034e 0x5a0fdc9e10abe) (w 0x24d41a383eb108a 0xd6e27884ab0952 0x171c1eb846f0841 0xd6c38d858b0a6e)) (q (w 0x133438e85010a1a 0x233c1b289310302 0x15ec0a587170292 0xd6e26a8715094e) (w 0x225c254844910a5 0xf5c1ec87110696 0x142c38e858b0a6e 0x2116253814b0292))))) (q (q (q (q (w 0x1abc0e085a1002d 0x12a40b3816309e6 0xf64388834b103e 0x1c5c0a485890a6e) (w 0x6042b481fb0296 0x129c2668361099e 0x1c6426a87150af6 0x207e0d387070abe)) (q (w 0x162c237888d0e39 0x155c1eb8537081e 0x21142668355103e 0x129c2bd814b0292) (w 0xd6c38984d50e2a 0x1c640d387070ad2 0xfd240fc2370abe 0x1c442cd83d9143a))) (q (q (w 0x58c19e834b0382 0xb2c27884ab0952 0xd6c389881f0e36 0x15a40fd82370e2e) (w 0x1c1c26a8715094e 0xd6e2af8719034e 0x1c442afc42f1129 0x26c438d481f87b2)) (q (w 0x142c38e881f0be2 0x273c38a85230a52 0x434102814b0292 0x5140a3818b009a) (w 0x214e0d3870706b6 0x22362c584f10e35 0x162c23783050e39 0xd5440f8537081e)))) (q (q (q (w 0x70438d8845099a 0x15a427a84f1094e 0x214c4e787150af6 0x7ec0a587170292) (w 0x5140a3818b009a 0x7ee0d3870706b6 0x223438e832d0011 0x2502004c1fb0e26)) (q (w 0x1c941bd849908f2 0x1c6c2d38449084e 0x13ac00484f109e6 0x51c0c5804d0e2e) (w 0x69c383835b028a 0x2552004c1fb0e26 0x130c38a4305884e 0x51c2918501060a))) (q (q (w 0x241ad82050296 0x62c02681fb0e26 0x1c1c0a28147021a 0x1aba004c35b034e) (w 0x51e0098015002e 0x205a0d3c16310e9 0x24ba0fdc3e30846 0x4343834305894e)) (q (w 0x52c0a489ca865b 0x207e27785a886b7 0x106a422c4d50985 0x109c20c4853884e) (w 0x36c2198816911b 0x24be02f8100912b 0x205a465c0091195 0x51a498c3d7085e))))))) (q (q (q (q (q (q (w 0x51e38b846908b2 0x2ec0a589310a6d 0x1c240a28149049a 0x242a498c7110012) (w 0x52411382490562 0x1c740048709028a 0x26c6465870b0b16 0x10c42b685e50b01)) (q (w 0x17a42e944318aba 0xd2c25384a909ea 0x1c542b9850b0ace 0x1c2c218871909aa) (w 0x1c5c4d887071196 0x10c62c5871d0b12 0x1c1c0868205126d 0x92415882f90506))) (q (q (w 0x2438481450292 0x1c2c218858b0e3a 0x43638889311196 0xc8c10288390659) (w 0x162c38e86eb05f2 0x93405d88cb0e16 0x5240a282490562 0x24c421880090e12)) (q (w 0x17a42ea432d8e22 0xbe42bb841108de 0x1c1c20283228b03 0x3cc3f689210476) (w 0xac419682f90b02 0x1c5c0a4824d0492 0x16240048709028a 0x10c42c5871d0a5a)))) (q (q (q (w 0x1c4449888cb0e16 0x8ec138410d821a 0x1c742f48324865b 0xa141ad858b05ee) (w 0x232c124870b0562 0x2438481450292 0x21ec384435b821a 0xd6c37584318012)) (q (w 0x112441e410d821a 0x14b621b84a086b7 0x1f122c0c5f11389 0x119c2c045d3886e) (w 0x14dc2c4810d0e36 0x17961ec814b0292 0xfd4224856112f9 0x5140a4824c8e17))) (q (q (w 0x199a38bc0090e12 0x199e16083430cfa 0xa2e2b8828b0b05 0x1baa21cc4390b09) (w 0x52443d824d12f6 0x160e0048709028a 0x11ae158846b0b69 0x11aa2c2c2950649)) (q (w 0x8542c3446b8ac6 0x1c7603a8102842b 0x158c1eb842f11d9 0x43438d85e50e22) (w 0x16242f8846a8ac7 0x1c440a585630a6e 0x2ec086871b0bca 0x1c5c0a481450492))))) (q (q (q (q (w 0x4e2086c0090e12 0x22e045814b860e 0x2312235c42f0941 0x258c0a345638476) (w 0x52412680bb0806 0x15741f1856f028a 0x1c240868713084a 0x160c38841478012)) (q (w 0x1ac1bc4147828e 0x23241bd4379869e 0xd941bc89850d5e 0x4343898579094e) (w 0x109643d871086f3 0x14a22aec2170a51 0x1094375456f89ee 0x434389842d0846))) (q (q (w 0x1c74212c0090e12 0x10942be87d48b07 0x1c4c218871107c6 0x2ec2c186eb021a) (w 0xde438a45838e2e 0x10940a3871909aa 0x40a0a3c5830e0e 0x2ec490804d084a)) (q (w 0x5242c18707049a 0xde60a280090e12 0xde437584310a11 0x5140a4824d0176) (w 0x1c24212810d0e26 0xf8c4f740098012 0x1bac21887110e2e 0x1c4c2128009028e)))) (q (q (q (w 0x1943794009821a 0x43619a839e80cb 0x12920a2c3350d1d 0xcd43494147866a) (w 0xde64d680648293 0x26121cfc4230789 0x9f43b843c5885a 0x10c621b86de884b)) (q (w 0x2192252c5e70ee5 0x159c44b45098ad2 0x17962b089588b07 0x1fa2347c43713f9) (w 0x177440546938afa 0x1b7e144892e8d5f 0x22e2375c57d132d 0x15ac4b646f384f6))) (q (q (w 0x17862ad85e08e0f 0x1b9a384c13d13bd 0x1b5a388c73100e6 0x2832389c9a300ba) (w 0x1440c5471588ce 0x242fe471782de 0x1c662f3849c8bfb 0x1c6e2cc845b0fe1)) (q (w 0x16da3b8c5ed1019 0x15dc4204773875e 0x13e416e85b68f8b 0x1c0c3ec87b285bb) (w 0xa4c4bf47d58e92 0x10bc23084a08fd3 0x5dc0d147ed8bf6 0xd5c41347f180be)))))) (q (q (q (q (q (w 0x243dd840f01d2 0x197c35384769017 0xe4422583f4904f 0x2430785fd1073) (w 0x113442e83f49083 0x16ac012882890bb 0x20a600483f707ea 0x242ff861f0195)) (q (w 0xa4e14985d290cb 0x6243dc1c502a9 0x1b9400a8013002e 0x225e23385b88033) (w 0x9ba45cc4650939 0x1272464c2f70506 0xbfc45648cb890a 0x248615e85aa91db))) (q (q (w 0x1d32107c13d041d 0x48c092820103c2 0x22920f0c1350266 0x171a100c57906ca) (w 0xd723a6c59108e2 0x11cc3f348a58d16 0x16ea498c00908e2 0x177c3e245bb8462)) (q (w 0x133410188148f8b 0x17b43e348158ae6 0x22c600488b08f8f 0x1fca37ac0090de9) (w 0x242ff47f38012 0x3e004800e8bff 0x183a300c0090c01 0x24302460f8012)))) (q (q (q (w 0x182e004860a8c0b 0x1952329c0090ca5 0x2432746558012 0x182600486088c9f) (w 0x6da325c0090c95 0x243f341b78012 0x247e004891e8fcf 0xcfa49bc009128d)) (q (w 0x24301433f8012 0x222e004888a8c07 0x1ad2004c0090cb1 0xaec40d4659802a) (w 0x25662f6828a928f 0x1aa24b1c67b0685 0x1c0a4b6c0cd01ae 0x182c329497b8512))) (q (q (w 0x25fe253877a92fb 0x7024c2c2fd0a45 0x153c2cd827502ea 0x74c29149978a86) (w 0x17fc30949ad83be 0x25662ac89588c27 0x92227bc4f70a3d 0x14cc15d82e71116)) (q (w 0xfac4a849b18a56 0x273627885289397 0x203a1d6c3ad0ee5 0x78c09447738a9e) (w 0x1a6c22741e583ca 0x18043ee480f8cba 0x218613e88608fbb 0x15e40bd836b09a1))))) (q (q (q (q (w 0x273e055886482f7 0x28624ecc1eb0a0d 0x41437f49df8af6 0x147a4f0c0bb018e) (w 0x25fa4f7c4e309ca 0x159c4f2497f8af6 0x13324f2c4e709c6 0x139c27284cf0092)) (q (w 0x155c05a867493f3 0x139c274803304ba 0x1a44342835c9407 0x285e0a28690941b) (w 0x127a4f7c5fb13dd 0x5344e94a19885e 0x286e2bd84cc93a7 0x9e2452c60f1149))) (q (q (w 0x1ed43d44a1d8af6 0x1394273877a8f6b 0xd4254477b8af6 0x138c0dd80358956) (w 0x35c0804a2189ce 0xce406781049447 0xa140824a25930e 0x13942fb851e944f)) (q (w 0x14d44f44a2989c6 0x120c3c9840f1032 0x16ac224849908de 0x8b43a282970576) (w 0x1d642c581bd0376 0x1e1a4f4c35513de 0xf5c1ec85570ad6 0x120c3c9840f1457)))) (q (q (q (w 0x16ac224849908de 0x28b62c584e709d2 0x28ae27384e91455 0x11841be883d0f0d) (w 0x4e424c809f0892 0xd54515840f08de 0x6f40dd89ef045a 0x20f61b28792813f)) (q (w 0x99c13489e9013e 0x179c3d685f10f52 0x133c51484e30a3e 0x1e1a04fc4e509ce) (w 0x280c078856b07ee 0x112417282b1063a 0x1bfc24c8277145a 0x103c2098a2508de))) (q (q (w 0xd5410282371456 0x2442133c9ef0eb2 0x9cc12587870a82 0x103c29a83d707b2) (w 0xb94224849908de 0x1d1415d83190b56 0x27c1b2879304ce 0x1ea42c5820513f2)) (q (w 0x179c3d687590be2 0x27bc27284e30a3e 0x286a04fc57b06aa 0x61a133c4e509ce) (w 0x31402a83f9004e 0x11cc23883910c1e 0x217420780e901d6 0x1bfc3c383d9110a))))))))) (q (q (q (q (q (q (q (q (w 0x1dbc26c8437085e 0x5ac41e83550b16 0x99c04f857b099e 0x17c42f387a90f5a) (w 0x139c27184e50a3e 0x20d204fc72f040a 0x27a133c4e709c6 0x10dc084409f8ef6)) (q (w 0x1d1241ac0750ef7 0x8a4372483d84ce 0x1ea415d87448dcb 0x4f437f88970fd2) (w 0x152429c84e309d2 0x1d64102831d0562 0x814372831913de 0x9ba3f4c9ef0eb2))) (q (q (w 0x4f437249118512 0x27bc3ac89110dfe 0x1d64102831f05ca 0x225c3d446e593de) (w 0xac427184e90576 0x1d643f486e5107a 0x1ed2372c53913de 0x138c27482b10576)) (q (w 0x12a41ad85b88f6b 0x1ea43c3856107b2 0x13a415882bb0f6a 0x9c21adc4e709c6) (w 0x5340cc8249045e 0x20f621b81028fd3 0x1bfc094803100de 0x21b406380bb0892)))) (q (q (q (w 0x1e1c3d482e30ffa 0x12b42b38561067a 0xc6417287e90956 0x138c0df81bb06b6) (w 0x8fc372820509ce 0xc2037c9ef0eb2 0x112405d81290452 0x1ea4171886d100e)) (q (w 0x159c2b0833d0f0e 0xb943f484ab095a 0x138c0df81bb0632 0x27bc3ac820509ce) (w 0x10b40834031847e 0xfec05d80c70dfe 0x6640cd833d0892 0x158425584a90b72))) (q (q (w 0xaec3da87a90f0e 0x1bc3c980310562 0x1b9427384e309d2 0x99a018c9ef0eb2) (w 0xc43a2806f8ad2 0x66e2b487448063 0x1d1415d81510491 0x9bc13f89230fba)) (q (w 0xb9429a853107c2 0x1dbc3dc8415081e 0x1d6404f879d09aa 0x4120dfc6ff13de) (w 0x1d14133c0d904fe 0x1264224881b0576 0x1d6439781bf08de 0xcda0dfc9ef0dfe))))) (q (q (q (q (w 0xdcc4b288a712ce 0xf8624189ca86b7 0x19d4213836f0e49 0xf8433a883b06ce) (w 0x8b4213835b06ce 0x27bc01881bd0376 0xdb41a7837686b7 0x27c1cd801100ce)) (q (w 0x4cc04e812286df 0x1e1c3fe80bb021e 0x27624a8493085e 0x1ff425580c70335) (w 0xcf427384e30f0e 0x1bfc0a689e50337 0xdec0268071031e 0x1354102833d013a))) (q (q (w 0x17f21f0c09f0f3a 0x5bc01383d910ba 0x2740c6818f0f0e 0xddc1b9804d085e) (w 0xdb433a80a907c2 0x1e4c3b782050736 0x27c3ce84d50b16 0xaf43f3409d86de)) (q (w 0x11cc2388505056a 0x21743dc85c90632 0x4e43c382e507b2 0x1dbc26c8493085e) (w 0x162c04f879d040a 0x21021b7c9ef0eb2 0x103c07480c508e6 0x217444287fd037e)))) (q (q (q (w 0x1dbc26c878707b2 0xdf44f2833d0b16 0x224025835506de 0x1e4c04e803700ba) (w 0x147c2f887a906b6 0x6ec11684e309ca 0x1e94018872f037a 0x2882025c9ef1452)) (q (w 0x9e204ec541046e 0x27413c41bb85ca 0x6fe3098058813b 0x272116c1cb063d) (w 0x12c3d685770616 0x112c2d340318062 0x152412d404b8b1a 0x3043ee409d8a72))) (q (q (w 0x10c0ca818286b7 0x139c2718890832b 0xd2c1ba436f8062 0xc40ca855e86eb) (w 0x1d121cdc1bd013e 0x64c03783f913c2 0x12426281830a62 0xdf41bd833d06aa)) (q (w 0x6f4018819502d6 0xe6c3c3809f0f3a 0xaec1e18318832b 0x14e42a085610f52) (w 0x64c0dec36f0e8a 0x65426a872f00de 0x27c3ce8031040a 0x1bfa0cac9ef0eb2)))))) (q (q (q (q (q (w 0x109c21b87930336 0x1354397819110be 0xc404f879d09c6 0x6f204fc1950736) (w 0x27bc3ac820500de 0x12b2037c0310326 0x138c21387930336 0x6240a681950736)) (q (w 0x814018816b0e5e 0x1bfa018c09f00de 0xc60ca8031086e 0x1e92037c14d0491) (w 0x16a2018c0311452 0x1394291409f8b16 0x93a018c03109c6 0x30c1a04195829a))) (q (q (w 0x1afa0cdc871049a 0x12fc0c541bd8c12 0xdbe06388068683 0x22021cdc2e71279) (w 0x15e418243e1884e 0x1056325887c860b 0x12562c6843d0b4d 0x131607480eb0c1d)) (q (w 0x13662c782b70b51 0x1ff2271c27d04ed 0x1a8422844e5867a 0x13a623984e78cc2) (w 0x139a298c42f0931 0xbdc194455f874a 0x169e05d80de8653 0x184e17482e70ca5)))) (q (q (q (w 0x41233ac3d910b9 0xef41c846e5886e 0x17d423389d48dff 0x182433182c08e5f) (w 0x1d660348a228e8b 0x193a3b7c2d9064d 0x8f444c478793b6 0x1e761de88408f27)) (q (w 0x1e9602880eb01f1 0xec3d4c0410319 0xfc4e747ad86ba 0xf643dd840f0f6b) (w 0xc0415747e980ca 0x70400b810f0b42 0x23404786b50592 0x20ee01882370112))) (q (q (w 0x104a42fc4890f89 0x21f63dd886d8776 0x7b414d81cb0ca5 0xc7c0c6818f0c16) (w 0x3c407980eb063a 0x3d411681549123 0x104a116c18d0312 0x229e262860f06b2)) (q (w 0xe441a1843d07b5 0xe444249658d02 0x5be0b78359031a 0x4e402381fd0305) (w 0x2756006830b12cf 0x196c14f829d0631 0x6d4328853693b7 0x3c443e49e189c2))))) (q (q (q (q (w 0x112c14f86910636 0x163c48a82b50a6e 0xf6430586050ca6 0x20e243ec0bf018a) (w 0x275241cc6810686 0xef445b49d58912 0x263a4f2c473081e 0x1c6c24e87fb090e)) (q (w 0x263e01885f105be 0x114202dc13d00b5 0x122438c49e98712 0x104c02887a893df) (w 0x24f23d4c4c50c1e 0x184c23989f993b2 0x278626f89e09407 0x1b2e36589f90c9d))) (q (q (w 0x1636225858d0b55 0x1e400984650251 0x23c08781130d6a 0x122436b8139026a) (w 0x6040f88735012e 0x9e432980770c26 0xb94158829b057a 0x15ec396831d063e)) (q (w 0x121c48140978062 0x1d7a0f8c49d0ff6 0x28862fa89f98b96 0x8dc0a689530019) (w 0x1d7a48cc9190ebe 0xa7c32d495390be 0x28962f5849c9447 0x79c0b94a298912)))) (q (q (q (w 0x240a515c18b031e 0x23d2516c45708ca 0x1040c54a2f85ca 0x3ac02884130083) (w 0x25262b289489463 0x139a519c69b08a1 0x28d62d187570e9a 0x25c635c805d12e1)) (q (w 0x12fc0068a350ebd 0x7c013818b02d6 0x3ac07483570bfa 0xfe41d2840f0662) (w 0x28d63dd83d907ee 0x28de0aa81ab0cb5 0x3ac51cc0e90bf9 0xe942078a3b8662))) (q (q (w 0x62c0b584d0947b 0x129c51e801f004e 0x103c1aa87550af6 0x8dc51a4a3f87b2) (w 0xf641fb83f9147e 0x16242e34a358f76 0x17c44e64a418b72 0x28d445b875c939b)) (q (w 0x5ac25f800d0ebe 0x17f400f80270316 0x3ac0748237147e 0xe9420783310f76) (w 0x28d61ec83f707f2 0x193a51fc5f10e29 0x63c0f386430416 0x7c013818b1456))))))) (q (q (q (q (q (q (w 0x3ac494892b147a 0x29162c7881e9487 0x19743f38a478d7e 0x8dc0064a498896) (w 0x2924526c7b31497 0x82c18985cd121e 0xc540b5816d097e 0x9c492818b031e)) (q (w 0xcc41ab85fd003e 0x163c2d44a4f874a 0x192c1c4845114a3 0x1a244f084ef06ba) (w 0x191410586970d3a 0xc540f386410c8e 0x24940c58a2b031e 0x293c51e801f004e))) (q (q (w 0xfe41d28a35147e 0xf64207823f07ee 0x1a5e3dd80eb01d2 0x28d622484f11481) (w 0x119c092810f12e1 0xe8c1d480990db6 0x21c51a83f50bfa 0x5b425f8357040a)) (q (w 0x24640c58a2b031e 0x252416f814d02ce 0xcc430086410c3a 0x2662b483d9081e) (w 0xe9c42189d50ebd 0xd5c420844d07ea 0xf642078331096a 0x6340d481728747)))) (q (q (q (w 0xea6515887b02aa 0x26411b83a30eb9 0x18ec1d4800f13c2 0xcc430086410c16) (w 0x26611f83d9081e 0x182c49589371121 0xc5a1d1c0e901d6 0x6ac0d481cb05da)) (q (w 0x16aa18bc87b02aa 0x21f415a858f089a 0x82c49b8a3f149a 0x63c0b5816d097a) (w 0x2641d183170316 0x19b431d89e10752 0x1804305800f0c82 0x2ec06280f101e6))) (q (q (w 0x3ac074823f0d2e 0xf6420783310f76 0xc5e13d88f28133 0x9c30ec18b02d6) (w 0xfdc1fc8a3d003e 0x96234bc3d90f76 0x243236dc14d04f6 0xb4436d818f040a)) (q (w 0x1a5c05d80f30db7 0x17f204cc7bb0132 0x14da34bc0e9065e 0xa7449e84bb8976) (w 0x2924498829b10fb 0xe443188143041a 0x27543af84730b16 0xf643ab875d046e))))) (q (q (q (q (w 0x246651f84b503ce 0x25c632e8a491465 0x18b430480af0541 0x14ac2d484ef0d7e) (w 0x11cc2608a4d0a66 0xc4c48789710782 0x28fc48c83150416 0xcbc0f3816b081a)) (q (w 0x7c013818f0316 0x1e941d28697124a 0xf641fb83f90882 0x292c3af40af8132) (w 0x294451f8a4c8543 0xc5410584ef0c96 0x278432f84730542 0x28ac32086450d3a))) (q (q (w 0x2494074832f015e 0x63c0c581e702d6 0xe9434b801f004e 0x26422087a507ee) (w 0x2be1ec83f9047e 0xa6c14e84bb11e9 0x8342c587e712e2 0x1aac515814308ee)) (q (w 0xe4433086490c62 0x63c0c581e707b2 0x9c30e80ae8287 0xe943d28697003e) (w 0x2be1ec83f707f2 0x3e41aa804d06ed 0xfe419e80af0826 0xad452240af87b2)))) (q (q (q (w 0x224449b820b0977 0x11cc263816b0542 0x183c4b284510782 0x27842ff869b0d8a) (w 0x18ec1d483d9001e 0x2fc30086410c16 0x10f411f80eb018a 0x212150c40d01e6)) (q (w 0x44435c81c10116 0x49401781dd021e 0x1d7416f81291292 0x21f418d408b8062) (w 0x24dc0c582e70b26 0x22c0eec89110f6 0xdfc1d0844d08ee 0x11bc224843d0542))) (q (q (w 0x1a9c07880bb0132 0xea41ec800f13c2 0x1804320860b0c76 0x2bc06280f3017e) (w 0x1a5a150c23f01d6 0x119c3ae461d81d6 0x210c0ee808b8116 0x3c405d846f08ee)) (q (w 0xea400789e10d4e 0x1804320860b0c76 0xe9c11f80eb01e6 0x18741bf83830742) (w 0x2641ec82a107ea 0x1b6c05780bf018a 0x77605780f30176 0x11bc150c00b0931)))))) (q (q (q (q (q (w 0x2640ee89170892 0x183c43d8a3083bb 0x22a30ec63d0f52 0x1d5c1c883a1089a) (w 0x3c0aa8a308c5b 0x6b60d689e10c72 0x1b6e2c984bf0b91 0x21ec49b83130316)) (q (w 0x170c18c47a98c76 0x12f40aa85370396 0x1ea40c6818f13b6 0xeec30588a50c76) (w 0xc4c31b86ca8397 0x1eb40e2820710f6 0x3ec0e583591462 0x187434584130776))) (q (q (w 0xa7429b41c5835a 0x164c49e831b0972 0x72e10589370c26 0x276c2e184bd0a6d) (w 0x18ec0e5831d045a 0x14407a860b114a 0x11dc3168051838a 0x6b435880bb08de)) (q (w 0x31405f89c30c3a 0x77420983bb047e 0x2bc04c843d07b2 0xe9c421808a81eb) (w 0x11bc23883910742 0xe0c4b2408b8eae 0x22c0e5c477038b 0x26420983bb0176)))) (q (q (q (w 0x7744e1861d0d62 0x8fc05780c5017e 0x1d5c1ec80f507ea 0x104c1dd80508117) (w 0x31405f89c3035a 0xeec0d681cb07b2 0x270c30e86b10826 0x22c1ec80c5017e)) (q (w 0x8fc05781dd0132 0xb442b4891a80a3 0x63204cc0bb0117 0x14207ac18b10f6) (w 0x17f2028c0af0132 0x3ac07480af874a 0x2244198014835b 0xc436b89a30e26))) (q (q (w 0x43c03e86588397 0x121c0e581250252 0x72e01886d708fa 0x224099811d0141) (w 0x77636b89a30e26 0x1f40e0883b0295 0x49409481630222 0x72c0ee814b84c2)) (q (w 0x7c07e813d0dae 0x1ccc16f81ad0036 0x8dc22485690e46 0x12e428341ad8062) (w 0xe4436482350a6e 0x1ee41de81f3067e 0x6b42c5844b116e 0x1cb4391823f1256))))) (q (q (q (q (w 0x103c1fb83f9074a 0x1eec07580e907b2 0x26d435a41ad80a2 0x5fc08789a30592) (w 0x12244ea81350302 0x6b439a830b001a 0xc402882370ad2 0x72e00f85fc835b)) (q (w 0xfe41d287230bf9 0x3ac07483d907ee 0x15a40a5422d80a2 0x23520a5c031046e) (w 0x7740a582c9060e 0x7c07e813d0dae 0x11241fc822d0036 0x6b423783d907ee))) (q (q (w 0x20fa0eec03100a2 0x104c07c83bb003e 0x6b422081dd045b 0xfe41d2872d0e46) (w 0x6b602883d907ee 0x11c0e081110261 0x9bc28489a303ea 0x9ec48d82f7121a)) (q (w 0x77601882d10ad2 0xe943dd84410459 0x7d61ec83f707f2 0x1440d681dd0e41) (w 0x1ccc233898e835b 0x12d44ea87351086 0xd0c1bf83a7114a 0x1a041f982370e46)))) (q (q (q (w 0x1cca19fc3d9081e 0x170e2248507931e 0xf642e1879d116d 0x1ad22e1c72d0e46) (w 0x2054316c205120e 0x1ccc2538097021e 0x217c4ea8181026a 0x1cd4185800d0912)) (q (w 0x185c11b860b0b86 0x103c1aa87230bfe 0x113428345c387b2 0xfd422485c30a0f) (w 0xcfe05d83d9067e 0x59c0b1814b0109 0x21616f82610252 0x11dc421873308ce))) (q (q (w 0xdfc1c183a1074e 0x52e23782370ad2 0x1ac405d83f30bfa 0x18b404a45c38e46) (w 0x4e40c08097021e 0xc2c00689d5026a 0x11441da84730e6a 0x1a94396872312ca)) (q (w 0x1cca04bc43d08de 0x25c1d0844d010a 0x11bc2e183f50892 0x2ec2b483d9067e) (w 0x17fc30b82370c16 0x77426287210e46 0x1c8c07580f101e6 0x1440d680bf018a)))))))) (q (q (q (q (q (q (q (w 0xa640bf862a810b 0x8d426884a9095e 0x1cac29b857b094e 0x19dc1ac8443028e) (w 0xd0c2fe8965107e 0xd54396872307b2 0x8fc018833d0776 0x46435a40978ad2)) (q (w 0x77c0b381c11076 0x12a425786d702fe 0x15ec253813d09a2 0xdc01d872b01f6) (w 0x1a9c3588601114e 0x11bc2b487230296 0xcf4390841306aa 0x1eec04b80310742))) (q (q (w 0x2ec1f983d90826 0x2140d680bf018a 0x6ac501409780a2 0x162c29b864d13b6) (w 0x229c0a2845108ee 0x1a4434d86ab0d92 0x198432f868d0722 0xeec39687230cba)) (q (w 0x141c21e87210826 0x8fc04b83f50892 0x1eec0d680bf018a 0x14602883d9010a) (w 0x2ec02882d11235 0x1d2a028c569035a 0x15dc3d040858f96 0x1d5a04bc2750af6)))) (q (q (q (w 0x136c27080fb92ee 0xfe451e87ba8233 0x1d2a0a5c3d907ee 0x1d120d6c74910be) (w 0x21c41278231038e 0x17320eec7570e6e 0x6b452181df897e 0x103c1898315049e)) (q (w 0xfe41fb87bb03ba 0x27e20eec1e707b2 0x9bc3e4852f05ca 0x1d2a14cc73710e2) (w 0xc543dc824f13de 0x5ac0ee82990626 0x9c492818b031e 0xfe4224814b003e))) (q (q (w 0x22b20eec3d907ee 0x15242a7830b0bce 0x1cdc1d180850e96 0x77406380c50e86) (w 0x103c19887bb052e 0x15fc077805107b2 0x1d243df872e83bb 0xcfe514874a8533)) (q (w 0x112c1c883bd116e 0xe8e3a183310892 0x1ee414d81f305d5 0x32283c81b116e) (w 0x17ac2bb88ed0a9e 0x5ac25f88b70e96 0x3cc14c80f50752 0x190431d814b018e))))) (q (q (q (q (w 0x3ac07486010c16 0xf6420783310f76 0xbdc2fa876e81e7 0xe3c228414b8e92) (w 0x19a430486a30533 0x8c40e382c10cc6 0xc340a58871049e 0x12fc51545c3840a)) (q (w 0xe8c3a58649116e 0x11241ec840f1452 0xef43f346018316 0x185e19888b71252) (w 0x1e84315c3570fcd 0x9e42bd85770f56 0x8c415f861705ee 0x1804438824f045e))) (q (q (w 0x5ac0f385c30896 0xe94013818b031e 0x31402a83f707f2 0x3ac19881dd01e6) (w 0x1441ec87bb081e 0x1d0c34b822c81e7 0x14da0eec32f0f4a 0x72c27084df0466)) (q (w 0xdda116c0f903ea 0x2544c886d500ce 0x8f42ed8139008e 0x15dc18587c90a9e) (w 0xed4239874b010a 0x1d0c23784c50722 0xcbc3d28a3880cf 0x11043d281dd045a)))) (q (q (q (w 0xfdc1fc83a5065e 0x11cc19f41dd87b2 0x3cc02881dc845b 0xcfe305865a83bb) (w 0x170e4a182d5109d 0x1d24300c4671365 0x1966063862d88de 0x11cc2c586750721)) (q (w 0x2484277466988e2 0xe0c21e8443092a 0x2fc063861d0d8e 0xd3c19b46cb87b2) (w 0x4e4033823d008e 0xeec20980850f92 0xc2c365847706fe 0x1d2c14b86b108de))) (q (q (w 0x187439b86590cd2 0x1ce43a183d9017e 0x1442bf80ef01e6 0x1272033c1dd018e) (w 0x712042c5f508ce 0x7163a187390712 0x1a5c1fa84491451 0x11cc209874b01d6)) (q (w 0x1ce41ec83910776 0xdfc23b46598e86 0x19a435881c50cb2 0x187403380850e92) (w 0x31c05f87390e86 0x11bc02883d903ba 0x11cc4b8406781e6 0x1f2410583150e96)))))) (q (q (q (q (q (w 0x1d0c07782970e6e 0x52c1168142810b 0x143a18085061a 0x3cc49284410002) (w 0x5ac1fb83a50892 0x62c0c781e7040a 0xf6406283f9004e 0x19c02a857f00a2)) (q (w 0x1f443ab8930810b 0x28aa0a1c0ef052e 0x192c1e086410982 0x62c0c781e70fce) (w 0xbdc50e879a8297 0x50c0a584dd0982 0x14cc1188315038e 0x214438824f045e))) (q (q (w 0x62c0c7816b03ce 0x3e41d28027081a 0x24941fb83f90882 0x1400080c500aa) (w 0x1441ec80f300ce 0x10fc37f40058afe 0x19e30985cb0b9a 0x1ccc11782bb0495)) (q (w 0x19a042c85f0f96 0xe9451d40678c16 0x93c188887881e7 0x3f4079802710e2) (w 0xa5c04287350396 0xfe41d287230e42 0x103c38f80c707ee 0x1eec07580e907b2)))) (q (q (q (w 0x142bf80ef00a2 0x76442b82788287 0x17d42da83270a86 0x185a0e2c0310ac2) (w 0x76645b87b903e6 0xafc0ec8a290e69 0xac40e287330896 0x21c4127822f0462)) (q (w 0x50c17b80f3004e 0xe9422487bb081e 0x1c7c06383f707f2 0x3ce002805107b2) (w 0x3e407b803b00b5 0x16e30a84c50826 0x9c12782bb08a1 0xe4432e84c50d36))) (q (q (w 0x7d4042873508e6 0x1cb43918721052e 0xf641fb83f9074a 0x1c7c06380f30882) (w 0x15fc0778051000a 0x1ad40238278810b 0x7bc395810f0af6 0x9c438822f0a66)) (q (w 0x1c8c32484c50036 0x289439a414381d6 0x4e40a1839108e6 0x7d420682f7026a) (w 0x3cc2378441010a 0xe94224872d0e46 0x1c7c06383f707f2 0x14602883d9000a))))) (q (q (q (q (w 0x14b2042c1f310fd 0x1abc38140f38be2 0x99a0a1c6ef0e0a 0x179c29641dd886e) (w 0x99e5148704845b 0x1d341ae84b90a6d 0x114418ac389087e 0x19ec341869f0c2f)) (q (w 0x17f41a180b10cee 0x103c01f83a500ca 0x273230ec7bb07b2 0x7c013818f040a) (w 0x5ca32cc7030c3a 0x7343248189097e 0xaf41de85a90722 0x22dc2c581a90416))) (q (q (w 0x24ac32c844b03b2 0x103c01f83a500ca 0x50c32cc7bb07b2 0x14dc285893a8d07) (w 0x1bec2bb84890616 0x2c433b8357028e 0x1942fe8343107e 0x11ec36e4697807e)) (q (w 0x232c38c84f30d37 0x63c10285e70a52 0x112c34b801f004e 0x1eec32c87050d06) (w 0xfe41d28449081e 0x1f9232cc3d907ee 0x2832169c2d30bea 0x20fc00f80270682)))) (q (q (q (w 0x1a0e22588b7077a 0x112403282d30e06 0xf64207803f074a 0x1bc413386ef0f76) (w 0xfdc22483f90cb2 0x9fc3ff42d387b2 0x77c3aa465981b2 0x9bc13a82e50af6)) (q (w 0x1cdc0b5827f046e 0x18aa0efc3d9081e 0x193c3268173062a 0x24dc344864b0c82) (w 0x79c0ef892b0416 0x7c013818f0316 0xe94032861d0006 0x1eec1ec840f007e))) (q (q (w 0xfc1d280650d06 0x5ce3dd83d9081e 0x201230ec1dd0359 0x1834076462b84fe) (w 0x14dc344810c8c9b 0x1a0e1c4843f06ba 0x239a344c1730c39 0x15a406c827f046e)) (q (w 0x1a5e01887370ebe 0x6a40f681550311 0x169449b831905da 0x51c31e85370b1e) (w 0x19dc340867f0cd6 0x17f41a183570162 0x19ae01f83a5107e 0x112c3f382b512e1))))))) (q (q (q (q (q (q (w 0x1a7425d864a8d3f 0xd5c51586410977 0x62c0f3820b0d3e 0xe9400f8027031e) (w 0xf6434b866b0d3b 0x2062335c44b007e 0x19ac3444697886e 0xfdc1fc806502e6)) (q (w 0xb4c3dd83d9081e 0x12f407a417380a2 0x10fc34085370c7a 0x17f441f83430162) (w 0x22aa335c03f074a 0xa442fd832b11ca 0xa4407987488523 0xa46013818f040a))) (q (q (w 0xd5c3dd84490cd6 0x1d32335c3d9081e 0x2c421f85370972 0x19ac00f81cb107e) (w 0x103c01f83a506ae 0xea2335c7bb07b2 0x19dc340863f0c7a 0xe9422482910686)) (q (w 0xa140844291807e 0x19ac148804d086e 0xa463dd83d9081e 0x18ec1d4c67f0685) (w 0x194148861c8c7f 0x9c1a0835c8523 0xef4348883f0d0a 0xf64207803f116e)))) (q (q (q (w 0x36404543418f76 0x187445f874a8c3b 0x1941a0861d8062 0x144148844b074a) (w 0xef445b861c8683 0x112c1a0801f107e 0x19416981730522 0xfdc1fc83a500a2)) (q (w 0x9720b9c3d9081e 0x364148c2b104fe 0x271c3d385a905a7 0x112449487ab0bce) (w 0x8bc2b484db07ee 0x13841ec84df0a6e 0x1440b986fd0e86 0x19e307806682e7))) (q (q (w 0xd061ab816d0fcd 0x9ca311c6230c9d 0x1e9a335c28505f2 0x1a1637e87430cb2) (w 0x1342344c03111b1 0x24e413946cb8302 0x9ca37fc5430b12 0x62a389c03105e2)) (q (w 0x273c00e802303be 0xf64207803f00ca 0x1440b986f10f76 0x74011818e83bf) (w 0x1d1613f87028e5f 0x1cbc326c64d126d 0x24ac3ee803f0156 0x14403281df1252))))) (q (q (q (q (w 0x103c01f81730156 0x1d7a0efc7bb07b2 0x1dbe22486f1045a 0x50a3cec2370c55) (w 0x14920a1c5a30cb2 0x9e42e7830303ca 0x8dc2bb87190bce 0x1eca0f2c0310e0a)) (q (w 0x1eac34f45258f3a 0x8dc04b862b06ae 0x1494226816b04fe 0x82c0b5814303ca) (w 0x1cbc0c58205040e 0x1943f4801d0046 0xf6420784490176 0x138426f8536812f))) (q (q (w 0x77c04b876e8287 0x5ca0f2c17300a2 0x8fc0f2823f0132 0x103c01f87dc8133) (w 0x79603287bb07b2 0x1ed2104c2090c9d 0x1eec1fa840f004a 0x144292c06507b2)) (q (w 0x26604c823f02e6 0x173e0a782b9049d 0x93c0c7830f10f1 0x18ae00f8027049a) (w 0x1941adc0c906b5 0xe9431580668cb3 0x93a033c3f90b9e 0x63a315c14f038e)))) (q (q (q (w 0x1943ee479d8392 0x139a3dac03f0f53 0x172c2e68591077a 0x17341d486128b9b) (w 0x1f2615886268f7f 0x11240f282330496 0x93a3e8c3d907ee 0x11243e881510f92)) (q (w 0x77c32c83d907ee 0xf64207803f00a2 0x10dc1b947c98f76 0x162449c81c48fa3) (w 0x17d42b085b50a9e 0x1f720e2c46705b2 0x1f223f4c03f0192 0x3240f241c5838a))) (q (q (w 0xa1437247c98182 0x1bbc0ef80bb100b 0x26604c805102e6 0xe9420787bf0eb9) (w 0x24a41ec83f707f2 0x112c15b81d883bf 0x8cc12581df0f7f 0x1940a8814f03ca)) (q (w 0xfdc1fc83a5081e 0xafc0ec41df87b2 0x8c4033875d0896 0x77c126824f0466) (w 0x103c01f80651252 0xfdc1fc83a50f76 0x1343bd406787b2 0x9bc102816b031a)))))) (w 0x1c0c14282f70646 0x92c15887bf03b3 0xfe41d2840f0466 0x77e03383d907ee)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,50779349004302458756079641),(4,15089819494550180372486),(5,14563614787),(6,17114218662),(7,1805979735667294212),(9,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,981897982155816976),(22,14497136773),(24,235),(25,9002857885867424759941),(26,9003074081739215569064),(32,3837242545447534395399),(34,972895729361166471),(37,68726725238869),(40,6198651001501764984857),(45,8295720954245783424635853655408644),(50,548888),(51,343036529904328348756931675846868220444692),(55,90713736257586),(66,2251609936497372893390938487382074),(69,12953493652),(74,113260906021007),(75,2018388960061820269284362229142769564978970645),(76,3407759286757302507309026148515881),(78,1112492474403037348),(79,69827377856572),(87,3431405182369356890116),(106,73752444949314404689027219),(111,12148088980),(121,16980344985),(122,88255421988844984502124548),(125,7084112741335347060789),(127,118759605084295),(134,27112816739),(138,120408469831827),(140,105561505751093),(157,2039992),(161,7181320242),(162,26643054691),(163,26106183779),(164,26374619235),(165,79328117714731251028505786785693058710411083075616774),(169,1315075283132653572),(170,1315079681447600132),(183,31435871731119442756968455),(184,1324083581899038726),(185,3407744426338527382975780057587732),(189,1040455773166313607),(190,104465954103431),(202,90713736257556),(205,97925795604661681705484313),(211,139103388999853),(214,98964503232564),(215,14429519943),(219,1806001728584532012),(221,135251876954175),(222,1643872141999194156),(223,19948161548430509430849540),(226,5131865615964931858287378821718057),(229,2804215883863232159750),(236,76169447925678996539645976),(238,1482905),(239,2810066775739125059706847966299643154096357395),(240,1053964373360590996),(242,3468379745755831877636),(244,69827176046639),(247,88859885128367218314510342),(248,77380587498749341889691712),(250,32039744336098752479805460),(253,14430150804),(256,127008291619031),(257,131401304367238),(260,119687567112827634096349201),(263,292766964148019217),(266,96218610016392),(278,17114562713),(282,1842004136921817106),(300,846777897163456660),(305,101167217877125),(307,990898031095169048),(311,12752191654),(315,135252682408117),(325,140754200461481),(327,106115020169237),(328,9002826357369618989117),(329,99517144965268),(332,1567320847227265100),(336,122060555624515),(341,9076897086833086128283),(342,12950091770787864870978),(353,1053948428361834670),(354,128655814009006),(356,128655545508014),(357,1139539361270243502),(358,139103925936302),(359,101167217918085),(361,1098977826827345981),(363,1139539361538744494),(366,1153060607593193645),(376,128655814025388),(377,1148546563343655089),(378,1153027619828400303),(381,14563606552),(382,1144045712428351662),(385,140203437580460),(386,15973802199),(394,6612379995671306050116424070217734),(395,12953493670),(404,140750441873584),(406,1107989974488645798),(409,140204712902849),(411,108311694327940),(412,109411205955716),(413,116008275722372),(415,19949416080169151068422148),(416,144296839210555928168030771995941166981159),(417,178125984538628),(425,120960776315013),(429,25692108875732575557165062),(430,1468229558850871302),(438,1035945575865442438),(439,382843355748802585),(442,118761551609992),(444,5704802357),(448,810740302977540228),(451,981901280825409620),(454,954847243642388564),(456,15053020595190753755202),(458,112709740839044),(459,113809252466820),(461,69826370871355),(462,120406322233476),(463,14765711573),(465,67794542735780410833492605376276258868),(468,222656205463556),(470,1153060606586691772),(479,38387453479846891496267846),(481,135252279705663),(482,127008022667411),(483,1035950524204638342),(485,128656552288446),(493,50583642480708),(496,1802455),(503,981902380739747986),(512,990910679573102740),(514,1053948428160475305),(516,50583374045204),(522,3910998008641085620268),(524,122060287959238),(527,1761487),(530,1139510222869659781),(536,15503401095),(540,9445854497302811967641),(544,52232909922324),(565,17181671637),(586,68726725271643),(587,140752388325591),(594,140202498261199),(598,15839297700),(601,7121298999746523095177),(605,118781573940579090108366892),(610,15089828501747556081668),(617,130857387475110),(620,68726724976693),(625,135252682383529),(626,108307734503444),(627,37480611536681379444654146),(628,2576173060833544438195403048452162),(630,200119438647372),(631,200118431744044),(635,140754468847821),(643,11732701256757736603712),(644,12349513901),(651,140203236540623),(652,1144045712428294318),(658,28413151353713248478363669),(662,17181671577),(664,14899970261),(670,122609238179892),(686,140753327481001),(687,37480611536681379444596802),(689,137451705696443),(695,140754468577456),(704,16980590812),(705,14765695186),(706,9445602264933595422873),(707,96768768483464),(710,68725584339004),(714,15053110685878018850874),(723,12148088853),(728,633901773896676369865131942062),(731,1153060608667254972),(733,382838957635182617),(735,1148548762367180998),(736,9224471042172615540923),(737,9445881518899099869374),(742,2576173060833507544699557974130750),(743,292763115857453076),(745,101166412406932),(747,1153061708313116862),(748,16711663797),(752,1139547609687818408),(754,140754468438203),(766,2804215883863232135172),(767,1751936540138848260),(768,2072798),(769,1886474563802689492889026456379398),(770,1787965337157812228),(771,15503769769),(772,1751958533056086060),(773,1823994134176776196),(774,3318039),(775,1842008532686258180),(776,945855437886095507),(777,14905541226988472623148),(778,3350793),(779,473727223370947633367078610678113095794694),(780,3350797),(781,3186959),(782,106113140768820),(785,32040297616812779986280454),(787,16980345020),(789,238717721305751572),(790,98964368777268),(791,3318049),(792,3350817),(794,3219749),(795,3252517),(796,3285285),(798,3350821),(799,161083554308100),(801,3252519),(802,3285287),(804,3350823),(805,1769972931565568044),(806,2150096367723416514366272497139718),(807,1783483730447679532),(808,1801471740275482642),(809,1819512527466643500),(810,1842030525603495980),(811,1751932144374407186),(812,3136185196506557620230),(813,1819486138784964626),(814,14352044320389790793794),(815,14499618272979467206722),(816,14794766178158820032578),(819,307032101879285932216369381380),(820,1010197460063806521014512951362),(821,1148553157863162009),(825,3350847),(826,563017029469773901),(828,3219781),(829,3252549),(830,3285317),(831,3318085),(833,30831039904443404764200966),(834,68176901996568),(835,3285319),(836,1139548706783535276),(838,14942340130748496445506),(839,1253509),(840,14610298737421724516418),(841,968375086901174407),(842,1053969319149895852),(843,10268868753),(845,9408843893572164059160),(846,11419163622716119850834296381803842548208892952581),(847,20771337599839837449968851085332693036),(849,3318109),(852,1116972980930379896),(854,3318111),(855,17114833077),(857,80273342496875),(858,756685010740740136),(859,954843394345042004),(860,864771401797632064),(864,1134987379439861884),(869,1108012517094375559),(870,1143994578694602878),(871,963850593599782998),(872,1035908187637710950),(873,684627416702812184),(874,810728206269186100),(877,4685936904520669290535),(878,981897982155882520),(879,92919001415815),(882,12349284500),(885,972895730301075622),(889,140753193410741),(890,2150098844208105591415721020260358),(895,1130504673486168158),(899,8634035594383917990062),(900,292768063391211537),(901,9335178504563673677892),(902,76473782561669116780339381),(903,1117012568181407864),(904,1116968032187777040),(905,1107991623554711724),(906,17181941941),(907,3837386660635610390535),(908,17114579164),(909,140754468692149),(910,118758598451348),(914,14496628869),(919,468400752277233669),(925,127008761233574),(930,1135008823070654488),(934,69826371084375),(935,127008761233577),(940,101166412406917),(945,17181819085),(947,1148546560189415596),(949,1153061708178972848),(951,864760403929333784),(952,16980582581),(953,1153060608667254963),(955,101715094102056),(957,12349284488),(959,17114652841),(963,32038674249289998237212676),(969,14094074003),(974,4021858607171692167176),(978,391835709247488007),(980,108099036648620036),(982,98531291680769657035685929),(986,319768769226489860),(987,846777897163497605),(988,69827377741886),(989,51682885672982),(990,140202229817554),(992,833250047998459944),(993,9408979022452780179644),(994,17114833118),(995,139104933036248),(996,3468379745757778083861),(997,17114267826),(998,101715093749800),(999,101709120864280),(1000,13289160857),(1001,127008090284242),(1002,1134976383651840024),(1003,1153061705292906672),(1004,17114243225),(1005,122060287959175),(1006,2435078316766309433348),(1007,9113790554088039424148),(1008,563017029805056045),(1009,118761551667348),(1010,140754468700348),(1011,262470492037476332793191841836),(1012,210471267547021728106296811538),(1013,1098981675520925843),(1014,1745089),(1015,104465954054279),(1016,828755251175825543),(1017,2150190453584585897409895756611588),(1018,3252503),(1019,84122639433780),(1020,101715093651496),(1021,140754468577468),(1022,47834460618772),(1023,139100570427540),(1024,104465954103465),(1025,14161477798),(1026,12953264276),(1027,382843355748802580),(1028,2089176),(1029,1182079707477549035912689670677829907248103428),(1030,17181909173),(1031,32039965719555534293139522),(1032,1126021967399051411),(1033,140754468315305),(1035,118761551708308),(1037,69827377725500),(1038,118759605084293),(1039,13429792702689284948012),(1040,74357940935341591244529842),(1041,274854729019115366590001463342),(1042,1148557009711120606),(1043,38085074455495893286748226),(1044,1393962650317358500624415881583126218140696582),(1045,9003074081733309276242),(1046,103912238432364),(1047,1126021967399051474),(1048,1139544861311606980),(1050,12349415577),(1051,9076897091229387759764),(1052,8275532635339373413657462557917188),(1054,10268868744),(1055,32039854985043497856811012),(1056,20771337580031890127038055711911231492),(1057,69827377856604),(1058,4464607518428148080678),(1059,140753193410744),(1060,17181909238),(1061,17181819053),(1062,140754200477880),(1063,9445881518899099844780),(1064,140754468667597),(1065,135254830145746),(1066,414377898519330836),(1068,14899724475),(1069,563017029805154357),(1070,563017029335531597),(1071,2089213),(1072,1098981675319500964),(1073,105011884277870),(1074,19949194593122984313012228),(1075,67623992074260),(1076,4612100396326712680473),(1077,864795044452089920),(1078,427889798859579414),(1079,9002839869819446468756),(1081,122060220711065),(1082,139103388934308),(1083,9445872506202152796324),(1084,69825297104947),(1085,1315079681783144452),(1088,14765719767),(1089,1126004373065261210),(1090,47834460635158),(1091,1121513967375269952),(1092,1153058410315284673),(1093,37783433345925696582959141),(1094,14899929286),(1095,563000534983155732),(1097,95117487751308),(1098,14295908505),(1099,1139548161054703804),(1100,115460667506835),(1101,1745043),(1102,1121531563521540249),(1103,2039961),(1104,1035943925121351814),(1105,140754200477940),(1106,30830486412040401280090116),(1107,1012666085185398941849200246788),(1108,140204511518913),(1109,869298644079460476),(1110,1153061709118619838),(1111,1107994922089595015),(1112,314470321470415540720478142508),(1113,127005942497455),(1114,869298094524989503),(1115,69827377872990),(1116,17181688013),(1117,140751985631439),(1118,17181638861),(1119,140203437596825),(1120,12349464742),(1121,140754468946108),(1122,1126004373065261234),(1123,1108012517093662791),(1124,12953395366),(1126,140202229817542),(1127,15503909030),(1128,1130537662727880868),(1129,7822234720708013883476),(1130,122058542801041),(1131,1116989474410209400),(1133,127006345199797),(1134,12349390911),(1135,12348547111),(1136,122058542801063),(1137,14899675311),(1140,1153027620231151761),(1141,9445786914167316676780),(1143,16376414413),(1144,135255904018630),(1145,12953518246),(1146,69827377872958),(1147,127008089636999),(1148,14429888659),(1149,81919321194564),(1150,9445881522747390746814),(1151,1098984424568430756),(1152,9445872510600199241915),(1153,981897982156210240),(1154,1144034165945630846),(1156,121501739794452),(1157,140200686092464),(1158,106115490029744),(1159,16912310332),(1160,104464947396761),(1161,8389484636),(1162,68725651284027),(1163,6174711875),(1166,563000534513369133),(1167,32038858743756181790359570),(1168,563017029805154349),(1169,468430992672219143),(1170,382828510462550021),(1171,140754603008176),(1172,8523702366),(1173,69825297129531),(1174,141304223744064),(1175,828755250437587079),(1176,2576128491667288936085707345477676),(1177,572025876515348512),(1178,108312969494662),(1179,14905446628855839596585),(1183,113811265822860),(1184,8634058129426028748932),(1186,1148553160413692070),(1187,572025878327337013),(1189,571992890025566240),(1190,135255434215599),(1191,981902380337037398),(1192,122060287959250),(1193,139101106847808),(1194,127008090284168),(1195,96766755192965),(1196,16980582569),(1197,128655813984433),(1198,96216999379084),(1199,118761014231173),(1200,562985690770808864),(1201,218258158952452),(1202,1010191112096354314850010677252),(1203,1035949972837957799),(1204,103912238317660),(1205,11745239180),(1206,1116976830227726456),(1207,32946623168259260972310589),(1209,98414478770258),(1210,9076653869361316356265),(1211,563017030878896181),(1212,213312571277356),(1213,1135008822265348120),(1214,262463237744553761983627837444),(1215,15973802153),(1216,17181638863),(1217,65288783476253002348658728),(1218,9372008965414174720174),(1219,972878686729740421),(1220,1139548161054703836),(1221,13154680941),(1222,17181548720),(1225,990895282383323269),(1226,990895283725607045),(1227,9335183033458713002153),(1228,950343643813716100),(1229,631423777164660390964994629766),(1230,16577495204),(1231,134155586674861),(1232,134156258173092),(1234,14765695124),(1235,12752191527),(1236,414377900465627161),(1237,17181688023),(1238,15973327013),(1239,1761473),(1240,314474552821505182713977937966),(1241,16980361436),(1243,1108016365720846543),(1244,122059683774639),(1245,846777897163497620),(1246,846776247090618516),(1247,1153061709118496990),(1248,117108257226888),(1250,140754468946140),(1251,140754603188444),(1252,140754602811582),(1253,122060287959187),(1254,2072752),(1255,19949194593124084025966596),(1256,950367285595668612),(1257,15838257189),(1259,13893091503),(1260,1648378493358686257),(1261,14905261974123822055442),(1262,828755250437587089),(1263,127005942497449),(1264,1801498680323637266),(1265,16712106199),(1266,572025877991931983),(1267,140753461649553),(1268,1567320846287626316),(1269,1103479775576621203),(1270,118757524668551),(1271,2089180),(1272,1761415),(1273,118210252128422),(1274,1745044),(1275,140753327497391),(1277,9003002018649833898131),(1278,14496768133),(1279,1126020867820241050),(1280,14765719759),(1282,14899937485),(1283,1126021967331868826),(1284,562985691106394148),(1285,112711754195080),(1286,262474119257666047147430658054),(1287,134156258173124),(1288,135254628827351),(1289,1108007568822436055),(1290,17114833116),(1291,32040297801484556246286402),(1292,17181688021),(1293,130857387704518),(1295,101167217803412),(1296,77682855995707151169880126),(1297,1819488887564034066),(1299,118760209064084),(1301,88859885123832280323784710),(1302,121509860868160),(1303,105011884302446),(1307,122112280913831813676417028),(1311,2072757),(1315,14315236392937502236716),(1316,20771337599839837449968851084997148716),(1320,68726724984891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efe26e88b70f4d 0x28ac25f88b70581 0x193c30486430cc6 0x63c11881e70c56) (w 0x7c126824f0316 0x1eec207803f02a2 0x77a25fc3d907f2 0x794119824d029e)) (q (w 0x1efc033830d097e 0x103c01f806506b6 0x71404c87bb07b2 0xef4346406780a2) (w 0x14bc43c85c71446 0x190c51540999252 0x7160c5864f0682 0x77e2c9829b0b95))) (q (q (w 0x79628584a70b7d 0xfc03281510fb9 0x7c326818e8683 0xd0412682310f6a) (w 0x5442fe4341807e 0xfe21adc3a500ca 0xfc057c3f7015e 0x12fe3dd83d9081e)) (q (w 0x714331844b0581 0x63c31581e70c12 0x8c425f801f0316 0xd041ad824d049e) (w 0xfdc1fc83a500ca 0x1eec1ec840f007e 0x158427884b08683 0x10fc29b84a3067a)))) (q (q (q (w 0x1f44381435b87b2 0x5341aa833d06b6 0x19f41a1435b8576 0x11461d284510d42) (w 0x114225fc9630c9d 0x199a1adc2bb06b6 0x51a2c9c3a50896 0xd0c41f867706ae)) (q (w 0xe9422885a50a6e 0x1641ea809a88a3 0xa14475409b831a 0x1f0c27f87051442) (w 0xc44a985610962 0xf540ec875c87ab 0x1dc0a0809b040a 0x18643188699010e))) (q (q (w 0x1a0433d861b0c2a 0x1a0c1a184bd0cee 0x14dc0d8829b0946 0xe2421f844b0b26) (w 0x112403283d908a2 0xd6c15883a5067a 0x934125814d029e 0xfe41a080030466)) (q (w 0xf64207803f07ee 0xaec3d340778f76 0x1d5c2f389c7121e 0x50c2bb822f0cd6) (w 0x112403b86fd0f56 0x1441ec817307ee 0xe1414c407780ce 0x26e2bb8278810f))))) (q (q (q (q (w 0x50638288050ebd 0x1a420b9c0310605 0x8220d8c44d0896 0x22fc3ab41d9841a) (w 0x82601886fd0f56 0x62a106c4f10959 0x193c0ec81e7037e 0x99a0dfc0650c0a)) (q (w 0xdfc4f441d98c3a 0xa6605587e884cf 0x6fc0c4429b80ca 0x6220dfc0650fe6) (w 0x16540e38537097a 0x19940df82bf0582 0x103a0dfc0650c0a 0x1443e441c78536))) (q (q (w 0x2ac3d4429b80ee 0xf64207803f0583 0x1a5c36c43038f76 0xfd410880970dde) (w 0x14418180250e5e 0xf6403b80bb00ce 0x7643b740978536 0xc0c01283f50892)) (q (w 0xf6403b806700a2 0x16ba033c0970536 0x21041fa8077874e 0x60a04bc6050362) (w 0x144c285809b008e 0x15dc2ea85d70a9e 0xac40ca887683b3 0x65627886270be2)))) (q (q (q (w 0x4e214dc437093d 0x11bc2f3830b03b2 0x18043d941d980ce 0x766033846f03b2) (w 0x102181c4670a59 0xe40c5403b8076 0xee01d8413007a 0xe9427381950f4d)) (q (w 0xfdc1fc8449067a 0xd06064883e8083 0x18021adc5f10535 0xf56033838588de) (w 0x18413288990d81 0x40c08283cb13a2 0xe8421b87d10d1e 0x2ec11f833d0682))) (q (q (w 0x1262132c0310f4e 0x12c6224843f886e 0x1c0c132859387ea 0x1941ec804107aa) (w 0x11cc238846f00a2 0x1272020c1d900ce 0x217c38241d98bf6 0xbe017838084cb)) (q (w 0x5442e785ff12f1 0xe061258233049e 0x63435f82070c11 0x104c01c803d09de) (w 0x16a41c0883f0776 0x243c0a8852f0462 0xaec2e7824f0496 0x8cc2fe43818b46)))))) (q (q (q (q (q (w 0x22c4263459580ca 0x514353816d08ee 0x16fe348865f0fce 0x131a2e7c6810685) (w 0xd0c33b814702da 0x16fc1e085cf0caa 0xadc2d284510a6e 0x50c126824b029e)) (q (w 0x11041fb844d0b2a 0x16561ec806507f2 0xd0c33f86c5103d 0x53c29782410b7f) (w 0x19fc08642418076 0xf426385cf8686 0x20fc29b84130782 0x50c12585a508a2))) (q (q (w 0xfdc22685950482 0xf6403283f90882 0x23d414288b48483 0x137437e87570412) (w 0x8240e2814a8413 0xac415f820503ce 0x62c0c785330462 0x54400f824d049e)) (q (w 0x11341c082410002 0x1941fb83f90882 0xe9c2fe414b87b2 0x90c29783f30b5a) (w 0x3241ec82450076 0x21b20a8c0650182 0xec30281b10fba 0x19406080c907b2)))) (q (q (q (w 0x5441fa890f038b 0xf642d182450486 0xe9c27741518296 0x1b1c15d891d0b5e) (w 0x82614d86f083cf 0x9062b984a71289 0xe062bb82f90ba9 0x91c15b81bf1149)) (q (w 0xe0c3ee80970826 0x19a40f3834306fe 0x32403280090d02 0xf640a881430182) (w 0x82204bc14b07e6 0x13bc2d741bf8702 0x3241a1867f0d8a 0xec123814f07e6))) (q (q (w 0xec123807707b2 0x52c1ec83f3012e 0x1de02880670082 0x25e1dd80ed0825) (w 0x2400783910c52 0x304064806507b2 0x11341038a48801f 0xc64309847683cf)) (q (w 0x1a3432f86a703ce 0xc6a0f3c44d087a 0x18bc338813f05da 0x1b0a0dbc653036e) (w 0x14dc104c4ef028a 0x81c0db858f14a2 0xf40c684c70422 0xf0423984130072))))) (q (q (q (q (w 0x50c03281e70776 0x207a0f3c44d07b2 0x1b1435384770b16 0x50c032868d0cbe) (w 0x15ce226843d07b2 0x82629b82090b51 0x8242c485e7037d 0x104c01e8141098e)) (q (w 0x15cc1dd83c108e6 0x53c123800f03ce 0xfd421e844d038a 0x2ec0a8814300ee) (w 0x19c23780510296 0x104a020c3d90082 0x189407684770db6 0x191c515865f0d4e))) (q (q (w 0x288c0c580650d1a 0xc013801f0cb6 0x1a3432e86770686 0xfe41d2844100ca) (w 0x28aa03bc3d907ee 0x18a4013801f0c8a 0x130405880ed0fba 0x1dc1dd83c10826)) (q (w 0xf641fc853300ca 0xea431d8a3680ef 0x1dc00380010076 0xf641fb83f9074a) (w 0x1de020806700a2 0x1dc02080510d09 0x1c1413f868880ef 0x17c44e382dd138a)))) (q (q (q (w 0x13a422481ad0faa 0x50c020805100ca 0xe94033844100ee 0x1de1ec83f707f2) (w 0xe401e863f01e9 0x50600083bb0826 0xd6a0a5c001107e 0x20fa0a8c6ef08de)) (q (w 0xea0d6c02500ca 0x2b419f8a1f029a 0x6d437e814304fe 0x12a20dfc0bb00ca) (w 0x13c44e281c58a96 0x17c4233833d0aca 0xfd4224849c83cf 0x17c423783d9048f))) (q (q (w 0x1cda0a8c15103ce 0x1b920f3c6ef100a 0x5443a487030e8a 0x10403380510176) (w 0x9043cd407780ee 0xc40e041518f56 0xbc601882f08383 0x20da1adc0310d29)) (q (w 0xc416643a98062 0xb2601882c8859b 0xb12161c0310585 0xc41e542c58062) (w 0x13a601886f28797 0xb5a2b9c03111d5 0xc416542d78062 0x162601887668597))))))) (q (q (q (q (q (q (w 0x52009c0310025 0xc400b40158062 0x16560188706802f 0xbca2d6c03112b5) (w 0xc442342f38062 0x182601889408c03 0x1c3230cc031117d 0xc42d8461b8062)) (q (w 0x101601884048b63 0x265a0f0c03103c1 0x6141ea40318062 0x1876080870487ab) (w 0x1942314c1cd02a9 0x18e40a38537053a 0x12542c686290c66 0x1448981ad0886))) (q (q (w 0x1c01283f300ee 0x19c02081410076 0x14da315c3d9030a 0xd0c0568677028e) (w 0xf640d684431082 0x1dc002806500ce 0x51e3158025030a 0x21b20dfc1bf0e85)) (q (w 0x19c31581470582 0x140208025037e 0x3d20a3c3d9030a 0xe6209803d0072) (w 0x18ae01d887b0f5a 0x18ac160835d0825 0x1a9c35586350d0e 0xe0c1d3884308ee)))) (q (q (q (w 0x141ec814706fe 0x61403b804100ce 0xe20a3c02507e6 0x188432e86390776) (w 0x406581bf0c3e 0x2832003c065000e 0x19416084130776 0x197c30680968073)) (q (w 0x8c51586410c8e 0x19401c8003003a 0x18e443d401d800e 0x2194310803b02de) (w 0x19402083d90196 0x104a011c185000a 0xdfc1dd81410582 0xee0ee86f08073))) (q (q (w 0xea04bc5fb09d1 0x10400281e70116 0x42a01dc0bb030a 0x269c0c5408b886e) (w 0x534435804d060e 0x36450f825d0202 0x14378823704fe 0x61402087370ad2)) (q (w 0x42e00986d48197 0x8140a689a70311 0xb4417b890d11fe 0x264a0a0c27b0ad2) (w 0x70436a832303ae 0x4440878047058a 0x9bc09a813903fa 0x504377828505ee))))) (q (q (q (q (w 0x10400284090892 0x19c065803b08de 0x5b40c4403b830a 0x16bc15e864b02aa) (w 0x1ab41d38635126e 0x51c23b88270d4e 0x14032804100ce 0xec1fa8025122a)) (q (w 0x622065c3d9030a 0x18f432a8629040e 0x104c29b8965097a 0x125405580ad1242) (w 0x32c01183830886 0x1940208067028e 0xfd40128915000a 0xe41ec81850076))) (q (q (w 0x141ec83f5004a 0xe60c2804100ce 0x273c20983bb104d 0x14032804107b2) (w 0x11340c28067087a 0x3b425d86248197 0x1a7c1dd84130283 0xc39782070416)) (q (w 0x10f422680070196 0x10403383d90072 0xec0c2800500ca 0x15a411782908073) (w 0x1bf43a18143121e 0x10400283d90072 0xe605d818507aa 0x84415e888b0311)))) (q (q (q (w 0x16417482e70c26 0x12f425c80f511ea 0x273c05684130a6e 0x11cc34680070046) (w 0x11c42c58675003a 0x185431e83d90082 0x1403280390cd2 0x1e0c2803b00ce)) (q (w 0x1cbc103820b0d3d 0xf640d683f5000e 0x11cc238800500ca 0xe42c5867500ce) (w 0x1cba003c1850076 0x6fc48788f5061e 0x141ec800709ba 0xec0c283d50082))) (q (q (w 0x173c29b40078072 0x5b425f401d8b4a 0x1f74058801d098e 0x209c1dd83c10826) (w 0xaf415a80650296 0x81c10881b6803b 0x62431f81548047 0xe40f686228073)) (q (w 0x8242c780230632 0x130429585be8047 0x19e41a140238046 0x82c18c82ed0cda) (w 0x2c401181ab0352 0xeec1e084130fba 0x74032814b104e 0x11041fc80050082)))))) (q (q (q (q (q (w 0x1c1fb844d00ce 0x760c2803b07b2 0x104c103820b0281 0x9c00f869d031e) (w 0x11341fc814b0006 0xec003844107ee 0x1403280670082 0x20fa011c3d9030a)) (q (w 0x194011801d08e6 0x19c22083f9000a 0xf6400383f7089a 0x15a41694007830a) (w 0x1d0c0a1890f045e 0x141ec80070dfa 0x1dc0c283d50082 0x5c3604005830a))) (q (q (w 0x5c00a86d0800f 0x144376401d8026 0x26a43784023800a 0x26a438240398e6e) (w 0x89c3eb403b8e96 0x16603a837c8083 0x19e204828f0045 0x175c48585130589)) (q (w 0x8c17f85e9044e 0x19c1ec803b08de 0x1de00a810a80cf 0x13d425540cb802e) (w 0x12a2085c15901eb 0x144c162890b0a3a 0x170c2eb85390a8a 0xcf423785e905fe)))) (q (q (q (w 0x141ec873507ea 0x56427a84ac8283 0x89c2fd83288287 0x5040a5c295028f) (w 0x25a4130406780ce 0x12bc256855309d6 0x1d7405d83f5067a 0x15a4002872102ba)) (q (w 0x102403383d90072 0x5b60b9884e8283 0x266c09c416f8aee 0x1b7c18587cb13ba) (w 0x2ec2e9418b8aee 0x19c0028721031f 0xe0c23b40678282 0x1f3c03341a986fe))) (q (q (w 0x10240a080ef000a 0xbc4202832280cf 0x6b617b83248283 0x6de033846f0665) (w 0x6dc01d828f07ed 0x1ad20dfc3d90046 0x24420ebc013002e 0x3bc17b861d0966)) (q (w 0x1cd405d82d9052a 0x10120eec409000a 0xcac19281e785de 0xb5c20282f483db) (w 0x772104c1ed058e 0x6de03381bf036e 0x2ec0dfc2df1375 0xf6401c80050e42))))) (q (q (q (q (w 0x14390840904fa 0x19c0db83d90072 0x1c8405d818a8073 0x1f3c204875f000a) (w 0x3bc0db846f000a 0x14e43ef40398072 0x1d0405f88a680cf 0x8a0dbc3d90dde)) (q (w 0x1bc25641dd84fa 0x16ac275852f00df 0x16ba148c2bb0b5e 0x9fc0ee42958576) (w 0x1c0c42d86ee83bb 0x9842a984ae8583 0xb4e0398376858f 0x1e0098015000d))) (q (q (w 0x194a176c4370e39 0x162215cc2b30572 0x1439a8a1f02c6 0x77411b84090176) (w 0xbd620480bb01be 0xa5415d84eb00dd 0xcf416086ef0a5e 0xbd41ec803907ea)) (q (w 0x104c07585fc80df 0x1bc05f88270776 0xf641fa8025122e 0x1ac40d4406f8812) (w 0xd5430381b70353 0x104c26281a8864b 0xe9c14a86ef064a 0xfd4012891700de)))) (q (q (q (w 0xbd401c840907b2 0x6dc41c406f8046 0x6a61ec83550c0e 0x6a420984c51071) (w 0xe0c22182c1018e 0x245c011806f0712 0x10241ec83f5004a 0x1c7a037c2f50072)) (q (w 0xfd417a833d0522 0x6a6002803907b2 0xbd4237818b0e95 0x6a414484090176) (w 0x18fc0a9406f80de 0x16ac297891d0492 0x1bc14a82bb074e 0xf6420483f5004a))) (q (q (w 0xdea01cc039000a 0x62a037c43700ea 0x2ec063870312f6 0x1ecc17a874907ee) (w 0x141ec80390e66 0xb7c163403988de 0xfdc05d856502ba 0xe41ec83f5067a)) (q (w 0x10dc02c418b8046 0x6a63ec873480b3 0x6a40ba83071221 0x102405d825d0596) (w 0x77411b8565000a 0x1f120c5c0390316 0xbb201cc03908de 0x1cd401d83f70176)))))))) (q (q (q (q (q (q (q (w 0x141ec818b0072 0xee0ae88608073 0x209a0c5c56505be 0x1020d4c43d089a) (w 0xbb438f40418bd6 0xa5621e88268523 0xe2020c2830081 0x11bc38c4295852a)) (q (w 0x8840e042c78892 0xb1c01c42ed842e 0x7343198152858f 0x14bc01385a90bfe) (w 0x3a41b7824b049e 0xbd600280c701d6 0x1bc2132c2650e05 0x181c37d40418082))) (q (q (w 0x1c82192c35506b2 0x217c39943338c32 0x15a401d436f800a 0x702168c2d10077) (w 0x14241bfc3070602 0x1e84263816b04de 0x8dc1dd83c113be 0x1d2c0ee8295074f)) (q (w 0x11343be80050e6a 0x1e821eac2c70072 0x9bc0b58179098e 0x6a41dd83c105ee) (w 0x1cd4141877d0072 0x21b20d4c005058e 0x1df41ec829505ea 0x1d7c15d8039089a)))) (q (q (q (w 0x6a61ea82c70352 0x1c1414ac2891069 0xb1c00287350352 0xeee14182088353) (w 0x2ec27383a507f1 0x10f41ec87ff074e 0x1df400287350072 0x77416381a90f66)) (q (w 0x1ecc2248194874f 0xcf416380390352 0x1d2c1ec80c707f2 0xa541638705074e) (w 0xe616380050e6a 0x6560ee82830e6d 0xfda0d4c18b0e05 0xb1e07783d90a4a))) (q (q (w 0x7821d3c027015d 0x38c36941e1821e 0x50c42743d581a2 0xf641fa833d0bce) (w 0x112438c44058912 0x15dc244830b080a 0x112411644058046 0x17c3bd422d858e)) (q (w 0x33406b86d500bf 0xa460028290858f 0x8b601c822d0809 0x196217ac2bb05e9) (w 0x8cc1d3440581de 0xf64125824f07f2 0x101615d84050467 0x110e1fc83a70499))))) (q (q (q (q (w 0x1142020c0c70081 0xcc4125824d004e 0xfdc22489ee849b 0x8b4011804107b2) (w 0xbd432c82328083 0x8ce01f83790576 0xfc17ac0c70cb1 0xe43dd83d9081e)) (q (w 0x8cc1324451845a 0xf6401c87bb081e 0xdda020c22d0082 0x8bc3e5800d032e) (w 0xfe419e83790886 0xfc01183d906aa 0x1eec07483d9081e 0xe411684510082))) (q (q (w 0x8ce11e89de8083 0x143e688350665 0x19420242658082 0x93a199c03f01de) (w 0x540eb43a7874e 0x103c199836e83af 0x99401c87bb07b2 0x10414a822d0082)) (q (w 0x96c0c8890c8083 0x138c0ba85390586 0x1d2c11b82f71192 0x8b600287350506) (w 0x14e42a28191095d 0x8bc16282730646 0x103c141844b049a 0x31c1fc833d05ee)))) (q (q (q (w 0x23240ba83d91352 0x1cd401c8705045a 0x6b2116c041000a 0x8b43d9892d05ae) (w 0x1cd414188c902ea 0x6b6020875f000a 0x1cd40d6814b0ebd 0x1d2a0a5c041000a)) (q (w 0x2820d6c7350b4e 0x4841648073011a 0x4f406f803b0dd2 0x112c405801f01fa) (w 0x6b41fc83f7074a 0x8dc4ef87a101d6 0x1439a874b03ba 0x1df40a587bb07b2))) (q (q (w 0x1eca090c0410072 0x1cd43a581210316 0x1ba2090c041000a 0x7c07e813d05a6) (w 0xfe41aa80af067a 0x3a406380050e6a 0x4841ec877d081e 0x1c140a587bb01d6)) (q (w 0x277a01cc0390082 0xa5439a4121846e 0xe60208039000a 0x8c21b89871305) (w 0x8c3e080050e3e 0x1ffc3ae4041800a 0x62e14780408297 0x1020d6c4c50cd1)))))) (q (q (q (q (q (w 0x4440a0422d85a2 0x7040ab809c8283 0x9bc183830110d6 0x38c35c817704ea) (w 0x8b411b80df01a2 0x504092409d8082 0x15ca126c323043a 0xb1416a82130bf6)) (q (w 0x8740a0813484b7 0xbdc12d81418646 0x11bc020809d0e6e 0xc5a04ec041032a) (w 0x96e01d88ab02ea 0xb2c132c1751181 0x1d242fa8208851f 0x14dc25c810c8413))) (q (q (w 0xa7e2c585c7053e 0x171c1de832f0109 0x1a3414f83d9081e 0x103c2e3832f077a) (w 0x1024226844b07f2 0xe41ec858b0f72 0x21412d8040810b 0x19a0c5c09d0316)) (q (w 0x9bc271817510d6 0x2ec0a587b905ca 0x2cc15781c08297 0x1fbc13786b902ea) (w 0xcc0ab837f0062 0x6fc2b2823710c2 0x52c042875d051e 0x10401c818b032a)))) (q (q (q (w 0xe8c2834031813a 0x19d4302840f0cde 0x162c3dd80eb098a 0x2ce39b873907b2) (w 0x2cc3a485f50775 0x1bbc39b80bf018a 0x2cc04282088167 0x2740188737032a)) (q (w 0x22a04ec0410072 0x24bc0f086b900d2 0x26f4158881b0892 0x22e06c803908de) (w 0x9740ad82390d71 0x159449782df04b2 0x8b406c808b0eba 0x27400287c10082))) (q (q (w 0x143e085d28117 0xcaa059c09d0082 0x2ca0a5c58503ce 0x1f04020808b058e) (w 0x52a045c09d000a 0x143e082d90be6 0x1d24020809d0e6e 0x22c05980bb010a)) (q (w 0x1b9401140318062 0x21621b80fe8083 0x10601180d90081 0x782045c43713d9) (w 0x40c03586b508ce 0x102045c4370116 0x10601180050ff2 0xb241bf853912e9))))) (q (q (q (q (w 0x56c3db826304be 0x314307409d846e 0x37c02040b3817e 0xac44c585a88297) (w 0xcf42c5815d0076 0xe41ec80bb07f2 0x56e197883e82af 0x10241d2815709cd)) (q (w 0xfe4197847308e2 0x52c01c83d90176 0x13bc42141578082 0x1a3436283f31242) (w 0xea0c5c58b0cea 0x6720cac79f0596 0x20a20cec2cb03ee 0x3b417487f50362))) (q (q (w 0xcc4495858b0f72 0x1eec1ec840f007e 0xa4c02040ed8072 0x31426241e181b2) (w 0x19d4076844b0722 0xfd420783310b16 0x1eec1ec83f90156 0x103c45b83bd0072)) (q (w 0x52a076c03907b2 0xf641fc814b8176 0x2ac1f9882883cf 0x14dc05880988413) (w 0x10242258a0d0972 0x19d417483bd0412 0x24ac2c587b9116e 0xf64207803f0662)))) (q (q (q (w 0x26601c80310f76 0x6542b4861b1001 0x742058c1210f3e 0x195c48f86bf09da) (w 0x16443a684b90a6e 0x139c17483110626 0xd5c0d480fd0b9a 0x7c01380210162)) (q (w 0x1124198892b07b2 0x8611b86ff074a 0xcfc34586a50c2d 0xfc198892b0c1e) (w 0x102058c3d9081e 0x7841ec840f0042 0x52c20483a50162 0xc40ab87bb0132))) (q (q (w 0x860ee81e70072 0x3a4381815d0419 0x7843dd80410042 0x79c0ab8099067a) (w 0x1063fc85d28043 0x140429b8a2311e9 0xd543a784d30946 0x1a340db841302f2)) (q (w 0x162c33a8669035a 0x11cc238873907b2 0x52e37780c5017e 0x1040a589b30e91) (w 0xfe41fa80bb0892 0x11bc002871f07b2 0x20d2020c0210072 0x140a5c71f0ff2))))))) (q (q (q (q (q (q (w 0x1f41e541578042 0x50c114837f014e 0x4f436c807306ee 0x62c02d801f01fa) (w 0xcf439c83d90cd2 0x11cc02081570dde 0xc4002871f08e2 0x1b62020c0210072)) (q (w 0x104316418b85a6 0x2ec14840418042 0x65601083d907f2 0x6a61d0853d1365) (w 0x99c45283151016 0x2cc19f868b0d4a 0x1d240ca86ef018a 0xfd407680ab0892))) (q (q (w 0x24ac010873907f2 0x1eec1ec840f007e 0x2ae01c80310082 0x7c07e813d0315) (w 0x103c19e83550162 0xfcc074871f07b2 0x6a41a140b1874a 0x9405984670d02)) (q (w 0x55c37780b107ee 0xfc05580990e92 0xf6402087bb081e 0x8439c80390062) (w 0x2ec0804021800a 0xa241ec807507f2 0x14cc0e682488063 0x23d2020c92309de)))) (q (q (q (w 0x276418c40998c26 0x26c44b940ab8b92 0x2ac17282e904f2 0x162c37d857b02f2) (w 0xc9420980410576 0x162c1ec82bb0b52 0x1a34362865f0d92 0x31c1bc847108e6)) (q (w 0xb12020c0390042 0x1bc417b824d1002 0x31c00780410f9e 0xf6422683f90176) (w 0xe42388021000a 0x1c0a007c4490062 0xf641fc80c71366 0x3c224846f0042))) (q (q (w 0x3e1ec83f50062 0xf6400785930045 0x17ec300400f88de 0x8bc4ef87550083) (w 0x702058c10d0a6e 0x502059c37f10b2 0x1d72076c2f7058a 0xc62086c5fb0be2)) (q (w 0xdfc09a414183d2 0x11cc238855e82af 0x54a0c5c039065e 0x16a412781cd004e) (w 0x3b437841538576 0x7bc05840ed91c6 0x9c206819b0a66 0x3b41a181f50002))))) (q (q (q (q (w 0x192434683d908de 0x11cc33a865d0cee 0x18f41f9815308e2 0xa542c5832f0cd2) (w 0x1401c8021001e 0xb0402086f08003 0xa5411f80011352 0x8401c858b0b46)) (q (w 0x50c1bf400187b2 0x1d542bd817904f2 0x66c117853303de 0x10340d680eb004e) (w 0x140a987cf03ea 0x192431e833d0042 0x19d432e86770cd2 0xe423884730b16))) (q (q (w 0x4141800f065e 0xfcc16086f08163 0x414180b1018e 0x8fc01c85a30b16) (w 0x614a800f0042 0x2c6000818b001d 0x2c44d483850e05 0x414a83d90042)) (q (w 0x1ad44ca81c08003 0x4d40238111021e 0xbdc162826f0272 0x54c3e6872111c6) (w 0xfda058c44907e6 0x19a431e80b10682 0x841ec858b0cea 0xcbc239847108de)))) (q (q (q (w 0x401c8023001e 0x2ec04540b1800a 0x2c4399818b07ee 0x11bc00780010046) (w 0x6c2000c00507b2 0xfd406080c90c0a 0x54c175400f87f2 0x1a3431b866d053e)) (q (w 0xfcc22581b10cbe 0x3c0f9858b0cea 0x103c01f88b7077a 0x25f2007c3d906f2) (w 0x1f840ef80c10192 0x7cc007881b07ee 0x1eec20788b7007e 0xf642c587b906f2))) (q (q (w 0x40108039000a 0x103c0638298801f 0xf641bc87bb07f2 0x712045c0010042) (w 0x2c64e284f10ac2 0x3f40138311049d 0xf6407481cb015e 0xfc1d283f3065e)) (q (w 0x11f424386dc815f 0x17c4158849d0ff6 0x173405787030c06 0xfc1d2832f0892) (w 0xf6420780210072 0x13da01cc0010f76 0x240c166856f03f2 0x127423e848703e2)))))) (q (q (q (q (q (w 0x1802057c75d021a 0x11240578283021a 0xa54045800f0072 0x40e387ba801f) (w 0x3c1ec83f71352 0x3cc399400f8042 0x103c01180210666 0x112400087bb07b2)) (q (w 0x1ad201cc00f000a 0x214082881d019a 0x8c21b80390f9a 0xfda011c005001e) (w 0x14401080230cb2 0x1eec1ec840f007e 0xea000c001001e 0x4843cd400f8562))) (q (q (w 0x278432281710986 0x1cb426f84dd0366 0x38c04e40218e86 0x1e6a011c0a90d66) (w 0x104c1aa83590c0e 0x8c396802101d6 0xb943f788350dfa 0x137427083d90b92)) (q (w 0x1d0c0ee80050e5a 0x130c3cd40218002 0x137c26e816b02f2 0x8c18582708047) (w 0x1eac2bb80050e5a 0x1d0c0ee82370042 0x1043ab40218002 0x138426d85a90576)))) (q (q (q (w 0x1eac46e85c88073 0x8c26e84e110be 0x1401c87a70e5a 0x21a01cc0010042) (w 0x3e400f805b0d4a 0x15ec3cd40518eda 0x14420682790982 0x217c3d585c905ca)) (q (w 0x26a4011822f09ba 0x1ddc37e80c707f2 0xa0c3ab89770f4e 0x137c1ec85370072) (w 0x138401080050e5a 0x1eaa010c00109b6 0x8c01085c7001a 0x13841ec8537045e))) (q (q (w 0x439684df09ba 0x84c1624001800a 0x672002c1ed0652 0xb2401d400d84ae) (w 0x8e0ac88748043 0x1c3a01cc50f099d 0x27ac12e405188ae 0x16e11c80d1021e)) (q (w 0x26ca043c4870e1d 0x13fc0e0408b890e 0x115c2328016813b 0x2be29e849c8153) (w 0x126a076c1130e1d 0x119402840f388ce 0x13cc1a384ac80a3 0x115c054807681f3))))) (q (q (q (q (w 0x115423180ca80ef 0x4861748140821b 0x25da0a0c33d11f5 0x134a0a9c2bb10ce) (w 0x17c35441718a02 0x62e08786a880bf 0xce20cac027100d 0xa0c0a3419b915e)) (q (w 0x6760de84ee828f 0x25da0d4c2210a45 0xc1c13c41ad89d6 0x1614180048363) (w 0x14a20dbc435093d 0xd540b841bd89ea 0x1d64066805e82e3 0x23c052405f8ba6))) (q (q (w 0xfe42af83f6838b 0x3ce17d80f2838f 0x1c3a0e5c2fb10a1 0x3cc0e5898108fa) (w 0xbb429440f385f6 0x8ec01c81c08397 0x15ec1bf82790aa6 0x7761d3880683a3)) (q (w 0x15c40efc5591111 0xa342b8843883c3 0x7862ac81e10de2 0x7842f7828d0de1) (w 0x1bc42ac889c83cf 0x7860f381e10bde 0x24220efc5ef03bd 0x8fc2f080c707b2)))) (q (q (q (w 0x17b42ac828b03c2 0x79e039821483c3 0x77c0f087710e6d 0x2440e041df8ae2) (w 0x7a603086a883c3 0x7b61a78167095d 0x13c42f285ad0a51 0x7c619c860683df)) (q (w 0x230c224854b1055 0x7ce2b084f10fca 0x2c20f7c2d903dd 0xf643fe833d1212) (w 0x7be2f981ee8163 0x14842cc850d1205 0x76c0e983ad1186 0x129c25580350952))) (q (q (w 0x13543aa856109e2 0x13c40e541f5830a 0x40fa87210bca 0x72e0f781df0eb6) (w 0x692058c0c70161 0x1f3c166821702ea 0x1c8437880750396 0x77c3ad800103ea)) (q (w 0x7bc39b80b103de 0x6961a388308163 0x7040e5c50f0a3d 0xb2a0fac4f10bca) (w 0x129c0d381f50396 0x72e27884d50eaa 0x152c461855d0595 0x72c390815d0956))))))))) (q (q (q (q (q (q (q (q (w 0x7bc3ad800109e2 0x17c4058856503be 0x142c28689048163 0x77e10d85868397) (w 0x26da0f4c06b03d1 0x158c0e041f58a1a 0x83628a851e8413 0xd425581d30a51)) (q (w 0xd40ed84aa842b 0x15842a185451186 0x17b445185ed09e2 0x152c10a422d8ac2) (w 0x85627885610b66 0x8e601a81d30955 0x11b422d820d0e1d 0xb3401a854b138a))) (q (q (w 0x13c42b0821505c2 0x116c2dc420d845a 0x17c410642158b32 0x166c4a681c0841b) (w 0xdfc1ad422d8a96 0x15c09e80fc849b 0x2762cd809c84af 0x16e427f837f0411)) (q (w 0x9260a782488413 0x71a12cc0e90f75 0x16da12dc47308e2 0x27616685b5013a) (w 0x2720d8c17f0361 0x11f424c409d88ce 0x6c62bd81b084cf 0xabc05b844507dd)))) (q (q (q (w 0xe3205bc23b0b82 0x109c100428b81b6 0xa3614487f08403 0x6da147c5f10605) (w 0x15a40f641b78bee 0xa462bd894c83db 0x283204ec5610139 0x94c00642938662)) (q (w 0xb342b08208801b 0x94e3b8820c8413 0x70214cc5150a4d 0x8242a5859b0046) (w 0x8264ac82528047 0xa7e2a1854f04f1 0x3b2043c47d010d 0x21c09c81350126))) (q (q (w 0xc1c14f889709fa 0xac4233802302ea 0x1eec12c80eb03ba 0x96c104877507b2) (w 0x1dd41ec85a30f62 0x83442f82090f46 0x158410487470e02 0xa24104805e8047)) (q (w 0x17c438a8023041a 0xdfc46a80b28047 0x3b6089813480bf 0x1c3c1bf80871371) (w 0xb7c38d85b709fa 0x119c04e87470372 0x94c0118701018e 0x3bc12980f283bb))))) (q (q (q (q (w 0x1322079c5f103ba 0xf63d4803d06b2 0x31c380828901e5 0x77610480230e8e) (w 0x774063818f0e01 0x82407980230e8e 0x63c13e80f2831f 0x3cc01180bb037e)) (q (w 0x13543d04023831e 0x28fc14b40f38e6a 0x8c2bf80b1061a 0x69410a8904831f) (w 0x129c01a81db03ea 0x6962b084f11342 0x150c2cc81f51209 0x63e147818e837f))) (q (q (w 0x158411c876b0349 0x6942ee84a709e2 0x76c2a1870a834b 0x26841ec8035034a) (w 0x158425384a9067a 0x154c13941a589e2 0x13540eb41dd8a8a 0x11542318511003a)) (q (w 0x13c40798a150a3e 0x11540e542098be2 0x1abc0df851f1312 0x129c0d284a9068e) (w 0x158401180010412 0xd2011c5f109e2 0x69625389a103b6 0xf3417282a5026d)))) (q (q (q (w 0xbf41e883190382 0x147c10281d503f2 0x13c42b081a5139a 0x6fe15885bd0be2) (w 0x6fc16589f71399 0x13c42f8802303e6 0x149a011c0b107b2 0x5e40e840b185da)) (q (w 0x72e25b840e837f 0x17c44e682170139 0x24040e040238046 0x3da0f9c5650596) (w 0x3ac20840e981d2 0x826309831a83f3 0x69627881a50c4d 0x252a106c22f04f1))) (q (q (w 0x23c09c4215840e 0x15840d24253890e 0x7dc0e041a588ce 0x5e440981d083ef) (w 0x96e23e849c84b3 0x6960d285f104b1 0x1b5212cc2310495 0x1cc0e2429f81a6)) (q (w 0xa9622f846a838b 0xc7c18d82e7126d 0xb0e40880168583 0x1042152c5f10549) (w 0x8ca163c47107be 0x22405042338512 0xb461d884068143 0x268209fc631027d)))))) (q (q (q (q (q (w 0x11ec4df42d38ac2 0xb5e17f89c885ab 0x7020f9c2dd03e5 0x24a43d5421b8436) (w 0x104401f829285b3 0x72c3a64293881e 0x4c19d42dd87be 0xbbe177888285c3)) (q (w 0xbee2408427082d 0x17a428582f30a4d 0x544134850885e7 0x1e9c0b989770e86) (w 0x142c2f388250bae 0x1e6c2be84e109b6 0x67a0a8c7ab0902 0x1d5a17fc15d04fa))) (q (q (w 0x1e6c179879102a2 0x15543e541518f56 0x1e443d584270f7a 0x4c00b86b285e7) (w 0xd5417d4303802a 0x1cb42a684d50982 0xa1c14188a90f46 0xbee2be84df09ba)) (q (w 0x118c00a80130d65 0x1ef4509853f0b62 0x23f42cb857d1396 0x23f41e483090902) (w 0x12042be88250bbe 0x13542604309919a 0xa0413e87a30e5a 0x1d0a18ac4df09ba)))) (q (q (q (w 0xc243d3831512ee 0x136c21388cd06aa 0xbcc17d875709c2 0x5460a887ab0f22) (w 0xa1407dc0fb0e85 0xbce27084db04fe 0x42406680450d65 0x25dc3ab8a27103a)) (q (w 0x11621584e109b6 0x1143a18a2f04ed 0x1e9c179857d09ba 0xbce2f8849e808b) (w 0x114494846f0856 0x137c26e8844808b 0xc2620f879085f7 0x27ca18ac50d11e1))) (q (q (w 0xd943cd431790c6 0x155413c816b0992 0x137420c841b06aa 0x23d4172857d09be) (w 0x1ac2192c7a709ba 0xe2c23a82eb0ce6 0x6ce1c781b3036a 0x1e440a884270649)) (q (w 0xbae21389ca836b 0xa40ba800d04e1 0x1acc01984250596 0x15f413e869305d6) (w 0xc0a006c565046e 0x7ca138c45508c6 0xb9413c817f0be2 0x15f426e84e10b92))))) (q (q (q (q (w 0x5ac18b41f3846e 0x13840f9879b05f6 0x34396823709ba 0x1dcc139400d84e2) (w 0x61414b85f109e2 0x214a0f9c30d0afe 0xbae3c8857d0aaa 0x5e43cd81af0991)) (q (w 0x9cc13c819702d6 0x6cc0f9872d05d6 0x342e482d905ca 0x15f426f84dd09c2) (w 0x1e440a880450b7a 0x3618481b504e2 0x343d184290f8d 0x120c3c8857d036a))) (q (q (w 0xbf44d6400d8f22 0x1262022c1b90726 0x7020a8c47d08a6 0x29415381af844a) (w 0x77c129808f0266 0x150c2a488c48367 0xc1c4708278836b 0x12602482788373)) (q (w 0x7ce39e80230e7d 0xdca138c47b0701 0x5c00983370c12 0x1072153c427002a) (w 0x5c420742eb8afa 0xad44984171916e 0x89405342b5857a 0x27cc0c9827285f7)))) (q (q (q (w 0xc520c9c57d06fe 0x102181c57906c2 0xafc1244309850a 0xfac11e80b88493) (w 0xce419d84168173 0xc5e0008752862b 0x8fc15887f704b9 0x14bc0d684ac864b)) (q (w 0xaec127824b029a 0xa3403481f0835b 0x8cc14481790346 0x7c615281f280d3) (w 0x203a0f9c4f105a5 0xab423a42338756 0xab61ee83f6851b 0x2132169c45d0941))) (q (q (w 0x114c24d43298bf2 0xcbe21387bc8657 0x182c1ef847103f1 0x30c06380bd089e) (w 0x11841cf40bd8d46 0x2fc062860a8187 0x142c2cf80b0817f 0x282058c5e7137e)) (q (w 0x27442c1405d80ba 0xa1c19440c58696 0x11a41ff41f98ae2 0x1c4c11d81c0850f) (w 0x3562b580d48663 0x73e0e781c9063d 0x28a199c4a70e75 0xf9c06a40a38112))))))) (q (q (q (q (q (q (w 0xcfe1ab840e81ab 0x6b206dc0db1381 0x31c0d6c7fd067a 0xd6e1b283728683) (w 0x14c21b7c4590805 0x1a3c18a438188c2 0x1e5c2be87db1396 0x1b0218ac4370002)) (q (w 0x15ec21881f50152 0x13543cf84a70d1e 0x1ccc2378499062a 0xbd42724385886e) (w 0x1eec1aa803f0fa2 0xf143cb83d9081e 0xfe218868f0d82 0x418a84830f2d))) (q (q (w 0x135401f879e85eb 0xfe399838505ea 0x14a217ac5e7124d 0xd7c009431589f6) (w 0x119406543858c12 0x22e403b849a8717 0x11e41c540779176 0x1de45d80770942)) (q (w 0x1d2445b846f1431 0x439e840b03e2 0x1c7c26a851f0a02 0x210c22480ae8717) (w 0x1d041c584eb09e6 0x1d1c20581f10e92 0x20b419340af83f2 0x13ac28088f505ca)))) (q (q (q (w 0x1d242c585290a4e 0x2bc113840b03e2 0x109c03b40af8bf6 0xb1419340778e7e) (w 0x22dc463840e8717 0xe3e2798a0e871b 0x25421c9c57d0841 0x123c065439f885a)) (q (w 0x8ec0c943a38916 0x4320c9c22105da 0x4360f88581083e 0x4320c9c19303e1) (w 0x15840c982390a96 0x940ad410d89e2 0x43608689cc804b 0xeca0c9c06b1331))) (q (q (w 0x5ea040c3490102 0xd14143417b894e 0x107420c85390746 0x8e61f1842306ce) (w 0xa7a143c46106a5 0x7ee0fd823901ca 0xb4a11cc45d0195 0x25ac0d7429f8bf6)) (q (w 0x8e20d7c07912ae 0x167c176423988a6 0x7da169c5270ba2 0x4c20eac2a303aa) (w 0x8ec0888279012a 0x15ec1b486ca83ef 0x15a4253899e86d3 0xf2447780168747))))) (q (q (q (q (w 0xfb42b484a70e76 0xa8c134825c874b 0x7d400b425d846e 0x9a625784ab075e) (w 0x15ec05b88db04a2 0xf9c2a68569094e 0x133a151c3ed07d6 0x2d4151825d074a)) (q (w 0x2d62b484a70af6 0x184446d825504d1 0x155c15585a10552 0x8dc253857b016a) (w 0x34413040b58ad2 0x7040b184ab03c6 0x15a411b84a702fe 0x95407a425d816a))) (q (q (w 0x8dc0d882750382 0x129c12e80b50ad2 0x78c13040f58af6 0x9562b481630956) (w 0x3d412a81b10381 0x2d611b84a7016a 0x1b3a07ac4a706d1 0x2d407a86b7031e)) (q (w 0x8b405b418f84fa 0x15ec45982cb0382 0x69c1bf8569046e 0x7b40c740b7894e) (w 0xce205bc4a7016e 0x133c266818103da 0x60605a84a70af6 0x11bc24e418f8a16)))) (q (q (q (w 0x146c42185c70892 0x1b04254858b09d6 0x129c07a83370d9a 0x60428080b50ad2) (w 0x129c0f6818f016e 0x3d62b4899e816f 0xd2c19c842f06e5 0x129c05b836903da)) (q (w 0xdac36540b7816a 0x143400941818af6 0xa9a0c7c33706a2 0x12bc0b38395072e) (w 0xe8c0e08821031e 0x15ec26884cd02fe 0x60405a8569046e 0x2dc1b284a7016e))) (q (q (w 0x1d1c000873e816b 0x8c3ca40b78e7a 0xbc1d9417f8f12 0xe4409f81ce805f) (w 0x5c209fc0650fce 0x22dc25b86fb02f2 0x5c600083d9081e 0x172a0c7c1c90631)) (q (w 0x1afc32e88f50782 0xaec2c5818f09de 0x113422586fd06f2 0x16ac0c7c2bb013e) (w 0x208a0d3c2bb0b16 0x17240f583c1087a 0x168c48783190b96 0x206c2c589770756)))))) (q (q (q (q (q (w 0xd141be41b18576 0x73e08881368393 0x9c20f5c5e905ad 0x109c1ad422d8b3a) (w 0x6ce24381b284ab 0x97638180c70e91 0xc602c833d0061 0x10ec134c4730cbd)) (q (w 0x162c36e81710cea 0x181c38186fd06c2 0x135c35e802300d2 0x403284b5030a) (w 0x145c34d427181f2 0x9c403487050162 0x9a2034c4a701f2 0x1bf42c581710cea))) (q (q (w 0x19401187030e0a 0x2c423881708163 0x8c01887030e0a 0xbd40c882408163) (w 0x135c35e80690162 0x1a625a8001030a 0x67a058c159037d 0xd043af82270506)) (q (w 0x1dfc0bc874b0f66 0x2c403480b50046 0xb9410685368163 0x6fe1ec858b11ea) (w 0x1ff419e814303a1 0x14040df825d02f2 0x2c40bc857b12fe 0x52405a806901de)))) (q (q (q (w 0x8c0c284d70d7a 0x71a034c4b50002 0x1de43a4803f04ba 0xcd450b40b18f4e) (w 0x162c0df867509be 0xf6420784730e9a 0x103c3a684730162 0x1a425a83d90046)) (q (w 0x14041998355016a 0x2c62bd84a7099e 0x3e20a4c30904b9 0x6f2017c4f3005e) (w 0x11f441741bf8446 0xbc29d853f000e 0xfdc19e84490952 0xf6401f825d0ffa))) (q (q (w 0x1a4253857b03ea 0x83601180b50e92 0x15fc01f82970499 0xbba01fc0230e92) (w 0x45e2d082c5022e 0x534257853f13fd 0x168415782b1049e 0xfe41fb8449067a)) (q (w 0x524178811b07b2 0x2d43a48069007e 0x7d401184f3000e 0x13d40e0823b0af6) (w 0xfe2538291041a 0x920a4c5fb0535 0x961fa83f71226 0x8bc4ec83c311e9))))) (q (q (q (q (w 0x7c26b8537030e 0x1aec0a286c9004e 0x1974348865f02b6 0x162c33a83d90002) (w 0x9e26d80fa803f 0xba40c3804f027d 0x1bc40c7809f126e 0x8c40048243048a)) (q (w 0x13e3468391018e 0x19444ed89d90735 0x14dc056804f0e6e 0x51436487fd09ae) (w 0x197c346801f0d76 0x9c32e86610d22 0x12640058437052e 0x11cc012844903b2))) (q (q (w 0x19d41c6846f08e2 0x2c40b5803f0b16 0xf642bf80b50af6 0x1a425384b50002) (w 0x9422481d88017 0x7e1ec846f08e2 0xfe28683611435 0x96a027c347071d)) (q (w 0x56c3fe40b188ae 0x2aa001c003015a 0x1944055ca23053a 0x51436485370006) (w 0x1a44330865f0d1a 0x3ee16c8292815b 0x1634025896f07b5 0x4fe1ec83830896)))) (q (q (q (w 0x54009833903c9 0x129c01f8905002e 0x1194017403f8016 0xd1c0278569005f) (w 0xb5201fc069007e 0x452034c5e70b3a 0x1a3c3668115847a 0xd040d687050176)) (q (w 0x8c3d985fb0ebe 0x1a43a584a706d2 0x61e05a800b007e 0x45c0e085ad0379) (w 0x14b438283410ebe 0x8c3d98457030e 0x1a43a584a70522 0x2e05a800b007e))) (q (q (w 0xfe33a89e50049 0x45e224846f087d 0x61e26a829b0df5 0x63e3aa84d50e41) (w 0x74c256833d048d 0x17540b984f50a52 0x179c2bb859d08f6 0x1ccc4bd8834837b)) (q (w 0x7963cf870309aa 0x2401b81150739 0x37c4f286ef0722 0x162c3fe86750176) (w 0x10ec1ec87050dfa 0xcf41a7829500ca 0xf6400581bd03ca 0x2ca01bc0010046)))))))) (q (q (q (q (q (q (w 0x3b2106c47d04ca 0x69c0b882e508de 0x83413e87cf0dde 0x50c382800109aa) (w 0xf640de803700b2 0x4011800b03ca 0x942248266806f 0x162c21b867513ca)) (q (w 0x135401b80f30dda 0x7941ec81bd0876 0xde00080230016 0x279407d81170049) (w 0x1bec3d0858b0cea 0x40de81e5006e 0x10ec00583d90046 0xc0558234806f))) (q (q (w 0x1b243aa85370682 0x197c346801f028a 0x279407d83910d22 0x1da43d0858b0cea) (w 0x10ec00583d90f36 0xad45234003806e 0x141426e865d1162 0x1d0c007890e8157)) (q (w 0x2ac04c40ed8e5a 0x50425640998d1a 0x2612055c15d01be 0x2ac36c822903ce) (w 0x50602f86d6822f 0x83c04f84eb022e 0x3b404c81c3057a 0x426a80230682)))) (q (q (q (w 0xf644f2858b0cea 0x13ac04f40ed88de 0x2ae01d80ab0562 0xfe419e814302ad) (w 0x44c0558737018e 0x7c15080ed0e42 0x13541cc800b08de 0x112401b80010006)) (q (w 0x162c33a89e5004a 0x22da08bc3d90876 0x408b81458396 0x1422001c00307b2) (w 0xd041bf874b04fa 0x11f4089875f026a 0x40798037028e 0x6a2001c0030016))) (q (q (w 0xc1c1bf82fd09ea 0x1ccc23e8113026a 0x8c001879f09aa 0x6f41cc800b0002) (w 0x50c0b6400387b2 0xb4c2888007068e 0x5cc19640378aee 0x50c17681990322)) (q (w 0x1c1a380f9131a 0x179c2bb8037090a 0xde23882dc800f 0x37e05d80df04b9) (w 0x37c0e38473067d 0x1c3d98295006e 0x1de43d3800307b2 0x2c3cf84d50e66))))) (q (q (q (q (w 0x712003c0230002 0xaf410740378452 0x5bc0df875481bf 0x144407c801c822f) (w 0x1d040b7884b02c6 0x179c24481170682 0xc00586fb0f42 0x3e40eb4117800e)) (q (w 0x14a4288822103a6 0x13540b784f51096 0xc7c007874a82af 0x1ba43af813d0682) (w 0x149c4f38205044e 0x843a5400f800e 0x143af40218682 0x2412002c0070042))) (q (q (w 0x3c10b8515131a 0xc39a8705000a 0x16000811709aa 0xc002848902ad) (w 0xbfa002c001022e 0x843a5821702ea 0x1cd4382875f0682 0x135400285e70bf6)) (q (w 0x160038001022e 0xdc15e820f0db1 0xd0439c80ed0132 0x19d44f285bd0016) (w 0x514055813f0b16 0x41ec8007000a 0x43c1ca8902801f 0x4d405980930122)))) (q (q (q (w 0x50c00d837f0272 0x31c3fe833d02b6 0x2794001800f0e6e 0x2ac013813f0cea) (w 0x1c0a2846f0b16 0x3e002800107b2 0x282444285330079 0x32406081cd06b2)) (q (w 0x6b44bb85c50012 0x1bc43778099034e 0x11bc1508391001e 0x27940128449028a) (w 0x2ac013813f0cea 0x142c583d90002 0xd043a04009800e 0x2ac00486fb0eaa))) (q (q (w 0x1c002800b07b2 0x1da41a080ac8013 0x19d409f879b0df6 0x3e1ec89e50b16) (w 0x70c15e820f0281 0x1c8c23780990037 0x13540a286ed0e5a 0x4004818f001e)) (q (w 0x162c33a89e50016 0x1c1ec8005027e 0x7c0a280fa8013 0x4fc33a89e50012) (w 0x400285bd0b16 0x1292002c00707b2 0xd1c1fa81d70892 0x1bc3e880f3067a)))))) (q (q (q (q (w 0xf64207814506aa 0x10dc00380030016 0x2600084d5000a 0x3e23784b10009) (w 0x21742c5880901e5 0x1841b683b5004a 0xcf402c87d106fa 0x4fc004800f07ea)) (q (w 0x1c00583d90816 0x260008005086e 0xfa00fc0310009 0x61c2f380f30b16) (w 0xf64000846f001e 0x7c395800501de 0x1c09f800b0012 0x11341da8292801f))) (q (q (w 0xcf41a383f5003a 0x3c20783550fa2 0x1c00183d9027e 0x2c004879b000a) (w 0x8041a382a68007 0xbaa002c2550606 0xeca003c3390676 0x172004c08309f6)) (q (w 0x34c4fd400b80fa 0x8c1528782801f 0x11e400e401f8f1e 0x7600f82f308fe) (w 0x745028483003d 0x74213801e803b 0xee41db88b6803b 0x8ec08581c08043)))) (q (q (q (w 0xa9439340258aa6 0x11f419540278e66 0x15b42f188488063 0xf645788a0806f) (w 0xfe2b885f71091 0x1eba02cc113140d 0x1b0202ec03f0006 0x1752037c0dd019e)) (q (w 0xe4a048c59d091a 0x412049c3e90916 0x10cc077874501c2 0x1e5c21680fe8133) (w 0x1d1404c878b00ba 0x15a41d440ab81de 0x2ac03787450afa 0x1e2c02e879701de))) (q (q (w 0x1504012406f8132 0x11841a980c48133 0x89410d40ab885e 0x3062ad89e2815b) (w 0x3161a7806d06f9 0xd9c1c2895f0da9 0x106450983eb0326 0x272c36a40cf8836)) (w 0xe44277804a81bb 0x4b8d8e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,8120885333),(2,1892567),(3,972895726811005060),(4,120960037978285),(5,13758505095),(6,876630),(7,1098999269854716051),(9,119860593524869),(10,119860593524871),(11,119860593524883),(12,981897982155816976),(13,67101581657606376174977049),(14,16980426854),(15,139103657705574),(16,69827377635407),(17,16979255381),(18,134152432500905),(19,92367298920488),(22,14497136773),(23,112713096659112),(24,140752186966229),(25,9002857885867424759941),(26,9003074081739215569064),(27,2089209),(28,1108012517094187174),(29,12617949353),(30,74357424358942535769800872),(31,249),(32,1581240),(34,1144040762948034725),(36,1107994922492248199),(37,1010196854899825853960200667180),(39,16376455373),(40,136354274590840),(44,137453853434066),(45,103366442524819),(46,138546787311701),(47,14899576977),(50,548888),(51,1112492474403037332),(52,17114652891),(55,138550613057660),(59,140749568655412),(64,129757137707141),(66,12349284487),(67,136354408792184),(69,16980345039),(72,1153061708849963198),(73,14698602694),(74,113260906021007),(75,1581237),(76,12013912233),(77,140200484683942),(78,17181941934),(79,69827377856572),(80,79723989368967),(81,96766755176583),(84,14832746643),(85,14295662760),(86,12483698833),(87,8486371567599046287412),(88,2097371),(89,14899593388),(90,1892533),(91,9150548947440507879476),(92,118207835963539),(94,8214690354359640390107274043138069),(95,14942245541958624911366),(96,2040023),(97,1761493),(98,14496899205),(101,981897982156111924),(103,74357129233564150378209332),(106,972894630655205523),(109,14295441544),(110,67103352950424646647316532),(111,562985690569318417),(116,391830761445163027),(122,15168086189),(124,1679524),(134,16980017204),(138,14698053779),(140,105561505751093),(144,572024227247915055),(157,2039992),(163,1581225),(164,14899749017),(165,98966314582056),(168,14698610901),(169,563009331411722260),(170,1315079681447600132),(189,127008022798471),(190,104465954103431),(191,1139547059529613432),(192,127008761372807),(197,1116977928732704888),(201,116008745582729),(202,3136216737647807332357),(205,9076694401757962453124),(206,4021867631414518071340),(210,16980435124),(215,102264313331845),(216,38388006918186353922916405),(217,13892722824),(218,135802438254779),(219,2040030),(220,135254829842607),(221,135251876954175),(224,12483674284),(228,118761551667336),(231,122058542899342),(232,15503556774),(234,12819341489),(235,981897982156013608),(236,14899970241),(238,15235268792),(239,11745239176),(240,102266125279367),(244,1116976830026424440),(245,17114456257),(246,15168086149),(247,2072769),(248,139102583685172),(249,16980435108),(250,135255434215631),(251,1107998770783019152),(252,2040001),(253,118211795648564),(257,131401304367238),(260,122106193731489567527501856),(266,571992889958408224),(278,140754602909889),(281,32947139713126520442175554),(284,995412629463138356),(292,562979093835259945),(294,15503655084),(297,13893091473),(299,292756517445337105),(300,32989308690452),(305,101167217877125),(306,12349464745),(311,12752191654),(315,135252682408117),(323,14497259653),(325,84122639843412),(326,32040039506532928642973762),(327,2072729),(332,140751381332143),(335,118761551667393),(338,2072789),(342,50583239294995),(348,14905446628856040955950),(352,122106193731489567527477280),(353,9224371956932157210771),(354,12953559214),(355,69825095983126),(356,12685058222),(358,16980091054),(359,101167217918085),(360,73752592523266994969149581),(368,8043730788922128744582),(374,12483698857),(381,95117487734920),(385,15503909071),(386,15973802199),(388,1581209),(394,140751247114413),(395,7896071221203576725568),(402,73751264213560904129347645),(404,136905708019896),(407,17114521810),(408,1107991623554678956),(411,108311694327940),(412,109411205955716),(413,116008275722372),(417,178125984538628),(425,120960776315013),(430,1468229558850871302),(436,15503999111),(439,9002997515050207035540),(442,118761551609992),(444,5704802357),(447,1564844),(448,1818837),(450,119861197504711),(451,981901280825409620),(453,1153027620231053486),(457,122060220809414),(459,113809252466820),(463,122060220809369),(468,1108019661101244564),(479,38387453479846891496267846),(482,127008022667411),(483,1035950524204638342),(485,13691838654),(490,815235105438089240),(496,1802455),(512,990910679573102740),(522,3910998008641085620268),(524,122060287959238),(527,1761487),(536,15503401095),(543,14899970201),(544,52232909922324),(587,140752388325591),(620,68726724976693),(625,135252682383529),(628,17181450421),(631,200118431744044),(644,12349513901),(651,140203236540623),(652,1144045712428294318),(664,14899970261),(705,14765695186),(714,959367887847833774),(726,12953534641),(731,1153060608667254972),(733,382838957635182617),(748,16711663797),(770,1787965337157812228),(773,1823994134176776196),(777,14905541226988472623148),(795,3252517),(807,1783483730447679532),(809,1819512527466643500),(810,1842030525603495980),(829,3252549),(839,1253509),(852,1116972980930379896),(854,3318111),(859,954843394345042004),(871,963850593599782998),(873,684627416702812184),(874,810728206269186100),(882,12349284500),(885,972895730301075622),(890,2150098844208105591415721020260358),(900,292768063391211537),(903,1117012568181407864),(904,1116968032187777040),(907,3837386660635610390535),(914,14496628869),(945,17181819085),(963,32038674249289998237212676),(969,14094074003),(974,4021858607171692167176),(978,391835709247488007),(988,69827377741886),(990,140202229817554),(1001,127008090284242),(1005,122060287959175),(1009,118761551667348),(1013,1098981675520925843),(1014,1745089),(1015,104465954054279),(1021,140754468577468),(1023,139100570427540),(1024,104465954103465),(1025,14161477798),(1028,2089176),(1030,17181909173),(1035,118761551708308),(1037,69827377725500),(1038,118759605084293),(1054,10268868744),(1057,69827377856604),(1065,135254830145746),(1066,414377898519330836),(1070,563017029335531597),(1076,4612100396326712680473),(1079,9002839869819446468756),(1081,122060220711065),(1088,14765719767),(1091,1121513967375269952),(1094,14899929286),(1095,563000534983155732),(1097,95117487751308),(1098,14295908505),(1100,115460667506835),(1101,1745043),(1103,2039961),(1104,1035943925121351814),(1110,1153061709118619838),(1115,69827377872990),(1116,17181688013),(1118,17181638861),(1127,15503909030),(1128,1130537662727880868),(1129,7822234720708013883476),(1131,1116989474410209400),(1133,127006345199797),(1135,12348547111),(1137,14899675311),(1140,1153027620231151761),(1143,16376414413),(1145,12953518246),(1146,69827377872958),(1147,127008089636999),(1148,14429888659),(1161,8389484636),(1170,382828510462550021),(1172,8523702366),(1177,572025876515348512),(1178,108312969494662),(1183,113811265822860),(1187,572025878327337013),(1191,981902380337037398),(1194,127008090284168),(1198,96216999379084),(1200,562985690770808864),(1203,1035949972837957799),(1205,11745239180),(1206,1116976830227726456),(1211,563017030878896181),(1215,15973802153),(1216,17181638863),(1222,17181548720),(1230,16577495204),(1232,134156258173092),(1234,14765695124),(1237,17181688023),(1239,1761473),(1250,140754468946140),(1252,140754602811582),(1253,122060287959187),(1254,2072752),(1256,950367285595668612),(1257,15838257189),(1259,13893091503),(1266,572025877991931983),(1272,1761415),(1273,118210252128422),(1274,1745044),(1278,14496768133),(1280,14765719759),(1282,14899937485),(1285,112711754195080),(1288,135254628827351),(1292,17181688021),(1295,101167217803412),(1299,118760209064084),(1302,121509860868160),(1311,2072757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x15042a980390049 0x1722012c1790af6 0x15ec26785010376 0x1d242c584a702f2) (w 0x224a012c025034a 0x9405540e180f6 0xfc3a380030e7a 0x15843a440258e96)) (q (w 0xb9415488f50aae 0x7041f5823d04f2 0x2ae0af81590daa 0x23d4172809913e5) (w 0x140405581f30e92 0x129c4bf817b0072 0x9439f857b02f2 0x5944d040398e96))) (q (q (w 0xfac27986d5006a 0x24c1c980cb0a7e 0x11bc25381810606 0x132c0868749116e) (w 0x9439f8501119e 0x1cfc18280390e96 0x11fc4394025804a 0x179c3b180ca806b)) (q (w 0x9428b850b00d2 0x43c05c4025894e 0x2dc2be80ce8073 0x2dc216803f07e2) (w 0x2dc241803f07e2 0x52a034c03f07e2 0xfc3a3806909aa 0x1d1a034c0250e82)))) (q (q (q (w 0x372049c03f0006 0x120c21389f1018a 0x135438f80930e7e 0x9401f87470e82) (w 0x22b42a6832e8127 0x15f43a5830b0bce 0xfc1f88093016e 0x60c0cb837c8133)) (q (w 0x27cc0dc82730692 0x272c06585550daa 0x107c4f88a110836 0x120c2be8025084e) (w 0xfc1f88093016e 0x2e627a85228157 0xfc1f88853016d 0x15f414b803c818b))) (q (q (w 0xbb405c403d8aaa 0x2dc0128519007a 0x314446803f07e2 0x2ac180830706fe) (w 0x15f4034830d0906 0xfc1f88093016e 0xe0201ec0990b7a 0x1d243dc806988de)) (q (w 0xa1a049c1fb03e2 0x118439e4099885e 0xf439e8583007a 0xf9c0c980da8157) (w 0xf439e80ab0173 0x1b414b88a0818b 0xa5c40140cb8022 0x32c36a80630086))))) (q (q (q (q (w 0xf9c1868025007e 0x31401e873d0156 0xa5c0cd83748197 0x3142aa8547061a) (w 0xf9c065842f007e 0x31601e873d0156 0xb94049830b0e95 0x1b54062817704f2)) (q (w 0x2ac1f385550a8e 0x10bc143803d0e7a 0x1cda01ec03d0e7a 0x135438f803d028e) (w 0xfc3a380250e82 0x7ac11c849c8127 0x102c05b85fb0912 0xfc01e87370126))) (q (q (w 0x24c057874a8127 0x1dc01e8737004a 0x9601e87370bf6 0x25aa01ec4890701) (w 0x1de0468137023e 0x1e2a049c0b50049 0x162055c79700ba 0xd8c1b9405988fa)) (q (w 0x4d41e78130815f 0x2de1118314816b 0x8fc1a48283005d 0xc37c402f8082) (w 0x25c01240c58dee 0x4a017c02f012f 0x17ec17c822d1392 0x1004014837c8197)))) (q (q (q (w 0xd34217801308a6 0x33e1b083728053 0x442fd83c7093d 0x10bc1a68029019e) (w 0x1e32014c42f005a 0x73a016c7990006 0x147c47485ad0406 0x16ac27582b10a52)) (q (w 0x121c0ec84491086 0x442fd80b10026 0x2ac01682f70b16 0x26bc01780cb0052) (w 0x88c059401183de 0x16ac15883270432 0xe1c24381d90892 0xa62fd80b105ee))) (q (q (w 0xfec42a84eb13a5 0x121c0ec84491086 0xa400180c7129e 0xb42c584e9004a) (w 0x17ec05881ef0156 0xa418480c48053 0x253c00183868053 0xbe411689c9005f)) (q (w 0x9ba014c5fb0052 0x1fb401440c58086 0x5c19b83728053 0x107c5088385002a) (w 0xa4065c57d084e 0x5a407c40298022 0x10413d85fb016e 0x10bc3f140b7828e)))))) (q (q (q (q (q (w 0x1e3c0018782819f 0x4405b802881b7 0xa60e6824e8023 0xb02037c06f0e05) (w 0x4a05bc2150572 0x234a06ec46508ae 0xf941b740ed81c6 0x3ee00a82e081e7)) (q (w 0x75a07fc56d0651 0xc6018829f1302 0xc2019c0330049 0x1ca40018727085e) (w 0x26bc0fc87310bf6 0xd61af80348063 0x41639380010e51 0x92073c0e70049))) (q (q (w 0xaec44740d981b2 0x4362ec80248217 0xb3208bc53b11a1 0xe1c3fd807d12d6) (w 0x119c2f8808b0162 0x4fe16d8024826f 0x920a0c1610049 0x98c012414384be)) (q (w 0x51e13b8024828b 0x920a5c2810049 0x15a4012415784c2 0x38e071802482b3) (w 0x92068c0d10049 0x9f4012415b8ad6 0x58613f802482bf 0x920b2c2370049)))) (q (q (q (w 0x58c012415d82ba 0x59e0b3802482c7 0x5a20b6c23f052d 0x8fc1714169847e) (w 0x5c6128802482df 0x920b9c2df0049 0xea4012417b8ffe 0x61e16480248303)) (q (w 0x920c7c80d0049 0x23e4012419190de 0x6662ca8024832f 0x920cdc5090049) (w 0x8fc4e841a7859e 0x6b650f80248353 0x920dcca3f0049 0x236c01241bb89c6))) (q (q (w 0x6fe1ea8024837b 0x9202dc05b0049 0x19c012403b8076 0x7163f5802480cf) (w 0x920e3c1ed0049 0x8fc0d241cb864a 0x35606a8024834b 0x9207ac0f50049)) (q (w 0x3b4012406f80de 0x1b3c0668a26804b 0xa32042c81d010a 0x162c2e487b90782) (w 0x3240ca824e81db 0x1f41a383b28193 0xa1421b8084832b 0x7361868886810b))))) (q (q (q (q (w 0x3e44ce8a110025 0x109c392834f0056 0x8e011805c8057 0x17629c85490285) (w 0x50e20e84930841 0x40a0a7c14f0f39 0x13ba030c061085a 0x73407f41cf8756)) (q (w 0x73606c86e481ff 0x6ae0d581cf09b1 0x1e520e7c0110ea5 0x3fe3a981cf01fe) (w 0x22520e9c52f0b51 0x18c1be40b98172 0xd4c00781a90676 0x3e1a5856707fe))) (q (q (w 0x3a057c0af0029 0x71c1cb400f88c2 0x3cc2a880fb015e 0x159c07387e3102e) (w 0x3e1a5800f01aa 0x2be1bb804304f1 0x2ba007c42f001d 0x8c01340af8092)) (q (w 0x12dc0078104804f 0x1a445b40d58816 0x1a601380030e4e 0x103c1ec800f0e4d) (w 0x1a603485c501aa 0x11bc00183810e4d 0x9e01380690f72 0x55a034c5e71391)))) (q (q (q (w 0xacc12c40d582c6 0x1ca4215888081e7 0x1cc400787270006 0x147a07dc6ed113e) (w 0x17dc0c7897709d6 0x1cc42c588b70a02 0x1c9c39480270046 0x120c24b4023801e)) (q (w 0xf2c1eb8142804f 0x195402583a110ba 0x3c39387230e5a 0x9c00d87330b16) (w 0xba417287330906 0x22dc281857d05ce 0x3ec01187330f72 0x6c2f880268037))) (q (q (w 0xc4390401b8046 0x120424b401b8036 0x8e00d87350bce 0x1ca400180370e61) (w 0x1c9c00d87350046 0x38c094401b801e 0xc394402380f2 0x1c9c01f8731004f)) (q (w 0x6c3958005001e 0x1c9c1f080268037 0x11bc0db4027801e 0x6e00d80270e62) (w 0x1cc2013c19b06fd 0x3c3938003007e 0x37423280ca8063 0xc4394801b083e))))))) (q (q (q (q (q (q (w 0x17c40b985b68037 0xde00887948063 0x1aa2025c1370dc1 0x14e40c381c50066) (w 0x1fbc0b281bb04ca 0x11cc1df403382be 0x1bda010c0210a06 0x1b4a03cc00f0006)) (q (w 0x107c4e587db0056 0x1be42e5846f084e 0xae172858b0006 0xae015800f0ded) (w 0x1c1201dc03b0035 0x6a015c02b0616 0x23bc4a740cb82ba 0x27142a585990116))) (q (q (w 0x22e2f8856108ce 0x1e2206ec1610399 0x135400040fb801e 0x4de0d1801a820b) (w 0x4e409a80890315 0x6ec4b382788287 0x15dc0b284890616 0xc370415d8126)) (q (w 0x24d20b1c6e30dce 0x101c02e830702fa 0x118407381991136 0x5ce2a3853902ca) (w 0x13543dc83130311 0x9bc00d846f02d6 0x5341bf880111c6 0x1740c880ab030e)))) (q (q (q (w 0x14e40b2817b00ce 0x5cc016857b01b6 0x1b3a02ec57d02ba 0x1be2012c0250006) (w 0x474050406780f2 0x22413680430262 0x1e4013826e80f3 0x94033813d02c6)) (q (w 0x5cc02e80e301a2 0x1762bf80dd0afa 0x51a021c0430141 0x43202ec05d004e) (w 0x1e63808027804e 0x17409e80270dcd 0x9e02e80dd00f2 0x314043807d0141))) (q (q (w 0x224070837f00be 0x25ac03e870e80f3 0x150c2a3818300b2 0x6f413782530066) (w 0x1aa2019c079028e 0xdfc0c3814500b6 0x4ec03c8033060e 0xe4a013c05d004e)) (q (w 0x4a429f84650796 0x2cc0a0807f02ae 0x7f40df86d3030e 0x65c2418139008e) (w 0xac019c16513e6 0x9c0a5870100ce 0x13e4018402b81ba 0x1bc019837f08ce))))) (q (q (q (q (w 0x37438080670056 0xe4a015c0270296 0x106a018c3390906 0x109c5028a1105c2) (w 0x65c24189f1083e 0x4fc01140338afa 0x1aa2023c14300be 0x25ac0c380230086)) (q (w 0x144023808700fa 0x10e0b2827904a6 0x24fc0958051024d 0x61c03d822501c2) (w 0x702023c30706fe 0x3840da807d12d6 0x50c0448043010e 0x10e02380230d52))) (q (q (w 0x2344ae807d010d 0x14202dc18700ee 0x344092405d84a6 0x174021806f821e) (w 0x10e373804700b6 0x39c01280890261 0x11e0378023024a 0x39c012811d0145)) (q (w 0x16e1298014804b 0xc35b815b080d 0x16c36783370676 0x2b4012812900fa) (w 0x8c02381130222 0x94093404780de 0xdfc03d82250252 0x8e011806f008e)))) (q (q (q (w 0x2344ae811f0261 0x9609f818706fe 0x44402d81af0671 0x384099837f021e) (w 0x11bc017808f07a6 0xc4447a87b90a02 0x2ac016858b0b56 0x112422b846508c2)) (q (w 0x10c0dc80250046 0x9c0a5802b027a 0xe02011c15d0066 0x151c1684025890e) (w 0x4b400c82790246 0x2541c0847d025e 0x39c0ad846102ca 0x4c418381868087))) (q (q (w 0x33c00c4047824a 0x39c23080470226 0x94021802b027a 0x9c0a5802302c6) (w 0x66019802b027a 0x2022011c44108e9 0x136c0ce4025886e 0xae15d81ca804f)) (q (w 0x482019c30103ed 0xd5c01040438b16 0x11e10e801a8043 0x6a02dc21f0035) (w 0x84c00d405d8442 0x1f6141801a80ef 0x6a03fc2290035 0x1cc00d4095842e)))))) (q (q (q (q (q (w 0x1d603a801a80e7 0x6a031c0630035 0x57c00d40a18512 0x2b60ba801a8147) (w 0x6a059c1790035 0x5dc00d406d80da 0x3860cf801a819f 0x60a00dc1a10035)) (q (w 0x6140b440e7830a 0x44e0c2816c821b 0x47615f814f013d 0x1ada018c33b0061) (w 0x2b4162411f801e 0x1f417b826f0646 0x4f406f8208815b 0x48601f86a881bf))) (q (q (w 0x47c01886cf0006 0x46c2d084468063 0x2fc156860a8237 0x17404a81c0823f) (w 0xd9c06786ea80bb 0x1d4216810712da 0x120c3c041078142 0x22604480e68253)) (q (w 0xdf2022c0450219 0x784090412b868e 0x4d409c810f0222 0x4b606581ac8243) (w 0x962097c249004d 0xeac0134131856e 0xba428288f48267 0x4ee0f78750826b)))) (q (q (q (w 0x5c00a80130061 0x5604680888027 0x1d4200bc4891431 0x2840844089862e) (w 0x7600e879e811b 0x4a050c08b0155 0x1a62f380690122 0x232047c08f0025)) (q (w 0x11241f0407580ea 0x4c40138152811b 0x1d621b80748123 0x16e03d805b014d) (w 0x176c04d81ff01cd 0x352024c5550092 0x106204dc159027e 0x1262ba839f0092))) (q (q (w 0x9a053c34307f1 0x3562d585a9089a 0x2582034c8b900d1 0xc2c03441098416) (w 0x1a624485770bce 0x1d42040c0810219 0x23c052410d8022 0xcc203fc07f1416)) (q (w 0x1b9a023c04700ee 0x20203bc71100fe 0x3e427980818012 0x20407c408f868e) (w 0x11c0564081868e 0x4a023c07d0afa 0x296213841f1422 0x1e22056c9af0eb5))))) (q (q (q (q (w 0x1c0404680c310d2 0xf82056c7af015a 0x2b6056813f88ce 0xc2c3de854d0091) (w 0x112024c42d0922 0x11609580f900d6 0x10b43e9819312a9 0x41c056406b878a)) (q (w 0x2844022870e820f 0x15f4056842d006a 0x1240564035820e 0x2b40358035020e) (w 0x5409c40358182 0x1ebc007817e802b 0x21c24c4049806a 0x2d4019400b8016))) (q (q (w 0xbdc11585ad0222 0x263414c870e80d7 0x1aa056c5fb0716 0x2b42d68321036a) (w 0xbdc2fd80410162 0xc1c4eb40418eb6 0x206c11985a880d7 0x11f402f40ad8b16)) (q (w 0x78c0ed81168163 0x43c00481270586 0xbec49f88d706e2 0x126402f807b044a) (w 0x14c30580de8013 0x16c05840538576 0x93202dc6e700ee 0x1814073864f0386)))) (q (q (q (w 0x44c02a826f00f2 0x14c37381df00b6 0x3a407580fd009a 0xc343d1877501ee) (w 0xba417280350f2a 0xaec380831b05ce 0xd63d880410092 0xc2029c71100b5)) (q (w 0x2202dc0991136 0x16c3c488690892 0xc34029811300f2 0x1c0401a813d0dce) (w 0x652004c0490082 0x1124004808709e6 0x1e402d878910d2 0x4f402981130dce))) (q (q (w 0xc340248701006a 0x3ea004c0690082 0x263808009018e 0x2200bc5eb002d) (w 0x11244a3403580ea 0x1ebc0a4843f0eb6 0x112020c009051e 0x21c01a896d0862)) (q (w 0x2421b87b10082 0x20c019816e806b 0x1e4c09181250a8e 0xd408181e9021e) (w 0x121c23288bd0bf6 0x1ec421b8041010e 0x25b2019c009051e 0x6cc08180510016)))))))) (q (q (q (q (q (q (w 0x240198071086e 0x2c01280088017 0xc406788f28013 0x18c018400b9136) (w 0x544009402580da 0x2601f80088067 0x1bd201ac2e7004d 0x7c3cf40418086)) (q (w 0x1160f78752803f 0x1e2a024c3790ec1 0x1e1c12740518276 0x1143cb40538b76) (w 0x16e0e9824a808b 0x6ac1d580bd0d89 0x22c3cb406389b2 0x1c607f879880db))) (q (q (w 0x74201ac3ab0069 0x1de30980b30386 0x36a03cc0690ebd 0xf600487a1007a) (w 0x1ee435685030045 0x8e20a865311ea 0x16a025c2a50095 0x1fa014c2bf0052)) (q (w 0x26bc3aa405b80e6 0x1ee034879880e7 0x7203fc00f0155 0x69400f401d800a) (w 0x7403f401f803a 0xa94028401d803e 0x2409f80450006 0x273404a809c803f)))) (q (q (q (w 0x237c18e40458be2 0x15c09e8211031a 0x2400f84d50096 0x12c001808a8097) (w 0x15fc0228113027e 0x2400e801f061a 0x74007878a803b 0x2e03e800a803f)) (q (w 0x120c022ca050149 0x2ac025c4270afa 0x7600e801f07e2 0x7e3a880470f01) (w 0x3c023c0690f19 0x7e063801e80a3 0x2e04c800b0ea5 0x1d4a02bc0730f1d))) (q (q (w 0x15c0028037806e 0x1d42002c0090afe 0x28b202bc0c3135e 0x26ac24c85fb083e) (w 0x141445b846f084e 0xa409880570046 0x8e004857f006e 0xdc01189af00f1)) (q (w 0x2a011c0090afe 0x74011801f0186 0xc0284005800a 0xc007810c8017) (w 0x1e42002c0050012 0x14c200fc757135e 0x244c494844908de 0xc3c280170f56))))) (q (q (q (q (w 0x240028757003e 0x3ac1ae4005803a 0x11c41ef82c7081e 0x2ec4fa40178712) (w 0x8e22489a4803f 0xde05d82bb1036 0x1e0c0d880bd00ed 0xc3408c80370092)) (q (w 0xaec40d809f0756 0x113a01bc0090006 0x195434586a5002e 0xc01b80f30052) (w 0xeac021830d0232 0x2415d881b013e 0xc447b803c802f 0x27d407280d3004a))) (q (q (w 0x102c0018047085e 0x7400280170012 0x8e05d8022802f 0x10ec06f805b0dc1) (w 0x8c02480ad017a 0xeac010830d0232 0xc15d881b013e 0xa401340218012)) (q (w 0x27c1d5813501e6 0x8601082bb1036 0xc011c01f008d 0x11bc08d40278012) (w 0x6c207801300ba 0x33c1fe835506c6 0xc40e4837d06f6 0x10bc04c80d3004a)))) (q (q (q (w 0x112429a814d13ea 0x9c085824b049e 0x2415d8003008e 0x7400280170042) (w 0x109c2be80448027 0x7c00bc7810252 0xca00dc013018e 0x34c50080250392)) (q (w 0x7e217846113ea 0xa4006804300a5 0x5a010c2bb0192 0x6c0098021003e) (w 0x42a00fc01d000a 0x860348799011a 0x14009801b003e 0x10c0484005803a))) (q (q (w 0x31c085844d0052 0x73a009c0170576 0x7400780130096 0xaec02040138012) (w 0x6e0148090802f 0x5e3d28029002d 0x14d416389e50159 0x18c05b812f01e2)) (q (w 0x10c1d58017017a 0x43415d881b12ee 0xc3c280490b16 0x14009800f0012) (w 0x31c0114005803a 0x26bc0384013800a 0x74009802100f2 0x2c0044013800a)))))) (q (q (q (q (q (w 0x19a002c0050026 0x1600280090096 0x2e4002400b80ea 0x18401c80068027) (w 0x1e002842b13fa 0x33406b89f10061 0x1b4003c005000e 0x2ec026883c802f)) (q (w 0x162c06a801b023a 0x113402180ed05ce 0x1e0415d881b0896 0x5c00580ef00ca) (w 0x1404287530f22 0x240098069005a 0xa3c0024017800e 0x5c00080130f16))) (q (q (w 0x11f4017401b8012 0x10dc500843f0102 0x16ac224897709d6 0x1e3400d82bb0b16) (w 0x5c000800b00d2 0x1c0098009000a 0x400880888003 0x60048013000e)) (q (w 0x45429f804f129d 0x15ec0fa80cd0f26 0x129c1b4868f0062 0x1354009800501b6) (w 0x1c000800b0012 0x454047802e8023 0x15ec0fa828b0152 0x44001868f0062)))) (q (q (q (w 0x1406d84a706d2 0x2426a80070026 0x1be2000c0010016 0x312002c00101ba) (w 0x28c070813703aa 0x27a003c001019e 0x55a004c81b0266 0x40ac400b8002)) (q (w 0x4e00081648023 0x59a00bc00102a9 0x40b8401b8002 0x7e0008180803b) (w 0x642010c001030d 0x40cd40238002 0x9e00081a6804b 0x71a014c0010371))) (q (q (w 0x407a402d8002 0xce0008092805f 0x34201bc001012d 0x40b040398002) (w 0x10600080d8807b 0x32a021c00101c5 0x403740458002 0x6600080188093)) (q (w 0xea026c0010145 0x4096403b8002 0x6000809a809f 0x151c02088990061) (w 0x12401840518a92 0x9c01c80308093 0x1c026804f0026 0x29a003c03b008a))))) (q (q (q (q (w 0x182c08f83dd089a 0x2018c717017e 0x2a01dc0130176 0x282005c01b0086) (w 0xc200dc00f0096 0x194c31b867b002e 0x6c08489330c9e 0x1ec26a8215124a)) (q (w 0x3c3c080190f2a 0xcc3c78765001a 0xfc003804b000a 0x81c1058034800b) (w 0xc7c04f831b1036 0xf414780ab0056 0x3c00886f7008e 0x12c00c80070026))) (q (q (w 0x1bec0828700801b 0x7a00dc0070066 0x4041bf80c500a2 0x4c00880410046) (w 0x3400d803d0d1e 0xa4055400d800a 0x70200dc00f0096 0x23bc017838700d6)) (q (w 0x151c13581b500b2 0x3c00885430a8a 0x148c27a805e803f 0x1ee447a846f0a02) (w 0x814108830f0dc2 0x5a011c00f000e 0x1c0c6818900aa 0xa60098278802f)))) (q (q (q (w 0x5ac014801f04dd 0x8c18e82e5002e 0x2432782b10c6e 0x85400d89330212) (w 0x1e0c3c4804709aa 0xcc00c800f0f0a 0x482004c007001a 0xb4477802f010e)) (q (w 0x5e008854504d6 0xd1c23280af0091 0xec12b40198026 0x21c00a812102c6) (w 0x12c019800f0032 0x56003801304f2 0x2e00980110015 0xe4373822511ad))) (q (q (w 0xb941bf80010e12 0x52000c0070026 0x21c09c400b8016 0x7401080f903fa) (w 0x5c00982790016 0x23bc043400b8002 0x9c012812103ba 0x4c008800b0002)) (q (w 0x3400480050006 0x13540444001807e 0x1d4a001c7550eb6 0x1601b80010096) (w 0x1c019800f0005 0xdc002840b0002 0x7e 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h15 h28 h44 h58 h59 h64 h75 h78 h79 h81 h91 h100 h112 h114 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u120 (R u114 (R u100 Z2685 100) 114) 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1169 85),Z2165,Z3319⟩,⟨(R u78 Z291 78),(R u91 Z1424 91),(R u112 Z2414 112),Z3641⟩,⟨(R (R Z612 u75 75) u80 80),(R u91 (R u79 Z1591 79) 91),Z2806,Z3937⟩,⟨(R u91 Z982 91),(R u37 Z1874 37),(R Z3099 u116 116),Z4114⟩⟩,⟨⟨(R u1 Z42 1),(R u120 Z1221 120),(R Z2222 u75 75),Z3417⟩,⟨(R (R Z401 u80 80) u104 104),(R Z1470 u157 157),(R u112 (R (R Z2487 u80 80) u104 104) 112),Z3746⟩,⟨(R u78 Z714 78),Z1643,(R u120 (R Z2907 u116 116) 120),Z4019⟩,⟨(R Z1038 u116 116),Z1905,(R u121 Z3150 121),Z4153⟩⟩,⟨⟨(R u1 Z104 1),Z1293,(R u37 Z2287 37),Z3500⟩,⟨Z469,(R Z1524 u14 14),(R (R Z2615 u59 59) u179 179),Z3811⟩,⟨(R (R (R Z800 u14 14) u15 15) u48 48),(R Z1734 u36 36),(R u121 Z2934 121),Z4043⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1972 37),Z3226,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u100 Z176 100),Z1339,(R u112 (R u78 Z2368 78) 112),Z3561⟩,⟨Z501,(R u78 Z1546 78),(R u37 (R u21 Z2720 21) 37),Z3907⟩,⟨Z926,(R u100 Z1797 100),(R u121 (R u114 Z2977 114) 121),Z4081⟩,⟨(R u85 Z1110 85),(R u57 Z2080 57),Z3294,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1188,Z2169,Z3323⟩,⟨(R u79 Z331 79),(R u91 Z1428 91),(R u112 (R u79 Z2418 79) 112),Z3649⟩,⟨(R (R Z616 u75 75) u80 80),(R u91 Z1597 91),(R Z2830 u56 56),Z3983⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1879 37),Z3105,Z4121⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1227 120),(R u112 Z2255 112),Z3427⟩,⟨Z406,(R u85 Z1488 85),(R (R u114 Z2588 114) u116 116),Z3753⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1657 u80 80),(R u120 (R (R Z2911 u104 104) u116 116) 120),Z4024⟩,⟨(R u21 Z1044 21),(R u37 Z1912 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4159⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2329,Z3506⟩,⟨Z479,(R u78 Z1532 78),(R (R Z2620 u59 59) u179 179),Z3820⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1751 100),(R u121 Z2938 121),Z4048⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1080 21)⟩⟩,⟨⟨Z181,(R u91 Z1372 91),(R u78 Z2373 78),Z3603⟩,⟨Z516,Z1562,(R u101 (R u85 Z2746 85) 101),Z3917⟩,⟨(R Z930 u81 81),(R u100 Z1801 100),(R u121 (R u114 Z2981 114) 121),Z4089⟩,⟨(R u21 Z1131 21),(R u121 Z2102 121),(R u120 Z3299 120),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1199,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u79 Z343 79),Z1432,(R u79 Z2427 79),Z3665⟩,⟨(R u79 (R u78 Z647 78) 79),Z1609,(R u120 Z2840 120),Z3995⟩,⟨Z1016,(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),Z4127⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R u100 Z2263 100),Z3475⟩,⟨(R u1 Z420 1),Z1500,(R u114 Z2592 114),Z3757⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57),Z4031⟩,⟨(R u21 Z1050 21),(R u101 Z1938 101),Z3205,Z4166⟩⟩,⟨⟨Z149,Z1325,(R (R Z2353 u14 14) u48 48),Z3522⟩,⟨(R u78 Z491 78),(R u78 Z1538 78),(R Z2644 u116 116),Z3866⟩,⟨Z897,(R u114 Z1757 114),(R u121 Z2942 121),Z4068⟩,⟨(R Z1102 u150 150),(R u101 Z2000 101),Z3258,(R Z1102 u150 150)⟩⟩,⟨⟨(R u100 Z185 100),(R u91 Z1389 91),Z2394,Z3610⟩,⟨Z566,(R u79 Z1582 79),(R u120 (R u114 Z2790 114) 120),Z3925⟩,⟨(R Z957 u27 27),(R u100 Z1859 100),(R u121 (R u91 Z3029 91) 121),Z4093⟩,⟨(R u21 Z1143 21),Z2117,(R u120 (R u112 Z3304 112) 120),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1217 120),(R Z2218 u75 75),Z3380⟩,⟨(R Z375 u136 136),Z1447,(R u112 (R (R Z2483 u80 80) u104 104) 112),Z3691⟩,⟨(R u79 Z656 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2858,Z4011⟩,⟨Z1026,(R u101 Z1895 101),(R u121 Z3137 121),Z4132⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1271 121),(R u100 Z2269 100),Z3493⟩,⟨(R Z455 u75 75),Z1511,Z2606,Z3773⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u101 (R u65 Z1698 65) 101),(R u121 Z2930 121),Z4036⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),Z3209,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z163 u36 36),Z1335,(R u78 Z2362 78),Z3555⟩,⟨(R u78 Z497 78),(R u78 Z1542 78),Z2700,Z3901⟩,⟨(R u114 Z922 114),Z1785,(R u121 Z2973 121),Z4074⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),Z3262,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u91 (R Z1393 u75 75) 91),(R u112 Z2409 112),Z3633⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 Z1586 91),(R u120 Z2794 120),Z3930⟩,⟨(R u91 Z971 91),(R (R u100 Z1868 100) u116 116),(R u121 Z3039 121),Z4099⟩,⟨(R u85 Z1159 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3308 120),(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1171 85),Z2166,Z3320⟩,⟨(R u78 Z293 78),(R u91 Z1425 91),(R u112 (R u79 Z2415 79) 112),Z3642⟩,⟨(R (R Z613 u75 75) u80 80),(R u91 Z1592 91),Z2823,Z3938⟩,⟨(R Z985 u81 81),(R u37 Z1875 37),(R Z3100 u116 116),Z4117⟩⟩,⟨⟨(R u1 Z43 1),(R u120 Z1223 120),(R u100 Z2251 100),Z3422⟩,⟨(R (R Z403 u80 80) u104 104),(R u85 Z1475 85),Z2488,Z3747⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1653 u80 80),(R u120 (R (R Z2908 u104 104) u116 116) 120),Z4020⟩,⟨(R Z1039 u116 116),(R u37 Z1906 37),Z3158,Z4156⟩⟩,⟨⟨(R u65 Z117 65),Z1294,(R u37 Z2290 37),Z3501⟩,⟨Z473,Z1527,(R (R Z2616 u59 59) u179 179),Z3813⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R (R Z1735 u36 36) u50 50),(R u121 Z2935 121),Z4044⟩,⟨Z1076,(R u37 Z1974 37),Z3227,Z1076⟩⟩,⟨⟨(R u100 Z177 100),Z1340,(R u112 Z2369 112),Z3598⟩,⟨(R u78 Z502 78),Z1548,(R u101 (R u85 Z2736 85) 101),Z3908⟩,⟨(R u114 Z927 114),(R u100 Z1798 100),(R u121 Z2978 121),Z4082⟩,⟨(R u85 Z1111 85),(R u121 Z2093 121),(R u112 Z3296 112),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1193,Z2170,Z3325⟩,⟨Z332,(R u91 Z1429 91),(R u79 Z2421 79),Z3651⟩,⟨(R Z617 u80 80),(R u91 (R u79 Z1598 79) 91),(R u120 Z2837 120),Z3987⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1880 37),(R u57 Z3106 57),Z4122⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1228 120),(R u112 Z2256 112),Z3428⟩,⟨(R u1 Z408 1),(R u85 Z1490 85),(R (R u114 Z2589 114) u116 116),Z3754⟩,⟨(R u79 Z764 79),(R Z1658 u80 80),(R u57 Z2923 57),Z4027⟩,⟨(R u21 Z1046 21),(R u37 Z1913 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4160⟩⟩,⟨⟨(R Z139 u75 75),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2335,Z3517⟩,⟨(R Z480 u14 14),Z1533,Z2639,Z3821⟩,⟨(R u21 (R u1 Z849 1) 21),(R u114 (R u100 Z1752 100) 114),(R u121 Z2939 121),Z4049⟩,⟨(R u21 Z1081 21),(R u101 Z1997 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z182 100),(R u91 Z1374 91),(R u78 Z2374 78),Z3606⟩,⟨Z521,(R (R Z1574 u15 15) u27 27),Z2753,Z3920⟩,⟨Z936,Z1811,(R u121 Z2982 121),Z4090⟩,⟨(R u21 Z1133 21),(R u121 Z2106 121),(R u112 Z3300 112),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1213,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u79 Z346 79),Z1434,(R u112 Z2467 112),Z3666⟩,⟨(R u79 (R u78 Z648 78) 79),Z1614,(R u120 Z2841 120),Z3997⟩,⟨Z1020,(R u101 Z1889 101),(R u57 Z3118 57),Z4128⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),(R u100 Z2264 100),Z3488⟩,⟨(R u65 Z437 65),Z1501,(R (R u114 Z2593 114) u116 116),Z3765⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57),Z4032⟩,⟨(R u21 Z1052 21),(R Z1957 u104 104),Z3206,Z4167⟩⟩,⟨⟨Z152,Z1326,(R u112 Z2356 112),Z3524⟩,⟨(R u78 Z492 78),Z1539,(R Z2645 u116 116),Z3868⟩,⟨(R Z906 u50 50),(R u114 Z1758 114),(R u121 Z2943 121),Z4069⟩,⟨(R u85 Z1103 85),(R Z2009 u104 104),Z3259,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u91 (R Z1390 u75 75) 91),Z2399,Z3612⟩,⟨Z567,Z1583,(R u120 (R u114 Z2791 114) 120),Z3926⟩,⟨(R Z962 u27 27),(R (R (R u100 Z1865 100) u104 104) u116 116),(R u121 Z3036 121),Z4094⟩,⟨(R u21 Z1144 21),Z2135,(R u120 Z3305 120),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1218 120),(R Z2219 u75 75),Z3382⟩,⟨(R Z377 u136 136),(R u21 Z1449 21),(R u112 (R Z2484 u80 80) 112),Z3742⟩,⟨(R u79 Z660 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2887 120),Z4013⟩,⟨Z1027,(R u101 Z1896 101),(R u121 Z3138 121),Z4148⟩⟩,⟨⟨(R u1 Z92 1),(R u121 (R u91 Z1274 91) 121),Z2276,Z3495⟩,⟨Z459,Z1513,Z2607,Z3793⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 (R u65 Z1703 65) 101),(R u121 Z2931 121),Z4037⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),Z3210,(R u85 Z1064 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1336,(R u78 Z2365 78),Z3557⟩,⟨(R u78 Z498 78),(R u78 Z1543 78),(R u37 (R u21 Z2710 21) 37),Z3903⟩,⟨Z923,(R Z1787 u36 36),(R u121 (R u114 Z2974 114) 121),Z4076⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),Z3263,(R u85 Z1107 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u91 Z1421 91),(R u112 Z2411 112),Z3635⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1587 79),(R u120 Z2795 120),Z3933⟩,⟨Z972,(R (R (R u100 Z1869 100) u104 104) u116 116),(R u121 (R u91 Z3040 91) 121),Z4100⟩,⟨(R u85 Z1166 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 (R u112 Z3310 112) 120),(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1182,Z2167,Z3321⟩,⟨(R Z296 u69 69),(R u91 Z1426 91),(R u112 Z2416 112),Z3645⟩,⟨(R (R Z614 u75 75) u80 80),(R u79 Z1595 79),Z2824,Z3939⟩,⟨Z989,(R u37 Z1876 37),Z3101,Z4118⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1224 120),Z2252,Z3424⟩,⟨(R (R Z404 u80 80) u104 104),(R u85 Z1481 85),(R Z2511 u50 50),Z3749⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1655 u80 80),(R u120 (R Z2909 u104 104) 120),Z4021⟩,⟨(R Z1040 u116 116),(R u37 Z1910 37),Z3168,Z4157⟩⟩,⟨⟨(R u65 Z118 65),Z1296,(R u101 Z2320 101),Z3503⟩,⟨Z474,(R u78 Z1529 78),(R (R Z2618 u59 59) u179 179),Z3816⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1749 100),(R u121 Z2936 121),Z4045⟩,⟨(R u21 Z1077 21),(R Z1983 u167 167),Z3231,(R u21 Z1077 21)⟩⟩,⟨⟨Z178,(R u91 Z1368 91),(R u112 (R u78 Z2370 78) 112),Z3601⟩,⟨(R u78 Z503 78),Z1553,(R u101 (R u85 Z2742 85) 101),Z3913⟩,⟨(R u114 Z928 114),(R u100 Z1799 100),(R u121 Z2979 121),Z4083⟩,⟨(R u85 Z1112 85),(R u121 Z2096 121),Z3297,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1194,Z2188,Z3326⟩,⟨(R u79 Z334 79),(R u91 Z1430 91),(R u79 Z2424 79),Z3661⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1606,(R u120 Z2838 120),Z3989⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1882 37),(R u57 Z3111 57),Z4123⟩⟩,⟨⟨(R u65 Z65 65),Z1229,(R u100 Z2258 100),Z3441⟩,⟨(R u1 Z414 1),(R u85 Z1493 85),(R (R u114 Z2590 114) u116 116),Z3755⟩,⟨(R u79 Z765 79),Z1659,(R u57 Z2924 57),Z4028⟩,⟨(R u21 Z1048 21),(R u101 Z1936 101),(R (R Z3183 u58 58) u190 190),Z4161⟩⟩,⟨⟨Z141,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2346,Z3519⟩,⟨(R u78 Z486 78),(R u78 Z1536 78),(R Z2641 u116 116),Z3823⟩,⟨Z883,(R u100 Z1753 100),(R u121 Z2940 121),Z4065⟩,⟨(R u21 Z1083 21),(R u101 Z1998 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u91 Z1385 91),(R u78 Z2375 78),Z3608⟩,⟨(R (R Z533 u15 15) u27 27),(R (R Z1579 u15 15) u27 27),(R (R Z2774 u50 50) u56 56),Z3922⟩,⟨Z943,Z1817,(R u121 Z3026 121),Z4091⟩,⟨(R u21 Z1140 21),(R u121 Z2109 121),(R u120 Z3301 120),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3359⟩,⟨(R Z349 u69 69),Z1437,(R u112 Z2473 112),Z3668⟩,⟨(R u78 Z651 78),Z1620,(R u120 Z2842 120),Z4003⟩,⟨Z1021,(R u101 Z1890 101),Z3129,Z4130⟩⟩,⟨⟨(R u65 Z71 65),(R Z1256 u27 27),(R u112 (R u100 Z2266 100) 112),Z3489⟩,⟨(R u65 Z441 65),Z1504,Z2594,Z3767⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57),Z4033⟩,⟨(R u21 Z1057 21),Z1958,Z3207,(R u21 Z1057 21)⟩⟩,⟨⟨Z155,Z1328,(R u112 Z2358 112),Z3525⟩,⟨Z495,(R u78 Z1540 78),Z2656,Z3872⟩,⟨(R Z908 u50 50),Z1765,(R u121 Z2944 121),Z4072⟩,⟨(R u85 Z1104 85),(R (R (R Z2032 u36 36) u48 48) u56 56),Z3260,(R u85 Z1104 85)⟩⟩,⟨⟨(R u100 Z187 100),(R u91 (R Z1391 u75 75) 91),(R (R Z2404 u15 15) u48 48),Z3613⟩,⟨Z576,(R u91 Z1584 91),(R u120 (R u114 Z2792 114) 120),Z3927⟩,⟨(R u91 Z967 91),(R (R u100 Z1866 100) u104 104),(R u121 Z3037 121),Z4097⟩,⟨(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u112 Z3306 112),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1219,(R Z2220 u75 75),Z3384⟩,⟨Z382,(R u21 Z1452 21),(R u112 (R (R Z2485 u80 80) u104 104) 112),Z3743⟩,⟨(R u78 Z702 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2889 120),Z4015⟩,⟨Z1036,(R u101 Z1898 101),(R u121 Z3143 121),Z4149⟩⟩,⟨⟨(R u1 Z102 1),(R u121 (R u91 Z1277 91) 121),(R u37 Z2278 37),Z3496⟩,⟨Z462,Z1515,Z2610,Z3794⟩,⟨Z794,Z1712,(R u121 Z2932 121),Z4039⟩,⟨(R u85 Z1068 85),(R u37 Z1970 37),Z3211,(R u85 Z1068 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1337,(R u112 Z2366 112),Z3559⟩,⟨Z499,Z1544,(R u37 (R u21 Z2716 21) 37),Z3904⟩,⟨(R u114 Z924 114),(R Z1788 u36 36),(R u121 Z2975 121),Z4077⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),(R u120 Z3292 120),(R u85 Z1108 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u91 Z1422 91),(R u112 (R u79 Z2412 79) 112),Z3637⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1588,(R u114 Z2796 114),Z3934⟩,⟨(R u91 Z979 91),(R (R (R u100 Z1870 100) u104 104) u116 116),(R u121 (R u91 Z3041 91) 121),Z4101⟩,⟨(R u85 Z1167 85),Z2152,Z3317,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1187,Z2168,Z3322⟩,⟨(R (R Z326 u5 5) u15 15),(R u91 Z1427 91),(R u112 (R u79 Z2417 79) 112),Z3647⟩,⟨(R Z615 u75 75),(R u91 (R u79 Z1596 79) 91),(R Z2829 u56 56),Z3981⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1878 37),(R Z3102 u116 116),Z4119⟩⟩,⟨⟨(R u1 Z45 1),(R u120 Z1226 120),(R u112 (R u100 Z2254 100) 112),Z3425⟩,⟨(R (R Z405 u80 80) u104 104),(R u85 Z1487 85),(R u121 (R u114 Z2516 114) 121),Z3752⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1656 u80 80),(R u120 (R (R Z2910 u104 104) u116 116) 120),Z4023⟩,⟨(R Z1041 u116 116),(R u37 Z1911 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4158⟩⟩,⟨⟨(R u65 Z126 65),Z1305,Z2325,Z3505⟩,⟨Z475,Z1530,(R (R Z2619 u59 59) u179 179),Z3817⟩,⟨(R u21 (R u1 Z842 1) 21),(R u114 (R u100 Z1750 100) 114),(R u121 Z2937 121),Z4047⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u91 Z1369 91),(R u112 (R u78 Z2371 78) 112),Z3602⟩,⟨(R u78 Z504 78),Z1557,(R u101 (R u85 Z2745 85) 101),Z3915⟩,⟨(R u114 Z929 114),(R u100 Z1800 100),(R u121 (R u114 Z2980 114) 121),Z4084⟩,⟨(R u21 Z1130 21),(R u121 Z2100 121),(R u120 (R u112 Z3298 112) 120),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1196,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u79 Z335 79),Z1431,(R u79 Z2426 79),Z3663⟩,⟨(R u79 (R u78 Z645 78) 79),Z1608,(R u120 Z2839 120),Z3990⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1885 37),(R u57 Z3112 57),Z4126⟩⟩,⟨⟨(R u65 Z67 65),Z1235,(R u112 (R u100 Z2260 100) 112),Z3473⟩,⟨(R u1 Z417 1),Z1496,(R (R u114 Z2591 114) u116 116),Z3756⟩,⟨(R u79 Z770 79),(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z4029⟩,⟨(R u21 Z1049 21),(R u101 Z1937 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4165⟩⟩,⟨⟨Z147,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2351 u14 14) u48 48),Z3521⟩,⟨Z488,Z1537,(R Z2642 u116 116),Z3854⟩,⟨Z894,(R u114 (R u100 Z1754 100) 114),(R u121 Z2941 121),Z4066⟩,⟨(R u21 Z1085 21),(R u101 Z1999 101),Z3257,(R u21 Z1085 21)⟩⟩,⟨⟨Z184,(R u91 (R Z1388 u75 75) 91),Z2382,Z3609⟩,⟨Z565,(R u91 Z1580 91),(R (R Z2776 u50 50) u56 56),Z3923⟩,⟨Z946,(R u100 Z1848 100),(R u121 Z3028 121),Z4092⟩,⟨(R u21 Z1142 21),Z2112,Z3303,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1215 120),Z2217,Z3372⟩,⟨(R Z374 u136 136),Z1446,(R u112 (R Z2482 u104 104) 112),Z3670⟩,⟨(R u78 Z654 78),(R (R Z1627 u28 28) u160 160),Z2849,Z4006⟩,⟨Z1023,(R u101 Z1894 101),(R u121 Z3132 121),Z4131⟩⟩,⟨⟨Z88,(R u121 (R u91 Z1265 91) 121),(R u112 (R u100 Z2267 100) 112),Z3491⟩,⟨(R u65 Z450 65),Z1507,Z2600,Z3769⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 (R u65 Z1692 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4035⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z3208,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z158,Z1331,(R u112 (R u78 Z2359 78) 112),Z3553⟩,⟨(R u78 Z496 78),Z1541,(R (R (R Z2670 u36 36) u50 50) u56 56),Z3900⟩,⟨Z920,Z1782,(R u121 Z2945 121),Z4073⟩,⟨(R u85 Z1105 85),Z2064,Z3261,(R u85 Z1105 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u91 (R Z1392 u75 75) 91),(R (R Z2406 u15 15) u48 48),Z3632⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u91 (R u79 Z1585 79) 91),(R u120 Z2793 120),Z3929⟩,⟨(R u91 Z970 91),(R (R (R u100 Z1867 100) u104 104) u116 116),(R u121 (R u91 Z3038 91) 121),Z4098⟩,⟨(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 (R u112 Z3307 112) 120),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1220,(R Z2221 u75 75),Z3412⟩,⟨Z385,(R u21 Z1458 21),(R u112 (R (R Z2486 u80 80) u104 104) 112),Z3745⟩,⟨(R u78 Z705 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 (R (R Z2906 u104 104) u116 116) 120),Z4017⟩,⟨(R Z1037 u116 116),(R u101 (R Z1904 u69 69) 101),(R u121 Z3144 121),Z4152⟩⟩,⟨⟨(R u1 Z103 1),Z1288,(R u37 Z2284 37),Z3498⟩,⟨Z463,Z1518,Z2613,Z3810⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),Z1730,(R u121 Z2933 121),Z4040⟩,⟨(R u85 Z1073 85),(R u37 Z1971 37),Z3225,(R u85 Z1073 85)⟩⟩,⟨⟨Z175,Z1338,(R u112 Z2367 112),Z3560⟩,⟨Z500,(R u78 Z1545 78),(R u37 (R u21 Z2719 21) 37),Z3905⟩,⟨(R u114 Z925 114),(R u100 Z1796 100),(R u121 Z2976 121),Z4078⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),(R u112 Z3293 112),(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z290 78),(R u91 Z1423 91),(R u112 Z2413 112),Z3639⟩,⟨Z605,(R u79 Z1589 79),(R u114 Z2797 114),Z3935⟩,⟨(R u91 Z980 91),(R u37 Z1873 37),Z3052,Z4102⟩,⟨(R u85 Z1168 85),Z2164,Z3318,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
