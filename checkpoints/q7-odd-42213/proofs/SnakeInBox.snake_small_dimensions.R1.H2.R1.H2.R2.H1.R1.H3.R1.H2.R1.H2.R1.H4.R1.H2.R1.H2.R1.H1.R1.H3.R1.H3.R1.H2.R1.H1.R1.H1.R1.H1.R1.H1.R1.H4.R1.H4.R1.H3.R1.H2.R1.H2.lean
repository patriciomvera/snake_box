import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s2533913 : Store4 := (node (node (node (node (node (lf 57349) (lf 3557187603) (lf 1810525) (lf 3178801)) (node (lf 46732801122323) (lf 17114341567) (lf 9445746397716005126304) (lf 123155772080156)) (node (lf 1335331) (lf 468418346611163204) (lf 15906480301) (lf 12885778496)) (node (lf 1925293) (lf 53331750412305) (lf 1040507) (lf 1925293))) (node (node (lf 13221568645) (lf 1098981675319574692) (lf 121510733455517) (lf 3293515)) (node (lf 117110136283269) (lf 869299194305052832) (lf 61029808136231) (lf 13423108168)) (node (lf 11611218085) (lf 12175328519692063703106) (lf 16040927441) (lf 16643981379)) (node (lf 11611185293) (lf 14027399313) (lf 69826438225983) (lf 11611185293))) (node (node (lf 9731907717) (lf 4094124085) (lf 6510338135) (lf 3211631)) (node (lf 6936696433977169445004) (lf 46734412161093) (lf 57731273269289) (lf 98967321215016)) (node (lf 15503581351) (lf 7315497029) (lf 1153051262549885104) (lf 15772319828)) (node (lf 11745419407) (lf 50583239688212) (lf 17249018081) (lf 11745419407))) (node (node (lf 5301739535) (lf 106115557138589) (lf 1843297) (lf 9664380944)) (node (lf 6510092321) (lf 47834058006599) (lf 16712016041) (lf 109963242962996)) (node (lf 792726454291169416) (lf 5302181903) (lf 1859763) (lf 136354877866086)) (node (lf 11879702697) (lf 14564368585) (lf 3326235) (lf 11879702697)))) (node (node (node (lf 9518817198302440767492) (lf 1532083) (lf 6241869853) (lf 3195197)) (node (lf 46732801122309) (lf 1144019871287689390) (lf 13060772241828601151522) (lf 136349911810076)) (node (lf 811043) (lf 119311039013063) (lf 13503516619794991923246) (lf 13422362691)) (node (lf 1053944579064430754) (lf 12396576851988690042896) (lf 8523833403) (lf 1053944579064430754))) (node (node (lf 13221666949) (lf 1098981675319459988) (lf 121510330736797) (lf 3293521)) (node (lf 1777825) (lf 1153027620231053472) (lf 495453140528185382) (lf 1335382)) (node (lf 12148121765) (lf 1925325) (lf 16040730801) (lf 116561655005256)) (node (lf 8707709976289488437388) (lf 5839167571) (lf 69826371108926) (lf 8707709976289488437388))) (node (node (lf 110512261111941) (lf 4362575925) (lf 69825364451415) (lf 3342703)) (node (lf 8117414157133615890572) (lf 11953868503918561476612) (lf 15638257865) (lf 109962437656616)) (node (lf 22542605918217) (lf 14832738501) (lf 811091) (lf 15435874390)) (node (lf 1450033) (lf 9002984002601856041108) (lf 3162371) (lf 1450033))) (node (node (lf 44533509398537) (lf 851282596235411612) (lf 53332622835744) (lf 15771762704)) (node (lf 53330676293649) (lf 56629748359175) (lf 909419) (lf 126455917625396)) (node (lf 1044931881915957384) (lf 14027448519) (lf 16712114389) (lf 17046683755)) (node (lf 97318390276241) (lf 16711950553) (lf 3227941) (lf 97318390276241)))) (node (node (node (lf 1089541) (lf 29140480991253) (lf 53332555702301) (lf 3293509)) (node (lf 12147990677) (lf 35738289143856) (lf 1099008067021586596) (lf 12080021539)) (node (lf 1859747) (lf 8560262142083443769540) (lf 16040911023) (lf 704579)) (node (lf 7315267629) (lf 15101206735) (lf 8255283293) (lf 7315267629))) (node (node (lf 4765048839) (lf 4501284810151336230938) (lf 995415378645057692) (lf 3162467)) (node (lf 3959660571) (lf 581699) (lf 1071984270166999238) (lf 15436374118)) (node (lf 25841275035655) (lf 1794243) (lf 17248886993) (lf 13422649416)) (node (lf 7449485359) (lf 14698586323) (lf 1153061708313116862) (lf 7449485359))) (node (node (lf 13490266249) (lf 4094074925) (lf 6376054863) (lf 85771570872336)) (node (lf 34087008157710) (lf 14295834821) (lf 15638257833) (lf 126455112319016)) (node (lf 468396903785332744) (lf 8707854109071898083468) (lf 2056437) (lf 17046683734)) (node (lf 35737416605737) (lf 51682885648454) (lf 3293443) (lf 35737416605737))) (node (node (lf 7674638256168252850316) (lf 4362592303) (lf 123710025179345) (lf 10940022812)) (node (lf 15100813469) (lf 98531217785703672605851654) (lf 1958123) (lf 139650057355316)) (node (lf 483373) (lf 14966972615) (lf 16443416757) (lf 483373)) (node (lf 11879686289) (lf 6376104027) (lf 3227943) (lf 11879686289)))) (node (node (node (lf 4630683653) (lf 29140413874196) (lf 6241755165) (lf 3342663)) (node (lf 14295670933) (lf 141300197744829) (lf 1099008067021340836) (lf 1597475)) (node (lf 10773096719422698307588) (lf 8560262142083443769480) (lf 140203773452463) (lf 15436636262)) (node (lf 11879686309) (lf 15101206733) (lf 8188035132) (lf 11879686309))) (node (node (lf 40133315338245) (lf 16845873339) (lf 69825498701915) (lf 3178861)) (node (lf 1286173) (lf 1630403) (lf 1071983720075411622) (lf 16643981347)) (node (lf 10847144907794593103878) (lf 5436448837) (lf 1153052362330144944) (lf 14227783764)) (node (lf 11879702695) (lf 50583239802948) (lf 141304358969537) (lf 11879702695))) (node (node (lf 112710479126669) (lf 106115557187765) (lf 140202833862875) (lf 105562780467216)) (node (lf 4362346525) (lf 117111747289221) (lf 1908905) (lf 139649252048936)) (node (lf 92919941079177) (lf 7449747535) (lf 2056419) (lf 136354475212896)) (node (lf 11215841098488869093392) (lf 123709622493385) (lf 3326217) (lf 11215841098488869093392))) (node (node (lf 5570207763) (lf 8523341871) (lf 123709890896033) (lf 13087506460)) (node (lf 12953329809) (lf 126457663250626) (lf 7315497005) (lf 116561118134336)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 140754200461528) (lf 10994736881380318609442)) (node (lf 12953460881) (lf 16846135515) (lf 3195179) (lf 12953460881))))) (node (node (node (node (lf 286725) (lf 11289668610479358230546) (lf 6510321755) (lf 3260721)) (node (lf 29139004465157) (lf 140200686117039) (lf 9445746397715736690848) (lf 126454307012636)) (node (lf 303139) (lf 468414498119122952) (lf 1957999) (lf 15772155968)) (node (lf 1532079) (lf 53331750395977) (lf 1007707) (lf 1532079))) (node (node (lf 11074117765) (lf 1098981675319574676) (lf 123709890928845) (lf 3342667)) (node (lf 1319061) (lf 1153027620231151792) (lf 495453140528414790) (lf 14227767331)) (node (lf 99517145063557) (lf 1695949) (lf 16040927409) (lf 16644595832)) (node (lf 15906218149) (lf 15101206673) (lf 69827176546398) (lf 15906218149))) (node (node (lf 92918464454789) (lf 4094124061) (lf 69825498701903) (lf 3244399)) (node (lf 8117288054694580748428) (lf 42336097181701) (lf 66527500509225) (lf 105564391079976)) (node (lf 1035923583082487970) (lf 7315628109) (lf 1007715) (lf 136353669906516)) (node (lf 16040452263) (lf 9003002018649834406084) (lf 17249018049) (lf 16040452263))) (node (node (lf 13825851535) (lf 106115557073053) (lf 53332690051153) (lf 123154966773776)) (node (lf 35736342732817) (lf 56630151028807) (lf 15638012073) (lf 116560312827956)) (node (lf 1044931881915957412) (lf 7449862223) (lf 1728691) (lf 139653412798566)) (node (lf 106114751783057) (lf 16711885013) (lf 3326241) (lf 106114751783057)))) (node (node (node (lf 1335429) (lf 1482805) (lf 6510321749) (lf 3350935)) (node (lf 10182836931262867980292) (lf 1581121) (lf 1892579) (lf 139648446742556)) (node (lf 1351843) (lf 119310502125705) (lf 13503584176538449985582) (lf 13423370312)) (node (lf 1417261) (lf 12396644407632502292496) (lf 17114816731) (lf 1417261))) (node (node (lf 13221798021) (lf 1564839) (lf 1008927827197329612) (lf 3178845)) (node (lf 1777801) (lf 1153027620096835744) (lf 131407277777063) (lf 15033172003)) (node (lf 12148056197) (lf 1695939) (lf 17248919785) (lf 13422477384)) (node (lf 1433647) (lf 6107603027) (lf 1153061709118554334) (lf 1433647))) (node (node (lf 11342585993) (lf 4362575917) (lf 6376087639) (lf 3252619)) (node (lf 4228128795) (lf 117111747322053) (lf 15638257833) (lf 116559507521576)) (node (lf 26940786663433) (lf 15906480325) (lf 811059) (lf 876630)) (node (lf 35737416622121) (lf 9003002017000365523092) (lf 3187075) (lf 35737416622121))) (node (node (lf 2951623176328392572936) (lf 1564735) (lf 53332488618016) (lf 136349106503696)) (node (lf 10625756967207516209168) (lf 56630687948871) (lf 876643) (lf 12080472116)) (node (lf 1044931881915941000) (lf 14966989007) (lf 16712114357) (lf 17047576702)) (node (lf 11879686313) (lf 16711885001) (lf 3260709) (lf 11879686313)))) (node (node (node (lf 1409359877) (lf 33538661720085) (lf 6510321693) (lf 3342661)) (node (lf 14295474325) (lf 35738289143840) (lf 1062977070576468132) (lf 12080930868)) (node (lf 1351717) (lf 7969930299079227113608) (lf 17114718415) (lf 1597526)) (node (lf 4094009381) (lf 14027448465) (lf 8255152189) (lf 4094009381))) (node (node (lf 1122313) (lf 12819341499) (lf 1008927826794610844) (lf 3195235)) (node (lf 6107144219) (lf 680003) (lf 1071984270166999206) (lf 1925155)) (node (lf 56628003282983) (lf 1925339) (lf 17248886961) (lf 15772221512)) (node (lf 4228243495) (lf 119860996235458) (lf 1148555359906676926) (lf 4228243495))) (node (node (lf 15944059559941) (lf 4094074909) (lf 8523604055) (lf 10939924496)) (node (lf 51681207517198) (lf 117111478853765) (lf 128108608430249) (lf 11275165736)) (node (lf 468400752277372936) (lf 1695823) (lf 2007267) (lf 126458870415456)) (node (lf 26941055115281) (lf 6308946002) (lf 3326211) (lf 26941055115281))) (node (node (lf 7674638256168252850312) (lf 69823350956079) (lf 141302345490649) (lf 92369446043676)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 1925347) (lf 12885450816)) (node (lf 385059) (lf 16040714439) (lf 2039929) (lf 385059)) (node (lf 106114751733905) (lf 6376087635) (lf 3309863) (lf 106114751733905)))) (node (node (node (lf 4630814725) (lf 270245118056103956) (lf 105180088500219139439820828) (lf 3162443)) (node (lf 99516339626117) (lf 106115557105825) (lf 1892455) (lf 1335363)) (node (lf 10773132750418740527108) (lf 8560262142083443753096) (lf 16040960233) (lf 1925187)) (node (lf 12685025453) (lf 123709085556881) (lf 67077457805372) (lf 12685025453))) (node (node (lf 40134925950981) (lf 12819325083) (lf 6510338139) (lf 3244397)) (node (lf 33537319477275) (lf 1728707) (lf 1908841) (lf 16644333688)) (node (lf 11745435815) (lf 6241787981) (lf 1071986469257216176) (lf 123159530176596)) (node (lf 12819243183) (lf 50583239802900) (lf 17249067233) (lf 12819243183))) (node (node (lf 112710479093893) (lf 106115557187741) (lf 140202833862863) (lf 13087408144)) (node (lf 6509830173) (lf 14295801989) (lf 16712016073) (lf 105565196386356)) (node (lf 128104447402149) (lf 5436465167) (lf 2056403) (lf 139653010145376)) (node (lf 11215908654132681342992) (lf 136904298930389) (lf 3178773) (lf 11215908654132681342992))) (node (node (lf 1220629) (lf 12953575611) (lf 9445746397716005191888) (lf 109961632350236)) (node (lf 15100813457) (lf 1646665) (lf 1639370194860736556) (lf 12885606464)) (node (lf 1433773) (lf 1712209) (lf 136905574121688) (lf 1433773)) (node (lf 7084346957107568115856) (lf 14832853147) (lf 3244331) (lf 7084346957107568115856))))) (node (node (node (node (lf 155655) (lf 1482931) (lf 53332555816989) (lf 3309875)) (node (lf 46731190509573) (lf 17114325179) (lf 9445746396616225063072) (lf 10469859356)) (node (lf 319523) (lf 468418346611163144) (lf 69826438291535) (lf 136352327729216)) (node (lf 1925295) (lf 44535388905489) (lf 1007675) (lf 1925295))) (node (node (lf 13221601413) (lf 1098977826827436180) (lf 123709890928797) (lf 3178833)) (node (lf 1777813) (lf 1153027620231151776) (lf 495453140528414758) (lf 14228414548)) (node (lf 12148088997) (lf 1679555) (lf 17248936145) (lf 17046683715)) (node (lf 12684992653) (lf 8265082710607389065360) (lf 69827176546366) (lf 12684992653))) (node (node (lf 11342520453) (lf 35738221977645) (lf 6510338127) (lf 3285391)) (node (lf 8117414157133615939732) (lf 46734143692805) (lf 1908967) (lf 11274838056)) (node (lf 1384489) (lf 14832771277) (lf 1007699) (lf 139652204838996)) (node (lf 16040583343) (lf 8117540287063797563540) (lf 141303956119745) (lf 16040583343))) (node (node (lf 1187857) (lf 103915996946589) (lf 53332622934096) (lf 126453501706256)) (node (lf 53328528777233) (lf 56630687899719) (lf 1925227) (lf 12080300084)) (node (lf 8560081976655523119240) (lf 7449731087) (lf 1126034062429536434) (lf 16643981419)) (node (lf 12953460911) (lf 136904298930377) (lf 3178789) (lf 12953460911)))) (node (node (node (lf 1597573) (lf 33538661834789) (lf 53332555767837) (lf 3178821)) (node (lf 10182981046450943836164) (lf 35738221944865) (lf 15637979301) (lf 11274616867)) (node (lf 1368227) (lf 119311039013061) (lf 17114718439) (lf 14227767363)) (node (lf 3288703013) (lf 14027448521) (lf 17114816699) (lf 3288703013))) (node (node (lf 4764803079) (lf 12752142502) (lf 1008927827197329564) (lf 3318163)) (node (lf 10805747849) (lf 1597507) (lf 128108608413863) (lf 15033720928)) (node (lf 6641602578041397330052) (lf 1794255) (lf 17248919761) (lf 123158724870216)) (node (lf 3288719399) (lf 6107619411) (lf 1153061709118554302) (lf 3288719399))) (node (node (lf 13490069641) (lf 4362575901) (lf 8523604059) (lf 3187075)) (node (lf 6375612443) (lf 13758963909) (lf 16712016103) (lf 11274993704)) (node (lf 26940786647049) (lf 13758931085) (lf 679987) (lf 1925206)) (node (lf 26941189333009) (lf 9003002018649834291348) (lf 3227907) (lf 26941189333009))) (node (node (lf 6493974569610265067656) (lf 4362592315) (lf 141302345490653) (lf 139647641436176)) (node (lf 10805813393) (lf 56630151012359) (lf 1007723) (lf 15772057652)) (node (lf 385069) (lf 16040730831) (lf 2007253) (lf 139654620758136)) (node (lf 106114751766673) (lf 1117015867454554312) (lf 3309861) (lf 106114751766673)))) (node (node (node (lf 4630585349) (lf 32988906012708) (lf 6241820749) (lf 3211591)) (node (lf 12147925125) (lf 35738289045536) (lf 1099005867595432100) (lf 12885426211)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 17114718383) (lf 15033172035)) (node (lf 7315234853) (lf 123709085556937) (lf 8188166236) (lf 7315234853))) (node (node (lf 40133315338247) (lf 12685107379) (lf 1826911) (lf 3228003)) (node (lf 10404369013426366930962) (lf 811075) (lf 1044962122311188646) (lf 1335403)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 15638077617) (lf 136352864600136)) (node (lf 7449468967) (lf 1744981) (lf 17249067257) (lf 7449468967))) (node (node (lf 86321394720901) (lf 4094009373) (lf 8523604047) (lf 92368640737296)) (node (lf 1318945) (lf 13490495621) (lf 2040041) (lf 15771959336)) (node (lf 468400752277356552) (lf 5436465223) (lf 2007251) (lf 15033262176)) (node (lf 35737416605713) (lf 5839142982) (lf 3350935) (lf 35737416605713))) (node (node (lf 7674638256168252833928) (lf 8523358271) (lf 123709890961617) (lf 98966515908636)) (node (lf 123705863938193) (lf 127007486189767) (lf 2056427) (lf 13087801408)) (node (lf 876591) (lf 13893165199) (lf 1153058410180968664) (lf 876591)) (node (lf 12953460905) (lf 4501428942933745877018) (lf 3326247) (lf 12953460905)))) (node (node (node (lf 9463472261) (lf 32988905898004) (lf 123709890978005) (lf 3195211)) (node (lf 117108525670533) (lf 141300197728433) (lf 61029942616135) (lf 1597603)) (node (lf 99517413531813) (lf 647245) (lf 17248936173) (lf 1597547)) (node (lf 15906250925) (lf 15101206729) (lf 7248511036) (lf 15906250925))) (node (node (lf 40134926016521) (lf 1548349) (lf 53332690001999) (lf 3309933)) (node (lf 33537051025429) (lf 1859779) (lf 66527500755017) (lf 17046683683)) (node (lf 127005338443943) (lf 7315529805) (lf 1153052362329948336) (lf 126458065109076)) (node (lf 16040468655) (lf 46734747664404) (lf 17249067201) (lf 16040468655))) (node (node (lf 918828891648401540) (lf 103916399665309) (lf 123160269373646) (lf 109960827043856)) (node (lf 4362346513) (lf 7822338331541218279556) (lf 16712016041) (lf 12080144436)) (node (lf 97318121824393) (lf 6375989319) (lf 2056371) (lf 15435915366)) (node (lf 106114751783081) (lf 15101272277) (lf 3277077) (lf 106114751783081))) (node (node (lf 29139004465171) (lf 140200686117051) (lf 8302034753247350751392) (lf 116558702215196)) (node (lf 15101075617) (lf 57729259987013) (lf 1941709) (lf 123158187999296)) (node (lf 1417379) (lf 53331750412361) (lf 140754200363224) (lf 1417379)) (node (lf 1466419) (lf 16846151899) (lf 3309867) (lf 1466419))))) (node (node (node (node (lf 286739) (lf 12550840499) (lf 6241869909) (lf 3178813)) (node (lf 46732801187861) (lf 17114325167) (lf 1859683) (lf 15771861020)) (node (lf 417827) (lf 468418346611146760) (lf 69826438291503) (lf 139650862661696)) (node (lf 1925307) (lf 53331750363153) (lf 8523833435) (lf 1925307))) (node (node (lf 11074183301) (lf 9002857884217955877012) (lf 123709890863261) (lf 3211601)) (node (lf 1319049) (lf 9445602264933595480224) (lf 468430992672604198) (lf 704547)) (node (lf 11342749829) (lf 1794253) (lf 17248936113) (lf 17047249022)) (node (lf 15906349229) (lf 1728595) (lf 69827176415294) (lf 15906349229))) (node (node (lf 13490004101) (lf 35738221977629) (lf 8523620447) (lf 3309935)) (node (lf 8117414155484147122316) (lf 11953832472922519257092) (lf 16712016103) (lf 13087604776)) (node (lf 26940786663461) (lf 15906513101) (lf 1007667) (lf 15033172054)) (node (lf 16040452239) (lf 9003002018649834406036) (lf 17248821441) (lf 16040452239))) (node (node (lf 44532435656713) (lf 864795044787683500) (lf 53332622934048) (lf 9664552976)) (node (lf 53330676293661) (lf 47833655336967) (lf 893035) (lf 123157382692916)) (node (lf 1044928033423917192) (lf 4058707078566841466894) (lf 2040053) (lf 16644923512)) (node (lf 106114751766697) (lf 15101272265) (lf 3195173) (lf 106114751766697)))) (node (node (node (lf 13020446852) (lf 33538661834773) (lf 6510321741) (lf 3227973)) (node (lf 10537312389) (lf 292768064666468384) (lf 1099008067021586628) (lf 11275624488)) (node (lf 1466531) (lf 114912455598217) (lf 16040911055) (lf 14228676692)) (node (lf 4094042157) (lf 114912858284177) (lf 1144052309766652090) (lf 4094042157))) (node (node (lf 4764852231) (lf 4228358203) (lf 1008927827197264028) (lf 3342687)) (node (lf 118757994430600) (lf 565315) (lf 131407143297191) (lf 15435874339)) (node (lf 1368103) (lf 1925327) (lf 17248919729) (lf 126457259802696)) (node (lf 4228259887) (lf 5839151123) (lf 1153061709118423230) (lf 4228259887))) (node (node (lf 110512261177481) (lf 33538661785629) (lf 69825364418639) (lf 3219847)) (node (lf 6375858209) (lf 112713432342661) (lf 15638257865) (lf 123156577386536)) (node (lf 468400752277372964) (lf 14832738445) (lf 67076786634802) (lf 16643981398)) (node (lf 35737416622097) (lf 52232641470535) (lf 3252619) (lf 35737416622097))) (node (node (lf 7674566190327676371080) (lf 69823350956091) (lf 123710025212065) (lf 10469269532)) (node (lf 12953329821) (lf 56630687883271) (lf 1941739) (lf 136351522422836)) (node (lf 368675) (lf 14027448463) (lf 2007221) (lf 368675)) (node (lf 12953460909) (lf 1794139) (lf 3211559) (lf 12953460909)))) (node (node (node (lf 2483200005) (lf 32988906012692) (lf 6241820701) (lf 3227975)) (node (lf 14295408773) (lf 35738154827808) (lf 1099008066618687652) (lf 12886237248)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 140203773452495) (lf 15033983072)) (node (lf 7315365933) (lf 14027432137) (lf 8188166204) (lf 7315365933))) (node (node (lf 40134925950983) (lf 12685107355) (lf 53332690034775) (lf 3309923)) (node (lf 14631256219) (lf 1614019) (lf 1071984270166769830) (lf 1925283)) (node (lf 10846892702916925472774) (lf 1679437) (lf 1153052362330144976) (lf 139651399532616)) (node (lf 7449600047) (lf 51132995510293) (lf 141304358969569) (lf 7449600047))) (node (node (lf 95118293082253) (lf 95507501207548606221221916) (lf 105785658228184424664186958) (lf 98965710602256)) (node (lf 2214830097) (lf 14295867589) (lf 1908937) (lf 136350717116456)) (node (lf 97318121824421) (lf 6376005711) (lf 2007219) (lf 15772418144)) (node (lf 35737416572945) (lf 6308945990) (lf 3178761) (lf 35737416572945))) (node (node (lf 3422724115) (lf 8523341883) (lf 141302345474257) (lf 105563585773596)) (node (lf 123708011454621) (lf 113263121064130) (lf 1941613) (lf 109964048269376)) (node (lf 876603) (lf 16040845519) (lf 140754200461544) (lf 876603)) (node (lf 11879653521) (lf 14967087323) (lf 3162411) (lf 11879653521)))) (node (node (node (lf 11074084997) (lf 846776247694688404) (lf 123709890977949) (lf 3244363)) (node (lf 117110136348821) (lf 141300197728417) (lf 56631493189671) (lf 13422362659)) (node (lf 95119098552453) (lf 745549) (lf 16040960209) (lf 1925315)) (node (lf 12684992677) (lf 123709085524113) (lf 2089087) (lf 12684992677))) (node (node (lf 9740205138888510980100) (lf 4362575931) (lf 69825498701911) (lf 3342701)) (node (lf 33537319477269) (lf 1613893) (lf 66527500754985) (lf 17046986878)) (node (lf 15503532199) (lf 6241755205) (lf 1153052362061512880) (lf 14227955796)) (node (lf 12819226791) (lf 414377900465750036) (lf 141304358772929) (lf 12819226791))) (node (node (lf 918828892453707908) (lf 106115557138605) (lf 139652943790286) (lf 116557896908816)) (node (lf 6509830161) (lf 1630279) (lf 15638012073) (lf 13087703092)) (node (lf 128104984289447) (lf 7449731143) (lf 1859795) (lf 15772467302)) (node (lf 97318524493969) (lf 136903762026697) (lf 3293461) (lf 97318524493969))) (node (node (lf 46731190509587) (lf 12953575599) (lf 9445746397716005191840) (lf 10469687324)) (node (lf 123708011454609) (lf 40136939708425) (lf 1941677) (lf 126456722931776)) (node (lf 1532077) (lf 44535523123217) (lf 2056315) (lf 1532077)) (node (lf 3959857203) (lf 14698569883) (lf 3326251) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf423b7c2e507a1 0x8a23b8c2eb087a 0x48c10fc21f0aae 0x16042d342298136) (w 0x1dd61d483d28ee7 0x1dde2ca85450771 0x9f613e82830311 0x1723bcc5450b4d)) (q (w 0x11041eb477b869a 0x1dfe13082228efb 0x31e1a68349018d 0x124e24985530931) (w 0x2da24cc5610965 0x30c0648781846e 0x1e162a683d28f07 0xf161e685550789))) (q (q (w 0xeea1e6c55b078d 0x16042cc47878752 0xf8c1f587288f13 0x1cd41f087428f17) (w 0xfa4396478b8f16 0xf9c39a478d87d6 0x1b8a3c6c78d0eb2 0x18723c7c6e107c2)) (q (w 0xf7436747918c9e 0x15a42ba47938d96 0x1e5e2df847e8f2b 0x1e6639683e10e75) (w 0x1e641f383dd0e51 0x1e6e26f848e8f33 0xf443cec5450b45 0x1bdc1f386fc8f3f)))) (q (q (q (w 0x1cdc1f3875a8f43 0x19d404c867c8f47 0x1e9e0f381888f4b 0x1212165c2cb0789) (w 0x26436047a9873a 0x26437047ab8d96 0x2643a247ad8e52 0x18b431047af8de2)) (q (w 0x1ec60bc83210bfa 0xd861b083650f3d 0x17fa1b2c11d043d 0x1b8a2ffc1790baa) (w 0x1e7e3d280910126 0x3a3d2c2050445 0x622391c6bb0e46 0x158c1e54285850a))) (q (q (w 0x1b9c07e86da8f67 0x1cec07e86f88f6b 0x1d1c07e86fa8f6f 0x3c407786fc8f73) (w 0x42c08681668f77 0x1efe1d483bc8f7b 0xef23e0c5870b4d 0x17f40bc47c38a9a)) (q (w 0xfdc1a483348bfb 0x1f16241848506e2 0x2ba3e3c1f50551 0x3a3e4c0ef0122) (w 0x94c2cc47278e4e 0xb441e447cb8826 0x1f3e20085988f9b 0x2ba3e8c5670af5))))) (q (q (q (q (w 0xb4424a47d3811e 0x1f5e21f83d08fab 0x119a3ecc44107a1 0x1e4432047db81c2) (w 0x12423c8c5090642 0xa523eec14f0226 0x17323efc0e104ea 0x1f8600485fb0c96)) (q (w 0x1dca3f1c4010795 0x13dc2cb47e584ea 0x1fa611e85968fcf 0x1f5a3f5c2050449) (w 0x8f411147ed8752 0x1fc609284908fdf 0x174a3f9c1c100c5 0x8242b245d38baa))) (q (q (w 0x1fd607082948bab 0x1fde2e5860d058d 0x16523fcc3210c36 0x44c24a47fb8b02) (w 0x1ffe13d82a48ffb 0xcd2400c5670ae9 0x14fc29c83690a02 0x67429b48038572)) (q (w 0x159c2bb419d8a7e 0x201e2c68188900b 0x1ca404c249052d 0xdec235480b80c6) (w 0x203e27b8594901b 0x17362e785cd0011 0xeea2e7c567091d 0x44c24948118a9a)))) (q (q (q (w 0x6e4151481389ee 0xe9429b41bf837e 0x20562238466874b 0x124a40bc3410b29) (w 0x18e427d481982ae 0x206e190861b0b96 0x62240ec2050441 0x1f840bc481f827a)) (q (w 0x20862e187068fc3 0x5e2411c547042d 0x187c19045fb8bf6 0x209612c81888c3f) (w 0x976132825d0311 0x1662413c7030cee 0x20ae1dc88298a8a 0x88a416c7c30431))) (q (q (w 0x67c111482f804e 0x20ce15f83bc9063 0x172e2e585c90011 0x172600487f70b91) (w 0x16b23fbc23d0541 0x13d440348358502 0x20de2058466900f 0x14fa41cc43508cd)) (q (w 0x9d4149483b86d2 0x20fe2208750907b 0x1f9a420c2db0929 0x15c03847e78492) (w 0x211622084689087 0x85c423c5470b31 0x212e0ab84909093 0x1c2426c5810f95)))))) (q (q (q (q (q (w 0xb6c1e2484f83e2 0x214e168831a90a3 0x1dca42ac2d10785 0x1ff40a84857888e) (w 0x1be020806e8ffb 0x21661f185690af5 0x119a42dc07b0775 0x170c37c485d81b6)) (q (w 0x111c2c085a704ea 0x12b442c82df0fda 0x1f6c2e186fa90bf 0x216442f87390816) (w 0x1f6a42fc447095a 0x1d4441088618882 0x217c42c87450816 0x1b2410c5b5095a))) (q (q (w 0x15403741c18382 0x217e11b826680df 0xa5a431c051015d 0x94c33b486583ae) (w 0x21a62a283d090cf 0x20da435c56b0af5 0x2092436c0e10882 0x4ac112482584be)) (q (w 0x2084256880490df 0x1d6c1f48800900b 0x16ac1b882f69003 0x15dc2be855107d6) (w 0x12bc25688010572 0xd2c24844ad900a 0x17043ad44af892a 0x12b42da84ad100a)))) (q (q (q (w 0x114c13a85a6895b 0x208620b87869003 0xd1c29c4871810e 0x114c1eb48738a7e) (w 0x1524251487585ca 0x105c1dd487787aa 0x2c405987b090f3 0x2ce2ab822c8163)) (q (w 0x20be102882f1039 0x21ee1558199043d 0x62243ec4c70aed 0x125a43fc25b04c6) (w 0x141c3d84881857e 0x152425348838a0a 0x221e24584b2910b 0x254057801f0449))) (q (q (w 0x222e0f282a89113 0xaa4155827f10fd 0x62443f87fe911b 0x1ffe44681ef03ca) (w 0x120a447c3950909 0xe442414891886a 0x4340dc81429127 0x1f4a44bc22d112b)) (q (w 0xb7c25c4899808e 0x9ac3b9489b8a06 0x16b4255822c913b 0x6e415444ab8502) (w 0x9fc0f78188913f 0x228615282ab04f6 0xf5a451c1410459 0x105c3c448a585ca))))) (q (q (q (q (w 0x22a613d8188914f 0x12c2455c2810459 0x12fc39748ad8a06 0x13dc24b48af8986) (w 0x22ce22987729163 0x1dd245ac0990791 0x158411248b788a6 0x6f42d648b98aa6)) (q (w 0x2245dc27d0552 0xf418345d38ba6 0x22fe0f28824917b 0x227e13f889f0459) (w 0x2092460c5511069 0x230e15582a904fe 0x12a2437c56f10dd 0x14340a148c585ca))) (q (q (w 0x231e2d6822d0a2a 0x8b2142c2870509 0x13f429e48c98386 0x20c641882249197) (w 0x229a466c2390ac9 0x25443748a7849a 0x23461d18074919f 0x16b2469c5811001)) (q (w 0x13542bb48d5900e 0x22b616f88ac91af 0x9a246cc08710f1 0x16b246dc17b0306) (w 0x122c25848dd8aba 0x238601083c891bf 0x201a471c5810b49 0x23962d885af0a2a)))) (q (q (q (w 0x22fe46188bf1141 0x230e12f81ef0555 0x163a3bdc0250ef5 0xae417c458f89ea) (w 0xbde15c82f685f3 0xb721d9c2bb0765 0x4340a142dd856e 0x4b6085812c8287)) (q (w 0x1dfa3f5c56b0fd5 0x139c27d477f8122 0x4de082813689f7 0x80a09cc1050271) (w 0xabc1644203820e 0xb1e15782c68593 0xbc2179c2b105e5 0x13a428542f18562))) (q (q (w 0x142627485088a17 0x462244c4eb0911 0x40c08d41198206 0x1c9e35f87268237) (w 0x1f52413c697104d 0x3b403747d58ada 0x21062b6884080df 0x1f1245ac5711169)) (q (w 0x60440147c5856e 0xd8622783609007 0x220a473c41310b9 0x1744004488389d2) (w 0x17462fb81788013 0x80a0bcc5f902f1 0x186c19042038c0a 0x17e630e83208bef))))))) (q (q (q (q (q (q (w 0xc82302c6210641 0x18d424443218c46 0x187631984888c37 0x1222310c6370911) (w 0x19342e844898c62 0x17de32685f68ba3 0x179a244c64d0911 0x193c30445e78c9e)) (q (w 0x5e632781788c13 0x18722fcc64f0bf1 0x192c2f4461d8c9e 0x17c632585f08bd3) (w 0x185a307c64b0c1d 0x192c30d46178c96 0x17ae32285ea8c37 0x177a301c6450c05))) (q (q (w 0x18b430845df8c5a 0x188e31686288c23 0x1812004c62d0011 0x182c2f046058c5a) (w 0x17d630585f48bc3 0x178a2ecc60b0bb1 0x1c7c00745e38c16 0xcae195800e8c17)) (q (w 0x3a15dc2bb001d 0x1a6400742b7856e 0x18b638e800e8c53 0x3a156c2ad001d) (w 0xaf400742b98572 0xc96192800e857b 0x3a198c331001d 0x1c2c00746318d8e)))) (q (q (q (w 0x18d6387800e8c67 0x3a31bc6f5001d 0x1c6400746458e26 0x193638b800e8c97) (w 0x3a327c6df001d 0x19e4007465b8cb6 0x19e634e8334801f 0x19e2006c00d0669)) (q (w 0x1adc30543358d6e 0x18a608086288c17 0xab2316c6b50c59 0x44415e42ad8d36) (w 0x19e62b5882e857b 0x1222310c1090c41 0x42430e44898212 0x186e084861a8c3b))) (q (q (w 0x18ca318c68f0c61 0x1a9431a46338d42 0x18de34b86368c6b 0x192a322c6a90c89) (w 0x1ab4326464b8d62 0x193e349864e8c9b 0x3a329c6530cb5 0x22c42ce400f8ce2)) (q (w 0xf141e484010abe 0x7fc3f0465b8ada 0x135c42946998402 0x1c8a35bc39d0d3b) (w 0xc6a363c767001a 0x1b7e26b839d05aa 0x14da37ac13f0969 0xa5a385c4fd0732))))) (q (q (q (q (w 0x138c18c470f848e 0x91c41e4713873a 0x1b8417286e88e2f 0x134428685388e33) (w 0xebc17385cc8a73 0x181238ec3d307ae 0xc5a38fc4510896 0x19d2417c2b70572)) (q (w 0x11ea429c249049a 0x201a474c45b0722 0x16b425984ff027a 0x1364245850d0a72) (w 0x23ae09f84b2827b 0x136424588ed8a1a 0xa0e14182a891df 0xa940f181ed1151))) (q (q (w 0xafc1e541ed8556 0x1f0e3e182169153 0x1f8609981350fc1 0xa82478c12f029d) (w 0x10e43e048f384d6 0x1f0621d84668873 0x23d628184350b55 0x23de0828103029d)) (q (w 0x17a47cc139029d 0x3439348fb869a 0x9dc2d348fd8ed6 0x1f8e03d87e291ff) (w 0x240627384ed0b2d 0x16ca303c60704ad 0x13b42ca49038502 0x241e2c28598920b)))) (q (q (q (w 0x6c42d249098486 0xabc1dc490b835e 0x6c42d4490d8566 0x17dc312490f835e) (w 0x2392489c3891223 0x16f414082a304be 0x245e2a584a6922b 0x542482c4e71209)) (q (w 0x1672082c1050206 0x8fc4834919831e 0x2476286853e9237 0x247e27684e90b45) (w 0x248613785890b4d 0xc52491c50d0b61 0xd642d149258742 0xa4a493c44308d2))) (q (q (w 0xac15b492984de 0x8fc13682929257 0x24660c88918925b 0x24aa497c50d0b65) (w 0x7e4336492b8216 0x24ce13882949263 0x24d61e48349085d 0xce619c833d0eed)) (q (w 0x16b249bc6490a11 0x1434259493984fa 0x24a611f89289277 0x24f60e581d10bf9) (w 0x24fe28881410965 0xa0448a81ef11c9 0x3432249158b7a 0xeac1dc49418e9a)))))) (q (q (q (q (q (w 0x16f413e88e49287 0x79413e88d4928b 0x1e9246ac5bd03de 0x251e2b88261013e) (w 0x2354267850d10e5 0x54a439c5bd0a1a 0xdcc2d949498262 0x253620984669297)) (q (w 0x7960f781e50311 0x253e27a85ab0ed5 0x2546087810b0441 0x197a4a7c4f1129d) (w 0x2840074953870e 0x7e415540a1813e 0x19c4130895092ab 0x25662c085a292af))) (q (q (w 0x24ca4adc0590191 0x184431e4933839e 0x644aec4fb058e 0x128a4afc3bb032e) (w 0x142a4b0c35906aa 0x7403849638c82 0x1114234401d80e6 0x259e09d822c92cb)) (q (w 0x23b24b4c4f70b39 0x12b425948ed89a2 0x165a256c59f0962 0x3415c496b8492) (w 0x25b61e18423083a 0x10b24b7c37105ed 0x13ea216c433064e 0x17c03a44338c72)))) (q (q (q (w 0x25c6048822280bf 0x2ba4b9c5690791 0x21ea4bac047012a 0x21ee2df827d04be) (w 0x1e224bbc43507a1 0x13fc13e49798802 0x25f628688d492f7 0x239a4bfc4fd0a81)) (q (w 0x1040574981888e 0x98c45d887e9307 0x26162b7877e9177 0xa924c3c0410c61) (w 0x25a24c4c8c304fa 0x12f43684969847a 0xec41e5498b8d92 0x263e2208464931b))) (q (q (w 0x1dba4c8c5710445 0x20142594993910a 0x38442248058962 0x26562458490908b) (w 0x173a4cbc5b511ad 0x23224ccc4c70916 0xb441e241c5838a 0x237646e88aa9193)) (q (w 0xd9a4cdc1410a32 0x26c437436186c2 0xd9e1ec88548137 0x119a42ac39d0a81) (w 0xa5a4cec403086e 0x120a4cfc24b1232 0xfcc1dd49a1873a 0x122c2b243f387e2))))) (q (q (q (q (w 0xf0c01483c69347 0x269e02287d2934b 0x15d24d4c40b1219 0x110442e49ab89b6) (w 0x27416983c490bb 0x26be1d18480935b 0x145c17ac2f50961 0x26c628685aa8a2f)) (q (w 0x16c202dc05b0f05 0xc4a4d9c51308b6 0x68c09649b585aa 0x26e6168865a936f) (w 0x87a4ddc3d50e21 0x8ec05b49bd824a 0x24d649a83c68477 0x265a4dfc1d70529))) (q (q (w 0x17142be49978ace 0x13342ba45c587d2 0x270e21183c49383 0x123a4e2c56b0445) (w 0x1ec32d49c785a2 0x272610a82170226 0x1f324e5c247042d 0x26446447cd8ada)) (q (w 0x1b7e02386de9193 0x27361b5836d0b61 0x120a4dac0471369 0x92410a49cf81fa) (w 0x274e1c6853e93a3 0xa4a464c3e11191 0x4bc0a949d581c2 0x27662b683c293af)))) (q (q (q (w 0x157c24a89b7091d 0xe7418d49b78aaa 0x2776124829293b7 0x26ee15982b11375) (w 0x277e2b483e30af1 0x278604c85710449 0x1c5a4f1c4d510b1 0x13543e8471781b2)) (q (w 0x1f424f3c3e913cb 0x89226dc3eb09b6 0x27ae10289e98ade 0x4b2147c1d7051d) (w 0x4944f549ed8342 0x1d04006863493df 0x27ce04a863493e3 0x27d621380590185))) (q (q (w 0x81e09282070441 0xf52110c1dd0f4d 0xdcc17c47a78752 0x143425b49f78622) (w 0x1e561ed879493f3 0x1bd24fdc02b0259 0x2242e949fd8916 0x102c41549ff8102)) (q (w 0x1a6634c82169403 0x2ba501c2510b31 0x281e0288a0587c2 0x28261c380df08d1) (w 0x16724fec4cb13f9 0x282e1288215032a 0x21fc45d855d113d 0x22ee14085bf054a)))))))) (q (q (q (q (q (q (q (w 0x60e0bd818304cd 0x2836081810713a1 0x283434a4a0f8d22 0x81446786289423) (w 0x285613f89669427 0x15ac1f485c10af1 0x28661d4854e942f 0x88c11e89790795)) (q (w 0xa4a4bcc5710132 0x28761268a1b81b2 0x287e2d9843507a5 0x1ca443c141110d) (w 0xf4a039c3a301f6 0x158c112479d8f3a 0x288e26e85769443 0xc02512c4410ee9))) (q (q (w 0x23dc3464a278682 0x140c21a85b09453 0x28b61a582dc9457 0x2862517c5b70aed) (w 0x168a50cc109020e 0x1e1a518c581087e 0x13ec2cb4a338816 0x28de1c3846a946b)) (q (w 0x81e2b78259040d 0x230c412827d1115 0x94c337488b9312 0x41c03d80930436) (w 0x230e50986910206 0x1a7c4c4c3e10f99 0x1f1a51cc6a31186 0xdcc17b4a3b8502)))) (q (q (q (w 0x1df251fc4b3147b 0x27f43574a4185be 0x1aac5208441114a 0x1aae02280af07ba) (w 0x41447b803d03b5 0x4160b9816f0986 0x18a408286ab0d19 0x15e2082c69501de)) (q (w 0x1ae42b483e30b86 0x2342ee8603020a 0x85434a82530cde 0x230c51c8a0d0432) (w 0x1a8c08180070006 0x284c348854f074e 0x283a084c1070212 0x28fc37a416f9426))) (q (q (w 0x4f44bd853882e7 0x76e28989d2827b 0x157c3ea81270c51 0x1ec10c45398976) (w 0x40c08385391312 0x15d229cca130d22 0xf7e2b483df0b72 0x123c27f85bd1271)) (q (w 0x14342b682d10916 0xf7c35c84bf0d5e 0x14e4346816f0d2a 0x1af42bf86b30202) (w 0x4f21efc4bb0b02 0x1a3434a897d0b7a 0x12f4261816f0d5e 0x15da080c6b30202))))) (q (q (q (q (w 0x28442b484bb0b72 0xf7c34f81010d72 0x160435e8a130d22 0x1af42dc89de8203) (w 0x4f60b786950b02 0x1a7c0e48a071451 0x180c14081050542 0xc04680ef0bba)) (q (w 0x1a542c086bd000e 0x8f410c807b02de 0x40c10a82530cde 0x4045098691020e) (w 0x1a8c084813d0d72 0xa0445986bc8007 0x1434256400784d6 0x416104822c8203))) (q (q (w 0x1c35e85bd0549 0x19bc0778a190b02 0x85434a8087047a 0x40c083816f0432) (w 0xe0018a130d22 0x27f2003c56711ad 0xf9c3d4410385be 0x4261f38862820f)) (q (w 0x119a09ec36b0909 0xf64242416f887e 0x15143eb43df873a 0x1e72256c92706aa) (w 0x8b42b083d71136 0x13340804539887e 0xe00186a68203 0x2ba266c4e10af5)))) (q (q (q (w 0xac16e4575808a 0x3ec1d184828c07 0x188615a86208c53 0x122230dc2b50c35) (w 0xad430e4489856a 0x187604c89f2856b 0x23a2337c3d90d6d 0x15b41b3468d8b76)) (q (w 0x1a461f386de86cf 0x24ca34ac0f513e9 0x16f4445469f81ba 0x1a9e07788ba8d47) (w 0x266a355c32910e5 0x105419c46af850e 0x1ace457898a8673 0x26ba2e4c0030b91))) (q (q (w 0x188c31e46b78b76 0x1af604a86368d73 0x128a36fc4dd02c5 0xe9c45447a985ca) (w 0x11ea431c3d10602 0xf52439c39d07b2 0x205c1dc488b85ca 0x176c0454817882a)) (q (w 0x46a44dc0030b96 0x74c1c548a9831a 0x230e04a89829177 0x235e1ee80fd015d) (w 0x2102474c4130f11 0x26409188b909b2 0x20fe223883e91ef 0x19fa493c94d0d0d)))))) (q (q (q (q (q (w 0x37c3284933929a 0x34329493981b6 0x4f423f497b8cd2 0xe642138480827b) (w 0x262e09f88aa9307 0xbc24cdc24b0b31 0xcec23349af8c32 0xc05849d388d2)) (q (w 0x220e00188828163 0x172a3f0c0030fc1 0xc2e945cb8006 0x173600185cc8ba7) (w 0x17f2004c0030011 0xc2ff45fd8006 0x17ee00185fa8bff 0x5e22e8c0030ba1))) (q (q (w 0xc38e41798006 0x1ec600187b08e3b 0x1a6249ec0031279 0xc4ff46998006) (w 0x277e1be87b08007 0x1c8a4f9c3e30e9d 0x9d44ea49f5811e 0x283617484a693ff)) (q (w 0x283e48981d50f61 0x27ce2b989f30e71 0x122c09f84cb0965 0x68c0cc853a9423) (w 0x175e2e585d69427 0x4de2fd85f1026d 0x28663ab800d0c99 0x2532514c5d30641)))) (q (q (q (w 0x155c4584a3981ce 0x43440f48b18ac2 0x17dc315841a903f 0x160410b86f08837) (w 0xf42315c5990a8e 0x2122520c44f05c2 0x16ca521c417010e 0xa40574a45850a)) (q (w 0x1f6a523c2dd0042 0xf841e247db8816 0x292e16980971493 0x14da526c1f50da9) (w 0x293e27784f1073a 0x12424ebc9d70965 0x13bc194848f0c06 0x130c526460389e6))) (q (q (w 0x294e20583ba94a3 0x13bc2b684c9138d 0x20fc3b949c789e6 0x295613582810ed6) (w 0x9ac14088b30ed5 0x7d44fd4a578e9a 0x6042b68491091e 0x296625d84f309de)) (q (w 0x132c27984f111d5 0x296e26284b291d7 0xbc252ec4cb0921 0x187a52fc61f0c2e) (w 0xf40aa4a618c36 0x13c40fc83a494c7 0xe96277832f0652 0x123a526c4bf1499))))) (q (q (q (q (w 0x13cc27782d10ada 0xe941ed860294cb 0x173c29b857d061a 0x13c42e1856709aa) (w 0x1cca1d2c4f309de 0x7e44bd81c914c6 0x44c1948333065e 0x180e27784f30922)) (q (w 0x298e072840d08d5 0xca41978a190d0e 0xc3c3e487410666 0x180c5278a65061a) (w 0x124429b89fb06f6 0x13bc2788181091e 0x7e44bd86d509e6 0xc3e1948333065e))) (q (q (w 0x55418381131101 0xf41c384f309de 0xc0c17289408c07 0x5540898497057e) (w 0x13bc199832f0652 0x135c399803d09e6 0x25ec36a81c9061e 0xca4199832f03f2)) (q (w 0xc3e1d28767149a 0x180e16886030e65 0x102c1e0807b0f49 0xafc4fd86030e82) (w 0xa7450c848f0922 0x72418785c70a66 0x1b5427984ef0302 0xccc19781f912f6)))) (q (q (q (w 0xe943b38a4d0652 0x102c2238464853b 0x14dc527837b1432 0xcbc19484f109ae) (w 0x8b2187c4ef0666 0x1f260a98603825e 0x1dac1878733007a 0xc3e27884f50b5a)) (q (w 0x84c24982bf0781 0x1e24301814f0226 0x14cc50c876b0816 0x1d0418785c70b7a) (w 0x155c2b7856d0dda 0xe943b38a4d053a 0xca40e481f912f6 0x295c2778333065e))) (q (q (w 0x50c116429d8daa 0xe9604b88d6861f 0x2ba301c45d0b65 0x6c10e4881812e) (w 0x7d414e4a4d8ff2 0xea44e38740853b 0x13cc25849c787a2 0x26be2e989ae949f)) (q (w 0x295e14e84c50ebd 0x29962e288051431 0x724528803d13ad 0x7d436a81f912f6) (w 0xa743af8a650ece 0xca4197833309e6 0x27ec247432989e2 0x13cc259497b8922))))))) (q (q (q (q (q (q (w 0x275e14e875f09e2 0x44c24982d50c15 0x7244eb812f029e 0x1ccc0fa86d509de) (w 0xb7c3d343298652 0x29643a084b113af 0x1d7c105874d0652 0x295c27884f3053a)) (q (w 0x814467860a853b 0xa7614e86ed0653 0xea42b285710e81 0x27ee27984f5074e) (w 0x294638188d30e99 0xe8c29b85bb0ed6 0xa740fd84f109de 0x293a52bc1850302))) (q (q (w 0x9ac3fa4a4f89e2 0x11044e382f68feb 0x293c3a682df065e 0x271e2628a570eae) (w 0x1fc627984ef0fe1 0xee2475c8eb138d 0x7f411649c78802 0x1dea527c113042a)) (q (w 0x1ec34380c903ee 0x20ac3e18a430802 0x15b415f874104ce 0x35452784910926) (w 0x604148829704d6 0x72427984ef030e 0x924105829d0e06 0x1fc23bdc29d0e06)))) (q (q (q (w 0x1dec37687f18ade 0xa26144822c8ef7 0x2942527c56d0921 0x7243fa4a57853a) (w 0x11723fac29d0e06 0x1fd42d98333065e 0x1dac27884f508c2 0x16ec29b47f594ae)) (q (w 0x13bc27883a314b3 0x264e172899294cb 0x1dac53287f50ead 0x6043bd81fb14ae) (w 0xfa0fdc29d030a 0x101c2ca45d78bae 0x14cc0fd477b8b06 0x1fd613585ac8a67))) (q (q (w 0x1bb43438091043d 0xa4411e8249049a 0x299614e87030392 0x1fd627884f50fe9) (w 0x13d42d5843507ad 0x1d7c3a682e509e2 0x7ec26b873311d6 0x61414445338a66)) (q (w 0xa26299829d030e 0x52425485a11149 0x1ccc15f82e50606 0xa4408984d7092e) (w 0x8143768249042a 0x72427984ef0daa 0x23ac3af81fb0976 0x14cc3b5829d0e06))))) (q (q (q (q (w 0xa242ab81fd0e9a 0x50a0a4c1fb09b2 0x57c425415d82ba 0x4bc220899283f7) (w 0x23ac3af84bd0292 0x13cc27781fa8513 0x16ec2d541fb8292 0x129c2a483d1086a)) (q (w 0x52409784f109ea 0x23ac3af82e5097a 0x1ccc3a682890eae 0x129c2a188008513) (w 0x1dac0a4812f05ca 0x12f414e87030512 0xa26475875f0e66 0x1d32299c56d03f5))) (q (q (w 0x50c0a442898512 0x14ce299818511d6 0x29922d0c15f1031 0x53c08985bb0fea) (w 0x52409781c9097e 0x23ac3af8a570ed6 0x2bc23985b29033 0x1ec06a826b0fea)) (q (w 0x9241de82970522 0x72427884f50752 0x6140ae829d0e06 0x1d044758a570ed6) (w 0x1b542d082bf0a66 0x1d3427781491032 0x1b540af87f10dda 0x5763ab81491032)))) (q (q (q (w 0x172425382ed0ff1 0x2041a085430b06 0x28042cc859d0032 0x1c6c27282491092) (w 0x23ac3af8149025e 0xa74381828905f6 0x57429987410816 0x15bc3ee86d482bf)) (q (w 0x72427984ef0fe2 0x1bb2176c149025e 0xa2426b82ed02be 0xafc1248a0082bf) (w 0x1b543f885a10dda 0xa2426b815f097e 0x23ac3af814909de 0x1c0c0ae85330e82))) (q (q (w 0x159c3b3415d853a 0x6140a181fb02ba 0x165a0a4c8eb0292 0x9244ff415d8b02) (w 0x6161f487d082bf 0x10ba0fdc43f08c9 0xa261e189730126 0xa7627884f51069)) (q (w 0x125a176c26b10ad 0x10fc452442f8226 0x14ce0ff821488e7 0x168610289fb07a5) (w 0x129a2e4c5d10c71 0x24441c547678fc2 0xe7e1cf847c8fbb 0x165214ec5bf0539)))))) (q (q (q (q (q (w 0x165a3f8c58307e2 0x27ba40cc5850482 0xd74180483580f6 0x9bc2fe484b86ae) (w 0x13d448148eb84e6 0xea440b490389e2 0x5242e382a8902f 0x9ac459491181fa)) (q (w 0x2446528874d1222 0xa424b9c0210789 0x2744284a5183ae 0x2446488875694af) (w 0x16ec4a784710a79 0x1dac0a484ef09e2 0x287a238c7571222 0x13c427a829104d6))) (q (q (w 0xe8c29e494f8752 0x75c33485bb14cb 0x299e0a484ef09e2 0x11b404980b70189) (w 0x3643a085b30d0e 0x253c13587f501aa 0x13d45338291052e 0x924199818709e2)) (q (w 0x11b606e8292818b 0x253e07889a70c15 0x36414985bb0fe9 0x31436a894f0d0e) (w 0x61c0c082670492 0x1dac3ab86ed0e06 0xa7423883291222 0x1d34488876b0eae)))) (q (q (q (w 0x11a40748668818b 0xa76062837b0742 0x1dac062843f0b41 0xa7614e853a8653) (w 0x1292238c1d70e1d 0x138c14e45a18a86 0xa760a484ef09e2 0x274c277c3590f61)) (q (w 0x16a421c8245121e 0x27fc3ef80e1108a 0x1c6c272892104ea 0x1bb4062876b087e) (w 0x292c30546878652 0x1e24200840b0e82 0x3140a482a1047a 0x35407789268eaf))) (q (q (w 0x1d5e062876b0eae 0x24c30580550f05 0x1e2420584010e82 0x3e4150823d04d2) (w 0x1d5c3998a090cd2 0x52419981870302 0xca43b580c5087e 0x31452a86870e06)) (q (w 0x180a0a4c6870e06 0xcbc27884f504d6 0x31423081490666 0x24b420187b08303) (w 0x119c4e981d10396 0x3844228355052a 0x139410289fb07a2 0x61e06284410e36))))) (q (q (q (q (w 0xca637680e113b9 0x1c0c06286d5030e 0xa7439941878302 0x27ec476875f0ede) (w 0x52422084f3040a 0xca40c38703018a 0x60606287030302 0xcbc0c0845d1205)) (q (w 0x52406284610666 0x4d609a8a0c818b 0x1e920a4c3810f61 0x135c3ea41818ade) (w 0xa7607489be830f 0x1d32194c40b0f11 0x2242e640c5818a 0xcce1af8958865f))) (q (q (w 0x166222ec44f07a2 0x4e2272c4070b06 0x13c60a88155035a 0x28d2279c03102a1) (w 0x17dc3d886390b0a 0x16142cb44f5880e 0x54c0b681388c07 0x182e27888a90236)) (q (w 0x19a60a888a902a5 0x1c02343c2610f49 0x1b5627384ed12d6 0x13c2004c0090405) (w 0x5e41b185ef0946 0x5440aa81ad0f62 0x1ec411f84f48407 0x8fc30145ef880e)))) (q (q (q (w 0xb141708a288c07 0x1c0e04887ee8ddb 0x1c6e17581330f61 0x1341d084c90629) (w 0x1cce39b866d0ec6 0x1d06009801702a9 0x13ae27684eb0a9d 0x8723a6c1cd0bf5)) (q (w 0x23fa3abc115048a 0x6440aa475f8b12 0xe7426b83108ed7 0x17c427847df87ce) (w 0x1c6e0a885fb0e36 0x16262c4822f0b4d 0x1fd6262850d11bd 0x2982454c2710521))) (q (q (w 0x1222476c2e105ca 0xb1c3fc860d05d6 0xcfc2c9854f11da 0x183607881068913) (w 0x31414086970509 0x1054203861e91db 0x74e0e9874c91ff 0x1da434286a70e01)) (q (w 0x1d3606286b50eaa 0x74c0d685d702a1 0x74e4dd85cd0bf6 0x17ea299c2410a65) (w 0x166a2ebc26d04e2 0x53a481c5850486 0x74e4dd87e103a6 0x4e2488c2130b39))))))))) (q (q (q (q (q (q (q (q (w 0xb8417283210bea 0x24861a0859c8273 0x1bb616082e70dd9 0x249e04083a907aa) (w 0x249a4a7c3e71341 0xb427949278896 0xc8400184f387aa 0x26861d484510896)) (q (w 0x12924eec02313d9 0x43411649ed8fc2 0x93c10e49fb821e 0x8042e9424f822a) (w 0x28d628685ac941b 0x45c3ab85cb0865 0x10ce10b8201043a 0x1ec401b893d1291))) (q (q (w 0xf524a4c7f90c0a 0x10cc4a48a5586ba 0x45c2a381ff0b2e 0x1d5c10e82171202) (w 0x114c3a644338492 0x299e22883209293 0x26ec10085d31292 0x85c24483d49293)) (q (w 0x23644a4848989d6 0xeec20a84330816 0xea44dd83bd07e6 0x54c0e6838a9293) (w 0xdc3138131060a 0x1fe42fc87b105ce 0x7fc106890114aa 0x122427981151376)))) (q (q (q (w 0xeec20a840b1292 0xea44dd83bd07e6 0x3f447988e28263 0x13a43aa87010e9a) (w 0x83438d8202841b 0x8f412881c9035a 0x5440aa854b03fe 0x45c00a8219043a)) (q (w 0x105421981310002 0xeec1de83f30816 0x4c61d488d91376 0x166c27383411341) (w 0x8441078547076e 0x26ec4d042039376 0xee4480820d882a 0xea4108820f0406))) (q (q (w 0x26ec49342038262 0x296a219c3a909d6 0x16ba244c48b0a1a 0xbc41ea46278502) (w 0x854120825103a6 0xb1c18e83411222 0xc30986190866 0x13ac04080891376)) (q (w 0x4c41db83a90406 0x22449387f883a7 0x13ac4dd82c794aa 0x84c27289210752) (w 0x80c1db81d309e6 0x74e3ba81310752 0x10ce4dd800314cd 0x13d620a81cb09e9))))) (q (q (q (q (w 0x1c6e14880cf052d 0x186c31d44f589ea 0x13d231dc54f09f6 0xea427589bb08a2) (w 0x6bc07580d09223 0x16143d880b5039a 0xbc0a9861b0a9e 0xf54016803105de)) (q (w 0x26ec19085e30bc2 0x13ac4dd88ff09d6 0x10541f8840b0752 0x84c219891108a2) (w 0xfc420a820d022a 0x80c27581d30772 0x23643ba81310102 0xbfc30540b58752))) (q (q (w 0xf52075c3d51116 0x7363fc813185ce 0x29540e641d38002 0x17cc07541cd8002) (w 0x734075c7f90bda 0x112c22880190e3e 0x27ac08984f28407 0x5dc27580770012)) (q (w 0x123a004c07b1376 0x12243744177898a 0x6437689ae841b 0x3f443d82a48427) (w 0x122c0bb42ff818a 0x9f6062827c82ef 0x1f120c4c0c50311 0x31412e45e1818a)))) (q (q (q (w 0x178e062882484bb 0x22322f9c0c510fd 0x31445f461b818a 0xa1606282848ddb) (w 0x323e2c0c51141 0x3140f6400d818a 0x209606288d483db 0x21ea43fc0c51289)) (q (w 0x3140f2487b818a 0x2236062896c83cb 0x25f2351c0c50d45 0x3143ff48a1818a) (w 0x1a9e06286a68fff 0x2912110c0c50441 0x31440f48bf818a 0x24640c988f8818b))) (q (q (w 0x18242fa825702da 0xf5417886150c32 0x17742f5811a82db 0x2600486ea8327) (w 0x2f605e80bf01a1 0x43435f84890d61 0x3462f1821e817f 0x17440d780bd0b39)) (q (w 0x6342ef808b1206 0x19a40a985e50bda 0xf54016802f0062 0x1672017c00509e6) (w 0xad42a7858502da 0xbc403f80770c2a 0xd0401783d50426 0x114422582030582)))))) (q (q (q (q (q (w 0xea41db80190012 0xbe05a87751376 0x242ed8a550bed 0x26ec00280010116) (w 0x81404d863680ff 0x1dfc34540bd8cee 0x15bc05f8205122a 0x1adc32b416d817a)) (q (w 0x5b437387b50de2 0x182c1ea8a5f007a 0x5b64dd874d0802 0x5b4009801709e1) (w 0x1d3447f85e90be2 0x105403f845308a2 0xbc1dc841707e2 0x10d44dd80b50752))) (q (q (w 0x178a017ca250eea 0x3f417f82a9037a 0x15bc3f7416d8b7e 0x13ac2cd81bd83fa) (w 0x84e27384ed0dd6 0x15bc20b877f0d09 0x222c3fc425783fa 0x18da15ac0191376)) (q (w 0x245217fc205119e 0x227c18745858d5a 0x3f42df82050502 0x25d439345858b0a) (w 0x1d6c3d1873701fa 0x253a17fc2ff0b0a 0x1ed437886e10b76 0x80c16082ff0dce)))) (q (q (q (w 0x1dd421a89bb016a 0x2894017849b028a 0x114c1d484170772 0x1a1c34542ff8eea) (w 0x3bc07e86808b0b 0x177634386808b37 0x21ec0b6c16d0b61 0x16142ee85bf0b36)) (q (w 0x161605e856f12ae 0x189c154855d112d 0x1ed437885bf0502 0x17762c286e70db6) (w 0x17722efc5c70dd9 0x10d405a82ff08a6 0x126c03d81450eea 0x1e82017ca25005e))) (q (q (w 0x84a17fc0af1116 0x1bac275870104ae 0x1ec05a83a9005e 0xea443c80bc805f) (w 0x2f605a86db005e 0x814410877f0d01 0x2f405a86e70ade 0x3a109c02f1466)) (q (w 0x16140488257812a 0x1a9c005864e8b0b 0x20842c286f10cea 0x1dd421a80b50426) (w 0xbe0178a33017a 0xba05ec00d0c9d 0x80a017c77508a6 0x241dc859d0682))))) (q (q (q (q (w 0xea40428417049a 0xbc4dd80b50eea 0x182c34f803e8013 0x179c0bc85f50bb2) (w 0xfe17886150c32 0x1427981930115 0x22e03d8180810b 0x22c38c87df0dcd)) (q (w 0xb7c042803f0936 0x167411e824b07aa 0x1dd410182c10682 0x2451289bb016a) (w 0xee400c82bf1236 0x1dd422883a9005e 0x13d40e8871a807f 0x53c24f8620810b))) (q (q (w 0x164c49e811b0a9e 0x17a4042823f0496 0xf541ae88ff0c0a 0x2d41d4889b00ee) (w 0x1dd41f8802f1376 0x11442f74077882a 0x1d04042c1cb03a2 0xfc420a807f00ee)) (q (w 0x2d43ba83a9007e 0x26004802f1376 0x1bac27581bd1201 0x1ec05a83a90012) (w 0x114438f80ea8013 0xef405a89bb039a 0xeec20a877507e6 0x55201fc3a90012)))) (q (q (q (w 0xef400d8015010a 0xbc00483bb082a 0xfc1d489bb0eea 0x7f42b78702805f) (w 0x1bac27589010d0a 0x208405a83a9005e 0x143425840098012 0x1744303402f8992)) (q (w 0x9740e288be807f 0x89410f855104ca 0x1d6c34082050122 0x192a03bc6ad0dce) (w 0x48c068407f801a 0x21ec2df816c810b 0x3f442d868f0d9e 0x22e00483a90d9e))) (q (q (w 0x2d602884e313b5 0x8f411288b10b39 0x3464de81250ade 0x3ae4de825f10fd) (w 0x9f208dc13b0bc5 0x5b615282ab03ce 0x22e21a84410115 0x19cc22086a70d9d)) (q (w 0xeec04586c1010e 0x241d4868f0db2 0x43c08589e88117 0x1ec21a80eb0327) (w 0x1ed4043859a81d7 0x6f414082a8837b 0x3ac2de81f50882 0x13fc24940eb8116))))))) (q (q (q (q (q (q (w 0x1bc20dec4d90242 0x42439b80d1124e 0xafc220875b01fa 0xea403d80eb0772) (w 0x22aa045c08b1376 0x1e1a075c10f021a 0x249c37b408b8116 0x80e47688e4839b)) (q (w 0x1bf437981090399 0x1b6c04386770f76 0xea41dc82bf01a2 0x110400486c300f6) (w 0x18c2045c7870116 0x88415440d1801a 0x9ec11041cd84fa 0x1672109c2ab054a))) (q (q (w 0x151c10a42f18492 0x127e126867287e7 0x1ec004886f0c61 0x1ec4f782050f0e) (w 0xfcc2cc44f38f0e 0xd0427282c689eb 0x1b04163c2f10492 0xea41dc84f3121a)) (q (w 0x1616004808b0f0e 0xad41ea81030dd1 0x3c442941038752 0xd04370859d0212) (w 0x114422581030582 0xea41dc84f30dce 0x22c220878700f6 0xee448682c70b0a)))) (q (q (q (w 0x22e04583a90f0e 0x40e1f380510e25 0x896087810b0449 0x12d205ac3e70169) (w 0x49440e42b58ac2 0xb1e091864c8583 0x1b3c163841700ed 0x110404584350012)) (q (w 0x19cc04d863080ef 0x259a04dc2050012 0x8141328827050a 0x9741b242c78d2e) (w 0x192a1b2c287050a 0x974114863305ca 0x8b409d813f07aa 0x64c048820506ca))) (q (q (w 0xea404880f10212 0x64c12b89ee8327 0x1dc04584170136 0x96c13181cc80ef) (w 0x1b9a04dc5bf02da 0x27f438c416d8882 0xea408483d505be 0x19d407880090d82)) (q (w 0x22c22086e7082e 0x23c327419380ee 0x22c20b86750326 0x9b43d8407780ee) (w 0xa5c14981cf03aa 0x114433181938492 0x1c5406a80ed0f76 0x4fc26982b4839b))))) (q (q (q (q (w 0xbbc39687531316 0x8a61ea82df05ce 0x1c5432680110ff1 0x269c326425785f6) (w 0x1a04367825707da 0xc841148003077a 0x1c542b983a9076a 0xfc403b8415039a)) (q (w 0x105c34080090d9e 0x736228808b0816 0xb7c17789fd0ea5 0x1c541d4800307aa) (w 0x8a6004840b0d9e 0x80400d81d30b99 0x8a41de8217043a 0xfc41d488ff0642))) (q (q (w 0x1bf41248715082a 0x1dc045840b039a 0x7840f58188839b 0x73622881cc83a7) (w 0x26e14089fb0135 0x1a3c33986a70d85 0x3f407886768453 0xbfc4fe86fe84af)) (q (w 0x11841d48045011e 0x26c1ea82df0c6e 0x95c00482290752 0x236c0f388068137) (w 0xa0410986270552 0x26c33886770b7e 0x8a421a80770416 0x26e0e682570012)))) (q (q (q (w 0x11440c9c4150325 0x35407880fb0ca2 0x64a114c9bb07e2 0xf9c1cf419381ba) (w 0x85c1628a0c84b7 0xea40988433077a 0x98e4dd84510642 0x96e32a825b0d91)) (q (w 0xb7c17789fd0e5d 0x1ec219810907aa 0x924131825b0752 0x26ec2288193082a) (w 0x2421a840107e2 0x42452683bc8213 0x1054124845104c6 0x8a44dd83f10752))) (q (q (w 0x22c03b81cd0136 0xb0203bc08b082e 0x426130809b8ade 0x1b64378809113dd) (w 0x22c20b868b0012 0x269c393419380ee 0x27f43b141cd8f46 0xea41ea888b05be)) (q (w 0x2436c80f7039a 0x105c345840b0eb6 0x732114c0770116 0x1c1c12480f104c6) (w 0x1b641f881930452 0x102c3ad84150012 0x1dc04584170d16 0x160c1fa40778eea)))))) (q (q (q (q (q (w 0xe74271853e8117 0x3c407d86508327 0x8a613d8188839b 0x1de3ba845300ed) (w 0x64a12dc13f0459 0x64e0fa84e313ee 0x20f2114c27f0451 0xabc3fc426381aa)) (q (w 0xabe0ca821484f7 0x1ffa15ac3910901 0x242c14842c18b8e 0xbfe19d8300858b) (w 0x139c2cb823d0135 0x168a1b2c6eb09da 0xd94369439f88a6 0xb02004c0770012))) (q (q (w 0x1c043aa82c181ee 0x165434282490816 0x1ad427388d90b2e 0x1dc1d4800909da) (w 0x186c0ee85f28013 0x1aea03bc0ef0426 0x77608586930fd6 0x28ba109ca3f0969)) (q (w 0x1bbc1b2c56709ba 0xd9437844338012 0x112e00489ef0dde 0x8b40b0819b0509) (w 0x1bc4219816c89db 0xc4a219c453106a 0x112a1cac395059e 0x1f6c373444b80f6)))) (q (q (q (w 0x10cc46988350896 0x6dc0cb803e8867 0x3f42ba864e807f 0x4ec042444b87d2) (w 0x1db438288ab0e46 0x1c1a042c20500f6 0xb1e05c8261058e 0x18dc279ca150bc5)) (q (w 0x15ac3f582230246 0x21603d8205010a 0x1b6c37885b900ed 0x15d6206885c80ef) (w 0x1dc33a844b0dce 0x22dc04286ef0db6 0x2403d81dd0866 0x27bc04a872280ef))) (q (q (w 0x234c39340858012 0x48c09d822d050e 0x25c40ee87eb04ba 0x10ce2b582050122) (w 0x10ca225c40b02dd 0x3a042c0850012 0x27bc1d4809510f2 0x3a042c08500ee)) (q (w 0x1c12219c6791042 0xb1a084c0090212 0x15ac1028223116e 0x42604281090122) (w 0xea400488790d11 0x16164108688858f 0x13ca2c9c6bd13dd 0x164c21984f3840a))))) (q (q (q (q (w 0x2942bc4433858e 0x8944fd89510532 0xb1c2b584330d2e 0x21603b80850212) (w 0xea41b28a530dcd 0x234c37880090dde 0x15da03bc08500ee 0x2437784e10b86)) (q (w 0x1b6c00486ef0ace 0x8962b38a228213 0x1de04280770211 0x1b1a042c41f0d8d) (w 0x42622d8459084e 0x15f214cc3a30909 0x97410f42c78b82 0xa451643658122))) (q (q (w 0x212014c4950922 0xb342494085884e 0x116c363443389fa 0x9cc16244e188b2) (w 0xc6c1b482f8858b 0xb54249431b862e 0x1f0a2bbc4df024e 0xafc50045938036)) (q (w 0x16e6469875a8b37 0x23ca189c3750625 0x172427d45d9847a 0x40c2f080b48b93) (w 0x13fc29e40b5873a 0x236434445138a26 0x17961cc84848bbb 0xaaa2f5c3970a81)))) (q (q (q (w 0x58a2f6c0ef0be6 0x5a22f7c10b021a 0xc2e09f86f50616 0xbbe17782eb1451) (w 0x1a2a2fac76f0ec1 0xe1c45e4607810e 0x182e220876e8c13 0xc3a1f2c3e51355)) (q (w 0x12520dfc22d037e 0x12c230ac2d50256 0x1443de45538aa6 0x146425946198d42) (w 0x19a603d88328c43 0x22338c6190d1d 0x343194679897a 0x62406286208d0f))) (q (q (w 0x18861d483b8818b 0xbd234bc0470e45 0x66424842f58a1e 0x27fc3b646a792f6) (w 0x8040ff87668d7b 0x9bc441454b8a96 0x2652137c5a70b46 0x136c39b46f3898a)) (q (w 0x1c4e30288ea8e07 0x16a238dc2f70961 0x146444345a984ea 0x1d0608a82148a33) (w 0x23ea1ffc3ff0765 0x814467474d804a 0x10ce26b84328ecf 0x18521f2c56707c9)))))))) (q (q (q (q (q (q (q (w 0x133c17a46158ade 0x1dd62de8a3a85eb 0xc2a05ac3e70169 0xac4177430b89a6) (w 0x4e6173813885df 0x4e23bfc2531485 0x28f44fe41398562 0xafc3ef47879422)) (q (w 0x1e8e3b3864c8f43 0x1bc23dac7670e45 0x116405e47bd8c0e 0x12fc3a947c388b6) (w 0x12fc3b147ef8d9e 0x67c4bd47f98db2 0x31240fc48b0de6 0xf42062c1d31006))) (q (q (w 0x24ec35f41d3893a 0x1f6224ec10d0222 0x9c1e247d985be 0x12b62568468804f) (w 0x322278c11709e1 0x1f5204ec055013a 0x2972413c48b0992 0x4fc0b948338916)) (q (w 0x122c093884082e7 0xaf415c86f4906b 0xeb42c383f48deb 0x7fc10b45878892) (w 0x12e42b0822c90b7 0x1de416f850304d6 0x12e61e983d70f3a 0xb6c16b8335056d)))) (q (q (q (w 0xac415983d08ef3 0xace1d683d28563 0x26ec2e585db0119 0x172e2ff8936811b) (w 0x207a2edc1f50545 0x158c116481f898a 0x21fe2a483d090f7 0x21da44dc4591361)) (q (w 0x3f409e489f9456 0xcd415d48b187ba 0x22f60ce8284916f 0x11aa05ac0fd0169) (w 0xa52208c3830822 0x3e415448cf8396 0xb441f083c291ab 0x23b604c83ca91b3))) (q (q (w 0x1da2387c0d90e1d 0x10fc25648f3923e 0x168c0db8508895b 0x23ee04983c491f3) (w 0x101621b840508cd 0x258a481c2d11491 0xb22486c5f9036a 0x24461828301002a)) (q (w 0x128a00bc0170231 0xf4a08cc549079e 0x12f439b43cf874e 0x12f437049198ec6) (w 0xf8447d491f8dd2 0xa4406788a491f7 0x25c4db40cf852e 0x249e1238a1a9243))))) (q (q (q (q (w 0xa4249bc5430f51 0x1ecc437427384e6 0x1e7c05747b385b6 0x77c0e0816090df) (w 0x2c02a812306ca 0x10aa0efc04b01da 0x200c0c4493b87f6 0x162c2c6893f0962)) (q (w 0x143445085ad0ab2 0x1314401c2810b7a 0x25262dd85ae928b 0x237a074c0e910c9) (w 0x15ac2bc48658a1e 0x23fc204808c8ad7 0x15e64dd85cd0c3e 0x17361e289210785))) (q (q (w 0x21fa46fc34109f5 0x133243fc96106ae 0x143c17b44cd8ace 0x248612c81e491ff) (w 0x189a4a8c0e308e1 0x137c249495788b2 0x25bc2d8496385a2 0x17ea4b3c5bb0fea)) (q (w 0x1b824b6c99f1236 0x1d024b8c657009a 0x3944a6474184a2 0x125c200896892eb) (w 0xb6c3d988b9043e 0x244a3d9c5710256 0x2437d48b9839e 0x201c11a84aa92d3)))) (q (q (q (w 0xaa4152819b0312 0x1ffa255c2810d5e 0x265c3a2497d8b86 0x265639c88d31317) (w 0x1be42e2c4d50b89 0x3bc4be49a1932a 0x2684473873a92fb 0x25f433e873908a6)) (q (w 0x25f635289950df2 0x262a4cac20903c9 0x3b432f497d92fa 0x21dc47a83d69317) (w 0xeb4224876e91eb 0x59c02286f48893 0x10bc10e46f5827e 0x240c46c807b0abe))) (q (q (w 0x16642cb840109ee 0x2702217c2d10ada 0x7d42f749038b82 0x136c42c82dc8bdf) (w 0x1254248834b0016 0x4442b3810b09aa 0x2fa42cc6bb0697 0x43410949a191c6)) (q (w 0x26be35889ab8222 0x1a4c3cf8571044d 0x43c11e8249049a 0x26de00586350216) (w 0x26f61d683f107a1 0x1ac217fc33f05fd 0x18d219fc9af098a 0x1aa4413c009104e)))))) (q (q (q (q (q (w 0x2fa4d7c10b0016 0x2c31b89a104ea 0x42c41349a18a06 0x12cc25d800b0d62) (w 0x1ac43548111021a 0x10ba19fc33f1342 0x26432782170a8e 0xf844dc800b00f6)) (q (w 0x12ec0048635136e 0x10be00586370216 0x10bc088810b0fa9 0x19c625f86708fab) (w 0xcfc3ea86a50012 0x293a217c42f05f6 0x13dc3eac1110216 0x18d44db85810b2e))) (q (q (w 0x209e00584bd0012 0x25843d4890d094d 0xc042a1858305fe 0x13dc15f85970b3a) (w 0x209c2b687d5092a 0x1ad434d81110216 0x244db863505ca 0x142a413c00b097a)) (q (w 0x6d41b186050c8e 0xbfc3d484a707a2 0x150c2a285810b06 0x1ad434d85970b3a) (w 0x33a486c4bd05ca 0x209c26c86310296 0x13dc24b82bf0606 0x44408589b7121a)))) (q (q (q (w 0xb9400486350ada 0x18cc31b833f097a 0x33e0058859085e 0xf44de84630fb9) (w 0x1524318859907a2 0x33c25384d90a86 0xc04181833d10fe 0x243427b8497057e)) (q (w 0x1a6c088810b0ada 0x18d44db82e50d6a 0x18cc41384bd0012 0x18dc42c833f085e) (w 0x33e00586450016 0xcba0a5c2490651 0x12f4182432f8102 0x4440858186867f))) (q (q (w 0x12ec25e8670830f 0x108c447442f8012 0x1e2e180068ce3 0x1aa421781870c69) (w 0x10be005834b0e46 0x1aa421788750c65 0x33c00580eb0d7e 0x44408584ae81d7)) (q (w 0x1a4c05082268223 0x10be21283c48143 0x8f4124824d0141 0x2782050c10b021e) (w 0xcd2087c10b021e 0x211a257c423083a 0x10044ec469b8802 0xf0e2b883c28d6b))))) (q (q (q (q (w 0xa262b483e30511 0x209e1d687f107a1 0x23b2217c3dd085d 0x3f43cb48478ae2) (w 0x163406284b08f2f 0x143426885590b16 0xf52062c5bb1362 0x15c44c643d58a8a)) (q (w 0x216604b83c88b1b 0x2642447c0950c89 0x204410d48ed8132 0x75c06e82968437) (w 0x258c44587369023 0x13dc379490d8ec6 0xf844dc49638ada 0x1f8425382e50e6e))) (q (q (w 0x1b644b187630ff2 0x16642a187250ed2 0x1f862ce81950226 0x44c2cc85451219) (w 0x1f43f0859d09ee 0x82c315807b0106 0x24243bf874509ea 0x20ca486c41304a6)) (q (w 0x1f43f0890d0ada 0x44c27b807b0106 0x1d1427a859d0c56 0x104c3bf82531212) (w 0x12342bd407d8416 0xe0c207846a8107 0x170426a8794891b 0x9e01580268af7)))) (q (q (q (w 0x3cc03a836f00d9 0x78e0f185f280db 0xdbe3a289e30ed9 0x44c013840109e9) (w 0x1b4006462b87ba 0x32036c4290842 0x1792214c4290842 0x64414b45e58846)) (q (w 0x20fc2334795832e 0x20ce0b986d88fc3 0x2da486c48b0969 0xe2205bc0c907f6) (w 0xfee235846706ae 0x1ec438f82eb07a1 0x6441a184090bfa 0x96c2cb85990ec6))) (q (q (w 0x1da40fe85470a9a 0x48c393425b8e4a 0x24b412d89d10de2 0xa4c0d7826b0226) (w 0x96e3a8824d052e 0x1eba4b1c413146d 0x2636089807b043a 0x244a4c8c6910e4d)) (q (w 0x28e4235843d067a 0x16640eb85830b3a 0x26443ad8413052e 0x1b64392876905f6) (w 0xd5c3d849a1849a 0x10442028a391236 0xf42202c41308d6 0xcf41c5835506ae))))))) (q (q (q (q (q (q (w 0x4a4019805e8717 0xcdc1a083070256 0x24f4311838b0b92 0x20a448d859d0de2) (w 0x130c089876909ea 0x19b40e881cb0392 0x1d3202fc6d903ae 0x4e418141298342)) (q (w 0x4a403a803302a2 0x106420483c5057e 0x3ec1d1805f0802 0x2634202875b07ba) (w 0x75c0e581d10cda 0x1cdc26182970392 0x93412d86d91342 0x44c39287690172))) (q (q (w 0x17e1b787450ea2 0x1c9a094c01f0e4d 0x100c0a4425b824e 0x21144e9869f0496) (w 0x19b4408892d10c2 0x3c4076875b107e 0x5263a887250ed2 0x8dc0cf858d04cd)) (q (w 0x100406180c90f06 0x8c015828b10c2 0xf7421280268717 0x524393838b0eb6) (w 0x1a2c049825b0db2 0x17e3a2875100be 0x8dc0cf87b304cd 0x35414580c30192)))) (q (q (q (w 0x1d6a011c0230126 0x1c9c011842501c2 0x1a2a011c05f0e8a 0x8e02f802301b2) (w 0x17e061885f0191 0x258a061c03b0119 0x1f4345414981ca 0x1d143a887af0126)) (q (w 0xebc046419f86de 0xf4c39b821905ce 0x20fc1f0878507ae 0x1c9c008801f015e) (w 0x1d440cf811300fa 0x1c9a00fc36f0e8a 0x1d1400f86f10f66 0x253200fc75b033e))) (q (q (w 0x354077868b107e 0x8c383875b003e 0x1ebc09488d6803f 0x8c383801f0e8a) (w 0x1a2c129862a8047 0xf743938027084a 0x7e3a2801f0046 0x8e12680e3052d)) (q (w 0x216203ec24d1021 0x24c217408d85a6 0x67e06e89be8253 0x11aa10cc5bb1239) (w 0x17aa11bc40b0672 0x108c0b6425b8a02 0x136429089dd06a2 0x15b41e88497091e))))) (q (q (q (q (w 0x1ea42a4848709fa 0x13642a0416d8a06 0x1de40b6426789fa 0xc9c19186e10e32) (w 0x24371850d0dd2 0x13542a0416d8976 0x135c0b642e78732 0x14f42a082e70dde)) (q (w 0xd1405e416d8732 0x270a173c3f706d6 0x109c02d436b85ae 0x71c031405b864e) (w 0xa6607d8298838f 0x11c1c7831300dd 0xbce01b82f280df 0xc4e1c883990179))) (q (q (w 0x1c6432b803d067d 0xdec1ce83a30dc2 0x1ea4370436f8dd2 0x256421a848307b2) (w 0x121c28180090dc6 0x15b42a085370d4e 0x1b0425f80090dc6 0x10041ee84848717)) (q (w 0xdbc1c584f70ff6 0x12fc00486e301fa 0x171437786e90d82 0x9ac3f482a686df) (w 0x14fc27b850311c6 0xdbc0fa85810a82 0x235c04b864e854f 0xcfc03b80330dc6)))) (q (q (q (w 0xe74370891f0e32 0x1bbc37482a706f6 0x171c07e836f0b8a 0xcfe4e68482854f) (w 0x17b21b7c9950545 0x1bba141c0ef0506 0x159c43e438b800e 0x186c0f181ec871f)) (q (w 0x256445683d083c7 0xe5c4bf440588a6 0x13f40bb439789ae 0x71e1bc81c68823) (w 0x1b8a1bcc39d123d 0x10be1ee86e50012 0xe8432b80e508d5 0x2032072c40106f6))) (q (q (w 0x23bc36044878802 0x1486370891f0986 0x193c45f851f0aed 0x1ba425f86c1037a) (w 0xc2418686930fea 0x200c43086da8613 0x1b9c25d84010d26 0x193c16a831a861b)) (q (w 0x1ba425f86c100a2 0x14843728309061a 0x1b9216ac4bb05ce 0xdec16a86f103f6) (w 0x1fd216ac6e70802 0xc3648f830985ee 0xd1421583f905a9 0x1e221fcc39d05ab)))))) (q (q (q (q (q (w 0x31420f86f110a6 0x1b8426186c10626 0xb9c200869307f2 0x9a2062c2d506f2) (w 0x291c1548233037a 0x1b6c36081f50556 0x1b842618313083e 0x11e423a8477068a)) (q (w 0xb541ce80c505aa 0xb5620e8312818b 0xdb450842e7818a 0x130c3608345017a) (w 0x1bc21b6c91f0dc2 0xdb4196830d03f6 0xb9c373840106f6 0x39437341fb8dca))) (q (q (w 0x108433a81fb05ce 0xe3405e40c5818a 0x3161a281fb018a 0xdec16a898f0dcd) (w 0x1b9400486e30802 0x279c37340c5818a 0x121c072c0c50dde 0x3941c586db01c2)) (q (w 0x13fc0bb40c5818a 0x5de307891081cb 0x16a20fdc8fb0ce9 0x6413d42d5888e) (w 0xc361dc83bb05cf 0x169a1b6c0470575 0xd7c180437991f2 0xfe6221837d0b46)))) (q (q (q (w 0x8bc2ca803f12b1 0xfe2c087730f12 0x8be371879f140d 0x31624180c508fd) (w 0xc361d484370619 0x10860fc85c714c9 0x25ca215c09711c1 0x10ec3d84443812e)) (q (w 0x3e40fc80748877 0x11de2e385e488eb 0x248a243c5f30541 0xdf44b245218b7a) (w 0x3c4047805a8a6f 0x941a682dc80b7 0x16cc2ae822c804b 0xd361aa887e811f))) (q (q (w 0x14fe17b83711295 0x15de138826d0ba1 0x163637c824d0cf9 0x89c0c483b31199) (w 0xbdc01484ff065a 0x15bc09586150922 0x12c4443810d0572 0xa6102848b0966)) (q (w 0x16041cf42278a1a 0xa428186450e4e 0x26aa014c767044e 0x210415b4227830e) (w 0x24ac4bc439f892a 0xaec28683b5003e 0x15bc102839f0256 0xece01482270916))))) (q (q (q (q (w 0x12c415c812b073d 0xa4113856f0916 0x198a014c4c50766 0x1de4247422781ba) (w 0xece21786ee873f 0x1b8c37780090dc9 0xe7e2b6839e885f 0x15aa1a8c9dd06a1)) (q (w 0x101c04545a38b6e 0xfc43c8408b8756 0x169c2d281b106c6 0x25ac1a189010522) (w 0xeae12487890b02 0x3422d2c0970655 0x3922d4c41d0846 0xc5a072c56d05a2))) (q (q (w 0x17ae15c82b7099e 0x16740d7833d0f61 0x267c48d82970526 0x186e267849c8c2b) (w 0x28412485710d25 0x18ae25e80be8143 0x201a353c0f50d6d 0x6ee10c89b10376)) (q (w 0x277a3a6c56d1345 0x274c23384690806 0xa440c885968ef3 0xcf451347838496) (w 0x25623d7c2ff0ff6 0x1b1a3d9c773036e 0x20d23f4c41d0846 0x171c05a480d8996)))) (q (q (q (w 0x20d62b688d8816b 0x219242cc58b12ad 0x279c1d9485f898a 0x172e27485ca8767) (w 0x1732158c2b10e39 0x5d445c45cd8ada 0x24144b64175941e 0x185648286148e3b)) (q (w 0x13d2432c39d0431 0xafc1db82f11026 0x186437a48138492 0x21f600484bb05f6) (w 0x18641f380510bd5 0x49c00484bb05f6 0x7d40b145eb90fa 0x13f41a884328c33))) (q (q (w 0x171c07e894e86a3 0xeec48282e690fb 0xea420242e78772 0x101624580090976) (w 0x250a43fc45307a5 0x101c272877b12be 0x1fd2443c3a9063e 0x22b647e800d0572)) (q (w 0x29621ddc7bd0775 0x100421383bb0a1a 0x22b416684fd06a2 0x12ec1d4802905ea) (w 0x17ac245839d0012 0x226a1a8c4050c36 0x26441ddc5bb0b16 0x41a1a8c40506a2)))))))))) (q (q (q (q (w 0xfde07e887d07ee 0x117417344058b8e 0x1f434145eb902e 0x18a44a7866501e2) (w 0x120230dc4bf07ce 0x1ef614a80d5138e 0x226e37f84bf0d85 0x66424982bf0f7a)) (q (w 0x13fc42a81c903d6 0x16bc067826b050a 0x16ec42c858b08b2 0x40a0ccc39d0976) (w 0x1ef61a8832d05f2 0x19cc16088d31135 0x205c22e82e7082e 0x3ac3de87f90b02))) (q (q (w 0x6641f782fb097e 0xb9e00483510752 0x664173887f0ec5 0x6661a883a90012) (w 0x4944f786690925 0x8f427b815c85cf 0xb9e04d82e707df 0x114c0e9c1d312b1)) (q (w 0x1ef614288e48cd3 0xa12082c2850209 0x1e8242ac281019e 0x10041e883b905be) (w 0x3f443e8107086a 0x1a323d0c3a90b8e 0xb341dc80d10802 0x40c3ef87f9057e)))) (q (q (q (w 0xea41e881d305be 0x12fc1f3819906a2 0x114c34541998012 0x11ec23e85bb01e2) (w 0xf9c1ce8401082e 0x275c3ef489b886a 0x66444d83b9057e 0x275c08141998752)) (q (w 0x1fe42c085ea8207 0x10d444d861b0b76 0x40c36883a90012 0xbec44383510332) (w 0x1bfa081c3a907a6 0xd440cc81030f42 0x66645082188207 0x156440381b90965))) (q (w 0xe441cc88ac8373 0x12ec28683bb033a 0x5f60be85bb0b3e 0xe6416e802102d5) (w 0x13fc0de81210a82 0x12ec0be86b303d6 0x218b76 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,2040001),(4,66527433515093),(6,119860593524869),(7,10470064156),(11,1315075283132653589),(14,7674638256168252850309),(15,139649050722388),(16,77077322990138862961893481),(17,35737349365777),(18,116561655931021),(19,990910679572848773),(20,1892533),(23,1148544913740734662),(31,38387305905897049524961308),(45,123708816728197),(47,544751652366511396798814388364),(54,4482939943200919493154118489407621),(55,65289632116567778966773893),(57,1013406682913554568),(59,761165517469425716),(62,35736879603729),(63,1035947774888738918),(65,1121530462130970789),(66,9150598491985956544632),(69,51683154108442),(70,9002984002601856082053),(71,1148548761762906278),(77,12617949353),(78,66498779238544706290983045),(80,117108927635517),(88,262466865186185465618499870747),(89,16443228326),(90,123708548587689),(91,56826376431345253609537676),(94,981897982156111924),(95,10939777126),(97,207995991008910979545320988678),(98,77379554490087313092378676),(99,7564052382712138514580),(103,1573027),(104,981897982156013608),(114,127007888842925),(116,436884902009708561),(117,1335399),(128,140204444541154),(129,1013420425197838421),(130,1148520720860758178),(131,1153045214430568608),(132,77078171598925696362324088),(135,14295670947),(136,134155989524643),(140,4058752127208572772435),(141,7121294492298605027490),(148,123709353918621),(150,810742502202318980),(152,47834259333127),(154,3837386691974174941191),(155,32038674249289998237229062),(156,262470492369517729969126883367),(158,9445746396616225054880),(161,126455515512999),(164,53331213131793),(165,572010484694786101),(174,8523710524),(175,69825498456117),(182,5192928279289788487903876957790260),(183,572010485164728352),(185,1044962122311205033),(186,17614096561584327188257083269163991089),(187,119989724897865631441428550),(188,1769972931565568044),(192,12617949332),(193,105565801316527),(194,16712007905),(195,14295834787),(196,102266259734690),(201,5192866378962946187078920096456873),(204,77077581330138034060402850),(206,1153052362061512877),(207,35738288988177),(220,631425288912419899384035377314),(221,42540468454040241105413871514684850338),(223,77379738826909367880007848),(224,53199193175658590463164552),(226,16040476847),(227,1958031),(230,123705862881296),(233,4685945929314257789010),(237,9445881511201511907504),(238,89620130758708),(239,815244451823886469),(241,9445602249538553487505),(242,106115355779234),(246,9445602263832338890897),(253,66498779297111294198841372),(257,9445881505701604638784),(259,106115422920873),(262,1148516872166883380),(265,1044962122311205030),(268,9408884439714115485872),(269,3394583748519789887508),(271,103366241058964),(272,869296994543542434),(274,17181909161),(275,1008885487811174433),(276,106115691282594),(279,60755164024697955060973596),(283,53332018831392),(285,14631297179),(295,238715522013962260),(299,123705863176220),(301,9445777913566272553133),(302,851279847053607069),(305,88519209394236),(307,1153035867574894761),(311,2576168108166656024956687278940204),(313,571992890830880815),(317,32039854985043498058162180),(318,1148524020670759074),(321,9445881489758954471581),(322,140200551743650),(324,75263897394257518854242500),(327,2398355985747239239697),(332,1153045214430691473),(334,436884902143926289),(339,574473699764948415592690016308),(342,1081411),(343,490925348289396781),(344,1787980734951661572),(345,6308978775),(346,9445746397716005118112),(347,13221773444),(348,13355991172),(349,14161297540),(350,1859716),(352,123708011462813),(354,572024227247915055),(355,136904768757976),(356,1459212463857246212),(357,8117540287063462060180),(362,69826371133505),(366,954875284611965060),(371,8560104494651042078802),(374,12818833505),(375,262474421489161483201370275844),(376,59379802447925),(377,807167736395659413864101257225),(378,127008761307337),(379,13826064583),(380,15436726471),(383,468425493705203782),(388,140203236376776),(389,8523413694880100516009),(390,2150175607070081237328646583713864),(391,1035932379846656168),(393,1013429776953016372),(397,8560325196876273451144),(400,15053020595190753755202),(402,13758644356),(404,69825498619964),(405,13892862084),(407,14647097636781151133702),(408,14698168452),(409,69825297244231),(410,119860593524899),(412,5704917069),(415,633902377437149884405962490016),(421,2039971),(422,468430991934496847),(432,38387453479846891496267846),(434,815247201072857245),(435,1013430876733325513),(437,1013428677710028948),(438,116011966939273),(439,9445602264933595504802),(444,13503588686185123004494),(453,106114952658996),(455,17181909223),(458,68010047270111171421732997),(459,140751247319216),(463,8707908162163903733966),(466,1013427027099844741),(469,4685932398172464201781),(473,1013429225250422836),(477,140203236532443),(481,8117540287063797563573),(482,990910679573102740),(486,9261364524272049627284),(487,14160740439),(490,8255103046),(495,9445746396616023679136),(498,140754200305865),(503,15906349183),(505,67623992074276),(507,1153045214363459777),(508,38387896246746154290192452),(509,101553347930352102320373776),(511,14228807835),(514,123709756612801),(520,134155922415812),(525,2150173130585465956269840052797468),(528,1071986468787331217),(532,995412629462950021),(533,9002984002601855557765),(534,123160135106716),(535,1117009267900874804),(537,13758963876),(540,69825498669118),(541,2150175607069564678944540112306220),(545,990910679572619397),(548,572013783632502857),(549,572010484829167648),(558,69824827506767),(566,35738289143825),(568,2398315442904628437009),(569,572013784035156041),(570,936854835097075848),(571,8302007727800557510816),(579,58337681351883070110957725),(580,17114652838),(582,53331481927712),(585,129757942939812),(588,1071984270166614182),(590,127558852305022),(591,756690503667785768),(597,77380661344279578776191136),(598,572010484829118496),(599,1013431426489106595),(604,1040422781911285847),(614,16711876777),(621,2040009),(624,9408956494009484279928),(626,6107603004),(629,7181320242),(630,631406548348322821275156496520),(631,2251609936497483573855380341899308),(632,727940178934488086356751859717),(633,869298644079419554),(634,50581561843748),(637,200118431744044),(644,1648378493358686254),(645,1648386740299874350),(649,9445881498007372169389),(651,9408884439714182586569),(652,140203303690415),(656,1148544913472233662),(665,3959857188),(667,53331616145440),(668,8523251537251001966679),(671,1148555357356351678),(677,17614380569785721819540063253036343300),(681,1103512766160625862),(693,140754200232117),(698,53332153114653),(699,1751958533525987372),(700,262471398731841019023376564228),(701,16711950549),(706,9150287688078344232980),(707,572007736318550042),(708,69825297096763),(710,954868684588482621),(711,139654822838458),(713,3136216737647807332357),(717,108308405592124),(720,554003234286264358),(721,1148554809278398645),(722,117111881220245),(724,8302030245798761267240),(732,1144037457097580609),(738,16711950529),(740,4021867631414518071340),(741,4095636594410358423596),(742,70125815077935554990866600),(743,1121526065158439108),(744,1751958533056086060),(745,1842008532686258180),(746,1126034062429536443),(747,1783483730917580844),(748,869291495843684413),(749,1153027620231151785),(750,9150287688078209990709),(751,1013416031178473632),(752,77379554463061318557016224),(753,869298644079460514),(754,9445746394417000456352),(755,3219749),(756,3252517),(758,9445602257236074447005),(759,127556302217379),(760,3252519),(761,869298643609600157),(762,74961886858864553395634249),(763,14352044320389790793794),(764,14499618272979467206722),(765,1783483730447679532),(766,1819512527466643500),(767,1842030525603495980),(769,7248289851),(770,14942340130748496445506),(771,9371648620261259255829),(772,3837359656632179826705),(773,463924093772251209),(774,1153045214430568605),(775,3252549),(776,3318085),(778,227808171048175156737998290976),(779,3252551),(780,1044941227764793508),(782,12147925076),(783,14610298737421724516418),(784,50583374045252),(785,3318097),(787,1153061709118423233),(788,1153045214564909201),(789,734156016614973513),(790,1081451),(792,11275370536),(793,13422854216),(794,14228160596),(795,12885983296),(797,36876259347866505580003372),(802,1081430),(805,15436120166),(806,15033466976),(807,12080676916),(809,9664757776),(813,7969952814326302801980),(820,572014883949437010),(823,123709353959560),(824,77379554463064067738771616),(828,544992185599828041),(835,981897982156275784),(838,1148541614803321039),(840,15101141125),(842,8301958157414907936913),(843,136352931848312),(844,2150098844208105591415719610859524),(845,14831550515),(846,972894631460675720),(847,4362461201),(849,1148524019999588512),(851,9408852909568585605265),(853,9408879921819226218658),(855,1153061707843117231),(857,1035937876733272169),(858,972894631594852445),(859,9408852909568585629841),(860,2990417),(862,9372062948129247862844),(867,1117012568181407864),(874,12885778485),(879,1121493075581255844),(886,1153027619626959008),(889,134156258173092),(890,1044962118485704866),(897,139654687866952),(901,1153052362061652173),(903,35737685065757),(905,2576128490155799620174094575067180),(907,69823350874141),(908,8486403092793753395252),(909,8781695141208057823432),(910,1783476034336047136),(911,14942340133497879494722),(913,16644079736),(915,17046732926),(921,76774095338956944619143184),(928,29140413947945),(934,1126026914731540658),(939,292763115857453076),(943,8523595835),(947,1482885),(949,4021858607171692167176),(951,463922444504809545),(952,463924093772251215),(953,8523595838),(954,140200685936800),(955,59379802611780),(956,2150175606767148711559750597574688),(957,7248502869),(958,6510272582),(959,5704687645),(960,14631280795),(961,67074571878445),(962,6308945971),(963,15503786153),(964,8523579452),(965,119305065365576),(966,119305065463880),(967,977380080823631924),(968,274854729019115366590001463342),(969,977373484559269928),(970,59927746158624),(971,9408852909568586088641),(972,119303454752840),(973,9003074081740625051817),(974,69826371108951),(975,81919253839900),(977,15033868384),(978,134153036538004),(979,5839167558),(980,4058752127208774099017),(981,756686656652083240),(982,900801844728102964),(983,572014332448677958),(984,262470492037476332793191841836),(985,8523595823),(986,16644481144),(987,954851638131720256),(988,88517129191488),(989,88521222914112),(990,1153061707238965410),(991,47834460618772),(992,53332488708128),(993,9408852910117267865652),(994,1153027620096721056),(995,1153027620230996128),(996,7010564445921127768072),(997,67076719288349),(998,972894631594893460),(999,14832058428),(1000,16712007896),(1001,972865490979455109),(1002,129757943079075),(1003,572010484829143110),(1004,109407917236306),(1005,53332622876737),(1006,262472305868950137102397882384),(1007,123708548628676),(1008,139644487041056),(1009,9002970490152766119957),(1010,8523595841),(1011,130300315705397),(1012,9150598491986426708088),(1013,136901345706132),(1014,572010484829167686),(1015,8486511172590022500448),(1016,7248535643),(1017,13825794191),(1018,17114652870),(1019,869299193499615293),(1020,9371981909726180876393),(1021,8523710556),(1022,604184865207614306663943946248),(1023,1153027618351874205),(1024,69827176357953),(1025,1148545463832027298),(1026,9187550532977523703905),(1027,1148555905367113890),(1028,35737685065760),(1029,62871743471248288087416968),(1030,127007888580741),(1031,15905800284),(1032,35738154770449),(1033,8559672094107072110613),(1034,69825498677280),(1035,67076048461901),(1036,7248240693),(1037,32947139699609123953328172),(1038,134153036538020),(1039,9003074084488598683816),(1040,47834460299284),(1041,67623992074260),(1042,1148548759816642722),(1043,59379735519302),(1044,6174695484),(1045,50583239688252),(1046,382843355278901268),(1047,8560262138232535318660),(1048,1098977826827509908),(1049,76775349875234925985120296),(1050,120960574963913),(1051,53332622876704),(1052,122602056810528),(1053,9445804950007846592688),(1054,69823350931488),(1055,17046446175),(1056,1044959372659425413),(1057,62870636653085369849487502),(1058,53332153073729),(1059,990909030104334517),(1060,50581561843732),(1061,468426593351049284),(1062,69825498357789),(1063,7674624745369370738828),(1064,990910679572709509),(1065,98966516015165),(1066,17114325164),(1067,8523620414),(1068,1153061707440677057),(1069,32989308690452),(1070,53332488675357),(1071,15503843526),(1072,53332488675393),(1073,40545916528959928319303275651009159238),(1074,9408884439714115428528),(1075,864776894657568821),(1076,67626274054214),(1077,136904768684213),(1078,53332153114689),(1079,7969714090555333836828),(1080,47834460495901),(1081,9445746397716005167305),(1082,69825901289545),(1083,495453140528324678),(1084,46734747344916),(1085,14161526950),(1086,123709957939393),(1087,8523538514),(1088,972894628238917765),(1089,314470321470415540720478142508),(1090,468430991665971238),(1091,50033618231368),(1092,9002983985007522218117),(1093,56630687973449),(1094,4949465081598539522601394424545442),(1095,12147925078),(1096,9445746394416664543327),(1097,9445746397715736682656),(1098,126455716839591),(1099,1035932379846680744),(1100,972888031169323141),(1102,12818833502),(1103,633902376145346312360340152390),(1104,1148544911525945506),(1105,127006345150639),(1106,56631157776457),(1107,69824693149725),(1108,35738154827823),(1109,140200686010534),(1111,1035937873579024425),(1112,9445746396616023728321),(1113,8523538494),(1114,972894631594852533),(1115,981900731069595780),(1117,831924723608170158329017245737),(1118,77380661366798127675728034),(1119,9408965508355497230498),(1120,1153061708783009985),(1121,972877036052947077),(1122,4058752127208035786790),(1123,77380661420818231446536354),(1124,120960574890165),(1125,1153052360450875568),(1127,292768063793995808),(1128,8301827554674377588872),(1129,8523538497),(1130,1153027620231053457),(1133,103915929854108),(1134,9445881514499107176614),(1135,200118431686700),(1137,8523726910),(1139,6510329885),(1140,69825498415133),(1141,14905541226988472623148),(1142,117110606307506),(1144,752158315597078564),(1145,17046528094),(1146,77380661420770947412713542),(1147,117110136447109),(1149,990909029500354717),(1151,131407143305415),(1152,876604),(1153,1121530463137833176),(1155,6174507067),(1156,6174498845),(1157,69827176046639),(1158,127558852591782),(1159,69825296998447),(1160,97926828689898649003040838),(1161,262470492148165809933201719312),(1162,1148539963723653282),(1163,468430990793400358),(1164,9371981927318366920809),(1165,6174548027),(1167,8486403092796035375156),(1168,869298644079485090),(1170,8560194582591139094664),(1171,35738289086493),(1172,69823350923296),(1173,1613989),(1174,4362559520),(1175,1148555359436914878),(1176,1144020420103487504),(1177,702614874492682272),(1178,604182447060917304153515196564),(1179,4538394495273078022217),(1180,85771571437601),(1181,1008927826794610843),(1182,14905446628855839596585),(1183,127558852821167),(1184,119860593524822),(1186,140203236270242),(1187,117110941851805),(1188,1148555359034261694),(1190,53332622442525),(1191,1153045214564786336),(1192,292763115588919313),(1193,7822068058931142991945),(1194,1153027620096704657),(1196,8523726942),(1197,66498484090639526938181777),(1198,4021732521227411881988),(1200,468430992672694351),(1203,9408911461311879643326),(1204,864757655888633920),(1205,67077457584181),(1207,14966915271),(1208,810723254305456144),(1210,53332622417937),(1211,122601385640006),(1213,73753182904654541010337960),(1214,16711843924),(1216,8523620381),(1217,9445746397714998100125),(1218,106115020243101),(1219,92368708640808),(1220,117112082866324),(1221,954851642225360912),(1223,53332488675408),(1225,3837386689776091471910),(1226,106114886017186),(1227,2089209),(1228,136905037242564),(1229,67076383842349),(1230,53332421566496),(1231,50581897322528),(1234,9003002018649834406021),(1235,972870438983278725),(1236,6510256195),(1238,8117540287063193264261),(1239,1040442025780912232),(1240,1153061709118496990),(1241,1153061707440578750),(1242,972891882211819653),(1245,67),(1246,51133398310982),(1250,1121499673456427156),(1252,7969952814319322701874),(1253,292763116192899092),(1255,9445746397715736690881),(1256,35737685082148),(1257,53332622811168),(1258,53330676531260),(1260,990910679573217476),(1261,8560302678878136598664),(1264,117110136520868),(1265,2040021),(1266,2040024),(1267,2040033),(1269,12148048020),(1270,149741855825782718108185127149784916967428),(1271,12148088980),(1272,981901280825409620),(1273,136903760986196),(1274,136349979156600),(1275,72241878047170969931948228),(1276,1148545463832068262),(1277,1556643),(1279,69825498456124),(1280,53332018757692),(1281,67076383744045),(1282,959377232287137928),(1284,53332622778385),(1285,50581092057133),(1288,15973802153),(1289,1071984268623061157),(1291,16711950517),(1292,1008926177124515936),(1294,4362584093),(1295,9408965508353349050450),(1296,1098994319703179412),(1298,6510272597),(1301,1153061705090981983),(1304,69826371133527),(1305,53332153114644),(1306,1153061709118496958),(1308,53332622712861),(1312,572004986935435337),(1313,46733271146525),(1317,120960574890117),(1320,292768064666411025),(1323,990910679572783237),(1328,32040297801484556246286402),(1329,436895898468065297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533913,get4 s2533913 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533913 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247a0bec62b0d41 0xa5c11e82490136 0x7dc37f866501ba 0xe6413381c903ea) (w 0x259a03fc6b300fe 0x26c37041bd8a1a 0x37414b823d0492 0x7d40fb86f70cba)) (q (w 0x1a1c1cc82670392 0x6f4359807f097a 0x1ef442a845b08b2 0x842dd859f02fa) (w 0x861da80090206 0x1fe33d84bd0d05 0x6f62758a610a9d 0x1b02133c0290dc1))) (q (q (w 0x99e13384c30052 0x18fc3fd8a0309f5 0x22404080030af2 0xbf43d343518b02) (w 0x4c217ec0090f7e 0x21fc39b41318752 0x841d481310773 0x5cc36941318206)) (q (w 0x5ce0b9826689d7 0x8424584bb1065 0x153e00484c30206 0x13ac17e835102e5) (w 0x130c4dd848b0976 0x205c1d4845d0012 0x40c098854f0b02 0x40c01083a90772)))) (q (q (q (w 0xb0446986fe8263 0x247c3bf86830d62 0xea425d86b305ce 0x12f401081031232) (w 0x1cba0b9c1310012 0x4c448c81730cd2 0x241d481030042 0x1cdc194872c8043)) (q (w 0x5ce20585988263 0xb9e2c183f10b31 0x1bea17ec2290459 0x1c14194c6f90042) (w 0x6dc1ac85ca86a3 0x1dcc4ac84651106 0x107421186868773 0xcce1ae833288bb))) (q (q (w 0xd661ac835712b1 0x28121aec24908d9 0x12a2236c04d0132 0x1d20d9c1b3036e) (w 0x50c455434f869e 0x153e478822c89d7 0x58a2bcc5e113b5 0x81e09282070442)) (q (w 0x84e09f830b0425 0x1fd2110c0ef0ffd 0x133c17c430b8fb2 0x10ac2b188888bd7) (w 0x111622286048857 0x1f722aac5551441 0x193a30dc407082a 0x2ba315c6e1008e))))) (q (q (q (q (w 0x36c01f47a18126 0x2ec01f47a788ce 0x100c2c384670f12 0x10fc3d9403f887e) (w 0x218c209879e8177 0x11cc285458788ca 0xd341c186050c8e 0xeb43d481b50b0e)) (q (w 0x1bac3b789930a92 0x161e17286e30dba 0x16ec2f287c30189 0xc4c0ce81ba8f7f) (w 0x1a4c28683bb0b62 0x18ac33741bb8b76 0x16ec06243138dc6 0x21ca062c6e70766))) (q (q (w 0x23ec371462b8b76 0xf12337c4010816 0x38440a42d985b2 0x15cc1c586db0f87) (w 0xe2e4f386e70816 0x1b8a310c40b0c41 0xe2e4f283e30716 0xe2e1c589970de1)) (q (w 0x1dea3ecc37d08d1 0x1dee31f832109f6 0xde6302864706f1 0x213a323c56d0de5) (w 0xf3c1e4481580ae 0x114c327809705b6 0x8437183dd0ada 0xe2c37786e70dca)))) (q (q (q (w 0x102c3e143cf8de2 0x20ce1e786f10dc6 0x1bc432b80df0895 0x134405484f8dca) (w 0x213c1d080f903f2 0x1b8c1e782f5127e 0x132424588330db6 0xbd4133842e85eb)) (q (w 0xbd61c586ef028a 0xe9c1e584010f4d 0xb6c21f86eb07a6 0x193c04b86e50ada) (w 0xbd437883cf0516 0xbd440086da85eb 0xbd637886e50b02 0xe2c217880d0c9d))) (q (q (w 0x193a1e7c2f50d82 0xf3c25d86f5024e 0xbd617a86c10d26 0x83624d813f041a) (w 0x156c1d389770b65 0x193e2df8858879f 0xeec2dd870b0179 0x201c2ea46f58a1a)) (q (w 0x15b407285d58312 0x39626485190916 0x16cc186857f102d 0x102c1e88435087a) (w 0xf3c07286e30752 0x1fd437a82df0dce 0xbec26485170a1a 0x1b9417a86eb0d26)))))) (q (q (q (q (q (w 0x284c24840e58916 0x14fc1b4880709fe 0x13143fa83090282 0xbd4349848b0912) (w 0x394133842f0ada 0x14341c5820d0dde 0x13140dd40e585ea 0x7c40cf86568377)) (q (w 0x116c05e850102da 0x1b941dd85bb0376 0x244c1ad80d2817b 0x21144e987790806) (w 0x75c0e5892d08ce 0x1b9c0708441052a 0x1b7437586e5017a 0xa0436d86c10316))) (q (q (w 0x834072826b10aa 0x16842ca40bd85ea 0xa5427d81ad0362 0x24b44cf87b104e2) (w 0x1b9a069c6050c7a 0x1bbc372802110da 0x234c37240e58716 0x6ee200883482db)) (q (w 0x1b94231856d0b0d 0x218442286e30802 0x1b941c586ef097a 0x1b940dd8860841b) (w 0x1ba410686e10dc6 0xc820ddc0e5017a 0x1854235420d869a 0xbd6209824d04cf)))) (q (q (q (w 0x1ad20ddc1bb0dcd 0x1a432b430d87ba 0x11f412680fb052e 0x212c181837b0836) (w 0xf7418682bf0602 0x6ec23086dd0dd6 0xbfc1f88401086a 0x39437186e505ca)) (q (w 0x1ba41c586ef097a 0xafc4ec4069817a 0x12f423e837b0602 0x3541d9838b0dde) (w 0x100437282e500d2 0x10d40dd80e50dc6 0x1bbc05e86e9097a 0x31437840698716))) (q (q (w 0x10d40dd846102da 0x1ba41c586ef097a 0x1b92062c0d5017a 0x6c4254430d8e32) (w 0xd5c069435b835a 0x18fc27d89110fe2 0x183c48d899f0bfe 0x115a069c4bd0e3a)) (q (w 0xc7418f850b10ee 0x17fc317864901a6 0x246c23086dd0dd6 0xe2c37784bd133e) (w 0x6cc1ad829481a7 0x1bbc25e80d30367 0x1a437480c50716 0x5b40dd82fb061a))))) (q (q (q (q (w 0x2522034c0bd01ca 0x3642bf829304d6 0x109433a88530b32 0x1a437083670802) (w 0x5b437881bb086a 0x1b82034c0e50dc6 0x1ba445280c58626 0x1b940dd8069017a)) (q (w 0x222c062406981ca 0x1b941d380bd0dd2 0x1ba2062c0e500d2 0x1b941d380bd0c16) (w 0x1a606286e700d2 0x218451c840103f5 0x1b8416886e30882 0x1b9406286e700d2))) (q (q (w 0x10ba034c0e50dc6 0x2f437484bf05a2 0x1652062c38b0dde 0x34e2078465067a) (w 0x36c3c7897110dd 0x110423380d501be 0x104c337867481cb 0x2417d80c501ca)) (q (w 0x1bbc05e86e9097e 0x229437040c58716 0x2f437480c502db 0x5b437440c58882) (w 0xce4489416d817a 0x11943b880df110e 0x1b8c20583a9106e 0x6ee22086dd0dd6)))) (q (q (q (w 0x104c33a80ef045d 0xbec0dd83b501ca 0x1ba406286c102da 0x110403486db017a) (w 0x2d448f40c58dca 0x12fc36080690db6 0xe2c37780bd0dd2 0x10bc1d987be816b)) (q (w 0x1a436d80b501fa 0x2d61c580c50dce 0xa9c26b88750dc1 0x2f437480b50de2) (w 0x31437380690db6 0x111c50440698dca 0x5400d8154816b 0x2f6207898e8037))) (q (q (w 0xbd2062c3330f21 0x27dc38540e581ce 0x3161d680c482db 0x170c15289210551) (w 0x11a40c784ee8377 0x243c21c875f13a6 0x38414a883d05aa 0x116c449418f84ea)) (q (w 0x209429189f683f7 0x1a2117c2810552 0x116c15a42a78d46 0xaa44ca8896856b) (w 0x107422c879685ab 0xc4e2f18068861b 0x6661ce84cf0331 0x25020c9c39d0325))))))) (q (q (q (q (q (q (w 0x250218fc45908b6 0x11fc241841d0722 0x102c33e435b8bca 0x8e40c443678826) (w 0xe2e01480688473 0x10aa16cc42305b1 0x29e2b880ab014e 0xf4a1d3c20513c1)) (q (w 0x2a437643b3887e 0x28c4e243cf8b86 0xa7e2b58205053e 0xfc6130836702dd) (w 0x2572215c241120d 0x108c16543418682 0x46e08d82068597 0x96a0dfc36f037d))) (q (q (w 0x17ac1ca420783de 0xc8c1f3804713b6 0xdc44da425b859e 0x101400680fd0906) (w 0x1d12167c39d0b8e 0xb3a1b7c7510042 0x1aa212dc25b07ce 0x41a081c6a50206)) (q (w 0x3f416083f70862 0x8433e42cf8b8e 0x40c16743958cfe 0x250401089f0859f) (w 0x64c07e82d487ef 0x26cc19a8199056e 0x64e2e3828110b2 0x9ac2cc823d0549)))) (q (q (q (w 0x100421a85810ee6 0x1c9c07e83df0906 0x64c1ec839d0b8e 0x64e12d82cf07b2) (w 0x1cf212dc3d90595 0x19c2152c7490042 0x8ba165c3d901fa 0x41c22f83490d56)) (q (w 0x171c07e83e710fa 0x40c1938323073a 0x40e2e381930596 0x171c07e83dd0bc9) (w 0xa0445987368327 0x26cc343422f84d6 0x2692165c5c710b2 0xb54319896f0aa6))) (q (q (w 0x1a1c29485350762 0x1e64458848508fe 0x1f1c3508461076a 0x16043e785c70552) (w 0x8f411782cb0e6e 0x1cac0c980fd0f8a 0x8be08186a10b8e 0x8bc39480210e55)) (q (w 0x176c0df422f8206 0x103442e872a837f 0x32c04542cb8cf6 0x162423380d30772) (w 0x65c2c084470ee6 0x4c4167c40b0ff6 0x1ffc2de87370e12 0x1a8439682cb01de))))) (q (q (q (q (w 0x2dc0604131845e 0x34c06283d2816f 0x20fc05d8a3107ae 0x126c39887090e56) (w 0x1cdc2c0822f0e5a 0xb2e4c0867a818b 0x200a062c5bd0189 0x1e2439b43358956)) (q (w 0x19ec11e8413066a 0x1a8406287ff0f8a 0xb2a062c22f0e5a 0x10d44ba42cb81de) (w 0xb2c39b82810a42 0x3e432e80ef0cf6 0x316117872d018a 0x1cac165c44111cd))) (q (q (w 0xf66077867b0e5a 0x1cdc33d823d11d1 0x814351894711da 0x1a84394872d00d2) (w 0x236c275873687bf 0x103610580b9109a 0xf5c1e983af05dd 0x18cc008872b107e)) (q (w 0x1e2420784030e62 0x31439b872f0847 0x16f4217c22f0e5a 0x8f4206867b0ffe) (w 0x1a8409883d907be 0x4c6062822f0e5a 0xf6409888970541 0x1cdc176822f018a)))) (q (q (q (w 0x1cb409887c50b7a 0x4c611783d90d42 0x1cdc17687f7085d 0x794117872d07b2) (w 0xbb635081310412 0xf7e14085bd0551 0x4c410481e505da 0x4c611783d90d42)) (q (w 0xa8411e84230e6d 0xbb63ba81f50e5e 0xbb413584470b4d 0x4c43ba87370b02) (w 0x8bc39680c507b2 0x5740ca821c818b 0x46c04d413184a2 0xe2435c84fa8237))) (q (q (w 0x9c15d4195867a 0xee2013c571078e 0x954121803f01a6 0xfe20985810f12) (w 0x90e3b985d90f11 0x191431a8575001d 0xfc420088c884ab 0x1d9c322416f82de)) (q (w 0x354051818102de 0x984473867e85db 0x11b43b38254867b 0x98419e816f1272) (w 0x6020b7c59f107e 0x8144768255012a 0x314176816f130a 0x8bc3d18069040a)))))) (q (q (q (q (q (w 0x228444a40c580d2 0x1cea0b7c2a30bb6 0x2a449a87470012 0x1fbc2ad83fd0146) (w 0x145435788c71182 0x5bc13085e309e6 0x16f435189151156 0x814356875b0502)) (q (w 0x24d41b384668303 0xff406a80a30152 0x231c46084350ab6 0x8142de86a3122a) (w 0x4ec12f822904c2 0x70e08685e30386 0x19042fc84f902f1 0x1294253835f0a16))) (q (q (w 0x166448485430b06 0x1a2c3b184130b3a 0x70c3b487250ff2 0x8a40d588a30276) (w 0x814097810d0bc6 0x97c130823d0302 0x22ac35f82fc8303 0x606102825f0302)) (q (w 0x1d1400f85711039 0x1afc08d87f88387 0x1d4208dc0290976 0x6040e1811b0012) (w 0x27ec0b7411b845e 0xa042de816f9156 0x8bc06281810236 0x25aa062c069040a)))) (q (q (q (w 0x149c109411b8b02 0x60624584c7044a 0xa403481fd13a1 0xf8c4be41c38226) (w 0x14742cd85ce8427 0x122c2638805071e 0x84c01480690492 0x20aa109c4c70fa2)) (q (w 0x28c437d42559026 0x1c1c26388050a06 0xbb6003848b0202 0xbb20c0c1810999) (w 0x151c4b542138426 0x1bf42dc874685db 0x40400383db067b 0x46c3ad43898916))) (q (q (w 0x85208dc0690dfa 0x46a1c7c24905da 0xa44cc84f707d2 0x46e2458101000e) (w 0x163c1ff81c30ac9 0xb7403d8327018e 0x207c015817f077a 0x25ac27b849112f6)) (q (w 0x1d1c1d4878d05f6 0x160426385670ae6 0x1d6c39d877f0d02 0xfa437e848b0202) (w 0x46c15f80070712 0xcf2014c02900d2 0x1c08080291206 0xa6109848b0ace))))) (q (q (q (q (w 0xa601481811421 0x17fa063c39b0909 0xbb410b41018496 0x60614388a28237) (w 0x1de20e1c27f1145 0x24b414b81d10396 0x12da109c44101c2 0xe742bc427f86ee)) (q (w 0xbb649d80c0850f 0xaca17ac2e705e9 0x95442442b3886e 0x22da12ac40b0492) (w 0x127c3614327801a 0x31e07a80c6867b 0x165a1bbc0070ded 0x31a157c251055e))) (q (q (w 0xb4c18d40c7884e 0x98613080688637 0x203a1c4c4410d9d 0xe6e2d5853d0afe) (w 0x1b321dcc0931311 0x7e446a43bd8882 0xa0450486550b7a 0x18c21dec6c9077a)) (q (w 0x102c36583d99496 0x21741dec401077a 0x289436643db8d9a 0xac41f086c887e3) (w 0x34c020861f015e 0x37c2a283550caa 0x119c23283d307ae 0x18c415980110882)))) (q (q (q (w 0x3bc04986d30d8a 0xf6c33986cd077a 0xef636c83f10d96 0x120c242845b0b51) (w 0xed41de879287b7 0x34422c847e87e3 0x17941ed83910b52 0x16fc1f880fd07b7)) (q (w 0xfc636c83bd0d9e 0xffe36580210d99 0x1b3c00386d707e2 0x40c36b43bd877a) (w 0xb3c3c44103800e 0xfc636282cf8816 0x10361de81030d9e 0xf66365840107b1))) (q (q (w 0x1954049804d015d 0x35406d80df0ce6 0x1b2c1f083d908ce 0xef408186cf088e) (w 0x22c3d840db881a 0x65c13c80cb06b2 0x1664233846501a6 0x102c2c087fb0ee6)) (q (w 0x1b32045c4470ebe 0xde2065c6cb0012 0x63a081c37d08c6 0xb442e6418f888e) (w 0x133c432419787c2 0x92404f806886f3 0x1f6204fc6c3067a 0x218436143d9887a)))))))) (q (q (q (q (q (q (q (w 0x244034440d800e 0x108e03d8a328123 0xf1c1e280830aa9 0x119a041c0690ad2) (w 0x295c318442f8806 0x103420084130ce6 0x1b0c43686cb07c6 0x1534157440d800e)) (q (w 0x10e630187b0886f 0xb62206c40d0d99 0x1eaa16cc3dd012e 0xdac2cb807b1046) (w 0x7542bb863909f6 0xa6432a8293052e 0x16ec19b86d307ba 0xa2c19e883d0db2))) (q (q (w 0x6341f942998d96 0x9143ca829712d6 0x9161328068831b 0x1a208ec11d00d1) (w 0x96403442238446 0x97e12f806884b3 0x1a204cc09900d1 0x15bc034421f843e)) (q (w 0x25604a806884cb 0x1a21b5c57100d1 0x81403441238246 0x9a61058268840b) (w 0x1a2092c12500d1 0x82c096412b8256 0xfce40e8068825b 0x1a212ec25d00d1)))) (q (q (q (w 0x22d403444578fd6 0x11b6418806888c7 0x236a23ec88900d1 0x1e9403444918416) (w 0x12ae4648068893f 0x1a225bc61d00d1 0x82c0c144c793c2 0x13264f780688307)) (q (w 0x1a2266c9eb00d1 0x23dc03444eb9186 0x13ce3b3806889df 0x1a204dc09b00d1) (w 0xd9403444f98bbe 0x14063da806886cb 0x1a20efc1df00d1 0x43c0344519942e))) (q (q (w 0x17e105805e821f 0x1a21e1c3c300d1 0x168c034451d908e 0xe9e1d380688a47) (w 0x1a214fc29f00d1 0x6ec034452790d6 0x14a644780688377 0x1a2053c0a700d1)) (q (w 0xf3c0344027804e 0x65e105819680d3 0x82e1ce84d70631 0xf3e04485930439) (w 0x13e43bf82c10729 0x14d6354873901fa 0x225a2a9c6a90581 0x1f1c0f282350e9a))))) (q (q (q (q (w 0xff43b9826b0552 0xf743e2835b086a 0x14d41d886a901fa 0xe444a088590ea2) (w 0x1e243a842358b8e 0xd6c242831f0802 0x171c29a80fd07ba 0x64c33f8253046a)) (q (w 0x13e20c9c5350aa6 0x64e354819301fa 0x116c14085bf067d 0x64e0c98746846b) (w 0x1d1c0c985c50e9d 0xcfe089821e8327 0x1a9a080c23f0201 0x21421adc459083e))) (q (q (w 0x94c42443fd812e 0xccc15785ca8aa7 0x16041eb87850f3a 0x87e04a821e855f) (w 0x5722aac25309e9 0x454128814f0322 0x15a61ca86888acb 0x2bc2b5c04b130d)) (q (w 0x194c4d386548adf 0x3bc2b7846701be 0x1e1c339456f8882 0x15d41f6856f00fe) (w 0x842058a3300f6 0x2426182fb076a 0x1b3c3c387528adf 0x130c01082fb0ade)))) (q (q (q (w 0x1c8a2b7c009097a 0x7b40fc8525003a 0x12c42f9866b0fe6 0x35406f885f121a) (w 0x260422582df0d12 0x24fc401876d0fda 0x1d8435d848b098a 0x127e132849e83db)) (q (w 0xea4220876f03d9 0x1d6435d82c083db 0x13e41d485dd03da 0x7b43ac80fd0d76) (w 0x282433541ed8ade 0x7b60f6874e8a4b 0x4f22b7c1150ed5 0xc8e191832d0862))) (q (q (w 0xb3427e84d7091d 0x10c61a184fa865b 0x13ee124859912d6 0x3bc3dc81490cfd) (w 0x279c3a745718df6 0x15e627986448aeb 0x1d42034c069053d 0x1d1c3a7815f132e)) (q (w 0x27cc041429f8aea 0x104c205879f0e72 0x1d3c2ba87470802 0x161e4cb874e8107) (w 0x1d1c14f80830f85 0x20e2c387510aea 0x1d3c04180070df5 0x5c421888188107)))))) (q (q (q (q (q (w 0x3540778932853f 0x1aa42908335086a 0xcd614081930b7a 0x2502218c8390325) (w 0x189c101858b040e 0x1cac26b81db0862 0x1aa414d85710826 0x19fc06a81930b7a)) (q (w 0x1bec07c866101de 0x16f41408335037e 0xb52101c6a90df6 0xa0419a82030eea) (w 0x80e37d85bd0d52 0x19cc233843d05e9 0x81e36686cf067a 0x61c1b683e10d39))) (q (q (w 0xd141c683268537 0xbd61d8829b05ab 0x65e17a84d7032d 0xc5c1a38369064d) (w 0xb442b684df0f36 0xdb41d8855f07c2 0x65e0cb829b030e 0xa6c0cb82d50955)) (q (w 0xae418841978762 0xb5649c846a8537 0xee416a85530d01 0xdec20087cd00f6) (w 0xa6c1d0839d106a 0x61c2b6808d09ae 0xb441f0819708c6 0xa6e426876c832f)))) (q (q (q (w 0xc9a168c2850b59 0xcb450c42d58762 0x1d3a17ac5590b16 0x9f42d643118882) (w 0x46e124811a84fb 0x19cc07386c5040d 0x2e420986cf0d86 0x65c359420788c2)) (q (w 0xc3c24d82ae864f 0xaa424881e50412 0x171c3af84f90f8a 0x9ac3d9868f01fa) (w 0xabe36183bd0ee6 0xabc367884d007d 0x1b1436986c3077a 0xdfc03542af8ce6))) (q (q (w 0xeec359406180c2 0xb0c1c280d1060e 0x1ae3648039066e 0xeb42c1840907e9) (w 0x18403587b10162 0x26cc158803900a6 0x754135892d0bf6 0xa5c1498655035e)) (q (w 0x16ec1ed80d501f6 0x1b3c3c988d30db2 0x1b4c157824d1472 0x19cc36483b50d8a) (w 0x2bc34785a48073 0x1b62029c98701f6 0x16ec4d940618d1a 0x1064204871280d7))))) (q (q (q (q (w 0x9ac03586d90f12 0x38c011829303aa 0x1b1436986c3067a 0xe2058c67306a6) (w 0x1b341c885c71122 0x195405880fd01b6 0x171c09e405380a6 0x2c6029842501ee)) (q (w 0x2c403088d30d85 0x14e3668053084a 0xef422982c10071 0x186366868f01b6) (w 0x160403088010d85 0x63434c40b18d9a 0xf141e1807b013e 0x6cc15f8015006a))) (q (q (w 0xc9c1728301060a 0xb5432a83bb0da2 0xdec1cc83a301a2 0x14c2d486c50da6) (w 0xf6c06a80610d86 0x1b3405886d90b76 0x10d40788038802b 0x1b34364801508f6)) (q (w 0x16ec1ed80530b52 0xa6200ac0b10db2 0x1164068825b0126 0xf6c06a80150c56) (w 0x1b0c05886d90b76 0x14c2d483b500c2 0xb42e9401587ba 0xd62798630805b)))) (q (q (q (w 0x18043d8838103b1 0x10bc4968577035e 0x634404829313a6 0x9240708039908a) (w 0x50424340538882 0x11cc368853903f2 0x22cc504826b0caa 0x36c1de80ef0d92)) (q (w 0x19cc22080530d86 0x1b3c362868f0da6 0xef2029c035002a 0xd40298207109a) (w 0x5636680150d9e 0x28e201ac4470ebd 0x160c23580e506ae 0x1b5a029c4130b32))) (q (q (w 0x1b3a030c0150af6 0x5436b8061081a 0xc60188136802b 0x36c24d86b30195) (w 0x1b0c00386d7002a 0xfc436540618fca 0x1b0a04fc6cf002a 0x1b2c03083bd0fb6)) (q (w 0x279c36b40b1802a 0x32e00a86cb0042 0x16dc1f2876f0d91 0x1b341d480210dae) (w 0x18436c80b10d9e 0xffa030c0150d96 0x2c601486d7002a 0x27e04f80610da2))))))) (q (q (q (q (q (q (w 0x1b3c00a87db0d95 0x27c1de80b10d86 0xe2a030c0610da2 0x1154190409f84aa) (w 0x6b42d040b1889a 0x841c440d19216 0x5436586cd00c2 0x1b3c06586cc802b)) (q (w 0x5600a86d7081a 0x23ac2fe850711c5 0x32e2a38a0a80c3 0x10b4012834905d9) (w 0x1cd4452874e81b7 0x187c3ee817681cb 0x1414227836081ef 0x37c233413786b2))) (q (q (w 0x5de4dd808a827b 0x520d6ca110029 0x81e11e809b8136 0x8fc48d83b710b5) (w 0xa66200839a847f 0xabe3bc85370875 0xb2161c4c50431 0x4e18383010026)) (q (w 0x52016c0db0191 0x5ac00a40db824a 0xbb607586b0824b 0xb3a193c4c30189) (w 0x254c23542cf9376 0x19aa196c0d501f2 0x10fc3b9433589d6 0x15442ae8222866f)))) (q (q (q (w 0xcf6220873a8447 0xd16075849d0d61 0x198a1a3c10f0d49 0x35e49c868101ae) (w 0x218a1a4c1970cf5 0x19321acc44f06b2 0x1a40dd436189e6 0x774114850100d3)) (q (w 0x1d120ddc49f04be 0x3143c4832d054e 0x9841b3823d068e 0xc9c00441dd893e) (w 0x6ec264801503ba 0x287a0eec57906c2 0x166400f857f038a 0x71610287891052))) (q (q (w 0x7c15380a9004d 0x1004209868308e6 0x15e40628361038a 0xe9c1da8261047a) (w 0xc4c0e1825f0452 0x81424f81dd021e 0x8a403440278a02 0x127c12f81dd021e)) (q (w 0xd1c27c4027804e 0x9c07e81bb0042 0x3ac27c40278af2 0x314391406981fa) (w 0x6ee0038027012a 0x12fc00441c585f6 0x104c19682a683bb 0x1a439d879f01d6))))) (q (q (q (q (w 0x9c0e287ad0132 0x1d1421f803e838b 0x1e7c4dd828b038a 0x9c04c873b0e7e) (w 0x2201fc57900d2 0x9a0e2c76d1232 0x9862bc803f0846 0x6ec13086790eb1)) (q (w 0x15e4034803f000e 0x28cc43c8680807f 0xea4013809100f6 0x1ec2c285790042) (w 0x12dc2bc80270122 0x20843414069804e 0xfc03480290e7a 0x9c03d80910132))) (q (q (w 0x137400a40278af2 0x94c209859c807f 0x6ee504865080d3 0x20ea0b3c1670029) (w 0x1fd428683091142 0xbd2130c4c50b7a 0x1ab426282610a2e 0xa042d685590aa2)) (q (w 0x6a2153c5bd0a1a 0x4ec12e41a983de 0xbd610289fb045a 0x2da193c2db0cb5) (w 0x2de0bf824500ae 0x36433e80770cfd 0x5ac26383650976 0x8140bd81e9023a)))) (q (q (q (w 0x115c2b440778096 0x5ae0ef81230d02 0xcac0fb87f300e5 0x5aa025c04b0c9a) (w 0x364025809509de 0x81403b8285045a 0x12e070828b019e 0x8ac17a856901ad)) (q (w 0x11410f845709da 0x81404a812309de 0x1cc06e865280e7 0xa2c067804b01b2) (w 0x1ce19a87228097 0x3c15b81290c69 0x13ac053865e80ef 0x29e3cf80af00ee))) (q (q (w 0x8433084eb0c89 0x1ce2918073014e 0x140401084f300ed 0x33c03983e90af2) (w 0x35406c80dd0516 0x8b40e0830e80e7 0x2dc0208285112e 0x198c326809100aa)) (q (w 0x33c10280730d02 0x12c06c80dd0516 0x3a025c0d501c2 0x15a2039c09501b2) (w 0x2561ee83e901b2 0x37400780410ca1 0x1cc06a80af01b2 0x8432f4073812a)))))) (q (q (q (q (q (w 0x1b1a04ac6610cd6 0xcac19880210a32 0x13cc2bc8077064a 0x1da053c28b019e) (w 0x29a057c6450042 0x1932039c0730172 0x38411340a781c2 0x1cc27980a6816f)) (q (w 0x29e1c5875280e7 0xbb205cc4c505d9 0xaf43ea851f0966 0xadc05c82b7021a) (w 0x2e605c82b681af 0x120c2f0827f095d 0xbb41ee80fd090a 0x171c15b810d0172))) (q (q (w 0x2e615b80cf01ae 0x159c08883e505b9 0x8435d85c109aa 0xadc32280b90c6a) (w 0x35e173842e8173 0xbb406784d10bdd 0x28430c86368223 0x434261801502ba)) (q (w 0x13dc0c386331256 0x28625d82b70faa 0x54112852f0dbd 0x1aec014864b0982) (w 0x61c3ea86330142 0x24ac25d82b7021a 0x48e31086a88143 0x18d20b5c1110029)))) (q (q (q (w 0xadc15f80a10246 0x12ec1a280b90c9a 0xd2c15b40a1856e 0x13dc37982ec8247) (w 0xb20bdc40b0eee 0xbb407789af004a 0x94c03d8637001e 0x28041e0823d0492)) (q (w 0x18d4205817b04ca 0x2e4326892b057e 0xadc09187230142 0x6f403c8012804b) (w 0x100c081820f0642 0x13dc3fd815d081e 0x2fc323858107f2 0x18b407582ed021e))) (q (q (w 0x18cc49582bf055a 0x2e43268025030e 0xbca016c0a1056e 0xc1c18080bb0c2e) (w 0x100c08187b10c3e 0x13dc3fd8819081e 0x542c0813107f2 0x44408780bf0c8e)) (q (w 0x18b401680eb05da 0x28449582bf055a 0xadc01281870c66 0x52012c0b90c9a) (w 0x16ec15a402d89c6 0x2361f0808c80f3 0xbf2050c0f303c5 0x139c2e440b9840a))))) (q (q (q (q (w 0x43e27487908207 0x1b2088c4e71035 0x6c4068406d80aa 0x48e205861a81a3) (w 0x4da0bdc5810589 0x8e4111413785d6 0x5fe2ae855108da 0x520c3c1e70029)) (q (w 0x47c00a41b183d6 0x47608e8014823f 0x520dec1f30029 0x136400a41c183ea) (w 0x78e265801483bf 0x520f3c4d30029 0x55c00a41e983ee 0x7860f0801482af))) (q (q (w 0x52027c04f0029 0x11400a405180a2 0x10e0218014808b 0x5209dc13b0029) (w 0x48400a413f827e 0x49e09380148243 0x52024c0490029 0x56c00a415982b2)) (q (w 0x58e0b1801482b7 0x520b0c1610029 0x59400a416982d2 0x50e0a28142802b) (w 0x572096c1450259 0x1f020a2c2510ade 0x36c24a41658806 0x68c09641eb84ca)))) (q (q (q (w 0x159c2e78495025b 0x1254096848e8347 0x192c09f84b4825b 0x7d60e0816883e7) (w 0x24920fbc2550c6d 0x1be2027c02d009e 0xc5a107c6f7032e 0x125210fc051005a)) (q (w 0x492111c1df0ada 0x78c0b140ad815a 0x436085810d05da 0x58e0778229090d) (w 0x298c007813b03ee 0xdec32686530242 0x1f7c027812502d2 0x18cc0f58051062a))) (q (q (w 0xaf401284bb097a 0x13e31a810d0572 0xb42086c3e1062d 0x7c28185bd100e) (w 0x94c085815d0952 0xe3c31b8163001e 0xe7c0f582e509ee 0x4ec32584bd0c8a)) (q (w 0x44c15e8121027e 0x4bc1da832b0662 0x56c086863302ae 0x9408582b902b2) (w 0xa241f182c6821b 0xaec012810d0e46 0x56c0858331064a 0x18dc0e0804e821b))))))))) (q (q (q (q (q (q (q (q (w 0x191400484bf04aa 0x5660cb863509ae 0x56e06d81dd0c89 0x56a0eec0090c89) (w 0x192c0cb863502b2 0x56615e82b9005e 0x77425d84bf03d5 0xae4017864b004a)) (q (w 0x147c13e415b857a 0x18dc2a884ff0a5a 0x95424a8493062a 0x9425d84bf00a2) (w 0xaf415c802f0c96 0xbe0ee815b02b2 0x56614085bd037d 0xbe01781970c69))) (q (q (w 0x18da0adc281037d 0x56611e824902b2 0x6fe2de828111b9 0xe7c27b83d50b2d) (w 0x8720fbc2bd03be 0xb42112c4f50fc6 0x146c27f85970afe 0x44c24b84f70a56)) (q (w 0xb940fb812d044a 0x564319856d0c8a 0x126c15e8025005e 0x3ac19583310576) (w 0x18cc239864481d7 0x3ae0758727032e 0xaac154823304d1 0x56609480fd0b8e)))) (q (q (q (w 0x8f4150823b0181 0x3bc1e584010b3a 0x1934034800f0126 0x5a42b5805d02b2) (w 0xcc41c786370382 0x48427b84fd0576 0x123c0858113021a 0x942b681df0446)) (q (w 0x65c319405d857a 0x3ac32540c18986 0x942b6812d098a 0x152a075c05d057a) (w 0x87410b824f022e 0x3c1e4825300f6 0x3ac326812907ba 0xbb432582bb05ca))) (q (q (w 0x15b4319812d098a 0x9431682ad032e 0x191402e80c1057a 0x19144308636801f) (w 0xf7428e864d0802 0x9c06782bb0792 0x94007809906d6 0x940ef81ea801f)) (q (w 0x1fec393405d857a 0x123c32584f70fea 0x2420584bb097e 0x9941fb86450c9a) (w 0xc94198832b00ba 0x9401380cf0572 0x1760078635057a 0x22c39380bf005d))))) (q (q (q (q (w 0xab425f84c30c66 0x77400786350c5a 0x1912017c00f0c6a 0x18d4017864d0042) (w 0x13c0f9402f801e 0x12ec12a86370382 0x18d415e86450012 0x5ac15c805d001e)) (q (w 0xfdc326404f805e 0xc94198832b009e 0x3e007802f02d6 0x1c9a017c03f0309) (w 0x18dc2be85b50f86 0x18d4205803f000e 0x9415d83250512 0x193401482ed0662))) (q (q (w 0xfe0078723005e 0xb943f689970e4d 0xfac3228633009f 0x19341448635007e) (w 0xaec3258025005e 0xa41768331064a 0x18d2017c00f0e46 0x19143268633009e)) (q (w 0x192c1f483eb07c6 0xfe00787230052 0x9401782bd0345 0x1c8c293800f0e46) (w 0x1c8c26a803f001e 0xb9c133400f801e 0x2342017c46b06ae 0x1bfa01fc1e901ea)))) (q (q (q (w 0x622014c029000e 0xc6a027c1b103c2 0xb418c405d87c2 0x4fc45540bf80a2) (w 0x13f416b84928183 0x171c0ef8540819f 0x3ae1cc84fd0382 0x1d4207ac71f0bf9)) (q (w 0x1141d2410b82ba 0xb94442888a821b 0x56609f84b8825b 0xac4000803b09e1) (w 0x5c10b40018be2 0x9040ff8533002f 0x5820b5c5e702f2 0x9d41d54185823e))) (q (q (w 0x68e21489ac8313 0x1cb200ac1270029 0x28c49a41dd832e 0x7862a8855b0b16) (w 0x21020f5c1430459 0x7ce0f1848b024e 0xb40fbc05d105d 0x876440800e842f)) (q (w 0x1c37e89970b71 0x246c14f80728447 0x8c20d42259252 0x18449e899b01ee) (w 0x1ebc302863d044a 0x242c082e50892 0x7743aa8715026e 0x88c3ac80090e76)))))) (q (q (q (q (q (w 0x8960ee873a80c3 0x64440480db074d 0x3dc07187150222 0x112439d824d02ba) (w 0x89417287af026e 0x243aa871500c2 0x442030c2230eb2 0x18420d87fb1336)) (q (w 0x89417284490f5e 0x1c5409b80090b02 0x18611187590eaa 0x88c3ac80090449) (w 0x1e6402882168323 0x126c35688750e5a 0x88c3ac80090e76 0x187c22982b0842f))) (q (q (w 0x64417287af0892 0x89e3aa8715026e 0x55409988bb0f61 0xec2998151060a) (w 0x1d542fb8625022e 0x11243d782270e2a 0x85c09b819105ca 0xee03086fd004e)) (q (w 0x65c39d83a90cd1 0x1d6401d84bd0e5a 0x36c266403b8446 0x36e093800e80c3) (w 0xec3a9845302b1 0x556022800e82a3 0x172a0c8c03b014d 0x1e141eb874106be)))) (q (q (q (w 0x1d7c3d989590322 0xee01d815108a6 0x24439d88210d01 0x233c030807b0132) (w 0x5a204cc07304e2 0x19320a8c13f03c6 0x77c0c8c125024e 0x7240e786630ad6)) (q (w 0x22a20e7c2491152 0x26412481cf0396 0x23140ee40998dfa 0x88c3ac80090e76) (w 0x21c20b821a839f 0xa9c3ad41dd84a6 0x89e04c82178076 0x73c2818143037d))) (q (q (w 0x89c3a98133097e 0xec3ad82230eb2 0x7820a1c0990356 0x16b42f682a90152) (w 0x1ab428185bd0382 0x23439641bf8356 0x2cc43b800f05ca 0x6fc0e7812f10f6)) (q (w 0x88c3ac80090e76 0x50c04c803b0eb6 0x1440e08190837f 0x6fc25d84bd0e5a) (w 0x2640a182230eb2 0xec3ad82810ea6 0x1140c241918132 0x158c2ea800f030e))))) (q (q (q (q (w 0x30409f85570ac2 0x6ac04c81430322 0x26601d875b0d5a 0x892060c24110b5) (w 0x1d4c25f8009025a 0x50e1118759042e 0x21dc21a8503011d 0x61639682e507ae)) (q (w 0x4bc43d80b3011a 0x1cec140864d0286 0x88c3ac84bf0012 0x85c3a9803b0eb6) (w 0x23c21a88a4811b 0xa040cb8184811f 0x85c3a9803b0eb6 0x88c3ac80090e76))) (q (q (w 0x1440fa4143825e 0x12ec25e872d030b 0x88c3ac812f0286 0x50e04682170ea6) (w 0x494340811303b9 0x65c0e0873b0506 0x1d6c35684bb0b7a 0x23402880270076)) (q (w 0x240cb873a830f 0x88c3ac872d030e 0x44c48b8214830f 0x12f41728143024a) (w 0x94c10b8753030e 0x1ab42de82830d02 0x9c01d875b011a 0x77a013c2230eb2)))) (q (q (q (w 0x5540134143811a 0x2340e0808d0286 0x4fc0968752804f 0xbfc48d408d825e) (w 0x19040c585f902f2 0xd8c047850b10aa 0x222c4528503075a 0xae2047c2e510ee)) (q (w 0x78c0a889f9008a 0x1c54046808f0ea6 0x1bf404c87550d5a 0x23601d875b004e) (w 0x144016815103ed 0x1cec046872d0f32 0x88c3ac86ad0012 0x36e06d8124811b))) (q (q (w 0x1d4c25e872d00a2 0x5a2096c4bb027e 0x23425d812d02aa 0x13ca046c2230eb2) (w 0x1bf400780b71012 0x2340f481c9004e 0x13fc403853e811b 0x12240a086470fea)) (q (w 0x1d6c356888b0ea6 0x2de0cb872d0076 0x153a096c88b0ea5 0x40c0c581d1050a) (w 0x13d429981fd0686 0x4b20a1c24913a2 0x50c089812d8c8e 0xec3ad86ad09ee))))))) (q (q (q (q (q (q (w 0x130c01386fd0132 0x1d6404681970e5a 0x13fc09641438446 0xe3c08980b710aa) (w 0x1d6c0cb872d0286 0x1cec01386fd0076 0x25841758910816f 0x18443968753115e)) (q (w 0x18f40cb86470c0a 0x13ec08984f70686 0x27443a0896b0b32 0x15342a28549075a) (w 0x1d5438a873b016e 0x9c37e8249011a 0x18ea05bc2230eb2 0x22fa096c1150422))) (q (q (w 0x40c0a0818b100e 0x1ab42c8812d0a66 0x45407a412d8ea6 0x10d4096838f0c06) (w 0x20ac16f841507a2 0x204c28684890fea 0xea425d84bf0ea6 0x1c5412480b70012)) (q (w 0x26401d875b0eaa 0x1d6401386fd011a 0x12fc053403b8446 0x88c3ac808d014f) (w 0xee01d8360816f 0x1cec1d3812b0c99 0x88c3ac80b70012 0x131409787fc816f)))) (q (q (q (w 0x40a07ac4890916 0x46c42480c10686 0xec05b82490eae 0x9c37e8099011a) (w 0x4fc0f1890c804f 0xa04102816e8077 0xc4c09d80b88133 0x41402740b784be)) (q (w 0x34007404f82ae 0x13fc0d88540801b 0x131438540b983be 0x4160ce81b88183) (w 0x144a08ac50d0432 0xc34006411b8722 0x4ae1ee80fd0bca 0x4b620e84590901))) (q (q (w 0x3a0a1c3dd139d 0x1454465400b8016 0x27ec12c831303ca 0x3204cc2810132) (w 0x179423f8391083a 0x50e1ee80fd0286 0x7040f2820903d5 0x43400741578552)) (q (w 0x26e05b809a821b 0xa8c1f9811d0451 0x1f2205bc1c1016e 0x7941d282090066) (w 0x3f4154800f0392 0x81423e800e823b 0x5be4b486f882d3 0x4a0bcc0270e8d))))) (q (q (q (q (w 0x119a009c081076e 0x9242058081805e 0x81c01741879376 0x26ec0c3840b08ce) (w 0x28c0b4402f81c2 0x1861328061014a 0x492052c4bb04a9 0x1634040416982aa)) (q (w 0x10e2040c70d06ce 0xf640d9899d0222 0x12f4172818d091a 0x184386873f01c2) (w 0xbc394873d0e72 0x1bfc25e816e805f 0x1d1a017c02f0dee 0x1d4c25e81878012))) (q (q (w 0xbe017873b0e5a 0x1ac2d7858b07ed 0x15c01f41918b76 0x9ac1ae80950ad6) (w 0x15cc4c187bd0322 0xfe078800b0b76 0xfc18f805b015d 0x843bf83950016)) (q (w 0x842bc403f805e 0x23a01fc02f007e 0x1ea4253812f036a 0x1cfc2cf888b0a92) (w 0x1ce417284bd0e1a 0xfe01f87290e7a 0xbe01f8329005d 0x94c10d811302d1)))) (q (q (q (w 0xa0c205807f010e 0x16f40e0800b011a 0xa2c10180090976 0xcf41eb403f805e) (w 0x1cf439c872905ca 0x201c47a403f807e 0x1ac07583f680ff 0xbc01f82810c9e)) (q (w 0x5f413280b6807f 0x167c2de82030012 0x236017803f0516 0xfc04686a50135) (w 0xb412a402f805e 0x3a01fc02f02f2 0xe54046c0f11132 0x232047c3e70efe))) (q (q (w 0x23c017408d87ce 0xce44c7403f807e 0x28cc3b8801904f6 0x1c0417d88870c42) (w 0x1bec37e840b0752 0x15cc01f86ff06a2 0x39c0404019805e 0x76201fc6f90cfa)) (q (w 0x15dc0d783810c02 0x2024496829302ea 0x21144e9842f031a 0x1c3439f833d01c2) (w 0x1ce417d82490e76 0x13c21940818df2 0x1ac22c83f7072e 0x16ec05c88550f7a)))))) (q (q (q (q (q (w 0x2c00c8081073a 0x14d200cc061005e 0x2a410f404f8042 0xb402881251256) (w 0x7042de82810552 0xbc01681db05f2 0x6600c81c10b7a 0xf9c07e82870415)) (q (w 0x1222017c02d00a2 0x20600c8061827e 0x1a62047c0ed12b5 0xcfc0a7409b865e) (w 0x814116812f0a52 0x2de24682ae8153 0xbba075c0e11011 0x442a283af01a6))) (q (q (w 0x18d415983d307ae 0xa0446a40118e7e 0x22400d882c825f 0x3ac0bc401b822e) (w 0x1f6c0b2844481d7 0x92c2fe89a9046e 0x21843a580e1052e 0x53e205826d04e2)) (q (w 0x3ac0a780a7030d 0x16f411040a78102 0x80a075c6ff0d06 0x61a0a7c0a7144a) (w 0x1bf41538753097e 0x29e04080a7029e 0x102c50088df0b39 0x165c20a8102829f)))) (q (q (q (w 0x140c4f641698b32 0x28d42d68005054a 0x15fc2a1801b0136 0x9ac14b816900e6) (w 0x29c01087110b76 0x175c138826d0102 0x8f412480a8800b 0x29c010826b000a)) (q (w 0x133c08240058102 0x16ec2868a3506f2 0x1d2c002401b873a 0x80a002c0a70042) (w 0x29c00280a98042 0xa9400d872a800b 0x20400584bf0986 0x16403d805e8037))) (q (q (w 0x2541ca8757084e 0x204406a80d900e6 0x2042b9824b052e 0x1ef418f804f0406) (w 0x6c002818b0b76 0x2c13580a70042 0xa441248072800b 0x80c002c005052a)) (q (w 0x1dfc075404f8012 0x12fc00586ff018a 0x1bf2053c0810986 0x12ec00588030616) (w 0x31605382030752 0xa92002c04f000a 0x140278081097e 0x1cac1ce88bc820b))))) (q (q (q (q (w 0x12ec00581050a1a 0x6c2dd80810986 0x16002804f0042 0x4440a682e30605) (w 0x246c11f85330686 0x13944dd81d10c06 0x150c09a401b8492 0x6c2fd81690136)) (q (w 0xf3c4dd81d10396 0xdf43bd401b8492 0xa3411b846b07f6 0x17fc3118639029e) (w 0x102c48d85fd0ba2 0x75c0e581d11352 0x1d2c1018747009f 0x26e00280810012))) (q (q (w 0x29c3a9875d009d 0x14040809b097e 0x31404d84bb013e 0x15e2027c1790136) (w 0xc7a00dc74b0036 0x41c4a7804d069e 0x72407d801b0e56 0x2541d185bb0042)) (q (w 0x1404081d70ae6 0x724161804f054a 0x75c2b980950746 0x6e02780050102) (w 0x12ec25f82190549 0x75c04a83a30036 0x140e480810ae6 0x1602780a9009e)))) (q (q (q (w 0xa5c0c681af016d 0x6e07089d504da 0x1cf439d833d0021 0x1ce2008c0050e72) (w 0x274c081404f800a 0x15fc19e896b04da 0xa4c0e5826b125e 0x924027818d1012)) (q (w 0x14040873b0022 0x256002873b01c2 0x68414e898b0191 0x5fc49788bf04d6) (w 0x2440c0836504ba 0x143400588610802 0x81400280810e76 0x4401f804f012a))) (q (q (w 0xfe14580050e76 0x18e41aa886909f5 0x11a449685770f62 0x72c12480d713a6) (w 0x1cfc0c68293052e 0x20412484350e1a 0x1cec39c80e1000a 0x441c58005007e)) (q (w 0x1004414888a807f 0x3ec31486b70f32 0x197c01f85bb08c2 0x13e00280811022) (w 0x72445283970e51 0x22943cc40959012 0x25406c867d018e 0x10d422d845907ee)))))))) (q (q (q (q (q (q (w 0x1184408865f009e 0x924040803f0b76 0x1439e80050e72 0x3c44c18190812b) (w 0x20440cf858d04d6 0xfc2dd828b000a 0x260c1fb409b8102 0x1adc2c6841f0236)) (q (w 0x16ec14580fb009e 0x1439c873d007e 0x1404d865f03e2 0x2c01f85bb0f7a) (w 0x163402d8076809f 0x2c0eb88110046 0x1e0404740238516 0x1de21380910d2a))) (q (q (w 0x8b431a87f30039 0x287414b826b0392 0x3ec03b867d0b1a 0x8c32f82050516) (w 0x11641fb801d8732 0x254025804f08b6 0x8e040803f000a 0x7c42bf87e70a79)) (q (w 0x12e28687bd1362 0x116c027c0c10019 0x204432f83a30096 0x143404085bb0492) (w 0x2c01f80230776 0xa64353404b800a 0x197c2c681c90746 0x9ac0cf8293052a)))) (q (q (q (w 0x2042dd828b0b62 0x1cc01f80230a1a 0x3203bc0050096 0x1cc03b845b003a) (w 0x1401183bb0096 0x13a00ec081007e 0x8e28685bb0776 0x1be400589450021)) (q (w 0x1fa008c005003a 0xaa439c81ef05ca 0x1edc160815b0922 0x1cf423085bd0016) (w 0xe6404c86f90502 0xa04327806b001a 0x16f439e84bf045e 0x7400880810df2))) (q (q (w 0x664130403f800a 0x1be40058011007e 0x2442002c005003a 0x93402940118c22) (w 0xb40938124803b 0x39c00e403f8092 0x5c40888818803b 0xa5413881008093)) (q (w 0xc84302893d052e 0x12340b2892d0a6e 0x13e04b800e8097 0x219a029c1f9025d) (w 0x48409240738492 0x1fe07782a080ef 0x40a040c9bb031d 0xb241fc408f8e82))))) (q (q (q (q (w 0x18f408b81110c22 0x5c440c829f0a66 0x246201840f0b02 0x1d1204ac0930d05) (w 0x14c40fa40978816 0x10c2f980750276 0x3cc050809d00aa 0x201a021c00b0382)) (q (w 0x2c2f940998016 0x27600587c48137 0x223204fc00b105d 0x2c45040a18016) (w 0x2a600587fe814f 0x8a205bc00b117d 0x2c16040c18016 0x31e0058282818b))) (q (q (w 0x98206bc00b0f79 0x2c05740e78016 0x3ce005811c815f 0x58a080c00b02ad) (w 0x2c08a41058016 0x2e00580ea820f 0x69c03881c70841 0x255415480c1034a)) (q (w 0x1c62e383a301fe 0x46a075c4ff0351 0xb403b40ff83e2 0x7b4086874280ef) (w 0x45e0f68742822b 0x31a08dc7890ed9 0x16f4054411d8b7a 0x4cc0688152826b)))) (q (q (q (w 0x26604c80b681a3 0x70a05bc5510799 0x26c28881410932 0x53e27f80c0829b) (w 0x1d820a9c58b0d8d 0x70408e415781ca 0x56e2208a08823b 0x46a0b1c3e10f41)) (q (w 0x5340ab411b8816 0x1b423a80c90a62 0x2a40fc872300aa 0x1d0c33580ef0126) (w 0xa6c08d815b0d12 0x1563a784410e6a 0x1b63a7844101c9 0x29c06382cb0d11))) (q (q (w 0x1542de806d0ec2 0x13044c940558e9e 0x19ac020872280db 0x1543a7873502b6) (w 0x3bc44c87228083 0x46c4c0878b0d12 0x2a202ac2fb0eda 0x119c209868901de)) (q (w 0x16f4029866b01be 0x1c14188804100aa 0x15644e82a08083 0x7e402b80c10541) (w 0x24c064852500af 0x1cd4200840b0e86 0x4f2049c0ef087e 0x7e402a40a7887e)))))) (q (q (q (q (q (w 0x3bc04980a70cd6 0x1db421f82530d12 0x1d3c020823d0e0a 0x1a24077813480ab) (w 0x104382805504a6 0xf8434b821c80ab 0x7e402b80748127 0x37c335804d0742)) (q (w 0x1db404987430896 0x3bc02a823d0e9e 0x1c1402082530d12 0x94c34480ef026a) (w 0x1af4020c7050082 0x52026c0410492 0xb943be401583be 0x134030876100ab))) (q (q (w 0x84a026c74f0e6a 0x1d94390804d0492 0x65c3a787350082 0x1344368742809b) (w 0x1d62020c0410e9e 0x16ba026c041022a 0x584115806b02a6 0x138406b81b1023e)) (q (w 0xb64469876d0b76 0x134382874f0e46 0x55402087590e6a 0x29e469870480eb) (w 0x49427081b101ad 0x1a240ef812700b6 0x234c3b685bb10e2 0x1c1402087590e46)))) (q (q (q (w 0x1cd403a8743009a 0xba026c1550e9e 0x1ac17c402f8b8e 0x229c09f822b0eda) (w 0xb4c015874302ce 0x1a2401787050e46 0xb404689db017e 0x1341f3839d00a2)) (q (w 0x50a015c0410eb2 0xf7407e847709c2 0x7b4053402f8b76 0x1363a7876d0e6a) (w 0x60c0cd80631085 0x1d0a02dc0c900be 0x1d3c1ee805f90e2 0xa3a031c0410eb2))) (q (q (w 0x1c14335824704ea 0xac06a80fd01f6 0x40203ac0410eb2 0x27421a8491113a) (w 0x21c43a185c70286 0x1d6434480750e9e 0x1c1203ac76d0082 0x1a2403a807d80fa)) (q (w 0x1c203ac66b0056 0x234c3a7407183f2 0x1c4382876d013b 0x1d6020875900ea) (w 0x3f410e84430e45 0x1043ac8735022e 0x1fa41b8885e817f 0x1043ac85c70286))))) (q (q (q (q (w 0x31c0268742818f 0x19ac03e8063017e 0x1c4053404d8056 0x1d3c3b68075009a) (w 0x13634480410eb2 0x1d6439a802f022d 0xb541e3402f8082 0x38c238802a80c7)) (q (w 0x1a24026802f0e0a 0x17942708628805f 0x17c07d85bb07ba 0x1d643a7802f0cd6) (w 0xbe02686890082 0xe444d884c5020d 0x274382404d88b6 0x1043ac802f018a))) (q (q (w 0x1304182405f8eda 0x1b1c1dd876105ca 0x16ec240898306f6 0xc242fa407180f2) (w 0x12141ee87430752 0x1c421a84e10732 0x1cd4015874f007a 0x3c402f80790b76)) (q (w 0x1c60208759005e 0x1b1c02c89f500b5 0x1c433583a306b6 0x17c07880c500f2) (w 0x1660208759005e 0x1c141248a510055 0x17c035826b018a 0x1d640178059010a)))) (w 0x3fc335402b8082 0x21427080d70056 0x17c2dd8059084e 0xae0208759005e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,982955827027461095863823540265),(1,15089819494550180372486),(2,17114497145),(3,2040001),(4,66527433515093),(5,1148544355662299164),(6,14631420108),(7,132),(8,122407576537094889790840902),(9,8295763047532366175352370523185173),(10,792724803010207784),(11,88253798679875045894193189),(12,1148544363044741160),(13,32040113216937033827057717),(14,53330743664669),(15,139649050722388),(16,123703179010133),(17,140203236532430),(18,1613956),(19,15033172055),(20,16710942784),(21,136352864600117),(22,15638011944),(24,32039153918680209994088487),(26,8523620411),(28,17614238570640713485497660992020348960),(29,15503769640),(31,110512730841128),(32,136347495702581),(33,66498779261061054354989096),(34,9195003944),(36,3320765255824525713461),(37,32040113216937033826902048),(38,1153061707843379407),(39,1745045),(40,13490004008),(41,140754602696849),(42,56631359103049),(43,7121289977153300078733),(46,8560325195227005517957),(48,17114652712),(49,73752592536779443186270356),(52,59380137893917),(53,140202833731774),(54,3800452665382795550758),(55,65289632116567778966773893),(57,105563585749045),(59,905320293735661608),(63,869299194305052829),(64,69826102698049),(65,983126),(69,572015433302581314),(70,15101141149),(71,32946032750835767664033833),(72,21103604043872797502123644498672525353),(73,1117009819066433656),(74,1035945022283628572),(75,1144030862041161821),(76,1148548761762775212),(77,106115557081245),(79,1044953874295750788),(80,604182749218571719067553030340),(82,472931292892635189),(83,1116998269227958359),(84,140750441676957),(86,8560081973906408382504),(87,123703917486108),(88,15053115179580162408514),(89,16443228326),(90,69825498521617),(91,1130524467246309524),(92,140751448416296),(93,69825498636335),(94,53332153073741),(96,12953575596),(97,207995991008910979545320988678),(98,15101075613),(101,67626139557933),(103,127557644689572),(104,4685941425711475925000),(105,67076719624269),(109,127555161096232),(115,140203236327617),(116,436884902009708561),(117,869298093786693772),(121,77379554449542272732954665),(122,77078024051979853190471688),(123,144297005485757288962770558487691243569168),(129,490934144717930540),(130,869291496784101533),(132,77078171598925696362324088),(133,139645225189436),(134,123709353893928),(135,33551455035463848864268334),(136,4021795574921199894572),(140,4058752127208572772435),(142,140200685838376),(144,11611185192),(145,32039965697035886888763408),(146,1044931881580167208),(147,11074052136),(148,123709353918621),(149,9445881507353623904449),(150,77380661308244186030014624),(151,1153061705292841105),(152,69822545502228),(154,140200685863069),(155,69825901289551),(156,262470492369517729969126883367),(157,11745419304),(159,15503515688),(161,1153045214564884673),(162,4685941398223551012872),(164,53331213131793),(165,572010484694786101),(166,1044962120096522397),(167,15906382015),(168,127005405282344),(170,1122344),(172,1040401339219894312),(174,8523710524),(175,69825498456117),(177,959377232287211656),(178,6510305312),(179,1044926384022028328),(181,14499618252636354347048),(182,5192871332234592680544278846972100),(183,954868682239836224),(185,67076719550524),(187,69826102698069),(188,1835104),(189,69823350931503),(194,1044945627421917224),(196,572013232198787125),(198,35737685041184),(199,572015433302425665),(201,12952797270),(202,4021755042524284944400),(203,1745097),(209,7969952819826344042629),(214,15973802024),(216,11879686184),(217,3837386676580475330592),(221,5756032722676344234012),(222,106114751537192),(224,12953460776),(226,76775940166527386445865045),(230,123705862881296),(233,4685945929314257789010),(241,15638257704),(243,128108608430120),(249,127007888285736),(250,1044941227563221032),(253,9445881507353825239200),(257,17113464896),(262,8275485593014081778220100504617026),(263,105558754000960),(265,262472607989688540922607271977),(269,3394583748519789887508),(270,118761551298696),(279,123708011126856),(282,9408852906269178601632),(289,7121235933955757949020),(298,1044888445568688181),(299,123705863176220),(301,1013427027905683604),(305,88519209394236),(311,2576168108166656024956687278940204),(313,571992890830880815),(335,200117357862965),(338,1035951623581409382),(359,8523620437),(362,117112150016204),(376,59379802447925),(379,13826064583),(383,468425493705203782),(388,140203236376776),(399,1148541615004549206),(400,15053020595190753755202),(401,77379554463063518116839580),(403,7969952796733042892860),(409,8523472967),(411,69825498636350),(416,490931946432856068),(420,117108457930780),(422,468430991934496847),(424,1117016416874659904),(428,40545916528959929167898539037855129670),(430,35738289086481),(439,1144038014638342265),(443,136902620020800),(473,69825498636370),(495,140200685994144),(503,15906349183),(510,120960776315013),(514,123709756612801),(520,134155922415812),(533,6174498869),(539,67075779764269),(548,572013783632502857),(558,8302030245798761529416),(569,572013784035156041),(580,17114652838),(598,572010484829118496),(621,2040009),(624,9408956494009484279928),(633,1089588),(637,1639377338934665260),(644,1648378493358686254),(645,1648386740299874350),(666,1013426477343907926),(682,50581091942429),(690,4685941398223551012902),(693,9731907624),(699,1751958533525987372),(720,554003234286264358),(741,4095636594410358423596),(744,1751958533056086060),(747,1783483730917580844),(754,9445746394417000456352),(756,3252517),(765,1783483730447679532),(766,1819512527466643500),(767,1842030525603495980),(770,14942340130748496445506),(771,9371648620261259255829),(772,3837359656632179826705),(774,1153045214430568605),(784,53332153114692),(788,1153045214564909201),(793,13422854216),(794,14228160596),(795,12885983296),(802,1081430),(803,129757875970212),(840,15101141125),(843,136352931848312),(845,14831550515),(847,4362461201),(874,12885778485),(889,134156258173092),(897,139654687866952),(903,35737685065757),(907,69823350874141),(909,8781695141208057823432),(911,14942340133497879494722),(921,76774095338956944619143184),(928,29140413947945),(943,8523595835),(951,463922444504809545),(953,8523595838),(959,5704687645),(961,67074571878445),(964,8523579452),(983,572014332448677958),(984,262470492037476332793191841836),(985,8523595823),(989,88521222914112),(997,67076719288349),(1001,972865490979455109),(1003,572010484829143110),(1008,139644487041056),(1014,572010484829167686),(1018,17114652870),(1021,8523710556),(1032,35738154770449),(1034,7674624745370176069774),(1036,7248240693),(1043,59379735519302),(1044,6174695484),(1054,69823350931488),(1055,17046446175),(1058,53332153073729),(1062,69825498357789),(1066,17114325164),(1067,8523620414),(1072,53332488675393),(1078,53332153114689),(1082,69825901289545),(1086,123709957939393),(1093,56630687973449),(1103,633902376145346312360340152390),(1106,56631157776457),(1111,1035937873579024425),(1122,4058752127208035786790),(1129,8523538497),(1130,1153027620231053457),(1145,17046528094),(1151,131407143305415),(1152,876604),(1160,97926828689898649003040838),(1161,262470492148165809933201719312),(1164,9371981927318366920809),(1171,35738289086493),(1174,4362559520),(1176,1144020420103487504),(1179,4538394495273078022217),(1182,14905446628855839596585),(1190,53332622442525),(1191,1153045214564786336),(1192,292763115588919313),(1196,8523726942),(1205,67077457584181),(1210,53332622417937),(1214,16711843924),(1216,8523620381),(1227,2089209),(1230,53332421566496),(1245,67),(1246,51133398310982),(1252,7969952814319322701874),(1253,292763116192899092),(1256,35737685082148),(1261,8560302678878136598664),(1265,2040021),(1267,2040033),(1279,69825498456124),(1281,67076383744045),(1284,53332622778385),(1294,4362584093),(1301,1153061705090981983),(1304,69826371133527),(1305,53332153114644),(1306,1153061709118496958),(1312,572004986935435337),(1313,46733271146525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533913 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xbe3a7887d014d 0x171c22f80930645 0x234c38280fd080a 0x1d6401583e7005e) (w 0xbe3a7876d0082 0xbc46980c50e09 0x1d3c3b680410eb2 0x21c15f83be805f)) (q (w 0x135c3a189db0752 0x1004344874f032e 0xe7401785bb08f6 0x1043ac802b07ce) (w 0x5b202cc02b0d2e 0x116c26b82cd0046 0xe741f3805909c2 0x1d6401785bb0056))) (q (q (w 0x4244a740238082 0x16ec01180f10c1a 0x1043ac802b005e 0x1e00387068047) (w 0xae07d856b0439 0x8c4be89e30045 0x265c3f68006805f 0xb9401780830046)) (q (w 0x21b404180230052 0x5e2003c02f0106 0x1e011800713ce 0x8c00384db06ed) (w 0x8c4ff87028053 0xa44cb8249000e 0x1e04180270046 0x1e00389e70045)))) (q (q (q (w 0x8e172889f1149 0x1d7c13b80cd0461 0xa62c0824103fe 0xbe25180310949) (w 0x622018c2030ea1 0x10dc3eb40419376 0x24421540598b02 0xf5a02dc0070986)) (q (w 0x28c402d85cb0666 0x244dd80bb087e 0xc2202fc0070986 0x17f2026c5bb009a) (w 0x130c00480bb00b6 0x3443d84071800e 0x1ebc07b8049007a 0x181403880070986))) (q (q (w 0x2422481370f5e 0x12617280070986 0x40c48888270419 0x184c17280070012) (w 0xe0c05e40718bfe 0x1c26189bb00e2 0x2314515806c80eb 0x18f41a6801080db)) (q (w 0xbfc4de829f0222 0x130c004842b1032 0x3da008c2e5000e 0x1240a28059007a) (w 0x2422481370f5e 0x12617280070986 0x19242cc850b126d 0x1c42ff831d05fe))))) (q (q (q (q (w 0xb9400384c30022 0x32c50140118092 0x1f629a86fa80f3 0x24041c3a903a5) (w 0x21e34882f6810b 0xec1b981790c8a 0x1143e94091835a 0x2443a440458c8a)) (q (w 0x7c0aa81668123 0x1860f1813f00c2 0x143c20882d50141 0x15b40d6803b004a) (w 0x24401383dd03e6 0xdcc0438634804b 0x84012803b035a 0x860038091004e))) (q (q (w 0x13ec2a3801713a1 0x175c2bb85e90c72 0x199406e835d031a 0x9241ee875d0056) (w 0x2440108027054a 0x43437f4017800e 0x9c01082a5002e 0x18200bc0070122)) (q (w 0x1b544dd818f076a 0x86145849b002e 0x9607084410071 0x3bc07c84410375) (w 0xe60778162804f 0x8601081f30c6d 0x840e0815502a1 0x1d4405280088043)))) (q (q (q (w 0x1c00287450e0e 0x21e21f815880c3 0x84030849b002e 0x1bea048c49b002e) (w 0x8403080910082 0x6b2030c49b002e 0x12ec0c2803b11fe 0x1d143a88009027e)) (q (w 0x1840038021000a 0x126c00b80870077 0x14409f81f4810f 0x3bc022409183ce) (w 0x1144c0867e808b 0xec043809107da 0x5c230857300c2 0x8600380210936))) (q (q (w 0xee01080550dfd 0xc9a022c1550439 0x1cc31b80a3024e 0x5e41ee80450f76) (w 0x1cba01dc6f70076 0x26ec3ae80170036 0x9202ac2490042 0xec12489bb0daa)) (q (w 0x63420c8070804b 0x36449681af1052 0x26ec38789271116 0x142c08c40618492) (w 0x1904452888b08a2 0x3540c681b302d6 0x1b541ee82e5008a 0x16b402780b680e3)))))) (q (q (q (q (q (w 0xbc2a184fa809f 0x1174027802f8a06 0x15dc2dd806b0c72 0xa4c14b826b03aa) (w 0x197406a869f125a 0x1c439b802b008a 0x1c61ee82490daa 0x1ac22e83fd0c65)) (q (w 0xe44031407387ba 0x2e406780ad08f2 0x1cc42a81210362 0x24642b685bb008a) (w 0xf7403884bb097a 0xec02a802502f2 0x960cb80070042 0x1cbc34181490cc9))) (q (q (w 0x19ec220894c8077 0x235406a803b0046 0xa0408e85bd07be 0x2292011c1c10042) (w 0x940868179107e 0x8c39b80210ec6 0x8e012810d02f2 0x12ec0e0815501b5)) (q (w 0x8e0cb80250046 0x1cac3a589bb0035 0x13a00dc2490046 0xbc1ee85b108de) (w 0x7542bb85bb0c72 0x24b4149829704d6 0x11433080d50d3e 0x6c3a383dd0056)))) (q (q (q (w 0x12f43a587510492 0x8401187490e56 0x65c01186fb000e 0x6c14580308037) (w 0x15437f401b8046 0x21d437b40238042 0x65c00d802311a6 0xb8405983588047)) (q (w 0x100c04d810f0276 0x70412182a10802 0x34c01380950d06 0x256413581b7109a) (w 0x10fc2c089bb066e 0x1992012c0210e5e 0x10fc010856b1412 0x9425d81c101b6))) (q (q (w 0x18ca012c0210e5e 0x26c09d80ab002a 0x19ec077807f008a 0x70419b826b109a) (w 0x27a00ac02508e6 0xf84028802d00ba 0x8c0868179002a 0x1caa00ac01b0042)) (q (w 0x1d2c0404023832e 0x112012c0150036 0x943a383dd04c6 0x9600a801b0492) (w 0x90c32284010085 0x20fc5048661037a 0x1cac426867f01de 0x1bec0c9801b0b3e))))) (q (q (q (q (w 0x19fa015c015004a 0xac0288039109a 0x6c01286fb0326 0x7143a24015802a) (w 0x1a2c129821a8037 0x49408281130c0e 0x7d40e0813b00ee 0x12ec04b82550e0e)) (q (w 0x6c004817900a2 0x642b9874506de 0x6e0038021002a 0x1d74012c1770e79) (w 0x1be4041816e8057 0xac0af843f000e 0xae00d80150042 0xac0bc88d306a1))) (q (q (w 0x6c00a80070ae6 0x1d7401280168057 0x5e00d80150042 0x54394803f0c69) (w 0x5c00d84730382 0x1c21f80850056 0x6a012c0170036 0xac117801710ea)) (q (w 0x5e003802502f2 0x2c401487830bfd 0x16044dd8275107a 0x10543a5801b8492) (w 0x1ce4124817b0b32 0x5400c87510b02 0x960038021002e 0xba409180670605)))) (q (q (q (w 0xc8400183b70026 0x9bc282818d0262 0x1cac25e802512b2 0x1054203867f011a) (w 0x1d2c4dd85990efe 0x9240b987470e92 0x643a885810e72 0x5c0038021002a)) (q (w 0x5e416787508007 0x64001807d0027 0x5c00a8739000e 0x65c39b40038042) (w 0x9d400d8772802b 0x9244b587890686 0x72c13940178b02 0xa00bc0170006))) (q (q (w 0x92400b40199022 0x864a880028037 0x159450184030271 0x26ec024805f00b2) (w 0x9605d85810006 0x14243a0854d1481 0x12400086430bf6 0x9dc4ac87b31376)) (q (w 0xa014c0030ee6 0x1caa015c24901d2 0x1d2c00189bb0096 0x1bc0d1402d81c2) (w 0xb41f0864505a6 0xae33f802b0cc2 0x1439c814b0ea1 0xc2015c0070056))))))) (q (q (q (q (q (q (w 0xdc061402d816a 0x23c09881450402 0xa8411e810b0206 0x215c069826b04f2) (w 0x160433f80ef088e 0xc018805b0406 0xb433081f91376 0x65c395802b0df6)) (q (w 0x4c39c402d876a 0x5e40158203005a 0x4a416d86448027 0xdba015c0130cfe) (w 0x9240158005002e 0x4c23081930df6 0x72009c74b000e 0xae00980179376))) (q (q (w 0x1792016c7170025 0x16ec314831f01f6 0x84330802d0ea2 0xac0bc83dd0026) (w 0x4c42680308057 0xae01586fb0326 0x94c0158a430e71 0xc2439740138026)) (q (w 0x26744898353069a 0x211407088610676 0x1cdc12480e91376 0x1b5400180130102) (w 0x262015c1970516 0x5041b88375102a 0xc2424487f50726 0x84c015402d8a1a)))) (q (q (q (w 0x1b540bc82491376 0xae00180130516 0x1c09482db015d 0x62018c02b005f) (w 0x4b400640198492 0xde2dd81fb0bca 0xe8c01b801b0d15 0xc400c81cd0ca2)) (q (w 0xac1ee828b0daa 0x16425085648033 0x59425687b1021e 0x2ec4dd80df006a) (w 0xc21f80d31462 0x1cdc00dc0130b02 0x197407780a90b7a 0xc60cb86f70e62))) (q (q (w 0xa401381350cd9 0x110450486670cb2 0x34c01240278026 0x960098581087e) (w 0xc1407a82e50015 0x18241c3803d057e 0xc201ac0130006 0x9e0bc8019004e)) (q (w 0x2ec047854d0765 0x4c21f858101a6 0x8f413b800302ba 0x1cdc19b826b0542) (w 0x1bdc05481f90b7a 0x3b40cb801302f2 0x15c07580c08063 0x15343a040398542))))) (q (q (q (q (w 0x4c4dd80110ede 0x13140a640118006 0x26c0d580110ec6 0x7c4988039047a) (w 0x1c00980090e0e 0x4601280ed00ca 0x2a01cc8a50025 0xe40768011005a)) (q (w 0x1c0409a88f28017 0xc422080ed0016 0x5e400c8013004e 0x11c007400b832e) (w 0xd22008c3e1043a 0xd434540278016 0x4ba018c685004a 0x940fc868b0b7a))) (q (q (w 0xc432886850cee 0x640bc80270ada 0x96017800b8016 0x1a2c013c2350255) (w 0x171c0a184350052 0x19ec34283dd0026 0x2c12b86770022 0x5c005c0250032)) (q (w 0x19941a681948023 0x28d421a897508ca 0x16f414080530b5e 0x1e400a857f041e) (w 0x104c034884d0f96 0x1c009800b0012 0x129a008c1790022 0x5e17280750266)))) (q (q (q (w 0x1b5400886470dfe 0x1a427b842b00f2 0x155408987cb0a86 0xc00581790826) (w 0x1d200cc02b0026 0xa04332806d0266 0x19b42b686f30b7a 0x440a4884d0032)) (q (w 0x10ac03c82531202 0x1554089806909ee 0x2c00181790826 0x5c00940258026) (w 0x191c3b140178006 0xac2de80528057 0x13dc4268019004a 0x5c2aa811300d2))) (q (q (w 0x1e421587cb0a86 0x2c12989010826 0x1cba008c1790022 0x140c00685a104b6) (w 0x16b403d814708b2 0x272c10a8a350b5e 0x18e427d85470afe 0x9c40e885d100d6)) (q (w 0x2874387826d04d6 0x1c5c00a86d50b76 0x44004822f041e 0xc009800b04a6) (w 0x106438f400d800e 0x13dc2fd82f10002 0xac13881d1127a 0x18450e870f04da)))))) (q (q (q (q (q (w 0x94c480800d1376 0x2400f80030016 0x2c38b80070026 0x3403086648003) (w 0x4c01082531202 0xe8c01b40178016 0x5a00cc3dd01f6 0xbec0008019009a)) (q (w 0xa2000c011001a 0x3400bc01308a6 0x8600582531202 0xc0c2a682bf1391) (w 0x441ee82e50ede 0x2c1298013001a 0xac0a780f2804b 0x50c0198435004a))) (q (q (w 0x7c2e380fd043a 0xf7400480210e0e 0x1c00180130022 0x1a6c23d401f8002) (w 0xafc1bd84351392 0xf41818305004a 0xc37f865905ca 0x4c006801107ba)) (q (w 0x9a005c00b04a6 0x862dd83dd01fa 0x64010804d0015 0xbec000801f0b76) (w 0x1d12000c011001a 0x24000800511a6 0x14ea005c0070026 0x7e41d082a107de)))) (q (q (q (w 0x4c00480050e8a 0x1c000800b02de 0x3400d865e801b 0x19f4135850301de) (w 0x5e442683371462 0x1d14394822f09ae 0x2c0b7873f000a 0x1c00980090002)) (q (w 0x1400b87448017 0x4c00480010e7e 0x8a000c00b000e 0xc00380010986) (w 0xd4c02c85ca8013 0x1d7c258871b05be 0x22bc24584bf0976 0x140c05d843f032e))) (q (q (w 0x1c00080091462 0x3b4016400b8006 0x74074867b0cba 0x54073820f0492) (w 0x26ec0cb88af0016 0x1c00084c3076a 0x234c004400b8006 0x541da822f041e)) (q (w 0x5e40cb88af009a 0xc00084c30016 0x22c3a84009800e 0x144dd874b0e72) (w 0xf5a005c0070012 0x122c28184b105be 0x1d1439e843f1462 0xc00084bf0976))))) (q (q (w 0x2c0038009000a 0xf4416f8732801b 0x1fec41f87e101be 0x1e404482bf0682) (w 0xea42058a330c42 0x12fc261800b001a 0x2400280030002 0x1041b7400b800e)) (q (w 0x130c1178351000a 0x2400581790ae6 0x40018007097e 0x4279800e8003) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h62 h64 h75 h76 h91 h92 h114 h120 h123 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2533913 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1245 57),Z2329,Z3545⟩,⟨Z469,(R u91 Z1586 91),Z2485,Z3952⟩,⟨Z830,(R (R Z1839 u44 44) u164 164),(R u120 Z2795 120),Z4073⟩,⟨(R u85 Z1064 85),Z2020,(R u62 (R u57 Z3106 57) 62),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1336 u92 92),Z2362,Z3668⟩,⟨Z505,(R Z1653 u92 92),Z2613,Z3994⟩,⟨(R u114 Z922 114),(R u37 (R Z1888 u5 5) 37),(R u120 Z2891 120),Z4097⟩,⟨(R u85 Z1108 85),(R u120 Z2056 120),Z3231,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u62 Z1507 62),(R u15 Z2389 15),Z3820⟩,⟨Z718,Z1723,Z2657,Z4017⟩,⟨(R u91 Z980 91),(R u37 Z1911 37),(R u120 Z2911 120),Z4119⟩,⟨(R u85 Z1167 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z3307 120),(R u85 Z1167 85)⟩⟩,⟨⟨(R u15 Z309 15),Z1538,Z2435,(R Z3908 u107 107)⟩,⟨(R u15 Z787 15),Z1770,(R u120 Z2691 120),Z4038⟩,⟨(R Z1036 u92 92),(R u37 Z1971 37),(R u121 Z2943 121),Z4151⟩,⟨(R u120 Z1215 120),(R u76 Z2264 76),Z3449,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 (R u91 Z1274 91) 121),(R u62 Z2339 62),Z3599⟩,⟨Z479,(R Z1603 u79 79),(R Z2511 u50 50),Z3958⟩,⟨(R u21 (R u1 Z849 1) 21),Z1849,(R Z2829 u56 56),Z4079⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2034 u56 56),(R u57 Z3118 57),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1340 u92 92),Z2373,Z3694⟩,⟨(R u76 (R u75 Z598 75) 76),(R Z1657 u92 92),(R (R Z2619 u59 59) u179 179),(R Z3998 u107 107)⟩,⟨(R u114 Z927 114),(R u101 Z1892 101),(R u120 Z2895 120),Z4103⟩,⟨Z1128,(R u57 Z2067 57),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1128⟩⟩,⟨⟨Z183,(R u62 Z1513 62),Z2394,Z3825⟩,⟨Z723,(R Z1737 u50 50),(R u114 Z2676 114),Z4022⟩,⟨Z992,(R u101 Z1936 101),(R u57 Z2926 57),(R Z4126 u107 107)⟩,⟨Z1182,Z2167,Z3317,Z1182⟩⟩,⟨⟨Z372,(R Z1551 u126 126),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913⟩,⟨Z797,Z1775,(R u37 (R u21 Z2716 21) 37),Z4043⟩,⟨(R Z1040 u92 92),(R u101 Z1985 101),(R u121 Z2975 121),Z4160⟩,⟨Z1220,(R u76 Z2268 76),Z3491,Z1220⟩⟩⟩,⟨⟨⟨Z35,Z1296,Z2344,Z3639⟩,⟨(R u76 Z497 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2589 114),Z3983⟩,⟨(R u85 (R u65 Z875 65) 85),Z1865,(R u120 Z2839 120),(R Z4083 u107 107)⟩,⟨(R u21 Z1080 21),(R u120 Z2045 120),(R u62 Z3166 62),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1470 u157 157),(R Z2380 u126 126),Z3765⟩,⟨(R u15 Z621 15),(R u37 (R u1 Z1672 1) 37),(R Z2641 u123 123),Z4004⟩,⟨Z942,(R u101 Z1898 101),(R u120 Z2902 120),Z4108⟩,⟨(R u21 Z1133 21),(R u121 Z2096 121),(R Z3262 u123 123),(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z187 76),(R u62 Z1518 62),(R u15 Z2400 15),Z3896⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),(R u114 Z1752 114),(R u120 Z2680 120),Z4027⟩,⟨(R (R Z1013 u28 28) u148 148),Z1957,(R u121 Z2931 121),(R Z4132 u107 107)⟩,⟨Z1193,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325,Z1193⟩⟩,⟨⟨Z403,(R u15 Z1561 15),Z2466,Z3942⟩,⟨(R u76 Z816 76),Z1788,(R u101 (R u85 Z2742 85) 101),Z4049⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),(R u121 Z2982 121),(R u21 Z1046 21)⟩,⟨(R u120 Z1224 120),(R u37 Z2278 37),Z3501,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2349 62),Z3651⟩,⟨(R u76 Z501 76),Z1636,(R u114 Z2593 114),Z3990⟩,⟨(R Z906 u50 50),Z1869,Z2850,Z4090⟩,⟨(R u85 Z1103 85),(R u120 Z2051 120),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u85 Z1103 85)⟩⟩,⟨⟨Z154,(R u85 Z1482 85),Z2385,Z3810⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),(R Z2646 u123 123),Z4011⟩,⟨(R Z962 u27 27),(R u37 Z1906 37),(R u120 Z2907 120),(R Z4114 u107 107)⟩,⟨(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3297,(R u85 Z1156 85)⟩⟩,⟨⟨Z288,Z1527,Z2411,Z3903⟩,⟨(R u15 Z780 15),Z1756,(R u120 (R u114 Z2686 114) 120),Z4033⟩,⟨Z1018,(R u37 Z1961 37),(R u121 Z2939 121),Z4138⟩,⟨(R Z1205 u56 56),Z2260,Z3359,(R Z1205 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),(R u15 Z1573 15),Z2476,Z3948⟩,⟨(R u76 Z820 76),(R (R Z1817 u67 67) u107 107),(R u62 Z2773 62),Z4068⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R (R Z3101 u92 92) u123 123),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u120 Z1228 120),(R u101 Z2310 101),Z3519,(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1256 u27 27),(R u62 Z2332 62),Z3548⟩,⟨Z476,Z1588,Z2486,Z3954⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1842 u44 44) u164 164),Z2806,Z4074⟩,⟨(R u85 Z1066 85),Z2022,(R u62 (R u57 Z3111 57) 62),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1337 u92 92),Z2366,Z3670⟩,⟨(R u76 (R u75 Z592 75) 76),(R Z1654 u92 92),(R (R Z2615 u59 59) u179 179),Z3995⟩,⟨Z923,(R u101 Z1889 101),(R u120 Z2892 120),Z4098⟩,⟨(R u85 Z1109 85),(R u120 Z2057 120),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩⟩,⟨⟨Z179,(R u62 Z1510 62),Z2390,Z3821⟩,⟨Z719,Z1725,Z2667,Z4019⟩,⟨(R Z985 u67 67),(R u37 Z1913 37),(R u57 Z2923 57),Z4121⟩,⟨(R u85 Z1168 85),Z2164,(R u120 Z3308 120),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1540,Z2437,Z3909⟩,⟨Z791,Z1771,(R u120 Z2692 120),Z4039⟩,⟨(R Z1037 u92 92),(R u37 Z1972 37),(R u121 Z2944 121),Z4153⟩,⟨Z1216,(R u76 Z2265 76),Z3475,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1288,(R u62 Z2341 62),Z3613⟩,⟨(R Z480 u12 12),Z1606,(R u121 (R u114 Z2516 114) 121),Z3960⟩,⟨(R u85 (R u65 Z862 65) 85),Z1853,(R Z2830 u56 56),Z4080⟩,⟨Z1076,(R Z2035 u56 56),(R u121 Z3143 121),Z1076⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R u75 Z1384 75) 91),(R Z2376 u126 126),Z3742⟩,⟨(R u76 (R u75 Z600 75) 76),(R Z1658 u92 92),Z2627,Z3999⟩,⟨(R u114 Z929 114),(R u101 Z1894 101),(R u120 Z2896 120),(R Z4104 u107 107)⟩,⟨Z1129,(R u57 Z2070 57),(R Z3258 u123 123),Z1129⟩⟩,⟨⟨(R u76 Z184 76),(R u62 Z1515 62),(R u15 Z2395 15),Z3854⟩,⟨(R u15 Z727 15),Z1749,(R u114 Z2677 114),Z4023⟩,⟨Z995,(R u101 Z1937 101),(R u57 Z2927 57),(R Z4127 u107 107)⟩,⟨Z1187,Z2168,Z3318,Z1187⟩⟩,⟨⟨(R Z375 u136 136),Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3915⟩,⟨(R Z803 u12 12),Z1782,(R u37 (R u21 Z2719 21) 37),Z4044⟩,⟨(R Z1041 u92 92),(R u101 Z1986 101),(R u121 Z2976 121),Z4161⟩,⟨(R u120 Z1221 120),(R u76 Z2269 76),Z3493,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1305,(R u62 Z2345 62),Z3641⟩,⟨(R u76 Z498 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u114 Z2590 114),Z3984⟩,⟨Z883,Z1866,(R u120 Z2840 120),(R Z4084 u107 107)⟩,⟨(R u21 Z1081 21),(R u120 Z2047 120),(R u62 Z3168 62),(R u21 Z1081 21)⟩⟩,⟨⟨Z141,(R u85 Z1475 85),(R Z2381 u126 126),Z3767⟩,⟨(R u15 Z622 15),(R u37 (R u1 Z1677 1) 37),(R Z2642 u123 123),Z4006⟩,⟨Z943,(R u101 Z1901 101),(R u120 Z2903 120),Z4109⟩,⟨(R u21 Z1140 21),(R (R Z2112 u73 73) u107 107),(R Z3263 u123 123),(R u21 Z1140 21)⟩⟩,⟨⟨Z258,(R u62 Z1519 62),(R u15 Z2401 15),Z3899⟩,⟨(R (R u15 (R Z749 u11 11) 15) u143 143),Z1753,Z2683,Z4028⟩,⟨(R (R Z1014 u28 28) u148 148),Z1958,(R u121 Z2932 121),Z4134⟩,⟨Z1194,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3327,Z1194⟩⟩,⟨⟨Z404,Z1562,Z2467,Z3943⟩,⟨Z817,Z1791,(R u101 (R u85 Z2745 85) 101),Z4065⟩,⟨(R u21 Z1049 21),(R u101 Z1996 101),Z3052,(R u21 Z1049 21)⟩,⟨Z1225,(R u37 Z2287 37),Z3505,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1313 u58 58) u154 154),Z2351,Z3661⟩,⟨Z502,Z1646,Z2594,Z3991⟩,⟨(R Z908 u50 50),Z1870,(R u120 Z2886 120),Z4092⟩,⟨(R u85 Z1104 85),Z2052,(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u85 Z1104 85)⟩⟩,⟨⟨Z157,(R u85 Z1487 85),(R u15 Z2386 15),Z3813⟩,⟨Z674,(R u101 (R u65 Z1703 65) 101),Z2647,Z4012⟩,⟨(R u91 Z967 91),(R u37 Z1907 37),(R u120 Z2908 120),Z4115⟩,⟨(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3298 120),(R u85 Z1157 85)⟩⟩,⟨⟨Z291,Z1529,Z2416,Z3905⟩,⟨(R u15 Z781 15),(R u114 Z1758 114),(R u114 Z2687 114),Z4035⟩,⟨Z1019,(R u37 Z1962 37),(R u121 Z2940 121),Z4140⟩,⟨(R Z1206 u56 56),Z2261,Z3412,(R Z1206 u56 56)⟩⟩,⟨⟨Z459,(R u91 Z1580 91),Z2482,Z3949⟩,⟨(R u76 Z821 76),Z1818,(R (R Z2776 u50 50) u56 56),(R Z4069 u107 107)⟩,⟨(R u85 Z1060 85),Z2011,(R (R Z3102 u92 92) u123 123),(R u85 Z1060 85)⟩,⟨Z1229,(R u101 Z2311 101),Z3521,Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u91 Z1265 91) 121),Z2333,Z3560⟩,⟨Z477,(R u91 Z1592 91),Z2487,Z3955⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1843 u44 44) u164 164),Z2823,Z4076⟩,⟨(R u85 Z1068 85),Z2024,(R u62 (R u57 Z3112 57) 62),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1338 u92 92),Z2368,Z3689⟩,⟨(R u76 (R u75 Z595 75) 76),(R Z1655 u92 92),(R (R Z2616 u59 59) u179 179),Z3996⟩,⟨(R u114 Z924 114),(R u101 Z1890 101),(R u120 Z2893 120),Z4101⟩,⟨(R u85 Z1110 85),Z2059,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1110 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1511,(R u15 Z2391 15),Z3823⟩,⟨Z720,Z1727,(R u120 (R u114 Z2674 114) 120),Z4020⟩,⟨Z989,(R u101 Z1933 101),(R u57 Z2924 57),Z4123⟩,⟨(R u85 Z1170 85),Z2165,Z3309,(R u85 Z1170 85)⟩⟩,⟨⟨Z353,Z1543,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3911⟩,⟨Z792,Z1773,Z2700,(R Z4040 u107 107)⟩,⟨Z1038,(R u37 Z1974 37),(R (R u121 Z2945 121) u123 123),Z4156⟩,⟨(R u120 Z1217 120),Z2266,Z3488,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1293,Z2342,Z3632⟩,⟨(R Z481 u12 12),Z1620,(R u114 Z2583 114),Z3981⟩,⟨(R u85 (R u65 Z868 65) 85),Z1855,(R u120 Z2837 120),Z4081⟩,⟨(R u21 Z1077 21),(R u120 Z2043 120),(R u121 Z3144 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2378 u126 126),Z3756⟩,⟨(R u76 Z602 76),Z1659,Z2630,Z4000⟩,⟨Z930,(R u101 Z1895 101),(R u120 Z2899 120),Z4105⟩,⟨(R u21 Z1130 21),(R u57 Z2076 57),(R Z3259 u123 123),(R u21 Z1130 21)⟩⟩,⟨⟨(R u76 Z185 76),(R u62 Z1516 62),(R u15 Z2398 15),Z3866⟩,⟨(R u15 Z728 15),(R u114 Z1750 114),(R u120 Z2678 120),(R Z4024 u107 107)⟩,⟨Z1001,(R u101 Z1938 101),(R u57 Z2928 57),(R Z4128 u107 107)⟩,⟨Z1188,Z2169,Z3321,Z1188⟩⟩,⟨⟨Z400,(R u15 Z1556 15),Z2464,Z3917⟩,⟨(R u76 Z814 76),Z1784,(R u37 (R u21 Z2720 21) 37),Z4045⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),(R u121 (R u114 Z2980 114) 121),Z4166⟩,⟨Z1222,(R Z2270 u107 107),Z3495,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 Z2346 62),Z3644⟩,⟨(R u76 Z499 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u114 Z2591 114),Z3987⟩,⟨Z894,Z1867,(R u120 Z2841 120),Z4085⟩,⟨(R u21 Z1083 21),Z2048,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u21 Z1083 21)⟩⟩,⟨⟨Z148,(R u85 Z1478 85),Z2382,Z3769⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1678 1) 37),(R Z2644 u123 123),Z4007⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R u120 Z2904 120),Z4111⟩,⟨(R u21 Z1142 21),Z2117,(R u120 Z3295 120),(R u21 Z1142 21)⟩⟩,⟨⟨Z284,(R u62 Z1520 62),(R u15 Z2402 15),Z3900⟩,⟨Z777,(R u114 Z1754 114),(R u120 (R u114 Z2684 114) 120),Z4029⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1959 37),(R u121 Z2933 121),Z4135⟩,⟨Z1196,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3328,Z1196⟩⟩,⟨⟨Z405,(R u15 Z1563 15),Z2472,Z3944⟩,⟨Z818,Z1797,(R u101 (R u85 Z2746 85) 101),Z4066⟩,⟨(R u21 Z1052 21),(R u101 Z1997 101),(R Z3099 u123 123),(R u21 Z1052 21)⟩,⟨(R u120 Z1226 120),(R Z2299 u173 173),Z3506,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2356,Z3663⟩,⟨Z503,Z1647,Z2600,Z3992⟩,⟨Z920,(R u37 Z1873 37),(R u120 Z2887 120),Z4093⟩,⟨(R u85 Z1106 85),(R u120 Z2054 120),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u85 Z1106 85)⟩⟩,⟨⟨Z160,Z1500,Z2387,Z3816⟩,⟨Z677,(R u101 (R u65 Z1704 65) 101),Z2655,Z4015⟩,⟨Z969,(R u37 Z1908 37),(R u120 Z2909 120),Z4117⟩,⟨(R u85 Z1159 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3299 120),(R u85 Z1159 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1532,(R (R Z2430 u79 79) u107 107),Z3906⟩,⟨(R u15 Z785 15),Z1760,(R u114 Z2688 114),Z4036⟩,⟨Z1021,(R u37 Z1969 37),(R u121 Z2941 121),Z4148⟩,⟨Z1213,(R u76 Z2262 76),Z3417,Z1213⟩⟩,⟨⟨Z465,Z1583,Z2483,Z3950⟩,⟨(R u76 Z822 76),Z1821,(R u120 (R u114 Z2791 114) 120),Z4070⟩,⟨(R u85 Z1061 85),Z2016,(R (R Z3103 u92 92) u123 123),(R u85 Z1061 85)⟩,⟨Z1235,(R u101 Z2316 101),Z3524,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z1268 121),(R u62 Z2335 62),Z3598⟩,⟨Z478,(R u91 Z1597 91),Z2488,Z3956⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1844 u44 44) u164 164),Z2824,Z4078⟩,⟨(R u85 Z1073 85),Z2029,(R u57 Z3117 57),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1339,Z2370,Z3690⟩,⟨(R u76 (R u75 Z596 75) 76),Z1656,(R (R Z2618 u59 59) u179 179),(R Z3997 u107 107)⟩,⟨(R u114 Z925 114),(R u101 Z1891 101),(R u120 Z2894 120),Z4102⟩,⟨(R u85 Z1111 85),Z2064,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1512,(R u15 Z2392 15),Z3824⟩,⟨Z722,(R Z1735 u50 50),(R u114 Z2675 114),Z4021⟩,⟨Z990,(R u101 Z1934 101),(R u57 Z2925 57),(R Z4124 u107 107)⟩,⟨(R u85 Z1171 85),Z2166,(R u120 Z3310 120),(R u85 Z1171 85)⟩⟩,⟨⟨Z371,(R Z1548 u126 126),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3912⟩,⟨Z793,Z1774,(R u37 (R u21 Z2710 21) 37),Z4041⟩,⟨(R Z1039 u92 92),(R Z1983 u167 167),(R u121 (R u114 Z2974 114) 121),Z4157⟩,⟨Z1219,(R u76 Z2267 76),Z3489,Z1219⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1294,(R u62 Z2343 62),Z3635⟩,⟨(R u76 Z496 76),(R (R Z1627 u28 28) u160 160),(R u114 Z2588 114),Z3982⟩,⟨(R u85 (R u65 Z873 65) 85),Z1857,(R u120 Z2838 120),Z4082⟩,⟨(R u21 Z1078 21),Z2044,(R Z3155 u126 126),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1449 21),(R Z2379 u126 126),Z3757⟩,⟨(R (R u76 Z617 76) u92 92),(R u37 (R u1 Z1666 1) 37),Z2639,Z4003⟩,⟨Z936,(R u101 Z1896 101),(R u120 Z2900 120),Z4107⟩,⟨(R u21 Z1131 21),(R u57 Z2080 57),(R Z3260 u123 123),(R u21 Z1131 21)⟩⟩,⟨⟨Z186,Z1517,Z2399,Z3868⟩,⟨(R u15 Z734 15),Z1751,(R u120 Z2679 120),Z4025⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1940 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4130 u107 107)⟩,⟨Z1190,Z2181,Z3322,Z1190⟩⟩,⟨⟨Z401,Z1557,Z2465,Z3941⟩,⟨(R u76 Z815 76),Z1785,(R u101 (R u85 Z2736 85) 101),Z4047⟩,⟨(R u21 Z1045 21),(R u101 Z1988 101),(R u121 (R u114 Z2981 114) 121),(R u21 Z1045 21)⟩,⟨(R u120 Z1223 120),Z2276,Z3500,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u62 Z2348 62),Z3645⟩,⟨(R u76 Z500 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u114 Z2592 114),Z3988⟩,⟨Z897,Z1868,Z2849,Z4086⟩,⟨(R u21 Z1085 21),(R u120 Z2049 120),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u21 Z1085 21)⟩⟩,⟨⟨Z151,(R u85 Z1481 85),Z2383,Z3773⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z4008⟩,⟨(R Z957 u27 27),Z1905,(R u120 Z2906 120),Z4113⟩,⟨(R u21 Z1144 21),Z2135,Z3296,(R u21 Z1144 21)⟩⟩,⟨⟨Z287,Z1521,Z2403,Z3901⟩,⟨(R u15 Z779 15),(R u114 Z1755 114),(R u120 (R u114 Z2685 114) 120),Z4031⟩,⟨Z1016,(R u37 Z1960 37),(R u121 Z2934 121),Z4136⟩,⟨Z1199,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3351,Z1199⟩⟩,⟨⟨(R u1 Z414 1),(R u15 Z1569 15),Z2475,Z3946⟩,⟨Z819,(R (R Z1813 u67 67) u107 107),Z2753,Z4067⟩,⟨(R u21 Z1057 21),(R u101 Z1998 101),(R (R Z3100 u92 92) u123 123),(R u21 Z1057 21)⟩,⟨(R u120 Z1227 120),(R u101 Z2304 101),Z3517,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1335 u92 92),Z2359,Z3665⟩,⟨Z504,Z1648,Z2610,Z3993⟩,⟨Z921,(R u37 Z1875 37),(R u120 Z2888 120),Z4094⟩,⟨(R u85 Z1107 85),Z2055,Z3211,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u62 Z1504 62),Z2388,Z3817⟩,⟨Z683,Z1712,Z2656,Z4016⟩,⟨(R u91 Z971 91),(R u37 Z1910 37),(R u120 Z2910 120),Z4118⟩,⟨(R u85 Z1166 85),(R (R Z2142 u58 58) u170 170),Z3300,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1537,(R (R Z2434 u79 79) u107 107),Z3907⟩,⟨(R u15 Z786 15),Z1765,(R u114 Z2689 114),Z4037⟩,⟨Z1022,(R u37 Z1970 37),(R u121 Z2942 121),Z4149⟩,⟨Z1214,Z2263,Z3418,Z1214⟩⟩,⟨⟨Z466,(R u91 Z1584 91),Z2484,(R Z3951 u107 107)⟩,⟨Z823,Z1822,(R u120 (R u114 Z2792 114) 120),Z4072⟩,⟨(R u85 Z1062 85),Z2018,Z3105,(R u85 Z1062 85)⟩,⟨(R u57 Z1242 57),(R u101 Z2320 101),Z3525,(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
