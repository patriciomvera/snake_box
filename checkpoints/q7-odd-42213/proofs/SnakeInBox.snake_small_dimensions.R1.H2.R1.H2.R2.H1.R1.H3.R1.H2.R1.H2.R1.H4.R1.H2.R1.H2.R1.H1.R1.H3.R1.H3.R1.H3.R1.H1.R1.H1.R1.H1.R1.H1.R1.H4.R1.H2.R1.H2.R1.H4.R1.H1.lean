import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2716612 : Store4 := (node (node (node (node (node (lf 57349) (lf 35738154827808) (lf 139104127393965) (lf 57349)) (node (lf 14295670933) (lf 15906611405) (lf 16980599003) (lf 14295670933)) (node (lf 163831125229612) (lf 8191327264458147414166) (lf 3277083) (lf 163831125229612)) (node (lf 6936804533563976614036) (lf 17114587351) (lf 1572928) (lf 6936804533563976614036))) (node (node (lf 4764803079) (lf 15369674949) (lf 17248936173) (lf 4764803079)) (node (lf 990895282853200012) (lf 13893165199) (lf 9445872513899808129212) (lf 990895282853200012)) (node (lf 1433647) (lf 1810525) (lf 3178813) (lf 1433647)) (node (lf 12819341499) (lf 194620404039779) (lf 125357211287616) (lf 12819341499))) (node (node (lf 9731940485) (lf 127008023109831) (lf 2023669) (lf 9731940485)) (node (lf 15101075617) (lf 1843409) (lf 9408965512754617893054) (lf 15101075617)) (node (lf 16040583343) (lf 139103322218709) (lf 3211601) (lf 16040583343)) (node (lf 139100906021045) (lf 1099004218327990436) (lf 139654889193596) (lf 139100906021045))) (node (node (lf 1204243) (lf 181425459019852) (lf 16980549845) (lf 1204243)) (node (lf 6912532487) (lf 50583239802900) (lf 3252619) (lf 6912532487)) (node (lf 1450129) (lf 69825364418639) (lf 3178861) (lf 1450129)) (node (lf 69823350956079) (lf 1108012517094375590) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 1106053) (lf 7121298999747529801888) (lf 69826438291503) (lf 1106053)) (node (lf 5838659591) (lf 5436465223) (lf 16846119099) (lf 5838659591)) (node (lf 4094042157) (lf 9076798001593970114710) (lf 3326241) (lf 4094042157)) (node (lf 9002857885867424645268) (lf 53332622934096) (lf 1867876) (lf 9002857885867424645268))) (node (node (lf 10134560903) (lf 1026937276964839556) (lf 140753462198480) (lf 10134560903)) (node (lf 999887088542466190) (lf 53331750395921) (lf 69827243663455) (lf 999887088542466190)) (node (lf 4228243495) (lf 53332555767885) (lf 3227973) (lf 4228243495)) (node (lf 35738222026805) (lf 55531981545509) (lf 126458065109076) (lf 35738222026805))) (node (node (lf 918828891648401540) (lf 14027382921) (lf 2007219) (lf 918828891648401540)) (node (lf 1315079681447600132) (lf 5704933395) (lf 17249067233) (lf 1315079681447600132)) (node (lf 35737416605713) (lf 16980386013) (lf 3277149) (lf 35737416605713)) (node (lf 12953559213) (lf 61029942616135) (lf 12953559213) (lf 12953559213))) (node (node (lf 3025491222364862709779) (lf 1679437) (lf 16443416757) (lf 3025491222364862709779)) (node (lf 15503515783) (lf 8117540287063797563540) (lf 3350935) (lf 15503515783)) (node (lf 3557187603) (lf 140202833862875) (lf 3285391) (lf 3557187603)) (node (lf 140200686117051) (lf 1941613) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 1409359877) (lf 9445602264933327044768) (lf 16040911055) (lf 1409359877)) (node (lf 155035032051730) (lf 7449731143) (lf 68727664902236) (lf 155035032051730)) (node (lf 7315234853) (lf 15101272277) (lf 3227943) (lf 7315234853)) (node (lf 3355754518) (lf 9445746397716005191888) (lf 123157382692916) (lf 3355754518))) (node (node (lf 11208417415) (lf 1468220762757849094) (lf 140753461969072) (lf 11208417415)) (node (lf 1318945) (lf 1712335) (lf 69827176546366) (lf 1318945)) (node (lf 7449600047) (lf 12839492374438441861196) (lf 3293511) (lf 7449600047)) (node (lf 68723839311925) (lf 486445941139456068) (lf 138552827412566) (lf 68723839311925))) (node (node (lf 13892722831) (lf 972891882010476680) (lf 2023603) (lf 13892722831)) (node (lf 12148056197) (lf 14698586323) (lf 17249050817) (lf 12148056197)) (node (lf 12953460911) (lf 16980353229) (lf 3293535) (lf 12953460911)) (node (lf 139100905971885) (lf 61029808136231) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 46732801122309) (lf 6241755205) (lf 2056315) (lf 46732801122309)) (node (lf 11208532105) (lf 9003002018649834291348) (lf 3244303) (lf 11208532105)) (node (lf 12148170899) (lf 140202833862863) (lf 3187075) (lf 12148170899)) (node (lf 17114325179) (lf 1639378441399271468) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 4630814725) (lf 55531042021381) (lf 16040714415) (lf 4630814725)) (node (lf 1794203) (lf 4058707078566841466894) (lf 139104127525053) (lf 1794203)) (node (lf 15906250925) (lf 8255152219) (lf 3244331) (lf 15906250925)) (node (lf 4228358203) (lf 9445746397715736690848) (lf 139650057355316) (lf 4228358203))) (node (node (lf 9731907717) (lf 13893165191) (lf 1007667) (lf 9731907717)) (node (lf 1319057) (lf 1712333) (lf 9445881521099734106302) (lf 1319057)) (node (lf 12819243183) (lf 139103053766869) (lf 3244363) (lf 12819243183)) (node (lf 11658900734477227950124) (lf 486445941139210276) (lf 126459138850916) (lf 11658900734477227950124))) (node (node (lf 1187857) (lf 118761216049288) (lf 1859763) (lf 1187857)) (node (lf 125906229502117) (lf 14698569875) (lf 3162371) (lf 125906229502117)) (node (lf 12953460909) (lf 53332690001999) (lf 3309923) (lf 12953460909)) (node (lf 4362592315) (lf 495452590436827174) (lf 4362592315) (lf 4362592315))) (node (node (lf 14295408787) (lf 6241755149) (lf 8523833435) (lf 14295408787)) (node (lf 96768164659336) (lf 51682885648406) (lf 3211543) (lf 96768164659336)) (node (lf 32988906012708) (lf 14967070935) (lf 1179664) (lf 32988906012708)) (node (lf 35738356260897) (lf 16980484301) (lf 35738356260897) (lf 35738356260897))))) (node (node (node (node (lf 155653) (lf 106115691389105) (lf 1135037413527748780) (lf 155653)) (node (lf 117110136283269) (lf 14832738445) (lf 16980598971) (lf 117110136283269)) (node (lf 1532077) (lf 9076798002144061571222) (lf 3326235) (lf 1532077)) (node (lf 9002857885867424759956) (lf 17114587343) (lf 1736788) (lf 9002857885867424759956))) (node (node (lf 2617434119) (lf 14295801989) (lf 16040960209) (lf 2617434119)) (node (lf 990895282450497676) (lf 16040845519) (lf 9335178535360133824700) (lf 990895282450497676)) (node (lf 3288719399) (lf 53332555817045) (lf 3277117) (lf 3288719399)) (node (lf 12819325083) (lf 15504023779) (lf 126456722931776) (lf 12819325083))) (node (node (lf 11611021453) (lf 1035945575865442438) (lf 2056437) (lf 11611021453)) (node (lf 1351717) (lf 1712273) (lf 17249067261) (lf 1351717)) (node (lf 16040452239) (lf 15101305045) (lf 3293521) (lf 16040452239)) (node (lf 16980091067) (lf 1099008066820014244) (lf 16980091067) (lf 16980091067))) (node (node (lf 1543675923) (lf 1695949) (lf 16980549813) (lf 1543675923)) (node (lf 1324114368627269638) (lf 46734747664404) (lf 3260675) (lf 1324114368627269638)) (node (lf 1466419) (lf 12913288357932669026382) (lf 3309933) (lf 1466419)) (node (lf 8523341883) (lf 1108016365720617126) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 1204359) (lf 9445602264933595545776) (lf 1648378493358686254) (lf 1204359)) (node (lf 1252047976952643590) (lf 6376005711) (lf 2072701) (lf 1252047976952643590)) (node (lf 7315267629) (lf 123709622509781) (lf 3178789) (lf 7315267629)) (node (lf 3422871575) (lf 53332622934048) (lf 1884262) (lf 3422871575))) (node (node (lf 11208302727) (lf 1630279) (lf 140753462198448) (lf 11208302727)) (node (lf 999903581619568790) (lf 1513262256791076940) (lf 69827243532351) (lf 999903581619568790)) (node (lf 3154436111) (lf 68725987057749) (lf 3293509) (lf 3154436111)) (node (lf 68723839311931) (lf 59930430971973) (lf 139652204838996) (lf 68723839311931))) (node (node (lf 1216014783430647814) (lf 14027366537) (lf 2056439) (lf 1216014783430647814)) (node (lf 1315106069726666756) (lf 6107619411) (lf 17249067201) (lf 1315106069726666756)) (node (lf 12953460911) (lf 139103053717709) (lf 3342685) (lf 12953460911)) (node (lf 139101174472877) (lf 57731273252903) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 7748434236364146507923) (lf 5436448837) (lf 17114783975) (lf 7748434236364146507923)) (node (lf 126455515504774) (lf 9003002018649834406036) (lf 3178761) (lf 126455515504774)) (node (lf 483379) (lf 15101321435) (lf 3309935) (lf 483379)) (node (lf 12953575599) (lf 68726792429645) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 1409392645) (lf 9445602263833815416992) (lf 16040911023) (lf 1409392645)) (node (lf 155037179789339) (lf 5302181903) (lf 68727664902204) (lf 155037179789339)) (node (lf 4094009357) (lf 123159866687700) (lf 3309863) (lf 4094009357)) (node (lf 4161060886) (lf 8302034753247350751392) (lf 125356405981236) (lf 4161060886))) (node (node (lf 7305658333200028598407) (lf 1468229558850871302) (lf 140753327751344) (lf 7305658333200028598407)) (node (lf 53330676293649) (lf 15101206735) (lf 69827176415294) (lf 53330676293649)) (node (lf 7449468943) (lf 123709890978005) (lf 3342663) (lf 7449468943)) (node (lf 68723839311917) (lf 486445941139456036) (lf 125359358771296) (lf 68723839311917))) (node (node (lf 11745222791) (lf 114362498449544) (lf 2056419) (lf 11745222791)) (node (lf 15369412773) (lf 14295916691) (lf 141304224555201) (lf 15369412773)) (node (lf 11879702673) (lf 1826911) (lf 3318163) (lf 11879702673)) (node (lf 16980091061) (lf 495453140528414790) (lf 16980091061) (lf 16980091061))) (node (node (lf 1243022085866012676) (lf 7315497029) (lf 8523849851) (lf 1243022085866012676)) (node (lf 12416589991) (lf 1761367) (lf 3178773) (lf 12416589991)) (node (lf 12550824083) (lf 15101321423) (lf 3219847) (lf 12550824083)) (node (lf 17114325167) (lf 16980484325) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 13221568645) (lf 1459221259950268420) (lf 140203773452495) (lf 13221568645)) (node (lf 14698111123) (lf 14027448519) (lf 9445872513900345131228) (lf 14698111123)) (node (lf 12684992677) (lf 8255168603) (lf 3260715) (lf 12684992677)) (node (lf 4094124083) (lf 9445746396616225063072) (lf 116561118134336) (lf 4094124083))) (node (node (lf 1122437) (lf 15503909063) (lf 811091) (lf 1122437)) (node (lf 1581217) (lf 14027432081) (lf 9445881521099733975230) (lf 1581217)) (node (lf 16040468655) (lf 14832853205) (lf 3260747) (lf 16040468655)) (node (lf 12953559227) (lf 1099008066820260036) (lf 139653278580836) (lf 12953559227))) (node (node (lf 2951695233922430500872) (lf 647245) (lf 1728691) (lf 2951695233922430500872)) (node (lf 125906229436549) (lf 1744981) (lf 3187075) (lf 125906229436549)) (node (lf 11879686289) (lf 69825498701911) (lf 3342691) (lf 11879686289)) (node (lf 69823350956091) (lf 1108016365720846534) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 117110136283283) (lf 14027432133) (lf 8523833403) (lf 117110136283283)) (node (lf 101166211170440) (lf 47834259308566) (lf 3277079) (lf 101166211170440)) (node (lf 32988906012692) (lf 17114587355) (lf 125353990062096) (lf 32988906012692)) (node (lf 35738289143856) (lf 16980484269) (lf 35738289143856) (lf 35738289143856))))) (node (node (node (node (lf 155655) (lf 106115691389089) (lf 1957999) (lf 155655)) (node (lf 1237015) (lf 15906480269) (lf 17114816731) (lf 1237015)) (node (lf 12483674284) (lf 9076770979996205891734) (lf 3178785) (lf 12483674284)) (node (lf 9002839869819446395028) (lf 1843297) (lf 1753174) (lf 9002839869819446395028))) (node (node (lf 4764917767) (lf 15369543813) (lf 17248919761) (lf 4764917767)) (node (lf 990895282853150860) (lf 1712209) (lf 9445872510601273245884) (lf 990895282853150860)) (node (lf 4228259887) (lf 68725987057755) (lf 3350935) (lf 4228259887)) (node (lf 9224227824150620029082) (lf 1876069) (lf 138551351017536) (lf 9224227824150620029082))) (node (node (lf 13758505101) (lf 14564253893) (lf 2007267) (lf 13758505101)) (node (lf 55528894341157) (lf 5839167571) (lf 141304359002337) (lf 55528894341157)) (node (lf 1450033) (lf 139103322218701) (lf 3178845) (lf 1450033)) (node (lf 12953559221) (lf 1892455) (lf 12953559221) (lf 12953559221))) (node (node (lf 3422724115) (lf 1794255) (lf 16443547861) (lf 3422724115)) (node (lf 11745419399) (lf 50583239688212) (lf 3293443) (lf 11745419399)) (node (lf 434227) (lf 12913288357382577635406) (lf 3342701) (lf 434227)) (node (lf 8523341871) (lf 7047274597) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 9798992004) (lf 9445602264933595545760) (lf 1648386740299874350) (lf 9798992004)) (node (lf 14429642899) (lf 7449747535) (lf 68727731888189) (lf 14429642899)) (node (lf 4094009381) (lf 14564384981) (lf 3326245) (lf 4094009381)) (node (lf 4161159206) (lf 53332622835744) (lf 2064508) (lf 4161159206))) (node (node (lf 13355786375) (lf 56630687948871) (lf 130857723101360) (lf 13355786375)) (node (lf 999903581619568782) (lf 1513254010252525584) (lf 69826438225983) (lf 999903581619568782)) (node (lf 7449468967) (lf 68725987057741) (lf 3342661) (lf 7449468967)) (node (lf 68723570860085) (lf 57731139018789) (lf 125358687682646) (lf 68723570860085))) (node (node (lf 9731956871) (lf 14564335753) (lf 2023651) (lf 9731956871)) (node (lf 12148121765) (lf 5839151123) (lf 141304358772929) (lf 12148121765)) (node (lf 11879702673) (lf 14832804045) (lf 3211615) (lf 11879702673)) (node (lf 16980123837) (lf 61029808365639) (lf 16980123837) (lf 16980123837))) (node (node (lf 1220629) (lf 6241787981) (lf 17114783959) (lf 1220629)) (node (lf 11879637157) (lf 9002984002601856041108) (lf 3227913) (lf 11879637157)) (node (lf 417811) (lf 140202833862871) (lf 3342703) (lf 417811)) (node (lf 140200686117039) (lf 68726792429613) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 2483200005) (lf 1613893) (lf 17114718415) (lf 2483200005)) (node (lf 1269907) (lf 7449862223) (lf 68727664771132) (lf 1269907)) (node (lf 7315365933) (lf 1794139) (lf 3162411) (lf 7315365933)) (node (lf 12953526453) (lf 9445746397716005191840) (lf 126455917625396) (lf 12953526453))) (node (node (lf 145136138895364) (lf 14430101703) (lf 1007715) (lf 145136138895364)) (node (lf 158333969637392) (lf 14027448465) (lf 69826371108926) (lf 158333969637392)) (node (lf 4058562945784431820814) (lf 139103322218715) (lf 3162443) (lf 4058562945784431820814)) (node (lf 68723570810925) (lf 468429893160960036) (lf 126458870415456) (lf 68723570810925))) (node (node (lf 13892706439) (lf 118760544960648) (lf 2056403) (lf 13892706439)) (node (lf 15369281669) (lf 14698602707) (lf 17248821441) (lf 15369281669)) (node (lf 12953460909) (lf 53332690034775) (lf 3342687) (lf 12953460909)) (node (lf 16980091053) (lf 495453140528414758) (lf 16980091053) (lf 16980091053))) (node (node (lf 1243039678052057092) (lf 5167947789) (lf 8389615707) (lf 1243039678052057092)) (node (lf 12416491657) (lf 52232641372183) (lf 3227925) (lf 12416491657)) (node (lf 1482805) (lf 17114603743) (lf 3309947) (lf 1482805)) (node (lf 1144019871287689390) (lf 15906676941) (lf 1144019871287689390) (lf 1144019871287689390)))) (node (node (node (lf 7231862348606289805445) (lf 14295867589) (lf 140203773452463) (lf 7231862348606289805445)) (node (lf 846764701211852940) (lf 14966989007) (lf 9445872513900345131196) (lf 846764701211852940)) (node (lf 15906218149) (lf 4501428942933745877018) (lf 3309867) (lf 15906218149)) (node (lf 8254890043) (lf 1859683) (lf 117660629778496) (lf 8254890043))) (node (node (lf 1187977) (lf 14430036103) (lf 679987) (lf 1187977)) (node (lf 1843361) (lf 15101206733) (lf 9445881521099197104318) (lf 1843361)) (node (lf 11745419407) (lf 16980353243) (lf 3293515) (lf 11745419407)) (node (lf 139101174472891) (lf 1099008066820260004) (lf 138553901154406) (lf 139101174472891))) (node (node (lf 7674638256168252850312) (lf 745549) (lf 9224480056518695862450) (lf 7674638256168252850312)) (node (lf 1368103) (lf 51132995510293) (lf 3195139) (lf 1368103)) (node (lf 12953460881) (lf 69825498701903) (lf 3211625) (lf 12953460881)) (node (lf 4362592303) (lf 1108016365720846502) (lf 4362592303) (lf 4362592303))) (node (node (lf 12147925125) (lf 14832771277) (lf 13946306041455445753914) (lf 12147925125)) (node (lf 101166882275464) (lf 51682885550102) (lf 3326231) (lf 101166882275464)) (node (lf 29140413874196) (lf 140202699579599) (lf 126453501706256) (lf 29140413874196)) (node (lf 35738289143840) (lf 15906480301) (lf 35738289143840) (lf 35738289143840))))) (node (node (node (node (lf 141838207991812) (lf 141300197744825) (lf 69826438291535) (lf 141838207991812)) (node (lf 5838659603) (lf 1695823) (lf 17114816699) (lf 5838659603)) (node (lf 3288703013) (lf 9076798002144061472918) (lf 3244321) (lf 3288703013)) (node (lf 9002857884217955877012) (lf 53332689952801) (lf 1835104) (lf 9002857884217955877012))) (node (node (lf 4765048839) (lf 125908377182341) (lf 15906513073) (lf 4765048839)) (node (lf 14966595739) (lf 53331750412305) (lf 2089087) (lf 14966595739)) (node (lf 7449485359) (lf 68725718605909) (lf 3178821) (lf 7449485359)) (node (lf 1548349) (lf 59930162520133) (lf 125358553464916) (lf 1548349))) (node (node (lf 11610988677) (lf 14564335815) (lf 2007251) (lf 11610988677)) (node (lf 55528894275589) (lf 6107603027) (lf 141304359002305) (lf 55528894275589)) (node (lf 35737416622097) (lf 15101305037) (lf 3244381) (lf 35737416622097)) (node (lf 139101174472885) (lf 61029942616163) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 5570207763) (lf 14631420108) (lf 16443547829) (lf 5570207763)) (node (lf 15503581351) (lf 9003002018649834406084) (lf 3326211) (lf 15503581351)) (node (lf 3959857203) (lf 123710025195735) (lf 3211631) (lf 3959857203)) (node (lf 12953575611) (lf 197919140266084) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 1089541) (lf 9445602264933595480224) (lf 17114718439) (lf 1089541)) (node (lf 14429642887) (lf 6375989319) (lf 68726792364093) (lf 14429642887)) (node (lf 3020201997) (lf 15101272279) (lf 3211559) (lf 3020201997)) (node (lf 4161159190) (lf 53332488618016) (lf 2080894) (lf 4161159190))) (node (node (lf 11208351879) (lf 56630687883271) (lf 1153052362329948336) (lf 11208351879)) (node (lf 999903581619536014) (lf 15101206735) (lf 69827176546398) (lf 999903581619536014)) (node (lf 4228243471) (lf 68725718556749) (lf 3227975) (lf 4228243471)) (node (lf 35738221977645) (lf 59930162274341) (lf 126458199326806) (lf 35738221977645))) (node (node (lf 11745239183) (lf 118761216065732) (lf 2023635) (lf 11745239183)) (node (lf 15369347237) (lf 14430150867) (lf 17249050849) (lf 15369347237)) (node (lf 1450159) (lf 16980353237) (lf 3244383) (lf 1450159)) (node (lf 12685058221) (lf 56631493189671) (lf 12685058221) (lf 12685058221))) (node (node (lf 46732801122323) (lf 7315529805) (lf 16577781975) (lf 46732801122323)) (node (lf 12416508069) (lf 9003002017000365523092) (lf 3326221) (lf 12416508069)) (node (lf 12550840499) (lf 15101321431) (lf 3252619) (lf 12550840499)) (node (lf 17114341567) (lf 1639370194458083372) (lf 17114341567) (lf 17114341567)))) (node (node (node (lf 4630683653) (lf 55531042086981) (lf 17114718383) (lf 4630683653)) (node (lf 1532059) (lf 7449731087) (lf 68726725247036) (lf 1532059)) (node (lf 12685025453) (lf 6376104027) (lf 3195179) (lf 12685025453)) (node (lf 12886417588) (lf 9445746397716005126304) (lf 138550545711156) (lf 12886417588))) (node (node (lf 1122439) (lf 15503843527) (lf 1007699) (lf 1122439)) (node (lf 158336117121040) (lf 15101206733) (lf 9445881521099734106334) (lf 158336117121040)) (node (lf 11879702695) (lf 15101305051) (lf 3195211) (lf 11879702695)) (node (lf 11658630518499585720364) (lf 486444291670442020) (lf 139653010145376) (lf 11658630518499585720364))) (node (node (lf 927837190414786694) (lf 118761216065672) (lf 1859795) (lf 927837190414786694)) (node (lf 99517413499013) (lf 14430134419) (lf 1157564759124213952) (lf 99517413499013)) (node (lf 1450157) (lf 69825498701915) (lf 3195235) (lf 1450157)) (node (lf 1564735) (lf 468430992672604198) (lf 1564735) (lf 1564735))) (node (node (lf 12147925139) (lf 7315628109) (lf 8389615675) (lf 12147925139)) (node (lf 101166882275492) (lf 51682885648454) (lf 3326229) (lf 101166882275492)) (node (lf 33538661720085) (lf 140202699612375) (lf 3342715) (lf 33538661720085)) (node (lf 1581121) (lf 15906676909) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1543577607) (lf 15369609413) (lf 1144045712428351662) (lf 1543577607)) (node (lf 990895282853200020) (lf 16040730831) (lf 9445872513900345000124) (lf 990895282853200020)) (node (lf 15906218125) (lf 9224371956933029675162) (lf 3326251) (lf 15906218125)) (node (lf 4228341787) (lf 6913040483) (lf 123158187999296) (lf 4228341787))) (node (node (lf 1207006484530044932) (lf 15503777927) (lf 67076786634802) (lf 1207006484530044932)) (node (lf 15101075617) (lf 14027432081) (lf 9445881518900173848766) (lf 15101075617)) (node (lf 16040452263) (lf 123709890928845) (lf 3342667) (lf 16040452263)) (node (lf 12685107381) (lf 1062975421309026468) (lf 139653412798566) (lf 12685107381))) (node (node (lf 7674638256168252833928) (lf 745551) (lf 16980549861) (lf 7674638256168252833928)) (node (lf 6912598055) (lf 50583239802948) (lf 3227907) (lf 6912598055)) (node (lf 1581233) (lf 69825364451415) (lf 3342697) (lf 1581233)) (node (lf 8523358271) (lf 1071983720075411622) (lf 8523358271) (lf 8523358271))) (node (node (lf 14295408773) (lf 15906513101) (lf 17114833147) (lf 14295408773)) (node (lf 101166882259080) (lf 9076798002144061571270) (lf 3162395) (lf 101166882259080)) (node (lf 32988905898004) (lf 14967038159) (lf 1474612) (lf 32988905898004)) (node (lf 35738289045536) (lf 139104127590573) (lf 35738289045536) (lf 35738289045536))))))
set_option maxRecDepth 65536 in
private def p2716612 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170e116835905ed 0x6060c084490311 0x35e03e80d7039e 0xbe20c4c4730965) (w 0x10dc16f45c5858a 0x7b408245c78922 0x10dc25941e983d2 0x129422184a083db)) (q (w 0x11b41be82fe8943 0xefc22283c2894b 0xf0e28580ca877f 0x172600384d909b6) (w 0x172e228845907b9 0xba22e6c439031d 0xbaa174c2f1088e 0x5940c742f188aa))) (q (q (w 0x174616282e08b9f 0xc06180844f060d 0xc1e041822305d9 0x165e2cb83f30b25) (w 0x79e0f381eb0209 0x127a2e9c39f07a5 0x14da2eac47f098e 0x11fc24f45d78ae6)) (q (w 0x176e11d83e08bb3 0x12ba182c23b0609 0x10dc25745dd88e6 0x6542c045df85ee) (w 0x178e10e82e68bc3 0x12c22f2c2c505c5 0x11fc24e45e788e6 0x17ae11e83008bd3)))) (q (q (q (w 0x11cc2f6c1df0965 0x176626285d88bdf 0x5f22f8c3e50b65 0x4ac0c645f382ca) (w 0x874174412b825e 0x17d60af8212825f 0x14f22fbc1d703fd 0x404130851d0aa6)) (q (w 0x17ee20b81048bf3 0xa4e14982970bbd 0x147a11ec23d0019 0x127a14bc10109d2) (w 0x41228fc1d308c6 0x118417545df8906 0x9ec12b45fd869e 0x13a427e45ff84aa))) (q (q (w 0xd441fc84a089fb 0xd3403c82e88c03 0xcac2c64603843a 0x181e23c84b28c0b) (w 0x402304c43d05c5 0xd2428f451d8a3a 0xb6404d831e8c17 0x18360ab84328137)) (q (w 0x7b417c460f87f6 0x184e0af80fc8c23 0xf0230ac4730929 0x122422e46178442) (w 0x9842eb856688bb 0x11fc25b44898816 0x7040e881048c33 0x186e0b281788383))))) (q (q (q (q (w 0xbda30ec56f0a71 0xcf418f461f86b6 0x5940c646218132 0x70c0ea81048c47) (w 0x2a40d181f483ab 0x13a427340a9815e 0x75c23884b283eb 0x13a6239849089cf)) (q (w 0x10a2312c1df0c45 0x189e239849107d2 0xbda314c381096d 0xff4133462b858a) (w 0xa6e218842b0536 0x18b621881190851 0x412317c4290806 0x7240f34631890e))) (q (q (w 0x84e05d82130422 0x137e27084df000d 0x10ac218827f0805 0x18ce0d8849489c3) (w 0xb9231ac2730921 0x39c082463780da 0x146628c81008c73 0x18ee17084370921)) (q (w 0x41229cc53904c1 0x12520e7c1cf037e 0xc7a31ec2df086e 0x18fe242837b0132) (w 0x6922f6c4390bd9 0xffc1de41a5812e 0x190e21c84b28c83 0x136626d84d9000d)))) (q (q (q (w 0x12e226dc37b0981 0xb1430f464588fe 0x19260eb81928c8f 0xf02325c1650321) (w 0x25404f464d844e 0x5ec21c84948c9f 0x13fe2b884fe8ca3 0x1532113c22705d1)) (q (w 0xd961b282610bae 0xe4a02bc13d00ad 0x9fc215413d86de 0x13c02e427f8862) (w 0xb541b382fe809f 0x6ec0e4810486cf 0x101c20485f88377 0x194e21d83d68baf))) (q (q (w 0xbea15bc2b70735 0x25c04f439b8ca6 0x19561f9849c8ca7 0x10c232bc02d07c1) (w 0x7d400346598582 0x196e160843283eb 0x12e232ec39f07a9 0xb0412b465f8c62)) (q (w 0xfd410f83ba8cc3 0x199609d86308cc7 0x199e0e581bd0209 0x1982334c3a307b5) (w 0x105c3184661847e 0x14a2335c4bf0976 0x14a610d82610c3a 0x18c408281f10975)))))) (q (q (q (q (q (w 0x12f422584be8c3b 0xbe0178056897b 0x190202bc4650c2d 0x119432644bf88be) (w 0xa4e1b082928c2f 0x1a272c4e5000d 0x138c00344dd89ba 0x138e28a8100800f)) (q (w 0x40228ac5170201 0x14d413041018a36 0x146e29b82608a2f 0x98229ac53b04c1) (w 0x14fc13045378a7a 0x14ee2ad83a084c3 0xe8229ec5570741 0x15dc23e43a18ab2))) (q (q (w 0x11f62ba847c8a7f 0x145a271c57109c5 0x15cc26e45178ae2 0x14562b9851489bb) (w 0x14f228dc5730a35 0x15bc276453d8ae6 0x13d62b784f489db 0x14ba288c56f0a21)) (q (w 0x15a4003452f8ade 0x4062b48100800f 0x14aa29ac5690a69 0x154c298452b8aa6) (w 0x150e2a985428a63 0x13922a8c5530aa1 0x154c29b44e58aa6 0x1436292850c8a6f)))) (q (q (q (w 0x13da281c5250a05 0x149427744f78a4a 0x1426292850889df 0x5ea292c2230019) (w 0x103c215455382ca 0xdc415983908aaf 0x12f408b86648ab3 0x7bc108820d0976)) (q (w 0xc2208bc46d0702 0x18240bd421186a6 0x127c08c85de8ab7 0x11fc25d41198942) (w 0x15be1ab86068ad3 0x18822b8c16f0349 0x15ce240837905aa 0x5c416b808d00d5))) (q (q (w 0xb92035c077012a 0x5b40c742d784e6 0xc8c1ab838a8aeb 0x177e23685688aef) (w 0x148a303c483093d 0xbaa0dcc1b90202 0xa0424f45238102 0x129611a84a48c13)) (q (w 0x6322f1c34b0bc5 0xe402f46218872 0x7bc10740398082 0x17ae04785ea8083) (w 0x10fa0dbc521036d 0x11dc24a452182d6 0x193623684c08c83 0x12c2183c469060d))))) (q (q (q (q (w 0xfc2332c125024e 0x19921f8c5170ac2 0x188609281230c42 0xbfa020c4cb0081) (w 0x1862336c46f0476 0x48c0c9466f8986 0x42424b4125824a 0x19ce0d586408ce3)) (q (w 0xf5a020c0bb0081 0x48c32e4675804a 0xe7c1d94677824e 0xa3c14a83d28cf3) (w 0x19d601186748cf7 0x10c22e0c3810b81 0x9dc1d8467d881e 0x1a0611d83da8cff))) (q (q (w 0x42c3384683881e 0xb3c18683048ce3 0x1a161ae84b2860b 0x1862343c47b0961) (w 0xfec2f44689882a 0x171a0e8c46303a2 0x83a345c26b04de 0x7bc05d866b02b2)) (q (w 0x15b4205468d8996 0x1a4620783dc8d1f 0x103c184845707b5 0x114c26046938476) (w 0x1a5e16382de8d2b 0x63a34cc4830945 0x7a433545ed8bda 0x7a432f469b8996)))) (q (q (q (w 0x197e265815902a2 0x103c32f840f04fd 0xb3c336469d8996 0x120c24e466d861a) (w 0xb7c1d584908d3f 0x18640a0861c8d43 0x12720e8c1d10bbe 0x177e08281c107f6)) (q (w 0x14da351c1f30cd5 0xe3a1abc35d06ae 0x54408242a98552 0x8d413346a582b2) (w 0x1aa603d800c8d4f 0x17b2183c2cf060d 0x6c12745ed83be 0x8a4127401b84ae))) (q (q (w 0x18be20a862e8d57 0x1ab620b81f30971 0x1abe04081cf0305 0x19de0ee867703fd) (w 0x158a33dc67b0719 0x14ae1f7821b0a56 0x1ac61708115002e 0x171e1f582170b8d)) (q (w 0x1ace0ee80df0319 0x8c235ac0e10321 0xf4a118c3d301c2 0x19ee33d828d0512) (w 0x80235bc40f0859 0xfa424b41498292 0x1aee1bb82fe8d73 0x1a0a064c1110191))))))) (q (q (q (q (q (q (w 0x6c4249468388da 0x1afe267849a8d7b 0x126a360c34105d1 0x103c32f46c387e6) (w 0xac32b465f88d6 0x1b161fa84328caf 0x1a82363c4c70c89 0x149c10d46a188e6)) (q (w 0x10c02f452789b2 0xfdc06c83bc8087 0x1b2e1d183bc8d93 0x80214cc2930531) (w 0xe62100c1b30ce2 0x12f2338c30f0582 0x50c05746cd882e 0xc3c1c840af897a))) (q (q (w 0x88c17441438582 0x8dc1ed46cf80fe 0x106e235841b0da3 0x12de235840f096d) (w 0x12f2340c46f0d01 0xbb2369c41506e2 0x73425042ed8442 0x1b5e0af80408dab)) (q (w 0x182a355c01b0d55 0xe8c02b460b88fe 0x1b6e23f86ac8db3 0xef236ec0c1072d) (w 0xdcc1c846df87e6 0x1b8e1ad85ee8dc3 0x178a176c46505d9 0xb3c18685e388c2)))) (q (q (q (w 0x1b9e0b2843e8dcb 0x17aa374c2b104b1 0x117c36146eb86fe 0xdbc18785ea8d87) (w 0x1bbe0af84328ddb 0xbaa378c06d0bc9 0xfcc34f46f385a6 0x4e609c842e8d3f)) (q (w 0xe4a37ac3a30781 0x117c32a46f786e6 0x1be60ef81fa8cab 0xa7614e829f0979) (w 0x1bee237823b07c5 0x1bf61a380bd0725 0x1bfe0b281df031d 0x5e218fc337063d))) (q (q (w 0x11402f47018362 0x74c32a42bf857e 0xac4218470388fe 0x10cc14f842a8e0b) (w 0x1b6e26186da8e0f 0xefa0e8c4c303a1 0x3a407d47098186 0x1c3619582de8e17)) (q (w 0x126a387c2c104b1 0x117c23f83f30986 0x1c4e19084a28e23 0x18ba344c3710d11) (w 0x98e26482630566 0x18c40e781f10ae1 0x56c0a98571820a 0x104c0a7842a82b7))))) (q (q (q (q (w 0xbea317c4a103aa 0x11ac1ed4715858a 0x9dc18b82608e2f 0xc1623783048e33) (w 0x1c6e207846b07c5 0x1c760f181e50bf1 0x45e26680bf022d 0x1c7e0e684d10941)) (q (w 0x1a6608281d50d31 0x1c86037807103e9 0x1c62391c32b0c79 0x5ec249801503ea) (w 0x1aea392c179092a 0x154a35dc46d05aa 0x44424b472785ba 0xbea394c1b502f2))) (q (q (w 0x1cae0448191004e 0x1842396c2890465 0xc1a308c1df06b6 0x1c4c16f4307861a) (w 0x103c23586448e5f 0x11cc1ad84ae8e63 0x1cd619585d08e67 0xbba39bc3ef0925)) (q (w 0x10239cc4650442 0x1054382473b834e 0x3a411f83e08e0b 0x1cf6152824e87c3) (w 0x192239fc479087d 0xa7c20f4649810a 0x1d060e68600883f 0x1d02398c4c30e61)))) (q (q (q (w 0x13242ac474189a2 0x1a7e22f869e8ab3 0x1a4a381c4c30e05 0xf9433c469388da) (w 0x171e19785c68cf3 0x1aba34ec46b0d39 0x118c2ef46af88d2 0xf7c22683e28bbf)) (q (w 0xf8e197868a87bf 0x15f20e8c46d03a1 0x9822bdc57b07ca 0x5f22bec3230652) (w 0x131430c40c7818e 0x150e2a185628d17 0x6322b1c2c1072d 0xe423a1c1990336))) (q (q (w 0xd8a3a2c2c10622 0x1aa22a6c51b0a9a 0x91417540838106 0xc22041c08305de) (w 0x64216ac46d05aa 0xb7a354c08702da 0x1ca31ac32f0c6a 0x13023a3c4d909e6)) (q (w 0x2243a344c1883a 0xd1c1cb4749810e 0x6cc24a474b857a 0x634011808a8e9b) (w 0x8ec1b3408b831e 0xd7c257436788de 0x1734258474f88f2 0x1d4e29982328ea3)))))) (q (q (q (q (q (w 0x1d561af83610bf1 0xbbe222845705dd 0x1d5e272851301c5 0x12d23acc4e50a39) (w 0xd6c25a475b86c2 0xfe415c84288ebb 0xd4419e82668ebf 0xb041f98432867b)) (q (w 0x28c05380a48ec3 0x5ec00a85c88147 0x4b431140a782f2 0xc9c38e85f90bce) (w 0x17260da81ad065e 0x14e23b1c0630e8d 0x102a3b2c35906aa 0x1b42f94767824e))) (q (q (w 0x14e429782328ed3 0x1db623584b88ed7 0x10fa3a9c1f50ea5 0x21c17c476f859a) (w 0x1b1e23586c68ee3 0xeca3b9c6430319 0xe6a1d9c10d022a 0x1242117c22f0112)) (q (w 0x124a1cdc475064e 0xd6c259477588e6 0xc942eb477783be 0x1dee1ad83888ef3) (w 0x12ba0b3c16702f1 0xe4a3bec35d080e 0xc2e1a1836f0616 0x4f21c9c3270d2d)))) (q (q (q (w 0xc5c248413d861e 0x6b4249477f88ea 0xebc0bc478188ee 0x14d42a483308f07) (w 0x24a2a4c2710a6b 0x1454287419f833e 0x76c28e451581c6 0xb1431a41db83c2)) (q (w 0x134c1a486d483c3 0x89e03f82268dab 0xaa23c2c3550bf1 0x38411742a9865a) (w 0x4a409883d4845f 0x22c00384fa8f0f 0x75c06e8622800f 0x1e2603884de89f7))) (q (q (w 0x1c523b1c0250ec5 0x19fc16f401f803e 0xa442ee467f842e 0x1e361b082f70f17) (w 0x174150804d0485 0x97c198404d84a6 0xc9c23a84948543 0x1e461f684928f1f)) (q (w 0x30426983490ac5 0xcc62a283308183 0x15162b084770e6d 0xcc419385170bf2) (w 0x77c25843318a2e 0x1cde13885268ac3 0x1a3634681c90cd5 0xd8423981e104c1))))) (q (q (q (q (w 0x6cc3c8479386be 0x1634262860a8f23 0x182e2bf85870b1e 0x10fa3cac2c1049d) (w 0xc643a78233079a 0xda4133425f84be 0x62e0c5843e879b 0xc9c2fc81ab0661)) (q (w 0x11fc261851e8663 0x127c273820c8a3f 0x139e28f858e841b 0x12cc148847904c1) (w 0x79428c4479896a 0x12ca3cbc189036a 0x1c5a3ccc47b0332 0x14e23cdc40f0746))) (q (q (w 0x16ca197c32f064e 0xfcc1df45398692 0x59e0d681668f3b 0xb8a150c25b0541) (w 0x14fa39bc2e10e6e 0x12420cec319033a 0x5c3b143198872 0xb142e282df05ee)) (q (w 0x18640d085fa8a7f 0xeec08d844d0cd6 0x19541f9845f0f3a 0x21c034411b88fe) (w 0x19ae207876c8bf7 0x1a4623583a30d21 0xeea3b1c5630b0d 0x21c2ba476d88a6)))) (q (q (q (w 0x1e7e1d183ba8aeb 0x14823d0c0170e8d 0x5c294447788ee 0x1e8e05f85868a43) (w 0x6da3d2c1dd0a39 0x13243b141b789c6 0xf412847638b1e 0x71426a85f48f4f)) (q (w 0x1eae19b82668f53 0x1c84395c1650e55 0x10420b81ba8f5b 0x7bc265815f097a) (w 0xefa3d7c58f06a6 0x16023d8c0cf07ee 0x1a9410447af8f5e 0xf412a47b383ce))) (q (q (w 0x1b360f986cc8f6b 0x1a2a3dbc1f30209 0x127c25084410846 0x1eb2345c39708fe) (w 0x22409247ad858a 0x7742ba81ff09be 0x1ee6100851c824b 0x15e401e82c304b1)) (q (w 0xb7c10a838f0166 0x1ee633987b88f77 0x1d9429b81250b1a 0xd541ac826b070e) (w 0x1eec16282df002e 0xbcc18982c50ba2 0x1ee21c3c38505b6 0x2243d04125824a)))))))) (q (q (q (q (q (q (q (w 0x125a3d0c2fb00c6 0x148421f847d07da 0x7e407183cf0a3a 0x15d435481dd03b2) (w 0x1444039800502da 0xd643b2853709ea 0x125a0b6c01706aa 0x7e42e6447d8362)) (q (w 0x1eba0fcc1e1092e 0x9cc0fc4387870e 0x5e20fcc2c505be 0x18cc2bf45cd8872) (w 0x1d2417d46338b1a 0x7740c947b9851e 0x1d1c279802709c6 0xa5c29d474780e6))) (q (q (w 0x10fc0ee83a7079e 0x19603285750d52 0x7e42a785510249 0x96c00b874906c6) (w 0x49616282df04ba 0xb1416f80170f71 0x1943a341f98ba2 0x1dfc3a6874905f6)) (q (w 0xe1c0fc854d0636 0xb1416f801702ea 0x4943d786730ba2 0x17440ba83870f5e) (w 0xebc05340658b1a 0x11f40d8872902f2 0xb84037872b02ca 0x1942bf82c505be)))) (q (q (q (w 0x41c0fd40658f5e 0x38a092c179014e 0x6bc28e41f9879e 0x1942c6425b8352) (w 0x11f40d8878280cb 0xc6e319857f0872 0xe3a1c3c5cd0929 0x5d4115816d0e7a)) (q (w 0xe1418987a1042a 0xb6c305817505e6 0xb8403281750916 0xb143d782df042e) (w 0xb7c10a879c82db 0x194162858901a6 0xe7c1da416d82da 0x2be0f980ae874f))) (q (q (w 0x85c2c484c30235 0xd542bf87ad04c2 0xb7c10a835306b2 0xe5a08dc2c505c2) (w 0x2f42b14355817a 0x161c1a484c506a6 0x1940b6858f0236 0x11ac0f984c080cb)) (q (w 0xc8428f858c8237 0x1d8a0b6c0650656 0xd4c2c38397817a 0x5b60b680650642) (w 0x1bd2260c1ab03f9 0x15fa2a7c46701a6 0x754345416d82da 0xcac2c34551898a))))) (q (q (q (q (w 0x55c082456380ca 0x182e07c85cd829e 0x137c2ba819f0bf5 0x1eb40be82e30032) (w 0x140c162872b02ca 0xca43b2857d033f 0x5b4032831706b2 0x155439082e28a07)) (q (w 0xc5c2a6836304e2 0x152c0cf854686c7 0x1cac18b83630542 0x1942b18503058a) (w 0xd4c1cb416d82da 0x5b41c280650642 0x43c083805a80cb 0x67e0fc843e82db))) (q (q (w 0x93a032c0650b1d 0x15f439085e5042a 0xc4c1c682a50512 0x8ac1c282db05e6) (w 0x1ed20fcc2c505ee 0xe221b1c5e5042a 0xb6c17983130e7a 0xb7c10a822b070a)) (q (w 0x11240d24503858a 0x734107849f0d4a 0xcac2c6847f098e 0xbdc05d85030642) (w 0x140e162858103de 0x151e162853f05c1 0xc8419584e70b19 0x139e032857f0a8e)))) (q (q (q (w 0x2cc15287a70af1 0xb7c1c58389042a 0xb6c1798313058a 0x27a2a6c22b070a) (w 0xdec04c811b03aa 0x162c01e85ff04ce 0x1eb42be82870b86 0xbcc18982c500da)) (q (w 0xc84115838505b6 0xd8c195858d08fe 0x7e405880b30af2 0xbdc11584e70a9a) (w 0xc4c28185c50112 0x19416282f305b6 0x67421f411b870a 0x5ec06381f50752))) (q (q (w 0xca0fcc2e302fa 0x752019c0e500a6 0x11402f80a5029a 0x13ec39840458576) (w 0x8a402640538e36 0x1f400640398072 0x11d418e404d80ee 0x151c190839680bf)) (q (w 0x19408d858706ea 0xa1e0a285f6829b 0x5e215dc11b0b0d 0x1472062c1af018a) (w 0x83a053c0a70352 0x6ec04b83138d4a 0x7bc1ba80ab015e 0x171426680850f46)))))) (q (q (q (q (q (w 0xaec08d80650b02 0x11f4139821a8157 0x5d416282df0636 0x117c2ec431b8916) (w 0x5ec0fc81a70b12 0x7e62c682e10642 0x46c18d83210ec5 0x14b415d80bd06ea)) (q (w 0xbdc01280710e42 0x53405585c5058a 0x2bc2a8411b80ca 0x46c2c684c50692) (w 0xaec05e8375010a 0x7e2057c0650b8a 0x21c057817b0362 0x171417b802502ca))) (q (q (w 0x53403282c50156 0x16c05b40658576 0x196032858e8157 0x4840ea86530209) (w 0x46e195853e815f 0x15d40a6c12901c5 0xd6c08d41f98d52 0x79c268820a8237)) (q (w 0x6040b780cd0d4a 0x163423181c70306 0x15fc2c085e10236 0x83208dc06500da) (w 0x71423180bb09a2 0x15fc2c0858d0bc2 0x46c17087350642 0x46e03282c506b6)))) (q (q (q (w 0x46c2c387a30f51 0x25c3d9411b8b02 0x15fa105c09f038f 0x17842bf411b8236) (w 0x12208dc11b041b 0x274104828302ba 0x3440e381e70416 0x67a024c181019a)) (q (w 0x63c0c884ab03ca 0x5762cb842a813b 0x38c28985310465 0xf440968027033f) (w 0xb1417d87510326 0x71e03281df06c2 0xa441e8812d033d 0x77c25a8773033f))) (q (q (w 0x171416282f7004a 0xd6c2c3420b80ca 0x54064428380ca 0x162c1cf83b50762) (w 0x1d9c37c40c98b12 0x3241dc83c5091e 0x42c37c40c98b12 0xaee23981b30926)) (q (w 0x61a18dc4090661 0x1d540b18121039e 0xc6c1d08477087e 0x3241d2846701a6) (w 0xb1400b801505be 0x7d428685e706b6 0x2240ef85750f26 0x78429b856b038e))))) (q (q (q (q (w 0xaec1b0835f08e6 0x162a064c0650236 0x119c06983c10746 0x85410c85890636) (w 0xaec06485d105c6 0x7842f3879303ea 0xd841ad82c508e6 0x22403281df0aea)) (q (w 0x1e72064c11b038e 0x85c0b1c58901a6 0x85400b81f504c2 0xdc01980a88577) (w 0x99c00680550472 0x3c04f8099012a 0x1d2405e81d304d2 0xaec16f83210a6a))) (q (q (w 0xd4c0fb84a7058a 0xa0c1b0835f06b6 0x22404281df0aea 0x71c064858d00ca) (w 0x8640b140338236 0x854138826103ea 0x163401985d105c6 0x15d40e380890192)) (q (w 0xd7c08d82c503be 0x62a019c06506c2 0x162c1e983d70952 0x34c1e0839d0746) (w 0x7d410c858908ce 0x71c2ba82f50112 0x854138826103be 0xcc03685d105c6)))) (q (q (q (w 0xd841af811b058a 0xe7c33f403380ca 0x46c019820a80ab 0x76c2f340338afe) (w 0xd841af8548812b 0xcba054c06506b6 0xb7c037807109be 0xdcc13340c985c6)) (q (w 0x8ca0b1c36b0237 0x12ac298843f079e 0x2740c8818f0a26 0x7fa04ec36105ea) (w 0x77c310812b0156 0x4940d780a68317 0x62c0718055038f 0x141c275850f006a))) (q (q (w 0x1374272826d04f2 0x1c429a84df09b2 0x77c31282e30192 0x1724393405582ca) (w 0xd841af80550152 0x1cac04e82fb010e 0xb14019806502ca 0x11cc2e4872480ab)) (q (w 0x79423c40a982ca 0x4340fa84df0a32 0x5f4071c7990032 0x7d616e82710e4e) (w 0x2a40fbc0c10b19 0xbec02a80870b02 0x1941a98361013a 0xcc162872b02ca))))))) (q (q (q (q (q (q (w 0xa440644055870a 0x9a40b1409d8bba 0xa842c685350182 0x14cc2a5825f013a) (w 0x1cac0b282e30f5a 0x7d43158385058a 0x82c2e28581010e 0x1cac0b280550c56)) (q (w 0x1560198065058a 0x9c4071409d8506 0x594171817d02f6 0x44c084805a8153) (w 0x3240b681788193 0x78c1c68519016a 0x11e4144829303ca 0x18ac0b283290afa))) (q (q (w 0x13ac01a85870a0e 0x1c43d684df09b2 0x82c2e280870152 0x1cac02a809d0c56) (w 0x1560198065058a 0x5940ef818b038d 0x161c0fb8580813b 0x85c13a826b013a)) (q (w 0xd843c98261006a 0x1941a9835b06be 0x141c27287ad05be 0x1c426c84eb09be) (w 0x154170806f0e56 0x1e5a04ec033058a 0x2a60c4861503c6 0xdac051828504cd)))) (q (q (q (w 0xd2436a81cd06e6 0x161c2c0858d0182 0xe7c39f40a380da 0x9ac396821b04c2) (w 0x2a405183890512 0x14cc04e862b0416 0x1c43d684df0a5a 0x15416f82e100de)) (q (w 0x194162872b02ca 0x4540db40338066 0x19606784be80ab 0xf72024c1c50091) (w 0x1064217409d8826 0x28e0e08499029e 0x412054c4cf0d85 0x9c3a940c187fe))) (q (q (w 0x33e01b870a8193 0x94a071c1210209 0x4b425841138452 0x58e351861c822b) (w 0xefa051c2b30145 0x17320b6c3f5043e 0x105c270418b83e2 0x5720dbc1bb0392)) (q (w 0x70c0ea85cd082e 0x10141ef415d8916 0x71e00c855a8387 0x726220844d0781) (w 0x1c8c0bc83af08f9 0x7d60b2832b0362 0x17140c8828f0191 0xe22064c2c505f6))))) (q (q (q (q (w 0x7de3b2862b0e5a 0x1d62105c2b90865 0x8ac0e1421b81c2 0x1cdc00c82e28387) (w 0x13fc285422982fa 0x6a406583230126 0xc0438069035e 0x8a40bd817d05c2)) (q (w 0x112001c2c502ca 0x7643d2404586a2 0x10740f9864480d3 0x114c36f409388d6) (w 0x462054c45f0152 0xe0c30e40cb8296 0x127c24e833d07f6 0x46623f86ad03aa))) (q (q (w 0x11fc25c82a30ad1 0x7ce20883de82fb 0x412114c3fb03d1 0x104421841a5834a) (w 0x1cc4114842a8457 0xf02114c65f081e 0x10aa06dc22501b6 0x79c25a83fb080a)) (q (w 0x73405d820f03ae 0x199c107425f86b6 0x1964307841303ce 0x97c2c387a30582) (w 0x163a12fc58b02be 0x8a62c5825f0452 0x1a9410f870704cd 0x1b7a12fc3bb0902)))) (q (q (q (w 0x114c12f426d88be 0xfcc22f86550d3e 0x9c620e86c684bf 0x8a213ac41d07b9) (w 0x97c2c4422989a2 0x8a401983e509a2 0x7a41384229839a 0xc4a0f4c6670396)) (q (w 0x32c107425f83ce 0x17cc1d685e48197 0x104c32c42718066 0x8a6114858084f3) (w 0x9d20f9c23703e5 0x9d623581050c72 0x412115c2b10455 0x54c027428387f6))) (q (q (w 0x54e20886d0809f 0x11fc2f486ad03a9 0x70a144c3f308be 0x7c43db41c381ba) (w 0xa4e1a485d88523 0xe32150c2af0dc1 0x139412d42a3854e 0x30624180c08567)) (q (w 0x128215dc37b04cd 0xd240ea849f0182 0xbd618783668183 0x67216ac37705a9) (w 0x1314344419d891a 0xc2e05e830a85f7 0x1d8206dc46701b5 0xe040e84313899e)))))) (q (q (q (q (q (w 0x30622f80c083a3 0x122041c4690105 0x130c1444049832a 0xc6e0f7868c8513) (w 0x1120fcc00503f1 0x130c0ae4045807a 0x28e26780a282bb 0x6da08cc4c30231)) (q (w 0x2ec02441b78996 0xc6e265831a8093 0x6da0aec1d302b9 0x7c42ef41b7839a) (w 0xdac19a8390863b 0x128424182828647 0xcc60ea8283893e 0x1054382818b0979))) (q (q (w 0xcc636683308317 0xc8410a876d0945 0x24c18e873086a3 0x17a2049c4c308fe) (w 0x11401c431d8c12 0xe616180b9007a 0xb82022c7570c49 0xd4616285e506a2)) (q (w 0x187c3b981c30969 0x117c39741c386b6 0xabc37b436387e6 0xd9e0ef81c2855f) (w 0xd8e10a81d306c5 0x9d21b9c2c506cd 0xdec13ac5cd0536 0x103c25b81f10e2e)))) (q (q (q (w 0xa6e23f84c30e62 0xfec2ab438d8b1e 0x1b6c0f885cd020a 0x11342c784c30e62) (w 0xf942df41f1871a 0xf942ca438d8b76 0x58401c43918b26 0x7fc05980398af6)) (q (w 0x1a431187570246 0x1bc03880c509ca 0x9c4395816500da 0xb6c17983e50b6a) (w 0x8a40198391058a 0x9ac02d8038872f 0xd42938107021e 0x13ac16f804b02f2))) (q (q (w 0x15f427880a704b6 0x1c8426f84e509b2 0x1acc036806f00e2 0x170c39581650006) (w 0xbcc1cb85b90b66 0x7c41c882c505b6 0x16d2001c2290066 0xf942c540398be2)) (q (w 0xd52053c0330097 0xdd405382c10a72 0xc1c2838d0986 0xeda001c03303e2) (w 0x10d410b82df0e32 0x1d6c258817704c2 0x4b437c874f096a 0x1c439087570c42))))) (q (q (q (q (w 0x1894138872b0aea 0x41e1e282c503be 0x16ca087c3670b21 0xb14087810706ce) (w 0x2ba083c2290006 0x1c43ab8349017a 0x9c4395857500da 0x8a416281df0c4a)) (q (w 0xf1426782c10c1e 0x16242bf8003020e 0x1b9a001c589014e 0xb7c0bc853b033a) (w 0xb142f281650f5a 0x48402240a7878a 0xb7c19086990e56 0x29c2f2806f00e2))) (q (q (w 0xf141d28229058a 0x85436580c300ca 0xe8c22f83f30776 0x1140878598808b) (w 0xe8c11482c50536 0xd2431740458006 0xc02284cf07e6 0x170c3d6857c808b)) (q (w 0xb7c19087110b7e 0x11400182c50bca 0x1bc03882b280cb 0x17cc39586b302f2) (w 0x29e16285bf02ca 0x130c2f481a70c35 0x8543ce80c3014e 0xc1f9845f00ca)))) (q (q (q (w 0x5e2032c229008a 0xa22053c26d0186 0x5940d380a7089a 0x1942db84c30bd2) (w 0x19600183f308be 0x1664261815d0bd1 0xfcc22f83a500ca 0x30c3ce40658006)) (q (w 0xb8c0d3821502fe 0xfcc22f82c506a2 0x2be1e482f6814f 0x12d41e5812d0ead) (w 0x17b401281df0c4a 0xcc162835b0c3e 0xacc09241078452 0x18940b2872b01be))) (q (q (w 0x1c408385b503be 0xe9416280a700de 0x8a403280450006 0x1dcc1e5861e814f) (w 0x16542c8835b03be 0xcc1628065014e 0x302022c0450452 0x1142678313029e)) (q (w 0x163c04980038006 0x12e0258588808b 0x161a022c033008a 0x12c114804506e6) (w 0x114c1b140458066 0x114069826d0f3a 0x412022c003058a 0x19623181c10c0e))))))))) (q (q (q (q (q (q (q (q (w 0xd24032814f04f1 0x133c00182c10c1e 0x196019804b008a 0x114c32a80a304cd) (w 0x2a41368335068a 0x114267806501a6 0x111424f40038006 0xb4c2fe404588a6)) (q (w 0x7a42ea406580f2 0xce41a582668147 0x25c02380e2814f 0x139404f80a504b6) (w 0x185a023c00f00fe 0x25e1d1807f81aa 0xfe42f184550d7d 0x29603c800c813f))) (q (q (w 0x32054c0790c9d 0x2240438047019e 0x2f42c780a90dfe 0x69c06184610526) (w 0x11e0018583069e 0x11c423f87770b1d 0xd6c0f683668183 0x130c2c740cf83be)) (q (w 0x161c060849f019e 0x11840d38581069e 0x154c02380030b06 0x15fc0cb85810be6) (w 0x16240638756808f 0x12c41ff8023025a 0x79c311818f0aea 0x128423880cb03ae)))) (q (q (q (w 0x154c3d181a7093e 0xc2c1846102ca 0xd04051858f0afe 0x11841e2838509a6) (w 0x30602380030b06 0x8dc31c840104cd 0x12bc20283db07ba 0x112c23884830902)) (q (w 0xd3c24f84a1008a 0xd6c001858308c2 0x154c0d380458b0e 0x29a065c57f0182) (w 0x11ac0f780a302fa 0x160c23080cb0b1e 0x70a051c0470006 0xbf2053c35b03da))) (q (q (w 0x32e0448191004e 0x1464272851103f1 0x32c05381e50a3a 0x1e6436c8589018e) (w 0x28c263858f06b6 0x17cc0618553021a 0xf1402380c10b0e 0x15fc0b280030b06)) (q (w 0x99c05e82ae808f 0xbac36082d1043a 0x1184023806d0622 0xc2c185870682) (w 0x13642798074808f 0x28c00a81788147 0x31e16687708183 0x10c41ef82490c15))))) (q (q (q (q (w 0x5e431c84130186 0x69c0e581bd0cce 0x1604268815f008a 0xe140b280a703be) (w 0x1162bf858f008e 0xc2c184610231 0x99a022c04508d6 0x1a3a023c27b053e)) (q (w 0x3042a940a7852e 0x97a06ac1650183 0x127c250848307f6 0x734230834f0176) (w 0x41e1b484b681c7 0x1472086c6670505 0x67c30f410f83c6 0x7b425a8643031a))) (q (q (w 0xd6c30881df0112 0x4861a7851e8233 0xbdc17c80250ed5 0x38e26880e2824b) (w 0xc24f81a70181 0x30623f816508c2 0x14520aec4d10ddd 0x173c0c881dd03b2)) (q (w 0x5f61a7871082ef 0x6761a984c30661 0x162c11784c30181 0x31c0ba8045069e) (w 0x306230834f033a 0x30606081210afd 0x122071c0e30b01 0x14c428940498102)))) (q (q (q (w 0x46608c858e8243 0x94a060c0e30182 0x33c2c7419d8442 0x168c1f285a0833f) (w 0x12c0be8118837b 0x114060c0e30182 0x464049819e8233 0x7f2049c0e30182)) (q (w 0x118404f40c183be 0x18fa04fc3110682 0xb412740e385a2 0xa84133402d84b2) (w 0x27c16083110646 0x24c2c3409f8682 0x24c267809e8127 0xac415c82668127))) (q (q (w 0x115c22783e0813f 0x28e03180a28233 0x195c2e5813b01f1 0x5bc0068639020a) (w 0x12ca09dc45102e2 0x12520bec47b03c6 0x1044334419f8656 0x72e26a86dc8387)) (q (w 0x38a0f4c0df0cb9 0x6ac3aa40e38676 0x19cc28c41f18366 0xc9413041f98402) (w 0x926019859c8453 0x97e23f84c30ca9 0x5940378071000d 0x9ae14785f8800f)))))) (q (q (q (q (q (w 0xb82138c06f0f11 0xada13cc06f0592 0x78c343427b867e 0x8c611883d48507) (w 0x842144c3330729 0x9d438b4211810a 0x103c2298485090e 0x70a13ac4c9096e)) (q (w 0xcec13341c38482 0x5943804241869a 0xa6e11d87948527 0x19f214fc33b05d5) (w 0xf8c1c742a18992 0xff410542b38656 0xade1c0831a8417 0x6ea056c0990159))) (q (q (w 0x84c05d85f502a2 0x6ee20285dc82a3 0x1b12079c0f307b9 0x87413342138572) (w 0x70e23781c2859b 0x99a171c3f50f3d 0x92c17442eb86f2 0xba633a86b48497)) (q (w 0x11542518421093d 0xbde22384570d02 0x19ba046c08d0019 0x79c0d242f988da) (w 0x4341fd84430892 0x4360ea84d10e3e 0x69620a837d05f1 0x67217cc46d0d35)))) (q (q (q (w 0x99a0cec0370472 0x135413d4239867e 0xbf608481fe84f7 0x117211cc3330471) (w 0x119c36442d985b2 0x7603e801c8627 0x17e163832700bd 0x49c14a83170911)) (q (w 0x9dc0fd84b30962 0x6c430a84730d7a 0x1560cc805484ef 0x48611981210299) (w 0x6cc0fd810b0925 0x62409885dc8217 0x536187829a8263 0x1632013c0270241))) (q (q (w 0xfa438441218006 0x85416e847d070e 0x11ac07941fb8362 0x3ce2c7840f0542) (w 0x8ce10a86f10309 0x1b40c381a70ee9 0x8cc079858d0bca 0x1b2c10a813b07d2)) (q (w 0x34c2a7831301b6 0xe8c160800308ce 0x15fc23986e681e7 0x4ee16280030b1a) (w 0xe941f3855d0a7a 0x8ce01980f3078a 0x163c13a841b0799 0x8ce1d1816d0466))))) (q (q (q (q (w 0x1a4209dc13b0b1d 0x8cc09d82a101da 0xf9c2ae853d0582 0x3cc1e283a50066) (w 0xb7c29082e081db 0x3cc19081ca81e7 0x4ee162835306be 0x1a5a119c21f05c5)) (q (w 0xc9c3c7839b0d62 0x41a12ec2c504ba 0xd52083c4c9090a 0x175a14dc33706d6) (w 0x158408583c708ee 0xdac0e5858103be 0x16342c5847303c2 0xb140018033066e))) (q (q (w 0x163c18a80ed0582 0x1324160829a85bb 0x7c42a242dd85ba 0x25420485170bae) (w 0x2bc2ee40958a6e 0x15fc1498580815f 0x5b406980c302be 0xc5e264858e85c7)) (q (w 0xc6e2c7870504cd 0x84e18b82dd0426 0x163c13383710315 0x48416e821305c6) (w 0x6ec32c418b862e 0xb0426a815f0276 0x77c08580948277 0x162c09d85810bde)))) (q (q (q (w 0x11cc12e81e10f1a 0x3b41d282c50316 0xeac34b40958242 0xcc193839b04ba) (w 0xcc04a804a81db 0x1af41f681da8217 0x11cc039813b84ee 0x160427a80050002)) (q (w 0xcbc29b876b0b1e 0xd4c14782750396 0xf1416087150b8a 0x16242e380ed0216) (w 0xc84001858d012a 0x4ee239813a8003 0x102c0ff81330155 0x4c0ef85610ece))) (q (q (w 0x160409d80730022 0x15042b381cb0556 0x14dc27a850906a6 0xcbc13081250a36) (w 0xb141c284730f1a 0x3b408583c50582 0x163404a85890b8e 0x403183210006)) (q (w 0x461ba82748003 0x16c01a8021003d 0x179c0ff8133016e 0x7c401f81db0cca) (w 0x72c3ba85810366 0x179427682190756 0xb041908001065e 0x1424277853708e6))))))) (q (q (q (q (q (q (w 0xf14092835304c2 0x3b428d85410556 0x1e3404a85890b8e 0x163408580110b1e) (w 0xcc1c282c50006 0x1624008858f0d42 0xcc16280030b1a 0xa82000c10b012a)) (q (w 0x4dc1ee40138cbe 0x7e23584530c62 0x6d43ba81110c35 0xbd410f82668043) (w 0x169a01ac14d0386 0x42ce403f8006 0x8941e0405b8b36 0x66c0cc818e812b))) (q (q (w 0x11bc1d185da8157 0x42e03c86f2816f 0x16a2064c3cb0191 0x4962d780030126) (w 0x1772099c28f0f15 0xa2209bc28d0516 0x26418f413b86d6 0x1c541e580268133)) (q (w 0xcc04386a90aea 0x12141bd84ba804f 0x536265867c810f 0x22a0c5c33b0e71) (w 0xb24130871d09fa 0x100a0ccc43d058e 0x1dd208fc11f050a 0x4c20cdc3ed0766)))) (q (q (q (w 0x13243a2413186b6 0x9841f7839a8377 0x15424a41cb8aca 0x124202ac47309d2) (w 0x76e196838904de 0x3aa0f8c1dd09c5 0x101431342138056 0x4e1608012843f)) (q (w 0x9761b4837104cd 0xfa13bc3a30625 0x50420f403f8126 0x506101842b0866) (w 0x262101c5d7014d 0x76c38e409986d6 0x11cc01082858312 0x37c31081348513))) (q (q (w 0x37e0f2812b0812 0x12141bb809b0479 0x4ae0d686408137 0x125c1d782730a55) (w 0x1c416f8729070e 0xcac0cf8651086e 0xebc295413582ca 0x17cc31d82e50032)) (q (w 0x644094821a833f 0x17e2094c1650b9e 0x4ba06fc0df0efa 0x1242bf412f867e) (w 0x5a60b4876e8093 0x82a10dc2810805 0x42c2415982b2 0x4ba140c5830417))))) (q (q (q (q (w 0x42d4412f8622 0x4440bf428d8b5e 0xfba088c1b50eea 0x9be13782ad0a86) (w 0x99a147c32d0ef1 0x6cc14b42ab85b2 0xab61a387aa8367 0xb1e00187350b19)) (q (w 0x1302164c1b10aa5 0x11c12b42d983b2 0x1392023c25507be 0x3140348089002a) (w 0x644354817902f6 0x1a034c1650c46 0x5940c7818d0046 0x226168829e800f))) (q (q (w 0xc60148031008d 0x11e2cd80030b39 0x1c320b9c1730555 0x7640f8417b858a) (w 0x2ae05581b883b3 0x15fa0e8c1d10afd 0xeac07941c5838a 0x3ce16281e10922)) (q (w 0x3cc21c80c90321 0xb1c0138715002e 0x9e195803302f6 0xe22064c2cb0dcd) (w 0x15fa079c13706ba 0x4e425c40818102 0xe040b14139882e 0x6460d8865082c7)))) (q (q (q (w 0x187a0b8c1710afd 0x7863ae81ed07a2 0x15fa066c0cd0afd 0x35c2bf4185830a) (w 0x60e0c1857e81af 0x15fa0c3c1870afd 0x1f42bf41818302 0x1de03b857e80fb)) (q (w 0x15fa03dc07b0afd 0x11a42bf41ed88c6 0xa7e233857e83e3 0x15fa0cac1950afd) (w 0x5bc2bf40d181a2 0x6fe0df857e82df 0x15fa069c0d30afd 0x5d40cb40d981b2))) (q (q (w 0x74e0e9857e832f 0x15fa0e7c1cf0afd 0x1ac2bf41c18382 0xaae357857e80d7) (w 0x15fa16ec7030afd 0x56c2bf42e3860e 0x20e041857e82b7 0x15fa026c04d0afd)) (q (w 0x15c42bf42f58a9e 0x36e06d857e860f 0x112189c7a90afd 0x742bf404582ea) (w 0x5d613b857e803b 0x3213bc5230afd 0x25208cc2d30232 0x71c0bf40958746)))))) (q (q (q (q (q (w 0x6fc0c3417f80e2 0xdb433841bf82de 0x6ae0d581b2838f 0x6ce167830d0949) (w 0xc2a18bc6cf0149 0x2f43a5430b8582 0x18ec16b819e863f 0xb941398198833f)) (q (w 0x1bfc05542d785c2 0x16c2055c1df03fa 0xefa170c1b1069e 0x27c12c432381a6) (w 0x186c0ec83c284b3 0x1c8a193c071000e 0xcac0c881b103f6 0x2fe05f831283f7))) (q (q (w 0x99a170c2e10b39 0x198c189c0370dd2 0x42c22b82d1001a 0x88423282e7044e) (w 0x34158819c8217 0xbb20cec2d304ce 0xcec189819d014a 0x296110810b069a)) (q (w 0xcec052803b04b1 0x62a052c2210216 0x42e13382d10102 0x13a419087690e71) (w 0x163436c818b8186 0x163c1f483f30232 0xbd43cd879f012e 0x294123822108ca)))) (q (q (q (w 0xfa40c580d28233 0xbbc03681108317 0x1dec399833b051e 0x99c0b385850b16) (w 0xc34232818b0776 0x88415882b9054a 0x34c06180a50232 0xcec31f826682cf)) (q (w 0x163c15882b904ce 0x65c085416782ce 0x1ce2085c4b903de 0x13a42c7418b8102) (w 0x62e0c58321044f 0x11cc088816501bd 0x89c196858b0b1e 0x1e0419d873900da))) (q (q (w 0xc5407f810b0316 0xfa42138423084a 0x15c1df845304ce 0xac415c81670392) (w 0x29408c8221049a 0x163404985848217 0x42e052830d0216 0x161a088c2d104cd)) (q (w 0xae415881110216 0x161a085c0a50622 0x136a08cc0a50622 0xefa043c0870842) (w 0x37a06cc3f701b2 0x11cc0b280210f02 0x37e2748325065a 0x59e052830d0b09))))) (q (q (q (q (w 0x3d4006823f04a5 0x82405486d9012e 0x1dd406f81a70b16 0x57c02481e70176) (w 0x88427483210b02 0x1b8c1fb83e90216 0xfcc2c6811902ce 0x16c40ae82e08093)) (q (w 0x25c049858c812f 0xb2c3be8284812f 0x10fc2c2858b06b6 0x5e404b84730042) (w 0x5942f9806d0e72 0x42c052830d0646 0xe7422b879f0232 0xefc06184650776))) (q (q (w 0x1a52024c2210092 0xa4c0694097889a 0xe0c04b40a58186 0x1ec414840df882a) (w 0x99a06fc0df0442 0x5b41df80df010e 0x1ec41488453089a 0x1b5c2c040878442)) (q (w 0x5e40d3858d014a 0x21c06981650186 0x1242c781670126 0x37e168819c810f) (w 0x132c39c833b0635 0x17cc2c0806d02be 0x34c06f858d014a 0x198c03f80c30b1e)))) (q (q (q (w 0x59c049808700ae 0xefa024c4650092 0x1b3418340578d72 0x21e103814080ff) (w 0x522052c4c90da5 0xdbc0a140df8356 0xbf40fe40f5899e 0x188c01185ce8217)) (q (w 0x59439483268047 0x61a08cc1b10322 0x4e40ea41418c6e 0x50e15c83f90c02) (w 0x3d20a4c40d0461 0x1b40c340f58692 0x17141ac802680db 0x9e09082c70e92))) (q (q (w 0x594002806302ed 0x5762368162800b 0x4560f281150c45 0x4dc20383610531) (w 0xf14024804a82c7 0x5de1b6827482cf 0x43e0f28021021d 0x6020bcc09f04a1)) (q (w 0x3cc0cc418b838a 0x5ee0bd812081e7 0x13c0ad8043060d 0x53414e82668087) (w 0x12e4242865f04fe 0x132c207846b03de 0x12e4143827e809f 0x11fc2368628829b)))))))) (q (q (q (q (q (q (q (w 0x158414a80a682b7 0x28a0c8c4390c86 0x28e2e78023002a 0xc72059c0b30b0d) (w 0x69c036419988fe 0x1b6195872305ca 0x9da059c0b30af1 0x89412c419d83e2)) (q (w 0x72620481e88357 0x58a076c0ed0241 0x34c1e04163845a 0x4b40c841d5853e) (w 0x1e440c7819302d6 0x4b623981df0ac2 0xc0a0b5c1f1030d 0x11f20c7c309048a))) (q (q (w 0x2040c541918656 0x24c2c1418b832a 0x90436741938b1a 0x1aec19d809a83cb) (w 0xf7a04dc1b303ca 0x3fa0f4c23f01d2 0x5c2f9415782ae 0x1e1c13540198032)) (q (w 0x175c25885d30bba 0xada103c473073e 0x9f409c422188da 0xfe40cc849b0382) (w 0x44a09cc1ed08fe 0xb5417c802907ee 0x2411e826706ee 0x7a2004c4230016)))) (q (q (q (w 0x33407f400b881e 0xa6072802b020a 0x1832015c0e70139 0x18b400f409d87ee) (w 0x99a00fc40f0542 0xdb405284bb090a 0xa407b40a588da 0x39609d811a8053)) (q (w 0x294075820501ed 0xbe40ac811d0012 0x1c1432d801306da 0xb040af8431082e) (w 0x9ec07283988013 0x296124859a8027 0x3960fa832b0231 0x1932075c13904cd))) (q (q (w 0x114c0ae82910842 0xe040ea832301b2 0x634137831881b3 0x7740ff81470246) (w 0xe3c14581cb052e 0x19cc1c582b30402 0x85406c41138656 0x14602882668233)) (q (w 0x8240aa814b060d 0x7bc0ca80bb038a 0x15cc0a182668237 0x11b423f84c3034a) (w 0x594394819e823b 0x39408e858c8247 0x3962c3858105e6 0xe6208ec2c10279))))) (q (q (q (q (w 0xdb416084c9017a 0x160c0728139861e 0x4ee2b6814881cb 0x14a209ec0330b09) (w 0x5ec0c885c304e6 0x50e09082c501da 0x4842c6825f0b59 0x16120a4c1a70362)) (q (w 0xf940a4817f0286 0x7d40fd85b88287 0x161c0a181250b7a 0x39410580e5027a) (w 0x55a072c5830b02 0x23c0c7413d819a 0x5c40ea80db001a 0x1632047c45908b6))) (q (q (w 0x4641c9414383a2 0xe2c1c7828b06ca 0xcac01984a70566 0xb0c01e80428233) (w 0x464021c0b10166 0x14bc09d41198b12 0xe7c33b81f9052e 0xe3c100828b0b16)) (q (w 0xcac33980330716 0x50c08c8043094e 0x1b208cc0e50b0e 0xa7c06c808f042a) (w 0x1602036c46d01a6 0x23e01985850232 0xef410a84590281 0xfa406cc29f077e)))) (q (q (q (w 0x99c20a862c8233 0x1b3418f829b060e 0x23c26482c106ea 0xe04036408f81ca) (w 0x163404785870096 0x1b609c80e503a2 0x15e31e821500ad 0xb7409cc3e50b59)) (q (w 0x44a001c003024a 0x10e1d285870086 0x5ec1638017004d 0x4e42d7401781da) (w 0x16340218039002e 0x1b404780e50006 0x167400b859e8007 0xe03680e50006))) (q (q (w 0x2740b6825d00fd 0x16b416084c901a6 0xc000828d07ca 0x160c072808f00da) (w 0x9e0d381188007 0x4d201cc2210005 0x161409085870e76 0xe6001815f0072)) (q (w 0xe41058009038d 0x46c2c180030996 0x130c0ad40038006 0x170404286928013) (w 0x37425380090c96 0x26001840f0df6 0xe60d881350b0d 0xaea004c5810012)))))) (q (q (q (q (q (w 0x18643af8053046e 0x103c235858d0986 0x7da01cc0390006 0x14cc2af83e7042e) (w 0xb7c09187ad04e2 0x1694162832b0e56 0x167c05280470b3a 0xc1e280090072)) (q (w 0xa004c0030022 0x32004c009009e 0x25a008c0370076 0x3741c086930c92) (w 0x3f201cc6fb0d06 0xe2021c14f01ce 0x3201cc003081e 0xac20d810502e6))) (q (q (w 0x34c14f8233012a 0x2c23583a302ea 0x2400b85848057 0x3aa00bc5870072) (w 0x28201cc4c905f6 0x132402d814d0162 0x19ac08f81a30342 0x7c21485cd0436)) (q (w 0x99c15e827f0c5a 0x5dc01c802b04c6 0x11ac20781070992 0xe00b80090006) (w 0xc0ca81170415 0x13ca001c009002e 0x5403a80a303b2 0xc2c14005800a)))) (q (q (q (w 0x137c09585188007 0x180c353400984f2 0xc340f2809b047a 0x11b418682ff0366) (w 0xb2200ac003059e 0x162c08293000a 0x92a00ac3810029 0x93c018827d062e)) (q (w 0xc3411d830504aa 0xc541334017843a 0xafc028805c803f 0xad4133402b8172) (w 0xae0b082bf0056 0x13e4172801909b9 0x594011808b000e 0x660eb800784f2))) (q (q (w 0x29a011c0b90055 0x18142c1402b824e 0x2ec0f5820e8063 0xe60af81cd021a) (w 0x13e0d681b50a31 0x88c132823502f1 0x99a01dc1e50076 0x1bac00640518132)) (q (w 0x3dc10980fe80a7 0x17622182f080b7 0x135416083110025 0x1b602485888027) (w 0xb6127802d0485 0x8a020c1b70081 0xd5c151403d807a 0x99a03ac25b0bf2))))) (q (q (q (q (w 0xc3401d806500a6 0x99a01dc5730dca 0x19b41bf8379002e 0x19600185aa802f) (w 0x14203fc32d0451 0x4bc157805d0222 0x14605e83430622 0xb601683690599)) (q (w 0x1240dd82630471 0xc0400d808c80bb 0x1bf408e83370d4e 0xc3c1b786ed017a) (w 0x19c06a401b8582 0xe7c2a982e9087e 0x12400b858b0096 0x59409a858300da))) (q (q (w 0x161c00a858f08e6 0xac400f40678036 0xfac21682070572 0x8c4248840507d2) (w 0xa5c3be852f00fe 0x12c0e4839f009e 0x163c23980170b16 0x6b40da8585002a)) (q (w 0x1b40d8858102be 0x80a00bc5870092 0x177402f80b5054e 0x14741ab838b0712) (w 0x99a00fc4e30a0a 0x70c05b802f015a 0x38401283d8805f 0x164017858b0252)))) (q (q (q (w 0x10ec05a8353095a 0x18d415981db0b12 0x24400f82690b8e 0x4040eb85050a02) (w 0x454003800909c6 0x2ec091807100de 0x6d400a858f08e6 0x160c0d88581035a)) (q (w 0x19c00b848b0062 0x262c2801b0b0e 0x30200bc0f50b19 0x163c2b9803d0166) (w 0x2400b858d002a 0xfec043401b8b0a 0x99c107822b03ce 0x7342b980bb02a2))) (q (q (w 0x57c2c280150e82 0x163400d858109a2 0x51c03a401b8012 0x77c00381ff0652) (w 0x6bc0d480b30aee 0xf42bc85830036 0xec00a858f0ae6 0x2400b85870b1a)) (q (w 0xc8400c40078b0a 0x134405d8039041e 0x69c003858102be 0x163401d85830036) (w 0x1492003c5850012 0xc44008870f0cc2 0x4e3d180128013 0xa04004807900a1))))))) (q (q (q (q (q (q (w 0x262c3800705e6 0xc840d380bb0151 0x1dec006858301aa 0x4cc09b800f0c8e) (w 0x43c2c080a709ca 0x31c01080cb02fa 0x10140f481650dc6 0xd6c09887330966)) (q (w 0x16341e284730012 0x12004c007008a 0x160b28581018a 0x1a7433584850635) (w 0x14265815f03de 0x163c00182db00da 0xf14022858d0012 0x6c406a4005800e))) (q (q (w 0x59417480130b02 0x40c9847302d2 0xa040b3806d073e 0xb2004c2f30b0e) (w 0x242c7805d04c6 0xb0418880930092 0x1c17985870502 0x2ba004c0050b16)) (q (w 0x3e0908033058a 0x58c1cf80c90511 0x160c0c9806d08e6 0x142c5835b001e) (w 0x3ea004c0070012 0x30c03080dd0022 0x6c414980d500d2 0x64c0368581032e)))) (q (q (q (w 0x59c003822f05b6 0x162c004858f0006 0x57c0204005800a 0x163c0018049000a) (w 0x54c19e40058012 0x1dca003c45705ee 0x1b8c2c0400983c2 0x4e00280be801f)) (q (w 0x5e0b8807b0309 0x5a00cc0050315 0x14c1204017800a 0x14167819d00d6) (w 0xa7c38980d88037 0x9b422981d3000a 0x13a200fc00507e6 0x16340188057004e))) (q (q (w 0x160c001858f003e 0x7e00280d30092 0x135c195821f0bcd 0xbaa010c3850b1a) (w 0x36c00685eb0dd6 0x96002829f0cc6 0x35a013c0490b05 0x140c1402d800a)) (q (w 0xe60028186805f 0x20201dc0050301 0x140b84041800a 0x13e0028072808b) (w 0xa7a029c00503e1 0x140b74057800a 0x17600281d280b3 0x73a02fc0050419))))) (q (q (q (q (w 0x140354061800a 0x1a600281b880cf 0xaaa035c0050389 0x14171406d800a) (w 0x1c6002808280df 0x72026c0050099 0x1402a401d800a 0x1ce002807680ab)) (q (w 0x6fa03ac00500f9 0x140694077800a 0x1ee002819480f3 0x33203ec00501a1) (w 0x1408d4081800a 0x216002813c8107 0x5aa014c0050051 0xdc12b4005800a))) (q (q (w 0x1d40268073047a 0x1164022802480e7 0xcdc0d54025861e 0x1bb408e8011001a) (w 0x69c0fe80b100ce 0xc3c03980250072 0x161c02b80790582 0xc2c781df003e)) (q (w 0x4fc32c40258092 0x13540af80f700b6 0xf14012858100be 0x82c00f858700f2) (w 0x96013801f0b0e 0x161200fc01f0b0d 0x9c2c58001006a 0x4a00fc01f004a)))) (q (q (q (w 0x164082401380f6 0x9e001858e804b 0x160c037830d0035 0x1a14015401b8b0a) (w 0x13a015c4730bce 0x4b427b821900c6 0x3cc2eb826105be 0x179c2e3868505ae)) (q (w 0x11cc3a684910ce6 0x15bc16d858d0062 0xd600f858903be 0xe9c33c821707e1) (w 0x1bec07c858b0186 0xa0c34280dd080a 0x1884034847b0e86 0x7fc0fe810b028a))) (q (q (w 0x15bc008803d0166 0x7c2c4806703be 0x6c01a848b0ae6 0xb0c05981fe806b) (w 0x11cc3a686730056 0x129c2c680310042 0x8440be402185b6 0x188408480690156)) (q (w 0x8c05981ff03fa 0x4402e8573000e 0x8ec23781df00ce 0x12c1f280210916) (w 0x6c01a81df0b12 0x16142c08587003e 0x2ec0f38208800f 0x4140a5801b80d6)))))) (q (q (q (q (w 0x1ac040802f00b2 0x14c03d80410032 0x8603d86128033 0x20401680290019) (w 0x1ec033801b0206 0x82003c00702be 0x1612010c03701d2 0x1b8c2c64007800e)) (q (w 0x8e00f85a1007e 0xbcc02381df0011 0x1634049800706b6 0xa3c02a4009800e) (w 0x17740e481e30336 0x1c1ad81bd0312 0x1b8c00f839f078a 0x2600380230012))) (q (q (w 0xbcc02380cf0b51 0x16340048093000e 0x1b2004c0070242 0x8e0218085004a) (w 0x26003800f0011 0x20401d400f8032 0x1ec035804d0036 0xcc025815f0042)) (q (w 0x1c007801f0b06 0xab2003c5870012 0x1bf408e86ab046a 0x7c160830f017a) (w 0x3e00f85888013 0x161200cc04100a1 0x1a00dc0070616 0x862c2858d01ea)))) (q (q (q (w 0x1c2f783530011 0x2600d80210b0a 0x242c08013000d 0x400c85828013) (w 0x163a000c009000e 0x1e0008585002a 0x4013858d0126 0x4e000858e8013)) (q (w 0xc9403f80df0bf1 0xe2c1008784802b 0x19dc33d82a9002a 0x2cc1f2839f05b2) (w 0xe14071803d0af2 0x15642c740158026 0xd0c097808904ce 0x2400a85870622))) (q (q (w 0xcc032804100a6 0x4003800f07ca 0x7cc12080708003 0x18400240098e36) (w 0xb4c00480ef01ce 0x160058041008a 0x742e6811f0d6d 0x1f4111809f00ee)) (q (w 0x2c0028011001a 0x38c00f804100a6 0x42c580030126 0x6000858a800b) (w 0xb4c00b80f10011 0x14c011800b0022 0x1c00280030002 0x4c04185810026)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2716612 : (runProg 5 (evenMask 217) (s2716612,get4 s2716612 0) p2716612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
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
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716612 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2799,(R u1 Z3 1)⟩,⟨(R u78 Z504 78),(R u101 Z1939 101),(R u121 Z3137 121),(R u78 Z504 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2218,Z3446,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1335,(R u79 Z2427 79),(R (R Z3925 u12 12) u76 76),Z1335⟩⟩,⟨⟨(R u1 Z92 1),(R u100 Z1752 100),(R u120 Z2887 120),(R u1 Z92 1)⟩,⟨(R u78 Z721 78),(R u101 Z1997 101),Z3208,(R u78 Z721 78)⟩,⟨Z1129,Z2329,Z3598,Z1129⟩,⟨(R u85 Z1475 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4071,(R u85 Z1475 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1808,(R u121 Z2930 121),(R u78 Z284 78)⟩,⟨(R u78 Z819 78),(R u120 (R u100 Z2054 100) 120),Z3263,(R u78 Z819 78)⟩,⟨(R u85 Z1170 85),Z2367,Z3690,(R u85 Z1170 85)⟩,⟨Z1533,(R Z2591 u116 116),Z4167,Z1533⟩⟩,⟨⟨Z406,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2978 121),Z406⟩,⟨(R u27 Z956 27),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3322,(R u27 Z956 27)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2399,Z3810,(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1562,(R Z2644 u116 116),Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1653,Z2824,(R u65 Z19 65)⟩,⟨(R u27 Z532 27),(R u37 Z1959 37),(R u121 Z3150 121),(R u27 Z532 27)⟩,⟨(R u21 Z1078 21),Z2222,Z3475,(R u21 Z1078 21)⟩,⟨Z1340,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3932 u12 12) u76 76),Z1340⟩⟩,⟨⟨(R u65 Z116 65),(R Z1763 u97 97),(R u120 (R Z2906 u116 116) 120),(R u65 Z116 65)⟩,⟨(R u79 Z772 79),Z2026,Z3225,(R u79 Z772 79)⟩,⟨(R u21 Z1140 21),Z2340,Z3635,(R u21 Z1140 21)⟩,⟨Z1501,Z2551,Z4117,Z1501⟩⟩,⟨⟨(R Z296 u69 69),(R u100 Z1851 100),(R u121 Z2934 121),(R Z296 u69 69)⟩,⟨(R (R Z904 u17 17) u20 20),(R u57 Z2074 57),(R u120 Z3298 120),(R (R Z904 u17 17) u20 20)⟩,⟨Z1196,(R u78 Z2371 78),Z3746,Z1196⟩,⟨(R u78 Z1540 78),Z2600,(R u78 Z1540 78),(R u78 Z1540 78)⟩⟩,⟨⟨(R Z429 u137 137),Z1905,(R u121 Z2982 121),(R Z429 u137 137)⟩,⟨(R u84 Z972 84),Z2165,Z3328,(R u84 Z972 84)⟩,⟨(R u57 Z1245 57),Z2411,Z3823,(R u57 Z1245 57)⟩,⟨Z1583,Z2753,Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1657,(R u120 Z2838 120),(R u1 Z37 1)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1970 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1083 21),(R u100 Z2260 100),Z3501,(R u21 Z1083 21)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2482,Z4041,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1787 u33 33) u36 36),(R u120 (R Z2910 u116 116) 120),(R u65 Z128 65)⟩,⟨Z777,(R u120 (R u100 Z2043 100) 120),(R (R (R Z3233 u59 59) u64 64) u191 191),Z777⟩,⟨(R u21 Z1144 21),(R Z2353 u14 14),Z3649,(R u21 Z1144 21)⟩,⟨Z1513,(R (R Z2562 u58 58) u178 178),Z4131,Z1513⟩⟩,⟨⟨(R u79 Z335 79),(R u100 Z1866 100),(R u121 Z2938 121),(R u79 Z335 79)⟩,⟨(R u84 Z923 84),(R u121 Z2096 121),(R u120 Z3305 120),(R u84 Z923 84)⟩,⟨(R u120 Z1217 120),(R u78 Z2375 78),Z3755,(R u120 Z1217 120)⟩,⟨Z1544,Z2613,Z1544,Z1544⟩⟩,⟨⟨Z479,(R u37 Z1910 37),Z3105,Z479⟩,⟨(R u84 Z1018 84),Z2169,Z3385,(R u84 Z1018 84)⟩,⟨(R u121 Z1271 121),Z2416,Z3866,(R u121 Z1271 121)⟩,⟨(R u79 Z1595 79),(R (R Z2777 u53 53) u56 56),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1732,(R u120 Z2842 120),(R u1 Z45 1)⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1983 u167 167),Z3204,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1106 85),(R u37 Z2284 37),Z3521,(R u85 Z1106 85)⟩,⟨(R u21 Z1449 21),Z2486,Z4049,(R u21 Z1449 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u100 Z1798 100),(R u57 Z2925 57),(R u100 Z180 100)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u120 (R u100 Z2049 100) 120),Z3259,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1157 85),Z2361,Z3665,(R u85 Z1157 85)⟩,⟨(R Z1525 u14 14),(R (R Z2567 u58 58) u178 178),Z4141,(R Z1525 u14 14)⟩⟩,⟨⟨Z353,(R (R u100 Z1870 100) u116 116),(R u121 Z2943 121),Z353⟩,⟨Z927,(R u121 Z2109 121),Z3317,Z927⟩,⟨(R u120 Z1223 120),Z2387,Z3773,(R u120 Z1223 120)⟩,⟨(R u27 Z1554 27),(R (R Z2620 u59 59) u179 179),(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨(R u78 Z492 78),(R u37 Z1914 37),(R u57 Z3117 57),(R u78 Z492 78)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3424,(R (R u84 Z1038 84) u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2421 79),(R (R Z3895 u12 12) u76 76),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1609,(R u120 Z2793 120),Z1609,Z1609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1637,(R Z2804 u117 117),(R u1 Z5 1)⟩,⟨Z505,(R u101 Z1940 101),(R u121 Z3138 121),Z505⟩,⟨(R u85 Z1062 85),Z2219,Z3449,(R u85 Z1062 85)⟩,⟨Z1337,(R u79 Z2428 79),(R (R Z3929 u12 12) u76 76),Z1337⟩⟩,⟨⟨(R u1 Z102 1),(R u100 Z1753 100),(R u120 Z2888 120),(R u1 Z102 1)⟩,⟨(R u78 Z722 78),(R u101 Z1998 101),Z3209,(R u78 Z722 78)⟩,⟨(R u21 Z1130 21),Z2330,Z3602,(R u21 Z1130 21)⟩,⟨(R u85 Z1487 85),(R u121 Z2516 121),Z4072,(R u85 Z1487 85)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1817 u97 97),(R u121 Z2931 121),(R u78 Z287 78)⟩,⟨Z883,(R u120 (R u100 Z2056 100) 120),(R u120 Z3292 120),Z883⟩,⟨(R u85 Z1171 85),(R u78 Z2368 78),Z3694,(R u85 Z1171 85)⟩,⟨(R u78 Z1536 78),(R Z2593 u116 116),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1889 101),(R u121 Z2979 121),(R u1 Z408 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323,(R (R Z959 u17 17) u20 20)⟩,⟨Z1235,(R Z2406 u15 15),Z3816,Z1235⟩,⟨(R u27 Z1566 27),(R Z2645 u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1654,(R (R Z2829 u53 53) u56 56),(R u65 Z25 65)⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 Z1960 37),Z3158,(R (R Z534 u12 12) u15 15)⟩,⟨(R u21 Z1080 21),Z2250,Z3488,(R u21 Z1080 21)⟩,⟨(R u27 Z1355 27),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3933 u12 12) u76 76),(R u27 Z1355 27)⟩⟩,⟨⟨(R u65 Z117 65),Z1765,(R u120 (R Z2907 u116 116) 120),(R u65 Z117 65)⟩,⟨(R u79 Z773 79),(R (R Z2032 u36 36) u56 56),Z3227,(R u79 Z773 79)⟩,⟨(R u21 Z1141 21),Z2341,Z3639,(R u21 Z1141 21)⟩,⟨Z1504,Z2553,Z4123,Z1504⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u100 Z1857 100),(R u121 Z2935 121),(R (R Z326 u5 5) u15 15)⟩,⟨(R (R Z906 u17 17) u20 20),(R u57 Z2076 57),(R u120 Z3299 120),(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1213 84),Z2372,Z3749,(R u84 Z1213 84)⟩,⟨Z1541,Z2604,Z1541,Z1541⟩⟩,⟨⟨Z455,(R u37 Z1906 37),(R u121 Z3036 121),Z455⟩,⟨(R (R Z988 u81 81) u91 91),Z2166,Z3351,(R (R Z988 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u79 Z2412 79),Z3824,(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u79 Z1587 79),Z2770,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1658,(R u120 Z2839 120),(R u1 Z40 1)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1971 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1084 21),(R (R Z2272 u76 76) u124 124),Z3505,(R u21 Z1084 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2483,Z4042,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z139,(R (R Z1788 u33 33) u36 36),(R u120 (R Z2911 u116 116) 120),Z139⟩,⟨Z797,(R u120 Z2045 120),(R (R (R Z3234 u59 59) u64 64) u191 191),Z797⟩,⟨(R u21 Z1145 21),Z2356,Z3651,(R u21 Z1145 21)⟩,⟨Z1515,(R (R Z2563 u58 58) u178 178),Z4133,Z1515⟩⟩,⟨⟨(R u79 Z343 79),(R (R u100 Z1867 100) u116 116),(R u121 Z2939 121),(R u79 Z343 79)⟩,⟨(R u84 Z924 84),(R u121 Z2100 121),Z3306,(R u84 Z924 84)⟩,⟨(R u120 Z1218 120),Z2382,Z3756,(R u120 Z1218 120)⟩,⟨(R u78 Z1545 78),(R (R Z2615 u59 59) u179 179),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R u37 Z1911 37),(R u57 Z3106 57),(R (R Z480 u12 12) u14 14)⟩,⟨(R u84 Z1020 84),Z2170,Z3412,(R u84 Z1020 84)⟩,⟨(R u121 Z1280 121),(R u79 Z2417 79),Z3868,(R u121 Z1280 121)⟩,⟨(R u79 Z1599 79),(R u120 Z2790 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1735 u33 33) u36 36),Z2849,(R u65 Z65 65)⟩,⟨(R u78 Z651 78),(R u101 Z1985 101),Z3205,(R u78 Z651 78)⟩,⟨(R u85 Z1107 85),(R u37 Z2290 37),Z3522,(R u85 Z1107 85)⟩,⟨(R u21 Z1452 21),Z2487,Z4068,(R u21 Z1452 21)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u100 Z1799 100),(R u57 Z2926 57),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z2050 100),Z3260,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1159 85),(R u78 Z2362 78),Z3666,(R u85 Z1159 85)⟩,⟨(R u78 Z1529 78),(R Z2588 u116 116),Z4147,(R u78 Z1529 78)⟩⟩,⟨⟨(R Z376 u136 136),(R u37 Z1873 37),(R u121 Z2944 121),(R Z376 u136 136)⟩,⟨Z929,Z2117,Z3318,Z929⟩,⟨(R u120 Z1224 120),Z2388,Z3774,(R u120 Z1224 120)⟩,⟨Z1557,(R Z2641 u116 116),Z1557,Z1557⟩⟩,⟨⟨Z495,(R u101 Z1932 101),(R u57 Z3118 57),Z495⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3427,(R (R u84 Z1039 84) u116 116)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2424 79),Z3910,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2794 120),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1638,Z2806,(R u1 Z9 1)⟩,⟨Z512,(R u101 Z1941 101),(R u121 Z3143 121),Z512⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2220,Z3469,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1338,Z2435,(R (R Z3930 u12 12) u76 76),Z1338⟩⟩,⟨⟨(R u1 Z103 1),(R u100 Z1754 100),(R u120 Z2899 120),(R u1 Z103 1)⟩,⟨(R u78 Z723 78),Z2011,Z3210,(R u78 Z723 78)⟩,⟨(R u21 Z1131 21),Z2332,Z3613,(R u21 Z1131 21)⟩,⟨Z1496,Z2541,Z4077,Z1496⟩⟩,⟨⟨(R u78 Z288 78),(R u100 Z1846 100),(R u121 Z2932 121),(R u78 Z288 78)⟩,⟨Z901,(R u57 Z2067 57),Z3293,Z901⟩,⟨Z1182,Z2369,Z3742,Z1182⟩,⟨(R u78 Z1538 78),Z2594,(R u78 Z1538 78),(R u78 Z1538 78)⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1895 101),(R u121 Z2980 121),(R u1 Z414 1)⟩,⟨(R u84 Z968 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3325,(R u84 Z968 84)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2408 u15 15),Z3817,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u27 Z1571 27),(R u60 Z2649 60),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1655,(R (R Z2830 u53 53) u56 56),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z551 79),(R u37 Z1961 37),Z3168,(R u79 Z551 79)⟩,⟨(R u21 Z1081 21),(R u100 Z2251 100),Z3496,(R u21 Z1081 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3938 u12 12) u76 76),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z118 65),Z1782,(R u120 (R Z2908 u116 116) 120),(R u65 Z118 65)⟩,⟨(R u79 Z774 79),(R (R Z2034 u36 36) u56 56),Z3231,(R u79 Z774 79)⟩,⟨(R u21 Z1142 21),Z2343,Z3641,(R u21 Z1142 21)⟩,⟨Z1507,Z2557,Z4125,Z1507⟩⟩,⟨⟨(R u79 Z331 79),(R u100 Z1862 100),(R u121 Z2936 121),(R u79 Z331 79)⟩,⟨(R u84 Z920 84),(R u57 Z2080 57),Z3300,(R u84 Z920 84)⟩,⟨(R u84 Z1214 84),(R u78 Z2373 78),Z3752,(R u84 Z1214 84)⟩,⟨(R u78 Z1542 78),Z2606,(R u78 Z1542 78),(R u78 Z1542 78)⟩⟩,⟨⟨Z459,(R u37 Z1907 37),(R u121 Z3037 121),Z459⟩,⟨(R u84 Z1016 84),Z2167,Z3353,(R u84 Z1016 84)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2414,Z3825,(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1588,Z2771,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1712,(R u120 Z2840 120),(R u1 Z43 1)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1972 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1085 21),Z2276,Z3517,(R u21 Z1085 21)⟩,⟨(R u84 Z1431 84),Z2484,Z4043,(R u84 Z1431 84)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R u100 Z1796 100),(R u57 Z2923 57),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u120 Z2047 120),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z798 u12 12) u14 14) u15 15)⟩,⟨(R Z1154 u151 151),Z2358,Z3661,(R Z1154 u151 151)⟩,⟨Z1518,(R (R Z2565 u58 58) u178 178),Z4134,Z1518⟩⟩,⟨⟨(R u79 Z344 79),(R (R u100 Z1868 100) u116 116),(R u121 Z2940 121),(R u79 Z344 79)⟩,⟨(R u84 Z925 84),(R u121 Z2102 121),(R u120 Z3310 120),(R u84 Z925 84)⟩,⟨(R u84 Z1219 84),Z2383,Z3757,(R u84 Z1219 84)⟩,⟨(R u78 Z1546 78),(R (R Z2616 u59 59) u179 179),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R u37 Z1912 37),(R u57 Z3111 57),(R (R Z481 u12 12) u14 14)⟩,⟨(R u84 Z1029 84),Z2188,Z3415,(R u84 Z1029 84)⟩,⟨Z1288,(R u79 Z2418 79),Z3871,Z1288⟩,⟨(R Z1601 u91 91),(R u120 Z2791 120),(R Z1601 u91 91),(R Z1601 u91 91)⟩⟩⟩,⟨⟨⟨Z87,(R u100 Z1749 100),Z2850,Z87⟩,⟨(R u78 Z718 78),(R u101 Z1986 101),Z3206,(R u78 Z718 78)⟩,⟨(R u85 Z1109 85),(R Z2299 u173 173),Z3524,(R u85 Z1109 85)⟩,⟨(R u21 Z1456 21),Z2488,Z4069,(R u21 Z1456 21)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u100 Z1800 100),(R u57 Z2928 57),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u120 Z2051 120),Z3261,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1167 85),(R u78 Z2365 78),Z3668,(R u85 Z1167 85)⟩,⟨Z1530,(R Z2589 u116 116),Z4152,Z1530⟩⟩,⟨⟨Z404,(R u37 Z1875 37),(R u121 Z2945 121),Z404⟩,⟨Z936,Z2135,Z3319,Z936⟩,⟨(R u84 Z1225 84),Z2390,Z3794,(R u84 Z1225 84)⟩,⟨(R u27 Z1558 27),(R Z2642 u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩,⟨⟨(R u78 Z502 78),(R u101 Z1933 101),(R Z3129 u53 53),(R u78 Z502 78)⟩,⟨(R (R u84 Z1040 84) u116 116),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3430,(R (R u84 Z1040 84) u116 116)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2425,Z3911,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2795 120),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1639,Z2823,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u27 Z528 27),Z1958,(R u121 Z3144 121),(R u27 Z528 27)⟩,⟨(R u21 Z1077 21),Z2221,Z3471,(R u21 Z1077 21)⟩,⟨Z1339,Z2444,(R (R Z3931 u12 12) u76 76),Z1339⟩⟩,⟨⟨(R u1 Z104 1),Z1758,(R u120 Z2901 120),(R u1 Z104 1)⟩,⟨(R u79 Z754 79),Z2020,Z3211,(R u79 Z754 79)⟩,⟨(R u21 Z1133 21),Z2335,Z3632,(R u21 Z1133 21)⟩,⟨Z1500,Z2547,Z4116,Z1500⟩⟩,⟨⟨(R u78 Z290 78),(R u100 Z1849 100),(R u121 Z2933 121),(R u78 Z290 78)⟩,⟨Z903,(R u57 Z2070 57),Z3294,Z903⟩,⟨Z1190,(R u78 Z2370 78),Z3745,Z1190⟩,⟨Z1539,Z2595,Z1539,Z1539⟩⟩,⟨⟨(R u1 Z415 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2981 121),(R u1 Z415 1)⟩,⟨(R u84 Z969 84),Z2164,Z3327,(R u84 Z969 84)⟩,⟨(R u57 Z1242 57),Z2409,Z3820,(R u57 Z1242 57)⟩,⟨(R u79 Z1582 79),(R (R (R Z2670 u20 20) u36 36) u56 56),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩⟩,⟨⟨⟨Z35,Z1656,(R u120 Z2837 120),Z35⟩,⟨(R u79 Z556 79),(R u37 Z1969 37),Z3178,(R u79 Z556 79)⟩,⟨(R u21 Z1082 21),(R u100 Z2254 100),Z3500,(R u21 Z1082 21)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3939 u12 12) u76 76),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z126 65),Z1785,(R u120 Z2909 120),(R u65 Z126 65)⟩,⟨(R u79 Z775 79),(R u100 Z2042 100),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z775 79)⟩,⟨(R u21 Z1143 21),Z2346,Z3645,(R u21 Z1143 21)⟩,⟨Z1511,Z2560,Z4126,Z1511⟩⟩,⟨⟨(R u79 Z334 79),(R (R u100 Z1865 100) u116 116),(R u121 Z2937 121),(R u79 Z334 79)⟩,⟨(R u84 Z922 84),(R u121 Z2093 121),(R u120 Z3304 120),(R u84 Z922 84)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u78 Z2374 78),Z3753,(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u78 Z1543 78),Z2610,(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨Z469,(R u37 Z1908 37),(R u121 Z3039 121),Z469⟩,⟨(R u84 Z1017 84),Z2168,Z3380,(R u84 Z1017 84)⟩,⟨(R u121 Z1268 121),(R u79 Z2415 79),Z3854,(R u121 Z1268 121)⟩,⟨(R u79 Z1589 79),(R (R Z2776 u53 53) u56 56),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1729,(R u120 Z2841 120),(R u1 Z44 1)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1974 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),Z3519,(R u85 Z1104 85)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),Z2485,Z4048,(R (R (R Z1443 u76 76) u91 91) u124 124)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u100 Z1797 100),(R u57 Z2924 57),(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u100 Z2048 100),Z3258,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨(R u85 Z1156 85),(R u78 Z2359 78),Z3663,(R u85 Z1156 85)⟩,⟨(R Z1521 u14 14),(R (R Z2566 u58 58) u178 178),Z4140,(R Z1521 u14 14)⟩⟩,⟨⟨(R Z349 u69 69),(R (R u100 Z1869 100) u116 116),(R u121 Z2942 121),(R Z349 u69 69)⟩,⟨Z926,(R u121 Z2106 121),(R Z3313 u124 124),Z926⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2385,Z3767,(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1553,(R (R Z2618 u59 59) u179 179),Z1553,Z1553⟩⟩,⟨⟨(R u78 Z491 78),(R u37 Z1913 37),(R u57 Z3112 57),(R u78 Z491 78)⟩,⟨(R (R u84 Z1037 84) u116 116),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3420,(R (R u84 Z1037 84) u116 116)⟩,⟨Z1305,Z2420,Z3872,Z1305⟩,⟨Z1606,(R u120 Z2792 120),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u100 Z1750 100),(R Z2858 u117 117),(R u1 Z90 1)⟩,⟨(R u78 Z720 78),(R u101 Z1987 101),Z3207,(R u78 Z720 78)⟩,⟨(R u85 Z1112 85),Z2325,Z3525,(R u85 Z1112 85)⟩,⟨(R u21 Z1461 21),(R u57 Z2490 57),Z4070,(R u21 Z1461 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u100 Z1801 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z272 u5 5) u14 14)⟩,⟨(R u79 Z813 79),(R u120 Z2053 120),Z3262,(R u79 Z813 79)⟩,⟨(R u85 Z1168 85),Z2366,Z3670,(R u85 Z1168 85)⟩,⟨(R u78 Z1532 78),(R Z2590 u116 116),Z4153,(R u78 Z1532 78)⟩⟩,⟨⟨Z405,(R u37 Z1879 37),(R u121 Z2977 121),Z405⟩,⟨(R u27 Z954 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321,(R u27 Z954 27)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2394,Z3800,(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u27 Z1560 27),(R Z2643 u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨(R u78 Z503 78),(R u101 Z1934 101),(R u121 Z3132 121),(R u78 Z503 78)⟩,⟨(R (R u84 Z1041 84) u116 116),Z2217,Z3441,(R (R u84 Z1041 84) u116 116)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2426 79),(R (R Z3923 u12 12) u76 76),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z2797,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2716612 ok2716612)
