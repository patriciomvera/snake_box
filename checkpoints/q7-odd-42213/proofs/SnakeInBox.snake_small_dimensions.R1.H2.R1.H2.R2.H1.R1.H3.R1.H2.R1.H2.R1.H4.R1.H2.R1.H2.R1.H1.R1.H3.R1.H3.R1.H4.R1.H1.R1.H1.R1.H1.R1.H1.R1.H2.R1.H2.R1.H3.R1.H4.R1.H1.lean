import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2632530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335368) (lf 57349) (lf 57349)) (lf 1532079) (lf 53331750412361) (lf 62129655382064)) (node (node (lf 92918464454791) (lf 1925315) (lf 92918464454791) (lf 92918464454791)) (lf 11289668610479358230546) (lf 16711885015) (lf 68727664902236)) (node (lf 1252047976952643590) (lf 1548461) (lf 140752589668568) (lf 3326231)) (node (lf 811043) (lf 127007486173319) (lf 1007723) (lf 3293533))) (node (node (node (lf 1409359877) (lf 117659019165736) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 132505178595473) (lf 1007699)) (node (node (lf 96216999387271) (lf 16643981384) (lf 96216999387271) (lf 96216999387271)) (lf 32988905898004) (lf 1126021967331868826) (lf 141304358887647)) (node (lf 13745439023113) (lf 17114325167) (lf 59380406452260) (lf 3227943)) (node (lf 125905424130181) (lf 876635) (lf 110016824868412175078228012) (lf 3309935))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 14698602707) (lf 1126035161941164210)) (node (node (lf 936845489248239752) (lf 131956428636256) (lf 936845489248239752) (lf 936845489248239752)) (lf 16711606425) (lf 12913288357932669026382) (lf 141304358904033)) (node (lf 12550627475) (lf 140750240579760) (lf 60480052543558) (lf 3309875)) (node (lf 127005875314855) (lf 6241755205) (lf 62129856897103) (lf 9664552976))) (node (node (node (lf 13355901063) (lf 1925302) (lf 13355901063) (lf 13355901063)) (lf 11879702673) (lf 51682885648406) (lf 8389615707)) (node (node (lf 29138736029701) (lf 139653412798566) (lf 29138736029701) (lf 29138736029701)) (lf 12685107379) (lf 17114587351) (lf 3195139)) (node (lf 14966546583) (lf 13758931077) (lf 136904835916005) (lf 3227975)) (node (lf 11879653543) (lf 5302181903) (lf 140203773452495) (lf 125354526933016)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436374118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 53331750395977) (lf 132507191877809)) (node (node (lf 756688309946753158) (lf 16644595832) (lf 756688309946753158) (lf 756688309946753158)) (lf 12550856883) (lf 16711950553) (lf 141304224768237)) (node (lf 14429659287) (lf 139100905971885) (lf 1859683) (lf 3178785)) (node (lf 1859747) (lf 44535120453641) (lf 2056427) (lf 3162467))) (node (node (node (lf 2483200005) (lf 11275165736) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 132506252353681) (lf 679987)) (node (node (lf 11745222791) (lf 125358687682646) (lf 11745222791) (lf 11745222791)) (lf 846776247694688404) (lf 1567320846489067610) (lf 9445881521099734106302)) (node (lf 13745371906056) (lf 17114325179) (lf 128108474179749) (lf 3162411)) (node (lf 6641602578041397330052) (lf 1794253) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 2617319431) (lf 131953475846196) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 14161584277) (lf 17114783975)) (node (node (lf 5570207763) (lf 126459138850916) (lf 5570207763) (lf 5570207763)) (lf 1384601) (lf 15101321435) (lf 141304224751841)) (node (lf 14698111123) (lf 680003) (lf 131407277777095) (lf 3211583)) (node (lf 127005875298439) (lf 15906513101) (lf 69826438291535) (lf 138548129792016))) (node (node (node (lf 22541666164743) (lf 17047142526) (lf 22541666164743) (lf 22541666164743)) (lf 97318390276241) (lf 135804653084887) (lf 17114833147)) (node (node (lf 10268876947) (lf 16644923512) (lf 10268876947) (lf 10268876947)) (lf 1548349) (lf 53332690051153) (lf 3293443)) (node (lf 104463940632718) (lf 47834058006599) (lf 136904835915945) (lf 3195211)) (node (lf 15637815465) (lf 14027448519) (lf 8855513644349823500462) (lf 131951596797976)))) (node (node (node (node (lf 1597573) (lf 16644333688) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 53331750363153) (lf 132507057660081)) (node (node (lf 11611021453) (lf 17047249022) (lf 11611021453) (lf 11611021453)) (lf 1482805) (lf 1794139) (lf 140754468946108)) (node (lf 118209782145171) (lf 174826577149998) (lf 1876069) (lf 3326241)) (node (lf 55528894308389) (lf 40136872591368) (lf 62129722662957) (lf 3342691))) (node (node (node (lf 9463472261) (lf 138549740404776) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 1080987069898653840) (lf 2023635)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 9076653868811560468630) (lf 53332690034775) (lf 9408965512754617893054)) (node (lf 14563877015) (lf 17114325167) (lf 1044961022799544484) (lf 3309867)) (node (lf 1368103) (lf 1925327) (lf 139104127590573) (lf 98965710602256))) (node (node (node (lf 4765048839) (lf 1491011) (lf 4765048839) (lf 4765048839)) (lf 62125695688745) (lf 118761350267028) (lf 16577781943)) (node (node (lf 10134659219) (lf 136354743648356) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 140202833862863) (lf 17249050849)) (node (lf 12684845197) (lf 1728707) (lf 131407143297191) (lf 3350935)) (node (lf 26940786663461) (lf 15906480269) (lf 110621361578709332567638062) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 132503030833297) (lf 118211661586583) (lf 17114816699)) (node (node (lf 1253525) (lf 17047576702) (lf 1253525) (lf 1253525)) (lf 1423205656064114732) (lf 53332622934096) (lf 3178773)) (node (lf 122058542596238) (lf 56629748359175) (lf 1080992019110461608) (lf 3342667)) (node (lf 483373) (lf 14966972615) (lf 62129856946257) (lf 11274616867)))) (node (node (node (node (lf 1335443) (lf 12215189544) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 101553901283135817486237712) (lf 9445818464107209818288)) (node (node (lf 13758734477) (lf 15435874376) (lf 13758734477) (lf 13758734477)) (lf 33538661720085) (lf 6376087635) (lf 69827176546398)) (node (lf 118209782145159) (lf 12819292335) (lf 59930162274341) (lf 3309861)) (node (lf 88255274378863047984037892) (lf 745549) (lf 68726792429645) (lf 3162479))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 12470404365078690807826) (lf 2056371)) (node (node (lf 792713258540826760) (lf 125359358771296) (lf 792713258540826760) (lf 792713258540826760)) (lf 1499289) (lf 69825498701903) (lf 17249067261)) (node (lf 155037179789339) (lf 1548465) (lf 61029808365639) (lf 3244337)) (node (lf 10846892702916925472774) (lf 1679437) (lf 9298240007368015970476) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 15033876576) (lf 10134610055) (lf 10134610055)) (lf 11216124826914795126800) (lf 52232641470535) (lf 16712016089)) (node (node (lf 14161240211) (lf 15772467302) (lf 14161240211) (lf 14161240211)) (lf 8254890043) (lf 14967070935) (lf 17248952545)) (node (lf 12617728148) (lf 55530236715013) (lf 9076843046387410583718) (lf 3293509)) (node (lf 26391030841380) (lf 6376005711) (lf 132507192058031) (lf 13087473688))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 16174686353) (lf 9076770979996205891734) (lf 68727732019293)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 139100906021045) (lf 123710025179345) (lf 3211543)) (node (lf 158336117121040) (lf 98531217785703672605851654) (lf 1925227) (lf 3277139)) (node (lf 1433773) (lf 14966972559) (lf 62129789829200) (lf 1491107))))) (node (node (node (node (node (lf 155653) (lf 14362632278) (lf 155653) (lf 155653)) (lf 1925295) (lf 62127843434569) (lf 132507192107217)) (node (node (lf 92918464454789) (lf 16107044931) (lf 92918464454789) (lf 92918464454789)) (lf 12282405043) (lf 14564384921) (lf 68727664902204)) (node (lf 10268893331) (lf 16980091053) (lf 140752589668560) (lf 3244315)) (node (lf 1351843) (lf 127008023044231) (lf 1941739) (lf 3211615))) (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 132506252353741) (lf 1007667)) (node (node (lf 113809185431687) (lf 16912449608) (lf 113809185431687) (lf 113809185431687)) (lf 103915996995749) (lf 68725987057755) (lf 140204578824383)) (node (lf 18143619768329) (lf 2089151) (lf 125909316706469) (lf 3260711)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 139104396091621) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 14430134419) (lf 17114800375)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 1482921) (lf 12913288357382577635406) (lf 17249067249)) (node (lf 14698111123) (lf 1597507) (lf 60480052543526) (lf 3178813)) (node (lf 127004935774343) (lf 7315497029) (lf 62129856897071) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 16107618416) (lf 13356032135) (lf 13356032135)) (lf 16174686383) (lf 47834259308566) (lf 8389615675)) (node (node (lf 1243006692703223812) (lf 16107044971) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12550824091) (lf 17114587343) (lf 3227907)) (node (lf 12819062927) (lf 15369543813) (lf 128108608659625) (lf 3293511)) (node (lf 128104984289447) (lf 7449862223) (lf 140203773452463) (lf 126454038577176)))) (node (node (node (node (lf 1106053) (lf 1335403) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 62127843418185) (lf 141303419347177)) (node (node (lf 756688309946753156) (lf 16912449603) (lf 756688309946753156) (lf 756688309946753156)) (lf 12282388627) (lf 15101272217) (lf 139105067180221)) (node (lf 118209782161559) (lf 16980091061) (lf 6913040483) (lf 3211553)) (node (lf 1351717) (lf 44535120437257) (lf 1941613) (lf 3195235))) (node (node (node (lf 4630683653) (lf 15771959336) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 1080987069898670284) (lf 67076786634802)) (node (node (lf 13892706439) (lf 126458199326806) (lf 13892706439) (lf 13892706439)) (lf 12282388647) (lf 1567320846287716428) (lf 9445881521099733975230)) (node (lf 17593863946248) (lf 12819292335) (lf 130307497435301) (lf 3195179)) (node (lf 8412526040113757855906) (lf 1925325) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 4764803079) (lf 136351522422836) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 14564237461) (lf 17114783959)) (node (node (lf 3422740499) (lf 15301697636) (lf 3422740499) (lf 3422740499)) (lf 2039977) (lf 123710025162959) (lf 17249050873)) (node (lf 14698373275) (lf 811075) (lf 131407277777063) (lf 3277119)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 69826438291503) (lf 139647641436176))) (node (node (node (lf 40133852209159) (lf 589891) (lf 40133852209159) (lf 40133852209159)) (lf 132503030833321) (lf 122610110881943) (lf 16980599003)) (node (node (lf 12147925139) (lf 16912449643) (lf 12147925139) (lf 12147925139)) (lf 68723570860085) (lf 53332690051105) (lf 3318163)) (node (lf 122056126677134) (lf 56630151028807) (lf 136905372803301) (lf 3244363)) (node (lf 15637749897) (lf 14966989007) (lf 9372026984762365821102) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 62127843385361) (lf 9445818464107210014928)) (node (node (lf 13758505101) (lf 14362001480) (lf 13758505101) (lf 13758505101)) (lf 33538661834789) (lf 6376104027) (lf 139105000063164)) (node (lf 12282159239) (lf 12819325111) (lf 59930162520133) (lf 3178789)) (node (lf 55528088969221) (lf 43985364631560) (lf 68727060930637) (lf 3178861))) (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 1728595) (lf 2023603)) (node (node (lf 44533509529617) (lf 136353804124246) (lf 44533509529617) (lf 44533509529617)) (lf 1499317) (lf 69825498701915) (lf 141304359002361)) (node (lf 14563877013) (lf 1564861) (lf 1062975421309026468) (lf 3326251)) (node (lf 25841275035655) (lf 1794243) (lf 130307497500845) (lf 12214992912))) (node (node (node (lf 10134560903) (lf 1597622) (lf 10134560903) (lf 10134560903)) (lf 62125695672361) (lf 14094467220) (lf 16577650871)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 4228358203) (lf 15101321423) (lf 141303956250849)) (node (lf 12684796045) (lf 1859779) (lf 9076870068535266394310) (lf 3178821)) (node (lf 22542605918217) (lf 1062963875027648652) (lf 110621361574202983892762670) (lf 98966247473176))) (node (node (node (lf 40133852209157) (lf 15033172035) (lf 40133852209157) (lf 40133852209157)) (lf 11879653521) (lf 9076798002144061571270) (lf 16846119099)) (node (node (lf 10268876933) (lf 136355548954736) (lf 10268876933) (lf 10268876933)) (lf 12685107381) (lf 53332622934048) (lf 3227925)) (node (lf 999903581216882830) (lf 56630687948871) (lf 1117020816129425576) (lf 3178833)) (node (lf 876591) (lf 16040714439) (lf 62129856946225) (lf 11275624488)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 101553901350691461298487312) (lf 9445818464106941382832)) (node (node (lf 918828891648401540) (lf 876616) (lf 918828891648401540) (lf 918828891648401540)) (lf 32988906012708) (lf 4501428942933745877018) (lf 69827176546366)) (node (lf 7896026202252887867526) (lf 1564855) (lf 59380406698052) (lf 3326245)) (node (lf 88255274414894044026257412) (lf 876621) (lf 68726792429613) (lf 3211631))) (node (node (node (lf 13221601413) (lf 12080185396) (lf 13221601413) (lf 13221601413)) (lf 11879702671) (lf 1761491) (lf 1859795)) (node (node (lf 936828446616682632) (lf 126458870415456) (lf 936828446616682632) (lf 936828446616682632)) (lf 2039991) (lf 69825364451415) (lf 141304358969585)) (node (lf 1269907) (lf 2105533) (lf 61029808365607) (lf 3309873)) (node (lf 10847144907794593103878) (lf 5436448837) (lf 9298226494919463764140) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 15302312036) (lf 11208351879) (lf 11208351879)) (lf 11879702697) (lf 47834326425623) (lf 1153058410315186392)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228341811) (lf 17114587355) (lf 9482770506747171700960)) (node (lf 12617728140) (lf 11953832472922519257092) (lf 9076870068535266164902) (lf 3342661)) (node (lf 22542538801160) (lf 7449747535) (lf 140203907735759) (lf 10201137176))) (node (node (node (lf 40134926016521) (lf 876611) (lf 40134926016521) (lf 40134926016521)) (lf 1466419) (lf 9076798002144061472918) (lf 68727732019261)) (node (node (lf 47830433718291) (lf 139654620758136) (lf 47830433718291) (lf 47830433718291)) (lf 16980091067) (lf 141302345441489) (lf 3227927)) (node (lf 303139) (lf 98531217821735768159698950) (lf 893035) (lf 3178845)) (node (lf 1532077) (lf 16040714383) (lf 62129789829168) (lf 1335363))))) (node (node (node (node (node (lf 155655) (lf 15033720928) (lf 155655) (lf 155655)) (lf 1532067) (lf 44535523123217) (lf 141303419363561)) (node (node (lf 684626317392527492) (lf 16107724912) (lf 684626317392527492) (lf 684626317392527492)) (lf 12550840499) (lf 136904298930391) (lf 68727664771132)) (node (lf 10268893319) (lf 2072765) (lf 1153045214564909264) (lf 3277083)) (node (lf 1368227) (lf 963883583311200390) (lf 1958123) (lf 3293535))) (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 123709085556881) (lf 811091)) (node (node (lf 11745239183) (lf 17046683720) (lf 11745239183) (lf 11745239183)) (lf 12685058213) (lf 68725987057741) (lf 140203773386943)) (node (lf 18143619751945) (lf 12819325111) (lf 130307766132933) (lf 3309863)) (node (lf 125905692565637) (lf 1695949) (lf 132507057823949) (lf 3252619))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 12819226767) (lf 14698569875) (lf 16712130791)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 1482905) (lf 123710025195735) (lf 17249067233)) (node (lf 14698373275) (lf 565315) (lf 56631426072614) (lf 3309885)) (node (lf 100617059360903) (lf 7315628109) (lf 69826572574799) (lf 131951059927056))) (node (node (node (lf 7305658333200028598407) (lf 16644489336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 51682885550102) (lf 8523833435)) (node (node (lf 1243022085866012676) (lf 16108052592) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 16845856923) (lf 9371954918371161194702) (lf 3252619)) (node (lf 14966546575) (lf 1026932878448541828) (lf 136905372803303) (lf 3342663)) (node (lf 15637749927) (lf 7449731087) (lf 131407143362735) (lf 10201423896)))) (node (node (node (node (lf 1204357) (lf 1925283) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 62128917192781) (lf 132507057856721)) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (lf 12550824083) (lf 16711884953) (lf 140754468946156)) (node (lf 12282159251) (lf 16980091053) (lf 106993846205060452603936802) (lf 3244321)) (node (lf 29140078370853) (lf 43985364631620) (lf 68727060930661) (lf 3228003))) (node (node (node (lf 4630814725) (lf 131952670539816) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 1008921229322190992) (lf 2056439)) (node (node (lf 13892968591) (lf 14362173526) (lf 13892968591) (lf 13892968591)) (lf 12819292311) (lf 1567320846489067596) (lf 9445881521099197104318)) (node (lf 17593863929864) (lf 140200551833775) (lf 1062977070778040516) (lf 3244331)) (node (lf 8412490009117514285188) (lf 1695939) (lf 132507057627309) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 14497235140) (lf 17114783927)) (node (node (lf 5570224147) (lf 15772450916) (lf 5570224147) (lf 5570224147)) (lf 2039961) (lf 140202833862871) (lf 141304224686305)) (node (lf 10403094669) (lf 1614019) (lf 128108608413863) (lf 3309887)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 69826438094895) (lf 10200834072))) (node (node (node (lf 40134925950983) (lf 1597512) (lf 40134925950983) (lf 40134925950983)) (lf 11879686289) (lf 119311441649815) (lf 16980598971)) (node (node (lf 1220755) (lf 16913358972) (lf 1220755) (lf 1220755)) (lf 68723570810925) (lf 53332689952801) (lf 3326211)) (node (lf 122058542629014) (lf 56630687899719) (lf 132506789388457) (lf 3260747)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 9372022478413690945710) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 62128917192721) (lf 9445818464107210014896)) (node (node (lf 11610988677) (lf 15033172040) (lf 11610988677) (lf 11610988677)) (lf 33538661834773) (lf 6241869907) (lf 140754468831420)) (node (lf 14429642887) (lf 1564859) (lf 59930162520101) (lf 3195173)) (node (lf 55528894341157) (lf 43985364615176) (lf 68727060930605) (lf 3309933))) (node (node (node (lf 11074084997) (lf 12215287860) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 6107619411) (lf 2056419)) (node (node (lf 2951623176328392572936) (lf 138552827412566) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16711606453) (lf 53332690001999) (lf 141304359002353)) (node (lf 1269787) (lf 1564849) (lf 1062977070777794724) (lf 3178801)) (node (lf 56628003282983) (lf 1925339) (lf 139104127393965) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 1491016) (lf 11208302727) (lf 11208302727)) (lf 62125695639569) (lf 14497120404) (lf 2039929)) (node (node (lf 12013707411) (lf 139653278580836) (lf 12013707411) (lf 12013707411)) (lf 4094124083) (lf 17114603743) (lf 17249018097)) (node (lf 103364428988556) (lf 1613893) (lf 9076870068535266394278) (lf 3195205)) (node (lf 26940786663433) (lf 1695823) (lf 140203907735783) (lf 12215058456))) (node (node (node (lf 40134925950981) (lf 15033983072) (lf 40134925950981) (lf 40134925950981)) (lf 16174686377) (lf 8191327264458147414166) (lf 9372081034554964132026)) (node (node (lf 1220741) (lf 138554572243056) (lf 1220741) (lf 1220741)) (lf 1548475) (lf 53332622835744) (lf 3326229)) (node (lf 53328528744465) (lf 56630687883271) (lf 1117024664621465768) (lf 3342673)) (node (lf 876603) (lf 13893165199) (lf 62129856716849) (lf 12080930868)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 132506252353743) (lf 9445818463007429755056)) (node (node (lf 1171471) (lf 1925192) (lf 1171471) (lf 1171471)) (lf 32988906012692) (lf 16846151899) (lf 69827176415294)) (node (lf 1253401) (lf 17114325175) (lf 59380406698020) (lf 3162407)) (node (lf 125905692598437) (lf 647235) (lf 110016382146554406048989228) (lf 3244399))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 1794259) (lf 1859763)) (node (node (lf 936845489248256140) (lf 15033262176) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282306713) (lf 69825364418639) (lf 141304358969569)) (node (lf 1532059) (lf 17248526513) (lf 56631493189671) (lf 3326257)) (node (lf 96218610196615) (lf 6241787981) (lf 1957999) (lf 125353990062096))) (node (node (node (lf 13355835527) (lf 15436529766) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 52232641372183) (lf 2056315)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 8254906427) (lf 140202699579599) (lf 3162371)) (node (lf 12617678988) (lf 11953940561512599404548) (lf 9076870067985174806694) (lf 3162439)) (node (lf 26391030841352) (lf 6375989319) (lf 140203907735727) (lf 117657945423896))) (node (node (node (lf 40134926082057) (lf 1925187) (lf 40134926082057) (lf 40134926082057)) (lf 3959857203) (lf 9076798001593970114710) (lf 68727731888189)) (node (node (lf 47830433718279) (lf 139654889193596) (lf 47830433718279) (lf 47830433718279)) (lf 1548469) (lf 1153045214564909264) (lf 3277079)) (node (lf 319523) (lf 127008023109831) (lf 909419) (lf 3244381)) (node (lf 1925293) (lf 8781650092566125265038) (lf 508967238280806448) (lf 1597603))))) (node (node (node (node (node (lf 548871) (lf 15302156388) (lf 548871) (lf 548871)) (lf 1053944579064430754) (lf 62128917192783) (lf 132507192074417)) (node (node (lf 756688309476966532) (lf 16643981379) (lf 756688309476966532) (lf 756688309476966532)) (lf 12148170899) (lf 123709622509721) (lf 68726725247036)) (node (lf 12282175639) (lf 12685058221) (lf 140752589619408) (lf 3293467)) (node (lf 1466531) (lf 1035941177349128326) (lf 1925347) (lf 3318163))) (node (node (node (lf 1409392645) (lf 126455112319016) (lf 1409392645) (lf 1409392645)) (lf 8707709976289488437388) (lf 132505178579089) (lf 811059)) (node (node (lf 13892722831) (lf 123159664394326) (lf 13892722831) (lf 13892722831)) (lf 12685058197) (lf 1567305453124927564) (lf 9445881521099734106334)) (node (lf 17593863946260) (lf 140200551866551) (lf 130307766132901) (lf 3326247)) (node (lf 125906229436549) (lf 1679555) (lf 132507057823917) (lf 3187075))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 14564352197) (lf 16712130775)) (node (node (lf 3422724115) (lf 139653010145376) (lf 3422724115) (lf 3422724115)) (lf 2039989) (lf 140202833862875) (lf 141304224751857)) (node (lf 12550627475) (lf 581699) (lf 60480052314150) (lf 3162431)) (node (lf 127005875364007) (lf 14027432133) (lf 69826572574767) (lf 136349106503696))) (node (node (node (lf 1122313) (lf 16912924796) (lf 1122313) (lf 1122313)) (lf 11879686313) (lf 122610110881991) (lf 8523833403)) (node (node (lf 10268876947) (lf 16643981419) (lf 10268876947) (lf 10268876947)) (lf 9224227824150620029082) (lf 1843297) (lf 3260675)) (node (lf 14966841499) (lf 1630279) (lf 132506789404841) (lf 3162443)) (node (lf 15637749925) (lf 4058707078566841466894) (lf 9372026984762366017710) (lf 15771828248)))) (node (node (node (node (lf 1335429) (lf 16107462768) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 62128917192777) (lf 132507057856689)) (node (node (lf 9731940485) (lf 17046683715) (lf 9731940485) (lf 9731940485)) (lf 6863008549520194945170) (lf 1117015867454570648) (lf 1153060609606910140)) (node (lf 14429642899) (lf 1564735) (lf 15504023779) (lf 3293473)) (node (lf 29139809902597) (lf 360328107062231048) (lf 62129722662989) (lf 3309923))) (node (node (node (lf 2508919334607006007301) (lf 136350717116456) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7449485359) (lf 1080987069898670224) (lf 2023651)) (node (node (lf 927837190414786694) (lf 15772336214) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282290327) (lf 1826911) (lf 9445881518900173848766)) (node (lf 119307280507017) (lf 17114325175) (lf 1062977070778040484) (lf 3260715)) (node (lf 8412526037914533249156) (lf 1794255) (lf 139104127590605) (lf 92368640737296))) (node (node (node (lf 4764917767) (lf 139650057355316) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 14497235092) (lf 16577781975)) (node (node (lf 3025491222364862709779) (lf 131956697071716) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1116992775226982552) (lf 15101321431) (lf 17249050865)) (node (lf 12684845205) (lf 1630403) (lf 127008828350631) (lf 3326271)) (node (lf 1384489) (lf 13758931085) (lf 110620845065368920025317422) (lf 10939990040))) (node (node (node (lf 13745036271621) (lf 14362001475) (lf 13745036271621) (lf 13745036271621)) (lf 16174686381) (lf 135804250415255) (lf 17114816731)) (node (node (lf 12147925139) (lf 17046683755) (lf 12147925139) (lf 12147925139)) (lf 1423171021246464044) (lf 53332555735073) (lf 3350935)) (node (lf 122058542629006) (lf 47833655336967) (lf 136905372803241) (lf 3293515)) (node (lf 385069) (lf 14027448463) (lf 1974385) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 101553310987325458780586000) (lf 8892402629997261095088)) (node (node (lf 13758472325) (lf 15301640264) (lf 13758472325) (lf 13758472325)) (lf 29140480991253) (lf 8255152219) (lf 2089087)) (node (lf 14429905047) (lf 17114325179) (lf 55531981545509) (lf 3227941)) (node (lf 55528894275589) (lf 647245) (lf 62129722466349) (lf 3342701))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 5839151123) (lf 2056403)) (node (node (lf 97316511015053) (lf 139652339056726) (lf 97316511015053) (lf 97316511015053)) (lf 1499305) (lf 69825498701911) (lf 141304359002337)) (node (lf 155035032051730) (lf 2105535) (lf 1892455) (lf 3211569)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 8855504637150434525356) (lf 9664266256))) (node (node (node (lf 13355786375) (lf 14362787926) (lf 13355786375) (lf 13355786375)) (lf 11215841098488869093392) (lf 1761367) (lf 16712130777)) (node (node (lf 12013756563) (lf 15435915366) (lf 12013756563) (lf 12013756563)) (lf 4094124059) (lf 140202699612375) (lf 17249018081)) (node (lf 10335977612) (lf 55530505183301) (lf 8781695141208057757862) (lf 3227973)) (node (lf 26940786647049) (lf 5436465223) (lf 132507192058063) (lf 10201096216))) (node (node (node (lf 22541666230281) (lf 15302418532) (lf 22541666230281) (lf 22541666230281)) (lf 132503030800529) (lf 9076798002144061571222) (lf 2072701)) (node (node (lf 1482901) (lf 139654083887216) (lf 1482901) (lf 1482901)) (lf 16980091067) (lf 53332488618016) (lf 3162391)) (node (lf 158331889188880) (lf 98530627489893313900199942) (lf 1117024664621449384) (lf 3162451)) (node (lf 10994736881380318609442) (lf 16040845519) (lf 62129722499121) (lf 1490979)))) (node (node (node (node (lf 1089541) (lf 11274879016) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 123709085573265) (lf 1007715)) (node (node (lf 9731956871) (lf 16107044936) (lf 9731956871) (lf 9731956871)) (lf 29140413874196) (lf 14967070875) (lf 69826371108926)) (node (lf 18143619768341) (lf 1564847) (lf 55531914428452) (lf 3211559)) (node (lf 125906229469349) (lf 745551) (lf 110016824881924623630434348) (lf 3285391))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 1728659) (lf 1728691)) (node (node (lf 936845489248256136) (lf 15772418144) (lf 936845489248256136) (lf 936845489248256136)) (lf 16711606441) (lf 12913153249393756520526) (lf 17249067257)) (node (lf 1794203) (lf 2105521) (lf 61029808136231) (lf 3227955)) (node (lf 127005338443943) (lf 7315529805) (lf 69826572574823) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 1491051) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 51682885648454) (lf 8523849851)) (node (node (lf 29138736029715) (lf 138553901154406) (lf 29138736029715) (lf 29138736029715)) (lf 12819341499) (lf 14967038159) (lf 3187075)) (node (lf 10403111055) (lf 15369609413) (lf 132506789404901) (lf 3211591)) (node (lf 26391030824968) (lf 7449731143) (lf 132507191861423) (lf 123155503644696))) (node (node (node (lf 84122371432583) (lf 1597547) (lf 84122371432583) (lf 84122371432583)) (lf 3557187603) (lf 15101272279) (lf 68726792364093)) (node (lf 1252013892092182534) (lf 16980091061) (lf 123709958062288) (lf 3293463)) (node (lf 417827) (lf 118211393151111) (lf 876643) (lf 3277149)) (node (lf 1433763) (lf 1712209) (lf 62129789599792) (lf 589859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x117a47fc36d08bd 0x240e1b98901896a 0x81a482c65f0d39 0x1a7218bc3170642) (w 0x1b1428343218c42 0x24261e7809a920f 0x13ca485c36d08c9 0x924057490d894a)) (q (w 0x18cc31e8554921f 0x244e2df869a9223 0x113c2d1803f06c9 0x10f4335868d089a) (w 0x245e03c812a922b 0x246626984c9076d 0x7248dc62908c1 0x1134227803f01da))) (q (q (w 0x247e31b844e923b 0x19a434649218d1a 0x249632584769247 0x18c423d49278212) (w 0x1e7c391447588ea 0x213c359892288f7 0x2312391c84b109a 0x81a494c6cb0dae)) (q (w 0x1502495c315063e 0x1ae4348492d8a16 0x1b2c47e492f8cd2 0x1ea43b449318d7e) (w 0x24d624588229267 0x140249bc6690d21 0x24ee26a89398d8a 0x1aaa49ec48b1129)))) (q (q (q (w 0x1ae447d493f8646 0x20624a0c93111f2 0x1f424a1c2b90592 0x250c4a2c7d5056e) (w 0x25262678476928f 0x117c4a5c6210d31 0x253e37c80fe929b 0x1a524a8c267040d)) (q (w 0x1bac37f49538b46 0x1cc43c3876e8dd7 0x253237fc1f70746 0x1a421f0c3e107ca) (w 0x1bbc39943e585fe 0x10ec227473383ee 0x25561918170929b 0x81a4abc6270a3d))) (q (q (w 0x138449349598cda 0x1bee3d286fa924f 0x72380c6ef0e01 0x1a52444c8111112) (w 0x4ec00e495b8b52 0xc9e193820692bb 0x1a524afc58d0fc1 0x133c23a49618b16)) (q (w 0x2596332869c92c7 0x1412398c73103ed 0x16fc34f496789aa 0x25ae1f985ec92d3) (w 0x111622281430941 0x25b62d5826b0c39 0x1a1a4b7c4d512a9 0x10ec23b49718b1a))))) (q (q (q (q (w 0x25d632f868492e7 0x13924bbc1910535 0x5a41f88979893e 0x19cc320497b82e2) (w 0x25fe311868492fb 0x13d24c0c4b708bd 0x261625b8983881e 0x173c1d189330f35)) (q (w 0x262615d87d4930f 0x1b8a4c5c07b0f55 0x2636004872d0f4a 0x14b4298821f0b71) (w 0x26461848206931f 0x26424c9c19103b1 0x162c34142f985f2 0x265631c86b09323))) (q (q (w 0x1daa4cbc58d0c01 0x187c28e49998f4a 0x267609f84a09337 0x81a4cfc0930175) (w 0x147a17dc2fb061a 0x1bbc37649a18322 0x1bbe14486408ddb 0xeda4d1c40f09ed)) (q (w 0x186c30a83e90b5a 0x86430949a5869e 0x120432d49a78c36 0xfc419186ae9353) (w 0x18c1a789a9070a 0x26ae322854d0aa2 0x269e30989a70b75 0x78611b81e10395)))) (q (q (q (w 0xe4a4d6c671040d 0x26c603e89af881e 0x26c24d9c07d0725 0x206442a89b586ce) (w 0xfa430d8862936f 0x72c11b89b7070a 0x18c0c2834f0576 0x26a4165854d0aa2)) (q (w 0x26de4c4854d0c8a 0x224dcc41509e9 0xd02371c6e50dc6 0x16ea11bc23f046e) (w 0x8fe30a861b0792 0x5b2372c3ff0c35 0x1dc09549bb827a 0x25f6220897c937b))) (q (q (w 0x1a024dfc07d0721 0x6fc10349c18786 0x2716187869a9387 0x7da4e3c13d02b5) (w 0x103c1c6498d931a 0x1cb639681f69393 0xe8a4e5c61f0a35 0xbcc103476b8ed6)) (q (w 0x18e415442f3860e 0x19bc26d899c860f 0x35e06b828e939b 0x1eda4e7c091044d) (w 0x1eba4e8c40f082a 0x14ba4e9c07d00f2 0x188c34e49d58b62 0x1b7c36e800893af)))))) (q (q (q (q (q (w 0x1b7e09d816c8dbb 0x11924ecc31d0d51 0x16244d649db81f2 0x19bc26d86b0935b) (w 0x277e0c781da93bb 0x1aa24f0c28905cd 0x6140f049e38cd2 0x279615d885683c3)) (q (w 0x4b21c2c34f0709 0x260c40f49e781c2 0x27ae06e844e93d3 0x14c24f6c6cb136d) (w 0x1f409549ef86c6 0x27ce19786b093e3 0x24724fac19103b5 0x24760318185069e))) (q (q (w 0x24724fbc9b111e9 0xe1248ec43b0902 0x4ec0ac49f980c6 0x19d406b864093f7) (w 0xfd41f88173027a 0x3e418789f9075e 0x260423289050866 0x219c4308857096e)) (q (w 0x19141b38697123a 0xb1c4f6854f030a 0x153e04880bc82e7 0x21a248ec97f0539) (w 0x25720b9c1730d7e 0x112c0ae8159011e 0x27b625b84f092bb 0x276a4fcc09502b9)))) (q (q (q (w 0xaec0b949db86ce 0x27f613880bc82e7 0x11524ffc41109e9 0x1f40964a0186c6) (w 0x281606e84529407 0x1f44fa4a07853a 0x208425b88329413 0x10fc14586409417)) (q (w 0x283e21a8980941b 0x3b4508c13b01b5 0x285621f828b1427 0x26da50bc3290d61) (w 0x10aa0b9c2cd02e6 0x26de05c80bf0126 0x196a50cc43f089d 0x4fc0ac4a1b891a))) (q (q (w 0x287e2c68680943b 0xb9617282e30c81 0x28862ca82ed0d05 0x24ce1d189330f05) (w 0x19c450b4a238986 0x289612080ae942f 0x2162513c5c70d31 0x191432d4a298912)) (q (w 0x26ac46384891457 0x196a2a6c54d02e6 0x1f40ee49ab8912 0x28be1aa8454945b) (w 0x15340b986d7118d 0x11422a6c54d0d7e 0x189c28e4a318876 0x185251ac29f1467))))) (q (q (q (q (w 0x150251bc61b0792 0x28ee2318a398c4a 0x2fa51ec4130725 0x16fc34c4a3f814a) (w 0x158428785589483 0x2440ae4a438c8a 0x291e2f18206948b 0x11e2524c4cb08e5)) (q (w 0x292e32981110886 0x1eda526c43b08f1 0xbca527c07d00ee 0x81a528c2ff11da) (w 0x1aaa529c2f50602 0xd542994a5589aa 0x2966285854294af 0x17aa3aac7a90ea9))) (q (q (w 0x172c37f4a5b87e6 0x18942a24a5d8b92 0x298630f854094bf 0x2462531c65f0d31) (w 0x141248cc839108e 0x16343414a65883a 0x29a61b3855c94cf 0xe52535c30f1209)) (q (w 0x29be03d8a6d8826 0xb9a538c0a50495 0x11fc4b94a73827a 0x29de09e815894eb) (w 0x29e6458836d113d 0x5c253dc0570ab1 0x16fc5314a7d895e 0x2a06287855c94ff)))) (q (q (q (w 0x1574541c6350d51 0xd541ca4a858c92 0x2a261e48506950f 0x1a02376c6ed0011) (w 0x193c2ac4a8b8cbe 0x14ca546c50f0abe 0x1ec1ca4a8f8432 0x23dc12a87ca9523)) (q (w 0x2a561b685469527 0xc9a54bc0a502e1 0x16fc2ff4327865a 0x162c30c432d8826) (w 0x249626689249533 0x180254dc5bf0bf5 0x142c2a24a9d8826 0x1a4a550c36d153f))) (q (q (w 0x1fa2551c58b0cba 0x1aa2552c7ab04aa 0x9543df4aa7935a 0x16c05c4aa991b6) (w 0x9543db4aab80aa 0x143c2a94aad913e 0x2ac632f869a955f 0x1abc35585dd1359)) (q (w 0xe8c4cc87569567 0x1ab431686ae9333 0xe410e81ac8d5b 0x1abe1fd890e835b) (w 0x2892484c03b1211 0x60c0d6490f80b6 0xa3e0c3828e835b 0x17b233ac5890ce9))))))) (q (q (q (q (q (q (w 0x16142f445ed8b0a 0x179e2c285e68bd3 0xd921c3c34f070d 0x6140e54365869a) (w 0x7360c281cc8397 0x16da2f5c5850bd5 0x160c2dc45b78b06 0x16ee2c185ba8b73)) (q (w 0x6ba0d4c1830351 0x60c0d541af8306 0x25ae2c2896a8357 0x35a4d4c6471351) (w 0x161452d40d785c6 0x16862bd85a085c7 0x16722cfc57b0b3d 0x5f40dc459d8af6))) (q (q (w 0x6ee0be81ba8373 0x10e20bfc17f0501 0xd141ae42818692 0xdde1a3837686bb) (w 0xde21bdc34706f5 0x15f42e84379868e 0xd6e1a2835a8873 0x173a2e8c57d0ba5)) (q (w 0x15fc28645cf8afa 0x6660bd81988a1b 0x26920cdc17b0335 0xecc48a45d383fa) (w 0xf8625e83e0922b 0x25724d2c57d14b9 0x2184495495d869a 0x1ba63748008944b)))) (q (q (q (w 0x22370c6e10011 0x1ca40fb40098dce 0x1ca639581f68dcf 0x5fa0fbc72f03ed) (w 0x1d040bf472b8e7e 0x1cbe3b383a282ff 0xe8a39fc7690745 0x1dbc1d147418eda)) (q (w 0xe8e3b883a28ecf 0xa023b4c7790501 0x1e3428642818eee 0x1dbe3c8850c8edb) (w 0x14323b8c78b0a19 0x1e2428647778f1e 0x1d1e3d387468a1b 0x1c7237bc7a70ded))) (q (q (w 0x1e9c3ae471d8f4e 0x1de63d387988ebb 0x1cba373c7a70dcd 0x1e9c140472f8f4e) (w 0x14363d3850c8503 0x1b8238ac7a90e29 0x1ea439446e18f52 0x1cfe3d4873e8e53)) (q (w 0x1bca3b8c7a90ee1 0x1e9438b46f38f4a 0x1c863d287208e2f 0x1d823abc7a50ead) (w 0x1e9439547618f4a 0x1db63d2876c8e57 0x7da004c79f0011 0x1e7c3a041f78f3e))))) (q (q (q (q (w 0x1c1e3c387068e83 0x1d62387c7870e1d 0x1e1c3b147598f0e 0x1e063c387808ec7) (w 0x1ba23c2c7870f09 0x1e1c3b346e98f0e 0x1d3e3a8874e8ecf 0x1c9a38dc7510e35)) (q (w 0x1d4437a47278ea2 0x1c463a887108deb 0x7239ec7510e79 0xeb400e47519102) (w 0xd461a8801c875b 0x721a6c34d0039 0xd0c00e478790fe 0xd3e1a7801c8687))) (q (q (w 0x721a9c3530039 0xecc00e43a7874e 0x1e2640e801c8767 0x723c5c8770039) (w 0x223400e478d90da 0x1e46448801c8f1f 0x723ccc8850039 0x214c00e479f90e2)) (q (w 0x1e9e43c801c8f4b 0x723d4c7d90039 0x20e400e47d990ea 0x763da801c903b) (w 0xeda00dc01b076d 0x441db47b58ffa 0x5e00b83b68023 0x1d421dbc80d0f69)))) (q (q (q (w 0x61c06b4751901a 0x1e1e405878681af 0xd4a1a1c7fb0685 0x6043b743538312) (w 0x1dde0c087768edf 0x1dc2286c1810a19 0x6043b647718302 0x1db63f987888303)) (q (w 0x1e323c4c8070f15 0x204c3c7478b9002 0x1e4640a87908f1f 0x1e7a3ccc80f0f31) (w 0x1fe43d2479f9006 0x1e9e40487a68f4b 0x1f623d4c7cf0f51 0x1fd440e47b5900a))) (q (q (w 0x763d6801c8fb3 0x28923d6c3a91229 0x64451a47fd8ff2 0x20e62c58532903b) (w 0xa6a429c1910a41 0x2632436c19112ae 0x63c438c27f04fa 0x222243ac2a1053a)) (q (w 0x23a400880170036 0x21e6519829a90ef 0x70443fc6510ab1 0x131c26880169103) (w 0x22361118690910b 0xf3431b88918b6e 0x2456490844f08aa 0x248641d836d1085)))))) (q (q (q (q (q (w 0x119421b836f0dc5 0x16fc4214a2588c2 0x22443464a339092 0x28d60e085549123) (w 0x296e12a807703bd 0x25da52ec35508a5 0x1a6a55aca670c46 0x18d432e855d0b7a)) (q (w 0x147430f8680956f 0x2aee20783949573 0x256255ec40d09ed 0x256634a86910432) (w 0x26360da81b71319 0x81a55fc6690d55 0x2592560c26d04c2 0x10341d149658966))) (q (q (w 0x199424d4ac3880e 0x2b1e31c8692958b 0x24404982a90b6e 0x17e2564c15d035a) (w 0xa145394acb8b1e 0x15ec2be85fa959b 0x1364220899c959f 0x43c06d4ad18cd6)) (q (w 0x4ec1438ad38886 0x2b043e34ad581d6 0x1bf2474c81111d2 0x168256bc1010012) (w 0x2afa56cc7670f2a 0x145c3154adb8c96 0xc6c191886895bb 0x2b86336869095bf)))) (q (q (q (w 0x5c2571c0a70179 0xc8c56d4ae5813e 0x12aa56dc6b909c2 0x124c573c72f0ef6) (w 0x2bae07b844e95d3 0x2bb626f84d910ed 0x2bbe28585bf0a81 0x1a62578c5190c01)) (q (w 0x2bce2fc8aa39546 0x23c400880170f21 0x2bde35c8abe95eb 0xd0257cc58b0bf1) (w 0x199c1884afb8646 0x24405c4afd8e9e 0x17e2580c09f15ff 0x2812581c57b0afa))) (q (q (w 0x16fc2fc4b0586aa 0x160434188ea960f 0x197c5334b098af6 0xbbe3a182ee9617) (w 0x1a042c082d90dce 0xc3c1a04b0d8d0e 0xf3c01d8364961f 0x3dc0ae8b1188a6)) (q (w 0x2c562c086809627 0x1ac258bc6630d09 0x18fc5894b198c96 0x2c6e0ae81ad0552) (w 0x2c760e780f705fa 0x2c7e2e181b50a85 0x2c8608781151111 0x2c8e116822f0d35))))) (q (q (q (q (w 0x2c96116822f0d3d 0x4b2593c5bd0c31 0x1e4c2cf4b2981ba 0x1c40ed4b2b8e5e) (w 0x2cae2bd8b2a965b 0x2caa597c3670725 0x1b0c57d4b2b841a 0x96437387349663)) (q (w 0x2cd601585209667 0x10643b9c72f0ee5 0x167e106859e8833 0xac1ad86ed0eb5) (w 0x1bc40724b37868a 0xcac5384b398dba 0x2cf61978abe9677 0x2cfe1a38345137d))) (q (q (w 0xe8a5a0c57f0a39 0x15ec58a4b438e7a 0x5f40bd81da962b 0x5f6105868682f7) (w 0x16641dd89cb0d01 0x2d1e3ac873a968b 0x151228ac5150c55 0x8ac52c4b49809e)) (q (w 0x142c28e4b4b845e 0xf741f18540969b 0x2d260268b48969f 0x186a5a8c3bb06b5) (w 0x142c28d4b538baa 0x2cd60c98b3496ab 0x2d5e43386cf10c5 0x2d661e083c50a41)))) (q (q (q (w 0xac25adc3110d35 0x1a425aec653022e 0x1e5a5afc2a90c72 0x167e2bd859f0e66) (w 0x2d862c0857d0d31 0x2d8e35c86cf11ed 0x2d8c47a86c311f9 0x2d961e2851a96c7)) (q (w 0x2d225b3c5d50d59 0x13843584b698a16 0x2db621d845296d7 0x162c3464b6f86aa) (w 0x2dce159885496e3 0x12e427a83db0d31 0x2d062bd8b4096eb 0x2dde2cd820b0d05))) (q (q (w 0x1a0a28ac6790a29 0x10041c949cb9396 0x2dee0628b3896f3 0xe525bec0410699) (w 0x266c5bb4b7f8822 0x71c158499b8b36 0x2e0601481da96ef 0x4400d80170f11)) (q (w 0x2e162ce86809707 0x77a0bec20d02f9 0x7725c3c19300e2 0x62c0ef4b898362) (w 0xbfc4098a509717 0x10ec07b845294a3 0x2e3e187869c971b 0x1eca5bec18316f9)))))))) (q (q (q (q (q (q (q (w 0x173a5c8c86304f2 0x12e434e4b938f3a 0x1f2c13c88f6972b 0x2e66333869a972f) (w 0x2e6e05384210179 0xff24e2c5bd1389 0x29c21085d706fa 0x6c41584b9d89be)) (q (w 0x2acc1378340973f 0x16725d0c6c30646 0x173a5d1c7670f2a 0x12e45734ba58f46) (w 0x71c2aa4ba78926 0x5c3cf4ba98bb2 0x2eae457801b0022 0xe5258dc0f71635))) (q (q (w 0x2ebe1aa8bad80fa 0x11f25d8c11508e9 0x2ed61b38bb38876 0x1a4a5dbc1b103b5) (w 0x2bb423a4bb98cda 0xc5c5594bbb9642 0xc5c5534bbd8d86 0x2a9e361826f04c6)) (q (w 0xe425dfc6370899 0x62c5db4bc186b2 0x2c9e2c58b26976f 0x1a025e1c3b910ed) (w 0x9e41a04bc5877e 0x2f262de8698978f 0x2df25e5c9751149 0x441b24bcd802e)))) (q (q (q (w 0x12e42598766979f 0x12e4259876a97a3 0x2f564b2876a97a7 0x2bd25ebc40109e9) (w 0x113a57ac8f10036 0x13d25ecc43b0902 0x98c1034bdb895e 0x1d7c1bd4bdd84de)) (q (w 0x3e41b3847c97bf 0x6c00b879897c3 0x3dc1544be391ca 0x2f9e330868097cb) (w 0x72a5f4c4df08e5 0x2fae2ac85530486 0x17a25f6c0ef08a1 0x7442fd4bef848e))) (q (q (w 0xd425f8c51d14b2 0x4543c84bf38886 0x2fde049815c97eb 0x2fe613280a50179) (w 0x2fee2ee83310d51 0x2fc25fec09f0171 0x17aa5f8c50b0b7e 0x1e45bf4bff87da)) (q (w 0xe341ee84f496ff 0x1ac0954c018802 0xd5c2cc851a9807 0x301e1e68364980b) (w 0xe32604c3dd0719 0x2d3c27a4c0b86d6 0x30360288376969f 0x1502607c7590f29))))) (q (q (q (q (w 0x2d3c608c3db07ae 0x304e3cd8438969f 0xc605f80310179 0x154c2a6c54d0aa9) (w 0x305e3218697182b 0x27fa60cc3f3070d 0x14ac2294c1b82ea 0x307e2c685fa983b)) (q (w 0x1a32610c6cd0d19 0x17545534c238b46 0x4244a44c258c92 0x15453d4c27890e) (w 0x30a635c89e294f7 0x1802615c0a502d1 0x105427b4c2d882a 0x11dc1f88386985f))) (q (q (w 0x297c47f4c3188f2 0x30ce174897494bf 0x155261ac58d1515 0x14ba0b9c55302e6) (w 0x143c2964c378a1e 0x44c3b64c398ac2 0xc144974c3b821a 0x15842878172987b)) (q (w 0x3f43764c3f8c8a 0x1dac1d18a2501f6 0xf861f083e69883 0x95a1f3c5c506d2) (w 0xd542264c439686 0x311e3218abe988b 0x29b2624c47f1299 0x1e451e4a6d80f2)))) (q (q (q (w 0x313608c8a4c9897 0x13ca0b0c16102ad 0x11da627c4a30962 0x1b5c2804c518902) (w 0x113401f844e98a7 0x31562ee86ac807f 0x315e1a283471391 0x13fa62cc3050d21)) (q (w 0x10a42814c5b8916 0x1a9a62fc6cd18bb 0x2602630c6490baa 0x249a631c349068e) (w 0x13fa493c43b0906 0xd1c2314c6587fe 0x13443564c678692 0xe42635c5db18d3))) (q (q (w 0x11e2636c345068e 0x87c0d44c6f8c9e 0x31ce182869498e3 0x1ab263ac5e10ab9) (w 0x138c3564c7789aa 0xc0c3474c798bb6 0x252263dc5b10cd2 0x107c282494981f2)) (q (w 0x11dc1f8847898fb 0x31463238c5098ff 0x21ca623c6b3188d 0x16f42a04c8198c6) (w 0x19142b2865a9907 0x28ae2b08a2a990b 0x11da643c43b08e5 0x1204644c47300c2)))))) (q (q (q (q (q (w 0x146a645c6470876 0x9dc0f6467b8cf6 0x45423e4c8d80ce 0x324602f8478991f) (w 0x117a649c5b30351 0x14ba64ac349068e 0x2fbc35542a5854a 0x5d44dc4bef8d4e)) (q (w 0x32661bf847c992f 0x120c64dc0f1089d 0x155264fc43b193b 0x176c3564ca18386) (w 0x328e1ff84f08bb7 0x329631686371911 0x140a653c2fd02b1 0x134c2824ca989aa))) (q (q (w 0x32b611285b89957 0x1ab2657c50f0a61 0xd3a658c3eb07da 0x18dc3464cb39912) (w 0x32d61e383c9089a 0x32de1a583470a81 0x32da65cc2230b71 0x3c45ec4cb78b7e)) (q (w 0x32f604980c09977 0x177c30a4cbf884e 0x330e0e785729983 0x25ca662c44108ed) (w 0x11424b9c6530216 0x31c42964cc781e2 0xac2664c63b0a62 0xffc2814ccb865e)))) (q (q (q (w 0x333e3668952999b 0x10e2668c6530561 0xae44284cd38466 0x1a9e26686a699ab) (w 0x36a66bc21d0351 0x19344f941438286 0x33663268cca93e7 0x2cfe66a8b3f0fad)) (q (w 0x336266dc2b710a1 0x15040d885bd132a 0x336c40d49958a8a 0x2b361948acc99b7) (w 0x11d423b838317e5 0x8f42f54bf38c9e 0x254612d895099bb 0xbec2ec825f0c29))) (q (q (w 0x19242a94cdf8d2a 0x155c327838499c3 0x124c1d14ce38aaa 0x19443774ce5878a) (w 0x339e02081a88ddf 0x14bc674c52d0436 0x254c675c68d0c6a 0x6e2676c6c70b46)) (q (w 0x33be2a085450466 0xe32678c50f1101 0x164c20586810782 0xe4c09184f499e7) (w 0xc14367869499eb 0x81c17d8bb899ef 0x5c00d87a89773 0x81a67cc7e70022))))) (q (q (q (q (w 0x445f14cfb85be 0x1bb46724be391ca 0x1a1414e86830052 0x21c414e4cfd8536) (w 0x33fe176868490e3 0x2bc1be83f908f9 0x34062d98532815f 0x1a1a678c56319e1)) (q (w 0xfec2f44d038422 0x340c14d4d058492 0xf5c1bc4d0385da 0x1ffc03e817a9a0f) (w 0x163455c417b8fe2 0x1ffe0ba84f48fe3 0x1182684c58b0a39 0x1dc096494b9296))) (q (q (w 0x175432489e29a17 0x343e17486929a1b 0x1da2688c3c30719 0x12bc3564d138e82) (w 0x18dc23e4d158b7a 0x12dc5204d178d62 0x12dc34c4d198cbe 0x19243554d1b8cbe)) (q (w 0x13843258a749a3b 0x155c1f48ce29a3f 0x15541f9838499c7 0x348e15c87f69a43) (w 0x1192692c5bd0bf1 0x34844404d27823e 0x1f3415b817a9103 0x25820bdc7f71a46)))) (q (q (q (w 0x8942db47cd85d2 0xdb44d847f787a2 0x348e31b845292c3 0x141a694c0dd145d) (w 0xef42554d2b87d6 0x34be08981709a5b 0x2dd41eb86211301 0x34ce1448a729a63)) (q (w 0x187269ac75717a5 0x256a69bc5a90846 0x19d4320495b860a 0xb9617280d7027e) (w 0x1dda33accd50fad 0xd2c0c047778696 0x1dbe1a5876e8303 0x1dc2286c34b0a19))) (q (q (w 0xf4465647718696 0x314621d8c508faf 0x343263dc6b918f5 0x1b3c4ad46b58d6a) (w 0x32b613c8b3092b7 0x31320b9c64502e5 0x15ec6724c4d8ca6 0x2b662bd8ad899ab)) (q (w 0x2ada057c64f015d 0x8244cd4ab78c5a 0xf9e25e83e69337 0x22a66fc56719bd) (w 0x10ba044c0890016 0x156a045c431074a 0x33b2217c5570c5e 0xef45a244318ad6))))))) (q (q (q (q (q (q (w 0xf9e20183e68aaf 0x2cca2adc50b1341 0x2d160bd82eb05da 0x1a545af86371839) (w 0x307607b830b0d22 0x301a5e6c01b1799 0x1a5431b84530082 0x3dc18583e516be)) (q (w 0x293c4c587da96bf 0x33963fb815c9317 0x1d5c1ad4ced8d2a 0xa7a686c76b06b7) (w 0x1a40ed4d39832e 0x1b0462e4d3b836e 0x34fe1e686949a7b 0x1b926a0c3ff0725))) (q (q (w 0x3ec23146e58b7a 0x35161b68d43886e 0x150259ec64d1679 0x35262858d4786da) (w 0x117c1c6843314b9 0x19a435c8d1c94bb 0x352e11e8bfe9a3b 0x1a525c1c8cd1705)) (q (w 0x6e26a6c5ab0612 0x3ec2304d4f8092 0x1cfc3c184c09aa3 0x354e1b684628983) (w 0x18941ab858f0a35 0x355e11985d09aab 0x1ac20cdc2090335 0x16345834d598bc6)))) (q (q (q (w 0x15742c28a469ab7 0x104444f4a478c92 0x6c00e4d5d882a 0x357e3e180170022) (w 0x140a695cd2b0a01 0x12642784d618846 0x8cc2ff4d63892a 0x11fc2264d658456)) (q (w 0x35a61918a549acf 0x17e42ff820d15b1 0x35b624c87689ad7 0x564122822119f5) (w 0x9160b6816b02ae 0x33ee33284bb0d31 0x1bfa6b7c76506f1 0x35c60bd84bb097a))) (q (q (w 0x35ce212841f0021 0x114a6bac6b71679 0xef42794d778c76 0x5ec4d24d7989ea) (w 0x21d60bd8874934b 0x1b724c6c17b1319 0x5ec00446dd82f6 0x1b860bd86e08013)) (q (w 0x1b8a376c17b0dd9 0x5ec37446e382f6 0x1cc60bd87308dd3 0x1cb2399c17b0e65) (w 0x5ec373472d82f6 0x1ca60bd87288dcf 0x28920fbc17b03ed 0x5ec5864a2582f6))))) (q (q (q (q (w 0x2b5e0bd8ad6961b 0x2cca37fc17b0dfd 0x5ec59b4b3382f6 0x2ce60bd8b38966f) (w 0x167a5bdc17b16f5 0x5ec620459f82f6 0x21c60bd88709883 0x1bfa0bdc17b19f9)) (q (w 0x3b43b64cfd8802 0x1fac24188b29af7 0x120424687dc9afb 0x172446d4d7d9afa) (w 0x1d043bf4d7f8b8a 0x1ba4398477f9a5a 0x36061b885449a5b 0x15526c1c6e30f39))) (q (q (w 0x361628781c10ac6 0x361e45481911041 0x362645184110f91 0x6646c5c6e90e31) (w 0x1cb439081b89b1b 0x364620785fe9b1f 0x364e321864511c1 0x6c00880170f69)) (q (w 0x1bb41d14d95917e 0x10041b4838c9b2f 0x366e31385429b33 0x110c329811108ed) (w 0x367e0c8829e9b3b 0x3686112822302b9 0x129a4e1c1851385 0x36326d1c72f0ef6)))) (q (q (q (w 0x363614d829d0052 0x86611182190681 0x171434c83d90bf1 0x12f41b4845e8447) (w 0x253e370894e9b4b 0x193c0e183830ab1 0x12d4258876a9b4f 0x18d431e82e69b53)) (q (w 0x36ae32f891285cf 0x77a534c1b114d1 0x36be03e8dad8322 0x1a3e2c185890d1d) (w 0x1bfa6d8c1b10ab9 0x12dc4824db385d6 0x1f0c13c88e49b6b 0x36e602b83849b6f))) (q (q (w 0x2d4411986e70ea5 0x148430085fb004a 0xbb4175899303be 0x36ee0c8858d156a) (w 0x155251ac6511469 0x18c2a94dbd8abe 0x161c2c28dbf8aaa 0x323e1c18c8e9b83)) (q (w 0x36da6e1c68f11d9 0x28b444e4db780ee 0x371e0c58a569b8b 0x161c2c181df072a) (w 0x227403d84111b93 0x227403d81de9b97 0x160c12685330316 0xec413c8d5f0b0e)))))) (q (q (q (q (q (w 0x1d426e6c3ab076a 0x2eac23f8c4d1496 0xe441b3836d10c2 0x1ec1da83b10756) (w 0x372c1b188bf113a 0x20ac1268dcd06aa 0xed41d882791abe 0x1dcc20b4a4b8756)) (q (w 0x33e403483769b97 0x6d415c81dd0a8e 0x2f4c37f876110c2 0x165416984070966) (w 0x17fc6c886990b26 0x36ac54d89751a36 0xec41d585bf0cbe 0x373643e8579076a))) (q (q (w 0x161c2c185750a5d 0x374632688609b9f 0x374e2c285890d52 0x37326eac3050d1d) (w 0x16fc34c85ff09d2 0x12bc6664dcd8cbe 0x197c47286990bfe 0x37346ca4dd791da)) (q (w 0x16fc6ea88ed1bae 0xeac1268dd311e2 0x239419a83b50762 0xcfc41588cd1496) (w 0x292e2ca86fe866b 0x22726e6c2bb10c1 0x190c3544dd39b22 0xacc4234dd78d7e)))) (q (q (q (w 0x36da6edc1911bb3 0x9345a681df0b1a 0x33e46e1882b066a 0xeac0c888610572) (w 0xcfc41583b50762 0x218219ac3350672 0x36de423833f8566 0xadc4304335866a)) (q (w 0x1a3a19ac3351b87 0x80c4768a510d72 0x16243258b6a8407 0x10542ff468f8b0a) (w 0x2dae1b6838c94a3 0x162421d86530c81 0xaec0f04ddd8b0e 0xb1c6d6884683c3))) (q (q (w 0xed42b08b83049a 0x20ac03e83b10756 0x227419a88d90ad2 0x15546e081e08ad3) (w 0x19142c385850ad2 0x1aa20f0c33511b2 0x17c0b845698c92 0x9cc3e14dc180b6)) (q (w 0x26cc1c9882b00f2 0x3786516882a9bbf 0x19442aa81b10382 0x21846f1c5870b0a) (w 0xcd446c824d113a 0x379e32888609bcb 0xec41da8de519f1 0x78c6f04de58756))))) (q (q (q (q (w 0x78e126889d0362 0xe426b7c6ed1add 0x15dc03e81df1b8e 0x378603e8dc89b8f) (w 0x15744edc9db0561 0x371c44e4de98ca2 0xd9c2c1824d1b8f 0x19442c381e30aba)) (q (w 0x7842c2833511b2 0x376c0ef41e19056 0x9e42af8b831316 0x2364126882b03c2) (w 0xec41da8cf9066a 0x7864308de50756 0x239444e84131bbd 0x78413982751abe))) (q (q (w 0x37940f1855d06ce 0xeac1d883b519f2 0x218432885870b0a 0x371a0f0c33511b2) (w 0x78e41585870b06 0x14b219ac4b71835 0x7f41dac52f19ce 0x15da6afc5870b06)) (q (w 0x10dc3154dc78a22 0x78415c88609bb7 0x12bc09a816c83c3 0x10a6efc461019e) (w 0x30a26f2c08f06c6 0x1740b84c298c92 0x13fa6f6c0611bd7 0x357c4664def895e)))) (q (q (q (w 0x161c2c28a349abf 0x37c621d8d66946b 0x14726f9c43b007d 0x23fa6fac20f0426) (w 0x9fc4c64df78642 0xdb452f4df984fa 0x19341978a5494bf 0x37f603e81de9bf7)) (q (w 0x1e8a648c0631921 0x170c37f4dff8e66 0x380e0c88b4c9c03 0x197c3414e058b1a) (w 0xdb467a84649c0f 0xdb44d94e09881e 0x383637487249c17 0x128c4d24e0f99de))) (q (q (w 0x384e1b68aee9c23 0x26ca70ac3650899 0x18946a34e1787fe 0x103c4f64e1991fe) (w 0x386e33086fe93db 0x147a70ec62911fd 0x227228fc19306b2 0x16fc6c84e1f9306)) (q (w 0x388e02e83869c43 0x16142c4864d13b1 0x1b0c712c86113b3 0x6c44fa8dd89c4f) (w 0x161c43086510aba 0xd9c03e855f119a 0x20ac30c83ff1366 0x78430a889d0ace))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c47285830b0a 0x377613d8ddc9bb3 0x1e4c6e4820d0b39 0x1a0c25183c10e5e) (w 0xc6c1a082e912ea 0xdac6ea88ed0cbe 0x1f44d98511072a 0x22746e1882b0ae6)) (q (w 0x21f42bc88bf10c2 0x18546e68e2711e2 0x23942c2861907fe 0x372646c81e10b06) (w 0x37c26eac18b0a65 0xe541b688af06aa 0x1e446c83ff0726 0x186444e84290f86))) (q (q (w 0x38a60f085830b0a 0x3722715c03d0351 0x1f9c4728dd91c52 0x376625184f09b93) (w 0x21f42bc8bd30ed6 0x38b603e8b2e9c53 0x28d4328882b0aa6 0xa8251ac5870b0a)) (q (w 0xd6428c86e301be 0x77c0da8e29168a 0x6444fa8357169a 0x1f41ca887d0af2) (w 0x23c44d9836b06e2 0x211c6af88e51c4e 0x10b415b882b0162 0x28d446c83ab0762)))) (q (q (q (w 0x16140f0861707fe 0x23b4430889d0b06 0x239436c88bf0d9e 0x1d421d5c8610566) (w 0x26321d8c0c3013e 0x7c06f82eb05da 0x6a40ed829f0536 0x21f42bc81fd0316)) (q (w 0x365a0fec8471056 0x7f4299442d81be 0xdb41aa88af1bba 0x161c2c189b3072a) (w 0x1a620fec82b00fa 0x197c27484a3134a 0x2f442e586988ea3 0x16743c987950dce))) (q (q (w 0xbac17687510d02 0x1d4632f887d0af2 0x2db4227804512b9 0x374457843b0dda) (w 0x4b462083a3018a 0x13bc25189e70256 0x1f0c3a8897509d2 0x7f420484010822)) (q (w 0x21f42bc880d0676 0x23b4423882b00fa 0x22fc71388f10d9e 0x218428888e50db2) (w 0x370c6e685370ae6 0x1d4613e829a83fb 0xdea406cb451666 0x12dc5e9804f0ec2))))) (q (q (q (q (w 0x26cc5ba812b06ae 0x10440ba8b7f1836 0x77c591899b101a 0x23642af88cd0322) (w 0x21f42bc884703fa 0x23c436788ed0cbe 0x1f436c88bf1c4e 0x23941d58dc31056)) (q (w 0x172434c41fd867e 0x7f444e433f8972 0x2dea0fec7e71b92 0x1d6c1ae43ab8056) (w 0x11fc27f480d8dda 0x266c69648e5899e 0x2d1625d8d96946b 0x357e21a84bb08bd))) (q (q (w 0x1b9c3c94dc386da 0x37766d189749b93 0x1bb220dc7730835 0x1c403480bf0762) (w 0xec60f0887d00ce 0x10fc145810d1425 0x6dc1ba8a9e8ee7 0xe541e084f69427)) (q (w 0x2d9427b4e278812 0x1a325b2c40906ae 0x38a62c185890da2 0x371c6dd8de3059d) (w 0x17bc3f385790522 0x36dc6e681fd1056 0x36ee45f8e2911da 0x5e26e3c4931b45)))) (q (q (q (w 0x38be3988de38e1e 0x299c2bc890505a6 0x22fc71488ed0cbe 0x36ec129825104aa) (w 0x368a6ddc1fd1056 0x36da718c87d0af2 0x88c71883c110a6 0x197c2c686810926)) (q (w 0x7f445f8e2911da 0x2d326dbc82b1b76 0x23620e8ca5903a2 0x23b42c68db717e2) (w 0x20ac0fe88bf1c52 0x36ee6f0889c9b6f 0xd9c6f0cde70ab9 0x77c0c5852f03c6))) (q (q (w 0x2274516807d0362 0x161c2c1858511b2 0x20ac0fe8dcd0bde 0x78e6db88cd0fce) (w 0x3043ba80390761 0x1f403b87c3082e 0x373c0c581df00ce 0x17fc2c983ff07b2)) (q (w 0x14dc2df8a9b1482 0x197c2f781e103c6 0x373445f8e2911da 0x23343f3882b03fa) (w 0x26cc44e41e39b6e 0x6c46f043b187ba 0xd54299818b03b6 0x1f44d9839506ce)))))) (q (q (q (q (q (w 0x160c2c288d9113a 0x105e46687e70b0e 0x25d23bace0b1139 0x1f0e43e85791b8e) (w 0x1ca46e7c7490621 0x1f0c6f3c2d31bc3 0x17e42c983b10af2 0x105c2df8a411b56)) (q (w 0x22fc71488ed0cbe 0x94c1288db70fce 0x105e0fe882b03c6 0x1a043e1c3bd1b8d) (w 0x17d42fb86990446 0x21f42bc81e3082e 0x22fc71488ed0cbe 0x17142ff41e383fa))) (q (q (w 0x36ec466441787b2 0x7f43f3858d0be2 0xa414c8b7a9b6f 0x4ac09681df009a) (w 0x1a0c44e8a2d00fa 0x197c43e86991b6e 0x1f9c4158e2911da 0x21f42bc8dc69c17)) (q (w 0x38ce2bc8de09b8f 0xb4c71982311b89 0x36dc5588dc712ea 0x38a447685950b26) (w 0x22fc0f18e0b082e 0x37160fe882b0fce 0x371434087c30c01 0x21f42bc8e0b082e)))) (q (q (q (w 0x22fc71488ed0cbe 0x26ca0f1c1e303fa 0x1ddc315889d08b2 0x1e0c16d84bf0eea) (w 0x124c3b3873f0dfe 0x94443e857912ea 0x16342c985f704a6 0x78c2f986991562)) (q (w 0x22fc71488ed0cbe 0x379c0fe882b0fce 0x2ac412982510af2 0x38a447681e30be6) (w 0xec441581fd117e 0x197c2f985f70d32 0x7f445f8e2911da 0xec641581e30fce))) (q (q (w 0x23b432f8de70d05 0x94448285791c52 0x7f471488ed04a6 0x2eb444e44179056) (w 0x124c71883c1077a 0xec41118681082e 0x38a4476865f03c6 0x22fc0fe87e71056)) (q (w 0xec611881dc83c7 0x162420bc3050d25 0x22723bac8ed0b06 0x2edc29947c3881e) (w 0x2eb41b383550aba 0x193c44e807d1366 0x16142fc85bf11b2 0x7f43f385870b06))))) (q (q (q (q (w 0x1a642f98db68b07 0x374a2c3c65f03fa 0x227246cc1fd1b6e 0x194c08b847d1c5a) (w 0x10ec46c85f710c2 0x161c25784b7115e 0x24122c3c1fd0fce 0x19dc36d81e1161e)) (q (w 0xba42f784e70d2e 0x197c0fe85870d06 0x160c58941e19b9a 0x94c37f82eb108e) (w 0x22bc300843b04a2 0xba40f084b709d2 0x88c34184a3094a 0x1dd432f85870d02))) (q (q (w 0x7f443e857903c6 0x1b1471241e19056 0x78e45f81e111e2 0x1a022c1c6c50d59) (w 0xa7a2c3c6610926 0x77c09181251236 0x23343e18dba8eeb 0xacc42387750322)) (q (w 0x13d42518ac28eeb 0x276416747c389e6 0x23c447682030d72 0x2182101cdcd03c2) (w 0x7f441581e30eea 0x3f437647758fce 0x1dd470f489d81f6 0x1a3a3bac1e303fa)))) (q (q (q (w 0x1dd4347c8af0646 0x1ac23bac1e111e2 0x16142c483231ba2 0x23c43ba8585895e) (w 0xb4c341458983c2 0x22be247844e8eeb 0x139c33f829d01ba 0x36ca45fcdcd03c6)) (q (w 0x15e42fc868307be 0x188421988bf10fa 0x94423084651236 0x1294251845704a6) (w 0x20ac2c4820309e2 0x277a45fc1e303fa 0x1c7c37185c10376 0x17e4394872d0dfe))) (q (q (w 0x47c43a867f05d6 0x22fc07d80fd0246 0x15e427884a3094a 0x211c129825110fa) (w 0x21842c482030566 0x7f40f1882b0fce 0x1a043318e1a8fcf 0x103420385f709de)) (q (w 0x78c43e85790fce 0x1624101825304a2 0x211a3f3c1fd1056 0x198c159868305d6) (w 0x128c20385f70dfe 0x1f9c27984f51af2 0x78c43e857910c2 0x1624101825304a2))))))) (q (q (q (q (q (q (w 0x1a0a0f1c1fd1056 0x1bfc0fec66305d6 0x23c40f1868e8407 0x161447841e383c2) (w 0x1cb20f0c1e103c6 0x133c53a41e38b8e 0x1bfa2bcc653022e 0xadc0f045858416)) (q (w 0x8342fc41e190c2 0xdbc37145898bfe 0x1f9e1ab838c8d1f 0x17e2415c5931b45) (w 0x211e2c98681077a 0x29d243ec3d91811 0x17e245fc653022e 0x3592466cac30b26))) (q (q (w 0x1b4463948d98826 0x23c607a8a0091db 0x78643082b903c1 0x572430c1b10a8d) (w 0x10a430c49d98076 0x2c4e1918c7693bf 0x29045dbc61f0a85 0x1d0c1784c098b7e)) (q (w 0x1ec1c94db38dce 0x1b7437880e29b6f 0x8c411a854281c7 0x2e7e13d8b9e8de3) (w 0x13c26ddc2130c01 0x3f40944dc5881e 0xf642ff4dc780d2 0x13546ba4dcd87c6)))) (q (q (q (w 0x374610787309aeb 0x2274376837508c5 0x382e24b862a9ba7 0x117a70dc3df14c5) (w 0x135469e4e1f9a0e 0x389619786b49a7b 0x6ea0bfc2db02fd 0x38a60ed81df0456)) (q (w 0x76a718c30f1561 0xc8c68e4e3380a2 0x1a4c32e86989a3b 0x38de33186829c6b) (w 0x238a71cc7271c51 0x66c0ee4e3b8bf2 0x4f40b4419b83b6 0x38fe11a83109c7b))) (q (q (w 0x2ace5d083011565 0x18b44ac82370561 0x78436886910682 0x2e8616c862a846f) (w 0x1562720c2b310cd 0x845c04e438392 0x8401481de9703 0x27c03f80649c8b)) (q (w 0x16042bf862a9c8f 0x392e38f8e289c93 0x39361eb83df0bf1 0xf7c727c6650745) (w 0x77a728c69f0d3a 0x27c0324e53841a 0x199c169869c9cab 0x77411985fc9caf))))) (q (q (q (q (w 0x143c67045fd84a2 0x1dda72cc55f0baa 0x19341584e5b8ece 0x193418e89e29cbb) (w 0x94c128872c9cbf 0x16861e285a09cc3 0x6ea3a8c2eb0ea1 0xda41b683a30e4e)) (q (w 0x39963628ca89cc7 0x76a719c04b1c65 0x38cc231804d008e 0x399e2d18cf69c67) (w 0x335a734c3c30c01 0x39ae2998cd78072 0x39a65618e690745 0x2bda736c3c315b1))) (q (q (w 0x231a57bc64d063a 0xa72737c6b90da2 0x17542b44d0f9a1e 0x143c2ea8dbc9ce3) (w 0xc743554dbd8c92 0x1b41c84e738c9a 0x18d42964e7586de 0x39e62af852c9cef)) (q (w 0x375273dc5b10351 0x143c73c4dd58b16 0xc5e0f083169cf3 0x24aa103c1e1040d) (w 0x78411f492b83c2 0xbee0f082fa847f 0x263a179c1e105e5 0x784529498f83c2)))) (q (q (q (w 0x269e0f089a694a7 0xbe2193c1e1064d 0x78400842f983c2 0x25660f089588023) (w 0x5a560c1e11581 0x78400d401783c2 0x22160f088848037 0x2ef2553c1e1154d)) (q (w 0x7845e74bbd83c2 0x2f760f08bdc979f 0x2542612c1e11849 0x78466f495183c2) (w 0x2ee60f08bb899bf 0x9126b9c1e11ae5 0x7845e6424583c2 0x7860f089c2979b))) (q (q (w 0x17e4300822f0ba1 0x213c68e88429387 0x39f658a88ea9a3b 0x253e33a80c5129d) (w 0x17e42e882510c01 0x3a0615988589cff 0x2ac2741c0110fb1 0xbba742c2330462)) (q (w 0xc1467642ef8dce 0x4400d87a49d0f 0x6c00b87a69d13 0x16f430d4e8b8022) (w 0x6c00b8e829d1b 0x6742d3852e9d1f 0x6c3b64e918ada 0x2d246774e938022)))))) (q (q (q (q (q (w 0x3a5e311829a9d2b 0x1a12657c563195d 0xcc46ac4e999d2e 0x3c3d24d598c92) (w 0x2543d24e9b8032 0x56409e813b040e 0x3a2274dce9b02ba 0x148274ec7a5012e)) (q (w 0x29405c4e9f8b1a 0x97c13582069d43 0x3a8e09e820684bf 0xbec0ae81590122) (w 0x3a9e6ba88189d4b 0x3aa61958325040d 0x2132677c50b19dd 0x1c7c6774e419c82))) (q (q (w 0x3aae2ee861899df 0x6f60de80a900c9 0x1a52756cda10d25 0x18e452a4eaf8436) (w 0x91609d82449d63 0x159c2ea826b0c29 0x185600b8e9284d7 0x17fa744c0171d11)) (q (w 0x40c1224e938b86 0x3ace00f86ec848b 0x3ad608681130f69 0x91275bc5c70d35) (w 0x11c1c842458032 0xe5275cc36f08c6 0xb8c6c24ebb877a 0xa6a171c65119e2)))) (q (q (q (w 0x10742814d858422 0x26ec1034ebd8d9a 0x171c2fd49bb9d52 0x3aa417d8eac9d7f) (w 0x18d431e82b10656 0x15b42d18e769d5b 0x8c457e4e779846 0x1d3c13e831095fb)) (q (w 0xa7410781989d83 0xef41c64ec3853e 0x3b165ee8340877b 0x3b1e089810d1111) (w 0xbba690cd210ab1 0x3b2e11a8ec98426 0x2752766cd0502dd 0x17642aa4ecf833a))) (q (q (w 0x107c21288769da3 0x81c4d68acc9da7 0x3b562698876959b 0x21da76bc4d31d79) (w 0x5d43e34ed989b6 0x2c060408b009db7 0x298276ec6cd1845 0x15b42974edf8b7e)) (q (w 0x16c41034ee18b46 0x3b9625788fe9dc7 0x3b9e29783cd0b71 0x1a32774c6e31b51) (w 0x3afa448c8911512 0x9a45804a899646 0x292e2c98a4a9603 0x17ea75fc13f10ed))))) (q (q (q (q (w 0x2fa775c60107b6 0x3b62776c1eb03d2 0x177411f4ed989c6 0x10ba777ca530602) (w 0x34143584ef18b7a 0xdbc6cb4ef382e2 0x3bde31785309deb 0x17fa77cc0490a89)) (q (w 0x37242ce4efb849a 0x30be0ba8c2e9dfb 0xac270fce1f09e1 0x108c2834eff8656) (w 0x3c0e26a85009e03 0x365a782c13f02ad 0x3bc2783c37506e6 0x12dc4614ef186ce))) (q (q (w 0x3c2633b89410da2 0x157275fcebf02d9 0xba40ae4f0b870a 0x3c3e12d89589e1b) (w 0x18f41448ed1040d 0x3c463288ea90562 0x12bc25b8b3d11f5 0x83e1078db2967b)) (q (w 0x10441c94f1385a6 0x3f41ba8a3a9e2b 0x136c2718e889e2f 0x60c770880e9e33) (w 0x3c6e5e481729dc3 0x3c761f883e90a05 0x2a4278fc05d0709 0x15ac4314f218822)))) (q (q (q (w 0x64428e4f2390b6 0x31ee63d83169e4b 0x181c5534f278d56 0x1aa41fb8abe8c0f) (w 0x1b8c7304abf8cd2 0x26f60ba89bc9e53 0x3cae1a0826112b1 0xd02685c1751a15)) (q (w 0x1c847304f2d9256 0x20d2797ce2903be 0x3cce1638f318576 0x1f3615087cd1039) (w 0x24aa79aca73040d 0x86c0d44f378b56 0x3cee124897a9e73 0x39ee2968e7b0a61))) (q (q (w 0x30a279ec05f0ab1 0xbec18183170bc6 0xac40e38f349853 0x3cec2ac4f358ca2) (w 0xa241558911040e 0xed43448f351e77 0x3b12344c50f0ca2 0x5c3c54f359256)) (q (w 0xd0279fc01b0022 0xadc3fc4f0f9e1e 0x3d0e2d4861c9e83 0x17642eb83b7040d) (w 0x18d4335866d02e6 0x81a7a2c5a90b56 0x5142504f478b56 0x3d2e69982069e93)))))))) (q (q (q (q (q (q (q (w 0x3d361da82150a5d 0x27d2778c1b11de1 0x3aa40b84f4f8362 0x30de2af8c369ea3) (w 0x3c6e31a865d1e35 0x3cea4f1c5e913c5 0x3b8a79dcea90c7a 0x3aa47a54ee38cda)) (q (w 0x1a327a5c6930b62 0x138c79f4f538b5e 0x18d41da4f5589b6 0x13c4a74f578d1a) (w 0x3d6e034812a9eb3 0x1a52706ce0d0375 0x3b8e17d86911dc6 0x1a524f1cabf13c5))) (q (q (w 0x16d617d82070b6a 0xe1277fc1c71dfd 0x17ac2aa85530392 0x16c475789d49ebb) (w 0x3abe6b9803093ab 0x26ba7afc21b0a65 0x17047004f6180da 0x3d8e04983d29c03)) (q (w 0xa6a7b2c58b1699 0x194477f4f67831a 0x7727b4c6391dff 0x9247854f6b80da) (w 0x25ca785c0ad0152 0x11fc6f949738906 0x35a63628d689be7 0x3b8269bc6cd1a6d)))) (q (q (q (w 0x19445d44ee18312 0x167e106859e9753 0x2b326b7c3471add 0x15947a24acd85e6) (w 0x292e2bd8a4a9e8b 0x3802783c3471e0d 0x9047854e018afa 0x2ace1918ab29e17)) (q (w 0x3942731c36f1cc5 0x1b0c7774e51868e 0xd161a28e689ddf 0x2d7a734c62f1d59) (w 0x39c1224b5f983a 0x9163618ab281cf 0x3942559c3471cc5 0xc147774c1d96c2))) (q (q (w 0x398e17d8f4a9ca3 0x39a21a2cacf0689 0x1d46cb4e698312 0x19b47a34ead8816) (w 0x3bbe17d86910d2a 0x22427a3c0790259 0x18e41584f4b8cd6 0x132476a4f6d8c5a)) (q (w 0x17142df8d6e9dab 0x3dc610985fa9edf 0x2a5e7548a971375 0xe427b9c1c906a1) (w 0x3742756c38d1d5a 0x37fc2e84dd18dd2 0x3dd609f816c9bff 0x2b227bbc18f053d))))) (q (q (q (q (w 0x178460b430b8616 0x3052564c50f0ac2 0x140a60acaf50bca 0x1b1c6424c179daa) (w 0x221400d8e82990b 0x1402442c4d1098e 0x33a461b4e838992 0xc3c34f4ce98a1e)) (q (w 0x10bc31e85bd0562 0x11841b380f90ab2 0x3de625b86511302 0x17bc77085a319bd) (w 0x44c3c84cdf8d9a 0xbe457082069ef7 0x3df631a869085f3 0x167a7bfca031045))) (q (q (w 0x6443e6459f84fa 0x3e0613f829e8f9b 0x28427c1c0fb024d 0x7243b680ed087e) (w 0x284661d86510562 0x1d9c683849508bd 0x3f423047638ec6 0x3e1650188a09a0f)) (q (w 0x26aa7c3c4371edd 0x3a0c5c14f898d92 0x3e2e2838d2b196a 0x3e36096807d10a9) (w 0x1a327c7c6371889 0x107c27f4f918cd6 0x28660768a189f27 0x1b2c15d87cd10b5)))) (q (q (q (w 0xaec4314f959e62 0x1a4c7c789a09f2f 0x12dc68e4f8f8c4e 0xaec42c4d1d895e) (w 0x24a432289ab1f33 0x38cc7974f9b8cee 0x3dfe7bf88949f3b 0x3e7e2578af71415)) (q (w 0x2b8a7d0c2bb1031 0x2447ae8bff1e9a 0x2b8e28781f90b62 0x179433585af1d11) (w 0xc1477186910d2a 0x30fc36582bb0ff2 0x3e847ca85611f36 0x12dc57b87ee97ff))) (q (q (w 0x30a44974c3f895e 0x3d762ec861a9853 0x3e163f58f85105d 0x1a441a0866d11d1) (w 0x3e140ba831b060a 0x162c7c74f858fd6 0x644247881d053e 0xc14273845711a2)) (q (w 0x27bc01e84549f1f 0x2b8c2aa4f9586c6 0x3b1c44486890392 0x143c32888111f2a) (w 0x149422646899432 0xac4349863f15c7 0x3b1c44481c91eda 0x123c50c868911e2)))))) (q (q (q (q (q (w 0x1f1c18d83051f1e 0x3c2435c88f3192e 0x115c2738f850d9e 0x194441787eb1096) (w 0x2342344cbff10ca 0xc147954f858f9a 0x15741f488769f1f 0x71c11e866b182e)) (q (w 0x3b8c1a086910b5e 0x204418d830511da 0x143c46186d10ca2 0x230c36888651f0a) (w 0x2ffc425882f0d12 0x19a444689228d13 0x1ad44078c28911b 0xbea5ffcadf114a))) (q (q (w 0xc6c13c8f2b147e 0xffc400889f0f6e 0x19c5ff84b709ea 0x28fe5018d0b025a) (w 0xd2421a86ed1585 0x13d42038d6f1302 0x22921a4c4b716c2 0x3ec1a488011852)) (q (w 0x371c096812700e2 0x28fe5018537147e 0x10041c48a0f1881 0x20cc40f8a0f80e6) (w 0x4b46bc84f51852 0x206c41487f31f3e 0x19541678457147e 0x98c1a04a3f8d12)))) (q (q (q (w 0x3e161828eef17ff 0x71c31c84b71bd1 0x256434887cb047a 0x30a47be8f2b0682) (w 0x1f44004fa3860a 0xac407c81291f4b 0xc6c7d18187030a 0x3e3a7d1c1750ca2)) (q (w 0x3e8c3f987af0636 0x195451f82cf02ea 0x20744674a3f8d12 0xd244524fa39092) (w 0x13d27d3c537113e 0x3ec7d34d319a62 0x371c096812700e2 0x3e9e35c86cf1406))) (q (q (w 0x275c71fce3f0d31 0xa8414f8e570c46 0xd243b180230e9a 0x35e427a8047080e) (w 0x260c096812709e6 0x3e7c41688331f06 0x3e9c40d8829102e 0x14dc22b86cf0d72)) (q (w 0x3e3440c4f83947e 0x395c7974f839f06 0xf041ae4f8d8542 0xa7a7d3c9ed1576) (w 0x2b0a797cf2f04fa 0x387e2788e1f086a 0x17f47308e5710e9 0x387c27785a10c02))))) (q (q (q (q (w 0x1bb4371875f0f26 0x12dc5b086e10dba 0x63c0c88c630b43 0x12dc5b08f8d031a) (w 0x20ec29b8677114a 0x2b8c2ac4e1f913e 0x3db44bd863f0d26 0x1e640e4809f0562)) (q (w 0x2854328850f11e2 0x3ea613d82b095c7 0x6444fa8b9f053d 0x21243e28ae3119e) (w 0x6147b94b9f8ca2 0x113407a863f0562 0x2e7c55d835508aa 0x48c50a8e1f091e))) (q (q (w 0x139c22b80f901f6 0x1ae4367865102ea 0xc1418d86551b8e 0x2e7e3448a3f1f06) (w 0x252c21b83df1add 0x2d8c25b846108ca 0x252a70fc5370cee 0x3dce25b84651ede)) (q (w 0x9fc6ef4fab914a 0x3dca6efcfab086e 0x34744278461086e 0x1f2c04787909ee7) (w 0x118409a84b702b6 0x10dc13f80cf0226 0x3dcc7d58ddf0186 0x4a403e80711c3e)))) (q (q (q (w 0x1ae40ba8305173e 0x3e0c18d85371b8e 0x1d6c7d34135947e 0x63c0c8889d0b42) (w 0x3ec0918f8d031a 0x3e1a2d0c4b70cee 0x11944a5807d00e2 0x16862d0812908c2)) (q (w 0x113407a863f1421 0x123c1ca835508aa 0x139c091881f081e 0x1954416831b08ae) (w 0xb4c0118dd09423 0xa7c14e85c7173f 0x252c02584370642 0x4a423084651236))) (q (q (w 0x1ae441688331422 0x20a440b8f9f0d9e 0x1a2422b81351036 0x168209acf83147e) (w 0x1ae443484b71b8e 0x206441a885f16ae 0x28fc7c1813510a2 0x1f8209ac5370cee)) (q (w 0x1a544a9858b103a 0x71c7d445a18fa2 0xc0c17d829d1d52 0x81a508c65105d2) (w 0xac42d88a3f838e 0x1a7440e830f0fc2 0x18e432e866d0b16 0x1f3c3e886910d2a))))))) (q (q (q (q (q (q (w 0x17c471a4dd18ca2 0x30fc6e84ddf8b16 0x1fba6e8c7cf1422 0x1f3c5088dd1125e) (w 0x1d0c11a86e69ba3 0x395c17889d71c6a 0xa8414f858b0b22 0x387e33b8191103a)) (q (w 0x11342d885251e75 0xac47b6863f0d26 0xc6c50a87a90392 0x123c47886510f9e) (w 0x139c22b8e1f0fc2 0x284461f87e50fa2 0x1fbc3e987cf01f2 0x374436786b90fd2))) (q (q (w 0x1a2432a87d301f2 0x1f6a79dc1350faa 0xd042de824d1b22 0xabc15687e90aba) (w 0x143c32885a11ba2 0x1cb451287da855b 0x252c1908e57046a 0x1f8415686b90fde)) (q (w 0x6340c7819105d2 0x246c1b3829f053a 0x30fc79d846108ca 0x1f4c3e887d50fca) (w 0x38a209ac1350cea 0x1b8438e82ad831e 0x572157c70b0e12 0x35ba2d0c08f01ea)))) (q (q (q (w 0x9fc48d846307ba 0x29c0b84c3f8c52 0x2fa6e8c4d31adf 0x3cee053817107d6) (w 0x14dc157c2af02f1 0x3dce41f88731046 0x1a444ac81c71ed9 0x8a473149598682)) (q (w 0x6c438f8f6d0376 0x6440ee86e11172 0x23047978255031e 0x48c7b989590d9e) (w 0x3ec508831b1efe 0x201443988bd01f2 0x20fc29b88231b8e 0x1f444a4e63826a))) (q (q (w 0x4d44118e630252 0x25640c28f6c9cc7 0x61415849598d22 0x19444ac8a11030e) (w 0x1b44508c0f90636 0x1b444008f2a9ee7 0x225c2d88ea89eff 0x1a544c58f7f1002)) (q (w 0xa7c14e819105d2 0x4a403e8071187e 0x371c36885371ee6 0xc6c1828958987f) (w 0x20ea4acc6d101f2 0x30fc4ac812900fa 0x1ebc03c881e92b3 0x30fe3f986d11e56))))) (q (q (q (q (w 0x3dce10882090c01 0x4a418d8305187d 0x1b444ac88171422 0x1a2432a82cf1cc6) (w 0x179478e855c8d13 0x16bc1038cf9038e 0x19ac40e87e10b62 0x3df4348858b0cda)) (q (w 0x19443e887d30d2a 0xc143ef87cf0da2 0x4d609a86890faa 0x252a11cc239040d) (w 0x3d1434846898b7a 0x704328888092b3 0x284607a8cec9103 0x2e261fc40b0bf1))) (q (q (w 0xec6914e638106 0x33940ae86931e8b 0xb2c4324f7f81ea 0x3a3a7c1c135056e) (w 0x27142aa4f8789b6 0x1a4c31a865d1eda 0x27163288f110b56 0x3e3628781a113dd)) (q (w 0x16f4217891113b5 0x18841908699061e 0x276e32884b71ef2 0x140c21786091a95) (w 0x19c257836703da 0x18a4094891b08c6 0x2adc1c080168c13 0xbec34885b50cd6)))) (q (q (q (w 0x12ec21a8ac48b6b 0xe8c2c78c3e956f 0xd644ab4ac599f6 0x2b124abc1971a72) (w 0x65437688710b8e 0x30fe14e82a104fe 0x289421a8d550ed5 0x12dc1f38d3988c2)) (q (w 0x3de61e383649a97 0x1e927cfc2b70269 0xc7c18a80ed0b6a 0x3dfc1a08ced061e) (w 0x30a443486d1060a 0x159c0f281e90ff2 0x30f443441e58ac6 0x7a642f88511a96))) (q (q (w 0x2aec18883571839 0x30fc2e381231cae 0xf9c562898319ea 0x1d2444e840f096e) (w 0x3f44ab80fb0dc2 0x307661488688b6b 0x79442c81e90b6a 0x218c42a885b12ae)) (q (w 0x1fe442885670ac6 0x32843d241e590be 0x1a6c07685bd03d3 0x18b432e8ce501ea) (w 0x3df43488695061e 0x216c61f82e91e56 0x21a4368885f10a2 0x328643187f91852)))))) (q (q (q (q (q (w 0xa840f0818b0c11 0x1b4417482f7053a 0x32842878ecf1e5a 0x1e403987b304e6) (w 0x1b440f2806b07ce 0x4a43fc8c2910d2 0x1a2430d42f790c6 0x9d462f8429095e)) (q (w 0x215403c82f70f66 0x21a436881e50252 0x7a217bc7f91852 0x33b42de862d01da) (w 0x2b147be86911422 0x255c61f889d05d2 0x3f442f885110b6 0x96c1a041e990c6))) (q (q (w 0x24ac3fc83051dc6 0xf9c0f4850f1d9e 0x30a443486d103ca 0x7a643182f70ff2) (w 0x3a2417bc66b18b1 0x7a413a8ed71a6e 0x7a60f286d110aa 0xa7414f8235173d)) (q (w 0x252c21b83210096 0x12dc23084651236 0x21440948c3d10d2 0x29ec72a460990be) (w 0x143c31881c30d13 0xd9c42d844d0f4a 0xe4c2da83551432 0x115c2078abb091e)))) (q (q (q (w 0x79442f88510caa 0x21a442a80f910b2 0x1ecc1828c3d0b42 0x216430481750246) (w 0x38fa2dac86303d2 0x395c31189d70e9a 0x101c150829f0ec6 0x13d42798d790046)) (q (w 0x3072011c4b70692 0x3cdc7c247638ff2 0x29ee3678a1198e6 0x2b822dac7f90b6a) (w 0x25b42ec820705f6 0x218c5ab82750c36 0x35e41ff8a0f0046 0x12dc2da812d09ea))) (q (q (w 0x182407d80fd0ec6 0x217c0f281e910b2 0x3e7c42888350ff2 0x4d429b86771f06) (w 0x79613e829c8047 0x4d401182b70fa9 0x4d661e884e8047 0x27ea0f4c0ed0fb1)) (q (w 0x3a8c0b745b581da 0x18261f683eb0496 0x34ac2838cb519f1 0x27547ab47639d06) (w 0x27562f2855c92db 0x27ee0c281bf1ddd 0x180c0f68db9085d 0x159c2818ebd0c22))))) (q (q (q (q (w 0x5412f8d368c23 0x114c2eb8385179e 0x19b433585550ab2 0x159c31686350c6e) (w 0xfcc00b8384941f 0x7841af85590aaa 0x18dc336866b08a6 0x2b862b1850f0c5a)) (q (w 0x18e432e8bc91bd1 0x2e3e32e8b8f0c6a 0x107c30a8bad1e7d 0x140c0ae83ff0136) (w 0x114a5cfc6950b62 0x2f2631b866b179e 0xd3243cc19110f1 0x30761db80170036))) (q (q (w 0x114a61fc36306be 0x445e7801b06a2 0x3bba5e7c3b7002e 0x7044ed4c5f838e) (w 0x317e0c28c5e9943 0x3bd2650c5671941 0x36e61ca839306ae 0x31b6636812118cd)) (q (w 0x252c51283df1725 0x6447144b9388ca 0x33b42d88ae09c7f 0xc14570c8ed0d22) (w 0x3bd622b82b710b2 0x2eba796c2551539 0x10d43b584530816 0x3cde2308a250866)))) (q (q (q (w 0x2e7c1f883f70aa5 0x33b461f83630a4a 0x113c1aa8d3f091e 0x3df431b866b08a6) (w 0x115c1828c730d22 0x3bd416786511dea 0x283a5cfc02301ba 0xc1466f869113f6)) (q (w 0x27ee22b82b710b2 0x123a507c6e11c95 0x2e3c22784af1d7a 0x254c3488bc90c6e) (w 0x115c1828c5f12b6 0xb3c01180dd173e 0x8c06e8b9f13f6 0x1a4431b88ae93f7))) (q (q (w 0xf9c08f8f36915f 0x12dc5b080dd1306 0x3f408f8348973f 0x22ba1a4c0df01c2) (w 0x139c06e8457060a 0x3caa457c02313f6 0x5746d089091d52 0x72434449fb860a)) (q (w 0x3ad43dd83670a4a 0x29bc1c8836506a2 0xd541e7803b0d26 0x113c22a86370c76) (w 0x201444a848f00fa 0x23042da815d0ca2 0x216415b8823060a 0x1b4401180dd08ae)))))))))) (q (q (q (q (q (q (w 0xe52344c8af0d9e 0x103c1aa8bc9824a 0x123c40f84551306 0x12dc22b882d01ba) (w 0x10cc1a4846099bf 0x123c64a844f173e 0x12dc07080dd08ae 0x3aa45714b9f8a6e)) (q (w 0x11846d080f919ca 0x18dc21987c50d26 0x123c44f844f1836 0xc1425b869708ae) (w 0xadc66f8b9f101e 0x2b8e36786d101ba 0x113c08f843308c1 0x115c42a848f1306))) (q (q (w 0x1b44571886301ba 0xd72571c4b70d9e 0x352c1e08b9f8ea6 0xdbc08f8bad0dba) (w 0x26c44c1840f13da 0x12dc5b080df01c2 0x8c571868899bf 0x123c5174689915e)) (q (w 0xe42457c07d1576 0x18fc77f4ae38776 0x368607e8f5a9a97 0x348a601c0fd1805) (w 0x1b44476869113f6 0x22bc41d48ed860a 0xadc40b88ed107e 0x8c06e84571092)))) (q (q (q (w 0x27ee34488350fea 0x252c23082350641 0x3744764e4b9726 0x2e3a77ac7f51d6b) (w 0x3474182869118be 0x27ec3678ef5107e 0x8c29b8689106a 0xc143688ae08d13)) (q (w 0x2b86165868893f7 0x1b242448a2b1229 0x206262fcf99171f 0x2d8463182bb1e6e) (w 0x12dc4a5846507be 0xaec42a4d1d98be 0x3bd468e8b929deb 0x11844a58321046a))) (q (q (w 0x317c63184b70a6e 0x3bd44c28f968643 0x317c0708321023e 0x256467b432181ba) (w 0x15947cd894b860a 0x8c34486cb0642 0x1b1c4a5432195c2 0x12246428b8e9297)) (q (w 0x2b8618f8f2a92b3 0x1ec436583051d4a 0x1fd441d898502ea 0x261606e8959107e) (w 0x3744ac894b107d 0x1a2401189851092 0x23b443443218642 0x30f446388150d13))))) (q (q (q (q (w 0x27ee4fd82ce930b 0x8c19080dd1309 0x1e6c66a89c2930b 0x1b8437684611346) (w 0x366475c8121024a 0x115421983551576 0x115c207848f089e 0x139c06f80e101ba)) (q (w 0x14dc44788f7114a 0x30f44c280230642 0x1b3c56f8f84930b 0x26141908e25102a) (w 0x270c19088689387 0x270c19186b49387 0x305477146b5930a 0x33b433583d10ac2))) (q (q (w 0x31cc3488f7d02ba 0x191433b8931060a 0x8c06e86b5102a 0xc84463894b0642) (w 0x8c06e86b512b2 0xc8409a46b5987a 0x10d423041358d6a 0x3ad235ac4bb0643)) (q (w 0x37422b89fb0f9e 0x24c609a87df0046 0x10d47258f5908bd 0x38a4c2c6750976) (w 0x3ad401140e38cea 0x18424e1c1350f9e 0x301c02082cf03c2 0x3b74229814b0606)))) (q (q (q (w 0x10f425086910d1a 0x140c2118cf90cd6 0x18620a5ced70d9a 0x19b417d8bdd0bb2) (w 0x33e42d48c210d2a 0x270c0a584c909f2 0x37422b87631dae 0x1b3409a87cf0046)) (q (w 0x52e09a87df1262 0x18042ff859703c5 0x78e3b58e610816 0x2aec062802101c5) (w 0xdbc219835508c2 0x123c52e844f08aa 0x139c06e8457081e 0x52c3f487db096e))) (q (q (w 0x165e09a80230fde 0x3e43d58eff1d49 0x10cc1aa84611e42 0x1f3c22784550c7e) (w 0x115c24784b701ba 0x32843e887db09ce 0x1f54308c1350046 0x4d43f7814b0b2e)) (q (w 0x33b42b08f1a8297 0x12dc36583050d22 0x1fbc06e89590fbe 0x252c0a581350046) (w 0x3740a589590fbe 0x30a20a5c1350046 0x4d60a581350f9e 0xae409a459781e2)))))) (q (q (q (w 0x24c604f80ba8ec7 0x1b4448a8d2b187d 0x122c227843d08aa 0x114a2cbc1350b2e) (w 0x165c42c49598a4a 0xd3422645978ec6 0xedc4e1c3510ec7 0x108c00b80110036)) (q (w 0x122c2838d2b0f5a 0x4d42cb89fb8d9a 0x1a447b48eee971f 0x114c6a582069727) (w 0x114a60ac03b012a 0xe0431b8d95079e 0x182c302855d0d26 0x1ed40e489c51cd2))) (w 0x4f409f8b93182a 0x3c450a815d02b2 0x1816328880505d2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(17,9335092931777203462164),(24,936845489248256133),(31,14497235077),(68,92369178460297),(69,131956429430928),(87,571993285661066193087746924678),(107,100067639189659),(113,108097937136992260),(115,14899421331),(154,1139537711398584407),(161,8080619758073133826195),(165,9372085527155850805335),(176,122605681148044),(185,9187550532977523703905),(189,170161456337575601869779096912309474443270),(190,68725651152941),(191,1819488887564034066),(192,218259904036963),(204,10773348923201055662084),(205,88255274414892394825711620),(212,810742502202318980),(213,1026919682631073957),(214,125355601207437),(215,1026919682362613892),(220,1324083581899038726),(221,1324114368627269638),(222,7305698876042572267655),(229,819750800968704134),(230,1035923583082487942),(232,4058770141607484596265),(240,1040433780048076967),(241,65799361937179488204363274760380432425),(242,32989308690452),(244,810729855536627764),(251,1806001728584532012),(254,68726724976693),(257,20771378196846996932004104412875571244),(259,102266259734690),(263,4575269945379467411493),(268,140753394712749),(273,572024230469533775),(283,626465668966365267346869993622),(284,860289795288826018),(287,633901471333153050184327233708),(290,1148553161084747938),(303,1085469776657326242),(309,77380661380311127124451497),(320,1751949738842415122),(327,837769598330101906),(338,8707908163813707849909),(342,88859811116179601865359365),(343,16949604221003732905445971806512021510),(369,76775645023141753464930473),(370,628949711360424914528582926491),(371,1022421581635739802),(375,3910984495093021786156),(377,103915996954786),(379,17181941979),(380,9445872475962495828130),(381,139100905914530),(387,1130506872711053460),(389,76473413554700908003229841),(395,140200551743650),(400,51683154124822),(403,1148522920622260386),(406,4685981958109867147281),(410,4685909891719736008721),(415,572024229798355023),(417,80273342496835),(418,123314603001751481291939888),(420,21103786597939839796506831095622459413),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(429,1787970838340345860),(430,1459221259950268420),(434,125358017388676),(443,12027664488512367419398),(444,12027736546106405347334),(445,12027736550504854511622),(450,117661570228358),(451,126457663250566),(465,15053020595190753755202),(467,923326993851793540),(469,2545947948336170573830),(470,932334193106534532),(472,283753167957860360),(473,986377388634980484),(474,71335183677961894102401192),(475,119860593524899),(478,418877101442646084),(496,38387453479846891496267846),(498,140754468946101),(499,572019280922140745),(523,16980590828),(524,2271892346101135253292025345753104),(525,2271892347914856037619194541916176),(534,17614096554156082120614521895129235460),(535,1071984270166769830),(536,9335174030110768922792),(540,13503584177088541343790),(546,137453853434003),(570,999917878962077846),(573,3285287),(608,311992929976338370547801489474),(646,213861857525859),(650,37782953708079925550268453),(655,454917443333464069),(678,616568497283720817802066059390),(679,936845491127328910),(683,68726255394893),(685,463926291520200745),(692,9445881521099197178046),(700,15101255863),(705,1148548761964495038),(706,2150158270771006118243477641109550),(707,68726725271643),(708,62129789599789),(715,9335133492213275426903),(718,13429734148748914294828),(719,307042983687456028572718080046),(720,12617654405),(730,1540243),(731,1080994217999302828),(732,1135039063399170220),(733,1135037413527748780),(743,13503521126143398363182),(744,13503584176538181550126),(745,633898146676441616215547707565),(749,9445881516150320914622),(755,1144046262788341934),(756,1080995317645164718),(757,1144046262788145326),(758,1144045712428351662),(766,4169450593401734242312),(770,42041723999408449281096639998684037181),(771,9408947495606993428642),(772,517521505343009488080813179022),(776,42041866001036591248803137017931898967),(778,981897982156013608),(826,548888),(829,4612240016713468903485),(836,9372085523856107929726),(839,119989097659022580941733892),(851,77380661420849021799112919),(854,1153061708313116862),(855,131401304367238),(858,69825095983126),(878,1751936540138848260),(879,122058542596243),(880,1769950938648330244),(881,1787965337157812228),(882,9445818460804647608401),(883,1751958533056086060),(884,1823994134176776196),(885,3318039),(886,1842008532686258180),(887,9224412492627606724791),(888,56631426015279),(889,3252501),(890,3350805),(891,3186967),(893,3252503),(895,262470492037476332793191841836),(896,3350807),(899,3318043),(903,3318049),(904,3350817),(906,3219749),(907,3252517),(909,3350821),(910,3186983),(912,3252519),(913,8707673920001390084148),(915,3350823),(916,1769972931565568044),(917,1787960941393371154),(918,1783483730447679532),(919,14352044320389790793794),(920,1819512527466643500),(921,1842030525603495980),(926,3350833),(927,14499618272979467206722),(928,14794766178158820032578),(931,3187007),(935,3350847),(936,68723436593188),(938,3219781),(939,3252549),(940,3318085),(942,3187015),(944,3252551),(945,7969939284834514944132),(947,14942340130748496445506),(948,1801489334743490578),(949,14610298737421724516418),(950,756685010740740136),(951,224307217989731),(952,216060880781411),(953,1499283),(954,563017030878879803),(955,222108194734179),(956,3187055),(959,307041169708493862060008505410),(960,3318109),(962,3318111),(963,80273342496875),(964,1026900988382969956),(965,80273342496840),(966,729663412976517192),(967,1134987379439861884),(968,1143994578694602878),(972,1080944183911415920),(975,963850593599782998),(978,100065357119620),(979,1035908187637710950),(980,684627416702812184),(982,1153060609002791128),(986,1008886589873487968),(993,1010196855158174857030877593632),(998,9445872431973909471252),(1003,138554573168781),(1004,810728206269186100),(1011,454907547997511750),(1016,563012082607030308),(1019,131957302001805),(1022,12819284140),(1023,436900846270357521),(1030,30225949706249592599789572),(1038,486444288650321940),(1045,2535581007852477025574502607208514),(1052,1031448572636463213),(1059,563017031214809165),(1065,486444289657053225),(1072,91816603738182),(1078,454900949786730537),(1080,2150098844208105591415719610859524),(1082,2150098844208105591415721020260358),(1083,1117012568181407864),(1084,486444289120182313),(1086,52232104517700),(1087,8560329705973257527462),(1088,70126220951341721758015622),(1090,9408852910117267865652),(1092,1116972980930379896),(1094,140754603188397),(1096,77380587633869427754934488),(1102,15089828501747556081668),(1111,41210611658967891490226302525576126489),(1119,123709958054071),(1126,8275532637455916043283586448203842),(1132,508946893221715985),(1138,15101255888),(1140,1116994974048518160),(1142,1139534413065109652),(1144,15369699461),(1151,463922444504809545),(1152,436896998114320454),(1153,463924093772251215),(1154,69827377741886),(1155,140202833805520),(1156,108313439240333),(1157,463922444504735766),(1158,563003286044123168),(1159,113260906021007),(1160,1071984270166614182),(1161,572024230469492798),(1162,9445872508401713086612),(1163,328780366661992465),(1164,1013432525396541492),(1165,51682885394454),(1166,563000534983155732),(1167,16846094484),(1168,1035926876180766772),(1169,140754603188460),(1170,9408852906269715611798),(1171,17114521753),(1172,141303955292256),(1173,12819202210),(1174,60480052568134),(1175,17114833084),(1176,936828446482432135),(1177,12950091770787864870978),(1178,977373488384573480),(1179,140754603188412),(1180,140202833854680),(1181,17114603736),(1182,119307280056392),(1183,1153061709118619870),(1184,141295700902008),(1185,1253416),(1186,10200875032),(1187,327704),(1188,9076811512942943682583),(1189,1139547611097522273),(1190,14497276052),(1191,108099036849946628),(1192,102266461036706),(1193,1153060609002873020),(1194,140202631938190),(1195,454903698095767557),(1196,1067481220161093780),(1197,16980517069),(1198,8006774240481503223942),(1199,8412399913481976782872),(1200,34155954870289455863111705),(1201,1013428677844189334),(1202,69825498669118),(1203,1153061707440652496),(1204,572019281996005438),(1205,1144045712428294318),(1206,633901773380113489857359544488),(1207,140202833264782),(1208,563012082607030332),(1209,122060220588185),(1210,69827377725500),(1211,454896551270432809),(1212,9371954918370892693659),(1213,76775054650753708889129102),(1214,9076816018191838306482),(1215,68725651243059),(1216,572010484829143110),(1217,508960090515644448),(1218,2576143349063528168470638776983556),(1219,2271904730338006202848682145497134),(1220,16711352344),(1221,83572547723273),(1222,2150190453584585897409895756611588),(1223,76171182117838041390874820),(1224,130300517498940),(1225,454892702644117542),(1226,5172623582532897940802930366758982),(1227,563012082606932016),(1228,11990861078954968186946),(1229,68726255132717),(1230,137453853434066),(1231,936861432166858888),(1232,454917442998018089),(1233,508960090381426720),(1234,314470321470415540720478142508),(1235,633901471333153050184327495884),(1236,140754200363223),(1237,1153058410315186401),(1238,1148555905367113890),(1239,508960089106333704),(1240,4169401049959085973529),(1241,360328107062009881),(1242,7342313101425507639321),(1243,72543814246061062355009672),(1244,508960090515308561),(1245,8191178623127905386646),(1246,436871705521209361),(1247,328801260268757017),(1248,563017029805252677),(1249,972866589752868996),(1251,12617998476),(1252,508960089106333764),(1253,563009333827764284),(1254,17114554578),(1255,8707709976289488437393),(1256,79172421296209),(1257,756683907134595081),(1258,74357461319989076585472166),(1259,69825297104947),(1260,108314513014917),(1261,70126220757660545743331415),(1262,1148553160883396798),(1263,77380144857966263972266129),(1264,9224227824150620070042),(1265,633902378470275652120437309614),(1266,16711860310),(1267,238708374114467845),(1268,6198614968856924717088),(1269,14497234965),(1270,4685981954812607651913),(1271,1044961022799282309),(1272,328785314934104086),(1273,1148555359906676919),(1274,454892702174330888),(1275,623994319924237955880337088537),(1276,103365704056965),(1277,139104395993241),(1278,8892267487367984693388),(1279,436900845800652817),(1280,125908578107525),(1281,328785314934104084),(1282,14094467093),(1283,945863677914292274),(1284,3726571094801937383449),(1285,9371909852130196578344),(1286,1126035161940942995),(1287,252559716803036370987714134020),(1288,140754468872354),(1289,463926292795170823),(1291,1148553160883421371),(1292,1769619),(1293,1153058410315186329),(1294,14698381460),(1295,563017031214735452),(1296,563017031214342189),(1297,311992929939422362203222278210),(1298,119989355976491107170304004),(1299,572024230469419055),(1300,136903761772640),(1301,1153058409308528856),(1302,328789163828887577),(1303,14496727109),(1304,118761685811348),(1305,8855473082259450224692),(1306,20771337619641134942900394858547036164),(1307,9445818464106941358256),(1308,60480052420678),(1309,495452589698629654),(1310,508946894765039624),(1311,8523233532201361793186),(1312,572024230469492830),(1313,1121523316177813670),(1314,103365704056977),(1315,631419243840446821342454792354),(1316,74357239914028594649227462),(1317,309519165997544756919495245870),(1318,1108004270018969750),(1319,79167588868105),(1320,508967237542346769),(1321,12685000866),(1322,9445881521099733999806),(1323,1062975421308764229),(1324,60480052568102),(1325,508929300297359377),(1326,5460659632017125220422),(1327,463922444504735782),(1328,67627347927110),(1329,69827377872990),(1330,9445818456959444779215),(1331,563017031214735420),(1332,9076870067985173766183),(1333,105011884302430),(1334,508946894630887441),(1335,508946894631018513),(1336,8781505959783715618961),(1337,1126004373065261234),(1338,1108009218291196054),(1339,12617998484),(1340,1080981565830127687),(1341,16980517026),(1342,104463672131679),(1343,572025879736934494),(1344,9076870067985376133286),(1345,9445881518900173889726),(1346,77380661366797577248817318),(1347,108307264643080),(1348,572024230469533743),(1349,69827377856604),(1350,8892371100950437871782),(1351,8449626707038779580580),(1352,360328106927792145),(1353,9372026932528314458153),(1354,495452589698654246),(1355,8191178622027722571921),(1356,9445818464105330507885),(1357,572019282331623472),(1358,508966136420106257),(1359,56631627399206),(1360,463926292795432998),(1361,9334899247853350002782),(1362,8855121781692070961176),(1363,9408947495607328972962),(1364,8855473062466562695209),(1365,792725353370058887),(1366,1080943080238358569),(1367,9076870068535266418886),(1368,69827377872958),(1369,262470492369517729969126883367),(1370,4612194980714644938793),(1371,572007736318550042),(1372,563009333827960868),(1373,508960089106317320),(1374,508960090381459488),(1375,9445881522749001294014),(1376,102266460979345),(1377,123314603042287727034376258),(1378,67793203930858071529938000827497652290),(1379,139104060145843),(1380,1148554809681158351),(1381,508967237811044429),(1382,1148517422460141730),(1383,7584178224),(1384,16980336855),(1385,968371786755506323),(1386,14429888659),(1387,3173137230899041058820),(1388,307042076661112988414421516332),(1389,17114833111),(1390,4501460462632102674469),(1391,1564798),(1392,9445872479810853552273),(1393,364833905914200072),(1394,999903580948406407),(1395,37480611536681379444654146),(1396,37480611545690227966836802),(1397,14497235125),(1398,1117015317564457080),(1399,572019281996062790),(1400,4169419068205819101221),(1401,76471494638416292557340752),(1402,1144034165945630846),(1403,140204712902839),(1404,130299712094288),(1405,140754602655920),(1406,1842042074837803047),(1407,792728651904958600),(1408,95119098388615),(1409,7584178256),(1410,14093426709),(1411,572019282331623504),(1412,16912310332),(1413,572025879736918076),(1414,4612172457768168833068),(1415,140750106263615),(1416,125358419640461),(1417,140754603065569),(1418,8389484636),(1419,68725651243067),(1420,9408965508355497582782),(1421,125356943515816),(1422,15302303785),(1423,508963389318750249),(1424,1117010915222388856),(1425,69827176046639),(1426,69825296998447),(1427,9445818447610508075117),(1428,81915763957768),(1429,307042983687519092713074475057),(1430,184668477859241989),(1431,109406776270856),(1432,140203907317936),(1433,33853833920188962826453008),(1434,486444287844851717),(1435,2804229396311583113222),(1436,2435204416456364179460),(1437,8781474434586324025489),(1438,633901773822614611312606175319),(1439,4899495977),(1440,7181475876),(1441,11252991316006586122306),(1442,21103644603738431038246131261432184836),(1443,2662705),(1444,56631425687559),(1445,56631627227183),(1446,59380540940324),(1447,463924644199129120),(1448,1459210814321369092),(1449,77380661380308928101482672),(1450,59380540940356),(1451,141299458998384),(1452,55531578957860),(1453,11732701255109542625326),(1454,968378385771675814),(1455,17181941941),(1456,8523702366),(1457,141295700902000),(1458,3726683708984293662752),(1459,9445881516150925017278),(1460,56631627014151),(1461,463918595744276548),(1462,14430011540),(1463,14429618245),(1464,140754468946029),(1465,1482824),(1466,572024229395554336),(1467,74357461157846294518423702),(1468,436892599463755784),(1469,2435204417556077133828),(1470,108312969494662),(1471,436889300592959505),(1472,22542538678277),(1473,1026940575633997924),(1474,901258132033129809413424119852),(1475,454889953395154949),(1476,91812442480648),(1477,90712930852872),(1478,14430011573),(1479,9335092956518094209111),(1480,100067437314064),(1482,572024229395554366),(1483,1144011620587798544),(1484,69826370846779),(1485,1085481321462112396),(1486,1085494518219399313),(1487,1747451636101980164),(1488,441397847553171506),(1489,2271899778577775274351287710793772),(1490,15053047628335000698926),(1491,314474250590041288352117391426),(1492,8892375605650314944687),(1493,981902380337037398),(1494,360328106927792153),(1495,887253111956381721),(1496,999917878962077831),(1497,1108007568553853078),(1498,1108007568553459783),(1499,67627347927078),(1500,1139540459775164578),(1501,74961370777932934717407352),(1502,9408947495606255190178),(1503,16846094532),(1504,454903699236519941),(1505,1117012568180719693),(1506,563017029805285453),(1507,1153054008510218385),(1508,2951807851951936446485),(1509,1143983031003447356),(1510,981897982156251301),(1511,1026940575633997972),(1512,122408425186410819356295234),(1513,119688342092277903713206338),(1514,980486898419940577872737484862),(1515,436900846203641888),(1516,16711868564),(1517,122602056712224),(1518,132503634845858),(1519,14462706768234515324934),(1520,9076798001593969074199),(1521,1080983771162443888),(1522,103366241173668),(1523,68726725247067),(1524,9076770979996205965510),(1525,609136625549358428175966994566),(1526,972892981387763859),(1527,633902378359595187678180262094),(1528,4685981960860659916841),(1529,69823657410009289765077124),(1530,9371914346387263750270),(1531,112712559526033),(1532,1085481871150817420),(1533,9445881521099734130863),(1534,792713258406576263),(1535,1153054008510218415),(1536,436892599463739424),(1537,391853301903335431),(1538,563005485335814217),(1539,130307430326404),(1540,572019281996005414),(1541,463914747386470468),(1542,12027664488512367419431),(1543,2990405),(1544,56631426162767),(1545,14462814868921438027822),(1547,9445849982155896750200),(1548,131407076188294),(1549,436900845800595473),(1550,981897982156251268),(1551,563012083211083824),(1552,1139548160853377249),(1553,1153060609606951141),(1554,1148550411634221218),(1555,1108009217821393049),(1557,855780146803818641),(1558,508966138030718993),(1559,508960090381033489),(1560,74357424381469331744276614),(1561,103912372674652),(1562,572025879736918108),(1563,1085497268072390820),(1564,1121526065091354820),(1565,824251100920053800),(1566,2089213),(1567,125908712800453),(1568,17614177713508382658974751463701684228),(1569,17614096554156082120596519043035627536),(1570,14497235013),(1571,1148557009912316094),(1572,15101255828),(1573,508946894765105169),(1574,972895730301067399),(1575,563003285842878496),(1576,136904097587350),(1577,136904298971352),(1578,9445881516150320775343),(1579,62128917127235),(1580,17181942010),(1581,123709957996697),(1582,1153054010859307153),(1584,9445881521099398504670),(1585,69825498636355),(1586,123709958062161),(1587,5839020054),(1588,9445881514501254799550),(1589,9445881516150522241214),(1590,391853304252145685),(1591,8523368657784919343254),(1592,1067452079008948356),(1593,17181941996),(1594,77078097838972647616594086),(1595,1153061708313141438),(1596,1153061708514320574),(1597,1148557008569884834),(1598,9445746397715736682641),(1599,9076770979996205965462),(1600,123153825849411),(1601,131398552535110),(1602,1139547611097522392),(1603,1108007568621101254),(1604,9076798002144061571207),(1605,136904097587335),(1606,72846340682231216505757705),(1607,9076838537839242788999),(1608,9076770979996205637767),(1609,71637304344289428509073540),(1610,6308945987),(1611,508960090515251217),(1612,74357129229057803783684231),(1613,14497235097),(1614,14430126233),(1615,1761433),(1617,114905475432540),(1618,1130525566757953671),(1619,12147966100),(1620,140754602959056),(1621,1153045214162190543),(1622,140203907317905),(1623,1040457421158686884),(1624,1153061706366836926),(1625,4990022473165680938140083596443780),(1626,1153060607324987597),(1627,69826572509251),(1628,1135039063399170237),(1629,16711868569),(1630,936861434247258248),(1631,1085480221950484616),(1632,77380144848956864486310063),(1633,1117020816129425449),(1634,9076798003793396162710),(1635,118761350267033),(1636,70126147096801536703266948),(1637,9408947463717465145494),(1638,140752589668433),(1639,1139543212245655740),(1640,7932955736241568268438),(1641,13503584177088541343783),(1642,15053034108739421585474),(1643,98967322140813),(1644,1148518522240155798),(1645,548904),(1646,1144046262788145329),(1647,21103786585557416572568136113136541717),(1648,9408911461862038323398),(1649,71939646596776409890603142),(1650,1080994217999171732),(1651,887308094182588581),(1652,596758434119240263244606505128),(1653,633901773380113489854876516520),(1654,9445872508401712857236),(1655,14462711280079942778886),(1656,1040457421293019305),(1657,4612235519709502054470),(1658,29319919473868721944207383),(1659,16980517100),(1661,69826371084375),(1662,17614238560735380151456110419145769004),(1663,563017029805056045),(1664,8449626711987856973988),(1665,563000534513369133),(1666,131957436235919),(1667,423386199231766535),(1668,130298906689572),(1669,436871705521192977),(1670,262470492037476336092465086468),(1671,9335178530949804998676),(1672,490936345016475718),(1673,262470492332655769768214151186),(1674,1153061705090981983),(1675,631423777755100336306609701014),(1676,4686036006804967399511),(1677,572025879535558743),(1679,140202833797270),(1680,74357498236005668575559814),(1681,16845930644),(1682,131399223705680),(1683,3468379737510098706453),(1684,14496079893),(1685,140752589619407),(1686,262463237744553761983627837444),(1687,999903583162974343),(1688,4685909895568966672416),(1689,1126004373065261239),(1690,98229908794118235862171714),(1691,9335137996365679403184),(1692,18777495625972224684323762183325532164),(1693,463893304023654407),(1694,140203907621009),(1695,1153060606586691772),(1696,114903864623112),(1697,47833453633555),(1698,463918595274121235),(1699,495452590436966473),(1700,495452590638293065),(1702,1153060609002479789),(1703,1324083581899038729),(1704,423386199231766547),(1705,463918595878494230),(1706,508962288800735305),(1707,13503584176538181550119),(1708,1148555359436914863),(1709,4686036006804967432272),(1710,131947905556497),(1711,69825095983174),(1712,1153054010859307213),(1713,53332421533776),(1714,62127776063527),(1715,123709488251076),(1716,140204511772897),(1717,2515298598550835422096582739853378),(1718,1801492083522560018),(1719,999912929481638033),(1720,2576128491667288936085707345477676),(1721,1013429776952729733),(1722,140204712927415),(1723,15235317908),(1724,53332622811168),(1725,756686660008181800),(1726,119305065381912),(1727,1080990362929848399),(1728,463924642588180487),(1729,1652857348336697348),(1730,490925348289396781),(1731,8412679160296561352741),(1732,1134986279256858705),(1733,1319590975911280644),(1734,2028404386586195586886435954900998),(1735,32038674249289998237229062),(1736,508967237542551600),(1737,136905774579814),(1738,1008926177124515936),(1739,262470492037476332790507159556),(1741,60480052158502),(1742,999917878961954963),(1743,454892702778335252),(1744,391835709717291015),(1745,32040076413534073967444034),(1746,572004986935435337),(1747,8560329705974398263431),(1748,119687567288493311217205314),(1749,572025879736934462),(1750,454892702644117512),(1751,3726571094802407170073),(1752,9076870067985174806567),(1753,4575269945379467411500),(1754,572025878663061566),(1755,360328107062009873),(1756,144296506903556983148246651605430898327556),(1757,508950742452011053),(1758,1148550411634647206),(1759,9076870068535266394247),(1760,122058542735495),(1761,572013783632502857),(1762,508960090515800137),(1763,391835709247488007),(1764,1643872141999194156),(1765,2150173129678439523142843855552528),(1766,62128782958640),(1767,215508507377710),(1768,1013423728363749521),(1769,1012666085185398941849200246788),(1770,1031448572636012581),(1771,1148555360645005502),(1772,563003286044237904),(1773,549493036447842323),(1774,2576175536713659888926703575646268),(1775,76471494638416292490231889),(1776,477416199010238508),(1777,222657547345936),(1778,8449347457471455756421),(1779,477416199211565100),(1780,4827785482278566801817606686490711),(1781,999908531435126919),(1782,122059146903687),(1783,123709555343455),(1784,15101255876),(1785,15101255813),(1786,55531914371117),(1787,4685936917166730846270),(1788,2150190453584401461496005454520324),(1789,1153061709118447799),(1790,328789163828871193),(1791,311994441502579288907440308268),(1792,279808000370424893023302664236),(1793,486445391383273513),(1794,4612194981816908029993),(1795,69827377856572),(1796,34155954870293305093595161),(1797,441403896880578610),(1798,30830043577577798159613956),(1799,255045269358210324930184134660),(1800,21104030009139818081447655068085469228),(1801,4685981958111746515017),(1802,1026939476390805636),(1803,941292458992803865),(1804,495452590168531017),(1805,572025878461669447),(1806,463922444504735795),(1807,42040648774174377038677962332563644436),(1808,4685981958111477964848),(1809,126457663250575),(1811,436891499951816712),(1812,10847144905045612494854),(1813,810742502202318997),(1814,896260311211122713),(1815,32040076255883895471611920),(1816,105011884302446),(1817,391858250309730311),(1818,9335115454171709292638),(1819,68726724984891),(1820,15089896041998809366534),(1821,1080924390957080656),(1822,104466155225230),(1823,88859811332358983263518726),(1824,16912449588),(1825,74357498236005667501957255),(1826,26391030702085),(1827,7305658334849832984711),(1828,7181320242),(1829,2576143349063638848935083852873732),(1830,62129655373895),(1831,123315119627687931564097602),(1832,77077913376036608451936418),(1833,490917101146767368),(1834,7305658333200229924999),(1835,69825297096763),(1836,1148550411634647238),(1837,262474119626695511910847709250),(1838,9408695262138332397718),(1839,1153061709319880887),(1840,14610330271413866733609),(1841,6494015102006911402117),(1842,17114603728),(1843,16980517093),(1845,71335072983970160288530573),(1846,307042076661112988413951754284),(1847,141304223744096),(1848,9445881521099398504638),(1849,1153061709118423223),(1850,391853304319385607),(1851,9445872508951535845545),(1852,1085497268072390852),(1853,626467786025566774630070681732),(1854,16912310364),(1855,906210194089666827543739220009),(1856,15033868384),(1857,140752589643992),(1858,69827377356839),(1859,1153060608935755924),(1860,119860593524918),(1861,1035947774888738918),(1862,9445818460806795624559),(1863,981897982156111924),(1864,1085493419445690537),(1865,508963388110798895),(1866,10847149439983603220503),(1867,67623992074276),(1868,563000534983155748),(1869,846776797181935750),(1870,8043708257725960003718),(1871,563012082606833700),(1872,792729751416569992),(1873,95669055668379),(1874,1139506374109200529),(1875,1148557008301260840),(1876,105015642783906),(1877,77380661380311125580972207),(1878,153825243944818340661019213899207897399302),(1879,8302016714654820188293),(1880,9445881518899301171379),(1881,1842045369547112454),(1882,1139534413065109525),(1883,572024230469156911),(1885,418877101442629640),(1886,1139543211977195727),(1887,74961592098329422048968824),(1888,1842006885767995438),(1889,88255274419400942389723140),(1890,9445818437715709345954),(1891,1116993323036344440),(1892,4021867623168180912174),(1893,33551713361930227492012084),(1894,8855513642150263242906),(1895,9335097462319832473769),(1896,74357830281905344559308966),(1897,9150598490336890331256),(1898,1117016417612955768),(1899,139104395993295),(1900,1148554259388268664),(1901,9150233644883486449689),(1902,1139548160853319905),(1903,572024780225306694),(1904,1139536611148849264),(1905,1153060608197116066),(1906,1004359347591594057),(1907,623994323909329235073576566948),(1908,2150175607069896720337864199553028),(1909,62129655373872),(1910,1049453073729200270),(1911,1153060609002422434),(1912,1044962114592628775),(1913,631424986976148929156377723030),(1914,2039880),(1915,1112516666678870180),(1916,463924642386616327),(1917,97314363261008),(1918,277331515939669825596911108140),(1919,1040432131183337622),(1920,1153054010859258061),(1921,140754602959064),(1922,14698053772),(1923,262474421489161483201370275844),(1924,9482766000939929952343),(1925,9076838540038198648975),(1926,9933258813),(1927,9445872480911237652642),(1928,596757225156310956348273868950),(1929,4575269946479180365861),(1930,436889300727111688),(1931,495452589698260999),(1932,140202699489462),(1934,140752589545671),(1935,117661570228367),(1936,436889300593090577),(1937,1121524412534620260),(1938,486444291670319145),(1939,633902378470293669817414828194),(1940,2292174748450383325177172637827076),(1941,9445872480911237595281),(1942,508966136420048913),(1943,2292174759330531198236552450867206),(1944,16711581748),(1945,2039860),(1946,9445818436616063385762),(1948,851279296895164548),(1949,7637807827212045525128),(1950,74357498236005667501695111),(1951,119860593524808),(1952,1384611),(1953,77380587593332631719747760),(1954,137998642552965),(1955,328780366661976081),(1956,1126021967331868859),(1957,77380587588826834210087128),(1958,71335183677961894102442152),(1959,752156666665181192),(1960,8191178622027722571918),(1961,1153060609606852813),(1962,140202699489352),(1963,633901773380113489854272471208),(1966,77380144830941916288123055),(1967,8707894651363545030829),(1968,4169401049959085973511),(1969,1062963875027648657),(1970,130299040931876),(1971,270245118056177705),(1973,328789163828887559),(1974,1130507972356915350),(1975,314470926228392185669124931588),(1976,508967235126427693),(1977,62127776047141),(1978,122060489080982),(1979,238718270792957957),(1980,125358352932996),(1981,9371770231199187894398),(1982,140754468757692),(1984,29139474219027),(1986,1153060609002553506),(1987,9408843893572164288564),(1988,1139547611433074913),(1989,9445872501804441993316),(1990,1044962122512277637),(1991,1153060605579772049),(1992,140754468831451),(1993,1013431976446255249),(1994,1044961022799708293),(1995,16712073328),(1996,16711942240),(1998,2292174759331785761493245459988488),(2000,16711483432),(2001,72543961702884874863845396),(2002,89612949331977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2632530,get4 s2632530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2632530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3445c858b10f1 0x2c1443648799846 0x38cc6cb49c58f9a 0xac1ab89851b4a) (w 0x21b4150862904fe 0x261633a819112ee 0xed410e8ce902b9 0x143c2d18c370abe)) (q (w 0x181409989851172 0x22f42f7811d0a6e 0x41c15e8823127a 0x37422a493d826a) (w 0x21b469482a0930b 0x208c45c8a158322 0xa8431b89ea9727 0x30dc674818b0d26))) (q (q (w 0x18145c985a30abe 0x4d408382bd127a 0x18163998ba4857b 0x1a5433685ab1e69) (w 0xaf442c493d8d22 0xaf62cb8b8f118e 0xaf441f89fb0269 0x162c52b42bd8b2e)) (q (w 0x295e0788cec8b2f 0x2cde150827f166d 0x297a5c7c43d0899 0xfc41c24b939a2a) (w 0x540c281890aba 0x30562ef824a974b 0x214a614c62508bd 0x10243f34b05960a)))) (q (q (q (w 0x317e408893c8fcf 0x213a650c2c50fe9 0x1e44504ce996be 0x10f43204ced8f8e) (w 0x61c0c483b719f3 0x352e4de87b69a3b 0xca6194832f051d 0x190422980d5051d)) (q (w 0xfc603844c9b33 0x380c4044da58d1a 0x24f42c587f3100e 0x252e4a5830519ee) (w 0x252a67bc22b1665 0x195c6d2494b8862 0x30fa32bc62d0c62 0x380e6118e770cd6))) (q (q (w 0x31ca712c0791e29 0x18dc43c4e698b46 0xd544294879938a 0x18dc2c584531cef) (w 0x3ae617486910d2a 0x21e63e680dd10f2 0xc6677783191f09 0x3c6e3f9848b059e)) (q (w 0x1eb479ac4230c29 0x3c6c3d6c5071a56 0x189c6848c209e37 0x6444e289770c6e) (w 0x27163e680dd1d72 0xc664e288070631 0x24846a486e51365 0x210440b85731086))))) (q (q (q (q (w 0xfdc30c46e59076 0x114a75cc41d1d7a 0x3cde2998e2b9c56 0x24f2630c4c718c1) (w 0x1fe449e4f59876e 0x284249ec2b305fe 0xc8c63c4f5b900a 0x97c660820698f3)) (q (w 0x168c31a866d1d9e 0x13244ce425f8ada 0x3b3e335843d1983 0x380a70ac03f1c29) (w 0x16f470c425f84be 0x345451d4e03895e 0x3da624589069a2b 0x32d41db80170ec5))) (q (q (w 0x3d2c31b80f301d2 0x122c44889150a0e 0x1f3406e8e8681d3 0x3743444763919e) (w 0x3cda344c8150f9a 0xc0c17f86350c6e 0x30fc2d786950d1a 0x34aa48ac2f717c6)) (q (w 0x3e411b4be38916 0x8de7548eb50252 0x1a542d8880f10c6 0x1a4444f807d0c72) (w 0x218a743c7e9105a 0xc147434f4b8566 0x8dc4344e8797c6 0x1a542d88639102a)))) (q (q (q (w 0x3164452807d060a 0x218a11bc8330fde 0xadc4344f7f856e 0x3a65f180e89f07) (w 0x254c21886350549 0xa962b585a31846 0x1a442d486371c29 0x141a218c3050d2a)) (q (w 0x224431b8e15196a 0x1862218c4310b53 0x27143d648918bda 0x12247c547ad8912) (w 0x3e163168f889c2b 0x2efa611c56b1846 0x2efe34a86910a4a 0x5c7c5c3b706a1))) (q (q (w 0x286447886371ea6 0x3e127a9cc3f089a 0x2efe2448691177e 0x4a2655c41d1955) (w 0x353417c4f8581ba 0x33d4204873e85f3 0x10d42e487d10e3e 0x23fc6a482b91d2a)) (q (w 0x20cc505836d1216 0x206c40f88291032 0x31ca6a6c50b08ae 0x3e6e0c88b4d0b16) (w 0xae43084d4d9a9a 0x284440a87f91012 0x184614886551a9a 0x30f430888791045)))))) (q (q (q (q (q (w 0x18444038a108c23 0x5a424f81708c23 0x2d7c3fa8a1090f3 0x81a308ce690c22) (w 0x2d7c0a5426584ca 0x1974520882714ae 0x282c419882d0d22 0x1f3252bc457125e)) (q (w 0x18dc6748b05960a 0x1a5434888d50b16 0x2322674ca57125e 0x28cc5828fa31482) (w 0x113406e81330046 0x8642db8d3f08a6 0x12dc34e8699061e 0x197431b86950b16))) (q (q (w 0x33a452b8b5f0d22 0x114a011c611060a 0x24bc419413381e2 0x24be18289368b6f) (w 0x23dc5498c2d0f95 0x16c44958f2b14af 0x2a4e40a86950b16 0x2a4a616c40f150d)) (q (w 0x184418285b7125e 0xb7418845b78046 0x2902497c9691482 0xe8c4b48c0915fa) (w 0x2bf632e8b709527 0x2dc6520862111fd 0x3cac674cd5d0f89 0x1a4432e869d061e)))) (q (q (q (w 0xc1425b880f09ea 0x1eda6a6c6110b6e 0x4d26aec8011e56 0xc3c6ae4e6996be) (w 0x26e4348865d0d3a 0x16dc25b8d4d1306 0xae443149b9860a 0x1f145708ee29a9b)) (q (w 0x203c6a687e902ea 0x2c3e1268b0e95c3 0x162c32e86010d3a 0x12dc20786950d22) (w 0x357615c88549a9b 0x3cac3df4d4d9a9a 0x1f8c404830f02ea 0x1a4432e8a410d3a))) (q (q (w 0x2b0c3a7892e9f3f 0x1a5c0a58f9e9f47 0x2b846a68b5f096e 0xc142db80230c22) (w 0x7dc3a540239372 0x26e620788a48b6f 0x2b865208afd1535 0x2a6c2c585751ead)) (q (w 0x231a57ec6550a6e 0x24de0118305126e 0x16fc57e8b0f0d35 0x16c432e82bd1176) (w 0x8c46086950d22 0x24dc34b83050c22 0x20fc31b8b051172 0x31cc5af8c590b16))))) (q (q (q (q (w 0x2c42011c0231046 0x33940ae86930c6e 0x1d2a49bc30501e2 0x8c449781b908f6) (w 0x2bbc52c896906ea 0xc1c349447b8b7e 0x3dc0ae8ce5035a 0x11ec4138135035b)) (q (w 0x282c4168305126e 0x115c35c86cf1066 0xc1e41284e70046 0x8a23dcb5915cd) (w 0x2bbe2738a598d9e 0x6444bb8b3710d9 0x2c1615c883495fb 0x2aea587c6b911a9))) (q (q (w 0x24da588c07506b2 0x1c444e4b3795de 0x353603889e699cb 0x24b24dcc9b909e1) (w 0x3e9e2e08f9f86e6 0x4d4185c0f70615 0x5d43e58fa711c2 0x3ea63f7840709ea)) (q (w 0x64452b830b109d 0x19dc573847b0b1e 0x2cb436e4a5791de 0xbc47b687430362) (w 0x162c2c8827d0d26 0x38245a6862b15fa 0x213c47081910a16 0x21a456f82b30296)))) (q (q (q (w 0x118402780f901f6 0xe6421a849708be 0xc144dc8fa914ae 0x2cdc33b8b630fde) (w 0x1ae45778c95060e 0x148224bc4e70046 0xd640c98b871656 0x13c40ba84191882)) (q (w 0x106664a8ae709e6 0x52c46d8d7f1f3d 0x34c40ba87c50616 0xf0c5a645918fd2) (w 0x212446d81910ab6 0x5d43e2830b0296 0x2cdc3f483071af2 0x167c4c9430b95de))) (q (q (w 0x142c5a6853f0c56 0x52c42488db0322 0x260411a88630566 0x10d4332896519f6) (w 0x1fa42c8830b0832 0x1ae41838b370cee 0x125c5b084e70046 0xc140d6430b95de)) (q (w 0x16fc5518bf0835b 0xc140d6814b0fc6 0x3845a844198d72 0x2fc44218e1f10a6) (w 0x2d840a583051bbe 0x13c44f68753035a 0x325433b8ae70e5e 0xc2c20c8b610d72))))))) (q (q (q (q (q (q (w 0xc1c5778b37092e 0x1dea2c8c4e70046 0x94412986670dce 0x13c42ff86990956) (w 0x19dc2c884070b8a 0xc2c24b8b61060e 0x387c66f8348880f 0x32540a58a33060a)) (q (w 0x10d42308cfb16c2 0x1ae40d686651482 0x2cdc24b830b0832 0x139c011830715de) (w 0x13c07d8f6e8693 0x146c312898108c2 0x11ec1e08193175a 0x10342c784f10bf2))) (q (q (w 0x10641a48407072e 0x19dc24b8b610616 0x139c0118307166e 0x3e8a185caef192a) (w 0x302467d8af3036a 0x23540a588c90b7e 0x233c35c8305035a 0x2cdc64a830b1196)) (q (w 0x139c011830715de 0xc2e04f8d2e8297 0x30bc3e585a10f22 0x64423d886915be) (w 0xc140d685b5109e 0x1ae444787ef11de 0x12d425b84af0cee 0xc1c5778b370962)))) (q (q (q (w 0x19dc0a584b716c6 0x12dc58784e70046 0x52e27380230296 0x2972183cb6111dd) (w 0x18a44bb434981e2 0x106606e881c880f 0x12dc698447b8b16 0x25a4118892e892f)) (q (w 0x282c4f444ab9812 0x1b3c41684570d72 0x173a2c8c4e70046 0xd722cfc699046a) (w 0x103c4d7838d00ea 0x17440f78ad89373 0x1e6c4dc836d1cfe 0x15f4397873f0ea6))) (q (q (w 0x22922e8c40f1ad6 0x2cfc2e849b98d72 0x2d8c4c189b88ba3 0xae45ab49e98cee) (w 0x2c3e7a5813494af 0x103c47f88db14ae 0x2d84698877f086a 0x2bbc27a84f313d2)) (q (w 0x19dc64a84e70046 0x22645b981349657 0x227c5208d5d165b 0x34c43bf86651656) (w 0x13cc27a89e916c2 0x8c5778677192a 0x12dc4dc477f89ce 0x12c45b185d11373))))) (q (q (q (q (w 0x19dc3bf84b7096a 0x52c28884e70046 0xae443445d18b22 0x1ae44f4c7ef0eff) (w 0x103427b83c1175a 0x19dc6bc84b716c6 0x8c2e88d791372 0x295a2c8c59109ce)) (q (w 0xb1458245d18cee 0x1b8c3868176858b 0x39d455d8a6f00ea 0x10d421b8ae70782) (w 0xb6c31549b98cea 0x1c243b887470622 0x1dc608e81770e16 0x14cc29a850f0ae9))) (q (q (w 0x77c1aa858b0316 0x95403d8a910c02 0x395c15082c494af 0x5dc4a7870b0e52) (w 0x171c12981d700ea 0xf042fc86011576 0xdbc33a8ae7078a 0xf9c4dc846108be)) (q (w 0x1ae4183840f09e2 0x1dc2537c677023a 0x19944b28cfb046a 0x2dc44dc8a5714de) (w 0x103c278877f07ce 0x195433b83070ba2 0x4742c8814b0a22 0x8c36786b91286)))) (q (q (q (w 0x370403245d189ce 0x29403f81051bda 0x39c7528791063e 0x1f2c18280f10b42) (w 0x13b45b1881514ae 0x1b3c2e884af096e 0x8c32a86770d72 0x250c2c8814b09ce)) (q (w 0x1cbc384817680ff 0x1746371870c81cf 0xdb42198c450721 0x2c3c46d477191fe) (w 0x1fa425b807d0ee2 0x123c33b882d16c6 0x1b3c22b865500fe 0x20623b8c4e70046))) (q (q (w 0x382441381350566 0x1dfe22b87d11416 0x2384537c0f70269 0x115c3f78e09115e) (w 0x2ebc2264a9189ce 0x26e620784331372 0x11542a985250d25 0x3dc2de86310c6e)) (q (w 0x143c09a8af315d6 0x3322575c7e3060a 0x29bc2ba88f101ee 0x2eb44578355089a) (w 0x26e422f836715d6 0x13c454883e716e2 0x103c3678677060e 0x123c01186b90efe)))))) (q (q (q (q (q (w 0x26e627384570caa 0x26c422e8f85115d 0x26e425b87ef00fa 0x8c35c87710efe) (w 0x195403f85910296 0x2a4a03fc4e708ae 0x52e2df890319f6 0x52a2c8c07f1ab9)) (q (w 0x52e25b8a410c42 0x16fc0a5840d15e5 0x227c1828b2d096e 0x1ae4435889b114a) (w 0x1fc27380230d9e 0x1141a6407f8b22 0x189474a84648297 0x1fa2c8c8ff06da))) (q (q (w 0x10241d147718592 0x22be2df8cfa8eff 0x10d4390833f0ed5 0x2d8447f85910c42) (w 0x240e1b48d388b23 0x26e62be8d4911ad 0x29be2bd857d1c75 0x2a8439f82331825)) (q (w 0xd724dcc9b91a92 0x2a461c9838d004a 0x2a4e54887571b51 0x2bae07080df0dd9) (w 0x251a577c2b700fd 0x2cae03f8b0f839e 0x2cb631284590a81 0x73c434859110a9)))) (q (q (q (w 0x1fc15b8d79192a 0x2bbc42e4591987a 0x16462c88771026a 0x217a59bc5bd1a8d) (w 0x30f47c14b5195ee 0x164425b807f16e7 0x2cb466985448b23 0x1644161807e965b)) (q (w 0x304e0868f7a8b23 0x4d442e85bf15e5 0x3c3c1ff82c316ae 0x20404f892b017e) (w 0x21a43d284b71602 0x30f42d085b504e6 0x19dc3fc83050f66 0x16440ba877100fe))) (q (q (w 0x1f8a03fcaef1656 0x27143e94591826a 0x1b3c4fd87d10fc2 0x1b3c308893d0ee3) (w 0x47432a82ce927b 0x10747ac493d927a 0x34dc1a082470c36 0xbfc1f282630cd6)) (q (w 0x1b3c308893d05f2 0xf963668b5e85f3 0x19542b987f905f1 0x3cdc76b8c3e85f3) (w 0x18d4308c6950606 0x168c61086370cd6 0x24f652c86cd05f2 0x19ac31a86cd0c21))))) (q (q (q (q (w 0x18462d18c210c6e 0x1b3434a82ff1279 0xbe652c82f90b46 0x1dc249ec36d137d) (w 0x195478d47718c22 0x2f7437249fb8d9a 0x1a4433683190fea 0x27ec3668655060a)) (q (w 0x184417c8a590ee2 0xbe652c83e514b2 0x39ea18ccf5f1e6d 0x123c49e83551f2a) (w 0x22e428482b90fbe 0x115c42c8e131a8e 0x22542df88230caa 0x3a0403f80231cde))) (q (q (w 0x1fc45d88c100fe 0xf9632a82f90aea 0x209461e8e131065 0x12bc5b84611905a) (w 0xffc57c896c8d23 0x12bc6a385030a12 0x20cc372cb710b7e 0x20b436886111d4e)) (q (w 0xbe42ba8827103e 0x1f82308c3e50caa 0x3a43f787e91c26 0x1d8c42440e9987a) (w 0x213c34488d48ec7 0x2dc425785028d13 0x26cc1ff87630d12 0x3a61b68c3d01d2)))) (q (q (q (w 0x1f3406e88ed10a9 0x3a4400883b112e 0x374476885c81d3 0x202442188c90f9a) (w 0x18441f282f901d2 0xd54219844c81d3 0xffc257838d11fe 0xdb424585070a02)) (q (w 0x1fa437282368d13 0x3e42344cc3d0d12 0x32d42fc8f3f0b16 0x2f8c245850707fe) (w 0x229444f87db0b7e 0x2452344cc3d0d12 0x3acc73d46e59d0e 0x15fc28481b70746))) (q (q (w 0xeec1f38d470a8e 0x24f46a289b306aa 0x16fc67d8b3f06da 0x199c12985b68ec7) (w 0x290457084ab036a 0x33ac34a44ab9812 0x140c1ff85f90b16 0x1d8c44d84ab095e)) (q (w 0x47411b86e50b7e 0x3d5a11bcc3d0d12 0x16bc1e986950442 0x3d4c61f8e8b09f2) (w 0x1efa110c4d30992 0x140c1ff8a571f1e 0xc6c11088db1012 0x3a411b889910ba)))))))) (q (q (q (q (q (q (q (w 0xf9432a82f90aea 0x2d7c1f286d10c22 0x2032074c3e50da2 0x77c20581b7005a) (w 0x1f449e89b3145a 0x2732110c36d1a8a 0x44c1584237887a 0xf963678f5a85f3)) (q (w 0x12ae0748f411421 0x12aa27cc2b71069 0x384c43144ab8d9e 0x30f47c182b710aa) (w 0x16dc15b885a8b6f 0x2f02255c4ab01d2 0xdd423245b780e6 0x10dc6a8461181fa))) (q (q (w 0xdb46a28e0e8d13 0x1d8e65b88828dcb 0x17bc770825f1db9 0x30f416487ee84bf) (w 0x97e367825e8ee3 0x2162476cb0f01d1 0xe4a48ac07f056e 0x1cfc370840b00e6)) (q (w 0x1a6c11881b90e3e 0x351c2a3861f0afe 0x16fc1f38f1719f6 0x35145b987631efe) (w 0x245412f81cf06da 0x6e415b88548373 0x6e607484ab11da 0x217212fc2c309f1)))) (q (q (q (w 0x3a60dc80e9056e 0x27820dcc4d30a05 0x240c23243138626 0x6ee11981ba8957) (w 0x8a17cc1c905f1 0x3a403f82bd0d72 0x23b629582a88047 0x8e03f8e810045)) (q (w 0xaf408e86970ee1 0x1fc07482c3026a 0x30f415e40238046 0x1b445af80e900fe) (w 0x3c245b840238046 0x250445088dd11e6 0x1fe36586cf0cee 0x23cc074c30518bd))) (q (q (w 0x219447d8b3d16e2 0x12dc5b842bd8046 0xaec43188690ee3 0x8c03f82bd1296) (w 0x3e6446142bd987a 0x217215ec023057a 0xaf446e89038576 0x3bd445042bd8046)) (q (w 0x212a15ec023057a 0x8c15e89159e66 0x252e2048392857b 0x234447d8e1311e5) (w 0x122432b865a939b 0x20bc3d6882493c3 0x23424fdc6cd0046 0x28463668023138a))))) (q (q (q (q (w 0x284436689c51c29 0x23ea366c2bd13f6 0x8c4328d751c26 0x278401188d111e6) (w 0x1b2435b89cc938b 0x8c3668571138a 0x1eb42b846b7857a 0x195e36486571f12)) (q (w 0x8c35b88dd1192 0x195c44b46b7857a 0xaf401186b71142 0x1b2424484308caf) (w 0xaf432b884b0d6f 0x8c03f8b5f0046 0x3a601180e880ff 0x2d7c15ec9370269))) (q (q (w 0xaf2074c07f01d2 0x1b3c0d6c07f035a 0x286c73440e981d2 0xaf632286c70aca) (w 0x3a603f80e9035a 0x90c2a883f30bd1 0x1ab431b8f6d08fa 0x81a0d6c64d0d56)) (q (w 0x19c45d485530ba6 0x30942b486350cde 0xfce18e86c30baa 0x2bdc1a082e91611) (w 0x103c45e84cd0d8a 0x29bc126889b063a 0x22b447788e3159e 0x6445a0455190be)))) (q (q (q (w 0xfcc2af85d39196 0x235c329880b0aa2 0x17a642f88ad11de 0x195e471840f14dd) (w 0x1b36266865314e9 0x202c2a8856707e5 0x217c45688ef0ca6 0x103c44d455191ae)) (q (w 0x20a23d6c8e314de 0x21122a8c5e90aa2 0x217c2a885e98566 0x232e08b89248aa3) (w 0x24962bf857d0a81 0x18ac09480cd15ad 0x16041498299031e 0xa4e03e887b0afe))) (q (q (w 0x13bc1a086c314dd 0x243b4862a926f 0x4b44f380df052a 0xa4c0ef824d126e) (w 0xc7415b882900fa 0x1a0c174887b0742 0x15041b8857b0b02 0x39f444d857f0afa)) (q (w 0x154442f88ef11d6 0x2d42149c85f0bd2 0x23bc3f2829309c2 0x11fc2394293915a) (w 0x217c36688bc8aa3 0x11b423888ca8aff 0x154621d855088e3 0x217c266865308e2)))))) (q (q (q (q (q (w 0x22b414988bd0afe 0x13844b9429391de 0x22b442f88ef0526 0xc1c25789728527) (w 0x2aba238c85f0d2e 0x1b64281457f8bae 0x217c45f88ac8b03 0x2db22f4c8ad099e)) (q (w 0xd5450186cd81ba 0xc1c4d9839109da 0x20a45da807d0d2e 0x12bc08b889b056e) (w 0x1f9434b8653060e 0x22b423885e9117a 0x13fa149c85f0526 0x134c7c944718992))) (q (q (w 0x1da6284852e8bd3 0x30a243dc3c30b39 0x81a45fcc1107b2 0x137c1c348cb84e2) (w 0x18cc539447988f2 0x2f841c949378c5a 0x3e409449c58256 0x61c0c48640939b)) (q (w 0x279e03182b093c3 0x27ee7548b77040d 0x16ae2d583030d29 0x200a508c4c71ce5) (w 0x9341964a1b8046 0x29663688c58865b 0xce461f8eb90ae9 0x1a2c79b896d0576)))) (q (q (q (w 0x18d415b8ecf0606 0xc0e31b86d10566 0x3cac1a0832d0f8d 0x23ec45088f31d52) (w 0x2efc66785b111ba 0x19a401183030d2a 0x296436882b3026a 0xacc09a807e8607)) (q (w 0x204203fc2b70606 0x1fe03f80230576 0xc1469f8d2b076d 0x1b44401847f1be2) (w 0x1b4423f84308607 0x22a475a87cc865b 0x1b44196883d1042 0x27d411581de865b))) (q (q (w 0xcb2345c19100fa 0x3b3c03f82b30606 0x15446ce8cb2865b 0x11fc6f98f530996) (w 0x1ee23e6c6530876 0x22c41ff841f14ae 0x20844498ebd0a06 0x3b3c3e682bb09a6)) (q (w 0x18dc18c496d8da2 0x16bc34686950c6a 0x1f344b68c3f1756 0x1b441598303065a) (w 0x1fe15b807f1d9e 0x28fa181c90f1ed9 0xcb6287855d030a 0x1a364e9898b103d))))) (q (q (q (q (w 0xe1a03fc2b900fd 0x37c23e6c3e9002e 0x5c00d83b7069a 0x31f24b6c4251ae6) (w 0x13142804a3f8996 0x12e42e2869e94b3 0x464088834c94df 0x16542c68d8c8223)) (q (w 0x143c2b08552955f 0x18c6de4acf8c8a 0x30fc2264ae19cb2 0x2bce1768f6695df) (w 0x1512587c4a30745 0x2da409580490096 0x2cae07b8c488093 0x2cf61a7835108e5))) (q (q (w 0x141a5a0c4bd1b45 0x295a4b6ca3f12da 0x10345654a3f8826 0x2d462b085309597) (w 0x3a3a5abce010bf1 0x20f226ec4dd09ae 0x10ec4f04b698046 0x190c35989e293c3)) (q (w 0xdb45c9854693c7 0x278633489e096e7 0x6240c280151a41 0x10d4249845e96ef) (w 0xef61e083bc9727 0x2ed62c685f71521 0x12fa5dfc3c51b45 0x19bc68e49339266)))) (q (q (q (w 0x6240c1852e9783 0x42c23c897297c3 0x42e241843b0ca6 0x278223ccc111815) (w 0x168c29949738c96 0x1bfa4f0c1890306 0xfec68b4be387ba 0xfee0b8864b07ea)) (q (w 0xe1a164c2c90f9d 0xae43d24c0b87d2 0x5400780191823 0x61c5ae4c218f9e) (w 0x2be42994b5d830a 0x2ddc2ae85770b7a 0xdb41aa88090ca2 0x1db44d88bad06ce))) (q (q (w 0x17bc15c82b70f52 0x103c0c481850306 0x5400c800f1006 0x119257ccb5d0576) (w 0xc6c57c4b5d86d2 0x5400780190f4a 0x4945438b6c95f3 0xbf45f24a8781ba)) (q (w 0x1b2c1828d3e96ef 0x162c61f853297cb 0x2f02614c5f90bc2 0x30a21d7c3af0752) (w 0x2f060c481830b7a 0x150e2a18c0d0a81 0x20025f3c4a317cd 0xaec3d24af995f2))))))) (q (q (q (q (q (q (w 0x5400c800f181b 0x1af42448f029853 0x60c0c38b76988b 0x10d425d8d0696ef) (w 0x38406f84a70dd2 0x8c45594c5f8f02 0x7741c88ab119f6 0x2eb403e85f70be2)) (q (w 0xb8c3b682b90f52 0x164c40581ff0bde 0x60c299878b06aa 0x20543d2858b0312) (w 0x30a444480231026 0xb8e00a8019001e 0xb8c63ec2b70ae9 0x201c2c58be10f4a))) (q (q (w 0x197c2f78a670d06 0x22240118813102a 0x5400c800f1852 0x296c1288e2e85c7) (w 0x4ac094829903be 0x2ddc3ec8af91016 0x3e9400c800f002a 0xadc07c87a90eda)) (q (w 0xc6c32882b10572 0xbac1768185030e 0x204c5bb87d905c6 0x3c61488890046) (w 0x543d280150032 0x32ce404800f0032 0x8c42a3836d1001 0x36ac53f88471ae2)))) (q (q (q (w 0xbb41758cb30b7e 0x1fec40a865f05c6 0x204c5bb87d91016 0x3c61488890046) (w 0x28ea171c0150032 0x381411089b30bea 0x3d0466c876d01f2 0x61c610836d0f4a)) (q (w 0x2ddc3ec87fb030a 0x30a444480231026 0xb8c0078019002a 0x202e78e83848ff7) (w 0x163440383af1781 0x222401188130bf2 0x202c2ae85bd1852 0x202432484570d8a))) (q (q (w 0x2be4402878b0ff6 0xb8c00c8015001e 0x32a20c4c1850312 0xb8c362818907fe) (w 0x24ea0c4caf9100a 0x11fc2d442e388fe 0x1f5c7868682875f 0xc6c15845a98b16)) (q (w 0x1e943fdc653022e 0x6243cf8185030e 0x62600a8019001e 0x1e9257cc117152d) (w 0xd3c5bbc47d022e 0x30a60c48bc186a2 0x121e243810912c5 0x11f425789830f15))))) (q (q (q (q (w 0x258e0c48351069e 0x270a659c5930d01 0x1e924e1c4830312 0x6243c64cb58ca6) (w 0x4a4543812a8f1b 0x39343ae837a996f 0x14cc1ae858b0ea6 0xf04797818b005a)) (q (w 0x1f644b184f1023e 0x13c23e82b3095e 0xd343c3835301f2 0x62422b8351069e) (w 0x103c3d4807d0a22 0x2aec65b87a50f16 0x1f465a840f1362 0x258e4e187a90f16))) (q (q (w 0x32de06e847f08a1 0x4a407c84cf08f9 0x1f44b18d95196e 0xd342b1878b0eda) (w 0xecc1d68351069e 0x270c3d48189074e 0x17aa4b1c537196a 0x90e2ac85530486)) (q (w 0x15da4e1c48108a1 0x32d412189630576 0x6241a783ad0d2e 0x1e9415b85ef06a6) (w 0x32de240844c92c7 0xd3c53184af16ed 0x16fc65a818906a2 0x1e92664c9630f4e)))) (q (q (q (w 0x33243c78ccf80fe 0x62465a8bc09993 0x2b0c12985fe9783 0x1d243a7876d0e52) (w 0xd0c3c3892f056e 0x1e9452086650b7e 0x3024520823105ba 0x33246ca8bc1095e)) (q (w 0x6241d383ad0766 0x2e0a16ec9630f4e 0x29452948399072 0x157415587a4925f) (w 0x19743d385bd0c82 0x12bc34e89690d3e 0x32d41a8834f06a6 0x32d4614818905ba))) (q (q (w 0xaac27087908557 0x6241a8834f16ee 0xaae15587910c96 0x180216ec09102a9) (w 0x207234fc41504aa 0x65474b49638b1a 0x1e925bbca2105da 0x16e429942b5856a)) (q (w 0x85454745b98352 0x2f062468cc6951f 0xd441a684890899 0x19642264c098312) (w 0x1dc43d386450486 0xd341a985ef0f22 0xaac5d58351069e 0xe9c1d68c091b2a)))))) (q (q (q (q (q (w 0x30a63c681890766 0x1db415a84190fb1 0xd441a684530596 0x1ea220cc58d0312) (w 0xdb45e08cb59362 0x2e0c4c785610f4e 0xd4c2f786770832 0x30246ca8351069a)) (q (w 0x1db43c682ab1756 0xecc1d683a70596 0xb0465a44198312 0xca44f18201051e) (w 0x19042b087a706da 0x1e3c07486691cf6 0x365461486430832 0xad4165876d1812))) (q (q (w 0xd441a683530bde 0xe9c1d682ab1756 0xad63c681890766 0xd441a6848f0899) (w 0xb0615a81890556 0x1db4194c2b70f49 0x1a0c0c588388833 0x351a41cc2a114ce)) (q (w 0x2a3c1a0498f8b7e 0x1b1418e85b90602 0x114c06e89631706 0x17bc3d282b30fb2) (w 0x1e3c1a8834d06a6 0xeb41558bab0046 0x22240c483b3074e 0x10640e782c1056a)))) (q (q (q (w 0x24427d80c093c7 0x28fc547801d0682 0x2e0c174831b0b72 0x3dc3ec89631072) (w 0x17bc226845301ba 0x1e3c1a8834d06a6 0xeb41558bab0046 0x73c0c483b3074e)) (q (w 0xb043c682b51112 0x197c20c81cf010e 0x8c3c789e30f22 0xaac5d582b51112) (w 0x6241d983a7075a 0x161c22f42ab8f4a 0x12c427842b5886a 0xd3409942c1881e))) (q (q (w 0x4ce155818906a2 0x186c30c89590b75 0x16e631084628557 0xeae09583ab0259) (w 0x141a310c66f19f1 0x15623c6c6d90852 0x20e62af850f1dee 0x25da4acc0df0dc1)) (q (w 0x109457a497f92fe 0x1ac37249e3883e 0x3e44f846e580e6 0x302625284f69783) (w 0xdf42bf4c298812 0x23ec15d88688aff 0x3041f780b8996b 0x15ac2d2852c998f))))) (q (q (q (q (w 0x337e26c8cc49993 0x270a5fac10f17e9 0x270e21d8041007a 0x17aa675c4df187d) (w 0x127457a4d0783f2 0x148c1af837f0c82 0x10ec2268c89189a 0x2b7c6684af58ca6)) (q (w 0x21a408c80631a2f 0x8745558d1680c7 0x46401e81a9042a 0x306c3e582b710d2) (w 0x194c031847d095e 0x11fc46388690232 0x21a421d879115ea 0x213c14f827b007a))) (q (q (w 0x3b43f7818b01ba 0x18e07888a501ee 0x10ec0318483089d 0x154c1fb847295eb) (w 0x260c47b4d178c9e 0x17bc5cb86169a3b 0x34be3e584211a43 0x365a698c0631299)) (q (w 0x100420484910186 0x2f343c8806b00e6 0xdf41c18391071a 0x23bc327847d06ce) (w 0x34de0208355111e 0x34844b58249017d 0x103c41988f704ee 0xe34033807d07fe)))) (q (q (q (w 0x2dfc3e583670722 0x194c434496b918e 0x14ac1aa896b08fa 0x11fc463835f1a6e) (w 0x229457a87ef1a62 0xa6c427496b8876 0xa8e320827b0546 0xc14349866b19d5)) (q (w 0xfdc6974ceb8a56 0x348426c8bcc9a43 0xb0c15b82e49a5f 0x103c5d6883302b2) (w 0x14ac2918d2f11ee 0xb0e463835516fe 0x49417e82a1109d 0xba447b8d1d1576))) (q (q (w 0x2f3424e82a285cb 0xb0c17482e51a42 0x25ac257846919d6 0x229421d818b16fe) (w 0x231c57a87ef00c6 0xd7c291835508fe 0x36a151cd310a56 0x13409542c38c72)) (q (w 0xa8c5b642e580d6 0x14a45b642a380c6 0x21a2031c0630546 0x2faa031c063022e) (w 0xdf452442a39e7a 0x2c740d744698c9e 0x2db2031c0631066 0xadc0318041007a))))))))) (q (q (q (q (q (q (q (q (w 0x143c43f404190d2 0x148e01e815c80c7 0x1a0a294cc130072 0x1bb4295ce9919aa) (w 0xf7415b88331c66 0x18a413f891b08c6 0x62c447829b0c46 0x3e445b802311fa)) (q (w 0xacc29482e9109e 0x21fe020801f196a 0x118c6e983dd0a55 0x18a413f891b01c2) (w 0x14ae14d82a10c46 0x86c43f82b70351 0x14aa294c2b30a52 0x6c447081db0242))) (q (q (w 0x114c31882b113f6 0x3aa4673827b01ba 0x86c17a829b0542 0x213c447881505d2) (w 0x20cc0c5802311fa 0x335c29181a88437 0x1b6452d88f68a47 0x342c4638adf0682)) (q (w 0x278c272452b9066 0x5a405e849f07d6 0x1f2c56f809f02e2 0xf407687910a56) (w 0x148c10a815d01ba 0x62c15b8cd70436 0x32d429482b3116e 0x10fc5f640418082)))) (q (q (q (w 0x86e21e844e842b 0x1064f4804110d1 0x10c224fc3bb06b9 0x1b4452c8d2b1ea6) (w 0x13962628cc48863 0x30fa291c50f16a1 0x1b544d4452989b2 0x18c630f867a8a57)) (q (w 0x82610582090541 0x143c6c9854d159d 0x19ee1af84548a9b 0x21fe212841f1d1d) (w 0x311c55f84d715dd 0x120442686b30c86 0x21343fa8c7b0876 0x19a4240843b1b4a))) (q (q (w 0x20d2447c84d0d66 0x223c41e80e9057e 0x2afc7c3488f909a 0x22342d78327188e) (w 0x195444788350e46 0x1acc32186970fea 0x199452046b3909a 0x1d7c3b0873f17a6)) (q (w 0x212436382a48e47 0x3a4359884f0ee2 0x4d2152c83b109a 0x21341528843059a) (w 0x109c5fc42a58596 0x22362138f428d8f 0x2cf2447c37d17d1 0x25ae5f98115021e))))) (q (q (q (q (w 0x113401f8c0718e5 0x278e36584810876 0x11344d4852518e5 0x213436584810876) (w 0x20f44f182a5107a 0x3a3a152c84d054a 0x20fa292c41d0846 0x144442682a50d6e)) (q (w 0xebe36483ae8d6f 0x21245b884af0a01 0x213c41e84891846 0x2134364883b0d66) (w 0x1adc42082a5107e 0x1acc24284308d67 0x10c6152883f109a 0x12146428a2b075d))) (q (q (w 0x10c44218135107a 0xa9441f82cd0d92 0x133c62942a5909a 0x10c61ff8504875f) (w 0x2a7a1d7c485075d 0x121642088431242 0x1ec2282cd471075 0x10a441d86b39b6e)) (q (w 0x16f429f89a707fe 0x205c78084850a0a 0x2104285845716d2 0x162c15a44859086) (w 0xffc37186130ed6 0x26cc28f85bd0b92 0x24846a28c051a92 0x20dc24587d31076)))) (q (q (q (w 0x1214421850b108a 0x210c40b88411426 0x121622b8b69109a 0x212428fc58d17e1) (w 0x210c40b8841090a 0x121622b8b69109a 0x88235bcccd0bf1 0x1f4c41d8921176a)) (q (w 0x140442188370916 0x12f43b587570d6e 0x211c53f8cfb095e 0x211441b88491466) (w 0x2da442688430cbe 0x248435946b788ae 0x1ace1ff84291076 0x3d3428485bd0a09))) (q (q (w 0x140a282c61d0c26 0x1acc28285a51232 0x205c24285110d6e 0x13e4799884b1086) (w 0x1416209883a890b 0x9445da87750621 0x144441d89210442 0x1d3c3b587571562)) (q (w 0x33ec53f84bd0746 0x197c4218847108a 0x20dc22b8b69109a 0x88458287d28443) (w 0x13e440b851f1082 0x121436c88491466 0x210c22b8b69109a 0xe42110cf331096)))))) (q (q (q (q (q (w 0x98c2f6448586e2 0x71c59d46138c26 0x5ca364ca530d6f 0xd023bac6431506) (w 0x1384122491994a6 0x27a63308c40934f 0x27ee36a856b0cb5 0x1802309c6130c39)) (q (w 0x103c2fc4a3384a6 0x150e39185429493 0x294c18085d9047d 0x1c8e09f816e847f) (w 0x1902541c13f1d1d 0x34406a8477093a 0x143c327843b089e 0x15fe327857e81ab))) (q (q (w 0x2b3e61f85a51cf1 0x128257ac1750259 0x30fc26c81490586 0x114a0a4c43b0896) (w 0x80414742c381da 0x157462686410bd6 0x32241c1849d09ba 0xea4327843b1922)) (q (w 0x112c01f87d88897 0x2bbc287843b01aa 0x193c21d888f0876 0x195408b82ce8897) (w 0x341c79b449d8906 0x2f455583c90aba 0x36c451644dd8a1e 0x27c26e824d19ba)))) (q (q (q (w 0x114c07680f50fb2 0x137c2708e8f0126 0xd5424e847d09b2 0x26c455d87b106ce) (w 0x195440b807d14ae 0x1f4c287864f0876 0x20fc41d840f0906 0x1276424844b08fe)) (q (w 0x6fc1fb84e10bd5 0x193c23385590aa6 0x3a3a233c5630a1e 0x2a4414683b912fa) (w 0x1b742aa875303c2 0x17e4039806b0b7a 0x103c28888370726 0x6741b380c31092))) (q (q (w 0x524296858b195e 0x10ec327847d06fa 0x11fc41f8467021e 0x1f6441d84830fa6) (w 0x143c2258da71f1a 0x5220f0c49d0ac6 0x15fc1618149821e 0x369c7c687d90876)) (q (w 0x112e28781e10abe 0x112c06a8c3f0585 0x3e343ec843b0afe 0x143c0f0855f1b4e) (w 0x5260a480d48587 0x6a42d285311d1e 0x157c2bf850f076a 0x3600682c303c2))))) (q (q (q (q (w 0x169c2968149187d 0x157c2bf850f001a 0xf4229400d83c2 0x14c42d38e2a8293) (w 0xed62af850f1cf2 0xe0c54681c91069 0x10ec1da83630fb2 0x360f082c3001a)) (q (w 0x11f20f0c10f0fb1 0x1b8a161c1170ca6 0x2714225c07300d6 0x127608b816c88cf) (w 0x137672c8ae10709 0x1ac2447c64d1779 0x9c096497d9d9a 0x321a013c06f016a))) (q (q (w 0x2a42037c6470902 0x137c74740b58eae 0x31ec55f4ae189b2 0x192c7934abf8c96) (w 0x1ae455f4b3b8d72 0x2afe2e387308d73 0x1a722bfc55f0afd 0xf7c1c6459f8b3e)) (q (w 0xf7e25c84010d32 0xe341ca804b06f5 0x12e420084f0967b 0x1a047658a6296a3) (w 0x197c482897505a6 0x12640648d12979b 0x187436185ec97d3 0xeac5bf45ed8c2e)))) (q (q (q (w 0x20ec03c8045106e 0x4541918ae48c2f 0x2fb60ba87b109c2 0x20d25f8c38318dd) (w 0x1b3c7774bf3989a 0x9e436c89de9847 0x2f6e5ed847693bf 0x29fa623c4cd1271)) (q (w 0x3d40f44c4d895e 0x3144068834e83d3 0x782037c06f1916 0x51c56941e1822a) (w 0x2b4e13c80c0828f 0xc42629c6f10d35 0x1a7453182351cae 0x1d363b3874d0cbe))) (q (q (w 0x7a45f980571261 0xf3c5bf87b1129a 0x20ec2268355078e 0x327c3e9843b107e) (w 0x37c41e388e497e7 0x1b647804bf397e6 0x31ee4ce8e8e98df 0x45423a8ca506fe)) (q (w 0x253421d81e915c2 0xd9c5d8494d97e6 0x3a8c0b54bb1871a 0x45404f8b01037a) (w 0x29418f8170837b 0x1fd45b6895d14a6 0x2e24aec1e9129a 0x23c0ab827302be))))))) (q (q (q (q (q (q (w 0x6f40f4895d03c2 0x2dfc3d881bd8fea 0xe341b3839500ce 0x11fc41f8bad102e) (w 0x253441d8c9f0fa6 0x2a0c0b5495d96de 0x6f408a809f06fe 0x1e43d8895d03d2)) (q (w 0x327c3e9883b00ce 0x24473187d8837b 0x5c409d892b1602 0x267474780a702d6) (w 0x1ec423e82730c5a 0xe4c0ba80f906ce 0x1fd40de812d0252 0x327c3e9883b0876))) (q (q (w 0x6f64a6847f107e 0xd9c4aec2c31069 0x10ec0de88171366 0x6f641d8c9f0fa6) (w 0x2f7449580911735 0x11bc0b58171027a 0x19c05d446f814e 0x3e40f08129011e)) (q (w 0xc45fc88ca8177 0xdfc3ec88cb811e 0x5ac23e813b027a 0x1fd4053846f0176) (w 0x253464f87d30876 0x2ee05d816a9603 0x7a410380911e09 0x19cc05d809f014a)))) (q (q (q (w 0x2c04747813f133a 0x327c3e9843b0fea 0x1ec4207884907fe 0x11fc41f81bd0822) (w 0x3a3a05dc94d1076 0x9cc0478f05198e 0x2ec0f0808301ba 0x245e0ba8916837b)) (q (w 0x245c3d881bd059d 0x10ec07c846d0586 0x20fc41d8c9f0fa6 0x6f64a6848108fe) (w 0x5c40b680a71505 0x244180815c9507 0x2c063fa8a831256 0x6f441d89170f62))) (q (q (w 0x253423f883f01ba 0x2fce05d8c9f0fa6 0x2dfc1c9804f0755 0xc3c5ea4c878822) (w 0xe4c3798a830802 0x20dc000804f01ca 0x2a0e0628121108a 0x11f4316846f18f5)) (q (w 0xe4455d83671092 0x321c3d88a830756 0x2fcc090811f1c4e 0x1fd441b80bb037a) (w 0x20ec64f87d30876 0x2ee4a6847f107e 0x1f640dec36116d9 0x1f4a1d5c1570276))))) (q (q (q (q (w 0xeaa237cc9f025a 0x2ec1c181e90126 0x5ac09e8ac08757 0xe1c02e80570172) (w 0x25343fa846d0756 0x2ee05d8093074a 0x2ee05d843b12b9 0x11bc06e8b6f16fd)) (q (w 0x2ec3d8817500f2 0x20fc41d8c9f0fa6 0x2db205dc94d08fe 0x5ae1aa838b1652) (w 0x5741d5cbf914a5 0x11be3fa81e90126 0x11bc541c09f0179 0x11be049842704f2))) (q (q (w 0x5940f48a5302b1 0x2ca63fa809f014a 0x9845608a53138d 0x1b6c7b68692938f) (w 0xd040408aab059e 0x56c0ae816703d2 0x1fd44e38b290172 0x2104006884282cf)) (q (w 0x213432f8a6714fe 0xf240b382e9060a 0x212459489c7017a 0x1ec4570809308de) (w 0x2ec257846b1836 0x11fc425883b107e 0x1fd434b894d0902 0x2db205dcc9f0fa6)))) (q (q (q (w 0x2943ec80b9006e 0x5740ab8a530276 0x213a0b3c1e90fea 0x59a235c0bb05c6) (w 0x213c5f687f5138e 0x1f4c235883f0176 0x7845804167993e 0x13840b38093011e)) (q (w 0x11ac41f8bed03d2 0x2ec4278c9f0fa6 0x11ac41f81750f62 0x1ac20b3cc9f0fa6) (w 0x103c2c683231a4a 0x1daa0f0c6c31092 0x111474783d508ce 0x10ec42288370186))) (q (q (w 0x213c3258c9f0fa6 0x3a3a222c83b0176 0x8dc4c18a2307aa 0x119e4278845106e) (w 0x2102237c36316d9 0x11143ec846f03c2 0x24fc3618849081e 0x30f442681670c96)) (q (w 0x11ac41f80bb109e 0x119a0f0c1e91076 0x176a0f4c0bb08ae 0xc8c0f488490d86) (w 0x20ec235883f02ce 0x2ec427866f1d1e 0x27c440b41e183c2 0x327c3e980f909f2)))))) (q (q (q (q (q (w 0xffc56080be83d3 0x185c0a289c50f62 0x205c33784a100fa 0xdfc02b84f91d1e) (w 0x7840f4847d00ba 0x59c325843b0fea 0x2ec4278c9f0fa6 0x78641d846b107e)) (q (w 0x27143d883ff133d 0x13e440b807d0c2e 0x7a423e805d00ae 0x327c3e9864b0876) (w 0x26fa0f4c0bb109e 0x1f4c0b389b302d6 0x16b4135416b993e 0x310a135c6c3177a))) (q (q (w 0x1e4117899b07c6 0x260c1c986010bf2 0x9ac424840f0b1a 0x211441b816b102e) (w 0x2ec427864b0fea 0x2104235883f02ce 0x245464f87d3001a 0x9ae3618b6682d7)) (q (w 0x20ec1b3816b070d 0x7840f4895d074a 0x21340b3843b1076 0x20fc05d884f187a) (w 0x129425184e108d6 0x11ac41f8c3d109a 0x2f620b5c0bb109e 0x10ec240803f00de)))) (q (q (q (w 0x78611b8e8e80df 0x1daa0f4c1151931 0x3844ac44458896 0x13e61eb88be88cf) (w 0x85e16f82170471 0x8e621a84371d59 0xb7e56083151c79 0x10bc2ae850f0aed)) (q (w 0x17d41b381dd0362 0x1f40e78bad0722 0xac44878168862b 0xf4a2edc289027a) (w 0x1a3409445f59cd6 0x1d4c15a872e8c2f 0xb429a849f0b16 0x368a346c3550316))) (q (q (w 0x24fe54588bf856a 0x146443d8c0f093d 0x26e24a6c02d0422 0x189474a49598a6e) (w 0x12a24aec46508be 0x4aa254c4ad0732 0x12b607d868909d6 0xaa2445c0231115)) (q (w 0x4cc3cc40ef81de 0x19441c18e428f33 0x6260c4880e933f 0xd74000802d1c51) (w 0x1cfc397871f0ea6 0x68c18482a8901f 0x26e63388a468613 0x340217cc65105f1))))) (q (q (q (q (w 0x188400b4ae18346 0xcbc75846218bc2 0x13ee1e984fb19b2 0x11f435286a10681) (w 0x290c27d848f0876 0x335c0e486510aba 0x33c4159850f0a66 0x190435182b089f7)) (q (w 0xf4c723808a8d47 0x6a454784fb0916 0x30fc2998f3919ae 0x143c67880170566) (w 0x13ee3cc81130392 0x81c193828905f1 0x15742f184fb0b66 0x5c0e4850f0ca2))) (q (q (w 0x14b2193c1890f32 0x1a962d984fb987e 0xa242a485e3040e 0x1b147b682b10d52) (w 0x1842878651063a 0xc9c0c481c9002e 0x31c461c4a438f32 0x123c15f8c3f0a46)) (q (w 0xc9c1c182b31486 0xc9e15c82bf8f32 0xf441e783cb0be9 0x290e31f844c8beb) (w 0x7243288c3f1996 0xc9e3cc8061064e 0x724328838118e9 0x13ec6498522951f)))) (q (q (q (w 0x2c062b0850f187e 0x1532594c2d31d91 0x334c496454d8ac2 0x128c67e4a9f953e) (w 0x2d9e6bc84f309ea 0x197430f8c830d61 0x2a2c1df8d1096df 0x8d45314bbd877a)) (q (w 0x5ba5ecc90517ab 0x27840c44bed827a 0x2fce3618c7893c3 0x51a2a6c5370a99) (w 0x19bc5084147851a 0x267621e899c851b 0xfea1f9c64d07e5 0x194419643fb89c6))) (q (q (w 0x284607a8de4865b 0x25aa607c37d1a2d 0xc6c24e496b8c9e 0x26e631a89b8893b) (w 0x1812594c57b1651 0x325451246058afa 0x30e606f8f80944b 0x182230bc11d0c2d)) (q (w 0x1f437243ef87de 0x12ae64a84aa8c13 0x28fa372cb610e99 0x514189474d839e) (w 0x31820a2c67314a6 0x381a189c6c10cde 0x140a51fc2e90b16 0x443cc4b618d8a)))))))) (q (q (q (q (q (q (w 0x2ade09b8ab69887 0x31867248e5b0c55 0x1e8c1d184bb0b3d 0x129c5454c719c9e) (w 0x31d6397877b1496 0x31e633084930d09 0x31ee20f84251e7d 0x294c641c09102b5)) (q (w 0x1402643c31f1256 0x194c42e4c91899e 0xff412385e69927 0x91e08a837f02e2) (w 0x179e20f84cb09fd 0x32ca64ac3dd1c35 0xf645314c998782 0x35dc2984caf87b6))) (q (q (w 0x33167488206996b 0x3312665c11919a1 0x1a4a662c63d0512 0x8c4184cd385f6) (w 0x8c411a854699ab 0xe4c24f839099af 0x33ae26d8f7499cf 0x26b22bcc57910cd)) (q (w 0x5d43e44cf18bc6 0x341e4858e4a99fb 0x25f25f5c38517d5 0x81a4bec66f027e) (w 0x17543ba4d118122 0x136c35546bb8d76 0x63c37647758cde 0x2d4e3618b529a2f)))) (q (q (q (w 0x347671383dd15d1 0x33960938ce50259 0x12c41d18ac31811 0x16ea3e1c7c3096a) (w 0x2f32112c22507a2 0x2f622ddc4b70946 0x26946294c09896e 0xc8c1354d218a16)) (q (w 0x192c3fa82449a4b 0x268c42480bb109e 0x59c05d884f09c2 0x1aba0b3c83b02d6) (w 0x5bc0b68a1700b2 0x4f417a8323126e 0x13d425784b7109e 0x20f43d8841502ea))) (q (q (w 0x9346c8883a80b3 0x3960728dc6882b 0x180456186ed0dea 0x21142c68be7170e) (w 0x62c2cb46af906e 0x103c6fe8bad0c02 0x1abc420850f1076 0x192435884af0d12)) (q (w 0x21343fa8671062e 0x245441e81fb16d2 0x339472286ec8b2f 0x18042778ac31b42) (w 0x12dc5258bcd0d12 0x213c2e385c50b76 0x205c20a85bd0b2e 0x2114168805904e6))))) (q (q (q (q (w 0x2da4426883d106e 0x1663e9824d122a 0x3f407d8e451671 0x205c3d889bd1a16) (w 0x1f4c02c89511582 0x93441e88370fea 0x1d0437e80fe80b3 0x2d241a484f90812)) (q (w 0x11943128435086e 0x47441b884511fe 0x1894596434986da 0x20d432e89f2882b) (w 0x10241c683c30d02 0x21143cd873f094a 0x12c425a84af106e 0x1ab22cbc4b7109e))) (q (q (w 0x12bc41a832f0d86 0x16ee42484b7109e 0x21041588cc5102d 0x151c6a481b1036a) (w 0x1fd411485bb0b7a 0x213c326836d1092 0x1b0c35545bb896e 0x16f42a381b11eda)) (q (w 0xcbc6a980f9095e 0x213c1b688350c9a 0x21847b646af896e 0x1abc2cb89f30872) (w 0x20d407c832f0b76 0x2da442688491aa6 0x12d4257836d08ae 0x252a2cbc4b7109e)))) (q (q (q (w 0x1e6c3ce873f0896 0x12d42588597082a 0xdb441b8845096e 0x2f3220ac7d31a8a) (w 0x257421c8a0309de 0xe4439087a10056 0x8cc3b587671882 0x150427c84090c12)) (q (w 0x297c312843519ea 0x211420a88ff08ca 0x21341b687d3106e 0x377220ac45716d2) (w 0x21145de85c90dca 0x115c5b4884d106e 0x18941b68541086a 0x112c57183928b2f))) (q (q (w 0x10e43cd879d0e7e 0x1b8438f8d4e8b77 0xe4c4d9802500d6 0x165c2dd83db08f2) (w 0x10dc21a8837108a 0xdb42a285410466 0x221428045978c4a 0x20fa357c6c11e02)) (q (w 0x2da403f86f582ce 0x20d442682a51096 0x19846868630854b 0x2ae450f86870326) (w 0x2e2421746318b1a 0x2dea37ec3670712 0x163459a88371b42 0x20ec501807d0256)))))) (q (q (q (q (q (w 0x347c41f471f854a 0x20f405d8167109e 0x1f409580f90e3e 0x11ac41f471f9076) (w 0x12b46dc486182ce 0x28cc2fe8369161a 0x1f420789b11622 0x16345f38837108a)) (q (w 0x218441e883b054a 0x287c4f48630895b 0x77439281ba910b 0x118402781230dd2) (w 0x22146d18495056a 0x307c300855707b6 0x163441b8845170e 0x20f41528689095a))) (q (q (w 0xb3a0ddc71f10c2 0x35a21edc341063a 0xf6c1748a670cba 0x19541edc6490d8a) (w 0x395c177471f922a 0x94c38f884f1616 0x21140dd824d04a2 0x20fc1528843039e)) (q (w 0x20ea0ddc7d3095a 0x155c64c81d7072a 0x2a2c25e8da316b2 0x161c41b88450cbe) (w 0x213a38fc2a50b1a 0x73c126871f07b6 0x218441e86551086 0x12b441f82a5122a)))) (q (q (q (w 0x24fa1edc1bb0fa6 0x28b42bb8d570dfa 0x19542f781cf0a22 0x18042ab8c1f0b7a) (w 0x368c31846fd8b1a 0x155c3b387a10dfa 0x161c1ed86011b9a 0x218441e84ad0376)) (q (w 0x163441b88450fa6 0x6ee15289151086 0x131c43f43db960a 0x12b624589071272) (w 0xdb455081d3135d 0x20fc64f883d1076 0x2d3428f884f095a 0x74e15283db0b1a))) (q (q (w 0x7462c681d1183d 0x1ec412a85050c01 0x74e152858d03a6 0xdb46a282b51b2d) (w 0x1b1435344ad9426 0x59c50f883f0cba 0x12b441e864b02d6 0x1f4c41b884506ae)) (q (w 0x147c4278b5503a6 0x16f42c68b4d0326 0xf6c15281d10b82 0x1b4c4d5416b9076) (w 0x74605d883c8327 0x2ec23f86af109d 0xc4c2928ca883a7 0xa960b588490d82))))) (q (q (w 0x284c54f85b71b05 0xa9442189211a8a 0x74c41e8837109e 0x36e2152c16b1092) (w 0x1bb463883990aae 0xd5c2ab839487b7 0x18ac2898a8a895b 0x4a425d80c71b46)) (q (w 0xf6c44e8689086e 0x26cc5d6836f06b2 0x1f42568c710cbe 0x14161b48b7887b7) (w 0x20fc3d88d3d109d 0x1dac2008405195e 0x20dc422845f086a 0x101622b8b69109a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,1805979735667294212),(6,8523427204578061262900),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(17,16979533911),(19,2951623180726640427013),(24,936845489248256133),(31,14497235077),(32,17047003262),(36,3800484196624749502471),(44,571992982322820156904193138740),(49,8560329707622524969126),(55,136904097587362),(63,16980385975),(68,92369178460297),(69,131956429430928),(87,571993285661066193087746924678),(90,14647165198473687015494),(93,118209580621876),(106,8523427206779501207699),(107,100067639189659),(113,108097937136992260),(114,683369197740752574924485353476),(115,262470492037476332791513939984),(116,139103523110999),(119,846776247694688403),(133,1035946124077375622),(136,7932987261437885997188),(153,80273342496881),(154,1139537711398584407),(161,8080619758073133826195),(162,986391135013683362),(163,118210050556051),(164,115461875605637),(165,887298196832813063),(176,122605681148044),(179,118209580376116),(181,810710062112079913),(185,9187550532977523703905),(189,170161456337575601869779096912309474443270),(190,68725651152941),(191,1819488887564034066),(192,218259904036963),(196,1966243),(201,1121531563320606945),(204,10773348923201055662084),(205,88255274414892394825711620),(212,810742502202318980),(213,1026919682631073957),(214,633902377990552206066352316566),(215,1026919682362613892),(220,140752589553871),(221,54407270201819560329773097),(222,118211258515589),(229,819750800968704134),(230,1035923583082487942),(232,98964570030132),(233,1085491219684294708),(240,1148531168368820276),(241,65799361937179488204363274760380432425),(242,32989308690452),(244,9076798001593970188423),(251,1806001728584532012),(254,68726724976693),(257,20771378196846996932004104412875571244),(259,102266259734690),(260,29140346839060),(263,4575269945379467411493),(266,118760410620051),(267,105016045478050),(268,140753394712749),(269,14698610836),(272,70126184053331279255101492),(273,572024230469533775),(274,138554371768461),(283,2089179),(284,153825243883983492761725020421144304754694),(287,5192920853160968421677525428994210),(289,628947897750361596845895565510),(290,1148553161084747938),(291,5152326320067807220812740979441799),(303,1384500),(306,8892168410377017901201),(309,1148550411634589886),(320,1751949738842415122),(326,1153061707440677047),(327,837769598330101906),(329,876630),(337,609136625549358428175966994583),(338,4563987857320658493771710156054553),(341,42540407629096465924258395416071340180),(342,88859811116179601865359365),(343,16949604221003732905445971806512021510),(346,563009333156831302),(350,1139547611097522263),(351,347127895785034441084821769657349552881796),(352,4169401060405856100425),(353,999917328870719671),(354,1253428),(356,11342733336),(366,846771848037433489),(367,797226204553945230),(369,17114603735),(370,328784215422476295),(371,1022421581635739802),(375,3910984495093021786156),(377,103915996954786),(379,17181941979),(380,1040435979809603719),(381,139100905914530),(385,75867696095160893629923471),(387,17046528094),(388,9335083925129450070164),(389,999903583162998919),(393,1148550411634614491),(394,337600986614808976073495692242798552358937),(395,140200551743650),(396,584376917884746612275928268968),(400,51683154124822),(403,42374010715946587046437488984683856004),(404,92918531539076),(406,71939609694265668510605484),(410,4685909891719736008721),(415,572024229798355023),(417,80273342496835),(418,123314603001751481291939888),(420,445704659355803338560525377588),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(429,1787970838340345860),(430,1459221259950268420),(434,125358017388676),(443,12027664488512367419398),(444,12027736546106405347334),(445,12027736550504854511622),(450,117661570228358),(451,126457663250566),(465,15053020595190753755202),(467,923326993851793540),(469,8892267496165218590860),(470,932334193106534532),(471,16711950551),(472,283753167957860360),(473,986377388634980484),(474,72846304058983238132465832),(475,119860593524899),(478,51132458672198),(493,95044101696332306823319950023238706569420090907107353),(495,4686022487208381456452),(496,38387453479846891496267846),(498,139104395984992),(499,572019280922140745),(503,63174011882691587900489890),(505,9408924972660920082594),(509,1148536116372553878),(514,539047315847272885276431202942609837834292),(515,454909196123938857),(522,3651210099003382009853211811848244),(523,16980590828),(524,80273342496808),(525,2271892347914856037619194541916176),(534,17614096554156082120614521895129235460),(535,1071984270166769830),(536,1153045214564909137),(540,13503584177088541343790),(546,2150158270771006149771421596925961),(549,14647043593583743614985),(563,14499438108649850052614),(564,8523409190731657134287),(565,123709488005172),(567,125908510998661),(568,123709756735696),(570,999917878962077846),(572,463924642991120452),(573,1067435032081506345),(578,463910898357043207),(579,123709488152729),(587,572010484829118496),(590,122060220588186),(591,1459221260285812740),(596,191323345518685),(597,279806489139381418888288976900),(598,563005483926495240),(608,311992929976338370547801489474),(622,9408924972111030304974),(626,9076811514592278274198),(636,56630687965263),(637,8707908163813708087502),(642,436896997912944648),(646,213861857525859),(650,37782953708079925550268453),(657,1121523316177797284),(658,8892344073304956895284),(660,1031446924644434117),(661,136905372795095),(673,1416251146015577966178854239552613400013504578),(678,1121527164602982526),(679,936845491127328910),(680,1108009218291196102),(685,463926291520200745),(692,9445881521099197178046),(700,138553566355580),(703,1085494519158989007),(704,132506252460240),(705,1148548761964495038),(706,2150158270771006118243477641109550),(707,68726725271643),(708,62129789599789),(712,9334863232799689334808),(715,245023411028396860820975313747141017894937),(718,13429734148748914294828),(719,110621398517234025747955790),(720,12617654405),(724,9298240007362243960954),(725,140754468872365),(730,1540243),(731,454903699236659205),(732,67625804152854),(733,1405099412452998438134860474997095350292127762),(743,13503521126143398363182),(744,1301576577401798660),(745,125351506649129),(749,74356538820644808399437968),(755,1013428677844263057),(756,123709555335313),(757,1144046262788145326),(758,596758434119235748101247860910),(762,8449626711986783191181),(766,4169450593401734242312),(770,33854018585804027250196524),(771,9408947495606993428642),(772,31133455808768452505837577),(776,463922444504342535),(777,633902075796053850299794325710),(778,981897982156013608),(779,756683903913345044),(784,631423777792034362898391646343),(811,131948576776265),(826,548888),(829,125908578574484),(836,51682885181459),(837,3726571094802340061209),(838,21194327346782121830172904196760181328192549175333),(839,119989097659022580941733892),(840,8227819876156455968841),(847,508966138030661649),(849,5172623587672160961353748361560214),(850,70126147164367627486863533),(854,1153061708313116862),(857,596756620472157318132227538985),(858,69825095983126),(859,8781690611216795689105),(860,9408979014206107541666),(861,77078208564476386293039201),(867,1085480221883375756),(868,71939609514113436407316625),(870,14430011413),(878,1751936540138848260),(879,122058542596243),(880,1769950938648330244),(881,1787965337157812228),(882,314474552378742799696000467005),(883,1751958533056086060),(884,1823994134176776196),(885,3318039),(886,1842008532686258180),(887,9224412492627606724791),(888,56631426015279),(889,3252501),(890,123159732191284),(891,3186967),(893,3252503),(895,262470492037476332793191841836),(896,3350807),(899,3318043),(903,3318049),(904,3350817),(906,3219749),(907,3252517),(909,3350821),(910,3186983),(912,3252519),(913,122060489080974),(915,3350823),(916,1769972931565568044),(917,1787960941393371154),(918,1783483730447679532),(919,14352044320389790793794),(920,1819512527466643500),(921,1842030525603495980),(926,3350833),(927,14499618272979467206722),(928,14794766178158820032578),(931,3187007),(934,74962256284648831390654481),(935,3350847),(936,68723436593188),(938,3219781),(939,3252549),(940,3318085),(942,3187015),(944,3252551),(945,131949919002691),(947,14942340130748496445506),(948,1062977070777532515),(949,14610298737421724516418),(950,756685010740740136),(951,224307217989731),(952,4685981958111478079561),(953,1499283),(954,1153061708849963198),(955,222108194734179),(956,3187055),(959,1010191112170163810792387452994),(960,3318109),(962,3318111),(963,80273342496875),(964,1026900988382969956),(965,80273342496840),(966,132506252411025),(967,1134987379439861884),(968,1143994578694602878),(972,131951194325124),(975,963850593599782998),(978,100065357119620),(979,1035908187637710950),(980,684627416702812184),(982,16107004001),(986,1008886589873487968),(993,1010196855158174857030407831584),(998,1035947775090065607),(1003,138554573168781),(1004,810728206269186100),(1011,454916893846347846),(1016,563012082607030308),(1019,131957302001805),(1021,118209782366374),(1022,12819284140),(1023,436900846270357521),(1029,1153045214027899014),(1030,30225949706249592599789572),(1031,17614339997544919352410457312552361992),(1038,486444288650321940),(1045,2535581007852477025574502607208514),(1052,72846304058976641062584484),(1059,563017031214809165),(1065,486444289657053225),(1078,454900949786730537),(1080,2150098844208105591415719610859524),(1082,2150098844208105591415721020260358),(1083,1117012568181407864),(1084,120409275154574),(1085,13429734148748914237484),(1086,52232104517700),(1088,70126220951341721758015622),(1092,1116972980930379896),(1093,68177841807427),(1094,77380587593332631518183569),(1095,9408924967160140628130),(1096,5192925804921273132636621099106478),(1102,15089828501747556081668),(1111,572019281995980887),(1119,20771378196848810874185394762438721602),(1125,72845455315074671814230149),(1126,8275532637455916043283586448203842),(1132,508946893221715985),(1138,15101255888),(1140,1116994974048518160),(1142,71637304308265030409142420),(1144,15369699461),(1151,463922444504809545),(1152,436896998114320454),(1153,16711991398),(1154,69827377741886),(1156,108313439240333),(1157,463922444504735766),(1158,563003286044123168),(1159,113260906021007),(1160,1071984270166614182),(1161,572024230469492798),(1163,436889297707253777),(1164,1153025970024071330),(1165,51682885394454),(1166,563000534983155732),(1167,16846094484),(1168,1035926876180766772),(1169,140754603188460),(1170,7181492294),(1171,17114521753),(1172,141303955292256),(1173,12819202210),(1174,60480052568134),(1175,103914721648783),(1176,936828446482432135),(1177,262472306053458114634320543810),(1178,977373488384573480),(1179,135802438254779),(1180,140202833854680),(1181,17114603736),(1182,3800421132488487018521),(1184,141295700902008),(1185,1253416),(1186,10200875032),(1187,327704),(1188,9076811512942943682583),(1190,504463087085592613),(1191,108099036849946628),(1193,1153060609002873020),(1194,140202631938190),(1195,454903698095767557),(1196,20937612818534210775861838628795260994),(1197,16980517069),(1199,8412399913481976782872),(1200,34155954870289455863111705),(1201,4612194980714175078420),(1202,69825498669118),(1203,1153061707440652496),(1204,572019281996005438),(1205,8523395679932774629508),(1206,9445746395516713492625),(1207,140202833264782),(1208,563012082607030332),(1209,140204712845475),(1210,69827377725500),(1211,454896551270432809),(1212,9371954918370892693659),(1213,76775054650753708889129102),(1214,77078097879507244292989118),(1215,4612140932571314167849),(1216,572010484829143110),(1217,508960090515644448),(1218,14497120277),(1219,2271904730338006202848682145497134),(1220,16711352344),(1221,83572547723273),(1222,2150190453584585897409895756611588),(1223,4685981958111545188425),(1224,130300517498940),(1225,454892702644117542),(1226,5172623582532897940802930366758982),(1227,563012082606932016),(1228,11990861078954968186946),(1229,68726255132717),(1230,16779034843),(1231,8560329705974398378119),(1232,454917442998018089),(1233,508960090381426720),(1234,314470321470415540720478142508),(1235,1148553161084690594),(1236,140754200363223),(1238,1148555905367113890),(1240,4169401049959085973529),(1241,360328107062009881),(1242,7342313101425507639321),(1243,72543814246061062355009672),(1244,77078282306397989200248994),(1245,8191178623127905386646),(1247,328801260268757017),(1248,563017029805252677),(1249,136903627415685),(1250,4990022472863264430258459691393032),(1251,97317651882124),(1252,508960089106333764),(1253,563009333827764284),(1254,83014805782536),(1255,8707709976289488437393),(1256,79172421296209),(1257,756683907134595081),(1258,74357461319989076585472166),(1259,69825297104947),(1260,108314513014917),(1261,70126220757660545743331415),(1262,1148553160883396798),(1263,1085498367919530129),(1264,139103590449315),(1265,139104932888791),(1266,16711860310),(1267,74356280566225577106915463),(1269,14497234965),(1270,4685981954812607651913),(1271,1044961022799282309),(1272,328785314934104086),(1274,454892702174330888),(1275,623994319924237955880337088537),(1276,103365704056965),(1277,1121531563320582360),(1278,8892267487367984693388),(1279,436900845800652817),(1280,125908578107525),(1281,328785314934104084),(1282,14094467093),(1283,945863677914292274),(1284,3726571094801937383449),(1285,9371909852130196578344),(1286,1126035161940942995),(1287,252559716803036370987714134020),(1288,1031414484353220741),(1290,972833048876195881),(1292,1769619),(1293,139102583545977),(1294,14698381460),(1295,563017031214735452),(1296,563017031214342189),(1297,311992929939422362203222278210),(1298,14647138180724011745284),(1299,572024230469419055),(1300,136903761772640),(1301,1153058409308528856),(1302,328789163828887577),(1303,14496727109),(1304,118761685811348),(1305,508966136889843753),(1306,20771337619641134942900394858547036164),(1307,9445818464106941358256),(1308,60480052420678),(1309,495452589698629654),(1310,508946894765039624),(1311,130304812507261),(1312,572024230469492830),(1313,14497120435),(1314,103365704056977),(1315,631419243840446821342454792354),(1316,508967238280945737),(1317,309519165997544756919495245870),(1318,1108004270018969750),(1319,79167588868105),(1320,508967237542346769),(1321,12685000866),(1322,9445881521099733999806),(1323,5030631862141673035567899817091089),(1324,1153045214363582679),(1325,508929300297359377),(1326,5460659632017125220422),(1327,463922444504735782),(1328,67627347927110),(1329,69827377872990),(1330,9445818456959444779215),(1331,563017031214735420),(1332,9076870067985173766183),(1333,105011884302430),(1334,508946894630887441),(1335,572019281593229374),(1336,8781505959783715618961),(1337,1126004373065261234),(1338,1108009218291196054),(1339,12617998484),(1340,1080981565830127687),(1341,16980517026),(1342,104463672131679),(1343,572025879736934494),(1344,9076870067985376133286),(1345,936845489248239751),(1346,77380661366797577248817318),(1347,7932460279799686045717),(1348,572024230469533743),(1349,69827377856604),(1350,8892371100950437871782),(1351,9408879933364500881543),(1352,11953940563712092479558),(1353,17614299425299583302691257629165535298),(1354,495452589698654246),(1355,8191178622027722571921),(1356,9445818464105330507885),(1357,572019282331623472),(1358,508966136420106257),(1359,110621361578704934185582662),(1360,463926292795432998),(1361,9334899247853350002782),(1362,8855121781692070961176),(1363,9408947495607328972962),(1364,8855473062466562695209),(1365,792725353370058887),(1366,1080943080238358569),(1367,20771479616315401206964439781539463174),(1368,69827377872958),(1369,262470492369517729969126883367),(1370,4612194980714644938793),(1371,85233956170207278378991634),(1372,563009333827960868),(1373,508960089106317320),(1374,508960090381459488),(1375,122106193763040056773656620),(1376,102266460979345),(1378,67793203930858071529938000827497652290),(1379,139104060145843),(1380,1148554809681158351),(1381,508967237811183693),(1382,1148517422460141730),(1383,8892371100950639263949),(1384,16980336855),(1385,1085481869137510536),(1386,14429888659),(1387,3173137230899041058820),(1388,307042076661112988414421516332),(1389,17114833111),(1390,4501460462632102674469),(1391,1564798),(1392,8449626711987857039533),(1394,999903580948406407),(1395,37480611536681379444654146),(1396,37480611545690227966836802),(1397,15089733919008555704326),(1398,1117015317564457080),(1399,1031444175932506318),(1400,4169419068205819101221),(1401,562979093835259945),(1402,436862909092601864),(1403,140204712902839),(1404,8191322743263783567505),(1405,140754602655920),(1406,30528181174660752589791238),(1407,792728651904958600),(1408,5050891988826462662457761843183748),(1409,7584178256),(1411,572019282331623504),(1412,16912310332),(1413,572025879736918076),(1415,1010196854899879905402200621122),(1417,140754603065569),(1418,8389484636),(1419,68725651243067),(1420,9408965508355497582782),(1421,125356943515816),(1422,15302303785),(1423,508963389318750249),(1424,1117010915222388856),(1425,69827176046639),(1426,69825296998447),(1427,9445818447610508075117),(1428,490926998093725742),(1429,15101255861),(1431,109406776270856),(1432,140203907317936),(1433,33853833920188962826453008),(1435,1076416942367760457),(1437,77078356178959722744570018),(1438,98531217821736868141146180),(1439,4899495977),(1440,2576128491969815615468933743214658),(1441,11252991316006586122306),(1442,21103644603738431038246131261432184836),(1443,2662705),(1444,56631425687559),(1445,56631627227183),(1446,59380540940324),(1447,463924644199129120),(1448,572010485164662857),(1449,9408924972660920287408),(1450,59380540940356),(1451,2292179711394285029385142635282476),(1452,55531578957860),(1453,11732701255109542625326),(1454,423386199030833174),(1455,17181941941),(1456,140202833854672),(1457,141295700902000),(1458,3726683708984293662752),(1459,20771337609746077662833545067477958688),(1460,1139528365549494324),(1461,463918595744276548),(1462,14430011540),(1463,77078097798420454123036742),(1464,4685981958111276752969),(1465,77380661150554418940813350),(1466,572024229395554336),(1467,563012082606710829),(1470,108312969494662),(1471,436889300592959505),(1472,22542538678277),(1473,1026940575633997924),(1474,901258132033129809413424119852),(1477,90712930852872),(1478,14430011573),(1479,14698610884),(1480,100067437314064),(1481,51133398310982),(1482,572024229395554366),(1483,1144011620587798544),(1484,69826370846779),(1485,1085481321462112396),(1486,1085494518219399313),(1487,1747451636101980164),(1488,441397847553171506),(1489,2271899778577775274351287710793772),(1490,9076870067984973611171),(1491,314474250590041288352117391426),(1492,8892375605650314944687),(1493,981902380337037398),(1494,360328106927792153),(1495,887253111956381721),(1496,67103352950399904011329604),(1497,1108007568553853078),(1498,802222928558244470100425490481),(1499,67627347927078),(1500,1139540459775164578),(1501,74961370777932934717407352),(1502,572025877320769606),(1503,32947139726638968994381890),(1504,680083678659084313),(1505,1117012568180719693),(1506,563017029805285453),(1507,1153054008510218385),(1508,2951807851951936446485),(1509,1143983031003447356),(1510,4686036002956072681524),(1511,1026940575633997972),(1512,122408425186410819356295234),(1513,119688342092277903713206338),(1514,572025878461538351),(1515,436900846203641888),(1516,69827377741871),(1517,609131789255712075312540549152),(1518,132503634845858),(1519,14462706768234515324934),(1520,129757943210147),(1521,2150170653798176453410861072367660),(1522,139104932700357),(1523,68726725288027),(1524,262472003489930288054682533909),(1525,4990047236500344315688310736748678),(1526,122058542899342),(1527,633902378359595187678180262094),(1528,8523368657784918950023),(1529,17114734799),(1530,1144032512986611838),(1531,112712559526033),(1532,1085481871150817420),(1533,9445881521099734130863),(1534,792713258406576263),(1535,1153054008510218415),(1536,436892599463739424),(1537,391853301903335431),(1538,563005485335814217),(1539,130307430326404),(1540,572025878663061551),(1541,126457864577158),(1542,136898996650116),(1543,70126220951342823417462991),(1544,84122438516868),(1545,1144014920800567422),(1546,72845418439608621499465870),(1547,9445849982155896750200),(1548,131407076188294),(1549,436900845800595473),(1550,981897982156251268),(1551,563012083211083824),(1552,1335320),(1553,139104395575458),(1554,1148550411634221218),(1555,1108009217821393049),(1556,563003284903239712),(1557,855780146803818641),(1558,887271255509114888),(1559,508960090381033489),(1560,74357424381469331744276614),(1561,103912372674652),(1562,572025879736918108),(1563,1085497268072390820),(1564,29139474259987),(1565,824251100920053800),(1566,2089213),(1567,125908712800453),(1568,17614177713508382658974751463701684228),(1569,8855419053362740609158),(1570,17114800353),(1571,140202833805527),(1572,15101255828),(1573,508946894765105169),(1574,1004372544281518183),(1575,563003285842878496),(1576,136904097587350),(1577,4686022494356817854511),(1578,9445881516150320775343),(1579,62128917127235),(1580,17181942010),(1581,123709957996697),(1582,1153054010859307153),(1583,67294743390343628106073905321132367893),(1584,2474706541639984282934696663859250),(1585,69825498636355),(1586,123709958062161),(1587,5839020054),(1588,9445881514501254799550),(1589,9445881516150522241214),(1590,391853304252145685),(1591,132506252411085),(1592,8275537588913694137928542201675842),(1593,17181941996),(1594,172884213875445636268416117091897860112430),(1595,1153061708313141438),(1596,68725852823612),(1597,1013429776952729672),(1598,1117024664621465783),(1599,9076770979996205965462),(1600,123153825849411),(1601,103365704106129),(1602,1139547611097522392),(1603,105014233350289),(1604,9076798002144061571207),(1605,136904097587335),(1606,72846340682231216505757705),(1607,9076838537839242788999),(1608,140752589619415),(1609,135805122830438),(1610,69827377619015),(1611,508960090515251217),(1612,563017031214538821),(1613,14497235097),(1614,14430126233),(1615,1761433),(1616,10939998260),(1617,114905475432540),(1618,1130525566757953671),(1619,12147966100),(1621,1153054010859258063),(1622,140203907317905),(1623,69827377635407),(1624,1153061706366836926),(1625,563017031214661709),(1626,1044961020786016404),(1627,136903627784388),(1628,1135039063399170237),(1629,16711868569),(1630,936861434247258248),(1631,1085480221950484616),(1632,137454054760658),(1633,1117020816129425449),(1635,932341889620869256),(1636,9187564042126802657476),(1637,7932955736241568268423),(1638,140752589668433),(1639,1139534410581852292),(1640,7932955736241568268438),(1641,1139548160517324962),(1642,756672915240050728),(1643,56629546967087),(1644,1148518522240155798),(1645,548904),(1646,1144046262788145329),(1647,1108005919353659542),(1648,9408911461862038323398),(1649,71939646596776409890603142),(1650,123615875086324776118198292),(1651,11953940559863398596612),(1652,1080943082923106385),(1653,140202430939286),(1654,1116971880478351369),(1655,14462711280079942778886),(1656,9408970012505484394658),(1657,4612235519709502054470),(1658,29319919473868721944207383),(1659,33853833920188962692194320),(1660,1126035161941237938),(1661,69826371084375),(1662,9297807599672186118169),(1663,563017029805056045),(1664,8449626711987856973988),(1665,563000534513369133),(1666,131957436235919),(1667,314470623369815538602850041860),(1668,130298906689572),(1669,436871705521192977),(1671,9335178530949804998676),(1672,837765199075352717),(1673,262470492332655769768214151186),(1674,633902376145341804362129260566),(1675,123615100264526885496700934),(1676,4686036006804967399511),(1677,572025879535558743),(1678,20605184110273266148076768136177909768),(1680,21103969142103361776629507789664149548),(1681,16845930644),(1682,140203907670238),(1683,3468379737510098706453),(1684,14496079893),(1685,140752589619407),(1686,262463237744553761983627837444),(1689,1126004373065261239),(1690,98229908794118235862171714),(1693,463893304023654407),(1694,140203907621009),(1695,1153060606586691772),(1696,114903864623112),(1697,47833453633555),(1698,463918595274121235),(1699,495452590436966473),(1700,495452590638293065),(1701,5313099181977376071702),(1702,238713322386694149),(1703,1324083581899038729),(1705,463918595878494230),(1706,508962288800735305),(1708,1148555359436914863),(1709,4686036006804967432272),(1711,69825095983174),(1712,1153054010859307213),(1713,53332421533776),(1714,62127776063527),(1715,123709488251076),(1716,140204511772897),(1718,1801492083522560018),(1719,999912929481638033),(1720,2576128491667288936085707345477676),(1722,140204712927415),(1723,15235317908),(1724,53332622811168),(1725,756686660008181800),(1726,119305065381912),(1728,463924642588180487),(1730,490925348289396781),(1731,8412679160296561352741),(1732,1134986279256858705),(1733,1319590975911280644),(1734,2028404386586195586886435954900998),(1735,32038674249289998237229062),(1736,508967237542551600),(1738,1008926177124515936),(1739,262470492037476332790507159556),(1740,619044376919470622146894938292),(1741,60480052158502),(1743,454892702778335252),(1744,391835709717291015),(1745,32040076413534073967444034),(1748,119687567288493311217205314),(1749,572025879736934462),(1750,454892702644117512),(1751,3726571094802407170073),(1753,4575269945379467411500),(1754,572025878663061566),(1757,508950742452011053),(1759,9076870068535266394247),(1761,572013783632502857),(1762,508960090515800137),(1763,391835709247488007),(1764,1643872141999194156),(1765,2150173129678439523142843855552528),(1767,215508507377710),(1768,1013423728363749521),(1769,1012666085185398941849200246788),(1770,1031448572636012581),(1771,1148555360645005502),(1772,563003286044237904),(1773,549493036447842323),(1776,477416199010238508),(1777,222657547345936),(1779,477416199211565100),(1780,4827785482278566801817606686490711),(1781,999908531435126919),(1783,123709555343455),(1784,15101255876),(1785,15101255813),(1786,55531914371117),(1787,4685936917166730846270),(1788,2150190453584401461496005454520324),(1789,1153061709118447799),(1790,328789163828871193),(1791,311994441502579288907440308268),(1792,279808000370424893023302664236),(1793,1076482913400971337),(1794,4612194981816908029993),(1795,69827377856572),(1796,34155954870293305093595161),(1797,441403896880578610),(1798,30830043577577798159613956),(1800,21104030009139818081447655068085469228),(1801,4685981958111746515017),(1803,941292458992803865),(1804,495452590168531017),(1806,463922444504735795),(1808,4685981958111477964848),(1809,126457663250575),(1810,436889300727177233),(1811,436891499951816712),(1812,10847144905045612494854),(1814,896260311211122713),(1815,32040076255883895471611920),(1816,105011884302446),(1817,391858250309730311),(1818,9335115454171709292638),(1819,68726724984891),(1820,15089896041998809366534),(1823,88859811332358983263518726),(1824,16912449588),(1829,2576143349063638848935083852873732),(1830,62129655373895),(1832,77077913376036608451936418),(1833,490917101146767368),(1834,7305658333200229924999),(1835,69825297096763),(1836,1148550411634647238),(1838,9408695262138332397718),(1839,1153061709319880887),(1840,14610330271413866733609),(1842,17114603728),(1843,16980517093),(1846,307042076661112988413951754284),(1848,9445881521099398504638),(1849,1153061709118423223),(1850,391853304319385607),(1851,887268506998317097),(1855,906210194089666827543739220009),(1857,140752589643992),(1858,69827377356839),(1860,119860593524918),(1862,9445818460806795624559),(1863,981897982156111924),(1865,508963388110798895),(1866,10847149439983603220503),(1868,563000534983155748),(1869,846776797181935750),(1870,8043708257725960003718),(1871,563012082606833700),(1872,792729751416569992),(1874,1139506374109200529),(1876,105015642783906),(1877,77380661380311125580972207),(1879,8302016714654820188293),(1883,572024230469156911),(1885,418877101442629640),(1887,74961592098329422048968824),(1888,1842006885767995438),(1889,88255274419400942389723140),(1890,9445818437715709345954),(1891,1116993323036344440),(1896,74357830281905344559308966),(1897,9150598490336890331256),(1898,1117016417612955768),(1900,1148554259388268664),(1901,9150233644883486449689),(1903,572024780225306694),(1905,1153060608197116066),(1906,1004359347591594057),(1907,623994323909329235073576566948),(1908,2150175607069896720337864199553028),(1909,62129655373872),(1910,1049453073729200270),(1912,1044962114592628775),(1913,631424986976148929156377723030),(1914,2039880),(1916,463924642386616327),(1917,97314363261008),(1918,277331515939669825596911108140),(1919,1040432131183337622),(1920,1153054010859258061),(1922,14698053772),(1923,262474421489161483201370275844),(1925,9076838540038198648975),(1926,9933258813),(1928,596757225156310956348273868950),(1929,4575269946479180365861),(1930,436889300727111688),(1931,495452589698260999),(1932,140202699489462),(1935,117661570228367),(1936,436889300593090577),(1937,1121524412534620260),(1938,486444291670319145),(1940,2292174748450383325177172637827076),(1941,9445872480911237595281),(1942,508966136420048913),(1944,16711581748),(1945,2039860),(1946,72846082648514208631947304),(1949,7637807827212045525128),(1951,119860593524808),(1954,137998642552965),(1955,328780366661976081),(1956,1126021967331868859),(1959,752156666665181192),(1960,8191178622027722571918),(1962,140202699489352),(1966,77380144830941916288123055),(1968,4169401049959085973511),(1969,1062963875027648657),(1970,130299040931876),(1972,140202833739929),(1973,328789163828887559),(1974,1130507972356915350),(1976,508967235126427693),(1977,62127776047141),(1978,122060489080982),(1979,238718270792957957),(1980,125358352932996),(1982,140754468757692),(1986,81915294171144),(1989,65894242622850078675615876),(1995,16712073328),(1996,16711942240),(1997,9445872433076642422825),(1998,2292174759331785761493245459988488),(2000,16711483432),(2003,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2632530 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dac41f84bb0549 0x211420283d91b52 0xe4c0b58849106e 0xa964df835700fa) (w 0xa9437980e50dc5 0x39641b8d430b6e 0x992152c36108a9 0x3b94281426584e2)) (q (w 0x5cc2de8d1a87b3 0x144e60186ec880b 0x381a28fc4b517ad 0x346c372859f0be2) (w 0x129425184b70cbe 0x13d45ba87670f42 0x197c29b8837108a 0x213425284a3096e))) (q (q (w 0x12dc279811d026a 0x2a2c59486848aaf 0xe4c41d46318cbe 0x13bc64a84650246) (w 0x12dc60489050c62 0x47409a884d0aae 0x1b6c36483408d4f 0x3cc43fa85ef00b2)) (q (w 0x16f418d84e708ae 0x213c09a884d1a36 0x1abc35389868d5f 0x241431884a3094a) (w 0x5d43d88d1b1812 0x20dc42284b70aae 0x47409a884d0a6e 0x26cc41d4557909e)))) (q (q (q (w 0x244415846a7902e 0x3e435385670382 0x32bc18785bd08ca 0x19444828a63192a) (w 0x12f408e8135109a 0x261c24885248383 0x25d42c583c50c32 0xb441698e3717ba)) (q (w 0x1e8c2de874f0622 0x1fd42cf8bd914c6 0x1b6432f8837108a 0xd541da46a79092) (w 0xf6c5d6843d1082 0x20dc42283ff0a4a 0x213441f88490a6e 0xed640b811d026a))) (q (q (w 0x140c25786a71209 0x14dc36c883b076a 0x4d4426883f1092 0x2444fe43b5823a) (w 0x70415b83b487b7 0x31c39541c19092 0x1dac630812905b6 0x1a6c423845908ba)) (q (w 0x15742de8a6319f6 0x14dc41b884506ce 0x47409a884d0cbe 0x203a063c8410a1e) (w 0x1f44df8bbd1abe 0xb46c5819a876b 0x1a2453185bd062a 0x14dc0dd85ef106e))))) (q (q (q (q (w 0x4d4426807d03b6 0x1c6218acf31023a 0x4a45c0819b1bc6 0x6c418a845d0256) (w 0x1d341da836f018e 0x205c03e81bb1082 0x20dc42283e7056e 0x4d442686510a6e)) (q (w 0x7042f78f31023a 0x74441d884f0aae 0x10a427f40c7909e 0x6ee4bc81688337) (w 0x2d444ba8e570c09 0x74615c87d28383 0x1fd448c40c7818e 0x3941b3855d038e))) (q (q (w 0x18d441d82b90fa6 0x17543618aa70d52 0x19443fa816b1092 0x20f415b8817018e) (w 0xfca072cf311096 0x102c34643158abe 0x26cc4df81db0806 0xd9c0d8883b00fa)) (q (w 0x20dc4228ce10aaa 0x143c40b80c70ca2 0x21045b4884d1092 0x20f442587d301ca) (w 0xa321dac2b71e62 0x20fc19385258d8a 0xe144d880130016 0x212415b881706ce)))) (q (q (q (w 0x20ec3fa80c7062a 0x1f643378a0c864f 0x62c29889ef187e 0x18c0d881c903b6) (w 0x178441d807d064e 0x143c40b8651076a 0x21043fa80c7062a 0xed615b87d301ca)) (q (w 0xa2c21f810d0d45 0x31c28786510fb2 0x155652182f8821b 0x31c15f8557987e) (w 0x136c18542bf8026 0x152c2f0810d057e 0xed441d874d0f62 0x1fd406383151092))) (q (q (w 0x205c07288411e62 0x3404747410d856e 0x1f5c66342bf987e 0x1a3626885028a97) (w 0x2aec1ff883f0d8a 0x152c2998355175a 0x283433789ad057e 0x1f64043818b049a)) (q (w 0x71c0e481db145a 0x1944086855d0362 0x1d343d8807d0a1e 0x1f4c5b488491076) (w 0x1fd406383151096 0x205c07288411e62 0xcc0ae410d856e 0x14cc3eb8cb90a96)))))) (q (q (q (q (q (w 0x76c516818b049a 0xe942f0855d0362 0x21041b1807d0a1e 0x123c31b8d68857f) (w 0x3022a5c45508a6 0x2a122a5c54b0066 0x20fc0d885bd0d8a 0x93402c8a2d0bf6)) (q (w 0x3cc42c583c90a96 0x3e7202cc7d31076 0x291c37782d10866 0x6940ed81b11372) (w 0x69628785370316 0x14cc3eb805903c1 0x4341b182bf034a 0x1f42878651108a))) (q (q (w 0x212441d874d0f62 0x20f442587d316d2 0x3cc43fa80c7062a 0xadc40b80e51082) (w 0xfc42c1883e80b3 0xd9c2a483271362 0x205c1da883b00b2 0xc5442487d3056e)) (q (w 0x1fd406380e51082 0x81c4d686ee80b3 0x16615c805881cb 0x5ac42481d30de9) (w 0x3cc4425800d1082 0xcbc02c82b7102e 0x10dc07f400d818e 0x297c47f8701009a)))) (q (q (q (w 0x16620484ed0746 0x20f2063c4f90745 0x3fe1b389210aa2 0x13c2086c64d1329) (w 0x20ea0d2c4a5178a 0x74e00688430692 0x3b120f0c1671079 0x8cc6a742bf8d9e)) (q (w 0x21240b58d491542 0x1d5c32682451522 0x36a41c9884f0e42 0x1fd425784e9096e) (w 0x24841de8837108a 0x10520b5c00d1086 0x5ac4c181d383a6 0x212c0068843107a))) (q (q (w 0x10520b5c1671e62 0x210c798884b0572 0x103c0f08327801a 0x10520b5c16b09ee) (w 0x103c21a8059023a 0x13c447f890b09f2 0x344218837108a 0x212c0b3883d02d6)) (q (w 0x326454940599e62 0x213c3268b6f143e 0x13b425b8327071a 0x24844268059095e) (w 0x21140b3883d16d2 0x3cc4425831b106e 0x1660b5800d1086 0x344218e0903a1))))) (q (q (q (q (w 0x7840b5805909d6 0x59c0e9883c83c3 0x5ac02c84eb03c2 0x344218f311096) (w 0x9346fe40599076 0x12bc2cb88fe82cf 0x1f4c35985ef0a06 0xadc40b88430572)) (q (w 0x3402c883f0db2 0x5ae41d8f311096 0x20fc0b5846b1079 0x11fc218416b80b2) (w 0x205c6a989b3107a 0x6c415882b701f2 0x18e42a085470c4a 0x1ab473980ff0b7a))) (q (q (w 0x210c41d864d063a 0x3fe02c883f001a 0x2ec41e8c7d0441 0x16441f800d02d6) (w 0x1b1407f400d9e62 0x20fc006884f09aa 0x77a006c1d100b2 0x28ca02cc025005a)) (q (w 0x2fcc26e40bb8b2a 0x5ae2598a4a81ff 0x15420e8c45b0c55 0x107434641d386ce) (w 0x38c2110c6d903c3 0x3c433d43278b7a 0xed619b81708693 0x20d2079c0f31401)))) (q (q (q (w 0xfd4711400d801a 0x10562688a6487e3 0x3162218c2f30019 0xbfc006445b9a46) (w 0x13461e089c088d7 0x29c22a3c80314a5 0x19bc35545498bb2 0x271c750454b8c92)) (q (w 0xb8406d455194a6 0x2e0c1038789087a 0x5a405380a5013e 0x44c3c442e1900e) (w 0xb842c1c85b0ee6 0x544048808f02a6 0x244403892b0126 0x160e2c1816885c3))) (q (q (w 0x1dcc42d4595827a 0x2fc12580550f12 0xfac2ca82071582 0x2e0c053808f07ee) (w 0x24ac04982e1143a 0x2fa1f5c8070122 0x1e24029805f07de 0x5bc0b88ac10276)) (q (w 0x29c49583eb17da 0x2444038a1d1706 0xb86170808f0126 0x1e2404f814d0b05) (w 0x24ac04782e101da 0xb7a170c091100e 0x30ac52940b7816e 0x134437f43eb82a2))))))) (q (q (q (q (q (q (w 0xfde18f8a5287df 0x2fb22c1cca30179 0x1656560826d1256 0x29022cbc0231125) (w 0x3b43cc468d9dbe 0xce411f46a381ea 0x15362ea854c847f 0x1152353c2eb162d)) (q (w 0xb0a357c67f1cee 0xfe40b446b389be 0xacc00643f982da 0x1b4e13f8dda8d93) (w 0x294a377c9370bb5 0x2f7402e83410496 0x7242ed863d0aba 0x1dcc3c5811305f2))) (q (q (w 0x1bce32888010636 0x1b645e38a3f13bd 0x18642d285728deb 0xce437745738c36) (w 0x1e2c089857317ba 0x16f437a86f30ee6 0x12bc26a88a514c6 0x1b6415b831b0a06)) (q (w 0xe9403f88a31002 0x28fc1e945738846 0x229407a809702ba 0x1b64281836109aa) (w 0x15cc211807f1146 0x55a2b9cef5113e 0x1e2c06e84530076 0x5b407c81130c2e)))) (q (q (q (w 0x140c2148773027e 0x1f6c36c82b70992 0x10740dc46f3887a 0xc6c36c86f31e7e) (w 0x6e615c889f0ae6 0x2f1a02cc0591319 0x200453d4573860a 0x56409e8bdc8de7)) (q (w 0xc6c40080dd0682 0x2f1c68587b68deb 0xc6c15b881f0dea 0x4b237ac8950fb6) (w 0xadc40f46fd9316 0x1edc0ba86fd0e3f 0x225a37ec7db112a 0x52a392c81f10da))) (q (q (w 0x21ac4008ad70ee6 0xd5439283630256 0x1edc22b8b6d02ea 0x1f6c06f80e101ba) (w 0x3cfa0a5c81f1316 0xe8c1af813f07aa 0x242444e872502ae 0x123c22a812b06aa)) (q (w 0x207c4c5814b1126 0x1bf406e80e1056e 0x226c43587b702ea 0xba425184a50fb6) (w 0x1bcc45186f50602 0x28c60a414b912a 0xd4461f86fd838a 0xd8c2278a19087a))))) (q (q (q (q (w 0x10842ef82aa8e57 0x714050824a8557 0x50e14581428143 0x197c703833f1745) (w 0x9ec44c88a515e6 0x28466885d90bba 0x30fc0a1834d038a 0x123c22381110556)) (q (w 0x14441b1835f0e56 0x226c43583550e4a 0xba425184a50636 0x1bd452982630602) (w 0x20040a582b7103e 0x227c15c86f31146 0x4460dc88951dea 0x44422a8b6d091d))) (q (q (w 0x44677a81b90572 0x63c0c680451a59 0xa843c5827f04fa 0x37407680f5053a) (w 0x8a415b881f0222 0x200437a82e914a6 0x227c15c889b10d6 0x9f46e441118372)) (q (w 0x50e703829d0b3a 0x1bfc3948dcf1729 0x50e32f814305d6 0x52e25c85cd14c5) (w 0x1edc372809f14f9 0x342c38f42ab90d6 0x52c5d186830556 0x50c60488930232)))) (q (q (q (w 0x129418d889b10d6 0x1b0c452865f0946 0x227c37988a30222 0xae43ed81b9112a) (w 0x84415042ab8a22 0x17361768e07088f 0x21c4371814b0ed5 0xa74150827f032e)) (q (w 0x19fc40e871e832f 0x1141558897032e 0x128c252889b10d6 0x1b0c45288950b9a) (w 0x6e437988a30222 0x342c40f4197913e 0xaae13c82750f6e 0x1edc2d087730f15))) (q (q (w 0xba415b881f1a16 0x225415c87db032e 0x52c5d141978372 0x1c7a0a1c5cd0286) (w 0x381c15081430322 0x129444d886b032e 0x44436188a50946 0x225444f86f31146)) (q (w 0x27d444b41438372 0x1343b9878b08de 0x1a46d0812b1126 0x2dd41d186ed008a) (w 0x52e40f889b10d6 0x3c145cd84271e7d 0x16840478a5317f2 0x5720cbc2791002)))))) (q (q (q (q (q (w 0x5a4529813d1a22 0x1e2c089809f0142 0x1dcc13c85bd032e 0x5d427587b714c6) (w 0x38406f82b70296 0x229432f814301ba 0x129425181110d86 0x1bcc451831b1002)) (q (w 0x1f6c0dc8895113e 0x2446a541118572 0x8a4604820715ae 0x1a1417582ed0e62) (w 0x2cc409e88a50cbe 0x226c400815d02b2 0x2f2a0a1c86b0dd2 0x714054824b0bba))) (q (q (w 0x20040a182e914a6 0x50e022881f0636 0x98c5ee8a5314ed 0x2b408b81708297) (w 0x1154008848f09be 0xec04b813d040e 0x5740ac8a1d012a 0x2294257888e812b)) (q (w 0xba4180897509e6 0x65c3db8175012a 0x37c3b981430f16 0x228c44a87db0636) (w 0x50e400814b0de6 0x17740cb80a10f15 0x1dcc68588a50f6e 0xc6c1748a5312ea)))) (q (q (q (w 0x65e400814b103e 0x24c10386fd1e7d 0x2543db878b0122 0x4f409f813b1a16) (w 0x50c0cb815d02b2 0x228c18d88010296 0x225477a889f0de6 0x44415c87db0372)) (q (w 0x137c79f4095903e 0x2440498a97091e 0x342c1aa87b708aa 0x4ec3c58113005e) (w 0x5740ac808d027e 0x384038818f032e 0x228c4008095003e 0x225477a889f0de6))) (q (q (w 0x44415c87db0372 0x12bc2c1402f903e 0x44c0b48171029a 0x3d43db878b013e) (w 0x3741558d0b0ee6 0x6e444a889f0636 0x207c08882b90fb6 0xbe36482b7005e)) (q (w 0x229a046c0231155 0x129470840958046 0x50e6f089048223 0x15842878ee70a45) (w 0x346c43441978352 0x16f44338a2b0d7e 0xaae2b0850f02e6 0x1f52291c6a51d11))))) (q (q (q (q (w 0xaac42c4583859a 0xaae51586d710ae 0xa8e1c182a317e1 0x3a2461f82151601) (w 0xa8c60787a501aa 0x143c2b082cb0876 0x270c4f740d58c8a 0xaac2b0850f01aa)) (q (w 0x4d206aca2b0d96 0x12342408857058e 0x28a406a421581aa 0xaae070842c8547) (w 0x1fe44d6866f0a45 0x148c1478cf8885b 0x4c005819703f6 0x854322842d17d6))) (q (q (w 0x2b2434b854d0596 0x143c15181730bc6 0x4e06a84810ac2 0x21a42b0850f0809) (w 0xa8c10a88670026 0x65e24088568027 0x4e16380d50026 0x35614e80df1b19)) (q (w 0x152a10ac3ed0855 0xaec009428f898e 0x16842da81328027 0x38406f85128547) (w 0x32216c127080b 0xb1c40c858d1e4a 0xd945c7448d90b6 0x1ecc21285a11d12)))) (q (q (q (w 0x141c55a82e914b6 0x64424486d71a56 0x1aba263c85b001a 0x64455c881d01ba) (w 0x148e1e582148a27 0x12dc2a5ca270dfd 0x1884434454d87ce 0x36404983510a9a)) (q (w 0x5cc42b845301ae 0xd542d0815902ba 0x129406e86590902 0x2074289885317ce) (w 0xba417582ed1572 0x216452d8ab50f66 0xb1c0068191098e 0x1914246861f0a12))) (q (q (w 0x206442f88510312 0x216c431858d0596 0x144c55a40d78026 0x35e06b885481b3) (w 0xb2c07489e310ad 0x160c06b88670026 0x3662c680d881af 0x10041d1840519c9)) (q (w 0x13cc27a8d790946 0x5ce5e08bda81d3 0x4a2163cb1d0019 0xf9c620440580fa) (w 0x35e15d80d6891b 0x446b0809702c1 0x64c7cc41619982 0x64e06b85650c8a)))))))) (q (q (q (q (q (q (q (w 0x15944348adf0d75 0x10ba263c19301ae 0x260403e83671e9e 0x4c42d80d70aca) (w 0x346c2de8193098e 0x15362c184c70326 0x1534295c52b10ad 0x153679980d70aca)) (q (w 0x300c5eb80e11b2d 0x158603e812d121a 0x5d43d98a6b178d 0xa6c17486d50ac2) (w 0x131c21b8435096e 0x217c428819301ae 0x216c0c8854d0c52 0x15942958f330026))) (q (q (w 0x2062009c58301ae 0x4e42a80130596 0x4c43382bd01ad 0x4c4338c85032e) (w 0x4d4449401381ae 0xaec00940d79146 0x64e1728a0e8027 0x3ba0cbc7730ed9)) (q (w 0x12c419040ef850e 0xaf621d8cb6850f 0x42263cb5d1881 0x13844b542a5854a) (w 0x80e51082028a57 0x322a6c6e117bd 0x178463440f781ee 0x163451789ca8ac3)))) (q (q (q (w 0x160e57484f48acb 0x5be052833102dd 0x5bc56682f305b9 0x2b32075c0eb0276) (w 0x5560b781550122 0x33742f582490179 0xb760088f8a8493 0xbce31f844911d9)) (q (w 0x112600d80171885 0x37622efc6651265 0x5c16e46218962 0x19162e28a4a85bb) (w 0xfc25080d30699 0x1cbc5cf44a1889a 0x1abe2538b148d4b 0x1aee1768d850d05))) (q (q (w 0x11da379c4cf1151 0x150a221c443021e 0x142c19f8c35094a 0x18522a1c5bf0cbe) (w 0x24c30a46f5883a 0x1ebc4e98f148dfb 0x110426c8f488e3f 0x1cae17e800c8e4b)) (q (w 0x3a0c6378cab0c29 0x16342c98a908f63 0x1f6661e88308fa7 0x1b7a3fac2791979) (w 0x1b7e19184e1021e 0x20920dec0f50379 0x168423782e912e2 0x6f43b6480181ea))))) (q (q (q (q (w 0x203e5ee8b30900f 0x1f4240bc0f10fa1 0x27c3d782b9004e 0x1db461d8171013a) (w 0x22742164027803e 0xe8c3b98027128e 0xc74414881b096a 0x124c27584e9103e)) (q (w 0x20c4159800d094a 0x9e40c84af15ee 0x5c430a805d100d 0x1b7c11b82c307f6) (w 0x27621d831d022e 0x206425780271042 0x2b6c0118820804f 0x271a216cfa1105e))) (q (q (w 0x2bec08980b7816e 0x178c35b48078546 0x209c4038a530672 0x20643f989471c12) (w 0xc461d83ea8d6f 0x294c19e80a5017a 0x138c37e433d8fe6 0x27c0b882df017a)) (q (w 0x1fcc19e82a30226 0x6ba19ec237063a 0x2aac41380571502 0x81c70480b9044e) (w 0x2843e880930792 0x1a8409e82b90c2a 0x5c40b482df09c6 0xa8c2d08113013e)))) (q (q (q (w 0xacc18e864d0fe6 0x131a37ec33d046e 0x41c61d87d1003e 0x7e414881b01f2) (w 0x109c19d86b71059 0x29427180bd0c2a 0x294c1f58a9704c2 0x206418e87f30602)) (q (w 0x1bf435b4107846e 0x7c0838cad105a 0x10b441884a3094a 0x7e40c881f004e) (w 0x7c3d78c1b128d 0x27200fc81f004e 0x206400f882109c2 0x27c400876c803f))) (q (q (w 0x20b43e88c2f0f5e 0x91436f81710572 0x19343f984e1022e 0x1f6400f8819063a) (w 0x24c55582a2804f 0x41e2718d6e813b 0x1ebc5e380930755 0x13cc278817507fe)) (q (w 0x9145f984af0c2a 0x207a122c7f30d86 0x24bc4034261881e 0x24c4e3833d017a) (w 0x30ec572433d8fe6 0x123c22a80f50eda 0x13c4257833d078e 0x3e8418e84e704c2)))))) (q (q (q (q (q (w 0x18dc22842618ee6 0xde10a80370d62 0x23c01880b9091e 0x41c2ca8c3b01ea) (w 0x98430a84e3014e 0x9144168c2f0f5e 0x9c4a3811d046e 0x2064326831d003e)) (q (w 0x20cc7d087f309ce 0x209418c8340803f 0x17e42ff858d049a 0x32c430a83c70792) (w 0x1ab42de850307fe 0x295426a86350c6e 0xacc18e86c5051a 0x1fc41888330c9a))) (q (q (w 0x4a2013c01f1046 0xb3a10ac07301c2 0x24d477d834105fa 0x1b1419186ad0b7a) (w 0x7c411893b09aa 0x33347d08833004e 0x7c41186c509aa 0xdb46a040279066)) (q (w 0xc8c13588270a06 0x20b441986c509aa 0x208c23f8821004e 0x7c49a87d113a6) (w 0x20cc00f88231a7a 0x1ec440f8027105a 0x20cc00f88230d8a 0x1db200fc027105a)))) (q (q (q (w 0x395c37f4027821e 0x20845058c09034a 0x84c34b88291036 0x7c32f86810d0a) (w 0x3c14180809a848b 0x30d204dc3a9143a 0x2c942ff42619b46 0x36fc41342fd8b8e)) (q (w 0x18b431a85bd0b7e 0xc1415186931c6a 0xc6600f8c970f5e 0x145c5c6829f0019) (w 0xd9c1c68a9106aa 0x197c315843b0586 0x12bc20784f715ce 0x3343ab84b30972))) (q (q (w 0x4b440c844b0196 0x49c40d882917a6 0x3c1219ec6971416 0x27c30a876d01ea) (w 0x2e6c06080b9084e 0x24419e882d04e2 0x274c061881915f2 0x1fcc09680670896)) (q (w 0x2f4c34b8a0b095e 0x232a19ec8291036 0x1dcc57c876d03f6 0xfa41fa871f0fe6) (w 0x137c161836706fe 0xc404343ab8876 0x15c605442d817e 0xfc4048854f0172))))) (q (q (q (q (w 0xfc4605842c898f 0x1f344958878885b 0x15c03080bf084e 0x1c7c13c84c7085a) (w 0x4743f9881f07e2 0x18421646b786ce 0x36441f8824d02e2 0x1a34257811d0e3e)) (q (w 0x150430f869b061e 0x1adc41685bf06ce 0x10b640f801f104e 0x259453182350381) (w 0x16843b641c18966 0xba42a0c8190ee6 0x7c4ba871f0706 0x914216881f06ce))) (q (q (w 0x207c5a885370382 0x2a2c4ba8213085a 0x34d427841c1803e 0x2a2c0e0840f0fa6) (w 0xd9c414881b177a 0xa8a0e0c81f003e 0x71c1674245860a 0x29415f824b05fe)) (q (w 0x308c100831f0bb2 0x914100c82d04f2 0x20c466a88210706 0x1c7c08e87f30382) (w 0x20bc1b3842d103e 0x1fcc10041c19f42 0x20c47d0871f023a 0x33544108383048a)))) (q (q (q (w 0x10b440f871f1062 0x8067d0882f06ce 0xccc2a8811707d5 0xe0c5c682a3059e) (w 0x2084505848c848b 0xd540338073048a 0x206c207838d0726 0x1a5c08e87f31052)) (q (w 0x7c1b383bd0e3e 0x128c7d0842d103e 0x33d2122c1c10402 0x30242328987195e) (w 0x206c4108a0b1a36 0x167a15fc6971052 0x1004274873f0f36 0x23c01383ea85ff))) (q (q (w 0x1fcc2a0855107ee 0xe0c17f839300ce 0x197c2518245057e 0x1c7c0e083bd0402) (w 0x7c2168537103e 0x9e1b388291036 0x11bc1b08f05179d 0x35ea0e0c08f16da)) (q (w 0x198c369420181ea 0xafe595800c848b 0x185217fcd450889 0x137c30a442d89b2) (w 0x1960b28064888b 0x1aea0b2c4a309e5 0x3514225448d8c52 0x1fcc529815c8d1b))))))) (q (q (q (q (q (q (w 0x85c0b446b78126 0x14c132813d02b6 0x1db404f8931017a 0x2fe435b80f501da) (w 0x1dd2029c0930fe6 0x13247ba4217865e 0x1bd2132c0f90636 0x1ade36c85811ac2)) (q (w 0xf9c25584bb04c1 0x1adc2578d068deb 0x207c00f881b105a 0xdbc37a880c8dfb) (w 0x104c53683931932 0x98467346f58cbe 0x28941b784bb177a 0x1c2c386875508ce))) (q (q (w 0x1bf41f386f502f2 0x206c09480e101be 0x207c00f84e71052 0x2b141758abe8deb) (w 0x1c7e32f8a2114ce 0x12ec400c8470745 0x1d443988bd90b8e 0x1ba438c871f0332)) (q (w 0x288407e80fb113a 0x1c2c0bc471f8cbe 0x17fc39f8413100f 0x171c59184bb108e) (w 0x203632f83e717b2 0x241422e8bbd1ae1 0x20760fb874b0622 0xbac71b827d155d)))) (q (q (q (w 0x1cc096880d103a 0x197c1f38a210e3e 0x1c7c07080fd01f6 0x206c40c82b3001a) (w 0xace00f83e71052 0x2ef42328d431689 0x171c59185fe8e3f 0x9f458580d4901b)) (q (w 0x207632f8a2105d6 0x9fc06f8139019d 0x1b8c38384bb08b2 0x20743968731144a) (w 0x288438f8389101a 0xf9c633806b0cbe 0x1c1e01188ea8273 0x2a6a2d5c6cf0b55))) (q (q (w 0x58c64342118422 0x58e495826d0a9e 0x1bfc63a840f0175 0x1344205839484db) (w 0x318406584628a9f 0xe2c3718cd70472 0x78c4238c1f0712 0x171c5918eb7101a)) (q (w 0x1b41f3865f03e6 0x32e03e867500ea 0xffc2578c5b1179 0x1f9458183070cae) (w 0x1b4a0f9c07d0bde 0xbbc39988530ede 0x211c20585bf1466 0x78c13686e309a2))))) (q (q (q (q (w 0x32c5258e0703e6 0x1b41f3865f0d2e 0x32e03e867500ea 0x2f641c480bb1bc1) (w 0x10d425d845f120a 0x32065c0cb0742 0xa9c00641f38552 0x9b6141800c8473)) (q (w 0x32141c2850019 0x68c006419f833e 0x69e0d3800c8347 0x6a2142c291059d) (w 0xa440d741a98522 0x6ae14881aa835f 0x32153cad50019 0x329c00642a9971a))) (q (q (w 0xbbe5af800c859f 0x1642183c2911b31 0x2c6c00645918522 0x4d614881348caf) (w 0x322fac2910be9 0xc24006471f95c2 0x3be077800c8613 0x3206bc29101ad)) (q (w 0x55400640eb81d6 0x36179800c82ab 0xa466578c950725 0xbce2f786550e99) (w 0x20d60ee8a690725 0x3aaa41bc18d0541 0x358241dca530672 0xa340f08bab09aa)))) (q (q (q (w 0x2a6470341e18db2 0x361a146c2e90672 0x37f40ad82e70bea 0xd041268bdd027a) (w 0x298c18d85bd051a 0x22d46b08423095e 0x208415c87dd00fe 0x22dc36c8803056e)) (q (w 0x173c29f8ce68beb 0x1ccc1ea875b0f46 0x5140c7818d1756 0x37f40ee8dad05a2) (w 0xd041268bdd04c6 0xc3c11a85bd051a 0x1604257890514c6 0x1f403f88b5115a))) (q (q (w 0xadc41082b90fba 0x7842fa88b70db2 0x98e45881b91006 0xbac5d1868b0dfd) (w 0x368c545868519fe 0x2eac64a84d10922 0xffc20e89b3175a 0x22dc32f85f504c6)) (q (w 0xadc3ee882103c2 0x21bc45684e70572 0x1fc45a81b91162 0x98e42b81e18d92) (w 0x3dda2e7cd770a65 0x161c13045f581c2 0x20f632f858d0446 0x161c1698b230b09)))))) (q (q (q (q (q (w 0x2ac470382230bf6 0x161632f884714c6 0x190633882830c81 0x21dc04f813b074d) (w 0x25f4083817102da 0x624326832f1d8e 0x11fc21d8aee8313 0x21063258bb2907f)) (q (w 0x5560aa816f0861 0xcfc25284a31745 0x10c632f86850d06 0xbb40ec820d1c0d) (w 0x35e43b5420d831a 0x210e070811f0dc6 0x8c43382b90fd9 0x23142bc88b4908b))) (q (q (w 0x34ac69f8c1c8af3 0x37cc17d86d114b2 0x215c3fc847f1be2 0xf3471a484980fe) (w 0x11dc6ca84af089a 0x194c17d8c7f19be 0x11de40281170876 0x1f7c51682b71045)) (q (w 0x216444a84770906 0x11de2bc8849114e 0xadc4228a2d19a9 0x228c23b802310ce) (w 0x343a23bc4770046 0x11da241c27b0c72 0x8a41168231046a 0x8c670b84fe845b)))) (q (q (q (w 0x7ec3e388e915fd 0x11de0c68e5283f7 0x211632a874d1161 0x1672424c58b186d) (w 0x20340b5484b878a 0xbac5458b5109e2 0x5ae32f840f12ea 0x1d440fe81911095)) (q (w 0xae442b484b83e2 0xc8c2a38340909b 0x136c5d5484f8d86 0x29ca26dc4271962) (w 0x2f7414486710a8e 0x151e18e8803109e 0x1f743dc8c1b1125 0xba44c8883a909f))) (q (q (w 0x1b0c4018bc709b6 0x12bc453884f063a 0x1774354865d18aa 0x22c436181e10a8e) (w 0x397c45a864d063a 0x22c436185470bba 0x1a0a0f0c857109a 0x2c7c43844db8c46)) (q (w 0xa740c6818f0c4e 0x94474945478542 0x20ee67e87ec9007 0xb7621f843d05b9) (w 0x1aa2426c06113cd 0x3dc22a484f862e 0x33946d08aea90a7 0x117a437c7c310c3))))) (q (q (q (q (w 0x12d42e083731472 0x21c63648818896b 0x1ec2146c28d0681 0xed428047b18db2) (w 0x424243864f07e2 0x11fc21d8c27099e 0x27ac0cd86168213 0x133c07c847f0876)) (q (w 0xe320cdc1090fa2 0xed6226835518ca 0x10ec23a8367103e 0x66e267819b08fe) (w 0x113425083551761 0x802243c43b0c5a 0x109422484871912 0x1fcc30b88e507fe))) (q (q (w 0x37440f847f0876 0xd9c1da4201899e 0x133c10080f908ea 0x1f4440f847f0876) (w 0x10ec227819b0212 0x179c3d7420188fe 0x8046f8835514da 0x4243e8819b105a)) (q (w 0x31aa084c47f103e 0x34a4094419b8d82 0x1f444e982b314da 0x34ac36c882d1286) (w 0x208466a84e7103e 0x8062f487af0212 0xf1c1dac2dd089d 0x4e4438448788aa)))) (q (q (q (w 0x20a4159812900e6 0x1ec4416881f09ce 0x4244108cd5003e 0x804243881701ba) (w 0x20947868564890f 0x10f416e8c3f079e 0x20b41008455089e 0x4244108cd50f62)) (q (w 0x3c415987d085bb 0x98441e843508c2 0xf9c273881b1052 0x33543d8882d003e) (w 0xb7440f81091042 0x12bc1598460887b 0x139c07884ff0fa2 0x10f44128aef0866))) (q (q (w 0x20b410083b90752 0x208440f8cd50f62 0xb7616e84870212 0x80416e84710891) (w 0x4aa100c4870f62 0x20a437e81390dea 0x4e666a8215003e 0x4fc07a8c3b02d9)) (q (w 0x2f7216ec4c9143a 0x2f1c1a084d30dde 0xacc41686d90d6e 0x1b2416e813901f2) (w 0x208466a84e70fe6 0x207c24587d10212 0xba440c831b0402 0x31c43a783108273))))))))) (q (q (q (q (q (q (q (q (w 0xacc1908c7485bb 0x206c66a801f05ba 0xace1b683691052 0xacc190cc791b45) (w 0x381c32f8685078a 0x122c3e8801f0272 0x20a440d84e719aa 0x2084100881f06d2)) (q (w 0x20a419042b38212 0x1a141e284e71036 0xa7221ec01f0cbe 0x167c36487a118be) (w 0x118600f84e71036 0x10f4230881d10e1 0x1a141e282db1032 0x7c09c8e070cbe))) (q (q (w 0x206c66a848b0fa2 0x20841b7836d06d2 0x806100881f0212 0x804159832117b1) (w 0x197c34283c506d2 0x207c00f81391c0e 0x139c084882119aa 0x2d02100c8291036)) (q (w 0x7c273881b1052 0xc443a3877a8567 0xacc5ec84a705b7 0x2e4c2738e07078a) (w 0x197c09c86850402 0x4244108cd5003e 0x20a41f38da28643 0x381c1e284e71036)))) (q (q (q (w 0x4e4342881f1726 0x208466a801f0cbe 0x3cd430c443d8212 0x368c5ee826507aa) (w 0x119416885bd1032 0x1b64159832114c6 0x8045c9843d105a 0x1a141e2858b0fe6)) (q (w 0x7c09c8e070cbe 0x139c084882119aa 0xaca100c8291036 0xf14100890518f2) (w 0x197c09c8e070d0a 0x4244108cd5003e 0xc443a886c88213 0x1d2455d802d1032))) (q (q (w 0x1dac39f8c410896 0x206c41489ed0946 0x69448286891812 0x42441184b70cbe) (w 0x1a1209cc81f19aa 0x128c16e863105d6 0x207c1b68139130e 0x302468d881b1052)) (q (w 0x12dc32f81a5120a 0x4244118cd5192a 0x1b94421829c8273 0x8042008cf48403) (w 0x10d407e86c9103e 0x260423288190c52 0x12dc34481a50272 0x335440d88290cbe))))) (q (q (q (q (w 0x1bb209cc1091046 0x68c0f942018096 0x4e609c801e84cb 0x1f42029c42700a5) (w 0x2ba09cc1391286 0x57402e83f10122 0x11f44dd80dd02e2 0x194c08b84af067a)) (q (w 0xc3c11a881914c6 0x8a452984a5103e 0x9c16140af8fe6 0x2bc48284af1032) (w 0x12941d18733015f 0x128c40d865f16ea 0x1140cb42b39052 0x37c41286ed08de))) (q (q (w 0x166c40c80dd01c2 0x128c1d182b30b9a 0x10ec7038685094a 0x20a440d81391042) (w 0x424411865f16ea 0x2bc4104197803e 0x14c5ce8614815f 0x1ebc06e8a1d104e)) (q (w 0x1674208833d1a42 0x2a2c27b84f3105a 0x1bfc3c980af1346 0x10ec40d88290e5e) (w 0x2dd440f81391042 0xba408488230cbe 0x12cc0b240af85da 0xacc61480ae8567)))) (q (q (q (w 0x208c00f881f032e 0xb0c14240af8212 0x19540d284af004e 0x197c09c88210876) (w 0x424411801f023a 0x2f445ea8964832f 0x1e4c3ca8ba30dce 0xace33f859d16a2)) (q (w 0xc3c1ea842d02e1 0x24143728115013e 0x206c25184eb0a82 0x4e441081091046) (w 0xeac30a42dd85d2 0x206c3728491050a 0x47409c88210caa 0x207c084882316a2))) (q (q (w 0x12bc16188188643 0x10ec02982dd0642 0x5d43d781391042 0xb760848823004e) (w 0x128c33f82230dfd 0x20b40b5840f101a 0x208c40d882905ba 0xbb440f865f0212)) (q (w 0x5ae057801f032e 0xff20cbc4d90889 0x18540538421004e 0x20840cb81091046) (w 0x127414242dd8272 0x65c16e813f0643 0x8d4322882d00a6 0x13ac53189050b7a)))))) (q (q (q (q (q (w 0x5ac70386850946 0x195405781750f5e 0x47432f81391042 0x206c0848823003e) (w 0x18541d58818815f 0x14c0cb8321027e 0x208408488230caa 0x14e40f811d0272)) (q (w 0x20b44c1840f150d 0x208460d87af00a6 0x9f414e881f0272 0x14e084882305d6) (w 0x2fa438b85150331 0x38402984b917a6 0x1d44342829d094a 0x7c41758e3704fa))) (q (q (w 0x208c40d8829015e 0x7c32f81390212 0x7c64e87d0803f 0x7e09c88210876) (w 0x5c431982651255 0x4541bf80ab08fa 0xf3c61f876d032e 0x57415486570076)) (q (w 0x3dc39582a7143a 0x4e4410843b0fe6 0x1f6400fc01f0077 0x2be18285a080a7) (w 0x114c1aa8b7f0f5e 0x208c40f843b01ea 0x20c464f87d10212 0x5ae09c8821003e)))) (q (q (q (w 0x306c132c4af1389 0x18b42d88cd285bb 0x5c423e892b063e 0x1fec14243218876) (w 0x2742d78a870906 0xc8425781971306 0x19543f9809f05be 0x208c013840f060a)) (q (w 0x20c464f87d10212 0x4e44108115003e 0xcf67138ba68643 0x274c0ba8c1b185e) (w 0xdfe40d88290f5e 0x89c413858b160d 0x11f4495864f0122 0xeae3f982df02e2))) (q (q (w 0x24c18c83c90179 0x15dc1d584af032e 0x27c19082df035e 0x16d43b6811506fe) (w 0x1fcc2f7840f004e 0x424411843b0caa 0x4e44108c9f0fa2 0x7c418830502d6)) (q (w 0xec40f80531066 0x9c53d882c804f 0x7e00f88310fe6 0x7e00f8fa1105d) (w 0x2eda013c75f1679 0xee2df880d1aca 0x14e591822b176d 0x22ca013c73f004d))))) (q (q (q (q (w 0x112205ec8a11216 0x1fdc0ad41098b5e 0x4e63368693027a 0x295a0b5c0f50381) (w 0x2d20cbc1cf0caa 0xf8205ac76b0836 0x70665785c9097a 0x4640e2832b19a1)) (q (w 0x151c4c68d808233 0x189c13e827f031e 0x802115c29d0542 0x861ca838d0042) (w 0x1fa43d58aa514a1 0xc660fe87308403 0x215a190c04f15ad 0x67c00f432b80fe))) (q (q (w 0xdfe4e88ce8833f 0xeae25e8caf14b9 0xbcc54e858d1171 0xfa430d43e184aa) (w 0x39642ea84dd184a 0x34921f4c55f0d86 0x20141f4441b89c2 0x32c46ca43e98836)) (q (w 0x20146128a3716a6 0x192419186a90cde 0x1f7a216c6c30baa 0x2a140d88a090572) (w 0x18e417c86c9070a 0x7c44a86490d52 0x17541918bf310b2 0x106c1f488b90d86)))) (q (q (q (w 0x2e621f4c42d0ace 0x189c6fa441b85a6 0x83e1078db3053e 0x2bc5b68bf706c9) (w 0x1eec17480950a22 0x3652216c19114b6 0x89a21ec4df09b2 0xc5c1a0444584de)) (q (w 0xf8c30244618d86 0x120e1168eb688e3 0x2c1a243c40f1ab5 0xa44a744a18b26) (w 0xeae1b483aa89e7 0x215a2a0cb3f10d5 0x122c74145478046 0x131426583b68acb))) (q (q (w 0x179e2ad82c68b3b 0xe5230ac72b03e5 0x13f400e83ff00f2 0x167423f86d90f1a) (w 0x1e643c5834d06aa 0x13f61a68c2106be 0x13f627e8f7911c9 0x1b222cec2b90f9d)) (q (w 0xda463887271c7e 0x167403e89bf127a 0x167615b801f1cea 0x30843d3893d003d) (w 0x4cc2ce87a48c2f 0xee41aa83430f0e 0x1e7c1af878b0f12 0x20522cec34d09fa))))))) (q (q (q (q (q (q (w 0xd341e3859d1cca 0x1e41b6838e8b3b 0x180c6718c210f4e 0x6141aa835317c2) (w 0xffc27e879f069a 0x742ce83650f16 0x185a1c7c7990852 0xe3c301c56d0abe)) (q (w 0xd543cc878b06ca 0x167427e879f069a 0xd543018798871f 0x18c4044603869a) (w 0x1fe44df836706da 0xd340c28355003e 0xca427e879f0c06 0x122c28340638f16))) (q (q (w 0x1b641a680630f9e 0x16741b2838f0f32 0xca613a879880c7 0xd947bc83a51121) (w 0x162c0ff87990652 0xd541a687a716aa 0x204c3cc86cf0f12 0x1e9c2f3801f069a)) (q (w 0x1e7c4b9878906aa 0x7a194c34d1026 0xba4235856710da 0x1b3c13c8d3f111a) (w 0xd945bf801d06aa 0xd543cc83290f16 0x204c03187b50f12 0x32341c84329869a)))) (q (q (q (w 0xd9c00e89bf003e 0xd4c3cc855916fe 0xd340c28b7d06aa 0x2cca1c7c0630f6a) (w 0x14843a8868b0426 0x2dfc0c8886d1bfa 0xe3c2b3801f058e 0x4cc3cc864f0f16)) (q (w 0x1e243cf83550f0e 0xca603187b50652 0x7ae3cc81eb0fe9 0x7aa0b2cc7902c9) (w 0x2dfc00e83651ef2 0x18c3da83550f16 0x7413b85ed003e 0xd947bc8b7f074a))) (q (q (w 0xd340ff87990f16 0x1ed45aa858b003e 0x1e243d3835500c6 0xd5419487a70bce) (w 0x30443e741eb8f12 0x720f5c34d03d6 0x1e2c1b28f2117ee 0x1ed443680f105d2)) (q (w 0x1e24164801f00c6 0xd343e78ca106aa 0x2dfc569801c83ff 0xd947bc8087079e) (w 0xd543cc81cf0f16 0x7fc08e80630f6a 0x159c44087a48653 0x19c1c8836d1012))))) (q (q (q (q (w 0x9d41a683530182 0x3de43cc8329003e 0x1e2c5bf801d079e 0x18c3da81ff06aa) (w 0x7ae0f5845706ca 0x61c07c8e5d0ff1 0x19443d241ff830a 0x1e2c3cc855f071e)) (q (w 0x1214376432983d6 0x7cc06f80e10896 0x128c17483a30ed6 0xcfc5458e07094a) (w 0x32b21c7c0dd0cbe 0x4aa242c79905d2 0x1bb422584ef1692 0x128c1d1876b0042))) (q (q (w 0x187c3438479094a 0x37c07084850d06 0xe3c40a8b7f003a 0x308419487a70b16) (w 0x61c03187b50f16 0x1e1c1a1835516fa 0x3740c38615069a 0x1852010cb7d069a)) (q (w 0xe3e1a6818716fa 0x128c3308cff1709 0x38437687970746 0xdc4204838f01be) (w 0x7c4df8bad06d6 0x1e9c0108be10ada 0x1e6406e8c210652 0xd541a187870266)))) (q (q (q (w 0x144403187b50f16 0x7a010c34d03d6 0x2f841df856d175a 0x1e44545858b0566) (w 0x2474176848505d6 0xd0c3c381330f32 0x1e2c5bf801d0a22 0x1ed41aa81eb069a)) (q (w 0x13bc50142b380c6 0x13bc1ca4329975a 0x9dc0f68067025a 0xacc194801f0ada) (w 0x740c28b7d0f32 0x7ac1a6878b16fe 0x18e03187b506aa 0xe3a12fc25f003d))) (q (q (w 0x84610806301ee 0x399c4094021869a 0x7ac1a687990042 0x18e2598ae68043) (w 0xc3c34d84211d19 0x2b445e3865d076e 0x214446830518b2 0x7b450d811d0d9e)) (q (w 0x22240c1818504ea 0x2163cc82c90596 0x2d945a7806309ed 0x142c0ba84111836) (w 0xedc0538eec80c7 0x3164639866b0c1a 0x18c00e86cf12b6 0x2142b387a70f16)))))) (q (q (q (q (q (w 0xd0c3c387990592 0x1ed401089e10f12 0x116a031c78f199e 0x1e241778c7308f6) (w 0x1e64367802113c2 0x18e3c78063003e 0x1e3c0318c3d1029 0x18e3c7879914f6)) (q (w 0x85a042c6730e49 0x133c21e41eb8c9a 0x516102814483db 0x2b3a102c0f50549) (w 0x109c3fa4217874a 0xace3348b3a854b 0x3bf2164c57d1bfd 0x15f44c343298af6))) (q (q (w 0xe3e2bd8ba2869b 0x25b21cac3f707d5 0x6407543b794b2 0x14e117805281d7) (w 0x176a117c5c70c89 0xdcc0e04325864a 0xdce2c98bb48383 0x8fa055c0ab048d)) (q (w 0x142c024423f8676 0x91e33b85a88093 0x7a1f5c5131429 0x99c00f443d8ade) (w 0x9a6134801e84cf 0x7a12dc25b003d 0x9d400f427384e6 0x11e62b6801e84eb)))) (q (q (q (w 0x7a23dc563003d 0xb2c00f44858ace 0xade15b801e8597 0x7a13bc277003d) (w 0x20c00f425d84ba 0x206040801e8107 0x7a0f3c1e7003d 0x70c00f41bf837e)) (q (w 0x6760ce801e8387 0x72a00fc1a1003d 0x73c0e641a1839e 0x6a60e781a88397) (w 0x6aa0d7c1cf035d 0x73c04441ab839e 0x7360e785768113 0x15c227ec1cf0ae9))) (q (q (w 0x73c0434507839e 0x73e0e78284810f 0x16ea142c5ef0e99 0x17bc0cb45138afa) (w 0x10c66f38430832f 0x148617684771c0d 0x241453182350862 0xb0c27084af0f22)) (q (w 0xd3c09983430f0e 0x359c6ca806306a2 0x42c3d4807d0d92 0xecc1d383510042) (w 0x1e2c23c8511075a 0x1e943cc855f0f4e 0x87c0d482a88217 0x841a984fb0a62))))) (q (q (q (q (w 0x106408583ad0766 0x14c410f81a88217 0x172c629421f8a5a 0xd3e23c8530846b) (w 0xa82064c0c901c5 0x38cc07143a7940a 0x1a0c3118a06875b 0xe9c0c585330b16)) (q (w 0x1d440268a34874f 0x644504868b1b5a 0x26343d343b380fa 0xbac14c855f03b6) (w 0x1e241d3821f05da 0x280c4f880df0766 0x1e643c3834300fa 0x353421d83530042))) (q (q (w 0x1e2c60887a900c6 0x1fec0e744318832 0x61c0c18185069e 0x843cc87890216) (w 0x42e6088c0d06a6 0x77c0ed899b19ed 0x61c03e878a830f 0x4cc3c381910ea2)) (q (w 0x1ea4218817500c6 0x42e20c810b1822 0xd3e2de84eb14c5 0x42c3da80211be1) (w 0x1e940c882b68217 0xc6c3d244318542 0x9346d782748a5b 0x1e6421882e90682)))) (q (q (q (w 0x10c62968c110f52 0x87c0d4860f0a65 0x1e42137c27504de 0x162c3068e071cca) (w 0xa840c585310a66 0x1e24137834105d2 0xd4c010852d0862 0x1e2c3cc86d900c6)) (q (w 0x381c5938a628ac7 0x2f1c3c884af05d2 0x10a413c8d3d18ba 0x159e3cc86d900c6) (w 0x15b61268dad04e9 0x12bc53185bd0519 0x18c73285030f22 0x2f3a2b7c7990db2))) (q (q (w 0x15b42b7841d0846 0x159c00e809b00f2 0x3743c587890a5a 0x30443d485630f32) (w 0x18341ec87a6803b 0x61429885331072 0x114c21983510306 0x1e6436c880b003a)) (q (w 0x42c3cf83530042 0x762b180dd0f16 0x10cc1a881ff1aa5 0x1e2c247844d0f4e) (w 0x3044010879909ba 0x7432a810b0f3e 0x123c4c284308307 0x195408580210f16)))))))) (q (q (q (q (q (w 0x38ca0c2cc11003a 0x7fe14d8afd0c52 0x2fcc0c181850f11 0x60e3cc86c30a5a) (w 0x1ca407e891b0d75 0x197c188874908ce 0x61625b89051812 0x6141a8c5cd1bc1)) (q (w 0x12dc4828c090ea2 0x743da81830f22 0x30443d4810b0f3e 0x6161a1878700c6) (w 0x9bc306860b0519 0x6443c4821f0a66 0xc3c0c2818b0832 0x12dc68d89050b7a))) (q (q (w 0x843cc81830f22 0x743da806306a6 0x222200ec10b0f3e 0x1b2400ec01d181a) (w 0x374c3d140218f4a 0xdb44ac8a9f086a 0xd5415440639a8a 0x60e1e08ae68217)) (q (w 0x1bfa0c2c5a7186d 0x129425c84e9101a 0x1b3c4a9426f8cbe 0xd0e12a8dac851b) (w 0xd4e2d2835f0a69 0x9d436c84790c39 0x23ec2de884e87b3 0x1066408898f1a8e)))) (q (q (q (w 0x142431a862f1166 0x1b144c788fa8863 0x28f2226c50911ba 0x106226ec7c719da) (w 0x18d4284819d089a 0xe9427d85350c5e 0x37c445988dd0752 0xf6447988a106be)) (q (w 0x106624483d10796 0xd7c6f880990861 0xf2c1ec88f31142 0x14ca218c48907a2) (w 0x237421881e783ce 0x106424483d106be 0xf440f384188863 0x14244c741e786be))) (q (q (w 0x10c436288fb03ce 0xd7c6f888b311ba 0xf2c1ec88f31142 0x22820f3c48907a2) (w 0x1a440b643cb89ba 0x2044732892b11f6 0x114c068c0d301a2 0x16cc01088f3087e)) (q (w 0xf4c04180810b4a 0x22cc13984250182 0x1224450835f1be2 0x108c2d283d881a7) (w 0xd7c0f383d287b3 0x79c76983ca83cf 0xdb424587eb0752 0xd7c6f888b311ba))))) (q (q (q (q (w 0x12241ec88f31142 0x23741b683ca83cf 0x16bc3eb80d31142 0x22cc1ec88f303ce) (w 0x122c3f5835f1be2 0x72a069c48911ba 0x1b2443241e7813e 0x8220cc48907b3)) (q (w 0x2a0a068c8a101a2 0x35dc0688431938e 0x37c44598811043e 0xd40198cb481a3) (w 0x93454d88fa8067 0x34401980c11cca 0xf2c24488dd0832 0x1f5c2d988f309fa))) (q (q (w 0xdb42c585a50792 0x1fac069886500fe 0x22cc46e88a10916 0xce244835f1be2) (w 0xd601c81a90d91 0x54c0a682e71d89 0x3aa401a85331aee 0x108c1e980990db2)) (q (w 0xdb440883cb11e6 0x122c3f580d310ca 0x37c445988dd1142 0xd6019848906be) (w 0xcc01a84251ec5 0x1d6c673403386be 0x1d6c2018a90806b 0x1ac22586ed0ed6)))) (q (q (q (w 0x33c4355409980e6 0xadc43240d18d5a 0x54e07a8ec681a7 0xb9e3b984310041) (w 0x1f1a20cc4891022 0xf4c2c584191e5a 0x34c1d4821711e6 0xcc244835f1142)) (q (w 0x14cc10e81a88833 0x34c287841907a2 0x10661af84890066 0xf461e880390a65) (w 0x113604480f50085 0xbd473282490659 0xea410b83a50b42 0x143c1e883d30b66))) (q (w 0x149c121424986be 0xf4c124844d1cca 0x1064005838507a2 0xea410b850f074a) (w 0xd7c6f8848b01a6 0x92601986510912 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,1805979735667294212),(6,8744788131264694026292),(8,119860593524869),(9,2040039),(11,119860593524871),(13,119860593524883),(14,80273342496821),(15,125905155432488),(16,9798992004),(17,16979533911),(19,17614339972784909714679224528248799298),(23,12281839688),(24,936845489248256133),(25,8486533721930684014712),(26,15052993564246603268100),(27,2843679890543088337003213350291448573390299269),(29,572019281995890735),(31,14497235077),(32,17047003262),(36,463926289104052231),(41,69825900978223),(44,17614360203194986275473738957488185362),(49,171520924209432253768833766933943132823556),(50,67404920101851525834408071),(55,136904097587362),(63,16980385975),(64,79723788034088),(65,79723788017704),(66,14698602683),(67,684622468900487209),(68,83572548509737),(69,131956429430928),(70,1139537163924217958),(74,1139533865389334624),(76,153825244147672148165283821447890308579337),(77,120406456533124),(78,7564011843719093428337),(80,71938096854073946101915783),(85,628946083992652248634367795335),(87,16979730565),(90,152464114680003253823326610698850307424272),(91,97317651923089),(93,563012081197359145),(94,9150548896857805537302),(99,1010191112391524742975638306882),(100,373811964620619780),(101,314474553079705560948094083081),(104,633902378211953671195803877538),(105,16643981352),(106,2028404386586195586886435954958342),(107,8523359615945275932725),(108,7969556451925133008937),(113,108097937136992260),(114,631419243840500862888850063522),(115,262470492037476332791513939984),(116,170158797699039872445431060293658591100953),(117,1148539960636350516),(119,103365100068916),(121,125908578148485),(123,1220660),(127,1148550411634647254),(131,1148531717184864401),(132,9335133495515099644110),(133,14428971060),(134,631416522429119541329473060934),(136,2576175538225075449395465035399212),(140,968374537145409671),(153,80273342496881),(154,1139537709519003701),(156,1139542662422429883),(161,38388006936216145125294124),(162,120409074098350),(163,118210050556051),(164,115461875605637),(165,132503030743188),(169,1116993323036483704),(170,77077212084469148891095092),(176,5192915901400552931151704545722501),(177,114362028408977),(178,563003285842657312),(179,797177268970749977),(181,118211325599877),(183,1148539962515472529),(185,40878142403238240929875604352962658329),(189,170161456337575601869779096912309474443270),(190,68725651152941),(191,1819488887564034066),(192,218259904036963),(193,37480611536681379444596802),(194,1085494519158644900),(195,2535578531065519451496867065626632),(196,5172628539734697185774288241721464),(201,138847336247944987162983787179521521811460),(203,69215467793954101220679697),(204,10773348923201055662084),(205,1148550411231813822),(206,125905692565544),(207,125905154768936),(208,819750800901324841),(209,125905692565556),(210,563017030140936269),(211,125905155432500),(212,774709854475821097),(213,1026915284113858601),(214,633902377990552206066352316566),(215,1026911433608568873),(220,123707339964488),(221,628941248031083339339705532558),(222,14430085253),(223,127005338427432),(224,572025879065714767),(225,127004801294376),(229,1035923583015108649),(230,1117024664621449257),(231,1116992773346992169),(232,4501446954582133850135),(233,1108009218291195975),(240,140202094755926),(241,65799361937179488204363274760380432425),(242,32989308690452),(243,8486285992060509085737),(244,9076798001593970188423),(245,140754602909879),(246,122609976574048),(249,846774597487591476),(251,1806001728584532012),(253,9150364261369926058000),(254,68726724976693),(255,250090184876452825080101412900),(256,72541157635654984176836632),(257,170161456479584663999728471862468642512942),(258,119861264629893),(259,102266259734690),(260,29140346839060),(262,4686035973815725793318),(263,307041170003511150204105900052),(264,4685981958108189401125),(266,328791911534084101),(267,1085494519159013581),(268,140753394712749),(269,14698610836),(271,70126147164355527891656745),(272,140203907621071),(273,572024230469533775),(274,138554371768461),(277,18777495630917637206067979594068467732),(278,4686031507602916499503),(279,314474553079813667132507963450),(280,68010268680509274502537241),(282,572024229798363183),(283,2089179),(284,12684795956),(287,76171219011327288455700642),(289,628947897750361596845895565510),(290,4612127419023585878035),(291,1080994212629946490),(292,567044548076881278219538333749),(301,11879702568),(302,97318524297256),(303,426024),(304,21104030014092485080541358225508368450),(305,123709420339286),(306,4990005140187314409279371438399496),(307,11879686184),(308,97318390079528),(309,1148550411634589886),(310,12282388532),(311,172884213875445636570832106997983241257004),(313,11879456808),(314,16174686248),(315,132503030603816),(320,1751949738842415122),(321,12550823988),(322,9150616447001911697425),(323,53332421566486),(326,139104396026044),(327,9445881510652964200638),(328,572025877454987272),(329,876630),(337,103363824894065),(338,132504909652104),(339,14429610036),(340,14430011444),(341,2150158270771006118239077379776518),(342,88859811116179601865359365),(343,16949604221003732905445971806512021510),(345,9408979014206577369250),(346,563009333156831302),(347,1499176),(350,16711868612),(351,15101255732),(352,4169401060405856100425),(353,999917328870719671),(354,1253428),(355,15301247017),(356,38085258954455229361668140),(357,2039848),(359,10335977524),(365,191869007380526),(366,40878122108415084103726418137956098056),(367,797226204553945230),(368,125354057506916),(369,17114603735),(370,328784215422476295),(371,7674669782465156055172),(375,17181941812),(377,8449153783441192722449),(379,17181941979),(380,1040435979809603719),(381,139100905914530),(382,572019281391910959),(383,17614360255194815524008566988963258377),(385,75867696095160893629923471),(387,619044376919470622146894938165),(388,9335083923479846879284),(389,999903583162998919),(393,1148550411634614491),(394,9408924972111030050978),(395,140200551743650),(396,122106119953543011462660140),(400,3173159772537013551108),(402,9076725928604957065360),(403,131404458352765),(404,33853944789819433645621292),(405,139103322161238),(410,4685909891719736008721),(414,21104009714349000574407028483975020552),(415,572024229798355023),(417,4169419053360532824072),(418,123314603001751481291939888),(420,125908578574489),(422,277332120254960645426268094510),(423,8818115693111828783137),(424,314474552821343049278430756884),(425,1085495068914720932),(429,1787970838340345860),(430,1459221259950268420),(434,125358017388676),(441,97927603583770076715204657),(443,12027664488512367419398),(444,12027736546106405347334),(445,12027736550504854511622),(447,131951059804241),(451,126457663250566),(455,277331515718263861816842534956),(458,851269400082391181),(465,15053020595190753755202),(467,69219342047122519245684789),(469,5460808271696019185737),(470,215426351327753424556846628868),(471,16711950551),(472,283753167957860360),(473,170158797780117511030789220672765228630020),(474,118761081897108),(475,1153045214162247825),(478,51132458672198),(485,9150233644884560494617),(492,16643981364),(493,1085481871016599694),(495,4686022487208381456452),(496,554634920996334345693578993681),(498,139104395984992),(499,572019280922140745),(500,1148550411634606176),(501,7969556449176353939497),(503,20771662150581448055358514477337526316),(504,15436669071),(505,9408924972660920082594),(507,12819341474),(508,113812205420694),(509,1148536116372553878),(514,328785314464317460),(515,454909196123938857),(522,9445881516150522314959),(523,16980590828),(525,69826370838587),(534,344402976709967939655211772884622462230553),(535,1071984270166769830),(536,936837792666845319),(540,13503584177088541343790),(542,136905372803112),(545,1108007568621101203),(546,8892393596405767504012),(547,490925348289355796),(548,131956026753228),(549,14647043593583743614985),(557,140754468503700),(560,9408924948467973193890),(563,14499438108649850052614),(564,8523409190731657134287),(565,16980090932),(567,125908510998661),(568,33854018585813373099032620),(570,999917878962077846),(571,490921499461754888),(572,132506789388328),(573,128108608659496),(577,38387970114800438842490927),(578,132506789404712),(579,38388006967746293205311561),(582,563017029201076269),(587,572010484829118496),(590,122060220588186),(591,1459221260285812740),(592,4686036006804967260237),(596,191323345518685),(597,279806489139381418888288976900),(598,563005483926495240),(602,508963389251969103),(608,311992929976338370547801489474),(611,1035937327514755217),(616,68727664648261),(621,68726724984883),(626,9076811514592278274198),(633,166646381895917574),(636,56630687965263),(638,1117024664621465641),(642,436896997912944648),(643,1080992019110461481),(646,213861857525859),(649,171520924371664293196915263360373226676242),(650,37782953708079925550268453),(655,436896997912944672),(656,4686035973815725793288),(657,1080995317242536077),(658,140202833830071),(660,1031446924644434117),(661,9408879927867479441540),(672,548905),(673,21104030014092485154350856367310962754),(675,139102583701625),(676,72846303883324159557943441),(677,172883715414947216320500868356935667630124),(678,252565762797351157964002607108),(679,4612235519709502054408),(680,851269399746805896),(682,8523368647338216579207),(683,571997517196771931442973696135),(685,463926291520200745),(688,9445881510652964102334),(690,140752589643929),(692,9445881521099197178046),(697,1153060609002553489),(700,138546787385430),(703,1085494519158989007),(704,132506252460240),(705,2515281263461018213571061480964128),(706,38388006967750141965844546),(707,68726725271643),(708,62129789599789),(712,9334737104521325355032),(714,999896434928132238),(715,139102583201864),(719,110621398517234025747955790),(720,12617654405),(725,16980517037),(730,1540243),(731,454903699236659205),(732,67625804152854),(742,572025875709927444),(743,1062975419295498388),(744,1301576577401798660),(745,125351506649129),(751,2576170584953502769928000296812610),(756,123709555335313),(757,1144046262788145326),(762,238718270792998917),(766,4169450593401734242312),(770,33854018585804027250196524),(771,9408947495606993428642),(772,31133455808768452505837577),(776,463922444504342535),(777,633902075796053850299794325710),(784,563003285842878544),(792,4686035995257410584622),(800,9408947487359112798260),(826,548888),(829,125908578574484),(836,51682885181459),(837,3726571094802340061209),(838,119989688017884433942257673),(839,119989097659022580941733892),(847,508966138030661649),(849,16107348102),(850,262473514794756239832709087236),(851,68725651234869),(854,1153061708313116862),(855,12839496884085584511052),(857,968389382498730167),(858,69825095983126),(860,9408979014206107541666),(861,563017027187785773),(867,1085480221883375756),(868,1499188),(870,14430011413),(873,549493036447866899),(878,1751936540138848260),(879,17114521747),(880,1769950938648330244),(881,1787965337157812228),(883,1751958533056086060),(884,1823994134176776196),(885,3318039),(886,1842008532686258180),(888,56631426015279),(889,1026944425064693846),(891,3186967),(893,3252503),(895,262470492037476332793191841836),(896,3350807),(899,68177841971287),(903,3318049),(904,3350817),(906,3219749),(907,3252517),(909,3350821),(910,3186983),(911,8449626711987856973876),(912,3252519),(913,122060489080974),(915,3350823),(916,1769972931565568044),(917,1548340),(918,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(926,3350833),(927,14499618272979467206722),(928,14794766178158820032578),(936,68723436593188),(938,3219781),(939,3252549),(940,3318085),(942,3187015),(944,3252551),(945,131949919002691),(947,14942340130748496445506),(948,1062977070777532515),(949,14610298737421724516418),(951,224307217989731),(952,4685981958111478079561),(953,1499283),(954,1153061708849963198),(955,222108194734179),(956,3187055),(959,1010191112170163810792387452994),(960,3318109),(962,3318111),(965,80273342496840),(972,131951194325124),(975,963850593599782998),(982,16107004001),(986,1008886589873487968),(993,1010196855158174857030407831584),(998,1035947775090065607),(1001,97927603583770077184991302),(1011,454916893846347846),(1016,563012082607030308),(1019,131957302001805),(1021,118209782366374),(1022,12819284140),(1023,436900846270357521),(1024,8275532640176109835900290660417602),(1025,508963388110790697),(1027,215510721765392),(1030,572024230469304367),(1031,1148550408748613794),(1038,2576175538828173128982547298197510),(1045,2535581007852477025574502607208514),(1050,4990062091780815136696132941717512),(1051,270245117720600596),(1053,9297843639466133823521),(1055,1031448024357462222),(1056,1148539965200187542),(1057,1182071540700742911100902374766373612128714758),(1058,594280437755906915858330755089),(1059,563017031214809165),(1060,1085494519158571117),(1061,110016861775403971802210345),(1062,9076694405056833142919),(1065,14497120308),(1072,123615875086331373792002073),(1078,454900949786730537),(1079,20771479608897131142536899933054959641),(1082,2150098844208105591415721020260358),(1083,1117012568181407864),(1085,13429734148748914237484),(1086,52232104517700),(1092,1116972980930379896),(1093,68177841807427),(1102,15089828501747556081668),(1111,572019281995980887),(1119,20771378196848810874185394762438721602),(1126,8275532637455916043283586448203842),(1132,508946893221715985),(1138,15101255888),(1140,1116994974048518160),(1144,15369699461),(1151,463922444504809545),(1152,436896998114320454),(1153,16711991398),(1154,69827377741886),(1157,463922444504735766),(1159,113260906021007),(1161,572024230469492798),(1163,436889297707253777),(1164,1153025970024071330),(1165,51682885394454),(1166,563000534983155732),(1167,16846094484),(1169,140754603188460),(1170,7181492294),(1171,17114521753),(1172,141303955292256),(1173,12819202210),(1174,60480052568134),(1177,262472306053458114634320543810),(1180,140202833854680),(1181,17114603736),(1182,3800421132488487018521),(1184,141295700902008),(1185,1253416),(1186,10200875032),(1187,327704),(1188,9076811512942943682583),(1190,504463087085592613),(1191,108099036849946628),(1194,140202631938190),(1195,454903698095767557),(1199,8412399913481976782872),(1200,34155954870289455863111705),(1201,4612194980714175078420),(1202,69825498669118),(1203,1153061707440652496),(1204,572019281996005438),(1205,8523395679932774629508),(1207,140202833264782),(1210,69827377725500),(1211,454896551270432809),(1213,76775054650753708889129102),(1215,4612140932571314167849),(1216,572010484829143110),(1217,508960090515644448),(1218,14497120277),(1220,16711352344),(1222,2150190453584585897409895756611588),(1223,4685981958111545188425),(1225,454892702644117542),(1227,563012082606932016),(1228,11990861078954968186946),(1229,68726255132717),(1230,16779034843),(1231,8560329705974398378119),(1232,454917442998018089),(1233,508960090381426720),(1234,314470321470415540720478142508),(1235,1148553161084690594),(1236,140754200363223),(1240,4169401049959085973529),(1241,360328107062009881),(1242,7342313101425507639321),(1243,72543814246061062355009672),(1247,328801260268757017),(1252,508960089106333764),(1254,83014805782536),(1255,8707709976289488437393),(1258,74357461319989076585472166),(1259,69825297104947),(1260,108314513014917),(1261,70126220757660545743331415),(1262,1148553160883396798),(1266,16711860310),(1269,14497234965),(1270,4685981954812607651913),(1271,1044961022799282309),(1272,328785314934104086),(1275,623994319924237955880337088537),(1276,103365704056965),(1277,1121531563320582360),(1279,436900845800652817),(1281,328785314934104084),(1284,3726571094801937383449),(1287,252559716803036370987714134020),(1288,1031414484353220741),(1290,972833048876195881),(1292,1769619),(1294,14698381460),(1295,563017031214735452),(1296,563017031214342189),(1297,311992929939422362203222278210),(1302,328789163828887577),(1304,118761685811348),(1307,9445818464106941358256),(1309,495452589698629654),(1312,572024230469492830),(1313,14497120435),(1314,103365704056977),(1316,508967238280945737),(1317,309519165997544756919495245870),(1318,1108004270018969750),(1319,79167588868105),(1321,12685000866),(1325,508929300297359377),(1326,5460659632017125220422),(1327,463922444504735782),(1328,67627347927110),(1329,69827377872990),(1334,508946894630887441),(1335,572019281593229374),(1338,1108009218291196054),(1340,1080981565830127687),(1341,16980517026),(1343,572025879736934494),(1345,936845489248239751),(1347,7932460279799686045717),(1348,572024230469533743),(1349,69827377856604),(1350,8892371100950437871782),(1351,9408879933364500881543),(1352,11953940563712092479558),(1353,17614299425299583302691257629165535298),(1354,495452589698654246),(1355,8191178622027722571921),(1358,508966136420106257),(1361,9334899247853350002782),(1362,8855121781692070961176),(1364,8855473062466562695209),(1365,792725353370058887),(1366,1080943080238358569),(1368,69827377872958),(1369,262470492369517729969126883367),(1370,4612194980714644938793),(1371,85233956170207278378991634),(1372,563009333827960868),(1373,508960089106317320),(1374,508960090381459488),(1376,102266460979345),(1379,139104060145843),(1381,508967237811183693),(1384,16980336855),(1387,3173137230899041058820),(1388,307042076661112988414421516332),(1389,17114833111),(1390,4501460462632102674469),(1391,1564798),(1394,999903580948406407),(1395,37480611536681379444654146),(1397,15089733919008555704326),(1398,1117015317564457080),(1399,1031444175932506318),(1400,4169419068205819101221),(1401,562979093835259945),(1402,436862909092601864),(1404,8191322743263783567505),(1409,7584178256),(1412,16912310332),(1413,572025879736918076),(1415,1010196854899879905402200621122),(1417,140754603065569),(1420,9408965508355497582782),(1423,508963389318750249),(1424,1117010915222388856),(1425,69827176046639),(1431,109406776270856),(1432,140203907317936),(1433,33853833920188962826453008),(1435,1076416942367760457),(1438,98531217821736868141146180),(1441,11252991316006586122306),(1443,2662705),(1444,56631425687559),(1445,56631627227183),(1446,59380540940324),(1449,9408924972660920287408),(1451,2292179711394285029385142635282476),(1452,55531578957860),(1453,11732701255109542625326),(1456,140202833854672),(1457,141295700902000),(1459,20771337609746077662833545067477958688),(1461,463918595744276548),(1462,14430011540),(1463,77078097798420454123036742),(1464,4685981958111276752969),(1465,77380661150554418940813350),(1466,572024229395554336),(1467,563012082606710829),(1471,436889300592959505),(1477,90712930852872),(1480,100067437314064),(1481,51133398310982),(1483,1144011620587798544),(1486,1085494518219399313),(1488,441397847553171506),(1490,9076870067984973611171),(1492,8892375605650314944687),(1494,360328106927792153),(1495,887253111956381721),(1499,67627347927078),(1500,1139540459775164578),(1501,74961370777932934717407352),(1502,572025877320769606),(1503,32947139726638968994381890),(1505,1117012568180719693),(1507,1153054008510218385),(1508,2951807851951936446485),(1510,4686036002956072681524),(1512,122408425186410819356295234),(1513,119688342092277903713206338),(1516,69827377741871),(1518,132503634845858),(1521,2150170653798176453410861072367660),(1522,139104932700357),(1523,68726725288027),(1526,122058542899342),(1527,633902378359595187678180262094),(1529,17114734799),(1530,1144032512986611838),(1531,112712559526033),(1532,1085481871150817420),(1533,9445881521099734130863),(1534,792713258406576263),(1535,1153054008510218415),(1536,436892599463739424),(1538,563005485335814217),(1539,130307430326404),(1540,572025878663061551),(1545,1144014920800567422),(1547,9445849982155896750200),(1548,131407076188294),(1549,436900845800595473),(1551,563012083211083824),(1553,139104395575458),(1554,1148550411634221218),(1556,563003284903239712),(1558,887271255509114888),(1559,508960090381033489),(1560,74357424381469331744276614),(1561,103912372674652),(1562,572025879736918108),(1563,1085497268072390820),(1564,29139474259987),(1566,2089213),(1567,125908712800453),(1568,17614177713508382658974751463701684228),(1570,17114800353),(1571,140202833805527),(1572,15101255828),(1573,508946894765105169),(1574,1004372544281518183),(1575,563003285842878496),(1576,136904097587350),(1579,62128917127235),(1580,17181942010),(1582,1153054010859307153),(1583,67294743390343628106073905321132367893),(1584,2474706541639984282934696663859250),(1585,69825498636355),(1587,5839020054),(1590,391853304252145685),(1591,132506252411085),(1593,17181941996),(1595,1153061708313141438),(1596,68725852823612),(1597,1013429776952729672),(1599,9076770979996205965462),(1600,123153825849411),(1601,103365704106129),(1604,9076798002144061571207),(1605,136904097587335),(1607,9076838537839242788999),(1608,140752589619415),(1609,135805122830438),(1610,69827377619015),(1611,508960090515251217),(1613,14497235097),(1615,1761433),(1617,114905475432540),(1618,1130525566757953671),(1622,140203907317905),(1623,69827377635407),(1625,563017031214661709),(1629,16711868569),(1631,1085480221950484616),(1632,137454054760658),(1633,1117020816129425449),(1635,932341889620869256),(1636,9187564042126802657476),(1637,7932955736241568268423),(1638,140752589668433),(1640,7932955736241568268438),(1643,56629546967087),(1644,1148518522240155798),(1645,548904),(1646,1144046262788145329),(1647,1108005919353659542),(1651,11953940559863398596612),(1653,140202430939286),(1654,1116971880478351369),(1655,14462711280079942778886),(1657,4612235519709502054470),(1663,563017029805056045),(1665,563000534513369133),(1666,131957436235919),(1668,130298906689572),(1669,436871705521192977),(1673,262470492332655769768214151186),(1674,633902376145341804362129260566),(1675,123615100264526885496700934),(1676,4686036006804967399511),(1677,572025879535558743),(1678,20605184110273266148076768136177909768),(1681,16845930644),(1683,3468379737510098706453),(1689,1126004373065261239),(1693,463893304023654407),(1698,463918595274121235),(1699,495452590436966473),(1702,238713322386694149),(1705,463918595878494230),(1706,508962288800735305),(1708,1148555359436914863),(1712,1153054010859307213),(1713,53332421533776),(1714,62127776063527),(1716,140204511772897),(1718,1801492083522560018),(1719,999912929481638033),(1720,2576128491667288936085707345477676),(1722,140204712927415),(1726,119305065381912),(1732,1134986279256858705),(1735,32038674249289998237229062),(1736,508967237542551600),(1741,60480052158502),(1743,454892702778335252),(1744,391835709717291015),(1745,32040076413534073967444034),(1748,119687567288493311217205314),(1749,572025879736934462),(1750,454892702644117512),(1753,4575269945379467411500),(1754,572025878663061566),(1757,508950742452011053),(1761,572013783632502857),(1762,508960090515800137),(1763,391835709247488007),(1765,2150173129678439523142843855552528),(1768,1013423728363749521),(1769,1012666085185398941849200246788),(1770,1031448572636012581),(1771,1148555360645005502),(1772,563003286044237904),(1776,477416199010238508),(1780,4827785482278566801817606686490711),(1781,999908531435126919),(1783,123709555343455),(1784,15101255876),(1785,15101255813),(1787,4685936917166730846270),(1788,2150190453584401461496005454520324),(1789,1153061709118447799),(1790,328789163828871193),(1792,279808000370424893023302664236),(1793,1076482913400971337),(1794,4612194981816908029993),(1795,69827377856572),(1796,34155954870293305093595161),(1797,441403896880578610),(1798,30830043577577798159613956),(1801,4685981958111746515017),(1803,941292458992803865),(1804,495452590168531017),(1806,463922444504735795),(1808,4685981958111477964848),(1810,436889300727177233),(1811,436891499951816712),(1812,10847144905045612494854),(1814,896260311211122713),(1815,32040076255883895471611920),(1820,15089896041998809366534),(1824,16912449588),(1829,2576143349063638848935083852873732),(1830,62129655373895),(1832,77077913376036608451936418),(1834,7305658333200229924999),(1835,69825297096763),(1840,14610330271413866733609),(1842,17114603728),(1843,16980517093),(1846,307042076661112988413951754284),(1848,9445881521099398504638),(1849,1153061709118423223),(1850,391853304319385607),(1855,906210194089666827543739220009),(1857,140752589643992),(1858,69827377356839),(1866,10847149439983603220503),(1868,563000534983155748),(1869,846776797181935750),(1870,8043708257725960003718),(1871,563012082606833700),(1872,792729751416569992),(1874,1139506374109200529),(1876,105015642783906),(1879,8302016714654820188293),(1883,572024230469156911),(1885,418877101442629640),(1887,74961592098329422048968824),(1888,1842006885767995438),(1889,88255274419400942389723140),(1891,1116993323036344440),(1896,74357830281905344559308966),(1897,9150598490336890331256),(1898,1117016417612955768),(1900,1148554259388268664),(1901,9150233644883486449689),(1905,1153060608197116066),(1908,2150175607069896720337864199553028),(1909,62129655373872),(1912,1044962114592628775),(1913,631424986976148929156377723030),(1914,2039880),(1916,463924642386616327),(1919,1040432131183337622),(1920,1153054010859258061),(1922,14698053772),(1923,262474421489161483201370275844),(1925,9076838540038198648975),(1928,596757225156310956348273868950),(1929,4575269946479180365861),(1931,495452589698260999),(1932,140202699489462),(1935,117661570228367),(1937,1121524412534620260),(1940,2292174748450383325177172637827076),(1941,9445872480911237595281),(1945,2039860),(1949,7637807827212045525128),(1954,137998642552965),(1955,328780366661976081),(1960,8191178622027722571918),(1962,140202699489352),(1966,77380144830941916288123055),(1968,4169401049959085973511),(1970,130299040931876),(1972,140202833739929),(1973,328789163828887559),(1974,1130507972356915350),(1976,508967235126427693),(1977,62127776047141),(1980,125358352932996),(1982,140754468757692),(1986,81915294171144),(1995,16712073328),(1996,16711942240),(1997,9445872433076642422825),(2003,508963389520404559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2632530 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c29982551715 0x143c1248ed30792 0x1f41d4821711e6 0x122c3f588a101a6) (w 0xce244803306be 0xf4c10e80390351 0xcc43240398a66 0xce24483d90912)) (q (w 0x215c42e890b10a9 0x235412385ce8353 0x24f470285b906aa 0x87602088f706da) (w 0x72410381410041 0x21d440e4141838e 0x926175800101c2 0x1fb2196c4350c55))) (q (q (w 0xa40cc43858046 0xbac13e8751053a 0x1f521d4c7150e52 0x13450743d180fe) (w 0x255c094827f1bf2 0x282403e81911b3e 0x17dc02889b287a7 0x189c6fc851d141e)) (q (w 0x38406f8a0900fa 0x6446fe825307a6 0xc3c2c389048833 0x153c1a082230406) (w 0x231436d865f0b1a 0x10644bb82e9085a 0x93412983d301ba 0x21cc03e868b1bfa)))) (q (q (q (w 0x230434b8655117a 0x4a2129c8950322 0x82025c04b009e 0x3142081c1050206) (w 0x45c42c410589c2 0x27ba082c8c3020a 0x7e23d850f003e 0x28c220ccc4d1915)) (q (w 0xd7c15e442d86c6 0xfc40b841ed83da 0x10ec618444d88ea 0x137615c885888f7) (w 0x94460f82331325 0x79617581e489f7 0x164c3a88d170745 0xb242fc45279496))) (q (q (w 0x1d5c1ae42c98176 0x149c3b580011cea 0x2ff2296c58d0b26 0x9a404885638102) (w 0x298c3788be28acf 0x142c4d2869b125a 0x65428e456d8cbe 0x12dc30841958b36)) (q (w 0x15c656d80948adf 0x15d63258805134d 0x301a2bbc64b134d 0x31cc22d85a313b2) (w 0x3b4222dc0dd060a 0x248a2bdc485037e 0x1ae415984d70212 0x135e03f88548213))))) (q (q (q (q (w 0x16dc1c984f900c5 0x142c1b68609180a 0x178c13382068b3b 0x1aac35683410ce2) (w 0x14c40a4821e84cf 0x11220a4c6350c6e 0x72147c561051e 0x1054008801b002e)) (q (w 0x8220acf010aca 0x4600d80170022 0x9d45a98a37083a 0x5e2ea8313090a) (w 0x6e21185ad0c31 0x114c1a081cf0471 0x108c7b48619079a 0x19c40088ba517ba))) (q (q (w 0x39c42b084cd0c6e 0x19242ea831304d6 0x5400e4017802e 0x140211cc019001e) (w 0x11fc64843138916 0x79e05281e6879b 0x18a421a85f51881 0x134c008445391fe)) (q (w 0xc4c2b2cf011d06 0x6740c243138916 0xac407a8160830b 0x18d431e863b003a) (w 0x92c78580ad0152 0x1dcc48c85d9038e 0x2b618d86510472 0x3bca0b0c867079a)))) (q (q (q (w 0x67632684e1065e 0x138419781170359 0x8e61058dba835b 0x18dc6528c1908e5) (w 0x11ce32586ab0d5a 0x168e1fd8ceb0021 0x112224ac4951c15 0x2a0c05f80930146)) (q (w 0x109420f84488147 0x18e458c45a58146 0x66c3ba80108b53 0x29c00845ad8d82) (w 0x16de1198d8e8b67 0x16ee19184e108e5 0x2d5a1e8c3d10fd9 0x173e25184a50cfe))) (q (q (w 0x2dac1c984d105fd 0xbfe1b6840f096a 0x33ac2edc1070021 0x17b6054824a8bcf) (w 0x331c11383c90855 0x3952060c0910182 0xe0c0e18081022a 0x30a46d48982844f)) (q (w 0x29412e824a8857 0xcc62f181bf0662 0x3d82301c1b71ed5 0x79c487460b86e2) (w 0x6741fd81711eda 0x3aba0cec32f022e 0x9040e541e79582 0x90632082068397)))))) (q (q (q (q (q (w 0xc8c0c581670681 0x3420b3c72b03e6 0xbcc4af40d18646 0x3bc2306c255153a) (w 0x28b44d985ff039a 0x195412a841305e6 0x68c2d889ce8c1f 0x129455e461188d6)) (q (w 0x163472682028c2b 0x1884559461789f6 0x1b72310c40f1aca 0x1d4c373850d048a) (w 0x76c128818f06ba 0x1f43108a09145a 0xdbc1b6840f0176 0xb262fe82c8848b))) (q (q (w 0xdb4122859303fa 0x1f44d88bad0a0a 0x16c0e54245881e 0x39346d1868080b7) (w 0x17f616287d48397 0xe2c03d817709ed 0x188619788668717 0x84e34282130d01)) (q (w 0x114a0ffc19103fd 0x1e62317c07d0a0a 0x7231dc0810106 0x20404181570276) (w 0x7613b8cbf0126 0x84040c0930ac5 0x8213bc16b0022 0x3e00c800f002a)))) (q (q (q (w 0x255200ac08f198d 0x661c3806107e2 0xa8c31d8e9d0aa1 0x1ecc0878115046e) (w 0x3c07c8859122e 0x57419d8bee80c3 0x3d41b080971a46 0x45411b87990892)) (q (w 0x10ec00c847d021e 0x18ec00a40198c96 0x3e448b87b304e6 0x7a436f83fb0f32) (w 0x192c34b885915be 0x644a380158876 0x2b7c239401990aa 0x1a5c00c847f0d8a))) (q (q (w 0x5d47a34019856e 0xcc452982a2870f 0xe0c1c980790f66 0x54030847d06ce) (w 0x218c42a87d5081e 0x250c00c843b0c96 0x340c37f4015801e 0x25c0ae40619b46)) (q (w 0x5600a885888e7 0x3c29582370409 0x6421d847f08d2 0x112c1c84015802a) (w 0x14ae2c184f68033 0x3c2bb82b70029 0x160e07a846e802b 0x19060f8838f03f9))))) (q (q (q (q (w 0x249c322c655039d 0x1da43154657802a 0x62c0c780c90b16 0x794331827d03fa) (w 0xcec23940c98ea2 0x1dcc2d186a30f32 0x6740d68117191e 0x195c21d864b063a)) (q (w 0x3c2bb419d802a 0xcee26382c2835b 0x39020cec1ad0339 0x67400a82c70566) (w 0x6742fe41ad801e 0x42e0858aba8567 0x5403e847390c6 0x7cc1f685a88caf))) (q (q (w 0xaca0d3c1a70062 0x30fa159c19d0cae 0x128c1548a2307aa 0x1a5c22b84f709ea) (w 0x57c018813287ab 0x4f42d18ac1022a 0xffc1bf815517ee 0x3dc153823707aa)) (q (w 0x3c19186150e56 0x143c38f824087ab 0xfc40528c3f0022 0x192c23e817107f6) (w 0xf52120c00f0876 0x54163889f1136 0x2b040d3813287ab 0x4f40af8449022a)))) (q (q (q (w 0x5541918bf70482 0x1cac07b82a7046e 0xb1c1ea81750f6e 0xb14159889f0fb6) (w 0x21440d6819d002a 0x1b240078577001e 0x5562b88133833a 0xc8c2d181150545)) (q (w 0x1eec39580f717ee 0x542ba88c107c2 0x6740aa8895118a 0x11fc49c40158266) (w 0x30fc5b64015802a 0x5627080148267 0x2be20aac6cf0ae5 0x16c4568844909be))) (q (q (w 0xdfc2ff415f8b5e 0x57a0cec89f155a 0x106c6d9415f801e 0x6b65518a48834f) (w 0x29c1ed84df1ea1 0x90600781170842 0xcfc2e4836b14c1 0x1fb473387e08567)) (q (w 0x1eac18d815486ff 0x9446c841558fda 0x3c4c14f43d58b8e 0xd741ef43ed853a) (w 0x1e540c7838f0eb2 0xbac425875112ee 0x197c0f8827d03fa 0x1fea1efc4a3094a))))))) (q (q (q (q (q (q (w 0x8341fdc27b0362 0x2d24080444995e6 0x22844ff87c688fb 0xdec233875e8ae3) (w 0x1fac6be8c9a8ae7 0x21da2bac43b08ae 0x137c29441bd837a 0x168e03782bd0a53)) (q (w 0x18ec010803d0181 0x3a940ad85630276 0x244134830d03f2 0xcec57c403d801e) (w 0x306007844109b2 0x56e20f84250021 0x8843608d610021 0x13943168cc083f3))) (q (q (w 0x156c79142218882 0x26a421e801310ba 0xaf41aa82bb0daa 0x3c53d42698bde) (w 0xbdc26f8010861b 0x1bc15e86cb17ca 0x974750433b801e 0x5c423683fc884b)) (q (w 0x8ec11e808b09be 0x16bc1a08f2b0022 0xbdc7718695063e 0x219a11dc00f060a) (w 0xaec431885d14fe 0x3c03784af0026 0x20da11ec2690676 0x1114230426985da)))) (q (q (q (w 0x181c30c85dd14a6 0xd947bc83cf10d2 0x1b540d789a9180e 0xaec32382bd13f6) (w 0x3c21d8481007e 0xaf600785a2835f 0x21a435f85071351 0x4c15d81af057a)) (q (w 0xdac1b882aa835f 0x8f40d782ca8557 0x13ac11d8172835f 0x316432e843b1482) (w 0x230c45088f3081e 0xdf40e389d482e7 0x16bc43b817311ba 0xbdc329828d1dc6))) (q (q (w 0x3c1828f7d18e6 0x1a8c55587fa82e7 0x296c0ae87c711d2 0x64418688f30fee) (w 0x18e4336817311a2 0x1fac1828c7318b2 0x5ce0d781cf035e 0x46402a81fb1771)) (q (w 0xa8c5638ccb013e 0x280c0ba87c702be 0x228418288f30636 0x7a40104119801e) (w 0x1dcc294813303f7 0x3745b6846f15a2 0x466329843b0232 0x10c47b683c90d25))))) (q (q (q (q (w 0x5c45768093013a 0x1f1c47482a3013e 0x45c09c8a0302ea 0x228418288f30636) (w 0x2db208cc00f0232 0x1f408c80dd185a 0x230c0e788f31142 0x6bc0b986cf0fd6)) (q (w 0x4e618f83408233 0x3c1828ee304b6 0x12cc25c818282e7 0x60e520850b0a36) (w 0x89c64784af0ae1 0x221c473818311ba 0x23a42b141838876 0x1a8c0c181750f8e))) (q (q (w 0x1974316858b02ba 0x19dc3fb88f311a2 0x31643368c73060a 0x820b9c173061a) (w 0x2b9a0c1c6a308de 0x12cc25c81e91786 0x10ec44388e7095e 0x24ac79d827683d3)) (q (w 0x2b44139863b007a 0xf600783050b6a 0x193c1dc80ab10ed 0x12cc25c81e915ce) (w 0x1a5c44388e7095e 0x7a60ba85708157 0xf43e3808b0156 0x2b4433b88c3022a)))) (q (q (q (w 0x844ec8b6c807b 0x16d401e808b8d46 0x230c0b986cf060a 0x2ae016835c807b) (w 0x6bc3f581190079 0xf461e88fa807b 0x35bc43b403d835e 0x2b4418d811715da)) (q (w 0x16d41fb816c8233 0x5b6007810f0276 0x60c101858d11a1 0xb0c0b8805d07aa) (w 0x5b4432831b022e 0x239c25784b91142 0x10ec25184a5110e 0x34c47988f90cbe))) (q (q (w 0x1760d788c3007a 0x2a40a7c14f02d1 0x2db42f58cdd0272 0xe0c26f85290aba) (w 0x2374647850f0392 0x1a5c21d818314fe 0xc6c3b9865311e6 0x27c16f40a9822e)) (q (w 0xba43e383410546 0x23440c88ab514b6 0x23cc18d81170152 0x23e402e8865001e) (w 0xf434b86db01a6 0x24aa02ec1af0fd6 0x3c11f834113f2 0x23c04185508153)))))) (q (q (q (q (q (w 0x55a041c00f0b42 0x3b409d85b5072a 0xc046414139801e 0x219471682c282e7) (w 0x12bc27488a10876 0x8f63278c8e8477 0x10c212dcdeb0585 0x9de00784270126)) (q (w 0x9dc0f4c1e90f8d 0xc6c12d8aed051b 0x160c590843b10ca 0x5b42948b6c857b) (w 0x160c15e802101da 0x4fc1fa81bc857b 0x45c161849d02e2 0x6f621d88650636))) (q (q (w 0x84432831b04b5 0x6f621d81bd1642 0x6ac02186c70111 0xd840ae8a530602) (w 0x10e00780f5012e 0x2bb4021828d0041 0x34c11d82bd037a 0x6bc46187eb00ba)) (q (w 0x2bb41e783068087 0x55c31986390c7a 0x4ec0a380db02da 0x10c076810f0ee6) (w 0x61a021c1af0876 0xf741e5405d8ea2 0x239c22b80831446 0x1f1a04bc8f3110e)))) (q (q (q (w 0x103c04180970ffe 0x12943f588a111e6 0xf447c80430946 0x210204bc1af1186) (w 0x1b7c59080211bd6 0xa7a09dc4e10646 0x51e1ae80ab01c2 0x10c47d80970275)) (q (w 0xa946764097835e 0x15dc04b415780ce 0x3c0d7804311f6 0xba415187c6812f) (w 0x23440c88ab514b6 0x2e09d800b0b06 0x25c2bb88f911e6 0xf402188fb0fd6))) (q (q (w 0x219201ec00f035e 0x132c41f404380fe 0x33043e64097898a 0x3224652864f1776) (w 0x113c6f886a306be 0x4ee23f843b0b06 0x16346d185c50bf1 0x11a4102896a8357)) (q (w 0x12442498a4111ba 0x6be007847f0876 0x2c845dd82210f99 0x6ac1dc8df312d6) (w 0x221c47384e7035e 0x11fc27f83ff0cbe 0x3c479804311f2 0x11fc27f813b11a2))))) (q (q (q (q (w 0x6ae01e88fb099e 0x6ae0d582e30079 0x4ee23f813b09fd 0xf40d7c6d90799) (w 0x3c03741ab8356 0xf41d781aa80df 0x6ae15c8864807b 0xf601e8cbb007a)) (q (w 0x1f1a0dec9a31141 0x4e40104221985e 0xbac176872c8477 0xa961e48ac6851b) (w 0x27404987fb05ce 0x27c16f88650232 0x1f1c05782a31642 0xf418281bd02ea))) (q (q (w 0x46600788c30fd6 0xd0205bc00f016d 0x45c18d80b71866 0x6f40ba87c7039e) (w 0x23ec08c88f90db6 0x230c47980d3007a 0x2c47c41198fd6 0x34c3f58119187a)) (q (w 0x9dc576400b91e6 0xc6c0b5802104b6 0x10ec3b98241022e 0x13da0dec8650233) (w 0x4643e3425b807a 0x2284432825b0822 0x96e59981dc8233 0x4640ba81bd0f8d)))) (q (q (q (w 0x2e00587eb1186 0x234208cc0970275 0x23e401e8119186a 0x46600588f30086) (w 0x11fc08c8c4711f5 0x16c66841198016 0x16e1f882c30c7e 0x81a09dc00f062d)) (q (w 0x3c49541bd801e 0xaf600782fa840f 0x2b02171c00f14a5 0x3c5ee42f7801e) (w 0xc1e0078c2485f7 0x3c4218bc00f1d51 0x3c728431f801e 0xd860078a968677))) (q (q (w 0xfca1b2c00f1845 0x3c57c437d801e 0xebe007896a872b 0x39216fc00f05bd) (w 0x3c0a540e5801e 0xf7600785508297 0x8fa1f8c00f0b29 0x3c0b1423f801e)) (q (w 0xfce007880e82c7 0x42218ac00f0629 0x3c1334109801e 0xfde007891884cf) (w 0xb9a0a0c00f0281 0x3c21842e7801e 0x79e00781e68863 0x462007c00f01a1)))))))) (q (q (q (q (q (q (q (w 0x2bba005c00b035e 0x34621d8c7f19be 0x388202dc05b02e1 0x4742ba411984aa) (w 0x16f441a400b8016 0x110608b805a887b 0x14c0ee44458636 0x12040054461836a)) (q (w 0x11b6165800a88d3 0x196a24ec0f50859 0x2932262c5070d96 0x1f44e68647136a) (w 0x3745d784508997 0x1146207843b0996 0x132e00986bf0b75 0x342228c4511f2d))) (q (q (w 0x11444c440d1822e 0x1146234800b08da 0x11a432380d110a9 0x191c262800b08a2) (w 0x2c236801308d2 0x43c216878a81a3 0x191c20c847b0d46 0x228c44f80131132)) (q (w 0x22942a18897114a 0x226444d886b08ae 0x132c451889f0026 0x11a4005845101a2) (w 0x1ed4351842c81a3 0x191c0f68c8b0886 0x7b404b806e83db 0x1be00580d108d2)))) (q (q (q (w 0x231c45c8c351251 0x141c32d86d71182 0x11a4323803d00de 0x2c009846d01a2) (w 0x1be0688105007b 0x1bc26686bd0a01 0xb340058469007a 0xf0c37f403d8016)) (q (w 0x17ec2068e0080df 0x63429a858b0c02 0x131c52640d18316 0x2f1c094820701f2) (w 0x5d417487b31722 0x1f42f78a030542 0x1f5442d89eb0322 0x4c21d84810576))) (q (q (w 0x1b5477a846d0c8e 0x26a401e800b0ad6 0x416005803d0daa 0xaec42c86d50799) (w 0xf601e800b020a 0xd82082c5cb1bc1 0x7b626c80c104e2 0x2e00582cd0079)) (q (w 0x10c46e87711185 0xf600588b3026a 0xef447388871b45 0x1dc41b68b710926) (w 0x2c45983e711ba 0x53c1a042719142 0x1f1c22788e9013e 0xac464b863f0512))))) (q (q (q (q (w 0x72408986510636 0x2864478888910ca 0x139c25b848f0db6 0x23cc45988fb007a) (w 0x53e3f588a10016 0x2b92144c6b51b45 0xc6c76a82a31d8e 0xf0475d42b18b42)) (q (w 0x106662f8776881b 0x954209843d14c5 0x79c763425580fa 0xac40538dd105ea) (w 0x1a8a0f3c31b10ee 0xcc33d80930862 0x9543e38ed303ce 0x10346d184bb0922))) (q (q (w 0x230c28788650ca2 0x23cc03e88fb07ce 0x221c473800b1166 0xf447c8271029e) (w 0x228406988f311f6 0x12942a5414f8fd6 0x79e32f84b70946 0xac412ac09305cd)) (q (w 0x1f1c76982718b42 0x10346d1849114b6 0xbac17681e71186 0x64455a886505d2) (w 0x23e41f3814f11a2 0x2284069807d007a 0x23cc3f588e7110e 0x53e00588b311f6)))) (q (q (q (w 0x79e2e284bd14c5 0x21da158c13d0379 0x228217acaef0066 0x23ec47988f9007a) (w 0x10366e38874807b 0xc42216c17910c1 0x241462080e103ca 0x10f63a0874b17b2)) (q (w 0xf2221c45d0251 0x11460a788fb12ea 0xffc20982710f8d 0x34c12888650bfe) (w 0x12dc6b888c30b8e 0x23ec45988e7110e 0x9c600588a111e6 0x9c41f38bd90dfd))) (q (q (w 0x23ec45988e7110e 0xba400588a111e6 0x114401e82ed05d6 0x197c479814f1966) (w 0x2342138c03d11f6 0x2f646f04451943e 0x33fc234c4bb120a 0x197c0a788e70d4e)) (q (w 0x22cc13888fb007a 0x3784489403d8016 0x30f447c414f8cbe 0x178c1714271807a) (w 0x192436282670d5a 0x2a3c2ab42678646 0x23c411b87730f32 0x2ad4468846d8a1e)))))) (q (q (q (q (q (w 0x2c273848f056e 0x11ee01e831d11e6 0x2ad446880331275 0x230c362828f056e) (w 0xc7413888f308f6 0x15c2ae447b807a 0x18f41a089b70d42 0xbe416f8171020e)) (q (w 0xa8c04f8ec70392 0xc7432488f30b42 0x15c34f87c680af 0xf447984e7056e) (w 0x368a16fc67f05d2 0xd041dc824d1dd6 0xb7c46186c5051e 0xc7423d82e90cfe))) (q (q (w 0x23cc473888710ca 0xb7e01e88dd04e2 0xf1c17c86a31a45 0x19246b48e650c72) (w 0x11ee362831d051e 0xb7c25188c310ca 0xb7e01e88dd04e2 0x3b4c46883430f8d)) (q (w 0x23cc49d8e650066 0x21da1a1c8a100fa 0xb8c2f0815d079e 0x115448f8d590d62) (w 0x37411b83230c92 0xf4005848f123a 0xbd446843cf895e 0xadc7398ab50c6e)))) (q (q (q (w 0xf3c36285250ac2 0xf418e88dd11e6 0x15c11042f5895e 0x1fac01e88f31186) (w 0x1974228405785d2 0xa3c2808e730066 0x12bc17a80570d8a 0xf418e88dd11e6)) (q (w 0x8866e288f280af 0x14941478343056d 0x228411088c30d8a 0x15c01e831d0fd6) (w 0xb7c138886511ba 0x2e401b803080af 0x23c1d280a707e2 0xc740c4820501ea))) (q (q (w 0xf2c01bc2370c9a 0x23cc450836d0a6e 0x23e00588b3095e 0x2aac1e38a4319b1) (w 0x814049879905ce 0x3e42718ed9016e 0x1dcc11b80bd006e 0x7a42478537007a)) (q (w 0x23c3f5800b1186 0xf43f5800b091e 0xadc70b8502806f 0x2c459836d0fd6) (w 0x15c01b86c51142 0xdc26a8865007a 0xde01e886500ae 0x284158403d861a))))) (q (q (q (q (w 0xc4763888907f2 0x15e21080a707b6 0x22cc46e84b70179 0x107460b408f8016) (w 0x12bc05e40a1874a 0x2e600580370b02 0x26c7828f451339 0x2e42118ed510ee)) (q (w 0x1fac676812901ba 0x2f601b86d90142 0x237405e84290171 0x23ec04788c3006e) (w 0x55c76a8c5c811f 0x108c73240b999da 0x4ac13b8eda817b 0x1dcc0ab82051112))) (q (q (w 0x21dc05e88c3091e 0x1b0c5f9886503d6 0x1fac0058037011e 0x2f60708e4a811f) (w 0x1fac4508405056d 0x221c47d84b7017a 0x1fac45080370bde 0x219400588b30a6e)) (q (w 0x3e1422740bd811e 0x121431b815780fa 0x1b0c2ea837d0ad2 0x123c432831b017a) (w 0x2c450803709ce 0x4a205ec08f0fd6 0xdc3f586d90172 0x9d400f80a88173)))) (q (q (q (w 0x26c43b401f890a 0x1b640508d6118ba 0x1874112815c8153 0x132410b8423047e) (w 0x37400f80a91daa 0x1b6400588b3026a 0x2e401b848504ea 0x54c19240a9839e)) (q (w 0x9e417d814b0142 0x194436c800b015a 0x2f446180a90173 0xd82047c037011e) (w 0xb8c18080a50376 0x16f413c8bc700ae 0x23ec25b8d1b03d2 0x2a645984e70636))) (q (q (w 0x222413b8af50f8d 0x19343ba820510ee 0xdc3b980a917e6 0x2c273848f0636) (w 0x2f645087eb00fa 0x19ec1a08cc30675 0x19343ba88770296 0x3743b980a917e6)) (q (w 0xc6c01b87eb017a 0x2a600584e7091e 0x81443b82771111 0x2940a281bc817b) (w 0x2f409f817302d2 0x9e43b98057017b 0x12dc68d81e90b7a 0x23e405486c311f6))))))) (q (q (q (q (q (q (w 0x3e401b80d3007a 0x1fac04788650636 0x2c273848f1166 0x92c31e8f0a807b) (w 0xb8c2ec81c71dfe 0x2a6328831b0682 0xbec09e83f90649 0x15a069c31b04f2)) (q (w 0x1dcc18d80bd0bae 0x23ea02bc65101a6 0x1fac00588b3066a 0x2a402b87c70d86) (w 0x123c01e865101a6 0x3e4450803709ce 0xf6005808f10ca 0x15e36c8d611d7d))) (q (q (w 0x142c0c88d090c25 0x31bc01988d11986 0x15c26a8ed50846 0xdc36c88dd0142) (w 0xf446182b70172 0x219418d80f9006e 0x34c1fb4033811e 0x1b647ae83f6806f)) (q (w 0x15e11b81f8807b 0x19341978d610b59 0xfd478f408f8d82 0x6ac01940a192f6) (w 0x1f4c2e089988067 0x2912054c6010bfe 0x2ffa05cc13b0666 0x2f62d58365040e)))) (q (q (q (w 0x3c409ac14b1661 0x37ec2b08302827f 0x13540474145865e 0x54e009885c811f) (w 0x240a0b9c2cb0065 0x62601980138026 0x109405185230495 0x4ec5f681bd04ba)) (q (w 0x2792051c567013e 0x21d209dc0330016 0x197c2598a210556 0x6ae1b8840f1006) (w 0xcc0c489611de9 0xcc7cc81730276 0x313c430877e8313 0x3e5c01941bb89ea))) (q (q (w 0xcc4c4818903d3 0x8c20c4c033059a 0xdb42448b71095e 0x311443440138026) (w 0x279477a80130576 0xcc0b981890016 0x2c16689888017 0x3c1a005c1e90066)) (q (w 0x4e25284eb0d12 0x62655c82990d0d 0x2b7c4b78d0518ed 0x159428041e990d2) (w 0x54c01941f98912 0x2c186886682a7 0xcfc42f81ba8443 0x5cc110865f02a6))))) (q (q (q (q (w 0x6ee09d84b710a2 0xbac1768de11bed 0x1194314811f053a 0x346c42f85cb11fe) (w 0xc34433815306da 0x4ec25b800b0376 0x21620ddc0331dea 0x2c0fcc6d503f2)) (q (w 0x247a0ddc1bb0066 0xb8c19d8bfb0cb2 0x280c06e81350296 0x6ec43486d50c86) (w 0x4d6019800b02e6 0x18d42848b371bad 0x4461f8cc882e7 0x190c3ba8173026a))) (q (q (w 0x21a45f98adf0daa 0xcc005813b0376 0x109c5fc82e2826b 0x5d43d98cad0126) (w 0x2fcc3ba8011026a 0x21a456f86d50c86 0x6ec005803302a6 0x2154005803303f2)) (q (w 0x82005c0330576 0x227401a4135808a 0x54e11985448277 0x2e019800b1311) (w 0x2e00582cd0065 0x2a4a019c1b714bd 0x144673417389d2 0x4e60878138836f)))) (q (q (q (w 0x129425182230ecd 0xbac61a858d0e62 0x2ef45e841bb8cbe 0x8861058f7083f3) (w 0x4a41c9804b0201 0x9fc4eb844b096e 0x1bec2078c57053a 0x8c612b8344844b)) (q (w 0x112c7138abb02ea 0x29bc3b3822501be 0x1b9c6f0873512ca 0x315c39687310e66) (w 0x245c12b8600844b 0x103c59e8ad70a32 0x976370875f0e6e 0x8c138c2b710cd))) (q (q (w 0x352158c00b04f3 0xa6c0148c5704ba 0xa0215dc29d01be 0x1c4c286862b1ac6) (w 0x358c5a142818332 0x145c300862b04ae 0x13c48b83570a32 0xaec0358abb0726)) (q (w 0xa406f828118ae 0x199c13e829b053a 0x1a6215dc40f044a 0x10f2165c5c50972) (w 0x27b41588dd9094a 0x199c16582bb096e 0xaee2078c57044a 0x1bb406a8acb0745)))))) (q (q (q (q (q (w 0xa7406f829b0052 0x2aec28c8e6c8053 0x197c14d802900d6 0x292425984b90c46) (w 0xaec2e382fd101a 0x268a06ac40f18ae 0xe4c1d18125077a 0x1d7c188837b12ca)) (q (w 0x103c37086ed0e92 0xb3615b88568577 0x13c09582df950e 0xac415d806b0726) (w 0xa8431180e11442 0x17147b98c390536 0x3540f881ef0b12 0x1c4a06ac40f18ae))) (q (q (w 0xef40cc837b0eba 0x4b44d1852b00e6 0x2aea15dc40f18ae 0x2cf217ac073005a) (w 0x1d7439c81750462 0x1c4c38d87170576 0x103c1408199000a 0xa7c17a85c50b8e)) (q (w 0x95c39e8764800b 0x163c3f3860106f6 0x103c62b8f470a56 0x2b72118c5c50b8e) (w 0xa060948abb019a 0x1d8412b8af11679 0x35543b3876b0e76 0x5d41408123019e)))) (q (q (q (w 0x103c62b825d0462 0xa7c17a85c50b8e 0x1ac0258392819f 0x259406780048097) (w 0x199c16982d505ae 0x35411c82b11b66 0x162e3840f0096 0x25946da83ef1679)) (q (w 0xbac1468de10ec2 0x171c2e280050cbe 0x103c06a823918ae 0x1c4c3ae8b3c800b) (w 0x33e56c81990786 0x33c5658519004d 0x12e4311829f05ea 0x36cc17e880d0966))) (q (q (w 0x103c11c8c570562 0x3782013c41b1492 0x33e32f8ab1101a 0x8e4002841b004e) (w 0x95a002c40f01aa 0x1e422586010e72 0x268c2958e27078a 0xac416f840f18ae)) (q (w 0x1406f840f0472 0x9e2e285c701aa 0x112c4b2854f0dfd 0x197c175828d1bc2) (w 0x315c2e385c5004e 0x37c20780d50472 0xf0c59e4005800a 0x1d1425c8bd10eba))))) (q (q (q (q (w 0x36cc17882fd0e86 0x103c11c8c570562 0x14524841b019e 0x1620780d50472) (w 0x14013c2b710c5 0xadc43440058f5a 0xe4a002c005019f 0xa206ac37100d6)) (q (w 0x9f4520833f0966 0x162401d82250cce 0xa620780d50b7e 0xa420d814f1b65) (w 0x103c2df803b0b12 0x33c3b187ad004e 0xadc42c4005800a 0x164a380050053))) (q (q (w 0x268a0a7c00b0c8a 0x1f42a08983067a 0x8c621d82c2844b 0x25943b28ec107d9) (w 0x12c2e28ae706f6 0x37141e08a87035a 0x2aec2a08231095e 0x103c4d8836700fa)) (q (w 0x8c3d6822507aa 0x82025c3050016 0xc6c3b980af0aaa 0x12c24788ab0f72) (w 0x2aec1aa86550046 0x1eb4112817500fa 0x2a1c14e404b8016 0xba41718eff04f6)))) (q (q (q (w 0x103c08b80b70682 0x9ec1f641ad8636 0x374351896505f2 0x27b41e0845515ce) (w 0x6b424788b507ce 0x1b6c46f883b0636 0x150432a82250096 0x1f455d83550f5a)) (q (w 0x53c005800507aa 0x89612486a48097 0x24142518de10c2e 0xf5455d85411b8a) (w 0x1f42a7840f0176 0x8e64d88c950cbe 0x12cc30b82250dfd 0x2ec2a78c950472))) (q (q (w 0x1eb42a0804b0cbe 0x1f455d840f1362 0x268a025c00507aa 0x1f42a089831a3a) (w 0xf2421842259362 0x4417c8093158e 0xc1456884df0546 0x22dc56f87cb0462)) (q (w 0x23f4112802302ea 0x238400589b106ce 0x306c0d687ca8473 0x103c11884af09ea) (w 0x6b600289b106ce 0x1b6c0d68245116d 0x23840a782390cee 0x1eb42a086550096))))))))) (q (q (q (q (q (q (q (q (w 0x2a025c00b000a 0x13c2b9414f8c8a 0xd544df8c01009f 0x280c4f880dd16da) (w 0x2c01188b10a82 0x15640af81cc835b 0xbe40e4863d158e 0xc6c2da808b0706)) (q (w 0x6b40ba87c5060a 0x8c458864f029e 0x236c005865511ea 0xd8c14c83a6835b) (w 0x114172802103b6 0x150422b843b15ae 0x280c06f8d4d00fa 0x22c425b80e88473))) (q (q (w 0x233c28782390493 0x280c4f880df0766 0x95e3d685411a9a 0x2940e3834f0495) (w 0xd0417482e312ea 0x12dc725424b8636 0x3e408b818f1162 0x92c12680b71bfa)) (q (w 0x1dcc12b81750f8a 0x6b433b86db029e 0x195402588db11ee 0x12e00580050a82) (w 0x29046e2866515cd 0xf0c2a089b106d6 0x1f455d85bf1492 0x9f420d8976835b)))) (q (q (q (w 0x6b425986ff15b2 0x16fc52485890786 0x103c4018abb0a82 0x6b64d8836b00fa) (w 0xb9c12bc2a50ff5 0x5a4008814d013a 0x27c4348adf0d66 0x2fd40108b6d016e)) (q (w 0x2b4405785b50876 0x22dc47e87cb060a 0x1eb41128175035a 0xd544d8836d06ce) (w 0x6aa04ec07d1576 0x29fc2508de105a6 0x2ec40189b11b56 0x2aa057c541081e))) (q (q (w 0x1d5c0ed80110772 0x14fc12686b30182 0x17e430081cf1cc2 0x10429a858b03fa) (w 0x23540cb843b0f96 0x27470280af116e 0x2aec1b3836d06aa 0x1eb403e89b1081e)) (q (w 0x14025853709fa 0x2b5a04ec00b0caa 0x2db41aa89bf06e2 0x280c4f880dd01be) (w 0x10c2057c5411a9a 0x26dc049805504ae 0x22c26f809f0022 0xc1418d80b700b6))))) (q (q (q (q (w 0x1563b9811715a2 0x22c405781750f8a 0x2c43185370046 0x92422b80ae8127) (w 0x3782057c5410f5a 0xba42e5897507be 0x12bc1a08a63120a 0x45c224805b016e)) (q (w 0xc6c2a087ad0a6e 0x2ef4229405b90c6 0x16c4588a79096e 0x23d405781750f8a) (w 0x23dc15980930db6 0x19543d6804b013a 0x12e00580050a82 0x57c18d8ac705f1))) (q (q (w 0x22e402dc3050546 0x183c3dd885904a6 0x2c46088bb012a 0x12c4638005118a) (w 0x15629b80548127 0x25442c82f30f76 0x24c00582531172 0x12c46088c7118a)) (q (w 0x1dcc11c4093800a 0x37c1d988b90a1e 0x4ac6a688bd1406 0x216445d854100fa) (w 0xe8c14b832c813b 0x36844308a0f0ede 0xecc04e88a707ce 0x3534501812b01be)))) (q (q (q (w 0x1f432f854f0a82 0x8a4394409d917a 0x5e41a0870b05c6 0x794057c31b016e) (w 0x230445e865f1442 0x14a41ca414d8f76 0xd041758301074e 0x10ec18d80b7015e)) (q (w 0x22f432f8a21022e 0x94c45c850f013a 0x22ec42c83e10f76 0x76a057c8c10016) (w 0xa643ac86e9036e 0x150435386850e62 0x9441d88eb682bf 0x4a407c814c82d3))) (q (q (w 0xa240af414d80fa 0x53407080df023e 0xf8405788a707ce 0x150404e885904a6) (w 0x5a445e854f1442 0x2c03e88c10cbe 0x35146e1852c813b 0x12bc22088a707ce)) (q (w 0x29fc42c8585061e 0x27429b85bf1b56 0x19dc32f86db02d2 0x230446388bd0126) (w 0x150432a807d0096 0x1eaa025c00b000a 0x1fa4207819700b6 0x2c002804b0fbe)))))) (q (q (q (q (q (w 0xa8413e820e8127 0x24c3f081911b3e 0x1fa43f783d50fca 0x1402587df0fda) (w 0x14243598242813b 0xd544e489a106ce 0x24c5b681cd0fc2 0x1fa432a809d01ba)) (q (w 0x1f7c21d87ed0c9e 0x53c00580050096 0x143f685910fba 0x2aa049c04b0fc6) (w 0x80c59e87510b1a 0x12dc3ab87610e62 0x260c5e98bd10966 0x27632f840f1852))) (q (q (w 0x1eac4cb81970fc1 0x1fa4207800b154a 0xbdc1688728815f 0x2c40bb824b0e16) (w 0xb2c04e80af029e 0x19dc32f8a210db6 0x150432a87e30126 0x1f7c3f783d50fca)) (q (w 0x12c3f4800b000a 0x1dc402a87dc8127 0x24c2df8201029e 0x1fa400287df0fde) (w 0x2be02587ed0096 0x1f845e880c90e61 0x2bc24384a114fe 0x182c2df84fd0b12)))) (q (q (q (w 0x103c1ea80930a6e 0x1fa43f287df0fde 0x195400285410096 0x30f443340058016) (w 0x215a025c005056e 0x3892049c00b002a 0x28a057c91708ba 0x16d4151863b0386)) (q (w 0x1ecc19882e30147 0x24c42e8237015e 0x24e4c184af000a 0x3c62051c2370145) (w 0xb8c05182a30102 0x21743d982730662 0xadc0498175000a 0x23446f4081804e))) (q (q (w 0x11542aa86a2811b 0x219c051c32f0127 0x54247808d187a 0x2aec1aa8655000a) (w 0x2be005808100fa 0x215a064c98503c9 0x5363d68541048a 0x53412280a31155)) (q (w 0x1a5c55d8355015e 0x19540028015091e 0x2043d6807d0a82 0x37c77440a38016) (w 0x280c6148da101d2 0x38e2057c5411a9a 0x31041d1836f031e 0x13bc25284a30726))))) (q (q (q (q (w 0x1f4282854109d6 0x261409440e9815e 0x2eb41c9835508ba 0x2fa0a6c07d09da) (w 0x44c1f88031010e 0xc8c2718107014e 0x81412a80108063 0x53427883ff0062)) (q (w 0x5d43e2886301d2 0x8c47a8237015e 0x2043d680a31162 0x19540028015091e) (w 0x30f445a40818016 0x16e2043c00b002a 0x1a3417f842b0246 0x103c70483930962))) (q (q (w 0xb34013836d18ae 0x1eb400280150096 0x27da025c00b0102 0x2c043802306da) (w 0xc0808214810f 0x12942618dc48007 0x1d6c001835d0732 0x1ca439986f90f06)) (q (w 0x200c1b583550192 0x2ec06c860b1576 0x1f4458840f1362 0x13b431740a38f5a) (w 0xdb405789b30812 0x12c2a080870146 0x123c34b80810f5a 0x2c32a8005002a)))) (q (q (q (w 0x176a040c0290097 0x3e410d867b0646 0x1f4501812b01ba 0x231406c88b90f76) (w 0x21e0058015012a 0x26ca051c5d102f1 0x38a205dc3690806 0x39fc1b785930156)) (q (w 0x1d5403e8bad1366 0x1c243bc871d0e16 0xc461f80928157 0x5e411b80ab07fe) (w 0x22e445d88c10d2e 0x36442c831d0f76 0x25446283e1010e 0x20405d8655091e))) (q (q (w 0x23040028015114e 0x242a043c00b0096 0x1a92049c36d1a2a 0x2ae10a8d53086a) (w 0x14240188205043d 0x3e411b831d021a 0x102c22984af0156 0x26cc1aa88b907fe)) (q (w 0x13f449e80d90176 0x312c3dd88590102 0x2314043853706da 0x22f443988a7012a) (w 0x54247804b1182 0xc60058655000a 0xbe43ea404b928a 0x19e40108c6104f6))))))) (q (q (q (q (q (q (w 0x1e6c73f88f11432 0x12c4549873f08b2 0x30a44c1851f09ee 0x1f8c20787e50cea) (w 0x2c1c280d90fc2 0x21e25182c08103 0x1c2c73f85930e7d 0x2a4204ac7090ef2)) (q (w 0x1d5404a839706d2 0x5dc04040958e16 0x36404a860d0646 0x1f742078385010e) (w 0x1a5c33a87e5002a 0x1954247804b0016 0x1400a87df0fd2 0xc62025c00b0062))) (q (q (w 0x1d5c5a583731336 0x1dac3b380a90d4a 0x363a012c393004a 0x5f42a2804d03aa) (w 0x180430f85b90b86 0x164c67986a70bf2 0x2dac1c98025094a 0x21c02584b506da)) (q (w 0x1f7c3ee840f070a 0xc433a87e90fca 0x160058005002a 0x4ac06f806b0a99) (w 0x324a012c215024e 0x37462440318c9e 0x4b2040c1270097 0x100c1c48025009e)))) (q (q (q (w 0x1fc1db87b2804b 0x202027c47f0da2 0x2392040c0311292 0xd5453640a987fe) (w 0x139c2bc8df1009e 0xcac45a404f800a 0x13e002804f017f 0x203453183ff1bdd)) (q (w 0x202086c65f0b8e 0x312a040c43b08fe 0x24140bc84af03a6 0x139c3988de10e1e) (w 0xea45368806829b 0xbac0648b0b06aa 0x197c510810d029a 0x11fc27380810062))) (q (q (w 0x2172040c2cd019e 0x204002410d856e 0x10ec0ab4081809e 0x29d404b86f2829b) (w 0x364018814d01f2 0x13c040800508fe 0x76c14b84948063 0x1e046738051094e)) (q (w 0x1cc43ab81810dc6 0x37c03e85410e5a 0x1f42a78a2102be 0x945d6405181be) (w 0x162c2998355137e 0x143c3a881fd0316 0x37c1d988a900a2 0x15046a68a030256))))) (q (q (q (q (w 0x38ba012c8ab00fa 0x2884717414d83ca 0x1140bd8a6282af 0x2eb43cf8c950be2) (w 0x14cc1aa8363137e 0x2ad40c588a90a1e 0xbac13e875103fa 0x37406f824702ae)) (q (w 0x215c3078773029a 0x197c5108169004a 0x2c455854100fa 0x139c0408031116e) (w 0x96149804f000a 0x100c20585df12d1 0xc601d822d0906 0x13e10482110541))) (q (q (w 0x2062df82210096 0x188c13e8de10d35 0xc42df81a7053a 0x204025800b09ce) (w 0x943b18005017e 0x13e110804e8063 0xc447e807f10d1 0xe2466b4031800a)) (q (w 0x7940968de10076 0x20632f8a211b56 0xaac65780990725 0x197c4238a7f1266) (w 0x37c2df85850b1a 0xe2456b812a829b 0x378401d8cd706e2 0x37c0a68c7905d6)))) (q (q (q (w 0x29fc6d5808101c2 0x662040c65f1442 0x1c5437b80038006 0x5e414f870b0e12) (w 0x335c209862706e2 0x36ac6f0803b0de2 0x16142c6865f1442 0x55e0f280810b7e)) (q (w 0x335c20983710145 0x31e41758de10076 0x55c07080df029a 0x29fc32f8a210102) (w 0x2cba01dc7631b56 0x11fc472847507fe 0xec0674081899e 0x9400284e70062))) (q (q (w 0x13e2df804e8077 0x3782051cc49017d 0x124c0af415783ca 0x55c07080df029a) (w 0x29fc32f8a2102d2 0x381403e85411b56 0x133c2208868829b 0x53445b853715be)) (q (w 0x14273803b0062 0x2a45814025804a 0x960028025115a 0xe2018c4d504cd) (w 0xa3c61f815b0432 0x19243628525001e 0x11ec42b400f8a1e 0x14012800b002a)))))) (q (q (q (q (q (w 0x2c01280151156 0x22d46ba88568073 0xb3201dc00b002a 0x3992054c00b002a) (w 0x21143dc814d82b6 0x8dc0548e051152 0x2c01c80150076 0x9e4012c005004a)) (q (w 0xab437140398016 0x183c157403b8e42 0x280c6e3812901f6 0x139c046803900fa) (w 0x944458457000a 0x8c47e40398016 0x1a6c20d8de08153 0x189c30f829d0906))) (q (q (w 0x2a42df898f009e 0x1427387070072 0x381a01cc00b004a 0x13e1f389751056) (w 0x20342a78a4b0395 0x197c20980791896 0x13243fe872282af 0x27c2b185a50122)) (q (w 0x1ecc13982a30c76 0xba40ab82b70b6a 0xf9c2e68469009e 0x33c66d81e509ce) (w 0x13c15b885e809f 0x5e446c8a2c809f 0x27e386872d1cc2 0x55e1cd83a10d5d)))) (q (q (q (w 0x3ec01d877d013e 0x280c1348dc70252 0x139c027854100fa 0x335c6f0409f83ca) (w 0x5f60f28dab0b9a 0x14c47178509163d 0x13f402088d506aa 0x24f47028a0304d2)) (q (w 0x2494625804f02fa 0x79404f853706da 0x1427386550072 0x101a01cc00b004a) (w 0xa8c2318ce705d2 0xec02280fd06de 0x1f406f80e10eae 0x1c0c55b81e2809f))) (q (q (w 0x339c3b781d0813f 0x9f4507875b0322 0x3684430812b0cce 0x1df40bc84a9013e) (w 0x183c3e4804f0e1a 0x37c070827100fa 0x2341f3888b0e0e 0x139c01184570016)) (q (w 0x9400280a90072 0x48401a404f8016 0x384c78b8a3b15d6 0x2a4027836d0b7e) (w 0x38400580251116 0x1a3c1c840358072 0x2072027c6a50ed6 0x288435a846901fa))))) (q (q (q (q (w 0x153c027409f8cbe 0x1cb42c98a888303 0x1ac225881d0ed6 0x6020cbc65f1442) (w 0x27c0cb854f04c2 0x125204fc3e70cbe 0x14462f827d0eee 0x37c070815f0302)) (q (w 0x153c0b48a2107ce 0x80a028c65f00fa 0x16341d984ab0b0e 0x1f40b4854f00a2) (w 0x197c06f80e1013e 0x1b72028cc6d07ce 0x1dec3e082a3008a 0x2c240ab841305d2))) (q (q (w 0x37c07080511606 0x33c028cc6d0cee 0x102c2c982c8813f 0x1f40c0804f0cc6) (w 0x304c0e741978176 0x14cc1b18c3f1ba2 0x19840ad824702c6 0xa143e581970922)) (q (w 0x37432a88d50a1e 0x23bc63680df01c2 0x27c00588e10082 0x9401c803500a2) (w 0x12aa0b1c00509ce 0xbac55c86ff0926 0x1a2c5bb83b3095a 0x58c55a81910b1a)))) (q (q (q (w 0x38404f807d0176 0x1444778c6d01be 0x142738025006a 0x2640c040518072) (w 0xf9c7098dc3177a 0x2661b689250cbe 0x22fc0c4409f819e 0x142c2c68fa7180a)) (q (w 0x8720b1c36d124a 0x58c04f807d0276 0x31b4028836d0132 0x37407080df006a) (w 0x9400284e70072 0xe64ab8a0e806b 0x219a028c6c51625 0x115c046800508f6))) (q (q (w 0x2c01280350046 0x114c2578b608133 0x2ec4d983ff0816 0x222c04c836d0562) (w 0x9401a80050e0e 0xc442e40998016 0xc601a8005056e 0xa8a04fc4db0539)) (q (w 0xba426a832f0616 0x2c322803082c7 0xbcc6d688c88303 0x1f400587bf1552) (w 0xd4018818108f6 0x14940a64181800a 0xc40c0814f029b 0x24a018c005006a)))))))) (q (q (q (q (q (w 0x1a5c19181e901f2 0x1b1401280310a6e 0x60615b8005006a 0x2a52090c1210275) (w 0x17c42fb86a700b2 0x198415a8b931442 0x26cc20584530982 0x6042a0893d0176)) (q (w 0xc41b68d45124a 0x9401a86970132 0x218a012c00509ce 0x8f4010403180fe) (w 0x9e0128026806b 0x378448284711561 0x4a407c808080b3 0x14013804b00fa))) (q (q (w 0x11745de876a8103 0x1cb42348bd9097a 0x158400781448133 0x23dc362896f09aa) (w 0x233c01d831b0132 0x4a41e980f901f6 0x236c6e381e504d2 0x8c47a886300fa)) (q (w 0x3e44188e30016 0xa6414b81b302f5 0x2c8c25e8dfd03ba 0x197c06f807d17b2) (w 0xf1462f87948133 0x57c02c81fd1096 0x197c06f80e100fa 0x35c4725413b8132)))) (q (q (q (w 0x6441d984ad0ea2 0x1f404c85210276 0x23da04cc0df01c2 0x139c007809908f6) (w 0x8c47a886311b6 0x9c44188e30016 0x9400280811162 0x1bfc66b8ab0801f)) (q (w 0x370c5de85cd134a 0x2060f2836d0382 0x18a43538d030ad9 0x1a346e98da3009e) (w 0x2043b583a301c2 0xdb40e08dc3177a 0xc4002404f9a8a 0x133c2224031804a))) (q (q (w 0x35a209dc53710c6 0x23dc32688cf0292 0x20443183d306aa 0x9a409d88b1127a) (w 0x14dc27e88e31106 0x4ee47a800b0caa 0x484055404b8096 0x26cc2ce84f90776)) (q (w 0x22c453c893d009e 0x139c09d80e10096 0xc447a88e31106 0x14012800f004e) (w 0x10ec01f83ae801f 0x1f8c00284cf08fe 0x2512012c00f0fba 0xf440024027801e))))) (q (q (q (q (w 0x12740104031801e 0x11fc2268115021e 0x29fc2578537000a 0x16343f08dab061e) (w 0x16fc3f286750b0a 0x2c3ee80150fde 0x253a01fc00f0fd2 0xe4c51d802b008e)) (q (w 0x130420185c110fa 0x2972015c36d0cea 0xae0158e190be2 0x9a025c6b518c1) (w 0x50a055c00b0c8a 0x32c2a781691ae2 0x12a065c65f1442 0x39d4071894f086e))) (q (q (w 0x1f84287853306aa 0x62c0c7858b0b26 0x7943a881fd156a 0x197c06582eb04fa) (w 0x1f943f4867507ce 0x16443f687e3004e 0x1fba025c00f004a 0x18343d5804b029a)) (q (w 0x1fb401387e90156 0x2c00280250b22 0xc401f8025801e 0x335c062852c807f) (w 0x16fc6d585851476 0xdb41f38dc30102 0x3745c9802a8097 0x58c11586850d06)))) (q (w 0x13545b78a2119e6 0x1eac1b6800509ce 0x195470287e1050a 0x12c3f7864d0636) (w 0x9c0128031007e 0x19d400587e90fca 0x2c00f0faa 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,397495997264963559268580837596829761871878),(2,131951596478517),(4,1805979735667294212),(5,983093),(6,8744788131264694026292),(8,14631420108),(9,170158797820741759521592808424928622878724),(10,17114521721),(11,633902378285785688437067071670),(12,119988581136676068924792850),(13,77380144857960215316136109),(14,8892253962825206505512),(15,77380550699843930517708840),(16,9798992004),(17,16979533911),(20,15033172008),(23,12281839688),(25,3800452665382795550727),(26,8523395679382683140228),(27,77380329338892508363866262),(28,138851988687969002827489766589197155631110),(29,982955221236201042364967485446),(30,72846340961486831948906672),(32,17047003262),(33,139104865755256),(36,463926289104052231),(39,21104029996760417651673340924643418137),(40,17114710241),(41,69825900978223),(42,626470203692689016406248579113),(43,140203907621086),(44,314474553042897657136513663020),(45,626470203951006501427702014065),(46,2535578531065519428978868928774152),(48,170158797678747556601492693161788345565230),(49,171520924209432253768833766933943132823556),(50,67404920101851525834408071),(55,2211045117290069521017846190424108),(63,16980385975),(64,2576175536713918129830187176992788),(65,9731874856),(66,14698602683),(67,4612194978517702336585),(68,83572548509737),(69,1080982120686567558),(70,1035945570361876582),(71,140203907621047),(73,77380661150554418940813334),(74,26399778441396902345409655691138687550558814355497),(75,125909182701783),(76,11602063195353064797756166465828611339155585310741),(77,120406456533124),(78,11602063196714194265442393479677586396517149016096),(79,563009331076177940),(80,9371954913422083604630),(81,123704991252566),(84,1143983582907146327),(86,633898146418155671786125393973),(87,2535563673064448491527180581601305),(90,152464114680003253823326610698850307424272),(91,11879497873),(92,140200551547025),(93,4169356017261548478489),(94,140754468872380),(95,123709420437590),(96,8486488680434570231953),(99,1010191112391524742975638306882),(100,972885280040640565),(101,21104030014092484563928928174729502761),(103,17046683688),(104,21194327443423477171087729953128370748338265727013),(105,1108018011766661270),(106,463914746983424007),(107,8523359615945275932725),(108,7969556451925133008937),(114,77077544414123640489361580),(115,262470492037476332791513939984),(116,20771337622126385488016405575714021401),(117,1148539960636350516),(119,103365100068916),(121,125908578148485),(123,1220660),(127,1148550411634647254),(129,10268893316),(130,38387490427387029395816492),(131,1148531717184864401),(132,9445881522748598821079),(133,7932608911784213381128),(134,15435874344),(136,2576175538225075449395465035399212),(140,38387564200849227487977489),(144,2028456383997481747951180197306372),(153,1031444175865364628),(154,9798975495),(156,14429610129),(159,140203907317913),(160,8523220015354830086276),(161,38388006936216145125294124),(163,97926681079911213450018841),(165,16174686356),(167,100065759109161),(169,499956190064197679),(170,8892154885831018086416),(171,191323412717664),(173,123709689569425),(176,633901471333121521135154855989),(178,563003285842657312),(179,633902375702822596479354740761),(180,4686022496002326732808),(181,118211325599877),(182,14899929235),(183,1148539962515472529),(185,17614299425299583524083711711071748162),(190,314474553079791145834493943828),(191,1819488887564034066),(193,1080989819079901318),(194,1085494519158644776),(195,2535578531065519451496867065626632),(196,4612172462718655569941),(201,138847336247944987162983787179521521811460),(202,563005485335617581),(204,10773348923201055662084),(205,1148550411231813822),(206,8855085734206575804457),(207,125905154768936),(208,819750800901324841),(209,125905692565556),(210,563017030140936269),(211,38387970060748993486766124),(212,1035945574253969430),(215,16175079639),(220,123707339964488),(221,172884213875445637779831591975773524049964),(222,12483674284),(223,127005338427432),(224,572025879065714767),(225,127004801294376),(230,1117024664621449257),(231,1116992773346992169),(240,140202094755926),(242,68723436593172),(243,572025879736803407),(245,140754602909879),(246,72846267120461842346066065),(249,846774597487591476),(251,1806001728584532012),(252,8214690364031748017890644839678018),(253,74357129229057803783651460),(254,68726724976693),(255,30528587021051370249035817),(258,119861264629893),(259,1564844),(260,29140346839060),(262,4686035973815725793318),(265,68727664771117),(266,328791911534084101),(267,1085494519159013581),(271,70126147164355527891656745),(273,572024230469533775),(275,1040449721154461736),(279,314474553079813667132507963450),(280,122060220711095),(282,572024229798363183),(283,2089179),(285,82473103966340),(286,1040453574143393927),(287,9298244508218663141565),(288,1085485721589309585),(293,5192868842147827628592503576076321),(301,2271892336428437271148201213296648),(303,426024),(305,123709420339286),(306,4990005140187314409279371438399496),(308,562979093499682836),(309,1148550411634589886),(310,12282388532),(311,172884213875445636570832106997983241257004),(312,16912449576),(314,16174686248),(315,132504909652103),(316,68177841807400),(321,12550823988),(322,9150616447001911697425),(323,53332421566486),(326,14610384314609596538926),(328,572025877454987272),(329,876630),(337,103363824894065),(339,14429610036),(340,14430011444),(341,17614360255191490793514664174337335317),(344,68175559827496),(345,572013784035090505),(346,563009333156831302),(347,1499176),(350,16980091054),(351,15101255732),(353,999917328870719671),(354,1253428),(355,15301247017),(357,572024230469443663),(359,10335977524),(365,191869007380526),(366,40878122108415084103726418137956098056),(368,125354057506916),(369,1548462),(371,936849337538936964),(375,17181941812),(379,12483698833),(380,1040435979809603719),(387,140203907670193),(388,9335083923479846879284),(390,2072817),(393,140753663434905),(394,1148550411634647223),(395,12819292332),(399,72846340961463739788607638),(400,3173159772537013551108),(403,131404458352765),(404,33853944789819433645621292),(413,9408924972660718805168),(415,572024229798355023),(420,125908578574489),(422,277332120254960645426268094510),(424,314474552821343049278430756884),(425,1085495068914720932),(429,1787970838340345860),(434,16980517038),(443,12027664488512367419398),(444,12027736546106405347334),(445,12027736550504854511622),(447,1085451081402318872),(450,684615321202122776),(451,436889297707237393),(453,713082782474034403370640539657),(455,277331515718263861816842534956),(465,15053020595190753755202),(469,5460808271696019185737),(470,215426351327753424556846628868),(474,118761081897108),(486,17181712599),(489,2150185503940344128653622616727572),(492,16643981364),(494,103913580757128),(495,21104030011613884623624963593869893673),(498,139104395984992),(500,1148550411634606176),(501,7969556449176353939497),(505,140203907317946),(509,118209781325863),(518,17614035677211874039828804271960432660),(522,77380661380305078803701813),(523,16980590828),(524,1416236171929756455955419371997393741968252949),(534,8296218610373591283919408542720016),(535,1071984270166769830),(540,13503584177088541343790),(544,8486502191233922162729),(545,3505273226206736711688),(547,490925348289355796),(549,14647043593583743614985),(553,144296839291685567187284862469377897078809),(557,140754468872213),(560,572013780679335944),(563,14499438108649850052614),(564,38388006936214497804107820),(565,16980090932),(566,77077876478045412973330615),(567,125908510998661),(569,72543482096537908984315912),(571,490921499461754888),(572,132506789388328),(574,10256853629625971171346),(578,132506789404712),(582,563017029201076269),(586,53882311630898),(587,572010484829118496),(591,1459221260285812740),(602,508963389251969103),(608,311992929976338370547801489474),(616,68727664648261),(619,16980385864),(622,15033639008),(633,166646381895917574),(636,56630687965263),(637,4612194980714175127593),(638,1117024664621465641),(642,436896997912944648),(649,171520924371664293196915263360373226676242),(650,37782953708079925550268453),(656,4686035973815725793288),(659,1393950400650893811371717242802259910490996742),(660,125909048418501),(661,307041169856022777004009472032),(672,548905),(675,139102583701625),(676,72846303883324159557943441),(685,463926291520200745),(694,21104029996760417836154294109888528428),(695,4685936918815997894663),(700,138546787385430),(701,9076883578784056729640),(703,1085494519158989007),(704,132506252460240),(705,15369691269),(707,68726725271643),(715,139102583201864),(718,2555893128923655251886275522215961),(719,110621398517234025747955790),(729,119860458823823),(730,1540243),(731,33551602465282556351012870),(742,572025875709927444),(743,20771479601469491128248604711125991468),(745,125351506649129),(755,1148530067917422737),(756,123709555335313),(758,8781505959783715618951),(762,238718270792998917),(766,12214239256),(769,463910897015136263),(770,33854018585804027250196524),(772,31133455808768452505837577),(776,9335083922380335226932),(779,170161456479579710728414046813134543822889),(784,140204645539964),(792,4686035995257410584622),(800,2535578529251724983796537707946037),(826,548888),(829,125908578574484),(836,51682885181459),(837,3726571094802340061209),(850,262473514794756239832709087236),(851,68725651234869),(854,1153061708313116862),(858,69825095983126),(861,563017027187785773),(868,1499188),(870,14430011413),(873,549493036447866899),(878,1751936540138848260),(881,1787965337157812228),(883,1751958533056086060),(884,1823994134176776196),(885,3318039),(895,262470492037476332793191841836),(896,3350807),(903,3318049),(904,3350817),(907,3252517),(915,3350823),(916,1769972931565568044),(917,1548340),(918,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(926,3350833),(927,14499618272979467206722),(936,68723436593188),(940,3318085),(944,3252551),(947,14942340130748496445506),(949,14610298737421724516418),(951,224307217989731),(953,1499283),(962,3318111),(993,1010196855158174857030407831584),(1016,563012082607030308),(1021,118209782366374),(1024,8275532640176109835900290660417602),(1030,572024230469304367),(1053,9297843639466133823521),(1057,1182071540700742911100902374766373612128714758),(1059,563017031214809165),(1060,1085494519158571117),(1061,110016861775403971802210345),(1062,9076694405056833142919),(1065,14497120308),(1078,454900949786730537),(1079,20771479608897131142536899933054959641),(1082,2150098844208105591415721020260358),(1085,13429734148748914237484),(1093,68177841807427),(1102,15089828501747556081668),(1111,572019281995980887),(1126,8275532637455916043283586448203842),(1144,15369699461),(1151,463922444504809545),(1152,436896998114320454),(1154,69827377741886),(1157,463922444504735766),(1165,51682885394454),(1166,563000534983155732),(1167,16846094484),(1170,7181492294),(1177,262472306053458114634320543810),(1182,3800421132488487018521),(1184,141295700902008),(1185,1253416),(1186,10200875032),(1190,504463087085592613),(1195,454903698095767557),(1201,4612194980714175078420),(1202,69825498669118),(1203,1153061707440652496),(1210,69827377725500),(1211,454896551270432809),(1215,4612140932571314167849),(1216,572010484829143110),(1217,508960090515644448),(1222,2150190453584585897409895756611588),(1225,454892702644117542),(1231,8560329705974398378119),(1240,4169401049959085973529),(1241,360328107062009881),(1247,328801260268757017),(1261,70126220757660545743331415),(1262,1148553160883396798),(1271,1044961022799282309),(1272,328785314934104086),(1281,328785314934104084),(1284,3726571094801937383449),(1287,252559716803036370987714134020),(1288,1031414484353220741),(1290,972833048876195881),(1292,1769619),(1294,14698381460),(1296,563017031214342189),(1309,495452589698629654),(1317,309519165997544756919495245870),(1319,79167588868105),(1325,508929300297359377),(1327,463922444504735782),(1329,69827377872990),(1349,69827377856604),(1350,8892371100950437871782),(1352,11953940563712092479558),(1366,1080943080238358569),(1368,69827377872958),(1369,262470492369517729969126883367),(1370,4612194980714644938793),(1373,508960089106317320),(1384,16980336855),(1387,3173137230899041058820),(1391,1564798),(1397,15089733919008555704326),(1401,562979093835259945),(1415,1010196854899879905402200621122),(1423,508963389318750249),(1425,69827176046639),(1432,140203907317936),(1433,33853833920188962826453008),(1443,2662705),(1444,56631425687559),(1446,59380540940324),(1452,55531578957860),(1453,11732701255109542625326),(1456,140202833854672),(1457,141295700902000),(1459,20771337609746077662833545067477958688),(1462,14430011540),(1465,77380661150554418940813350),(1466,572024229395554336),(1471,436889300592959505),(1483,1144011620587798544),(1486,1085494518219399313),(1488,441397847553171506),(1492,8892375605650314944687),(1494,360328106927792153),(1499,67627347927078),(1502,572025877320769606),(1503,32947139726638968994381890),(1508,2951807851951936446485),(1510,4686036002956072681524),(1512,122408425186410819356295234),(1513,119688342092277903713206338),(1516,69827377741871),(1523,68726725288027),(1526,122058542899342),(1529,17114734799),(1531,112712559526033),(1540,572025878663061551),(1545,1144014920800567422),(1549,436900845800595473),(1556,563003284903239712),(1562,572025879736918108),(1563,1085497268072390820),(1564,29139474259987),(1566,2089213),(1567,125908712800453),(1582,1153054010859307153),(1584,2474706541639984282934696663859250),(1585,69825498636355),(1587,5839020054),(1590,391853304252145685),(1593,17181941996),(1597,1013429776952729672),(1600,123153825849411),(1604,9076798002144061571207),(1610,69827377619015),(1611,508960090515251217),(1615,1761433),(1617,114905475432540),(1637,7932955736241568268423),(1638,140752589668433),(1643,56629546967087),(1645,548904),(1651,11953940559863398596612),(1655,14462711280079942778886),(1663,563017029805056045),(1669,436871705521192977),(1673,262470492332655769768214151186),(1676,4686036006804967399511),(1677,572025879535558743),(1683,3468379737510098706453),(1689,1126004373065261239),(1693,463893304023654407),(1698,463918595274121235),(1699,495452590436966473),(1702,238713322386694149),(1705,463918595878494230),(1714,62127776063527),(1718,1801492083522560018),(1719,999912929481638033),(1732,1134986279256858705),(1735,32038674249289998237229062),(1741,60480052158502),(1744,391835709717291015),(1745,32040076413534073967444034),(1749,572025879736934462),(1750,454892702644117512),(1753,4575269945379467411500),(1754,572025878663061566),(1761,572013783632502857),(1762,508960090515800137),(1763,391835709247488007),(1765,2150173129678439523142843855552528),(1769,1012666085185398941849200246788),(1770,1031448572636012581),(1776,477416199010238508),(1780,4827785482278566801817606686490711),(1790,328789163828871193),(1793,1076482913400971337),(1795,69827377856572),(1798,30830043577577798159613956),(1804,495452590168531017),(1806,463922444504735795),(1808,4685981958111477964848),(1811,436891499951816712),(1824,16912449588),(1829,2576143349063638848935083852873732),(1835,69825297096763),(1840,14610330271413866733609),(1843,16980517093),(1848,9445881521099398504638),(1849,1153061709118423223),(1857,140752589643992),(1858,69827377356839),(1866,10847149439983603220503),(1868,563000534983155748),(1869,846776797181935750),(1871,563012082606833700),(1885,418877101442629640),(1889,88255274419400942389723140),(1916,463924642386616327),(1923,262474421489161483201370275844),(1931,495452589698260999),(1932,140202699489462),(1940,2292174748450383325177172637827076),(1945,2039860),(1962,140202699489352),(1970,130299040931876),(1974,1130507972356915350),(1997,9445872433076642422825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2632530 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xb72007c6cf0179 0x992012c1750822 0x20ec60d843b0c9e 0x2c446288b51b12) (w 0x6fc2a4402780f2 0x9d400782bd0666 0x2b4400e8010801f 0xe1c00787b2803b)) (q (w 0x1ecc5ce801c801f 0x3745b6835516fe 0x215c433885d001e 0x98a007c00510b2) (w 0x3c2f786d9079a 0x54455400f800a 0x78445b401d91c2 0x215c00a88688057))) (q (q (w 0x4ac19083908063 0x3e15b800e807f 0x6f404282170021 0x5445a404b8af6) (w 0x9e400740ab91fa 0xc34002400f8016 0x15046a681928163 0x64461c8a0900fa)) (q (w 0x11411881a0817b 0x1d842ec837b0a52 0x10243b58a8d0aa6 0x2eb4248836707ae) (w 0x87c1aa8c3f137e 0x15fc287855f0b06 0x193c4758541000a 0x2c445a88c511be)))) (q (q (q (w 0x4d450740e3801e 0x1fec13d85f502d6 0x30e44338b9d0ee6 0x234c50481910362) (w 0x1401387c901c6 0x22d4007807d0a82 0xda013c0b111be 0x6bc01340378636)) (q (w 0x9e00280b1116a 0x36a058cb6308b5 0x10fc14580ed0282 0x392c01085a701f2) (w 0x62c0c789ef186e 0x276c0d881c903b6 0x15042f7850f0abe 0x392a06dc4b700fa))) (q (q (w 0x47c01c40e3842a 0x64405e80e301fa 0x1a2443380db11a6 0x1f42a085ef096e) (w 0xe622b800b011a 0x58205ec0f9006d 0x2f409480dd0296 0xe4462807d0db2)) (q (w 0x2c22b808d0ca2 0x53c287855f1752 0x2340078023000a 0x2f6005802708ae) (w 0x36b412686d902c1 0xe446280bd11a6 0x234007807d000a 0x9c22b800b0046))))) (q (q (q (q (w 0x28240d88de88073 0x234c25786350c72 0x188418a826b1ce2 0x23f42ea85ef16c6) (w 0x2340078005029e 0x9c011803908ae 0x5b4010400f8016 0x143c0c2804a804f)) (q (w 0x145201cc64f0afe 0x59406f804b9a26 0x7943a881fd0d4e 0x197c5ba82eb04fa) (w 0xbb42cd8e06817b 0x3b6041802081b7 0x11c1138ad70186 0x49c09689570f66))) (q (q (w 0xe442d8851070e 0x2f4c2cf404790ae 0x11474d40c38f3a 0x38406f80c30dc6) (w 0x8a4171804701ba 0x30a45ba80bd00b2 0x216c06d82930cbe 0x215c2f788510072)) (q (w 0x20c09c8020808f 0x11c0ba87b3044e 0x1442e885710b2 0x9a023c2b7001e) (w 0x160c10f8529047a 0x9e21d850f0abe 0x644345875100b1 0x77205ec07d0a42)))) (q (q (q (w 0x43e32f8b231d0a 0x16409ac3df0d4d 0x1f408785210a82 0x7f40c588488273) (w 0x2f402c88b90ea2 0x22ec03e810f0a42 0x3c05ec5ef0272 0x11e0238293000a)) (q (w 0x6bc00285ef04c5 0x11e02380050273 0xf209dc1af0009 0xf636c861b064e) (w 0x10bc0e180830475 0x1ecc18780f90142 0x306c48280e30b7a 0x216424284b71a36))) (q (q (w 0x3c00285ef10ba 0x214402384570d2e 0x17340f280588107 0x108c04d80108143) (w 0xf400f8429083a 0x1b64242867701ba 0x110c1c9401f84ea 0x31741ff87b300f2)) (q (w 0x2845ec84af007a 0x121436c8275003e 0x17bc041885d10be 0x7e023800f000a) (w 0xf62be8d1b1179 0x1a9a00fc2b7003d 0x2f2041c1fd177e 0x264050409b807a)))))) (q (q (q (q (q (w 0x26603e810f0a82 0x15f40ab82db1561 0x26c273809903ea 0x3c00f807d021e) (w 0x7e00285ef008e 0x1f2c11385b501d9 0x11e13a8b31116e 0x11a012c0790049)) (q (w 0x10ec01c8025047e 0xac33b84850c9e 0x6bc46340398bde 0xac00a8039008f) (w 0x17201cc00b0bde 0x9c01288d50322 0x54477864f0876 0xe403e85ef0056))) (q (q (w 0x4ec46340398016 0x17bc01580150072 0x7c00e800f000a 0xcec598401d8016) (w 0x14242827501fe 0x33c00e8457021a 0x135402b4039803e 0x17613b802080af)) (q (w 0x4410287730f7e 0x2fcc42e817503d6 0x238445d80af0d86 0x6440c3407991ae) (w 0x840e4831e8133 0x30dc4f785a71826 0x26446a850f0abe 0x21a40ba86a70ee6)))) (q (q (q (w 0x231c02080af01d2 0x10603e85ef11de 0x44102842705cd 0x3fc5f987bd05c2) (w 0x1754324832f13ba 0x5d43538099000a 0xfa403e80af01d2 0x123c03c8041029e)) (q (w 0x7422b800b0caa 0x3c01c85ef003e 0x3fc2e9409b800a 0x123c03c80410136) (w 0x7c00780050caa 0x2c01c801d08ae 0x2384047885c801f 0x34c07a8c128073))) (q (q (w 0x1b6432880ad0296 0x1754028404190d2 0x1400780390082 0x3e00e8457003e) (w 0x76002830d04e1 0x10242cc80d50005 0x24140888bd11516 0x378437587171562)) (q (w 0x79414987310e5a 0x16cc5f640038b9a 0x14bc2d381bd010a 0x12bc42d847906a6) (w 0x298c284850b061e 0x8a42e582351562 0x1ecc32f818b0006 0x11f40944003870e))))) (q (q (q (q (w 0x1cc439686eb0896 0x30e414f8627046a 0xc42b401f8526 0x1432f801f056e) (w 0x7400785cd03ca 0x151411a8d8e8007 0xc1a380070696 0xa4c32f81e50b9a)) (q (w 0x7e2001c00f003a 0x3784374890506e2 0x13445e4401f8e62 0xaaa01cc4091852) (w 0x2ac45318cd70966 0x10632f80390b96 0x1a9c251804b0c81 0x12e13e875103fa))) (q (q (w 0xaac3b586a50031 0xcfc06d8cff0946 0x197c01c80df01c2 0xa4c020804b003e) (w 0xe406f80e1067e 0xc66d80198cbe 0x142f7800f003a 0xe00281390052)) (q (w 0xc00582b70061 0xdc40248ce68007 0x1cb43ac86e90896 0x7e1b88ce6803b) (w 0x1cc2014c7590dd2 0x54477401d803a 0x8c4624039915a 0x249404082788083)))) (q (q (q (w 0x210a03cc00b06da 0x15bc70c890b0b92 0xdb44928d45096e 0x13c15840819b86) (w 0xdb449280790102 0x2062a3886680f3 0x189c28587191d85 0x3f403986090dd2)) (q (w 0x2166a28127025a 0x247414e84eb1c39 0x13b470e829e8137 0x1cc1c88393005a) (w 0x1ac67340a186da 0x1c4c38c86dd0eb2 0x354c02685b680d7 0x189c3148d470a8a))) (q (q (w 0xdb44928199053e 0x28403582ed009b 0xac40f2859d0136 0x1e41b68d450bde) (w 0x16dc2a24085810a 0xa7c17686271a8e 0x1cc1c8802d0542 0x7941b689250002)) (q (w 0xbb4223809e8003 0x4035804d005b 0x35141b681e50b3a 0x2a404780808003) (w 0x17bc00080850082 0x603c800b08ae 0x10d41f181530a25 0x242c6a98a3b0c4a))))))) (q (q (q (q (q (q (w 0x33ba026cd4506da 0x13407e812108ce 0x17bc03c800101c2 0x173421c400186da) (w 0x8cc3938d8f0f46 0x351c2a28e9503ca 0xd2c4458c6718da 0x2494000839d000e)) (q (w 0x142f7800306da 0x36ca000c00b001e 0xa8413e80530412 0xe0c785f51bfa) (w 0x69c6d985391741 0x30e4066829d031a 0x4a40018ad704fe 0x1f423085410526))) (q (q (w 0x14fc558400386e2 0x9a45998de103ba 0x1184149800303ca 0xa72003c38700fa) (w 0x2d2459986271cae 0x395c6d940538c06 0x37f2029c05310ea 0x50a035c18d0412)) (q (w 0x26cc276805303ca 0x4a45018387000e 0x11842a0829300d6 0x189c5a4400780fa) (w 0x772029c875053a 0x1c4429d81790166 0x127c24c875b0c56 0xb6472b85f51266)))) (q (q (q (w 0x69c6d985c904fa 0x14c00383d31406 0x4a4035829308c2 0x26cc1dd854100fa) (w 0x161a001c003137e 0x172425f83990652 0x378434e869b0f0a 0xc175865f0e62)) (q (w 0x11841e9800700a6 0x1f409485410526 0x5ac02e400380d6 0x90406087730022) (w 0xe1c3e58b970062 0xc01580150a6e 0x54023800b0bde 0x2c2f780030056))) (q (q (w 0xe000800f000a 0x1240a38b4704b1 0x2b5c01f84110c06 0x74713827d0a56) (w 0xa4c03e846113e2 0x96a003c2b30a82 0x35b4315401d931a 0x77429f853d0d32)) (q (w 0x119c004873704b2 0x74333827d06e2 0x38406f84610526 0x180a004c54100fa) (w 0x1d6c36e873d04b2 0x395c4bb8ce70ea6 0x9f400489b309da 0x640038175003a))))) (q (q (q (q (w 0x1f423080df01c2 0xa2003c5410526 0x15044c687311412 0x2606f80e100fa) (w 0x3742bc80a307c9 0x7a003c5ef000e 0x1e4c3ca86dd0eb2 0xbac35389771096)) (q (w 0x17bc004827d000e 0x1f423080df01c2 0x2d6a003c5410526 0x1d243118ce70a7e) (w 0x2bac233829b0eb6 0x34ec0ed8b4d0416 0x7c40c684771bfa 0x11842a080e1000e))) (q (q (w 0x2c4055400780fa 0x26ca004c00b0bde 0x128c02582ab0802 0x37c2a086a7094a) (w 0x26409988d48033 0x45c12081ed0032 0x194c01287cb0012 0x6bc21d88c70062)) (q (w 0x14dc2f7802b002a 0x1c01c80dd00fa 0x3c00280030016 0x160402040038002) (w 0x12bc1ff84b7009e 0x150449e83bb08a6 0xdb449289b309f2 0x2d8c66640078016)))) (q (q (q (w 0x10b2004c5ef0082 0x7941948711049e 0x21ec4a687971bfa 0x15042f78009056a) (w 0x130403583bb0016 0x280c03584ed07a6 0x24f41dd8453095e 0xdb449289b309f2)) (q (w 0x482004c541000e 0x13400480e100c6 0x26cc27c83bb000e 0x1504001836d127a) (w 0x142f7800f0002 0x418687ec8003 0x6bc3ef4003800a 0x260008944800f))) (q (q (w 0x2602007c50b0329 0xd9200cc65f091a 0x76287855f1752 0x21b415083550d99) (w 0x1f5400e87e10322 0x760048001000a 0x243f180270009 0x3a144c9401f8002)) (q (w 0x164012c65f1646 0x1f84014c1910ea2 0x1f9400285ef003e 0xc00480150fde) (w 0x12001c00b0002 0x3e6c3f0401f9cce 0x2400286cf003e 0x43f687dd0006)))))) (q (q (q (q (q (w 0x298c0828904803f 0x1fbc3f28441095e 0x1f5418d8537002a 0x19d400285ef026a) (w 0x1fbc00f80030012 0x400587dd002a 0x43ee8005000e 0x1ec0aa81ce8007)) (q (w 0x195400e820b03be 0x63400587dd000a 0x43f680090006 0x31cc7b2837e800f) (w 0xc0c680050d9e 0x1c3f187ed0012 0xfec3ea40078002 0xc0038af3041a))) (q (q (w 0x43ee80150fde 0x5da001c00b0012 0x1ca4282870b00f6 0x346c09a8b670c0a) (w 0x1e33a8c09096e 0x52c08980f50041 0x2ea43b980ad006e 0x115c3f0850f0abe)) (q (w 0x1436c80030002 0x1f8c3ea80290ca2 0x2c1c280070fbe 0x17bc3f280090006) (w 0x186200ec001000a 0x28542c5867f1946 0x1954273848f07d6 0x41c28457000a)))) (q (q (q (w 0x7e00580090006 0x440e3801b01c9 0x1f7c00b819b1bd2 0x18dc31c866f003e) (w 0x1aa43f084af0c6a 0x1b0c19183070d5a 0x195432485d501fe 0xc0008457000a)) (q (w 0x1d470640178016 0x1484106827f00da 0x197c00e86bb03de 0xe1433a80170fde) (w 0x1f8c00580090006 0x4d439840178002 0x118437f401b9812 0x2ef405a864100f6))) (q (q (w 0x6443a8856c803b 0x2ef43b3801b003a 0x6e1b68dc30382 0xca454882b5018d) (w 0x76399875b06da 0x12941c6838b0725 0x1cc4387801d0812 0x13ca00ec36d0cea)) (q (w 0x1d4425281730066 0xdb433a81e50d4e 0x39cc70186a8803f 0x6c43ea864d1eda) (w 0xc8c04980f916e6 0xc00080050d86 0x1ec05a4029802e 0x6c00785210032))))) (q (q (q (q (w 0xdb46e181c1177a 0x3c01487ee801f 0x240018385002e 0x17bc00086750fca) (w 0x2152000c00b000a 0x229a001c001056e 0x544524005817e 0x5606b808c8013)) (q (w 0x35ba00bc0011131 0x18f44cf401b89be 0xa8c0e681c91996 0xc142f7831b00b6) (w 0x195468587b70053 0x1fc44a800b005e 0x19411e402b90aa 0x56404483830392))) (q (q (w 0x45c3b980290116 0x374182843b0bde 0x5c00186550056 0x40058855005e) (w 0x400a80011146 0x139c02a40158016 0x17bc42a819d0bde 0x400a80030b7e)) (q (w 0x540178854802b 0x461e88a50002 0x2c00080231126 0x11bc29481fa802b) (w 0x225200bc43b187e 0x56000801509ae 0x172c0da8bb70d31 0x400a88a28053)))) (q (q (q (w 0x8bc1378a8a802b 0xae558890512ca 0x125a017c1e506a1 0xce25b8c951a4e) (w 0x25d2004c0091125 0x1b8c1d1828d0946 0x69401780e115d6 0x302425b8689120a)) (q (w 0x15bc631833f007a 0x2c3a01bc4e70cbe 0x1a2409b4039894a 0x12c421a86610936) (w 0x35946cd829c807f 0x170c0f284ef0b9e 0xdd43128ef88083 0x22745758dd30256))) (q (q (w 0x11e06f80e10f86 0xa1c275801308c9 0x2bac4668f068027 0x37c0708f171476) (w 0x11e023811f050e 0x2002024c1af1125 0x3f41bc404b95d6 0x12ec21a86b508be)) (q (w 0x194c0e7404d873e 0x25c50c80211912 0x227c06c889711e2 0x224c23f843b0092) (w 0x2c00180010caa 0x5f46304049802a 0x49c1bb827f019a 0x2f4c27687610dc6)))))))) (q (q (q (q (q (q (q (w 0x1a453188470966 0x43c2e3880d00e2 0xb4149802b1bc2 0x197c165896303ca) (w 0x2ad427d81ba805b 0xaa027c65f1442 0x2594037402b9bc2 0x378419f855b169a)) (q (w 0x9406d875100b2 0xba012c65f0322 0x2414014813301ba 0x110425784df09b2) (w 0x9444b80271132 0xc6c435889b113e 0x1140c1402590aa 0x1a9c0fe84a30a4e))) (q (q (w 0xb2c51085ef0056 0x2dc1a040278cbe 0x8a40b482e3149e 0x1b6c44b80df004e) (w 0x942f7804f005a 0x215408b831b0ee6 0x197c34b86770caa 0x226c43588951126)) (q (w 0x5400080490016 0x1c401d40258006 0x36ac3b786d30dd2 0xbc39887330e5a) (w 0x197c5108dc703ca 0x1dc4238dca804f 0x5a42e3880d097a 0x794234802717b2)))) (q (q (q (w 0x9e4b1865f1442 0x2d64111846900c1 0x163461a82eb052a 0x139c55a819109f6) (w 0x1252014c65f1442 0x20c2c988af0832 0x139c13e86a703fa 0x6e40e7402d83ce)) (q (w 0x4001800b0caa 0x226c27380268077 0x296c0bc402790d6 0x1b8c7038da10532) (w 0x1b9c3968a4b0e12 0x3840f3865f1442 0x1a4025404981be 0x11a402481690b8e))) (q (q (w 0x197c5108029005a 0xec01384e703ce 0xc012886b1136 0x132013c001002a) (w 0x694061834d0ec2 0x346c25b80370066 0x92a014c65f1812 0x1b6c16887b705ee)) (q (w 0x2884437802b192e 0x215401780290bde 0x12dc01b89051132 0xf464088951812) (w 0x1a5c32f8025004e 0x19dc00580010caa 0x24012c003002a 0xd6a004c00b0002))))) (q (q (q (q (w 0xa340c480e10782 0x13ec2c689631d3e 0x2882013cab50322 0x27a014caf30c46) (w 0x17fa015c2a11baa 0xffc63d85bd155a 0x135411b8b6100a2 0x2294001803b0bde)) (q (w 0x7fa016c001004a 0xbe0c8897f16b2 0xce1f986711a65 0x842ee81c50bd9) (w 0xcc3b982e30672 0x2fcc1918205039e 0x2294247889f046e 0xc00580010caa))) (q (q (w 0x94004802d08ae 0x47c275891a8067 0xde150829b1d32 0x11c00985f30d0d) (w 0xa4128840d023e 0xee4378037031e 0xa448e80410819 0x26340ee403d90de)) (q (w 0xdc0c780290076 0xfc525403b90de 0x7dc01c87050d02 0x188c3138b1f0e66) (w 0x77201fc4b50052 0x3ec371898d1cc2 0x762020cdc70252 0x82023cc391e52)))) (q (q (q (w 0x9ec1b1877305f2 0x143c14e802b10aa 0x178448f86b08057 0x37433d8f550022) (w 0xae11b86490056 0x49400986a70075 0x226401e80df023e 0x21bc01b818f0056)) (q (w 0xc8c013889710d6 0x44c08340139136 0xa1c0688021187e 0x48c0eb818b1422) (w 0x8dc020829f00ce 0x11a015c5f50ee6 0x37c14c898d1a76 0x13f401f85f50056))) (q (q (w 0xbac42a846d1132 0x5d43db83230026 0x123c013886f112e 0x226c43588a5112a) (w 0xb401985ef0052 0xc012800908ae 0x40058655002a 0xc00087da8007)) (q (w 0xe36c83128003 0x2004c9430001 0x2c0408013993e 0x9fc1ac83ac802b) (w 0x25dc43682a10c52 0x24000811d0322 0x33fc2518ab2804b 0x3c0038019041a)))))) (q (q (q (q (q (w 0x24000811d0cea 0x69442a8c090cbe 0x217c00084dd096e 0x5432f801310ae) (w 0xe43180010006 0x7c3148af30039 0x6a447f8a5f0466 0x54004811d1c32)) (q (w 0x215426e885710be 0x21a400980ff10ba 0x218c000885b0006 0x351c3138af2800f) (w 0x6d400f85bd003a 0x2b7c5b980930d5a 0x3fc42e8007095e 0x2408e885b10aa))) (q (q (w 0x1b0c42b885f002a 0x1374431800310d2 0x4fa003c0130002 0x24017800f85d2) (w 0x21a44318857002a 0x1c00980010006 0x9400780008033 0x4c42b80070032)) (q (w 0x1e001886910c6 0x1b0c003848b0829 0x4431800310d2 0x694073809c8007) (w 0x302425b8d190596 0x408e86750cbe 0x1e00480870052 0x1c2c04a84b50e7d)))) (q (q (q (w 0x37144c184a502ee 0x24000811d0cea 0x40a007c087081e 0x41a485e701e6) (w 0x2fdc09885e68033 0xf7200ec00101e2 0x5bc0b88151025e 0x6400e82e3014a)) (q (w 0x21a456f800f095e 0x215414287b3000e 0x54004865510b6 0x1374001885710be) (w 0x1e00080130016 0x185c31289010dfd 0x2f9c28e83570cfa 0x3a7c3f8875110aa))) (q (q (w 0x64455a858d09f6 0x47433a84dd000e 0xa442b885f0002 0x2400980150006) (w 0xd7c2f483b4800f 0x122c0f280c901ba 0x3a0c0ad400f8002 0x32c43486c512ce)) (q (w 0x215414287b3001e 0x1c24580d910b6 0x5442f88570006 0x1954000811d0cea) (w 0xe00580090026 0x600182b90001 0xe50e8bf70021 0x97a003c0010589))))) (q (q (q (q (w 0x472040098002 0x1cac0a583408017 0x1c3ed400f8002 0x7cc31980168027) (w 0x3bc56880f70552 0x14a401a40158002 0x5200bc43b06c6 0x6a00cc00108d6)) (q (w 0xa9c0c18003022a 0x1edc00dc00101ee 0x62c0d18a5b040e 0x399c44f846b0032) (w 0x2400580130002 0x213415380208027 0x10ec1b185290586 0x413683170ca6))) (q (q (w 0x413683090552 0x2c00087d501ee 0xc340054019800e 0x43648472803b) (w 0x4c00c801d00fa 0x6c3dd40198012 0xbbc4608337050a 0x432a82bf08d6)) (q (w 0x6400480130016 0xd544294013803a 0x165c247807d1576 0x7445884e70caa) (w 0x8c00987dd0012 0x1400080070016 0x1600580230026 0x40028f3311f1)))) (q (q (q (w 0x40cf80148017 0x4005846b0016 0x1844103801a8027 0x388408c824d0f8e) (w 0x230c450846b11ba 0x4c73388f30086 0x4e00080050016 0x415482a7002d)) (q (w 0x42447d40138026 0x1473380131282 0x2e0008f330016 0x113c20b800d08a9) (w 0x247c00080f708d6 0x10c247800101ee 0x2c002800711f2 0x1e0008f32800b))) (q (q (w 0x3dc0074005800a 0xa005c0010db2 0x6f2001c0010e56 0xe0404883fd0bca) (w 0x134c20f80a7027a 0xc16782a302ba 0xe00080f70e56 0x3dc39580b90681)) (q (w 0x3aea006c0010d8a 0x18c4007cda309a2 0xefc2688bac8027 0x197c5458213071e) (w 0x2e187800a802b 0x340b3828305ed 0x42fe400d8d8a 0x5c00086c8802f))))))) (q (q (q (q (w 0x840228100802f 0x1401c85830e02 0x215c153885f10a2 0x12cc00a40198002) (w 0x403e8291179a 0x27c406280188037 0x6c03e82911406 0x214442f803110aa)) (q (w 0x2eb200cc0050a22 0x2db41aa801909de 0x217c42885110036 0x2154002803110ae) (w 0x215c085800101ee 0x2164004885500fa 0x318200cc001002e 0x1d9c219817f11fe))) (q (q (w 0x69425180f7089e 0x12dc6da8bcd0d12 0x214400285110cbe 0x157200dc00110be) (w 0x19242f0811b00be 0x217408380eb0a1e 0xd9c1b687b315be 0x2fcc43189b1050a)) (q (w 0x8dc33d8f190022 0x141400d886901ee 0x47422b848f00fa 0x216400c800910aa) (w 0x215a008c001002e 0x660008011057e 0x197c03e800f0029 0x12ec0058904801f)))) (q (q (q (w 0x214428883ab001e 0x3dc00284e710be 0x2e00085ef10aa 0x2e005805710d1) (w 0x197c6e180131b55 0xc42e400f8002 0x214432f8169001e 0x2ec03e84e710be)) (q (w 0x2c43182850f66 0x5c00888550012 0x21a2001c0050032 0xa143d98003001a) (w 0x3dc42a800b10c6 0x6400b80090022 0xf6400086c90002 0xb1a001c0070002))) (q (w 0x180090002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h110 h122 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2632530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3994 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1066 85),Z2016,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z173,Z4094,Z173,Z173⟩,(R Z1256 u27 27),(R u106 Z2252 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z538 u15 15) u27 27),(R u96 (R u78 Z1540 78) 96),(R (R Z2484 u80 80) u110 110),Z3430⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,(R u37 (R u21 Z2720 21) 37),Z3747⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),Z2047,(R u57 Z2924 57)⟩,⟨⟨Z332,(R Z4111 u100 100),Z332,Z332⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2325 u110 110),Z3245⟩,⟨Z567,(R u96 Z1588 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3501⟩,⟨Z925,(R u37 Z1885 37),Z2778,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z405 u80 80),Z4137,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u92 Z1430 92),(R Z2406 u15 15),Z3298⟩,⟨(R u78 Z650 78),(R u96 (R Z1656 u80 80) 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3560⟩,⟨Z971,(R u37 Z1910 37),Z2812,Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4060 u27 27),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1216 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨⟨Z473,Z4153,Z473,Z473⟩,(R u85 Z1478 85),(R u79 Z2427 79),Z3319⟩,⟨(R u79 Z763 79),(R u106 Z1756 106),Z2675,Z3645⟩,⟨(R u92 Z1020 92),(R u37 Z1971 37),Z2849,Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),Z2022,Z2895⟩,⟨⟨(R Z192 u100 100),Z4098,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u121 Z1274 121),(R u106 Z2261 106),Z3186⟩,⟨(R u79 Z545 79),Z1544,Z2488,Z3469⟩,⟨(R u85 (R u65 Z875 65) 85),Z1825,(R u101 (R u85 Z2746 85) 101),Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,Z2057,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z343 79),Z4125,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1339 u122 122),(R (R Z2352 u14 14) u42 42),Z3259⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u79 Z1595 79),Z2583,Z3517⟩,⟨Z930,(R u101 Z1891 101),Z2793,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),(R u106 Z2152 106),(R u121 Z3036 121)⟩,⟨⟨(R u1 Z415 1),Z4141,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 (R u92 Z1437 92) 96),(R u79 Z2412 79),Z3302⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1677 1) 37),Z2626,Z3608⟩,⟨Z982,(R u101 Z1934 101),Z2823,Z3916⟩⟩,⟨⟨⟨Z149,(R Z4064 u27 27),Z149,Z149⟩,Z1220,Z2202,(R u121 Z3132 121)⟩,⟨⟨(R u106 Z489 106),Z4157,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1500,Z2437,Z3325⟩,⟨(R (R u79 Z771 79) u80 80),Z1770,Z2682,Z3663⟩,⟨(R u92 Z1033 92),(R u101 Z1985 101),Z2855,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),Z2029,Z2901⟩,⟨⟨(R u78 Z287 78),Z4102,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1288,Z2276,(R (R Z3207 u110 110) u122 122)⟩,⟨Z554,(R (R (R Z1574 u15 15) u27 27) u32 32),Z2541,Z3475⟩,⟨Z898,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2766,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R Z2063 u100 100),(R u121 Z2937 121)⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,Z1393,Z2383,Z3263⟩,⟨(R u92 Z601 92),(R u79 Z1599 79),(R Z2591 u122 122),Z3524⟩,⟨Z936,(R u101 Z1896 101),Z2797,Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4051 u27 27),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1189,(R (R u106 Z2167 106) u122 122),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z434 65),Z4145,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1447,Z2416,(R u96 Z3306 96)⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1703 65) 101),Z2639,Z3613⟩,⟨Z990,(R u101 Z1941 101),Z2830,Z3922⟩⟩,⟨⟨⟨Z155,Z4084,Z155,Z155⟩,Z1224,Z2211,(R u121 Z3144 121)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4161,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,(R (R Z1524 u14 14) u32 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3412⟩,⟨(R (R u79 Z775 79) u80 80),Z1775,(R Z2696 u100 100),Z3670⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),Z2862,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4018 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z2034,Z2909⟩,⟨⟨(R u78 Z293 78),(R Z4107 u100 100),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1305,(R u37 Z2287 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z558,(R u96 Z1584 96),Z2560,Z3495⟩,⟨Z906,(R u37 Z1875 37),Z2770,Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),(R Z2086 u42 42),(R u121 Z2941 121)⟩,⟨⟨(R Z400 u80 80),Z4133,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 (R u92 Z1426 92) 96),Z2390,(R u96 Z3294 96)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R u92 Z1643 92) 96),Z2606,Z3547⟩,⟨(R Z957 u27 27),Z1905,Z2803,Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1206 u32 32),Z2181,(R u92 Z3098 92)⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1456 21),(R u79 Z2421 79),(R u96 Z3310 96)⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z1728,Z2644,Z3639⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1960 37),Z2839,Z3927⟩⟩,⟨⟨⟨Z159,Z4090,Z159,Z159⟩,(R u96 Z1228 96),Z2220,Z3166⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,Z1533,Z2466,Z3424⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1788,Z2700,Z3703⟩,⟨(R u85 Z1060 85),(R u101 Z1999 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z3986 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1068 85),Z2017,Z2888⟩,⟨⟨Z179,Z4095,Z179,Z179⟩,(R u121 Z1265 121),(R u106 Z2253 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z539 79),(R u96 Z1541 96),(R (R Z2485 u80 80) u110 110),Z3445⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R u101 (R u85 Z2736 85) 101),Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),Z2051,(R u57 Z2925 57)⟩,⟨⟨Z333,(R Z4112 u100 100),Z333,Z333⟩,Z1319,Z2332,Z3252⟩,⟨Z570,(R u96 (R u79 Z1589 79) 96),Z2577,Z3503⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),Z2790,Z3825⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R u121 Z3026 121)⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,(R u96 (R u92 Z1431 92) 96),(R Z2408 u15 15),(R u96 Z3299 96)⟩,⟨(R u78 Z651 78),Z1659,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3598⟩,⟨Z972,(R u37 Z1911 37),Z2813,Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4061 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1217 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4154,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,(R u85 Z1490 85),(R u79 Z2428 79),Z3321⟩,⟨(R u79 Z764 79),(R u106 Z1758 106),Z2677,Z3649⟩,⟨Z1022,(R u37 Z1972 37),Z2850,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),Z2023,Z2896⟩,⟨⟨(R Z193 u100 100),Z4099,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u121 Z1277 121),(R u106 Z2262 106),Z3193⟩,⟨Z548,(R u78 Z1545 78),(R u57 Z2490 57),Z3470⟩,⟨Z883,Z1831,Z2753,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4029,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),(R Z2058 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z344 79),Z4126,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 Z1369 92),(R (R Z2354 u14 14) u42 42),Z3260⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1596 79),Z2586,Z3519⟩,⟨Z931,(R u101 Z1892 101),Z2794,Z3895⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4047,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u106 Z2158 106),(R u121 Z3037 121)⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 (R u92 Z1438 92) 96),Z2413,(R u96 Z3303 96)⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1678 1) 37),Z2627,Z3610⟩,⟨Z983,(R u101 Z1935 101),Z2824,Z3917⟩⟩,⟨⟨⟨Z150,(R Z4079 u100 100),Z150,Z150⟩,Z1221,Z2203,(R u121 Z3137 121)⟩,⟨⟨(R u78 Z491 78),Z4158,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1507,Z2439,Z3326⟩,⟨(R (R u79 Z772 79) u80 80),Z1771,Z2684,Z3665⟩,⟨(R u92 Z1035 92),(R u101 Z1986 101),Z2856,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),Z2030,Z2906⟩,⟨⟨(R u78 Z288 78),(R Z4104 u100 100),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1293,(R u37 Z2278 37),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u79 Z555 79),(R u96 Z1580 96),Z2547,Z3488⟩,⟨Z899,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2767,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4033,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),Z2064,(R u121 Z2938 121)⟩,⟨⟨Z373,Z4130,Z373,Z373⟩,(R u96 (R u92 Z1421 92) 96),Z2385,Z3291⟩,⟨(R u92 Z607 92),(R u96 (R u92 Z1633 92) 96),(R Z2592 u122 122),Z3525⟩,⟨Z942,(R u101 Z1898 101),Z2798,(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4052 u27 27),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1195,(R (R (R u106 Z2168 106) u110 110) u122 122),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1449 21),(R u79 Z2417 79),Z3307⟩,⟨(R u78 Z714 78),(R u101 (R u65 Z1704 65) 101),Z2641,Z3632⟩,⟨Z992,(R Z1957 u110 110),Z2832,Z3923⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,(R u96 Z1225 96),Z2217,(R u121 Z3150 121)⟩,⟨⟨(R u106 Z500 106),Z4162,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u96 Z1527 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3415⟩,⟨(R u79 Z776 79),Z1782,(R Z2697 u100 100),Z3689⟩,⟨(R u21 Z1052 21),(R u101 Z1996 101),Z2863,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2035,Z2910⟩,⟨⟨(R Z296 u69 69),(R Z4108 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2299 u173 173),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z562,(R u96 (R u79 Z1585 79) 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3496⟩,⟨Z908,(R u37 Z1876 37),Z2771,Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4038 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1158 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z2942 121)⟩,⟨⟨(R Z401 u80 80),Z4134,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 (R u92 Z1427 92) 96),Z2394,Z3295⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 (R u92 Z1645 92) 96),Z2607,Z3550⟩,⟨(R Z962 u27 27),(R u37 Z1906 37),Z2804,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4057 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1213 96),Z2185,(R Z3099 u122 122)⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,(R u21 Z1458 21),(R u79 Z2424 79),Z3311⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R Z1734 u42 42),Z2645,Z3641⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z2840,(R Z3928 u100 100)⟩⟩,⟨⟨⟨Z160,Z4091,Z160,Z160⟩,Z1235,Z2221,Z3167⟩,⟨⟨Z516,Z4166,Z516,Z516⟩,(R u78 Z1536 78),Z2478,Z3425⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,(R u37 (R u21 Z2710 21) 37),Z3742⟩,⟨(R u85 Z1062 85),(R u101 Z2000 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4000,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1069 85),Z2018,Z2890⟩,⟨⟨(R Z189 u100 100),Z4096,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u121 Z1268 121),Z2255,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z543 79),(R u96 (R u78 Z1542 78) 96),(R Z2486 u80 80),Z3446⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101),Z3755⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),Z2052,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z334 79),(R Z4113 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1325 92),Z2343,Z3257⟩,⟨Z576,(R u79 Z1591 79),Z2579,Z3505⟩,⟨Z928,(R u101 Z1889 101),Z2791,Z3854⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u85 Z1169 85),(R u121 Z2109 121),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z408 1),Z4139,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 (R u92 Z1432 92) 96),Z2409,(R u96 Z3300 96)⟩,⟨(R u78 Z654 78),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3603⟩,⟨Z979,(R u37 Z1913 37),Z2814,Z3914⟩⟩,⟨⟨⟨Z139,(R Z4062 u27 27),Z139,Z139⟩,Z1218,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4155,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,(R u85 Z1493 85),Z2429,Z3322⟩,⟨(R u79 Z765 79),(R Z1761 u100 100),Z2678,Z3651⟩,⟨(R u92 Z1024 92),(R u37 Z1974 37),Z2851,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),Z2025,Z2897⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,(R u121 Z1280 121),(R u106 Z2265 106),(R (R Z3205 u110 110) u122 122)⟩,⟨(R u79 Z550 79),(R u78 Z1546 78),Z2511,Z3471⟩,⟨Z894,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2764,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4030,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R Z2059 u100 100),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z346 79),Z4127,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 Z1373 92),(R (R Z2355 u14 14) u42 42),Z3261⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1597,(R Z2588 u122 122),Z3521⟩,⟨Z932,(R u101 Z1894 101),Z2795,Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R (R (R u106 Z2164 106) u110 110) u122 122),(R u121 Z3038 121)⟩,⟨⟨(R u1 Z421 1),Z4143,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 (R u92 Z1439 92) 96),Z2414,Z3304⟩,⟨(R u78 Z702 78),(R u101 (R u65 Z1692 65) 101),Z2630,Z3611⟩,⟨Z985,(R u101 Z1937 101),Z2826,Z3920⟩⟩,⟨⟨⟨Z151,(R Z4080 u100 100),Z151,Z151⟩,(R u96 Z1222 96),Z2205,(R u121 Z3138 121)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4159,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,Z1518,Z2444,Z3327⟩,⟨(R (R u79 Z773 79) u80 80),Z1773,Z2686,Z3666⟩,⟨Z1038,(R u101 Z1987 101),Z2858,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),Z2031,Z2907⟩,⟨⟨(R u78 Z290 78),(R Z4105 u100 100),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1294,(R u37 Z2281 37),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u79 Z556 79),(R u96 (R u79 Z1582 79) 96),Z2548,Z3489⟩,⟨Z901,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2768,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4034 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨(R Z375 u136 136),Z4131,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u92 Z1424 92),Z2387,Z3292⟩,⟨Z618,(R u96 (R u92 Z1637 92) 96),(R Z2593 u122 122),Z3545⟩,⟨Z943,(R u101 Z1901 101),Z2799,Z3905⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4053 u27 27) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3052⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1452 21),(R u79 Z2418 79),(R u96 Z3308 96)⟩,⟨(R (R u78 Z718 78) u80 80),Z1712,Z2642,Z3633⟩,⟨Z995,Z1958,Z2837,(R Z3924 u27 27)⟩⟩,⟨⟨⟨Z157,Z4086,Z157,Z157⟩,(R u96 Z1226 96),Z2218,Z3155⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4163,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,(R u96 (R u78 Z1529 78) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3420⟩,⟨Z795,Z1785,(R Z2698 u100 100),Z3696⟩,⟨(R u21 Z1057 21),(R u101 Z1997 101),Z2869,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),Z2045,Z2911⟩,⟨⟨Z300,(R Z4109 u100 100),Z300,Z300⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2316 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z565,(R u96 Z1586 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3498⟩,⟨Z922,(R u37 Z1878 37),Z2776,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z2943 121)⟩,⟨⟨(R Z403 u80 80),Z4135,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u92 Z1428 92),Z2399,Z3296⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 Z1647 96),Z2610,Z3551⟩,⟨Z968,(R u37 Z1907 37),Z2806,Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4058 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,Z2188,Z3105⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,(R u21 Z1462 21),Z2425,Z3317⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R Z1737 u42 42),Z2646,Z3642⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z2841,Z3930⟩⟩,⟨⟨⟨Z161,Z4092,Z161,Z161⟩,(R u57 Z1242 57),Z2222,Z3168⟩,⟨⟨Z521,Z4167,Z521,Z521⟩,(R u96 (R u78 Z1538 78) 96),(R Z2482 u110 110),Z3427⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u37 (R u21 Z2716 21) 37),Z3745⟩,⟨(R u85 Z1064 85),Z2009,(R (R Z2882 u52 52) u184 184),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4002,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2019,Z2892⟩,⟨⟨(R Z191 u100 100),Z4097,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u121 Z1271 121),Z2256,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z544 79),(R u78 Z1543 78),(R (R Z2487 u80 80) u110 110),Z3447⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),(R u101 (R u85 Z2745 85) 101),Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4027,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1128,Z2053,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z335 79),Z4124,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 Z1326 92),(R (R Z2351 u14 14) u42 42),Z3258⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1592,Z2580,Z3506⟩,⟨Z929,(R u101 Z1890 101),Z2792,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),(R u106 Z2145 106),(R u121 Z3028 121)⟩,⟨⟨(R u1 Z414 1),Z4140,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 (R u92 Z1433 92) 96),Z2411,Z3301⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3606⟩,⟨Z980,(R u101 Z1932 101),Z2815,Z3915⟩⟩,⟨⟨⟨Z141,(R Z4063 u27 27),Z141,Z141⟩,(R u96 Z1219 96),Z2201,(R u57 Z3118 57)⟩,⟨⟨(R u78 Z486 78),Z4156,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1496,Z2435,Z3323⟩,⟨(R u79 Z766 79),Z1765,Z2680,Z3661⟩,⟨(R u92 Z1030 92),(R Z1983 u167 167),Z2854,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1081 21),Z2028,Z2898⟩,⟨⟨(R u78 Z284 78),Z4101,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1282,(R Z2274 u100 100),(R Z3206 u122 122)⟩,⟨(R u79 Z551 79),Z1553,(R u121 Z2516 121),Z3473⟩,⟨Z897,(R (R Z1840 u44 44) u164 164),Z2765,Z3773⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4031,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1133 21),(R Z2062 u100 100),(R u121 Z2936 121)⟩,⟨⟨(R Z349 u69 69),Z4128,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1375 92),Z2382,Z3262⟩,⟨Z600,(R u79 Z1598 79),(R Z2589 u122 122),Z3522⟩,⟨Z933,(R u101 Z1895 101),Z2796,Z3900⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,(R (R (R u106 Z2166 106) u110 110) u122 122),(R u121 Z3039 121)⟩,⟨⟨(R Z429 u137 137),Z4144,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u92 Z1444 92),(R u79 Z2415 79),(R u96 Z3305 96)⟩,⟨(R u78 Z703 78),(R u101 (R u65 Z1698 65) 101),Z2636,Z3612⟩,⟨Z989,(R u101 Z1938 101),Z2829,Z3921⟩⟩,⟨⟨⟨Z152,Z4083,Z152,Z152⟩,(R u96 Z1223 96),Z2206,(R u121 Z3143 121)⟩,⟨⟨(R u106 Z495 106),Z4160,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1521 u14 14) u32 32),Z2450,Z3328⟩,⟨(R (R u79 Z774 79) u80 80),Z1774,Z2691,Z3668⟩,⟨(R u21 Z1044 21),(R u101 Z1988 101),Z2859,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),Z2033,Z2908⟩,⟨⟨(R u78 Z291 78),(R Z4106 u100 100),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1296,(R u37 Z2284 37),Z3211⟩,⟨(R u79 Z557 79),(R u96 Z1583 96),Z2551,Z3491⟩,⟨Z903,(R u37 Z1873 37),Z2769,Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨Z382,Z4132,Z382,Z382⟩,(R u96 (R u92 Z1425 92) 96),Z2388,Z3293⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 (R u92 Z1639 92) 96),Z2594,Z3546⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),Z2802,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4055 u27 27),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1203 u32 32),Z2170,(R u92 Z3088 92)⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1455 21),Z2420,(R u96 Z3309 96)⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z1724,Z2643,Z3635⟩,⟨Z1001,(R u37 Z1959 37),Z2838,Z3926⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,Z1227,Z2219,Z3158⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4164,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,(R u96 Z1530 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3422⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1787,(R Z2699 u100 100),Z3697⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z2875,(R Z3985 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4022 u100 100),Z35,Z35⟩,(R u85 Z1109 85),Z2046,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z331 79),(R Z4110 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2317 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z566,(R u96 (R u79 Z1587 79) 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3500⟩,⟨Z924,(R u37 Z1879 37),Z2777,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z2944 121)⟩,⟨⟨(R Z404 u80 80),Z4136,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u92 Z1429 92),(R Z2404 u15 15),(R u96 Z3297 96)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u96 (R u92 Z1650 92) 96),Z2613,Z3557⟩,⟨Z969,(R u37 Z1908 37),Z2811,Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4059 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨⟨Z462,Z4152,Z462,Z462⟩,(R u85 Z1475 85),(R u79 Z2426 79),Z3318⟩,⟨(R u79 Z761 79),(R u106 Z1755 106),Z2674,Z3644⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z2842,Z3931⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,(R u57 Z1245 57),(R u106 Z2250 106),Z3178⟩,⟨(R (R Z533 u15 15) u27 27),(R u96 Z1539 96),(R (R Z2483 u80 80) u110 110),Z3428⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R u37 (R u21 Z2719 21) 37),Z3746⟩,⟨(R u85 Z1065 85),Z2011,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z3993 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
