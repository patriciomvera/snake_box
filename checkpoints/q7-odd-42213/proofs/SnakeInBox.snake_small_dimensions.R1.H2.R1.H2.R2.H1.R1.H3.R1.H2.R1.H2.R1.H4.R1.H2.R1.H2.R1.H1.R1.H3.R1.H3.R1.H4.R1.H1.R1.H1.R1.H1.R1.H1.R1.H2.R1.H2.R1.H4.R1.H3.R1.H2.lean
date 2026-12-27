import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2741017 : Store4 := (node (node (node (node (node (lf 57349) (lf 8486285992611741450374) (lf 5436465223) (lf 3326235)) (node (lf 10268778631) (lf 11879702695) (lf 140202699579599) (lf 3309933)) (node (lf 12147925125) (lf 136901614297269) (lf 1925347) (lf 917539)) (node (lf 122056126677134) (lf 17248542905) (lf 16577781975) (lf 14362083414))) (node (node (lf 1409359877) (lf 8560118009301034123428) (lf 16040845519) (lf 3195179)) (node (lf 94567664820356) (lf 97318524493969) (lf 59930162520101) (lf 117657408552976)) (node (lf 118207768879251) (lf 9150418326558640242840) (lf 62129856897103) (lf 15771959336)) (node (lf 1859747) (lf 1614019) (lf 8523833435) (lf 17046683744))) (node (node (lf 1006706695) (lf 1925293) (lf 6107619411) (lf 3277119)) (node (lf 936828446616682632) (lf 12282388627) (lf 61029808136231) (lf 13087473688)) (node (lf 18143619768341) (lf 12685107381) (lf 62129856946225) (lf 12080611380)) (node (lf 125906229469349) (lf 14430101703) (lf 69826371108926) (lf 16643981419))) (node (node (lf 11208417415) (lf 12684992677) (lf 1108007568553951430) (lf 3260747)) (node (lf 29138736029715) (lf 1499191) (lf 128108608659625) (lf 12215148598)) (node (lf 155035032051730) (lf 17114325179) (lf 2023635) (lf 786499)) (node (lf 56627600613383) (lf 1044949476048404616) (lf 3350935) (lf 56627600613383)))) (node (node (node (lf 286727) (lf 22542605918217) (lf 7449731143) (lf 3178789)) (node (lf 9731907717) (lf 16040452263) (lf 139652943757518) (lf 3342703)) (node (lf 1237015) (lf 101717107875993) (lf 62129722662989) (lf 1335420)) (node (lf 999903581216882830) (lf 17248493745) (lf 141303956300009) (lf 15772336214))) (node (node (lf 2483200005) (lf 8560118009301034107016) (lf 1712209) (lf 3326251)) (node (lf 1216014783430647814) (lf 11879653521) (lf 59380406698020) (lf 9664552976)) (node (lf 100615582834823) (lf 8254890043) (lf 62129856700463) (lf 139649252048936)) (node (lf 29139809902597) (lf 1613893) (lf 68727732019261) (lf 15301738596))) (node (node (lf 1543626759) (lf 1925307) (lf 1728659) (lf 3178821)) (node (lf 936845489248239752) (lf 33538661720085) (lf 60480052314150) (lf 126454038577176)) (node (lf 17593863946260) (lf 1548469) (lf 62129789829168) (lf 117659958689846)) (node (lf 125905692565637) (lf 14430036103) (lf 9445881518900173848766) (lf 17046683755))) (node (node (lf 1122313) (lf 15906218125) (lf 1108007568553853078) (lf 3293521)) (node (lf 10268876947) (lf 30239925518358) (lf 16712016101) (lf 1597603)) (node (lf 1532059) (lf 1564847) (lf 2056371) (lf 15435874371)) (node (lf 88859811120685952419553314) (lf 647245) (lf 3326217) (lf 88859811120685952419553314)))) (node (node (node (lf 1335429) (lf 22542538801160) (lf 4058707078566841466894) (lf 3326245)) (node (lf 10268844169) (lf 1450033) (lf 53332622835744) (lf 83572547584016)) (node (lf 47830433718279) (lf 12416622745) (lf 68726792429645) (lf 100066832859176)) (node (lf 1335331) (lf 140750240579760) (lf 140754200477928) (lf 139652339056726))) (node (node (lf 10000343173) (lf 385059) (lf 53331750395921) (lf 3309873)) (node (lf 13892706439) (lf 3959857203) (lf 1062977070778040516) (lf 9664692240)) (node (lf 14429642899) (lf 12819341499) (lf 110621361578709332567638062) (lf 117659824472116)) (node (lf 55528894275589) (lf 15369543813) (lf 8389492796) (lf 15435915366))) (node (node (lf 2582715319200744800263) (lf 4094042157) (lf 1761367) (lf 3162439)) (node (lf 3025491222364862709779) (lf 32988905898004) (lf 9076870068535266394310) (lf 136349643374616)) (node (lf 101715094462613) (lf 69823216705591) (lf 1007699) (lf 12214689846)) (node (lf 8412490009117514285188) (lf 15637995717) (lf 3162371) (lf 17046683760))) (node (node (lf 22541129293829) (lf 3288719375) (lf 1826911) (lf 3293523)) (node (lf 1220755) (lf 7010591510958326464662) (lf 1117020816129425576) (lf 15301640227)) (node (lf 1548437) (lf 140200551866551) (lf 1126035161941164210) (lf 1925315)) (node (lf 127005338443943) (lf 1695939) (lf 3178773) (lf 127005338443943)))) (node (node (node (lf 1335443) (lf 92919941079177) (lf 14027448463) (lf 3260711)) (node (lf 1206988890464952324) (lf 62125695639569) (lf 106993846205060452603936802) (lf 98965710602256)) (node (lf 10256777027746147745798) (lf 12416524441) (lf 110016824868412175078228012) (lf 11275075624)) (node (lf 811043) (lf 565315) (lf 2056315) (lf 1925216))) (node (node (lf 11074183301) (lf 10994736881380318609442) (lf 12396716465226540220432) (lf 3326269)) (node (lf 2951695242168969052168) (lf 12282405043) (lf 1062977070777794724) (lf 92369177608216)) (node (lf 14429905047) (lf 68723570860085) (lf 131407143362735) (lf 12080472116)) (node (lf 99517413531813) (lf 56630687883271) (lf 69826438225983) (lf 15436054630))) (node (node (lf 13355786375) (lf 7315365933) (lf 51682885648406) (lf 3342663)) (node (lf 12013756563) (lf 846777897163571348) (lf 9076870068535266164902) (lf 11275624488)) (node (lf 828746454143238280) (lf 1432213954964701230) (lf 679987) (lf 12214829110)) (node (lf 30239724216359) (lf 15637979273) (lf 3252619) (lf 30239724216359))) (node (node (lf 9740061023700435124228) (lf 7449468967) (lf 69825498701911) (lf 3195235)) (node (lf 1253525) (lf 9076653869361651826838) (lf 876643) (lf 876579)) (node (lf 14966546583) (lf 17114325175) (lf 16712130743) (lf 1015875)) (node (lf 127005875364007) (lf 7315529805) (lf 3326231) (lf 127005875364007))))) (node (node (node (node (lf 155653) (lf 8486322024707295297670) (lf 6376005711) (lf 3178785)) (node (lf 11342520455) (lf 12819243183) (lf 14967038159) (lf 3342701)) (node (lf 1220741) (lf 12416639145) (lf 2056427) (lf 1335408)) (node (lf 122058542629014) (lf 17248542897) (lf 16577781943) (lf 125358687682646))) (node (node (lf 2483101701) (lf 8560081976655523119240) (lf 14966972559) (lf 3244331)) (node (lf 1171471) (lf 11879702673) (lf 55531981545509) (lf 9664462864)) (node (lf 10268893319) (lf 1531963) (lf 62129856897071) (lf 11275206696)) (node (lf 1351717) (lf 1630403) (lf 8523833403) (lf 126459138850916))) (node (node (lf 1543577607) (lf 1532079) (lf 5839151123) (lf 3309887)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 60480052543558) (lf 117657945423896)) (node (lf 13745439023113) (lf 1548475) (lf 62129856716849) (lf 139650057355316)) (node (lf 125905424130181) (lf 15503843527) (lf 9445881521099734106302) (lf 16644923512))) (node (node (lf 13355901063) (lf 11611185293) (lf 999917328870719638) (lf 3293515)) (node (lf 29138736029701) (lf 34638307581975) (lf 16712016103) (lf 548899)) (node (lf 155037179535378) (lf 12819292335) (lf 2023603) (lf 1597536)) (node (lf 56628540203047) (lf 127556637982856) (lf 3178761) (lf 56628540203047)))) (node (node (node (lf 286739) (lf 26940786663433) (lf 5302181903) (lf 3195173)) (node (lf 92919001325701) (lf 16040583343) (lf 53332689952801) (lf 3252619)) (node (lf 30238247673875) (lf 136901614297257) (lf 62129722662957) (lf 17046683683)) (node (lf 53328528744465) (lf 104466222612656) (lf 141303956299961) (lf 14362214486))) (node (node (lf 4630683653) (lf 385069) (lf 62128917192783) (lf 3178801)) (node (lf 9731956871) (lf 797232803100295312) (lf 55531914428452) (lf 15771762704)) (node (lf 118207768879239) (lf 4228341787) (lf 69826438291535) (lf 100067638165556)) (node (lf 55528894308389) (lf 1459208065340948484) (lf 8389607532) (lf 136354743648356))) (node (node (lf 2617434119) (lf 1053944579064430754) (lf 14430134419) (lf 3195205)) (node (lf 1543675923) (lf 32988906012708) (lf 131407277777095) (lf 10201423896)) (node (lf 13745371906056) (lf 1548461) (lf 62129789599792) (lf 12214599734)) (node (lf 125906229436549) (lf 15503777927) (lf 9408965512754617893054) (lf 17047576702))) (node (node (lf 13745036271623) (lf 1433647) (lf 9076798001593970114710) (lf 3162451)) (node (lf 99516071190675) (lf 34088551759894) (lf 136904835899561) (lf 14362001443)) (node (lf 1269909) (lf 17114325167) (lf 1859795) (lf 15436636262)) (node (lf 88859811084653856798556166) (lf 745549) (lf 3195149) (lf 88859811084653856798556166)))) (node (node (node (lf 1597573) (lf 26391030841352) (lf 14027448519) (lf 3162407)) (node (lf 11342585993) (lf 62125695688745) (lf 6510215200) (lf 9663963152)) (node (lf 47832447000599) (lf 16711622837) (lf 68726792429613) (lf 11274838056)) (node (lf 303139) (lf 140750240546992) (lf 140754200477880) (lf 15301640288))) (node (node (lf 11074084997) (lf 483375) (lf 62127843418129) (lf 3326257)) (node (lf 13892968591) (lf 3557187603) (lf 1062977070778040484) (lf 139647641436176)) (node (lf 118209782145171) (lf 16845889723) (lf 110621361574202983892762670) (lf 12080382004)) (node (lf 88253503491431971867082756) (lf 15369543813) (lf 2089087) (lf 15772467302))) (node (node (lf 9597689991) (lf 7315267629) (lf 52232641470535) (lf 3211591)) (node (lf 10134659219) (lf 103915996995749) (lf 9076870068535266394278) (lf 10201563160)) (node (lf 828746454143238280) (lf 69823216672815) (lf 1007667) (lf 15772074038)) (node (lf 8412526037914533249156) (lf 13356277897) (lf 3187075) (lf 16644014200))) (node (node (lf 22541666164741) (lf 7449485359) (lf 53332690034775) (lf 3342675)) (node (lf 12147925139) (lf 9076653869361651925158) (lf 1925227) (lf 15302156388)) (node (lf 1548429) (lf 17114325179) (lf 17114800375) (lf 917571)) (node (lf 100616656707719) (lf 1925327) (lf 3326229) (lf 100616656707719)))) (node (node (node (lf 1597587) (lf 128104984289447) (lf 14966972615) (lf 3309863)) (node (lf 9731940485) (lf 11215841098488869093392) (lf 15504023779) (lf 100065222246416)) (node (lf 10256777044238822162438) (lf 16711622825) (lf 15906717868) (lf 125355600674856)) (node (lf 1351843) (lf 581699) (lf 8523849851) (lf 917600))) (node (node (lf 13221798021) (lf 1433773) (lf 14027448465) (lf 3162431)) (node (lf 2951695242168969035784) (lf 12550840499) (lf 1892455) (lf 98966247473176)) (node (lf 118209782145159) (lf 68723570810925) (lf 1076488969238724782) (lf 15772057652)) (node (lf 95119098552453) (lf 12027736550504854511682) (lf 69827176546398) (lf 139653412798566))) (node (node (lf 10134610055) (lf 11879686309) (lf 47834259308566) (lf 3162443)) (node (lf 14161240211) (lf 828761849185206420) (lf 9076870067985174806694) (lf 12080021539)) (node (lf 101165338640520) (lf 1432213954964668462) (lf 67076786634802) (lf 139650191573046)) (node (lf 56628003282983) (lf 15638077577) (lf 3260675) (lf 56628003282983))) (node (node (lf 92918464454791) (lf 4228243471) (lf 69825498701903) (lf 3228003)) (node (lf 99516071190661) (lf 9076653868811560468630) (lf 1007723) (lf 1925155)) (node (lf 14966546575) (lf 17114325167) (lf 17114783975) (lf 1597564)) (node (lf 127005875298439) (lf 7315497029) (lf 3244315) (lf 127005875298439))))) (node (node (node (node (lf 286725) (lf 1384489) (lf 7449747535) (lf 3211553)) (node (lf 84122371432581) (lf 16040468655) (lf 17114587351) (lf 3211631)) (node (lf 1482901) (lf 12416639129) (lf 1941613) (lf 16644333688)) (node (lf 122058542629006) (lf 17248526521) (lf 16577650871) (lf 126458199326806))) (node (node (lf 4630585349) (lf 8560118005452542083208) (lf 16040714383) (lf 3260715)) (node (lf 1216014781417381894) (lf 11879686313) (lf 59930162274341) (lf 125353990062096)) (node (lf 12282175639) (lf 4228358203) (lf 69826572574799) (lf 136350717116456)) (node (lf 29140078370853) (lf 1728707) (lf 17114816699) (lf 15301697636))) (node (node (lf 2617319431) (lf 1925295) (lf 12470404365078690807826) (lf 3326271)) (node (lf 936845489248256140) (lf 1482805) (lf 60480052543526) (lf 10201333784)) (node (lf 18143619768329) (lf 12685107381) (lf 62129722499121) (lf 12214362166)) (node (lf 99517413499013) (lf 13893165191) (lf 9445881521099733975230) (lf 1015915))) (node (node (lf 13356032135) (lf 15906218149) (lf 1108007568553951382) (lf 3342667)) (node (lf 1243006692703223812) (lf 34088551858214) (lf 136904835915945) (lf 1597475)) (node (lf 155037179789339) (lf 1564855) (lf 2056419) (lf 15301640259)) (node (lf 56628540137479) (lf 127557309087880) (lf 3227913) (lf 56628540137479)))) (node (node (node (lf 9518817198302440767492) (lf 26940786647049) (lf 7449862223) (lf 3227941)) (node (lf 10268778629) (lf 16040452239) (lf 6510329936) (lf 3187075)) (node (lf 47830433718291) (lf 136901614297241) (lf 68727060930637) (lf 17046986878)) (node (lf 158331889188880) (lf 1153025970829459632) (lf 136905775456441) (lf 136353804124246))) (node (node (lf 4630814725) (lf 368675) (lf 53331750412305) (lf 3211569)) (node (lf 11745239183) (lf 1466419) (lf 59380406452260) (lf 9664593936)) (node (lf 118209782161559) (lf 8254906427) (lf 69826438291503) (lf 12080144436)) (node (lf 55528088969221) (lf 1876165) (lf 68727664902204) (lf 15301836900))) (node (node (lf 4764917767) (lf 1417261) (lf 1728661) (lf 3227973)) (node (lf 5570207763) (lf 32988906012692) (lf 128108608413863) (lf 15771828248)) (node (lf 17593863946248) (lf 12685058221) (lf 62129655382064) (lf 125356540198966)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 17249067257) (lf 16643981424))) (node (node (lf 22541666164743) (lf 3288719399) (lf 6376087635) (lf 3227987)) (node (lf 10268876947) (lf 101717107957911) (lf 15638241449) (lf 14362632278)) (node (lf 1269901) (lf 2089151) (lf 1859763) (lf 1925187)) (node (lf 88859811120685952352403462) (lf 745551) (lf 3162383) (lf 88859811120685952352403462)))) (node (node (node (lf 1335431) (lf 26391030824968) (lf 14966989007) (lf 3211559)) (node (lf 11342651529) (lf 62125695688721) (lf 1859683) (lf 10939924496)) (node (lf 47832446984211) (lf 136901614280873) (lf 68726792233005) (lf 13087604776)) (node (lf 319523) (lf 140750106329264) (lf 136905708339384) (lf 15435874400))) (node (node (lf 13221568645) (lf 483363) (lf 62128917192721) (lf 3178813)) (node (lf 927837190414786694) (lf 3959873587) (lf 1044961022799544484) (lf 10200834072)) (node (lf 12282159239) (lf 9224227824150620029082) (lf 140203773452495) (lf 125356405981236)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 69827243663423) (lf 15435956326))) (node (node (lf 10134560903) (lf 4094009381) (lf 52232641372183) (lf 3227975)) (node (lf 10403094675) (lf 103915996881045) (lf 8781695141208057757862) (lf 139648178307096)) (node (lf 84122707067016) (lf 1432179320012849198) (lf 811091) (lf 12214730806)) (node (lf 8412526040113556504708) (lf 15637995657) (lf 3195139) (lf 139654620758136))) (node (node (lf 22541666230281) (lf 4228243495) (lf 69825498701915) (lf 3318163)) (node (lf 10268876933) (lf 9076653869361651925142) (lf 893035) (lf 15435874339)) (node (lf 103364428988556) (lf 12819292335) (lf 16712130791) (lf 1597552)) (node (lf 127005875314855) (lf 15705161922) (lf 3227927) (lf 127005875314855)))) (node (node (node (lf 873787397950718084) (lf 128104984289445) (lf 16040714439) (lf 3326247)) (node (lf 11611021453) (lf 11216124826914795126800) (lf 8634112179769926238370) (lf 9664225296)) (node (lf 10268893331) (lf 16711622809) (lf 1957999) (lf 126455112319016)) (node (lf 1368227) (lf 680003) (lf 8389615707) (lf 16643981408))) (node (node (lf 7231862348606289805445) (lf 1417379) (lf 14027440272) (lf 3211583)) (node (lf 97316511015053) (lf 12148170899) (lf 61029808365607) (lf 100065759117336)) (node (lf 7896026202252887867526) (lf 1423171021246464044) (lf 1144045712696787118) (lf 12080513076)) (node (lf 125905692598437) (lf 12027664488512300269574) (lf 69827176546366) (lf 917611))) (node (node (lf 11208351879) (lf 12685025453) (lf 51682885550102) (lf 3195211)) (node (lf 7748434236364146507923) (lf 846776247694688404) (lf 136904835916005) (lf 12080930868)) (node (lf 101165338624136) (lf 12819325111) (lf 2056439) (lf 14362001475)) (node (lf 30239321546759) (lf 127557309087940) (lf 3293443) (lf 30239321546759))) (node (node (lf 9731907719) (lf 7449600047) (lf 69825364451415) (lf 3309923)) (node (lf 10268876933) (lf 12416639157) (lf 1941739) (lf 1335403)) (node (lf 14966513807) (lf 12819341489) (lf 17114783959) (lf 17046683715)) (node (lf 6715398561535624495238) (lf 486432745389064204) (lf 3277083) (lf 6715398561535624495238))))) (node (node (node (node (lf 155655) (lf 26940786663461) (lf 6375989319) (lf 3244321)) (node (lf 92918464454789) (lf 11745419407) (lf 17114587343) (lf 3285391)) (node (lf 12147925125) (lf 16711622839) (lf 68727060930661) (lf 1015843)) (node (lf 122058542596238) (lf 17248526513) (lf 2039929) (lf 14362173526))) (node (node (lf 2483134469) (lf 8560118009301034123400) (lf 8781650092566125265038) (lf 3309867)) (node (lf 1216014783430656015) (lf 11879686289) (lf 59380406698052) (lf 126453501706256)) (node (lf 14429659287) (lf 4094124083) (lf 69826572574767) (lf 11275305000)) (node (lf 55528357437477) (lf 1859779) (lf 139654822969530) (lf 15772450916))) (node (node (lf 4764803079) (lf 1532067) (lf 1761491) (lf 3350935)) (node (lf 936845489248256136) (lf 29140480991253) (lf 56631426072614) (lf 125354526933016)) (node (lf 18143619751945) (lf 12685058221) (lf 62129789829200) (lf 13087719478)) (node (lf 125906229502117) (lf 15503909063) (lf 9445881521099197104318) (lf 1925244))) (node (node (lf 7305658333200028598407) (lf 15906349229) (lf 1108003719927611542) (lf 3178833)) (node (lf 1243022085866012676) (lf 34088551858198) (lf 15638257833) (lf 1335363)) (node (lf 1269907) (lf 17114325175) (lf 2056403) (lf 15302418532)) (node (lf 88858040197222780681601030) (lf 127557309071496) (lf 3293449) (lf 88858040197222780681601030)))) (node (node (node (lf 1106053) (lf 26391030841380) (lf 7449731087) (lf 3309861)) (node (lf 11342520453) (lf 8781505959783715618958) (lf 6510329888) (lf 3219847)) (node (lf 30238247673863) (lf 12416622761) (lf 68727060930605) (lf 98967321215016)) (node (lf 158336117121040) (lf 140750240579768) (lf 141303956185273) (lf 14362312790))) (node (node (lf 9463472261) (lf 483373) (lf 62128917192781) (lf 3260721)) (node (lf 13892722831) (lf 3691421747) (lf 128108474179749) (lf 136349106503696)) (node (lf 12282159251) (lf 4501284810151336230938) (lf 110620845065368920025317422) (lf 13087703092)) (node (lf 55528894341157) (lf 1613957) (lf 8389607484) (lf 139653278580836))) (node (node (lf 4765048839) (lf 3288703013) (lf 14094467220) (lf 3342661)) (node (lf 5570224147) (lf 29140413874196) (lf 127008828350631) (lf 10201464856)) (node (lf 17593863929864) (lf 1564735) (lf 1007715) (lf 126456051843126)) (node (lf 8412526040113757855906) (lf 127008023044231) (lf 17249059064) (lf 1015920))) (node (node (lf 13745036271621) (lf 4228259887) (lf 549490837693284378) (lf 3277139)) (node (lf 12147925139) (lf 100617327796375) (lf 16712016041) (lf 1335392)) (node (lf 1548443) (lf 12819325111) (lf 1728691) (lf 1597547)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 3211535) (lf 100617059377319)))) (node (node (node (lf 1597575) (lf 97318121824421) (lf 16040730831) (lf 3227943)) (node (lf 6198790635083801870468) (lf 62125695672361) (lf 6913040483) (lf 92368640737296)) (node (lf 47832446984199) (lf 136901614280857) (lf 110016824881924623630434348) (lf 117659019165736)) (node (lf 417827) (lf 1597507) (lf 140754200363192) (lf 876640))) (node (node (lf 11074117765) (lf 876603) (lf 12396644407632502292496) (lf 3309885)) (node (lf 1187857) (lf 3691405331) (lf 1062975421309026468) (lf 10939990040)) (node (lf 14429642887) (lf 1548349) (lf 140203773452463) (lf 126455917625396)) (node (lf 88255274414894044026257412) (lf 56630687948871) (lf 69827243532351) (lf 136354877866086))) (node (node (lf 11208302727) (lf 7315234853) (lf 51682885648454) (lf 3293511)) (node (lf 10403111059) (lf 846777897163571364) (lf 9076843046387410583718) (lf 11274616867)) (node (lf 101165338640532) (lf 1432213954964701238) (lf 811059) (lf 136351656640566)) (node (lf 1368103) (lf 15638077637) (lf 3227907) (lf 17046683772))) (node (node (lf 9739988966106397196292) (lf 3154436111) (lf 53332690001999) (lf 3162467)) (node (lf 12147957909) (lf 9076626847213796245654) (lf 909419) (lf 15436374118)) (node (lf 10403111055) (lf 140200551833775) (lf 16712130775) (lf 16644595832)) (node (lf 127004935774343) (lf 5436448837) (lf 3277079) (lf 127004935774343)))) (node (node (node (lf 1089541) (lf 6789194545579406164104) (lf 13893165199) (lf 3162411)) (node (lf 11610988677) (lf 11879702697) (lf 1876069) (lf 13087408144)) (node (lf 100615582834835) (lf 136901614182553) (lf 69826572574823) (lf 11275165736)) (node (lf 1466531) (lf 811075) (lf 8389615675) (lf 1015904))) (node (node (lf 1105927) (lf 1532077) (lf 1728595) (lf 3244351)) (node (lf 792713258540826760) (lf 12550856883) (lf 56631493189671) (lf 10201096216)) (node (lf 1253401) (lf 1423205656064114732) (lf 62129856946257) (lf 136351522422836)) (node (lf 99517145063557) (lf 12027736546106338197510) (lf 69827176415294) (lf 1925232))) (node (node (lf 13355835527) (lf 15906250925) (lf 423386199232135190) (lf 3244363)) (node (lf 1220629) (lf 846777897163456660) (lf 15638257893) (lf 12214255651)) (node (lf 1269787) (lf 1564859) (lf 2023651) (lf 14362894422)) (node (lf 56628540153895) (lf 114362498449544) (lf 3326211) (lf 56628540153895))) (node (node (lf 92919001325703) (lf 4058562945784431820814) (lf 69825364418639) (lf 3342691)) (node (lf 12147957909) (lf 101717107974297) (lf 1958123) (lf 1925283)) (node (lf 104463940632718) (lf 12819308721) (lf 17114783927) (lf 17047249022)) (node (lf 8486322024707362447522) (lf 1695823) (lf 3293467) (lf 8486322024707362447522))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f661db847708ad 0xbc6178856305f1 0xb7a17cc2b905e9 0x16fa3edc101037e) (w 0x98c0ba47dd8b36 0xdac12547df84c2 0x15442df436186c2 0xd2418882d886d7)) (q (w 0x15f424084608fc3 0x131c2ab82e88fc7 0xd4c0ec82e48fcb 0x182431181b50472) (w 0x17442eb85d30bb2 0xa3405a47e7801a 0x158c2b684d28fd3 0x1fb628f85bc8fd7))) (q (q (w 0x11623f7c55305cd 0xabc17347f18ab2 0x1fd62be84648fe7 0x48c00e47f7824e) (w 0x158423447f9823a 0xebc227446388c6 0x18623fdc10708d3 0xda412546198d0e)) (q (w 0x125c26147fd86be 0x200618c815a8fff 0x165a401c5cd0fad 0x1a3c32e4805863a) (w 0xc7418c8724900f 0x202e40187d29013 0x165a406c37905e1 0xde417a480f89de)))) (q (q (q (w 0x12c2409c57f1023 0xc64388481589da 0xc0c35c4817860a 0x119a40bc8170d7a) (w 0xc6c3684819878e 0x16ea40dc8090d72 0x207e22b881d8aa2 0x2086188830f0d71)) (q (w 0xb62411c3c908c5 0xa9412548258ac6 0x9ec13b82e4904f 0x20a615782ce84ef) (w 0x20ae2b985770f21 0x20b618883190e1d 0x1cf2417c0ff0e85 0x19d4331483181fe))) (q (q (w 0x20ce11c83ef0c4e 0xb6241ac5770b25 0x207a41bc0f3057a 0x1652205c40b081e) (w 0x6e416f440f89de 0x8e42f08628903f 0x20e607c81548c53 0xbc241dc57f05e9)) (q (w 0xbd241ec36503e6 0x12143fb483f8582 0x17d634585f48fef 0x722fcc5e10bf1) (w 0x119a382c7050eee 0x7bc17847778792 0xdc61b8824a9083 0x210e0cd819d0449))))) (q (q (q (q (w 0x8e2422c5a10b7d 0x15cc2c946278c4e 0x212628f85c0908f 0x212e27381f7044d) (w 0x49c376875f0ff1 0x1b842c282f68ff3 0xba2426c19d033e 0x141c2d8484f855a)) (q (w 0x214e15782cc90a3 0x113a42ac09102a9 0x111c23248578766 0x216e2cd85ae90b3) (w 0x57242ec1ab0595 0x106c244485f81ea 0xeb425a4861830e 0x21962a985ae90c7))) (q (q (w 0x219e1d183c307e9 0x11e422b48698d9a 0xfbc403868490d7 0xb92436c52f100f) (w 0x1a2c2eb486f855e 0x146a438c00d0c46 0x21ce25884b504ca 0x172a43ac1ab041d)) (q (w 0xecc43948778ad2 0x21ee283854c90f3 0x12a243ec2af0595 0xcdc2d6487f8a9e) (w 0x220e0d584aa9103 0x3722efc5e10bbd 0xafc2b845e1857a 0x221e06b813c910b)))) (q (q (q (w 0x92a444c2bf0495 0x44c22e488b8b4a 0x223e15782e8911b 0x1ff2446c4791119) (w 0x22461ca83930696 0x32449c4350921 0x60a2ebc5d90bae 0xcdc2d745d982d2)) (q (w 0x225e03a814c912b 0xbd244cc3fb0b55 0x226e0ce81f91112 0x92a44ec2b905ad) (w 0xaa41c5489f83e2 0x21c643882389143 0xb92311c6230471 0x153c25348a38aae))) (q (q (w 0x197e32f83ee914b 0xd361a683410495 0x53a453c4710b95 0xe416c48a980d2) (w 0x22b613082d89157 0x227206cc0d90585 0xc0417c48af8602 0x22ce2a985be9163)) (q (w 0x17462e985d10019 0xe2a2e9c3650715 0x44c22d48b5866e 0x22e6084845c916f) (w 0x229a445c5031115 0x11c424748a78b32 0x22f615f83349177 0x1d2245fc0df0291)))))) (q (q (q (q (q (w 0x15d42c848c1860e 0x2316071814e9187 0x1652463c11305d1 0x1652464c1fd0602) (w 0x232e2668575062a 0x233622d855905d1 0xecc25a48cf8226 0x2324122886691a3)) (q (w 0x1940ce85751196 0xde42e54867899a 0x7f412283f49193 0x1940ce83a30636) (w 0x13342ba83cd0b2a 0x1e3c44687589197 0x23561d183f491a7 0x42443048d78f12))) (q (q (w 0x107c17282e9069e 0x16cc157888d11ae 0xed40eb88691196 0x169c06c857090c3) (w 0x107c20d818902d2 0x10fc084834f11aa 0x11e4435845d0fba 0x234c43087530e92)) (q (w 0x15d41da85b31196 0x219c43484cf033a 0x62604e80c481b3 0x1d6a20fc8650599) (w 0x1e42267c0d90b9a 0xed446a83cd119e 0x17343e5886903ae 0x123206cc0d9099e)))) (q (q (q (w 0xed445c44cf88f2 0x21a623c848e90c3 0x13342ba83070b29 0x4240c340d981b2) (w 0x11e439448b9829a 0xb042b848cb8e2e 0x59c06e48d38892 0x61a46cc0f111af)) (q (w 0x172a443c185110e 0x1cec46a48db86e6 0x164406c83c310ce 0x30206cc4cd0aea) (w 0xc342ca4867810a 0x15d418e859491ab 0x5fa06cc0d9099a 0x141c2d548dd82ce))) (q (q (w 0x143c19d85ac91bf 0x238e084845a91c3 0x236a433c09b10cd 0xa1c05a48db8b4a) (w 0x239e04a815c91cb 0x49417a48e9863e 0x155c25448eb861a 0x155426148ed859e)) (q (w 0xd32478c45b11df 0x23ce1c9838f0546 0x16ea47ac0ad018d 0x126c26b48f78a3e) (w 0x92a47cc57509ba 0x22ac45748fb8a6e 0x112c23348ab8572 0x119a099c5850266))))) (q (q (q (q (w 0x1f1c1a648af888e 0xd0c1a5824a91fb 0x240624b84c491ff 0x1652325c68f0c95) (w 0x107429e490389d2 0x241e2aa84c6920b 0x1322484c49b09a5 0x147c480490b83be)) (q (w 0x243e28f84c4921b 0x3ec0ae803305b5 0xe541b188fe9223 0x153c26149138726) (w 0x245e07f82da922b 0x217a48cc59b0b75 0x141c2d6485f811a 0x14741da84da9237))) (q (q (w 0x56c0188156923b 0x15d426e8594923f 0x248e07f82d89243 0xd343fe82810725) (w 0xa9c3fe4925868e 0xa3a493c38f072a 0x1ff41518929815a 0x249c1a3834d124a)) (q (w 0x75c1da84d6868f 0x24ae0fc82f2924b 0xcd2483c90708b5 0xd9c179492d82d2) (w 0xcc16f492f8afe 0x16426b40318062 0x24ce07f844e9263 0x135a49ac51f1231)))) (q (q (q (w 0x111c49949378af6 0x177e2ef800c9273 0x31a49dc59b0b55 0xddc1b8493d8156) (w 0xdde0e582da86e3 0xf92495c5831255 0x22b416d493f8796 0x75c1a782f0915b)) (q (w 0x250e28f85489283 0xdd41788287030d 0x251e14082f0928b 0x1b3a4a4c497098d) (w 0xbe24a5c6910532 0x109a17cc3670afe 0xeb40e8494d815e 0x1f3a4a7c2db089e))) (q (q (w 0xbca4a8c6b10532 0x251c1c9495380c2 0xd94178494786c6 0x255e092815692ab) (w 0x204a4acc59b0b79 0x17124adc2b9024a 0x2576445824b06e6 0x171e2e3855d0b91)) (q (w 0x172601b826303a1 0x23923f4c4250fd1 0x66c2e448e580ba 0x7fe0ce81fe8b93) (w 0x169a161c19f0585 0x13fc29d45a78a06 0x12761d3849c8a77 0x80a0fec19d03f9))))))) (q (q (q (q (q (q (w 0x6741004203833a 0x14f627f853c8403 0x74228dc4fd0a35 0x66c0e641d18336) (w 0x74e0cd81d2839b 0x73a0eac19b03a9 0x15e445841cf8336 0x257e2bb85909163)) (q (w 0xbe24b0c5770b29 0xbfc4ad42f985fa 0x241627f890485ff 0x146207bc0f70fc1) (w 0x13d428b451989ea 0x79e0ca81e68a2f 0x7a20f6c19503d9 0x6540f541e9832a))) (q (q (w 0x11161ce844483d7 0xeea1dec39b0779 0xe6c1df43bb8736 0x6ce0c981b2877f) (w 0xeaa298c4f70a61 0x13dc29943ab8732 0x14be27b852e8a67 0x6d224cc4f90931)) (q (w 0x64c0db41b58326 0x1f8609a883c836f 0x22aa41ec0831095 0x15e4475484b8602) (w 0x226e2c1889a9157 0x1f9a205c47f0815 0x177400647e78326 0x17562ea800c8bbb)))) (q (q (q (w 0x8e2006c5db0019 0x188411c45db8c3e 0x8e631282388c3f 0xfba310c65b07dd) (w 0x19841f746258cba 0x197633183ee8cb7 0x11121f7c66507dd 0x19b422246618ce2)) (q (w 0x199633784448cc7 0x1112336c6730889 0x19ec24c44458cd6 0x19be33f84988cd7) (w 0x1262338c6790931 0x19dc24c46738cfa 0x18ee346863a8933 0x184a2f6c68d0bd9))) (q (q (w 0x1a3432846138d1a 0x176e34685da8ca3 0x1112310c68d0c41 0x1a3424c44458d1a) (w 0x17ae34785ea8933 0x1752305c68f0c15 0x1a3c30f45d58d1e 0x189634786248c3f)) (q (w 0x1792338c68f0ce1 0x1a2c30645e58d16 0x185e34586168c1b 0x1952326c68b0c99) (w 0x1a2c33146558d16 0x19ae345866a8cc7 0x32317c6870c5d 0x1a1c11c400d8d0e))))) (q (q (q (q (w 0x196e343865a8473 0x17fa2f3c6750bcd 0x19d432b45ff8cea 0x19a633a86688caf) (w 0x19722eec6750bb9 0x19d4330465d8cea 0x191632386448cc3 0x1802308c6470c21)) (q (w 0x191c30e46018c8e 0x17a632385e88c3b 0x18e22f9c6470be5 0x191c31946398c8e) (w 0x191e3b8801c8c67 0x721f8c3f10039 0xe8400e43a5874a 0x19d6372801c8743))) (q (q (w 0x7233bc76f0039 0xe8c00e4397872e 0xe9e1d3801c8747 0x7233cc7150039) (w 0x1dec00e467b8ece 0x19fe3bf801c8cfb 0x72343c7750039 0x1d1c00e468b8ebe)) (q (w 0x1a3e3b5801c8d1b 0x72360c6c10039 0x1cbc00e46e58ec6 0x7634f801c8e2b) (w 0xfd200dc01b07e9 0x4c1fa469f8dd2 0x5e00b83f48027 0x191a1fac6ff0d3d)))) (q (q (q (w 0x68424e46478dfe 0x19d60c88674893b 0xe5a33bc6fd0ced 0x6841d343978dce) (w 0x1a7e18187e0874f 0x19ca337c1990cdd 0x66424c46738332 0x19c60cc86708933)) (q (w 0x19e2335c1990cd5 0x1bcc33d46798db2 0x19f6384867c8cf7 0x1a1a33fc70d0cfd) (w 0x1bb434546878e06 0x1a36370868c8d17 0x1b02347c6f70d1d 0x1bbc37246c18d6e))) (q (q (w 0x1ba636e87148dc3 0xbc200ec6950039 0x6ac47646959136 0x16c428284b68e2b) (w 0x21c2397c44f0ad6 0x6a43a3c2b30562 0x1c123afc2d1059a 0x1f0c00980170036)) (q (w 0x1d9e2c184d68ec7 0x96c0ea476b83ea 0x7dc273883d044a 0x1dc61b8883a8edf) (w 0x13d412983fb1065 0x1cda3bac4a90956 0xb6a3bdc73d0a3e 0x7d4269477f837e)))))) (q (q (q (q (q (w 0xa6403a82148fc3 0x246c2a9885c907b 0x23ae01c82d69137 0x18840d686490755) (w 0x16aa476c4a9094e 0xb7a4adc4a90a9e 0x7844384963820a 0x75c107496583b6)) (q (w 0x92a4b4c1a312cf 0x175a4b5c2a70546 0xad43ba496d8216 0x77c26247758aae) (w 0x21124b7c4970a3e 0x10bc1f7484588ea 0x16842dd49718856 0x150c4bac97112e7))) (q (q (w 0x14242a349778916 0x11d42dc865d12f3 0x189c4bb848d08f6 0x17024bbc3510c52) (w 0x25ca4bdc48b0a86 0x168c314497388ea 0x77c480497d8b7a 0x260615d892c92ff)) (q (w 0x260e27a84f70a91 0x26160ca8193041d 0x261e225813101b9 0x26260778167057a) (w 0x14624c5c3c709b5 0xb9a4c6c65d0d02 0x2646085898f856e 0x4e44c9c36505e9)))) (q (q (q (w 0x26562c282b905fa 0xd5e1ab823306b5 0xd6e1b2836d0eb5 0x131a4cbc55905cd) (w 0xf043f1499983be 0x266e24187628fc7 0x125c4cec51f0985 0x25ee4bb897a933f)) (q (w 0x1dd24d0c55305c9 0x42417582e7040e 0x1dd6238847b08d6 0x19fa4d1c1dd05d1) (w 0x26963e58013002e 0x269e04d80890191 0xe4249ec07d1279 0x168c1aa49a986da))) (q (q (w 0x10ec06449ab8c8a 0x26b604d80890026 0x174a4d7c2fd05e9 0x13dc2a345d385fa) (w 0x12a437849b189ea 0x3224d9c1930332 0x43c4b649b58b92 0x26de09c885892db)) (q (w 0x208a4dcc51f0a8d 0x141c25349bb826e 0xe7c3b28779137b 0x166c48d49bf8732) (w 0x270e31a833c9383 0x173a4e2c3290bb6 0x271e1ca838b06ce 0x26c05f817702e9))))) (q (q (q (q (w 0x4dc33e80890202 0x18844e149c99312 0xd6411c86409397 0x167447649cd864a) (w 0x25f41f748ed8a9e 0x150423d847512ee 0x27243fa49778a12 0x25dc3eb87f5888e)) (q (w 0xa5c1498291137e 0x254438387c50f5a 0x11c44ca87590692 0xd243fa4977891a) (w 0x16041e3877492fb 0x25bc23a85b90f72 0x25dc2a3897d0fae 0x111c4df848d08e2))) (q (q (w 0x1c1c3d682930522 0x1dd64ca875912a2 0x25ec3eb84850fe9 0x1dd438387c50522) (w 0x26fc1a489950eb2 0x25443d682970526 0xf1c3ff87b88eeb 0x25bc3dc47f5876a)) (q (w 0x16142c087d70eb2 0x22ec23047ff8afa 0x1ffc24985430fea 0x150e22387ad0eea) (w 0x16c42d584fb1389 0xa5c28389b30eeb 0x1fd62a182c50526 0x19ea4bbc4fb0b55)))) (q (q (q (w 0x1e9c14889ad1376 0x151424684711312 0xa5c14982c50eea 0x1fd414c86a50de2) (w 0x4dc3bb45438a86 0x262422783af0cfa 0x1eb43ff8447020a 0x10bc47685aa8eef)) (q (w 0x260c283854d0856 0x1ffe15a855a8feb 0x5c476c48308c5 0x19ec4bdc1370792) (w 0x1e9c223844f075e 0x16ba4bec1051312 0x1fd44be49838b3e 0x150e4df85430eee))) (q (q (w 0xb1414982970ee9 0x1fd43c185070dd6 0x26fc2a187830f1e 0x269c49e87048a87) (w 0x1fd61b685ca8eef 0x13124bec0df089d 0x16f24cac52303b6 0x119a4e2c26f04e6)) (q (w 0x1ff41c849c98272 0x9b44d089c4939f 0x176c31549a184de 0xac25649d1853a) (w 0x199e310866693a7 0x27562c083c708c1 0x193a28bc2530a2d 0xe6401583ab0bbe)))))))) (q (q (q (q (q (q (q (w 0xae417e82d893af 0x17442f880e693b3 0x24a61ba892893b7 0x12a24dbc585136d) (w 0x9b417549dd89f2 0x9bc17249df84de 0x25de27a897693c3 0x278e0ca81930421)) (q (w 0x16aa4f2c2510b61 0x279e28883f7114a 0x131a4f4c4a10ab5 0x125c25449eb809a) (w 0x101c20684c293db 0x27be32783aa881b 0xeaa4f5c04b13d5 0xfe428b49f187ee))) (q (q (w 0x1c343e589ce93e7 0x274e0d689d2939f 0x10e61f683eb0871 0xeaa4fac13905f5) (w 0x18a434149f78c96 0x16ea28bc4f50a2e 0x13424fcc4fb09ee 0x12142e549fb878e)) (q (w 0x124420285ba93fb 0x13d44ee49ff88f6 0x144c12885ac93bb 0x229645285ac9403) (w 0xe824d7c2b9135d 0x21fc5004a038076 0xa41084a018a26 0x6c00b867a940b)))) (q (q (q (w 0x94c4f24a078026 0x6b4039821493cb 0x282e22388189413 0x23f2506c585135d) (w 0x66c50148fd8e12 0x283e2d185bc9407 0x1a1a508c16d0189 0x26243df87fb12f6)) (q (w 0xe8a4c4c543088e 0x5c3454a138036 0x28563c4801b0026 0x1e2a50bc10513b1) (w 0x172a2a1c5431312 0x22b44a749898aca 0x253e3fd82bd01e6 0x16141e4813b08cd))) (q (q (w 0x286e24b84aa9433 0x16aa50bc349142d 0x111c4ea4a1d87f2 0x287e09d820093ab) (w 0x288623d84750cb9 0x288e23d84750cbd 0x26963e5801b1349 0xd1c479828b0699)) (q (w 0x10c4249428b924e 0x67c0cd82d6868f 0x23ce1a482de8863 0x28963df828b0d59) (w 0x284e1e083c91425 0x1efc00d80170d0d 0xfde1fb84a6944f 0x1182514c59d0b55))))) (q (q (q (q (w 0x7f2515c3c10906 0x28b626b84d10512 0xb6224ec5010939 0x77c10748eb91d6) (w 0x28c622583a4945f 0x286a519c1370cfd 0x166c46f4a358752 0x28e620b853c946f)) (q (w 0xef2206c40d0921 0x7941744a3b809e 0x188c2ee896d147b 0x10042614a3f8c4e) (w 0x129a206c40d080a 0x312520c399073e 0xbca017c0c7005e 0x14742624a4383de))) (q (q (w 0x291e1d681d0948b 0x19e2524c5070a91 0x3ec0ae4a4b8102 0x15bc4994a4d811a) (w 0x29464888035149f 0x211a498c0571261 0x15c0ac48478b9a 0x14ea52ac2f714a7)) (q (w 0x1532265c41d0996 0x2041d24a57886a 0x296e21a849294b3 0x26ea52ec12302b5) (w 0x12bc0e84a5f88e2 0x1540ae4a618076 0xebc5234a6382ae 0x299621483e0948f)))) (q (q (q (w 0x299e16d88ad03a1 0x134a534c2a70715 0x54a06cc4d101b2 0x12c2042c0f5010a) (w 0x19e2535c4dd0936 0x22c2536c12f026a 0x254e15c857912a6 0x802061c0550185)) (q (w 0x25ac4484a6f80c2 0x126c06c4a718686 0x1042539c57509ba 0x125c4de440b8816) (w 0x29d627185948823 0x23fa538ca71124d 0xdb41c785c7050a 0x22b45304a779122))) (q (q (w 0x29ee4b5838a94f3 0xdda53ec5cd0b89 0x4ec45741018202 0xdde239848e8277) (w 0x22be0ca819705c9 0x29fe1ce839b116d 0xb7c16c82bd1405 0x2a0e06a83969503)) (q (w 0xe7c1ce82af0ab5 0x29ce28e8a72950b 0xe5a541c0fd1505 0x2902543c0d50206) (w 0xe6c4714a418a0e 0xf0c26848e3873a 0x1d92544c57b0a6a 0xe6c4354a8b8956)))))) (q (q (q (q (q (w 0xca43ff4a8d873a 0x1fde22387f68653 0x116a547c58113f5 0x134a548c39d0736) (w 0x10640c34217842e 0x68c0e58a8a9527 0xe641cb834905be 0x2a2e1888a83073e)) (q (w 0x2a2c54ac0d702ad 0x55a545ca830622 0x247a471ca8311c6 0xe5c471875d024e) (w 0x552471ca83152a 0x220a54ac397011a 0x113a54bc39f0732 0x2a5c3b28a99875a))) (q (q (w 0x2a0c22387130e5a 0x2a6e47183191516 0x1cba54ec2650399 0x36c54c472f875a) (w 0x116c3b28109152a 0x2a0c1ce839b152e 0x2a6c3ae8a8b0e5a 0x36e47183190e26)) (q (w 0x562471c31902ad 0x2340ae4a83812a 0x20662c088189517 0x1dca523ca47089d) (w 0xd2416e4a95937e 0x2a6e30681b4952f 0x2a1c54fc4471531 0x1afc54a8a7f0eba)))) (q (q (q (w 0x103a06dc74501b6 0x106c233440f863e 0xc740ab4a8788ca 0x2a8627188c2952b) (w 0x230a551ca8d0ec1 0x111c23048c389ba 0x2a9e18a8960954b 0xf92554c5a9094d)) (q (w 0xe6c22b4aab9472 0x26743b94aad873a 0xb9a4cec39f0736 0xeb42584aaf8226) (w 0x2ace08481549563 0x20e255ac18b1125 0x2ade06d80810246 0x1d744bdc76d12f5))) (q (q (w 0x2adc06d86bf14fe 0x48c0aa40db8e8a 0x2ae6548875c956f 0x3ac15e844b01b9) (w 0x9a428d40dd8242 0x2aee2248a988897 0x2af620a84170b8d 0x2afe1cf839b0985)) (q (w 0xe5a133c2670a35 0x13942ca4ac181da 0x2afe28f8abe9587 0x2a9a560c0fd1581) (w 0x25ec1cb4aa789de 0x111c54c80f10206 0x26fc3a28a7f0eba 0xf0c1f2497b8ee6))))) (q (q (q (q (w 0x4ac0908396958b 0x29065208772958f 0x2b2622b87f70eb9 0x2b22520ca410ef1) (w 0x25ec35f839d0736 0x2b1c07e88569593 0x215e223857d08ca 0x2a44084836d0305)) (q (w 0x2b2423888570eba 0x1df44bd86bf01b6 0x1de43a28a850b36 0x5523a2ca410eca) (w 0x1d964bd86bf024e 0x1d9401a8081072d 0x115c3ae80dd1272 0x3fc06d839d0736))) (q (q (w 0xe5a3b2c97b0d7e 0x3743fd8ac71046 0x25ec35f80db088e 0x178206ec76508e2) (w 0x14c04683970892 0x2a44084818102aa 0x3fc06d80dd0eba 0x1d94238897b0d7e)) (q (w 0x1342029c7450e5a 0x2a7425840db8796 0x55a06ec56b096a 0x7d411245e181f2) (w 0x1d960768aba8e8b 0x1fee094808102b5 0xbea411c12914a9 0x4b455c485786f2)))) (q (q (q (w 0x15bc17a497b8212 0x23562bc88d49483 0x2b0252ac30500a5 0x29540ab815b0102) (w 0x7b24bdc05312f6 0x98c0e64a558c2e 0x2a762bf88c884c7 0x21dc42bc57f10ad)) (q (w 0x131c26181d70a3a 0x139c047822490ef 0x2b0604483de9573 0x2602563c7f105d1) (w 0xf3c518498186e6 0xf3e2c0846308ca 0x28c60e082bb05ad 0xbca413c29f104d))) (q (q (w 0x16045054ac98b06 0x22162c188849417 0x2b2e1a883531065 0x79a566c03b0399) (w 0x2b3e26184c704f2 0x25323b5c49b0ed5 0x41416d494d8876 0x5c00d86c095a3)) (q (w 0xb9a569c6cd0026 0x2b5e0898ad58fe2 0x289e3df8013144d 0xc1456cc12505e1) (w 0x1d1c1664adb91ca 0x2b7619d85ae8e8f 0x209a3b5c4e10ed5 0x15b42b28391125a))))))) (q (q (q (q (q (q (w 0x45c4d181b495bf 0x189c31185dd0c1a 0x2b8e12b85b095c3 0x2b9614684250a75) (w 0x2b8e19d8ae30595 0x171a573c2bd0ce9 0xed422e4ae9890a 0x290e1b18a4295d7)) (q (w 0x243a458c3651161 0x26ca487c199032a 0x1dfa576c6f10a0e 0x291437a477f820e) (w 0x2bbe14c8984948b 0x1dfa578c50712b5 0x11c422c477f8572 0x7e44844af38b96))) (q (q (w 0x2bd607f81529213 0xbca40ec81d08b1 0x1d40a74a1f943e 0x65c0ca82e895ef) (w 0x5c00d867495f3 0x11c44ea46758026 0x2bf61a788ae95f7 0x231e0cb8195118d)) (q (w 0x27ea57fca170dbe 0x196c33249fb8936 0x2614148838a9603 0x1b5a582c6d71607) (w 0x2bb43834b07930a 0x2c2e2b384649613 0x19d2586c5cd1069 0x842587c6fb0906)))) (q (q (q (w 0x11e447b4b1180d2 0x11e42dd4b138b36 0xc45734b158b36 0x7dc0f8834d05ae) (w 0x1bec0c882210452 0xa9428d4031861e 0x126c0e084b30062 0xc627387011612)) (q (w 0x31c0c384851471 0x2bbc1a782910d26 0x24c402e88af130a 0x1344516828900c2) (w 0x2c2424d84df09ae 0x285c36f85810e02 0xc601886d7078e 0x1ad418880ff02ad))) (q (q (w 0x65417481090226 0x1bac50b86df032e 0x11244a740318062 0xc3c1a08a30929f) (w 0x28c61a4838a8683 0xc3c50b86df15fa 0x1bec0c88341104e 0x2b458781868683)) (q (w 0xd344f180750d26 0x64457c8b030212 0x1b7c57f86eb0df6 0x1a4e1a086d7142e) (w 0x278c034810915e9 0x1b5c50b86df15f2 0x2bf43494a398682 0x285c36f8a390d6a))))) (q (q (q (q (w 0xd64487829c8d27 0xef432c86450c66 0x131426380750812 0x654457898513c6) (w 0x8c411681990012 0xc4435a8aff046a 0x1b5c50b86df0d26 0x8b601886f50682)) (q (w 0x10241de89f70ca5 0x12ac26284c70a22 0x2400281951366 0x2bfc38381990326) (w 0xc437a822d0de2 0x167440385308013 0x1be437182310b36 0x1c1c4d985070a22))) (q (q (w 0x66426384c50812 0xc437a822d0de2 0x10fc4994031832a 0x12ac1d480310ab6) (w 0x8b437880090d6a 0x260cc8193032e 0x12ac25485110755 0xc60cc8193000a)) (q (w 0x123a116c31911cd 0x10fc54c429d8316 0x14c637d86748683 0x14c2319c14108b9) (w 0xc4324862107fe 0xd0437889b30a22 0x156c22086f90dc6 0x65c16780df0332)))) (q (q (q (w 0xc600486db0326 0xd062b985cd0b21 0xf8421485470e01 0x2bcc22d851d076a) (w 0x8440348143075a 0x15fc1b383030dae 0x64c0ca88c70dbe 0x18ec1ac88ae8a63)) (q (w 0x39418285f10dbe 0x26cc298863b8d6a 0x65c16782cb0b52 0x8c40c9800b000a) (w 0x166400486db046a 0xc42cd870b0aa2 0x19d608481568a63 0xe2c14888e7160d))) (q (q (w 0x19d417486df06ce 0x166c38581950d6a 0xb2c19b82cf01be 0x2436d81970326) (w 0x1dac58246758062 0xed428e84c50dea 0x6640ca845b15e6 0xe2a349c3670afe)) (q (w 0x278c15f86d7104e 0x1a4c08481431076 0x19d446386df06ce 0xb2c19b85a91366) (w 0x1bec0c88197059e 0x166400486db0326 0xc42cd870b0aa2 0x18ea298c5310323)))))) (q (q (q (q (q (w 0x8d4118800b000a 0x137c5228af2800b 0xc0c36b82110286 0x231c36f857f06ce) (w 0xb2c2d489b3000a 0x1c2c2988191059e 0xc42cc85510b36 0x6640c98197032a)) (q (w 0x2b1a002c0090db6 0xafc179400b8226 0x15e418585948063 0x64c0cb82ce8323) (w 0x552004c0090db6 0xa8447a419380d2 0x10042a8886a832b 0x160c484419793fe))) (q (q (w 0x1600287068333 0x15b422e891d1039 0x160c17882f30212 0x22c0ae423188f2) (w 0x111c23442358632 0x1c0454c8aec8543 0x1437584470e0e 0x1afa002c00901be)) (q (w 0xe7c339400992f6 0x18ee1cf866a8a63 0x1262335c39f0cdd 0xe7c3384499873e) (w 0x19c62a289f28cdf 0x22180c30112a5 0x15d406c467394fe 0x19d62b98a7c81b3)))) (q (q (q (w 0x253a09dc5850275 0x3c3b746938032 0x1afe27a898c8d6b 0x280236bc7031449) (w 0x68456f46db849e 0x13542af84d88dbf 0x136604186b489ab 0x20a235ac5010dbd)) (q (w 0x125c44146df8356 0x32c4f588708dc7 0xb3c165826f064a 0xabc43782e9041e) (w 0xb2a375c00503be 0xabc375820f04a2 0x8416746eb83be 0xb8402982af0dd6))) (q (q (w 0x125c0ef86eb8422 0x25fc27b86f18356 0x197c32683aa8deb 0x1bee0d882ce8df3) (w 0x1c060f0806d0421 0x245a383c1df05d1 0x15842b1893314f2 0x1c2e18b80ff0b26)) (q (w 0x116a3b7c1df158d 0xb92403c443021a 0x131241dc325064e 0x21c6139826f1146) (w 0x281a441c1130295 0x43422c48a38f4e 0xb7c01d8938915f 0x45415b82e8918f))))) (q (q (q (q (w 0x3fc0df88f2856f 0xc4457a48f58622 0x243e28389ec9213 0x246a48ec12302a5) (w 0x23ca43fc50710fe 0x26e2479c31101fe 0x298c1d049398a0e 0xb642b782bd089e)) (q (w 0x66c47a831101fe 0x23ea479c34911e6 0x23d62bd84db09fe 0x5c009801b0039) (w 0xc0c17846ab8d56 0x11b424648fb86ca 0x9b413c854a929f 0x25ee236866492a7))) (q (q (w 0xb9c172804b0231 0xfec28588328233 0x25fe00284ab0952 0x16ea4c2c3af1581) (w 0x16f24c6c5a108fa 0x19641df49b38fde 0x11f423f883293c7 0x143af49f3800a)) (q (w 0x259600289648ebf 0x322e8c0050ba1 0x142ea400d800a 0x177e00285de8bab) (w 0x17722ebc0050bad 0x1431345dd800a 0x18a600286288c4f 0x176a311c0050c45)))) (q (q (q (w 0x1430f45db800a 0x8e600282388c3f 0x20ca3bac0050ee9 0x144e84833800a) (w 0x275e00289d693a3 0x145a4edc00513b5 0x144e64517800a 0x25b6002896c939b)) (q (w 0x2b2a4fbc005147d 0x143a349ff800a 0x160028ae08e8f 0x6442ca85750e9d) (w 0x3a407a87048323 0x177430d81ea9403 0x27ee26f89fa940f 0x28963c181ab0e2d))) (q (q (w 0x1e42f1c5d10bc5 0x6d42ee860e9473 0x188c30b81e6947f 0x29e623c85c0948b) (w 0x29f62b985750f75 0x6c00980170dc1 0x177c1f74a7f8f32 0xba42ab84c49583)) (q (w 0x78c1a9886e9597 0x2b860d582ce95bf 0x167c2ce85111065 0x227a573c5af0b62) (w 0xc1417a489f833a 0x2bb62b78561025a 0xb2c1668029147d 0x16ec2018546947f))))))))) (q (q (q (q (q (q (q (q (w 0x11cc32f4aef8a4a 0x7bc4444af588ee 0x15e417882f51113 0x22243b84af98616) (w 0x15b419a488985e2 0x166c3f64afd8aca 0x2bfe1578aae8fdb 0x2ac2581c1f509b5)) (q (w 0x2c1628084fd09be 0x1f2c583c4790fb9 0x282a584c34f06da 0xabc1738b0f8212) (w 0x2c2450a83650ea6 0x1f1c1f98a7f069e 0x9e42ed86489613 0x15342a4802513e2))) (q (q (w 0xce443a8215095a 0x6ac283889b0676 0x160c3f04b178f8e 0xb645408a4e8fc3) (w 0x85a527c0ff14c6 0x85e28084ff043a 0x280c10b8a6101b5 0x158c2b782bd089e)) (q (w 0x13fc12082df05b2 0x13fc06d42178a02 0x41410b40db8a02 0x2c2439d837f06fa) (w 0x197c32a83be86fb 0x2a062b188ea9407 0x2c2615781df05c9 0x57258cc7f30ea5)))) (q (q (q (w 0x191a58dc15b01a6 0x1e9a094c11f0252 0x1fb43df4b1d8966 0x1f2c1be87b3069e) (w 0x2ac21bec7c706da 0x292258fc50109fa 0x77c1094b218a3e 0x77c17987529647)) (q (w 0x4ac3234b2583ae 0x12da58dcb1b02b6 0x2ca60d18b27875a 0x1c8428084fd041e) (w 0x34c09a86469657 0xbc412081cd13b2 0x75c39081df0ea6 0x10de3338436965b))) (q (q (w 0x263423c847f07f2 0x147c4a1881d0a96 0x5d21fcc76d09e6 0x1f2c2bf85cb02f2) (w 0x42427f850307f2 0xdc09c878905e2 0xbc405b8b2d0072 0x75c39081df0ea6)) (q (w 0x140427e83ad096e 0xdf41488b2b0f7e 0x1e9c12282410556 0x240a0bcc389070e) (w 0xcdc1c742ab8aee 0x1b41de466790b6 0xc1410984c915a6 0x20cc32a875303b6))))) (q (q (q (q (w 0x10ac23a8a2313fe 0x16ec286850f064a 0x250c42d8b150a96 0xfcc28f859b0fda) (w 0x2c9a595c76d09e6 0x1d4a593c50109fa 0x170c2bf8a2f945e 0x199a596c4ff0a06)) (q (w 0x1f2c3e38a7f1656 0xa4459381a3165a 0x1e9c3df837d07e6 0x20ca0bcc1790e42) (w 0x77c44746678a1e 0x165a596c1131657 0x15cc2e14b2f89d2 0xc4448b4b318b9a))) (q (q (w 0x68c0d5873b122f 0x2c3668291041e 0x11c43c4875303be 0x171c2b1857d0afe) (w 0x13fc1be87210b86 0x1cea599c1790a06 0x83c0d181ab05ae 0x158c2bf875303be)) (q (w 0x2cde0ef800a966b 0x2ce609a820105e5 0x2cdc3a982f90572 0x12ec12280ff15a6) (w 0xfcc59a85cb08e2 0x6ac39d82df0522 0x1c844f681a3070e 0x13fc1be87c70a0e)))) (q (q (q (w 0xe243df81790a06 0xae450f4b3b9666 0xed41f242f985f2 0x77c10984c700d2) (w 0x2cec50a82f90ea6 0x15340d584290e76 0x13c424b824513da 0x1f1c283849f0976)) (q (w 0xe241f98b350f7e 0xdf45988b33070e 0x1c840bc850309fe 0x3f458d42f98522) (w 0x3844eb43e582ba 0x161415c8b24943f 0x152c1da8a649637 0x1efc278851f133e))) (q (q (w 0x1b8c1d4821500d2 0x29fc2a1873b0356 0x1c8424f84bb0522 0x161c1f982f90f96) (w 0x77c43a44f182f2 0xc4c3a9873b14cb 0x1c840bc8291060e 0xbcc53782f4964b)) (q (w 0x1d4c09c82f094df 0x6ac10781d703be 0x1c840bc837d0522 0x1f0c59283f3142a) (w 0x2c6c3a94b3189e2 0x24343df4b1b83be 0x2c6e1f98a151636 0xdf458d8b310e75)))))) (q (q (q (q (q (w 0xbe43e581790e42 0x13c627887c3164a 0x84a385c70b0b2d 0x141c3df47c380ea) (w 0x26ba58dc17913da 0xbaa592c2b91672 0x25bc3df4b318b72 0xbe43e5817912df)) (q (w 0x23f2599c7210ea6 0x914540833710b6 0x23f40e88ad091fb 0x90459982b9164a) (w 0x127c25d837d048a 0x23f617c87cb02f2 0xa4403a83f90f7d 0x13c417c87cb0e42))) (q (q (w 0xfe409286cc87f3 0x8540eb82f10212 0x6ac1be8291041e 0x23f439d872102f2) (w 0x1efc5898a7e87f3 0xfe451744f187e6 0xa4447e873b0356 0x1f1a1fcc72102f2)) (q (w 0x5e439081ab1636 0xbf44b7875291fb 0x1f2c1fc88fd0e76 0x5e6390817905f2) (w 0x141c2a684350f31 0xaa435582910f8e 0xbe60bc87bf07e6 0x1e9c1fcc4ed163d)))) (q (q (q (w 0x23f62be89fc8d57 0x5e24b7c4ff0a06 0x152a0bcc2f90d56 0x15ec2e142f9886a) (w 0xaa405a88868b87 0xdf41f9824503fa 0x1cec43a88a28d57 0x117408489af160a)) (q (w 0x75c0fa83b50e42 0xa442c184d309a2 0x170c3e5847907e6 0x2a3c3c4850306fa) (w 0x5e43d984ff0a02 0x2a061da84d4945f 0x44c563845d03ae 0x29fc23c8a2f0ea6))) (q (q (w 0x2b4c2808a8f0f12 0x1ecc2e187cb07e6 0x140c27f837d02f2 0x2c2a1873a945f) (w 0x61c451847110ea 0x7f4030805d09be 0xa440eb821b0e42 0x1ecc1be83f3048a)) (q (w 0x278a568c75302f2 0x16044c549e38bbe 0x1ecc28084ff1317 0x28242ea4b1b82f2) (w 0xefc39088a30ca6 0x13c20484e709be 0x1174563881d0886 0x1e24089847908b2))))) (q (q (q (q (w 0x1d4c53f8ad11636 0x170c3e5876d0522 0x13fc1be81790f66 0x28bc1f98ad30a06) (w 0x1f1c19b89c095a3 0x68c39d82fd113a 0x1cea58fc20f10ea 0x8c417e8b25962e)) (q (w 0x13cc1488b1f03ae 0x5e43d985c30f96 0x8c628184ff06fa 0x228a2e1c86105f5) (w 0x137c39087bf0462 0x5e43d983f309ce 0x218643a873a8463 0x1c8426f88a30a86))) (q (q (w 0x285458d81d70436 0x1ecc1f982910462 0x2b44517879902f2 0x227644e873a8463) (w 0x68c0d589630e75 0x136a4b1c3f31146 0x7441e582d70ac6 0x90407981070c8e)) (q (w 0x137c10b850109fe 0x1c842798291164a 0x75c1f984df1146 0xa4426f8963041e) (w 0x1ecc3df8389070e 0x139c118872102f2 0x1e6210bc1790f66 0x1f2c089845d08f2)))) (q (q (q (w 0x160c2bd83b50ea6 0x2a3c3c484d309aa 0x1ecc27f8501042e 0x258e1f98ad302f2) (w 0x228c0e882d710c1 0xe1c1f982410522 0x158c0eb82310712 0x1ecc2c181fd001e)) (q (w 0x1c844b1824502f2 0x3e0bc87b3160a 0x83c0d181ab1139 0x36c0fe8b051146) (w 0x1c844b181d7001e 0xe241c382450522 0x5e43d982170462 0x156445b400f87e6))) (q (q (w 0x233c3a941d185d2 0x13440eb81f5076a 0x1404547878909a6 0x11c4355423189fe) (w 0x44c0eb81f7158e 0x3c11885830ea6 0x2a3c3c483f315a6 0x1ecc27f8501042e)) (q (w 0x11c444341f782f2 0xed41e5845d016a 0xaa412281f709aa 0x8c42c187530226) (w 0x2a3c3c4837d001e 0x1ecc27f8501042e 0x3e1f98ad302f2 0x2c720fbcb050f4d))))))) (q (q (q (q (q (q (w 0x13f410a81a30356 0x2b3425842178a02 0x13f412082d78966 0x2c143d946ab8a02) (w 0xe4473486182f2 0xb14120822503aa 0x191a443c0950632 0x5fc0a980d501ea)) (q (w 0x1d4c15782e90212 0x2d444381d703ea 0xc64430809509b2 0x3c1be82450552) (w 0xb141f981790f66 0x1aac58b88a281ab 0xa443df80d50e42 0x35616284f307e6))) (q (q (w 0x218639084f3162d 0x156a443c4430ab5 0x137c3d3489d8c76 0x1efc14887b310c2) (w 0x54a430c0d502f2 0x4a441f496381ea 0xecc01e41298c8e 0xecc25b483f8136)) (q (w 0x2a3e08a8458945f 0x1ecc06a84e710c1 0x4944d740d582f2 0x5e43d9837d0b06) (w 0xdf606a873b001e 0x3ee07580fb0c8d 0xe8c075811d02ad 0x3c37f8311149a)))) (q (q (q (w 0x218406a873a90c3 0x354484873a90c3 0x21840318059001e 0x7f40308a5280b3) (w 0x13fc26d84d10436 0x5e43d98501048a 0x3fc188837d00b2 0x16600780d50e76)) (q (w 0x1cec02c856301ed 0x2322007c00f01aa 0x16627f850308e2 0x18e28084ff0fc1) (w 0x3560898997116d 0x140427f85831605 0x86e1848ad882f3 0xc2615882b312c9))) (q (q (w 0x1da1bec5d71445 0x45c48340778bc6 0x183431145e38772 0x218609384628fc3) (w 0x8040ff80650275 0x7fe31486888277 0x1e22464c5231065 0x15e42c8490792c2)) (q (w 0x134c06d81fc9213 0x6ac4f640db8aea 0x91427f80da932f 0x141c4cb40db8a02) (w 0x1ecc35587a714a7 0xc6c39d872101b6 0x1efc3e380db8626 0x166c2d646ab9212))))) (q (q (q (q (w 0x1aae35585969213 0x17343e58b130f8d 0x140427f80d90f66 0x241c35587990f7e) (w 0x1efc18380da8d57 0x153206dc6ab0f8e 0x138c06d46ab92e2 0x173427887ca920f)) (q (w 0x2b361a787ec89e3 0x1c842a189970e75 0x1efc28384f109de 0x36c48387b30b26) (w 0x13c63cc87c7093e 0x24340ef880f0e41 0x1f2c3d987530f7e 0x15cc2ba85890af2))) (q (q (w 0xe52278c0db09e2 0x13a43d349078692 0x13c606d84f1121b 0xd3c568ca210b7d) (w 0xcdc19c838b0c4e 0x2b662ce883295a7 0x2c0e28585091065 0x1f1c582c1ab15e1)) (q (w 0x1cec18d87210f7e 0x36c48684f10626 0x38c07089f681b7 0x24360d184b689e3) (w 0x19b258bc96d0c45 0xac4165466d8bbe 0x11ec29585ba9637 0xb0409788d8963b)))) (q (q (q (w 0xee44a448d98892 0x16044fd41e183c2 0x1efc28381f693f7 0x1efc28f8b1f8f66) (w 0x2cce13a8212964b 0x2cd631181dd0bad 0x2c7a4dbc9b70ea5 0x2c7e2cd87bf11ee)) (q (w 0x2c944ac89ff136d 0x1434287876d09e6 0x11ec23a84710f7e 0x26de58f84790f12) (w 0x16aa58fc34f0721 0x1e643e3859b136e 0xbac0ef87b2936f 0x2c963a9857b0226))) (q (q (w 0x5140a387f1059d 0x2c9c3d34b39842a 0x2ce40d181ab164f 0x1b343908a170e76) (w 0x1eca59cc799091e 0xed40eb81df11ea 0x904089845d158e 0x2cee28082490dfe)) (q (w 0x1f2c59d8b390ea5 0x2ce639086cd136e 0x2cee08681110bbd 0x25ba4fec36713f9) (w 0x2ce43c4896f86da 0x189a59cc9b70f96 0x13142a6827d04ae 0x177c2ab82b512e2)))))) (q (q (q (q (q (w 0x83c15b82e90bba 0x2c8c0ef807300da 0x1d4c3d984730226 0x15f42bf857b0f12) (w 0x13fc281834f0b96 0x26dc3e5876d09e6 0x1efc3cc87210d9a 0x2c9259ecb3908e2)) (q (w 0x140c1b685cb0afe 0x1fd2592c47109fe 0x2c9459fc7890afa 0x140c59c8471167a) (w 0x1b344db87cb09fe 0x12343cc4b398e42 0x16ac2cf8ad8967b 0x2cf4217842b0a8a))) (q (q (w 0xa4c3cc876d09e6 0x1c8459c87c7052e 0xce42d645458f7e 0x21941744ad98b3e) (w 0x1d4c3d9811303be 0xd3c2e5857f0af6 0x13fc2818b25139a 0x2cfc23887cb09e6)) (q (w 0xa5c2a284710f8e 0x26dc3e58b390526 0x1b3427f85030e42 0x139c03145458f7e) (w 0x1ecc1da817880c7 0x20ce128883282f3 0x160c118c4e70461 0x23ea432c6cd0a8a)))) (q (q (q (w 0x2074262810903ae 0x1ecc47b851f0a9e 0x21963df854510ca 0x26de36682310a89) (w 0x25c42a582530a8d 0x13c52281e70c3a 0x168c26284c304ea 0x23dc28f854f0b42)) (q (w 0x1e242c289b70f66 0x8143b684f310ca 0x1efc3cc82e10a8a 0x8c62c0823083cf) (w 0x8c43c448658f66 0x27c424642318f66 0x125c4f689bd005a 0x192c1fc87a70a0e))) (q (q (w 0x18c3d983570c7a 0x1f1c3cc87bf05c2 0x2bca0f3c1e70a8a 0x154c2a882cd0282) (w 0xcdc50b85ad0e76 0x3c27f8503138e 0x36c2bf87c70d9a 0x123c1b385450606)) (q (w 0x1e241fc87a70a0e 0x79c3ee87cb0a8a 0x27f43e387bf0f32 0x79c3ee87cb0afe) (w 0x79e3e384ff0a06 0x15441fc88df0f4d 0x1f1c2a2811308b2 0x79c3a987bf0d9a))))) (q (q (q (q (w 0x151449a886483cf 0x1e243df86cd0f8e 0x23f43e543f983ce 0x13fc281834f07f2) (w 0x1f2a1fcc1e70f12 0x1e241fc87dd12de 0xe4a0f3c7c703ce 0x15fc02c43f98606)) (q (w 0x74202cc4790f96 0x7460898047008a 0x16aa325c61f0c29 0x192c0f548fd8a1a) (w 0xc3c1a4838c8c97 0x173c2a2800f069e 0x21921c6c0db0b66 0x11e43c4838d0fda))) (q (q (w 0x1b343cc81e70a8a 0xe2a1c6c7bf0f8e 0x1f1c187800f112a 0x14342a348658a8a) (w 0x1914312896f92e2 0x9d426083590c7a 0x15442cf82e9116e 0x15ec3d988650aa6)) (q (w 0x13fc281834f0b96 0x1f1c238876d09e6 0x11dc1c687cb0f7e 0x1643a9811308e6) (w 0x26de36681e70f32 0x26dc3f7836d10c9 0x79c02c87530226 0xe343e586cd0f32)))) (q (q (q (w 0x140c1c687cb167e 0x1660f3847109fe 0x23f44ff83f90ea5 0x11d423d85cf11c2) (w 0x1db427985b30b36 0x1f1c0f38545001e 0xe361a780db0f7e 0x23841fcc9cd0b5d)) (q (w 0xba413a84f310cb 0x15f43c48113055e 0xd3c2e5857f0ea6 0x13fc28181e708e2) (w 0x16439d838d0f96 0x1e643df87c70d9a 0x18f4571861e936f 0x9d44db859f06b2))) (q (q (w 0x1e24157811305d2 0x172c2bf857d0ea6 0x140c1a7838d0f96 0x79c23884f309fe) (w 0x1cec3e386cd0f32 0x1fb4118438d80b2 0xe340f3854508f2 0x1b343cc87bf0f8e)) (q (w 0x13fc2818a9c8463 0x1d4c57f8b3e8a8b 0xe3411887cb0a8a 0x13fc28180590e76) (w 0x1660f384710d9a 0xc440ab41e781fe 0x1620f3c1e700b2 0xf4c25c4231824e)))))))) (q (q (q (q (q (q (q (w 0x75c264438d87aa 0x15160eb82ea87ab 0x36c00785cf120d 0x1312366c0590622) (w 0x147c47b89078a9e 0x18c0eb87b3136f 0x1643cc84790436 0x21240bc886a80c7)) (q (w 0x11e4031834f06d6 0x21409440638f32 0x2b6c02e82010b06 0xd94092818705e2) (w 0x1641f98245060a 0xb2c0d581f6810b 0x18d419f4179855e 0x173c1c841f78bb6))) (q (q (w 0x36c00783370437 0x77c15b40db869e 0x6ac0d287b3000a 0x214c16581790052) (w 0xd44157876d09e6 0x1b3439d80db06a6 0x6ac4bf40db8f96 0x13cc26f87bf0f4e)) (q (w 0xed420484d50eda 0x21ac2a785a30f66 0x16fc58481d703b2 0x21bc1b585c1108a) (w 0x13fc042875301b6 0x11e422883f30912 0x1b3439d87990f96 0x18c3df40858e42)))) (q (q (q (w 0x214c06f88e680c7 0xc64007838b066e 0x139c11340db80b2 0x21bc42481d70f66) (w 0x1f2c00780db069e 0x1efc02c80950632 0x1f2c23c80630ea6 0x214366873b0f32)) (q (w 0x15c01a812880c7 0x37c0d184b702a6 0x226c16682cb0f4e 0xbc402c850109fa) (w 0x2160458962806b 0xd4390869f0252 0x1cec156838b066e 0x1efc3e382ff1026))) (q (q (w 0x15fc1828367024a 0xd60318059001e 0x75c1718aeb11e9 0x140412486ff0482) (w 0x3c1b68a3081b7 0x1cec03180590622 0x77c06d87b282f3 0x92608b85d681b7)) (q (w 0x1db42a5843500ed 0xbfe3cc8059027e 0x17c402c813f01c9 0xadc56381170ba2) (w 0x137c10b46cd8eda 0x77c10482070f66 0x226c0d487a70d9a 0x1d4c15788530596))))) (q (q (q (q (w 0xbfa10bc179006a 0x45c109820f0352 0xadc563829304fa 0x16cc27980db139a) (w 0x18c01a875302f2 0xa64038821481b7 0x18142ee818d0352 0x4540ec861f0c4e)) (q (w 0x36c17382e5022e 0x13cc10b83390676 0xabc02c813f0eda 0x36e01a875302f2) (w 0x13242a7827d07f1 0x77c1748455098e 0x2b8c2bd87b31612 0x140c06d84710b96))) (q (q (w 0xabc2d984f309fe 0x18c01a875302f2 0x636247879881b7 0x13242a7827d10c9) (w 0x77c1748455098e 0x172c2bd87b31612 0x1f1c06d818d08e2 0x13fc28187bf06da)) (q (w 0x1c8415785b309e6 0x18c01a875302f2 0x17442f880e481b7 0x75c04a821e81cb) (w 0x16418c800f0d9a 0xb2c01481a301b6 0xd43a982af059a 0xdb418c88b502f2)))) (q (q (q (w 0x36c0318059001e 0x85e0f285e2831b 0x188c3068ae70369 0x131217fc76d09e6) (w 0xbfc1fcc27504fa 0x8142d7854f0b3e 0x15ec3d987c708ee 0x13fc28184710b96)) (q (w 0xcdc16682cb0052 0xdb4007818d0716 0x36c02c831900c6 0xd43a982af0f32) (w 0x78c17f45e382f2 0x16bc2f1859f05ca 0xb34165802915c6 0x15ec19b87c70f66))) (q (q (w 0xdb418c85cb0716 0x8140c6847108ee 0x1d4c0bc82af01b6 0x13fc2818063006a) (w 0xd63cc8059001e 0x191c06f808b02b1 0xab416081f3059a 0x17da031c2f505e2)) (q (w 0x32c0148119001a 0x1fcc43782cb0096 0x119a006c2af10a6 0x55c02c40db87a2) (w 0x12dc06d84b28233 0xb2c0d181ab0f4e 0xd43c4850109fa 0x283417a873b055a)))))) (q (q (q (q (q (w 0x4b42c28aed060a 0x1c8401a878900b2 0xc440078a3081b7 0x2374323417980b2) (w 0x554040808d016a 0x1641f9824510aa 0x214c11880df069e 0x36c3a981790e76)) (q (w 0x2d601a8789069e 0x18a0bcc05911e6 0x1e241a7812d0b0a 0x16405a8319006a) (w 0x162031c1790e76 0xbfe06f818d91c6 0x191c0eb808b043d 0x424095812105d2))) (q (q (w 0x68c17f8059001e 0x1d4c15788530596 0xc6401a878900c6 0x5e439d8059016a) (w 0x1e2409381e6801f 0x1eca031c059006a 0x2c240eb80b59316 0x1e2428084ff10de)) (q (w 0x37c08c4179806a 0xd9c3e588b3059a 0x5e43a9830501b6 0x1cec390800f00b2) (w 0x5e43a940db80c6 0x16439080db025a 0x1cec00780350f12 0x3f409440db80c6)))) (q (q (q (w 0x16418c82f103e6 0x4660c683650b0a 0x1db408c800d0ea5 0x3c01a8789027e) (w 0x16406d80630e76 0x4240968b18801b 0xd43c48059001a 0x36031873b001e)) (q (w 0x13fc0eb81df0169 0x231c323400f8a02 0x79c095812101f6 0xd43c480590622) (w 0x1532006c00d066e 0xc144aa406384b2 0x73459340b580b2 0x90406f80fd0dbe))) (q (q (w 0x36e390873b00b2 0x1e9c0d584970dd5 0x1d4c00780db1532 0x20643d9813b016a) (w 0x1e2422384f3048a 0x3439d8721006a 0x3601a87890462 0x34007c3190bc1)) (q (w 0x22c1f240b580b2 0x2d409581210c8e 0x1e2402c800d0632 0xf4c0aa400d806a) (w 0x111c02c8463089e 0x3401a878908e2 0x1e24093805901f2 0x52a006c059006a))))) (q (q (q (q (w 0x84a01ac06d0222 0xee422d4059809e 0x153205acb3b0bbe 0x102448c40db8a1a) (w 0x85413681ec81f7 0x1b40a541198422 0x4a631e83588243 0xd62095c16902fd)) (q (w 0x18f431b833d0456 0x1d0a096c5d50bba 0x9440fb413b9026 0x137c24d893682f3) (w 0x79e52a8622831b 0x6363d4818d0f69 0x21220f6c3051021 0x135a115c9b71282))) (q (q (w 0x674125423183f6 0xbd417b835d06c6 0x845024241801a 0x840148214848b) (w 0x13ec27c855a85eb 0x1004204854685ff 0x13d449d87c4867b 0xf4e2d083ee87a3)) (q (w 0x6ac15781a50fcd 0x19e055806687cb 0xfce2d183250b7d 0x14c20f6c57f03d9) (w 0xc140ab44018cba 0xa5c149862289e7 0x13fe19c8b1a89fb 0x98a280c5530b55)))) (q (q (q (w 0x4544c74263806e 0x14c60ef83be8a07 0xd822f1c5051219 0x341254361801a) (w 0x17c600687fc8497 0x1a522fbc00d10f1 0x344484605801a 0xd36006834c8c8f)) (q (w 0x23fa34ac00d10e5 0x3448946cd801a 0xdc600683708dd7 0x257237fc00d124d) (w 0x343b84721801a 0x4e00680128e77 0x5a3a9c00d12d5 0x3400d4017801a))) (q (q (w 0x1db600689ac8037 0x284a145c00d0515 0x3453d4771801a 0x1e660068a708f13) (w 0x209a3d3c00d14ed 0x3457c47b3801a 0x1f1e006889e8f7f 0x1f12006c00d1111)) (q (w 0x4940a947cb92ee 0x19f23f3c6d50eb6 0x167c3ff47fd823a 0x20461a489d88fff) (w 0x4c37448278e96 0x21ce09a82f090cb 0x21e613c827512b1 0x1a32444c5db1385))))))) (q (q (q (q (q (q (w 0x2222448c0130036 0x5c432489f8b3e 0xde400648658036 0x17c43d9838a801b) (w 0x4c00d86789167 0xe3c1ae87b2916b 0x154c16548c7872a 0x12b2471c5af11bb)) (q (w 0x2b405f48f58a0e 0x2436035814c91ff 0x92a489c1690495 0x22d21b7c37506de) (w 0x5c4484375802e 0x22d613a81ea9123 0x282459c1691165 0x17c40ba838b0552))) (q (q (w 0xd3c0c340a19166 0x247603f891c924f 0x1b8249bc2a50be1 0x16f2370c12f026a) (w 0x149c2a449418a4e 0x25760ce88fa92ab 0xb3a4b1c2751355 0x13b41f0496b836a)) (q (w 0x1bac14f86cc9317 0x4bc38246eb918e 0x241426948c7826a 0x12e4225803c931f) (w 0x222612c88889357 0xdbc42049ad84fa 0x16ec53987369387 0x15409e49c791ee)))) (q (q (q (w 0x474091870493b3 0x1f6c40f80a093e3 0x222c4c047db8692 0x44c0a4481f8496) (w 0x27f606386ae9303 0x1a3248ac51f1229 0x47433d4a05823a 0x284e2eb8af4941b)) (q (w 0x2b0a4aac9c512a9 0x6e41254a318aea 0x295616c82df0576 0x1312538c5cd0f75) (w 0x29de2918a7383c6 0x1aca333c50d0ccd 0x4743744a7b8316 0x19d61b686749587))) (q (q (w 0x2b6e2a684050a91 0x1d8a04fc09f0079 0xb1c2554ae7890e 0x1ff609187fc858f) (w 0x172a575c51d09a9 0x1a52576c18715ca 0xdbc3df4af98ad6 0x28160918a048f7f)) (q (w 0x2c66091811d0cfd 0x80a58dc045098d 0x80e11482250502 0xa0609781350cf9) (w 0x27323a2c4e10e89 0x2c9e1748b2584ea 0x25c42464b3995fe 0x2cfe0c58a5a967b))))) (q (q (q (q (w 0xdba1b9c3730bb1 0xcec59245d98376 0x2d0e1a1892c9683 0x2b025a2c2551399) (w 0x2baa560c3b9076e 0x2bc0634aeb876a 0x1f863f081b4968f 0x7da037c06f1675)) (q (w 0x2d2e1928b4984aa 0x2d3608883b911e1 0xe3a5a7c1a30969 0xf9249bc647126e) (w 0x42411543e58352 0x13a43a6422b88b2 0x225e0c5889696a3 0x1caa57bc18b15ed))) (q (q (w 0x16425a9c313060e 0x1ecc1134b5589d2 0x14dc26948439086 0x2543e3884296af) (w 0x263c26b48438632 0x2d661e184d4931f 0x2d5a5adc54f11ed 0x1f1e2bd824b0f8e)) (q (w 0x2d5e16b825b0965 0x302575c1d715d5 0x10b42484b5d8876 0xc361868956885b) (w 0x5325afc8550d49 0x4344b24b6180da 0x66629b819896c7 0xb2a29bc5211191)))) (q (q (q (w 0x48c50048c9834a 0x28160928a0496cb 0x1da28bc2530a2d 0xe6c4f140778012) (w 0x207e1a6881e93c7 0x210a375c3030dd5 0x10c452a484389ce 0x280e1cd8a028863)) (q (w 0x199a3edc30f0fb5 0x13d4581466789ea 0x2b061cd8ac094ab 0x21c229bc4f70a6d) (w 0xc94096487183c6 0x25fe4ee897e825b 0xbea581c4e90f5d 0x278a5b3c55d0ad2))) (q (q (w 0x15225b4c5250a3e 0x7745014b6b84b2 0x121c29a894c96db 0x7fe0ff8532929b) (w 0x1ed2299c1a9059d 0x2bc5ae4b6f83be 0x2dc62398ac096bb 0x17025b9c3cb0745)) (q (w 0x15b428e82fb069e 0xed408484d709aa 0x11e42c1886b08b2 0x2dd609a867e85f7) (w 0x5c00d8013074d 0x15b415f87c696ef 0x15b60fa83711592 0x280a3e3c1231585)))))) (q (q (q (q (q (w 0xacc16744098812 0x2de609786e89587 0xf2c09a807d00cd 0x65c248406783f6) (w 0x4660d48118832f 0x4a5bdc0af030d 0x218a5bec0bf015e 0x31a5bfc49b09be)) (q (w 0x2e060578187082a 0x2e0e12b824f0a99 0x2342141c2830495 0x170a468c49b0386) (w 0xd3c28e84d50fd6 0xbec2a8836b0b76 0x278a17dc58308f2 0x9425545c3808e))) (q (q (w 0x1fae15882cc8957 0x26cc28e8a8101a9 0x151608985450226 0x187a540c443140d) (w 0x281c30a844305fe 0x74412a832503d6 0x220c42982750046 0xabc4148aff05d2)) (q (w 0x2e1608982e100a6 0x2b1c575caeb1039 0x3c43744b87911a 0x11641a98a809713) (w 0xb840298ad7158e 0x44c5c34a818226 0x244c0c24b8788f2 0x244e20b8415051e)))) (q (q (q (w 0x1b1a53ac57514e9 0x13c22e4b8b96fe 0x2e3e08b82e9171b 0x276a5b0c11116c1) (w 0x6940024b9183ba 0x2e3454040058356 0x17c2540c113158e 0x120c4c37f0312)) (q (w 0x161708053055e 0x116422d84770b85 0x2e3622084588b87 0x240724b9388fa) (w 0x68c0d58b8a81cb 0x2a3e2218a8e9717 0x21ba5cac0cb01c9 0x56a5cbc35303b2))) (q (q (w 0x2ac0604b99860a 0x45e08b89a29737 0x1b524d1c2af10b9 0x3b43434b9d863a) (w 0x15842b782f2973f 0x2e0424481869743 0x44c44b4489815a 0x1c2e18b870a9703)) (q (w 0x233a5d1c9970f29 0xc1c2c94ba583be 0xc6c40745938af2 0x2e9e1fa83a4901f) (w 0x228a5d4c3510c4d 0x5e417a4bab890e 0xadc072417981ca 0xabc08b8b2d03be))))) (q (q (q (q (w 0x2eb60ef8853048a 0x2ebe3da81090e0d 0x212447b832d06a9 0x26dc4b188f69763) (w 0x8aa4b1c3ef1092 0x26da115c8f70aa2 0x77c5654bb383be 0x2cc6598800a976b)) (q (w 0x293a5dbc51f1769 0x1cc59d4a4f8622 0x177c221845a9773 0x11e40cb4bbb9676) (w 0x16ec13e852e832f 0xdae2a8836b0a5f 0x115c22c804d1405 0x2efe21d89a4977b))) (q (q (w 0x2ecc3ec898d12c5 0x11e447b85510a3e 0x258e28f898c8fb3 0x239a5cfc0fd173d) (w 0x13b41f34bc181f2 0x9225e1c3ad012a 0x159426d4249822a 0x38c07085de978b)) (q (w 0x2d1e21d8b46978f 0x1d0c5e4c1050fb5 0x195c30d4bcb8e1a 0x155422984c2979b) (w 0x23140d884aa88a7 0x218e27688628957 0x12b25bac12f16e9 0xf8a012c023004a)))) (q (q (q (w 0x2543b283ad16e6 0x23465bf819b11a2 0x2dce0cd81a110c5 0x11725e7c24f1285) (w 0x22ba5e8c1110772 0x16e422e48af8886 0x35608980d511e2 0x28ba1aec35d1179)) (q (w 0x176c31548bd8396 0x168c1a885be945f 0x1e940d589dc97a7 0xf1c27384d68f4b) (w 0x2f56183884693bb 0x1312520ca4108c9 0x20d227cc4f909ee 0x4e45204835860e))) (q (q (w 0x264e18389929483 0x2cd25ebc4e309a1 0x2f664378b3583b2 0x38c59a896d05d1) (w 0x24025edc2af01c2 0x1940fe4bdd83c6 0x24b2032c4d309a2 0x1a522aec55d0ac6)) (q (w 0x14942e0492d8abe 0x13b425c4bdf88f6 0x840a444b9875a 0xee44674be1829a) (w 0x24434c48cf83ca 0x232619d88c897c7 0x2f961d183a508c1 0x227e2d8889f0b55)))))))))) (q (q (q (q (q (w 0x146631486830a31 0x12d2341c42f12f1 0x167433344b589ba 0x1b341c749798b3e) (w 0xef432a862297cf 0x27b44a1833d049e 0x129625285b0867b 0xcfa1fac48307e9)) (q (w 0x178435b46398c72 0x242c28f868697d3 0x540088019076a 0x2fac1fa846297d7) (w 0x1c345f483190cf2 0x6400886b70fee 0x6434587f9002a 0xfd635b80150022))) (q (q (w 0x1bd436c800f0d6d 0x6a443880048fef 0x84459182b71076 0x19e40c981df175a) (w 0x1fdc37980f916e6 0x1bf400a80110032 0x239c36c41938d6e 0xabc17480f903be)) (q (w 0x1adc1fa81930212 0xc6438386788fef 0x5400880190fee 0xfd40c98109055e) (w 0x281417841938d6e 0x64c346830506ca 0x67400a80110032 0x245c36e41938d6e)))) (q (q (q (w 0x66c0cf819307eb 0x28bc14d41938d6e 0x151c48bc2730fef 0x281628383390a9a) (w 0x130a517c351141d 0x256a51dc4c51476 0x67c54b4b738356 0x1b7406f8a978336)) (q (w 0xb2425288a4975b 0x141c5d684a592b6 0x146c25b4bad8e12 0x6840cd823d075a) (w 0x2eb65d681a18de6 0xfd254bc105152d 0x1bdc42186790e2a 0x6411e86b70326))) (q (q (w 0x66c00a8011033e 0x2a5c36e4193848e 0x68428386790e2a 0x640088709175a) (w 0x29dc313419f802a 0x125c0d78339047b 0x1a34347882910a6 0xc3c18184e70dd2)) (q (w 0xaa42f3821f0446 0x6740cd801d00f2 0x6845d687090dfa 0x81400a80190022) (w 0x1a32123c069033e 0x64084810b12ba 0x5221fac0150022 0xfd400382470316))))) (q (q (w 0x6842838193033e 0xfd40a58709175a 0x2eb40d085070326 0x1bda1fac19f0e12) (w 0x11c111894909ce 0x7451c82a9008a 0x5240a5818b00d2 0x66c00a80110032)) (w 0x1ade10286e7033a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(4,548888),(5,423386197419933721),(6,77075810226505036154028182),(7,11342651542),(9,1687685),(11,1687687),(13,1687699),(14,657604719426961424),(18,59380405968901),(23,936845489248256133),(24,9076653871010986516646),(26,391835709247488007),(41,1491011),(44,319781964573900807),(49,508950742452011053),(50,609138438975003871658447847592),(51,127005875118215),(55,123615875086315979421130761),(59,885524789128048197636),(66,828755250437603461),(79,7231902889799566033029),(80,56826302698418751839305860),(90,1012666085185398941849200246788),(97,62870636553997930703454343),(106,4685936913317299150873),(108,9187550532977523703905),(109,563012081197621296),(110,70126147096801536703266948),(114,108097937136992260),(123,12148162713),(125,572025878461669447),(128,1031425481885761669),(139,391843407506776071),(140,727939572700690847966047551493),(144,184661330094096391),(148,1765480327390117934),(149,104466155225230),(150,311980839500503972109145391108),(153,118210789040275),(157,55617340021349719261298740),(188,20605184021130399021559869065257959430),(196,7674705823907699630222),(198,9408731281585072816228),(200,9187523484987318648886),(201,734146119667482644),(202,936844941103079560),(203,572010484829118496),(204,9408884439714383716527),(207,11275624561),(208,1335396),(217,10773132750418941878276),(218,10773348923201055662084),(219,10773348927599370608644),(230,810742502202318980),(231,1026919682631073957),(232,391843405828792327),(233,1026919682362613892),(234,1026919682631049348),(240,463926292795170823),(243,262474118076966323544475885574),(244,10847144912193109426215),(245,10847144907794660253702),(246,1148518522240049302),(251,4575269945379467411500),(254,819750800968704134),(255,311994441502579288907440308268),(256,1035923583082487942),(257,574473698252265855907775185030),(267,56630687752199),(269,1144050657546174640),(277,55617339782623201728381015),(278,11342651540),(280,74357498236005667501957255),(282,92919001415813),(284,1806001728584532012),(286,1000289707808165043660684451884),(288,9076626847213796294806),(290,22542538678277),(291,6014147483583903744004),(292,14647106643980540108804),(293,102266259734690),(305,98967322140813),(307,1941693),(315,30239925592079),(320,100615448461436),(321,860289795288826018),(325,1153022671824634001),(334,53332622385169),(336,14429618309),(341,136904567349432),(347,47832447107091),(353,837769598330101906),(355,3726683693039764267029),(363,71335183677961894102401192),(376,855785096552431766),(378,26391030702085),(380,508967237542346769),(381,70126220757660545743331415),(383,7181320242),(384,1121500773102297223),(388,2150190453584401461496005454520324),(390,136901479833748),(404,441397847553171511),(414,172882219932039912992374457982841551962118),(416,17114800360),(419,53331481591825),(422,103915996954786),(427,174830805049398),(429,12818825270),(430,1126003273486491802),(432,140200551743650),(437,110621398472192531379150926),(439,105015642783906),(440,1148522920622260386),(441,140202632241302),(442,13825802280),(443,53332421566496),(446,2576128492272046993798198600974340),(454,1062975419496824969),(459,80273342496835),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(469,178125984538628),(477,1468229559387799623),(478,1468220762757849094),(479,1468229558850871302),(487,8523395679379461947524),(488,1040491),(489,123315119627687931564097602),(490,91816603738182),(498,21103644531929143198848045331077283846),(503,15053020595190753755202),(504,932334193106534532),(505,69825297096763),(506,734148868178075652),(507,486444291670548557),(508,56631426015279),(512,262474119626695511910847709250),(516,33551602663466231138934790),(517,38387453479846891496267846),(518,463924644199129120),(519,136905707823257),(520,563012082741321796),(527,68723503702036),(534,436900846203306001),(536,6936804533563708219540),(539,262472305868950137102397882384),(540,1513271053555212304),(546,1751949738842415122),(549,1941645),(553,495452590235639891),(561,122060220711062),(564,14094073989),(580,628938224498878040070983655560),(588,213861857525859),(590,15436906723),(594,563009333827641365),(597,3726683684792017559557),(602,9187519006130528878756),(604,129757741392036),(613,131407277514926),(615,69825498636368),(618,1071984270166769830),(620,8523422683936004055175),(632,144296838723706290810587421937615168020501),(633,100615582826644),(636,7181492262),(638,14610330271413866733609),(639,68723436593188),(640,8389492787),(641,47832917008403),(651,37480832969660160073408558),(652,307042076882518952194490089516),(653,1941676),(663,906210496653181138927253831743),(664,98530332310453589293457414),(665,238718270792957957),(667,279808000370424893023302664236),(669,131407076245678),(670,139654017433774),(673,1026920227353051177),(674,70126220505415531538866201),(686,135802438254779),(694,631419546256306113692793381026),(713,17181909175),(723,17047707834),(737,252569087675446006927650267140),(739,1153061708313116862),(740,125355601207437),(744,1751936540138848260),(745,103366375415984),(746,1769950938648330244),(747,1787965337157812228),(748,7047480487808664354949),(749,1751958533056086060),(750,1823994134176776196),(751,1842008532686258180),(752,12349284502),(753,1031448572636012581),(754,3252489),(755,3318025),(756,3350793),(757,3219725),(758,3186959),(760,12819202210),(761,3350805),(762,3252503),(763,127558718603397),(764,3350807),(767,3318043),(768,3350811),(770,8523251547150365327510),(773,3219749),(774,3252517),(776,3350821),(777,3186983),(779,3252519),(780,3285287),(782,3350823),(783,1769972931565568044),(784,14352044320389790793794),(785,1783483730447679532),(786,14499618272979467206722),(787,1819512527466643500),(788,1842030525603495980),(791,3285297),(793,3468379737510098706453),(796,1842040421409570860),(797,218259904036963),(802,3350847),(803,140749837828258),(805,262474118076930293647676858374),(806,3252549),(808,3187015),(810,3252551),(811,3318087),(813,14794766178158820032578),(814,14942340130748496445506),(815,14610298737421724516418),(816,1824007332880343058),(817,1787978535861379090),(818,1801489334743490578),(819,309519165997544756919495245870),(820,3318097),(821,224307217989731),(822,27204004155144888637243396),(823,216060880781411),(824,1639378441399312433),(825,5839020087),(826,140204511797470),(827,80273342496875),(828,756685010740740136),(829,1026900988382969956),(830,80273342496892),(831,1143994578694602878),(833,508967237811183693),(835,80273342496880),(837,963850593599782998),(838,819735405523927094),(839,1035908187637710950),(841,101167217836179),(842,127558718603460),(847,12282306695),(853,1010193228196248572405989523504),(858,1153046311928823977),(859,3428130821998895061838475550670852),(863,307042076661112988414421516332),(864,684627416702812184),(870,12685000866),(875,1153022671824224272),(877,68726255132717),(879,454893802491289620),(880,100615448461408),(881,463926291520200745),(882,729663412976517216),(884,810728206269186100),(885,140749770662050),(888,3911173669917072728105),(890,463926290647785513),(892,32039854985043497856811012),(893,454892702778163205),(895,1153024871049216145),(896,463893304023654407),(898,1116972980930379896),(899,463901001544704022),(901,1153058405952585881),(906,486444288650321940),(912,77380661402821424854696098),(919,1031414484554457148),(925,77075810226508334890238102),(930,69823915520293541906776200),(931,2150098844208105591415719610859524),(937,102266460979345),(943,2150098844208105591415721020260358),(945,16644685944),(946,15369183379),(947,8560329705973257527462),(949,1040457421293019305),(950,11812348037),(951,3800452665381587591190),(952,118210855977092),(954,563009330539249708),(955,9150521906049252991096),(957,1035926878865449012),(959,828762948898201733),(964,7010609527006506008721),(972,140749837713553),(978,125351506649129),(979,1153061707239063714),(985,102266461036706),(991,9187302802008508219542),(993,216195324652494865),(995,810732055700734004),(997,107),(1004,2576145826152975325747283124305961),(1005,99517145038996),(1006,69827377741886),(1007,95118830026900),(1008,262473513614020486333089488900),(1009,140202162667727),(1010,463909248217432086),(1011,76773578613955597806518296),(1012,131401304367238),(1013,32989308690452),(1014,572025879736934462),(1015,67624126308374),(1016,51682885394454),(1017,34088551882774),(1018,1148555360443678942),(1019,32038674262801896899411984),(1020,84122774044758),(1021,101167351931015),(1022,84122774044796),(1023,563003834994483255),(1024,92919001432200),(1025,141303955308668),(1026,140754200363161),(1027,47833453633555),(1028,101715094208552),(1029,141295700902008),(1030,1148519072331514006),(1031,17181909161),(1032,12282405012),(1033,1148519072331612310),(1034,1062975421309026473),(1035,101708449775640),(1036,127008023134358),(1037,101712878960664),(1038,572017632124526614),(1039,1148517422460141730),(1040,101716972601368),(1041,74355727132375417971966087),(1042,1112492474403037332),(1043,99515735212086),(1044,30240126828564),(1045,136905774579798),(1046,101715093651496),(1047,1143998427991883828),(1048,84122639663156),(1049,2150158270771006118243477641109550),(1050,140754200223927),(1051,103366442524819),(1052,10268885128),(1053,33539064520742),(1054,508929300297359377),(1055,8449347457471455756421),(1056,7010591510958125162646),(1058,69825498669118),(1059,17114800312),(1060,572019281996005438),(1061,1121499673590669445),(1062,968375085894385718),(1063,98409981984790),(1064,68727060865084),(1065,32989040254996),(1066,84122707067025),(1067,1148518522240155798),(1068,135254830145686),(1069,8523849788),(1070,454896551270432809),(1071,12349284485),(1072,122060220711065),(1073,125909249368228),(1074,13825900596),(1075,936832844864536709),(1076,69825498636320),(1077,572010484829143110),(1078,2271904730338006202848682145497134),(1079,34088551882790),(1080,56628540219439),(1081,855785096552431751),(1082,454892702644117542),(1083,5172623582532897940802930366758982),(1084,69827377356839),(1085,563012082606932016),(1086,32989040255012),(1087,563012082606768164),(1088,103912238432364),(1089,391843405828882440),(1090,9224412492627606724791),(1091,549493036447842323),(1092,4021867623168180912174),(1093,1148555905367113890),(1094,4685909891719534927897),(1095,30240126844950),(1096,13825916982),(1097,508960090515308561),(1098,12684599418),(1099,436871705521209361),(1100,68727664648261),(1101,4612194980714644938793),(1102,14647264289761727758386),(1103,4612172465464750227500),(1104,855787295642820753),(1105,15302508644),(1106,563009333827764284),(1107,9408947493954839863391),(1108,75318694191124),(1109,1121500773102272665),(1110,828761849185280148),(1111,51682885181459),(1112,136901480063126),(1113,6936804528615570292891),(1114,10847144917140509089798),(1115,391858252256043033),(1116,8191210130723714572296),(1117,14966071328),(1118,1062975421308903557),(1119,81915763957782),(1120,1121513967375269942),(1121,140754200355045),(1122,238708374114467845),(1123,1116993323036344440),(1124,562979093835259945),(1125,9371909852130196578344),(1126,391851654179504150),(1127,463918594066161671),(1128,1044962122512277657),(1129,1126035161940942995),(1130,136904768413849),(1131,945853788350218387),(1132,1499283),(1133,1148553160883421371),(1134,67623992074276),(1135,68727664943205),(1136,563017031214342189),(1137,68723503702052),(1138,113260906021007),(1139,101166412406932),(1140,136900540309652),(1141,846777897163571333),(1142,118211393142934),(1143,60480052420678),(1144,495452589698629654),(1145,12148088985),(1146,563012082606833700),(1147,572024230469492830),(1148,1121523316177813670),(1149,100616656699542),(1150,68727664943181),(1151,792729751416569992),(1152,60480052568102),(1153,136905708314808),(1154,139654017376430),(1155,67627347927078),(1156,69827377856572),(1157,495452588557656105),(1158,144128933447737351),(1159,563012082741321764),(1160,828761849185116293),(1161,517521505343009488080813179022),(1162,572024780225306694),(1163,33551602465285305398525968),(1164,69827377872990),(1165,563017031214735420),(1166,828755250437587079),(1167,101165338640517),(1168,136904701681848),(1169,846777897163571353),(1170,9076843046387409543207),(1171,122055858176063),(1172,8781474434586324025489),(1173,8523251547150365376687),(1174,135805257162948),(1175,1148519072331612326),(1176,9076843046387410083975),(1177,115461875736729),(1178,572025879736934494),(1179,1153024871049273506),(1180,4686036006804967432272),(1181,8523849836),(1182,114361021636743),(1183,1044962121102721159),(1184,572024230469156911),(1185,572019282331623472),(1186,999900284628361366),(1187,1153022671958958230),(1189,684626311486185496),(1190,1148544912465641617),(1191,53332421533776),(1192,79173159100457),(1193,62127776063527),(1194,572024230469533743),(1195,101167351931028),(1196,69827377872958),(1197,68726725320740),(1198,100616656674966),(1199,140754200363223),(1200,136904768676024),(1201,572019281995980887),(1202,2150190453584585897409895756611588),(1203,91812442480676),(1204,91820294275113),(1205,722987208043732522256977526788),(1206,14647012062339038109700),(1207,8275532637455916043283586448203842),(1208,123314603042287727034376258),(1209,69826371133531),(1210,8275537589216073184804686313168962),(1211,1024107),(1212,37783470270965980770877486),(1213,1801492083522560018),(1214,14094467093),(1215,2292162378722577750530310229311524),(1216,391843406298685460),(1217,8389099579),(1218,114362498031749),(1219,968371786755506323),(1220,9408947493957323702462),(1221,8449545643346273575048),(1222,69826371084375),(1223,76775866388575340004229286),(1224,34088551653395),(1225,1121531559427850390),(1226,508963389318750249),(1227,486445391383273513),(1228,463924642386993193),(1229,136354408882296),(1230,8523669571),(1231,572019281996062790),(1232,69822679752751),(1233,454896551404675113),(1234,17047339134),(1235,114361021636741),(1236,140754602655920),(1237,70126147029229947958919301),(1238,33551713361930227492012084),(1239,1107989974220185750),(1240,7584178256),(1241,572017629976780822),(1242,68916446356294430599815304),(1243,572019281996005414),(1244,572019282331623504),(1245,14899929223),(1246,563012082607079492),(1247,15301746755),(1248,572025879736918076),(1249,55617339998828423864926358),(1250,69827176046639),(1251,5050887022253606544883087913500724),(1252,1108003719927611575),(1253,2150158270771006118243477641134124),(1254,4649056922774018572332),(1255,9445876983410548113534),(1256,33853833920188962826453008),(1257,486444287844851717),(1258,15503966423),(1259,342311506240749574),(1260,7896026202252887867529),(1261,2435204416456364179460),(1262,9076838540038265708710),(1263,30239858483222),(1264,247725470584791078),(1265,3763487110841554223108),(1266,8389009453),(1267,68726255394893),(1268,4501496501875354517541),(1269,56631425687559),(1270,59380540940324),(1271,224305472905220),(1272,1116976830361927800),(1273,2576128491667288936085707345477676),(1274,9076766462650871070886),(1275,144296838723706290810476723457673614475268),(1276,8523702366),(1277,130857387729111),(1278,74961075454353280875823120),(1279,2576128490155799620174094440783916),(1280,1116976830227726456),(1281,32040297760945562395926534),(1282,20771479608898339810079579532360482832),(1283,252559716987521837668862312452),(1284,454889953395154949),(1285,15503909014),(1286,8412404431376664789092),(1287,69826370846779),(1288,936845489919369358),(1289,2150175607069896720337864199553028),(1290,14362984534),(1291,1499317),(1292,118211594346631),(1293,56631627382820),(1294,68727664681037),(1295,2804215876716876439558),(1296,122408425186410819356295234),(1297,119688342092277903713206338),(1298,8412679160296561352741),(1299,1687664),(1300,8389492827),(1301,135254360342735),(1302,609136625549358428175966994566),(1303,69826370822199),(1304,136904701313193),(1305,9371914346387263750270),(1306,108308808376356),(1307,69827377897573),(1308,19948751844240868136501252),(1309,12027772588649064611918),(1310,463901001544548359),(1311,2028404386586195586886435954900998),(1312,9076798001592627822775),(1313,9076626847213796319401),(1314,262460819745340580137078677510),(1315,945850491023433876),(1316,563012083211083824),(1317,6198795139782940852264),(1318,101167217713285),(1319,12617949337),(1320,828761847507263621),(1321,4612194981816908029993),(1322,279807395833728110513388732462),(1323,508966138030718993),(1324,7785255666367503343748),(1325,62128916791313),(1326,101165338525831),(1327,14429511775),(1328,1049447026616762533),(1329,101165338624135),(1330,3800484172986658979881),(1331,68915560935102388437680260),(1332,855787295642853521),(1333,1121526065091354820),(1334,824251100920053800),(1335,609136019573626447386241253544),(1336,1157562008867946598),(1337,495452590436704303),(1338,16711999672),(1339,508963389318815791),(1340,572017632325853246),(1341,9371594577066535952409),(1342,136905774579814),(1343,1687648),(1344,314467601055266492132563820548),(1345,828755250437603476),(1346,67074706038837),(1347,1108003719927685270),(1348,1148545463832297679),(1349,101165338624133),(1350,69825498636355),(1351,51682885427219),(1352,5839020054),(1353,999914030134444182),(1354,136899466543252),(1356,15369650324),(1357,14647165178680061501444),(1358,1148555359906676919),(1359,15369691284),(1360,17181909223),(1361,8523538499),(1362,135254830145734),(1363,136903627546793),(1364,4612240016713468903485),(1365,9372022477312031572104),(1366,6308945987),(1367,391847256133091353),(1368,129757943210210),(1369,84122572750871),(1370,508960090515251217),(1371,84122572750983),(1372,8523224517305122979973),(1373,15369142419),(1374,1153061706366836926),(1375,69826572509251),(1376,262474421489161483201370275844),(1377,29139474219027),(1378,1044962121103302792),(1379,423386197419933718),(1380,8523251547150365376678),(1381,495452587550883862),(1382,860257356205662311),(1383,88859848212345678522023942),(1384,1002769819717413776021634170942),(1385,16809231467767068312166153722441290707429560270892),(1386,423386197889835030),(1387,423386197889835033),(1388,68726724976693),(1389,62129655373872),(1390,68727664451629),(1391,572013781216305199),(1392,454892702778335252),(1393,68723033915437),(1394,16040902799),(1395,140204377366648),(1396,1153061708313059518),(1397,574473998380395573308752715798),(1398,77078245480481431733387414),(1399,572024230469533775),(1400,68727060865060),(1401,631424986976139899957829845014),(1402,119687567288493311217205314),(1403,436871705521192977),(1404,127558718480580),(1405,15503908959),(1406,1022421581635739802),(1407,391847256133115929),(1408,262470492332655769768214151186),(1409,1144051210187161700),(1410,563012082606710825),(1411,572025878663061566),(1412,463904850171043881),(1413,1130538761300140182),(1414,140204444410040),(1415,15503908887),(1416,75319298277412),(1417,4686036006804967399511),(1418,572025879535558743),(1419,2150098843603716468584700197396484),(1420,1143998428126150782),(1421,463924642386616327),(1422,572024229798355023),(1423,140750106263615),(1424,4686036006804967432240),(1425,463901001410486280),(1426,4649056922774018555943),(1427,311992928758700120052307689494),(1428,129757741858853),(1429,463901001746030614),(1430,3800421122591875735577),(1431,140754200338616),(1432,38387490341792246518718486),(1433,283753167957860360),(1434,2150098843603716459575852614696964),(1435,3800452665381587591193),(1436,20937491084450417059085756914458632214),(1437,15089828501747556081668),(1438,123314603042287727302885442),(1439,62128916733969),(1440,38085775481295445602770983),(1441,137451705688242),(1442,4649056922774018572325),(1443,113811265822856),(1444,4575269945379467411493),(1445,4575269946479180365861),(1446,495452589698260999),(1447,1044961022799544357),(1448,1121524412534521910),(1449,136901613240372),(1450,140754200477925),(1451,71335183677961894102442152),(1452,1071984270166843558),(1453,572019281996046430),(1454,113809185407112),(1455,8412404430827848237072),(1456,391835709717291015),(1457,144296839149656700434263349706304727998468),(1458,1116976830362067064),(1459,1130507972356915350),(1460,38387564236863727164506116),(1461,508967235126427693),(1462,2150187984958800258231751212867623),(1463,1035889490637692967),(1464,2150190462955126252158753945305092),(1465,563009333827641385),(1466,1144014920800567422),(1467,1859790),(1468,6752319061932744146996),(1469,999912929481638033),(1470,792713258406576261),(1471,15504023716),(1472,3579060193706555678737),(1473,62127776047141),(1474,30830818381368988665061396),(1475,70126220505421030774726681),(1476,810729855536627764),(1477,8523080338336983064600),(1478,51683154124822),(1479,423386197420032007),(1480,163424709834335950130238341124),(1481,69825095983126),(1482,108099036849946628),(1483,571987392802971689),(1484,100615582826632),(1485,936828446482432135),(1486,1144051206965936152),(1487,84122639843440),(1488,950363987329343654),(1489,8485988718197929844777),(1490,3800421130838347161625),(1491,950372780871827588),(1492,122106193731488467680346156),(1493,140203035189348),(1494,10939670549),(1495,8486182379026469240873),(1496,96114288641321130665623598),(1497,4685981958111276490793),(1498,495452587550908438),(1499,4685981958108659130390),(1500,123615875086324775648419849),(1501,123615875104352918053109764),(1502,262474119405294048980687765580),(1503,139652003668094),(1504,12349415577),(1505,125908041408665),(1506,9261373541367915528358),(1507,15089733919008555704326),(1508,12148088994),(1509,139649319157812),(1510,2679079),(1511,4685981960860659458085),(1512,463922444504342535),(1513,69825297080375),(1514,17114800311),(1515,9187586565073077551302),(1516,17613609736706072651375553358132822020),(1517,65965089389670053909351535265074847765),(1518,495452590638030895),(1519,572019281593229374),(1520,17593863946245),(1521,810732054760554512),(1522,74357129229031411410845828),(1523,1153025970560942242)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741017,get4 s2741017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc0218b3f048d 0x141c0c9819f07ea 0x91e5d681a10e12 0x20a424b81af0479) (w 0x139c374868f15b2 0x87c11185dd061e 0x1a3404982a9021e 0x53c0c5895d003a)) (q (w 0x66c35b8109048e 0x64c37e86e7033a 0x1c245d681a10a0e 0x67c00a80190022) (w 0xabc37d423d87ea 0xaa410f830f0dd2 0x257400e868d0126 0x52c0a781090316))) (q (q (w 0x64c0cf823d004a 0x1c245d681a10a0e 0x66c00a80110032 0x16044ee4011833a) (w 0x4600886ee802b 0x147c0eb84db0d1d 0x1a344d982eb0a3a 0xe9c23581090272)) (q (w 0x9600883a50746 0x442be848517c9 0x66e22887f88327 0x1a3c5d9800f0cf1) (w 0x119c2c285810d1a 0x66c00883a50746 0xe8c0cd846308e2 0x101c52a400f8022)))) (q (q (q (w 0x10a433d8547133e 0xe5c1f183df09da 0x147c00883a30742 0x1a44be814a8337) (w 0xe845db86790336 0x118c0848011074a 0x66e23880110746 0xfc40cd847514fd)) (q (w 0x1a341a983510022 0x1a3c00786c10b0a 0x18b414d419b8b02 0x103430f854b0316) (w 0x19ec52a850b0856 0x19dc1d38505102a 0x19e400883a1072e 0x1a3c49a867c833b))) (q (q (w 0x1b920cdc19b0b02 0x199c2d5419f8022 0x87e23a847b0343 0x135c26882890a79) (w 0xa5c5ed84fc847b 0x1ba40d586df041e 0x19e41a88a7f0a86 0x19dc0fc81f10d1a)) (q (w 0x3c3608451072e 0x66c11e84df0cf6 0x441d183f10b66 0x7f20f8c1d7074e) (w 0x16cc0cd823d09ce 0xe9c00883a307e2 0x4e450541f183e2 0x27220f8c1f1048f))))) (q (q (q (q (w 0x441d1819b074a 0xb0c2d3857087eb 0x90c1d282c507ea 0xe8c0f884db0a7a) (w 0xfc42d983a70336 0x139c33c41f18022 0x7c437484510a86 0xe8c2d9823d09be)) (q (w 0x441f8819b074e 0x66c5f2419f833e 0xa5c2a5419b8022 0x191433c861f12e2) (w 0x4e45d888fb0c7a 0x147c1cb867705c2 0x228a0f8c8f70b42 0x151c19e84291316))) (q (q (w 0x7433c8093033a 0x1a3459f82e3176e 0x1684261804f03e2 0x75c13a854f065a) (w 0x66c23889b711ee 0xe8c1d0867714fe 0x1b04228801107e2 0x67c347851f001e)) (q (w 0x1a3c2c08024801f 0x19f43ee84710fda 0x2d14429400f801e 0x64c33f40259052) (w 0x138c516400f801e 0x66e04e81748327 0x19ea0cec0f91531 0xe940ce819f960a)))) (q (q (q (w 0x13a434a41f18022 0x10d414c854c847b 0x7c60f8867c8587 0x2cf219ec5070e29) (w 0x60c57984711676 0x1e2411d82ed0a76 0x15c425b82bf0a36 0x16742bf81a30352)) (q (w 0xd6c16785990aa2 0x24ec28085ab0cfe 0xe841cb8677074e 0x228c59f801d074a) (w 0x2cb4346867d067a 0xfc40078a150d1e 0x1cc5b842ed8022 0x4240a5845908b6))) (q (q (w 0x8043ec867f10ae 0x8ec15685590566 0x12dc0d181cd059e 0x1a3417685050a1a) (w 0x1a5426f868f165a 0x5ac0b8833d1146 0xe5c33b83a701be 0xe84162867d040a)) (q (w 0x3c50a81f10d82 0x5c600883f114fe 0xe940b88a99033d 0xf820b8c0110cfa) (w 0x7421e818b1152 0x153436d8916833f 0x24c1f084290a8e 0xe8433b819f016e)))))) (q (q (q (q (q (w 0x2b6453f86790746 0x441f8867d0a0e 0x29dc4e68852833f 0x173c34685b315fe) (w 0x17c445083910606 0xaa436680c9013a 0x6bc24b8677032a 0x67c273868f13da)) (q (w 0x19f428381710cf2 0x441f8800f142a 0xcec0d788dc801f 0x10a4007419591c2) (w 0x2cfc00e8a050126 0x5c433c867714fe 0x214400883f1032a 0x24c21e400f8b0e))) (q (q (w 0x19ea00ec3dd07c6 0x3e436084ed001e 0x7427787050cfa 0x441f883a30742) (w 0x113c06f81710cf2 0x3e00883a50742 0xe941d08105089d 0x3e00786e90022)) (q (w 0x29ba00ec5750325 0x27ca0b8c2430666 0x13243f688fd04ea 0x2794139889e8327) (w 0x6562d485470a9a 0x1a2a0cfc55108b5 0x1752045c07f0116 0x2bfc4ed41f181c2)))) (q (q (q (w 0xbb617080530a06 0xcce5138013001d 0x1eba1cbc07d1735 0xea425787d111ea) (w 0x20942b785951266 0x1f5c18b81a31246 0xc5c4888a668743 0x19fa169c3a105a6)) (q (w 0x5621d3c44914c6 0x1d6c0ef8b191622 0xe9c4998a6111aa 0xb4c49081cb0f76) (w 0x98439483170346 0x2c6454141cb8742 0x20bc0e581bf062e 0x28d422741cb8e86))) (q (q (w 0x1eec27785950ac2 0xb4e3d783151462 0xb4a17bcb7505ed 0xb4e0e081a3020a) (w 0xc563868b750f7d 0xb4e3ea82d30e85 0x1d0a18bca1b0f75 0x44c45f43a18626)) (q (w 0xf7442782d887bb 0xf763a1811303be 0xf741f0ca750f75 0x150a1eec7290faa) (w 0xc021fac7910556 0x1d6c425867f06b6 0x1ca436a83f507ba 0xb4c1a483a1106e))))) (q (q (q (q (w 0xc063ea87430396 0x1d4c1eb83d91369 0x15bc15d844f1532 0x41441282d90b2a) (w 0xc040c586b30626 0xb4c1a486d50e1a 0x1e843ea87430396 0x2c0c52987d08397)) (q (w 0xba4089879112be 0x1d6c3dd82af03be 0xb4e39485931542 0x96c180c76d0d65) (w 0x13a40e781d3107a 0xe863e887290346 0x127c0e9883d0601 0xb3a180c7290346))) (q (q (w 0x1a542b58a9901be 0xabc18087af075a 0x68c18383890eb6 0xb1436a83a10fa2) (w 0xf5e1d686948603 0x157c53e8a530f5e 0x1f441d083010b2a 0xb4c36a8729058a)) (q (w 0xb4e3ea87d70daa 0x2a6206ec3ad01b9 0x572180c31d074e 0x3e418083a18066) (w 0x74e16281d3063a 0xc740e980fd0741 0x37606e8a9883a7 0x74e3ea81d305a5)))) (q (q (q (w 0x1c3417b85d905e5 0xe0c2ae859485a7 0x1c3410e83870f66 0xf8210ec80f0636) (w 0x6f43d7850713da 0x68c386838b0be2 0x113a17bc7d10636 0xec01c82d30ade)) (q (w 0x1d6c2bc831503de 0xcdc13086cd10fa 0x68c386821d05ee 0x74c407880b0636) (w 0x4c451941d38faa 0xec01c844e843b 0x74c0e542d3888e 0x90415f824a8397))) (q (q (w 0x2864078867e83a7 0x37c22388290eb6 0x90408287428483 0x2a7c120c0390346) (w 0x1344210846085ef 0x206418b43018b02 0xea43d784470346 0x1b5201dc03b043a)) (q (w 0xbdc01d421d81f2 0x111c120844e8077 0xcec3eb403b8076 0x2c940d18bcb10fa) (w 0x19fa120c2e705d2 0x1d9a17bc83703e6 0x225c35943158936 0x5d40bb87a1017e))))))) (q (q (q (q (q (q (w 0x42439481cf04b6 0x34c06b8174839f 0x1acc3a9828e81a7 0x92c44b81f90a72) (w 0x5a40bb87a1134a 0x1c341b7810902ea 0x7240dd81ce862f 0x5a4135824b039f)) (q (w 0xe42ee81750c4e 0x1f24386801f006e 0xcec15882b30efa 0x116c023806905a2) (w 0x68c3eb82cf0ab2 0x1e443a181090296 0xcc0e7438396ea 0x1c043dd41cf806e))) (q (q (w 0xc0c4594317862e 0x188c2eb83170e52 0xce40e7824b04d6 0x5d40b488e30676) (w 0x3840718b75006e 0x1f24386838301be 0x1d0c3eb81a30efa 0x1f5c0d188e2806f)) (q (w 0xdc0e7c3370e86 0x24da01bc03b142e 0x161c181870d0b9e 0x9844e186cc862f) (w 0xc5e3868303062e 0x105424780c114f5 0x92c059818708e2 0x5d43d089a502d2)))) (q (q (q (w 0xdbc0e680330072 0x86a059c2630e1a 0x2cc12d858706b6 0x2ce1708317039e) (w 0x174c13082d5148d 0x15840eb820f0522 0x68c1ad89af05e2 0x1ca405982fd05c2)) (q (w 0xbc41a682f6839f 0x6e40df836f1082 0xdc05982fd039e 0x10c201bc1cb0e1a) (w 0xc3c1c58105053e 0xd240dc870d0be2 0xba45a0887c8167 0x2cc3a182af15fe))) (q (q (w 0x44c3eb81a30f92 0xdc3ad803b0f22 0x38c19c8b348167 0x20a443e88c901c2) (w 0x1d0c0dfc2af05d2 0x1f5c0d1877d0f92 0x273a0e7c7290226 0x1eba10dc5cf0692)) (q (w 0x227c10d8507038e 0x1f4416287d70f92 0x85414889df052e 0x1ca43e881130b0e) (w 0x1eea10dc1a3039e 0x83c25881df09be 0xa443a983ad15fa 0x6242e4844b02da))))) (q (q (q (q (w 0x2bc14580c1018e 0xd245df89a50b9e 0x20f435985870e1a 0x68c0e787290fa2) (w 0x1d6c059821b00d2 0x72c01d8791006e 0xe601c8234806f 0x21f2059cb2705cd)) (q (w 0x4943ad82af0482 0x1d0c0d187c90212 0xcdc050418991e6 0x59c3ad87df10fa) (w 0x19fc0d1870d11f6 0x2140a9821900fe 0x23cc3a180f90312 0x1fe01b86d50632))) (q (q (w 0x1f7c0b380810cfd 0x191a042c2c5039a 0xa44188870d0b9e 0x68c0428743042a) (w 0x55403487290b0e 0x72c03f80370daa 0x140c0ec89cc810b 0x232408b80e5056e)) (q (w 0x1d6c41482af0596 0x54c18883050e86 0x1f24042801f0066 0x1ca401b86d50346) (w 0xec3c887d700fe 0x21601b821c8077 0x28601b8b190da9 0xabc43e88c90165)))) (q (q (q (w 0xc143f340e58212 0x28401980e50eb6 0xdc36a81a30f92 0x1f5c042807f0e52) (w 0xd242e7838e8067 0x161c38681c50be2 0x1d0c58c86d50622 0x72c01b86d50066)) (q (w 0x12d2019c0850076 0x153c55440378936 0x94412782d08077 0x1dc41e0801280ff) (w 0x28620a8864810b 0x1172072c4b90e69 0x626089800b124a 0x2c8414888810729))) (q (q (w 0x5520e2c59b0a0e 0x11a43e340f581ea 0x288c2d088f68397 0x73e32986550c4a) (w 0x2f9210cc479136d 0x86e1e781370262 0x87639b89350e81 0x7e636681f91251)) (q (w 0x55c04080ed001d 0x1cfa11ac15b123e 0x1dbc39b4241908e 0x1734127c1131542) (w 0x1aec18d870f0e7e 0x96e39f8b53063a 0x13a40ef89010e69 0x173455083410e6e)))))) (q (q (q (q (q (w 0x11c41b685c70a3a 0xc6c38785cd04b6 0x1cfc1208b530e62 0x9042e68ae88483) (w 0x132c230425b8e7e 0x15cc2e285670b22 0x173412d8285090a 0x2c3212dc73f0482)) (q (w 0x1cfc120825b06fe 0xa340b7818484b7 0x12142e383910d9a 0x9042e686dd06da) (w 0x1f0a0b7c25b0e7e 0x93c38742418532 0x5bc3a184790636 0x1cfc18e86bb16a6))) (q (q (w 0x1dbc5c38736849f 0xc6c387824f0b1e 0x44c0b7874308f2 0x1cfc18e86bb16a6) (w 0x96e46f873c849f 0x5bc3a187410b36 0x1cd44e3873c84c3 0x1d0c3a0859b04c2)) (q (w 0x1d02130c73f02de 0xecc01b425b84b6 0x86c169825b0e6a 0x15dc3a0859b0dba) (w 0x93c398826108e2 0xde0b787430e7e 0x16f41a883530341 0x11ec01b873d0ef6)))) (q (q (q (w 0x1cb45a9826108ea 0x1d040b787430b36 0x1cb410f40378e7e 0x166c2de835306a2) (w 0x1d0448c873d0e82 0x12ec3bd816f0e86 0x1cda10dc16f0e86 0x1cfc01b821b14ea)) (q (w 0x11c41b28a408437 0x133449a8736843f 0xbc42b7859508ce 0x87c09c83651326) (w 0xdc0b787430e82 0x1cfc10d872b0af2 0x138c23c821c843f 0x1cfc2bc80370b2a))) (q (q (w 0x5bc3a1821f0e62 0x1ccc39e821b0e56 0x5be09886e8806f 0x72a10dc1c310c5) (w 0xdb42e581870ace 0x123423c87430af6 0x124c0c586bb01f2 0x106421d87330d32)) (q (w 0x1cc42148865082e 0x2120e5c0a113aa 0x87605088610dba 0x2cfc34c843b10c9) (w 0x1ccc39e821d0d76 0x1543a980be843b 0x4fc0c5813d0d32 0x4b42d7421f8dba))))) (q (q (q (q (w 0xbac17482b70aa6 0x7c42f882d03be 0x85c10f86bb0f8e 0x1ccc398872d0e56) (w 0x10ec34c412d8212 0x4b409286bb0316 0x61406b816902da 0x124c20c836d030e)) (q (w 0x284214873310ca 0x1cdc3a085b3043a 0x133c39940a18396 0x87439880a10e86) (w 0x15dc55240a18852 0xeb42b5823c81af 0x104c06b412d9532 0x141428380e48397))) (q (q (w 0x8764f58a3c81cb 0x296210fc48310c9 0x1d4c4d3424f811a 0x98604d8b5c84b7) (w 0x87c23142858112 0x1ba2146c1270517 0x29a430242d381da 0x118c4dd816e85ab)) (q (w 0xbde29785be82df 0xc942d589ad1231 0xc5e2cd87dd10b6 0xdfe18c80f91239) (w 0x33623680cd1601 0x4de09b83c90515 0x125c26383b50519 0x1cdc3b281df0e6a)))) (q (q (q (w 0x23440c870f0dd2 0x49c2238137012a 0x214099428b8e56 0x4dc04686e90516) (w 0x20b40ad41338dba 0xb9402f89268517 0x3f407685570dd2 0xa2c0ef8155098e)) (q (w 0x4cc41c405f876a 0x40c5c44133824e 0x12b209bc1370517 0x2140b7428d84aa) (w 0x113c10f86dd075e 0xfcc1aa416f888e 0x166c2df891904fa 0x5ba10fc65d0c86))) (q (q (w 0x26c3744137826e 0x7c607181f082df 0x976198825d0505 0x231407180231051) (w 0x1d4c1af812a8507 0xed41ea89f48257 0x4e423284630ade 0x160c1e582308663)) (q (w 0xd7e07982dc8463 0x1a1a008c0110e05 0xd9c1c5400f801e 0x3f41f84383860a) (w 0xc9444443a181da 0x15442d585af074f 0x2b5c005845904ea 0x11446643b38226)))))))) (q (q (q (q (q (q (q (w 0x2f3445a43c9808e 0x22d417443cb877e 0xc0c52143cf85ce 0x1f7413e891887ab) (w 0xf760b4818487b3 0xa2a1f0c1251731 0x13b4468428b820a 0xfd62bc899287e3)) (q (w 0x1462206c57517ad 0x40c41f443189ea 0xc061e68300887b 0x72a0b8c2bf02e1) (w 0x13d41d341cb882a 0xf2e02783ca874f 0x2b0a1e6c4151525 0x1064489444981c2))) (q (q (w 0x87e4fc821e8833 0xc20cac9b10329 0x10042ad403186e2 0x11f417b42ff85fe) (w 0xf4e1e9868907de 0xcec484825710f9 0x112e333893a8803 0xb9a231c9e1041d)) (q (w 0xf2a193c327064a 0x44c45b845908ee 0x3ee20380fa88cb 0x100e20284031231) (w 0xc9c12c850d1395 0x1322233c5af0b56 0x3d2235c27504fa 0x4241fa40f5811a)))) (q (q (q (w 0x11b61d486e287eb 0x1ac2257c1df0fc9 0x130440e44b18316 0x44c06a8479096b) (w 0x44c23c876e81ab 0x132e1b288aa8973 0x1ff2266c1a90bbd 0x13460ab815d14a2)) (q (w 0xf5a1e4c0430791 0x3fc26844d78936 0x2ee40a744d18622 0x25c424944f58292) (w 0x142e24784730a07 0x146609283050bc1 0xf62297c479062d 0xa2c54f453988f2))) (q (q (w 0x236c02d87e88517 0xdb42ae81850306 0x11e43a181690686 0x10d40c5849108e2) (w 0x2d5a1a1c7310d32 0x1cd428284df0936 0x14ee1488a490a92 0x126c5bf896909a5)) (q (w 0x39c01a453d89be 0x15344b885df0be6 0x1ce42838a291412 0x14f439a40e78e5a) (w 0x172c23888af01ce 0x1b742d283610af6 0x8fe398823f0e82 0x147411f852f0e85))))) (q (q (q (q (w 0xd0c154870f0a76 0xa443a087310e72 0xbd44ed423f8d76 0x225c57b8111021a) (w 0x1ecc3a9870f0d32 0x1cb436e86bb047e 0x2ef211fc2910e62 0x10ac2d585510b3a)) (q (w 0x1cf439c854d085e 0x2841ef43438e82 0xea048c3ad0122 0x16c40d6859d0df2) (w 0xd86283895b11be 0x176c27e85291491 0xec1d586490c9a 0x16c40d381ad0b3e))) (q (q (w 0xfa4283895b11be 0x8344ed814e8077 0x1ce401d43e9835a 0xfa42a6403b8e82) (w 0x28a42ef83ef13ce 0x141c3968739100e 0xfa63a08b61035a 0x83431289e70a99)) (q (w 0x194c086814d1452 0x2d841f483bf13c6 0x1d04283872d0e72 0x141c4ad81ad0076) (w 0xee09b87310e82 0x141c14982970ee9 0x122c45743bf8e82 0x141c1df854d01ce)))) (q (q (q (w 0x1d0401d81370e62 0xd8201dc6bb0e66 0x1d044f3872d0e72 0x141c524854d080a) (w 0x92417440e78e82 0xcdc1c184fd0e56 0x6b410387430b3e 0x24ec46f85010b62)) (q (w 0x141c396873912b6 0x4cc39880e70522 0x1dd201dc7410076 0x27b44ca81a70a0e) (w 0x1d0401d84970a0e 0x39e09b87308077 0x2ae201bc587006d 0xe9c2d741338376))) (q (q (w 0xe421b0c59b1276 0x1b7411f85cf03f2 0x14741b28451006e 0x1cf43a18741162a) (w 0x4fc434818b0d32 0x7e607387330e86 0xbc407681fb0dd1 0x4941b28957123e)) (q (w 0x7e60fc86bb060a 0xe320fdc1f5101a 0x6f4110874504be 0x7d43b584e10ada) (w 0x15b40998b788443 0x7ec11084e709b2 0xc0c0fa81f90dba 0x7e601d873c8267)))))) (q (q (q (q (q (w 0x1cd2099c1330e1e 0x1cd426f813309ae 0x222c44241338266 0x137c1eb41fb8496) (w 0x2ac37442218936 0x8fe3bd8b148157 0x12321c1c57f10ed 0x247c169438d943a)) (q (w 0x246c39a42d39506 0xa1c1818200874f 0x15a45b3813b00ba 0x4cc3a1857f15da) (w 0x1760bb817b06ca 0x4cc02e823f01cd 0x2bc432405d8e82 0x1c3c44b813b8d32))) (q (q (w 0x1cd407289ec82f7 0x81410d81bb0366 0x1b74445824d02f6 0x39600f85650e82) (w 0xf5434c88970e1d 0x15a437480e5015a 0x2a74084812f026a 0x2b941b287370306)) (q (w 0x2aa072c57f0266 0x10d400f869911b2 0x2f4445784910bbe 0x1d0c30880e508e2) (w 0x4dc398823f0a16 0x1d04396873900ba 0x17609987370e7a 0x29ba055c09b017d)))) (q (q (q (w 0xaa439082bf0712 0x2ac15382a30ea6 0x4d437486dd0112 0x8fc3a1857f025e) (w 0x22ec0c381390e62 0x2ae099874106ca 0x1740558b3f0d31 0x5bc05f405d8e7a)) (q (w 0x1b3400680ad025e 0x24c45085cf0696 0x1a7c18186eb0552 0x361b280370dba) (w 0x2a7201bc0a10181 0x2b94056817d1116 0x10f43a181c9006e 0x1ba411f809b0112))) (q (q (w 0x4e409781350e62 0x1cd409987410dba 0x1a64006870f0076 0x3639e805d0316) (w 0xde02e818b0275 0x24d43a1848710c9 0x3401b818708e2 0x1d041b281330e6e)) (q (w 0x8d439e400d8e7a 0x3435d8125060a 0x6542d8400d8e66 0xad429181a0806f) (w 0xba456584730aa6 0x44c0ef83b70016 0x17611087368077 0x1cd439e872d0076))))) (q (q (q (q (w 0x1c3c39581370e62 0x2e9402e403b801a 0x1cc439a86bb0076 0x34387872b026e) (w 0x1762b5819c8077 0xa642a685e3041d 0x11c402f40a1886a 0x2664084855508ae)) (q (w 0x2f8c04883b5095e 0x77c02e80a10d32 0x1cf401d82210e6e 0x1c3c3958735075a) (w 0x7e409b8731001a 0xee3a0870f0e66 0x343958b870d75 0x8a401c87c680bb))) (q (q (w 0x17418c809502b6 0x1ccc09b87310076 0x44c06a8ac680bf 0x1cd428383428123) (w 0x17402f83f10522 0x139c25d873d08f2 0x1cc43998741047e 0x2f0202ec03b026e)) (q (w 0xe9a02fc03b0632 0x6241ac849b064e 0x139c2bd863f0e7a 0x15441e787370c2e) (w 0x1fc413a804f076e 0x2b5c005845d08b2 0x11dc02f86bb0226 0xec102800d0e56)))) (q (q (q (w 0x1ccc3a0805d0e86 0x1aec39c83b280bb 0x17e3a0800d0e56 0xba413a8979006d) (w 0x1ce423385530fde 0x1aec089805d0e5a 0x11cc3a0800d0e56 0x1e201bc73300be)) (q (w 0x5345f085e90792 0x2cfc01b848b12e2 0x1cb439c805f08e6 0x1aec089803b040a) (w 0x1cf4006872b0e66 0x81441682d2801b 0xde006803b06fe 0xdc3e380fd11cd))) (q (q (w 0x3401d8205105a 0x94c3fb400d81ce 0x2cc201bc5470a96 0x5a43c4403b8226) (w 0x104c50a405d82ea 0xeb45e184ed07c6 0x2860ec846280bf 0x2f22055c6ed0d99)) (q (w 0x285c3ac40bf8e12 0x1c2445685f081ab 0x71c2f840e5820a 0x4143cf82df0a86) (w 0x39e38484510692 0x1b4c0738aaf0f1d 0x394156834f09a2 0x1ac206ac0d50e4e))))))) (q (q (q (q (q (q (w 0xe2c3a987cf107a 0x68c26886d30e12 0x41416c82df0576 0x35639380d50692) (w 0x1ee2072c24513b5 0xac37c40e78442 0x114454f854281fb 0x4de0918a0c8267)) (q (w 0x19ea09dc0af1145 0x228a0b7c8d9026a 0x136c3d1417b8906 0x5f638d81fd0972) (w 0x1d320c4c74d0552 0x31c04986c702fa 0x90c3c187930312 0x1c6a0bec6c715fa))) (q (q (w 0x136c15487a30972 0x5f402a8061018e 0x4dc0b786c70e9a 0x5a42ae8afd02fe) (w 0x1b1a0b7c7830f26 0x1d340bf81370016 0x15c33d88d902ce 0x1d4c063828f03ae)) (q (w 0x1ebc3c1816f0496 0x5ec21084150836 0x2bc04d84711756 0x2742f881731146) (w 0x106406341378de6 0x59c33d805500c2 0xf740c281870ea6 0x228c05785f1026e)))) (q (q (q (w 0x18604d809d0de6 0x27606284151145 0x3c4379817504ba 0x59c030813b0302) (w 0x34c1b486cc818b 0x31603086f3018a 0x2b4151809d0309 0x59c03086f30d9a)) (q (w 0x3c40ba409d818a 0x2760308167013a 0x1d4c15385f107b9 0x34e48a88f6818b) (w 0x211a09bc70b0019 0x1444569413b863a 0x268c56f829104a6 0x5be2cd8a65132e))) (q (q (w 0xc740b78a750f69 0x1e6c3de813f0012 0x23a20b9c7550f9e 0x1f440b9872301f2) (w 0x20452e413b8276 0x3a408e88d682e7 0x158c42f8173001e 0x4ec3d489030ac2)) (q (w 0x47400740e9863a 0xc740b9413b82e6 0x3ac09d815682e7 0x345268173001e) (w 0x132a074c31d01d2 0x1fec48f800f0582 0x572075c31d01d2 0x47c007808d173e))))) (q (q (q (q (w 0xc7407487fb01d6 0x41c09a800e81d3 0x3ae458881101e6 0x2a9c15585430e45) (w 0x2f2439140f388a2 0x1e2c23c8011166e 0x1f4453a87b501e6 0x1d543cd8313108e)) (q (w 0x3a400680eb0d9e 0x3ce55087b481d7 0x19d208fc5930ea9 0xba408484851616) (w 0x47c2bb82af03be 0x1d44e8411f8e46 0x20ec12c8211172e 0x77c4cb89a314ca))) (q (q (w 0x47c3e888350eaa 0x3cc39181ab0f7a 0x15dc5aa87a9101e 0xabc3838722823f) (w 0x164c3aa80f30226 0x203c367811f0f16 0x2e1c5b7800a81e7 0x289a08fc72308f2)) (q (w 0x47c3c584471456 0x163c183858b0eaa 0x3a08fc5cd0fa2 0x169a0b9c10301e2) (w 0x40c150417182e2 0x28640b888d3001e 0x15e4481849d088e 0x40c234417194ea)))) (q (q (q (w 0x5f6236844e82f7 0x2b8415683f50fe1 0x29d43da817d01be 0x1c8c2bc89030f52) (w 0x1f440b8878b08f2 0x10fc1fa845882fb 0x1e2c23c817d0ade 0x24b20b8c7d102e2)) (q (w 0x1ea42748903075a 0x1ef40b8875502de 0x1c8c3e787d10ee6 0x47c53a87b50b9a) (w 0x3a4367879b01e6 0xaa45a3411f81d6 0x21a40c586ad0126 0x5c62e687d1144e))) (q (q (w 0xc6c0b889610f15 0x1e6c079811f09de 0x3a607580e90d9e 0x20a4075c1430421) (w 0xd44085810f07ca 0x3ce0ef886f1656 0x10043ee838d13fd 0x158c4c3411f8b36)) (q (w 0x4c4078816710b2 0x4c40bd800e8263 0x242098c4471376 0x62c21c409188f2) (w 0x189c334848d091e 0x4c42388bd3023e 0x1e6c58e80910f16 0x2b7c20087730f7a)))))) (q (q (q (q (q (w 0x1f443da87cf0b36 0x78c438827e8123 0x5c61a982770a5a 0x289a0bdc9a104fd) (w 0x260a0bec4470fc6 0x18f41ac81818672 0x78c0f2802503e2 0x960898aff05d2)) (q (w 0x16cc3e7817d0f16 0x1dcc3de87b50122 0x2b8c4e64091855e 0x9d423285510b5e) (w 0x2bfc157811305d2 0x6ac5bf87a882fb 0x44c0be81bf0346 0x1f3c25d87730f7a))) (q (q (w 0x6260d581be82fb 0x139c26a8535144d 0x75c0c681890e46 0x12ec3b987bd05d2) (w 0x2c3c1e387cf055e 0x2442d9817d0f16 0x9d45a4417d8f36 0x63617482e7064e)) (q (w 0x4240898a0b0f15 0x2e1c00a878a832b 0xe3c19084e70d6a 0x75c09f82c505c2) (w 0x654173834f05d2 0x173c2cd8895055e 0x5f43e8879b0f9e 0x1c8a00ac0e90122)))) (q (q (q (w 0x1cbc3d4885d045a 0x21f416681a301be 0x1f3c00a86cf055e 0xbdc1ff8a268123) (w 0x5f63b987bd1442 0x121c1e18bc50b95 0xb9451381d70a6a 0x15ec3de89cd06da)) (q (w 0x16a4288817d0fa2 0x1bc434487b512b6 0x6ac05086270c52 0xcec19c82af0f7a) (w 0x24407c822d0e46 0x24600a86cf0f9e 0x1a540aa84df175d 0x2a6455d856b049e))) (q (q (w 0x1ea20bec011075a 0x8b4391817d0122 0x5436782af01f2 0x554040800e802b) (w 0x543cd409181ea 0x1a4c531800e802b 0xc44526883111e6 0x59c061813c82fb)) (q (w 0x6140c380c502da 0xdb4513843b015e 0xecc23884790fa2 0x1e2c17087bd0022) (w 0x1f3c00a86ad0d9e 0x1f6c39140c38f36 0x3400880c31702 0x1e6c3c586cf002a))))) (q (q (q (q (w 0x5f400a800d020a 0x4ca061c015001a 0x2f240064133820a 0x1e6c09987230022) (w 0x5600a80c3001a 0xcd2061c0df153d 0x4ce125836d1116 0x13ca0bec2c1001d)) (q (w 0x65609287fb173e 0x442e7894717cd 0x6ce2438a268343 0x14d436682d511c9) (w 0x2a744a2818715da 0x15fc40985690366 0xd9417880110342 0x172447f41a18eaa))) (q (q (w 0x23ac16d834d070e 0x1b5c04481070202 0x1dfc39188970d5a 0x40636780110572) (w 0x174366838711fd 0x41e3cc80890136 0x175c1f78af50859 0x534070806b0bbe)) (q (w 0x62c1a383770292 0x3408181070d5a 0x1dcc3de80110202 0x3c00f86cf06ca) (w 0x4e409a812f0f16 0x1d540ca81a10212 0x2a1c513406b8f36 0x1e2c2c28139088e)))) (q (q (q (w 0x5fa080c0150eaa 0x284a083c1830846 0x2bdc5b0848f0196 0x32e0c58897068e) (w 0x7c065825b0d59 0x32e3b987bd0022 0x61c35684710539 0x32c00780b1072e)) (q (w 0x41c0b4816d079a 0x2364181872306ca 0x32e3cd83050d9e 0x225c00782850d59) (w 0x289c0658109026a 0x1c8c367810111b2 0x1e6c0358303060a 0x5600a875501d2))) (q (q (w 0x221a035c2fd0019 0x285c00640cb8566 0x5fe31e83548203 0x24240c1c25705a1) (w 0x2fc06a41958676 0x35626886d2817f 0x5fa0d0c3fb143d 0x146c16b417f8c3e)) (q (w 0x173458a875a8367 0x36428e87591186 0x1d243a584dd0936 0x111c180889081b3) (w 0x36606c849b09ba 0x6fe26e849b0bed 0x71e16680e1147d 0x3640fcc30714e9))))))))) (q (q (q (q (q (q (q (q (w 0x9940df81cc81b3 0xc6c0c841bf94d6 0x1c420c8c4e50976 0x3643a6850716e6) (w 0x1d643aa819116a6 0x3206cc1f914ea 0xd9443941918a86 0xa2402b8aaa839b)) (q (w 0x36417088f9003a 0xc6c2ca401d8936 0x269202bc57509c6 0x20f43598bbf158a) (w 0x3a45ce800d0356 0x15d427185950626 0x1ca40198b7f0f5e 0xe142ca41f980ae))) (q (q (w 0x7f6550857509c6 0x202a10dc2bd06bd 0x340d580e915e2 0x2a842c381fd0436) (w 0x1ca40198b7f0f5e 0x1f433f41fd80ae 0x1acc0fc822d8112 0x2e7400681ab107a)) (q (w 0x138c2ca831301d2 0xcc5bf87af0aea 0x7e60fe80570e52 0x206a0fec4731719) (w 0x8d653a82050b0e 0x3211fc31d14e9 0x241400e4253820a 0x364170857500ca)))) (q (q (q (w 0x23b200ec4dd0936 0x6fc5bf4065824e 0x3458286c7075a 0x3a43698a750626) (w 0x6fe11a823f0d72 0x24fa11ac3c31299 0x3fc006423f9262 0x2b41bd818481ff)) (q (w 0x207c1a6819a815b 0x2b60778167015a 0x1652077c013174d 0x342ba84e30626) (w 0x96e14c82148337 0x1e4a12ec0170665 0x6c12e4265946e 0x976239848c8037))) (q (q (w 0x199a00bc01701dd 0x173446140ef8a4a 0x7411d81b2850b 0x66c162828500ae) (w 0x28b200ec49b09c6 0x103402b8417047e 0xb842ba801b0786 0x28aa02bc4e301b2)) (q (w 0x66e2b58b770aea 0x99451b8b870f05 0x6fc06c834103f2 0x15c00e819b09c6) (w 0x2e1c401401d81d2 0x2a8427181bf01b2 0x66c00e878f0f3e 0x25b43f9401d80ae))))) (q (q (q (q (w 0x214c5ed862280af 0xabc17080531192 0x66e1a4800c81b3 0xa6a0d9c3130019) (w 0x6fe2a3854d0a46 0x16ac28384e90e35 0x7e62b985910e46 0x7e42cc88bb0ce9)) (q (w 0x31a0fcc5cd0e32 0x31450840c793b2 0x2bc55e823b830a 0x1a5c1b68375090e) (w 0x211c40d81f90316 0x1c642c386d90b9a 0x49c07c8a9483f3 0x62c49a86b91196))) (q (q (w 0x1c64391801d0e3a 0x1c72093c1f90e52 0x1ca4391801d159a 0x2c5438b423f83f2) (w 0x1c8c00e871d0a3e 0x120c11d42658e52 0x1a5c05782650396 0x1c6436c812706ea)) (q (w 0x35a093c23f03f2 0x123c23888cb010a 0x7e409387190db2 0x120409840d78e4e) (w 0x16ba093c72906ea 0xedc1e741cb864e 0x18f432086250c32 0x15441c681cb06b2)))) (q (q (q (w 0x1fc422c804f04ea 0x1c4c0fe845d158e 0x1c9c09387170e3e 0x19e40b381068397) (w 0x55407a808106ea 0x44c35c808181f2 0x72c17340f58212 0x1c5c1b680f50fe2)) (q (w 0x1c8a0aac729024e 0x1c7c38981cb88ce 0x1fcc3f7847308ee 0x152439141f98e4e) (w 0x189430f851513ca 0xf2c1ac84c10c7a 0x167c0cf82e904ea 0x11dc23981f90aa6))) (q (q (w 0x1c4c38f872702aa 0x72a11dc1270e2e 0x273413a82e9055e 0x1c4c2d785ab04b2) (w 0x11dc23981f90e3e 0x1c9c093871702aa 0x1c5c1b680f50476 0x292a07ac729024e)) (q (w 0x7b40a9891f0582 0x1ae440b80f9024a 0x121c5bd41278e22 0x3143b68a6c82a7) (w 0xdd424380af02a6 0x49c3918b3f0d2e 0x1b6407a871106ce 0x19207ac7190e52)))))) (q (q (q (q (q (w 0x208400640658782 0x1f744ff821e824f 0x1c445c78a0282ab 0x4940fe845d0fe2) (w 0xe341a780810212 0x1c5c46589350fba 0x1c7c1ba83ff00ca 0x3d42cd87230b66)) (q (w 0x2a7c08283208103 0x1a5c19b871b0dfe 0x1b6459f85af146e 0x1c8c2d985cf0b36) (w 0x35c04086b901ea 0x7f4027840881af 0x223458a8935071a 0x1c5c46581130016))) (q (q (w 0x166c39185b30e3e 0x1ae438880d701ea 0xd9419840d78102 0x1c7447b851f08e2) (w 0x3d43918585048e 0x2241308012820b 0x236403386790027 0x2ad449a86970e3a)) (q (w 0x1c8c2d981051196 0x3d404086b90b36 0x112a040c71901ae 0x2564517847f06a6) (w 0x1c9a06bc98d1232 0x23f41f740818102 0x149c4e2854a81eb 0xac44e081c6820b)))) (q (q (q (w 0x4962cd88e10672 0x6b65b481ad12fd 0x250a0e5c3110019 0x293c00641ed84ae) (w 0x6e60dc800c83f3 0x3207bc0f70019 0xb74006421f85b2 0x8fe16f800c8477)) (q (w 0x32123c30f0019 0xd1400642618576 0x7060e0800c84cb 0x320eac2c503a9) (w 0x22f40064285904e 0x98e1628262850f 0x3206ac0d50019 0x86c00640bf817e))) (q (q (w 0x37616280dc8437 0x482006c0ad0019 0x147c51d40ad821e 0x25b40a54121892e) (w 0x4d4097868a8513 0x3b6076808a825f 0xe4c1ca83690155 0xba45cb8b168157)) (q (w 0x223c0d9428f855e 0x743c288c103be 0x4b214ec31b0e2e 0xe0400d810702d6) (w 0x41e14e810916aa 0x3aa150c0e30a65 0x1c5c00e878503be 0x6cc15782cf0636))))) (q (q (q (q (w 0x2c7a075c29d1182 0x99c28d85bd04be 0x20ac259859b0a3e 0x41c2af858b0b1a) (w 0x3a407581a3144a 0x1e140d9831b0f1e 0xd4414740e9803a 0x3ae0d481a510de)) (q (w 0x41e1d68a370f05 0x20ca0d9cb2f0f05 0x15245148325138a 0x23f44ac890915de) (w 0x2614382425f8b36 0x54c3b1426780fa 0x8ea147c379118e 0x27f211dc26104ca))) (q (q (w 0x243a132c429086a 0x2bac22e429d835e 0xec56542a7958e 0x16e415342ab83be) (w 0x123a153c1130a8a 0xc7436142ad8282 0x15bc54c40e981d2 0x66c0e580ff043e)) (q (w 0x137c595878481ff 0x1d24084871701ba 0x93c411815900be 0x2a6434585610ade) (w 0x2a2c07f86ed0eca 0x376207878c80bf 0x7143c184eb1009 0x1e143c5878f063e)))) (q (q (q (w 0x1e3406e882b003a 0x2004076815681ff 0x80a076c78d063e 0x1fe4091808b0072) (w 0xc7c00e80ed023a 0x1e3407f85890af2 0x14dc483403981ba 0x1e3407c830c8117)) (q (w 0x1e3401c813681bb 0x1e4442d878e81db 0x7e419b80ed0b9a 0x3a405540ed8f1a) (w 0x29940d940ab8f1a 0x743c2871701d2 0x2ac14880390f1a 0x3a407c805e8157))) (q (q (w 0x1e3c0b787830f1a 0x1e1c05585cd0f22 0x1c5c07487810eba 0x1e3400e87850072) (w 0xe606e874901da 0x17e13c827d10dd 0x16c42cf85070fc1 0x152a055c5af15c6)) (q (w 0x286a06ec29300be 0x125c25488290342 0x12dc134803c81db 0x2b740c940ff8392) (w 0x117c28f859b09fe 0x4763a4874f0eb2 0x77c3c2886b0f29 0x241e8811d111e))))))) (q (q (q (q (q (q (w 0x2acc223843f027e 0x146c25b81a30066 0x20400a856b01fe 0x15842b387f5076a) (w 0x106c1e283a10746 0xf9c26f83df083a 0xeb43b2824f1786 0x4412783e10022)) (q (w 0x146c143411d8eca 0xe841d180ff023a 0x93c1ef856b078a 0x5c1d687650022) (w 0x154c2d6411d8eca 0x4de55b83a48247 0x11cc23a85cb0f21 0x16a4333846f0be2))) (q (q (w 0x83c2a6815f12a6 0x24040829902ea 0x238c00a8337027e 0xc14595869a82af) (w 0x2440ae86a70212 0x68c27f808102ae 0x16a42ad409184c6 0x15342a58309097a)) (q (w 0xa64471820f0676 0x1e543cd87970d46 0x4fc00480910e32 0x1f5a048c1a3003e) (w 0x1e7c26785f10b96 0x146c25b80910f1e 0x10fc2b3856101fe 0x442268429049e)))) (q (q (q (w 0x105421d841707fe 0x5c11083ad0ad6 0x4dc223811d0eca 0x1d94008824f089a) (w 0xf8c20980168123 0x4412783ad09da 0x3dc048811d0eca 0x1b4a00bc19d0ade)) (q (w 0x12d454040918962 0x11e4089800b111a 0x44c15540f781c6 0x4762af898881ff) (w 0x3c455d4137890e 0x106c13383de81e3 0x10ec0578777018a 0xeb400880f10036))) (q (q (w 0x1b443ce818b0d5e 0x147c40e4157802e 0x1f4078800e82b3 0x53c368407d8112) (w 0x1a406f8157002e 0xdb453c87d481e3 0x61c3ce851d069e 0x224c3ce415f884e)) (q (w 0x1540af816f88e2 0x1563e680b1078a 0x1abc0ab816f0f99 0x1f5423c889282bf) (w 0x1e3435781570f9a 0x109408e416f953e 0x59c27681850d2a 0x5c1d68705012e))))) (q (q (q (q (w 0x2e405188b8812f 0x23c39282990da2 0x10d40b7836d012e 0x1f3402a815f0f3a) (w 0x1abc0348157002e 0x3c454f878d00fa 0xf6c57c8a9880ab 0x6c1d680f100aa)) (q (w 0x1a61298a9e80ab 0x1f627a8b61178d 0x1abc05780c504c9 0x123c59f849308e2) (w 0x5c36880110036 0x1e743e6805502ae 0x25e4cd813080ab 0x115a03ec07d0a15))) (q (q (w 0x11dc29083b711de 0x55e23c881c81e3 0xd520acc47902b1 0x110432284590226) (w 0x16f20afc86d07a6 0x155c163416780be 0x64e0e783bc82df 0x241a0cec04f1489)) (q (w 0x68628f810512a6 0x6ce4e2826d120d 0x716437804b0fe5 0x2020e4c2590519) (w 0x71450341cb8632 0x93e2ef89ee8407 0x102a0b3c35302cd 0x966201852b08fe)))) (q (q (q (w 0x1b3c348894b05f1 0x42c08785d084c7 0xd4c2008ba884cb 0x8a6114808084cf) (w 0x20211fc19b047d 0x66c0fc41c18382 0x9a62e687a083f3 0x4ea136c0170e99)) (q (w 0x4ee18e85e110be 0x283a112c2250101 0xe245be4279864a 0x14344dc427d8136) (w 0xa360148b94850f 0x10ac1de4291838a 0xae600e8a708557 0x7fa097c139025d))) (q (q (w 0x14b45ee41ff89ee 0x3361ce80cc8577 0x3f215ec3990df1 0x26c5be40fd8732) (w 0x3600c800c858b 0x3ba00cc2730365 0xedc12c40ef8a4e 0x160d480048367)) (q (w 0x20212cc2a50101 0x6e404041bb8376 0x9ce14f80808373 0x20214fc2a90101) (w 0x138404042a589de 0xb1e27680808553 0x202169c4e70101 0xc6c04042d58616)))))) (q (q (q (q (q (w 0xb66181808085af 0x202123c2470101 0x25404040938126 0x21e0438080812b) (w 0x20203dc07b0101 0x7bc04040838106 0x7d60fa808083df 0x2020dec1bd0101)) (q (w 0x23c04041c38386 0x7ce0f98080811f 0x202113c2270101 0x81410040818446) (w 0x5564fc81548403 0xbc2102c05f14e5 0x1b32111c1f505b2 0x2134178838b03de))) (q (q (w 0xb8416c813906ca 0xb760ca817e85b7 0x14c17a8b910425 0x27435242df85c2) (w 0xb9612380be813b 0xb3a17bc9010f59 0xbe6071814b0046 0x89456481bb06dd)) (q (w 0x4ec36441bb85b2 0xec44d542fd803a 0xb6449743018386 0x94c11f430383ea) (w 0x22dc25f888e847f 0x6d2185c5550226 0x2824127430d8052 0x11c026814a849f)))) (q (q (q (w 0x2540e5815c861f 0x2c143cd41cb81f2 0x1e7c00b87930396 0x12f426083828623) (w 0x141c00e8ba28627 0xa9416b85948633 0x92c15f81ba8637 0x89412c827303aa)) (q (w 0x6ee16981f5044e 0x1e4a0eac2a50b29 0xb540ea422796aa 0xbc40f7824a85ab) (w 0xbc639d8371057e 0x20a2188c31103f1 0x4a2015c02d0056 0xce4002402d8c3e))) (q (q (w 0x1faa094c82910a6 0x101c22c431d8672 0x13341f7431f88b6 0xc86333850d09fe) (w 0xc52018c57f0061 0x1d1a18ac1f50552 0xb52192c00701c2 0x6bc25442d58af2)) (q (w 0x11e45e843318a26 0x18e1288062866b 0xc021a1c1530035 0x24c1144301858e) (w 0x1bc0a74345853e 0xcec3f0406f8292 0xd1e4298829063a 0x3a1a4c3110d89))))) (q (q (q (q (w 0x83a041c083011e 0xd2e59289cd0526 0x27321a6c2091051 0x22413e435f80c6) (w 0xda64b384da84fb 0x5dc36685a506b9 0x32406082a30ea6 0x1de0d480768183)) (q (w 0x1cc560855311f9 0x2c8c5d282b705d2 0x32608981fd03be 0x10bc4b88a031775) (w 0xad401641778856 0x220a151c2eb05d2 0x1d6217ac07305ea 0xabc464435d86f2))) (q (q (w 0xdc60fc86c686df 0x3a144c2890c45 0x8a203dc07b010e 0x21e04782c70386) (w 0x21623080110109 0x212114c96d111d 0x21624284470afa 0xdd64148b4910a5)) (q (w 0xdde1a9805f0b81 0xb3a13cc27903ed 0x74a1bdc2cd1696 0xb5c2cb41d38022) (w 0xa5614a854a86ff 0xd9409c82590c09 0x5ea1c1c2d905b6 0x5ee1a9827712a6)))) (q (q (q (w 0x74a13bcb3f0d5d 0xb6c09c825904e6 0x188a09cc2d90b0a 0x25b40e9c3390676) (w 0x4ac057801a85b7 0x28dc3d5412b8022 0x28ac199438580aa 0x111c2c288d91432)) (q (w 0x70e0e189aa8667 0x92a180c08f0601 0x442f8424b8022 0xe260088646870f) (w 0x1d4a1c9c0110d99 0x443c443958022 0xe7600887a68733 0x1720fdc01103f5))) (q (q (w 0x44062405d8022 0x4ce0088132818b 0xbc20ddc0110375 0x4401842f18022) (w 0x4600880c08063 0xe3a060c9a30f55 0xe3e1c48259070e 0xe860ed80190425)) (q (w 0x6a1d1c5770635 0xe962bb84471456 0x25a1d3c10f0779 0x25c41434097874a) (w 0x1d62143c4751442 0x259404543b1860e 0x149423f89188117 0x24ac043817c8767)))))))) (q (q (q (q (q (q (w 0x8c44c7836304e6 0x160c0fa82d30936 0x5f60898158810f 0x2bfa118c0350ebd) (w 0xd8e19d847f13fe 0x1f4c3e683850fa9 0xed60898b92870b 0x11f43ee83d902fd)) (q (w 0x44c1578b38876f 0x1f04428833b077f 0x25c3c687570b66 0x11e023814c8783) (w 0x1f3402a83c10f55 0xf061c286d10fa6 0xf1635782350035 0xb0416c80830375))) (q (q (w 0x20f41e242c18606 0x1543d582c10356 0xf043db83850da2 0xefc2d843038f9a) (w 0x1e3414e85070f82 0x16cc02a87ab012e 0xe1418187cd0fa6 0x26c00843038da2)) (q (w 0xa3c21d81530112 0x1f3400d827706ce 0x1b441c283030eae 0xaa426940118f3a) (w 0x7ea13bc49b03ea 0x32c4fb41bd837a 0xa3e0c5890c83f7 0x2cd2154c1f505f5)))) (q (q (q (w 0xbee5638a8f17a6 0x56e0ad8b6502b9 0xe4a060c0550181 0x5761c4838f04e6) (w 0x56a12cc2590495 0x17840084095812a 0x440ad808d13e2 0x202404a8010811b)) (q (w 0x1d5c06080958022 0x2360468011060a 0x172060c06303ed 0xdcc02d80bd1402) (w 0xdb41c58399018a 0x15443d87aa80b7 0xd0a02ac4350532 0x5a41ca405d86da))) (q (q (w 0x9f404d89a902ea 0x16c02e815113e2 0x176404815c80b7 0x2bc21d886713e1) (w 0x154357876310aa 0x1f342e7805d01f2 0x1f4a02ec7d30022 0x1563e6809500aa)) (q (w 0x1543578ae700b5 0x23419b801100ba 0x15629a8b588023 0x1b52008c0110f39) (w 0x4ec369405b8276 0x23609d86c680bb 0x25636980170f59 0xd0204dc3b1108d))))) (q (q (q (q (w 0x294c04640bd89d2 0x546152837e81f3 0x1b3a01cc0390d85 0x743dc413b8276) (w 0x1740be875882b7 0xb540a8879f1006 0x25c008878f02b6 0x56e0ad801082d3)) (q (w 0x11e43ac83b10455 0x5d63cf87d70972 0x56c0ba8b2d0135 0x25c008878f02d2) (w 0x17600a801100ba 0x1e0a04dc43b0035 0x41c0adca37125a 0x3a415281d51056))) (q (q (w 0x5a6008805d012e 0x236400781f30399 0xa7c03d82c482eb 0xbe40fe8ac080f7) (w 0x22bc1578113111a 0x1ec0ba417d88f2 0x24c5a3407b91b2 0x10d435381cd853e)) (q (w 0x743ca801b099e 0xeb4208879283e7 0x8f43c9422b8752 0x16ba115c22b1272) (w 0x8f623e859b06c6 0x8f421981cd0d45 0x1d2c3cb80530036 0xc6c2af822b05aa)))) (q (q (q (w 0x2c4c3a58113103a 0x17416a81f30a3e 0x1aca0b4c1690022 0xd040198345167e) (w 0x440b482a505ae 0x7341348150839b 0x54600a801102d2 0x240a0b4c5cd0739)) (q (w 0x211c3c884e902b6 0x2c143c1415b81d2 0x174083815b039b 0x4407488470f22) (w 0x4442eb40e9812e 0x16ac280819f0542 0x11cc0c086230cce 0xbcc09a8200820f))) (q (q (w 0xe2c12182bf0256 0x15e418383650732 0x2c143d14135803a 0x7453e82b916aa) (w 0x1d3a0cfc47902b7 0x37c4818853060e 0xeb4274812d125a 0x7ce00e889b0f46)) (q (w 0x2cf2100c19f091d 0xce429c8629076a 0x1a9c09a874f0676 0xcdc100818b02b6) (w 0x743d8876903e6 0xd043ad4135833e 0x240c3d7415b96a2 0x56c2bc830717aa)))))) (q (q (q (q (q (w 0x11e40adcb2d14a6 0x4402e80e9026a 0x56c49a8134833f 0x5440748135033e) (w 0x612074c01100ba 0x240c5aa80b10702 0x4b4496817302d6 0x2c61d684e90036)) (q (w 0x1e540588a530f25 0x89a058c471003a 0x1e8413485730632 0x7449a8794825b) (w 0x174074812d0162 0x7600a81510022 0x4440d816900b5 0xe41a4847108f2))) (q (q (w 0x16a058c097003a 0x7542b980e9926a 0x17400e881b05fa 0x3e2058c0b10022) (w 0xbf423c805b017a 0x23405e80e880b7 0x2c402d82fd14a6 0x7404b83490072)) (q (w 0x7409d801100ba 0x11c418940118022 0x2d3c165401d8212 0x2e1201cc557092a) (w 0x7ac41d405b81ee 0x175419f86150466 0x634132810b0c6a 0x17612a82e100a6)))) (q (q (q (w 0x14c311864b0451 0x17c0bd408d85c2 0x25b42fd4097855e 0xcbc23a87f302c6) (w 0x14c2d18bd306a2 0x38443e802905c2 0x2f3a058c2af059a 0xa407089f704ae)) (q (w 0x14c157887d059a 0x9445b540bd85c2 0x3de143893481d3 0x12642ad894f0889) (w 0x16ea07cc1b50c12 0x362096c52508f6 0x2ccc4a040d98162 0xb6403d41358526))) (q (q (w 0x15a09dc6a700f7 0x6045718623005a 0x2e0c1684057855e 0x4e43a7406380c6) (w 0x56e18e828882a3 0x5a603f81ed05a1 0xac4261819d0989 0x5ae13c82cd0aae)) (q (w 0x1d7a0b4c0e902d1 0x147c0b4417b84f2 0x185c08c85d682d3 0xafc13982588233) (w 0xb641b282f30716 0x654235817e830b 0x4920cfc31d0fda 0x23845c983b70222))))) (q (q (q (q (w 0x48c16641118b36 0x1eec04287848247 0x1d24042875a83ab 0x1f5c042878e83db) (w 0x16c154875883e7 0xfb41b542018f72 0x1e12113c66312f6 0x21e4109415182a2)) (q (w 0x1e5a114c59b138a 0x1e82115c4f7162a 0xca211ec781010a 0x90e4c888450cda) (w 0x13c2128c3390161 0x4e43a54257855e 0x1e1c04287c884b3 0x1d74042877c84cb))) (q (q (w 0x20a40c6885284d3 0x48a0c6c2af0226 0x3ca0c1c33b0306 0xb2079c1df09f2) (w 0x9f65848b2310e2 0x95642982551051 0xd4427f829105cd 0x125c1984287855e)) (q (w 0x271443c88748513 0xc3442942918b36 0x27ec3a642a590fa 0xa9215cc74f0e92) (w 0x25c4422817f03ee 0x288455a829b0a9a 0x18b431486270862 0xb16311860d0c3e)))) (q (q (q (w 0x1e0a16acb3f006d 0x160c13b82d78706 0xae628e82778572 0x7dc152815105aa) (w 0x188c30682c5085e 0x19bc3308328858b 0x7140f586150c36 0x2c423a899110de)) (q (w 0x1420f5cbd306a2 0xb5624781470282 0x29c51081e90776 0x10bc2f686130ca2) (w 0x3e4304860f086a 0x71c01480e1036a 0x4b415882cb059a 0xae40a840f98b46))) (w 0xb140f580f904f2 0xf98f3e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150150837085366486082543937691666),(4,548888),(5,423386197419933721),(6,1148539960636350516),(7,9798992004),(8,983093),(9,1187973),(10,112),(11,1876121),(12,69825900978223),(13,206),(14,631406850763983922251910406167),(18,20937876497287302835424386226684575769),(21,37936842579973),(22,4649056922773817245740),(23,936845489248256133),(24,9408681751889541693606),(25,17047003262),(26,391835709247488007),(27,279807698249605407915045617680),(28,8560320682274683584565),(29,4685972942113311342617),(35,319773167407251463),(41,1491011),(42,1148545463832141990),(43,2555893127108901256218600884346884),(44,319781964573900807),(45,314467601165946956575693668377),(46,168797668332686452894987854638712916852740),(47,61026586763311),(48,125354057506916),(49,508950741915115540),(50,14430101657),(51,127005875118215),(52,15369691188),(53,12416639028),(55,123615875086319827846070289),(59,131234037019068516830590083078),(61,12282109992),(62,2292174757820628414914616174575641),(63,29140346839060),(64,8560081975006121230376),(65,9799016488),(66,2089175),(67,9371986446864805716008),(69,1371649654953841842581422654292121643663900676),(70,144296672407940112621933042039261132537860),(71,9195003944),(72,684626316519809057),(73,9731907624),(74,8322318360),(75,4685981945464275509295),(77,1712273),(78,125354191388688),(79,7231902889799566033029),(80,247725470450524196),(85,20771479608885947324254806158543724548),(86,247720521171632135),(88,38386973711363192876605465),(89,38085074302354262623354902),(90,1012666085185398941849200246788),(94,21103786607845172503332065964869402649),(95,12349046836),(96,37480869849639707835056174),(97,15369691157),(98,122057670140046),(99,4340950693250418919928809309479054),(100,20771479608898944900295780043164295193),(101,549493036447866899),(102,32040039488516880866050069),(105,572019281996005446),(106,8321925144),(107,38388006967750140556230711),(108,21104029996758602934634219489259233305),(109,563012081197621296),(110,4169324478868675223593),(114,19949194669693524028571654),(115,15368945766),(116,62129789444141),(117,2576128482901396048662391750434841),(118,31133566345106709557747718),(119,314474553079813667132507963450),(120,508963389251969103),(121,38387195099311475997876249),(122,1010196855490247780502575104066),(123,8276225888109709658741089422286914),(124,11602052046341595000138252769647488615568625696793),(125,69827377619015),(126,3911115110478942609429),(127,4685936913316292403225),(128,1499188),(130,572024230469304367),(131,766332336755203908679526040898670439923364960672009101330),(136,172884213875445634757148108053878105505817),(139,391843407506776071),(140,8052369172366995886597801643147270),(142,1148548762098712766),(143,21104029996758604189170456233704349749),(144,98532140280550389485060174),(145,563009331076177940),(146,2576175538828173128982547298197510),(147,101708315557912),(148,2535563670040953260794049395326994),(149,11879497873),(150,572024230469443663),(151,100615448461398),(152,1818839),(153,9408686252190030200986),(154,4686022496002326732808),(155,1148548762098589886),(156,14429904936),(157,1035928526454587408),(168,1035883995160035368),(169,1148531717184864401),(170,2576175533086661015109635825705004),(171,572017632325853206),(172,4685981958111478079510),(173,170158797070188605132299327490936994332676),(174,17181376552),(175,95042914215101602865291598805677765901195661822771225),(179,572024226576769071),(180,4685981958108524945428),(181,172884047661098936457268898989982704009236),(183,454900949316952085),(184,572013781216280623),(185,1220742),(186,101167351758888),(187,153825244188254302764894084644495278784516),(188,20605184021130399021559869065257959430),(189,172884047661098925274668142540218314162182),(190,2576128494085509559741533143867417),(191,3910993502292410744876),(192,8389091381),(193,68723033874452),(194,1107988874708434984),(196,2535563674272599466825920662413334),(198,37480611509640538548805652),(200,1026874047126208553),(201,172882219891467664330893237083095238721542),(202,572025875709927444),(203,572010484829118496),(204,9408884439714383716527),(205,1548340),(206,262464748901864310168371920935),(207,2576175538829649066676174455218196),(208,572019281995890735),(214,95043005558947129734690417950801303751046268369125382),(217,572025879065714767),(218,10773348923201055662084),(219,10773348927599370608644),(220,95118829191208),(221,69823878626805392272171048),(222,5172586446448667850908928182624296),(223,752701700024875955079153516560),(224,125905154768936),(225,70126147029221151060566056),(226,34088551882759),(228,55529901105197),(229,1253416),(230,68916667487509492246421545),(231,6632662411320140293001569326694466),(232,391843405828792327),(233,14610384314609596538926),(234,126452293746774),(240,463926292795170823),(243,262474118076966323544475885574),(244,10847144912193109426215),(246,100064014549046),(247,100617059360808),(248,14499438108649850052614),(249,8456732758),(250,127005875298344),(251,4575269945379467411500),(252,1253428),(253,91300921871206619983361405282044152583069686500106244),(254,53332421566486),(255,38085258954455229361668140),(256,4705833502297630005687124008173593),(257,16948995738812707946740435164724346884),(258,463924641380343855),(267,56630687752199),(268,4685981958111478079526),(269,103365100068916),(270,463924641380319239),(271,846777896961998900),(272,1892581),(273,1040435979809374248),(274,8560118003803140194344),(275,8113946876473259233709701261320210),(276,572025875307241480),(277,69827377848407),(278,1143994579432841342),(280,17614035677211874039828804271960432660),(282,140203236384913),(284,1806001728584532012),(285,102815344263220),(286,8456503382),(287,12349374516),(288,508929300431577105),(289,1416230726913161476910040542417146925998456836),(290,22542538678277),(291,12415565864),(292,14647106643980540108804),(293,12483674284),(295,2048711557711195665385863751286790),(296,38388006895664506824204313),(297,1220660),(298,30240126902292),(299,17614360195764928077464282705336410133),(300,118203942879272),(301,508929300297293832),(302,53332421566544),(303,38388006967750141965844546),(304,12550823988),(305,5608458777233694466072),(306,8456593494),(307,122106193817080500637327413),(308,8456421443),(310,100065826603062),(313,11879702568),(315,71939609122254633052848168),(316,38387970060748993486766124),(318,2555846084480418899152003349684232),(320,100615448461436),(321,247727118711201797),(322,81370303348788),(323,38388006724525521826414613),(324,563006585048571949),(325,125908510883892),(326,166646381895917574),(327,436862909226819591),(328,4686036000204541780009),(330,508967236401487889),(334,4612194981816908029997),(335,11879456808),(336,238718270792998917),(337,38085074275327716654104598),(338,88255274450928889432997928),(339,70126220505428727356121113),(340,70126220757639103253241896),(341,98531623699649384388550662),(342,436900842579353621),(347,47832447107091),(349,572013784303329327),(350,3911115110478942609412),(352,9408879934462400831528),(353,508966138030661649),(355,15638241320),(361,15638257704),(362,240188779960840037966517747719),(363,8523422683380878852136),(364,12416639016),(365,20771337532983820924986807285862031364),(366,2576175536712442259689454986182676),(367,16624648697280140457164808),(370,8321925160),(374,26296424220595049344319492),(376,9408668240540165390376),(378,3209981193195998093317),(379,1026888892144214054),(380,238718269719232517),(381,21103644601262550516858925257345646596),(383,2474706541639984282934696663859250),(384,125904014581800),(388,2150190453584401461496005454520324),(389,3800475183379724541977),(391,39034340671495),(392,1253472),(394,1040457421293019176),(395,572025879267098676),(398,68723436593172),(399,47834259382294),(400,1393950400650893811371717242802259910490996742),(402,2150098844208105591415719946510340),(403,33539064520726),(409,1761463),(410,4685936918815997894663),(414,4612194980714175078420),(417,140200484454545),(419,2535563673969962174541594146013188),(420,786456),(421,311995045965313446489771810852),(422,2029380561430907093001),(427,174830805049398),(429,12818825270),(430,140200551350326),(431,38085332759447022556651566),(432,572025876381073454),(436,609138438938087850110735425572),(439,562980193548214313),(440,125351036878872),(442,37480611379036149355233300),(443,572008833413980207),(445,37480611401553047779131412),(446,2576128492272046993798198600974340),(449,127008022913064),(451,1564844),(454,563017030140936269),(455,140750106329128),(457,1548462),(458,12483698833),(459,114358941220999),(464,572013780679335944),(465,16711868456),(466,2040023),(467,98530627489892763070308375),(469,178125984538628),(473,572025879736803407),(475,314474552821469166011251343404),(477,1468229559387799623),(478,1468220762757849094),(479,311992929644143835590567493657),(492,69827377741871),(503,15053020595190753755202),(505,69825297096763),(507,486444291670548557),(508,56631426015279),(512,572025875844210733),(520,563012082741321796),(527,68723503702036),(539,262472305868950137102397882384),(542,1031414484353220741),(548,29139474259987),(549,314474553079719074496292274222),(553,495452590235639891),(565,56629546967087),(580,628938224498878040070983655560),(594,563009333827641365),(597,3726683684792017559557),(619,15571149029),(636,7181492262),(638,14610330271413866733609),(639,68723436593188),(641,123314603042287727034253344),(645,123314603042287726832926752),(651,37480832969660160073408558),(652,1499289),(664,98530332310453589293457414),(668,572025878663061551),(737,252569087675446006927650267140),(746,1769950938648330244),(747,1787965337157812228),(749,1751958533056086060),(750,1823994134176776196),(751,1842008532686258180),(754,3252489),(755,3318025),(757,3219725),(758,3186959),(762,3252503),(764,3350807),(767,3318043),(768,3350811),(773,3219749),(774,3252517),(776,3350821),(777,3186983),(779,3252519),(782,3350823),(783,1769972931565568044),(784,14352044320389790793794),(785,1783483730447679532),(786,14499618272979467206722),(787,1819512527466643500),(788,1842030525603495980),(791,3285297),(793,3468379737510098706453),(796,1842040421409570860),(797,218259904036963),(808,3187015),(810,3252551),(811,3318087),(813,14794766178158820032578),(814,14942340130748496445506),(815,14610298737421724516418),(817,1787978535861379090),(818,1801489334743490578),(819,309519165997544756919495245870),(821,224307217989731),(824,1639378441399312433),(825,5839020087),(833,508967237811183693),(842,127558718603460),(853,1010193228196248572405989523504),(863,307042076661112988414421516332),(880,100615448461408),(881,463926291520200745),(890,463926290647785513),(893,454892702778163205),(896,463893304023654407),(943,2150098844208105591415721020260358),(950,11812348037),(978,125351506649129),(997,107),(1006,69827377741886),(1014,572025879736934462),(1017,34088551882774),(1023,563003834994483255),(1027,47833453633555),(1044,30240126828564),(1054,508929300297359377),(1058,69825498669118),(1060,572019281996005438),(1064,68727060865084),(1065,32989040254996),(1069,8523849788),(1079,34088551882790),(1080,56628540219439),(1085,563012082606932016),(1086,32989040255012),(1087,563012082606768164),(1089,391843405828882440),(1094,4685909891719534927897),(1095,30240126844950),(1099,436871705521209361),(1100,68727664648261),(1102,14647264289761727758386),(1106,563009333827764284),(1107,9408947493954839863391),(1111,51682885181459),(1124,562979093835259945),(1127,463918594066161671),(1132,1499283),(1136,563017031214342189),(1137,68723503702052),(1144,495452589698629654),(1147,572024230469492830),(1150,68727664943181),(1154,139654017376430),(1156,69827377856572),(1157,495452588557656105),(1164,69827377872990),(1178,572025879736934494),(1181,8523849836),(1182,114361021636743),(1184,572024230469156911),(1189,684626311486185496),(1191,53332421533776),(1192,79173159100457),(1193,62127776063527),(1194,572024230469533743),(1196,69827377872958),(1201,572019281995980887),(1202,2150190453584585897409895756611588),(1205,722987208043732522256977526788),(1206,14647012062339038109700),(1207,8275532637455916043283586448203842),(1208,123314603042287727034376258),(1209,69826371133531),(1210,8275537589216073184804686313168962),(1211,1024107),(1213,1801492083522560018),(1216,391843406298685460),(1226,508963389318750249),(1230,8523669571),(1232,69822679752751),(1233,454896551404675113),(1235,114361021636741),(1246,563012082607079492),(1247,15301746755),(1248,572025879736918076),(1257,486444287844851717),(1258,15503966423),(1259,342311506240749574),(1261,2435204416456364179460),(1268,4501496501875354517541),(1270,59380540940324),(1275,144296838723706290810476723457673614475268),(1283,252559716987521837668862312452),(1292,118211594346631),(1296,122408425186410819356295234),(1297,119688342092277903713206338),(1300,8389492827),(1303,69826370822199),(1307,69827377897573),(1308,19948751844240868136501252),(1316,563012083211083824),(1322,279807395833728110513388732462),(1323,508966138030718993),(1325,62128916791313),(1327,14429511775),(1339,508963389318815791),(1346,67074706038837),(1348,1148545463832297679),(1350,69825498636355),(1351,51682885427219),(1352,5839020054),(1357,14647165178680061501444),(1359,15369691284),(1361,8523538499),(1366,6308945987),(1368,129757943210210),(1370,508960090515251217),(1375,69826572509251),(1376,262474421489161483201370275844),(1383,88859848212345678522023942),(1384,1002769819717413776021634170942),(1386,423386197889835030),(1388,68726724976693),(1389,62129655373872),(1391,572013781216305199),(1392,454892702778335252),(1394,16040902799),(1399,572024230469533775),(1400,68727060865060),(1402,119687567288493311217205314),(1403,436871705521192977),(1405,15503908959),(1407,391847256133115929),(1410,563012082606710825),(1411,572025878663061566),(1412,463904850171043881),(1417,4686036006804967399511),(1418,572025879535558743),(1421,463924642386616327),(1422,572024229798355023),(1425,463901001410486280),(1428,129757741858853),(1430,3800421122591875735577),(1434,2150098843603716459575852614696964),(1437,15089828501747556081668),(1439,62128916733969),(1441,137451705688242),(1443,113811265822856),(1446,495452589698260999),(1453,572019281996046430),(1455,8412404430827848237072),(1456,391835709717291015),(1457,144296839149656700434263349706304727998468),(1462,2150187984958800258231751212867623),(1465,563009333827641385),(1466,1144014920800567422),(1471,15504023716),(1472,3579060193706555678737),(1474,30830818381368988665061396),(1477,8523080338336983064600),(1481,69825095983126),(1483,571987392802971689),(1488,950363987329343654),(1498,495452587550908438),(1507,15089733919008555704326),(1513,69825297080375),(1516,17613609736706072651375553358132822020),(1517,65965089389670053909351535265074847765),(1519,572019281593229374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2741017 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11ec2a4842f0d7d 0xddc4d080970b42 0xb5a04bc52702ce 0x9dc4828759062a) (w 0x9ac2d9809702a2 0x46c17c409781f2 0x25e04b879e81f3 0x1bec1bd81c500b9)) (q (w 0x176157882910a6 0x1aaa0e3c20310dd 0x27a42a641eb94aa 0x15542374203929e) (w 0xeac101853f094e 0x2ad414d81eb07d6 0x193c29285b90b6a 0x80e30f862d0c52))) (q (q (w 0x1a0c01b8a2112e9 0x21f40b08203051e 0x2340fb85ff12da 0xd4431486270c46) (w 0x17407180e1038e 0x2cfc14d405d855e 0x187c316862903d6 0x71c1aa8844838f)) (q (w 0x1e20e3c61f0c7a 0x5240a7804314b6 0x1e40a541eb8df6 0x156c3328007019e) (w 0xa6c2a684a1000f 0x18ac0f5818b0916 0x197c310865b0bca 0x1a0f5c2cf0df6)))) (q (q (q (w 0x179c04c83fd0946 0x18b4318862f0bd6 0x1534249818b0536 0x21140f5842f0a12) (w 0xb34167837b07e6 0x71c15885a30df6 0x1e292809700ba 0x58c25682c9065d)) (q (w 0xaf424985fd0a7e 0x124a04cc2b10cb6 0x14204cc099085e 0x29e0f483bb014e) (w 0x185c32a85d70bde 0x29a0b1c65f0c4a 0x29e2f686130ca2 0xa6c316862b03e2))) (q (q (w 0x58c0f4c5090a9a 0x51c0a0818b0916 0x71c2d185bf0132 0x149400380e301c2) (w 0x7a204cc09700ba 0x51c0a08163085e 0x2642dc8ab5091e 0x149400380e301c2)) (q (w 0x192204cc09700ba 0x129c1d589d7014e 0x51c0a0853f0aaa 0xcac247848d08de) (w 0xfac23a8845156a 0x3840e385a30132 0x174292800701c6 0x4b40e34007812e))))) (q (q (q (q (w 0x26616685530562 0x2cfc14d84a10a91 0x288406686310ab6 0xac42d182cb0b76) (w 0x9e404c8683038e 0x2ad419680368133 0x11ec2158bdf025a 0x25c02e80070132)) (q (w 0x524021814e800f 0x10e4f482ca806f 0xa52003c0070f3d 0xc08d405d886a) (w 0x18dc19f82cc8133 0x2504422865d0aa6 0x12aa053c23317be 0x154c2ab85bb0916))) (q (q (w 0xdc03c40cd8df6 0x288c24585e5029e 0xb3431c897080f3 0x1e42dd85530b42) (w 0x29c137854b019a 0x149c02e86830466 0x12c024827e819b 0x114020827e8093)) (q (w 0x124c3388049029a 0x152c13880508083 0x51c0a0848b12a6 0x2f1c32a83bb0082) (w 0xfbc32f84a70d02 0x170407e854f0cba 0x1a0c5ef8941108a 0x16dc16a40418a4e)))) (q (q (q (w 0x5bc19f83bb0086 0x18dc5e386550cc6 0x19741f7865f01fa 0x152c215897301c2) (w 0x9d413d826f0a92 0x8cc34180cd0082 0xfdc2a340418a4e 0x1043cf40438a12)) (q (w 0x28e2003c097000e 0x7ca020c14f0506 0x2143c14007800e 0xc07c40498f5e) (w 0x14604980808097 0x52040c4830035 0x2143e84007800e 0x2bec2dd40978f16))) (q (q (w 0x13dc3d8878704ca 0x1e00380cd89f6 0x14c3b483830eb9 0x3f604089d481f3) (w 0x1e7a003c0f9000d 0x46e3dc82d30402 0x68c048829f00a1 0x5341df887d0f3e)) (q (w 0x75c13a8a0703a2 0x2bfc07180e1111e 0x1de43e28b850226 0x1c3dc811b05a6) (w 0x6640de8b7e80a3 0xb641608ba10936 0x1443ac835d03ea 0x1ee408d87d705a6)))))) (q (q (q (q (q (w 0x2a2400d4007800e 0x4da028c2d30936 0x1ee209bca890a6a 0x15400d416381fa) (w 0xb4c089888f03ae 0x1e3c3dc811b0fae 0xc40cc824a80ab 0x7d416982d90582)) (q (w 0x46c3eb80550eb2 0x9340b187b90f1e 0x68c5bf4007800e 0xa6421a80ba8063) (w 0x3a02ac0750316 0x4e03388d90026 0x44c447834d1105 0x68c5bf87ac80cf))) (q (q (w 0x30205dc87d1346 0x2ec19387cf02ee 0xa8444781fd03b2 0x1c15781170226) (w 0x1e3c3e287790f72 0x2cfc358400782c6 0x1f3c3dc80130177 0x1e3cf80070eb2)) (q (w 0x28bc05e80e904f1 0x2f615781710a3e 0x214c1ba837b0485 0x3061708053055e) (w 0x30412b82c90161 0x87407681af0362 0x5c41708053092e 0x2d1c00d40b1855e)))) (q (q (q (w 0x147c0b4816a8183 0x11ac18783bc81db 0x10bc21580a7039e 0x1f2c0b480ed0342) (w 0x1cc1d0817a814f 0x3b60b4851f0002 0x29a061c0c30f25 0x2a7c00a80df017a)) (q (w 0x29e22887c50ef2 0x1eb405883330eb1 0x114400387c5014e 0x28640b98a9e814f) (w 0x482058c4470eb2 0xac458e8517039e 0x275c00c8ae10aa6 0x11244f683fb049e))) (q (q (w 0x1eb40d586e30e02 0x114405380f30162 0x6600387c50ef2 0x168c1fc81690339) (w 0x21240698b5b055a 0x8640ac80bd11ee 0x1e3c23c87c5002a 0xdea053c0070032)) (q (w 0x3b40b481db0612 0x1f3c23c82191092 0x562058c7790f8a 0x2c43e78479055a) (w 0x1c00c878f014e 0x29e16c81748033 0x6fa00cc0190f3d 0x8bc1528509167e))))) (q (q (q (q (w 0x25c41f7835906be 0xc2c57f83f901e2 0x18f43168bc703fa 0xbe42ee860f03e2) (w 0x38410b82af0226 0x1f143bc818d0f9e 0x1ec05d40b183e6 0x6405887590f9e)) (q (w 0xa02058c79f000e 0x6c1ca81530eda 0x1de43af81f70646 0x2bd422b40bb8f8a) (w 0x156403984c10bae 0x854107842f01d2 0x18c22482d1059e 0x1de405d81a500fe))) (q (q (w 0xd459687590f8a 0x2ca2031caf70d62 0xbdc24a820f0a0a 0x148c4ca82930a92) (w 0x18e00a806303b6 0x62c14c84350171 0x24f4007407f80ea 0x26c1ca80b9934e)) (q (w 0xc8c03f86b10177 0x17742f786270152 0x38c3e2877903e2 0x22421e40a981c2) (w 0x3c04881a30f5a 0xfc5b0870103c2 0x50c0fe8502801f 0x69414b8215028e)))) (q (q (q (w 0x2f1c3e280f10152 0x174052403f8ef2 0x76c291829304fe 0xd5c00a80f1007e) (w 0x3c0f885ef0c7a 0x1d643bc806311b2 0x2c459687d706ba 0x1e7c00c81f3000e)) (q (w 0x246429f893a800f 0x156c331897b129e 0x18340da863b0006 0xc740e98239146e) (w 0x214c41482af032a 0x223a007c59b02ce 0x2340ad896d008a 0x6642981d3063a))) (q (q (w 0xc37d82271139 0x8e400786850032 0x65418e81d30c3e 0x166c0b38853055e) (w 0xe00380f9019a 0x3f43a482d902b9 0x16cc007c5870b9e 0xe008800302a2)) (q (w 0x256442280ef1275 0x5242fa80988033 0x122c5118079006e 0x41447e891900ba) (w 0x166c00c817f0a4e 0xfe3e58195063a 0x173c1c8833710b5 0x11600885b30b0e))))))) (q (q (q (q (q (q (w 0x112031c0810261 0xd3c14786a1053e 0x234031810f038a 0x59c1288401019a) (w 0x1c00180e30b36 0x54400780108007 0xb72001c5b30006 0x2a6c27f400f863a)) (q (w 0x5540bf865f1382 0x2a34470812d0222 0x3c071859b071a 0x8ac29c84790fba) (w 0x3ec3198196808b 0x6040af407988f2 0xe34007804500f2 0x11e429c8b150fba))) (q (q (w 0xc546822b00b6 0x6a001c0070b36 0xb4c022c36d026e 0x3f43c881d500b7) (w 0xb0203cc00303aa 0x25dc02b405180a2 0x44c071888f04ea 0x2065c2867315fe)) (q (w 0x2cec037828f178d 0x5409d818b0a16 0x1da43a780a7003e 0x1d6a037c0810f62) (w 0x892022c2d3008a 0x20c028803305b2 0xb4c02281f511b2 0xc03c806f0102)))) (q (q (q (w 0x3dc00a4003800e 0xb8402986290c4e 0x94420082af02e2 0x17c02e404592ee) (w 0xabc141804113ee 0x10612a82e100a6 0x1040c583430d41 0x994031879106da)) (q (w 0x424087810b002a 0x214c12a831d0166 0x1060228265055e 0x12428282c71561) (w 0x21c424a84970a92 0x14c02b820500be 0x54071826505c2 0xfa020c0450082))) (q (q (w 0xc00a8041157e 0x134023403f800e 0x5fc0d0846b0916 0x183c2eb81b509fe) (w 0x97c5108a230a0e 0x23dc4708abf11fa 0x542cd851f0fda 0x1f2c01f80e301c2)) (q (w 0xfe00380030082 0x1e2c03d8b3f0d41 0x10401f81ed0272 0x216a01fc003000e) (w 0x3c07185d703a6 0x22bc3ee838d02fa 0x2a34115853908f2 0x18fa020c59b066a))))) (q (q (q (q (w 0x8dc06583590bae 0x2bfc339805709f6 0x79415782f90616 0x104089888f03c6) (w 0x2b3c22a848e808b 0x2cec01182cf0aae 0x5240a780370c3a 0x22bc0b040238a16)) (q (w 0x11cc220859d08de 0xdc33386aa806f 0x176c2ff862b0536 0x28e2023c6290c4e) (w 0x155c17c814b01a2 0x254c26484c508aa 0x2d340c5848b08a6 0x24c060404d8a46))) (q (q (w 0x7c053869b053e 0x134457801f8bae 0x196c32f85fd02ca 0x148c5a6818b01e2) (w 0x22bc00f85fa809b 0x2d340268473006e 0xc740c580470a46 0x7e022802301e2)) (q (w 0x7c286842f0a8d 0xc7407880470a46 0xfc02280230316 0x48a00fc0070006) (w 0x1c00f833b0a1e 0xee42aa8b1a803f 0x2cec5e380b5029a 0x8e07080e30a16)))) (q (q (q (w 0x23c45e3896f1581 0x7f407080e3169a 0x16c2026c0230282 0x148c02386670676) (w 0x5040fe8181009a 0x1c00f80230316 0x7e001803f01e2 0x130c26383790039)) (q (w 0xe7c3be8aad1522 0x10400f839b00a6 0x540038003007e 0x1e02001c00712ee) (w 0x76001879501fa 0xb8c26480fb0779 0x99c00082f90cae 0x61578171068e))) (q (q (w 0x182c2fc804b0369 0x155c3298659059e 0x3ec18783f9077a 0x60c000819f001e) (w 0x147c12f85070fda 0x600a823d157e 0x141c00fc0c30f01 0x428f8abf04be)) (q (w 0x8e00e80070006 0xa2415d818104ad 0x1e2c3b080c304b2 0x74000823d0046) (w 0x1b82000c003000e 0x88c04381bb011e 0x1e543a5836505b2 0x8e5c285b3003b)))))) (q (q (q (q (q (w 0x1e543d080510e95 0x8e5c28023007f 0x7416982a701ad 0x42d987950ec2) (w 0x15a00ec0070006 0x2bfc089888f04ea 0x38c00e803f0ce6 0x1c00180010046)) (q (w 0xbe40fd401d802a 0xc2c56f840106a2 0xabc3398aff0226 0xbe44b540238b36) (w 0x67c1fc84550aae 0x4943068bc70c52 0x2d34283865f07de 0x23844ce825f11fa))) (q (q (w 0x1fb44b1851f126a 0x5401181b30b36 0xabc33980248047 0xbbc0b68132804b) (w 0x27c0c282f103de 0x48c0d18337007a 0xc043c9850713da 0x29c04783af0206)) (q (w 0x1e843a5857f05b2 0xf600a8023004a 0xc043c985070949 0x5406f874b014e) (w 0x740118025007a 0x1e5c00180070002 0x2f1c07a40018006 0x76199874a8007)))) (q (q (q (w 0x3aa011cbdb03a5 0x1322012c15b0412 0x1e1403688fd0326 0x4c114852704ea) (w 0x4b400c86a102fe 0x1d743c0874915ee 0xc740c187cb0b36 0x67c17f4013802a)) (q (w 0x5241de82b3019e 0x288c24586550bae 0x1b448c88fd08ea 0x8a4293810500e6) (w 0x60c3e5801902fe 0x166c096833d063a 0xf41998052807b 0x4e00a8013003a))) (q (q (w 0x5fc313851115a1 0x6ac1488b7309fe 0xf62cd83330e9a 0xdf200cc17f0031) (w 0x149c036891911fa 0x1e040c080190452 0x166c47087cb0eba 0x744df803c807f)) (q (w 0x54470803f153e 0x4c06f80e301c2 0x268a009c59b0f96 0xabc150818905b6) (w 0x3641288022803b 0x2a1401288288047 0xa842008b970b36 0x8c00f4025855e))))) (q (q (q (q (w 0x166c542801d004a 0x4c3e58401172e 0x92009c0070002 0x765cb84010046) (w 0x32c2ee80730231 0x18a431187ed0cd6 0xd418e800f0c4e 0x10da00fc59b11c2)) (q (w 0x41423f807511fa 0xedc00f83d9026a 0xcf42cd88e1063a 0x20f40c7401f80ce) (w 0x175c4848b610592 0x176c31186670c06 0x38c1d9859b11c2 0x1b4001402381c2))) (q (q (w 0x6041db8023026a 0x8ac1d9859b11c2 0x16e417d40039546 0xc57f811301ae) (w 0x2384115801f01c6 0xe2cd8aa3002a 0x1174190854100b1 0x5040a38ad903fa)) (q (w 0x2c1c0078019115e 0x14e458a8479003a 0x2384115800300fa 0x2a8c00a83b30b36) (w 0xe00080070026 0x68c5bf808b03a9 0x16c4471859d0a1a 0x38c13482650b5e)))) (q (q (q (w 0x3e20f818101c2 0x4e464855311c1 0x314017400f801e 0x54c0578487025e) (w 0x1e44350809b0036 0x660f6835b0666 0x17c06e82ab1215 0x177c31181d50cb2)) (q (w 0x68c085896d16fe 0x20a405680b30542 0x99457b8019055e 0x2f6400c401d84d2) (w 0x384164883d0696 0x3c19c801d01c6 0x9a41328b050092 0x1c11e80970026))) (q (q (w 0x2592007c0030002 0x1e540ed83250302 0x84c0d181a916fe 0x4c03a8299107a) (w 0x26c05c40198ec2 0x169415f8b42803b 0xdb446c801d072a 0x21f40188794803f)) (q (w 0x1a8c00f874b165a 0x2d8c3ca40198032 0x6a41648b7f0296 0xa6441e82130346) (w 0x1d2c00f86a300ea 0x1e4c00c8339077e 0x6600987610f42 0x4ac24483930721)))))))) (q (q (q (q (q (q (q (w 0x2364116843d16ea 0x1acc022835b0eb6 0x1f45bf818b0f76 0x1df401985cf0f5e) (w 0x2c1400c84510b0e 0x15042d840118022 0x4c1498231009a 0x964b282128047)) (q (w 0x741cb813d0255 0x1a9400f80610136 0x8c012401d813a 0x8e47181a90026) (w 0x604011801f0d4d 0x62c20f80e1028e 0x1f447181a316fe 0x1d3c59a888e804b))) (q (q (w 0x5040a381810046 0x2dfc012841f01c2 0x238c0d181a9003a 0x4c228807d0316) (w 0x5458280190022 0x1c000800f0006 0x61c051807e8047 0x7c23881090d3a)) (q (w 0x14c5568a9106ce 0x2c1400c8023004b 0xc00780150022 0x199a011c0070002) (w 0x8e42fe85ab006e 0x4c2a98557132a 0x13f4109402f81e2 0x52c08685d712ca)))) (q (q (q (w 0x25c406d4031806a 0x110c068403787de 0xdc30085df02ca 0xc4106814503fa) (w 0x3c401782a1059e 0x117423b8106805f 0xa4c4b281e7009e 0x5040a382150422)) (q (w 0xc607180e10592 0xf610a811909f9 0xf403981450b85 0xd422482cf0ab2) (w 0x1a9c00f874e807b 0x62c01e81a316fe 0x1f40098035005e 0x1f40c5801d0062))) (q (q (w 0xefc19c801108a2 0x2c1400c80230026 0x40078003002a 0x640088025000e) (w 0x540078003160a 0x1c4bb80070002 0x1b0a001c6cf0003 0x1b12003c00100c6)) (q (w 0xb4c26b400f8002 0xaa416086d48023 0x4008800705a6 0xecc08f4019801e) (w 0x4365800908f2 0x402d86d48047 0x1b1c42886ce804b 0x8c012402f8002))))) (q (q (q (q (w 0x141c51480190d7a 0x436780110d8e 0x229a008c007001e 0x10c44c848d0a3a) (w 0x28a40d882bd085e 0x125c28384110952 0x15fc00083650d96 0x23c08181c28033)) (q (w 0x1b1c16383ad014e 0x2c4c36a80f10032 0x1b3c00780110d92 0x2ca00cc001000e) (w 0x29dc01581d30492 0x125c14e8411005e 0x2c4c3658009093e 0x8e15780010d9e))) (q (q (w 0xe40148a770155 0xabc365885310fa 0x8c36383ad058e 0x1b2400780190d7a) (w 0x436780070022 0x2b9408e8694804b 0x6a014c2c7030e 0x2cc0848029090e)) (q (w 0xcec58986d506da 0x8c36383ad004a 0x1b2400c86bd055e 0x1c367800f0022) (w 0x436980010d96 0x457886d28023 0x88436340198006 0x40088b8b0032)))) (q (q (q (w 0x40c086d28033 0x148c12e86668047 0x1a44131843514ae 0x1b52012c0091296) (w 0x8c0128b13003e 0x1b4c00c86c901e2 0x440078003000e 0x17403b401f8002)) (q (w 0x9f4016805f0142 0x2c4c58482b70046 0x45c00c86c903be 0x4c00f86bd055e) (w 0x3c00180070da6 0x600086cb0022 0x4fc165828d0599 0x72c00040038002))) (q (q (w 0x1ee437a87ac800f 0x19400d400f800e 0x5e441440118002 0x2f4c547800510fa) (w 0x409f811708f2 0x1c5cb82af0f8a 0xda2002c0110f1e 0x121c1e18951023a)) (q (w 0x6c2bd82350a6a 0x5c04a800f0356 0xdb40038001027e 0x163ac80050fae) (w 0x14007c3110001 0x4fc143831c800b 0x5c0e640138002 0x6600880070002)))))) (q (q (q (q (q (w 0xabc3f981c50005 0x4400c878a8007 0x117407d811e8023 0x175c12282e303fa) (w 0x4c54786230252 0x2e5c58384790456 0xdbc000813f0012 0x4e00382af022e)) (q (w 0x8412d801716bd 0x4540d4812901be 0x74c05982490212 0x541b782af0012) (w 0x4009813f000e 0x60401640098022 0x1c1b780090006 0x1da001c0110026))) (q (q (w 0x2841098435056e 0x4fc14980dd03b2 0x1c15781170002 0x2458280028013) (w 0xe0088007002a 0x400180170f49 0xe002800f000e 0x9b400040098eaa)) (q (w 0x140048b050006 0x14640004003800e 0x1a43c740018006 0x137c34a40038002) (w 0x1e123823e800b 0x403440098382 0x1d6407f80e6801f 0xc17280bf00d6)))) (q (q (q (w 0x4600080170da6 0xa5c31e82f50ba9 0x148c15a82a306b2 0x2ed415b82e905d6) (w 0x1f143bc88cf03be 0x2fc03587590226 0x4e00086d305ca 0x1ee4002c49b0009)) (q (w 0x1f3c1d680110026 0x1b0a001c0170006 0x8843644011801e 0x40fc80108027) (w 0x2c1c29c83608023 0x147c06b40198002 0x1b3c00982e100a6 0x400181f90022))) (q (q (w 0x704093823e8023 0x18440db40138002 0x83c117803700e2 0xa64012825d1646) (w 0xb8402980b7086a 0x407881df0d96 0x31400680c6803f 0x26c24380af02a6)) (q (w 0x36000836d0036 0xb8400f801b8d22 0x7e36a80850d86 0x1b3c00f80050d91) (w 0x1b14009849f075a 0x1600180170022 0x1a004c0010011 0xc7c29840078002))))) (q (q (q (q (w 0x175c22182b7100e 0x44c17080530caa 0xba432983a68023 0x143c07d85570c3e) (w 0xd4c12f84c9098a 0x77c3f6851f06a2 0xb8402987870f0a 0x4e0018015001e)) (q (w 0x3c3c8800d0d41 0x4c0ea81df0482 0x88400a813f05c2 0x2db2007c0050012) (w 0x11e4115803b071a 0x166c0898157111a 0x7e11087948027 0x2e4c00a83b30026))) (q (q (w 0x2400180ff0226 0xa8a009c005001e 0x13e429180c9052e 0x8608981df176a) (w 0x4fc3dd800d0d4d 0xb84010822108a2 0x1400780091702 0x4e00980150006)) (q (w 0x181a010c00101c9 0x52c039818f0022 0xadc12080211302 0xb8402981df042e) (w 0x4c00f80118226 0x2400a8005001e 0x1400b86bc800b 0x4e0008100801f)))) (q (q (q (w 0x297c18b400f801e 0x7b43a880030516 0x5e00280010e92 0xc58982210e9d) (w 0x9c4ed40038eaa 0x20f457b8b61021a 0x40c5889700aa 0x7c006869a803f)) (q (w 0x1d54001875b0043 0x242288053027e 0x14007874b002e 0x410f40038026) (w 0x26000806a800b 0x982007c00104a5 0x40cd40178002 0x9600081908047))) (q (q (w 0x352013c0010509 0x405f40298002 0xb6000821a8057 0x7e2017c0010475) (w 0x412340318002 0xde00081b8806b 0xb7a01cc00105c9 0x41b8403b8002)) (q (w 0x8c1c3838a8003 0x1400b824b04e6 0x3c0038023006e 0x173c1c74005806a) (w 0x942d98023006a 0x1e00180630f02 0xd63c580178746 0xc3c18a370f1d))))))) (q (q (q (q (w 0x1a00bc017006a 0x9400b4007874a 0x1e00180070f02 0x6b200bc0030f59) (w 0x110c0ab888d025a 0xd442a885550882 0x2b5422c81dd04ea 0xb8402980170016)) (q (w 0xc436984790226 0x2e0038039002a 0x1d64004c0090055 0x2e00380190016) (w 0x2c3cf40178f36 0x2e4c193844a8033 0x2bbc3b083490226 0x1c28389551382))) (q (q (w 0x166c0058793002e 0x3c01380030032 0x155c05940078016 0x141c45289bd0392) (w 0xc436a400b800e 0x9411e4017800e 0x6600380050006 0xd2416180310035)) (q (w 0x5c04280290a0e 0xc0028001002a 0x4fc00640018026 0x1c22880010fae) (w 0x1d643cf8b810d62 0x2400280010032 0xbc01680ba8013 0x7c359800f0046)))) (q (q (q (w 0x5402980330f42 0x1400380010032 0x1e4c00f801c801f 0x114400a8053027e) (w 0x1400180010032 0xbd421782bc8007 0x54283887b15b6 0x274c1764017800a)) (q (w 0x81c441887f0696 0xa4c15181dd0416 0x141c0058017052e 0x1400a811303fa) (w 0x343544017800e 0x114409f8897002e 0x5e00280010226 0xec0ff84430ffd))) (q (q (w 0x2c0ec81a70946 0x20f44418a4915b6 0x44c03a82990482 0x1400380150a0e) (w 0x2c00686a28017 0x4fc00b87970022 0xc000801908a2 0x140048015001e)) (q (w 0x1d6c010874a8007 0x14c09f80150006 0x14000801908a2 0x13000e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h64 h78 h79 h96 h100 h106 h108 h110 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u110 (R u106 (R u78 Z2362 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2368 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2373 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2374 78) 106) 110)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2741017 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z985,(R u37 Z1959 37),Z3449⟩,⟨(R u100 Z176 100),(R u85 Z1156 85),Z2425,Z3816⟩,⟨(R u78 Z502 78),Z1424,(R u101 (R u85 Z2745 85) 101),(R Z4009 u120 120)⟩,⟨(R (R u79 Z772 79) u80 80),(R u96 Z1639 96),(R u121 Z3039 121),(R Z4124 u112 112)⟩⟩,⟨⟨(R u1 Z37 1),Z1037,(R u101 Z1998 101),Z3519⟩,⟨(R (R Z296 u69 69) u102 102),Z1214,Z2548,Z3908⟩,⟨Z542,Z1444,Z2812,Z4029⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),(R u57 Z3117 57),(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1064 85),(R u57 Z2076 57),Z3610⟩,⟨(R Z401 u80 80),(R u121 Z1277 121),Z2613,Z3927⟩,⟨Z566,(R u96 Z1527 96),Z2863,(R Z4048 u126 126)⟩,⟨Z924,(R u100 Z1796 100),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4156⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1107 85),(R Z2217 u108 108),Z3666⟩,⟨Z462,Z1341,Z2677,Z3986⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 Z1583 96),(R u121 Z2937 121),(R Z4085 u112 112)⟩,⟨Z946,(R u100 Z1867 100),Z3328,Z946⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z992,(R u37 Z1970 37),Z3488⟩,⟨(R u100 Z180 100),(R u85 Z1168 85),(R (R Z2429 u109 109) u112 112),Z3825⟩,⟨Z512,Z1428,Z2765,(R Z4014 u126 126)⟩,⟨(R u79 Z776 79),(R u96 Z1650 96),Z3083,Z4128⟩⟩,⟨⟨(R u1 Z43 1),Z1041,Z2011,Z3525⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 Z1225 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3912⟩,⟨Z546,(R u21 Z1456 21),Z2816,Z4033⟩,⟨Z897,Z1712,Z3167,(R Z4144 u120 120)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1073 85),(R u121 (R u106 Z2100 106) 121),Z3632⟩,⟨(R Z405 u80 80),Z1305,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3933⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 (R u78 Z1538 78) 96),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4055⟩,⟨Z928,(R u100 Z1800 100),Z3262,Z4160⟩⟩,⟨⟨Z141,(R u85 Z1112 85),(R Z2221 u108 108),Z3694⟩,⟨(R u78 Z486 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u100 Z2687 100),Z3992⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 (R u79 Z1587 79) 96),(R u121 Z2941 121),Z4089⟩,⟨Z958,(R u37 Z1873 37),Z3359,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1983 u167 167),Z3496⟩,⟨(R u100 Z185 100),Z1182,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3895⟩,⟨Z521,(R u96 Z1432 96),Z2770,Z4018⟩,⟨Z830,(R u96 (R Z1656 u80 80) 96),(R (R Z3099 u108 108) u122 122),Z4132⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1049 21),Z2026,Z3550⟩,⟨(R u79 Z344 79),(R u57 Z1242 57),(R Z2588 u122 122),(R Z3916 u126 126)⟩,⟨(R u79 Z551 79),(R u85 Z1475 85),Z2830,Z4040⟩,⟨Z903,(R u100 Z1754 100),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z4148⟩⟩,⟨⟨(R Z113 u131 131),(R u21 Z1078 21),Z2170,Z3642⟩,⟨(R Z429 u137 137),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2641,Z3937⟩,⟨Z594,Z1566,(R u57 Z2924 57),Z4059⟩,⟨Z932,(R u100 Z1847 100),Z3317,(R Z4164 u120 120)⟩⟩,⟨⟨Z153,(R u21 Z1132 21),Z2382,Z3704⟩,⟨(R u106 (R u78 Z492 78) 106),Z1388,(R Z2695 u120 120),Z4001⟩,⟨(R u110 (R u78 Z716 78) 110),Z1592,(R (R u121 Z2945 121) u122 122),Z4094⟩,⟨Z969,(R u101 Z1894 101),Z3412,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1018,(R u101 Z1988 101),Z3503⟩,⟨(R (R Z268 u5 5) u14 14),Z1201,Z2511,Z3901⟩,⟨(R Z534 u15 15),(R u96 Z1437 96),Z2778,(R Z4025 u112 112)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z3105,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 (R Z1059 u5 5) 21),(R Z2034 u36 36),Z3604⟩,⟨(R Z378 u136 136),(R u121 Z1265 121),(R Z2593 u122 122),Z3922⟩,⟨(R u79 Z557 79),Z1507,Z2851,Z4044⟩,⟨Z920,Z1785,Z3231,(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1085 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3651⟩,⟨(R u65 Z449 65),(R Z1337 u122 122),Z2645,Z3982⟩,⟨(R Z615 u108 108),(R (R Z1577 u15 15) u32 32),(R u57 Z2928 57),(R Z4063 u126 126)⟩,⟨Z941,(R u100 Z1860 100),Z3322,Z941⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1142 21),Z2388,Z3767⟩,⟨(R u106 (R u78 Z498 78) 106),Z1392,(R u37 (R u21 Z2719 21) 37),Z4005⟩,⟨(R u79 Z763 79),(R u79 Z1598 79),(R u121 Z3029 121),(R Z4099 u126 126)⟩,⟨Z980,(R u37 Z1908 37),Z3430,Z980⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z988,(R u37 Z1960 37),Z3469⟩,⟨(R u100 Z177 100),(R u85 Z1157 85),(R u79 Z2426 79),Z3817⟩,⟨(R u106 (R u78 Z503 78) 106),(R u96 Z1425 96),(R u101 (R u85 Z2746 85) 101),(R Z4010 u120 120)⟩,⟨(R (R u79 Z773 79) u80 80),(R u96 Z1641 96),(R u121 Z3040 121),Z4125⟩⟩,⟨⟨(R u1 Z38 1),Z1038,(R u101 Z1999 101),Z3521⟩,⟨Z300,(R u96 Z1216 96),Z2551,(R Z3909 u112 112)⟩,⟨(R u79 Z543 79),Z1447,Z2813,(R Z4030 u120 120)⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R u57 Z3118 57),Z4141⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1066 85),(R u57 Z2080 57),Z3611⟩,⟨Z402,Z1282,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3930⟩,⟨Z567,(R u96 (R u78 Z1529 78) 96),Z2869,Z4049⟩,⟨Z925,(R u100 Z1797 100),Z3259,Z4157⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1108 85),(R Z2218 u108 108),Z3668⟩,⟨Z473,Z1358,(R u100 Z2681 100),Z3989⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 Z1584 96),(R u121 Z2938 121),(R Z4086 u112 112)⟩,⟨Z954,(R (R u100 Z1868 100) u108 108),Z3351,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z995,(R u37 Z1971 37),Z3489⟩,⟨Z181,(R u85 Z1170 85),Z2444,Z3854⟩,⟨Z515,Z1429,Z2766,Z4015⟩,⟨Z795,(R u96 (R Z1653 u80 80) 96),Z3085,(R Z4129 u120 120)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1044 21),Z2019,Z3545⟩,⟨(R u79 Z331 79),(R Z1231 u120 120),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3913⟩,⟨Z547,(R u21 Z1461 21),Z2823,Z4034⟩,⟨Z898,(R (R Z1734 u36 36) u42 42),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z4145⟩⟩,⟨⟨(R u1 Z102 1),(R u85 (R Z1075 u69 69) 85),(R u121 Z2106 121),Z3633⟩,⟨(R u1 Z408 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2626,Z3934⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 (R u78 Z1540 78) 96),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4056 u112 112)⟩,⟨Z929,(R u100 Z1801 100),Z3263,Z4161⟩⟩,⟨⟨Z146,Z1129,Z2222,Z3697⟩,⟨Z488,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2688,Z3997⟩,⟨(R u110 (R u78 Z704 78) 110),(R u96 Z1588 96),(R u121 Z2942 121),Z4090⟩,⟨Z959,(R u37 Z1875 37),Z3373,Z959⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z3498⟩,⟨(R u100 Z186 100),Z1189,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3898⟩,⟨Z522,(R u96 Z1433 96),Z2771,Z4020⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 (R Z1657 u80 80) 96),(R (R Z3101 u108 108) u122 122),(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1050 21),Z2027,Z3551⟩,⟨(R u79 Z346 79),(R u57 Z1245 57),(R Z2589 u122 122),Z3917⟩,⟨Z554,(R u85 Z1488 85),Z2832,(R Z4041 u112 112)⟩,⟨Z904,(R u106 Z1758 106),Z3211,Z4149⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1080 21),Z2181,Z3644⟩,⟨(R u65 Z434 65),Z1319,Z2642,(R Z3938 u126 126)⟩,⟨(R Z612 u80 80),Z1571,(R u57 Z2925 57),Z4060⟩,⟨Z933,(R u100 Z1848 100),Z3318,(R Z4165 u126 126)⟩⟩,⟨⟨Z155,(R u21 Z1133 21),Z2383,Z3706⟩,⟨(R u106 Z495 106),Z1389,Z2700,Z4002⟩,⟨(R u110 (R u78 Z717 78) 110),(R u79 Z1595 79),(R u121 Z3026 121),(R Z4095 u120 120)⟩,⟨Z970,(R u101 Z1896 101),Z3420,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1022,(R u101 Z1995 101),Z3505⟩,⟨(R u78 Z284 78),(R Z1203 u32 32),(R u121 Z2516 121),Z3902⟩,⟨(R Z538 u15 15),(R u96 Z1438 96),(R (R (R Z2803 u102 102) u120 120) u126 126),Z4026⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),(R u57 Z3106 57),(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1060 85),(R u100 Z2044 100),Z3606⟩,⟨(R Z379 u136 136),(R u121 Z1268 121),Z2594,Z3923⟩,⟨Z558,Z1518,(R Z2855 u120 120),Z4045⟩,⟨Z921,(R Z1786 u36 36),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4153⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3661⟩,⟨(R u65 Z450 65),(R Z1338 u122 122),Z2646,Z3983⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z1578 u15 15) u32 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4064⟩,⟨Z943,(R u100 Z1863 100),Z3323,Z943⟩⟩,⟨⟨Z173,(R u21 Z1143 21),Z2390,Z3769⟩,⟨Z499,Z1393,(R u37 (R u21 Z2720 21) 37),Z4006⟩,⟨(R u79 Z765 79),(R u79 Z1599 79),(R u121 Z3036 121),(R Z4100 u126 126)⟩,⟨Z982,(R u37 Z1911 37),Z3445,Z982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z989,(R u37 Z1961 37),Z3470⟩,⟨Z178,(R u85 Z1159 85),(R u79 Z2427 79),Z3820⟩,⟨(R u106 (R u78 Z504 78) 106),(R u96 Z1426 96),Z2753,Z4012⟩,⟨(R (R u79 Z774 79) u80 80),(R u96 Z1645 96),(R u121 Z3041 121),Z4126⟩⟩,⟨⟨(R u1 Z39 1),Z1039,(R u101 Z2000 101),Z3522⟩,⟨(R (R Z322 u5 5) u15 15),(R u96 Z1219 96),Z2560,Z3910⟩,⟨(R u79 Z544 79),(R u21 Z1449 21),Z2814,Z4031⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),(R u121 Z3144 121),Z4142⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1068 85),(R Z2086 u42 42),Z3612⟩,⟨(R Z403 u80 80),Z1288,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3931 u112 112)⟩,⟨Z570,(R u78 Z1532 78),Z2875,Z4051⟩,⟨Z926,(R u100 Z1798 100),Z3260,(R Z4158 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1109 85),(R Z2219 u108 108),Z3670⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2682,Z3990⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R u79 Z1585 79) 96),(R u121 Z2939 121),Z4087⟩,⟨Z956,(R (R u100 Z1869 100) u108 108),Z3353,Z956⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1001,(R u37 Z1972 37),Z3491⟩,⟨(R u100 Z182 100),(R u85 Z1171 85),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3866⟩,⟨Z516,Z1430,Z2767,Z4016⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u96 Z1654 96),Z3087,Z4130⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1045 21),Z2020,Z3546⟩,⟨(R u79 Z334 79),Z1235,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3914 u120 120)⟩,⟨Z548,(R u21 Z1462 21),Z2824,Z4036⟩,⟨Z899,(R u106 (R u100 Z1752 100) 106),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4146 u126 126)⟩⟩,⟨⟨(R u1 Z103 1),Z1076,(R u110 (R u106 Z2150 106) 110),Z3635⟩,⟨(R u1 Z415 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2630,Z3935⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1543 78),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4057⟩,⟨Z930,Z1808,(R u96 Z3297 96),(R Z4162 u120 120)⟩⟩,⟨⟨Z149,(R u21 Z1130 21),(R u37 Z2287 37),Z3701⟩,⟨(R u106 Z489 106),Z1370,(R u100 Z2689 100),Z3998⟩,⟨(R u110 (R u78 Z706 78) 110),(R u96 (R u79 Z1589 79) 96),(R u121 Z2943 121),Z4092⟩,⟨Z962,(R u37 Z1879 37),Z3382,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1986 101),Z3500⟩,⟨(R u100 Z187 100),Z1192,Z2488,Z3899⟩,⟨Z528,Z1435,Z2773,Z4021⟩,⟨(R u21 (R u1 Z842 1) 21),(R u96 (R Z1658 u80 80) 96),(R (R Z3102 u108 108) u122 122),(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1053 21),Z2031,Z3598⟩,⟨(R Z349 u69 69),(R u57 Z1248 57),(R Z2591 u122 122),Z3920⟩,⟨(R u79 Z555 79),Z1496,Z2849,Z4042⟩,⟨Z906,Z1765,Z3226,(R Z4150 u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1081 21),Z2188,Z3645⟩,⟨(R u65 Z437 65),Z1331,Z2643,Z3939⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z1574 u15 15) u32 32),(R u57 Z2926 57),(R Z4061 u120 120)⟩,⟨Z934,(R u100 Z1854 100),Z3319,Z4166⟩⟩,⟨⟨Z158,(R u21 Z1140 21),Z2385,Z3756⟩,⟨(R u78 Z496 78),Z1390,(R u37 (R u21 Z2710 21) 37),Z4003⟩,⟨(R (R u78 Z718 78) u80 80),(R u79 Z1596 79),(R u121 Z3027 121),(R Z4096 u120 120)⟩,⟨Z971,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3425,Z971⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1028,(R u101 Z1996 101),Z3506⟩,⟨(R u78 Z287 78),(R Z1206 u32 32),Z2537,Z3904⟩,⟨(R u79 Z539 79),(R u96 Z1439 96),Z2806,Z4027⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),(R u57 Z3111 57),(R Z4138 u112 112)⟩⟩,⟨⟨Z87,(R u85 Z1061 85),(R (R (R Z2061 u102 102) u112 112) u120 120),Z3608⟩,⟨Z382,(R u121 Z1271 121),Z2607,Z3924⟩,⟨Z562,(R (R Z1521 u14 14) u32 32),(R Z2856 u120 120),(R Z4046 u120 120)⟩,⟨Z922,(R Z1787 u36 36),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1104 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3663⟩,⟨Z455,(R Z1339 u122 122),Z2675,Z3984⟩,⟨(R (R Z617 u80 80) u108 108),(R u96 Z1580 96),(R u121 Z2935 121),Z4083⟩,⟨Z944,(R (R u100 Z1865 100) u108 108),Z3325,Z944⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1144 21),Z2394,Z3773⟩,⟨(R u106 Z500 106),(R u96 Z1421 96),(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨(R u79 Z768 79),(R u96 Z1634 96),(R u121 Z3037 121),Z4101⟩,⟨Z983,(R (R Z1931 u46 46) u166 166),Z3446,Z983⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z990,(R u37 Z1969 37),Z3471⟩,⟨Z179,(R u85 Z1167 85),(R u79 Z2428 79),Z3823⟩,⟨(R u106 Z505 106),(R u96 Z1427 96),Z2764,(R Z4013 u126 126)⟩,⟨(R (R u79 Z775 79) u80 80),(R u96 Z1647 96),Z3052,Z4127⟩⟩,⟨⟨(R u1 Z41 1),Z1040,Z2009,Z3524⟩,⟨(R (R Z324 u5 5) u15 15),(R u96 Z1222 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3911⟩,⟨(R u79 Z545 79),(R u21 Z1452 21),Z2815,(R Z4032 u126 126)⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),(R (R Z3155 u109 109) u126 126),Z4143⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1069 85),(R u121 (R u106 Z2093 106) 121),Z3613⟩,⟨(R Z404 u80 80),Z1296,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3932⟩,⟨Z576,(R u96 Z1537 96),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4052⟩,⟨Z927,(R u100 Z1799 100),Z3261,(R Z4159 u126 126)⟩⟩,⟨⟨Z139,(R u85 Z1111 85),(R Z2220 u108 108),Z3689⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u100 Z2683 100),Z3991⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 Z1586 96),(R u121 Z2940 121),Z4088⟩,⟨Z957,(R (R u100 Z1870 100) u108 108),Z3357,Z957⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1974 37),Z3495⟩,⟨(R u100 Z183 100),Z1180,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3868⟩,⟨Z520,(R u96 Z1431 96),Z2768,Z4017⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u96 (R Z1655 u80 80) 96),Z3096,(R Z4131 u126 126)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1046 21),Z2025,Z3548⟩,⟨(R u79 Z335 79),(R u57 Z1239 57),Z2583,Z3915⟩,⟨(R u79 Z550 79),(R Z1470 u157 157),Z2829,Z4037⟩,⟨Z901,(R u106 (R u100 Z1753 100) 106),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z4147⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1077 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3641⟩,⟨(R u1 Z421 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2636,(R Z3936 u120 120)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1553,(R u57 Z2923 57),Z4058⟩,⟨Z931,Z1811,(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R Z4163 u120 120) u126 126)⟩⟩,⟨⟨Z152,(R u21 Z1131 21),(R (R Z2299 u46 46) u173 173),Z3703⟩,⟨(R u78 Z491 78),Z1381,(R u100 Z2693 100),(R Z4000 u112 112)⟩,⟨(R u110 (R u78 Z707 78) 110),(R u79 Z1591 79),(R u121 Z2944 121),Z4093⟩,⟨Z967,(R u37 (R Z1888 u5 5) 37),Z3384,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1016,(R u101 Z1987 101),Z3501⟩,⟨Z188,Z1195,(R u57 Z2490 57),Z3900⟩,⟨Z532,Z1436,Z2777,Z4024⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,(R (R Z3104 u108 108) u122 122),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1057 21),(R Z2033 u36 36),Z3603⟩,⟨Z353,(R u57 Z1251 57),(R Z2592 u122 122),Z3921⟩,⟨(R u79 Z556 79),Z1500,Z2850,Z4043⟩,⟨Z908,Z1782,Z3227,Z4151⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1083 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3649⟩,⟨(R u65 Z443 65),(R Z1336 u122 122),Z2644,Z3981⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z1576 u15 15) u32 32),(R u57 Z2927 57),Z4062⟩,⟨Z936,(R u100 Z1856 100),Z3321,(R Z4167 u126 126)⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1141 21),Z2387,Z3765⟩,⟨(R u78 Z497 78),Z1391,(R u37 (R u21 Z2716 21) 37),Z4004⟩,⟨(R u79 Z761 79),Z1597,(R u121 Z3028 121),Z4098⟩,⟨Z972,(R u37 Z1906 37),Z3427,Z972⟩⟩⟩,⟨⟨⟨Z35,Z1036,(R u101 Z1997 101),Z3517⟩,⟨(R u78 Z290 78),(R u96 Z1213 96),Z2541,Z3905⟩,⟨Z541,Z1440,Z2811,Z4028⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),(R u57 Z3112 57),(R (R Z4139 u112 112) u126 126)⟩⟩,⟨⟨Z88,(R u85 Z1062 85),Z2064,Z3609⟩,⟨(R Z400 u80 80),(R u121 Z1274 121),Z2610,Z3926⟩,⟨Z565,(R (R Z1524 u14 14) u32 32),Z2862,Z4047⟩,⟨Z923,(R Z1788 u36 36),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4155 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1106 85),(R (R Z2196 u59 59) u171 171),Z3665⟩,⟨Z459,(R Z1340 u122 122),(R u100 Z2676 100),Z3985⟩,⟨Z618,(R u96 (R u79 Z1582 79) 96),(R u121 Z2936 121),Z4084⟩,⟨Z945,(R (R u100 Z1866 100) u108 108),Z3327,Z945⟩⟩,⟨⟨Z175,(R Z1154 u151 151),Z2399,Z3774⟩,⟨(R u106 Z501 106),Z1423,(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨(R (R u79 Z771 79) u80 80),(R u96 Z1637 96),(R u121 Z3038 121),Z4102⟩,⟨Z984,Z1958,Z3447,Z984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
